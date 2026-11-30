import unittest

import z3

from specaudit.engine import check_output_uniqueness
from specaudit import InputError, Limits, Problem, audit, repair
from specaudit.evaluation import benchmark, corpus, review_imported_spec, score_code, verify
from specaudit.cases import PRACTICAL


class TranslationTests(unittest.TestCase):
    def test_branch_assignments_and_early_return(self):
        problem = Problem.from_source(
            "def f(x: int, flag: bool) -> int:\n"
            "    if flag:\n        return 7\n"
            "    if x < 0:\n        y = -x\n"
            "    else:\n        y = x\n"
            "    return y + 1",
            post="result == (7 if flag else (x if x >= 0 else -x) + 1)")
        self.assertIsNone(audit(problem, limits=Limits(program_size=1)).failure)

    def test_python_signed_division_and_modulo(self):
        for op in ("//", "%"):
            problem = Problem.from_source(
                f"def f(x: int, y: int) -> int:\n    return x {op} y", pre="y != 0")
            for x, y in ((8, 3), (8, -3), (-8, 3), (-8, -3)):
                self.assertTrue(problem.at(problem.reference.defined, {"x": x, "y": y}))
                expected = x // y if op == "//" else x % y
                self.assertEqual(problem.at(problem.reference.value, {"x": x, "y": y}), expected)
            self.assertFalse(problem.at(problem.reference.defined, {"x": 1, "y": 0}))

    def test_short_circuit_and_partial_returns(self):
        source = "def f(x: int) -> bool:\n    if x != 0:\n        return 2 // x > 0"
        self.assertEqual(audit(Problem.from_source(source)).failure.reason, "undefined_reference")
        scoped = Problem.from_source(source, "x != 0", "x == 0 or result == (2 // x > 0)")
        self.assertIsNone(audit(scoped, limits=Limits(program_size=1)).failure)
        guard = Problem.from_source("def f(x: int) -> bool:\n    return x == 0 or 2 // x > 0")
        self.assertTrue(guard.at(guard.reference.defined, {"x": 0}))

    def test_unsupported_constructs_are_rejected(self):
        for body in ("return abs(x)", "while True: pass", "return x and 2", "return True", "return x**2"):
            with self.subTest(body=body), self.assertRaises(InputError):
                Problem.from_source(f"def f(x: int) -> int:\n    {body}")


class AuditTests(unittest.TestCase):
    def test_invalid_reference_stops_before_synthesis(self):
        problem = Problem.from_source("def f(x: int) -> int:\n    return x", post="result != 3")
        report = repair(problem)
        self.assertEqual(report.status, "invalid_reference")
        self.assertEqual(report.failure.inputs, {"x": 3})
        self.assertEqual(report.failure.reference_output, 3)
        self.assertEqual(report.rounds, [])
        self.assertEqual(report.metrics.program_candidates, 0)

    def test_undefined_contracts_get_explicit_failures(self):
        source = "def f(x: int) -> int:\n    return x"
        pre = audit(Problem.from_source(source, "1 // x > 0")).failure
        post = audit(Problem.from_source(source, post="1 // result > 0")).failure
        self.assertEqual(pre.reason, "undefined_precondition")
        self.assertEqual(post.reason, "undefined_postcondition")

    def test_counterexample_guidance_reduces_solver_calls(self):
        problem = Problem.from_source("def f(x: int) -> int:\n    return x + 1",
                                      post="result == x + 1")
        limits = Limits(program_size=3)
        baseline, guided = (audit(problem, mode, limits) for mode in ("baseline", "cegis"))
        self.assertEqual(baseline.status, "exhausted")
        self.assertEqual(guided.status, "exhausted")
        self.assertLess(guided.metrics.solver_calls, baseline.metrics.solver_calls)
        self.assertGreater(guided.metrics.sample_rejections, 0)

    def test_distinct_witnesses_are_proved_under_precondition(self):
        problem = Problem.from_source("def f(x: int) -> int:\n    return 0", pre="x == 1")
        report = audit(problem, limits=Limits(program_size=1, witnesses_per_round=8))
        witnesses = report.rounds[0].witnesses
        self.assertEqual(report.status, "exhausted")
        self.assertEqual({w.alternative_output for w in witnesses}, {-1, 1, 2})
        self.assertEqual(len(witnesses), 3)
        self.assertGreater(report.metrics.equivalent_witnesses, 0)

    def test_verified_repair_restores_bounded_determinism(self):
        source = "def total(x: int, y: int) -> int:\n    return x + y"
        problem = Problem.from_source(source, "x >= 0 and y >= 0", "result >= 0")
        report = repair(problem, Limits(program_size=3))
        strengthened = Problem.from_source(source, problem.pre_text, report.strengthened_postcondition)
        false_positive = z3.And(strengthened.precondition.value, z3.Not(strengthened.accepts(strengthened.reference)))
        self.assertEqual(verify(false_positive, 500), "proved")
        self.assertEqual(report.status, "bounded_complete")
        self.assertTrue(report.repairs)
        self.assertFalse(report.rounds[-1].witnesses)

    def test_iterative_conditional_repair(self):
        source = "def f(flag: bool) -> int:\n    return 1 if flag else 0"
        problem = Problem.from_source(source, post="0 <= result <= 1")
        report = repair(problem, Limits(program_size=1, predicate_size=6))
        self.assertEqual(report.status, "bounded_complete")
        self.assertTrue(any("or" in step.predicate for step in report.repairs))
        self.assertFalse(report.rounds[-1].witnesses)

    def test_consistency_feedback_repairs_beyond_grammar(self):
        # Bad outputs sit outside the tiny program grammar; uniqueness still drives repair.
        source = "def f(x: int) -> int:\n    return x"
        problem = Problem.from_source(source, "True", "result == x or result == x + 1000")
        report = repair(problem, Limits(program_size=2, predicate_size=4, max_rounds=3))
        self.assertTrue(report.repairs)
        strengthened = Problem.from_source(source, "True", report.strengthened_postcondition)
        self.assertEqual(check_output_uniqueness(strengthened, Limits(program_size=2)).status, "unique")

    def test_exhaustion_and_resource_limits_are_distinct(self):
        problem = Problem.from_source("def f() -> int:\n    return 0", post="result == 0")
        self.assertEqual(audit(problem, limits=Limits(program_size=1)).status, "exhausted")
        self.assertEqual(audit(problem, limits=Limits(max_terms=1)).status, "term_limit")
        self.assertEqual(audit(problem, limits=Limits(max_solver_calls=1)).status, "solver_call_limit")

class OutputUniquenessTests(unittest.TestCase):
    def test_finds_wrong_output_beyond_bounded_search(self):
        source = "def greater(x: int, y: int) -> int:\n    return x if x >= y else y"
        problem = Problem.from_source(source, post="result >= x and result >= y")
        limits = Limits(program_size=3)

        self.assertEqual(repair(problem, limits).status, "bounded_complete")

        report = check_output_uniqueness(problem, limits)
        self.assertEqual(report.status, "non_unique")
        witness = report.counterexample
        self.assertIsNotNone(witness)
        self.assertEqual(witness.reference_output, max(witness.inputs.values()))
        self.assertGreater(witness.allowed_output, witness.reference_output)

class ConsistencyTests(unittest.TestCase):
    def test_weak_contract_fails_consistency(self):
        from specaudit.consistency import analyze_contract

        source = "def absolute(x: int) -> int:\n    return x if x >= 0 else -x"
        problem = Problem.from_source(source, post="result >= 0")
        tests = (((-3,), 3), ((0,), 0), ((4,), 4))
        mutants = ("x if x >= 0 else 1 - x", "0")
        report = analyze_contract(
            problem, tests=tests, mutants=mutants, limits=Limits(program_size=3),
            frozen_pre="True", proposed_pre="True", proposed_post="result >= 0",
        )
        self.assertEqual(report.status, "inconsistent")
        by_name = {item.name: item for item in report.checks}
        self.assertEqual(by_name["positive_tests"].status, "pass")
        self.assertEqual(by_name["mutant_rejection"].status, "fail")
        self.assertEqual(by_name["pin_down"].status, "fail")
        self.assertEqual(by_name["spec_to_code"].status, "fail")
        self.assertEqual(by_name["staging"].status, "accepted")

    def test_spec_to_code_finds_wrong_program_from_weak_post(self):
        from specaudit.consistency import check_spec_to_code

        source = "def absolute(x: int) -> int:\n    return x if x >= 0 else -x"
        problem = Problem.from_source(source, post="result >= 0")
        tests = (((-3,), 3), ((0,), 0), ((4,), 4))
        report = check_spec_to_code(problem, tests, Limits(program_size=2))
        self.assertEqual(report.status, "fail")
        mismatch = report.detail["mismatch"]
        self.assertIn("expression", mismatch)
        self.assertTrue(mismatch["disagreements"])

    def test_spec_to_code_passes_on_tight_post(self):
        from specaudit.consistency import check_spec_to_code

        problem = Problem.from_source("def identity(x: int) -> int:\n    return x", post="result == x")
        tests = (((-2,), -2), ((0,), 0), ((5,), 5))
        report = check_spec_to_code(problem, tests, Limits(program_size=2))
        self.assertEqual(report.status, "pass")
        self.assertGreaterEqual(report.detail["satisfying_programs"], 1)
        self.assertEqual(report.detail["agreeing_on_tests"], report.detail["satisfying_programs"])

    def test_staging_rejects_changed_precondition_and_true_post(self):
        from specaudit.consistency import check_staging

        problem = Problem.from_source("def f(x: int) -> int:\n    return x", "x >= 0", "result == x")
        changed = check_staging("x >= 0", "True", "result == x", problem)
        self.assertEqual(changed.status, "fail")
        self.assertIn("precondition_not_frozen", changed.detail["issues"])
        trivial = check_staging("x >= 0", "x >= 0", "True", problem)
        self.assertEqual(trivial.status, "fail")
        self.assertTrue(trivial.detail["trivial_post"])

    def test_staging_detects_broader_escape_hatches(self):
        from specaudit.consistency import check_staging

        problem = Problem.from_source("def f(x: int) -> int:\n    return x", "x >= 0", "result == x")
        ignores = check_staging("x >= 0", "x >= 0", "x >= 0", problem)
        self.assertEqual(ignores.status, "fail")
        self.assertIn("postcondition_ignores_result", ignores.detail["escape_hatches"])
        tautology = check_staging("x >= 0", "x >= 0", "result == result", problem)
        self.assertEqual(tautology.status, "fail")
        self.assertTrue(tautology.detail["trivial_post"])
        # Weak-but-meaningful posts stay accepted; independence is only a soft finding.
        weak = check_staging("x >= 0", "x >= 0", "result >= 0", problem)
        self.assertEqual(weak.status, "accepted")
        self.assertIn("postcondition_result_independent", weak.detail["escape_hatches"])


class ImportedSpecReviewTests(unittest.TestCase):
    def test_review_imported_spec_rejects_changed_precondition(self):
        family = PRACTICAL[0]
        report = review_imported_spec(family, "True", "result >= 0")
        self.assertEqual(report["status"], "rejected")
        self.assertIn("precondition_not_frozen", report["staging"]["detail"]["issues"])

    def test_review_imported_spec_accepts_frozen_pre(self):
        family = PRACTICAL[0]
        report = review_imported_spec(family, family.pre, "result >= 0")
        self.assertEqual(report["status"], "accepted")

    def test_corpus_rejects_external_spec_with_changed_pre(self):
        family = PRACTICAL[0]
        name = family.reference.split("(")[0].removeprefix("def ")
        with self.assertRaises(InputError):
            corpus([{"id": name, "pre": "True", "post": "result >= 0"}])

    def test_corpus_accepts_external_spec_with_frozen_pre(self):
        family = PRACTICAL[0]
        name = family.reference.split("(")[0].removeprefix("def ")
        entries = corpus([{"id": name, "pre": family.pre, "post": "result >= 0"}])
        self.assertIn(f"{name}-external", entries)


class EvaluationTests(unittest.TestCase):
    def test_corpus_and_paired_scoring(self):
        entries = corpus()
        self.assertEqual(len(entries), 48)
        common = {"case_id": "valid_quantity-2", "model": "test"}
        original = {**common, "variant": "original", "source": "def f(qty: int) -> bool:\n    return False"}
        repaired = {**common, "variant": "repaired",
                    "source": "def f(qty: int) -> bool:\n    return 1 <= qty <= 10"}
        report = score_code([original, repaired], entries)
        self.assertEqual(report["improved"], 1)
        self.assertEqual(report["summary"]["repaired"]["test_pass_rate"], 1)
        self.assertIn("consistency", report)
        self.assertIn("valid_quantity-2", report["consistency"])
        self.assertIn("consistency_summary", report)
        with self.assertRaises(InputError):
            score_code([original], entries)

    def test_benchmark_summarizes_output_uniqueness(self):
        report = benchmark([corpus()["total-2"]], Limits(program_size=3))
        summary = report["summary"]["extended_repair"]["output_uniqueness"]

        self.assertEqual(summary["original"], {"non_unique": 1})
        self.assertEqual(summary["strengthened"], {"unique": 1})
        consistency = report["summary"]["extended_repair"]["consistency"]
        self.assertEqual(consistency["original"]["inconsistent"], 1)
        self.assertEqual(consistency["strengthened"]["consistent"], 1)

    def test_benchmark_compares_llm_and_weakened_specs(self):
        entries = corpus()
        # One handwritten weak post and one bundled LLM-authored practical post.
        report = benchmark(
            [entries["absolute-2"], entries["shipping_fee-2"]],
            Limits(program_size=3, predicate_size=5, timeout=4.0),
        )
        comparison = report["summary"]["extended_repair"]["spec_source_comparison"]
        self.assertEqual(comparison["weakened"]["cases"], 1)
        self.assertEqual(comparison["llm_generated"]["cases"], 1)
        self.assertIn("consistency_rate", comparison["weakened"])
        self.assertIn("consistency_rate", comparison["llm_generated"])
        self.assertIsNotNone(comparison["llm_minus_weakened"])
        self.assertIn("consistency_rate", comparison["llm_minus_weakened"])


class HumanOutputTests(unittest.TestCase):
    def test_human_audit_mentions_wrong_program(self):
        from dataclasses import asdict
        from specaudit.human import format_human

        problem = Problem.from_source(
            "def absolute(x: int) -> int:\n    return x if x >= 0 else -x",
            "True",
            "result >= 0",
        )
        report = asdict(audit(problem, limits=Limits(program_size=3)))
        text = format_human("audit", report)
        self.assertIn("alternative: return 0", text)
        self.assertIn("too loose", text)

    def test_cli_human_flag_prints_plain_language(self):
        import io
        from contextlib import redirect_stdout
        from specaudit.cli import main

        buffer = io.StringIO()
        with redirect_stdout(buffer):
            code = main(["audit", "examples/absolute.json", "--human", "--program-size", "3"])
        self.assertEqual(code, 0)
        text = buffer.getvalue()
        self.assertIn("SpecAudit audit", text)
        self.assertNotIn('"rounds"', text)


if __name__ == "__main__":
    unittest.main()
