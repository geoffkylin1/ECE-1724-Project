# Specification Auditor and Automatic Repair

SpecAudit finds alternative implementations that satisfy a reference function's contract but return a different value on a legal input. It synthesizes additional postconditions, proves each one against the reference with Z3, and repeats the audit against the strengthened contract.

## Run locally

Requires Python 3.10+.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -e .
python -m unittest discover -s tests -v
```

### Quick demo (absolute value)

The bundled example uses a correct absolute-value function with a weak postcondition `result >= 0`. Add `--human` for a short plain-language summary (default output is still JSON for scripts).

```sh
specaudit audit examples/absolute.json --human
specaudit repair examples/absolute.json --human
```

`audit` should report wrong programs such as `return 0` that still satisfy the weak contract.
`repair` strengthens the postcondition so those alternatives are ruled out.

Other useful commands:

```sh
specaudit check examples/absolute.json --human
specaudit consistency examples/absolute.json --human
specaudit consistency --case-id absolute-2
```

You can also use `python -m specaudit`. Input files are JSON objects with Python function source and Boolean expressions for `pre` and `post`. Both conditions default to `True`. The postcondition can refer to the function output as `result`.

```json
{
  "source": "def absolute(x: int) -> int:\n    return x if x >= 0 else -x",
  "pre": "True",
  "post": "result >= 0"
}
```

The example accepts an implementation that always returns zero. Its report includes an input where the reference and the alternative disagree, the two outputs, and each added predicate. Each round also records which alternatives the predicate excludes. The final `strengthened_postcondition` can be pasted into a new case and audited again.

### Supported Python

- One function with annotated `int` or `bool` parameters and return type.
- Local assignments, conditional branches, conditional expressions, and value returns.
- `+`, `-`, `*`, floor division, modulo, comparisons (including chains), and Boolean operators.
- Mathematical integers, with Python's signed floor division and modulo. A zero divisor or missing return on a reachable legal path raises a reference failure with a counterexample. Precondition expressions must be defined on all inputs. Postconditions must be defined and true on legal inputs.

The translator uses Python's AST and symbolic path conditions. Calls, imports, loops, recursion, side effects, floats, implicit Boolean/integer coercion, and machine-integer overflow are outside the supported language.

## How search works

The first solver check on the reference asks for a legal input that violates the contract. Given a valid reference, the learner enumerates programs bottom-up, borrowing the ordered size partitions and learner/verifier pattern from Assignment 3 MiniSyGuS. A valid alternative satisfies the postcondition on every legal input and produces a different output on at least one. Search modes share the same program grammar and bounds.

| Mode | Candidate handling |
| --- | --- |
| `baseline` | Enumerate and check candidates with Z3. |
| `cegis` | Reuse failed inputs to reject candidates before calling Z3. |
| `extended` | Reuse counterexamples, normalize equivalent terms using Z3 simplification, and prove semantic equivalence of remaining witnesses under the precondition. |

Program terms are integer/Boolean expressions over inputs and literal terminals. They include integer addition, subtraction and multiplication, integer comparisons, Boolean operators, and conditional expressions. The default integer terminals are `-1`, `0`, `1`, and `2`. Use `--constant` to add terminals. The translator supports a wider language than this synthesis grammar.

The separate repair grammar compares `result` with integer expressions or Boolean conditions. It combines these relations with negation, conjunction, disjunction, and input-guarded implications. The search tests small predicates first and prefers the predicate that eliminates the most current alternatives. Every added condition has a Z3 proof that it holds for the reference throughout the precondition. The algorithm re-audits after each addition.

`exhausted` means a complete audit of the bounded program grammar. Check its witness list to see what it found. `bounded_complete` means the final repair audit found no alternative in that bounded grammar. `no_repair` means the bounded predicate grammar yielded no useful repair for the current witnesses. Witness, term, predicate, round, call, and time limits, and Z3's `unknown`, have their own statuses. An interrupted run may still contain verified witnesses and repairs. No result establishes completeness for arbitrary Python.

### Check output uniqueness

`specaudit check` validates the reference implementation, then asks Z3
whether the contract allows a different output for any legal input.
The check does not depend on a program grammar or an expression size bound.

- `unique` means the contract permits only the reference output for every legal input.
- `non_unique` includes a legal input, the reference output, and a different output
  that the contract permits.
- `invalid_reference` reports a reference validation failure.
- `solver_unknown` and `time_limit` mean the check was inconclusive.

The `extended_repair` benchmark reports output uniqueness before and after repair.
Its summary counts each status for the original and strengthened contracts.

### Consistency checks

`specaudit consistency` runs independent checks that go beyond a single verifier
acceptance or bounded CEGIS run:

- `positive_tests`: the postcondition must accept reference outputs on held-out tests
- `mutant_rejection`: incorrect variants that differ from the reference must not be admitted
- `pin_down`: output uniqueness plus absence of bounded grammar witnesses
- `staging`: freeze the precondition and reject trivial posts such as `True`

Use a JSON case file, or `--case-id` to pull tests and mutants from the bundled corpus.
Optional `--frozen-pre`, `--proposed-pre`, and `--proposed-post` stage-check an LLM-proposed
contract without allowing a silent precondition change. The `extended_repair` benchmark
records consistency for the original and strengthened contracts.

## Evaluation

```sh
specaudit cases
specaudit benchmark > benchmark.json
specaudit benchmark --case absolute-2 --case shipping_fee-2 --program-size 6 --timeout 8
```

The 48 fixed contracts cover 8 mathematical cases, 24 manually weakened cases, and 16 practical specifications drafted by Codex. The practical functions cover shipping, pricing, input validation, permissions, inventory, and other simple business rules. Each family comes with held-out incorrect implementations and independently specified input/output tests.

The benchmark runs baseline, CEGIS, extended audit, and extended repair. The audit-only row isolates semantic pruning from the cost of repair. The report includes timings, generated terms, examined candidates, Z3 calls, independent checks of witness correctness and each strengthened contract, predicate sizes, and repair rates. For held-out checks it excludes mutants that are behaviorally equivalent to any witness seen during that repair run. The benchmark defaults to program size 3 and predicate size 7 so it can run quickly. Increase the bounds to explore larger expressions.

One run of the default suite with Z3 5.3.3 rechecked all 423 reported witnesses and all 34 repairs successfully. CEGIS reduced audit solver calls from 1,415 to 366 on that run. Extended repair found at least one verified condition in 29 of the 37 cases with witnesses and achieved bounded exhaustion after repair in 21 of those cases. Of 85 held-out mutants checked, 10 newly failed the strengthened contract. Solver timeouts and runtime can vary by machine.

### LLM experiments

```sh
specaudit llm-spec-prompts > spec-prompts.json
specaudit benchmark --llm-specs model-contracts.json
specaudit llm-code-prompts --case total-2 > paired-prompts.json
specaudit llm-score examples/llm-samples.json
```

Use the specification prompts with your chosen model. Collect its JSON responses as an array of objects with `id`, `pre`, and `post`. The supplied precondition is fixed for comparison. The resulting external cases are available to `benchmark` and `llm-code-prompts` with IDs such as `shipping_fee-external`.

The paired implementation prompts share a signature and precondition and vary the postcondition. They omit the reference body and hidden tests. Submit both prompts to the same model for each trial, then collect its responses as a JSON array with `case_id`, `variant` (`original` or `repaired`), `model`, `source`, and optional integer `sample`. `llm-score` symbolically evaluates the generated functions on independent expected outputs and reports per-test and paired results. Pass the same `--llm-specs` file to the prompt and scoring commands when using external cases. The bundled pair demonstrates the pipeline. It is a fixture, so comparative model results require fresh, paired responses.
