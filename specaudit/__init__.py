"""Audit and strengthen specifications for loop-free Python functions."""

from .consistency import analyze_contract
from .engine import Limits, audit, check_output_uniqueness, repair
from .language import InputError, Problem

__all__ = [
    "InputError",
    "Limits",
    "Problem",
    "analyze_contract",
    "audit",
    "check_output_uniqueness",
    "repair",
]
