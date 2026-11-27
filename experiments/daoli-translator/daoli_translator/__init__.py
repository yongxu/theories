"""Cross-domain structural translator & exact-rational diagnostic engine for 道理 / wisdom."""
from .core import CheckOutcome, DiagnosisReport, diagnose_case, verify_lean_anchors
from .cases import CASES, get_case

__all__ = [
    "CASES",
    "CheckOutcome",
    "DiagnosisReport",
    "diagnose_case",
    "get_case",
    "verify_lean_anchors",
]
