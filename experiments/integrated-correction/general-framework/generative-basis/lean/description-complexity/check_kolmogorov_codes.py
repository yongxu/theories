#!/usr/bin/env python3
"""Check the consolidated `KolmogorovCodes` package (`KolmogorovCodes` + `KolmogorovPairing` + `KolmogorovHalting`) via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "KolmogorovCodes"
SUBMODULES = [
    "KolmogorovCodes",
    "KolmogorovPairing",
    "KolmogorovHalting",
]
RECEIPT = HERE / "kolmogorov-codes-verification.json"
RETAINED = HERE / "kolmogorov-codes-checks"

SCOPE = (
    "Mathlib's partial recursive codes, member e the code numbered e by Denumerable, run with fuel by evaln, as a "
    "family of Becoming.DescriptionComplexity: more fuel never changes an answer; member e computes x on w exactly "
    "when x is in the code's eval at w; every member computes a partial recursive function and every partial recursive "
    "function is computed by some member; for every pairing that is primitive recursive and one to one some member is "
    "universal, and the core's pairings word and word' are such (the core's size is primitive recursive), word' with "
    "overhead 2 * size e + 1; the least size K of a description of x under a universal member, a classical definition "
    "by Nat.find, is at most k + o e wherever member e describes x within k bits, so K under a universal member whose "
    "pairing has overhead o is at most K under another universal member U' plus o U'; at most 2^k distinct values "
    "are described within k bits by any member; a member s that on every input n outputs only values x with n < K x "
    "outputs nothing on any n >= 2 * o s + 1, under word from 2 * s + 3 and under word' from 4 * size s + 3. Not "
    "stated: prefix-free complexity, the halting probability, the incompleteness reading for a formal theory, and that "
    "K equals classical plain complexity up to an additive constant. The overhead is counted in the code's Denumerable "
    "number, one measure of a code's size and not a canonical one. "
    "KolmogorovPairing: size is the bit length of a natural number; the length-first pairing word'' is primitive "
    "recursive in its two arguments, giving a universal code U under word'' and Chaitin silence on n with "
    "size(n) + H <= n for H = size(s) + 2 * size(size(s)) + 1 (leaving open the least threshold, and not proving a "
    "bound for prefix-free complexity or an enumerated formal system). "
    "KolmogorovHalting: code e halts on x at some fuel iff its evaluation on x is defined; no code decides halting of "
    "any code U universal under word'', U diverges on word'' (succAfter U) (succAfter U), and no total table chooses "
    "an output on every pair (the file does not compare the core family scheme with Mathlib codes or reduce to/from "
    "Mathlib's fixed-input halting theorem)."
)


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target=TARGET,
        submodules=SUBMODULES,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer="bridges-domain",
        package="BecomingBridges",
        expect_empty_root_barrel=False,
        multi_root=True,
        tampers_file=HERE / "tampers.json",
        argv=argv,
    )


if __name__ == "__main__":
    main()
