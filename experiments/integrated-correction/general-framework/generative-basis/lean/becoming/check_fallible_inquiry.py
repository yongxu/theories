#!/usr/bin/env python3
"""Check the peripheral finite fallible inquiry adapter on the native Becoming spine (supports `--with-tampers`).

The core never imports this adapter. Shared module resolution, immutable inherited
receipts (matched by module and sha256), cache keys, declaration scanning, the Lean binary
(`LEAN`, `elan which lean`, or the default path), `BECOMING_OUT` and the runner of each Lean
step (the cache, the step's lock and the machine's Lean slots) come from check_becoming. Compile
with Lean 4.29.1; retain exact signatures and every source declaration's axiom report.
Only propext and Quot.sound are allowed in this periphery, inherited from the finite
statistical proof. This check does not certify actual weights or universal ontology."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'Becoming.FallibleInquiry'
RECEIPT = HERE / 'fallible-inquiry-verification.json'
RETAINED = HERE / 'fallible-inquiry-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'P104 additionally composes TimedResponse deadline blindness with the existing finite discrimination bound. Under equal initial levels and prefix-local balance, common presence, past-registration response outside a time-indexed source and complete reading, commitment is at most paired error plus timely-route weight. A route decision is explicit for the weighted bound; total blindness gives exact equality without that decision. These added premises do not replace the historical structural or common-residual statements below. Native balanced courses with the same present formations and matching initial registered conditions outside responsive reach, governed outside the varying part by one supplied registration-dependent exchange law. A common reader factors through its complete past registration. Finite commitment is at most two error weights plus responsive-reach weight; quantitative reach uses an explicit decision. The blind case needs no decision and has exact equality. Native witnesses demonstrate a distinct reader receiving a signal and failure when a reachable signal is ignored. Actual target labels, paired weights, complete access and law correspondence are not checked; no full scientific foundation is proved. P94 tests balance by retaining the same native readout while omitting exchange, and composes the existing imbalance-as-relatum construction. The added residual either violates the unchanged response premise or belongs to the varying source. Common residual exchange, possibly nonzero, suffices for beyond-reach registration and answer equality; balance is its zero-residual special case. No least-condition theorem or new generalized quantitative bound is asserted. Full-core necessity is a revisable hypothesis, not a proof premise.'


def main(argv: list[str] | None = None) -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=False,
        allowed_axioms=mc.CONSTRUCTIVE_AXIOMS,
        layer='L1-L3-constructive',
        package='BecomingConstructive',
        tampers_file=HERE / 'fallible_inquiry_tampers.json',
        argv=argv,
    )


if __name__ == "__main__":
    main()
