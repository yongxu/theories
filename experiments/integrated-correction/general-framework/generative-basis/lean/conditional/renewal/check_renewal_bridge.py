#!/usr/bin/env python3
"""Check the peripheral RenewalBridge adapter joining Becoming.KeepableStep and RenewalConfigurations (supports `--with-tampers`).

AI-written (Wave U5-C, 24 November 2026), modelled on becoming/check_fallible_inquiry.py.
The Becoming core never imports this bridge, and October's conditional/renewal/check.py and
conditional/renewal/verification.json remain untouched.

Shared module resolution, immutable inherited receipts (matched by module and sha256), cache
keys, declaration scanning, Lean binary resolution (`LEAN`, `elan which lean`, or the default
path), `BECOMING_OUT`, and concurrent step execution (`core.run_graph`, `core.lean_step`,
`core.lean_slot`) come from becoming/check_becoming.py.

Any dependency in the import closure lacking a passed receipt for its current bytes (e.g.
Depletion.lean after the I4c header comment) is compiled from source and axiom-audited directly
alongside RenewalBridge. Compile with Lean 4.29.1; retain exact signatures and every source
declaration's axiom report. Zero axioms are allowed (`ALLOWED_AXIOMS = set()`, Init-only)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parents[1]
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'RenewalBridge'
RECEIPT = HERE / 'renewal-bridge-verification.json'
RETAINED = HERE / 'renewal-bridge-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "RenewalBridge joins Becoming.KeepableStep and October's RenewalConfigurations over the one Process of GenerativeCore with zero Lean axioms (Init-only v4.29.1). It defines the exact field renamings historyRun and runHistory between History law and Run (channelProcess law) with definitional round-trip identities (runHistory_historyRun, historyRun_runHistory), proves renewable_iff_keepable without extra premises, and derives October's renewable_iff_step and renewability_not_generated as cases of keepable_step_iff and not_keepable_run (using dead_stays_dead without deciding liveness), checking statement identity against Generative.Conditional.Renewal by rfl (renewable_iff_step_same, renewability_not_generated_same). No physical identification or ethical appraisal is asserted."


def main(argv: list[str] | None = None) -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=False,
        allowed_axioms=mc.ZERO_AXIOMS,
        layer='L1-L3-constructive',
        package='BecomingConstructive',
        allow_unreceipted_deps=True,
        tampers_file=HERE / 'renewal_bridge_tampers.json',
        argv=argv,
    )


if __name__ == "__main__":
    main()
