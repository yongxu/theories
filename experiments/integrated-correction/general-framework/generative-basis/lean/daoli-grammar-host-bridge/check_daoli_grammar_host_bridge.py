#!/usr/bin/env python3
"""Verify the Std-3 Mathlib `DaoliGrammarHostBridge` module (Row LU1, `-B -O`-safe)."""
from __future__ import annotations

import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "DaoliGrammarHostBridge"
RECEIPT = HERE / "daoli-grammar-host-bridge-verification.json"
RETAINED = HERE / "daoli-grammar-host-bridge-checks"


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=(
            "Standard-axiom Mathlib offload bridge for DaoliGrammar (`OperationalSpace.RealScale`, "
            "`FiniteProbKrylov`, `KolmogorovCodes`) with Firewall 2 preservation (`ParamIndep`)."
        ),
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer="bridges-domain",
        package="BecomingBridges",
        required_declarations=(
            "HostBridge.realValueBase_to_kernel_eq",
            "HostBridge.pushforward_satisfies_cgg_vdpi",
            "HostBridge.kolmogorov_universal_in_cgg_fiber",
            "HostBridge.discharge_finite_prob_krylov",
            "HostBridge.host_bridge_preserves_firewall2",
        ),
        strict_env_audit=True,
        allow_unreceipted_deps=True,
    )
    receipt = json.loads(RECEIPT.read_text(encoding="utf-8"))
    mc.require(receipt.get("status") == "passed", "DaoliGrammarHostBridge receipt did not pass")
    receipt["python_optimize"] = True
    RECEIPT.write_text(json.dumps(receipt, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(json.dumps({"status": receipt["status"], "bridge_module": receipt.get("bridge_module")}))


if __name__ == "__main__":
    main()
