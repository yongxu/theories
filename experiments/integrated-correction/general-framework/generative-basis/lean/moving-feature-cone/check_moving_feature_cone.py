#!/usr/bin/env python3
"""Check the Mathlib periphery module `MovingFeatureCone` (`AlignmentReals` + cone bounds, supports --with-tampers).

AI-written (Wave 4 Track B3, 25 November 2026).

`MovingFeatureCone` depends on Mathlib and periphery `AlignmentReals` (under Lean 4.30.0-rc2,
`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`). Every declaration must depend only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorryAx`, `private`, unnamed `instance`s, `lemma`, `class`, `native_decide`, or forbidden market
words in declaration names."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'MovingFeatureCone'
RECEIPT = HERE / 'moving-feature-cone-verification.json'
RETAINED = HERE / 'moving-feature-cone-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'On MovingFeatureCone over Mathlib and AlignmentReals: (1) arbitrary-threshold deterministic 2x2 symmetric cone equivalence eig2x2_cone_tau_iff (wv^2 >= tau*wu^2 <-> 0 <= b-a and tau*(b-a)^2 >= (tau-1)^2*c^2 for any tau >= 1, nonzero top eigenvector, and positive discriminant (b - a)^2 + 4 c^2 > 0, excluding degenerate equal-eigenvalue/identity cases), specializing via eig2x2_latch3_iff_cone to endpoint cone characterization top_cone_iff (3 x^2 <= y^2 <-> (2 / sqrt 3) |c| <= d - a for any unit top eigenpair with a + d < 2 mu, covering both axis cases without dividing by c/x/y); (2) exact finite-dimensional block Schur complement schur_block_reduction, algebraic Woodbury-QR Schur eigenpair reduction schur_woodbury_qr_reduction (for arbitrary finite matrices with supplied inverses; the O(d) per-trial-eigenvalue runtime belongs to the Python tridiagonal LDL evaluator), effective latch-3 cone reduction schur_effective_latch3_iff_cone (explicitly taking the top-root and positive-discriminant premises), and bounded-perturbation stability schur_perturbation_cone_stability; (3) path-decomposition deterministic inclusion fp_sandwich and boundary-strip split intra_boundary_or_osc separating rolling first passage FP from endpoint EP, early passage Early, and late oscillation Intra under monotone drift; and (4) exact bridges to AlignmentReals: feature_delay_headroom / feature_delay_extra_headroom via inertia_lag_headroom_penalty at supplied lag L + tau, feature_delay_linear_fa_collapse via linear_fa_leakage_hysteresis at M_delay := tau (retaining fixed-feature margin and strict shortfall hshort premises, not supplied by the rolling probe), and two-stage rotation-relapse sign flip two_stage_rotation_relapse.'

REQUIRED_DECLARATIONS = (
    'Becoming.MovingFeatureCone.EP',
    'Becoming.MovingFeatureCone.FP',
    'Becoming.MovingFeatureCone.Early',
    'Becoming.MovingFeatureCone.Intra',
    'Becoming.MovingFeatureCone.ep_implies_fp',
    'Becoming.MovingFeatureCone.eig2x2Top',
    'Becoming.MovingFeatureCone.IsEig2x2',
    'Becoming.MovingFeatureCone.eig2x2Top_char_eq',
    'Becoming.MovingFeatureCone.eig2x2Top_ge_diag',
    'Becoming.MovingFeatureCone.eig2x2_cone_tau_iff',
    'Becoming.MovingFeatureCone.eig2x2_latch3_iff_cone',
    'Becoming.MovingFeatureCone.top_cone_iff',
    'Becoming.MovingFeatureCone.schur_block_reduction',
    'Becoming.MovingFeatureCone.schur_woodbury_qr_reduction',
    'Becoming.MovingFeatureCone.schur_effective_latch3_iff_cone',
    'Becoming.MovingFeatureCone.schur_perturbation_cone_stability',
    'Becoming.MovingFeatureCone.fp_sandwich',
    'Becoming.MovingFeatureCone.intra_boundary_or_osc',
    'Becoming.MovingFeatureCone.feature_delay_headroom',
    'Becoming.MovingFeatureCone.feature_delay_extra_headroom',
    'Becoming.MovingFeatureCone.feature_delay_linear_fa_collapse',
    'Becoming.MovingFeatureCone.two_stage_rotation_relapse',
)


def strict_scan(source: str) -> list[dict[str, str]]:
    return mc.strict_scan(source, target=TARGET)


def normalized_legacy_scan(src_text: str) -> dict:
    return mc.normalized_legacy_scan(src_text)


def audit_environment(env_output: str, registry: list[dict[str, str]]) -> dict:
    return mc.audit_environment(env_output, registry, target=TARGET, allowed_axioms=mc.STANDARD_AXIOMS)


def regression_self_test() -> None:
    mc.regression_self_test(target=TARGET)


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='L2-continuous',
        package='BecomingMath',
        required_declarations=REQUIRED_DECLARATIONS,
        strict_env_audit=True,
        tampers_file=HERE / 'tampers.json',
    )


if __name__ == "__main__":
    main()
