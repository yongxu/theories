#!/usr/bin/env python3
"""Deterministic differential fuzz & parity harness for XingDescCheck (and optional XingNbeCheck).

Pure Python 3.11+ stdlib only, `python3 -B -O` safe, zero floats, zero bare asserts,
zero hardcoded host paths.

Features:
1. Deterministic seed-reproducible adversarial vector generator (`schema: "xing-nbe-diff-fuzz/v1"`)
   covering four high-risk divergence surfaces:
   - `pi_eta`: type-directed Pi-eta (Lam vs Neu, matching & mismatched domains, nested Pi, beta-redexes)
   - `level_imax`: imax-RHS split-param boundaries (k = 1, 4, 11, 12, 13 vs maxSplitParams = 12),
     plus algebraic identities (max u v = max v u, imax u 0 = 0, imax 0 u = u, succ monotonicity)
   - `let_opacity_fix`: Let/zeta reduction, Hidden opacity, Posited opacity, Fix-under-YUN vs Fix-under-LI
   - `beta_iota_negative`: beta + iota reduction on Nat / Bool / Eq and negative ill-typed adversarial terms
2. Live Lean 4 execution mode (default): runs a generated temp script via
   `cd formal && ./lakew env lean --run <tmp.lean>` against `Dao.Core.WenSemantics.XingDescCheck`
   (`dCheckFuel`, `dConvFuel`, `levelEqDec`, `levelLeqDec`), cleaning up temp files on exit.
3. Optional `--with-nbe`: when `Dao.Core.WenSemantics.XingNbeCheck` exists, also imports and
   cross-checks its evaluator/checker; fails closed cleanly (exit 2) when the module is absent.
4. Optional `--with-rust`: reuses `wen/scripts/check_xing_desc_gen2_parity.py`
   (`run_rust_gen2_probe` + `evaluate_parity`) to cross-check live Rust
   `daoli-wen-li` and `daoli-kernel-v2` verdicts against `XingDescCheck` on the
   Gen-2 vector suite, failing closed on unexpected mismatches or missing probe.
5. Optional `--verify-existing-parity-report`: read-only verification of
   `wen/spec/xing_gen2_parity_report.json` (schema, required keys, zero `unexpected_mismatches`,
   pinned `DOCUMENTED_DIVERGENCES`) with zero Cargo invocations.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parents[2]
FORMAL_DIR = REPO_ROOT / "formal"
DEFAULT_GEN2_REPORT_REL = Path("wen") / "spec" / "xing_gen2_parity_report.json"
NBE_MODULE_REL = Path("formal") / "Dao" / "Core" / "WenSemantics" / "XingNbeCheck.lean"
NBE_MODULE_NAME = "Dao.Core.WenSemantics.XingNbeCheck"

SCHEMA_VERSION = "xing-nbe-diff-fuzz/v1"
LEAN_VERDICTS_SCHEMA = "xing-nbe-diff-fuzz-lean-verdicts/v1"
GEN2_PARITY_REPORT_SCHEMA = "xing-gen2-parity-report/v1"
GEN2_VECTORS_SCHEMA = "xing-gen2-vectors/v1"

DEFAULT_SEED = 20261227
DEFAULT_COUNT = 64
DEFAULT_FUEL = 32
MAX_SPLIT_PARAMS_LEAN = 12

CATEGORIES: tuple[str, ...] = (
    "pi_eta",
    "level_imax",
    "let_opacity_fix",
    "beta_iota_negative",
)

# Wall mask bits matching Dao.Core.WenSemantics.XingUnifiedMeta.wallMaskToBits
WALL_LI = 0
WALL_YAN = 1
WALL_YUAN = 2
WALL_WEN = 4
WALL_YUN = 8

# Canonical inductive tags matching Dao.Core.WenSemantics.XingDesc.wenCoreDescEnv
TAG_FALSE = 0
TAG_EQ = 2
TAG_BOOL = 3
TAG_NAT = 4

# Canonical fuzz signature constant IDs (constructed in the Lean runner)
CONST_HIDDEN_ID = 0        # hidden: Pi (Sort 0) (Sort 0) := lam (Sort 0) (var 0), wall = LI
CONST_POSITED_PROP = 1     # posited: Sort 0 (def = none), wall = YAN
CONST_SHOWN_ID = 2         # shown: Pi (Sort 0) (Sort 0) := lam (Sort 0) (var 0), wall = LI
CONST_HIDDEN_NAT = 3       # hidden: Nat := Nat.zero, wall = LI
CONST_POSITED_NAT_FN = 4   # posited: Pi Nat Nat (def = none), wall = YUAN
CONST_POSITED_BOOL = 5     # posited: Bool (def = none), wall = YAN
CONST_SHOWN_NAT_SUCC = 6   # shown: Pi Nat Nat := lam Nat (Nat.succ (var 0)), wall = LI

# Known divergences pinned for the diff-fuzz suite itself
DIFF_FUZZ_DOCUMENTED_DIVERGENCES: dict[str, dict[str, object]] = {
    "DIV-GEN2-LEVEL-SPLIT-12-VS-32": {
        "expected_lean": False,
        "expected_nbe": False,
        "root_cause": (
            "XingDescCheck.maxSplitParams = 12 fails closed above 12 distinct imax-RHS "
            "universe parameters (returning false, which does not prove semantic inequality), "
            "whereas Rust daoli-wen-li/src/level.rs allows up to 32 split parameters."
        ),
    },
    "DIV-GEN2-ETA-TYPED-VS-UNTYPED-NBE": {
        "expected_lean": False,
        "expected_nbe": True,
        "root_cause": (
            "XingDescCheck.dConvFuel performs type-directed Pi-eta at the expected domain "
            "and rejects mismatched lambda domains. XingNbeCheck.nbeConvFuel checks domain "
            "conversion on symmetric Lam/Lam η (mirroring nbe.rs) but ignores the lambda domain "
            "annotation on Lam/Neu and Neu/Lam η (sound only after full type checking)."
        ),
    },
}

# Pinned 3-way verdicts for read-only validation of wen/spec/xing_gen2_parity_report.json
GEN2_DOCUMENTED_DIVERGENCES: dict[str, dict[str, object]] = {
    "univ_level_split_13_params_divergence": {
        "divergence_id": "DIV-GEN2-LEVEL-SPLIT-12-VS-32",
        "expected_lean": False,
        "expected_rust_wen_li": True,
        "expected_rust_kernel_v2": True,
    },
    "eta_untyped_nbe_wrong_dom_divergence": {
        "divergence_id": "DIV-GEN2-ETA-TYPED-VS-UNTYPED-NBE",
        "expected_lean": False,
        "expected_rust_wen_li": True,
        "expected_rust_kernel_v2": True,
    },
    "hidden_inductive_body_boundary": {
        "divergence_id": "DIV-GEN2-BODY-HIDDEN-IND",
        "expected_lean": False,
        "expected_rust_wen_li": True,
        "expected_rust_kernel_v2": True,
    },
}

REQUIRED_GEN2_REPORT_KEYS: tuple[str, ...] = (
    "schema",
    "vectors_schema",
    "lean_module",
    "rust_crates",
    "vectors_sha256",
    "total_vectors",
    "parity_agree",
    "documented_divergences",
    "unexpected_mismatches",
    "categories",
    "mismatch_details",
    "vectors",
)


# ---------------------------------------------------------------------------
# AST constructors (pure JSON-serializable dicts, zero floats)
# ---------------------------------------------------------------------------

def lvl_zero() -> dict[str, object]:
    return {"k": "zero"}


def lvl_param(i: int) -> dict[str, object]:
    return {"k": "param", "i": i}


def lvl_succ(a: dict[str, object]) -> dict[str, object]:
    return {"k": "succ", "a": a}


def lvl_max(a: dict[str, object], b: dict[str, object]) -> dict[str, object]:
    return {"k": "max", "a": a, "b": b}


def lvl_imax(a: dict[str, object], b: dict[str, object]) -> dict[str, object]:
    return {"k": "imax", "a": a, "b": b}


def lvl_nat(n: int) -> dict[str, object]:
    cur = lvl_zero()
    for _ in range(n):
        cur = lvl_succ(cur)
    return cur


def tm_var(i: int) -> dict[str, object]:
    return {"k": "var", "i": i}


def tm_sort(l: dict[str, object]) -> dict[str, object]:
    return {"k": "sort", "l": l}


def tm_const(cid: int, lvls: list[dict[str, object]] | None = None) -> dict[str, object]:
    return {"k": "const", "id": cid, "lvls": lvls or []}


def tm_ind(tag: int, lvls: list[dict[str, object]] | None = None) -> dict[str, object]:
    return {"k": "ind", "tag": tag, "lvls": lvls or []}


def tm_pi(dom: dict[str, object], cod: dict[str, object]) -> dict[str, object]:
    return {"k": "pi", "dom": dom, "cod": cod}


def tm_lam(dom: dict[str, object], body: dict[str, object]) -> dict[str, object]:
    return {"k": "lam", "dom": dom, "body": body}


def tm_app(fn: dict[str, object], arg: dict[str, object]) -> dict[str, object]:
    return {"k": "app", "fun": fn, "arg": arg}


def tm_apps(fn: dict[str, object], args: list[dict[str, object]]) -> dict[str, object]:
    cur = fn
    for arg in args:
        cur = tm_app(cur, arg)
    return cur


def tm_let(ty: dict[str, object], val: dict[str, object], body: dict[str, object]) -> dict[str, object]:
    return {"k": "let", "ty": ty, "val": val, "body": body}


def tm_fix(ty: dict[str, object], body: dict[str, object]) -> dict[str, object]:
    return {"k": "fix", "ty": ty, "body": body}


def tm_ctor(tag: int, ci: int, lvls: list[dict[str, object]] | None = None) -> dict[str, object]:
    return {"k": "ctor", "tag": tag, "ci": ci, "lvls": lvls or []}


def tm_rec(tag: int, lvls: list[dict[str, object]] | None = None) -> dict[str, object]:
    return {"k": "rec", "tag": tag, "lvls": lvls or []}


def ctx_bind(ty: dict[str, object]) -> dict[str, object]:
    return {"k": "bind", "ty": ty}


def ctx_defn(ty: dict[str, object], val: dict[str, object]) -> dict[str, object]:
    return {"k": "defn", "ty": ty, "val": val}


# Convenience constructors over wenCoreDescEnv
def tm_bool() -> dict[str, object]:
    return tm_ind(TAG_BOOL)


def tm_bool_false() -> dict[str, object]:
    return tm_ctor(TAG_BOOL, 0)


def tm_bool_true() -> dict[str, object]:
    return tm_ctor(TAG_BOOL, 1)


def tm_nat() -> dict[str, object]:
    return tm_ind(TAG_NAT)


def tm_nat_zero() -> dict[str, object]:
    return tm_ctor(TAG_NAT, 0)


def tm_nat_succ(n: dict[str, object]) -> dict[str, object]:
    return tm_app(tm_ctor(TAG_NAT, 1), n)


def tm_nat_lit(n: int) -> dict[str, object]:
    cur = tm_nat_zero()
    for _ in range(n):
        cur = tm_nat_succ(cur)
    return cur


def tm_eq(u: dict[str, object], ty_a: dict[str, object], lhs: dict[str, object], rhs: dict[str, object]) -> dict[str, object]:
    return tm_apps(tm_ind(TAG_EQ, [u]), [ty_a, lhs, rhs])


def tm_eq_refl(u: dict[str, object], ty_a: dict[str, object], a: dict[str, object]) -> dict[str, object]:
    return tm_apps(tm_ctor(TAG_EQ, 0, [u]), [ty_a, a])


# ---------------------------------------------------------------------------
# Case builders
# ---------------------------------------------------------------------------

def _make_level_eq_case(
    case_id: str,
    lhs: dict[str, object],
    rhs: dict[str, object],
    expected_lean: bool,
    *,
    divergence_id: str | None = None,
) -> dict[str, object]:
    case: dict[str, object] = {
        "id": case_id,
        "category": "level_imax",
        "kind": "level_eq",
        "wall": WALL_LI,
        "ctx": [],
        "expected_lean": expected_lean,
        "payload": {"lhs": lhs, "rhs": rhs},
    }
    if divergence_id is not None:
        case["documented_divergence_id"] = divergence_id
    return case


def _make_level_leq_case(
    case_id: str,
    lhs: dict[str, object],
    rhs: dict[str, object],
    expected_lean: bool,
    *,
    divergence_id: str | None = None,
) -> dict[str, object]:
    case: dict[str, object] = {
        "id": case_id,
        "category": "level_imax",
        "kind": "level_leq",
        "wall": WALL_LI,
        "ctx": [],
        "expected_lean": expected_lean,
        "payload": {"lhs": lhs, "rhs": rhs},
    }
    if divergence_id is not None:
        case["documented_divergence_id"] = divergence_id
    return case


def _make_check_case(
    case_id: str,
    category: str,
    wall: int,
    ctx: list[dict[str, object]],
    term: dict[str, object],
    expected_ty: dict[str, object],
    expected_lean: bool,
    *,
    divergence_id: str | None = None,
) -> dict[str, object]:
    case: dict[str, object] = {
        "id": case_id,
        "category": category,
        "kind": "check",
        "wall": wall,
        "ctx": ctx,
        "expected_lean": expected_lean,
        "payload": {"term": term, "expected_ty": expected_ty},
    }
    if divergence_id is not None:
        case["documented_divergence_id"] = divergence_id
    return case


def _make_conv_case(
    case_id: str,
    category: str,
    wall: int,
    ctx: list[dict[str, object]],
    lhs: dict[str, object],
    rhs: dict[str, object],
    conv_ty: dict[str, object],
    expected_lean: bool,
    *,
    divergence_id: str | None = None,
) -> dict[str, object]:
    case: dict[str, object] = {
        "id": case_id,
        "category": category,
        "kind": "conv",
        "wall": wall,
        "ctx": ctx,
        "expected_lean": expected_lean,
        "payload": {"lhs": lhs, "rhs": rhs, "conv_ty": conv_ty},
    }
    if divergence_id is not None:
        case["documented_divergence_id"] = divergence_id
    return case


def _max_chain(param_ids: list[int]) -> dict[str, object]:
    cur = lvl_param(param_ids[-1])
    for pid in reversed(param_ids[:-1]):
        cur = lvl_max(lvl_param(pid), cur)
    return cur


def _split_boundary_pair(k: int) -> tuple[dict[str, object], dict[str, object]]:
    """Build syntactically distinct, semantically equal levels with exactly k distinct imax-RHS params."""
    if k == 1:
        return (
            lvl_imax(lvl_zero(), lvl_param(0)),
            lvl_imax(lvl_param(0), lvl_param(0)),
        )
    pids = list(range(k))
    rotated = [pids[-1]] + pids[:-1]
    return (
        lvl_imax(lvl_zero(), _max_chain(pids)),
        lvl_imax(lvl_zero(), _max_chain(rotated)),
    )


def _wrap_beta_id(ty: dict[str, object], body: dict[str, object], depth: int) -> dict[str, object]:
    cur = body
    for _ in range(depth):
        cur = tm_app(tm_lam(ty, tm_var(0)), cur)
    return cur


# ---------------------------------------------------------------------------
# Deterministic adversarial vector pools per category
# ---------------------------------------------------------------------------

def _build_pi_eta_pool(rng: random.Random, extra: int) -> list[dict[str, object]]:
    nat = tm_nat()
    bl = tm_bool()
    nat_to_nat = tm_pi(nat, nat)
    nat_to_nat_to_nat = tm_pi(nat, tm_pi(nat, nat))
    ctx_f = [ctx_bind(nat_to_nat)]
    ctx_g = [ctx_bind(nat_to_nat_to_nat)]
    ctx_h = [ctx_bind(tm_pi(bl, nat))]

    cases: list[dict[str, object]] = [
        _make_conv_case(
            "pi_eta_lam_vs_neu_nat_match",
            "pi_eta",
            WALL_LI,
            ctx_f,
            tm_lam(nat, tm_app(tm_var(1), tm_var(0))),
            tm_var(0),
            nat_to_nat,
            True,
        ),
        _make_conv_case(
            "pi_eta_neu_vs_lam_nat_match",
            "pi_eta",
            WALL_LI,
            ctx_f,
            tm_var(0),
            tm_lam(nat, tm_app(tm_var(1), tm_var(0))),
            nat_to_nat,
            True,
        ),
        _make_conv_case(
            "pi_eta_wrong_dom_bool_vs_nat",
            "pi_eta",
            WALL_LI,
            ctx_f,
            tm_lam(bl, tm_app(tm_var(1), tm_var(0))),
            tm_var(0),
            nat_to_nat,
            False,
            divergence_id="DIV-GEN2-ETA-TYPED-VS-UNTYPED-NBE",
        ),
        _make_conv_case(
            "pi_eta_nested_pi_full_eta",
            "pi_eta",
            WALL_LI,
            ctx_g,
            tm_lam(nat, tm_lam(nat, tm_apps(tm_var(2), [tm_var(1), tm_var(0)]))),
            tm_var(0),
            nat_to_nat_to_nat,
            True,
        ),
        _make_conv_case(
            "pi_eta_nested_pi_partial_eta",
            "pi_eta",
            WALL_LI,
            ctx_g,
            tm_lam(nat, tm_app(tm_var(1), tm_var(0))),
            tm_var(0),
            nat_to_nat_to_nat,
            True,
        ),
        _make_conv_case(
            "pi_eta_beta_redex_under_lam",
            "pi_eta",
            WALL_LI,
            ctx_f,
            tm_lam(nat, tm_app(tm_lam(nat, tm_var(0)), tm_app(tm_var(1), tm_var(0)))),
            tm_var(0),
            nat_to_nat,
            True,
        ),
        _make_conv_case(
            "pi_eta_eq_refl_eta_proof",
            "pi_eta",
            WALL_LI,
            ctx_f,
            tm_eq_refl(lvl_nat(1), nat_to_nat, tm_var(0)),
            tm_eq_refl(lvl_nat(1), nat_to_nat, tm_lam(nat, tm_app(tm_var(1), tm_var(0)))),
            tm_eq(lvl_nat(1), nat_to_nat, tm_var(0), tm_lam(nat, tm_app(tm_var(1), tm_var(0)))),
            True,
        ),
        _make_conv_case(
            "pi_eta_wrong_dom_nested_inner",
            "pi_eta",
            WALL_LI,
            ctx_g,
            tm_lam(nat, tm_lam(bl, tm_apps(tm_var(2), [tm_var(1), tm_var(0)]))),
            tm_var(0),
            nat_to_nat_to_nat,
            False,
            divergence_id="DIV-GEN2-ETA-TYPED-VS-UNTYPED-NBE",
        ),
    ]

    for idx in range(extra):
        variant = rng.randrange(4)
        depth = rng.randint(1, 3)
        if variant == 0:
            # Matching Bool -> Nat eta wrapped with random beta-identity layers
            lhs = tm_lam(bl, _wrap_beta_id(nat, tm_app(tm_var(1), tm_var(0)), depth))
            cases.append(
                _make_conv_case(
                    f"pi_eta_fuzz_{idx}_bool_nat_beta{depth}",
                    "pi_eta",
                    WALL_LI,
                    ctx_h,
                    lhs,
                    tm_var(0),
                    tm_pi(bl, nat),
                    True,
                )
            )
        elif variant == 1:
            # Nested Pi with beta redex on both sides
            lhs = tm_lam(
                nat,
                tm_lam(
                    nat,
                    _wrap_beta_id(nat, tm_apps(tm_var(2), [tm_var(1), tm_var(0)]), depth),
                ),
            )
            rhs = tm_lam(nat, _wrap_beta_id(nat_to_nat, tm_app(tm_var(1), tm_var(0)), 1))
            cases.append(
                _make_conv_case(
                    f"pi_eta_fuzz_{idx}_nested_beta{depth}",
                    "pi_eta",
                    WALL_LI,
                    ctx_g,
                    lhs,
                    rhs,
                    nat_to_nat_to_nat,
                    True,
                )
            )
        elif variant == 2:
            # Negative: mismatched eta body (swapped arg vs constant zero)
            lhs = tm_lam(nat, tm_nat_lit(rng.randint(0, 2)))
            cases.append(
                _make_conv_case(
                    f"pi_eta_fuzz_{idx}_non_eta_const",
                    "pi_eta",
                    WALL_LI,
                    ctx_f,
                    lhs,
                    tm_var(0),
                    nat_to_nat,
                    False,
                )
            )
        else:
            # Mismatched domain negative (Nat vs Bool) with random beta depth
            wrong_lam = tm_lam(bl, _wrap_beta_id(nat, tm_app(tm_var(1), tm_var(0)), depth))
            cases.append(
                _make_conv_case(
                    f"pi_eta_fuzz_{idx}_wrong_dom_beta{depth}",
                    "pi_eta",
                    WALL_LI,
                    ctx_f,
                    wrong_lam,
                    tm_var(0),
                    nat_to_nat,
                    False,
                    divergence_id="DIV-GEN2-ETA-TYPED-VS-UNTYPED-NBE",
                )
            )
    return cases


def _build_level_imax_pool(rng: random.Random, extra: int) -> list[dict[str, object]]:
    u0 = lvl_param(0)
    u1 = lvl_param(1)
    u2 = lvl_param(2)

    cases: list[dict[str, object]] = [
        _make_level_eq_case("level_max_comm_u0_u1", lvl_max(u0, u1), lvl_max(u1, u0), True),
        _make_level_eq_case("level_imax_u_zero", lvl_imax(u0, lvl_zero()), lvl_zero(), True),
        _make_level_eq_case("level_imax_zero_u", lvl_imax(lvl_zero(), u0), u0, True),
        _make_level_eq_case(
            "level_imax_assoc_u0_u1_u2",
            lvl_imax(u0, lvl_imax(u1, u2)),
            lvl_imax(lvl_max(u0, u1), u2),
            True,
        ),
        _make_level_eq_case(
            "level_imax_noncomm_reject",
            lvl_imax(u0, u1),
            lvl_imax(u1, u0),
            False,
        ),
        _make_level_leq_case(
            "level_succ_mono_le",
            lvl_succ(u0),
            lvl_succ(lvl_max(u0, u1)),
            True,
        ),
        _make_level_leq_case(
            "level_succ_not_le_self",
            lvl_succ(u0),
            u0,
            False,
        ),
    ]

    # Exact imax-RHS split-param boundaries: k = 1, 4, 11, 12, 13
    for k in (1, 4, 11, 12, 13):
        lhs, rhs = _split_boundary_pair(k)
        if k <= MAX_SPLIT_PARAMS_LEAN:
            cases.append(_make_level_eq_case(f"level_imax_split_k{k}_accept", lhs, rhs, True))
        else:
            cases.append(
                _make_level_eq_case(
                    f"level_imax_split_k{k}_fail_closed",
                    lhs,
                    rhs,
                    False,
                    divergence_id="DIV-GEN2-LEVEL-SPLIT-12-VS-32",
                )
            )

    for idx in range(extra):
        variant = rng.randrange(5)
        pa = rng.randint(0, 5)
        pb = rng.randint(0, 5)
        if pb == pa:
            pb = (pa + 1) % 6
        shift = rng.randint(1, 4)
        a = lvl_param(pa)
        b = lvl_param(pb)
        if variant == 0:
            # max(succ^s a, max(b, a)) = max(b, succ^s a)
            sa = a
            for _ in range(shift):
                sa = lvl_succ(sa)
            cases.append(
                _make_level_eq_case(
                    f"level_fuzz_{idx}_max_absorb_s{shift}",
                    lvl_max(sa, lvl_max(b, a)),
                    lvl_max(b, sa),
                    True,
                )
            )
        elif variant == 1:
            # imax(a, succ^s b) = max(a, succ^s b)
            sb = b
            for _ in range(shift):
                sb = lvl_succ(sb)
            cases.append(
                _make_level_eq_case(
                    f"level_fuzz_{idx}_imax_succ_s{shift}",
                    lvl_imax(a, sb),
                    lvl_max(a, sb),
                    True,
                )
            )
        elif variant == 2:
            # leq monotonicity under random succ shift
            lhs = a
            rhs = lvl_max(a, b)
            for _ in range(shift):
                lhs = lvl_succ(lhs)
                rhs = lvl_succ(rhs)
            cases.append(
                _make_level_leq_case(
                    f"level_fuzz_{idx}_succ_mono_s{shift}",
                    lhs,
                    rhs,
                    True,
                )
            )
        elif variant == 3:
            # imax(a, 0) <= b always true
            cases.append(
                _make_level_leq_case(
                    f"level_fuzz_{idx}_imax_zero_leq",
                    lvl_imax(lvl_succ(a), lvl_zero()),
                    b,
                    True,
                )
            )
        else:
            # Negative: max(a, b) <= a is false for distinct params
            cases.append(
                _make_level_leq_case(
                    f"level_fuzz_{idx}_max_not_leq_left",
                    lvl_max(a, b),
                    a,
                    False,
                )
            )
    return cases


def _build_let_opacity_fix_pool(rng: random.Random, extra: int) -> list[dict[str, object]]:
    nat = tm_nat()
    bl = tm_bool()
    prop = tm_sort(lvl_zero())
    prop_to_prop = tm_pi(prop, prop)
    nat_to_nat = tm_pi(nat, nat)

    cases: list[dict[str, object]] = [
        # Let / zeta reduction
        _make_conv_case(
            "let_zeta_term_nat_reduce",
            "let_opacity_fix",
            WALL_LI,
            [],
            tm_let(nat, tm_nat_lit(2), tm_nat_succ(tm_var(0))),
            tm_nat_lit(3),
            nat,
            True,
        ),
        _make_conv_case(
            "let_zeta_ctx_defn_reduce",
            "let_opacity_fix",
            WALL_LI,
            [ctx_defn(nat, tm_nat_lit(1))],
            tm_nat_succ(tm_var(0)),
            tm_nat_lit(2),
            nat,
            True,
        ),
        # Hidden opacity
        _make_check_case(
            "hidden_li_const_check_accept",
            "let_opacity_fix",
            WALL_LI,
            [],
            tm_const(CONST_HIDDEN_ID),
            prop_to_prop,
            True,
        ),
        _make_conv_case(
            "hidden_li_const_refuses_unfold",
            "let_opacity_fix",
            WALL_LI,
            [],
            tm_const(CONST_HIDDEN_ID),
            tm_lam(prop, tm_var(0)),
            prop_to_prop,
            False,
        ),
        _make_conv_case(
            "hidden_nat_refuses_unfold_zero",
            "let_opacity_fix",
            WALL_LI,
            [],
            tm_const(CONST_HIDDEN_NAT),
            tm_nat_zero(),
            nat,
            False,
        ),
        # Transparent Shown const DOES unfold
        _make_conv_case(
            "shown_id_const_unfolds",
            "let_opacity_fix",
            WALL_LI,
            [],
            tm_const(CONST_SHOWN_ID),
            tm_lam(prop, tm_var(0)),
            prop_to_prop,
            True,
        ),
        # Posited opacity & wall gating
        _make_check_case(
            "posited_yan_allowed_under_yan",
            "let_opacity_fix",
            WALL_YAN,
            [],
            tm_const(CONST_POSITED_PROP),
            prop,
            True,
        ),
        _make_check_case(
            "posited_yan_rejected_under_li",
            "let_opacity_fix",
            WALL_LI,
            [],
            tm_const(CONST_POSITED_PROP),
            prop,
            False,
        ),
        _make_conv_case(
            "posited_bool_opaque_under_yan",
            "let_opacity_fix",
            WALL_YAN,
            [],
            tm_const(CONST_POSITED_BOOL),
            tm_bool_false(),
            bl,
            False,
        ),
        _make_conv_case(
            "posited_nat_fn_eta_under_yuan",
            "let_opacity_fix",
            WALL_YUAN,
            [],
            tm_const(CONST_POSITED_NAT_FN),
            tm_lam(nat, tm_app(tm_const(CONST_POSITED_NAT_FN), tm_var(0))),
            nat_to_nat,
            True,
        ),
        # Fix under YUN vs LI
        _make_check_case(
            "fix_under_yun_accept",
            "let_opacity_fix",
            WALL_YUN,
            [],
            tm_fix(nat, tm_var(0)),
            nat,
            True,
        ),
        _make_check_case(
            "fix_under_li_reject",
            "let_opacity_fix",
            WALL_LI,
            [],
            tm_fix(nat, tm_var(0)),
            nat,
            False,
        ),
        _make_conv_case(
            "fix_under_yun_remains_opaque",
            "let_opacity_fix",
            WALL_YUN,
            [],
            tm_fix(nat, tm_nat_zero()),
            tm_nat_zero(),
            nat,
            False,
        ),
    ]

    for idx in range(extra):
        variant = rng.randrange(4)
        n = rng.randint(0, 4)
        if variant == 0:
            # Nested let/zeta chain adding n succs
            body = tm_var(0)
            for _ in range(n):
                body = tm_nat_succ(body)
            let_tm = tm_let(nat, tm_nat_lit(1), body)
            cases.append(
                _make_conv_case(
                    f"let_fuzz_{idx}_zeta_chain_n{n}",
                    "let_opacity_fix",
                    WALL_LI,
                    [],
                    let_tm,
                    tm_nat_lit(n + 1),
                    nat,
                    True,
                )
            )
        elif variant == 1:
            # Shown const applied to Nat numeral reduces
            cases.append(
                _make_conv_case(
                    f"let_fuzz_{idx}_shown_succ_n{n}",
                    "let_opacity_fix",
                    WALL_LI,
                    [],
                    tm_app(tm_const(CONST_SHOWN_NAT_SUCC), tm_nat_lit(n)),
                    tm_nat_lit(n + 1),
                    nat,
                    True,
                )
            )
        elif variant == 2:
            # Hidden Nat const never converts to any concrete numeral
            cases.append(
                _make_conv_case(
                    f"let_fuzz_{idx}_hidden_nat_opaque_n{n}",
                    "let_opacity_fix",
                    WALL_LI,
                    [],
                    tm_const(CONST_HIDDEN_NAT),
                    tm_nat_lit(n),
                    nat,
                    False,
                )
            )
        else:
            # Fix under non-YUN wall (LI, YAN, YUAN, WEN) must always fail closed
            non_yun_wall = rng.choice([WALL_LI, WALL_YAN, WALL_YUAN, WALL_WEN])
            cases.append(
                _make_check_case(
                    f"let_fuzz_{idx}_fix_wall{non_yun_wall}_reject",
                    "let_opacity_fix",
                    non_yun_wall,
                    [],
                    tm_fix(nat, tm_nat_lit(n)),
                    nat,
                    False,
                )
            )
    return cases


def _build_bool_not_tm() -> dict[str, object]:
    bl = tm_bool()
    motive = tm_lam(bl, bl)
    return tm_lam(
        bl,
        tm_apps(tm_rec(TAG_BOOL, [lvl_nat(1)]), [motive, tm_bool_true(), tm_bool_false(), tm_var(0)]),
    )


def _build_nat_pred_tm() -> dict[str, object]:
    nat = tm_nat()
    motive = tm_lam(nat, nat)
    m_succ = tm_lam(nat, tm_lam(nat, tm_var(1)))
    return tm_lam(
        nat,
        tm_apps(tm_rec(TAG_NAT, [lvl_nat(1)]), [motive, tm_nat_zero(), m_succ, tm_var(0)]),
    )


def _build_beta_iota_negative_pool(rng: random.Random, extra: int) -> list[dict[str, object]]:
    nat = tm_nat()
    bl = tm_bool()
    prop = tm_sort(lvl_zero())
    bool_not = _build_bool_not_tm()
    nat_pred = _build_nat_pred_tm()

    # Eq.rec iota witness matching XingDescCheck.dConvFuelAcceptsEqSymmIota
    ctx_eq = [ctx_bind(tm_var(0)), ctx_bind(prop)]
    eq_motive = tm_lam(
        tm_var(1),
        tm_lam(
            tm_eq(lvl_zero(), tm_var(2), tm_var(1), tm_var(0)),
            tm_eq(lvl_zero(), tm_var(3), tm_var(1), tm_var(2)),
        ),
    )
    eq_refl_aa = tm_eq_refl(lvl_zero(), tm_var(1), tm_var(0))
    eq_rec_app = tm_apps(
        tm_rec(TAG_EQ, [lvl_zero(), lvl_zero()]),
        [tm_var(1), tm_var(0), eq_motive, eq_refl_aa, tm_var(0), eq_refl_aa],
    )

    cases: list[dict[str, object]] = [
        _make_conv_case(
            "iota_bool_not_false",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_app(bool_not, tm_bool_false()),
            tm_bool_true(),
            bl,
            True,
        ),
        _make_conv_case(
            "iota_bool_not_true",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_app(bool_not, tm_bool_true()),
            tm_bool_false(),
            bl,
            True,
        ),
        _make_conv_case(
            "iota_nat_pred_zero",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_app(nat_pred, tm_nat_zero()),
            tm_nat_zero(),
            nat,
            True,
        ),
        _make_conv_case(
            "iota_nat_pred_succ_2",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_app(nat_pred, tm_nat_lit(3)),
            tm_nat_lit(2),
            nat,
            True,
        ),
        _make_conv_case(
            "iota_eq_symm_refl",
            "beta_iota_negative",
            WALL_LI,
            ctx_eq,
            eq_rec_app,
            eq_refl_aa,
            tm_eq(lvl_zero(), tm_var(1), tm_var(0), tm_var(0)),
            True,
        ),
        # Negative ill-typed adversarial terms
        _make_check_case(
            "neg_app_prop_to_prop",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_app(prop, prop),
            prop,
            False,
        ),
        _make_check_case(
            "neg_bool_as_nat",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_bool_true(),
            nat,
            False,
        ),
        _make_check_case(
            "neg_unbound_var",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_var(0),
            nat,
            False,
        ),
        _make_check_case(
            "neg_bad_ctor_level_arity",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_ctor(TAG_NAT, 0, [lvl_zero()]),
            nat,
            False,
        ),
        _make_check_case(
            "neg_let_type_mismatch",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_let(nat, tm_bool_false(), tm_var(0)),
            nat,
            False,
        ),
        _make_check_case(
            "neg_lam_domain_mismatch",
            "beta_iota_negative",
            WALL_LI,
            [],
            tm_lam(bl, tm_var(0)),
            tm_pi(nat, nat),
            False,
        ),
        _make_check_case(
            "neg_unknown_const_id",
            "beta_iota_negative",
            WALL_YUN,
            [],
            tm_const(99),
            nat,
            False,
        ),
    ]

    for idx in range(extra):
        variant = rng.randrange(4)
        n = rng.randint(1, 5)
        if variant == 0:
            # Nat.pred (succ^n 0) == succ^(n-1) 0 wrapped in beta redex
            lhs = _wrap_beta_id(nat, tm_app(nat_pred, tm_nat_lit(n)), rng.randint(1, 2))
            cases.append(
                _make_conv_case(
                    f"iota_fuzz_{idx}_nat_pred_n{n}",
                    "beta_iota_negative",
                    WALL_LI,
                    [],
                    lhs,
                    tm_nat_lit(n - 1),
                    nat,
                    True,
                )
            )
        elif variant == 1:
            # Bool double negation reduces to original literal
            lit = tm_bool_true() if (rng.randint(0, 1) == 1) else tm_bool_false()
            cases.append(
                _make_conv_case(
                    f"iota_fuzz_{idx}_bool_not_not",
                    "beta_iota_negative",
                    WALL_LI,
                    [],
                    tm_app(bool_not, tm_app(bool_not, lit)),
                    lit,
                    bl,
                    True,
                )
            )
        elif variant == 2:
            # Negative: succ^n 0 != succ^(n-1) 0
            cases.append(
                _make_conv_case(
                    f"neg_fuzz_{idx}_nat_neq_n{n}",
                    "beta_iota_negative",
                    WALL_LI,
                    [],
                    tm_nat_lit(n),
                    tm_nat_lit(n - 1),
                    nat,
                    False,
                )
            )
        else:
            # Negative: out-of-range unbound var index
            bad_idx = rng.randint(0, 7)
            cases.append(
                _make_check_case(
                    f"neg_fuzz_{idx}_unbound_v{bad_idx}",
                    "beta_iota_negative",
                    WALL_LI,
                    [],
                    tm_var(bad_idx),
                    nat,
                    False,
                )
            )
    return cases


def generate_vectors(seed: int = DEFAULT_SEED, count: int = DEFAULT_COUNT, fuel: int = DEFAULT_FUEL) -> dict[str, object]:
    """Generate a deterministic seed-reproducible adversarial vector suite."""
    if count < 4:
        raise ValueError(f"count must be >= 4 to cover all 4 categories, got {count}")
    if fuel < 8:
        raise ValueError(f"fuel must be >= 8, got {fuel}")

    rng = random.Random(seed)
    per_cat_target = (count + len(CATEGORIES) - 1) // len(CATEGORIES)
    extra = max(0, per_cat_target)

    pools: dict[str, list[dict[str, object]]] = {
        "pi_eta": _build_pi_eta_pool(rng, extra),
        "level_imax": _build_level_imax_pool(rng, extra),
        "let_opacity_fix": _build_let_opacity_fix_pool(rng, extra),
        "beta_iota_negative": _build_beta_iota_negative_pool(rng, extra),
    }

    # Round-robin pick across the 4 categories so every category is guaranteed balanced coverage
    # while keeping all core boundary anchors in the front of each pool.
    selected: list[dict[str, object]] = []
    idx_map = {c: 0 for c in CATEGORIES}
    while len(selected) < count:
        progressed = False
        for cat in CATEGORIES:
            if len(selected) >= count:
                break
            pos = idx_map[cat]
            pool = pools[cat]
            if pos < len(pool):
                selected.append(pool[pos])
                idx_map[cat] = pos + 1
                progressed = True
        if not progressed:
            break

    return {
        "schema": SCHEMA_VERSION,
        "seed": seed,
        "count": len(selected),
        "fuel": fuel,
        "lean_module": "Dao.Core.WenSemantics.XingDescCheck",
        "cases": selected,
    }


# ---------------------------------------------------------------------------
# Lean 4 live runner generation and execution
# ---------------------------------------------------------------------------

def _build_lean_runner(with_nbe: bool) -> str:
    nbe_import = f"import {NBE_MODULE_NAME}\n" if with_nbe else ""
    nbe_open = f"open {NBE_MODULE_NAME}\n" if with_nbe else ""
    nbe_helper_block = (
        """
private def buildNCtx (fuel : Nat) : List DCtxEntry → NCtx → Option NCtx
  | [], cx => some cx
  | .bind ty :: rest, cx =>
    match nbeEvalFuel fuel cx.env ty with
    | some tv => buildNCtx fuel rest (cx.bind tv)
    | none => none
  | .defn ty val :: rest, cx =>
    match nbeEvalFuel fuel cx.env ty, nbeEvalFuel fuel cx.env val with
    | some tv, some vv => buildNCtx fuel rest (cx.define tv vv)
    | _, _ => none
"""
        if with_nbe
        else ""
    )
    nbe_eval_block = (
        """
  let (nbeAccepted, nbeReason) ←
    match kind with
    | "level_eq" => pure (accepted, "level_eq_shared")
    | "level_leq" => pure (accepted, "level_leq_shared")
    | "check" => do
      let term ← parseDTm (← payload.getObjVal? "term")
      let expTy ← parseDTm (← payload.getObjVal? "expected_ty")
      match buildNCtx fuel ctx.reverse NCtx.empty with
      | none => pure (false, "buildNCtx_failed")
      | some ncx =>
        match nbeSortOfFuel wenCoreDescEnv fuzzSig w fuel ncx expTy, nbeEvalFuel fuel ncx.env expTy with
        | some _, some expTyV =>
          if nbeCheckFuel wenCoreDescEnv fuzzSig w fuel ncx term expTyV then
            pure (true, "nbeCheckFuel_accepted")
          else
            pure (false, "nbeCheckFuel_rejected")
        | none, _ => pure (false, "nbeSortOfFuel_expected_ty_rejected")
        | _, none => pure (false, "nbeEvalFuel_expected_ty_failed")
    | "conv" => do
      let lhs ← parseDTm (← payload.getObjVal? "lhs")
      let rhs ← parseDTm (← payload.getObjVal? "rhs")
      match buildNCtx fuel ctx.reverse NCtx.empty with
      | none => pure (false, "buildNCtx_failed")
      | some ncx =>
        match nbeEvalFuel fuel ncx.env lhs, nbeEvalFuel fuel ncx.env rhs with
        | some lv, some rv =>
          if nbeConvFuel wenCoreDescEnv fuzzSig w fuel ncx.depth lv rv then
            pure (true, "nbeConvFuel_accepted")
          else
            pure (false, "nbeConvFuel_rejected")
        | _, _ => pure (false, "nbeEvalFuel_failed")
    | other => throw s!"unknown vector kind for nbe: {other}"
  pure <| Json.mkObj [
    ("id", Json.str id),
    ("kind", Json.str kind),
    ("accepted", Json.bool accepted),
    ("reason", Json.str reason),
    ("nbe_accepted", Json.bool nbeAccepted),
    ("nbe_reason", Json.str nbeReason)
  ]
"""
        if with_nbe
        else """
  pure <| Json.mkObj [
    ("id", Json.str id),
    ("kind", Json.str kind),
    ("accepted", Json.bool accepted),
    ("reason", Json.str reason)
  ]
"""
    )

    return f"""import Lean
import Dao.Core.WenSemantics.XingDescCheck
{nbe_import}
open Lean
open Dao.Core.WenSemantics.XingUnifiedMeta (XingLevel WallMask)
open Dao.Core.WenSemantics.XingDesc
open Dao.Core.WenSemantics.XingDescCheck
{nbe_open}
{nbe_helper_block}
private def parseNat (j : Json) (field : String) : Except String Nat := do
  let v ← j.getObjVal? field
  v.getNat?

private def parseStr (j : Json) (field : String) : Except String String := do
  let v ← j.getObjVal? field
  v.getStr?

private def parseArr (j : Json) (field : String) : Except String (Array Json) := do
  let v ← j.getObjVal? field
  v.getArr?

private partial def parseLevel (j : Json) : Except String XingLevel := do
  let k ← parseStr j "k"
  match k with
  | "zero" => pure .zero
  | "param" => pure (.param (← parseNat j "i"))
  | "succ" => pure (.succ (← parseLevel (← j.getObjVal? "a")))
  | "max" =>
    pure (.max (← parseLevel (← j.getObjVal? "a")) (← parseLevel (← j.getObjVal? "b")))
  | "imax" =>
    pure (.imax (← parseLevel (← j.getObjVal? "a")) (← parseLevel (← j.getObjVal? "b")))
  | other => throw s!"unknown level tag: {{other}}"

private def parseLevels (j : Json) (field : String) : Except String (List XingLevel) := do
  (← parseArr j field).toList.mapM parseLevel

private partial def parseDTm (j : Json) : Except String DTm := do
  let k ← parseStr j "k"
  match k with
  | "var" => pure (.var (← parseNat j "i"))
  | "sort" => pure (.sort (← parseLevel (← j.getObjVal? "l")))
  | "const" => pure (.const (← parseNat j "id") (← parseLevels j "lvls"))
  | "ind" => pure (.ind (← parseNat j "tag") (← parseLevels j "lvls"))
  | "pi" => pure (.pi (← parseDTm (← j.getObjVal? "dom")) (← parseDTm (← j.getObjVal? "cod")))
  | "lam" => pure (.lam (← parseDTm (← j.getObjVal? "dom")) (← parseDTm (← j.getObjVal? "body")))
  | "app" => pure (.app (← parseDTm (← j.getObjVal? "fun")) (← parseDTm (← j.getObjVal? "arg")))
  | "let" =>
    pure (.letBind
      (← parseDTm (← j.getObjVal? "ty"))
      (← parseDTm (← j.getObjVal? "val"))
      (← parseDTm (← j.getObjVal? "body")))
  | "fix" => pure (.fix (← parseDTm (← j.getObjVal? "ty")) (← parseDTm (← j.getObjVal? "body")))
  | "ctor" =>
    pure (.ctor (← parseNat j "tag") (← parseNat j "ci") (← parseLevels j "lvls"))
  | "rec" => pure (.recTm (← parseNat j "tag") (← parseLevels j "lvls"))
  | other => throw s!"unknown DTm tag: {{other}}"

private def parseCtxEntry (j : Json) : Except String DCtxEntry := do
  let k ← parseStr j "k"
  match k with
  | "bind" => pure (.bind (← parseDTm (← j.getObjVal? "ty")))
  | "defn" =>
    pure (.defn (← parseDTm (← j.getObjVal? "ty")) (← parseDTm (← j.getObjVal? "val")))
  | other => throw s!"unknown ctx entry: {{other}}"

private def wallOfBits (bits : Nat) : WallMask :=
  {{ yan  := (bits &&& 1) != 0
  , yuan := (bits &&& 2) != 0
  , wen  := (bits &&& 4) != 0
  , yun  := (bits &&& 8) != 0 }}

private def natTm : DTm := .ind tagNat []
private def boolTm : DTm := .ind tagBool []
private def propTm : DTm := .sort .zero

private def fuzzSig : DSig where
  arity := fun _ => 0
  tyOf := fun
    | 0 => some (.pi propTm propTm)
    | 1 => some propTm
    | 2 => some (.pi propTm propTm)
    | 3 => some natTm
    | 4 => some (.pi natTm natTm)
    | 5 => some boolTm
    | 6 => some (.pi natTm natTm)
    | _ => none
  defOf := fun
    | 0 => some (.lam propTm (.var 0))
    | 2 => some (.lam propTm (.var 0))
    | 3 => some (.ctor tagNat 0 [])
    | 6 => some (.lam natTm (.app (.ctor tagNat 1 []) (.var 0)))
    | _ => none
  isHidden := fun
    | 0 => true
    | 3 => true
    | _ => false
  wallOf := fun
    | 1 => WallMask.yanBit
    | 4 => WallMask.yuanBit
    | 5 => WallMask.yanBit
    | _ => WallMask.li

private def evalCase (fuel : Nat) (vj : Json) : Except String Json := do
  let id ← parseStr vj "id"
  let kind ← parseStr vj "kind"
  let wallBits ← parseNat vj "wall"
  let w := wallOfBits wallBits
  let ctx ← (← parseArr vj "ctx").toList.mapM parseCtxEntry
  let payload ← vj.getObjVal? "payload"
  let (accepted, reason) ←
    match kind with
    | "level_eq" => do
      let lhs ← parseLevel (← payload.getObjVal? "lhs")
      let rhs ← parseLevel (← payload.getObjVal? "rhs")
      if levelEqDec lhs rhs then
        pure (true, "levelEqDec_true")
      else
        pure (false, "levelEqDec_false")
    | "level_leq" => do
      let lhs ← parseLevel (← payload.getObjVal? "lhs")
      let rhs ← parseLevel (← payload.getObjVal? "rhs")
      if levelLeqDec lhs rhs then
        pure (true, "levelLeqDec_true")
      else
        pure (false, "levelLeqDec_false")
    | "check" => do
      let term ← parseDTm (← payload.getObjVal? "term")
      let expTy ← parseDTm (← payload.getObjVal? "expected_ty")
      match dSortOfFuel wenCoreDescEnv fuzzSig w ctx fuel expTy with
      | none => pure (false, "dSortOfFuel_expected_ty_rejected")
      | some _ =>
        if dCheckFuel wenCoreDescEnv fuzzSig w ctx fuel term expTy then
          pure (true, "dCheckFuel_accepted")
        else
          pure (false, "dCheckFuel_rejected")
    | "conv" => do
      let lhs ← parseDTm (← payload.getObjVal? "lhs")
      let rhs ← parseDTm (← payload.getObjVal? "rhs")
      let convTy ← parseDTm (← payload.getObjVal? "conv_ty")
      if dConvFuel wenCoreDescEnv fuzzSig w ctx fuel lhs rhs convTy then
        pure (true, "dConvFuel_accepted")
      else
        pure (false, "dConvFuel_rejected")
    | other => throw s!"unknown vector kind: {{other}}"
{nbe_eval_block}

def main (args : List String) : IO UInt32 := do
  let path ← match args with
    | [p] => pure p
    | _ =>
      IO.eprintln "usage: diff_fuzz_runner.lean <suite.json>"
      return 2
  let raw ← IO.FS.readFile path
  let doc ← match Json.parse raw with
    | .ok j => pure j
    | .error e =>
      IO.eprintln s!"json parse error: {{e}}"
      return 2
  let result : Except String Json := do
    let fuel ← parseNat doc "fuel"
    let casesArr ← parseArr doc "cases"
    let verdicts ← casesArr.toList.mapM (evalCase fuel)
    pure <| Json.mkObj [
      ("schema", Json.str "{LEAN_VERDICTS_SCHEMA}"),
      ("total", Json.num verdicts.length),
      ("verdicts", Json.arr verdicts.toArray)
    ]
  match result with
  | .ok out =>
    IO.println out.pretty
    return 0
  | .error e =>
    IO.eprintln s!"runner error: {{e}}"
    return 1
"""


def run_lean_diff_fuzz_runner(
    suite: dict[str, object],
    *,
    with_nbe: bool = False,
    repo_root: Path = REPO_ROOT,
) -> dict[str, object]:
    """Execute the generated Lean 4 runner against the suite and clean up temp files."""
    if with_nbe and not (repo_root / NBE_MODULE_REL).is_file():
        raise FileNotFoundError(
            f"--with-nbe requested, but {NBE_MODULE_REL.as_posix()} does not exist yet"
        )
    formal_dir = repo_root / "formal"
    lakew = formal_dir / "lakew"
    if not lakew.is_file():
        raise FileNotFoundError(f"Lean wrapper missing: {lakew}")

    raw_suite = json.dumps(suite, indent=2, ensure_ascii=False) + "\n"
    runner_src = _build_lean_runner(with_nbe=with_nbe)

    with tempfile.TemporaryDirectory(prefix="xing_nbe_diff_fuzz_") as tmpdir:
        tmp = Path(tmpdir)
        suite_path = tmp / "suite.json"
        runner_path = tmp / "diff_fuzz_runner.lean"
        suite_path.write_text(raw_suite, encoding="utf-8")
        runner_path.write_text(runner_src, encoding="utf-8")

        cmd = [str(lakew), "env", "lean", "--run", str(runner_path), str(suite_path)]
        proc = subprocess.run(
            cmd,
            cwd=str(formal_dir),
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Lean diff-fuzz runner failed (rc={proc.returncode}):\n"
                f"stdout={proc.stdout.strip()}\nstderr={proc.stderr.strip()}"
            )
        try:
            verdict_doc = json.loads(proc.stdout)
        except json.JSONDecodeError as exc:
            raise RuntimeError(f"Lean runner emitted invalid JSON: {exc}") from exc
        if not isinstance(verdict_doc, dict) or verdict_doc.get("schema") != LEAN_VERDICTS_SCHEMA:
            raise RuntimeError(
                f"unexpected Lean verdicts schema: {verdict_doc.get('schema') if isinstance(verdict_doc, dict) else type(verdict_doc).__name__}"
            )
        return verdict_doc


# ---------------------------------------------------------------------------
# Verdict classification (strict fail-closed)
# ---------------------------------------------------------------------------

def evaluate_results(
    suite: dict[str, object],
    lean_doc: dict[str, object],
    *,
    with_nbe: bool = False,
) -> dict[str, object]:
    """Classify Lean verdicts against suite expectations; fail closed on malformed data."""
    if not isinstance(lean_doc, dict) or lean_doc.get("schema") != LEAN_VERDICTS_SCHEMA:
        raise ValueError("malformed Lean verdict document: invalid schema")

    raw_verdicts = lean_doc.get("verdicts")
    if not isinstance(raw_verdicts, list):
        raise ValueError("malformed Lean verdict document: 'verdicts' must be a list")

    verdict_map: dict[str, dict[str, object]] = {}
    duplicate_ids: list[str] = []
    for item in raw_verdicts:
        if not isinstance(item, dict) or not isinstance(item.get("id"), str):
            raise ValueError("malformed Lean verdict entry: missing string 'id'")
        if not isinstance(item.get("accepted"), bool):
            raise ValueError(f"malformed Lean verdict entry for {item['id']}: 'accepted' must be bool")
        if with_nbe and not isinstance(item.get("nbe_accepted"), bool):
            raise ValueError(
                f"malformed Lean verdict entry for {item['id']}: 'nbe_accepted' must be bool under --with-nbe"
            )
        vid = str(item["id"])
        if vid in verdict_map:
            duplicate_ids.append(vid)
        verdict_map[vid] = item

    suite_cases = suite.get("cases")
    if not isinstance(suite_cases, list):
        raise ValueError("malformed suite: 'cases' must be a list")

    results: list[dict[str, object]] = []
    category_counts: dict[str, int] = {c: 0 for c in CATEGORIES}
    passed = 0
    documented_divergences = 0
    unexpected_mismatches = len(duplicate_ids)

    seen_ids: set[str] = set()
    for case in suite_cases:
        if not isinstance(case, dict):
            raise ValueError("malformed suite case entry")
        cid = str(case["id"])
        cat = str(case["category"])
        kind = str(case["kind"])
        wall = int(case["wall"])
        expected_lean = case["expected_lean"]
        if not isinstance(expected_lean, bool):
            raise ValueError(f"case {cid}: expected_lean must be bool")
        div_id = case.get("documented_divergence_id")
        seen_ids.add(cid)
        category_counts[cat] = category_counts.get(cat, 0) + 1

        verdict = verdict_map.get(cid)
        if verdict is None:
            unexpected_mismatches += 1
            results.append(
                {
                    "id": cid,
                    "category": cat,
                    "kind": kind,
                    "wall": wall,
                    "expected_lean": expected_lean,
                    "lean_accepted": None,
                    "lean_reason": "missing_verdict",
                    "classification": "UNEXPECTED_MISMATCH",
                    "mismatch_error": "missing Lean verdict for case",
                }
            )
            continue

        lean_ok = bool(verdict["accepted"])
        lean_reason = str(verdict.get("reason", ""))
        entry: dict[str, object] = {
            "id": cid,
            "category": cat,
            "kind": kind,
            "wall": wall,
            "expected_lean": expected_lean,
            "lean_accepted": lean_ok,
            "lean_reason": lean_reason,
        }

        mismatch_reasons: list[str] = []
        if div_id is not None:
            pin = DIFF_FUZZ_DOCUMENTED_DIVERGENCES.get(str(div_id))
            if with_nbe:
                nbe_ok = bool(verdict["nbe_accepted"])
                nbe_reason = str(verdict.get("nbe_reason", ""))
                entry["nbe_accepted"] = nbe_ok
                entry["nbe_reason"] = nbe_reason
            if pin is None:
                mismatch_reasons.append(f"unknown documented_divergence_id: {div_id}")
            else:
                if lean_ok != pin["expected_lean"] or expected_lean != pin["expected_lean"]:
                    mismatch_reasons.append(
                        f"documented divergence {div_id} drifted: expected_lean={pin['expected_lean']}, got {lean_ok}"
                    )
                if with_nbe and bool(verdict["nbe_accepted"]) != pin["expected_nbe"]:
                    mismatch_reasons.append(
                        f"documented divergence {div_id} drifted: expected_nbe={pin['expected_nbe']}, got {bool(verdict['nbe_accepted'])}"
                    )
            if not mismatch_reasons and pin is not None:
                entry["classification"] = "DOCUMENTED_DIVERGENCE"
                entry["divergence_id"] = str(div_id)
                entry["root_cause"] = str(pin["root_cause"])
                documented_divergences += 1
                results.append(entry)
                continue
        else:
            if with_nbe:
                nbe_ok = bool(verdict["nbe_accepted"])
                nbe_reason = str(verdict.get("nbe_reason", ""))
                entry["nbe_accepted"] = nbe_ok
                entry["nbe_reason"] = nbe_reason
                if nbe_ok != lean_ok:
                    mismatch_reasons.append(f"XingNbeCheck ({nbe_ok}) != XingDescCheck ({lean_ok})")
            if lean_ok != expected_lean:
                mismatch_reasons.append(f"expected_lean={expected_lean}, got {lean_ok} ({lean_reason})")

        if mismatch_reasons:
            entry["classification"] = "UNEXPECTED_MISMATCH"
            entry["mismatch_error"] = "; ".join(mismatch_reasons)
            unexpected_mismatches += 1
        else:
            entry["classification"] = "PASS"
            passed += 1
        results.append(entry)

    extra_ids = sorted(set(verdict_map.keys()) - seen_ids)
    if extra_ids:
        unexpected_mismatches += len(extra_ids)

    raw_canonical = json.dumps(suite, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    vectors_sha256 = hashlib.sha256(raw_canonical.encode("utf-8")).hexdigest()

    return {
        "schema": SCHEMA_VERSION,
        "seed": int(suite["seed"]),
        "fuel": int(suite["fuel"]),
        "with_nbe": with_nbe,
        "lean_module": "Dao.Core.WenSemantics.XingDescCheck",
        "nbe_module": NBE_MODULE_NAME if with_nbe else None,
        "vectors_sha256": vectors_sha256,
        "total": len(suite_cases),
        "passed": passed,
        "documented_divergences": documented_divergences,
        "unexpected_mismatches": unexpected_mismatches,
        "category_counts": dict(sorted(category_counts.items())),
        "cases": results,
    }


# ---------------------------------------------------------------------------
# Read-only verifier for existing wen/spec/xing_gen2_parity_report.json
# ---------------------------------------------------------------------------

def verify_existing_parity_report(report_path: Path | None = None) -> dict[str, object]:
    """Read-only schema/divergence check on xing_gen2_parity_report.json (zero Cargo calls)."""
    path = report_path if report_path is not None else (REPO_ROOT / DEFAULT_GEN2_REPORT_REL)
    errors: list[str] = []

    if not path.is_file():
        return {"ok": False, "path": str(path), "errors": [f"report file missing: {path}"]}

    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return {"ok": False, "path": str(path), "errors": [f"failed to parse JSON: {exc}"]}

    if not isinstance(data, dict):
        return {"ok": False, "path": str(path), "errors": ["top-level report must be a JSON object"]}

    for key in REQUIRED_GEN2_REPORT_KEYS:
        if key not in data:
            errors.append(f"missing required key: {key}")

    if data.get("schema") != GEN2_PARITY_REPORT_SCHEMA:
        errors.append(f"unexpected schema: {data.get('schema')} != {GEN2_PARITY_REPORT_SCHEMA}")
    if data.get("vectors_schema") != GEN2_VECTORS_SCHEMA:
        errors.append(
            f"unexpected vectors_schema: {data.get('vectors_schema')} != {GEN2_VECTORS_SCHEMA}"
        )
    if data.get("unexpected_mismatches") != 0:
        errors.append(f"unexpected_mismatches must be 0, got {data.get('unexpected_mismatches')}")
    if data.get("mismatch_details") != []:
        errors.append(f"mismatch_details must be empty, got {data.get('mismatch_details')}")

    vectors = data.get("vectors")
    if not isinstance(vectors, list):
        errors.append("'vectors' must be a list")
        vectors = []

    if data.get("total_vectors") != len(vectors):
        errors.append(
            f"total_vectors ({data.get('total_vectors')}) != len(vectors) ({len(vectors)})"
        )

    vec_by_id: dict[str, dict[str, object]] = {}
    agree_count = 0
    div_count = 0
    for v in vectors:
        if not isinstance(v, dict) or not isinstance(v.get("id"), str):
            errors.append("malformed vector entry in parity report")
            continue
        vid = str(v["id"])
        vec_by_id[vid] = v
        cls = v.get("classification")
        if cls == "PARITY_AGREE":
            agree_count += 1
        elif cls == "DOCUMENTED_DIVERGENCE":
            div_count += 1
        else:
            errors.append(f"vector {vid} has non-passing classification: {cls}")

    if data.get("parity_agree") != agree_count:
        errors.append(f"parity_agree ({data.get('parity_agree')}) != counted ({agree_count})")
    if data.get("documented_divergences") != div_count:
        errors.append(
            f"documented_divergences ({data.get('documented_divergences')}) != counted ({div_count})"
        )

    for pinned_id, spec in sorted(GEN2_DOCUMENTED_DIVERGENCES.items()):
        entry = vec_by_id.get(pinned_id)
        if entry is None:
            errors.append(f"pinned documented divergence missing: {pinned_id}")
            continue
        if entry.get("classification") != "DOCUMENTED_DIVERGENCE":
            errors.append(f"pinned divergence {pinned_id} misclassified as {entry.get('classification')}")
        if entry.get("divergence_id") != spec["divergence_id"]:
            errors.append(
                f"pinned divergence {pinned_id} id drift: {entry.get('divergence_id')} != {spec['divergence_id']}"
            )
        actual = (
            entry.get("lean_accepted"),
            entry.get("rust_wen_li_accepted"),
            entry.get("rust_kernel_v2_accepted"),
        )
        expected = (
            spec["expected_lean"],
            spec["expected_rust_wen_li"],
            spec["expected_rust_kernel_v2"],
        )
        if actual != expected:
            errors.append(f"pinned divergence {pinned_id} verdict tuple drift: {actual} != {expected}")

    return {
        "ok": len(errors) == 0,
        "schema": data.get("schema"),
        "total_vectors": len(vectors),
        "parity_agree": agree_count,
        "documented_divergences": div_count,
        "unexpected_mismatches": data.get("unexpected_mismatches"),
        "errors": errors,
    }


def _load_gen2_parity_module():
    """Load wen/scripts/check_xing_desc_gen2_parity.py without mutating sys.path permanently."""
    parity_path = Path(__file__).resolve().with_name("check_xing_desc_gen2_parity.py")
    if not parity_path.is_file():
        raise FileNotFoundError(f"Gen-2 parity helper missing: {parity_path.name}")
    mod_name = "check_xing_desc_gen2_parity"
    existing = sys.modules.get(mod_name)
    if existing is not None:
        return existing
    spec = importlib.util.spec_from_file_location(mod_name, parity_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load module spec from {parity_path.name}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def run_rust_parity_crosscheck(
    repo_root: Path = REPO_ROOT,
    *,
    parity_mod=None,
) -> dict[str, object]:
    """Run the existing Gen-2 Rust <-> Lean parity helper (daoli-wen-li + daoli-kernel-v2)."""
    mod = parity_mod if parity_mod is not None else _load_gen2_parity_module()
    raw_rust, rust_doc = mod.run_rust_gen2_probe(repo_root=repo_root)
    lean_doc = mod.run_lean_gen2_runner(raw_rust, repo_root=repo_root)
    parity_report = mod.evaluate_parity(raw_rust, rust_doc, lean_doc)
    unexpected = int(parity_report.get("unexpected_mismatches", 0))
    return {
        "ok": unexpected == 0,
        "schema": parity_report.get("schema"),
        "total_vectors": parity_report.get("total_vectors"),
        "parity_agree": parity_report.get("parity_agree"),
        "documented_divergences": parity_report.get("documented_divergences"),
        "unexpected_mismatches": unexpected,
        "mismatch_details": parity_report.get("mismatch_details", []),
    }


def format_json(obj: dict[str, object]) -> str:
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED, help="Deterministic RNG seed")
    parser.add_argument("--count", type=int, default=DEFAULT_COUNT, help="Number of adversarial cases")
    parser.add_argument("--fuel", type=int, default=DEFAULT_FUEL, help="Lean checker fuel budget")
    parser.add_argument(
        "--with-nbe",
        action="store_true",
        help="Also cross-check Dao.Core.WenSemantics.XingNbeCheck (fails closed if absent)",
    )
    parser.add_argument(
        "--with-rust",
        action="store_true",
        help="Also run live Rust parity cross-check via check_xing_desc_gen2_parity.py (daoli-wen-li + daoli-kernel-v2)",
    )
    parser.add_argument(
        "--verify-existing-parity-report",
        action="store_true",
        help="Read-only validation of wen/spec/xing_gen2_parity_report.json (no Lean/Cargo calls)",
    )
    parser.add_argument(
        "--parity-report",
        type=Path,
        default=REPO_ROOT / DEFAULT_GEN2_REPORT_REL,
        help="Path for --verify-existing-parity-report",
    )
    parser.add_argument(
        "--emit-vectors-only",
        action="store_true",
        help="Print generated vector suite JSON without invoking Lean",
    )
    args = parser.parse_args(argv)

    if args.verify_existing_parity_report:
        result = verify_existing_parity_report(args.parity_report)
        sys.stdout.write(format_json(result))
        return 0 if result["ok"] else 1

    try:
        suite = generate_vectors(seed=args.seed, count=args.count, fuel=args.fuel)
    except ValueError as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2

    if args.emit_vectors_only:
        sys.stdout.write(format_json(suite))
        return 0

    try:
        lean_doc = run_lean_diff_fuzz_runner(suite, with_nbe=args.with_nbe, repo_root=REPO_ROOT)
    except FileNotFoundError as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2
    except (RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 1

    try:
        report = evaluate_results(suite, lean_doc, with_nbe=args.with_nbe)
    except ValueError as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 1

    report["with_rust"] = bool(args.with_rust)
    rust_ok = True
    if args.with_rust:
        try:
            rust_res = run_rust_parity_crosscheck(repo_root=REPO_ROOT)
        except FileNotFoundError as exc:
            sys.stderr.write(f"error: {exc}\n")
            return 2
        except (RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
            sys.stderr.write(f"error: {exc}\n")
            return 1
        report["rust_parity"] = rust_res
        rust_ok = bool(rust_res["ok"])

    sys.stdout.write(format_json(report))
    return 0 if (report["unexpected_mismatches"] == 0 and rust_ok) else 1


if __name__ == "__main__":
    sys.exit(main())
