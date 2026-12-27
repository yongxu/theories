#!/usr/bin/env python3
"""3-way bit-exact differential verification for `daoli_verified_xing.wasm`.

Compares ALL 20 exported functions of the Lean-compiled zero-import, zero-float
WebAssembly 1.0 module (`Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasmBytes`)
across 3 independent engines:

  1. Node/V8 WASM execution (`node --no-maglev`, flat 64 KiB linear-memory ABI);
  2. Strict `#[]` zero-axiom Lean 4 executable specifications
     (`XingUnifiedMeta`, `XingDesc`, `XingDescCheck`, `XingWasmCore`, `XingTypeWasm`)
     via `lean --run`;
  3. Live Rust `daoli-wen-li` / `daoli-wen-referee` (`xing_shared_vectors`) cross-check
     on shared neutral-AST vectors (wall lattice, closedness, Sort/Pi universe typing).

Also exercises adversarial fail-closed boundary cases (malformed/cyclic DAGs,
`u64Max` overflow in `level_eval` & `tm_is_closed`, `> 12` `imax`-RHS split params,
depth `> 32`, generated level nodes `> 128`, invalid flags/body-kind, forward const
refs, caller-region memory preservation).

Pure Python 3 standard library only. `python3 -B -O` safe (zero bare `assert`s,
zero floats, zero host-path leaks in JSON output).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Sequence


REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import emit_verified_xing_wasm as emitter  # noqa: E402


U64_MAX = (1 << 64) - 1
HOST_MJS_PATH = REPO_ROOT / "wen" / "runtime" / "daoli_host.mjs"
IN_SLOT_SH = REPO_ROOT / "formal" / "scripts" / "in_slot.sh"


# ------------------------------------------------------------------ DAG builders


class LevelDagBuilder:
    """Topological `LevelNode` DAG builder (`tag`: 0=zero, 1=param, 2=succ, 3=max, 4=imax)."""

    def __init__(self) -> None:
        self.nodes: list[tuple[int, int, int]] = []

    def add(self, tag: int, a: int = 0, b: int = 0) -> int:
        idx = len(self.nodes)
        self.nodes.append((str(int(tag)), str(int(a)), str(int(b))))
        return idx

    def zero(self) -> int:
        return self.add(0, 0, 0)

    def param(self, p: int) -> int:
        return self.add(1, p, 0)

    def succ(self, a: int) -> int:
        return self.add(2, a, 0)

    def max_(self, a: int, b: int) -> int:
        return self.add(3, a, b)

    def imax(self, a: int, b: int) -> int:
        return self.add(4, a, b)


class TmDagBuilder:
    """Topological `TmNode` DAG builder (11 `DTm` tags 0..10)."""

    def __init__(self) -> None:
        self.nodes: list[tuple[int, int, int, int]] = []

    def add(self, tag: int, a: int = 0, b: int = 0, c: int = 0) -> int:
        idx = len(self.nodes)
        self.nodes.append((str(int(tag)), str(int(a)), str(int(b)), str(int(c))))
        return idx

    def var(self, idx: int) -> int:
        return self.add(0, idx, 0, 0)

    def sort(self, lvl_idx: int) -> int:
        return self.add(1, lvl_idx, 0, 0)

    def const(self, cid: int) -> int:
        return self.add(2, cid, 0, 0)

    def ind(self, tag: int) -> int:
        return self.add(3, tag, 0, 0)

    def pi(self, dom: int, cod: int) -> int:
        return self.add(4, dom, cod, 0)

    def lam(self, dom: int, body: int) -> int:
        return self.add(5, dom, body, 0)

    def app(self, fun: int, arg: int) -> int:
        return self.add(6, fun, arg, 0)

    def let_(self, ty: int, val: int, body: int) -> int:
        return self.add(7, ty, val, body)

    def fix(self, ty: int, body: int) -> int:
        return self.add(8, ty, body, 0)

    def ctor(self, tag: int, ci: int) -> int:
        return self.add(9, tag, ci, 0)

    def rec(self, tag: int) -> int:
        return self.add(10, tag, 0, 0)


# ------------------------------------------------------------------ Vector suite


def build_test_batch() -> dict[str, Any]:
    """Build deterministic vector batch covering all 20 exports + adversarial fail-closed probes."""
    batch: dict[str, Any] = {
        "wall_valid": [],
        "wall_is_pure_li": [],
        "wall_allows_fix": [],
        "wall_join": [],
        "wall_le": [],
        "wall_contains": [],
        "wall_item_admit_ok": [],
        "validate_level_dag": [],
        "level_eval": [],
        "level_can_be_zero": [],
        "level_leq_dec": [],
        "level_eq_dec": [],
        "level_is_always_zero": [],
        "validate_tm_dag": [],
        "tm_wall_of": [],
        "tm_wall_ok": [],
        "tm_is_closed": [],
        "tm_prescan_item": [],
        "xing_check_prop_type": [],
        "xing_check_sort_eq": [],
    }

    # --- Layer 1: Epistemic 4-bit Wall Lattice (exhaustive valid + invalid probes)
    wall_vals = list(range(16)) + [16, 17, 31, 255, U64_MAX]
    for w in wall_vals:
        batch["wall_valid"].append({"raw": str(w)})
        batch["wall_is_pure_li"].append({"a": str(w)})
        batch["wall_allows_fix"].append({"w": str(w)})

    for a in range(16):
        for b in range(16):
            batch["wall_join"].append({"a": str(a), "b": str(b)})
            batch["wall_le"].append({"a": str(a), "b": str(b)})
            batch["wall_contains"].append({"a": str(a), "bit": str(b)})
    for a, b in [(16, 0), (255, 1), (U64_MAX, 8), (8, U64_MAX)]:
        batch["wall_join"].append({"a": str(a), "b": str(b)})
        batch["wall_le"].append({"a": str(a), "b": str(b)})
        batch["wall_contains"].append({"a": str(a), "bit": str(b)})

    for w in range(16):
        for role in (0, 1):
            for bk in (0, 1, 2):
                for hf in (0, 1):
                    batch["wall_item_admit_ok"].append(
                        {"wall": str(w), "role": str(role), "bk": str(bk), "hf": str(hf)}
                    )
    for w, role, bk, hf in [
        (16, 0, 0, 0),
        (0, 2, 0, 0),
        (0, 0, 3, 0),
        (8, 0, 0, 2),
        (U64_MAX, 0, 0, 0),
    ]:
        batch["wall_item_admit_ok"].append(
            {"wall": str(w), "role": str(role), "bk": str(bk), "hf": str(hf)}
        )

    # --- Layer 2: Universe-Level DAG Algebra
    # 2A. validate_level_dag (valid + malformed)
    lb_ok = LevelDagBuilder()
    z = lb_ok.zero()
    u = lb_ok.param(0)
    v = lb_ok.param(1)
    su = lb_ok.succ(u)
    mx = lb_ok.max_(su, v)
    im = lb_ok.imax(mx, v)
    batch["validate_level_dag"].append({"id": "valid_5ops", "nodes": lb_ok.nodes})
    batch["validate_level_dag"].append({"id": "empty_dag", "nodes": []})
    batch["validate_level_dag"].append({"id": "bad_tag_5", "nodes": [(5, 0, 0)]})
    batch["validate_level_dag"].append({"id": "bad_param_16", "nodes": [(1, 16, 0)]})
    batch["validate_level_dag"].append({"id": "self_loop_succ", "nodes": [(2, 0, 0)]})
    batch["validate_level_dag"].append({"id": "forward_edge_max", "nodes": [(0, 0, 0), (3, 0, 2), (0, 0, 0)]})
    batch["validate_level_dag"].append({"id": "forward_edge_imax", "nodes": [(0, 0, 0), (4, 1, 0)]})
    batch["validate_level_dag"].append({"id": "too_many_129", "nodes": [(0, 0, 0)] * 129})

    # 2B. level_eval
    env_zero = [0] * 16
    env_sample = [3, 5, 0, 7, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    env_overflow = [U64_MAX] + [0] * 15
    for idx_name, r_idx, env_arr in [
        ("zero", z, env_sample),
        ("param_u", u, env_sample),
        ("succ_u", su, env_sample),
        ("max_su_v", mx, env_sample),
        ("imax_nonzero", im, env_sample),
        ("imax_zero_rhs", im, env_zero),
        ("overflow_u64max", su, env_overflow),
        ("root_oob", 99, env_sample),
    ]:
        batch["level_eval"].append(
            {
                "id": idx_name,
                "nodes": lb_ok.nodes,
                "root": r_idx,
                "env": [str(x) for x in env_arr],
            }
        )
    batch["level_eval"].append(
        {"id": "malformed_dag", "nodes": [(5, 0, 0)], "root": 0, "env": [str(x) for x in env_zero]}
    )

    # 2C. level_can_be_zero
    lb_cbz = LevelDagBuilder()
    c_z = lb_cbz.zero()
    c_u = lb_cbz.param(0)
    c_v = lb_cbz.param(1)
    c_1 = lb_cbz.succ(c_z)
    c_su = lb_cbz.succ(c_u)
    c_mx_u1 = lb_cbz.max_(c_u, c_1)
    c_mx_uv = lb_cbz.max_(c_u, c_v)
    c_im_uv = lb_cbz.imax(c_u, c_v)
    c_im_su_v = lb_cbz.imax(c_su, c_v)
    c_im_u_sv = lb_cbz.imax(c_u, lb_cbz.succ(c_v))
    for name, r in [
        ("zero", c_z),
        ("param_u", c_u),
        ("one", c_1),
        ("succ_u", c_su),
        ("max_u_1", c_mx_u1),
        ("max_u_v", c_mx_uv),
        ("imax_u_v", c_im_uv),
        ("imax_su_v", c_im_su_v),
        ("imax_u_sv", c_im_u_sv),
        ("root_oob", 50),
    ]:
        batch["level_can_be_zero"].append({"id": name, "nodes": lb_cbz.nodes, "root": r})

    # 2D. level_leq_dec, level_eq_dec, level_is_always_zero (rich algebra + split cap)
    lb_alg = LevelDagBuilder()
    a0 = lb_alg.zero()
    a1 = lb_alg.succ(a0)
    a2 = lb_alg.succ(a1)
    pu = lb_alg.param(0)
    pv = lb_alg.param(1)
    pw = lb_alg.param(2)
    px = lb_alg.param(3)
    su_ = lb_alg.succ(pu)
    sv_ = lb_alg.succ(pv)
    ssu = lb_alg.succ(su_)
    mx_uv = lb_alg.max_(pu, pv)
    mx_vu = lb_alg.max_(pv, pu)
    mx_uu = lb_alg.max_(pu, pu)
    mx_su_sv = lb_alg.max_(su_, sv_)
    s_mx_uv = lb_alg.succ(mx_uv)
    im_u0 = lb_alg.imax(pu, a0)
    im_su0 = lb_alg.imax(su_, a0)
    im_u_sv = lb_alg.imax(pu, sv_)
    mx_u_sv = lb_alg.max_(pu, sv_)
    im_uv = lb_alg.imax(pu, pv)
    im_vu = lb_alg.imax(pv, pu)
    im_uu = lb_alg.imax(pu, pu)
    im_su_u = lb_alg.imax(su_, pu)
    im_ssu_su = lb_alg.imax(ssu, su_)
    im_u_im_vw = lb_alg.imax(pu, lb_alg.imax(pv, pw))
    im_mxuv_w = lb_alg.imax(mx_uv, pw)
    im_im_uv_w = lb_alg.imax(im_uv, pw)
    # Nested 4-param split
    im_4a = lb_alg.imax(pu, lb_alg.imax(pv, lb_alg.imax(pw, px)))
    im_4b = lb_alg.imax(lb_alg.max_(pu, lb_alg.max_(pv, pw)), px)
    # Always-zero nontrivial expression: imax (max (succ u) v) (imax w 0)
    im_always_zero_complex = lb_alg.imax(lb_alg.max_(su_, pv), lb_alg.imax(pw, a0))
    # Not always zero: imax (succ u) v
    im_su_v = lb_alg.imax(su_, pv)

    leq_pairs = [
        ("zero_le_zero", a0, a0),
        ("zero_le_u", a0, pu),
        ("u_le_zero_false", pu, a0),
        ("u_le_su", pu, su_),
        ("su_le_u_false", su_, pu),
        ("max_comm_1", mx_uv, mx_vu),
        ("max_comm_2", mx_vu, mx_uv),
        ("max_idem", mx_uu, pu),
        ("succ_max_dist_1", s_mx_uv, mx_su_sv),
        ("succ_max_dist_2", mx_su_sv, s_mx_uv),
        ("imax_u0_le_0", im_u0, a0),
        ("imax_su0_le_0", im_su0, a0),
        ("imax_u_sv_eq_max_1", im_u_sv, mx_u_sv),
        ("imax_u_sv_eq_max_2", mx_u_sv, im_u_sv),
        ("imax_uv_le_max_uv", im_uv, mx_uv),
        ("max_uv_le_imax_uv_false", mx_uv, im_uv),
        ("imax_noncomm_false", im_uv, im_vu),
        ("imax_uu_eq_u_1", im_uu, pu),
        ("imax_uu_eq_u_2", pu, im_uu),
        ("imax_su_u_le_su", im_su_u, su_),
        ("su_le_imax_su_u_false", su_, im_su_u),
        ("imax_ssu_su_eq_ssu_1", im_ssu_su, ssu),
        ("imax_ssu_su_eq_ssu_2", ssu, im_ssu_su),
        ("imax_assoc_3_1", im_u_im_vw, im_mxuv_w),
        ("imax_assoc_3_2", im_mxuv_w, im_u_im_vw),
        ("imax_left_nested_le", im_im_uv_w, im_mxuv_w),
        ("imax_left_nested_ge_false", im_mxuv_w, im_im_uv_w),
        ("imax_4param_eq_1", im_4a, im_4b),
        ("imax_4param_eq_2", im_4b, im_4a),
        ("one_le_two", a1, a2),
        ("two_le_one_false", a2, a1),
        ("root_oob", 99, a0),
    ]
    for name, ra, rb in leq_pairs:
        batch["level_leq_dec"].append({"id": name, "nodes": lb_alg.nodes, "rootA": ra, "rootB": rb})
        batch["level_eq_dec"].append({"id": name, "nodes": lb_alg.nodes, "rootA": ra, "rootB": rb})

    for name, r in [
        ("zero", a0),
        ("one_false", a1),
        ("param_false", pu),
        ("imax_u0_true", im_u0),
        ("imax_su0_true", im_su0),
        ("imax_complex_true", im_always_zero_complex),
        ("imax_su_v_false", im_su_v),
        ("imax_su_u_false", im_su_u),
        ("root_oob", 99),
    ]:
        batch["level_is_always_zero"].append({"id": name, "nodes": lb_alg.nodes, "root": r})

    # Fail-closed > 12 imax-RHS split params (13 distinct params on RHS of imax)
    lb_13 = LevelDagBuilder()
    p_nodes = [lb_13.param(i) for i in range(13)]
    rhs_acc = p_nodes[0]
    for pn in p_nodes[1:]:
        rhs_acc = lb_13.max_(rhs_acc, pn)
    im_13 = lb_13.imax(p_nodes[0], rhs_acc)
    z_13 = lb_13.zero()
    batch["level_leq_dec"].append({"id": "fail_closed_13_splits", "nodes": lb_13.nodes, "rootA": im_13, "rootB": z_13})
    batch["level_eq_dec"].append({"id": "fail_closed_13_splits", "nodes": lb_13.nodes, "rootA": im_13, "rootB": im_13})
    batch["level_is_always_zero"].append({"id": "fail_closed_13_splits", "nodes": lb_13.nodes, "root": im_13})

    # --- Layer 3: DTm Validation, Wall Taint, Closedness & Prescan Gates
    tb_all = TmDagBuilder()
    t_var0 = tb_all.var(0)
    t_var1 = tb_all.var(1)
    t_sort0 = tb_all.sort(0)
    t_const0 = tb_all.const(0)
    t_const1 = tb_all.const(1)
    t_const2 = tb_all.const(2)
    t_ind = tb_all.ind(1)
    t_pi_closed = tb_all.pi(t_sort0, t_var0)           # ∀ A : Prop, A  (closed!)
    t_lam_open = tb_all.lam(t_sort0, t_var1)           # λ x : Prop, Var 1 (needs bound >= 1!)
    t_app_c = tb_all.app(t_const0, t_const1)           # wall = sig[0] | sig[1]
    t_let_closed = tb_all.let_(t_sort0, t_const0, t_var0)
    t_fix_closed = tb_all.fix(t_sort0, t_var0)         # wall |= 8 (YUN), closed!
    t_ctor = tb_all.ctor(1, 0)
    t_rec = tb_all.rec(1)
    t_app_fix = tb_all.app(t_const2, t_fix_closed)     # wall = sig[2] | 8

    batch["validate_tm_dag"].append({"id": "valid_all_11_tags", "nodes": tb_all.nodes, "numLvl": 4})
    batch["validate_tm_dag"].append({"id": "sort_lvl_oob", "nodes": [(1, 4, 0, 0)], "numLvl": 4})
    batch["validate_tm_dag"].append({"id": "bad_tag_11", "nodes": [(11, 0, 0, 0)], "numLvl": 4})
    batch["validate_tm_dag"].append({"id": "pi_forward_ref", "nodes": [(1, 0, 0, 0), (4, 0, 1, 0)], "numLvl": 4})
    batch["validate_tm_dag"].append({"id": "let_forward_c", "nodes": [(1, 0, 0, 0), (7, 0, 0, 2), (0, 0, 0, 0)], "numLvl": 4})
    batch["validate_tm_dag"].append({"id": "too_many_129", "nodes": [(1, 0, 0, 0)] * 129, "numLvl": 4})

    # Signature walls: item 0 = pure li (0), item 1 = yan (1), item 2 = xiao|guo (6)
    sig_walls = [0, 1, 6]
    for name, r_idx, item_w in [
        ("sort_pure", t_sort0, 0),
        ("const0_pure", t_const0, 0),
        ("const1_yan_ok", t_const1, 1),
        ("const1_yan_leak", t_const1, 0),
        ("app_c0_c1_ok", t_app_c, 3),
        ("app_c0_c1_leak", t_app_c, 2),
        ("fix_under_yun", t_fix_closed, 8),
        ("fix_outside_yun", t_fix_closed, 7),
        ("app_c2_fix_ok", t_app_fix, 14),
        ("app_c2_fix_leak", t_app_fix, 8),
        ("let_closed_pure", t_let_closed, 0),
        ("ind_pure", t_ind, 0),
        ("ctor_pure", t_ctor, 0),
        ("rec_pure", t_rec, 0),
    ]:
        batch["tm_wall_of"].append(
            {"id": name, "nodes": tb_all.nodes, "root": r_idx, "sigWalls": sig_walls}
        )
        batch["tm_wall_ok"].append(
            {"id": name, "nodes": tb_all.nodes, "root": r_idx, "sigWalls": sig_walls, "itemWall": str(item_w)}
        )

    # Forward const ref fail-closed (const id 5 >= numSig=3)
    tb_fwd = TmDagBuilder()
    t_fwd = tb_fwd.const(5)
    batch["tm_wall_of"].append({"id": "forward_const_fail_closed", "nodes": tb_fwd.nodes, "root": t_fwd, "sigWalls": sig_walls})
    batch["tm_wall_ok"].append({"id": "forward_const_fail_closed", "nodes": tb_fwd.nodes, "root": t_fwd, "sigWalls": sig_walls, "itemWall": "15"})

    # tm_is_closed
    for name, r_idx, bnd in [
        ("var0_b0_open", t_var0, 0),
        ("var0_b1_closed", t_var0, 1),
        ("var1_b1_open", t_var1, 1),
        ("var1_b2_closed", t_var1, 2),
        ("pi_closed_b0", t_pi_closed, 0),
        ("lam_open_b0", t_lam_open, 0),
        ("lam_open_b1", t_lam_open, 1),
        ("let_closed_b0", t_let_closed, 0),
        ("fix_closed_b0", t_fix_closed, 0),
    ]:
        batch["tm_is_closed"].append(
            {"id": name, "nodes": tb_all.nodes, "root": r_idx, "bound": str(bnd)}
        )
    # Var u64Max overflow fail-closed
    tb_ov = TmDagBuilder()
    t_ov = tb_ov.var(U64_MAX)
    batch["tm_is_closed"].append({"id": "var_u64max_overflow", "nodes": tb_ov.nodes, "root": t_ov, "bound": str(U64_MAX)})

    # tm_prescan_item: flags = wall (bits 0..3) | (role << 4) | (bk << 5)
    def mk_flags(w: int, role: int, bk: int) -> int:
        return w | (role << 4) | (bk << 5)

    for name, r_idx, flags in [
        ("pure_li_shown_ok", t_pi_closed, mk_flags(0, 0, 0)),
        ("pure_li_posited_reject", t_pi_closed, mk_flags(0, 0, 2)),
        ("yan_posited_ok", t_const1, mk_flags(1, 0, 2)),
        ("wall_leak_reject", t_const1, mk_flags(0, 0, 0)),
        ("open_term_reject", t_lam_open, mk_flags(0, 0, 0)),
        ("fix_under_yun_shown_ok", t_fix_closed, mk_flags(8, 0, 0)),
        ("fix_outside_yun_reject", t_fix_closed, mk_flags(1, 0, 0)),
        ("fix_in_hidden_lv_reject", t_fix_closed, mk_flags(8, 1, 1)),
        ("fix_in_hidden_yi_ok", t_fix_closed, mk_flags(8, 0, 1)),
        ("fix_in_shown_lv_ok", t_fix_closed, mk_flags(8, 1, 0)),
        ("invalid_bk3_fail_closed", t_pi_closed, mk_flags(0, 0, 3)),
        ("invalid_flags128_fail_closed", t_pi_closed, 128),
    ]:
        batch["tm_prescan_item"].append(
            {"id": name, "nodes": tb_all.nodes, "root": r_idx, "sigWalls": sig_walls, "flags": str(flags)}
        )

    # --- Layer 4: Declarative DHasType Fragment (`xing_check_prop_type`, `xing_check_sort_eq`)
    def add_type_vec(
        vid: str,
        lvls: list[tuple[int, int, int]],
        tms: list[tuple[int, int, int, int]],
        root: int,
        expected_lvl: int | None = None,
    ) -> None:
        batch["xing_check_prop_type"].append({"id": vid, "lvls": lvls, "tms": tms, "root": root})
        if expected_lvl is not None:
            batch["xing_check_sort_eq"].append(
                {"id": vid, "lvls": lvls, "tms": tms, "root": root, "expectedLvl": expected_lvl}
            )

    # 4.1: ∀ A : Prop, A → A : Prop
    l1 = LevelDagBuilder()
    l1_0 = l1.zero()
    l1_1 = l1.succ(l1_0)
    t1 = TmDagBuilder()
    t1_prop = t1.sort(l1_0)
    t1_v0 = t1.var(0)
    t1_v1 = t1.var(1)
    t1_a_to_a = t1.pi(t1_v0, t1_v1)
    t1_root = t1.pi(t1_prop, t1_a_to_a)
    add_type_vec("forall_A_Prop_A_to_A", l1.nodes, t1.nodes, t1_root, l1_0)
    batch["xing_check_sort_eq"].append(
        {"id": "forall_A_Prop_wrong_sort1", "lvls": l1.nodes, "tms": t1.nodes, "root": t1_root, "expectedLvl": l1_1}
    )

    # 4.2: ∀ A B : Prop, A → B → A : Prop
    t2 = TmDagBuilder()
    t2_prop = t2.sort(l1_0)
    t2_v0 = t2.var(0)
    t2_v1 = t2.var(1)
    t2_v2 = t2.var(2)
    t2_v3 = t2.var(3)
    t2_b_to_a = t2.pi(t2_v1, t2_v3)
    t2_a_to_ba = t2.pi(t2_v1, t2_b_to_a)
    t2_inner = t2.pi(t2_prop, t2_a_to_ba)
    t2_root = t2.pi(t2_prop, t2_inner)
    add_type_vec("forall_AB_Prop_A_to_B_to_A", l1.nodes, t2.nodes, t2_root, l1_0)

    # 4.3: Prop : Sort 1 (not Prop -> prop_type=1, sort_eq(1)=2)
    t3 = TmDagBuilder()
    t3_prop = t3.sort(l1_0)
    add_type_vec("Prop_has_Sort1", l1.nodes, t3.nodes, t3_prop, l1_1)

    # 4.4: Universe-polymorphic impredicative Prop: ∀ A : Type u, (A → Prop) → Prop : Prop
    l4 = LevelDagBuilder()
    l4_0 = l4.zero()
    l4_u = l4.param(0)
    l4_su = l4.succ(l4_u)
    t4 = TmDagBuilder()
    t4_ty_u = t4.sort(l4_su)      # Type u = Sort (succ u)
    t4_prop = t4.sort(l4_0)
    t4_v0 = t4.var(0)
    t4_a_to_prop = t4.pi(t4_v0, t4_prop)
    t4_pred_to_prop = t4.pi(t4_a_to_prop, t4_prop)
    t4_root = t4.pi(t4_ty_u, t4_pred_to_prop)
    add_type_vec("poly_impred_Prop", l4.nodes, t4.nodes, t4_root, l4_0)

    # 4.5: Universe-polymorphic identity type: ∀ A : Sort u, A → A : Sort (imax (succ u) u)
    l5 = LevelDagBuilder()
    l5_u = l5.param(0)
    l5_su = l5.succ(l5_u)
    l5_imax = l5.imax(l5_su, l5_u)
    t5 = TmDagBuilder()
    t5_sort_u = t5.sort(l5_u)
    t5_v0 = t5.var(0)
    t5_v1 = t5.var(1)
    t5_root = t5.pi(t5_sort_u, t5.pi(t5_v0, t5_v1))
    add_type_vec("poly_Sort_u_A_to_A_imax", l5.nodes, t5.nodes, t5_root, l5_imax)
    # Crucially NOT Sort (succ u), because when u=0, imax 1 0 = 0 != 1!
    batch["xing_check_sort_eq"].append(
        {"id": "poly_Sort_u_A_to_A_not_succ_u", "lvls": l5.nodes, "tms": t5.nodes, "root": t5_root, "expectedLvl": l5_su}
    )

    # 4.6: ∀ A : Type u, A → A : Sort (succ (succ u)) (semantic imax simplification!)
    l6 = LevelDagBuilder()
    l6_u = l6.param(0)
    l6_su = l6.succ(l6_u)
    l6_ssu = l6.succ(l6_su)
    t6 = TmDagBuilder()
    t6_ty_u = t6.sort(l6_su)
    t6_v0 = t6.var(0)
    t6_v1 = t6.var(1)
    t6_root = t6.pi(t6_ty_u, t6.pi(t6_v0, t6_v1))
    add_type_vec("poly_Type_u_A_to_A_ssu", l6.nodes, t6.nodes, t6_root, l6_ssu)

    # 4.7: 2-param universe-polymorphic: ∀ A : Sort u, ∀ B : Sort v, A → B → Sort (max u v)
    #      Expected simplified sort: Sort (succ (max u v))!
    l7 = LevelDagBuilder()
    l7_u = l7.param(0)
    l7_v = l7.param(1)
    l7_mx = l7.max_(l7_u, l7_v)
    l7_smx = l7.succ(l7_mx)
    t7 = TmDagBuilder()
    t7_su = t7.sort(l7_u)
    t7_sv = t7.sort(l7_v)
    t7_sm = t7.sort(l7_mx)
    t7_v0 = t7.var(0)
    t7_v1 = t7.var(1)
    t7_b_to_s = t7.pi(t7_v1, t7_sm)
    t7_a_to_bs = t7.pi(t7_v1, t7_b_to_s)
    t7_root = t7.pi(t7_su, t7.pi(t7_sv, t7_a_to_bs))
    add_type_vec("poly_2param_succ_max_uv", l7.nodes, t7.nodes, t7_root, l7_smx)

    # 4.8: Adversarial fail-closed typing cases (must return 0!)
    # Unsupported Lam
    t_lam = TmDagBuilder()
    t_lam_p = t_lam.sort(l1_0)
    t_lam_r = t_lam.lam(t_lam_p, t_lam.var(0))
    add_type_vec("unsupported_lam_fail_closed", l1.nodes, t_lam.nodes, t_lam_r, l1_0)

    # Unbound Var 0
    t_uv = TmDagBuilder()
    t_uv_r = t_uv.var(0)
    add_type_vec("unbound_var0_fail_closed", l1.nodes, t_uv.nodes, t_uv_r, l1_0)

    # Depth > 32 nested Pi (33 binders -> exceeds maxCtxDepth=32 -> 0)
    t_deep = TmDagBuilder()
    cur = t_deep.sort(l1_0)
    for _ in range(33):
        cur = t_deep.pi(t_deep.sort(l1_0), cur)
    add_type_vec("depth33_fail_closed", l1.nodes, t_deep.nodes, cur, l1_0)

    # Generated level nodes > 128 (start with 128 level nodes -> succ overflows -> 0)
    l_full = LevelDagBuilder()
    for _ in range(128):
        l_full.zero()
    t_full = TmDagBuilder()
    t_full_r = t_full.sort(0)
    add_type_vec("lvl_cap128_fail_closed", l_full.nodes, t_full.nodes, t_full_r, 0)

    # Expected level OOB
    batch["xing_check_sort_eq"].append(
        {"id": "expected_lvl_oob_fail_closed", "lvls": l1.nodes, "tms": t1.nodes, "root": t1_root, "expectedLvl": 99}
    )

    return batch


# ------------------------------------------------------------------ Node/V8 runner


_NODE_RUNNER_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, wasmPath] = process.argv.slice(2);
const batch = JSON.parse(readFileSync(0, 'utf8'));
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const wasmBytes = new Uint8Array(readFileSync(wasmPath));
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error('daoli_verified_xing.wasm failed WebAssembly.validate');
}
scanZeroFloatWasm(wasmBytes, 'daoli_verified_xing.wasm');
const mod = new WebAssembly.Module(wasmBytes);
if (WebAssembly.Module.imports(mod).length !== 0) {
  throw new Error('Expected 0 imports');
}
const inst = await WebAssembly.instantiate(mod, {});
const e = inst.exports;
const memBuf = e.memory.buffer;
if (memBuf.byteLength !== 65536) {
  throw new Error(`Expected 65536B linear memory, got ${memBuf.byteLength}`);
}
const dv = new DataView(memBuf);
const u8 = new Uint8Array(memBuf);

// Poison caller memory with deterministic pattern to verify caller-region preservation.
const SENTINEL_START = 28000;
const SENTINEL_END = 32768;
function resetMem() {
  u8.fill(0);
  for (let i = SENTINEL_START; i < SENTINEL_END; i += 1) {
    u8[i] = (i * 37 + 13) & 0xff;
  }
}
function checkSentinel(label) {
  for (let i = SENTINEL_START; i < SENTINEL_END; i += 1) {
    const exp = (i * 37 + 13) & 0xff;
    if (u8[i] !== exp) {
      throw new Error(`Caller memory clobbered at ${i} during ${label}: got ${u8[i]}, expected ${exp}`);
    }
  }
}

function writeLevelDag(ptr, nodes) {
  for (let i = 0; i < nodes.length; i += 1) {
    const [tag, a, b] = nodes[i];
    const base = ptr + i * 24;
    dv.setBigUint64(base, BigInt(tag), true);
    dv.setBigUint64(base + 8, BigInt(a), true);
    dv.setBigUint64(base + 16, BigInt(b), true);
  }
}

function writeTmDag(ptr, nodes) {
  for (let i = 0; i < nodes.length; i += 1) {
    const [tag, a, b, c] = nodes[i];
    const base = ptr + i * 32;
    dv.setBigUint64(base, BigInt(tag), true);
    dv.setBigUint64(base + 8, BigInt(a), true);
    dv.setBigUint64(base + 16, BigInt(b), true);
    dv.setBigUint64(base + 24, BigInt(c), true);
  }
}

function writeU64Arr(ptr, xs) {
  for (let i = 0; i < xs.length; i += 1) {
    dv.setBigUint64(ptr + i * 8, BigInt(xs[i]), true);
  }
}

const out = {
  wall_valid: [],
  wall_is_pure_li: [],
  wall_allows_fix: [],
  wall_join: [],
  wall_le: [],
  wall_contains: [],
  wall_item_admit_ok: [],
  validate_level_dag: [],
  level_eval: [],
  level_can_be_zero: [],
  level_leq_dec: [],
  level_eq_dec: [],
  level_is_always_zero: [],
  validate_tm_dag: [],
  tm_wall_of: [],
  tm_wall_ok: [],
  tm_is_closed: [],
  tm_prescan_item: [],
  xing_check_prop_type: [],
  xing_check_sort_eq: [],
};

resetMem();
for (const v of batch.wall_valid) {
  out.wall_valid.push(e.wall_valid(BigInt(v.raw)).toString());
}
for (const v of batch.wall_is_pure_li) {
  out.wall_is_pure_li.push(e.wall_is_pure_li(BigInt(v.a)).toString());
}
for (const v of batch.wall_allows_fix) {
  out.wall_allows_fix.push(e.wall_allows_fix(BigInt(v.w)).toString());
}
for (const v of batch.wall_join) {
  out.wall_join.push(e.wall_join(BigInt(v.a), BigInt(v.b)).toString());
}
for (const v of batch.wall_le) {
  out.wall_le.push(e.wall_le(BigInt(v.a), BigInt(v.b)).toString());
}
for (const v of batch.wall_contains) {
  out.wall_contains.push(e.wall_contains(BigInt(v.a), BigInt(v.bit)).toString());
}
for (const v of batch.wall_item_admit_ok) {
  out.wall_item_admit_ok.push(
    e.wall_item_admit_ok(BigInt(v.wall), BigInt(v.role), BigInt(v.bk), BigInt(v.hf)).toString()
  );
}
checkSentinel('wall_lattice');

for (const v of batch.validate_level_dag) {
  resetMem();
  writeLevelDag(0, v.nodes);
  const r = e.validate_level_dag(0, v.nodes.length);
  checkSentinel(`validate_level_dag:${v.id}`);
  out.validate_level_dag.push({ id: v.id, res: r.toString() });
}

for (const v of batch.level_eval) {
  resetMem();
  writeLevelDag(0, v.nodes);
  writeU64Arr(4096, v.env);
  const r = e.level_eval(0, v.nodes.length, v.root, 4096, 8192);
  checkSentinel(`level_eval:${v.id}`);
  const val = r === 1n ? dv.getBigUint64(8192, true).toString() : null;
  out.level_eval.push({ id: v.id, ok: r.toString(), val });
}

for (const v of batch.level_can_be_zero) {
  resetMem();
  writeLevelDag(0, v.nodes);
  const r = e.level_can_be_zero(0, v.nodes.length, v.root);
  checkSentinel(`level_can_be_zero:${v.id}`);
  out.level_can_be_zero.push({ id: v.id, res: r.toString() });
}

for (const v of batch.level_leq_dec) {
  resetMem();
  writeLevelDag(0, v.nodes);
  const r = e.level_leq_dec(0, v.nodes.length, v.rootA, v.rootB);
  checkSentinel(`level_leq_dec:${v.id}`);
  out.level_leq_dec.push({ id: v.id, res: r.toString() });
}

for (const v of batch.level_eq_dec) {
  resetMem();
  writeLevelDag(0, v.nodes);
  const r = e.level_eq_dec(0, v.nodes.length, v.rootA, v.rootB);
  checkSentinel(`level_eq_dec:${v.id}`);
  out.level_eq_dec.push({ id: v.id, res: r.toString() });
}

for (const v of batch.level_is_always_zero) {
  resetMem();
  writeLevelDag(0, v.nodes);
  const r = e.level_is_always_zero(0, v.nodes.length, v.root);
  checkSentinel(`level_is_always_zero:${v.id}`);
  out.level_is_always_zero.push({ id: v.id, res: r.toString() });
}

for (const v of batch.validate_tm_dag) {
  resetMem();
  writeTmDag(0, v.nodes);
  const r = e.validate_tm_dag(0, v.nodes.length, v.numLvl);
  checkSentinel(`validate_tm_dag:${v.id}`);
  out.validate_tm_dag.push({ id: v.id, res: r.toString() });
}

for (const v of batch.tm_wall_of) {
  resetMem();
  writeTmDag(0, v.nodes);
  writeU64Arr(8192, v.sigWalls);
  const r = e.tm_wall_of(0, v.nodes.length, v.root, 8192, v.sigWalls.length, 16384);
  checkSentinel(`tm_wall_of:${v.id}`);
  const val = r === 1n ? dv.getBigUint64(16384, true).toString() : null;
  out.tm_wall_of.push({ id: v.id, ok: r.toString(), val });
}

for (const v of batch.tm_wall_ok) {
  resetMem();
  writeTmDag(0, v.nodes);
  writeU64Arr(8192, v.sigWalls);
  const r = e.tm_wall_ok(0, v.nodes.length, v.root, 8192, v.sigWalls.length, BigInt(v.itemWall));
  checkSentinel(`tm_wall_ok:${v.id}`);
  out.tm_wall_ok.push({ id: v.id, res: r.toString() });
}

for (const v of batch.tm_is_closed) {
  resetMem();
  writeTmDag(0, v.nodes);
  const r = e.tm_is_closed(0, v.nodes.length, v.root, BigInt(v.bound));
  checkSentinel(`tm_is_closed:${v.id}`);
  out.tm_is_closed.push({ id: v.id, res: r.toString() });
}

for (const v of batch.tm_prescan_item) {
  resetMem();
  writeTmDag(0, v.nodes);
  writeU64Arr(8192, v.sigWalls);
  const r = e.tm_prescan_item(0, v.nodes.length, v.root, 8192, v.sigWalls.length, BigInt(v.flags));
  checkSentinel(`tm_prescan_item:${v.id}`);
  out.tm_prescan_item.push({ id: v.id, res: r.toString() });
}

for (const v of batch.xing_check_prop_type) {
  resetMem();
  writeLevelDag(0, v.lvls);
  writeTmDag(4096, v.tms);
  const r = e.xing_check_prop_type(0, v.lvls.length, 4096, v.tms.length, v.root);
  checkSentinel(`xing_check_prop_type:${v.id}`);
  out.xing_check_prop_type.push({ id: v.id, res: r.toString() });
}

for (const v of batch.xing_check_sort_eq) {
  resetMem();
  writeLevelDag(0, v.lvls);
  writeTmDag(4096, v.tms);
  const r = e.xing_check_sort_eq(0, v.lvls.length, 4096, v.tms.length, v.root, v.expectedLvl);
  checkSentinel(`xing_check_sort_eq:${v.id}`);
  out.xing_check_sort_eq.push({ id: v.id, res: r.toString() });
}

process.stdout.write(JSON.stringify(out));
"""


# ------------------------------------------------------------------ Lean spec runner


_LEAN_RUNNER_SRC = r"""
import Lean.Data.Json
import Dao.Alignment.Runtime.XingWasmModule
import Dao.Core.WenSemantics.XingDescCheck

open Lean
open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel WallMask wallMaskToBits wallJoin wallLeBool
)
open Dao.Core.WenSemantics.XingDesc (DTm DSig isClosedAt wallOfTm)
open Dao.Core.WenSemantics.XingDescCheck (dCheckFuel dInferFuel)
open Dao.Alignment.Runtime.BitArithmetic (bitAnd64)
open Dao.Alignment.Runtime.WasmSemantics (listGetOpt)
open Dao.Alignment.Runtime.XingWasmCore
open Dao.Alignment.Runtime.XingTmWasm
open Dao.Alignment.Runtime.XingTmGateWasm
open Dao.Alignment.Runtime.XingTypeWasm

def parseNatStr (j : Json) : Except String Nat :=
  match j with
  | .str s =>
    match s.toNat? with
    | some n => .ok n
    | none => .error s!"bad nat string: {s}"
  | .num n =>
    if n.exponent == 0 && n.mantissa >= 0 then .ok n.mantissa.toNat
    else .error s!"non-nat num: {j}"
  | _ => .error s!"expected nat: {j}"

def getField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

def getArr (j : Json) (k : String) : Except String (Array Json) := do
  let v ← getField j k
  v.getArr?

def parseLevelNodes (j : Json) : Except String (List LevelNode) := do
  let arr ← j.getArr?
  let mut out : List LevelNode := []
  for item in arr do
    let xs ← item.getArr?
    if xs.size != 3 then throw "expected 3-tuple for LevelNode"
    let tag ← parseNatStr xs[0]!
    let a ← parseNatStr xs[1]!
    let b ← parseNatStr xs[2]!
    out := out ++ [{ tag := tag, a := a, b := b }]
  return out

def parseTmNodes (j : Json) : Except String (List TmNode) := do
  let arr ← j.getArr?
  let mut out : List TmNode := []
  for item in arr do
    let xs ← item.getArr?
    if xs.size != 4 then throw "expected 4-tuple for TmNode"
    let tag ← parseNatStr xs[0]!
    let a ← parseNatStr xs[1]!
    let b ← parseNatStr xs[2]!
    let c ← parseNatStr xs[3]!
    out := out ++ [{ tag := tag, a := a, b := b, c := c }]
  return out

def mkSig (walls : List Nat) : DSig :=
  { arity := fun _ => 0
    tyOf := fun _ => none
    defOf := fun _ => none
    isHidden := fun _ => false
    wallOf := fun cid =>
      match listGetOpt walls cid with
      | some w => wallMaskFromBits w
      | none => wallMaskFromBits 0 }

def natBool01 (b : Bool) : String := if b then "1" else "0"

def evalBatch (root : Json) : Except String Json := do
  let mut rWallValid : Array Json := #[]
  for v in ← getArr root "wall_valid" do
    let raw ← parseNatStr (← getField v "raw")
    rWallValid := rWallValid.push (Json.str (natBool01 (Nat.ble raw 15)))

  let mut rWallPure : Array Json := #[]
  for v in ← getArr root "wall_is_pure_li" do
    let a ← parseNatStr (← getField v "a")
    rWallPure := rWallPure.push (Json.str (natBool01 (wallMaskToBits (wallMaskFromBits a) == 0)))

  let mut rWallFix : Array Json := #[]
  for v in ← getArr root "wall_allows_fix" do
    let w ← parseNatStr (← getField v "w")
    rWallFix := rWallFix.push (Json.str (natBool01 (wallMaskFromBits w).yun))

  let mut rWallJoin : Array Json := #[]
  for v in ← getArr root "wall_join" do
    let a ← parseNatStr (← getField v "a")
    let b ← parseNatStr (← getField v "b")
    let res := wallMaskToBits (wallJoin (wallMaskFromBits a) (wallMaskFromBits b))
    rWallJoin := rWallJoin.push (Json.str (toString res))

  let mut rWallLe : Array Json := #[]
  for v in ← getArr root "wall_le" do
    let a ← parseNatStr (← getField v "a")
    let b ← parseNatStr (← getField v "b")
    rWallLe := rWallLe.push (Json.str (natBool01 (wallLeBool (wallMaskFromBits a) (wallMaskFromBits b))))

  let mut rWallContains : Array Json := #[]
  for v in ← getArr root "wall_contains" do
    let a ← parseNatStr (← getField v "a")
    let bit ← parseNatStr (← getField v "bit")
    rWallContains := rWallContains.push (Json.str (natBool01 (wallLeBool (wallMaskFromBits bit) (wallMaskFromBits a))))

  let mut rWallAdmit : Array Json := #[]
  for v in ← getArr root "wall_item_admit_ok" do
    let w ← parseNatStr (← getField v "wall")
    let role ← parseNatStr (← getField v "role")
    let bk ← parseNatStr (← getField v "bk")
    let hf ← parseNatStr (← getField v "hf")
    rWallAdmit := rWallAdmit.push (Json.str (natBool01 (wallItemAdmitSpec w role bk hf)))

  let mut rValLvl : Array Json := #[]
  for v in ← getArr root "validate_level_dag" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseLevelNodes (← getField v "nodes")
    rValLvl := rValLvl.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (natBool01 (levelDagWf nodes)))])

  let mut rLvlEval : Array Json := #[]
  for v in ← getArr root "level_eval" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseLevelNodes (← getField v "nodes")
    let r ← parseNatStr (← getField v "root")
    let envArr ← (← getField v "env").getArr?
    let mut envList : List Nat := []
    for ej in envArr do
      envList := envList ++ [← parseNatStr ej]
    let envFn : Nat → Nat := fun i => (listGetOpt envList i).getD 0
    let (okS, valJ) :=
      if levelDagWf nodes && Nat.blt r nodes.length then
        match evalLevelDag envFn nodes with
        | some _ => ("1", Json.str (toString (evalLevel envFn (decodeLevel nodes r))))
        | none => ("0", Json.null)
      else ("0", Json.null)
    rLvlEval := rLvlEval.push (Json.mkObj [("id", Json.str vid), ("ok", Json.str okS), ("val", valJ)])

  let mut rLvlCbz : Array Json := #[]
  for v in ← getArr root "level_can_be_zero" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseLevelNodes (← getField v "nodes")
    let r ← parseNatStr (← getField v "root")
    let res : Nat :=
      if levelDagWf nodes && Nat.blt r nodes.length then
        cond (evalLevel (fun _ => 0) (decodeLevel nodes r) == 0) 2 1
      else 0
    rLvlCbz := rLvlCbz.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString res))])

  let mut rLvlLeq : Array Json := #[]
  for v in ← getArr root "level_leq_dec" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseLevelNodes (← getField v "nodes")
    let ra ← parseNatStr (← getField v "rootA")
    let rb ← parseNatStr (← getField v "rootB")
    rLvlLeq := rLvlLeq.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString (levelLeqDag nodes ra rb)))])

  let mut rLvlEq : Array Json := #[]
  for v in ← getArr root "level_eq_dec" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseLevelNodes (← getField v "nodes")
    let ra ← parseNatStr (← getField v "rootA")
    let rb ← parseNatStr (← getField v "rootB")
    rLvlEq := rLvlEq.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString (levelEqDag nodes ra rb)))])

  let mut rLvlZero : Array Json := #[]
  for v in ← getArr root "level_is_always_zero" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseLevelNodes (← getField v "nodes")
    let r ← parseNatStr (← getField v "root")
    rLvlZero := rLvlZero.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString (levelIsAlwaysZeroDag nodes r)))])

  let mut rValTm : Array Json := #[]
  for v in ← getArr root "validate_tm_dag" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseTmNodes (← getField v "nodes")
    let numLvl ← parseNatStr (← getField v "numLvl")
    rValTm := rValTm.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (natBool01 (tmDagWf numLvl nodes)))])

  let mut rTmWallOf : Array Json := #[]
  for v in ← getArr root "tm_wall_of" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseTmNodes (← getField v "nodes")
    let r ← parseNatStr (← getField v "root")
    let sigArr ← (← getField v "sigWalls").getArr?
    let mut sigList : List Nat := []
    for sj in sigArr do
      sigList := sigList ++ [← parseNatStr sj]
    let sig := mkSig sigList
    let (okS, valJ) :=
      if tmDagWf maxLevelNodes nodes && Nat.blt r nodes.length && Nat.ble sigList.length maxSigItems then
        match tmWallOfPrefix sig sigList.length nodes nodes.length with
        | some _ => ("1", Json.str (toString (wallMaskToBits (wallOfTm sig (decodeTm [] nodes r)))))
        | none => ("0", Json.null)
      else ("0", Json.null)
    rTmWallOf := rTmWallOf.push (Json.mkObj [("id", Json.str vid), ("ok", Json.str okS), ("val", valJ)])

  let mut rTmWallOk : Array Json := #[]
  for v in ← getArr root "tm_wall_ok" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseTmNodes (← getField v "nodes")
    let r ← parseNatStr (← getField v "root")
    let itemW ← parseNatStr (← getField v "itemWall")
    let sigArr ← (← getField v "sigWalls").getArr?
    let mut sigList : List Nat := []
    for sj in sigArr do
      sigList := sigList ++ [← parseNatStr sj]
    let sig := mkSig sigList
    let res : Nat :=
      if tmDagWf maxLevelNodes nodes && Nat.blt r nodes.length && Nat.ble sigList.length maxSigItems && Nat.ble itemW 15 then
        match tmWallOfPrefix sig sigList.length nodes nodes.length with
        | some _ => cond (wallLeBool (wallOfTm sig (decodeTm [] nodes r)) (wallMaskFromBits itemW)) 2 1
        | none => 0
      else 0
    rTmWallOk := rTmWallOk.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString res))])

  let mut rTmClosed : Array Json := #[]
  for v in ← getArr root "tm_is_closed" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseTmNodes (← getField v "nodes")
    let r ← parseNatStr (← getField v "root")
    let bnd ← parseNatStr (← getField v "bound")
    let res : Nat :=
      if tmDagWf maxLevelNodes nodes && Nat.blt r nodes.length then
        match tmMinBoundPrefix nodes nodes.length with
        | some _ => cond (isClosedAt bnd (decodeTm [] nodes r)) 2 1
        | none => 0
      else 0
    rTmClosed := rTmClosed.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString res))])

  let mut rTmPrescan : Array Json := #[]
  for v in ← getArr root "tm_prescan_item" do
    let vid ← (← getField v "id").getStr?
    let nodes ← parseTmNodes (← getField v "nodes")
    let r ← parseNatStr (← getField v "root")
    let flags ← parseNatStr (← getField v "flags")
    let sigArr ← (← getField v "sigWalls").getArr?
    let mut sigList : List Nat := []
    for sj in sigArr do
      sigList := sigList ++ [← parseNatStr sj]
    let sig := mkSig sigList
    let itemW := bitAnd64 flags 15
    let role := bitAnd64 (flags / 16) 1
    let bk := flags / 32
    let res : Nat :=
      if tmDagWf maxLevelNodes nodes && Nat.blt r nodes.length && Nat.ble sigList.length maxSigItems &&
         Nat.ble flags 127 && Nat.ble bk 2 then
        match tmWallOfPrefix sig sigList.length nodes nodes.length, tmMinBoundPrefix nodes nodes.length with
        | some _, some _ =>
          let t := decodeTm [] nodes r
          let wallOk := wallLeBool (wallOfTm sig t) (wallMaskFromBits itemW)
          let closedOk := isClosedAt 0 t
          let admitOk := wallItemAdmitSpec itemW role bk (cond (tmHasFix t) 1 0)
          cond (wallOk && closedOk && admitOk) 2 1
        | _, _ => 0
      else 0
    rTmPrescan := rTmPrescan.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString res))])

  let emptyEnv : Dao.Core.WenSemantics.XingDesc.DescIndEnv := fun _ => none
  let emptySig : DSig := mkSig []
  let pureW : WallMask := wallMaskFromBits 0

  let mut rProp : Array Json := #[]
  for v in ← getArr root "xing_check_prop_type" do
    let vid ← (← getField v "id").getStr?
    let lvls ← parseLevelNodes (← getField v "lvls")
    let tms ← parseTmNodes (← getField v "tms")
    let r ← parseNatStr (← getField v "root")
    let res : Nat :=
      if levelDagWf lvls && tmDagWf lvls.length tms && Nat.blt r tms.length then
        xingCheckPropSpec lvls tms r
      else 0
    -- Cross-check accepted Prop judgments against XingDescCheck.dCheck!
    if res == 2 then
      let dec := decodeTm lvls tms r
      if !(dCheckFuel emptyEnv emptySig pureW [] 64 dec (.sort .zero)) then
        throw s!"XingDescCheck.dCheckFuel disagreed with xingCheckPropSpec=2 on {vid}"
    rProp := rProp.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString res))])

  let mut rSortEq : Array Json := #[]
  for v in ← getArr root "xing_check_sort_eq" do
    let vid ← (← getField v "id").getStr?
    let lvls ← parseLevelNodes (← getField v "lvls")
    let tms ← parseTmNodes (← getField v "tms")
    let r ← parseNatStr (← getField v "root")
    let expLvl ← parseNatStr (← getField v "expectedLvl")
    let res : Nat :=
      if levelDagWf lvls && tmDagWf lvls.length tms && Nat.blt r tms.length && Nat.blt expLvl lvls.length then
        xingCheckSortEqSpec lvls tms r expLvl
      else 0
    -- Cross-check accepted Sort judgments against XingDescCheck.dCheck!
    if res == 2 then
      let dec := decodeTm lvls tms r
      let expTy := DTm.sort (decodeLevel lvls expLvl)
      if !(dCheckFuel emptyEnv emptySig pureW [] 64 dec expTy) then
        throw s!"XingDescCheck.dCheckFuel disagreed with xingCheckSortEqSpec=2 on {vid}"
    rSortEq := rSortEq.push (Json.mkObj [("id", Json.str vid), ("res", Json.str (toString res))])

  return Json.mkObj [
    ("wall_valid", Json.arr rWallValid),
    ("wall_is_pure_li", Json.arr rWallPure),
    ("wall_allows_fix", Json.arr rWallFix),
    ("wall_join", Json.arr rWallJoin),
    ("wall_le", Json.arr rWallLe),
    ("wall_contains", Json.arr rWallContains),
    ("wall_item_admit_ok", Json.arr rWallAdmit),
    ("validate_level_dag", Json.arr rValLvl),
    ("level_eval", Json.arr rLvlEval),
    ("level_can_be_zero", Json.arr rLvlCbz),
    ("level_leq_dec", Json.arr rLvlLeq),
    ("level_eq_dec", Json.arr rLvlEq),
    ("level_is_always_zero", Json.arr rLvlZero),
    ("validate_tm_dag", Json.arr rValTm),
    ("tm_wall_of", Json.arr rTmWallOf),
    ("tm_wall_ok", Json.arr rTmWallOk),
    ("tm_is_closed", Json.arr rTmClosed),
    ("tm_prescan_item", Json.arr rTmPrescan),
    ("xing_check_prop_type", Json.arr rProp),
    ("xing_check_sort_eq", Json.arr rSortEq)
  ]

def main (args : List String) : IO Unit := do
  match args with
  | [inPath] =>
    let raw ← IO.FS.readFile inPath
    match Json.parse raw with
    | .error err => throw (IO.userError s!"JSON parse error: {err}")
    | .ok doc =>
      match evalBatch doc with
      | .error err => throw (IO.userError s!"Lean eval error: {err}")
      | .ok out => IO.println out.compress
  | _ => throw (IO.userError "Usage: lean --run driver.lean <batch.json>")
"""


# ------------------------------------------------------------------ Rust parity


def _cargo_env() -> dict[str, str]:
    env = dict(os.environ)
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    if cargo_bin not in parts:
        env["PATH"] = cargo_bin + (os.pathsep + env["PATH"] if env.get("PATH") else "")
    return env


def run_rust_shared_vectors(timeout_s: int = 300) -> dict[str, Any]:
    """Run Rust `daoli-wen-referee --example xing_shared_vectors` inside the shared slot."""
    cmd = [
        str(IN_SLOT_SH),
        "cargo",
        "run",
        "--quiet",
        "--manifest-path",
        str(REPO_ROOT / "wen" / "Cargo.toml"),
        "-p",
        "daoli-wen-referee",
        "--example",
        "xing_shared_vectors",
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=_cargo_env(),
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()[:400]
        raise RuntimeError(f"Rust xing_shared_vectors failed (rc={proc.returncode}): {detail}")
    return json.loads(proc.stdout)


def _encode_nlvl(obj: dict[str, Any], lb: LevelDagBuilder) -> int:
    k = obj["k"]
    if k == "zero":
        return lb.zero()
    if k == "param":
        return lb.param(int(obj["i"]))
    if k == "succ":
        return lb.succ(_encode_nlvl(obj["a"], lb))
    if k == "max":
        return lb.max_(_encode_nlvl(obj["a"], lb), _encode_nlvl(obj["b"], lb))
    if k == "imax":
        return lb.imax(_encode_nlvl(obj["a"], lb), _encode_nlvl(obj["b"], lb))
    raise ValueError(f"Unknown NLvl kind: {k}")


def _encode_ntm_p3a(obj: dict[str, Any], lb: LevelDagBuilder, tb: TmDagBuilder) -> int | None:
    """Encode a neutral AST term into (LevelDag, TmDag) if representable in the P3-A flat DAG ABI."""
    k = obj["k"]
    if k == "var":
        return tb.var(int(obj["i"]))
    if k == "sort":
        return tb.sort(_encode_nlvl(obj["l"], lb))
    if k == "const":
        return tb.const(int(obj["id"]))
    if k == "ind":
        return tb.ind(int(obj["tag"]))
    if k == "pi":
        da = _encode_ntm_p3a(obj["dom"], lb, tb)
        db = _encode_ntm_p3a(obj["cod"], lb, tb)
        if da is None or db is None:
            return None
        return tb.pi(da, db)
    if k == "lam":
        da = _encode_ntm_p3a(obj["dom"], lb, tb)
        db = _encode_ntm_p3a(obj["body"], lb, tb)
        if da is None or db is None:
            return None
        return tb.lam(da, db)
    if k == "app":
        da = _encode_ntm_p3a(obj["fun"], lb, tb)
        db = _encode_ntm_p3a(obj["arg"], lb, tb)
        if da is None or db is None:
            return None
        return tb.app(da, db)
    if k == "let":
        dt = _encode_ntm_p3a(obj["ty"], lb, tb)
        dv = _encode_ntm_p3a(obj["val"], lb, tb)
        db = _encode_ntm_p3a(obj["body"], lb, tb)
        if dt is None or dv is None or db is None:
            return None
        return tb.let_(dt, dv, db)
    if k == "fix":
        dt = _encode_ntm_p3a(obj["ty"], lb, tb)
        db = _encode_ntm_p3a(obj["body"], lb, tb)
        if dt is None or db is None:
            return None
        return tb.fix(dt, db)
    if k == "ctor":
        if obj.get("args"):
            return None
        return tb.ctor(int(obj["tag"]), int(obj["ci"]))
    if k == "rec":
        return None
    return None


def _is_sort_pi_fragment(obj: dict[str, Any]) -> bool:
    k = obj["k"]
    if k in ("var", "sort"):
        return True
    if k == "pi":
        return _is_sort_pi_fragment(obj["dom"]) and _is_sort_pi_fragment(obj["cod"])
    return False


def build_rust_parity_batch(rust_doc: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Extract every Rust `xing_shared_vectors` vector applicable to P3-A WASM gates & typing."""
    sig_items = rust_doc.get("sig") or []
    max_cid = max((int(it["id"]) for it in sig_items), default=-1)
    sig_walls = [0] * (max_cid + 1)
    for it in sig_items:
        sig_walls[int(it["id"])] = int(it["wall"])

    sub_batch: dict[str, Any] = {
        "wall_valid": [],
        "wall_is_pure_li": [],
        "wall_allows_fix": [],
        "wall_join": [],
        "wall_le": [],
        "wall_contains": [],
        "wall_item_admit_ok": [],
        "validate_level_dag": [],
        "level_eval": [],
        "level_can_be_zero": [],
        "level_leq_dec": [],
        "level_eq_dec": [],
        "level_is_always_zero": [],
        "validate_tm_dag": [],
        "tm_wall_of": [],
        "tm_wall_ok": [],
        "tm_is_closed": [],
        "tm_prescan_item": [],
        "xing_check_prop_type": [],
        "xing_check_sort_eq": [],
    }
    meta: list[dict[str, Any]] = []

    for vec in rust_doc.get("vectors") or []:
        vid = str(vec["id"])
        wall = int(vec["wall"])
        ctx_len = len(vec.get("ctx") or [])
        accepted = bool(vec["rust_wen_li"]["accepted"])
        err_msg = str(vec["rust_wen_li"].get("error") or "")

        if vec.get("kind") != "term" or not isinstance(vec.get("term"), dict):
            continue

        lb = LevelDagBuilder()
        tb = TmDagBuilder()
        root = _encode_ntm_p3a(vec["term"], lb, tb)
        if root is None:
            continue

        # Check closedness at ctx_len and wall gate against Rust verdict!
        sub_batch["tm_is_closed"].append(
            {"id": vid, "nodes": tb.nodes, "root": root, "bound": str(ctx_len)}
        )
        sub_batch["tm_wall_ok"].append(
            {"id": vid, "nodes": tb.nodes, "root": root, "sigWalls": sig_walls, "itemWall": str(wall)}
        )

        sort_eq_checked = False
        exp_ty = vec.get("expected_ty")
        if (
            ctx_len == 0
            and _is_sort_pi_fragment(vec["term"])
            and isinstance(exp_ty, dict)
            and exp_ty.get("k") == "sort"
        ):
            exp_lvl = _encode_nlvl(exp_ty["l"], lb)
            sub_batch["xing_check_sort_eq"].append(
                {"id": vid, "lvls": lb.nodes, "tms": tb.nodes, "root": root, "expectedLvl": exp_lvl}
            )
            sort_eq_checked = True

        meta.append(
            {
                "id": vid,
                "category": str(vec.get("category") or ""),
                "wall": wall,
                "ctx_len": ctx_len,
                "rust_accepted": accepted,
                "rust_error": err_msg,
                "sort_eq_checked": sort_eq_checked,
            }
        )

    return sub_batch, meta


# ------------------------------------------------------------------ Execution


def run_node_batch(wasm_bytes: bytes, batch: dict[str, Any], node_bin: str | None = None) -> dict[str, Any]:
    resolved_node = emitter._resolve_node_bin(node_bin)
    with tempfile.TemporaryDirectory(prefix="verify_xing_wasm_node_") as tmp:
        tmp_dir = Path(tmp)
        wasm_file = tmp_dir / "daoli_verified_xing.wasm"
        js_file = tmp_dir / "runner.mjs"
        wasm_file.write_bytes(wasm_bytes)
        js_file.write_text(_NODE_RUNNER_JS, encoding="utf-8")
        proc = subprocess.run(
            [resolved_node, "--no-maglev", str(js_file), str(HOST_MJS_PATH), str(wasm_file)],
            input=json.dumps(batch),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()[:500]
            raise RuntimeError(f"Node WASM runner failed (rc={proc.returncode}): {detail}")
        return json.loads(proc.stdout)


def run_lean_batch(batch: dict[str, Any], timeout_s: int = 120) -> dict[str, Any]:
    lean_cmd, lean_env = emitter.find_lean_env(REPO_ROOT)
    with tempfile.TemporaryDirectory(prefix="verify_xing_wasm_lean_") as tmp:
        tmp_dir = Path(tmp)
        driver = tmp_dir / "Driver.lean"
        in_json = tmp_dir / "batch.json"
        driver.write_text(_LEAN_RUNNER_SRC, encoding="utf-8")
        in_json.write_text(json.dumps(batch), encoding="utf-8")
        proc = subprocess.run(
            lean_cmd + ["--run", str(driver), str(in_json)],
            cwd=str(REPO_ROOT / "formal"),
            env=lean_env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()[:600]
            raise RuntimeError(f"Lean spec runner failed (rc={proc.returncode}): {detail}")
        return json.loads(proc.stdout)


def compare_outputs(wasm_out: dict[str, Any], lean_out: dict[str, Any]) -> tuple[dict[str, int], list[str]]:
    counts: dict[str, int] = {}
    mismatches: list[str] = []
    for fn_name in emitter.EXPECTED_FUNC_EXPORTS:
        w_list = wasm_out.get(fn_name)
        l_list = lean_out.get(fn_name)
        if not isinstance(w_list, list) or not isinstance(l_list, list):
            mismatches.append(f"{fn_name}: missing list in output")
            continue
        counts[fn_name] = len(w_list)
        if len(w_list) != len(l_list):
            mismatches.append(f"{fn_name}: length mismatch wasm={len(w_list)} lean={len(l_list)}")
            continue
        for idx, (wv, lv) in enumerate(zip(w_list, l_list)):
            if wv != lv:
                mismatches.append(f"{fn_name}[{idx}]: wasm={wv!r} != lean={lv!r}")
    return counts, mismatches


def check_rust_parity(
    wasm_rust: dict[str, Any],
    lean_rust: dict[str, Any],
    meta: list[dict[str, Any]],
) -> dict[str, Any]:
    mismatches: list[str] = []
    closed_by_id = {x["id"]: int(x["res"]) for x in wasm_rust["tm_is_closed"]}
    wall_by_id = {x["id"]: int(x["res"]) for x in wasm_rust["tm_wall_ok"]}
    sort_by_id = {x["id"]: int(x["res"]) for x in wasm_rust["xing_check_sort_eq"]}

    lean_closed_by_id = {x["id"]: int(x["res"]) for x in lean_rust["tm_is_closed"]}
    lean_wall_by_id = {x["id"]: int(x["res"]) for x in lean_rust["tm_wall_ok"]}
    lean_sort_by_id = {x["id"]: int(x["res"]) for x in lean_rust["xing_check_sort_eq"]}

    sort_eq_agreed = 0
    wall_reject_agreed = 0
    closed_reject_agreed = 0
    accepted_gates_passed = 0

    for m in meta:
        vid = m["id"]
        wc = closed_by_id[vid]
        ww = wall_by_id[vid]
        if wc != lean_closed_by_id[vid]:
            mismatches.append(f"rust_vec {vid}: tm_is_closed wasm={wc} != lean={lean_closed_by_id[vid]}")
        if ww != lean_wall_by_id[vid]:
            mismatches.append(f"rust_vec {vid}: tm_wall_ok wasm={ww} != lean={lean_wall_by_id[vid]}")

        if m["rust_accepted"]:
            if wc != 2:
                mismatches.append(f"rust_vec {vid}: Rust accepted but WASM tm_is_closed={wc}")
            if ww != 2:
                mismatches.append(f"rust_vec {vid}: Rust accepted but WASM tm_wall_ok={ww}")
            if wc == 2 and ww == 2:
                accepted_gates_passed += 1
        else:
            err_l = m["rust_error"].lower()
            if "fix" in err_l or "wall" in err_l or "yun" in err_l:
                if ww != 1:
                    mismatches.append(f"rust_vec {vid}: Rust wall/fix rejection ({m['rust_error']}) but WASM tm_wall_ok={ww}")
                else:
                    wall_reject_agreed += 1
            if "unbound" in err_l or "free" in err_l or "scope" in err_l:
                if wc != 1:
                    mismatches.append(f"rust_vec {vid}: Rust unbound rejection ({m['rust_error']}) but WASM tm_is_closed={wc}")
                else:
                    closed_reject_agreed += 1

        if m["sort_eq_checked"]:
            ws = sort_by_id[vid]
            ls = lean_sort_by_id[vid]
            if ws != ls:
                mismatches.append(f"rust_vec {vid}: xing_check_sort_eq wasm={ws} != lean={ls}")
            expected_ws = 2 if m["rust_accepted"] else 1
            if ws != expected_ws:
                mismatches.append(
                    f"rust_vec {vid}: Rust accepted={m['rust_accepted']} but WASM xing_check_sort_eq={ws}"
                )
            else:
                sort_eq_agreed += 1

    return {
        "rust_vectors_encoded": len(meta),
        "accepted_gates_passed": accepted_gates_passed,
        "wall_reject_agreed": wall_reject_agreed,
        "closed_reject_agreed": closed_reject_agreed,
        "sort_eq_agreed": sort_eq_agreed,
        "mismatches": mismatches,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verify-verified-xing-wasm",
        description="3-way bit-exact parity verification for Lean-compiled daoli_verified_xing.wasm.",
    )
    parser.add_argument(
        "--skip-rust",
        action="store_true",
        help="Skip live Cargo Rust xing_shared_vectors cross-check (run 2-way WASM <-> Lean only).",
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Print JSON summary.")
    args = parser.parse_args(argv)

    try:
        wasm_bytes = emitter.emit_wasm_bytes_from_lean(REPO_ROOT)
        validation = emitter.validate_verified_xing_wasm(wasm_bytes, repo_root=REPO_ROOT)
        sha256 = hashlib.sha256(wasm_bytes).hexdigest()

        batch = build_test_batch()
        wasm_out = run_node_batch(wasm_bytes, batch)
        lean_out = run_lean_batch(batch)
        counts, mismatches = compare_outputs(wasm_out, lean_out)

        rust_summary: dict[str, Any] = {"skipped": True}
        if not args.skip_rust:
            rust_doc = run_rust_shared_vectors()
            rust_batch, rust_meta = build_rust_parity_batch(rust_doc)
            wasm_rust_out = run_node_batch(wasm_bytes, rust_batch)
            lean_rust_out = run_lean_batch(rust_batch)
            rust_summary = check_rust_parity(wasm_rust_out, lean_rust_out, rust_meta)
            mismatches.extend(rust_summary["mismatches"])

        total_cases = sum(counts.values())
        ok = len(mismatches) == 0 and total_cases > 0
        result = {
            "ok": ok,
            "wasm_bytes": int(len(wasm_bytes)),
            "wasm_sha256": sha256,
            "exports_count": len(validation["exports"]),
            "func_exports_tested": len(counts),
            "total_core_cases": int(total_cases),
            "per_export_counts": counts,
            "rust_parity": rust_summary,
            "mismatches": mismatches,
        }
    except Exception as exc:
        err = {"ok": False, "error": str(exc)}
        if args.as_json:
            print(json.dumps(err, ensure_ascii=False))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.as_json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        if result["ok"]:
            rp = result["rust_parity"]
            rust_str = (
                "skipped"
                if rp.get("skipped")
                else (
                    f"{rp['rust_vectors_encoded']} rust vecs "
                    f"(gates_ok={rp['accepted_gates_passed']}, wall_rej={rp['wall_reject_agreed']}, "
                    f"closed_rej={rp['closed_reject_agreed']}, sort_eq={rp['sort_eq_agreed']})"
                )
            )
            print(
                f"VERIFIED_XING_WASM_PARITY_OK: bytes={result['wasm_bytes']} "
                f"sha256={result['wasm_sha256'][:16]}... "
                f"funcs={result['func_exports_tested']}/20 "
                f"core_cases={result['total_core_cases']} rust=[{rust_str}] mismatches=0"
            )
        else:
            print(f"VERIFIED_XING_WASM_PARITY_FAIL: {len(result['mismatches'])} mismatches", file=sys.stderr)
            for item in result["mismatches"][:20]:
                print(f"  - {item}", file=sys.stderr)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
