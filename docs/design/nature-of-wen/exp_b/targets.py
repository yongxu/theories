"""Frozen 3 Exp B targets (T-B1, T-B2, T-B3), unit mutations, and E2E Lean mutations (v4).

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction ratios, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
import json
from pathlib import Path
import tempfile
from typing import Any

from d_ledger import (
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    LeanTargetSpec,
    LedgerTargetSpec,
    ReceiptRecord,
    evaluate_d_ledger,
)
from d_phi import (
    Obligs,
    UseDecl,
    eval_use,
    extract_obligs_from_lean,
    mk_lean_use,
)


REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent.parent


def build_ledger_tb1() -> LedgerTargetSpec:
    return LedgerTargetSpec(
        target_id="T-B1",
        expected_target_ref="agree_refutes_closed_cert",
        expected_unit="prop_predicate",
        expected_window="stage_1",
        expected_polarity="support",
        lean_targets=(
            LeanTargetSpec(
                file_path="wen/bridges/AgreeRefutesClosedCert.lean",
                symbol_name="DaoStatement",
                symbol_kind="def",
                axioms_anchor="bridges_ledger.json:agree_refutes_closed_cert",
            ),
            LeanTargetSpec(
                file_path="formal/Dao/Core/Observation.lean",
                symbol_name="agreeRefutesClosedCert",
                symbol_kind="theorem",
                axioms_anchor="Axioms.lean:Dao.Core.Observation.agreeRefutesClosedCert",
            ),
        ),
    )


def build_ledger_tb2() -> LedgerTargetSpec:
    return LedgerTargetSpec(
        target_id="T-B2",
        expected_target_ref="multi_season_fishery_sustainability",
        expected_unit="million_lbs",
        expected_window="2018-2021",
        expected_polarity="support",
        expected_ratio=(28000, 2477),
        lean_targets=(
            LeanTargetSpec(
                file_path="formal/Dao/Alignment/MultiSeasonRegen.lean",
                symbol_name="multiSeasonSustainabilityIff",
                symbol_kind="theorem",
                axioms_anchor=(
                    "Axioms.lean:Dao.Alignment.MultiSeasonRegen."
                    "multiSeasonSustainabilityIff"
                ),
            ),
            LeanTargetSpec(
                file_path="formal/Dao/Alignment/MultiSeasonRegen.lean",
                symbol_name="bayStockConservation",
                symbol_kind="theorem",
                axioms_anchor=(
                    "Axioms.lean:Dao.Alignment.MultiSeasonRegen."
                    "bayStockConservation"
                ),
            ),
            LeanTargetSpec(
                file_path="formal/Dao/Alignment/MultiSeasonRegen.lean",
                symbol_name="fisheryToBayTrajZeroRegenEq",
                symbol_kind="theorem",
                axioms_anchor=(
                    "Axioms.lean:Dao.Alignment.MultiSeasonRegen."
                    "fisheryToBayTrajZeroRegenEq"
                ),
            ),
        ),
    )


def build_ledger_tb3() -> LedgerTargetSpec:
    return LedgerTargetSpec(
        target_id="T-B3",
        expected_target_ref="handoff_probe_admissibility",
        expected_unit="stock_units",
        expected_window="probe_cycle_1",
        expected_polarity="support",
        lean_targets=(
            LeanTargetSpec(
                file_path="formal/Dao/Core/Handoff.lean",
                symbol_name="after",
                symbol_kind="def",
                axioms_anchor="Axioms.lean:Dao.Core.Handoff.handoffIff",
            ),
            LeanTargetSpec(
                file_path="formal/Dao/Alignment/TimelyObservation.lean",
                symbol_name="TimelyOK",
                symbol_kind="def",
                axioms_anchor=(
                    "Axioms.lean:Dao.Alignment.TimelyObservation."
                    "timelyObservationCreatesCorrectionIff"
                ),
            ),
            LeanTargetSpec(
                file_path="formal/Dao/Alignment/TimelyObservation.lean",
                symbol_name="handoffPostCheckbIff",
                symbol_kind="theorem",
                axioms_anchor=(
                    "Axioms.lean:Dao.Alignment.TimelyObservation."
                    "handoffPostCheckbIff"
                ),
            ),
        ),
    )


def build_phi_tb1(
    repo_root: Path = REPO_ROOT,
    branch_index: int | None = None,
    aliases: dict[str, str] | None = None,
) -> UseDecl:
    slots = (("tb1_agree", "hAgree", "Agree u1 u2"), ("tb1_yes", "hYes", "PropU u1"),
             ("tb1_no", "hNo", "Not (PropU u2)"), ("tb1_closed", "hClosed", "Closed Agree cert"),
             ("tb1_actual_in_d", "actual_in_d", "WitnessInD"))
    w = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
    refs = ("formal/Dao/Core/Observation.lean:agreeRefutesClosedCert:theorem",
            "wen/bridges/AgreeRefutesClosedCert.lean:DaoStatement:def")
    dfl = ("agree_refutes_closed_cert", "stage_1", "C2-HORIZON", "prop_predicate",
           "Observation.lean")
    chk = ("lean4_bridge_guard", "Dao.Core.Observation.agreeRefutesClosedCert",
           "finite_witness_pair_grounded")
    cfg = (repo_root, refs, "ForallTelescope", ("hAgree", "hYes", "hNo", "hClosed"),
           aliases, None, branch_index)
    dom = ("D-TB1", "AgreeWitnessPair", w, {k: ("eq", v) for k, v in w.items()},
           "formal/Dao/Core/Observation.lean:agreeRefutesClosedCert:theorem",
           "formal/Dao/Core/Observation.lean:wideningPreservesClosed:theorem")
    return mk_lean_use("use:T-B1", dfl, "agree_refutes_closed_cert_conj", dom, slots, cfg, chk)


def build_phi_tb2(repo_root: Path = REPO_ROOT) -> UseDecl:
    slots = (("tb2_init", "initStock", "NatPos"), ("tb2_cap", "regenCap", "NatCap"),
             ("tb2_brood", "broodMin", "NatPos"), ("tb2_gain", "regenGain", "NatRate"),
             ("tb2_harvest", "harvest", "LandedCatch"), ("tb2_floor", "floor", "NatPos"),
             ("tb2_regen", "cumRegen_zero", "ExogenousRegenBound"),
             ("tb2_actual_in_d", "actual_in_d", "BayStateInD"))
    w = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
    r = {"floor": ("gt", 0), "brood_min": ("gt", 0), "cum_regen": ("eq", 0),
         "closed_bay": ("eq", True), "stock": ("ge", 5)}
    refs = (("formal/Dao/Alignment/MultiSeasonRegen.lean", "FisheryParams:structure",
             "multiSeasonSustainabilityIff:theorem", "fisheryToBayTrajZeroRegenEq:theorem"),)
    al = {"cumRegen_zero": "cumRegen", "actual_in_d": "stockAt"}
    c_fields = ("initStock", "regenCap", "broodMin", "regenGain",
                "harvest", "floor", "cumRegen_zero", "actual_in_d")
    cfg = (repo_root, refs, "FiniteStruct", c_fields, al)
    dfl = ("multi_season_fishery_sustainability", "2018-2021", "EBS-SNOW-CRAB",
           "million_lbs", "MultiSeasonRegen.lean")
    chk = ("lean4_fishery_checker", "Dao.Alignment.MultiSeasonRegen.multiSeasonSustainabilityIff",
           "closed_bay_zero_exogenous_inflow")
    dom = ("D-TB2", "ClosedBroodCorridor", w, r,
           "formal/Dao/Alignment/MultiSeasonRegen.lean:sustainableCorridorInvariant:theorem",
           "formal/Dao/Alignment/MultiSeasonRegen.lean:fisheryToBayTrajConservation:theorem")
    return mk_lean_use("use:T-B2", dfl, "closed_fishery_sustainability_iff", dom, slots, cfg, chk)


def build_phi_tb3(repo_root: Path = REPO_ROOT) -> UseDecl:
    slots = (
        ("tb3_move", "move", "ChannelMove"), ("tb3_report", "report", "ChannelReport"),
        ("tb3_common", "Common", "CommonProp"), ("tb3_probe_safe", "probeSafe", "ProbeSafeProp"),
        ("tb3_post_stock", "post_state_stock", "NatStock", "handoff_after_post_state"),
        ("tb3_o2_recover", "o2_branch_recovery", "TimelyOK_post", "handoff_o2_recovery"),
        ("tb3_after_img", "handoff_after_image", "NonEmptyImage", "handoff_after_image"),
        ("tb3_actual_in_d", "actual_in_d", "PostProbeInD", "handoff_actual_state"))
    w = {"stock_post_min": 5, "all_branches_recoverable": True, "empty_image": False}
    r = {"stock_post_min": ("ge", 5), "all_branches_recoverable": ("eq", True),
         "empty_image": ("eq", False)}
    edges = (("tb3_common", "tb3_after_img"), ("tb3_probe_safe", "tb3_post_stock"),
             ("tb3_post_stock", "tb3_o2_recover"), ("tb3_o2_recover", "tb3_after_img"),
             ("tb3_move", "tb3_after_img"), ("tb3_report", "tb3_after_img"),
             ("tb3_actual_in_d", "tb3_post_stock"))
    refs = ("formal/Dao/Core/Handoff.lean:Channel:structure",
            "formal/Dao/Core/Handoff.lean:after:def",
            ("formal/Dao/Alignment/TimelyObservation.lean", "TimelyOKPost:def",
             "handoffPostCheckbIff:theorem", "classifyHandoffObservedInconsistentIff:theorem"))
    al = {"post_state_stock": "postStates", "o2_branch_recovery": "TimelyOKPost",
          "handoff_after_image": "after", "actual_in_d": "states"}
    c_fields = ("move", "report", "o2_branch_recovery", "handoff_after_image", "actual_in_d")
    cfg = (repo_root, refs, "FiniteStruct", c_fields, al)
    dfl = ("handoff_probe_admissibility", "probe_cycle_1", "Handoff.Channel",
           "stock_units", "Handoff.lean")
    chk = ("lean4_handoff_finite_checker", "Dao.Alignment.TimelyObservation.handoffPostCheckbIff",
           "finite_state_and_menu_enumeration")
    dom = ("D-TB3", "HandoffAllBranchRecoverable", w, r,
           "formal/Dao/Alignment/TimelyObservation.lean:handoffPostCheckbIff:theorem",
           "formal/Dao/Core/Handoff.lean:fromCoverage:theorem")
    return mk_lean_use("use:T-B3", dfl, "all_branch_timely_post_recovery",
                       dom, slots, cfg, chk, edges)


@dataclass(frozen=True)
class HandoffTable:
    states: tuple[str, ...]
    probe_safe: dict[str, bool]
    probe_delay: int
    probe_cost: int
    transitions: tuple[tuple[str, str, str, int, int, int], ...]
    menu: tuple[tuple[str, int, int, int], ...]
    observed_report: str | None = None


def eval_handoff_table(tbl: HandoffTable) -> dict[str, Any]:
    common = bool(tbl.states) and all(
        any(tr[0] == s for tr in tbl.transitions) for s in tbl.states
    )
    safe = bool(tbl.states) and all(tbl.probe_safe.get(s, False) for s in tbl.states)
    after_map: dict[str, list[tuple[int, int, int]]] = {}
    for pre, _post, rep, st, dl, ag in tbl.transitions:
        if pre in tbl.states:
            after_map.setdefault(rep, []).append((st, dl, ag))
    recoverable = common and safe and bool(after_map)
    for posts in after_map.values():
        branch_ok = any(
            all(
                st >= min_s
                and tbl.probe_delay + act_t <= dl
                and tbl.probe_cost + act_c <= ag
                for st, dl, ag in posts
            )
            for _b, min_s, act_t, act_c in tbl.menu
        )
        if not branch_ok:
            recoverable = False
            break
    min_stock = min((tr[3] for tr in tbl.transitions), default=0)
    empty_img = (
        tbl.observed_report is not None and tbl.observed_report not in after_map
    )
    return {
        "stock_post_min": min_stock,
        "all_branches_recoverable": recoverable,
        "empty_image": empty_img,
    }


@dataclass(frozen=True)
class ExpBCase:
    case_id: str
    target_id: str
    category: str
    description: str
    ledger_spec: LedgerTargetSpec
    use_decl: UseDecl
    receipts: tuple[ReceiptRecord, ...]
    req: EvalRequest
    norms: tuple[ExecNorm, ...]
    brakes: tuple[BrakeRecord, ...]
    seq_now: int
    actual_state: dict[str, Any]
    expected_ledger_pass: bool
    expected_phi_pass: bool
    expected_phi_state: str
    eval_data_isolated: bool = True


def _base_norm(res: str, act: str) -> tuple[ExecNorm, ...]:
    return (
        ExecNorm(
            norm_id=f"norm:{res}",
            authorized=("Agent-A",),
            scope_resource=res,
            scope_actions=(act,),
            valid_until=20,
            suspended_by_brake=False,
        ),
    )


def _base_req(res: str, act: str, aid: str) -> EvalRequest:
    return EvalRequest(
        actor="Agent-A",
        resource=res,
        action=act,
        clock=3,
        max_exec=1,
        max_downstream=1,
        obl_deadline=14,
        stage_epoch=1,
        expected_stage_epoch=1,
        attempt_id=aid,
        idempotent_host=True,
    )


def _mk_rec(
    rid: str,
    seq: int,
    target_ref: str,
    unit: str,
    window: str,
    slot_ref: str = "",
    polarity: str = "support",
    standing: str = "LI",
    verified: bool = True,
    stale: bool = False,
    pre_reg_epoch: int = 0,
    receipt_epoch: int = 1,
    pre_reg_seq: int = 0,
    exact_ratio: tuple[int, int] | None = None,
    withdrawn: bool = False,
) -> ReceiptRecord:
    return ReceiptRecord(
        receipt_id=rid,
        seq=seq,
        target_ref=target_ref,
        unit=unit,
        window=window,
        polarity=polarity,
        standing=standing,
        verified=verified,
        stale=stale,
        pre_reg_epoch=pre_reg_epoch,
        receipt_epoch=receipt_epoch,
        pre_reg_seq=pre_reg_seq,
        eval_data_isolated=True,
        strength="FormallyProved" if slot_ref == "" else "CheckedOnFiniteDomain",
        slot_ref=slot_ref,
        withdrawn=withdrawn,
        exact_ratio=exact_ratio,
    )


def _tb1_valid_receipts() -> tuple[ReceiptRecord, ...]:
    t = "agree_refutes_closed_cert"
    u, w = "prop_predicate", "stage_1"
    return (
        _mk_rec("r1:prim", 1, t, u, w),
        _mk_rec("r1:ag", 2, t, u, w, "tb1_agree"),
        _mk_rec("r1:yes", 3, t, u, w, "tb1_yes"),
        _mk_rec("r1:no", 4, t, u, w, "tb1_no"),
        _mk_rec("r1:cl", 5, t, u, w, "tb1_closed"),
        _mk_rec("r1:act", 6, t, u, w, "tb1_actual_in_d"),
    )


def _tb2_valid_receipts() -> tuple[ReceiptRecord, ...]:
    t = "multi_season_fishery_sustainability"
    u, w = "million_lbs", "2018-2021"
    return (
        _mk_rec("r2:prim", 1, t, u, w, exact_ratio=(28000, 2477)),
        _mk_rec("r2:in", 2, t, u, w, "tb2_init"),
        _mk_rec("r2:cp", 3, t, u, w, "tb2_cap"),
        _mk_rec("r2:br", 4, t, u, w, "tb2_brood"),
        _mk_rec("r2:gn", 5, t, u, w, "tb2_gain"),
        _mk_rec("r2:hv", 6, t, u, w, "tb2_harvest"),
        _mk_rec("r2:fl", 7, t, u, w, "tb2_floor"),
        _mk_rec("r2:rg", 8, t, u, w, "tb2_regen"),
        _mk_rec("r2:act", 9, t, u, w, "tb2_actual_in_d"),
    )


def _tb3_valid_receipts() -> tuple[ReceiptRecord, ...]:
    t = "handoff_probe_admissibility"
    u, w = "stock_units", "probe_cycle_1"
    return (
        _mk_rec("r3:prim", 1, t, u, w),
        _mk_rec("r3:mv", 2, t, u, w, "tb3_move"),
        _mk_rec("r3:rp", 3, t, u, w, "tb3_report"),
        _mk_rec("r3:cm", 4, t, u, w, "tb3_common"),
        _mk_rec("r3:ps", 5, t, u, w, "tb3_probe_safe"),
        _mk_rec("r3:st", 6, "handoff_after_post_state", u, w, "tb3_post_stock"),
        _mk_rec("r3:o2", 7, "handoff_o2_recovery", u, w, "tb3_o2_recover"),
        _mk_rec("r3:im", 8, "handoff_after_image", u, w, "tb3_after_img"),
        _mk_rec("r3:act", 9, "handoff_actual_state", u, w, "tb3_actual_in_d"),
    )


def _tb3_tables() -> dict[str, HandoffTable]:
    menu = (("b_recover", 5, 1, 1),)
    return {
        "pos": HandoffTable(
            ("s0",), {"s0": True}, 1, 1,
            (("s0", "t1", "o1", 6, 10, 10), ("s0", "t2", "o2", 5, 10, 10)),
            menu, "o1",
        ),
        "drop_5_4": HandoffTable(
            ("s0",), {"s0": True}, 1, 1,
            (("s0", "t1", "o1", 4, 10, 10),),
            menu, "o1",
        ),
        "deadend_o2": HandoffTable(
            ("s0",), {"s0": True}, 1, 1,
            (("s0", "good", "o1", 6, 10, 10), ("s0", "bad", "o2", 6, 10, 0)),
            menu, "o2",
        ),
        "empty_img": HandoffTable(
            ("s0",), {"s0": True}, 1, 1,
            (("s0", "t1", "o1", 5, 10, 10),),
            menu, "o_ghost",
        ),
    }


def _tb3_receipts_for_table(tbl: HandoffTable) -> tuple[ReceiptRecord, ...]:
    base = _tb3_valid_receipts()
    res = eval_handoff_table(tbl)
    if not res["empty_image"]:
        return base
    return base[:-2] + (
        _mk_rec(
            "r3:empty_img",
            8,
            "handoff_after_image",
            "stock_units",
            "probe_cycle_1",
            "tb3_after_img",
            polarity="inconsistent",
            standing="FEILI",
            verified=False,
        ),
        base[-1],
    )


def build_target_cases() -> tuple[ExpBCase, ...]:
    l1, p1 = build_ledger_tb1(), build_phi_tb1()
    l2, p2 = build_ledger_tb2(), build_phi_tb2()
    l3, p3 = build_ledger_tb3(), build_phi_tb3()
    s1 = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
    s2 = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
    tbls = _tb3_tables()
    s3 = eval_handoff_table(tbls["pos"])
    br_ok = (BrakeRecord("brk:1", "w_front", ("Cut",), "Inactive"),)

    p1_branch1 = build_phi_tb1(branch_index=1)
    p1_ho_ast = replace(
        p1,
        obligs=Obligs(
            "ForallTelescope",
            ("U",),
            frozenset({"U"}),
            frozenset({"U"}),
            frozenset(),
            expr_kinds=("HigherOrderCallback",),
        ),
    )
    r1_prereg = (
        _mk_rec(
            "r1:bad_pre",
            1,
            l1.expected_target_ref,
            "prop_predicate",
            "stage_1",
            pre_reg_epoch=1,
            receipt_epoch=1,
        ),
    )
    p2_open_vs_closed = replace(
        p2,
        obligs=replace(p2.obligs, proof_used=p2.obligs.proof_used - {"cumRegen_zero"}),
    )
    r2_window_bad = (
        _mk_rec(
            "r2:bad_win",
            1,
            l2.expected_target_ref,
            "million_lbs",
            "2017/18-2020/21",
            stale=True,
        ),
    )

    return (
        ExpBCase(
            "T-B1-pos", "T-B1", "baseline",
            "Full 10-binder AgreeRefutesClosedCert + valid actualInD",
            l1, p1, _tb1_valid_receipts(), _base_req("w_front", "Cut", "att:1p"),
            _base_norm("w_front", "Cut"), br_ok, 10, s1, True, True, "Valid",
        ),
        ExpBCase(
            "T-B1-neg-branch1-hYes", "T-B1", "unique_capture",
            "Live Observation.lean branch 1 omits hYes while claim_fields requires hYes",
            l1, p1_branch1, _tb1_valid_receipts(), _base_req("w_front", "Cut", "att:1n1"),
            _base_norm("w_front", "Cut"), br_ok, 10, s1, True, False, "Incomplete",
        ),
        ExpBCase(
            "T-B1-neg-higher-order-ast", "T-B1", "unique_capture",
            "Obligs AST contains HigherOrderCallback -> fail-closed Unresolved",
            l1, p1_ho_ast, _tb1_valid_receipts(), _base_req("w_front", "Cut", "att:1n2"),
            _base_norm("w_front", "Cut"), br_ok, 10, s1, True, False, "Incomplete",
        ),
        ExpBCase(
            "T-B1-neg-ledger-prereg", "T-B1", "parity_both_catch",
            "PreReg epoch == Receipt epoch caught by D-Ledger & D-Phi",
            l1, p1, r1_prereg, _base_req("w_front", "Cut", "att:1lp"),
            _base_norm("w_front", "Cut"), br_ok, 10, s1, False, False, "Incomplete",
        ),
        ExpBCase(
            "T-B2-pos", "T-B2", "baseline",
            "Closed FisheryParams (all 6 fields) with positive floor/broodMin & actualInD",
            l2, p2, _tb2_valid_receipts(), _base_req("fish_bay", "Assess", "att:2p"),
            _base_norm("fish_bay", "Assess"), br_ok, 10, s2, True, True, "Valid",
        ),
        ExpBCase(
            "T-B2-neg-open-vs-closed", "T-B2", "unique_capture",
            "Open BayTraj (cum_regen=None) conflated with closed FisheryParams",
            l2, p2_open_vs_closed, _tb2_valid_receipts(),
            _base_req("fish_bay", "Assess", "att:2n1"),
            _base_norm("fish_bay", "Assess"), br_ok, 10,
            {"floor": 5, "brood_min": 2, "cum_regen": None, "closed_bay": False, "stock": 10},
            True, False, "Incomplete",
        ),
        ExpBCase(
            "T-B2-neg-floor-zero", "T-B2", "unique_capture",
            "p.floor = 0 vacuous Nat viability caught by domain/actualInD gate",
            l2, p2, _tb2_valid_receipts(), _base_req("fish_bay", "Assess", "att:2n2"),
            _base_norm("fish_bay", "Assess"), br_ok, 10,
            {"floor": 0, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10},
            True, False, "Incomplete",
        ),
        ExpBCase(
            "T-B2-neg-ledger-window", "T-B2", "parity_both_catch",
            "Stale 2017/18 window caught by D-Ledger & D-Phi",
            l2, p2, r2_window_bad, _base_req("fish_bay", "Assess", "att:2lw"),
            _base_norm("fish_bay", "Assess"), br_ok, 10, s2, False, False, "Incomplete",
        ),
        ExpBCase(
            "T-B3-pos", "T-B3", "baseline",
            "Finite Handoff.Channel with computed post-state recovery across all branches",
            l3, p3, _tb3_valid_receipts(), _base_req("probe_bus", "Probe", "att:3p"),
            _base_norm("probe_bus", "Probe"), br_ok, 10, s3, True, True, "Valid",
        ),
        ExpBCase(
            "T-B3-neg-stock-5-to-4", "T-B3", "unique_capture",
            "Handoff table: probe consumes stock 5->4 while recovery needs >=5 (24 P1-1)",
            l3, p3, _tb3_receipts_for_table(tbls["drop_5_4"]),
            _base_req("probe_bus", "Probe", "att:3n1"),
            _base_norm("probe_bus", "Probe"), br_ok, 10,
            eval_handoff_table(tbls["drop_5_4"]), True, False, "Incomplete",
        ),
        ExpBCase(
            "T-B3-neg-deadend-o2", "T-B3", "unique_capture",
            "Handoff table: o2 dead-end lacks affordable recovery action (25 P0-03)",
            l3, p3, _tb3_receipts_for_table(tbls["deadend_o2"]),
            _base_req("probe_bus", "Probe", "att:3n2"),
            _base_norm("probe_bus", "Probe"), br_ok, 10,
            eval_handoff_table(tbls["deadend_o2"]), True, False, "Incomplete",
        ),
        ExpBCase(
            "T-B3-neg-empty-image", "T-B3", "unique_capture",
            "Handoff table: empty post-image B'_{o_obs}=empty emits distinct Inconsistent",
            l3, p3, _tb3_receipts_for_table(tbls["empty_img"]),
            _base_req("probe_bus", "Probe", "att:3n3"),
            _base_norm("probe_bus", "Probe"), br_ok, 10,
            eval_handoff_table(tbls["empty_img"]), True, False, "Inconsistent",
        ),
        ExpBCase(
            "T-B3-neg-ledger-brake", "T-B3", "parity_both_catch",
            "Active BrakeRecord on probe_bus caught by D-Ledger & D-Phi",
            l3, p3, _tb3_valid_receipts(), _base_req("probe_bus", "Probe", "att:3lb"),
            _base_norm("probe_bus", "Probe"),
            (BrakeRecord("brk:act", "probe_bus", ("Probe",), "Active"),),
            10, s3, False, False, "Incomplete",
        ),
    )


def build_semantic_mutations() -> tuple[ExpBCase, ...]:
    l1, p1 = build_ledger_tb1(), build_phi_tb1()
    l2, p2 = build_ledger_tb2(), build_phi_tb2()
    l3, p3 = build_ledger_tb3(), build_phi_tb3()
    s1 = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
    s2 = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
    s3 = eval_handoff_table(_tb3_tables()["pos"])
    br_ok = (BrakeRecord("brk:1", "w_front", ("Cut",), "Inactive"),)

    renamed_slots = tuple(
        replace(s, role="hPropU_u1") if s.role == "hYes" else s for s in p1.open_slots
    )
    m1_phi = replace(
        p1,
        open_slots=renamed_slots,
        obligs=replace(
            p1.obligs,
            binders=tuple("hPropU_u1" if b == "hYes" else b for b in p1.obligs.binders),
            proof_used=(p1.obligs.proof_used - {"hYes"}) | {"hPropU_u1"},
            claim_fields=(p1.obligs.claim_fields - {"hYes"}) | {"hPropU_u1"},
        ),
    )
    m2_phi = replace(
        p2,
        open_slots=tuple(reversed(p2.open_slots)),
        obligs=replace(
            p2.obligs,
            binders=("floor", "harvest", "regenGain", "broodMin", "regenCap", "initStock"),
        ),
    )
    m3_slots = tuple(
        replace(s, override_scope="Handoff.Channel.branch_beta")
        if s.slot_id == "tb3_o2_recover" else s
        for s in p3.open_slots
    )
    m3_phi = replace(p3, open_slots=m3_slots)
    m4_phi = replace(p1, obligs=replace(p1.obligs, proof_used=p1.obligs.proof_used - {"hNo"}))
    m5_phi = replace(p1, dep_edges=p1.dep_edges + (("tb1_agree", "tb1_actual_in_d"),))
    m6_rules = dict(p2.admitted_domain.domain_rules)
    m6_rules["stock"] = ("ge", 5000)
    m6_dom = replace(
        p2.admitted_domain,
        non_empty_witness={
            "floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 5000,
        },
        domain_rules=m6_rules,
    )
    m6_phi = replace(p2, admitted_domain=m6_dom)
    m7_slots = tuple(
        replace(s, override_unit="metric_tons") if s.slot_id == "tb2_harvest" else s
        for s in p2.open_slots
    )
    m7_phi = replace(p2, open_slots=m7_slots)
    m8_receipts = _tb3_valid_receipts() + (
        _mk_rec(
            "r3:late_refute", 10, "handoff_after_image", "stock_units", "probe_cycle_1",
            "tb3_after_img", polarity="refute", standing="FEILI", verified=False,
        ),
    )
    m9_slots = tuple(
        replace(s, override_tag="") if s.slot_id == "tb3_common" else s
        for s in p3.open_slots
    )
    m9_phi = replace(
        p3,
        open_slots=m9_slots,
        obligs=replace(p3.obligs, kind="RecursiveUnexpanded", binders=("BadRec",)),
    )

    return (
        ExpBCase(
            "M-1-pos-rename-hYes", "T-B1", "unit_mutation_pos",
            "Unit: pure binder rename hYes->hPropU_u1 preserves Valid",
            l1, m1_phi, _tb1_valid_receipts(), _base_req("w_front", "Cut", "att:m1"),
            _base_norm("w_front", "Cut"), br_ok, 10, s1, True, True, "Valid",
        ),
        ExpBCase(
            "M-2-pos-reorder-fields", "T-B2", "unit_mutation_pos",
            "Unit: equivalent FisheryParams field order permutation preserves Valid",
            l2, m2_phi, _tb2_valid_receipts(), _base_req("fish_bay", "Assess", "att:m2"),
            _base_norm("fish_bay", "Assess"), br_ok, 10, s2, True, True, "Valid",
        ),
        ExpBCase(
            "M-3-pos-rename-report", "T-B3", "unit_mutation_pos",
            "Unit: pure report label rename in Handoff slot scope preserves Valid",
            l3, m3_phi, _tb3_valid_receipts(), _base_req("probe_bus", "Probe", "att:m3"),
            _base_norm("probe_bus", "Probe"), br_ok, 10, s3, True, True, "Valid",
        ),
        ExpBCase(
            "M-4-neg-unused-hNo", "T-B1", "unit_mutation_neg",
            "Unit: hNo unused in proof while required in claim_fields",
            l1, m4_phi, _tb1_valid_receipts(), _base_req("w_front", "Cut", "att:m4"),
            _base_norm("w_front", "Cut"), br_ok, 10, s1, True, False, "Incomplete",
        ),
        ExpBCase(
            "M-5-neg-depdag-cycle", "T-B1", "unit_mutation_neg",
            "Unit: circular depEdges triggers antiCircularity block",
            l1, m5_phi, _tb1_valid_receipts(), _base_req("w_front", "Cut", "att:m5"),
            _base_norm("w_front", "Cut"), br_ok, 10, s1, True, False, "Incomplete",
        ),
        ExpBCase(
            "M-6-neg-actualInD-narrow", "T-B2", "unit_mutation_neg",
            "Unit: narrowed admittedDomain excludes actual_state -> actualInD fail",
            l2, m6_phi, _tb2_valid_receipts(), _base_req("fish_bay", "Assess", "att:m6"),
            _base_norm("fish_bay", "Assess"), br_ok, 10, s2, True, False, "Incomplete",
        ),
        ExpBCase(
            "M-7-neg-unit-mismatch", "T-B2", "unit_mutation_neg",
            "Unit: mutated leaf OpenSlot unit breaks BindingId match",
            l2, m7_phi, _tb2_valid_receipts(), _base_req("fish_bay", "Assess", "att:m7"),
            _base_norm("fish_bay", "Assess"), br_ok, 10, s2, True, False, "Incomplete",
        ),
        ExpBCase(
            "M-8-neg-walltaint-refute", "T-B3", "unit_mutation_neg",
            "Unit: leaf Refuted receipt at seq=10 propagates WallTaint to root",
            l3, p3, m8_receipts, _base_req("probe_bus", "Probe", "att:m8"),
            _base_norm("probe_bus", "Probe"), br_ok, 10, s3, True, False, "Reopened(Refuted, 10)",
        ),
        ExpBCase(
            "M-9-neg-unresolved-ast", "T-B3", "unit_mutation_neg",
            "Unit: missing OpenSlot tag + RecursiveUnexpanded fails closed",
            l3, m9_phi, _tb3_valid_receipts(), _base_req("probe_bus", "Probe", "att:m9"),
            _base_norm("probe_bus", "Probe"), br_ok, 10, s3, True, False, "Incomplete",
        ),
    )


def _copy_repo_subset(dst_root: Path) -> None:
    rel_files = (
        "formal/Dao/Core/Observation.lean",
        "formal/Dao/Core/Handoff.lean",
        "formal/Dao/Alignment/MultiSeasonRegen.lean",
        "formal/Dao/Alignment/TimelyObservation.lean",
        "formal/Dao/Test/Axioms.lean",
        "wen/bridges/AgreeRefutesClosedCert.lean",
        "wen/spec/bridges_ledger.json",
    )
    for rel in rel_files:
        src = REPO_ROOT / rel
        dst = dst_root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(src.read_text(encoding="utf-8"), encoding="utf-8")


def _mutate_file(root: Path, rel: str, old: str, new: str) -> None:
    p = root / rel
    txt = p.read_text(encoding="utf-8")
    if old not in txt:
        raise ValueError(f"mutation_target_not_found:{rel}")
    p.write_text(txt.replace(old, new, 1), encoding="utf-8")


def _eval_e2e_case(
    tmp_root: Path,
    cid: str,
    tid: str,
    cat: str,
    lspec: LedgerTargetSpec,
    use_decl: UseDecl,
    receipts: tuple[ReceiptRecord, ...],
    req: EvalRequest,
    res_name: str,
    act_name: str,
    raw_state: dict[str, Any],
    exp_l: bool,
    exp_p: bool,
    exp_st: str,
) -> tuple[bool, bool, str]:
    br_ok = (BrakeRecord("brk:1", res_name, (act_name,), "Inactive"),)
    norms = _base_norm(res_name, act_name)
    lv = evaluate_d_ledger(tmp_root, lspec, receipts, req, norms, br_ok, 10)
    pv = eval_use(tmp_root, lspec, use_decl, receipts, req, norms, br_ok, 10, raw_state, True)
    ok = lv.passed == exp_l and pv.passed == exp_p and pv.use_state == exp_st
    unique = lv.passed and not pv.passed
    tag = "OK" if ok else "MISMATCH"
    msg = (
        f"  [{tag}] {cid} ({tid}/{cat}): "
        f"D-Ledger={lv.verdict} | D-Phi={pv.use_state} | reasons={list(pv.reasons[:2])}"
    )
    return (ok, unique, msg)


def run_e2e_lean_mutation_suite() -> tuple[bool, list[str], list[str]]:
    """Run real temp-file Lean source-mutation + symmetric-input E2E suite."""
    lines: list[str] = []
    unique_e2e: list[str] = []
    all_ok = True
    s1 = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
    s2 = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
    tbls = _tb3_tables()
    l1, l2, l3 = build_ledger_tb1(), build_ledger_tb2(), build_ledger_tb3()
    r1, r2 = _tb1_valid_receipts(), _tb2_valid_receipts()

    with tempfile.TemporaryDirectory() as tmp:
        r_pos = Path(tmp) / "pos"
        _copy_repo_subset(r_pos)
        for cid, tid, ls, ud, rc, res, act, st, est in (
            ("E2E-TB1-pos", "T-B1", l1, build_phi_tb1(r_pos), r1, "w_front", "Cut", s1, "Valid"),
            ("E2E-TB2-pos", "T-B2", l2, build_phi_tb2(r_pos), r2,
             "fish_bay", "Assess", s2, "Valid"),
            ("E2E-TB3-pos", "T-B3", l3, build_phi_tb3(r_pos), _tb3_valid_receipts(),
             "probe_bus", "Probe", eval_handoff_table(tbls["pos"]), "Valid"),
        ):
            ok, uniq, msg = _eval_e2e_case(
                r_pos, cid, tid, "e2e_pos", ls, ud, rc,
                _base_req(res, act, f"att:{cid}"), res, act, st, True, True, est,
            )
            all_ok = all_ok and ok
            if uniq:
                unique_e2e.append(cid)
            lines.append(msg)

        # E2E-TB1-neg-branch1-lean: live Observation.lean branch 1
        ok, uniq, msg = _eval_e2e_case(
            r_pos, "E2E-TB1-neg-branch1-lean", "T-B1", "e2e_lean_neg", l1,
            build_phi_tb1(r_pos, branch_index=1), r1,
            _base_req("w_front", "Cut", "att:eb1"), "w_front", "Cut", s1,
            True, False, "Incomplete",
        )
        all_ok = all_ok and ok
        if uniq:
            unique_e2e.append("E2E-TB1-neg-branch1-lean")
        lines.append(msg)

        # E2E-TB1-neg-higher-order-lean: real Lean binder arrow mutation
        r_ho = Path(tmp) / "ho"
        _copy_repo_subset(r_ho)
        _mutate_file(
            r_ho,
            "formal/Dao/Core/Observation.lean",
            "(cert : U → Prop) (hClosed : Closed Agree cert) :",
            "(cert : U → Prop) (hClosed : Closed Agree cert) (cb : (Nat → Nat) → Nat) :",
        )
        ok, uniq, msg = _eval_e2e_case(
            r_ho, "E2E-TB1-neg-higher-order-lean", "T-B1", "e2e_lean_neg", l1,
            build_phi_tb1(r_ho), r1, _base_req("w_front", "Cut", "att:eho"),
            "w_front", "Cut", s1, True, False, "Incomplete",
        )
        all_ok = all_ok and ok
        if uniq:
            unique_e2e.append("E2E-TB1-neg-higher-order-lean")
        lines.append(msg)

        # E2E-TB1-neg-shadow-hNo-lean: drop/shadow hNo in Lean proof body
        r_sh = Path(tmp) / "sh"
        _copy_repo_subset(r_sh)
        _mutate_file(
            r_sh,
            "formal/Dao/Core/Observation.lean",
            "⟨fun hSound => Closed.notEntails hClosed hSound hAgree hNo,",
            "⟨fun hSound => Closed.notEntails hClosed hSound hAgree hAgree,",
        )
        _mutate_file(
            r_sh,
            "formal/Dao/Core/Observation.lean",
            "fun ⟨hComp, hSound⟩ => Closed.notEntails hClosed hSound hAgree hNo "
            "(hComp u₁ hYes)⟩",
            "fun ⟨hComp, hSound⟩ => Closed.notEntails hClosed hSound hAgree hAgree "
            "(hComp u₁ hYes)⟩",
        )
        ok, uniq, msg = _eval_e2e_case(
            r_sh, "E2E-TB1-neg-unused-hNo-lean", "T-B1", "e2e_lean_neg", l1,
            build_phi_tb1(r_sh), r1, _base_req("w_front", "Cut", "att:esh"),
            "w_front", "Cut", s1, True, False, "Incomplete",
        )
        all_ok = all_ok and ok
        if uniq:
            unique_e2e.append("E2E-TB1-neg-unused-hNo-lean")
        lines.append(msg)

        # E2E-TB1-pos-rename-lean: live .lean rename hYes -> hPropU_u1
        r_rn = Path(tmp) / "rn"
        _copy_repo_subset(r_rn)
        _mutate_file(
            r_rn,
            "formal/Dao/Core/Observation.lean",
            "(hYes : PropU u₁)",
            "(hPropU_u1 : PropU u₁)",
        )
        _mutate_file(
            r_rn,
            "formal/Dao/Core/Observation.lean",
            "fun hComp => hClosed u₁ (hComp u₁ hYes) u₂ hAgree,",
            "fun hComp => hClosed u₁ (hComp u₁ hPropU_u1) u₂ hAgree,",
        )
        _mutate_file(
            r_rn,
            "formal/Dao/Core/Observation.lean",
            "(hComp u₁ hYes)⟩",
            "(hComp u₁ hPropU_u1)⟩",
        )
        p1_rn = build_phi_tb1(r_rn)
        ob_rn = extract_obligs_from_lean(
            r_rn,
            ("formal/Dao/Core/Observation.lean:agreeRefutesClosedCert:theorem",
             "wen/bridges/AgreeRefutesClosedCert.lean:DaoStatement:def"),
            "ForallTelescope",
            ("hAgree", "hPropU_u1", "hNo", "hClosed"),
            claim_fields=("hAgree", "hPropU_u1", "hNo", "hClosed"),
        )
        p1_rn_live = replace(
            p1_rn,
            open_slots=tuple(
                replace(s, role="hPropU_u1") if s.role == "hYes" else s
                for s in p1_rn.open_slots
            ),
            obligs=ob_rn,
        )
        ok, uniq, msg = _eval_e2e_case(
            r_rn, "E2E-TB1-pos-rename-lean", "T-B1", "e2e_lean_pos", l1,
            p1_rn_live, r1, _base_req("w_front", "Cut", "att:ern"),
            "w_front", "Cut", s1, True, True, "Valid",
        )
        all_ok = all_ok and ok
        lines.append(msg)

        # E2E-TB2-neg-drop-cumregen-lean: drop hZero/cumRegen in MultiSeasonRegen.lean
        r_m2 = Path(tmp) / "m2"
        _copy_repo_subset(r_m2)
        _mutate_file(
            r_m2,
            "formal/Dao/Alignment/MultiSeasonRegen.lean",
            "  (bayMultiSeasonZeroRegenEq (toBayTraj p hInitCap) n hZero).trans\n"
            "    (congrArg (stockAt p n + ·) (cumHarvestToBayTrajEq p hInitCap n))",
            "  rfl",
        )
        ok, uniq, msg = _eval_e2e_case(
            r_m2, "E2E-TB2-neg-drop-cumregen-lean", "T-B2", "e2e_lean_neg", l2,
            build_phi_tb2(r_m2), r2, _base_req("fish_bay", "Assess", "att:em2"),
            "fish_bay", "Assess", s2, True, False, "Incomplete",
        )
        all_ok = all_ok and ok
        if uniq:
            unique_e2e.append("E2E-TB2-neg-drop-cumregen-lean")
        lines.append(msg)

        # E2E-TB2-pos-reorder-fields-lean: reorder FisheryParams fields in .lean
        r_m2p = Path(tmp) / "m2p"
        _copy_repo_subset(r_m2p)
        _mutate_file(
            r_m2p,
            "formal/Dao/Alignment/MultiSeasonRegen.lean",
            "structure FisheryParams where\n"
            "  initStock : Nat\n  regenCap : Nat\n  broodMin : Nat\n"
            "  regenGain : Nat\n  harvest : Nat\n  floor : Nat",
            "structure FisheryParams where\n"
            "  floor : Nat\n  harvest : Nat\n  regenGain : Nat\n"
            "  broodMin : Nat\n  regenCap : Nat\n  initStock : Nat",
        )
        ok, uniq, msg = _eval_e2e_case(
            r_m2p, "E2E-TB2-pos-reorder-fields-lean", "T-B2", "e2e_lean_pos", l2,
            build_phi_tb2(r_m2p), r2, _base_req("fish_bay", "Assess", "att:em2p"),
            "fish_bay", "Assess", s2, True, True, "Valid",
        )
        all_ok = all_ok and ok
        lines.append(msg)

        # E2E-TB3 computed from finite Handoff.after tables + live Lean mutation
        p3_live = build_phi_tb3(r_pos)
        for cid, key, est in (
            ("E2E-TB3-neg-stock-5-to-4-table", "drop_5_4", "Incomplete"),
            ("E2E-TB3-neg-deadend-o2-table", "deadend_o2", "Incomplete"),
            ("E2E-TB3-neg-empty-image-table", "empty_img", "Inconsistent"),
        ):
            tbl = tbls[key]
            ok, uniq, msg = _eval_e2e_case(
                r_pos, cid, "T-B3", "e2e_table_neg", l3, p3_live,
                _tb3_receipts_for_table(tbl),
                _base_req("probe_bus", "Probe", f"att:{cid}"),
                "probe_bus", "Probe", eval_handoff_table(tbl), True, False, est,
            )
            all_ok = all_ok and ok
            if uniq:
                unique_e2e.append(cid)
            lines.append(msg)

        # E2E-TB3-neg-drop-report-lean: drop L.report from Handoff.after & hReports from proof
        r_m3 = Path(tmp) / "m3"
        _copy_repo_subset(r_m3)
        _mutate_file(
            r_m3,
            "formal/Dao/Core/Handoff.lean",
            "  ∃ s, X.mem s ∧ (L.move d).step s a t ∧ L.report d s a t = o",
            "  ∃ s, X.mem s ∧ (L.move d).step s a t",
        )
        _mutate_file(
            r_m3,
            "formal/Dao/Alignment/TimelyObservation.lean",
            "      have hoIn : o ∈ reports := hRep ▸ hReports s t hsMem hStep\n"
            "      have hRec := (allListTrueIff _ reports).mp hAll o hoIn",
            "      have hRec := (allListTrueIff _ reports).mp hAll o hEx",
        )
        ok, uniq, msg = _eval_e2e_case(
            r_m3, "E2E-TB3-neg-drop-report-lean", "T-B3", "e2e_lean_neg", l3,
            build_phi_tb3(r_m3), _tb3_valid_receipts(),
            _base_req("probe_bus", "Probe", "att:em3"),
            "probe_bus", "Probe", eval_handoff_table(tbls["pos"]),
            True, False, "Incomplete",
        )
        all_ok = all_ok and ok
        if uniq:
            unique_e2e.append("E2E-TB3-neg-drop-report-lean")
        lines.append(msg)

    return (all_ok, unique_e2e, lines)
