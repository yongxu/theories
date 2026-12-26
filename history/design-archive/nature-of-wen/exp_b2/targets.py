"""Real Lean-native targets (T-B1..T-B3) and well-typed #[]-axiom --file mutations for Exp B2.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path
import tempfile
from typing import Any

from common import (
    REPO_ROOT,
    BindingId,
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffTable,
    ReceiptRecord,
    SemanticKey,
    compute_evidence_digest,
    compute_source_digest,
    compute_type_digest,
    eval_handoff_table,
    run_phi_export,
    sha256_file,
    sha256_json,
)
from d_ledger import (
    TAINT_EFF,
    TAINT_S2,
    LeanKernelTarget,
    LedgerTargetSpec,
    evaluate_d_ledger,
)
from d_phi import (
    AdmittedDomain,
    DomainAnchor,
    EffDischarge,
    UseDecl,
    evaluate_d_phi,
)


class ModuleBundleCache:
    def __init__(self) -> None:
        self._modules: dict[str, dict[str, Any]] = {}
        self._decl_map: dict[str, dict[str, dict[str, Any]]] = {}

    def load_module(self, module: str) -> dict[str, dict[str, Any]]:
        if module not in self._modules:
            bundle = run_phi_export(("--module", module))
            self._modules[module] = bundle
            for d in bundle.get("declarations", []):
                if isinstance(d, dict) and "declName" in d:
                    self._decl_map[d["declName"]] = {
                        "elaborated": bundle.get("elaborated", False),
                        "source": "module",
                        "module": module,
                        "declarations": [d],
                    }
        return self._decl_map

    def decl(self, module: str, decl_name: str) -> dict[str, Any]:
        self.load_module(module)
        b = self._decl_map.get(decl_name)
        if b is None or not b["declarations"]:
            raise RuntimeError(f"missing_exported_decl:{module}:{decl_name}")
        return b["declarations"][0]

    def bundles_for(self, pairs: tuple[tuple[str, str], ...]) -> dict[str, dict[str, Any]]:
        out: dict[str, dict[str, Any]] = {}
        for mod, dn in pairs:
            self.load_module(mod)
            if dn in self._decl_map:
                out[dn] = self._decl_map[dn]
        return out


def _file_source_digest(rel_path: str) -> str:
    return sha256_file(REPO_ROOT / rel_path)


def _mk_binding(
    module: str,
    decl_obj: dict[str, Any],
    binder_index: int,
    source_digest: str,
    semantic_key: SemanticKey,
) -> BindingId:
    binders = decl_obj.get("binders", [])
    if not isinstance(binders, list) or not (0 <= binder_index < len(binders)):
        raise ValueError(f"binder_index_out_of_range:{decl_obj.get('declName')}:{binder_index}")
    b = binders[binder_index]
    return BindingId(
        module=module,
        decl_name=str(decl_obj["declName"]),
        decl_kind=str(decl_obj["declKind"]),
        binder_index=binder_index,
        binder_name=str(b["name"]),
        source_digest=source_digest,
        type_digest=compute_type_digest(decl_obj),
        semantic_key=semantic_key,
        fvar_id=str(b["fvarId"]),
    )


def _mk_receipt(
    rid: str,
    seq: int,
    bid: BindingId,
    binder_count: int,
    unit: str,
    window: str,
    payload: dict[str, Any],
    slot_ref: str = "",
    polarity: str = "support",
    standing: str = "LI",
    verified: bool = True,
    stale: bool = False,
    discharged: bool = True,
    reason: str = "kernel_verified",
    exact_ratio: tuple[int, int] | None = None,
    actual_state_digest: str = "",
    domain_digest: str = "",
    handoff_evidence_digest: str = "",
    withdrawn: bool = False,
) -> ReceiptRecord:
    return ReceiptRecord(
        receipt_id=rid,
        seq=seq,
        binding_id=bid,
        target=bid.decl_name,
        evidence_digest=compute_evidence_digest(bid.decl_name, payload),
        expected_payload=payload,
        binder_count=binder_count,
        discharged=discharged,
        reason=reason,
        unit=unit,
        window=window,
        polarity=polarity,
        standing=standing,
        verified=verified,
        stale=stale,
        pre_reg_epoch=0,
        receipt_epoch=1,
        pre_reg_seq=1,
        eval_data_isolated=True,
        strength="FormallyProved",
        slot_ref=slot_ref,
        withdrawn=withdrawn,
        exact_ratio=exact_ratio,
        actual_state_digest=actual_state_digest,
        domain_digest=domain_digest,
        handoff_evidence_digest=handoff_evidence_digest,
    )


def _tb1_bindings(cache: ModuleBundleCache) -> dict[str, Any]:
    d_obs = cache.decl("Dao.Core.Observation", "Dao.Core.Observation.agreeRefutesClosedCert")
    d_wid = cache.decl("Dao.Core.Observation", "Dao.Core.Observation.wideningPreservesClosed")
    d_ser = cache.decl(
        "Dao.Core.SerialStream",
        "Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge",
    )
    d_cov = cache.decl(
        "Dao.Core.SerialStream",
        "Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe",
    )
    sd_obs = _file_source_digest("formal/Dao/Core/Observation.lean")
    sd_ser = _file_source_digest("formal/Dao/Core/SerialStream.lean")
    sk = lambda role, ty: SemanticKey(
        "agree_refutes_closed_cert",
        1,
        role,
        "C2-HORIZON",
        "prop_predicate",
        "Observation+SerialStream",
        ty,
    )
    bids = {
        "tb1_agree": _mk_binding(
            "Dao.Core.Observation", d_obs, 5, sd_obs, sk("hAgree", "Agree u1 u2"),
        ),
        "tb1_yes": _mk_binding("Dao.Core.Observation", d_obs, 6, sd_obs, sk("hYes", "PropU u1")),
        "tb1_no": _mk_binding(
            "Dao.Core.Observation", d_obs, 7, sd_obs, sk("hNo", "Not (PropU u2)"),
        ),
        "tb1_closed": _mk_binding(
            "Dao.Core.Observation", d_obs, 9, sd_obs, sk("hClosed", "Closed Agree cert"),
        ),
        "tb1_mig": _mk_binding(
            "Dao.Core.SerialStream", d_ser, 15, sd_ser, sk("mig", "StageMigration"),
        ),
        "tb1_actual_in_d": _mk_binding(
            "Dao.Core.SerialStream", d_cov, 15, sd_ser, sk("actual_in_d", "WitnessInD"),
        ),
    }
    return {
        "d_obs": d_obs,
        "d_wid": d_wid,
        "d_ser": d_ser,
        "d_cov": d_cov,
        "sd_obs": sd_obs,
        "sd_ser": sd_ser,
        "bids": bids,
    }


def build_ledger_tb1(cache: ModuleBundleCache) -> LedgerTargetSpec:
    b = _tb1_bindings(cache)
    return LedgerTargetSpec(
        target_id="T-B1",
        expected_target_ref="agree_refutes_closed_cert",
        expected_unit="prop_predicate",
        expected_window="stage_1",
        expected_polarity="support",
        lean_targets=(
            LeanKernelTarget(
                "Dao.Core.Observation",
                "Dao.Core.Observation.agreeRefutesClosedCert",
                "theorem",
                b["sd_obs"],
                10,
                "And",
                expected_type_digest=compute_type_digest(b["d_obs"]),
                required_used_indices=tuple(range(10)),
                required_conclusion_indices=(0, 2, 3, 4, 8),
                required_branch_indices=(
                    (0, (0, 1, 2, 3, 5, 7, 8, 9)),
                    (1, (0, 2, 3, 4, 5, 6, 8, 9)),
                    (2, tuple(range(10))),
                ),
                allowed_predicate_indices=(1, 2, 8),
            ),
            LeanKernelTarget(
                "Dao.Core.SerialStream",
                "Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge",
                "theorem",
                b["sd_ser"],
                18,
                "And",
                expected_type_digest=compute_type_digest(b["d_ser"]),
                required_used_indices=tuple(range(18)),
                required_conclusion_indices=(0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 16),
                required_branch_indices=(
                    (0, (0, 1, 15, 16, 17)),
                    (1, (6, 9, 12, 13, 15, 16, 17)),
                ),
                allowed_predicate_indices=(8, 9, 11, 12, 13, 14),
            ),
            LeanKernelTarget(
                "Dao.Core.SerialStream",
                "Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe",
                "theorem",
                b["sd_ser"],
                18,
                "PropConst:Dao.Core.Persistence.ViabilityKernel",
                expected_type_digest=compute_type_digest(b["d_cov"]),
                required_used_indices=(0, 1, 4, 9, 14, 15),
                required_conclusion_indices=(0, 1, 4, 9, 14),
                allowed_predicate_indices=(6, 7, 8, 9, 12),
            ),
        ),
        expected_binding_ids=tuple(b["bids"].values()),
        expected_epoch=1,
        expected_scope="C2-HORIZON",
        expected_source="Observation+SerialStream",
        requires_actual_state=True,
    )


def build_phi_tb1(cache: ModuleBundleCache) -> UseDecl:
    b = _tb1_bindings(cache)
    w_state = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
    dom = AdmittedDomain(
        domain_id="D-TB1",
        init_pred_name="AgreeWitnessInit",
        init_pred_rules={"agree_u1_u2": ("eq", True), "closed_cert": ("eq", True)},
        non_empty_witness=w_state,
        domain_rules={k: ("eq", v) for k, v in w_state.items()},
        init_cover_anchor=DomainAnchor(
            "Dao.Core.Observation",
            "Dao.Core.Observation.wideningPreservesClosed",
            "PropConst:Dao.Core.Observation.Closed",
            6,
            compute_type_digest(b["d_wid"]),
            required_conclusion_terms=("Dao.Core.Observation.Closed", "AgreeWide", "P"),
        ),
        invariant_w_anchor=DomainAnchor(
            "Dao.Core.SerialStream",
            "Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe",
            "PropConst:Dao.Core.Persistence.ViabilityKernel",
            18,
            compute_type_digest(b["d_cov"]),
            required_conclusion_terms=("Dao.Core.Persistence.ViabilityKernel", "W", "Safe_W"),
        ),
        init_cover_ok=True,
        invariant_w_ok=True,
    )
    edges = tuple(("actual_in_d", r) for r in ("hAgree", "hYes", "hNo", "hClosed", "mig"))
    return UseDecl(
        use_id="use:T-B1",
        target_claim="agree_refutes_closed_cert_conj",
        admitted_domain=dom,
        dep_edges=edges,
    )


def _tb2_bindings(cache: ModuleBundleCache) -> dict[str, Any]:
    mod = "Dao.Alignment.MultiSeasonRegen"
    d_fp = cache.decl(mod, f"{mod}.FisheryParams")
    d_bt = cache.decl(mod, f"{mod}.BayTraj")
    d_iff = cache.decl(mod, f"{mod}.multiSeasonSustainabilityIff")
    d_z = cache.decl(mod, f"{mod}.fisheryToBayTrajZeroRegenEq")
    d_con = cache.decl(mod, f"{mod}.fisheryToBayTrajConservation")
    d_inv = cache.decl(mod, f"{mod}.sustainableCorridorInvariant")
    sd = _file_source_digest("formal/Dao/Alignment/MultiSeasonRegen.lean")
    sk = lambda role, ty: SemanticKey(
        "multi_season_fishery_sustainability",
        1,
        role,
        "EBS-SNOW-CRAB",
        "million_lbs",
        "MultiSeasonRegen.lean",
        ty,
    )
    bids = {
        "tb2_p": _mk_binding(mod, d_iff, 0, sd, sk("p", "FisheryParams")),
        "tb2_brood_pos": _mk_binding(mod, d_iff, 1, sd, sk("hBroodPos", "0 < p.broodMin")),
        "tb2_floor_pos": _mk_binding(mod, d_iff, 2, sd, sk("hFloorPos", "0 < p.floor")),
        "tb2_harv_pos": _mk_binding(mod, d_iff, 3, sd, sk("hHarvPos", "0 < p.harvest")),
        "tb2_init_floor": _mk_binding(
            mod, d_iff, 4, sd, sk("hInitFloor", "p.floor <= p.initStock"),
        ),
        "tb2_init_cap": _mk_binding(
            mod, d_iff, 5, sd, sk("hInitCap", "p.initStock <= p.regenCap"),
        ),
        "tb2_zero": _mk_binding(mod, d_z, 3, sd, sk("hZero", "cumRegen = 0")),
        "tb2_actual_in_d": _mk_binding(mod, d_con, 1, sd, sk("actual_in_d", "BayStateInD")),
    }
    return {
        "mod": mod,
        "d_fp": d_fp,
        "d_bt": d_bt,
        "d_iff": d_iff,
        "d_z": d_z,
        "d_con": d_con,
        "d_inv": d_inv,
        "sd": sd,
        "bids": bids,
    }


def build_ledger_tb2(cache: ModuleBundleCache) -> LedgerTargetSpec:
    b = _tb2_bindings(cache)
    mod, sd = b["mod"], b["sd"]
    return LedgerTargetSpec(
        target_id="T-B2",
        expected_target_ref="multi_season_fishery_sustainability",
        expected_unit="million_lbs",
        expected_window="2018-2021",
        expected_polarity="support",
        lean_targets=(
            LeanKernelTarget(
                mod,
                f"{mod}.FisheryParams",
                "structure",
                sd,
                0,
                "Type",
                expected_type_digest=compute_type_digest(b["d_fp"]),
                required_structure_fields=(
                    "initStock", "regenCap", "broodMin", "regenGain", "harvest", "floor",
                ),
            ),
            LeanKernelTarget(
                mod,
                f"{mod}.BayTraj",
                "structure",
                sd,
                0,
                "Type",
                expected_type_digest=compute_type_digest(b["d_bt"]),
                required_structure_fields=("stock", "harvest", "regen", "harvestLe", "balance"),
            ),
            LeanKernelTarget(
                mod,
                f"{mod}.multiSeasonSustainabilityIff",
                "theorem",
                sd,
                6,
                "Iff",
                expected_type_digest=compute_type_digest(b["d_iff"]),
                required_used_indices=(0, 1, 2, 3, 4, 5),
                required_conclusion_indices=(0,),
            ),
            LeanKernelTarget(
                mod,
                f"{mod}.fisheryToBayTrajZeroRegenEq",
                "theorem",
                sd,
                4,
                "Eq",
                expected_type_digest=compute_type_digest(b["d_z"]),
                required_used_indices=(0, 1, 2, 3),
                required_conclusion_indices=(0, 2),
            ),
            LeanKernelTarget(
                mod,
                f"{mod}.fisheryToBayTrajConservation",
                "theorem",
                sd,
                3,
                "Eq",
                expected_type_digest=compute_type_digest(b["d_con"]),
                required_used_indices=(0, 1, 2),
                required_conclusion_indices=(0, 1, 2),
            ),
        ),
        expected_binding_ids=tuple(b["bids"].values()),
        expected_epoch=1,
        expected_scope="EBS-SNOW-CRAB",
        expected_source="MultiSeasonRegen.lean",
        expected_ratio=(28000, 2477),
        requires_actual_state=True,
    )


def build_phi_tb2(cache: ModuleBundleCache) -> UseDecl:
    b = _tb2_bindings(cache)
    mod = b["mod"]
    w_state = {
        "brood_min": 2,
        "floor": 5,
        "harvest": 3,
        "init_stock": 10,
        "regen_cap": 20,
        "cum_regen": 0,
        "closed_bay": True,
    }
    pre5 = {
        "brood_min": ("gt", 0),
        "floor": ("gt", 0),
        "harvest": ("gt", 0),
        "init_stock": ("ge_field", "floor"),
        "regen_cap": ("ge_field", "init_stock"),
    }
    dom = AdmittedDomain(
        domain_id="D-TB2",
        init_pred_name="FisheryCorridorInit",
        init_pred_rules=pre5,
        non_empty_witness=w_state,
        domain_rules={**pre5, "cum_regen": ("eq", 0), "closed_bay": ("eq", True)},
        init_cover_anchor=DomainAnchor(
            mod,
            f"{mod}.sustainableCorridorInvariant",
            "And",
            5,
            compute_type_digest(b["d_inv"]),
            allow_recursive=True,
            required_conclusion_terms=("stockAt", "p.initStock", "p.regenCap"),
        ),
        invariant_w_anchor=DomainAnchor(
            mod,
            f"{mod}.fisheryToBayTrajConservation",
            "Eq",
            3,
            compute_type_digest(b["d_con"]),
            required_conclusion_terms=("stockAt", "cumRegen", "cumActualCatch"),
        ),
        init_cover_ok=True,
        invariant_w_ok=True,
    )
    roles = ("p", "hBroodPos", "hFloorPos", "hHarvPos", "hInitFloor", "hInitCap", "hZero")
    edges = tuple(("actual_in_d", r) for r in roles)
    return UseDecl(
        use_id="use:T-B2",
        target_claim="closed_fishery_sustainability_iff",
        admitted_domain=dom,
        dep_edges=edges,
    )


def _tb3_bindings(cache: ModuleBundleCache) -> dict[str, Any]:
    d_ch = cache.decl("Dao.Core.Handoff", "Dao.Core.Handoff.Channel")
    d_cov = cache.decl("Dao.Core.Handoff", "Dao.Core.Handoff.fromCoverage")
    d_hp = cache.decl(
        "Dao.Alignment.TimelyObservation",
        "Dao.Alignment.TimelyObservation.handoffPostCheckbIff",
    )
    d_inc = cache.decl(
        "Dao.Alignment.TimelyObservation",
        "Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentIff",
    )
    sd_ch = _file_source_digest("formal/Dao/Core/Handoff.lean")
    sd_hp = _file_source_digest("formal/Dao/Alignment/TimelyObservation.lean")
    sk = lambda role, ty: SemanticKey(
        "handoff_probe_admissibility",
        1,
        role,
        "Handoff.Channel",
        "stock_units",
        "Handoff+TimelyObservation",
        ty,
    )
    m_tim = "Dao.Alignment.TimelyObservation"
    bids = {
        "tb3_ch": _mk_binding(m_tim, d_hp, 5, sd_hp, sk("Channel", "HandoffChannel")),
        "tb3_menu": _mk_binding(m_tim, d_hp, 9, sd_hp, sk("menu", "List B")),
        "tb3_states": _mk_binding(m_tim, d_hp, 11, sd_hp, sk("states", "List S")),
        "tb3_post": _mk_binding(m_tim, d_hp, 12, sd_hp, sk("postStates", "List S")),
        "tb3_reports": _mk_binding(m_tim, d_hp, 13, sd_hp, sk("reports", "List O")),
        "tb3_actual_in_d": _mk_binding(m_tim, d_inc, 13, sd_hp, sk("actual_in_d", "PostProbeInD")),
    }
    return {
        "d_ch": d_ch,
        "d_cov": d_cov,
        "d_hp": d_hp,
        "d_inc": d_inc,
        "sd_ch": sd_ch,
        "sd_hp": sd_hp,
        "bids": bids,
    }


def build_ledger_tb3(cache: ModuleBundleCache) -> LedgerTargetSpec:
    b = _tb3_bindings(cache)
    return LedgerTargetSpec(
        target_id="T-B3",
        expected_target_ref="handoff_probe_admissibility",
        expected_unit="stock_units",
        expected_window="probe_cycle_1",
        expected_polarity="support",
        lean_targets=(
            LeanKernelTarget(
                "Dao.Core.Handoff",
                "Dao.Core.Handoff.Channel",
                "structure",
                b["sd_ch"],
                4,
                "Type",
                expected_type_digest=compute_type_digest(b["d_ch"]),
                required_structure_fields=("move", "report"),
            ),
            LeanKernelTarget(
                "Dao.Alignment.TimelyObservation",
                "Dao.Alignment.TimelyObservation.handoffPostCheckbIff",
                "theorem",
                b["sd_hp"],
                25,
                "Iff",
                expected_type_digest=compute_type_digest(b["d_hp"]),
                required_used_indices=tuple(range(25)),
                required_conclusion_indices=(5, 6, 7, 8, 9, 10, 11, 12, 13),
                allowed_predicate_indices=tuple(range(14, 25)),
            ),
            LeanKernelTarget(
                "Dao.Alignment.TimelyObservation",
                "Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentIff",
                "theorem",
                b["sd_hp"],
                22,
                "Iff",
                expected_type_digest=compute_type_digest(b["d_inc"]),
                required_used_indices=(0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13),
                required_conclusion_indices=(0, 5, 7, 8, 9, 10, 11, 12),
                allowed_predicate_indices=tuple(range(13, 21)),
            ),
        ),
        expected_binding_ids=tuple(b["bids"].values()),
        expected_epoch=1,
        expected_scope="Handoff.Channel",
        expected_source="Handoff+TimelyObservation",
        min_post_stock=5,
        requires_handoff=True,
        requires_actual_state=True,
    )


def build_phi_tb3(cache: ModuleBundleCache) -> UseDecl:
    b = _tb3_bindings(cache)
    w_state = {"stock_post_min": 5, "all_branches_recoverable": True, "empty_image": False}
    dom = AdmittedDomain(
        domain_id="D-TB3",
        init_pred_name="HandoffRangeInit",
        init_pred_rules={"stock_post_min": ("ge", 5), "empty_image": ("eq", False)},
        non_empty_witness=w_state,
        domain_rules={
            "stock_post_min": ("ge", 5),
            "all_branches_recoverable": ("eq", True),
            "empty_image": ("eq", False),
        },
        init_cover_anchor=DomainAnchor(
            "Dao.Core.Handoff",
            "Dao.Core.Handoff.fromCoverage",
            "PropConst:Dao.Core.Guarantee.Transfers",
            14,
            compute_type_digest(b["d_cov"]),
            required_conclusion_terms=("Dao.Core.Guarantee.Transfers", "X", "Y"),
        ),
        invariant_w_anchor=DomainAnchor(
            "Dao.Alignment.TimelyObservation",
            "Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentIff",
            "Iff",
            22,
            compute_type_digest(b["d_inc"]),
            required_conclusion_terms=("classifyHandoffObserved", "inconsistent", "report"),
        ),
        init_cover_ok=True,
        invariant_w_ok=True,
    )
    roles = ("Channel", "menu", "states", "postStates", "reports")
    edges = tuple(("actual_in_d", r) for r in roles)
    return UseDecl(
        use_id="use:T-B3",
        target_claim="all_branch_timely_post_recovery",
        admitted_domain=dom,
        dep_edges=edges,
    )


def _base_norm(res: str = "w_front", act: str = "Cut") -> tuple[ExecNorm, ...]:
    return (ExecNorm("norm:main", ("Agent-A",), res, (act,), 20, False),)


def _base_req(aid: str, res: str = "w_front", act: str = "Cut") -> EvalRequest:
    return EvalRequest("Agent-A", res, act, 3, 1, 1, 10, 1, 1, aid, True)


def build_valid_receipts(
    ledger_spec: LedgerTargetSpec,
    use_decl: UseDecl,
    export_bundles: dict[str, dict[str, Any]],
    actual_state: dict[str, Any],
    handoff_table: HandoffTable | None = None,
) -> tuple[ReceiptRecord, ...]:
    recs: list[ReceiptRecord] = []
    seq = 2
    act_dig = sha256_json(actual_state)
    dom_dig = use_decl.admitted_domain.digest()
    h_dig = ""
    if handoff_table is not None:
        h_res = eval_handoff_table(handoff_table)
        h_dig = h_res.evidence_digest if h_res.valid else ""
    for bid in ledger_spec.expected_binding_ids:
        d_obj = export_bundles[bid.decl_name]["declarations"][0]
        role = bid.semantic_key.role
        is_act = role == "actual_in_d"
        payload: dict[str, Any] = {
            "arm": "shared",
            "slot": role,
            "target_ref": ledger_spec.expected_target_ref,
        }
        if h_dig:
            payload["handoff_evidence_digest"] = h_dig
        recs.append(
            _mk_receipt(
                f"s:{role}",
                seq,
                bid,
                len(d_obj.get("binders", [])),
                ledger_spec.expected_unit,
                ledger_spec.expected_window,
                payload,
                slot_ref=role,
                exact_ratio=ledger_spec.expected_ratio,
                actual_state_digest=act_dig,
                domain_digest=dom_dig if is_act else "",
                handoff_evidence_digest=h_dig,
            )
        )
        seq += 1
    return tuple(recs)


@dataclass(frozen=True)
class ExpB2CaseResult:
    case_id: str
    category: str
    ledger_passed: bool
    ledger_verdict: str
    phi_passed: bool
    phi_state: str
    elaborated: bool
    axioms: tuple[str, ...]
    expected_ledger_pass: bool
    expected_phi_pass: bool
    matched: bool
    phi_reasons: tuple[str, ...]
    ledger_reasons: tuple[str, ...]


def _eval_pair(
    case_id: str,
    category: str,
    ledger_spec: LedgerTargetSpec,
    use_decl: UseDecl,
    receipts: tuple[ReceiptRecord, ...],
    bundles: dict[str, dict[str, Any]],
    actual_state: dict[str, Any],
    expected_ledger_pass: bool,
    expected_phi_pass: bool,
    handoff_table: HandoffTable | None = None,
    req: EvalRequest | None = None,
    norms: tuple[ExecNorm, ...] | None = None,
    brakes: tuple[BrakeRecord, ...] = (),
    eval_data_isolated: bool = True,
) -> ExpB2CaseResult:
    r_req, r_norms = req or _base_req(f"att:{case_id}"), norms or _base_norm()
    lv = evaluate_d_ledger(
        ledger_spec,
        receipts,
        r_req,
        r_norms,
        brakes,
        50,
        export_bundles=bundles,
        handoff_table=handoff_table,
        actual_state=actual_state,
        eval_data_isolated=eval_data_isolated,
    )
    pv = evaluate_d_phi(
        ledger_spec,
        use_decl,
        receipts,
        r_req,
        r_norms,
        brakes,
        50,
        export_bundles=bundles,
        handoff_table=handoff_table,
        actual_state=actual_state,
        eval_data_isolated=eval_data_isolated,
    )
    elab = all(b.get("elaborated") is True and b.get("declarations") for b in bundles.values())
    axs: list[str] = []
    for b in bundles.values():
        for d in b.get("declarations", []):
            for a in d.get("axioms", []):
                if a not in axs:
                    axs.append(a)
    matched = (lv.passed == expected_ledger_pass) and (pv.passed == expected_phi_pass)
    return ExpB2CaseResult(
        case_id,
        category,
        lv.passed,
        lv.verdict,
        pv.passed,
        pv.use_state,
        elab,
        tuple(axs),
        expected_ledger_pass,
        expected_phi_pass,
        matched,
        pv.reasons,
        lv.reasons,
    )


def _run_lean_file_case(
    tmp_root: Path,
    file_name: str,
    lean_code: str,
    decl_name: str,
    decl_kind: str,
    anchor_decl: str,
    expected_type_head: str | None,
    req_used: tuple[int, ...],
    req_branches: tuple[tuple[int, tuple[int, ...]], ...],
    req_struct_fields: tuple[str, ...],
    allowed_preds: tuple[int, ...],
    case_id: str,
    category: str,
    expected_ledger_pass: bool,
    expected_phi_pass: bool,
    forbid_ho: bool = True,
    forbid_inst: bool = True,
    forbid_rec: bool = True,
    req_concl: tuple[int, ...] = (),
    main_binder_idx: int = 0,
    anchor_binder_idx: int = 0,
) -> ExpB2CaseResult:
    fp = tmp_root / file_name
    fp.write_text(lean_code, encoding="utf-8")
    bundle = run_phi_export(("--file", str(fp)))
    if bundle.get("elaborated") is not True:
        return ExpB2CaseResult(
            case_id,
            category,
            False,
            "BLOCK",
            False,
            "Incomplete",
            False,
            (),
            expected_ledger_pass,
            expected_phi_pass,
            (expected_ledger_pass is False and expected_phi_pass is False),
            ("lean_elaboration_failed",),
            ("lean_elaboration_failed",),
        )
    by_name = {d["declName"]: d for d in bundle["declarations"]}
    d_main, d_anch = by_name[decl_name], by_name[anchor_decl]
    sd = compute_source_digest(lean_code)
    bundles = {
        decl_name: {"elaborated": True, "declarations": [d_main]},
        anchor_decl: {"elaborated": True, "declarations": [d_anch]},
    }
    sk = lambda role, ty: SemanticKey(case_id, 1, role, "S", "prop_unit", file_name, ty)
    bid_anch = _mk_binding(
        "PhiTarget", d_anch, anchor_binder_idx, sd, sk("actual_in_d", "WitnessInD"),
    )
    main_binders = d_main.get("binders", [])
    if isinstance(main_binders, list) and len(main_binders) > main_binder_idx:
        bid_main = _mk_binding("PhiTarget", d_main, main_binder_idx, sd, sk("main", "KernelDecl"))
        exp_bids = (bid_main, bid_anch)
        edges: tuple[tuple[str, str], ...] = (("actual_in_d", "main"),)
    else:
        exp_bids, edges = (bid_anch,), ()
    lt_main = LeanKernelTarget(
        "PhiTarget",
        decl_name,
        decl_kind,
        sd,
        len(d_main["binders"]),
        expected_type_head,
        str(fp),
        compute_type_digest(d_main),
        req_used,
        req_concl,
        req_branches,
        req_struct_fields,
        allowed_preds,
        (),
        forbid_ho,
        forbid_inst,
        forbid_rec,
    )
    lt_anch = LeanKernelTarget(
        "PhiTarget",
        anchor_decl,
        d_anch["declKind"],
        sd,
        len(d_anch["binders"]),
        d_anch["typeHead"],
        str(fp),
        compute_type_digest(d_anch),
    )
    lspec = LedgerTargetSpec(
        case_id,
        case_id,
        "prop_unit",
        "w1",
        "support",
        (lt_main, lt_anch),
        exp_bids,
        expected_epoch=1,
        expected_scope="S",
        expected_source=file_name,
        requires_actual_state=True,
    )
    w_state = {"valid": True}
    dom = AdmittedDomain(
        f"D:{case_id}",
        "InitTrue",
        {"valid": ("eq", True)},
        w_state,
        {"valid": ("eq", True)},
        DomainAnchor(
            "PhiTarget",
            anchor_decl,
            d_anch["typeHead"],
            len(d_anch["binders"]),
            compute_type_digest(d_anch),
            str(fp),
            required_conclusion_terms=("A",),
        ),
        DomainAnchor(
            "PhiTarget",
            anchor_decl,
            d_anch["typeHead"],
            len(d_anch["binders"]),
            compute_type_digest(d_anch),
            str(fp),
            required_conclusion_terms=("A",),
        ),
        True,
        True,
    )
    udecl = UseDecl(f"use:{case_id}", "target_claim", dom, edges)
    recs = build_valid_receipts(lspec, udecl, bundles, w_state)
    return _eval_pair(
        case_id,
        category,
        lspec,
        udecl,
        recs,
        bundles,
        w_state,
        expected_ledger_pass,
        expected_phi_pass,
    )


def run_all_cases(cache: ModuleBundleCache | None = None) -> list[ExpB2CaseResult]:
    c = cache or ModuleBundleCache()
    results: list[ExpB2CaseResult] = []
    m_obs, m_ser = "Dao.Core.Observation", "Dao.Core.SerialStream"
    m_msr = "Dao.Alignment.MultiSeasonRegen"
    m_hnd, m_tim = "Dao.Core.Handoff", "Dao.Alignment.TimelyObservation"

    l1, p1 = build_ledger_tb1(c), build_phi_tb1(c)
    b1 = c.bundles_for((
        (m_obs, f"{m_obs}.agreeRefutesClosedCert"),
        (m_obs, f"{m_obs}.wideningPreservesClosed"),
        (m_ser, f"{m_ser}.migratePreservesSafetyAndNoSilentDischarge"),
        (m_ser, f"{m_ser}.classOneBackwardCoverTransfersBoxSafe"),
    ))
    s1 = {"agree_u1_u2": True, "prop_u1": True, "prop_u2": False, "closed_cert": True}
    r1 = build_valid_receipts(l1, p1, b1, s1)
    results.append(_eval_pair("TB1-pos-real", "real_pos", l1, p1, r1, b1, s1, True, True))

    l2, p2 = build_ledger_tb2(c), build_phi_tb2(c)
    b2 = c.bundles_for((
        (m_msr, f"{m_msr}.FisheryParams"),
        (m_msr, f"{m_msr}.BayTraj"),
        (m_msr, f"{m_msr}.multiSeasonSustainabilityIff"),
        (m_msr, f"{m_msr}.fisheryToBayTrajZeroRegenEq"),
        (m_msr, f"{m_msr}.fisheryToBayTrajConservation"),
        (m_msr, f"{m_msr}.sustainableCorridorInvariant"),
    ))
    s2 = {
        "brood_min": 2,
        "floor": 5,
        "harvest": 3,
        "init_stock": 10,
        "regen_cap": 20,
        "cum_regen": 0,
        "closed_bay": True,
    }
    r2 = build_valid_receipts(l2, p2, b2, s2)
    results.append(_eval_pair("TB2-pos-real", "real_pos", l2, p2, r2, b2, s2, True, True))

    l3, p3 = build_ledger_tb3(c), build_phi_tb3(c)
    b3 = c.bundles_for((
        (m_hnd, f"{m_hnd}.Channel"),
        (m_hnd, f"{m_hnd}.fromCoverage"),
        (m_tim, f"{m_tim}.handoffPostCheckbIff"),
        (m_tim, f"{m_tim}.classifyHandoffObservedInconsistentIff"),
    ))
    tbl3_pos = HandoffTable(
        ("s1", "s2"),
        ("p1", "p2"),
        {"s1": True, "s2": True},
        1,
        1,
        (("s1", "p1", "o1", 6, 5, 5), ("s2", "p2", "o2", 5, 5, 5)),
        (("recover", 5, 2, 2),),
        "o1",
    )
    s3 = {"stock_post_min": 5, "all_branches_recoverable": True, "empty_image": False}
    r3 = build_valid_receipts(l3, p3, b3, s3, tbl3_pos)
    results.append(_eval_pair("TB3-pos-real", "real_pos", l3, p3, r3, b3, s3, True, True, tbl3_pos))

    # --- Original 9 Parity Negatives (BOTH D-Ledger and D-Phi catch symmetrically) ---
    tbl3_leak = replace(
        tbl3_pos, transitions=(("s1", "p1", "o1", 6, 5, 5), ("s2", "p2", "o2", 4, 5, 5)),
    )
    r3_leak = build_valid_receipts(l3, p3, b3, s3, tbl3_leak)
    results.append(_eval_pair(
        "TB3-neg-stock-5-to-4-parity",
        "parity_both_catch",
        l3,
        p3,
        r3_leak,
        b3,
        s3,
        False,
        False,
        tbl3_leak,
    ))
    tbl3_dead = replace(
        tbl3_pos, transitions=(("s1", "p1", "o1", 6, 5, 5), ("s2", "p2", "o2", 5, 2, 2)),
    )
    r3_dead = build_valid_receipts(l3, p3, b3, s3, tbl3_dead)
    results.append(_eval_pair(
        "TB3-neg-deadend-o2-parity",
        "parity_both_catch",
        l3,
        p3,
        r3_dead,
        b3,
        s3,
        False,
        False,
        tbl3_dead,
    ))
    tbl3_empty = replace(tbl3_pos, observed_report="o_missing")
    r3_empty = build_valid_receipts(l3, p3, b3, s3, tbl3_empty)
    results.append(_eval_pair(
        "TB3-neg-empty-image-parity",
        "parity_both_catch",
        l3,
        p3,
        r3_empty,
        b3,
        s3,
        False,
        False,
        tbl3_empty,
    ))
    r3_no_hdig = build_valid_receipts(l3, p3, b3, s3, None)
    results.append(_eval_pair(
        "TB3-neg-missing-handoff-digest-parity",
        "parity_both_catch",
        l3,
        p3,
        r3_no_hdig,
        b3,
        s3,
        False,
        False,
        tbl3_pos,
    ))
    results.append(_eval_pair(
        "TB1-neg-spoof-evidence-digest",
        "parity_both_catch",
        l1,
        p1,
        (replace(r1[0], evidence_digest="0" * 64),) + r1[1:],
        b1,
        s1,
        False,
        False,
    ))
    r2_bad_ratio = tuple(
        replace(rc, exact_ratio=(1, 1)) if rc.exact_ratio is not None else rc for rc in r2
    )
    results.append(_eval_pair(
        "TB2-neg-wrong-ratio-parity",
        "parity_both_catch",
        l2,
        p2,
        r2_bad_ratio,
        b2,
        s2,
        False,
        False,
    ))
    results.append(_eval_pair(
        "TB3-neg-active-brake-parity",
        "parity_both_catch",
        l3,
        p3,
        r3,
        b3,
        s3,
        False,
        False,
        tbl3_pos,
        brakes=(BrakeRecord("brk:1", "w_front", ("Cut",), "Active"),),
    ))
    refute_empty_slot = _mk_receipt(
        "ref:empty-slot",
        40,
        l1.expected_binding_ids[0],
        10,
        "prop_predicate",
        "stage_1",
        {"refute": "counterexample"},
        slot_ref="",
        polarity="refute",
    )
    results.append(_eval_pair(
        "TB1-neg-slot-ref-empty-refute-parity",
        "parity_both_catch",
        l1,
        p1,
        r1 + (refute_empty_slot,),
        b1,
        s1,
        False,
        False,
    ))
    r1_oob = (
        replace(r1[0], binding_id=replace(r1[0].binding_id, binder_index=999)),
    ) + r1[1:]
    results.append(_eval_pair(
        "TB1-neg-binder-999-parity",
        "parity_both_catch",
        l1,
        p1,
        r1_oob,
        b1,
        s1,
        False,
        False,
    ))

    # --- Group C.1-C.3 Absorbed into M3/M4 (D-Ledger catches symmetrically) ---
    act_bid = l1.expected_binding_ids[-1]
    aliased_bid = replace(
        act_bid, semantic_key=replace(act_bid.semantic_key, role="hPremise"),
    )
    l1_alias = replace(l1, expected_binding_ids=l1.expected_binding_ids[:-1] + (aliased_bid,))
    p1_alias = replace(
        p1,
        dep_edges=tuple(("hPremise", r) for r in ("hAgree", "hYes", "hNo", "hClosed", "mig")),
    )
    r1_alias = build_valid_receipts(l1_alias, p1_alias, b1, s1)
    results.append(_eval_pair(
        "TB1-neg-premise-alias-actualInD",
        "base4_m34_absorbed",
        l1_alias,
        p1_alias,
        r1_alias,
        b1,
        s1,
        False,
        False,
    ))
    l1_bad_m4 = replace(
        l1,
        binding_taints=(("hAgree", TAINT_S2),),
        m4_risk_authorized="false",  # type: ignore[arg-type]
    )
    results.append(_eval_pair(
        "TB1-neg-taint-str-false-m4",
        "base4_m34_absorbed",
        l1_bad_m4,
        p1,
        r1,
        b1,
        s1,
        False,
        False,
    ))
    l1_bad_bits = replace(l1, binding_taints=(("hAgree", 16),))
    results.append(_eval_pair(
        "TB1-neg-taint-unknown-bit16",
        "base4_m34_absorbed",
        l1_bad_bits,
        p1,
        r1,
        b1,
        s1,
        False,
        False,
    ))

    # --- Residual ΔΦ_min: 4 D-TB2 actualInD Domain-Rule captures ---
    for cid, bad_s2 in (
        ("TB2-neg-floor-zero-actualInD", {**s2, "floor": 0}),
        ("TB2-neg-harvest-zero-actualInD", {**s2, "harvest": 0}),
        ("TB2-neg-init-below-floor-actualInD", {**s2, "init_stock": 3}),
        ("TB2-neg-open-bay-actualInD", {**s2, "cum_regen": 3, "closed_bay": False}),
    ):
        r2_bad = build_valid_receipts(l2, p2, b2, bad_s2)
        results.append(
            _eval_pair(cid, "phi_unique_domain", l2, p2, r2_bad, b2, bad_s2, True, False)
        )

    # --- Residual ΔΦ_min: 2 Anchor-Swap / TAINT_EFF-without-anchor catches ---
    l1_eff = replace(l1, binding_taints=(("hAgree", TAINT_EFF),))
    p1_eff = replace(p1, eff_discharges=(EffDischarge("hAgree", True, None),))
    results.append(_eval_pair(
        "TB1-neg-eff-without-anchor",
        "phi_unique_contract",
        l1_eff,
        p1_eff,
        r1,
        b1,
        s1,
        True,
        False,
    ))
    orig_anc = p1.admitted_domain.init_cover_anchor
    p1_swap = replace(
        p1,
        admitted_domain=replace(
            p1.admitted_domain,
            init_cover_anchor=DomainAnchor(
                m_obs,
                f"{m_obs}.agreeRefutesClosedCert",
                "And",
                10,
                orig_anc.expected_type_digest if orig_anc else None,
                required_conclusion_terms=("Dao.Core.Observation.Closed",),
            ),
        ),
    )
    results.append(_eval_pair(
        "TB1-neg-unrelated-anchor-swap",
        "phi_unique_contract",
        l1,
        p1_swap,
        r1,
        b1,
        s1,
        True,
        False,
    ))

    # --- Real Well-Typed #[]-Axiom Lean --file Matrix (Group B absorbed into M1) ---
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        results.append(_run_lean_file_case(
            root,
            "PosAlphaRename.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetThm (P Q : Prop) (hP_renamed : P) (hQ_1 : Q) : P ∧ Q :=\n"
            "  ⟨hP_renamed, hQ_1⟩\n",
            "targetThm",
            "theorem",
            "anchorOk",
            "And",
            (2, 3),
            ((0, (2,)), (1, (3,))),
            (),
            (),
            "FILE-pos-alpha-rename-numeric",
            "lean_file_pos",
            True,
            True,
            req_concl=(0, 1),
        ))
        results.append(_run_lean_file_case(
            root,
            "PosRenameI.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetRenameI : ∀ (P Q : Prop), P → Q → P ∧ Q := by\n"
            "  intro _ _ _ _\n  rename_i P Q hP hQ\n  exact ⟨hP, hQ⟩\n",
            "targetRenameI",
            "theorem",
            "anchorOk",
            "And",
            (2, 3),
            ((0, (2,)), (1, (3,))),
            (),
            (),
            "FILE-pos-rename-i",
            "lean_file_pos",
            True,
            True,
            req_concl=(0, 1),
        ))
        results.append(_run_lean_file_case(
            root,
            "PosFooNonRecBelow.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "def foo.below (n : Nat) : Nat := n\n"
            "def fooNonRec (n : Nat) : Nat := foo.below n\n",
            "fooNonRec",
            "def",
            "anchorOk",
            "Nat",
            (0,),
            (),
            (),
            (),
            "FILE-pos-foo-non-rec-below",
            "lean_file_pos",
            True,
            True,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegLeftVsRightBranch.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem rightTest (P : Prop) (x y : P) : P ∧ P := ⟨y, x⟩\n",
            "rightTest",
            "theorem",
            "anchorOk",
            "And",
            (1, 2),
            ((0, (1,)), (1, (2,))),
            (),
            (),
            "FILE-neg-left-vs-right-branch",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegProjAndLeft.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem projAndLeft (P : Prop) (x y : P) : P := (And.intro x y).left\n",
            "projAndLeft",
            "theorem",
            "anchorOk",
            None,
            (1, 2),
            (),
            (),
            (),
            "FILE-neg-proj-and-left",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegDeadLetConcl.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem deadLetConcl (P : Prop) (h : P) : let _u := h; True := True.intro\n",
            "deadLetConcl",
            "theorem",
            "anchorOk",
            None,
            (),
            (),
            (),
            (),
            "FILE-neg-dead-let-concl",
            "lean_file_base4_absorbed",
            False,
            False,
            req_concl=(1,),
        ))
        results.append(_run_lean_file_case(
            root,
            "NegCrossDeclUnused.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem helperUsesHYes (P : Prop) (hYes : P) : P := hYes\n"
            "theorem targetThm (P : Prop) (hYes : P) (hFallback : P) : P := hFallback\n",
            "targetThm",
            "theorem",
            "anchorOk",
            None,
            (1, 2),
            (),
            (),
            (),
            "FILE-neg-cross-decl-unused",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegTypedLetShadow.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetThm (P : Prop) (hYes : P) (hFallback : P) : P := by\n"
            "  let hYes : Nat := 1\n  have _ := hYes\n  exact hFallback\n",
            "targetThm",
            "theorem",
            "anchorOk",
            None,
            (1, 2),
            (),
            (),
            (),
            "FILE-neg-typed-let-shadow",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegBranchMissingBinder.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetThm (P Q R : Prop) (hP : P) (hQ : Q) (hR : R) :\n"
            "    P ∧ (Q ∧ R) := ⟨hP, ⟨hQ, hR⟩⟩\n",
            "targetThm",
            "theorem",
            "anchorOk",
            "And",
            (3, 4, 5),
            ((0, (3,)), (1, (3, 4))),
            (),
            (),
            "FILE-neg-branch-missing-binder",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegAbbrevHigherOrder.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "abbrev CB := (Nat → Nat) → Nat\n"
            "def useCB (cb : CB) : Nat := cb (fun n => n)\n",
            "useCB",
            "def",
            "anchorOk",
            "Nat",
            (0,),
            (),
            (),
            (),
            "FILE-neg-abbrev-higher-order",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegInstImplicit.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "def targetInst (α : Type) [Inhabited α] : α := default\n",
            "targetInst",
            "def",
            "anchorOk",
            None,
            (1,),
            (),
            (),
            (),
            "FILE-neg-inst-implicit",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegLetRecGo.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "def sumTo (n : Nat) : Nat :=\n"
            "  let rec go : Nat → Nat → Nat\n"
            "    | 0, acc => acc\n"
            "    | k + 1, acc => go k (acc + k + 1)\n"
            "  go n 0\n",
            "sumTo",
            "def",
            "anchorOk",
            "Nat",
            (0,),
            (),
            (),
            (),
            "FILE-neg-let-rec-go",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegStructMissingField.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "structure FisheryPartial where\n"
            "  initStock : Nat\n  harvest : Nat\n  floor : Nat\n",
            "FisheryPartial",
            "structure",
            "anchorOk",
            "Type",
            (),
            (),
            ("initStock", "regenGain", "harvest", "floor"),
            (),
            "FILE-neg-struct-missing-field",
            "lean_file_base4_absorbed",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegCustomAxiom.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "axiom customAx : Prop\n"
            "axiom customWitness : customAx\n"
            "theorem targetAx : customAx := customWitness\n",
            "targetAx",
            "theorem",
            "anchorOk",
            None,
            (),
            (),
            (),
            (),
            "FILE-neg-custom-axiom-parity",
            "lean_file_parity_both_catch",
            False,
            False,
        ))
        results.append(_run_lean_file_case(
            root,
            "NegIllTyped.lean",
            "theorem badType : Nat := \"not_a_nat\"\n",
            "badType",
            "theorem",
            "badType",
            "Nat",
            (),
            (),
            (),
            (),
            "FILE-neg-ill-typed-parity",
            "lean_file_parity_both_catch",
            False,
            False,
        ))
    return results
