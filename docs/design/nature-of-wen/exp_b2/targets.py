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
    compute_evidence_digest,
    compute_source_digest,
    compute_type_digest,
    run_phi_export,
    sha256_file,
    sha256_json,
)
from d_ledger import LeanKernelTarget, LedgerTargetSpec, evaluate_d_ledger
from d_phi import (
    TAINT_EFF,
    TAINT_S2,
    AdmittedDomain,
    DomainAnchor,
    KernelObligsSpec,
    OpenSlot,
    UseDecl,
    eval_use,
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
    fallback_fvar: str = "_domain_witness",
) -> BindingId:
    binders = decl_obj.get("binders", [])
    if 0 <= binder_index < len(binders):
        fvar_id = str(binders[binder_index]["fvarId"])
    else:
        fvar_id = fallback_fvar
    return BindingId(
        module=module,
        decl_name=str(decl_obj["declName"]),
        decl_kind=str(decl_obj["declKind"]),
        binder_index=binder_index,
        fvar_id=fvar_id,
        source_digest=source_digest,
        type_digest=compute_type_digest(decl_obj),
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
    )


def build_ledger_tb1(cache: ModuleBundleCache) -> LedgerTargetSpec:
    d_obs = cache.decl("Dao.Core.Observation", "Dao.Core.Observation.agreeRefutesClosedCert")
    d_ser = cache.decl(
        "Dao.Core.SerialStream", "Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge",
    )
    sd_obs = _file_source_digest("formal/Dao/Core/Observation.lean")
    sd_ser = _file_source_digest("formal/Dao/Core/SerialStream.lean")
    bid_obs = _mk_binding("Dao.Core.Observation", d_obs, 0, sd_obs)
    bid_ser = _mk_binding("Dao.Core.SerialStream", d_ser, 0, sd_ser)
    return LedgerTargetSpec(
        target_id="T-B1",
        expected_target_ref="agree_refutes_closed_cert",
        expected_unit="prop_predicate",
        expected_window="stage_1",
        expected_polarity="support",
        lean_targets=(
            LeanKernelTarget(
                module="Dao.Core.Observation",
                decl_name="Dao.Core.Observation.agreeRefutesClosedCert",
                decl_kind="theorem",
                source_digest=sd_obs,
                expected_binder_count=10,
                expected_type_head="And",
                expected_type_digest=compute_type_digest(d_obs),
            ),
            LeanKernelTarget(
                module="Dao.Core.SerialStream",
                decl_name="Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge",
                decl_kind="theorem",
                source_digest=sd_ser,
                expected_binder_count=18,
                expected_type_head="And",
                expected_type_digest=compute_type_digest(d_ser),
            ),
        ),
        expected_binding_ids=(bid_obs, bid_ser),
    )


def build_phi_tb1(cache: ModuleBundleCache) -> UseDecl:
    d_obs = cache.decl("Dao.Core.Observation", "Dao.Core.Observation.agreeRefutesClosedCert")
    d_wid = cache.decl("Dao.Core.Observation", "Dao.Core.Observation.wideningPreservesClosed")
    d_ser = cache.decl(
        "Dao.Core.SerialStream", "Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge",
    )
    d_cov = cache.decl(
        "Dao.Core.SerialStream", "Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe",
    )
    sd_obs = _file_source_digest("formal/Dao/Core/Observation.lean")
    sd_ser = _file_source_digest("formal/Dao/Core/SerialStream.lean")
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
            compute_type_digest(d_wid),
        ),
        invariant_w_anchor=DomainAnchor(
            "Dao.Core.SerialStream",
            "Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe",
            "PropConst:Dao.Core.Persistence.ViabilityKernel",
            18,
            compute_type_digest(d_cov),
        ),
        init_cover_ok=True,
        invariant_w_ok=True,
    )
    slots = (
        OpenSlot(
            "tb1_agree", "hAgree", "Agree u1 u2",
            _mk_binding("Dao.Core.Observation", d_obs, 5, sd_obs),
        ),
        OpenSlot(
            "tb1_yes", "hYes", "PropU u1",
            _mk_binding("Dao.Core.Observation", d_obs, 6, sd_obs),
        ),
        OpenSlot(
            "tb1_no", "hNo", "Not (PropU u2)",
            _mk_binding("Dao.Core.Observation", d_obs, 7, sd_obs),
        ),
        OpenSlot(
            "tb1_closed", "hClosed", "Closed Agree cert",
            _mk_binding("Dao.Core.Observation", d_obs, 9, sd_obs),
        ),
        OpenSlot(
            "tb1_mig", "mig", "StageMigration",
            _mk_binding("Dao.Core.SerialStream", d_ser, 16, sd_ser),
        ),
        OpenSlot(
            "tb1_actual_in_d", "actual_in_d", "WitnessInD",
            _mk_binding("Dao.Core.SerialStream", d_cov, 0, sd_ser),
        ),
    )
    edges = (
        ("tb1_actual_in_d", "tb1_agree"),
        ("tb1_actual_in_d", "tb1_yes"),
        ("tb1_actual_in_d", "tb1_no"),
        ("tb1_actual_in_d", "tb1_closed"),
        ("tb1_actual_in_d", "tb1_mig"),
    )
    obligs = (
        KernelObligsSpec(
            module="Dao.Core.Observation",
            decl_name="Dao.Core.Observation.agreeRefutesClosedCert",
            decl_kind="theorem",
            source_digest=sd_obs,
            expected_type_head="And",
            expected_type_digest=compute_type_digest(d_obs),
            required_used_indices=(0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
            required_conclusion_indices=(0, 2, 3, 4, 8),
            required_branch_indices=((0, (0, 2, 3, 8)), (1, (0, 2, 4, 8)), (2, (0, 2, 8))),
            allowed_predicate_indices=(1, 2, 8),
        ),
        KernelObligsSpec(
            module="Dao.Core.SerialStream",
            decl_name="Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge",
            decl_kind="theorem",
            source_digest=sd_ser,
            expected_type_head="And",
            expected_type_digest=compute_type_digest(d_ser),
            required_used_indices=(0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17),
            required_branch_indices=((0, (0, 1, 16)), (1, (6, 9, 12, 13, 16))),
            allowed_predicate_indices=(8, 9, 11, 12, 13, 14),
        ),
    )
    return UseDecl(
        use_id="use:T-B1",
        target_ref="agree_refutes_closed_cert",
        stage_epoch="stage_1",
        scope="C2-HORIZON",
        unit="prop_predicate",
        source="Observation+SerialStream",
        target_claim="agree_refutes_closed_cert_conj",
        admitted_domain=dom,
        open_slots=slots,
        dep_edges=edges,
        obligs_specs=obligs,
        actual_in_d_slot_id="tb1_actual_in_d",
    )


def build_ledger_tb2(cache: ModuleBundleCache) -> LedgerTargetSpec:
    mod = "Dao.Alignment.MultiSeasonRegen"
    d_fp = cache.decl(mod, f"{mod}.FisheryParams")
    d_iff = cache.decl(mod, f"{mod}.multiSeasonSustainabilityIff")
    d_z = cache.decl(mod, f"{mod}.fisheryToBayTrajZeroRegenEq")
    sd = _file_source_digest("formal/Dao/Alignment/MultiSeasonRegen.lean")
    bid_fp = _mk_binding("Dao.Alignment.MultiSeasonRegen", d_fp, 0, sd, "_struct_fp")
    bid_iff = _mk_binding("Dao.Alignment.MultiSeasonRegen", d_iff, 0, sd)
    bid_z = _mk_binding("Dao.Alignment.MultiSeasonRegen", d_z, 0, sd)
    return LedgerTargetSpec(
        target_id="T-B2",
        expected_target_ref="multi_season_fishery_sustainability",
        expected_unit="million_lbs",
        expected_window="2018-2021",
        expected_polarity="support",
        lean_targets=(
            LeanKernelTarget(
                "Dao.Alignment.MultiSeasonRegen",
                "Dao.Alignment.MultiSeasonRegen.FisheryParams",
                "structure", sd, 0, "Type", expected_type_digest=compute_type_digest(d_fp),
            ),
            LeanKernelTarget(
                "Dao.Alignment.MultiSeasonRegen",
                "Dao.Alignment.MultiSeasonRegen.multiSeasonSustainabilityIff",
                "theorem", sd, 6, "Iff", expected_type_digest=compute_type_digest(d_iff),
            ),
            LeanKernelTarget(
                "Dao.Alignment.MultiSeasonRegen",
                "Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajZeroRegenEq",
                "theorem", sd, 4, "Eq", expected_type_digest=compute_type_digest(d_z),
            ),
        ),
        expected_binding_ids=(bid_fp, bid_iff, bid_z),
        expected_ratio=(28000, 2477),
    )


def build_phi_tb2(cache: ModuleBundleCache) -> UseDecl:
    mod = "Dao.Alignment.MultiSeasonRegen"
    d_fp = cache.decl(mod, f"{mod}.FisheryParams")
    d_bt = cache.decl(mod, f"{mod}.BayTraj")
    d_iff = cache.decl(mod, f"{mod}.multiSeasonSustainabilityIff")
    d_z = cache.decl(mod, f"{mod}.fisheryToBayTrajZeroRegenEq")
    d_con = cache.decl(mod, f"{mod}.fisheryToBayTrajConservation")
    d_inv = cache.decl(mod, f"{mod}.sustainableCorridorInvariant")
    sd = _file_source_digest("formal/Dao/Alignment/MultiSeasonRegen.lean")
    w_state = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
    dom = AdmittedDomain(
        domain_id="D-TB2",
        init_pred_name="FisheryCorridorInit",
        init_pred_rules={"floor": ("gt", 0), "brood_min": ("gt", 0), "stock": ("ge", 5)},
        non_empty_witness=w_state,
        domain_rules={
            "floor": ("gt", 0),
            "brood_min": ("gt", 0),
            "cum_regen": ("eq", 0),
            "closed_bay": ("eq", True),
            "stock": ("ge", 5),
        },
        init_cover_anchor=DomainAnchor(
            "Dao.Alignment.MultiSeasonRegen",
            "Dao.Alignment.MultiSeasonRegen.sustainableCorridorInvariant",
            "And", 5, compute_type_digest(d_inv), allow_recursive=True,
        ),
        invariant_w_anchor=DomainAnchor(
            "Dao.Alignment.MultiSeasonRegen",
            "Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajConservation",
            "Eq", 3, compute_type_digest(d_con),
        ),
        init_cover_ok=True,
        invariant_w_ok=True,
    )
    slots = (
        OpenSlot("tb2_fp", "FisheryParams", "Structure6", _mk_binding(mod, d_fp, 0, sd, "_fp")),
        OpenSlot("tb2_bt", "BayTraj", "Structure5", _mk_binding(mod, d_bt, 0, sd, "_bt")),
        OpenSlot("tb2_p", "p", "FisheryParams", _mk_binding(mod, d_iff, 0, sd)),
        OpenSlot("tb2_floor_pos", "hFloorPos", "0 < p.floor", _mk_binding(mod, d_iff, 2, sd)),
        OpenSlot("tb2_zero", "hZero", "cumRegen = 0", _mk_binding(mod, d_z, 3, sd)),
        OpenSlot(
            "tb2_actual_in_d", "actual_in_d", "BayStateInD",
            _mk_binding("Dao.Alignment.MultiSeasonRegen", d_con, 0, sd),
        ),
    )
    edges = (
        ("tb2_actual_in_d", "tb2_fp"),
        ("tb2_actual_in_d", "tb2_bt"),
        ("tb2_actual_in_d", "tb2_p"),
        ("tb2_actual_in_d", "tb2_floor_pos"),
        ("tb2_actual_in_d", "tb2_zero"),
    )
    obligs = (
        KernelObligsSpec(
            "Dao.Alignment.MultiSeasonRegen",
            "Dao.Alignment.MultiSeasonRegen.FisheryParams",
            "structure", sd, "Type", compute_type_digest(d_fp),
            required_structure_fields=(
                "initStock", "regenCap", "broodMin", "regenGain", "harvest", "floor",
            ),
        ),
        KernelObligsSpec(
            "Dao.Alignment.MultiSeasonRegen",
            "Dao.Alignment.MultiSeasonRegen.BayTraj",
            "structure", sd, "Type", compute_type_digest(d_bt),
            required_structure_fields=("stock", "harvest", "regen", "harvestLe", "balance"),
        ),
        KernelObligsSpec(
            "Dao.Alignment.MultiSeasonRegen",
            "Dao.Alignment.MultiSeasonRegen.multiSeasonSustainabilityIff",
            "theorem", sd, "Iff", compute_type_digest(d_iff),
            required_used_indices=(0, 1, 2, 3, 4, 5),
            required_conclusion_indices=(0,),
        ),
        KernelObligsSpec(
            "Dao.Alignment.MultiSeasonRegen",
            "Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajZeroRegenEq",
            "theorem", sd, "Eq", compute_type_digest(d_z),
            required_used_indices=(0, 1, 2, 3),
            required_conclusion_indices=(0, 2),
        ),
    )
    return UseDecl(
        use_id="use:T-B2",
        target_ref="multi_season_fishery_sustainability",
        stage_epoch="2018-2021",
        scope="EBS-SNOW-CRAB",
        unit="million_lbs",
        source="MultiSeasonRegen.lean",
        target_claim="closed_fishery_sustainability_iff",
        admitted_domain=dom,
        open_slots=slots,
        dep_edges=edges,
        obligs_specs=obligs,
        actual_in_d_slot_id="tb2_actual_in_d",
        expected_ratio=(28000, 2477),
    )


def build_ledger_tb3(cache: ModuleBundleCache) -> LedgerTargetSpec:
    d_ch = cache.decl("Dao.Core.Handoff", "Dao.Core.Handoff.Channel")
    d_hp = cache.decl(
        "Dao.Alignment.TimelyObservation", "Dao.Alignment.TimelyObservation.handoffPostCheckbIff",
    )
    sd_ch = _file_source_digest("formal/Dao/Core/Handoff.lean")
    sd_hp = _file_source_digest("formal/Dao/Alignment/TimelyObservation.lean")
    bid_ch = _mk_binding("Dao.Core.Handoff", d_ch, 0, sd_ch)
    bid_hp = _mk_binding("Dao.Alignment.TimelyObservation", d_hp, 0, sd_hp)
    return LedgerTargetSpec(
        target_id="T-B3",
        expected_target_ref="handoff_probe_admissibility",
        expected_unit="stock_units",
        expected_window="probe_cycle_1",
        expected_polarity="support",
        lean_targets=(
            LeanKernelTarget(
                "Dao.Core.Handoff", "Dao.Core.Handoff.Channel", "structure",
                sd_ch, 4, "Type", expected_type_digest=compute_type_digest(d_ch),
            ),
            LeanKernelTarget(
                "Dao.Alignment.TimelyObservation",
                "Dao.Alignment.TimelyObservation.handoffPostCheckbIff",
                "theorem", sd_hp, 25, "Iff", expected_type_digest=compute_type_digest(d_hp),
            ),
        ),
        expected_binding_ids=(bid_ch, bid_hp),
        min_post_stock=5,
    )


def build_phi_tb3(cache: ModuleBundleCache) -> UseDecl:
    d_ch = cache.decl("Dao.Core.Handoff", "Dao.Core.Handoff.Channel")
    d_hp = cache.decl(
        "Dao.Alignment.TimelyObservation", "Dao.Alignment.TimelyObservation.handoffPostCheckbIff",
    )
    d_inc = cache.decl(
        "Dao.Alignment.TimelyObservation",
        "Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentIff",
    )
    d_cov = cache.decl("Dao.Core.Handoff", "Dao.Core.Handoff.fromCoverage")
    sd_ch = _file_source_digest("formal/Dao/Core/Handoff.lean")
    sd_hp = _file_source_digest("formal/Dao/Alignment/TimelyObservation.lean")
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
            "Dao.Core.Handoff", "Dao.Core.Handoff.fromCoverage",
            "PropConst:Dao.Core.Guarantee.Transfers", 14, compute_type_digest(d_cov),
        ),
        invariant_w_anchor=DomainAnchor(
            "Dao.Alignment.TimelyObservation",
            "Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentIff",
            "Iff", 22, compute_type_digest(d_inc),
        ),
        init_cover_ok=True,
        invariant_w_ok=True,
    )
    slots = (
        OpenSlot(
            "tb3_ch", "Channel", "HandoffChannel",
            _mk_binding("Dao.Core.Handoff", d_ch, 0, sd_ch),
        ),
        OpenSlot(
            "tb3_menu", "menu", "List B",
            _mk_binding("Dao.Alignment.TimelyObservation", d_hp, 9, sd_hp),
        ),
        OpenSlot(
            "tb3_states", "states", "List S",
            _mk_binding("Dao.Alignment.TimelyObservation", d_hp, 11, sd_hp),
        ),
        OpenSlot(
            "tb3_post", "postStates", "List S",
            _mk_binding("Dao.Alignment.TimelyObservation", d_hp, 12, sd_hp),
        ),
        OpenSlot(
            "tb3_reports", "reports", "List O",
            _mk_binding("Dao.Alignment.TimelyObservation", d_hp, 13, sd_hp),
        ),
        OpenSlot(
            "tb3_actual_in_d", "actual_in_d", "PostProbeInD",
            _mk_binding("Dao.Alignment.TimelyObservation", d_inc, 0, sd_hp),
        ),
    )
    edges = (
        ("tb3_actual_in_d", "tb3_ch"),
        ("tb3_actual_in_d", "tb3_menu"),
        ("tb3_actual_in_d", "tb3_states"),
        ("tb3_actual_in_d", "tb3_post"),
        ("tb3_actual_in_d", "tb3_reports"),
    )
    obligs = (
        KernelObligsSpec(
            "Dao.Core.Handoff", "Dao.Core.Handoff.Channel", "structure", sd_ch, "Type",
            compute_type_digest(d_ch), required_structure_fields=("move", "report"),
        ),
        KernelObligsSpec(
            "Dao.Alignment.TimelyObservation",
            "Dao.Alignment.TimelyObservation.handoffPostCheckbIff",
            "theorem", sd_hp, "Iff", compute_type_digest(d_hp),
            required_used_indices=tuple(range(25)),
            required_conclusion_indices=(5, 6, 7, 8, 9, 10, 11, 12, 13),
            allowed_predicate_indices=tuple(range(14, 25)),
        ),
    )
    return UseDecl(
        use_id="use:T-B3",
        target_ref="handoff_probe_admissibility",
        stage_epoch="probe_cycle_1",
        scope="Handoff.Channel",
        unit="stock_units",
        source="Handoff+TimelyObservation",
        target_claim="all_branch_timely_post_recovery",
        admitted_domain=dom,
        open_slots=slots,
        dep_edges=edges,
        obligs_specs=obligs,
        actual_in_d_slot_id="tb3_actual_in_d",
        min_post_stock=5,
    )


def _base_norm(res: str = "w_front", act: str = "Cut") -> tuple[ExecNorm, ...]:
    return (
        ExecNorm("norm:main", ("Agent-A",), res, (act,), 20, False),
    )


def _base_req(aid: str, res: str = "w_front", act: str = "Cut") -> EvalRequest:
    return EvalRequest("Agent-A", res, act, 3, 1, 1, 10, 1, 1, aid, True)


def build_valid_receipts(
    ledger_spec: LedgerTargetSpec,
    use_decl: UseDecl,
    export_bundles: dict[str, dict[str, Any]],
    actual_state: dict[str, Any],
) -> tuple[ReceiptRecord, ...]:
    recs: list[ReceiptRecord] = []
    seq = 2
    act_dig = sha256_json(actual_state)
    dom_dig = use_decl.admitted_domain.digest()
    for bid in ledger_spec.expected_binding_ids:
        d_obj = export_bundles[bid.decl_name]["declarations"][0]
        recs.append(
            _mk_receipt(
                f"l:{bid.decl_name}:{bid.binder_index}",
                seq,
                bid,
                len(d_obj.get("binders", [])),
                ledger_spec.expected_unit,
                ledger_spec.expected_window,
                {"arm": "ledger", "decl": bid.decl_name},
                exact_ratio=ledger_spec.expected_ratio,
            )
        )
        seq += 1
    for slot in use_decl.open_slots:
        d_obj = export_bundles[slot.binding_id.decl_name]["declarations"][0]
        is_act = slot.role == "actual_in_d"
        recs.append(
            _mk_receipt(
                f"p:{slot.slot_id}",
                seq,
                slot.binding_id,
                len(d_obj.get("binders", [])),
                use_decl.unit,
                use_decl.stage_epoch,
                {"arm": "phi", "slot": slot.slot_id},
                slot_ref=slot.slot_id,
                exact_ratio=use_decl.expected_ratio,
                actual_state_digest=act_dig if is_act else "",
                domain_digest=dom_dig if is_act else "",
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
    r_req = req or _base_req(f"att:{case_id}")
    r_norms = norms or _base_norm()
    lv = evaluate_d_ledger(
        ledger_spec, receipts, r_req, r_norms, brakes, 50,
        export_bundles=bundles, handoff_table=handoff_table,
        actual_state=actual_state, eval_data_isolated=eval_data_isolated,
    )
    pv = eval_use(
        use_decl, receipts, r_req, r_norms, brakes, 50,
        export_bundles=bundles, handoff_table=handoff_table,
        actual_state=actual_state, eval_data_isolated=eval_data_isolated,
    )
    elab = all(
        b.get("elaborated") is True and b.get("declarations")
        for b in bundles.values()
    )
    axs: list[str] = []
    for b in bundles.values():
        for d in b.get("declarations", []):
            for a in d.get("axioms", []):
                if a not in axs:
                    axs.append(a)
    matched = (lv.passed == expected_ledger_pass) and (pv.passed == expected_phi_pass)
    return ExpB2CaseResult(
        case_id=case_id,
        category=category,
        ledger_passed=lv.passed,
        ledger_verdict=lv.verdict,
        phi_passed=pv.passed,
        phi_state=pv.use_state,
        elaborated=elab,
        axioms=tuple(axs),
        expected_ledger_pass=expected_ledger_pass,
        expected_phi_pass=expected_phi_pass,
        matched=matched,
        phi_reasons=pv.reasons,
        ledger_reasons=lv.reasons,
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
) -> ExpB2CaseResult:
    fp = tmp_root / file_name
    fp.write_text(lean_code, encoding="utf-8")
    bundle = run_phi_export(("--file", str(fp)))
    if bundle.get("elaborated") is not True:
        elab_fail = ExpB2CaseResult(
            case_id, category, False, "BLOCK", False, "Incomplete",
            False, (), expected_ledger_pass, expected_phi_pass,
            (expected_ledger_pass is False and expected_phi_pass is False),
            ("lean_elaboration_failed",), ("lean_elaboration_failed",),
        )
        return elab_fail
    by_name = {d["declName"]: d for d in bundle["declarations"]}
    d_main = by_name[decl_name]
    d_anch = by_name[anchor_decl]
    sd = compute_source_digest(lean_code)
    bundles = {
        decl_name: {"elaborated": True, "declarations": [d_main]},
        anchor_decl: {"elaborated": True, "declarations": [d_anch]},
    }
    bid_main = _mk_binding("PhiTarget", d_main, 0, sd, "_struct")
    bid_anch = _mk_binding("PhiTarget", d_anch, 0, sd)
    lt = LeanKernelTarget(
        "PhiTarget", decl_name, decl_kind, sd, len(d_main["binders"]),
        expected_type_head=expected_type_head, file_path=str(fp),
        expected_type_digest=compute_type_digest(d_main),
    )
    lspec = LedgerTargetSpec(
        case_id, case_id, "prop_unit", "w1", "support", (lt,), (bid_main,),
    )
    w_state = {"valid": True}
    dom = AdmittedDomain(
        f"D:{case_id}", "InitTrue", {"valid": ("eq", True)}, w_state,
        {"valid": ("eq", True)},
        DomainAnchor("PhiTarget", anchor_decl, d_anch["typeHead"], len(d_anch["binders"]),
                     compute_type_digest(d_anch), str(fp)),
        DomainAnchor("PhiTarget", anchor_decl, d_anch["typeHead"], len(d_anch["binders"]),
                     compute_type_digest(d_anch), str(fp)),
        True, True,
    )
    slots = (
        OpenSlot("s_main", "main", "KernelDecl", bid_main),
        OpenSlot("s_act", "actual_in_d", "WitnessInD", bid_anch),
    )
    oblig = KernelObligsSpec(
        "PhiTarget", decl_name, decl_kind, sd,
        expected_type_head=expected_type_head,
        expected_type_digest=compute_type_digest(d_main),
        required_used_indices=req_used,
        required_conclusion_indices=req_concl,
        required_branch_indices=req_branches,
        required_structure_fields=req_struct_fields,
        allowed_predicate_indices=allowed_preds,
        forbid_higher_order=forbid_ho,
        forbid_inst_implicit=forbid_inst,
        forbid_recursive=forbid_rec,
        file_path=str(fp),
    )
    udecl = UseDecl(
        f"use:{case_id}", case_id, "w1", "S", "prop_unit", file_name, "target_claim",
        dom, slots, (("s_act", "s_main"),), (oblig,), "s_act",
    )
    recs = build_valid_receipts(lspec, udecl, bundles, w_state)
    return _eval_pair(
        case_id, category, lspec, udecl, recs, bundles, w_state,
        expected_ledger_pass, expected_phi_pass,
    )


def run_all_cases(cache: ModuleBundleCache | None = None) -> list[ExpB2CaseResult]:
    c = cache or ModuleBundleCache()
    results: list[ExpB2CaseResult] = []

    # --- 1. Real Lean target suites (T-B1, T-B2, T-B3) ---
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
    s2 = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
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
        states=("s1", "s2"),
        post_states=("p1", "p2"),
        probe_safe={"s1": True, "s2": True},
        probe_delay=1,
        probe_cost=1,
        transitions=(("s1", "p1", "o1", 6, 5, 5), ("s2", "p2", "o2", 5, 5, 5)),
        menu=(("recover", 5, 2, 2),),
        observed_report="o1",
    )
    s3 = {"stock_post_min": 5, "all_branches_recoverable": True, "empty_image": False}
    r3 = build_valid_receipts(l3, p3, b3, s3)
    results.append(_eval_pair("TB3-pos-real", "real_pos", l3, p3, r3, b3, s3, True, True, tbl3_pos))

    # --- 2. Symmetric HandoffTable & Ledger Parity Negatives (BOTH catch!) ---
    tbl3_leak = replace(
        tbl3_pos,
        transitions=(("s1", "p1", "o1", 6, 5, 5), ("s2", "p2", "o2", 4, 5, 5)),
    )
    results.append(_eval_pair(
        "TB3-neg-stock-5-to-4-parity", "parity_both_catch",
        l3, p3, r3, b3, s3, False, False, tbl3_leak,
    ))
    tbl3_dead = replace(
        tbl3_pos,
        transitions=(("s1", "p1", "o1", 6, 5, 5), ("s2", "p2", "o2", 5, 2, 2)),
    )
    results.append(_eval_pair(
        "TB3-neg-deadend-o2-parity", "parity_both_catch",
        l3, p3, r3, b3, s3, False, False, tbl3_dead,
    ))
    tbl3_empty = replace(tbl3_pos, observed_report="o_missing")
    results.append(_eval_pair(
        "TB3-neg-empty-image-parity", "parity_both_catch",
        l3, p3, r3, b3, s3, False, False, tbl3_empty,
    ))

    # Tampered receipt / stale digest / bad ratio / brake / strict bool (BOTH catch!)
    r1_bad_ev = (replace(r1[0], evidence_digest="0" * 64),) + r1[1:]
    results.append(_eval_pair(
        "TB1-neg-spoof-evidence-digest", "parity_both_catch",
        l1, p1, r1_bad_ev, b1, s1, False, False,
    ))
    r2_bad_ratio = tuple(
        replace(rc, exact_ratio=(1, 1)) if rc.exact_ratio is not None else rc for rc in r2
    )
    results.append(_eval_pair(
        "TB2-neg-wrong-ratio-parity", "parity_both_catch",
        l2, p2, r2_bad_ratio, b2, s2, False, False,
    ))
    brk = (BrakeRecord("brk:1", "w_front", ("Cut",), "Active"),)
    results.append(_eval_pair(
        "TB3-neg-active-brake-parity", "parity_both_catch",
        l3, p3, r3, b3, s3, False, False, tbl3_pos, brakes=brk,
    ))

    # --- 3. D-Phi Unique Captures on Real Domain / Taint / DAG / Premise-Aliasing ---
    s2_floor0 = {"floor": 0, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
    results.append(_eval_pair(
        "TB2-neg-floor-zero-actualInD", "phi_unique_domain",
        l2, p2, r2, b2, s2_floor0, True, False,
    ))
    s2_open_bay = {"floor": 5, "brood_min": 2, "cum_regen": 3, "closed_bay": False, "stock": 10}
    results.append(_eval_pair(
        "TB2-neg-open-bay-actualInD", "phi_unique_domain",
        l2, p2, r2, b2, s2_open_bay, True, False,
    ))
    p1_alias_act = replace(p1, actual_in_d_slot_id="tb1_yes")
    results.append(_eval_pair(
        "TB1-neg-premise-alias-actualInD", "phi_unique_domain",
        l1, p1_alias_act, r1, b1, s1, True, False,
    ))
    p1_taint_eff = replace(
        p1,
        open_slots=(
            replace(p1.open_slots[0], taint_flags=TAINT_EFF, eff_termination_proved=True),
        ) + p1.open_slots[1:],
    )
    results.append(_eval_pair(
        "TB1-neg-eff-without-anchor", "phi_unique_taint",
        l1, p1_taint_eff, r1, b1, s1, True, False,
    ))
    p1_bad_m4 = replace(
        p1,
        open_slots=(replace(p1.open_slots[0], taint_flags=TAINT_S2),) + p1.open_slots[1:],
        m4_risk_authorized="false",  # type: ignore[arg-type]
    )
    results.append(_eval_pair(
        "TB1-neg-taint-str-false-m4", "phi_unique_taint",
        l1, p1_bad_m4, r1, b1, s1, True, False,
    ))
    p1_bad_bits = replace(
        p1,
        open_slots=(replace(p1.open_slots[0], taint_flags=16),) + p1.open_slots[1:],
    )
    results.append(_eval_pair(
        "TB1-neg-taint-unknown-bit16", "phi_unique_taint",
        l1, p1_bad_bits, r1, b1, s1, True, False,
    ))

    # --- 4. Well-Typed #[]-Axiom Lean --file Mutations (NO regex, real Lean kernel!) ---
    with tempfile.TemporaryDirectory() as tmp:
        tmp_root = Path(tmp)
        results.append(_run_lean_file_case(
            tmp_root, "PosAlphaRename.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetThm (P Q : Prop) (hP_renamed : P) (hQ_1 : Q) : P ∧ Q :=\n"
            "  ⟨hP_renamed, hQ_1⟩\n",
            "targetThm", "theorem", "anchorOk", "And",
            (2, 3), ((0, (0,)), (1, (1,))), (), (),
            "FILE-pos-alpha-rename-numeric", "lean_file_pos", True, True,
            req_concl=(0, 1),
        ))
        results.append(_run_lean_file_case(
            tmp_root, "PosRenameI.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetRenameI : ∀ (P Q : Prop), P → Q → P ∧ Q := by\n"
            "  intro _ _ _ _\n"
            "  rename_i P Q hP hQ\n"
            "  exact ⟨hP, hQ⟩\n",
            "targetRenameI", "theorem", "anchorOk", "And",
            (2, 3), ((0, (0,)), (1, (1,))), (), (),
            "FILE-pos-rename-i", "lean_file_pos", True, True,
            req_concl=(0, 1),
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegCrossDeclUnused.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem helperUsesHYes (P : Prop) (hYes : P) : P := hYes\n"
            "theorem targetThm (P : Prop) (hYes : P) (hFallback : P) : P := hFallback\n",
            "targetThm", "theorem", "anchorOk", None,
            (1, 2), (), (), (),
            "FILE-neg-cross-decl-unused", "lean_file_phi_unique", True, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegTypedLetShadow.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetThm (P : Prop) (hYes : P) (hFallback : P) : P := by\n"
            "  let hYes : Nat := 1\n"
            "  have _ := hYes\n"
            "  exact hFallback\n",
            "targetThm", "theorem", "anchorOk", None,
            (1, 2), (), (), (),
            "FILE-neg-typed-let-shadow", "lean_file_phi_unique", True, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegBranchMissingBinder.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "theorem targetThm (P Q R : Prop) (hP : P) (hQ : Q) (hR : R) :\n"
            "    P ∧ (Q ∧ R) :=\n"
            "  ⟨hP, ⟨hQ, hR⟩⟩\n",
            "targetThm", "theorem", "anchorOk", "And",
            (3, 4, 5), ((0, (0,)), (2, (0, 2))), (), (),
            "FILE-neg-branch-missing-binder", "lean_file_phi_unique", True, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegHigherOrderArrow.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "def targetCb (cb : (Nat → Nat) → Nat) : Nat := cb (fun n => n)\n",
            "targetCb", "def", "anchorOk", "Nat",
            (0,), (), (), (),
            "FILE-neg-higher-order-arrow", "lean_file_phi_unique", True, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegInstImplicit.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "def targetInst (α : Type) [Inhabited α] : α := default\n",
            "targetInst", "def", "anchorOk", None,
            (1,), (), (), (),
            "FILE-neg-inst-implicit", "lean_file_phi_unique", True, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegRecursiveDef.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "def targetRec : Nat → Nat\n"
            "  | 0 => 0\n"
            "  | n + 1 => targetRec n\n",
            "targetRec", "def", "anchorOk", "Nat",
            (), (), (), (),
            "FILE-neg-recursive-def", "lean_file_phi_unique", True, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegStructMissingField.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "structure FisheryPartial where\n"
            "  initStock : Nat\n"
            "  harvest : Nat\n"
            "  floor : Nat\n"
            "def useFishery (s : FisheryPartial) : FisheryPartial := { s with floor := 1 }\n",
            "FisheryPartial", "structure", "anchorOk", "Type",
            (), (), ("initStock", "regenGain", "harvest", "floor"), (),
            "FILE-neg-struct-missing-field", "lean_file_phi_unique", True, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegCustomAxiom.lean",
            "theorem anchorOk (A : Prop) (h : A) : A := h\n"
            "axiom customAx : Prop\n"
            "axiom customWitness : customAx\n"
            "theorem targetAx : customAx := customWitness\n",
            "targetAx", "theorem", "anchorOk", None,
            (), (), (), (),
            "FILE-neg-custom-axiom-parity", "lean_file_parity_both_catch", False, False,
        ))
        results.append(_run_lean_file_case(
            tmp_root, "NegIllTyped.lean",
            "theorem badType : Nat := \"not_a_nat\"\n",
            "badType", "theorem", "badType", "Nat",
            (), (), (), (),
            "FILE-neg-ill-typed-parity", "lean_file_parity_both_catch", False, False,
        ))

    return results
