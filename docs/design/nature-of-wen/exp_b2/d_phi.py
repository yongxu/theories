"""Ultra-thin kernel-backed D-Phi engine for Exp B2 (ZERO Python regex heuristics).

Consumes `formal/Dao/Test/PhiExport.lean` JSON directly. Pure Python stdlib ONLY.
ZERO bare `assert`, ZERO float literals, exact Fraction, ZERO `mirror/` or `wen/` imports.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from common import (
    BindingId,
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffTable,
    ReceiptRecord,
    check_exec_governance,
    compute_type_digest,
    eval_handoff_table,
    is_nonempty_str,
    is_strict_bool,
    is_strict_int,
    run_phi_export,
    sha256_json,
    validate_receipt_strict,
)


VALID_TAGS = frozenset({"验", "愿", "闻"})
TAINT_S2, TAINT_S3, TAINT_U, TAINT_EFF = 1, 2, 4, 8
KNOWN_TAINT_MASK = TAINT_S2 | TAINT_S3 | TAINT_U | TAINT_EFF


@dataclass(frozen=True)
class DomainAnchor:
    module: str
    decl_name: str
    expected_type_head: str
    expected_binder_count: int
    expected_type_digest: str | None = None
    file_path: str | None = None
    allow_recursive: bool = False


@dataclass(frozen=True)
class KernelObligsSpec:
    module: str
    decl_name: str
    decl_kind: str
    source_digest: str
    expected_type_head: str | None = None
    expected_type_digest: str | None = None
    required_used_indices: tuple[int, ...] = ()
    required_conclusion_indices: tuple[int, ...] = ()
    required_branch_indices: tuple[tuple[int, tuple[int, ...]], ...] = ()
    required_structure_fields: tuple[str, ...] = ()
    allowed_predicate_indices: tuple[int, ...] = ()
    allowed_inst_indices: tuple[int, ...] = ()
    forbid_higher_order: bool = True
    forbid_inst_implicit: bool = True
    forbid_recursive: bool = True
    file_path: str | None = None


@dataclass(frozen=True)
class WallTaint:
    has_s2: bool = False
    has_s3: bool = False
    has_u: bool = False
    has_eff: bool = False

    @property
    def pure_s1(self) -> bool:
        return not (self.has_s2 or self.has_s3 or self.has_u or self.has_eff)

    @classmethod
    def from_flags(cls, flags: int | None) -> tuple[WallTaint, bool]:
        if flags is None:
            return (cls(), True)
        if not is_strict_int(flags) or flags < 0 or (flags & ~KNOWN_TAINT_MASK) != 0:
            return (cls(has_u=True), False)
        return (
            cls(
                bool(flags & TAINT_S2),
                bool(flags & TAINT_S3),
                bool(flags & TAINT_U),
                bool(flags & TAINT_EFF),
            ),
            True,
        )

    def join(self, other: WallTaint) -> WallTaint:
        return WallTaint(
            self.has_s2 or other.has_s2,
            self.has_s3 or other.has_s3,
            self.has_u or other.has_u,
            self.has_eff or other.has_eff,
        )

    def discharge_eff(self, proved: bool, anchor_ok: bool) -> WallTaint:
        if is_strict_bool(proved) and proved and anchor_ok:
            return WallTaint(self.has_s2, self.has_s3, self.has_u, False)
        return self


@dataclass(frozen=True)
class OpenSlot:
    slot_id: str
    role: str
    slot_ty: str
    binding_id: BindingId
    override_target_ref: str | None = None
    override_epoch: str | None = None
    override_scope: str | None = None
    override_unit: str | None = None
    override_source: str | None = None
    override_tag: str | None = None
    taint_flags: int | None = None
    eff_termination_proved: bool | None = None
    termination_anchor: DomainAnchor | None = None


@dataclass(frozen=True)
class ResolvedSlot:
    slot_id: str
    target_ref: str
    epoch: str
    role: str
    scope: str
    unit: str
    source: str
    slot_ty: str
    tag: str
    binding_id: BindingId
    taint: WallTaint

    def is_complete(self) -> bool:
        req = (
            self.slot_id,
            self.target_ref,
            self.epoch,
            self.role,
            self.scope,
            self.unit,
            self.source,
            self.slot_ty,
        )
        return (
            all(is_nonempty_str(f) for f in req)
            and self.tag in VALID_TAGS
            and len(self.binding_id.validate()) == 0
        )


@dataclass(frozen=True)
class AdmittedDomain:
    domain_id: str
    init_pred_name: str
    init_pred_rules: dict[str, tuple[str, Any]]
    non_empty_witness: dict[str, Any] | None
    domain_rules: dict[str, tuple[str, Any]]
    init_cover_anchor: DomainAnchor | None = None
    invariant_w_anchor: DomainAnchor | None = None
    init_cover_ok: bool = False
    invariant_w_ok: bool = False

    def digest(self) -> str:
        return sha256_json(
            {
                "domain_id": self.domain_id,
                "init_pred_name": self.init_pred_name,
                "init_pred_rules": self.init_pred_rules,
                "domain_rules": self.domain_rules,
            }
        )


@dataclass(frozen=True)
class UseDecl:
    use_id: str
    target_ref: str
    stage_epoch: str
    scope: str
    unit: str
    source: str
    target_claim: str
    admitted_domain: AdmittedDomain
    open_slots: tuple[OpenSlot, ...]
    dep_edges: tuple[tuple[str, str], ...]
    obligs_specs: tuple[KernelObligsSpec, ...]
    actual_in_d_slot_id: str
    expected_ratio: tuple[int, int] | None = None
    min_post_stock: int | None = None
    default_tag: str = "验"
    m4_risk_authorized: bool | None = None


@dataclass(frozen=True)
class PhiVerdict:
    passed: bool
    fence_allowed: bool
    use_state: str
    pre_gates: dict[str, bool]
    slot_verdicts: dict[str, str]
    wall_taint: WallTaint
    reasons: tuple[str, ...]
    verified_decls: tuple[str, ...]


def _fetch_decl(
    module: str,
    decl_name: str,
    file_path: str | None,
    export_bundles: dict[str, dict[str, Any]] | None,
    formal_dir: Path | None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    bundle = export_bundles.get(decl_name) if export_bundles else None
    if bundle is None and export_bundles and module in export_bundles:
        bundle = export_bundles[module]
    if bundle is None:
        args = (
            ("--file", file_path, "--decl", decl_name)
            if file_path is not None
            else ("--module", module, "--decl", decl_name)
        )
        bundle = (
            run_phi_export(args, formal_dir=formal_dir)
            if formal_dir is not None
            else run_phi_export(args)
        )
    if not isinstance(bundle, dict) or bundle.get("elaborated") is not True:
        errs = bundle.get("errors", []) if isinstance(bundle, dict) else []
        return (False, [f"phi_lean_not_elaborated:{decl_name}:{errs}"], None)
    decls = bundle.get("declarations", [])
    match = next(
        (d for d in decls if isinstance(d, dict) and d.get("declName") == decl_name),
        None,
    )
    if match is None:
        return (False, [f"phi_missing_lean_decl:{decl_name}"], None)
    if match.get("elaborated") is not True:
        return (False, [f"phi_decl_not_elaborated:{decl_name}"], match)
    return (True, [], match)


def verify_theorem_anchor(
    anchor: DomainAnchor | None,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    formal_dir: Path | None = None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    if anchor is None:
        return (False, ["missing_domain_anchor"], None)
    ok, errs, d_obj = _fetch_decl(
        anchor.module, anchor.decl_name, anchor.file_path, export_bundles, formal_dir,
    )
    if not ok or d_obj is None:
        return (False, errs, None)
    if d_obj.get("declKind") != "theorem":
        return (False, [f"anchor_not_theorem:{anchor.decl_name}:{d_obj.get('declKind')}"], d_obj)
    axioms = d_obj.get("axioms")
    if not isinstance(axioms, list) or len(axioms) != 0:
        return (False, [f"anchor_nonzero_axioms:{anchor.decl_name}:{axioms}"], d_obj)
    if not anchor.allow_recursive and d_obj.get("isRecursive") is not False:
        return (False, [f"anchor_recursive:{anchor.decl_name}"], d_obj)
    if d_obj.get("typeHead") != anchor.expected_type_head:
        return (False, [f"anchor_type_head_mismatch:{anchor.decl_name}"], d_obj)
    binders = d_obj.get("binders", [])
    if not isinstance(binders, list) or len(binders) != anchor.expected_binder_count:
        return (False, [f"anchor_binder_count_mismatch:{anchor.decl_name}"], d_obj)
    if anchor.expected_type_digest is not None:
        if compute_type_digest(d_obj) != anchor.expected_type_digest:
            return (False, [f"anchor_type_digest_mismatch:{anchor.decl_name}"], d_obj)
    return (True, [], d_obj)


def check_kernel_obligs(
    spec: KernelObligsSpec,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    formal_dir: Path | None = None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    ok, errs, d_obj = _fetch_decl(
        spec.module, spec.decl_name, spec.file_path, export_bundles, formal_dir,
    )
    if not ok or d_obj is None:
        return (False, errs, None)
    out_errs: list[str] = []
    if d_obj.get("declKind") != spec.decl_kind:
        out_errs.append(f"obligs_decl_kind_mismatch:{spec.decl_name}")
    axioms = d_obj.get("axioms")
    if not isinstance(axioms, list) or len(axioms) != 0:
        out_errs.append(f"obligs_nonzero_axioms:{spec.decl_name}:{axioms}")
    if spec.forbid_recursive and d_obj.get("isRecursive") is not False:
        out_errs.append(f"obligs_forbidden_recursive:{spec.decl_name}")
    if spec.expected_type_head is not None and d_obj.get("typeHead") != spec.expected_type_head:
        out_errs.append(f"obligs_type_head_mismatch:{spec.decl_name}")
    if spec.expected_type_digest is not None:
        if compute_type_digest(d_obj) != spec.expected_type_digest:
            out_errs.append(f"obligs_type_digest_mismatch:{spec.decl_name}")

    binders = d_obj.get("binders", [])
    by_idx: dict[int, dict[str, Any]] = {}
    allowed_preds = set(spec.allowed_predicate_indices)
    allowed_insts = set(spec.allowed_inst_indices)
    for b in binders:
        if not isinstance(b, dict) or not is_strict_int(b.get("index")):
            out_errs.append(f"obligs_malformed_binder:{spec.decl_name}")
            continue
        idx = b["index"]
        by_idx[idx] = b
        if spec.forbid_inst_implicit and b.get("isInstImplicit") is True:
            if idx not in allowed_insts:
                out_errs.append(f"obligs_forbidden_inst_implicit:{spec.decl_name}:{idx}")
        if spec.forbid_higher_order and b.get("isHigherOrderArrow") is True:
            if idx not in allowed_preds:
                out_errs.append(f"obligs_forbidden_higher_order:{spec.decl_name}:{idx}")

    val_used = set(d_obj.get("valueUsedFVars", []))
    concl_used = set(d_obj.get("conclusionUsedFVars", []))
    for idx in spec.required_used_indices:
        b = by_idx.get(idx)
        if b is None:
            out_errs.append(f"obligs_missing_binder_index:{spec.decl_name}:{idx}")
        elif b.get("fvarId") not in val_used:
            out_errs.append(f"obligs_binder_unused_in_value:{spec.decl_name}:{idx}")
    for idx in spec.required_conclusion_indices:
        b = by_idx.get(idx)
        if b is None:
            out_errs.append(f"obligs_missing_concl_index:{spec.decl_name}:{idx}")
        elif b.get("fvarId") not in concl_used:
            out_errs.append(f"obligs_binder_unused_in_conclusion:{spec.decl_name}:{idx}")

    branch_map = {
        br.get("branchIndex"): br
        for br in d_obj.get("branchUsedBinders", [])
        if isinstance(br, dict)
    }
    for b_idx, req_idxs in spec.required_branch_indices:
        br = branch_map.get(b_idx)
        if br is None:
            out_errs.append(f"obligs_missing_branch:{spec.decl_name}:{b_idx}")
            continue
        br_fvars = set(br.get("fvarIds", []))
        br_indices = set(br.get("indices", []))
        for r_idx in req_idxs:
            b = by_idx.get(r_idx)
            if b is None or r_idx not in br_indices or b.get("fvarId") not in br_fvars:
                out_errs.append(f"obligs_branch_missing_binder:{spec.decl_name}:b{b_idx}:i{r_idx}")

    s_fields = set(d_obj.get("structureFields", []))
    for sf in spec.required_structure_fields:
        if sf not in s_fields:
            out_errs.append(f"obligs_missing_structure_field:{spec.decl_name}:{sf}")

    return (len(out_errs) == 0, out_errs, d_obj)


def _pick(override: str | None, default: str) -> str:
    return override if override is not None else default


def resolve_slot(
    slot: OpenSlot,
    decl: UseDecl,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    formal_dir: Path | None = None,
) -> tuple[ResolvedSlot, list[str]]:
    errs: list[str] = []
    taint, flags_ok = WallTaint.from_flags(slot.taint_flags)
    if not flags_ok:
        errs.append(f"invalid_taint_flags:{slot.slot_id}")
    eff_proved = False if slot.eff_termination_proved is None else slot.eff_termination_proved
    if not is_strict_bool(eff_proved):
        errs.append(f"non_strict_eff_bool:{slot.slot_id}")
        eff_proved = False
    if taint.has_eff and eff_proved:
        anch_ok, anch_errs, _ = verify_theorem_anchor(
            slot.termination_anchor, export_bundles=export_bundles, formal_dir=formal_dir,
        )
        if not anch_ok:
            errs.extend(anch_errs)
        taint = taint.discharge_eff(eff_proved, anch_ok)
    res = ResolvedSlot(
        slot_id=slot.slot_id,
        target_ref=_pick(slot.override_target_ref, decl.target_ref),
        epoch=_pick(slot.override_epoch, decl.stage_epoch),
        role=slot.role,
        scope=_pick(slot.override_scope, decl.scope),
        unit=_pick(slot.override_unit, decl.unit),
        source=_pick(slot.override_source, decl.source),
        slot_ty=slot.slot_ty,
        tag=_pick(slot.override_tag, decl.default_tag),
        binding_id=slot.binding_id,
        taint=taint,
    )
    if not res.is_complete():
        errs.append(f"incomplete_open_slot:{slot.slot_id}")
    return (res, errs)


def eval_domain_rules(
    state: dict[str, Any] | None,
    rules: dict[str, tuple[str, Any]],
) -> tuple[bool, list[str]]:
    if state is None:
        return (False, ["missing_state"])
    if not rules:
        return (False, ["empty_domain_rules"])
    errs: list[str] = []
    for field, (op, target) in rules.items():
        if field not in state:
            errs.append(f"missing_domain_field:{field}")
            continue
        val = state[field]
        if op == "eq":
            if is_strict_bool(target):
                if not is_strict_bool(val) or val != target:
                    errs.append(f"domain_eq_fail:{field}")
            elif is_strict_int(target):
                if not is_strict_int(val) or val != target:
                    errs.append(f"domain_eq_fail:{field}")
            elif type(val) is not type(target) or val != target:
                errs.append(f"domain_eq_fail:{field}")
        elif op == "gt":
            if not is_strict_int(val) or not is_strict_int(target) or not (val > target):
                errs.append(f"domain_gt_fail:{field}")
        elif op == "ge":
            if not is_strict_int(val) or not is_strict_int(target) or not (val >= target):
                errs.append(f"domain_ge_fail:{field}")
        elif op == "in":
            if val not in target:
                errs.append(f"domain_in_fail:{field}")
        else:
            errs.append(f"domain_unknown_op:{op}")
    return (len(errs) == 0, errs)


def check_dag_acyclic(nodes: set[str], edges: tuple[tuple[str, str], ...]) -> list[str]:
    adj: dict[str, list[str]] = {n: [] for n in nodes}
    for src, dst in edges:
        if src == dst or src not in nodes or dst not in nodes:
            return []
        adj[src].append(dst)
    state: dict[str, int] = {}
    order: list[str] = []

    def dfs(u: str) -> bool:
        state[u] = 1
        for v in adj.get(u, []):
            st = state.get(v, 0)
            if st == 1 or (st == 0 and not dfs(v)):
                return False
        state[u] = 2
        order.append(u)
        return True

    for n in sorted(adj):
        if state.get(n, 0) == 0 and not dfs(n):
            return []
    return order


def fold_slot_receipts(
    slot: ResolvedSlot,
    receipts: tuple[ReceiptRecord, ...],
    seq_now: int,
    decl_map: dict[str, tuple[KernelObligsSpec, dict[str, Any]]],
    expected_ratio: tuple[int, int] | None,
    actual_state_digest: str | None = None,
    domain_digest: str | None = None,
) -> tuple[str, int | None, list[str]]:
    matching = [
        rec for rec in receipts
        if rec.seq <= seq_now and not rec.withdrawn
        and (rec.valid_until_seq is None or seq_now <= rec.valid_until_seq)
        and is_nonempty_str(rec.slot_ref) and rec.slot_ref == slot.slot_id
    ]
    if not matching:
        return ("Unresolved", None, [f"missing_slot_receipt:{slot.slot_id}"])
    errs: list[str] = []
    supports: list[ReceiptRecord] = []
    refutes: list[ReceiptRecord] = []
    inconsistents: list[ReceiptRecord] = []
    for rec in matching:
        spec_pair = decl_map.get(rec.binding_id.decl_name)
        exp_bc = len(spec_pair[1].get("binders", [])) if spec_pair else None
        exp_sd = spec_pair[0].source_digest if spec_pair else None
        exp_td = compute_type_digest(spec_pair[1]) if spec_pair else None
        r_errs = validate_receipt_strict(
            rec,
            expected_binder_count=exp_bc,
            expected_source_digest=exp_sd,
            expected_type_digest=exp_td,
        )
        if r_errs:
            errs.extend(r_errs)
            continue
        if rec.binding_id != slot.binding_id:
            errs.append(f"slot_binding_id_mismatch:{slot.slot_id}")
            continue
        if rec.unit != slot.unit or rec.window != slot.epoch:
            errs.append(f"slot_unit_window_mismatch:{slot.slot_id}")
            continue
        if slot.role == "actual_in_d":
            if rec.actual_state_digest != actual_state_digest:
                errs.append(f"actual_state_digest_mismatch:{slot.slot_id}")
                continue
            if rec.domain_digest != domain_digest:
                errs.append(f"domain_digest_mismatch:{slot.slot_id}")
                continue
        if rec.polarity == "inconsistent":
            inconsistents.append(rec)
        elif rec.polarity == "refute":
            refutes.append(rec)
        elif rec.polarity == "support":
            if rec.standing != "LI" or not rec.verified or rec.stale or not rec.discharged:
                errs.append(f"slot_non_li_stale_or_undischarged:{slot.slot_id}")
            elif rec.pre_reg_epoch >= rec.receipt_epoch or rec.pre_reg_seq >= rec.seq:
                errs.append(f"slot_prereg_order:{slot.slot_id}")
            elif not rec.eval_data_isolated:
                errs.append(f"slot_not_isolated:{slot.slot_id}")
            elif expected_ratio is not None and (
                rec.exact_ratio is None or Fraction(*rec.exact_ratio) != Fraction(*expected_ratio)
            ):
                errs.append(f"slot_ratio_mismatch:{slot.slot_id}")
            else:
                supports.append(rec)
    if inconsistents:
        latest_inc = max(inconsistents, key=lambda r: r.seq)
        return ("Inconsistent", latest_inc.seq, [f"slot_inconsistent:{slot.slot_id}"])
    if refutes:
        latest_ref = max(refutes, key=lambda r: r.seq)
        return ("Refuted", latest_ref.seq, [f"slot_refuted:{slot.slot_id}"])
    if errs or not supports:
        return ("Unresolved", None, errs or [f"no_valid_slot_support:{slot.slot_id}"])
    return (max(supports, key=lambda r: r.seq).strength, None, [])


def eval_use(
    use_decl: UseDecl,
    receipts: tuple[ReceiptRecord, ...],
    req: EvalRequest,
    norms: tuple[ExecNorm, ...],
    brakes: tuple[BrakeRecord, ...],
    seq_now: int,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    handoff_table: HandoffTable | None = None,
    actual_state: dict[str, Any] | None = None,
    eval_data_isolated: bool = True,
    formal_dir: Path | None = None,
) -> PhiVerdict:
    reasons: list[str] = []
    if not is_strict_int(seq_now) or seq_now <= 0:
        return PhiVerdict(False, False, "Incomplete", {}, {}, WallTaint(), ("invalid_seq",), ())
    reasons.extend(check_exec_governance(req, norms, brakes))

    if handoff_table is not None:
        h_res = eval_handoff_table(handoff_table)
        if not h_res.valid:
            reasons.extend(h_res.errors)
        else:
            if h_res.empty_image:
                reasons.append("handoff_empty_image_inconsistent")
            if not h_res.common:
                reasons.append("handoff_common_failed")
            if not h_res.probe_safe:
                reasons.append("handoff_probe_unsafe")
            if not h_res.all_branches_recoverable:
                reasons.append("handoff_branch_unrecoverable")
            if (
                use_decl.min_post_stock is not None
                and h_res.stock_post_min < use_decl.min_post_stock
            ):
                reasons.append("handoff_post_stock_below_min")

    decl_map: dict[str, tuple[KernelObligsSpec, dict[str, Any]]] = {}
    verified_decls: list[str] = []
    kernel_ok = True
    for ob_spec in use_decl.obligs_specs:
        k_ok, k_errs, d_obj = check_kernel_obligs(
            ob_spec, export_bundles=export_bundles, formal_dir=formal_dir,
        )
        if not k_ok:
            kernel_ok = False
            reasons.extend(k_errs)
        if d_obj is not None:
            decl_map[ob_spec.decl_name] = (ob_spec, d_obj)
            if k_ok:
                verified_decls.append(ob_spec.decl_name)

    resolved: dict[str, ResolvedSlot] = {}
    seen_bids: set[BindingId] = set()
    slots_ok = True
    for slot in use_decl.open_slots:
        res, s_errs = resolve_slot(
            slot, use_decl, export_bundles=export_bundles, formal_dir=formal_dir,
        )
        if s_errs:
            slots_ok = False
            reasons.extend(s_errs)
        if res.slot_id in resolved:
            slots_ok = False
            reasons.append(f"duplicate_slot_id:{res.slot_id}")
        if res.binding_id in seen_bids:
            slots_ok = False
            reasons.append(f"duplicate_binding_id:{res.slot_id}")
        seen_bids.add(res.binding_id)
        resolved[res.slot_id] = res

    act_slot = resolved.get(use_decl.actual_in_d_slot_id)
    if act_slot is None or act_slot.role != "actual_in_d":
        slots_ok = False
        reasons.append("invalid_or_aliased_actualInD_slot")

    dom = use_decl.admitted_domain
    init_ne_ok, init_ne_errs = eval_domain_rules(dom.non_empty_witness, dom.init_pred_rules)
    dom_ne_ok, dom_ne_errs = eval_domain_rules(dom.non_empty_witness, dom.domain_rules)
    gate_a = (
        is_nonempty_str(dom.domain_id)
        and is_nonempty_str(dom.init_pred_name)
        and init_ne_ok
        and dom_ne_ok
    )
    if not gate_a:
        reasons.extend(init_ne_errs + dom_ne_errs or ["gate_domainNonEmpty_fail"])

    c_ok, c_errs, c_obj = verify_theorem_anchor(
        dom.init_cover_anchor, export_bundles=export_bundles, formal_dir=formal_dir,
    )
    i_ok, i_errs, i_obj = verify_theorem_anchor(
        dom.invariant_w_anchor, export_bundles=export_bundles, formal_dir=formal_dir,
    )
    if c_obj is not None and dom.init_cover_anchor is not None:
        decl_map.setdefault(
            dom.init_cover_anchor.decl_name,
            (
                KernelObligsSpec(
                    dom.init_cover_anchor.module,
                    dom.init_cover_anchor.decl_name,
                    "theorem",
                    next(
                        (s.binding_id.source_digest for s in use_decl.open_slots
                         if s.binding_id.decl_name == dom.init_cover_anchor.decl_name),
                        use_decl.obligs_specs[0].source_digest if use_decl.obligs_specs else "",
                    ),
                ),
                c_obj,
            ),
        )
    if i_obj is not None and dom.invariant_w_anchor is not None:
        decl_map.setdefault(
            dom.invariant_w_anchor.decl_name,
            (
                KernelObligsSpec(
                    dom.invariant_w_anchor.module,
                    dom.invariant_w_anchor.decl_name,
                    "theorem",
                    next(
                        (s.binding_id.source_digest for s in use_decl.open_slots
                         if s.binding_id.decl_name == dom.invariant_w_anchor.decl_name),
                        use_decl.obligs_specs[0].source_digest if use_decl.obligs_specs else "",
                    ),
                ),
                i_obj,
            ),
        )
    gate_b = (
        is_strict_bool(dom.init_cover_ok)
        and dom.init_cover_ok
        and is_strict_bool(dom.invariant_w_ok)
        and dom.invariant_w_ok
        and c_ok
        and i_ok
    )
    if not gate_b:
        reasons.extend(c_errs + i_errs or ["gate_universalInitCover_fail"])

    topo = check_dag_acyclic(set(resolved), use_decl.dep_edges)
    seen_seqs: set[int] = set()
    seq_ok = True
    for rec in receipts:
        if rec.seq in seen_seqs:
            seq_ok = False
            reasons.append(f"duplicate_seq:{rec.seq}")
        seen_seqs.add(rec.seq)
        sp = decl_map.get(rec.binding_id.decl_name)
        exp_bc = len(sp[1].get("binders", [])) if sp else None
        exp_sd = sp[0].source_digest if sp else None
        exp_td = compute_type_digest(sp[1]) if sp else None
        r_errs = validate_receipt_strict(
            rec,
            expected_binder_count=exp_bc,
            expected_source_digest=exp_sd,
            expected_type_digest=exp_td,
        )
        if r_errs:
            reasons.extend(r_errs)
    prereg_ok = all(
        is_strict_int(r.pre_reg_epoch)
        and is_strict_int(r.receipt_epoch)
        and is_strict_int(r.pre_reg_seq)
        and is_strict_int(r.seq)
        and r.pre_reg_epoch < r.receipt_epoch
        and r.pre_reg_seq < r.seq
        for r in receipts
        if r.seq <= seq_now and not r.withdrawn
    )
    claim_in_slots = any(s.role == use_decl.target_claim for s in resolved.values())
    gate_c = (
        bool(topo)
        and seq_ok
        and prereg_ok
        and eval_data_isolated is True
        and not claim_in_slots
    )
    if not gate_c:
        reasons.append("gate_antiCircularity_fail")

    act_init_ok, act_init_errs = eval_domain_rules(actual_state, dom.init_pred_rules)
    act_dom_ok, act_dom_errs = eval_domain_rules(actual_state, dom.domain_rules)
    act_state_digest = sha256_json(actual_state) if actual_state is not None else ""
    dom_digest = dom.digest()
    slot_verdicts: dict[str, str] = {}
    node_taints: dict[str, WallTaint] = {}
    refute_seqs: list[int] = []
    for sid, rslot in resolved.items():
        verdict, ref_seq, s_errs = fold_slot_receipts(
            rslot,
            receipts,
            seq_now,
            decl_map,
            use_decl.expected_ratio,
            actual_state_digest=act_state_digest,
            domain_digest=dom_digest,
        )
        slot_verdicts[sid] = verdict
        node_taints[sid] = rslot.taint
        if ref_seq is not None:
            refute_seqs.append(ref_seq)
        reasons.extend(s_errs)

    av = slot_verdicts.get(use_decl.actual_in_d_slot_id)
    actual_rec_ok = (
        act_slot is not None
        and act_slot.role == "actual_in_d"
        and av in ("FormallyProved", "CheckedOnFiniteDomain", "EmpiricallySupported")
    )
    gate_d = act_init_ok and act_dom_ok and actual_rec_ok
    if not gate_d:
        reasons.extend(act_init_errs + act_dom_errs or ["gate_actualInD_fail"])

    children_of: dict[str, list[str]] = {}
    for parent, child in use_decl.dep_edges:
        children_of.setdefault(parent, []).append(child)
    for nid in topo:
        for ch in children_of.get(nid, []):
            node_taints[nid] = node_taints.get(nid, WallTaint()).join(
                node_taints.get(ch, WallTaint())
            )
            ch_v = slot_verdicts.get(ch)
            if ch_v == "Inconsistent":
                slot_verdicts[nid] = "Inconsistent"
                reasons.append(f"taint_propagated_inconsistent:{ch}->{nid}")
            elif ch_v == "Refuted" and slot_verdicts.get(nid) != "Inconsistent":
                slot_verdicts[nid] = "Refuted"
                reasons.append(f"taint_propagated_refuted:{ch}->{nid}")
            elif (
                ch_v == "Unresolved"
                and slot_verdicts.get(nid) not in ("Inconsistent", "Refuted")
            ):
                slot_verdicts[nid] = "Unresolved"
                reasons.append(f"taint_propagated_unresolved:{ch}->{nid}")

    total_taint = WallTaint()
    for wt in node_taints.values():
        total_taint = total_taint.join(wt)
    pre_gates = {
        "domainNonEmpty": gate_a,
        "universalInitCover": gate_b,
        "antiCircularity": gate_c,
        "actualInD": gate_d,
    }
    has_handoff_inconsistent = "handoff_empty_image_inconsistent" in reasons
    if any(v == "Inconsistent" for v in slot_verdicts.values()) or has_handoff_inconsistent:
        return PhiVerdict(
            False, False, "Inconsistent", pre_gates, slot_verdicts, total_taint,
            tuple(reasons), tuple(verified_decls),
        )
    if any(v == "Refuted" for v in slot_verdicts.values()) or refute_seqs:
        seq_late = max(refute_seqs) if refute_seqs else seq_now
        return PhiVerdict(
            False, False, f"Reopened(Refuted, {seq_late})", pre_gates, slot_verdicts,
            total_taint, tuple(reasons), tuple(verified_decls),
        )
    if total_taint.has_eff:
        reasons.append("wall_taint_undischarged_eff")
        return PhiVerdict(
            False, False, "Incomplete", pre_gates, slot_verdicts, total_taint,
            tuple(reasons), tuple(verified_decls),
        )
    if (
        not kernel_ok
        or not slots_ok
        or not all(pre_gates.values())
        or any(v == "Unresolved" for v in slot_verdicts.values())
        or len(reasons) > 0
    ):
        return PhiVerdict(
            False, False, "Incomplete", pre_gates, slot_verdicts, total_taint,
            tuple(reasons), tuple(verified_decls),
        )
    m4_auth = is_strict_bool(use_decl.m4_risk_authorized) and use_decl.m4_risk_authorized
    if not total_taint.pure_s1:
        reasons.append("wall_taint_non_s1")
        if not m4_auth:
            return PhiVerdict(
                False, False, "Incomplete", pre_gates, slot_verdicts, total_taint,
                tuple(reasons), tuple(verified_decls),
            )
        return PhiVerdict(
            True, True, "ValidWithAssumed", pre_gates, slot_verdicts, total_taint,
            tuple(reasons), tuple(verified_decls),
        )
    if any(v == "ExternallyAssumed" for v in slot_verdicts.values()):
        return PhiVerdict(
            True, m4_auth, "ValidWithAssumed", pre_gates, slot_verdicts, total_taint,
            tuple(reasons), tuple(verified_decls),
        )
    return PhiVerdict(
        True, True, "Valid", pre_gates, slot_verdicts, total_taint,
        tuple(reasons), tuple(verified_decls),
    )
