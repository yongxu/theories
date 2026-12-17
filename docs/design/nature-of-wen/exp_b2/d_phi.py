"""Ultra-thin additive ΔΦ layer over D-Ledger for Exp B2 (D-Phi = evaluate_d_ledger + ΔΦ).

Consumes hardened `formal/Dao/Test/PhiExport.lean` JSON directly. Pure Python stdlib ONLY.
ZERO bare `assert`, ZERO float literals, exact Fraction, ZERO `mirror/` or `wen/` imports.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any

from common import (
    BindingId, BrakeRecord, EvalRequest, ExecNorm, HandoffTable, ReceiptRecord,
    compute_type_digest, is_nonempty_str, is_strict_bool, is_strict_int,
    run_phi_export, sha256_json, strict_member,
)
from d_ledger import (
    LeanKernelTarget, LedgerTargetSpec, LedgerVerdict,
    evaluate_d_ledger, verify_lean_export_target,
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
    required_conclusion_terms: tuple[str, ...] = ()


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
        return (cls(bool(flags & 1), bool(flags & 2), bool(flags & 4), bool(flags & 8)), True)

    def join(self, other: WallTaint) -> WallTaint:
        return WallTaint(
            self.has_s2 or other.has_s2, self.has_s3 or other.has_s3,
            self.has_u or other.has_u, self.has_eff or other.has_eff,
        )


@dataclass(frozen=True)
class OpenSlot:
    slot_id: str
    role: str
    slot_ty: str
    binding_id: BindingId
    tag: str = "验"
    taint_flags: int | None = None
    eff_termination_proved: bool | None = None
    termination_anchor: DomainAnchor | None = None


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
        return sha256_json({
            "domain_id": self.domain_id, "init_pred_name": self.init_pred_name,
            "init_pred_rules": self.init_pred_rules, "domain_rules": self.domain_rules,
        })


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
    ledger_verdict: LedgerVerdict | None = None


def verify_theorem_anchor(
    anchor: DomainAnchor | None,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    formal_dir: Path | None = None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    if anchor is None:
        return (False, ["missing_domain_anchor"], None)
    if not is_nonempty_str(anchor.expected_type_digest) or len(anchor.expected_type_digest) != 64:
        return (False, [f"anchor_missing_type_digest:{anchor.decl_name}"], None)
    lt = LeanKernelTarget(
        anchor.module, anchor.decl_name, "theorem", "", anchor.expected_binder_count,
        anchor.expected_type_head, anchor.file_path, anchor.expected_type_digest,
    )
    bundle = (export_bundles.get(anchor.decl_name) or export_bundles.get(anchor.module)
              if export_bundles else None)
    ok, errs, d_obj = verify_lean_export_target(lt, bundle, formal_dir=formal_dir)
    if not ok or d_obj is None:
        return (False, [e.replace("decl_kind_mismatch", "anchor_not_theorem") for e in errs], d_obj)
    if not anchor.allow_recursive and d_obj.get("isRecursive") is not False:
        return (False, [f"anchor_recursive:{anchor.decl_name}"], d_obj)
    if not anchor.required_conclusion_terms:
        return (False, [f"anchor_missing_conclusion_terms:{anchor.decl_name}"], d_obj)
    concl = d_obj.get("conclusionPretty")
    if not isinstance(concl, str) or not concl.strip():
        return (False, [f"anchor_missing_conclusion_pretty:{anchor.decl_name}"], d_obj)
    for term in anchor.required_conclusion_terms:
        if not is_nonempty_str(term) or term not in concl:
            return (False, [f"anchor_conclusion_mismatch:{anchor.decl_name}:{term}"], d_obj)
    return (True, [], d_obj)


def check_kernel_obligs(
    spec: KernelObligsSpec,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    formal_dir: Path | None = None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    bundle = (export_bundles.get(spec.decl_name) or export_bundles.get(spec.module)
              if export_bundles else None)
    if bundle is None:
        args = ("--file", spec.file_path, "--decl", spec.decl_name) if spec.file_path else (
            "--module", spec.module, "--decl", spec.decl_name,
        )
        bundle = run_phi_export(args, formal_dir=formal_dir) if formal_dir else run_phi_export(args)
    decls = bundle.get("declarations", []) if isinstance(bundle, dict) else []
    d_obj = next(
        (d for d in decls if isinstance(d, dict) and d.get("declName") == spec.decl_name), None,
    )
    if not isinstance(bundle, dict) or bundle.get("elaborated") is not True or d_obj is None:
        return (False, [f"obligs_lean_unelaborated_or_missing:{spec.decl_name}"], None)
    if d_obj.get("elaborated") is not True or d_obj.get("inspectionErrors") != []:
        return (False, [f"obligs_decl_inspection_failed:{spec.decl_name}"], d_obj)
    out: list[str] = []
    if d_obj.get("declKind") != spec.decl_kind:
        out.append(f"obligs_decl_kind_mismatch:{spec.decl_name}")
    if d_obj.get("axioms") != []:
        out.append(f"obligs_nonzero_axioms:{spec.decl_name}")
    if spec.forbid_recursive and d_obj.get("isRecursive") is not False:
        out.append(f"obligs_forbidden_recursive:{spec.decl_name}")
    if spec.expected_type_head is not None and d_obj.get("typeHead") != spec.expected_type_head:
        out.append(f"obligs_type_head_mismatch:{spec.decl_name}")
    if not is_nonempty_str(spec.expected_type_digest):
        out.append(f"obligs_missing_type_digest:{spec.decl_name}")
    elif compute_type_digest(d_obj) != spec.expected_type_digest:
        out.append(f"obligs_type_digest_mismatch:{spec.decl_name}")
    by_idx: dict[int, dict[str, Any]] = {}
    preds, insts = set(spec.allowed_predicate_indices), set(spec.allowed_inst_indices)
    for b in d_obj.get("binders", []):
        if not isinstance(b, dict) or not is_strict_int(b.get("index")):
            out.append(f"obligs_malformed_binder:{spec.decl_name}")
            continue
        idx = b["index"]
        by_idx[idx] = b
        if spec.forbid_inst_implicit and b.get("isInstImplicit") is True and idx not in insts:
            out.append(f"obligs_forbidden_inst_implicit:{spec.decl_name}:{idx}")
        if spec.forbid_higher_order and b.get("isHigherOrderArrow") is True and idx not in preds:
            out.append(f"obligs_forbidden_higher_order:{spec.decl_name}:{idx}")
    val_used = set(d_obj.get("valueUsedFVars", []))
    concl_used = set(d_obj.get("conclusionUsedFVars", []))
    for idx in spec.required_used_indices:
        if idx not in by_idx or by_idx[idx].get("fvarId") not in val_used:
            out.append(f"obligs_binder_unused_in_value:{spec.decl_name}:{idx}")
    for idx in spec.required_conclusion_indices:
        if idx not in by_idx or by_idx[idx].get("fvarId") not in concl_used:
            out.append(f"obligs_binder_unused_in_conclusion:{spec.decl_name}:{idx}")
    if spec.required_branch_indices:
        if d_obj.get("proofBranchesResolved") is not True:
            out.append(f"obligs_proof_branches_unresolved:{spec.decl_name}")
        br_map = {
            br.get("branchIndex"): br
            for br in d_obj.get("branchUsedBinders", []) if isinstance(br, dict)
        }
        for b_idx, req_idxs in spec.required_branch_indices:
            br = br_map.get(b_idx)
            if br is None or br.get("proofBranchesResolved") is not True:
                out.append(f"obligs_missing_or_unresolved_branch:{spec.decl_name}:{b_idx}")
                continue
            p_fv, p_ix = set(br.get("proofFVarIds", [])), set(br.get("proofIndices", []))
            for r_idx in req_idxs:
                b = by_idx.get(r_idx)
                if b is None or r_idx not in p_ix or b.get("fvarId") not in p_fv:
                    out.append(f"obligs_branch_proof_missing:{spec.decl_name}:b{b_idx}:i{r_idx}")
    s_fields = set(d_obj.get("structureFields", []))
    ft_map = {
        ft.get("name"): ft.get("typePretty")
        for ft in d_obj.get("structureFieldTypes", []) if isinstance(ft, dict)
    }
    for sf in spec.required_structure_fields:
        if sf not in s_fields or not is_nonempty_str(ft_map.get(sf)):
            out.append(f"obligs_missing_structure_field:{spec.decl_name}:{sf}")
    return (len(out) == 0, out, d_obj)


def eval_domain_rules(
    state: dict[str, Any] | None, rules: dict[str, tuple[str, Any]],
) -> tuple[bool, list[str]]:
    if not isinstance(state, dict) or not state or not rules:
        return (False, ["missing_state_or_rules"])
    errs: list[str] = []
    for field, (op, target) in rules.items():
        if field not in state:
            errs.append(f"missing_domain_field:{field}")
            continue
        val = state[field]
        if op == "eq" and (type(val) is not type(target) or val != target):
            errs.append(f"domain_eq_fail:{field}")
        elif op == "in" and not strict_member(val, target):
            errs.append(f"domain_in_fail:{field}")
        elif op in ("gt", "ge", "le", "ge_field", "le_field"):
            rhs = state.get(target) if op.endswith("_field") and isinstance(target, str) else target
            bad = not is_strict_int(val) or not is_strict_int(rhs)
            if bad or (
                (op == "gt" and val <= rhs) or (op in ("ge", "ge_field") and val < rhs)
                or (op in ("le", "le_field") and val > rhs)
            ):
                errs.append(f"domain_{op}_fail:{field}")
        elif op not in ("eq", "in"):
            errs.append(f"domain_unknown_op:{op}")
    return (len(errs) == 0, errs)


def check_dag_acyclic(nodes: set[str], edges: tuple[tuple[str, str], ...]) -> list[str]:
    adj: dict[str, list[str]] = {n: [] for n in nodes}
    for src, dst in edges:
        if src == dst or src not in nodes or dst not in nodes:
            return []
        adj[src].append(dst)
    state, order = {}, []

    def dfs(u: str) -> bool:
        state[u] = 1
        for v in adj[u]:
            if state.get(v, 0) == 1 or (state.get(v, 0) == 0 and not dfs(v)):
                return False
        state[u] = 2
        order.append(u)
        return True

    for n in sorted(adj):
        if state.get(n, 0) == 0 and not dfs(n):
            return []
    return order


def evaluate_d_phi(
    ledger_spec: LedgerTargetSpec,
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
    expected_actual_state_digest: str | None = None,
) -> PhiVerdict:
    lv = evaluate_d_ledger(
        ledger_spec, receipts, req, norms, brakes, seq_now,
        export_bundles=export_bundles, handoff_table=handoff_table,
        actual_state=actual_state, eval_data_isolated=eval_data_isolated,
        formal_dir=formal_dir, expected_actual_state_digest=expected_actual_state_digest,
    )
    reasons, verified_decls = list(lv.reasons), []
    decl_objs: dict[str, tuple[str, dict[str, Any]]] = {}
    kernel_ok = bool(use_decl.obligs_specs)
    if not kernel_ok:
        reasons.append("empty_obligs_specs")
    for ob in use_decl.obligs_specs:
        k_ok, k_errs, d_obj = check_kernel_obligs(ob, export_bundles, formal_dir)
        if d_obj is not None:
            decl_objs[ob.decl_name] = (ob.source_digest, d_obj)
        kernel_ok = kernel_ok and k_ok
        reasons.extend(k_errs)
        if k_ok:
            verified_decls.append(ob.decl_name)

    slot_map, seen_bids, node_taints = {}, set(), {}
    slots_ok = bool(use_decl.open_slots)
    if not slots_ok:
        reasons.append("empty_open_slots")
    for slot in use_decl.open_slots:
        bid, sk = slot.binding_id, slot.binding_id.semantic_key
        b_errs = bid.validate()
        if b_errs or not is_nonempty_str(slot.slot_id) or slot.tag not in VALID_TAGS:
            slots_ok = False
            reasons.extend(b_errs or [f"invalid_open_slot:{slot.slot_id}"])
        if (
            sk.target_ref != use_decl.target_ref or sk.epoch != ledger_spec.expected_epoch
            or sk.role != slot.role or sk.scope != use_decl.scope
            or sk.unit != use_decl.unit or sk.source != use_decl.source
            or sk.slot_ty != slot.slot_ty
        ):
            slots_ok = False
            reasons.append(f"slot_semantic_key_mismatch:{slot.slot_id}")
        if slot.slot_id in slot_map or bid in seen_bids:
            slots_ok = False
            reasons.append(f"duplicate_slot_or_binding:{slot.slot_id}")
        d_pair = decl_objs.get(bid.decl_name)
        if d_pair is None:
            slots_ok = False
            reasons.append(f"slot_unregistered_lean_decl:{slot.slot_id}:{bid.decl_name}")
        else:
            exp_sd, d_raw = d_pair
            binders = d_raw.get("binders", [])
            if (
                bid.source_digest != exp_sd or bid.type_digest != compute_type_digest(d_raw)
                or not isinstance(binders, list) or not (0 <= bid.binder_index < len(binders))
                or binders[bid.binder_index].get("name") != bid.binder_name
            ):
                slots_ok = False
                reasons.append(f"slot_lean_binding_invalid:{slot.slot_id}")
        slot_map[slot.slot_id] = slot
        seen_bids.add(bid)
        wt, flags_ok = WallTaint.from_flags(slot.taint_flags)
        if not flags_ok:
            slots_ok = False
            reasons.append(f"invalid_taint_flags:{slot.slot_id}")
        eff_val = False if slot.eff_termination_proved is None else slot.eff_termination_proved
        if not is_strict_bool(eff_val):
            slots_ok = False
            reasons.append(f"non_strict_eff_bool:{slot.slot_id}")
            eff_val = False
        if wt.has_eff and eff_val:
            a_ok, a_errs, _ = verify_theorem_anchor(
                slot.termination_anchor, export_bundles, formal_dir,
            )
            if not a_ok:
                slots_ok = False
                reasons.extend(a_errs)
            else:
                wt = WallTaint(wt.has_s2, wt.has_s3, wt.has_u, False)
        node_taints[slot.slot_id] = wt

    act_slot = slot_map.get(use_decl.actual_in_d_slot_id)
    if act_slot is None or act_slot.role != "actual_in_d":
        slots_ok = False
        reasons.append("invalid_or_aliased_actualInD_slot")

    dom = use_decl.admitted_domain
    in_ok, in_errs = eval_domain_rules(dom.non_empty_witness, dom.init_pred_rules)
    dm_ok, dm_errs = eval_domain_rules(dom.non_empty_witness, dom.domain_rules)
    gate_a = bool(
        is_nonempty_str(dom.domain_id) and is_nonempty_str(dom.init_pred_name) and in_ok and dm_ok
    )
    if not gate_a:
        reasons.extend(in_errs + dm_errs or ["gate_domainNonEmpty_fail"])

    c_ok, c_errs, _ = verify_theorem_anchor(dom.init_cover_anchor, export_bundles, formal_dir)
    i_ok, i_errs, _ = verify_theorem_anchor(dom.invariant_w_anchor, export_bundles, formal_dir)
    gate_b = (
        is_strict_bool(dom.init_cover_ok) and dom.init_cover_ok
        and is_strict_bool(dom.invariant_w_ok) and dom.invariant_w_ok and c_ok and i_ok
    )
    if not gate_b:
        reasons.extend(c_errs + i_errs or ["gate_universalInitCover_fail"])

    topo = check_dag_acyclic(set(slot_map), use_decl.dep_edges)
    gate_c = bool(topo) and eval_data_isolated is True and not any(
        s.role == use_decl.target_claim for s in slot_map.values()
    )
    if not gate_c:
        reasons.append("gate_antiCircularity_fail")

    visible = [
        r for r in receipts
        if is_strict_int(r.seq) and r.seq <= seq_now and r.withdrawn is False
        and (r.valid_until_seq is None or seq_now <= r.valid_until_seq)
    ]
    act_dig = sha256_json(actual_state) if isinstance(actual_state, dict) and actual_state else ""
    dom_dig = dom.digest()
    slot_verdicts: dict[str, str] = {}
    refute_seqs = [r.seq for r in visible if r.polarity == "refute"]
    for sid, slot in slot_map.items():
        matches = [r for r in visible if is_nonempty_str(r.slot_ref) and r.slot_ref == sid]
        if any(r.polarity == "inconsistent" for r in matches):
            slot_verdicts[sid] = "Inconsistent"
            reasons.append(f"slot_inconsistent:{sid}")
        elif any(r.polarity == "refute" for r in matches):
            slot_verdicts[sid] = "Refuted"
            reasons.append(f"slot_refuted:{sid}")
        else:
            sups = [
                r for r in matches
                if r.binding_id == slot.binding_id and r.unit == use_decl.unit
                and r.window == use_decl.stage_epoch and r.polarity == "support"
                and r.standing == "LI" and r.verified and not r.stale and r.discharged
                and r.eval_data_isolated and r.pre_reg_epoch < r.receipt_epoch
                and r.pre_reg_seq < r.seq
                and (slot.role != "actual_in_d" or (
                    r.actual_state_digest == act_dig and r.domain_digest == dom_dig
                ))
            ]
            slot_verdicts[sid] = max(sups, key=lambda r: r.seq).strength if sups else "Unresolved"
            if not sups:
                reasons.append(f"missing_or_invalid_slot_support:{sid}")

    ai_ok, ai_errs = eval_domain_rules(actual_state, dom.init_pred_rules)
    ad_ok, ad_errs = eval_domain_rules(actual_state, dom.domain_rules)
    av = slot_verdicts.get(use_decl.actual_in_d_slot_id)
    gate_d = (
        ai_ok and ad_ok and act_slot is not None and act_slot.role == "actual_in_d"
        and av in ("FormallyProved", "CheckedOnFiniteDomain", "EmpiricallySupported")
    )
    if not gate_d:
        reasons.extend(ai_errs + ad_errs or ["gate_actualInD_fail"])

    children: dict[str, list[str]] = {}
    for parent, child in use_decl.dep_edges:
        children.setdefault(parent, []).append(child)
    for nid in topo:
        for ch in children.get(nid, []):
            node_taints[nid] = node_taints[nid].join(node_taints[ch])
            ch_v, cur_v = slot_verdicts.get(ch), slot_verdicts.get(nid)
            if ch_v in ("Inconsistent", "Refuted", "Unresolved") and cur_v != "Inconsistent":
                if ch_v != "Unresolved" or cur_v != "Refuted":
                    slot_verdicts[nid] = ch_v

    total_taint = WallTaint()
    for wt in node_taints.values():
        total_taint = total_taint.join(wt)
    gates = {
        "domainNonEmpty": gate_a, "universalInitCover": gate_b,
        "antiCircularity": gate_c, "actualInD": gate_d,
    }
    dedup = tuple(dict.fromkeys(reasons))

    def finish(ok: bool, fence: bool, st: str, extra: tuple[str, ...] = ()) -> PhiVerdict:
        return PhiVerdict(
            ok, fence, st, gates, slot_verdicts, total_taint,
            dedup + extra, tuple(verified_decls), lv,
        )

    if lv.verdict == "Inconsistent" or any(v == "Inconsistent" for v in slot_verdicts.values()):
        return finish(False, False, "Inconsistent")
    if lv.verdict == "Refuted" or any(v == "Refuted" for v in slot_verdicts.values()):
        return finish(False, False, f"Reopened(Refuted, {max(refute_seqs, default=seq_now)})")
    if (
        total_taint.has_eff or not lv.passed or not kernel_ok or not slots_ok
        or not all(gates.values()) or any(v == "Unresolved" for v in slot_verdicts.values())
        or len(dedup) > 0
    ):
        return finish(False, False, "Incomplete")
    m4_auth = is_strict_bool(use_decl.m4_risk_authorized) and use_decl.m4_risk_authorized
    if not total_taint.pure_s1:
        if not m4_auth:
            return finish(False, False, "Incomplete", ("wall_taint_non_s1",))
        return finish(True, True, "ValidWithAssumed", ("wall_taint_non_s1",))
    if any(v == "ExternallyAssumed" for v in slot_verdicts.values()):
        return finish(True, m4_auth, "ValidWithAssumed")
    return finish(True, True, "Valid")
