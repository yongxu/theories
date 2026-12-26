"""Pure ΔΦ_min coupling layer over hardened D-Ledger for Exp B2.

Contains ONLY: AdmittedDomain + eval_domain_rules (Gate A/B/D),
TAINT_EFF verify_theorem_anchor discharge, and dep_edges anti-circularity (Gate C).
Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals, ZERO `mirror/`/`wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any

from common import (
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffTable,
    ReceiptRecord,
    SemanticKey,
    is_nonempty_str,
    is_strict_bool,
    is_strict_int,
    sha256_json,
    strict_member,
)
from d_ledger import (
    LeanKernelTarget,
    LedgerTargetSpec,
    LedgerVerdict,
    WallTaint,
    evaluate_d_ledger,
    verify_lean_export_target,
)

ACTUAL_STRENGTHS = frozenset({"FormallyProved", "CheckedOnFiniteDomain", "EmpiricallySupported"})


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
class EffDischarge:
    role: str
    eff_termination_proved: bool = False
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
            "domain_id": self.domain_id,
            "init_pred_name": self.init_pred_name,
            "init_pred_rules": self.init_pred_rules,
            "domain_rules": self.domain_rules,
        })


@dataclass(frozen=True)
class UseDecl:
    use_id: str
    target_claim: str
    admitted_domain: AdmittedDomain
    dep_edges: tuple[tuple[str, str], ...]
    eff_discharges: tuple[EffDischarge, ...] = ()


@dataclass(frozen=True)
class PhiVerdict:
    passed: bool
    fence_allowed: bool
    use_state: str
    pre_gates: dict[str, bool]
    wall_taint: WallTaint
    reasons: tuple[str, ...]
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
        anchor.module,
        anchor.decl_name,
        "theorem",
        "",
        anchor.expected_binder_count,
        anchor.expected_type_head,
        anchor.file_path,
        anchor.expected_type_digest,
        forbid_higher_order=False,
        forbid_inst_implicit=False,
        forbid_recursive=not anchor.allow_recursive,
    )
    bundle = (
        export_bundles.get(anchor.decl_name) or export_bundles.get(anchor.module)
        if export_bundles
        else None
    )
    ok, errs, d_obj = verify_lean_export_target(lt, bundle, formal_dir=formal_dir)
    if not ok or d_obj is None:
        mapped = [
            e.replace("decl_kind_mismatch", "anchor_not_theorem")
            .replace("forbidden_recursive", "anchor_recursive")
            for e in errs
        ]
        return (False, mapped, d_obj)
    if not anchor.required_conclusion_terms:
        return (False, [f"anchor_missing_conclusion_terms:{anchor.decl_name}"], d_obj)
    concl = d_obj.get("conclusionPretty")
    if not isinstance(concl, str) or not concl.strip():
        return (False, [f"anchor_missing_conclusion_pretty:{anchor.decl_name}"], d_obj)
    for term in anchor.required_conclusion_terms:
        if not is_nonempty_str(term) or term not in concl:
            return (False, [f"anchor_conclusion_mismatch:{anchor.decl_name}:{term}"], d_obj)
    return (True, [], d_obj)


def eval_domain_rules(
    state: dict[str, Any] | None,
    rules: dict[str, tuple[str, Any]],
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
                (op == "gt" and val <= rhs)
                or (op in ("ge", "ge_field") and val < rhs)
                or (op in ("le", "le_field") and val > rhs)
            ):
                errs.append(f"domain_{op}_fail:{field}")
        elif op not in ("eq", "in"):
            errs.append(f"domain_unknown_op:{op}")
    return (len(errs) == 0, errs)


def check_dag_acyclic(nodes: set[str], edges: tuple[tuple[str, str], ...]) -> list[str]:
    if not nodes:
        return []
    adj: dict[str, list[str]] = {n: [] for n in nodes}
    for src, dst in edges:
        if src == dst or src not in nodes or dst not in nodes:
            return []
        adj[src].append(dst)
    state: dict[str, int] = {}
    order: list[str] = []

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
        ledger_spec,
        receipts,
        req,
        norms,
        brakes,
        seq_now,
        export_bundles=export_bundles,
        handoff_table=handoff_table,
        actual_state=actual_state,
        eval_data_isolated=eval_data_isolated,
        formal_dir=formal_dir,
        expected_actual_state_digest=expected_actual_state_digest,
    )
    reasons = list(lv.reasons)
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
        is_strict_bool(dom.init_cover_ok)
        and dom.init_cover_ok
        and is_strict_bool(dom.invariant_w_ok)
        and dom.invariant_w_ok
        and c_ok
        and i_ok
    )
    if not gate_b:
        reasons.extend(c_errs + i_errs or ["gate_universalInitCover_fail"])

    roles = {
        b.semantic_key.role
        for b in ledger_spec.expected_binding_ids
        if isinstance(b.semantic_key, SemanticKey)
    }
    topo = check_dag_acyclic(roles, use_decl.dep_edges)
    gate_c = (
        bool(topo)
        and eval_data_isolated is True
        and is_nonempty_str(use_decl.target_claim)
        and use_decl.target_claim not in roles
    )
    if not gate_c:
        reasons.append("gate_antiCircularity_fail")

    eff_map: dict[str, EffDischarge] = {}
    for eff in use_decl.eff_discharges:
        if not is_strict_bool(eff.eff_termination_proved):
            reasons.append(f"non_strict_eff_bool:{eff.role}")
        if eff.role in eff_map:
            reasons.append(f"duplicate_eff_discharge:{eff.role}")
        eff_map[eff.role] = eff

    total_taint = WallTaint()
    for role_name, flags in ledger_spec.binding_taints:
        wt, _ = WallTaint.from_flags(flags)
        if wt.has_eff:
            eff = eff_map.get(role_name)
            if eff is None or eff.eff_termination_proved is not True:
                reasons.append(f"eff_termination_unproved:{role_name}")
            else:
                a_ok, a_errs, _ = verify_theorem_anchor(
                    eff.termination_anchor, export_bundles, formal_dir,
                )
                if a_ok:
                    wt = WallTaint(wt.has_s2, wt.has_s3, wt.has_u, False)
                else:
                    reasons.extend(a_errs)
        total_taint = total_taint.join(wt)

    visible = [
        r for r in receipts
        if is_strict_int(r.seq)
        and r.seq <= seq_now
        and r.withdrawn is False
        and (r.valid_until_seq is None or seq_now <= r.valid_until_seq)
    ]
    act_dig = sha256_json(actual_state) if isinstance(actual_state, dict) and actual_state else ""
    dom_dig = dom.digest()
    act_bids = [
        b for b in ledger_spec.expected_binding_ids
        if isinstance(b.semantic_key, SemanticKey) and b.semantic_key.role == "actual_in_d"
    ]
    act_receipt_ok = False
    if len(act_bids) == 1 and act_dig:
        act_bid = act_bids[0]
        act_receipt_ok = any(
            r.binding_id == act_bid
            and r.polarity == ledger_spec.expected_polarity
            and r.standing == "LI"
            and r.verified is True
            and r.stale is False
            and r.discharged is True
            and r.eval_data_isolated is True
            and r.actual_state_digest == act_dig
            and r.domain_digest == dom_dig
            and r.strength in ACTUAL_STRENGTHS
            for r in visible
        )
    ai_ok, ai_errs = eval_domain_rules(actual_state, dom.init_pred_rules)
    ad_ok, ad_errs = eval_domain_rules(actual_state, dom.domain_rules)
    gate_d = (
        ledger_spec.requires_actual_state is True
        and len(act_bids) == 1
        and act_receipt_ok
        and ai_ok
        and ad_ok
    )
    if not gate_d:
        reasons.extend(ai_errs + ad_errs or ["gate_actualInD_fail"])

    gates = {
        "domainNonEmpty": gate_a,
        "universalInitCover": gate_b,
        "antiCircularity": gate_c,
        "actualInD": gate_d,
    }
    dedup = tuple(dict.fromkeys(reasons))
    refute_seqs = [r.seq for r in visible if r.polarity == "refute"]

    def finish(ok: bool, fence: bool, st: str, extra: tuple[str, ...] = ()) -> PhiVerdict:
        return PhiVerdict(ok, fence, st, gates, total_taint, dedup + extra, lv)

    if lv.verdict == "Inconsistent":
        return finish(False, False, "Inconsistent")
    if lv.verdict == "Refuted":
        return finish(False, False, f"Reopened(Refuted, {max(refute_seqs, default=seq_now)})")
    if total_taint.has_eff or not lv.passed or not all(gates.values()) or len(dedup) > 0:
        return finish(False, False, "Incomplete")
    m4_auth = is_strict_bool(ledger_spec.m4_risk_authorized) and ledger_spec.m4_risk_authorized
    if not total_taint.pure_s1:
        return finish(True, m4_auth, "ValidWithAssumed", ("wall_taint_non_s1",))
    expected_bids = set(ledger_spec.expected_binding_ids)
    has_assumed = any(
        r.binding_id in expected_bids and r.strength == "ExternallyAssumed"
        for r in visible
    )
    if has_assumed:
        return finish(True, m4_auth, "ValidWithAssumed")
    return finish(True, True, "Valid")
