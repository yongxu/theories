"""Shared strict-typed infrastructure for Exp B2 (symmetric across D-Ledger and D-Phi).

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent.parent
FORMAL_DIR = REPO_ROOT / "formal"
PHI_EXPORT_REL = Path("Dao/Test/PhiExport.lean")

VALID_STANDINGS = frozenset({"LI", "FEILI", "WEI"})
VALID_POLARITIES = frozenset({"support", "refute", "inconsistent"})
VALID_BRAKE_STATUS = frozenset({"Inactive", "Active", "Released"})
VALID_STRENGTHS = frozenset({
    "FormallyProved",
    "CheckedOnFiniteDomain",
    "EmpiricallySupported",
    "ExternallyAssumed",
})
ALLOWED_DECL_KINDS = frozenset({
    "theorem", "def", "structure", "inductive", "opaque", "axiom", "ctor", "recursor", "quot",
})


def is_strict_bool(val: Any) -> bool:
    return isinstance(val, bool)


def is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and len(val.strip()) > 0


def strict_member(val: Any, allowed: Any) -> bool:
    if isinstance(allowed, (str, bytes)):
        return type(val) is type(allowed) and val in allowed
    if not isinstance(allowed, (tuple, list, set, frozenset)):
        return False
    val_is_bool = is_strict_bool(val)
    for item in allowed:
        if val_is_bool or is_strict_bool(item):
            if type(val) is type(item) and val == item:
                return True
        elif val == item:
            return True
    return False


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode(
        "utf-8"
    )


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_json(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def compute_source_digest(source_text: str) -> str:
    normalized = "\n".join(line.rstrip() for line in source_text.splitlines())
    return sha256_text(normalized)


def compute_type_digest(decl_data: dict[str, Any]) -> str:
    binders = decl_data.get("binders", [])
    norm_binders = [
        {
            "index": b.get("index"),
            "binderInfo": b.get("binderInfo"),
            "isInstImplicit": b.get("isInstImplicit"),
            "isHigherOrderArrow": b.get("isHigherOrderArrow"),
            "typePretty": b.get("typePretty"),
        }
        for b in binders
        if isinstance(b, dict)
    ]
    raw_field_types = decl_data.get("structureFieldTypes", [])
    norm_field_types = [
        {
            "name": ft.get("name"),
            "typePretty": ft.get("typePretty"),
        }
        for ft in raw_field_types
        if isinstance(ft, dict)
    ]
    payload = {
        "declName": decl_data.get("declName"),
        "declKind": decl_data.get("declKind"),
        "typeHead": decl_data.get("typeHead"),
        "conclusionPretty": decl_data.get("conclusionPretty"),
        "axioms": sorted(decl_data.get("axioms", [])),
        "structureFields": list(decl_data.get("structureFields", [])),
        "structureFieldTypes": norm_field_types,
        "binders": norm_binders,
    }
    return sha256_json(payload)


def compute_module_digest(module_name: str, decls: list[dict[str, Any]]) -> str:
    items = sorted(
        (
            str(d.get("declName", "")),
            str(d.get("declKind", "")),
            compute_type_digest(d),
        )
        for d in decls
    )
    return sha256_json({"module": module_name, "decls": items})


def compute_evidence_digest(target: str, payload: dict[str, Any]) -> str:
    return sha256_json({"target": target, "payload": payload})


@dataclass(frozen=True)
class SemanticKey:
    target_ref: str
    epoch: int
    role: str
    scope: str
    unit: str
    source: str
    slot_ty: str

    def as_tuple(self) -> tuple[str, int, str, str, str, str, str]:
        return (
            self.target_ref,
            self.epoch,
            self.role,
            self.scope,
            self.unit,
            self.source,
            self.slot_ty,
        )

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, SemanticKey):
            return NotImplemented
        if type(self.epoch) is not type(other.epoch):
            return False
        return self.as_tuple() == other.as_tuple()

    def __hash__(self) -> int:
        return hash((type(self.epoch), self.as_tuple()))

    def validate(self) -> list[str]:
        errs: list[str] = []
        if not is_nonempty_str(self.target_ref):
            errs.append("semantic_key_invalid_target_ref")
        if not is_strict_int(self.epoch) or self.epoch < 0:
            errs.append("semantic_key_invalid_epoch")
        if not is_nonempty_str(self.role):
            errs.append("semantic_key_invalid_role")
        if not is_nonempty_str(self.scope):
            errs.append("semantic_key_invalid_scope")
        if not is_nonempty_str(self.unit):
            errs.append("semantic_key_invalid_unit")
        if not is_nonempty_str(self.source):
            errs.append("semantic_key_invalid_source")
        if not is_nonempty_str(self.slot_ty):
            errs.append("semantic_key_invalid_slot_ty")
        return errs


@dataclass(frozen=True)
class BindingId:
    module: str
    decl_name: str
    decl_kind: str
    binder_index: int
    binder_name: str
    source_digest: str
    type_digest: str
    semantic_key: SemanticKey
    fvar_id: str = field(default="", compare=False)

    def as_tuple(
        self,
    ) -> tuple[
        str, str, str, int, str, str, str, tuple[str, int, str, str, str, str, str],
    ]:
        sk_tup = (
            self.semantic_key.as_tuple()
            if isinstance(self.semantic_key, SemanticKey)
            else (str(self.semantic_key), -1, "", "", "", "", "")
        )
        return (
            self.module,
            self.decl_name,
            self.decl_kind,
            self.binder_index,
            self.binder_name,
            self.source_digest,
            self.type_digest,
            sk_tup,
        )

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, BindingId):
            return NotImplemented
        if type(self.binder_index) is not type(other.binder_index):
            return False
        if (
            isinstance(self.semantic_key, SemanticKey)
            and isinstance(other.semantic_key, SemanticKey)
            and type(self.semantic_key.epoch) is not type(other.semantic_key.epoch)
        ):
            return False
        return self.as_tuple() == other.as_tuple()

    def __hash__(self) -> int:
        sk_epoch_ty = (
            type(self.semantic_key.epoch)
            if isinstance(self.semantic_key, SemanticKey)
            else type(None)
        )
        return hash((type(self.binder_index), sk_epoch_ty, self.as_tuple()))

    def validate(self) -> list[str]:
        errs: list[str] = []
        if not is_nonempty_str(self.module):
            errs.append("binding_invalid_module")
        if not is_nonempty_str(self.decl_name):
            errs.append("binding_invalid_decl_name")
        if self.decl_kind not in ALLOWED_DECL_KINDS:
            errs.append("binding_invalid_decl_kind")
        if not is_strict_int(self.binder_index) or self.binder_index < 0:
            errs.append("binding_invalid_binder_index")
        if not is_nonempty_str(self.binder_name):
            errs.append("binding_invalid_binder_name")
        if not is_nonempty_str(self.source_digest) or len(self.source_digest) != 64:
            errs.append("binding_invalid_source_digest")
        if not is_nonempty_str(self.type_digest) or len(self.type_digest) != 64:
            errs.append("binding_invalid_type_digest")
        if not isinstance(self.semantic_key, SemanticKey):
            errs.append("binding_invalid_semantic_key")
        else:
            errs.extend(self.semantic_key.validate())
        return errs


@dataclass(frozen=True)
class ReceiptRecord:
    receipt_id: str
    seq: int
    binding_id: BindingId
    target: str
    evidence_digest: str
    expected_payload: dict[str, Any]
    binder_count: int
    discharged: bool
    reason: str
    unit: str
    window: str
    polarity: str
    standing: str
    verified: bool
    stale: bool
    pre_reg_epoch: int
    receipt_epoch: int
    pre_reg_seq: int
    eval_data_isolated: bool
    strength: str
    slot_ref: str = ""
    valid_until_seq: int | None = None
    withdrawn: bool = False
    exact_ratio: tuple[int, int] | None = None
    actual_state_digest: str = ""
    domain_digest: str = ""
    handoff_evidence_digest: str = ""


@dataclass(frozen=True)
class HandoffTable:
    states: tuple[str, ...]
    post_states: tuple[str, ...]
    probe_safe: dict[str, bool]
    probe_delay: int
    probe_cost: int
    transitions: tuple[tuple[str, str, str, int, int, int], ...]
    menu: tuple[tuple[str, int, int, int], ...]
    observed_report: str | None = None


@dataclass(frozen=True)
class HandoffEvalResult:
    valid: bool
    errors: tuple[str, ...]
    common: bool
    probe_safe: bool
    stock_post_min: int
    all_branches_recoverable: bool
    empty_image: bool
    branch_selectors: dict[str, str]
    evidence_digest: str


def eval_handoff_table(tbl: HandoffTable) -> HandoffEvalResult:
    errs: list[str] = []
    if (
        not is_strict_int(tbl.probe_delay)
        or tbl.probe_delay < 0
        or not is_strict_int(tbl.probe_cost)
        or tbl.probe_cost < 0
    ):
        errs.append("handoff_negative_probe_cost_or_delay")
    for s, ps in tbl.probe_safe.items():
        if not is_strict_bool(ps):
            errs.append(f"handoff_non_bool_probe_safe:{s}")
    state_set = set(tbl.states)
    post_set = set(tbl.post_states)
    for pre, post, rep, st, dl, ag in tbl.transitions:
        if not is_nonempty_str(pre) or not is_nonempty_str(post) or not is_nonempty_str(rep):
            errs.append("handoff_empty_transition_label")
        if pre in state_set and post not in post_set:
            errs.append(f"handoff_undeclared_post_state:{post}")
        if (
            not is_strict_int(st)
            or st < 0
            or not is_strict_int(dl)
            or dl < 0
            or not is_strict_int(ag)
            or ag < 0
        ):
            errs.append(f"handoff_negative_transition_metric:{pre}:{rep}")
    for act_name, min_s, act_t, act_c in tbl.menu:
        if not is_nonempty_str(act_name):
            errs.append("handoff_empty_menu_action")
        if (
            not is_strict_int(min_s)
            or min_s < 0
            or not is_strict_int(act_t)
            or act_t < 0
            or not is_strict_int(act_c)
            or act_c < 0
        ):
            errs.append(f"handoff_negative_menu_metric:{act_name}")
    if errs:
        digest = sha256_json({"errors": errs})
        return HandoffEvalResult(False, tuple(errs), False, False, 0, False, False, {}, digest)

    common = bool(tbl.states) and all(
        any(tr[0] == s and tr[1] in post_set for tr in tbl.transitions) for s in tbl.states
    )
    safe = bool(tbl.states) and all(tbl.probe_safe.get(s, False) for s in tbl.states)
    after_map: dict[str, list[tuple[int, int, int]]] = {}
    domain_stocks: list[int] = []
    for pre, post, rep, st, dl, ag in tbl.transitions:
        if pre in state_set and post in post_set:
            after_map.setdefault(rep, []).append((st, dl, ag))
            domain_stocks.append(st)

    selectors: dict[str, str] = {}
    recoverable = common and safe and bool(after_map)
    for rep, posts in sorted(after_map.items()):
        chosen: str | None = None
        for act_name, min_s, act_t, act_c in tbl.menu:
            ok = all(
                st >= min_s
                and tbl.probe_delay + act_t <= dl
                and tbl.probe_cost + act_c <= ag
                for st, dl, ag in posts
            )
            if ok:
                chosen = act_name
                break
        if chosen is None:
            recoverable = False
        else:
            selectors[rep] = chosen

    min_stock = min(domain_stocks, default=0)
    empty_img = tbl.observed_report is not None and tbl.observed_report not in after_map
    payload = {
        "common": common,
        "probe_safe": safe,
        "stock_post_min": min_stock,
        "all_branches_recoverable": recoverable,
        "empty_image": empty_img,
        "selectors": selectors,
    }
    return HandoffEvalResult(
        True, (), common, safe, min_stock, recoverable, empty_img, selectors, sha256_json(payload),
    )


@dataclass(frozen=True)
class ExecNorm:
    norm_id: str
    authorized: tuple[str, ...]
    scope_resource: str
    scope_actions: tuple[str, ...]
    valid_until: int
    suspended_by_brake: bool


@dataclass(frozen=True)
class BrakeRecord:
    brake_id: str
    scope_resource: str
    scope_actions: tuple[str, ...]
    status: str


@dataclass(frozen=True)
class EvalRequest:
    actor: str
    resource: str
    action: str
    clock: int
    max_exec: int
    max_downstream: int
    obl_deadline: int
    stage_epoch: int
    expected_stage_epoch: int
    attempt_id: str
    idempotent_host: bool = True


def validate_receipt_strict(
    rec: ReceiptRecord,
    expected_binder_count: int | None = None,
    expected_source_digest: str | None = None,
    expected_type_digest: str | None = None,
    expected_binder_name: str | None = None,
    expected_target_ref: str | None = None,
    expected_payload: dict[str, Any] | None = None,
    expected_payload_digest: str | None = None,
    expected_evidence_digest: str | None = None,
) -> list[str]:
    errs: list[str] = []
    if not is_nonempty_str(rec.receipt_id):
        errs.append("invalid_receipt_id")
    if not is_strict_int(rec.seq) or rec.seq <= 0:
        errs.append(f"invalid_seq:{rec.receipt_id}")
    errs.extend(rec.binding_id.validate())
    if not is_nonempty_str(rec.target):
        errs.append(f"invalid_target:{rec.receipt_id}")
    if rec.target != rec.binding_id.decl_name:
        errs.append(f"target_decl_mismatch:{rec.receipt_id}")
    if not isinstance(rec.expected_payload, dict) or len(rec.expected_payload) == 0:
        errs.append(f"invalid_or_empty_expected_payload:{rec.receipt_id}")
    else:
        expected_ev = compute_evidence_digest(rec.target, rec.expected_payload)
        if rec.evidence_digest != expected_ev:
            errs.append(f"evidence_digest_spoof_or_mismatch:{rec.receipt_id}")
        if (
            is_nonempty_str(rec.handoff_evidence_digest)
            and "handoff_evidence_digest" in rec.expected_payload
            and rec.expected_payload.get("handoff_evidence_digest") != rec.handoff_evidence_digest
        ):
            errs.append(f"handoff_payload_digest_mismatch:{rec.receipt_id}")
    if expected_target_ref is not None:
        if (
            isinstance(rec.binding_id.semantic_key, SemanticKey)
            and rec.binding_id.semantic_key.target_ref != expected_target_ref
        ):
            errs.append(f"semantic_target_ref_mismatch:{rec.receipt_id}")
        if (
            isinstance(rec.expected_payload, dict)
            and "target_ref" in rec.expected_payload
            and rec.expected_payload.get("target_ref") != expected_target_ref
        ):
            errs.append(f"payload_target_ref_mismatch:{rec.receipt_id}")
    if expected_payload is not None and rec.expected_payload != expected_payload:
        errs.append(f"expected_payload_mismatch:{rec.receipt_id}")
    if expected_payload_digest is not None:
        if (
            not isinstance(rec.expected_payload, dict)
            or sha256_json(rec.expected_payload) != expected_payload_digest
        ):
            errs.append(f"expected_payload_digest_mismatch:{rec.receipt_id}")
    if expected_evidence_digest is not None and rec.evidence_digest != expected_evidence_digest:
        errs.append(f"expected_evidence_digest_mismatch:{rec.receipt_id}")
    if not is_strict_int(rec.binder_count) or rec.binder_count < 0:
        errs.append(f"invalid_binder_count:{rec.receipt_id}")
    elif expected_binder_count is not None and rec.binder_count != expected_binder_count:
        errs.append(f"binder_count_parity_mismatch:{rec.receipt_id}")
    if is_strict_int(rec.binding_id.binder_index):
        if (
            is_strict_int(rec.binder_count)
            and rec.binder_count >= 0
            and not (0 <= rec.binding_id.binder_index < rec.binder_count)
        ):
            errs.append(f"binder_index_out_of_receipt_bounds:{rec.receipt_id}")
        if (
            expected_binder_count is not None
            and is_strict_int(expected_binder_count)
            and not (0 <= rec.binding_id.binder_index < expected_binder_count)
        ):
            errs.append(f"binder_index_out_of_range:{rec.receipt_id}")
    if expected_binder_name is not None and rec.binding_id.binder_name != expected_binder_name:
        errs.append(f"binder_name_mismatch:{rec.receipt_id}")
    if expected_source_digest is not None:
        if rec.binding_id.source_digest != expected_source_digest:
            errs.append(f"stale_source_digest:{rec.receipt_id}")
    if expected_type_digest is not None:
        if rec.binding_id.type_digest != expected_type_digest:
            errs.append(f"stale_type_digest:{rec.receipt_id}")
    if not is_strict_bool(rec.discharged):
        errs.append(f"non_strict_discharged_bool:{rec.receipt_id}")
    if not is_nonempty_str(rec.reason):
        errs.append(f"invalid_reason:{rec.receipt_id}")
    if not is_nonempty_str(rec.unit):
        errs.append(f"invalid_unit:{rec.receipt_id}")
    if not is_nonempty_str(rec.window):
        errs.append(f"invalid_window:{rec.receipt_id}")
    if rec.polarity not in VALID_POLARITIES:
        errs.append(f"invalid_polarity:{rec.receipt_id}")
    if rec.standing not in VALID_STANDINGS:
        errs.append(f"invalid_standing:{rec.receipt_id}")
    for bname, bval in (
        ("verified", rec.verified),
        ("stale", rec.stale),
        ("eval_data_isolated", rec.eval_data_isolated),
        ("withdrawn", rec.withdrawn),
    ):
        if not is_strict_bool(bval):
            errs.append(f"non_strict_bool:{bname}:{rec.receipt_id}")
    if not is_strict_int(rec.pre_reg_epoch) or not is_strict_int(rec.receipt_epoch):
        errs.append(f"invalid_epoch_type:{rec.receipt_id}")
    if not is_strict_int(rec.pre_reg_seq):
        errs.append(f"invalid_prereg_seq:{rec.receipt_id}")
    if rec.valid_until_seq is not None and not is_strict_int(rec.valid_until_seq):
        errs.append(f"invalid_valid_until_seq:{rec.receipt_id}")
    if rec.strength not in VALID_STRENGTHS:
        errs.append(f"invalid_strength:{rec.receipt_id}")
    if rec.exact_ratio is not None:
        num, den = rec.exact_ratio
        if not is_strict_int(num) or not is_strict_int(den) or den <= 0:
            errs.append(f"invalid_fraction:{rec.receipt_id}")
    return errs


def check_exec_governance(
    req: EvalRequest,
    norms: tuple[ExecNorm, ...],
    brakes: tuple[BrakeRecord, ...],
) -> list[str]:
    errs: list[str] = []
    if not is_strict_bool(req.idempotent_host):
        errs.append("non_strict_idempotent_host_bool")
    if not is_nonempty_str(req.attempt_id) or not req.idempotent_host:
        errs.append("invalid_attempt_or_idempotency")
    if not is_strict_int(req.stage_epoch) or not is_strict_int(req.expected_stage_epoch):
        errs.append("invalid_stage_epoch_type")
    elif req.stage_epoch != req.expected_stage_epoch:
        errs.append("stage_epoch_mismatch")
    for name, val in (
        ("clock", req.clock),
        ("max_exec", req.max_exec),
        ("max_downstream", req.max_downstream),
        ("obl_deadline", req.obl_deadline),
    ):
        if not is_strict_int(val) or val < 0:
            errs.append(f"invalid_{name}")
    if errs:
        return errs
    for br in brakes:
        if br.status not in VALID_BRAKE_STATUS:
            errs.append(f"invalid_brake_status:{br.brake_id}")
            continue
        if (
            br.status == "Active"
            and br.scope_resource == req.resource
            and req.action in br.scope_actions
        ):
            errs.append(f"active_brake:{br.brake_id}")
    matching_norms: list[ExecNorm] = []
    for n in norms:
        if not is_strict_bool(n.suspended_by_brake):
            errs.append(f"non_strict_suspended_bool:{n.norm_id}")
            continue
        if not is_strict_int(n.valid_until):
            errs.append(f"invalid_norm_valid_until:{n.norm_id}")
            continue
        if (
            n.scope_resource == req.resource
            and req.action in n.scope_actions
            and req.actor in n.authorized
        ):
            matching_norms.append(n)
    if not matching_norms:
        errs.append("no_authorized_exec_norm")
        return errs
    active_norms = [n for n in matching_norms if not n.suspended_by_brake]
    if not active_norms:
        errs.append("exec_norm_suspended_by_brake")
        return errs
    valid_norms = [n for n in active_norms if req.clock < n.valid_until]
    if not valid_norms:
        errs.append("exec_norm_expired")
        return errs
    best_norm = max(valid_norms, key=lambda n: n.valid_until)
    limit = min(best_norm.valid_until, req.obl_deadline)
    if req.clock + req.max_exec + req.max_downstream > limit:
        errs.append("deadline_window_exceeded")
    return errs


def run_phi_export(
    args: tuple[str, ...],
    formal_dir: Path = FORMAL_DIR,
    timeout_sec: int = 120,
) -> dict[str, Any]:
    cmd = ["./lakew", "env", "lean", "--run", str(PHI_EXPORT_REL), *args]
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(formal_dir),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {
            "elaborated": False,
            "errors": [f"phi_export_exec_error:{type(exc).__name__}:{exc}"],
            "declarations": [],
            "returncode": -1,
        }
    stdout = proc.stdout.strip()
    if not stdout:
        return {
            "elaborated": False,
            "errors": [f"phi_export_empty_stdout:rc={proc.returncode}:{proc.stderr.strip()}"],
            "declarations": [],
            "returncode": proc.returncode,
        }
    try:
        parsed = json.loads(stdout)
    except json.JSONDecodeError as exc:
        return {
            "elaborated": False,
            "errors": [f"phi_export_invalid_json:{exc}:{stdout[:200]}"],
            "declarations": [],
            "returncode": proc.returncode,
        }
    if not isinstance(parsed, dict):
        return {
            "elaborated": False,
            "errors": ["phi_export_non_dict_json"],
            "declarations": [],
            "returncode": proc.returncode,
        }
    parsed.setdefault("returncode", proc.returncode)
    return parsed
