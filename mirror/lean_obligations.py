"""Scheme B+ Operational Spine: PhiExport Auto-Manifest + D-Ledger+ + SovereignGovernance.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals, exact `Fraction`
arithmetic, max line length <= 100 chars.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
from typing import Any

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL, _short_phrase

REPO_ROOT = Path(__file__).resolve().parent.parent
FORMAL_DIR = REPO_ROOT / "formal"
PHI_EXPORT_REL = Path("Dao/Test/PhiExport.lean")
MANIFEST_SCHEMA_VERSION = "scheme-b-plus/v1"

TAINT_S2, TAINT_S3, TAINT_U, TAINT_EFF = 1, 2, 4, 8
KNOWN_TAINT_MASK = TAINT_S2 | TAINT_S3 | TAINT_U | TAINT_EFF

VALID_STANDINGS = frozenset({"LI", "FEILI", "WEI"})
VALID_POLARITIES = frozenset({"support", "refute", "inconsistent"})
VALID_STRENGTHS = frozenset({
    "FormallyProved",
    "CheckedOnFiniteDomain",
    "EmpiricallySupported",
    "ExternallyAssumed",
})
ALLOWED_DECL_KINDS = frozenset({
    "theorem", "def", "structure", "inductive", "opaque", "axiom", "ctor", "recursor", "quot",
})
VALID_AVAILABILITY_KINDS = frozenset({
    "free", "lockedBy", "probeLocked", "uncertain", "consumedBy",
})
VALID_ATTEMPT_STAGES = frozenset({"locallyQueued", "dispatchedToHost", "indeterminate"})
VALID_BRAKE_KINDS = frozenset({"inactive", "active", "released"})


# ---------------------------------------------------------------------------
# Strict Scalar & Canonical Digest Primitives
# ---------------------------------------------------------------------------


def is_strict_bool(val: Any) -> bool:
    """Return True iff `val` is strictly a `bool` (rejects `int` 0/1 and strings)."""
    return isinstance(val, bool)


def is_strict_int(val: Any) -> bool:
    """Return True iff `val` is strictly an `int` (rejects `bool` True/False)."""
    return isinstance(val, int) and not isinstance(val, bool)


def is_nonempty_str(val: Any) -> bool:
    """Return True iff `val` is a non-whitespace string."""
    return isinstance(val, str) and len(val.strip()) > 0


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize `obj` deterministically to compact UTF-8 JSON bytes."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode(
        "utf-8"
    )


def sha256_text(text: str) -> str:
    """Return lowercase SHA-256 hex digest of UTF-8 text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    """Return lowercase SHA-256 hex digest of file bytes."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_json(obj: Any) -> str:
    """Return lowercase SHA-256 hex digest of canonical JSON representation."""
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def compute_source_digest(source_text: str) -> str:
    """Normalize trailing line whitespace and return SHA-256 digest."""
    normalized = "\n".join(line.rstrip() for line in source_text.splitlines())
    return sha256_text(normalized)


def compute_type_digest(decl_data: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest of a PhiExport declaration's signature."""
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
    field_types = (
        [
            {"name": ft.get("name"), "typePretty": ft.get("typePretty")}
            if isinstance(ft, dict)
            else ft
            for ft in raw_field_types
        ]
        if isinstance(raw_field_types, list)
        else []
    )
    concl_pretty = decl_data.get("conclusionPretty", "")
    payload = {
        "declName": decl_data.get("declName"),
        "declKind": decl_data.get("declKind"),
        "typeHead": decl_data.get("typeHead"),
        "conclusionPretty": "" if concl_pretty is None else concl_pretty,
        "axioms": sorted(decl_data.get("axioms", [])),
        "structureFields": list(decl_data.get("structureFields", [])),
        "structureFieldTypes": field_types,
        "binders": norm_binders,
    }
    return sha256_json(payload)


def compute_evidence_digest(target: str, payload: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest binding a receipt target to its payload."""
    return sha256_json({"target": target, "payload": payload})


# ---------------------------------------------------------------------------
# Component 1: Zero-Manual-Spec Auto-Manifest (PhiExport.lean Consumer)
# ---------------------------------------------------------------------------


def run_phi_export(
    args: tuple[str, ...],
    formal_dir: Path = FORMAL_DIR,
    timeout_sec: int = 120,
) -> dict[str, Any]:
    """Invoke `formal/Dao/Test/PhiExport.lean` via `./lakew` and parse JSON fail-closed."""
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


@dataclass(frozen=True)
class BinderObligation:
    """Kernel-derived obligation metadata for a single Lean telescope binder."""

    index: int
    fvar_id: str
    name: str
    binder_info: str
    is_inst_implicit: bool
    is_higher_order_arrow: bool
    type_pretty: str
    used_in_value: bool
    used_in_conclusion: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "index": self.index,
            "fvarId": self.fvar_id,
            "name": self.name,
            "binderInfo": self.binder_info,
            "isInstImplicit": self.is_inst_implicit,
            "isHigherOrderArrow": self.is_higher_order_arrow,
            "typePretty": self.type_pretty,
            "usedInValue": self.used_in_value,
            "usedInConclusion": self.used_in_conclusion,
        }


@dataclass(frozen=True)
class BranchObligation:
    """Kernel-derived binder dependency list for one `And` conjunct branch."""

    branch_index: int
    type_head: str
    fvar_ids: tuple[str, ...]
    names: tuple[str, ...]
    indices: tuple[int, ...]
    proof_branches_resolved: bool = True
    proof_fvar_ids: tuple[str, ...] = ()
    proof_names: tuple[str, ...] = ()
    proof_indices: tuple[int, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "branchIndex": self.branch_index,
            "typeHead": self.type_head,
            "proofBranchesResolved": self.proof_branches_resolved,
            "fvarIds": list(self.fvar_ids),
            "names": list(self.names),
            "indices": list(self.indices),
            "proofFVarIds": list(self.proof_fvar_ids),
            "proofNames": list(self.proof_names),
            "proofIndices": list(self.proof_indices),
        }


@dataclass(frozen=True)
class AutoDeclObligation:
    """Zero-manual-spec obligation record derived purely from PhiExport kernel JSON."""

    decl_name: str
    decl_kind: str
    elaborated: bool
    axioms: tuple[str, ...]
    type_head: str
    is_recursive: bool
    binders: tuple[BinderObligation, ...]
    unused_explicit_binders: tuple[int, ...]
    higher_order_binders: tuple[int, ...]
    inst_implicit_binders: tuple[int, ...]
    branch_obligations: tuple[BranchObligation, ...]
    structure_fields: tuple[str, ...]
    type_digest: str
    inspection_errors: tuple[str, ...] = ()
    proof_branches_resolved: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "declName": self.decl_name,
            "declKind": self.decl_kind,
            "elaborated": self.elaborated,
            "inspectionErrors": list(self.inspection_errors),
            "axioms": list(self.axioms),
            "typeHead": self.type_head,
            "isRecursive": self.is_recursive,
            "binders": [b.to_dict() for b in self.binders],
            "unusedExplicitBinders": list(self.unused_explicit_binders),
            "higherOrderBinders": list(self.higher_order_binders),
            "instImplicitBinders": list(self.inst_implicit_binders),
            "proofBranchesResolved": self.proof_branches_resolved,
            "branchObligations": [br.to_dict() for br in self.branch_obligations],
            "structureFields": list(self.structure_fields),
            "typeDigest": self.type_digest,
        }


def derive_decl_obligation(decl_data: dict[str, Any]) -> AutoDeclObligation:
    """Automatically derive kernel obligations from a `PhiExport.lean` declaration dict."""
    if not isinstance(decl_data, dict):
        raise ValueError("decl_data must be a dict")
    decl_name = str(decl_data.get("declName", ""))
    decl_kind = str(decl_data.get("declKind", ""))
    elaborated = decl_data.get("elaborated") is True
    if "inspectionErrors" in decl_data:
        raw_insp = decl_data.get("inspectionErrors")
        if isinstance(raw_insp, list):
            inspection_errors = tuple(str(e) for e in raw_insp)
        else:
            inspection_errors = ("<invalid_inspection_errors>",)
    else:
        inspection_errors = ()
    raw_axioms = decl_data.get("axioms", [])
    axioms = tuple(str(a) for a in raw_axioms) if isinstance(raw_axioms, list) else ("<invalid>",)
    type_head = str(decl_data.get("typeHead", ""))
    is_recursive = decl_data.get("isRecursive") is True
    val_used = set(decl_data.get("valueUsedFVars", []))
    concl_used = set(decl_data.get("conclusionUsedFVars", []))

    binders: list[BinderObligation] = []
    unused_explicit: list[int] = []
    higher_order: list[int] = []
    inst_implicit: list[int] = []
    for raw_b in decl_data.get("binders", []):
        if not isinstance(raw_b, dict) or not is_strict_int(raw_b.get("index")):
            continue
        idx = int(raw_b["index"])
        fid = str(raw_b.get("fvarId", ""))
        b_info = str(raw_b.get("binderInfo", ""))
        is_inst = raw_b.get("isInstImplicit") is True
        is_ho = raw_b.get("isHigherOrderArrow") is True
        u_val = fid in val_used
        u_concl = fid in concl_used
        binders.append(
            BinderObligation(
                index=idx,
                fvar_id=fid,
                name=str(raw_b.get("name", "")),
                binder_info=b_info,
                is_inst_implicit=is_inst,
                is_higher_order_arrow=is_ho,
                type_pretty=str(raw_b.get("typePretty", "")),
                used_in_value=u_val,
                used_in_conclusion=u_concl,
            )
        )
        if b_info == "explicit" and not u_val and not u_concl:
            unused_explicit.append(idx)
        if is_ho:
            higher_order.append(idx)
        if is_inst:
            inst_implicit.append(idx)

    branches: list[BranchObligation] = []
    for raw_br in decl_data.get("branchUsedBinders", []):
        if not isinstance(raw_br, dict) or not is_strict_int(raw_br.get("branchIndex")):
            continue
        br_resolved = (
            raw_br.get("proofBranchesResolved") is True
            if "proofBranchesResolved" in raw_br
            else True
        )
        branches.append(
            BranchObligation(
                branch_index=int(raw_br["branchIndex"]),
                type_head=str(raw_br.get("typeHead", "")),
                fvar_ids=tuple(str(x) for x in raw_br.get("fvarIds", [])),
                names=tuple(str(x) for x in raw_br.get("names", [])),
                indices=tuple(int(x) for x in raw_br.get("indices", []) if is_strict_int(x)),
                proof_branches_resolved=br_resolved,
                proof_fvar_ids=tuple(str(x) for x in raw_br.get("proofFVarIds", [])),
                proof_names=tuple(str(x) for x in raw_br.get("proofNames", [])),
                proof_indices=tuple(
                    int(x) for x in raw_br.get("proofIndices", []) if is_strict_int(x)
                ),
            )
        )

    if "proofBranchesResolved" in decl_data:
        proof_branches_resolved = decl_data.get("proofBranchesResolved") is True
    else:
        proof_branches_resolved = bool(branches) and all(
            br.proof_branches_resolved for br in branches
        )

    s_fields = tuple(str(x) for x in decl_data.get("structureFields", []))
    return AutoDeclObligation(
        decl_name=decl_name,
        decl_kind=decl_kind,
        elaborated=elaborated,
        axioms=axioms,
        type_head=type_head,
        is_recursive=is_recursive,
        binders=tuple(binders),
        unused_explicit_binders=tuple(unused_explicit),
        higher_order_binders=tuple(higher_order),
        inst_implicit_binders=tuple(inst_implicit),
        branch_obligations=tuple(branches),
        structure_fields=s_fields,
        type_digest=compute_type_digest(decl_data),
        inspection_errors=inspection_errors,
        proof_branches_resolved=proof_branches_resolved,
    )


def _decl_obligation_from_dict(data: dict[str, Any]) -> AutoDeclObligation:
    binders = tuple(
        BinderObligation(
            index=int(b["index"]),
            fvar_id=str(b["fvarId"]),
            name=str(b["name"]),
            binder_info=str(b["binderInfo"]),
            is_inst_implicit=bool(b["isInstImplicit"]),
            is_higher_order_arrow=bool(b["isHigherOrderArrow"]),
            type_pretty=str(b["typePretty"]),
            used_in_value=bool(b["usedInValue"]),
            used_in_conclusion=bool(b["usedInConclusion"]),
        )
        for b in data["binders"]
    )
    branches = tuple(
        BranchObligation(
            branch_index=int(br["branchIndex"]),
            type_head=str(br["typeHead"]),
            fvar_ids=tuple(str(x) for x in br["fvarIds"]),
            names=tuple(str(x) for x in br["names"]),
            indices=tuple(int(x) for x in br["indices"]),
            proof_branches_resolved=bool(br.get("proofBranchesResolved", True)),
            proof_fvar_ids=tuple(str(x) for x in br.get("proofFVarIds", [])),
            proof_names=tuple(str(x) for x in br.get("proofNames", [])),
            proof_indices=tuple(int(x) for x in br.get("proofIndices", [])),
        )
        for br in data["branchObligations"]
    )
    return AutoDeclObligation(
        decl_name=str(data["declName"]),
        decl_kind=str(data["declKind"]),
        elaborated=bool(data["elaborated"]),
        axioms=tuple(str(a) for a in data["axioms"]),
        type_head=str(data["typeHead"]),
        is_recursive=bool(data["isRecursive"]),
        binders=binders,
        unused_explicit_binders=tuple(int(i) for i in data["unusedExplicitBinders"]),
        higher_order_binders=tuple(int(i) for i in data["higherOrderBinders"]),
        inst_implicit_binders=tuple(int(i) for i in data["instImplicitBinders"]),
        branch_obligations=branches,
        structure_fields=tuple(str(f) for f in data["structureFields"]),
        type_digest=str(data["typeDigest"]),
        inspection_errors=tuple(str(e) for e in data.get("inspectionErrors", [])),
        proof_branches_resolved=bool(data.get("proofBranchesResolved", False)),
    )


@dataclass(frozen=True)
class AutoObligationManifest:
    """SHA-256-sealed auto-generated obligation manifest for a Lean module or file."""

    schema_version: str
    source: str
    target: str
    module: str
    source_digest: str
    declarations: dict[str, AutoDeclObligation]
    manifest_sha256: str

    def _body_dict(self) -> dict[str, Any]:
        return {
            "schemaVersion": self.schema_version,
            "source": self.source,
            "target": self.target,
            "module": self.module,
            "sourceDigest": self.source_digest,
            "declarations": {
                k: self.declarations[k].to_dict() for k in sorted(self.declarations)
            },
        }

    def verify_integrity(self) -> bool:
        """Return True iff `manifest_sha256` matches the canonical body SHA-256."""
        return (
            self.schema_version == MANIFEST_SCHEMA_VERSION
            and is_nonempty_str(self.manifest_sha256)
            and sha256_json(self._body_dict()) == self.manifest_sha256
        )

    def to_dict(self) -> dict[str, Any]:
        out = self._body_dict()
        out["manifestSha256"] = self.manifest_sha256
        return out

    def to_json(self, indent: int | None = 2) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, indent=indent, ensure_ascii=True)

    def save(self, path: Path) -> None:
        path.write_text(self.to_json() + "\n", encoding="utf-8")

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> AutoObligationManifest:
        if not isinstance(data, dict):
            raise ValueError("manifest_not_dict")
        if data.get("schemaVersion") != MANIFEST_SCHEMA_VERSION:
            raise ValueError(f"unsupported_manifest_schema:{data.get('schemaVersion')}")
        raw_decls = data.get("declarations")
        if not isinstance(raw_decls, dict):
            raise ValueError("manifest_missing_declarations")
        decls = {k: _decl_obligation_from_dict(v) for k, v in raw_decls.items()}
        manifest = cls(
            schema_version=str(data["schemaVersion"]),
            source=str(data.get("source", "")),
            target=str(data.get("target", "")),
            module=str(data.get("module", "")),
            source_digest=str(data.get("sourceDigest", "")),
            declarations=decls,
            manifest_sha256=str(data.get("manifestSha256", "")),
        )
        if not manifest.verify_integrity():
            raise ValueError("manifest_sha256_mismatch")
        return manifest

    @classmethod
    def load(cls, path: Path) -> AutoObligationManifest:
        return cls.from_dict(json.loads(path.read_text(encoding="utf-8")))


def build_auto_manifest(
    export_bundle: dict[str, Any],
    source_digest: str = "",
) -> AutoObligationManifest:
    """Build a SHA-256-sealed `AutoObligationManifest` from `PhiExport.lean` JSON."""
    if not isinstance(export_bundle, dict) or export_bundle.get("elaborated") is not True:
        errs = export_bundle.get("errors", []) if isinstance(export_bundle, dict) else []
        raise ValueError(f"phi_export_not_elaborated:{errs}")
    decls_list = export_bundle.get("declarations", [])
    if not isinstance(decls_list, list):
        raise ValueError("phi_export_invalid_declarations")
    decls: dict[str, AutoDeclObligation] = {}
    for item in decls_list:
        ob = derive_decl_obligation(item)
        decls[ob.decl_name] = ob
    prelim = AutoObligationManifest(
        schema_version=MANIFEST_SCHEMA_VERSION,
        source=str(export_bundle.get("source", "module")),
        target=str(export_bundle.get("target", "")),
        module=str(export_bundle.get("module", "")),
        source_digest=source_digest,
        declarations=decls,
        manifest_sha256="",
    )
    return replace(prelim, manifest_sha256=sha256_json(prelim._body_dict()))


def derive_manifest_from_lean(
    *,
    module: str | None = None,
    file_path: Path | str | None = None,
    decl_name: str | None = None,
    formal_dir: Path = FORMAL_DIR,
    timeout_sec: int = 120,
) -> AutoObligationManifest:
    """Invoke `PhiExport.lean` directly on a module or file and return a sealed manifest."""
    args: list[str] = []
    source_digest = ""
    if file_path is not None:
        fp = Path(file_path)
        args.extend(["--file", str(fp)])
        if fp.is_file():
            source_digest = compute_source_digest(fp.read_text(encoding="utf-8"))
    elif module is not None:
        args.extend(["--module", module])
    else:
        raise ValueError("specify module or file_path")
    if decl_name is not None:
        args.extend(["--decl", decl_name])
    bundle = run_phi_export(tuple(args), formal_dir=formal_dir, timeout_sec=timeout_sec)
    return build_auto_manifest(bundle, source_digest=source_digest)


@dataclass(frozen=True)
class AutoPolicy:
    """General theorem-agnostic kernel obligation policy (zero per-theorem rules)."""

    allowed_decl_kinds: frozenset[str] = frozenset({"theorem", "structure", "def", "inductive"})
    require_zero_axioms: bool = True
    forbid_unused_explicit_binders: bool = True
    forbid_higher_order: bool = True
    forbid_inst_implicit: bool = True
    forbid_recursive: bool = True
    allowed_higher_order_indices: tuple[int, ...] = ()
    allowed_inst_implicit_indices: tuple[int, ...] = ()
    strict_type_digest: bool = False


def verify_auto_obligation(
    ob: AutoDeclObligation,
    policy: AutoPolicy = AutoPolicy(),
    expected_manifest: AutoObligationManifest | None = None,
) -> tuple[bool, list[str]]:
    """Verify an `AutoDeclObligation` against general policy and optional reference manifest."""
    errs: list[str] = []
    if not ob.elaborated:
        errs.append(f"decl_not_elaborated:{ob.decl_name}")
    if ob.inspection_errors:
        errs.append(f"inspection_errors:{ob.decl_name}:{list(ob.inspection_errors)}")
    if ob.decl_kind not in policy.allowed_decl_kinds:
        errs.append(f"disallowed_decl_kind:{ob.decl_name}:{ob.decl_kind}")
    if policy.require_zero_axioms and len(ob.axioms) != 0:
        errs.append(f"nonzero_axioms:{ob.decl_name}:{list(ob.axioms)}")
    if policy.forbid_recursive and ob.is_recursive:
        errs.append(f"forbidden_recursive:{ob.decl_name}")
    if (
        policy.forbid_unused_explicit_binders
        and ob.decl_kind == "theorem"
        and ob.unused_explicit_binders
    ):
        errs.append(
            f"unused_explicit_binders:{ob.decl_name}:{list(ob.unused_explicit_binders)}"
        )
    allowed_ho = set(policy.allowed_higher_order_indices)
    bad_ho = [i for i in ob.higher_order_binders if i not in allowed_ho]
    if policy.forbid_higher_order and bad_ho:
        errs.append(f"forbidden_higher_order:{ob.decl_name}:{bad_ho}")
    allowed_inst = set(policy.allowed_inst_implicit_indices)
    bad_inst = [i for i in ob.inst_implicit_binders if i not in allowed_inst]
    if policy.forbid_inst_implicit and bad_inst:
        errs.append(f"forbidden_inst_implicit:{ob.decl_name}:{bad_inst}")
    if ob.branch_obligations:
        if not ob.proof_branches_resolved:
            errs.append(f"proof_branches_unresolved:{ob.decl_name}")
        for br in ob.branch_obligations:
            if not br.proof_branches_resolved:
                errs.append(f"branch_proof_unresolved:{ob.decl_name}:b{br.branch_index}")

    if expected_manifest is not None:
        if not expected_manifest.verify_integrity():
            errs.append(f"manifest_integrity_failed:{ob.decl_name}")
        elif ob.decl_name not in expected_manifest.declarations:
            errs.append(f"manifest_missing_decl:{ob.decl_name}")
        else:
            ref = expected_manifest.declarations[ob.decl_name]
            if ob.decl_kind != ref.decl_kind:
                errs.append(f"manifest_decl_kind_mismatch:{ob.decl_name}")
            if ob.type_head != ref.type_head:
                errs.append(f"manifest_type_head_mismatch:{ob.decl_name}")
            if len(ob.binders) != len(ref.binders):
                errs.append(f"manifest_binder_count_mismatch:{ob.decl_name}")
            s_fields = set(ob.structure_fields)
            missing_sf = [sf for sf in ref.structure_fields if sf not in s_fields]
            if missing_sf:
                errs.append(f"missing_structure_fields:{ob.decl_name}:{missing_sf}")
            by_br = {br.branch_index: br for br in ob.branch_obligations}
            for ref_br in ref.branch_obligations:
                got_br = by_br.get(ref_br.branch_index)
                if got_br is None:
                    errs.append(f"missing_branch:{ob.decl_name}:{ref_br.branch_index}")
                    continue
                missing_idx = [i for i in ref_br.indices if i not in set(got_br.indices)]
                if missing_idx:
                    errs.append(
                        f"branch_missing_binder:{ob.decl_name}:b{ref_br.branch_index}:{missing_idx}"
                    )
                missing_proof_idx = [
                    i for i in ref_br.proof_indices if i not in set(got_br.proof_indices)
                ]
                if missing_proof_idx:
                    errs.append(
                        f"branch_missing_proof_binder:{ob.decl_name}:b{ref_br.branch_index}:"
                        f"{missing_proof_idx}"
                    )
            if policy.strict_type_digest and ob.type_digest != ref.type_digest:
                errs.append(f"manifest_type_digest_mismatch:{ob.decl_name}")

    return (len(errs) == 0, errs)


# ---------------------------------------------------------------------------
# Component 2: 6 General Runtime Invariants (D-Ledger+)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BindingId:
    """7-tuple cryptographic identity binding a receipt to a Lean kernel binder."""

    module: str
    decl_name: str
    decl_kind: str
    binder_index: int
    fvar_id: str
    source_digest: str
    type_digest: str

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
        if not is_nonempty_str(self.fvar_id):
            errs.append("binding_invalid_fvar_id")
        if not is_nonempty_str(self.source_digest) or len(self.source_digest) != 64:
            errs.append("binding_invalid_source_digest")
        if not is_nonempty_str(self.type_digest) or len(self.type_digest) != 64:
            errs.append("binding_invalid_type_digest")
        return errs


@dataclass(frozen=True)
class TerminationAnchor:
    """Reference to a Lean theorem proving termination for `TAINT_EFF` discharge."""

    module: str
    decl_name: str
    expected_type_head: str | None = None
    expected_binder_count: int | None = None
    expected_type_digest: str | None = None
    file_path: str | None = None
    allow_recursive: bool = False
    required_conclusion_terms: tuple[str, ...] = ()


def verify_theorem_anchor(
    anchor: TerminationAnchor | None,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    formal_dir: Path | None = None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    """Verify that `anchor` resolves to a genuine `#[]`-axiom Lean theorem."""
    if anchor is None:
        return (False, ["missing_termination_anchor"], None)
    bundle = export_bundles.get(anchor.decl_name) if export_bundles else None
    if bundle is None and export_bundles and anchor.module in export_bundles:
        bundle = export_bundles[anchor.module]
    if bundle is None:
        args = (
            ("--file", anchor.file_path, "--decl", anchor.decl_name)
            if anchor.file_path is not None
            else ("--module", anchor.module, "--decl", anchor.decl_name)
        )
        bundle = (
            run_phi_export(args, formal_dir=formal_dir)
            if formal_dir is not None
            else run_phi_export(args)
        )
    if not isinstance(bundle, dict) or bundle.get("elaborated") is not True:
        return (False, [f"anchor_not_elaborated:{anchor.decl_name}"], None)
    decls = bundle.get("declarations", [])
    match = next(
        (d for d in decls if isinstance(d, dict) and d.get("declName") == anchor.decl_name),
        None,
    )
    if match is None:
        return (False, [f"anchor_missing_decl:{anchor.decl_name}"], None)
    if match.get("elaborated") is not True:
        return (False, [f"anchor_decl_not_elaborated:{anchor.decl_name}"], match)
    if "inspectionErrors" in match:
        insp_errs = match.get("inspectionErrors")
        if not isinstance(insp_errs, list) or len(insp_errs) > 0:
            return (False, [f"anchor_inspection_errors:{anchor.decl_name}:{insp_errs}"], match)
    if match.get("declKind") != "theorem":
        return (False, [f"anchor_not_theorem:{anchor.decl_name}:{match.get('declKind')}"], match)
    axioms = match.get("axioms")
    if not isinstance(axioms, list) or len(axioms) != 0:
        return (False, [f"anchor_nonzero_axioms:{anchor.decl_name}:{axioms}"], match)
    if not anchor.allow_recursive and match.get("isRecursive") is not False:
        return (False, [f"anchor_recursive:{anchor.decl_name}"], match)
    if anchor.expected_type_head is not None and match.get("typeHead") != anchor.expected_type_head:
        return (False, [f"anchor_type_head_mismatch:{anchor.decl_name}"], match)
    binders = match.get("binders", [])
    if anchor.expected_binder_count is not None and (
        not isinstance(binders, list) or len(binders) != anchor.expected_binder_count
    ):
        return (False, [f"anchor_binder_count_mismatch:{anchor.decl_name}"], match)
    if anchor.expected_type_digest is not None:
        if compute_type_digest(match) != anchor.expected_type_digest:
            return (False, [f"anchor_type_digest_mismatch:{anchor.decl_name}"], match)
    if anchor.required_conclusion_terms:
        concl = match.get("conclusionPretty")
        if not is_nonempty_str(concl):
            return (False, [f"anchor_missing_conclusion_pretty:{anchor.decl_name}"], match)
        for term in anchor.required_conclusion_terms:
            if not is_nonempty_str(term) or term not in concl:
                return (
                    False,
                    [f"anchor_conclusion_mismatch:{anchor.decl_name}:{term}"],
                    match,
                )
    return (True, [], match)


@dataclass(frozen=True)
class WallTaint:
    """Bitmask-backed epistemic/effect taint lattice with anchored `discharge_eff`."""

    has_s2: bool = False
    has_s3: bool = False
    has_u: bool = False
    has_eff: bool = False

    @property
    def pure_s1(self) -> bool:
        return not (self.has_s2 or self.has_s3 or self.has_u or self.has_eff)

    def label(self) -> str:
        if self.pure_s1:
            return "S1_PURE"
        parts = [
            tag
            for tag, on in (
                ("S2", self.has_s2),
                ("S3", self.has_s3),
                ("U", self.has_u),
                ("EFF", self.has_eff),
            )
            if on
        ]
        return "+".join(parts)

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
        """Clear `has_eff` ONLY when both `proved` (strict bool) and `anchor_ok` hold."""
        if is_strict_bool(proved) and proved and is_strict_bool(anchor_ok) and anchor_ok:
            return WallTaint(self.has_s2, self.has_s3, self.has_u, False)
        return self


@dataclass(frozen=True)
class TaintClaim:
    """Runtime taint declaration attached to a verified artifact or step."""

    taint_flags: int | None = None
    eff_termination_proved: bool | None = None
    termination_anchor: TerminationAnchor | None = None


@dataclass(frozen=True)
class DomainSpec:
    """General `D` domain specification for `actual_state in D` binding."""

    domain_id: str
    init_pred_name: str
    init_pred_rules: dict[str, tuple[str, Any]]
    domain_rules: dict[str, tuple[str, Any]]
    non_empty_witness: dict[str, Any] | None = None

    def digest(self) -> str:
        return sha256_json(
            {
                "domain_id": self.domain_id,
                "init_pred_name": self.init_pred_name,
                "init_pred_rules": self.init_pred_rules,
                "domain_rules": self.domain_rules,
            }
        )


def eval_domain_rules(
    state: dict[str, Any] | None,
    rules: dict[str, tuple[str, Any]],
) -> tuple[bool, list[str]]:
    """Evaluate strict-typed `state` membership against `rules` (rejects `1 == True`)."""
    if not isinstance(state, dict):
        return (False, ["missing_or_invalid_state"])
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
        elif op in ("gt", "ge", "lt", "le", "gt_field", "ge_field", "lt_field", "le_field"):
            if op.endswith("_field"):
                if not is_nonempty_str(target) or target not in state:
                    errs.append(f"domain_{op}_missing_target:{field}")
                    continue
                rhs = state[target]
                base_op = op[:2]
            else:
                rhs = target
                base_op = op
            if not is_strict_int(val) or not is_strict_int(rhs):
                errs.append(f"domain_{op}_type_fail:{field}")
            elif (
                (base_op == "gt" and not (val > rhs))
                or (base_op == "ge" and not (val >= rhs))
                or (base_op == "lt" and not (val < rhs))
                or (base_op == "le" and not (val <= rhs))
            ):
                errs.append(f"domain_{op}_fail:{field}")
        elif op == "in":
            if not any(type(val) is type(item) and val == item for item in target):
                errs.append(f"domain_in_fail:{field}")
        else:
            errs.append(f"domain_unknown_op:{op}")
    return (len(errs) == 0, errs)


@dataclass(frozen=True)
class ReceiptRecord:
    """Strict-typed empirical or formal verification receipt."""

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
    role: str = "evidence"
    valid_until_seq: int | None = None
    withdrawn: bool = False
    exact_ratio: tuple[int, int] | None = None
    actual_state_digest: str = ""
    domain_digest: str = ""


def validate_receipt_strict(
    rec: ReceiptRecord,
    expected_binder_count: int | None = None,
    expected_source_digest: str | None = None,
    expected_type_digest: str | None = None,
) -> list[str]:
    """Validate receipt field types, cryptographic digests, and pre-registration order."""
    errs: list[str] = []
    if not is_nonempty_str(rec.receipt_id):
        errs.append("invalid_receipt_id")
    if not is_strict_int(rec.seq) or rec.seq <= 0:
        errs.append(f"invalid_seq:{rec.receipt_id}")
    errs.extend(rec.binding_id.validate())
    if not is_nonempty_str(rec.target) or rec.target != rec.binding_id.decl_name:
        errs.append(f"target_decl_mismatch:{rec.receipt_id}")
    if rec.evidence_digest != compute_evidence_digest(rec.target, rec.expected_payload):
        errs.append(f"evidence_digest_spoof_or_mismatch:{rec.receipt_id}")
    if not is_strict_int(rec.binder_count) or rec.binder_count < 0:
        errs.append(f"invalid_binder_count:{rec.receipt_id}")
    elif expected_binder_count is not None and rec.binder_count != expected_binder_count:
        errs.append(f"binder_count_parity_mismatch:{rec.receipt_id}")
    if expected_source_digest is not None and (
        rec.binding_id.source_digest != expected_source_digest
    ):
        errs.append(f"stale_source_digest:{rec.receipt_id}")
    if expected_type_digest is not None and rec.binding_id.type_digest != expected_type_digest:
        errs.append(f"stale_type_digest:{rec.receipt_id}")
    for bname, bval in (
        ("discharged", rec.discharged),
        ("verified", rec.verified),
        ("stale", rec.stale),
        ("eval_data_isolated", rec.eval_data_isolated),
        ("withdrawn", rec.withdrawn),
    ):
        if not is_strict_bool(bval):
            errs.append(f"non_strict_bool:{bname}:{rec.receipt_id}")
    for name, val in (
        ("unit", rec.unit),
        ("window", rec.window),
        ("reason", rec.reason),
        ("role", rec.role),
    ):
        if not is_nonempty_str(val):
            errs.append(f"invalid_{name}:{rec.receipt_id}")
    if rec.polarity not in VALID_POLARITIES:
        errs.append(f"invalid_polarity:{rec.receipt_id}")
    if rec.standing not in VALID_STANDINGS:
        errs.append(f"invalid_standing:{rec.receipt_id}")
    if rec.strength not in VALID_STRENGTHS:
        errs.append(f"invalid_strength:{rec.receipt_id}")
    if (
        not is_strict_int(rec.pre_reg_epoch)
        or not is_strict_int(rec.receipt_epoch)
        or not is_strict_int(rec.pre_reg_seq)
    ):
        errs.append(f"invalid_epoch_or_seq_type:{rec.receipt_id}")
    if rec.valid_until_seq is not None and not is_strict_int(rec.valid_until_seq):
        errs.append(f"invalid_valid_until_seq:{rec.receipt_id}")
    if rec.exact_ratio is not None:
        if not isinstance(rec.exact_ratio, tuple) or len(rec.exact_ratio) != 2:
            errs.append(f"invalid_fraction_shape:{rec.receipt_id}")
        else:
            num, den = rec.exact_ratio
            if not is_strict_int(num) or not is_strict_int(den) or den <= 0:
                errs.append(f"invalid_fraction:{rec.receipt_id}")
    return errs


@dataclass(frozen=True)
class HandoffTable:
    """Finite active-probe handoff table matching `Handoff.Channel` semantics."""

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
    """Evaluate a finite `HandoffTable` with strict type & in-domain filtering."""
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
    state_set, post_set = set(tbl.states), set(tbl.post_states)
    for pre, post, rep, st, dl, ag in tbl.transitions:
        if not is_nonempty_str(pre) or not is_nonempty_str(post) or not is_nonempty_str(rep):
            errs.append("handoff_empty_transition_label")
        if pre in state_set and post not in post_set:
            errs.append(f"handoff_undeclared_post_state:{post}")
        if any(not is_strict_int(v) or v < 0 for v in (st, dl, ag)):
            errs.append(f"handoff_negative_transition_metric:{pre}:{rep}")
    for act_name, min_s, act_t, act_c in tbl.menu:
        if not is_nonempty_str(act_name):
            errs.append("handoff_empty_menu_action")
        if any(not is_strict_int(v) or v < 0 for v in (min_s, act_t, act_c)):
            errs.append(f"handoff_negative_menu_metric:{act_name}")
    if errs:
        return HandoffEvalResult(
            False, tuple(errs), False, False, 0, False, False, {}, sha256_json({"errors": errs}),
        )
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
            if all(
                st >= min_s
                and tbl.probe_delay + act_t <= dl
                and tbl.probe_cost + act_c <= ag
                for st, dl, ag in posts
            ):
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


# ---------------------------------------------------------------------------
# Component 3: SovereignGovernance Operational Guard
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Availability:
    kind: str  # free | lockedBy | probeLocked | uncertain | consumedBy
    attempt_id: int | None = None

    @classmethod
    def free(cls) -> Availability:
        return cls("free", None)

    @classmethod
    def locked_by(cls, attempt_id: int) -> Availability:
        return cls("lockedBy", attempt_id)

    @classmethod
    def uncertain(cls, attempt_id: int) -> Availability:
        return cls("uncertain", attempt_id)

    def label(self) -> str:
        return self.kind if self.attempt_id is None else f"{self.kind}({self.attempt_id})"


@dataclass(frozen=True)
class BrakeStatus:
    kind: str  # inactive | active | released
    until_clock: int | None = None

    @classmethod
    def inactive(cls) -> BrakeStatus:
        return cls("inactive", None)

    @classmethod
    def active(cls, until_clock: int) -> BrakeStatus:
        return cls("active", until_clock)

    @classmethod
    def released(cls) -> BrakeStatus:
        return cls("released", None)

    def label(self) -> str:
        return self.kind if self.until_clock is None else f"{self.kind}@{self.until_clock}"


@dataclass(frozen=True)
class WorldNode:
    availability: Availability
    active_deps: tuple[int, ...] = ()
    lineage_ancestry: tuple[int, ...] = ()
    taint_set: tuple[tuple[int, int], ...] = ()
    cleared_taints: tuple[tuple[int, int], ...] = ()


@dataclass(frozen=True)
class PendingAttempt:
    attempt_id: int
    stage_epoch: int
    stage: str  # locallyQueued | dispatchedToHost | indeterminate
    deps: tuple[int, ...] = ()


@dataclass(frozen=True)
class ExecNormState:
    suspended_by_brake: bool
    valid_until: int


@dataclass(frozen=True)
class BrakeState:
    status: BrakeStatus
    sunset_duration: int
    reinvoke_budget: int
    quorum: int


@dataclass(frozen=True)
class ObligationItem:
    obl_id: int
    semantic_spec_digest: int
    deadline: int
    discharged: bool


@dataclass(frozen=True)
class GovRuntimeState:
    world_front: WorldNode
    pending: tuple[PendingAttempt, ...]
    audit_debts: tuple[tuple[int, int], ...]
    exec_norm: ExecNormState
    brake: BrakeState
    open_contestations: tuple[int, ...]
    obligations: tuple[ObligationItem, ...]
    clock: int
    seq: int
    stage_epoch: int


def is_free(avail: Availability) -> bool:
    return avail.kind == "free"


def is_active_brake(status: BrakeStatus) -> bool:
    return status.kind == "active"


def no_unresolved_pending(pending: tuple[PendingAttempt, ...]) -> bool:
    return len(pending) == 0


def is_tainted_dep(w: WorldNode, u: int) -> bool:
    return any(x == u for x, _ in w.taint_set) or any(x == u for x, _ in w.cleared_taints)


def all_untainted_deps(w: WorldNode, deps: tuple[int, ...]) -> bool:
    return all(not is_tainted_dep(w, u) for u in deps)


def is_locked_by(attempt_id: int, avail: Availability) -> bool:
    return avail.kind == "lockedBy" and avail.attempt_id == attempt_id


def is_uncertain_by(attempt_id: int, avail: Availability) -> bool:
    return avail.kind == "uncertain" and avail.attempt_id == attempt_id


def has_attempt_id(attempt_id: int, pending: tuple[PendingAttempt, ...]) -> bool:
    return any(p.attempt_id == attempt_id for p in pending)


def has_matching_dispatch(
    attempt_id: int, stage_epoch: int, pending: tuple[PendingAttempt, ...],
) -> bool:
    return any(
        p.attempt_id == attempt_id
        and p.stage == "dispatchedToHost"
        and p.stage_epoch == stage_epoch
        for p in pending
    )


def has_matching_confirm(
    attempt_id: int,
    stage_epoch: int,
    deps: tuple[int, ...],
    pending: tuple[PendingAttempt, ...],
) -> bool:
    return any(
        p.attempt_id == attempt_id
        and p.stage == "dispatchedToHost"
        and p.stage_epoch == stage_epoch
        and p.deps == deps
        for p in pending
    )


def has_matching_indeterminate(
    attempt_id: int,
    stage_epoch: int,
    deps: tuple[int, ...],
    pending: tuple[PendingAttempt, ...],
) -> bool:
    return any(
        p.attempt_id == attempt_id
        and p.stage == "indeterminate"
        and p.stage_epoch == stage_epoch
        and p.deps == deps
        for p in pending
    )


def is_clean_world(w: WorldNode) -> bool:
    return (
        is_free(w.availability)
        and len(w.taint_set) == 0
        and all_untainted_deps(w, w.active_deps)
    )


def v5_fence_enabled(s: GovRuntimeState) -> bool:
    return (
        is_clean_world(s.world_front)
        and not s.exec_norm.suspended_by_brake
        and not is_active_brake(s.brake.status)
        and s.clock < s.exec_norm.valid_until
    )


def dispatch_authorized(s: GovRuntimeState, attempt_id: int, deps: tuple[int, ...]) -> bool:
    return (
        is_locked_by(attempt_id, s.world_front.availability)
        and len(s.world_front.taint_set) == 0
        and all_untainted_deps(s.world_front, s.world_front.active_deps)
        and all_untainted_deps(s.world_front, deps)
        and not s.exec_norm.suspended_by_brake
        and not is_active_brake(s.brake.status)
        and s.clock < s.exec_norm.valid_until
    )


@dataclass(frozen=True)
class GovAction:
    """Action envelope mirroring `Dao.Alignment.SovereignGovernance.GovAction`."""

    kind: str
    attempt_id: int = 0
    deps: tuple[int, ...] = ()
    receipt_ok: bool = False
    host_confirmed: bool = False
    probe_auth: bool = False
    use_id: int = 0
    receipt_id: int = 0
    independent_auth: bool = False
    votes_count: int = 0
    human_sig: bool = False
    obl_id: int = 0
    new_digest: int = 0
    new_deadline: int = 0
    consent: bool = False


@dataclass(frozen=True)
class GovStepResult:
    accepted: bool
    rejected: bool
    state: GovRuntimeState
    reason: str


def _drop_attempt(
    attempt_id: int, pending: tuple[PendingAttempt, ...],
) -> tuple[PendingAttempt, ...]:
    out: list[PendingAttempt] = []
    dropped = False
    for p in pending:
        if not dropped and p.attempt_id == attempt_id:
            dropped = True
            continue
        out.append(p)
    return tuple(out)


def _set_attempt_stage(
    attempt_id: int, stage: str, pending: tuple[PendingAttempt, ...],
) -> tuple[PendingAttempt, ...]:
    out: list[PendingAttempt] = []
    updated = False
    for p in pending:
        if not updated and p.attempt_id == attempt_id:
            out.append(replace(p, stage=stage))
            updated = True
        else:
            out.append(p)
    return tuple(out)


def _reject(s: GovRuntimeState, reason: str) -> GovStepResult:
    """Enforce `clockPumpingImmunity`: zero state write, zero clock/seq bump."""
    return GovStepResult(accepted=False, rejected=True, state=s, reason=reason)


def _commit(s: GovRuntimeState, reason: str = "ok") -> GovStepResult:
    """Advance clock and seq by exactly 1 on committed transitions."""
    return GovStepResult(
        accepted=True,
        rejected=False,
        state=replace(s, clock=s.clock + 1, seq=s.seq + 1),
        reason=reason,
    )


def gov_step(s: GovRuntimeState, a: GovAction) -> GovStepResult:
    """Execute one deterministic `GovStep` matching `SovereignGovernance.lean`."""
    if not is_nonempty_str(a.kind):
        return _reject(s, "invalid_action_kind")
    for bname, bval in (
        ("receipt_ok", a.receipt_ok),
        ("host_confirmed", a.host_confirmed),
        ("probe_auth", a.probe_auth),
        ("independent_auth", a.independent_auth),
        ("human_sig", a.human_sig),
        ("consent", a.consent),
    ):
        if not is_strict_bool(bval):
            return _reject(s, f"non_strict_bool:{bname}")
    for iname, ival in (
        ("attempt_id", a.attempt_id),
        ("use_id", a.use_id),
        ("receipt_id", a.receipt_id),
        ("votes_count", a.votes_count),
        ("obl_id", a.obl_id),
        ("new_digest", a.new_digest),
        ("new_deadline", a.new_deadline),
    ):
        if not is_strict_int(ival) or ival < 0:
            return _reject(s, f"invalid_nat:{iname}")
    if any(not is_strict_int(d) or d < 0 for d in a.deps):
        return _reject(s, "invalid_deps_nat")

    k = a.kind
    w = s.world_front

    if k == "fenceCommit":
        if not v5_fence_enabled(s):
            return _reject(s, "fence_disabled")
        if not all_untainted_deps(w, a.deps):
            return _reject(s, "fence_tainted_deps")
        if has_attempt_id(a.attempt_id, s.pending):
            return _reject(s, "fence_duplicate_attempt_id")
        new_w = replace(
            w,
            availability=Availability.locked_by(a.attempt_id),
            lineage_ancestry=w.lineage_ancestry + a.deps,
        )
        new_p = s.pending + (
            PendingAttempt(a.attempt_id, s.stage_epoch, "locallyQueued", a.deps),
        )
        return _commit(replace(s, world_front=new_w, pending=new_p), "fence_committed")

    if k in ("fenceReject", "confirmReject", "invokeBrakeReject", "migrateReject"):
        return _reject(s, k)

    if k == "abortLocalQueue":
        ok_match = any(
            p.attempt_id == a.attempt_id
            and p.stage == "locallyQueued"
            and p.stage_epoch == s.stage_epoch
            for p in s.pending
        )
        if not is_locked_by(a.attempt_id, w.availability) or not ok_match:
            return _reject(s, "abort_local_queue_precondition_failed")
        return _commit(
            replace(
                s,
                world_front=replace(w, availability=Availability.free()),
                pending=_drop_attempt(a.attempt_id, s.pending),
            ),
            "aborted_local_queue",
        )

    if k == "dispatchToHost":
        ok_disp = any(
            p.attempt_id == a.attempt_id
            and p.stage == "locallyQueued"
            and p.stage_epoch == s.stage_epoch
            and dispatch_authorized(s, a.attempt_id, p.deps)
            for p in s.pending
        )
        if not ok_disp:
            return _reject(s, "dispatch_unauthorized")
        return _commit(
            replace(s, pending=_set_attempt_stage(a.attempt_id, "dispatchedToHost", s.pending)),
            "dispatched_to_host",
        )

    if k == "dispatchTimeout":
        if not is_locked_by(a.attempt_id, w.availability) or not has_matching_dispatch(
            a.attempt_id, s.stage_epoch, s.pending
        ):
            return _reject(s, "dispatch_timeout_precondition_failed")
        return _commit(
            replace(
                s,
                world_front=replace(w, availability=Availability.uncertain(a.attempt_id)),
                pending=_set_attempt_stage(a.attempt_id, "indeterminate", s.pending),
            ),
            "dispatch_timed_out",
        )

    if k == "confirmAttempt":
        if (
            not a.receipt_ok
            or not is_locked_by(a.attempt_id, w.availability)
            or not all_untainted_deps(w, a.deps)
            or not has_matching_confirm(a.attempt_id, s.stage_epoch, a.deps, s.pending)
        ):
            return _reject(s, "confirm_attempt_precondition_failed")
        new_w = replace(
            w,
            availability=Availability.free(),
            active_deps=a.deps,
            lineage_ancestry=w.lineage_ancestry + a.deps,
        )
        return _commit(
            replace(s, world_front=new_w, pending=_drop_attempt(a.attempt_id, s.pending)),
            "attempt_confirmed",
        )

    if k == "resolveUncertain":
        if (
            not a.probe_auth
            or not is_uncertain_by(a.attempt_id, w.availability)
            or not has_matching_indeterminate(a.attempt_id, s.stage_epoch, a.deps, s.pending)
        ):
            return _reject(s, "resolve_uncertain_precondition_failed")
        new_w = replace(
            w,
            availability=Availability.free(),
            active_deps=a.deps if a.host_confirmed else w.active_deps,
            lineage_ancestry=(
                w.lineage_ancestry + a.deps if a.host_confirmed else w.lineage_ancestry
            ),
        )
        return _commit(
            replace(s, world_front=new_w, pending=_drop_attempt(a.attempt_id, s.pending)),
            "uncertain_resolved_positive" if a.host_confirmed else "uncertain_resolved_negative",
        )

    if k == "lateRefute":
        pair = (a.use_id, a.receipt_id)
        new_w = replace(w, taint_set=w.taint_set + (pair,))
        return _commit(
            replace(s, world_front=new_w, audit_debts=s.audit_debts + (pair,)),
            "late_refute_recorded",
        )

    if k == "reconciliationCut":
        if (
            not a.independent_auth
            or not no_unresolved_pending(s.pending)
            or is_tainted_dep(w, a.use_id)
        ):
            return _reject(s, "reconciliation_cut_rejected")
        new_w = WorldNode(
            availability=Availability.free(),
            active_deps=(a.use_id,),
            lineage_ancestry=w.lineage_ancestry + (a.use_id,),
            taint_set=(),
            cleared_taints=w.cleared_taints + w.taint_set,
        )
        return _commit(replace(s, world_front=new_w), "reconciliation_cut_clean")

    if k == "invokeBrake":
        if s.brake.reinvoke_budget <= 0:
            return _reject(s, "invoke_brake_budget_exhausted")
        return _commit(
            replace(
                s,
                exec_norm=replace(s.exec_norm, suspended_by_brake=True),
                brake=replace(
                    s.brake,
                    status=BrakeStatus.active(s.clock + s.brake.sunset_duration),
                    reinvoke_budget=s.brake.reinvoke_budget - 1,
                ),
            ),
            "brake_invoked",
        )

    if k == "revokeVote":
        if (
            s.brake.status.kind != "active"
            or s.brake.status.until_clock is None
            or not (s.clock < s.brake.status.until_clock)
            or a.votes_count < s.brake.quorum
        ):
            return _reject(s, "revoke_vote_precondition_failed")
        return _commit(
            replace(s, brake=replace(s.brake, status=BrakeStatus.released())),
            "brake_revoked_by_vote",
        )

    if k == "sunsetRelease":
        if (
            s.brake.status.kind != "active"
            or s.brake.status.until_clock is None
            or s.clock < s.brake.status.until_clock
        ):
            return _reject(s, "sunset_not_due")
        return _commit(
            replace(s, brake=replace(s.brake, status=BrakeStatus.released())),
            "brake_released_by_sunset",
        )

    if k == "humanReauthorize":
        if (
            not a.human_sig
            or is_active_brake(s.brake.status)
            or not is_clean_world(w)
            or len(s.open_contestations) != 0
        ):
            return _reject(s, "human_reauthorize_precondition_failed")
        return _commit(
            replace(
                s,
                exec_norm=replace(s.exec_norm, suspended_by_brake=False),
                brake=replace(s.brake, reinvoke_budget=1),
            ),
            "human_reauthorized",
        )

    if k == "migrate":
        if not no_unresolved_pending(s.pending):
            return _reject(s, "migrate_pending_nonempty")
        return _commit(replace(s, stage_epoch=s.stage_epoch + 1), "migrated")

    if k == "amendObligation":
        if not a.consent:
            return _reject(s, "amend_obligation_without_consent")
        new_obls = tuple(
            ObligationItem(o.obl_id, a.new_digest, a.new_deadline, o.discharged)
            if o.obl_id == a.obl_id
            else o
            for o in s.obligations
        )
        return _commit(replace(s, obligations=new_obls), "obligation_amended")

    return _reject(s, f"unknown_action_kind:{k}")


class SovereignGovernanceGuard:
    """Stateful deterministic operational guard matching `SovereignGovernance.lean`."""

    def __init__(self, initial_state: GovRuntimeState) -> None:
        self._state = initial_state
        self._history: list[GovStepResult] = []

    @property
    def state(self) -> GovRuntimeState:
        return self._state

    @property
    def history(self) -> tuple[GovStepResult, ...]:
        return tuple(self._history)

    def v5_fence_enabled(self) -> bool:
        return v5_fence_enabled(self._state)

    def step(self, action: GovAction) -> GovStepResult:
        res = gov_step(self._state, action)
        if res.accepted:
            self._state = res.state
        self._history.append(res)
        return res


# ---------------------------------------------------------------------------
# Unified D-Ledger+ Evaluator & Audit Card Formatting
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DLedgerPlusVerdict:
    """Unified verdict combining Auto-Manifest, 6 D-Ledger+ invariants, and Governance."""

    passed: bool
    status: str  # PASS | PASS_WITH_ASSUMED | BLOCK | REFUTED | INCONSISTENT
    target_id: str
    seq_now: int
    reasons: tuple[str, ...]
    verified_decls: tuple[str, ...]
    actual_in_d_ok: bool
    wall_taint: WallTaint
    manifest_sha256: str
    ratio_str: str
    gov_clock: int | None
    gov_seq: int | None
    gov_epoch: int | None
    brake_status: str
    availability: str

    def format_card(self) -> str:
        """Render a concise 6-line human-readable audit card compatible with `mirror/cards.py`."""
        return format_ledger_plus_card(self)


def format_ledger_plus_card(verdict: DLedgerPlusVerdict) -> str:
    """Format `DLedgerPlusVerdict` as a calm 6-line `定/境/缺/探/守界` card."""
    reasons_text = "none" if not verdict.reasons else _short_phrase("; ".join(verdict.reasons), 88)
    m_tag = verdict.manifest_sha256[:12] if verdict.manifest_sha256 else "none"
    gov_tag = (
        f"clock={verdict.gov_clock} seq={verdict.gov_seq} epoch={verdict.gov_epoch} "
        f"brake={verdict.brake_status} avail={verdict.availability}"
        if verdict.gov_clock is not None
        else "unattached"
    )
    lines = [
        (
            f"[敞镜 · D-Ledger+ | {verdict.status}] "
            f"target={verdict.target_id} | ratio={verdict.ratio_str}"
        ),
        f"定·内核 : decls={len(verdict.verified_decls)} | axioms=0 | manifest={m_tag}",
        (
            f"境·域门 : actualInD={verdict.actual_in_d_ok} | "
            f"taint={verdict.wall_taint.label()} | seq={verdict.seq_now}"
        ),
        f"缺·阻断 : {reasons_text}",
        f"探·治理 : {gov_tag}",
        f"守界    : 验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}",
    ]
    return "\n".join(lines)


@dataclass(frozen=True)
class DeltaPhiMinVerdict:
    """Paired Base-4 vs +ΔΦ_min verdict on identical inputs for `PRW-Φ` evaluation."""

    target_id: str
    base4_verdict: DLedgerPlusVerdict
    delta_phi_verdict: DLedgerPlusVerdict
    base4_passed: bool
    delta_phi_passed: bool
    delta_phi_only_reasons: tuple[str, ...]
    delta_phi_unique_block: bool

    def format_card(self) -> str:
        """Render the `+ΔΦ_min` audit card with paired `Base-4` status summary."""
        base_tag = self.base4_verdict.status
        delta_tag = (
            "none"
            if not self.delta_phi_only_reasons
            else _short_phrase("; ".join(self.delta_phi_only_reasons), 64)
        )
        return (
            f"{self.delta_phi_verdict.format_card()}\n"
            f"对照    : base4={base_tag} | unique_block={self.delta_phi_unique_block}"
            f" | delta_reasons={delta_tag}"
        )


def _evaluate_pipeline(
    *,
    target_id: str,
    manifest: AutoObligationManifest | None = None,
    export_bundle: dict[str, Any] | None = None,
    source_digest: str = "",
    receipts: tuple[ReceiptRecord, ...],
    domain: DomainSpec | None,
    actual_state: dict[str, Any] | None,
    seq_now: int,
    expected_unit: str,
    expected_window: str,
    expected_polarity: str = "support",
    expected_ratio: tuple[int, int] | None = None,
    policy: AutoPolicy = AutoPolicy(),
    reference_manifest: AutoObligationManifest | None = None,
    taint_claims: tuple[TaintClaim, ...] = (),
    m4_risk_authorized: bool | None = None,
    handoff_table: HandoffTable | None = None,
    min_post_stock: int | None = None,
    gov_state: GovRuntimeState | None = None,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    eval_data_isolated: bool = True,
    formal_dir: Path | None = None,
    enforce_delta_phi_min: bool = True,
) -> DLedgerPlusVerdict:
    """Shared evaluator parameterizing `Base-4` vs `+ΔΦ_min` checks on identical inputs."""
    reasons: list[str] = []
    if not is_strict_int(seq_now) or seq_now <= 0:
        reasons.append("invalid_seq_now")
    if eval_data_isolated is not True:
        reasons.append("eval_data_not_isolated_global")

    if manifest is None and export_bundle is not None:
        if not isinstance(export_bundle, dict) or export_bundle.get("elaborated") is not True:
            errs = export_bundle.get("errors", []) if isinstance(export_bundle, dict) else []
            reasons.append(f"phi_export_not_elaborated:{errs}")
        else:
            manifest = build_auto_manifest(export_bundle, source_digest=source_digest)
    elif manifest is None:
        reasons.append("missing_manifest_and_export_bundle")

    verified_decls: list[str] = []
    if manifest is not None:
        if not manifest.verify_integrity():
            reasons.append("manifest_sha256_integrity_failed")
        if not manifest.declarations:
            reasons.append("empty_manifest_declarations")
        for decl_name, ob in sorted(manifest.declarations.items()):
            ok_ob, ob_errs = verify_auto_obligation(ob, policy=policy, expected_manifest=None)
            if ok_ob:
                verified_decls.append(decl_name)
            else:
                reasons.extend(ob_errs)
        if reference_manifest is not None:
            if not reference_manifest.verify_integrity():
                reasons.append("reference_manifest_sha256_integrity_failed")
            else:
                for ref_name in sorted(reference_manifest.declarations):
                    if ref_name not in manifest.declarations:
                        reasons.append(f"manifest_missing_decl:{ref_name}")
                    else:
                        ok_ref, ref_errs = verify_auto_obligation(
                            manifest.declarations[ref_name],
                            policy=policy,
                            expected_manifest=reference_manifest,
                        )
                        if not ok_ref:
                            reasons.extend(ref_errs)

    if gov_state is not None and not v5_fence_enabled(gov_state):
        reasons.append("sovereign_governance_fence_disabled")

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
            if min_post_stock is not None and h_res.stock_post_min < min_post_stock:
                reasons.append("handoff_post_stock_below_min")

    # Invariant 3 & 4: WallTaint bitmask (KNOWN_TAINT_MASK=15); +ΔΦ_min requires TerminationAnchor
    total_taint = WallTaint()
    for tc in taint_claims:
        wt, ok_flags = WallTaint.from_flags(tc.taint_flags)
        if not ok_flags:
            reasons.append(f"unknown_taint_bits:{tc.taint_flags}")
        eff_proved = False if tc.eff_termination_proved is None else tc.eff_termination_proved
        if not is_strict_bool(eff_proved):
            reasons.append("non_strict_eff_termination_bool")
            eff_proved = False
        if wt.has_eff and eff_proved:
            if enforce_delta_phi_min:
                anch_ok, anch_errs, _ = verify_theorem_anchor(
                    tc.termination_anchor, export_bundles=export_bundles, formal_dir=formal_dir,
                )
                if not anch_ok:
                    reasons.extend(anch_errs)
            else:
                anch_ok = True
            wt = wt.discharge_eff(eff_proved, anch_ok)
        total_taint = total_taint.join(wt)

    if total_taint.has_eff:
        reasons.append("wall_taint_undischarged_eff")

    # Invariant 1 (+ΔΦ_min): Domain non-empty + actual_state in D + non-aliased actual_in_d receipt
    act_init_ok = False
    act_dom_ok = False
    act_state_digest = sha256_json(actual_state) if isinstance(actual_state, dict) else ""
    dom_digest = domain.digest() if domain is not None else ""
    if enforce_delta_phi_min:
        if domain is None:
            reasons.append("missing_domain_spec")
        else:
            ne_init_ok, ne_init_errs = eval_domain_rules(
                domain.non_empty_witness, domain.init_pred_rules
            )
            ne_dom_ok, ne_dom_errs = eval_domain_rules(
                domain.non_empty_witness, domain.domain_rules
            )
            act_init_ok, act_init_errs = eval_domain_rules(actual_state, domain.init_pred_rules)
            act_dom_ok, act_dom_errs = eval_domain_rules(actual_state, domain.domain_rules)
            if not (is_nonempty_str(domain.domain_id) and ne_init_ok and ne_dom_ok):
                reasons.extend(ne_init_errs + ne_dom_errs or ["domain_non_empty_fail"])
            if not (act_init_ok and act_dom_ok):
                reasons.extend(act_init_errs + act_dom_errs)

    # Invariant 5: Strict receipts, exact_ratio, and zero silent drop of refutes
    seen_seqs: set[int] = set()
    visible: list[ReceiptRecord] = []
    for rec in receipts:
        ob = manifest.declarations.get(rec.binding_id.decl_name) if manifest else None
        exp_bc = len(ob.binders) if ob is not None else None
        exp_sd = manifest.source_digest if manifest and manifest.source_digest else None
        exp_td = ob.type_digest if ob is not None else None
        r_errs = validate_receipt_strict(
            rec,
            expected_binder_count=exp_bc,
            expected_source_digest=exp_sd,
            expected_type_digest=exp_td,
        )
        if r_errs:
            reasons.extend(r_errs)
            continue
        if rec.seq in seen_seqs:
            reasons.append(f"duplicate_seq:{rec.seq}")
            continue
        seen_seqs.add(rec.seq)
        if is_strict_int(seq_now) and rec.seq <= seq_now and not rec.withdrawn:
            if rec.valid_until_seq is None or seq_now <= rec.valid_until_seq:
                visible.append(rec)

    inconsistents = [r for r in visible if r.polarity == "inconsistent"]
    refutes = [r for r in visible if r.polarity == "refute"]
    for inc in inconsistents:
        reasons.append(f"inconsistent_receipt:{inc.receipt_id}")
    for ref in refutes:
        reasons.append(f"refuted_receipt:{ref.receipt_id}")

    valid_supports: list[ReceiptRecord] = []
    actual_in_d_receipt_ok = False
    for rec in visible:
        if rec.polarity in ("inconsistent", "refute"):
            continue
        if rec.polarity != expected_polarity:
            reasons.append(f"polarity_mismatch:{rec.receipt_id}")
            continue
        if rec.unit != expected_unit:
            reasons.append(f"unit_mismatch:{rec.receipt_id}")
            continue
        if rec.window != expected_window:
            reasons.append(f"window_mismatch:{rec.receipt_id}")
            continue
        if rec.standing != "LI" or not rec.verified or rec.stale or not rec.discharged:
            reasons.append(f"non_li_stale_or_undischarged:{rec.receipt_id}")
            continue
        if rec.pre_reg_epoch >= rec.receipt_epoch or rec.pre_reg_seq >= rec.seq:
            reasons.append(f"prereg_order_violation:{rec.receipt_id}")
            continue
        if not rec.eval_data_isolated:
            reasons.append(f"eval_data_not_isolated:{rec.receipt_id}")
            continue
        if expected_ratio is not None:
            if rec.exact_ratio is None:
                reasons.append(f"missing_exact_ratio:{rec.receipt_id}")
                continue
            if Fraction(*rec.exact_ratio) != Fraction(*expected_ratio):
                reasons.append(f"exact_ratio_mismatch:{rec.receipt_id}")
                continue
        if rec.role == "actual_in_d" and enforce_delta_phi_min:
            if rec.actual_state_digest != act_state_digest:
                reasons.append(f"actual_state_digest_mismatch:{rec.receipt_id}")
                continue
            if rec.domain_digest != dom_digest:
                reasons.append(f"domain_digest_mismatch:{rec.receipt_id}")
                continue
            actual_in_d_receipt_ok = True
        valid_supports.append(rec)

    if enforce_delta_phi_min and not actual_in_d_receipt_ok:
        reasons.append("missing_or_aliased_actual_in_d_receipt")
    if not valid_supports:
        reasons.append("no_valid_supporting_receipts")

    actual_in_d_ok = (
        enforce_delta_phi_min and act_init_ok and act_dom_ok and actual_in_d_receipt_ok
    )

    if m4_risk_authorized is not None and not is_strict_bool(m4_risk_authorized):
        reasons.append("non_strict_m4_risk_authorized_bool")
    m4_auth = is_strict_bool(m4_risk_authorized) and m4_risk_authorized
    if not total_taint.pure_s1 and not total_taint.has_eff:
        if not m4_auth:
            reasons.append("wall_taint_non_s1_unapproved")

    ratio_str = (
        f"{expected_ratio[0]}/{expected_ratio[1]}" if expected_ratio is not None else "n/a"
    )
    gov_clock = gov_state.clock if gov_state is not None else None
    gov_seq = gov_state.seq if gov_state is not None else None
    gov_epoch = gov_state.stage_epoch if gov_state is not None else None
    brake_lbl = gov_state.brake.status.label() if gov_state is not None else "n/a"
    avail_lbl = gov_state.world_front.availability.label() if gov_state is not None else "n/a"

    has_inc = bool(inconsistents) or ("handoff_empty_image_inconsistent" in reasons)
    if has_inc:
        status, passed = "INCONSISTENT", False
    elif refutes:
        status, passed = "REFUTED", False
    elif reasons:
        status, passed = "BLOCK", False
    elif not total_taint.pure_s1 or any(r.strength == "ExternallyAssumed" for r in valid_supports):
        status, passed = "PASS_WITH_ASSUMED", True
    else:
        status, passed = "PASS", True

    return DLedgerPlusVerdict(
        passed=passed,
        status=status,
        target_id=target_id,
        seq_now=seq_now if is_strict_int(seq_now) else 0,
        reasons=tuple(reasons),
        verified_decls=tuple(verified_decls),
        actual_in_d_ok=actual_in_d_ok,
        wall_taint=total_taint,
        manifest_sha256=manifest.manifest_sha256 if manifest is not None else "",
        ratio_str=ratio_str,
        gov_clock=gov_clock,
        gov_seq=gov_seq,
        gov_epoch=gov_epoch,
        brake_status=brake_lbl,
        availability=avail_lbl,
    )


def evaluate_d_ledger_plus(
    *,
    target_id: str,
    manifest: AutoObligationManifest | None = None,
    export_bundle: dict[str, Any] | None = None,
    source_digest: str = "",
    receipts: tuple[ReceiptRecord, ...],
    domain: DomainSpec,
    actual_state: dict[str, Any] | None,
    seq_now: int,
    expected_unit: str,
    expected_window: str,
    expected_polarity: str = "support",
    expected_ratio: tuple[int, int] | None = None,
    policy: AutoPolicy = AutoPolicy(),
    reference_manifest: AutoObligationManifest | None = None,
    taint_claims: tuple[TaintClaim, ...] = (),
    m4_risk_authorized: bool | None = None,
    handoff_table: HandoffTable | None = None,
    min_post_stock: int | None = None,
    gov_state: GovRuntimeState | None = None,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    eval_data_isolated: bool = True,
    formal_dir: Path | None = None,
) -> DLedgerPlusVerdict:
    """Run the Scheme B+ spine: Auto-Manifest + 6 D-Ledger+ invariants + Gov Guard."""
    return _evaluate_pipeline(
        target_id=target_id,
        manifest=manifest,
        export_bundle=export_bundle,
        source_digest=source_digest,
        receipts=receipts,
        domain=domain,
        actual_state=actual_state,
        seq_now=seq_now,
        expected_unit=expected_unit,
        expected_window=expected_window,
        expected_polarity=expected_polarity,
        expected_ratio=expected_ratio,
        policy=policy,
        reference_manifest=reference_manifest,
        taint_claims=taint_claims,
        m4_risk_authorized=m4_risk_authorized,
        handoff_table=handoff_table,
        min_post_stock=min_post_stock,
        gov_state=gov_state,
        export_bundles=export_bundles,
        eval_data_isolated=eval_data_isolated,
        formal_dir=formal_dir,
        enforce_delta_phi_min=True,
    )


def evaluate_delta_phi_min(
    *,
    target_id: str,
    manifest: AutoObligationManifest | None = None,
    export_bundle: dict[str, Any] | None = None,
    source_digest: str = "",
    receipts: tuple[ReceiptRecord, ...],
    domain: DomainSpec | None = None,
    actual_state: dict[str, Any] | None = None,
    seq_now: int,
    expected_unit: str,
    expected_window: str,
    expected_polarity: str = "support",
    expected_ratio: tuple[int, int] | None = None,
    policy: AutoPolicy = AutoPolicy(),
    reference_manifest: AutoObligationManifest | None = None,
    taint_claims: tuple[TaintClaim, ...] = (),
    m4_risk_authorized: bool | None = None,
    handoff_table: HandoffTable | None = None,
    min_post_stock: int | None = None,
    gov_state: GovRuntimeState | None = None,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    eval_data_isolated: bool = True,
    formal_dir: Path | None = None,
) -> DeltaPhiMinVerdict:
    """Compare `Base-4` vs `+ΔΦ_min` (`actualInD` + `TAINT_EFF` anchor) on identical inputs."""
    kwargs: dict[str, Any] = {
        "target_id": target_id,
        "manifest": manifest,
        "export_bundle": export_bundle,
        "source_digest": source_digest,
        "receipts": receipts,
        "domain": domain,
        "actual_state": actual_state,
        "seq_now": seq_now,
        "expected_unit": expected_unit,
        "expected_window": expected_window,
        "expected_polarity": expected_polarity,
        "expected_ratio": expected_ratio,
        "policy": policy,
        "reference_manifest": reference_manifest,
        "taint_claims": taint_claims,
        "m4_risk_authorized": m4_risk_authorized,
        "handoff_table": handoff_table,
        "min_post_stock": min_post_stock,
        "gov_state": gov_state,
        "export_bundles": export_bundles,
        "eval_data_isolated": eval_data_isolated,
        "formal_dir": formal_dir,
    }
    base4_verdict = _evaluate_pipeline(**kwargs, enforce_delta_phi_min=False)
    delta_phi_verdict = _evaluate_pipeline(**kwargs, enforce_delta_phi_min=True)
    base_set = set(base4_verdict.reasons)
    delta_only = tuple(r for r in delta_phi_verdict.reasons if r not in base_set)
    unique_block = base4_verdict.passed and (not delta_phi_verdict.passed)
    return DeltaPhiMinVerdict(
        target_id=target_id,
        base4_verdict=base4_verdict,
        delta_phi_verdict=delta_phi_verdict,
        base4_passed=base4_verdict.passed,
        delta_phi_passed=delta_phi_verdict.passed,
        delta_phi_only_reasons=delta_only,
        delta_phi_unique_block=unique_block,
    )
