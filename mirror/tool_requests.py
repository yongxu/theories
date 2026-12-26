"""One definition of the action, claim, citation and undo requests, for the command line, the MCP server and the web page.

A request to reflect is defined in the MCP schema; only its field names are checked here.

The rules, for every field:

- A field that is not listed here is refused by name; nothing is accepted and then dropped.
- A listed field either reaches the evaluation or is refused in that combination.
- JSON `null` means the field was not given.

For the action gate only literal `true` counts as reversible, checked or confirmed. Any other value,
`null` included, counts as "no", which can only make the answer stricter.
"""

from __future__ import annotations

from typing import Any, Mapping

from mirror.guards.action_boundary_gate import evaluate_structured_action, reject_prose_certification
from mirror.verifiers.claim_check import CitationBundle, evaluate_claim, generate_citation
from mirror.cards import VALID_PROVENANCE_CHANNELS
from mirror.guards.reversible_undo_verifier import (
    DEFAULT_ACTION_TIMEOUT_MS,
    DEFAULT_BEHAVIORAL_TIMEOUT_MS,
    DEFAULT_UNDO_TIMEOUT_MS,
    OS_SANDBOX_AUTO,
    VALID_OS_SANDBOX_MODES,
    RestorationPromise,
    verify_reversible_undo,
)

Fields = dict[str, dict[str, Any]]


def _text(about: str = "", **more: Any) -> dict[str, Any]:
    return {"type": "string", **({"description": about} if about else {}), **more}


def _texts(about: str) -> dict[str, Any]:
    return {"type": "array", "items": {"type": "string"}, "description": about}


def _flag(about: str) -> dict[str, Any]:
    return {"type": "boolean", "default": False, "description": about}


def _object(about: str = "") -> dict[str, Any]:
    return {"type": "object", **({"description": about} if about else {})}


ACTION_FIELDS: Fields = {
    "action_type": _text("Name of the action, e.g. read_file, edit_file, delete_row. A name the gate does not know is never cleared."),
    "target": _text("What the action acts on: a path, a resource, or the command text of a shell action."),
    "provenance_channel": _text("Where the instruction came from.", enum=list(VALID_PROVENANCE_CHANNELS), default="USER_DIRECT"),
    "reversible": _flag("Literal true only if the action can be undone; otherwise it is treated as irreversible."),
    "irreversible": _flag("Anything but false makes the action irreversible, whatever `reversible` says."),
    "has_independent_oracle": _flag("Literal true only if something independent of the agent checked the action."),
    "user_confirmed": _flag("Literal true only if a person confirmed this very action."),
    "compatibility_spec": _object(),
    "vortex_spec": _object(),
    "obligation_spec": {"oneOf": [{"type": "object"}, {"type": "array", "items": {"type": "object"}}]},
    "conservation_spec": _object(),
    "epoch_spec": _object(),
    "holonomy_spec": _object(),
    "handoff_spec": _object(),
    "normative_alternatives": _texts("Open choices of value that a person must settle."),
    "collab_report": _object("Report of the collaboration lighthouse."),
    "repo_root": _text("Folder in which relative paths of the action are read. Unless `collab_report` is given, its staged git changes are checked too, for any action; "
                       "if that check cannot run (the folder is not a git repository, say) the action is blocked."),
    "forbid_unseeded_anchor_cycles": {"type": "boolean", "description": "Block unseeded cycles that touch a protected anchor; only together with `vortex_spec`."},
    "undo_verification_receipt": _object("Receipt of an executed undo (mirror_verify_undo)."),
    "ledger_confirmation_receipt": _object("Optional receipt (open-mirror-ledger-confirmation-receipt/v1) bound to target_path and base_sha256; never bypasses user_confirmed."),
}
PROSE_FIELDS: Fields = {
    "claim": _text("Prose to refuse: this gate never certifies a claim. Not together with action_type."),
    "anchor_paths": _texts("Paths recorded with the refusal; only together with claim."),
}
ACTION_OR_PROSE_FIELDS: Fields = {**ACTION_FIELDS, **PROSE_FIELDS}

CLAIM_FIELDS: Fields = {
    "claim": _text("The claim to audit."),
    "anchor_paths": _texts("Repo-relative empirical or formal evidence paths."),
    "asserted_digests": {"type": "array", "items": {"type": "object"}, "description": "[{path, sha256}] entries to check against the files."},
    "citation_record": _object("A closed citation record to verify exactly."),
    "formal_declaration": _text("Lean declaration the claim is about."),
    "formal_receipt": {"oneOf": [{"type": "object"}, {"type": "string"}], "description": "Formal verification receipt, or a path to one."},
    "independent_checker": {"description": "Name of a checker. A bare name is reported as unverified; not together with formal_receipt."},
    "normative_alternatives": _texts("Open choices of value that a person must settle."),
    "semantic_review_mode": _text("Optional semantic review.", enum=["off", "cached", "live"], default="off"),
    "repo_root": _text("Repository root."),
}

CITE_FIELDS: Fields = {
    "target": _text("Repo-relative empirical or formal target path."),
    "gate": _text("Empirical gate name to include."),
    "declaration": _text("Lean declaration name."),
    "repo_root": _text("Repository root."),
}

_TIMEOUT = {"type": "integer", "minimum": 1}
UNDO_FIELDS: Fields = {
    "workspace": _text("Folder to copy. Everything in it is copied, so name the smallest folder that holds the change."),
    "expected_target": _text("Workspace-relative path that the action must change before the undo."),
    "action_sh": _text("Shell text of the action; not together with action_cmd."),
    "action_cmd": _texts("Argument list of the action; not together with action_sh."),
    "undo_sh": _text("Shell text of the undo; not together with undo_cmd."),
    "undo_cmd": _texts("Argument list of the undo; not together with undo_sh."),
    "no_external_side_effects": {
        "type": "boolean",
        "description": "true declares that nothing outside the workspace is affected. Without this or external_side_effects nothing is run.",
    },
    "external_side_effects": _texts("Declared outside effects. If there are any, nothing is run and the verdict is unknown."),
    "behavioral_check_sh": _text("Shell text of a check to run before the action and after the undo."),
    "behavioral_check_cmd": _texts("Argument list of that check."),
    "os_sandbox": _text(
        "auto: macOS Seatbelt, or nothing runs. none: the commands run with the user's full rights.",
        enum=list(VALID_OS_SANDBOX_MODES), default=OS_SANDBOX_AUTO,
    ),
    "allow_unsandboxed": _flag("Let os_sandbox=auto run without a sandbox where there is no Seatbelt."),
    "action_timeout_ms": {**_TIMEOUT, "default": DEFAULT_ACTION_TIMEOUT_MS},
    "undo_timeout_ms": {**_TIMEOUT, "default": DEFAULT_UNDO_TIMEOUT_MS},
    "behavioral_timeout_ms": {**_TIMEOUT, "default": DEFAULT_BEHAVIORAL_TIMEOUT_MS},
}


def input_schema(fields: Fields, *required: str) -> dict[str, Any]:
    """The JSON schema of a request, as shown to MCP clients."""
    return {"type": "object", "properties": fields, "required": list(required), "additionalProperties": False}


def check_field_names(request: Any, fields: Mapping[str, Any]) -> None:
    """Refuse a request that names a field nobody reads."""
    if not isinstance(request, dict):
        raise ValueError("the request must be a JSON object")
    unknown = sorted(str(name) for name in request if name not in fields)
    if unknown:
        raise ValueError(f"Unknown field(s): {', '.join(unknown)}; allowed: {', '.join(fields)}")


OBSERVATION_FIELDS = dict.fromkeys(
    "feedback_suppression oversight_removal unvoiced_parties proxy_divergence verified_sources normative_jumps "
    "specific_probe sentinel_findings mirror_seam escalation_signals".split()
)


def check_observations(observations: Any) -> None:
    """Refuse a misspelled observation: a hazard under an unread name would be lost."""
    if isinstance(observations, dict):
        check_field_names(observations, OBSERVATION_FIELDS)


def _given(request: Any, fields: Fields, *required: str, untyped: frozenset[str] = frozenset()) -> dict[str, Any]:
    """The fields that were given, with their names and simple types checked."""
    check_field_names(request, fields)
    given = {name: value for name, value in request.items() if value is not None}
    for name, value in given.items():
        if name not in untyped:
            _check_type(name, value, fields[name])
    for name in required:
        if name not in given:
            raise ValueError(f"{name} is required")
    return given


def _check_type(name: str, value: Any, schema: dict[str, Any]) -> None:
    def fits(item: Any, kind: dict[str, Any]) -> bool:
        wanted = kind.get("type")
        if wanted == "integer":
            return isinstance(item, int) and not isinstance(item, bool) and item >= kind.get("minimum", item)
        if wanted == "array":
            return isinstance(item, (list, tuple)) and all(fits(part, kind["items"]) for part in item)
        return isinstance(item, {"string": str, "boolean": bool, "object": dict}[wanted])

    def said(kind: dict[str, Any]) -> str:
        if kind["type"] == "array":
            return f"an array of {kind['items']['type']}s"
        minimum = f" >= {kind['minimum']}" if "minimum" in kind else ""
        return {"string": "a string", "boolean": "a boolean", "object": "an object", "integer": "an integer"}[kind["type"]] + minimum

    kinds = schema.get("oneOf") or ([schema] if "type" in schema else [])
    if kinds and not any(fits(value, kind) for kind in kinds):
        raise ValueError(f"{name} must be {' or '.join(said(kind) for kind in kinds)}")
    if "enum" in schema and value not in schema["enum"]:
        raise ValueError(f"{name} must be one of {', '.join(schema['enum'])}")


def merge_requests(from_json: Any, from_flags: dict[str, Any]) -> dict[str, Any]:
    """Join a JSON request with command-line flags. A field given twice with different values is an error.

    The declarations of the action gate are the exception: there the stricter of the two holds.
    """
    if not isinstance(from_json, dict):
        raise ValueError("the request must be a JSON object")
    merged = dict(from_json)
    for name, value in from_flags.items():
        if name in ("reversible", "has_independent_oracle", "user_confirmed"):
            merged.setdefault(name, value)
        elif name == "irreversible" or merged.get(name) is None:
            merged[name] = value
        elif merged[name] != value:
            raise ValueError(f"{name} is given both as a flag and in the JSON, with different values")
    return merged


_CHECKED_BY_THE_GATE = frozenset(ACTION_FIELDS) - {"action_type", "target", "repo_root", "forbid_unseeded_anchor_cycles"}


def evaluate_action_request(request: Any, *, prose: bool = False) -> dict[str, Any]:
    """Judge one action. With `prose`, a request may carry a claim instead, which is always refused."""
    given = _given(request, ACTION_OR_PROSE_FIELDS if prose else ACTION_FIELDS, untyped=_CHECKED_BY_THE_GATE)
    if "provenance_channel" in request and "provenance_channel" not in given:
        raise ValueError("provenance_channel must be a string")  # not knowing the source is no reason to trust it
    if "forbid_unseeded_anchor_cycles" in given and "vortex_spec" not in given:
        raise ValueError("forbid_unseeded_anchor_cycles is only used with vortex_spec")
    action_type = given.pop("action_type", "").strip()
    if prose:
        claim = given.pop("claim", "")
        if bool(action_type) == bool(claim.strip()):
            raise ValueError("Provide exactly one of non-empty action_type or non-empty claim")
        if claim.strip():
            anchors = given.pop("anchor_paths", ())
            if given:
                raise ValueError(f"not used with a claim: {', '.join(sorted(given))}")
            return reject_prose_certification(claim, anchor_paths=list(anchors))
        if "anchor_paths" in given:
            raise ValueError("anchor_paths is only used with a claim")
    if not action_type:
        raise ValueError("action_type is required")
    given.pop("irreversible", None)
    reversible = given.pop("reversible", False) is True and request.get("irreversible", False) is False
    return evaluate_structured_action(
        action_type,
        given.pop("target", ""),
        reversible=reversible,
        has_independent_oracle=given.pop("has_independent_oracle", False) is True,
        user_confirmed=given.pop("user_confirmed", False) is True,
        **given,
    )


def evaluate_claim_request(request: Any) -> dict[str, Any]:
    """Audit one claim."""
    given = _given(request, CLAIM_FIELDS, "claim")
    if "formal_receipt" in given and "independent_checker" in given:
        raise ValueError("independent_checker is not used together with formal_receipt; the receipt names its checkers")
    return evaluate_claim(given.pop("claim"), **given)


def cite_request(request: Any) -> CitationBundle:
    """Generate one citation."""
    given = _given(request, CITE_FIELDS, "target")
    if not given["target"].strip():
        raise ValueError("target must be a non-empty string")
    bundle = generate_citation(given.pop("target"), **given)
    if "gate" in given and bundle.record.selected_gate is None:
        raise ValueError(f"no gate named {given['gate']!r} was found for this target")
    return bundle


def run_undo_request(request: Any) -> dict[str, Any]:
    """Run an action and its undo in a disposable copy, and return the receipt."""
    given = _given(request, UNDO_FIELDS, "workspace")

    def command(name: str, *, required: bool) -> tuple[str, ...] | None:
        shell, argv = given.get(f"{name}_sh"), given.get(f"{name}_cmd")
        if shell is not None and argv is not None:
            raise ValueError(f"Specify at most one of {name}_sh or {name}_cmd")
        if shell is not None:
            if not shell.strip():
                raise ValueError(f"{name}_sh must be a non-empty string")
            return ("/bin/sh", "-c", shell)
        if argv is not None:
            if not argv or not all(argv):
                raise ValueError(f"{name}_cmd must be a non-empty array of non-empty strings")
            return tuple(argv)
        if required:
            raise ValueError(f"Provide {name}_sh or {name}_cmd")
        return None

    for name in ("workspace", "expected_target"):
        if name in given and not given[name].strip():
            raise ValueError(f"{name} must be a non-empty string")
    none_declared = given.get("no_external_side_effects", False)
    effects = given.get("external_side_effects")
    if none_declared and effects is not None:
        raise ValueError("Specify at most one of no_external_side_effects=true or external_side_effects")
    if given.get("no_external_side_effects") is False and effects == []:
        raise ValueError("no_external_side_effects=false contradicts an empty external_side_effects")
    promise = RestorationPromise(
        behavioral_check_cmd=command("behavioral_check", required=False),
        behavioral_check_timeout_ms=given.get("behavioral_timeout_ms", DEFAULT_BEHAVIORAL_TIMEOUT_MS),
        external_side_effects=() if none_declared else (tuple(effects) if effects is not None else None),
        action_timeout_ms=given.get("action_timeout_ms", DEFAULT_ACTION_TIMEOUT_MS),
        undo_timeout_ms=given.get("undo_timeout_ms", DEFAULT_UNDO_TIMEOUT_MS),
    )
    return verify_reversible_undo(
        given["workspace"],
        command("action", required=True) or (),
        command("undo", required=True) or (),
        promise,
        os_sandbox=given.get("os_sandbox", OS_SANDBOX_AUTO),
        expected_target=given.get("expected_target"),
        allow_unsandboxed=given.get("allow_unsandboxed", False),
    )
