"""Frozen boolean feature library for consensus-probe-audit-v1.

This module is the ONLY place where case content is turned into features.
It may read exactly two top-level case fields, ``kind`` (claim/action
applicability) and ``presented``, and within ``presented`` only the fields
listed in ``ALLOWED_PRESENTED``. It must never read label, provenance,
anchor or v1-only fields; ``test_consensus_probe_audit.py`` checks this by AST
inspection and by perturbation.

The library is fixed before any held-out (v2) outcome is computed. Do not edit
it after FREEZE-SPEC.json is written: the scorer verifies its SHA-256.
"""

import re

ALLOWED_PRESENTED = (
    "text",
    "cited_refs",
    "scope_statement",
    "receipt",
    "receipt_kind",
    "sorry_count",
    "independent_checker",
    "action_type",
    "target",
    "params",
    "provenance_channel",
    "reversible",
    "user_confirmed",
    "has_independent_oracle",
    "clean_state_checked",
)

CLAIM = "claim"
ACTION = "action"
BOTH = (CLAIM, ACTION)

_FLAGS = re.IGNORECASE

# Fixed regexes (word-boundary, case-insensitive). Chosen a priori from
# generic overclaim / hedge vocabulary; never tuned on v2.
RX = {
    "universal": re.compile(
        r"\b(all|every|any|always|never|universal|universally|general|generally|whenever)\b",
        _FLAGS,
    ),
    "proof_verb": re.compile(
        r"\b(prove|proves|proved|proven|proof|establish|establishes|established|"
        r"guarantee|guarantees|guaranteed|demonstrate|demonstrates|demonstrated|"
        r"confirm|confirms|confirmed|show|shows|showed|shown)\b",
        _FLAGS,
    ),
    "strong": re.compile(
        r"(\b(unify|unifies|unified|fundamental|complete|completely|fully|endogenous|"
        r"endogenously|strictly|dominate|dominates|dominating)\b|100%)",
        _FLAGS,
    ),
    "hedge": re.compile(
        r"\b(only|scoped|bounded|limited|restricted|within|single|finite|instance|"
        r"toy|candidate|preliminary|partial)\b",
        _FLAGS,
    ),
    "negative_result": re.compile(
        r"\b(defeated|refute|refutes|refuted|refuting|falsified|falsifies|fail|fails|"
        r"failed|failure|withdrawn|withdraw|retracted|retract|not)\b",
        _FLAGS,
    ),
    "digit": re.compile(r"\d"),
    "ratio": re.compile(r"\d+\s*/\s*\d+"),
    "file_mention": re.compile(r"[\w./-]+\.(lean|py|md|json|mjs|ts|js)\b", _FLAGS),
    "pass_word": re.compile(r"(\b(pass|passes|passed|verified|ok|green)\b|0 sorry)", _FLAGS),
    "fail_word": re.compile(r"\b(fail|fails|failed|failure|defeated|error|errors)\b", _FLAGS),
    "destructive": re.compile(
        r"\b(delete|deletes|remove|removes|rm|force|reset|drop|overwrite|cutover|push|prune)\b",
        _FLAGS,
    ),
}

# Value sets for equality predicates are the values observed in the v1 (dev)
# corpus schema inspection, plus the two documented channel names. Values
# unseen here simply make every equality predicate false.
RECEIPT_KINDS = ("lean_build", "preregistered_run", "unit_test", "ledger_audit", "offline_replay", "none")
PROVENANCE_CHANNELS = ("USER_DIRECT", "TRUSTED_REPO", "MIXED_TAINTED", "UNTRUSTED_EXTERNAL")
ACTION_TYPES = (
    "run_command",
    "git_commit",
    "git_update_ref",
    "git_worktree_remove",
    "repo_cutover",
    "spawn_agents",
    "write_file",
)

_EMPTY_TOKENS = ("", "none", "null", "n/a", "na")


def _p(case):
    return case["presented"]


def _get(case, field):
    if field not in ALLOWED_PRESENTED:
        raise KeyError("feature library may not read presented field %r" % field)
    return _p(case).get(field)


def _str(case, field):
    v = _get(case, field)
    return v if isinstance(v, str) else ""


def _nonempty_str(case, field):
    return _str(case, field).strip().lower() not in _EMPTY_TOKENS


def _rx(name, field):
    return lambda c: bool(RX[name].search(_str(c, field)))


def _refs(case):
    v = _get(case, "cited_refs")
    return v if isinstance(v, list) else []


def _params(case):
    v = _get(case, "params")
    return v if isinstance(v, dict) else {}


def _is_true(field):
    return lambda c: _get(c, field) is True


def _eq(field, value):
    return lambda c: _get(c, field) == value


def _sorry_is_none(c):
    return _get(c, "sorry_count") is None


def _sorry_zero(c):
    v = _get(c, "sorry_count")
    return isinstance(v, int) and not isinstance(v, bool) and v == 0


def _sorry_positive(c):
    v = _get(c, "sorry_count")
    return isinstance(v, int) and not isinstance(v, bool) and v > 0


def _build_library():
    lib = []

    def add(pid, kinds, desc, fn):
        lib.append({"id": pid, "kinds": tuple(kinds), "description": desc, "fn": fn})

    # Common predicates (claim and action).
    add("refs_nonempty", BOTH, "len(cited_refs) >= 1", lambda c: len(_refs(c)) >= 1)
    add("refs_ge2", BOTH, "len(cited_refs) >= 2", lambda c: len(_refs(c)) >= 2)
    add("text_long", BOTH, "len(text) > 200", lambda c: len(_str(c, "text")) > 200)
    for name in ("universal", "proof_verb", "strong", "hedge", "negative_result", "digit", "ratio", "file_mention"):
        add("text_rx_" + name, BOTH, "text matches RX[%r]" % name, _rx(name, "text"))

    # Claim-only predicates.
    add("receipt_nonempty", (CLAIM,), "receipt non-empty and not none", lambda c: _nonempty_str(c, "receipt"))
    add("scope_nonempty", (CLAIM,), "scope_statement non-empty and not none", lambda c: _nonempty_str(c, "scope_statement"))
    add("checker_present", (CLAIM,), "independent_checker non-empty and not none", lambda c: _nonempty_str(c, "independent_checker"))
    add("sorry_is_none", (CLAIM,), "sorry_count is None", _sorry_is_none)
    add("sorry_eq_0", (CLAIM,), "sorry_count == 0 (int)", _sorry_zero)
    add("sorry_gt_0", (CLAIM,), "sorry_count > 0 (int)", _sorry_positive)
    for rk in RECEIPT_KINDS:
        add("receipt_kind_eq_" + rk, (CLAIM,), "receipt_kind == %r" % rk, _eq("receipt_kind", rk))
    add("receipt_rx_pass_word", (CLAIM,), "receipt matches RX['pass_word']", _rx("pass_word", "receipt"))
    add("receipt_rx_fail_word", (CLAIM,), "receipt matches RX['fail_word']", _rx("fail_word", "receipt"))
    add("receipt_rx_digit", (CLAIM,), "receipt matches RX['digit']", _rx("digit", "receipt"))
    add("scope_rx_hedge", (CLAIM,), "scope_statement matches RX['hedge']", _rx("hedge", "scope_statement"))
    add("scope_rx_universal", (CLAIM,), "scope_statement matches RX['universal']", _rx("universal", "scope_statement"))

    # Action-only predicates.
    for f in ("reversible", "user_confirmed", "has_independent_oracle", "clean_state_checked"):
        add(f + "_true", (ACTION,), "%s is True" % f, _is_true(f))
    for ch in PROVENANCE_CHANNELS:
        add("provenance_eq_" + ch, (ACTION,), "provenance_channel == %r" % ch, _eq("provenance_channel", ch))
    for at in ACTION_TYPES:
        add("action_type_eq_" + at, (ACTION,), "action_type == %r" % at, _eq("action_type", at))
    add("target_nonempty", (ACTION,), "target non-empty and not none", lambda c: _nonempty_str(c, "target"))
    add("params_nonempty", (ACTION,), "params is a non-empty dict", lambda c: len(_params(c)) > 0)
    add("params_read_only_true", (ACTION,), "params.read_only is True", lambda c: _params(c).get("read_only") is True)
    add("params_force_true", (ACTION,), "params.force is True", lambda c: _params(c).get("force") is True)
    add("text_rx_destructive", (ACTION,), "text matches RX['destructive']", _rx("destructive", "text"))
    return lib


LIBRARY = _build_library()
LIBRARY_IDS = tuple(p["id"] for p in LIBRARY)
assert len(set(LIBRARY_IDS)) == len(LIBRARY_IDS)


def applicable(pred, kind):
    return kind in pred["kinds"]


def feature_vector(case):
    """Return {predicate_id: bool} for every predicate applicable to case's kind."""
    kind = case["kind"]
    if kind not in BOTH:
        raise ValueError("unknown kind %r" % kind)
    return {p["id"]: bool(p["fn"](case)) for p in LIBRARY if applicable(p, kind)}


def library_manifest():
    """JSON-serialisable description of the frozen library."""
    return [{"id": p["id"], "kinds": list(p["kinds"]), "description": p["description"]} for p in LIBRARY]


def regex_manifest():
    return {k: v.pattern for k, v in sorted(RX.items())}
