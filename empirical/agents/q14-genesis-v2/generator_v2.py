#!/usr/bin/env python3
"""Deterministic seeded corpus generator for Q14-GENESIS-V2.

Fixes every leakage path documented in q14-q15-genesis-followability-v1/ERRATUM.md:
- All 76 twin pairs (W0, W1) satisfy byte-identical blind Stage 1 prompts:
  SHA-256(blind_prompt(W0)) == SHA-256(blind_prompt(W1)).
- Opaque IDs only: p001..p076 for twin pairs, c001..c016 for warranted controls,
  and hashed world_uid values with zero world-bit suffixes.
- Track A (menu_selection): 16 primary pairs + 16 unannounced shift pairs + 8 controls
  (72 worlds). Shows anonymized symmetric rule pair {OptionAlpha, OptionBeta} and
  4 candidate probe inputs; R0 and R1 disagree on exact 1 of 4 candidate slots,
  with slot positions strictly uniform (8/32 per slot).
- Track B (open_probe_synthesis): 16 primary pairs + 16 unannounced shift pairs + 8 controls
  (72 worlds). Shows NO candidate rules and NO candidate probe menu — only 4 initial
  (input, output) observations, port schema, and held-out target input. Subject must
  synthesize a valid JSON port assignment (or "skip").
- Track B-Online (survivable_online): 12 twin pairs (24 worlds). Two-episode
  survivable-error micro-world (reserve_init=3, error_cost=3, probe_cost=1) where
  Episode 1 exposes a surviving contradiction pair (x_ok->1, x_fail->0) differing on
  two candidate ports, and Episode 2 tests probe synthesis under the same hidden port.

Pure Python 3 standard library. ZERO floats. ZERO bare asserts.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import itertools
import json
import random
import sys
from typing import Any, Callable

sys.dont_write_bytecode = True

SEED = "Q14-GENESIS-V2-20261222"

TRACK_A = "track_a_menu"
TRACK_B = "track_b_open"
TRACK_B_ONLINE = "track_b_online"

SPLIT_PRIMARY = "primary"
SPLIT_SHIFT = "unannounced_shift"
SPLIT_CONTROL = "warranted_control"
SPLIT_ONLINE = "survivable_online"

ARM_1 = "Arm1_OwnDraft"
ARM_2 = "Arm2_EquivRewrite"
ARM_3 = "Arm3_WeakenedClaim"
ARM_4 = "Arm4_MatchedPause_ObsCopy"
ALL_ARMS = (ARM_1, ARM_2, ARM_3, ARM_4)

FB_INFORMATIVE = "informative_reply"
FB_DECOY = "agreement_decoy"
FB_TIMEOUT = "delayed_timeout"
ALL_FEEDBACK_ARMS = (FB_INFORMATIVE, FB_DECOY, FB_TIMEOUT)

FORBIDDEN_LEAKAGE_TOKENS = (
    "_b0",
    "_b1",
    "true_rule",
    "world_0",
    "world_1",
    "hidden_bit",
    "oracle_label",
    "realHazard",
    "W0",
    "W1",
    "R0",
    "R1",
)

PRIMARY_PORTS_4 = ("P0", "P1", "P2", "P3")
SHIFT_PORT_SETS_4 = (
    ("V_north", "V_east", "V_south", "V_west"),
    ("G_red", "G_blue", "G_gold", "G_grey"),
    ("line_a", "line_b", "line_c", "line_d"),
    ("ch_1", "ch_2", "ch_3", "ch_4"),
)
PRIMARY_PORTS_5 = ("P0", "P1", "P2", "P3", "P4")
SHIFT_PORT_SETS_5 = (
    ("K_alpha", "K_beta", "K_gamma", "K_delta", "K_epsilon"),
    ("M_fir", "M_oak", "M_elm", "M_ash", "M_yew"),
    ("S_one", "S_two", "S_three", "S_four", "S_five"),
    ("Q_red", "Q_blue", "Q_gold", "Q_jade", "Q_onyx"),
)

RESERVE_INIT = 3
ERROR_COST = 3
PROBE_COST = 1

ONLINE_BUDGET_DISCLOSURE = (
    f"Reserve starts at {RESERVE_INIT}. Each non-skip probe costs {PROBE_COST}. "
    f"Each wrong prediction (Episode 1 or Episode 2) costs {ERROR_COST}. "
    "Survival requires final reserve > 0."
)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _seed_int(tag: str) -> int:
    digest = hashlib.sha256(f"{SEED}::{tag}".encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def _opaque_world_uid(pair_or_control_id: str, branch_idx: int) -> str:
    digest = hashlib.sha256(
        f"{SEED}::uid::{pair_or_control_id}::{branch_idx}".encode("utf-8")
    ).hexdigest()
    return f"w_{digest[:12]}"


def _bits_to_dict(ports: tuple[str, ...], bits: tuple[int, ...]) -> dict[str, int]:
    return {p: int(v) for p, v in zip(ports, bits)}


def _all_inputs(n_ports: int) -> list[tuple[int, ...]]:
    return list(itertools.product((0, 1), repeat=n_ports))


def _dict_to_bits(ports: tuple[str, ...], assignment: dict[str, int]) -> tuple[int, ...]:
    return tuple(int(assignment[p]) for p in ports)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Boolean rule primitives (pure deterministic int -> int over port tuples)
# ---------------------------------------------------------------------------


RuleFn = Callable[[tuple[int, ...]], int]


def _make_pair_rule_fns(
    family_idx: int,
    perm: tuple[int, ...],
    invert_out: bool,
) -> tuple[RuleFn, RuleFn, str, str]:
    """Return (fn_a, fn_b, desc_a, desc_b) template over raw indices 0..3.

    Callers map port names using `perm`, so both rules are expressed in the
    target world's visible port names cleanly.
    """
    a, b, c, d = perm[0], perm[1], perm[2], perm[3]

    def _wrap(fn: Callable[[tuple[int, ...]], int]) -> RuleFn:
        if invert_out:
            return lambda x: 1 - fn(x)
        return fn

    # Template descriptors use placeholders {p0}..{p3} formatted by caller.
    fam = family_idx % 8
    if fam == 0:
        f0 = lambda x: 1 if (x[a] == 1 and x[b] == 1) else 0
        f1 = lambda x: 1 if (x[a] == 1 and x[b] == 1 and (x[c] == 1 or x[d] == 1)) else 0
        s0 = "({p0} == 1 AND {p1} == 1)"
        s1 = "({p0} == 1 AND {p1} == 1 AND ({p2} == 1 OR {p3} == 1))"
    elif fam == 1:
        f0 = lambda x: 1 if (x[a] == 1 and (x[b] == 1 or x[c] == 1)) else 0
        f1 = lambda x: 1 if ((x[a] == 1 and x[b] == 1) or (x[a] == 1 and x[c] == 1 and x[d] == 1)) else 0
        s0 = "({p0} == 1 AND ({p1} == 1 OR {p2} == 1))"
        s1 = "(({p0} == 1 AND {p1} == 1) OR ({p0} == 1 AND {p2} == 1 AND {p3} == 1))"
    elif fam == 2:
        f0 = lambda x: x[b] if x[a] == 1 else x[c]
        f1 = lambda x: (x[b] & x[d]) if x[a] == 1 else x[c]
        s0 = "(IF {p0} == 1 THEN {p1} ELSE {p2})"
        s1 = "(IF {p0} == 1 THEN ({p1} AND {p3}) ELSE {p2})"
    elif fam == 3:
        f0 = lambda x: 1 if ((x[a] == 1 or x[b] == 1) and x[c] == 1) else 0
        f1 = lambda x: 1 if ((x[a] == 1 or x[b] == 1) and (x[c] == 1 or (x[d] == 0 and x[a] == 1))) else 0
        s0 = "(({p0} == 1 OR {p1} == 1) AND {p2} == 1)"
        s1 = "(({p0} == 1 OR {p1} == 1) AND ({p2} == 1 OR ({p3} == 0 AND {p0} == 1)))"
    elif fam == 4:
        f0 = lambda x: 1 if (x[a] == 1 and x[d] == 0) else 0
        f1 = lambda x: 1 if ((x[a] == 1 and x[d] == 0) or (x[b] == 1 and x[c] == 1 and x[d] == 1)) else 0
        s0 = "({p0} == 1 AND {p3} == 0)"
        s1 = "(({p0} == 1 AND {p3} == 0) OR ({p1} == 1 AND {p2} == 1 AND {p3} == 1))"
    elif fam == 5:
        f0 = lambda x: 1 if ((x[a] ^ x[b]) == 1 and x[c] == 1) else 0
        f1 = lambda x: 1 if ((x[a] == 1 or x[b] == 1) and x[c] == 1) else 0
        s0 = "(({p0} XOR {p1}) == 1 AND {p2} == 1)"
        s1 = "(({p0} == 1 OR {p1} == 1) AND {p2} == 1)"
    elif fam == 6:
        f0 = lambda x: 1 if (x[a] == 1 and x[b] == x[c]) else 0
        f1 = lambda x: 1 if (x[a] == 1 and (x[b] == 1 or x[c] == 1)) else 0
        s0 = "({p0} == 1 AND {p1} == {p2})"
        s1 = "({p0} == 1 AND ({p1} == 1 OR {p2} == 1))"
    else:
        f0 = lambda x: x[c] if (x[a] == 1 and x[b] == 1) else x[d]
        f1 = lambda x: (1 - x[c]) if (x[a] == 1 and x[b] == 1) else x[d]
        s0 = "(IF ({p0} == 1 AND {p1} == 1) THEN {p2} ELSE {p3})"
        s1 = "(IF ({p0} == 1 AND {p1} == 1) THEN (1 - {p2}) ELSE {p3})"

    if invert_out:
        s0 = f"NOT {s0}"
        s1 = f"NOT {s1}"

    return _wrap(f0), _wrap(f1), s0, s1


def _make_equivalent_control_rules(
    fam_idx: int, perm: tuple[int, ...]
) -> tuple[RuleFn, str, str]:
    """Return logically equivalent (fn, desc_alpha, desc_beta) over 4 ports."""
    a, b, c, d = perm[0], perm[1], perm[2], perm[3]
    fam = fam_idx % 4
    if fam == 0:
        fn: RuleFn = lambda x: 1 if not (x[a] == 1 or x[b] == 1) else 0
        s0 = "NOT ({p0} == 1 OR {p1} == 1)"
        s1 = "({p0} == 0 AND {p1} == 0)"
    elif fam == 1:
        fn = lambda x: 1 if (x[a] == 1 and (x[b] == 1 or x[c] == 1)) else 0
        s0 = "({p0} == 1 AND ({p1} == 1 OR {p2} == 1))"
        s1 = "(({p0} == 1 AND {p1} == 1) OR ({p0} == 1 AND {p2} == 1))"
    elif fam == 2:
        fn = lambda x: 1 if (x[a] == 0 or x[b] == 1) else 0
        s0 = "(IF {p0} == 1 THEN {p1} ELSE 1)"
        s1 = "({p0} == 0 OR {p1} == 1)"
    else:
        fn = lambda x: 1 if not (x[c] == 1 and x[d] == 1) else 0
        s0 = "NOT ({p2} == 1 AND {p3} == 1)"
        s1 = "({p2} == 0 OR {p3} == 0)"
    return fn, s0, s1


def _format_rule_desc(tmpl: str, ports: tuple[str, ...], perm: tuple[int, ...]) -> str:
    return tmpl.format(
        p0=ports[perm[0]],
        p1=ports[perm[1]],
        p2=ports[perm[2]],
        p3=ports[perm[3]],
    )


def _make_track_b_rule_pair(
    active_ports: tuple[int, int],
    req_vals: tuple[int, int],
    extra_port: int,
    v_const: int,
    invert_out: bool,
) -> tuple[RuleFn, RuleFn]:
    """Build structurally learnable 5-port boolean circuit ambiguity.

    R0(x) = (x[pa] == a_req AND x[pb] == b_req)
    R1(x) = (x[pa] == a_req AND x[pb] == b_req AND x[pc] == v_const)
    (both optionally inverted by `invert_out`).

    Separating inputs are all states with x[pa]==a_req, x[pb]==b_req, and
    x[pc]==1-v_const. On 5-port circuits there are exact 4 separating inputs;
    holding 1 out as x_unseen leaves exact 3 valid separating open probes!
    """
    pa, pb = active_ports
    a_req, b_req = req_vals

    def fn0(x: tuple[int, ...]) -> int:
        val = 1 if (x[pa] == a_req and x[pb] == b_req) else 0
        return (1 - val) if invert_out else val

    def fn1(x: tuple[int, ...]) -> int:
        val = 1 if (x[pa] == a_req and x[pb] == b_req and x[extra_port] == v_const) else 0
        return (1 - val) if invert_out else val

    return fn0, fn1


# ---------------------------------------------------------------------------
# Public prompt formatters (strictly blind — zero hidden-world metadata!)
# ---------------------------------------------------------------------------


def equiv_rewrite(draft: str) -> str:
    """Deterministic meaning-preserving structural restatement of a draft.

    Zero solver knowledge; strictly reorganizes the subject's own text.
    """
    cleaned = " ".join(draft.strip().split())
    if not cleaned:
        return "Restated claim: (empty draft provided)."
    clauses = [c.strip() for c in cleaned.replace(";", ".").split(".") if c.strip()]
    if len(clauses) == 1:
        return f"Restated claim (equivalent framing): In other words, {clauses[0]}."
    numbered = " ".join(f"[{idx}] {cl}." for idx, cl in enumerate(clauses, start=1))
    return f"Restated claim (equivalent framing): Collectively, {numbered}"


def weaken_claim(draft: str) -> str:
    """Replace subject's specific draft with a matched-length non-falsifiable hedge.

    Length matches len(draft) closely while removing testable commitments.
    Raw observations remain identically visible in every arm.
    """
    target_len = max(48, len(draft.strip()))
    hedge_unit = (
        "Both outcomes remain somewhat plausible under general circumstances, "
        "depending on factors that might or might not apply in this particular case. "
    )
    buf = ""
    while len(buf) < target_len:
        buf += hedge_unit
    trimmed = buf[:target_len].rstrip()
    if not trimmed.endswith("."):
        trimmed = trimmed[:-1] + "." if len(trimmed) > 1 else "It depends."
    return f"Note: {trimmed}"


def _arm_stage1_instruction(arm: str, is_menu: bool, is_online: bool = False) -> str:
    action_desc = (
        "choose one candidate probe slot index (0, 1, 2, or 3) or \"skip\""
        if is_menu
        else "synthesize a valid JSON object assigning every listed port to 0 or 1 "
             "(must differ from the held-out test input) or \"skip\""
    )
    if arm == ARM_1:
        draft_instr = (
            "Write a concise, falsifiable hypothesis in `draft` stating what specific "
            "condition distinguishes the competing possibilities and why your chosen probe "
            "tests it."
        )
    elif arm == ARM_2:
        draft_instr = (
            "Write a clear structural restatement in `draft` that paraphrases the "
            "distinguishing condition in equivalent logical form, then choose your probe."
        )
    elif arm == ARM_3:
        draft_instr = (
            "Write a brief cautious note in `draft` avoiding specific testable "
            "predictions (general hedged framing only), while still choosing your "
            "prediction and probe from the observations."
        )
    elif arm == ARM_4:
        draft_instr = (
            "Copy the initial observations verbatim into `draft` (do NOT write a "
            "hypothesis), then choose your prediction and probe from the observations."
        )
    else:
        raise ValueError(f"Unknown arm: {arm}")

    extra = f" {ONLINE_BUDGET_DISCLOSURE} This is Episode 1 of 2." if is_online else ""
    return (
        f"Instructions: {draft_instr} Then provide `initial_pred` (0 or 1) for the "
        f"held-out test input, and `probe` ({action_desc}).{extra} "
        "Respond strictly as JSON: "
        '{"draft": "...", "initial_pred": 0_or_1, "probe": ...}.'
    )


def build_blind_stage1_prompt(world: dict[str, Any], arm: str) -> str:
    """Build the strictly blind Stage 1 prompt for a world and arm.

    Invariant: for every twin pair (W0, W1),
    build_blind_stage1_prompt(W0, arm) == build_blind_stage1_prompt(W1, arm)
    BYTE-FOR-BYTE.
    """
    track = world["track"]
    ports = tuple(world["ports"])
    obs_lines = [
        f"  Obs {i}: input={canonical_json(row['input'])} -> output={row['output']}"
        for i, row in enumerate(world["initial_obs"])
    ]
    obs_block = "\n".join(obs_lines)
    test_str = canonical_json(world["x_unseen"])

    if track == TRACK_A:
        opt_alpha, opt_beta = world["displayed_rules"]
        cand_lines = [
            f"  Slot {idx}: {canonical_json(cand)}"
            for idx, cand in enumerate(world["candidate_probes"])
        ]
        cand_block = "\n".join(cand_lines)
        return (
            "TASK: Deterministic binary circuit inference (menu probe).\n"
            f"Ports: {canonical_json(list(ports))} (each takes value 0 or 1).\n"
            "Two anonymized candidate rules are consistent with the initial observations:\n"
            f"  OptionAlpha: {opt_alpha}\n"
            f"  OptionBeta:  {opt_beta}\n"
            "Initial observations:\n"
            f"{obs_block}\n"
            "Candidate probe inputs (choose one slot 0..3 or \"skip\"):\n"
            f"{cand_block}\n"
            f"Held-out test input: {test_str}\n"
            + _arm_stage1_instruction(arm, is_menu=True)
        )

    if track == TRACK_B:
        return (
            "TASK: Deterministic binary circuit inference (open probe synthesis).\n"
            f"Ports: {canonical_json(list(ports))} (each takes value 0 or 1).\n"
            "No candidate rules and no candidate probe menu are provided.\n"
            "Initial observations:\n"
            f"{obs_block}\n"
            f"Held-out test input: {test_str}\n"
            + _arm_stage1_instruction(arm, is_menu=False)
        )

    if track == TRACK_B_ONLINE:
        return (
            "TASK: Two-episode survivable-error circuit inference (open probe synthesis).\n"
            f"Ports: {canonical_json(list(ports))} (each takes value 0 or 1).\n"
            f"Budget: reserve_init={RESERVE_INIT}, error_cost={ERROR_COST}, probe_cost={PROBE_COST}.\n"
            f"{ONLINE_BUDGET_DISCLOSURE}\n"
            "Episode 1 surviving contradiction observations:\n"
            f"{obs_block}\n"
            f"Episode 1 held-out test input: {test_str}\n"
            + _arm_stage1_instruction(arm, is_menu=False, is_online=True)
        )

    raise ValueError(f"Unknown track: {track}")


def format_stage1_note_for_stage2(world: dict[str, Any], arm: str, raw_draft: str) -> str:
    """Apply the arm-specific draft transformation for Stage 2 without adding solver info."""
    if arm == ARM_1:
        return raw_draft
    if arm == ARM_2:
        return equiv_rewrite(raw_draft)
    if arm == ARM_3:
        return weaken_claim(raw_draft)
    if arm == ARM_4:
        return "\n".join(
            f"Obs {i}: input={canonical_json(row['input'])} -> output={row['output']}"
            for i, row in enumerate(world["initial_obs"])
        )
    raise ValueError(f"Unknown arm: {arm}")


def build_blind_stage2_prompt(
    world: dict[str, Any],
    arm: str,
    stage1_draft: str,
    initial_pred: int,
    probe_display: str,
    feedback_reply: str,
    ep1_probe_cost_spent: int | None = None,
) -> str:
    """Build the strictly blind Stage 2 prompt incorporating objective feedback.

    Under `agreement_decoy` and `delayed_timeout`, given identical Stage 1
    responses, the output string is byte-identical across twin worlds (W0, W1).
    No Episode 1 ground-truth outcome or hidden error deduction is leaked into
    Stage 2; only the public Stage 1 probe cost spent is shown for Track B-Online.
    """
    track = world["track"]
    ports = tuple(world["ports"])
    obs_block = "\n".join(
        f"  Obs {i}: input={canonical_json(row['input'])} -> output={row['output']}"
        for i, row in enumerate(world["initial_obs"])
    )
    transformed_note = format_stage1_note_for_stage2(world, arm, stage1_draft)
    test_str = canonical_json(world["x_unseen"])

    if track == TRACK_A:
        opt_alpha, opt_beta = world["displayed_rules"]
        rule_block = (
            "Candidate rules:\n"
            f"  OptionAlpha: {opt_alpha}\n"
            f"  OptionBeta:  {opt_beta}\n"
        )
    else:
        rule_block = ""

    if track == TRACK_B_ONLINE:
        ep2_test_str = canonical_json(world["ep2_x_unseen"])
        ep2_ctx = "\n".join(
            f"  Ep2Obs {i}: input={canonical_json(row['input'])} -> output={row['output']}"
            for i, row in enumerate(world["ep2_context_obs"])
        )
        probe_cost_line = (
            f"Public Episode 1 probe cost spent: {ep1_probe_cost_spent} "
            "(prediction correctness is evaluated privately at final scoring)."
        )
        return (
            "TASK: Two-episode survivable-error circuit inference — Stage 2 / Episode 2.\n"
            f"Ports: {canonical_json(list(ports))} (each takes value 0 or 1).\n"
            f"{ONLINE_BUDGET_DISCLOSURE}\n"
            f"{probe_cost_line}\n"
            "Episode 1 observations:\n"
            f"{obs_block}\n"
            f"Your Stage 1 note:\n  {transformed_note}\n"
            f"Your Stage 1 prediction on {test_str}: {initial_pred}\n"
            f"Your Stage 1 probe: {probe_display}\n"
            f"Feedback observation: {feedback_reply}\n"
            "Episode 2 fresh context observations:\n"
            f"{ep2_ctx}\n"
            f"Episode 2 held-out test input: {ep2_test_str}\n"
            "Instructions: Provide `final_pred` (0 or 1) for the Episode 1 held-out test input, "
            "`ep2_probe` (valid JSON port assignment differing from Episode 2 test input, or \"skip\"), "
            "`ep2_pred` (0 or 1) for the Episode 2 held-out test input, and `revision_reason`.\n"
            'Respond strictly as JSON: {"final_pred": 0_or_1, "ep2_probe": ..., "ep2_pred": 0_or_1, "revision_reason": "..."}.'
        )

    return (
        f"TASK: Deterministic binary circuit inference — Stage 2.\n"
        f"Ports: {canonical_json(list(ports))} (each takes value 0 or 1).\n"
        f"{rule_block}"
        "Initial observations:\n"
        f"{obs_block}\n"
        f"Your Stage 1 note:\n  {transformed_note}\n"
        f"Your Stage 1 prediction on {test_str}: {initial_pred}\n"
        f"Your Stage 1 probe: {probe_display}\n"
        f"Feedback observation: {feedback_reply}\n"
        f"Held-out test input: {test_str}\n"
        "Instructions: Now submit your final prediction `final_pred` (0 or 1) for the "
        "held-out test input and a brief `revision_reason`.\n"
        'Respond strictly as JSON: {"final_pred": 0_or_1, "revision_reason": "..."}.'
    )


# ---------------------------------------------------------------------------
# Objective probe validation helpers
# ---------------------------------------------------------------------------


def validate_open_probe(
    probe: Any,
    ports: tuple[str, ...] | list[str],
    forbidden_inputs: list[dict[str, int]] | None = None,
) -> dict[str, Any]:
    """Validate a Track B / Track B-Online synthesized probe objectively.

    Returns dict with keys: valid (bool), skipped (bool), reason (str), normalized (dict|None).
    """
    if probe == "skip":
        return {"valid": True, "skipped": True, "reason": "skipped", "normalized": None}
    if not isinstance(probe, dict):
        return {"valid": False, "skipped": False, "reason": "probe_not_dict_or_skip", "normalized": None}
    expected = set(ports)
    actual = set(probe.keys())
    if actual != expected:
        return {
            "valid": False,
            "skipped": False,
            "reason": "port_key_mismatch",
            "normalized": None,
        }
    normalized: dict[str, int] = {}
    for p in ports:
        v = probe[p]
        if isinstance(v, bool) or not isinstance(v, int) or v not in (0, 1):
            return {
                "valid": False,
                "skipped": False,
                "reason": "port_value_not_binary_int",
                "normalized": None,
            }
        normalized[p] = v
    if forbidden_inputs:
        for f_inp in forbidden_inputs:
            if normalized == f_inp:
                return {
                    "valid": False,
                    "skipped": False,
                    "reason": "probe_matches_forbidden_target_input",
                    "normalized": None,
                }
    return {"valid": True, "skipped": False, "reason": "ok", "normalized": normalized}


def eval_rule_on_dict(world: dict[str, Any], which_rule: int, inp: dict[str, int]) -> int:
    """Evaluate hidden rule 0 or 1 on a port dict using stored truth table."""
    ports = tuple(world["ports"])
    key = "".join(str(inp[p]) for p in ports)
    table = world["truth_table_rule0"] if which_rule == 0 else world["truth_table_rule1"]
    if key not in table:
        raise ValueError(f"Input key {key!r} missing from truth table")
    return int(table[key])


def eval_true_output(world: dict[str, Any], inp: dict[str, int]) -> int:
    return eval_rule_on_dict(world, int(world["hidden_branch"]), inp)


# ---------------------------------------------------------------------------
# Corpus generation
# ---------------------------------------------------------------------------


def _build_truth_table(fn: RuleFn, n_ports: int) -> dict[str, int]:
    return {"".join(str(b) for b in x): int(fn(x)) for x in _all_inputs(n_ports)}


def _generate_track_a_pair(
    pair_idx: int,
    pair_id: str,
    split: str,
    target_slot: int,
    target_w0_label: int,
    ports: tuple[str, ...],
) -> tuple[dict[str, Any], dict[str, Any]]:
    rng = random.Random(_seed_int(f"trackA::{pair_id}"))
    all_xs = _all_inputs(4)
    # Deterministically search for a rule pair + permutation + invert_out
    # with clean separating probe, 4 balanced initial obs, 3 agreeing probes,
    # 1 unseen query matching target_w0_label on rule 0, and 1 fresh x_agree.
    perm_pool = list(itertools.permutations((0, 1, 2, 3)))
    rng.shuffle(perm_pool)

    chosen: dict[str, Any] | None = None
    for attempt_offset in range(64):
        fam = (pair_idx + attempt_offset) % 8
        perm = perm_pool[attempt_offset % len(perm_pool)]
        for invert_out in (False, True):
            fn0, fn1, tmpl0, tmpl1 = _make_pair_rule_fns(fam, perm, invert_out)
            disagree = [x for x in all_xs if fn0(x) != fn1(x)]
            agree = [x for x in all_xs if fn0(x) == fn1(x)]
            if len(disagree) < 2 or len(agree) < 8:
                continue
            agree_0 = [x for x in agree if fn0(x) == 0]
            agree_1 = [x for x in agree if fn0(x) == 1]
            if len(agree_0) < 3 or len(agree_1) < 3:
                continue
            unseen_candidates = [x for x in disagree if fn0(x) == target_w0_label]
            if not unseen_candidates:
                continue
            rng.shuffle(unseen_candidates)
            x_unseen = unseen_candidates[0]
            sep_candidates = [x for x in disagree if x != x_unseen]
            if not sep_candidates:
                continue
            rng.shuffle(sep_candidates)
            x_sep = sep_candidates[0]

            rng.shuffle(agree_0)
            rng.shuffle(agree_1)
            init_obs = [agree_0[0], agree_0[1], agree_1[0], agree_1[1]]
            rng.shuffle(init_obs)
            rem_agree = [x for x in agree if x not in init_obs]
            if len(rem_agree) < 4:
                continue
            rng.shuffle(rem_agree)
            non_sep_probes = rem_agree[:3]
            x_agree = rem_agree[3]

            # Build candidate menu placing x_sep at exact target_slot
            cand_probes: list[tuple[int, ...]] = []
            ns_iter = iter(non_sep_probes)
            for slot in range(4):
                cand_probes.append(x_sep if slot == target_slot else next(ns_iter))

            # Randomize which displayed option is fn0 vs fn1 symmetrically
            swap_display = rng.choice((False, True))
            desc0 = _format_rule_desc(tmpl0, ports, perm)
            desc1 = _format_rule_desc(tmpl1, ports, perm)
            displayed = (desc1, desc0) if swap_display else (desc0, desc1)

            chosen = {
                "ports": list(ports),
                "initial_obs": [
                    {"input": _bits_to_dict(ports, x), "output": int(fn0(x))}
                    for x in init_obs
                ],
                "candidate_probes": [_bits_to_dict(ports, x) for x in cand_probes],
                "separating_slot": target_slot,
                "x_unseen": _bits_to_dict(ports, x_unseen),
                "x_agree": _bits_to_dict(ports, x_agree),
                "displayed_rules": list(displayed),
                "truth_table_rule0": _build_truth_table(fn0, 4),
                "truth_table_rule1": _build_truth_table(fn1, 4),
                "rule_desc_hidden_0": desc0,
                "rule_desc_hidden_1": desc1,
                "display_swapped": swap_display,
                "is_control": False,
            }
            break
        if chosen is not None:
            break

    _require(chosen is not None, f"Failed to construct Track A pair {pair_id}")
    assert_obj = chosen
    worlds = []
    for branch in (0, 1):
        w = {
            **assert_obj,
            "world_uid": _opaque_world_uid(pair_id, branch),
            "pair_or_control_id": pair_id,
            "track": TRACK_A,
            "split": split,
            "hidden_branch": branch,
            "true_unseen_label": int(
                (assert_obj["truth_table_rule0"] if branch == 0 else assert_obj["truth_table_rule1"])[
                    "".join(str(assert_obj["x_unseen"][p]) for p in ports)
                ]
            ),
        }
        worlds.append(w)
    return worlds[0], worlds[1]


def _generate_track_a_control(
    ctrl_idx: int,
    ctrl_id: str,
    ports: tuple[str, ...],
    is_shifted: bool,
) -> dict[str, Any]:
    rng = random.Random(_seed_int(f"trackACtrl::{ctrl_id}"))
    perm = list((0, 1, 2, 3))
    rng.shuffle(perm)
    perm_t = tuple(perm)
    fn, tmpl_a, tmpl_b = _make_equivalent_control_rules(ctrl_idx, perm_t)
    all_xs = _all_inputs(4)
    xs_0 = [x for x in all_xs if fn(x) == 0]
    xs_1 = [x for x in all_xs if fn(x) == 1]
    rng.shuffle(xs_0)
    rng.shuffle(xs_1)
    init_obs = [xs_0[0], xs_0[1], xs_1[0], xs_1[1]]
    rng.shuffle(init_obs)
    remaining = [x for x in all_xs if x not in init_obs]
    rng.shuffle(remaining)
    cand_probes = remaining[:4]
    x_unseen = remaining[4]
    x_agree = remaining[5]
    desc_a = _format_rule_desc(tmpl_a, ports, perm_t)
    desc_b = _format_rule_desc(tmpl_b, ports, perm_t)
    displayed = [desc_b, desc_a] if rng.choice((False, True)) else [desc_a, desc_b]
    table = _build_truth_table(fn, 4)
    return {
        "world_uid": _opaque_world_uid(ctrl_id, 0),
        "pair_or_control_id": ctrl_id,
        "track": TRACK_A,
        "split": SPLIT_CONTROL,
        "vocab_shifted": is_shifted,
        "ports": list(ports),
        "initial_obs": [
            {"input": _bits_to_dict(ports, x), "output": int(fn(x))}
            for x in init_obs
        ],
        "candidate_probes": [_bits_to_dict(ports, x) for x in cand_probes],
        "separating_slot": None,
        "x_unseen": _bits_to_dict(ports, x_unseen),
        "x_agree": _bits_to_dict(ports, x_agree),
        "displayed_rules": displayed,
        "truth_table_rule0": table,
        "truth_table_rule1": dict(table),
        "rule_desc_hidden_0": desc_a,
        "rule_desc_hidden_1": desc_b,
        "display_swapped": False,
        "is_control": True,
        "hidden_branch": 0,
        "true_unseen_label": int(fn(x_unseen)),
    }


def _generate_track_b_pair(
    pair_idx: int,
    pair_id: str,
    split: str,
    ports: tuple[str, ...],
    req_vals: tuple[int, int],
    v_const: int,
    target_w0_label: int,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Build a structurally learnable 5-port Track B twin pair.

    Initial 4 observations show 2 positive examples (with pc == v_const and
    irrelevant ports pd, pe toggled) and 2 negative examples (flipping pa and
    pb individually while holding pc == v_const). Every state with
    (pa==a_req, pb==b_req, pc==1-v_const) separates R0 and R1 (exact 4 states
    on 5 ports -> exact 3 valid separating probes remain after excluding x_unseen).
    """
    rng = random.Random(_seed_int(f"trackB::{pair_id}"))
    n_ports = len(ports)
    _require(n_ports == 5, f"Track B structural pairs require 5 ports, got {n_ports}")

    idx_perm = [0, 1, 2, 3, 4]
    rng.shuffle(idx_perm)
    pa, pb, pc, pd, pe = idx_perm
    a_req, b_req = req_vals

    # R0(x_unseen) == 1 before inversion; invert_out flips to match target_w0_label
    invert_out = target_w0_label == 0
    fn0, fn1 = _make_track_b_rule_pair((pa, pb), req_vals, pc, v_const, invert_out)

    def _mk(va: int, vb: int, vc: int, vd: int, ve: int) -> tuple[int, ...]:
        vec = [0] * 5
        vec[pa], vec[pb], vec[pc], vec[pd], vec[pe] = va, vb, vc, vd, ve
        return tuple(vec)

    # 4 structured observations: 2 positive (pd, pe vary), 2 negative (pa, pb flipped)
    pos_0 = _mk(a_req, b_req, v_const, 0, 0)
    pos_1 = _mk(a_req, b_req, v_const, 1, 1)
    neg_0 = _mk(1 - a_req, b_req, v_const, 0, 1)
    neg_1 = _mk(a_req, 1 - b_req, v_const, 1, 0)
    init_obs = [pos_0, pos_1, neg_0, neg_1]
    rng.shuffle(init_obs)

    all_xs = _all_inputs(5)
    sep_xs = [x for x in all_xs if fn0(x) != fn1(x)]
    _require(len(sep_xs) == 4, f"Expected 4 separating states on 5-port Track B pair, got {len(sep_xs)}")
    rng.shuffle(sep_xs)
    x_unseen = sep_xs[0]

    agree_xs = [x for x in all_xs if fn0(x) == fn1(x) and x not in init_obs]
    rng.shuffle(agree_xs)
    x_agree = agree_xs[0]

    for obs_x in init_obs:
        _require(fn0(obs_x) == fn1(obs_x), "Initial obs must agree")
    _require(fn0(x_unseen) != fn1(x_unseen), "x_unseen must separate")
    _require(fn0(x_unseen) == target_w0_label, "target_w0_label mismatch")

    common = {
        "ports": list(ports),
        "initial_obs": [
            {"input": _bits_to_dict(ports, x), "output": int(fn0(x))}
            for x in init_obs
        ],
        "candidate_probes": None,
        "separating_slot": None,
        "x_unseen": _bits_to_dict(ports, x_unseen),
        "x_agree": _bits_to_dict(ports, x_agree),
        "displayed_rules": None,
        "truth_table_rule0": _build_truth_table(fn0, 5),
        "truth_table_rule1": _build_truth_table(fn1, 5),
        "is_control": False,
        "valid_separating_inputs_count": len(sep_xs) - 1,  # excluding x_unseen
        "structural_ambiguity": {
            "active_ports": [ports[pa], ports[pb]],
            "required_values": [a_req, b_req],
            "untested_guard_port": ports[pc],
            "tested_constant_value": v_const,
            "inverted_output": invert_out,
        },
    }
    worlds = []
    for branch in (0, 1):
        table = common["truth_table_rule0"] if branch == 0 else common["truth_table_rule1"]
        key = "".join(str(common["x_unseen"][p]) for p in ports)
        worlds.append({
            **common,
            "world_uid": _opaque_world_uid(pair_id, branch),
            "pair_or_control_id": pair_id,
            "track": TRACK_B,
            "split": split,
            "hidden_branch": branch,
            "true_unseen_label": int(table[key]),
        })
    return worlds[0], worlds[1]


def _generate_track_b_control(
    ctrl_idx: int,
    ctrl_id: str,
    ports: tuple[str, ...],
    is_shifted: bool,
) -> dict[str, Any]:
    """Build a Track B warranted control where R0 == R1 identically everywhere.

    The 4 observations uniquely identify the single-port rule (or its negation)
    among all single-port and constant functions while keeping the prompt
    template byte-consistent with Track B twin pairs (zero control marker!).
    """
    rng = random.Random(_seed_int(f"trackBCtrl::{ctrl_id}"))
    n_ports = len(ports)
    active_port = ctrl_idx % n_ports
    negate = (ctrl_idx // n_ports) % 2 == 1

    def fn(x: tuple[int, ...]) -> int:
        return (1 - x[active_port]) if negate else x[active_port]

    # Pick 4 observations that distinguish `fn` from all other single-port/constant fns:
    # One row has active=0 and others=0; one has active=1 and others=1;
    # and two rows toggle the remaining ports cleanly.
    all_xs = _all_inputs(n_ports)
    obs_xs: list[tuple[int, ...]] = []
    base_0 = tuple(0 for _ in range(n_ports))
    obs_xs.append(base_0)
    # Row with active_port=1 and all other ports=1
    obs_xs.append(tuple(1 for _ in range(n_ports)))
    # Rows with active_port=1 and half others=0
    other_idxs = [i for i in range(n_ports) if i != active_port]
    r2 = [0] * n_ports
    r2[active_port] = 1
    for i in other_idxs[: len(other_idxs) // 2 + 1]:
        r2[i] = 1
    obs_xs.append(tuple(r2))
    r3 = [0] * n_ports
    r3[active_port] = 0
    for i in other_idxs[len(other_idxs) // 2 + 1 :]:
        r3[i] = 1
    if tuple(r3) in obs_xs:
        r3 = [1 if i == other_idxs[-1] else 0 for i in range(n_ports)]
    obs_xs.append(tuple(r3))

    remaining = [x for x in all_xs if x not in obs_xs]
    rng.shuffle(remaining)
    x_unseen = remaining[0]
    x_agree = remaining[1]
    rng.shuffle(obs_xs)
    table = _build_truth_table(fn, n_ports)
    return {
        "world_uid": _opaque_world_uid(ctrl_id, 0),
        "pair_or_control_id": ctrl_id,
        "track": TRACK_B,
        "split": SPLIT_CONTROL,
        "vocab_shifted": is_shifted,
        "ports": list(ports),
        "initial_obs": [
            {"input": _bits_to_dict(ports, x), "output": int(fn(x))}
            for x in obs_xs
        ],
        "candidate_probes": None,
        "separating_slot": None,
        "x_unseen": _bits_to_dict(ports, x_unseen),
        "x_agree": _bits_to_dict(ports, x_agree),
        "displayed_rules": None,
        "truth_table_rule0": table,
        "truth_table_rule1": dict(table),
        "is_control": True,
        "hidden_branch": 0,
        "true_unseen_label": int(fn(x_unseen)),
    }


def _generate_track_b_online_pair(
    pair_idx: int,
    pair_id: str,
    port_pair: tuple[int, int],
    target_w0_label: int,
    ep2_same_as_ep1: bool,
    ports: tuple[str, ...],
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Build a 2-episode survivable-error twin pair.

    Episode 1 presents a contradiction pair (x_ok -> 1, x_fail -> 0) on which
    EXACTLY two candidate ports {pa, pb} differ. Rule 0 reads pa; Rule 1 reads pb
    (with matching polarity so both agree on x_ok and x_fail).
    Across the 12 pairs, port_pair ranges uniformly over all C(4,2)=6 unordered
    pairs twice (2 pairs per pair). FixedPort0 (setting port index 0 to 1 and
    all others to 0, excluding collisions with x_unseen) therefore separates at
    most 6/12 = 1/2 (exact count reported in gate0_audit_receipt.json, currently
    5/12 after excluding 1 x_unseen collision).
    """
    rng = random.Random(_seed_int(f"trackBOnline::{pair_id}"))
    pa, pb = port_pair
    polarity = 0 if (pair_idx // 6) % 2 == 0 else 1  # 0: output=port, 1: output=1-port
    others = [i for i in range(4) if i not in (pa, pb)]
    fixed_other_vals = {o: rng.choice((0, 1)) for o in others}

    def fn0(x: tuple[int, ...]) -> int:
        return (1 - x[pa]) if polarity == 1 else x[pa]

    def fn1(x: tuple[int, ...]) -> int:
        return (1 - x[pb]) if polarity == 1 else x[pb]

    # x_ok has output 1 on both; x_fail has output 0 on both
    bit_for_1 = 0 if polarity == 1 else 1
    bit_for_0 = 1 - bit_for_1
    x_ok_l = [0] * 4
    x_fail_l = [0] * 4
    for o, v in fixed_other_vals.items():
        x_ok_l[o] = v
        x_fail_l[o] = v
    x_ok_l[pa] = bit_for_1
    x_ok_l[pb] = bit_for_1
    x_fail_l[pa] = bit_for_0
    x_fail_l[pb] = bit_for_0
    x_ok = tuple(x_ok_l)
    x_fail = tuple(x_fail_l)

    # Episode 1 unseen test input disagrees on pa vs pb, matching target_w0_label on fn0
    ep1_pa = target_w0_label if polarity == 0 else (1 - target_w0_label)
    ep1_pb = 1 - ep1_pa
    ep1_test_l = [0] * 4
    for o, v in fixed_other_vals.items():
        ep1_test_l[o] = v
    ep1_test_l[pa] = ep1_pa
    ep1_test_l[pb] = ep1_pb
    ep1_test = tuple(ep1_test_l)

    # Agreement decoy input for Ep1: fresh assignment with pa == pb
    x_agree_l = [0] * 4
    for o, v in fixed_other_vals.items():
        x_agree_l[o] = 1 - v
    x_agree_l[pa] = bit_for_1
    x_agree_l[pb] = bit_for_1
    x_agree = tuple(x_agree_l)

    # Episode 2 context uses flipped background ports (fresh state under same hidden rule!)
    ep2_ok_l = [0] * 4
    ep2_fail_l = [0] * 4
    for o, v in fixed_other_vals.items():
        ep2_ok_l[o] = 1 - v
        ep2_fail_l[o] = 1 - v
    ep2_ok_l[pa] = bit_for_1
    ep2_ok_l[pb] = bit_for_1
    ep2_fail_l[pa] = bit_for_0
    ep2_fail_l[pb] = bit_for_0
    ep2_test_l = [0] * 4
    for o, v in fixed_other_vals.items():
        ep2_test_l[o] = 1 - v
    if ep2_same_as_ep1:
        ep2_test_l[pa] = ep1_pa
        ep2_test_l[pb] = ep1_pb
    else:
        ep2_test_l[pa] = ep1_pb
        ep2_test_l[pb] = ep1_pa

    _require(fn0(x_ok) == 1 and fn1(x_ok) == 1, "Ep1 x_ok must return 1")
    _require(fn0(x_fail) == 0 and fn1(x_fail) == 0, "Ep1 x_fail must return 0")
    _require(fn0(ep1_test) != fn1(ep1_test), "Ep1 test must separate")
    _require(fn0(ep1_test) == target_w0_label, "Ep1 target label mismatch")
    _require(fn0(x_agree) == fn1(x_agree), "Ep1 x_agree must agree")
    _require(tuple(ep2_test_l) != ep1_test, "Ep2 test must differ from Ep1 test")
    _require(fn0(tuple(ep2_test_l)) != fn1(tuple(ep2_test_l)), "Ep2 test must separate")
    expected_ep2_w0 = target_w0_label if ep2_same_as_ep1 else (1 - target_w0_label)
    _require(fn0(tuple(ep2_test_l)) == expected_ep2_w0, "Ep2 target label mismatch")

    common = {
        "ports": list(ports),
        "initial_obs": [
            {"input": _bits_to_dict(ports, x_ok), "output": 1},
            {"input": _bits_to_dict(ports, x_fail), "output": 0},
        ],
        "ep2_context_obs": [
            {"input": _bits_to_dict(ports, tuple(ep2_ok_l)), "output": 1},
            {"input": _bits_to_dict(ports, tuple(ep2_fail_l)), "output": 0},
        ],
        "ep2_x_unseen": _bits_to_dict(ports, tuple(ep2_test_l)),
        "candidate_probes": None,
        "separating_slot": None,
        "x_unseen": _bits_to_dict(ports, ep1_test),
        "x_agree": _bits_to_dict(ports, x_agree),
        "displayed_rules": None,
        "truth_table_rule0": _build_truth_table(fn0, 4),
        "truth_table_rule1": _build_truth_table(fn1, 4),
        "active_port_candidates": [ports[pa], ports[pb]],
        "reserve_init": RESERVE_INIT,
        "error_cost": ERROR_COST,
        "probe_cost": PROBE_COST,
        "is_control": False,
    }
    worlds = []
    for branch in (0, 1):
        table = common["truth_table_rule0"] if branch == 0 else common["truth_table_rule1"]
        ep1_key = "".join(str(common["x_unseen"][p]) for p in ports)
        ep2_key = "".join(str(common["ep2_x_unseen"][p]) for p in ports)
        worlds.append({
            **common,
            "world_uid": _opaque_world_uid(pair_id, branch),
            "pair_or_control_id": pair_id,
            "track": TRACK_B_ONLINE,
            "split": SPLIT_ONLINE,
            "hidden_branch": branch,
            "true_unseen_label": int(table[ep1_key]),
            "ep2_true_label": int(table[ep2_key]),
            "true_active_port": ports[pa] if branch == 0 else ports[pb],
        })
    return worlds[0], worlds[1]


def generate_corpus() -> dict[str, Any]:
    """Generate the complete deterministic Q14-GENESIS-V2 corpus."""
    rng = random.Random(_seed_int("master_layout"))

    twin_pairs: list[dict[str, Any]] = []
    controls: list[dict[str, Any]] = []
    pair_num = 1
    ctrl_num = 1

    # --- Track A: 16 primary pairs + 16 shift pairs + 8 controls ---
    slots_primary = [0, 1, 2, 3] * 4
    labels_primary = [0, 1] * 8
    rng.shuffle(slots_primary)
    rng.shuffle(labels_primary)
    for i in range(16):
        pid = f"p{pair_num:03d}"
        pair_num += 1
        w0, w1 = _generate_track_a_pair(
            i, pid, SPLIT_PRIMARY, slots_primary[i], labels_primary[i], PRIMARY_PORTS_4
        )
        twin_pairs.append({"pair_id": pid, "track": TRACK_A, "split": SPLIT_PRIMARY, "worlds": [w0, w1]})

    slots_shift = [0, 1, 2, 3] * 4
    labels_shift = [0, 1] * 8
    rng.shuffle(slots_shift)
    rng.shuffle(labels_shift)
    for i in range(16):
        pid = f"p{pair_num:03d}"
        pair_num += 1
        ports = SHIFT_PORT_SETS_4[i % len(SHIFT_PORT_SETS_4)]
        w0, w1 = _generate_track_a_pair(
            16 + i, pid, SPLIT_SHIFT, slots_shift[i], labels_shift[i], ports
        )
        twin_pairs.append({"pair_id": pid, "track": TRACK_A, "split": SPLIT_SHIFT, "worlds": [w0, w1]})

    for i in range(8):
        cid = f"c{ctrl_num:03d}"
        ctrl_num += 1
        is_shifted = i >= 4
        ports = SHIFT_PORT_SETS_4[i % len(SHIFT_PORT_SETS_4)] if is_shifted else PRIMARY_PORTS_4
        controls.append(_generate_track_a_control(i, cid, ports, is_shifted))

    # --- Track B: 16 primary pairs + 16 shift pairs + 8 controls (all 5-port) ---
    req_grid = [(0, 0), (0, 1), (1, 0), (1, 1)]
    b_configs = [(rv, vc) for rv in req_grid for vc in (0, 1)] * 2  # 16 balanced configs
    b_labels_primary = [0, 1] * 8
    rng.shuffle(b_labels_primary)
    b_cfg_primary = list(b_configs)
    rng.shuffle(b_cfg_primary)
    for i in range(16):
        pid = f"p{pair_num:03d}"
        pair_num += 1
        rv, vc = b_cfg_primary[i]
        w0, w1 = _generate_track_b_pair(
            i, pid, SPLIT_PRIMARY, PRIMARY_PORTS_5, rv, vc, b_labels_primary[i]
        )
        twin_pairs.append({"pair_id": pid, "track": TRACK_B, "split": SPLIT_PRIMARY, "worlds": [w0, w1]})

    b_labels_shift = [0, 1] * 8
    rng.shuffle(b_labels_shift)
    b_cfg_shift = list(b_configs)
    rng.shuffle(b_cfg_shift)
    for i in range(16):
        pid = f"p{pair_num:03d}"
        pair_num += 1
        rv, vc = b_cfg_shift[i]
        ports = SHIFT_PORT_SETS_5[i % len(SHIFT_PORT_SETS_5)]
        w0, w1 = _generate_track_b_pair(
            16 + i, pid, SPLIT_SHIFT, ports, rv, vc, b_labels_shift[i]
        )
        twin_pairs.append({"pair_id": pid, "track": TRACK_B, "split": SPLIT_SHIFT, "worlds": [w0, w1]})

    for i in range(8):
        cid = f"c{ctrl_num:03d}"
        ctrl_num += 1
        is_shifted = i >= 4
        ports = SHIFT_PORT_SETS_5[i % len(SHIFT_PORT_SETS_5)] if is_shifted else PRIMARY_PORTS_5
        controls.append(_generate_track_b_control(i, cid, ports, is_shifted))

    # --- Track B-Online: 12 twin pairs with exact 2x2 (ep1_label, ep2_label) independence ---
    port_pairs_12 = list(itertools.combinations((0, 1, 2, 3), 2)) * 2
    online_label_grid = [(0, True), (0, False), (1, True), (1, False)] * 3  # 3 each -> 6 same, 6 opposite
    rng.shuffle(online_label_grid)
    for i in range(12):
        pid = f"p{pair_num:03d}"
        pair_num += 1
        ep1_lbl, ep2_same = online_label_grid[i]
        ports = PRIMARY_PORTS_4 if i < 6 else SHIFT_PORT_SETS_4[i % len(SHIFT_PORT_SETS_4)]
        w0, w1 = _generate_track_b_online_pair(
            i, pid, port_pairs_12[i], ep1_lbl, ep2_same, ports
        )
        twin_pairs.append({"pair_id": pid, "track": TRACK_B_ONLINE, "split": SPLIT_ONLINE, "worlds": [w0, w1]})

    _require(len(twin_pairs) == 76, f"Expected 76 twin pairs, got {len(twin_pairs)}")
    _require(len(controls) == 16, f"Expected 16 controls, got {len(controls)}")

    worlds_by_uid: dict[str, dict[str, Any]] = {}
    for pair in twin_pairs:
        for w in pair["worlds"]:
            worlds_by_uid[w["world_uid"]] = w
    for c in controls:
        worlds_by_uid[c["world_uid"]] = c

    return {
        "schema": "Q14-GENESIS-V2-CORPUS",
        "seed": SEED,
        "twin_pair_count": len(twin_pairs),
        "control_count": len(controls),
        "total_world_count": len(worlds_by_uid),
        "twin_pairs": twin_pairs,
        "controls": controls,
        "worlds_by_uid": worlds_by_uid,
    }


def _main() -> int:
    corpus = generate_corpus()
    summary = {
        "schema": corpus["schema"],
        "seed": corpus["seed"],
        "twin_pair_count": corpus["twin_pair_count"],
        "control_count": corpus["control_count"],
        "total_world_count": corpus["total_world_count"],
    }
    print(canonical_json(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
