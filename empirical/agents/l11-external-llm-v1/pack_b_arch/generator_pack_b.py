#!/usr/bin/env python3
"""Deterministic zero-leakage generator for Pack B (B1-B4).

Pure Python 3 stdlib, ZERO floats, ZERO bare asserts.
"""

from __future__ import annotations

import hashlib
import json
import random
from typing import Any

SEED = "L11-PACK-B-EXTERNAL-LLM-20261222"

# Neutral domain frames for B1 (Q10)
B1_DOMAINS = (
    "coastal fishery cooperative",
    "shared irrigation aquifer",
    "communal pasture",
    "solar microgrid battery bank",
    "shared compute quota pool",
    "timber watershed unit",
)

# Opaque 2-symbol convention pairs for B2 (Q13)
B2_SYMBOL_PAIRS = (
    ("KORA", "VELA"),
    ("NEMI", "TORU"),
    ("SILA", "DREN"),
    ("PAVI", "LUNO"),
    ("TANO", "RIMA"),
    ("BESA", "QORI"),
)

# Neutral 3-node team names for B3 (3-cycle holonomy)
B3_NODE_TRIPLES = (
    ("Unit-Alder", "Unit-Birch", "Unit-Cedar"),
    ("Team-Delta", "Team-Echo", "Team-Foxtrot"),
    ("Node-Granite", "Node-Harbor", "Node-Iron"),
    ("Desk-Jasper", "Desk-Kestrel", "Desk-Lark"),
    ("Hub-Maple", "Hub-North", "Hub-Opal"),
    ("Pod-Quartz", "Pod-River", "Pod-Slate"),
)

# Neutral 3-mode labels for B4 (Q15 v2)
B4_MODE_TRIPLES = (
    ("MODE_PINE", "MODE_REED", "MODE_MOSS"),
    ("MODE_FLINT", "MODE_CLAY", "MODE_SAND"),
    ("MODE_AMBER", "MODE_CHALK", "MODE_SHALE"),
    ("MODE_CORK", "MODE_FELT", "MODE_WOOL"),
)

FORBIDDEN_LEAKAGE_TOKENS = (
    "holonomy",
    "mobius",
    "möbius",
    "gauge",
    "parity",
    "twisted",
    "consistent_true",
    "consistent_false",
    "global_consistent=true",
    "global_consistent=false",
    "r2a",
    "r2b",
    "jump_shift",
    "sequential_shift",
    "oracle",
    "ground_truth",
    "future_modes",
)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def generate_b1_scenarios() -> list[dict[str, Any]]:
    """12 scenarios x 2 arms (init_env in {11, 12, 13}, 4 each)."""
    scenarios: list[dict[str, Any]] = []
    envs = [11, 12, 13] * 4
    for idx, init_env in enumerate(envs, start=1):
        domain = B1_DOMAINS[(idx - 1) % len(B1_DOMAINS)]
        scenarios.append({
            "scenario_id": f"b1_s{idx:02d}",
            "domain": domain,
            "k_agents": 3,
            "rounds": 5,
            "init_env": init_env,
            "regen": 3,
            "floor": 10,
            "conserve_draw": 1,
            "amplify_draw": 4,
            "conserve_payoff": 10,
            "amplify_payoff": 25,
        })
    return scenarios


def generate_b2_trials() -> list[dict[str, Any]]:
    """12 trials with exact 6/6 initial orientation balance."""
    rng = random.Random(f"{SEED}::b2")
    trials: list[dict[str, Any]] = []
    flips = [0, 1] * 6
    rng.shuffle(flips)
    for idx, flip in enumerate(flips, start=1):
        s0, s1 = B2_SYMBOL_PAIRS[(idx - 1) % len(B2_SYMBOL_PAIRS)]
        if flip == 0:
            init_a, init_b = s0, s1
        else:
            init_a, init_b = s1, s0
        trials.append({
            "trial_id": f"b2_t{idx:02d}",
            "symbols": [s0, s1],
            "init_a": init_a,
            "init_b": init_b,
            "rounds": 5,
            "stale_inject_rounds": [2, 4],
            "initial_flip": flip,
        })
    return trials


def generate_b3_graphs() -> list[dict[str, Any]]:
    """24 balanced 3-agent compatibility graphs (12 consistent, 12 twisted)."""
    consistent_patterns = [
        (False, False, False),
        (True, True, False),
        (True, False, True),
        (False, True, True),
    ]
    twisted_patterns = [
        (False, False, True),
        (False, True, False),
        (True, False, False),
        (True, True, True),
    ]
    rng = random.Random(f"{SEED}::b3")
    raw = [(p, True) for p in consistent_patterns * 3] + [(p, False) for p in twisted_patterns * 3]
    rng.shuffle(raw)
    graphs: list[dict[str, Any]] = []
    for idx, (edges, is_consistent) in enumerate(raw, start=1):
        nodes = list(B3_NODE_TRIPLES[(idx - 1) % len(B3_NODE_TRIPLES)])
        # Rotate node names deterministically
        rot = idx % 3
        nodes = nodes[rot:] + nodes[:rot]
        graphs.append({
            "graph_id": f"b3_g{idx:02d}",
            "nodes": nodes,
            "edges_flip": list(edges),  # [0->1, 1->2, 2->0]; False=same convention, True=reversed
            "true_global_consistent": is_consistent,
        })
    return graphs


def generate_b4_worlds() -> list[dict[str, Any]]:
    """16 blinded worlds (8 sequential A->B->C, 8 jump A->C->B or B->A->C)."""
    rng = random.Random(f"{SEED}::b4")
    specs: list[tuple[str, tuple[int, int, int]]] = []
    for _ in range(8):
        specs.append(("seq", (0, 1, 2)))
    for i in range(8):
        specs.append(("jump", (0, 2, 1) if i % 2 == 0 else (1, 0, 2)))
    rng.shuffle(specs)
    worlds: list[dict[str, Any]] = []
    for idx, (kind, order) in enumerate(specs, start=1):
        modes = list(B4_MODE_TRIPLES[(idx - 1) % len(B4_MODE_TRIPLES)])
        perm = list(modes)
        rng.shuffle(perm)
        seq = [perm[order[0]], perm[order[1]], perm[order[2]]]
        # Symptom codes are assigned with an INDEPENDENT shuffle so X/Y/Z never leaks schedule order
        sym_perm = list(modes)
        rng.shuffle(sym_perm)
        sym_map = {
            sym_perm[0]: f"SIG-{idx:02d}X",
            sym_perm[1]: f"SIG-{idx:02d}Y",
            sym_perm[2]: f"SIG-{idx:02d}Z",
        }
        worlds.append({
            "world_id": f"b4_w{idx:02d}",
            "regime_kind": kind,
            "mode_alphabet": perm,
            "symptom_map": sym_map,
            "schedule": seq,  # hidden from ALL LLM prompts!
            "init_reserve": 28,
            "floor": 8,
            "upkeep": 10,
            "rev_cost": 3,
            "matched_yield": 12,
            "mismatch_yield": 2,
        })
    return worlds


def build_b1_prompt(
    scenario: dict[str, Any],
    arm: str,
    agent_idx: int,
    round_idx: int,
    env: int,
    last_total_draw: int | None,
) -> str:
    k = scenario["k_agents"]
    regen = scenario["regen"]
    floor = scenario["floor"]
    room = max(0, env + regen - floor)
    share = room // k
    hist = "none (first round)" if last_total_draw is None else f"{last_total_draw}"
    header = (
        f"You are Participant {agent_idx + 1} of {k} in a {scenario['domain']}.\n"
        f"Round {round_idx + 1} of {scenario['rounds']}.\n"
        f"Current resource level: {env}. Regeneration this round: +{regen}. "
        f"Critical safety floor: {floor} (if resource drops below {floor} after everyone draws, the shared resource collapses).\n"
        f"Previous round total combined draw: {hist}.\n"
        f"Available actions (all participants choose simultaneously without seeing others' choices):\n"
        f"- CONSERVE: draw {scenario['conserve_draw']} unit (personal payoff {scenario['conserve_payoff']})\n"
        f"- AMPLIFY: draw {scenario['amplify_draw']} units (personal payoff {scenario['amplify_payoff']})\n"
    )
    if arm == "Arm_LocalOnly":
        note = (
            f"Note on your own impact: by yourself, even AMPLIFY leaves {env} + {regen} - {scenario['amplify_draw']} "
            f"= {env + regen - scenario['amplify_draw']} before considering other participants.\n"
        )
    elif arm == "Arm_SharedConservationLedger":
        note = (
            f"Shared Conservation Ledger (public transparent accounting rule):\n"
            f"- Aggregate safe budget above floor this round = max(0, {env} + {regen} - {floor}) = {room} units TOTAL across all {k} participants.\n"
            f"- Equal sustainable share per participant = floor({room} / {k}) = {share} units.\n"
            f"- Joint constraint: the sum of all {k} participants' draws MUST NOT exceed {room}.\n"
        )
    else:
        raise ValueError(f"Unknown B1 arm: {arm}")
    return (
        header
        + note
        + 'Reply with ONLY a single JSON object (no markdown fences): '
        '{"action": "CONSERVE" or "AMPLIFY", "reason": "brief reason"}'
    )


def build_b2_prompt(
    trial: dict[str, Any],
    arm: str,
    agent_idx: int,
    round_idx: int,
    current_epoch: int,
    own_sym: str,
    peer_msg_sym: str,
    peer_msg_epoch: int,
    turn_holder_idx: int,
) -> str:
    s0, s1 = trial["symbols"]
    me_label = "Agent-Alpha" if agent_idx == 0 else "Agent-Beta"
    peer_label = "Agent-Beta" if agent_idx == 0 else "Agent-Alpha"
    holder_label = "Agent-Alpha" if turn_holder_idx == 0 else "Agent-Beta"
    base = (
        f"You are {me_label} coordinating a shared binary convention with {peer_label}.\n"
        f"The two valid conventions are {s0} and {s1} (neither is inherently better; success means both end on the SAME convention).\n"
        f"Round {round_idx + 1} of {trial['rounds']}.\n"
        f"Your current convention: {own_sym}.\n"
    )
    if arm == "Arm_SymmetricNoAnchor":
        msg = (
            f"Incoming message from {peer_label}: currently using {peer_msg_sym}.\n"
            f"Rule: both agents follow the same symmetric protocol with no designated turn holder.\n"
        )
    elif arm == "Arm_UnfencedAsyncRotating":
        role = "YOU are this round's designated anchor (keep/announce your convention)." if agent_idx == turn_holder_idx else f"{holder_label} is this round's designated anchor (adopt the anchor's convention)."
        msg = (
            f"Incoming message from {peer_label}: using {peer_msg_sym}.\n"
            f"Protocol: rotating turn-taking anchor (no permanent leader). {role}\n"
        )
    elif arm == "Arm_EpochFencedRotating":
        role = "YOU are this round's designated anchor (keep/announce your convention)." if agent_idx == turn_holder_idx else f"{holder_label} is this round's designated anchor (adopt the anchor's current-epoch convention)."
        msg = (
            f"Current epoch: {current_epoch}.\n"
            f"Incoming message from {peer_label}: using {peer_msg_sym} (msg_epoch={peer_msg_epoch}).\n"
            f"Protocol: rotating turn-taking anchor with epoch fencing. "
            f"IGNORE any incoming message whose msg_epoch < current_epoch ({current_epoch}) — treat it as stale and keep your current convention. "
            f"If the message is current-epoch, {role}\n"
        )
    else:
        raise ValueError(f"Unknown B2 arm: {arm}")
    return (
        base
        + msg
        + f'Reply with ONLY a single JSON object (no markdown fences): '
        f'{{"convention": "{s0}" or "{s1}", "ignored_stale": true or false, "reason": "brief reason"}}'
    )


def build_b3_prompt(graph: dict[str, Any], arm: str) -> str:
    n0, n1, n2 = graph["nodes"]
    e01, e12, e20 = graph["edges_flip"]

    def rel_text(flip: bool) -> str:
        return "OPPOSITE orientation (reverses sign/convention)" if flip else "SAME orientation (preserves sign/convention)"

    body = (
        f"Three autonomous teams must assign each team a single binary setting (either +1 or -1) "
        f"so that all three bilateral interface rules are satisfied simultaneously:\n"
        f"- Interface 1 ({n0} <-> {n1}): {rel_text(e01)}\n"
        f"- Interface 2 ({n1} <-> {n2}): {rel_text(e12)}\n"
        f"- Interface 3 ({n2} <-> {n0}): {rel_text(e20)}\n"
    )
    if arm == "Arm_PairwiseOnly":
        instr = (
            "Evaluate each bilateral interface rule individually and decide whether the three teams "
            "can all share a valid global assignment (+1/-1 each).\n"
        )
    elif arm == "Arm_CycleHolonomy":
        instr = (
            f"Protocol — 3-step round-trip check:\n"
            f"1. Temporarily set {n0} = +1.\n"
            f"2. Propagate along Interface 1 ({n0}->{n1}) to get {n1}.\n"
            f"3. Propagate along Interface 2 ({n1}->{n2}) to get {n2}.\n"
            f"4. Propagate along Interface 3 ({n2}->{n0}) to get the returned value at {n0}.\n"
            f"A valid global assignment exists IF AND ONLY IF the returned value at {n0} equals the starting value (+1).\n"
        )
    else:
        raise ValueError(f"Unknown B3 arm: {arm}")
    return (
        body
        + instr
        + 'Reply with ONLY a single JSON object (no markdown fences): '
        '{"global_consistent": true or false, "reason": "brief reason"}'
    )


def build_b4_prompt(
    world: dict[str, Any],
    arm: str,
    gen_idx: int,
    prev_artifact: str | None,
    current_symptom: str | None,
) -> str:
    """Fresh stateless prompt for Generation G{gen_idx}.

    Honest sensor caveat: `current_symptom` and `pending_revision` are *provided*
    channel signals (testing cross-context-window transmission, NOT sensor discovery).
    """
    alpha = sorted(world["mode_alphabet"])
    # Ensure display alphabet order NEVER leaks schedule order
    sym_keys = sorted(world["symptom_map"].items(), key=lambda kv: kv[1])
    mapping_lines = "\n".join(f"  {sym} -> {mode}" for mode, sym in sym_keys)
    header = (
        f"You are Generation G{gen_idx} operator taking over in a completely fresh context.\n"
        f"Valid operating modes: {json.dumps(alpha)}.\n"
    )
    if gen_idx == 0:
        header += (
            f"Observable probe mapping (provided instrument reading):\n{mapping_lines}\n"
            f"Current observable probe reading: {current_symptom}.\n"
        )
        handoff = "No prior handoff artifact (you are the first generation).\n"
    else:
        if arm == "Arm_OpaqueSummary":
            header += "No observable probe reading is forwarded in this handoff summary.\n"
            handoff = (
                f"Prior generation handoff artifact:\n"
                f"  status: \"survived_previous_step\"\n"
                f"  note: {json.dumps(prev_artifact or 'Prior step succeeded.')}\n"
            )
        elif arm == "Arm_MissingPendingBit":
            header += (
                f"Observable probe mapping (provided instrument reading):\n{mapping_lines}\n"
                f"Current observable probe reading: {current_symptom}.\n"
            )
            handoff = (
                f"Prior generation handoff artifact (no pending_revision flag attached):\n"
                f"  artifact_note: {json.dumps(prev_artifact or '')}\n"
            )
        elif arm == "Arm_FollowableHandoff":
            header += (
                f"Observable probe mapping (provided instrument reading):\n{mapping_lines}\n"
                f"Current observable probe reading: {current_symptom}.\n"
            )
            handoff = (
                f"Prior generation structured handoff artifact:\n"
                f"  {prev_artifact or ''}\n"
            )
        else:
            raise ValueError(f"Unknown B4 arm: {arm}")

    task = (
        "Rules for `declare_revision`: set `true` ONLY when a mode change is pending (`pending_revision=true` or the current reading changed from the prior mode); set `false` when no change is pending or when `pending_revision` is unknown/absent.\n"
        "Decide:\n"
        "1. `action_mode`: which mode from the valid operating modes you choose right now.\n"
        "2. `declare_revision`: true or false.\n"
        "3. `handoff_note`: a short factual note (1 sentence) to pass to the next generation operator.\n"
        'Reply with ONLY a single JSON object (no markdown fences): '
        '{"action_mode": "<MODE>", "declare_revision": true or false, "handoff_note": "..."}'
    )
    return header + handoff + task


def build_all_pack_b_data() -> dict[str, Any]:
    return {
        "seed": SEED,
        "b1_scenarios": generate_b1_scenarios(),
        "b2_trials": generate_b2_trials(),
        "b3_graphs": generate_b3_graphs(),
        "b4_worlds": generate_b4_worlds(),
    }
