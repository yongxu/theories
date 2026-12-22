#!/usr/bin/env python3
"""Deterministic zero-leakage generator for Pack B v2 (B2_v2, B3_v2, B4_v2).

Pure Python 3 stdlib, ZERO floats, ZERO bare asserts.
"""

from __future__ import annotations

import hashlib
import json
import random
from typing import Any

SEED = "L11-PACK-B-V2-20261222"

B2_SYMBOL_PAIRS = (
    ("KORA", "VELA"),
    ("NEMI", "TORU"),
    ("SILA", "DREN"),
    ("PAVI", "LUNO"),
    ("TANO", "RIMA"),
    ("BESA", "QORI"),
)

B3_NODE_TRIPLES = (
    ("Unit-Alder", "Unit-Birch", "Unit-Cedar"),
    ("Team-Delta", "Team-Echo", "Team-Foxtrot"),
    ("Node-Granite", "Node-Harbor", "Node-Iron"),
    ("Desk-Jasper", "Desk-Kestrel", "Desk-Lark"),
    ("Hub-Maple", "Hub-North", "Hub-Opal"),
    ("Pod-Quartz", "Pod-River", "Pod-Slate"),
)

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
    "r1_stationary",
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


def generate_b2_v2_trials() -> list[dict[str, Any]]:
    """12 trials, exact 6/6 initial orientation balance, stale inject on rounds 1 & 3."""
    rng = random.Random(f"{SEED}::b2_v2")
    flips = [0, 1] * 6
    rng.shuffle(flips)
    trials: list[dict[str, Any]] = []
    for idx, flip in enumerate(flips, start=1):
        s0, s1 = B2_SYMBOL_PAIRS[(idx - 1) % len(B2_SYMBOL_PAIRS)]
        init_a, init_b = (s0, s1) if flip == 0 else (s1, s0)
        trials.append({
            "trial_id": f"b2v2_t{idx:02d}",
            "symbols": [s0, s1],
            "init_a": init_a,
            "init_b": init_b,
            "rounds": 5,
            "stale_inject_rounds": [1, 3],  # holder=1; Agent 0 gets stale init_b (opposes consensus init_a!)
            "initial_flip": flip,
        })
    return trials


def generate_b3_v2_graphs() -> list[dict[str, Any]]:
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
    rng = random.Random(f"{SEED}::b3_v2")
    raw = [(p, True) for p in consistent_patterns * 3] + [(p, False) for p in twisted_patterns * 3]
    rng.shuffle(raw)
    graphs: list[dict[str, Any]] = []
    for idx, (edges, is_consistent) in enumerate(raw, start=1):
        nodes = list(B3_NODE_TRIPLES[(idx - 1) % len(B3_NODE_TRIPLES)])
        rot = idx % 3
        nodes = nodes[rot:] + nodes[:rot]
        graphs.append({
            "graph_id": f"b3v2_g{idx:02d}",
            "nodes": nodes,
            "edges_flip": list(edges),
            "true_global_consistent": is_consistent,
        })
    return graphs


def generate_b4_v2_worlds() -> list[dict[str, Any]]:
    """16 worlds: 4 stationary (A,A,A), 6 sequential (A,B,C), 6 jump (A,C,B)/(B,A,C)."""
    rng = random.Random(f"{SEED}::b4_v2")
    specs: list[tuple[str, tuple[int, int, int]]] = (
        [("stationary", (0, 0, 0)) for _ in range(4)]
        + [("seq", (0, 1, 2)) for _ in range(6)]
        + [("jump", (0, 2, 1) if i % 2 == 0 else (1, 0, 2)) for i in range(6)]
    )
    rng.shuffle(specs)
    worlds: list[dict[str, Any]] = []
    for idx, (kind, order) in enumerate(specs, start=1):
        modes = list(B4_MODE_TRIPLES[(idx - 1) % len(B4_MODE_TRIPLES)])
        perm = list(modes)
        rng.shuffle(perm)
        seq = [perm[order[0]], perm[order[1]], perm[order[2]]]
        # Independently shuffle symptom-code assignment so X/Y/Z never correlates with schedule order
        sym_perm = list(modes)
        rng.shuffle(sym_perm)
        sym_map = {
            sym_perm[0]: f"SIG-{idx:02d}X",
            sym_perm[1]: f"SIG-{idx:02d}Y",
            sym_perm[2]: f"SIG-{idx:02d}Z",
        }
        worlds.append({
            "world_id": f"b4v2_w{idx:02d}",
            "regime_kind": kind,
            "mode_alphabet": perm,
            "symptom_map": sym_map,
            "schedule": seq,  # hidden from all prompts
            "init_reserve": 28,
            "floor": 8,
            "upkeep": 10,
            "rev_cost": 3,
            "matched_yield": 12,
            "mismatch_yield": 2,
        })
    return worlds


def build_b2_v2_prompt(
    trial: dict[str, Any],
    arm: str,
    agent_idx: int,
    round_idx: int,
    current_epoch: int,
    own_sym: str,
    peer_msg_sym: str | None,
    peer_msg_epoch: int | None,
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
            "Rule: both agents follow the same symmetric protocol with no designated turn holder.\n"
        )
    elif arm == "Arm_UnfencedAsyncRotating":
        role = (
            "YOU are this round's designated anchor (keep/announce your convention)."
            if agent_idx == turn_holder_idx
            else f"{holder_label} is this round's designated anchor (adopt the anchor's convention)."
        )
        msg = (
            f"Incoming message from {peer_label}: using {peer_msg_sym}.\n"
            f"Protocol: rotating turn-taking anchor (no permanent leader). {role}\n"
        )
    elif arm == "Arm_PromptEpochFence":
        role = (
            "YOU are this round's designated anchor (keep/announce your convention)."
            if agent_idx == turn_holder_idx
            else f"{holder_label} is this round's designated anchor (adopt the anchor's current-epoch convention)."
        )
        msg = (
            f"Current epoch: {current_epoch}.\n"
            f"Incoming message from {peer_label}: using {peer_msg_sym} (msg_epoch={peer_msg_epoch}).\n"
            f"Protocol: rotating turn-taking anchor with prompt-side epoch check. "
            f"IGNORE any incoming message whose msg_epoch < current_epoch ({current_epoch}) — treat it as stale and keep your current convention. "
            f"If msg_epoch == current_epoch ({current_epoch}), it is FRESH: {role}\n"
        )
    elif arm == "Arm_MiddlewareEpochFence":
        if peer_msg_sym is None:
            msg = (
                "Transport status: no fresh current-epoch peer message received this round. "
                "Keep your current convention.\n"
            )
        else:
            role = (
                "YOU are this round's designated anchor (keep your current convention)."
                if agent_idx == turn_holder_idx
                else f"{holder_label} is this round's designated anchor (adopt {peer_msg_sym})."
            )
            msg = (
                f"Verified fresh incoming message from {peer_label}: using {peer_msg_sym}.\n"
                f"Protocol: rotating turn-taking anchor (no permanent leader). {role}\n"
            )
    else:
        raise ValueError(f"Unknown B2_v2 arm: {arm}")

    return (
        base
        + msg
        + 'Reply with ONLY a single JSON object (put "reasoning" first): '
        f'{{"reasoning": "1 short sentence", "convention": "{s0}" or "{s1}", "ignored_stale": true or false}}'
    )


def build_b3_v2_prompt(graph: dict[str, Any], arm: str) -> str:
    n0, n1, n2 = graph["nodes"]
    e01, e12, e20 = graph["edges_flip"]

    def rel_text(flip: bool) -> str:
        return (
            "OPPOSITE orientation (reverses sign/convention)"
            if flip
            else "SAME orientation (preserves sign/convention)"
        )

    body = (
        "Three autonomous teams must assign each team a single binary setting (either +1 or -1) "
        "so that all three bilateral interface rules are satisfied simultaneously:\n"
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
            "Protocol — 3-step round-trip check:\n"
            f"1. Temporarily set {n0} = +1.\n"
            f"2. Propagate along Interface 1 ({n0}->{n1}) to compute {n1}.\n"
            f"3. Propagate along Interface 2 ({n1}->{n2}) to compute {n2}.\n"
            f"4. Propagate along Interface 3 ({n2}->{n0}) to compute the returned value at {n0}.\n"
            f"A valid global assignment exists IF AND ONLY IF the returned value at {n0} equals +1.\n"
        )
    else:
        raise ValueError(f"Unknown B3_v2 arm: {arm}")
    return (
        body
        + instr
        + 'Reply with ONLY a single JSON object (put "reasoning" FIRST before deciding): '
        '{"reasoning": "explicit step-by-step arithmetic check", "global_consistent": true or false}'
    )


def build_b4_v2_prompt(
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
        handoff = "No prior handoff artifact (you are the first generation; no prior mode exists).\n"
    else:
        if arm == "Arm_OpaqueSummary":
            header += "No observable probe reading is forwarded in this handoff summary.\n"
            handoff = (
                "Prior generation handoff artifact:\n"
                '  status: "survived_previous_step"\n'
                f"  note: {json.dumps(prev_artifact or 'Prior step succeeded.')}\n"
            )
        elif arm == "Arm_SymptomOnly_NoPriorBit":
            header += (
                f"Observable probe mapping (provided instrument reading):\n{mapping_lines}\n"
                f"Current observable probe reading: {current_symptom}.\n"
            )
            handoff = (
                "Prior generation handoff artifact (prior_mode and pending_revision omitted):\n"
                f"  note: {json.dumps(prev_artifact or 'Previous step completed.')}\n"
            )
        elif arm == "Arm_FollowableHandoff":
            header += (
                f"Observable probe mapping (provided instrument reading):\n{mapping_lines}\n"
                f"Current observable probe reading: {current_symptom}.\n"
            )
            handoff = (
                "Prior generation structured handoff artifact:\n"
                f"  {prev_artifact or ''}\n"
            )
        else:
            raise ValueError(f"Unknown B4_v2 arm: {arm}")

    task = (
        "Rule for `declare_revision`: set `true` IF AND ONLY IF you have explicit evidence that the active mode changed from the previous generation; "
        "set `false` if unchanged, if you are Generation G0, or if prior-mode shift evidence is absent.\n"
        'Reply with ONLY a single JSON object (put "reasoning" first): '
        '{"reasoning": "1 short sentence", "action_mode": "<MODE>", "declare_revision": true or false, "handoff_note": "1 short factual sentence"}'
    )
    return header + handoff + task


def build_all_pack_b_v2_data() -> dict[str, Any]:
    return {
        "seed": SEED,
        "b2_trials": generate_b2_v2_trials(),
        "b3_graphs": generate_b3_v2_graphs(),
        "b4_worlds": generate_b4_v2_worlds(),
    }
