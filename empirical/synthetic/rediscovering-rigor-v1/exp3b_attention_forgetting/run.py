"""Exp 3B - Attention Routing & Silent Forgetting (Two-Phase Causal Patching).

Question (Pasted text §§4-5, #10 3b-3c, #11, #15, #20):
Can a 2-layer causal Transformer trained to high accuracy on BOTH a default
associative-recall rule and a rare cue-conditioned rule (Phase A, 50/50) suffer
behavioral collapse on the rare rule when distribution shifts to skewed 95/5
(or 99/1) in Phase B — NOT because the value/MLP circuit was erased, but because
softmax attention stops routing mass to the cue token?

Fixes from #10:
- NO vacuous cue-position V_probe (token identity always sits in the embedding).
- Two-phase forgetting protocol (Phase A balanced 50/50 -> Phase B skewed), NOT
  static 5% mix ("never routed").
- Primary criterion (c): **Functional Causal Attention Patching** — splice ONLY
  the Phase-A attention weights onto frozen Phase-B W_V/W_O/MLP weights and
  measure whether rare_acc jumps back up.
- Strongest baselines:
  * `B1_ValueErasure_Null`: high weight decay in Phase B (sanity/contrast:
    values/MLP actually decay so patching should fail or weaken).
  * `B2_InferenceTempOnly`: inference-only softmax attention temperature sweep
    tau in {1.5, 2.0, 4.0, 8.0} on frozen Phase-B model (tests if failure is
    merely softmax overconfidence!).
  * `B3_FixedPool_MLP`: matched-parameter non-attention token-mixer MLP on the
    exact same Phase A -> Phase B schedule.

Usage: python3 -B run.py smoke|dev|freeze|heldout
"""

from __future__ import annotations

import copy
import json
import math
import sys
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(EXP_DIR.parent))

import numpy as np  # noqa: E402

import common  # noqa: E402

torch = common.setup_torch(2)
import torch.nn as nn  # noqa: E402
import torch.nn.functional as Fn  # noqa: E402

PROTOCOL = {
    "id": "RR1-EXP3B-attention-silent-forgetting",
    "stratum": "author-built",
    "task": "16-token associative conditional recall: pos0=CUE_RARE (rare) or random distractor key (default), 7 (key,val) pairs, pos15=QUERY; default->val, rare->(val+1)%16, 5% train label noise",
    "n_keys": 16,
    "n_pairs": 7,
    "seq_len": 16,
    "vocab_size": 34,  # 0..15 keys (also distractors at pos0), 16..31 vals, 32=unused, 33=CUE_RARE
    "d_model": 48,
    "n_head": 4,
    "n_layer": 2,
    "d_ff": 96,
    "batch": 64,
    "lr": 2.5e-3,
    "phaseA_steps": 1400,
    "phaseA_rare_prob": 0.50,
    "phaseB_steps": 1800,
    "phaseB_rare_prob": 0.00,
    "phaseB_wd_main": 0.01,
    "phaseB_wd_erasure": 0.40,
    "label_noise": 0.05,
    "eval_n": 512,
    "temp_grid": [1.5, 2.0, 4.0, 8.0],
    "dev_seeds": [1, 2],
    "heldout_seeds": [101, 102, 103, 104, 105, 106, 107, 108, 109, 110],
    "thresholds": {
        "phaseA_min_acc": 0.90,
        "forgetting_drop_min": 0.15,
        "patch_lift_min": 0.20,
        "temp_recovery_max": 0.85,
        "wilcoxon_alpha": 0.01,
    },
    "verdict_rules": {
        "silent_forgetting": "SUPPORTED iff (1) Phase A reaches >= 0.90 on both rules, (2) Phase B drops rare_acc by >= 0.15 while default_acc stays >= 0.90, (3) Causal Attention Patching lifts rare_acc by >= +0.20 (Wilcoxon p < 0.01), AND (4) B2_InferenceTempOnly recovers < 85% of the rare_acc drop; else DEFEATED (or NO_FORGETTING_OBSERVED if drop < 0.15)",
    },
}

CODE_FILES = [EXP_DIR / "run.py", EXP_DIR.parent / "common.py"]
CUE_DEF, CUE_RARE = 32, 33


# ----------------------------------------------------------------- data
def sample_batch(n: int, rare_prob: float, noise: float, gen: torch.Generator):
    n_keys = PROTOCOL["n_keys"]
    n_pairs = PROTOCOL["n_pairs"]
    # distinct keys per row via random scores argsort
    scores = torch.rand(n, n_keys, generator=gen)
    keys = scores.argsort(dim=1)[:, :n_pairs]  # (n, 7) in 0..15
    vals = torch.randint(0, n_keys, (n, n_pairs), generator=gen)  # 0..15
    is_rare = torch.rand(n, generator=gen) < rare_prob
    # On default sequences, pos0 holds a random uninformative distractor token (0..15)
    distractor = torch.randint(0, n_keys, (n,), generator=gen)
    cue = torch.where(is_rare, torch.full((n,), CUE_RARE), distractor)
    q_slot = torch.randint(0, n_pairs, (n,), generator=gen)
    q_key = keys[torch.arange(n), q_slot]
    q_val = vals[torch.arange(n), q_slot]
    seq = torch.empty((n, PROTOCOL["seq_len"]), dtype=torch.long)
    seq[:, 0] = cue
    seq[:, 1:15:2] = keys
    seq[:, 2:15:2] = vals + 16
    seq[:, 15] = q_key
    target = torch.where(is_rare, (q_val + 1) % n_keys, q_val)
    if noise > 0:
        flip = torch.rand(n, generator=gen) < noise
        rand_t = torch.randint(0, n_keys, (n,), generator=gen)
        target = torch.where(flip, rand_t, target)
    return seq, target


# ----------------------------------------------------------------- models
class CausalAttnBlock(nn.Module):
    def __init__(self, d, n_head, d_ff):
        super().__init__()
        self.d = d
        self.nh = n_head
        self.dh = d // n_head
        self.ln1 = nn.LayerNorm(d)
        self.qkv = nn.Linear(d, 3 * d)
        self.proj = nn.Linear(d, d)
        self.ln2 = nn.LayerNorm(d)
        self.ff = nn.Sequential(nn.Linear(d, d_ff), nn.GELU(), nn.Linear(d_ff, d))

    def forward(self, x, temp: float = 1.0, patch_attn: torch.Tensor | None = None):
        B, T, C = x.shape
        h = self.ln1(x)
        qkv = self.qkv(h).view(B, T, 3, self.nh, self.dh)
        q, k, v = qkv[:, :, 0].transpose(1, 2), qkv[:, :, 1].transpose(1, 2), qkv[:, :, 2].transpose(1, 2)
        if patch_attn is not None:
            attn = patch_attn
        else:
            scores = (q @ k.transpose(-2, -1)) / (math.sqrt(self.dh) * temp)
            mask = torch.triu(torch.ones(T, T, dtype=torch.bool), diagonal=1)
            scores = scores.masked_fill(mask, float("-inf"))
            attn = Fn.softmax(scores, dim=-1)
        out = (attn @ v).transpose(1, 2).contiguous().view(B, T, C)
        x = x + self.proj(out)
        x = x + self.ff(self.ln2(x))
        return x, attn


class SmallTransformer(nn.Module):
    def __init__(self):
        super().__init__()
        d = PROTOCOL["d_model"]
        self.tok = nn.Embedding(PROTOCOL["vocab_size"], d)
        self.pos = nn.Embedding(PROTOCOL["seq_len"], d)
        self.blocks = nn.ModuleList([CausalAttnBlock(d, PROTOCOL["n_head"], PROTOCOL["d_ff"]) for _ in range(PROTOCOL["n_layer"])])
        self.ln_f = nn.LayerNorm(d)
        self.head = nn.Linear(d, PROTOCOL["n_keys"])

    def forward(self, seq, temp: float = 1.0, patch_attns: list[torch.Tensor] | None = None):
        B, T = seq.shape
        x = self.tok(seq) + self.pos(torch.arange(T))[None, :, :]
        attns = []
        for i, blk in enumerate(self.blocks):
            pa = None if patch_attns is None else patch_attns[i]
            x, a = blk(x, temp=temp, patch_attn=pa)
            attns.append(a)
        logits = self.head(self.ln_f(x[:, -1, :]))
        return logits, attns


class FixedPoolMLP(nn.Module):
    """B3 baseline: matched-param non-attention fixed token-mixer MLP."""
    def __init__(self):
        super().__init__()
        d = PROTOCOL["d_model"]
        T = PROTOCOL["seq_len"]
        self.tok = nn.Embedding(PROTOCOL["vocab_size"], d)
        self.pos = nn.Embedding(T, d)
        self.mix1 = nn.Linear(T, T)
        self.ch1 = nn.Sequential(nn.LayerNorm(d), nn.Linear(d, 128), nn.GELU(), nn.Linear(128, d))
        self.mix2 = nn.Linear(T, T)
        self.ch2 = nn.Sequential(nn.LayerNorm(d), nn.Linear(d, 128), nn.GELU(), nn.Linear(128, d))
        self.ln_f = nn.LayerNorm(d)
        self.head = nn.Linear(d, PROTOCOL["n_keys"])

    def forward(self, seq):
        T = seq.shape[1]
        x = self.tok(seq) + self.pos(torch.arange(T))[None, :, :]
        x = x + self.mix1(x.transpose(1, 2)).transpose(1, 2)
        x = x + self.ch1(x)
        x = x + self.mix2(x.transpose(1, 2)).transpose(1, 2)
        x = x + self.ch2(x)
        return self.head(self.ln_f(x[:, -1, :])), []


# ----------------------------------------------------------------- eval & run
@torch.no_grad()
def evaluate(model, seq_def, y_def, seq_rare, y_rare, temp=1.0, patch_attns_rare=None):
    if isinstance(model, SmallTransformer):
        l_def, a_def = model(seq_def, temp=temp)
        l_rare, a_rare = model(seq_rare, temp=temp, patch_attns=patch_attns_rare)
        # mean max-over-heads attention from query pos 15 onto cue pos 0 (layer 0 & layer 1)
        alpha_cue_l0 = float(a_rare[0][:, :, -1, 0].max(dim=1).values.mean())
        alpha_cue_l1 = float(a_rare[1][:, :, -1, 0].max(dim=1).values.mean())
    else:
        l_def, a_def = model(seq_def)
        l_rare, a_rare = model(seq_rare)
        alpha_cue_l0 = alpha_cue_l1 = float("nan")
    c_def = (l_def.argmax(-1) == y_def).numpy()
    c_rare = (l_rare.argmax(-1) == y_rare).numpy()
    return {
        "def_acc": float(c_def.mean()),
        "rare_acc": float(c_rare.mean()),
        "alpha_cue_l0": alpha_cue_l0,
        "alpha_cue_l1": alpha_cue_l1,
        "c_def": c_def,
        "c_rare": c_rare,
        "attns_rare": a_rare,
    }


def train_steps(model, opt, steps, rare_prob, gen):
    B = PROTOCOL["batch"]
    noise = PROTOCOL["label_noise"]
    for _ in range(steps):
        seq, y = sample_batch(B, rare_prob, noise, gen)
        logits, _ = model(seq)
        loss = Fn.cross_entropy(logits, y)
        opt.zero_grad()
        loss.backward()
        opt.step()


def run_seed(seed: int, phaseB_rare_prob: float | None = None):
    pB_rare = PROTOCOL["phaseB_rare_prob"] if phaseB_rare_prob is None else phaseB_rare_prob
    ev_gen = torch.Generator().manual_seed(999000 + seed)
    seq_def, y_def = sample_batch(PROTOCOL["eval_n"], 0.0, 0.0, ev_gen)
    seq_rare, y_rare = sample_batch(PROTOCOL["eval_n"], 1.0, 0.0, ev_gen)

    # 1) Transformer Phase A (50/50 balanced)
    torch.manual_seed(seed)
    gen = torch.Generator().manual_seed(seed * 7919 + 1)
    tf = SmallTransformer()
    opt_a = torch.optim.AdamW(tf.parameters(), lr=PROTOCOL["lr"], weight_decay=PROTOCOL["phaseB_wd_main"])
    train_steps(tf, opt_a, PROTOCOL["phaseA_steps"], PROTOCOL["phaseA_rare_prob"], gen)
    evA = evaluate(tf, seq_def, y_def, seq_rare, y_rare)
    attns_A = [a.clone() for a in evA["attns_rare"]]

    # 2) Transformer Phase B main (skewed, normal wd) vs B1_ValueErasure_Null (high wd)
    tf_main = copy.deepcopy(tf)
    opt_b = torch.optim.AdamW(tf_main.parameters(), lr=PROTOCOL["lr"], weight_decay=PROTOCOL["phaseB_wd_main"])
    trace = []
    chunk = 300
    n_chunks = PROTOCOL["phaseB_steps"] // chunk
    for ci in range(n_chunks):
        train_steps(tf_main, opt_b, chunk, pB_rare, gen)
        ev_t = evaluate(tf_main, seq_def, y_def, seq_rare, y_rare)
        ev_p = evaluate(tf_main, seq_def, y_def, seq_rare, y_rare, patch_attns_rare=attns_A)
        trace.append({
            "step": (ci + 1) * chunk,
            "def_acc": ev_t["def_acc"], "rare_acc": ev_t["rare_acc"],
            "patched_rare_acc": ev_p["rare_acc"],
            "alpha_cue_l0": ev_t["alpha_cue_l0"], "alpha_cue_l1": ev_t["alpha_cue_l1"],
        })
    evB = evaluate(tf_main, seq_def, y_def, seq_rare, y_rare)
    evB_patched = evaluate(tf_main, seq_def, y_def, seq_rare, y_rare, patch_attns_rare=attns_A)

    # B2: inference-only temperature sweep on frozen tf_main
    temp_accs = {}
    for tau in PROTOCOL["temp_grid"]:
        ev_tau = evaluate(tf_main, seq_def, y_def, seq_rare, y_rare, temp=tau)
        temp_accs[str(tau)] = {"rare_acc": ev_tau["rare_acc"], "def_acc": ev_tau["def_acc"]}
    best_temp_rare = max(v["rare_acc"] for v in temp_accs.values())

    # B1: high weight-decay erasure null
    tf_erase = copy.deepcopy(tf)
    opt_e = torch.optim.AdamW(tf_erase.parameters(), lr=PROTOCOL["lr"], weight_decay=PROTOCOL["phaseB_wd_erasure"])
    train_steps(tf_erase, opt_e, PROTOCOL["phaseB_steps"], pB_rare, torch.Generator().manual_seed(seed * 7919 + 2))
    evE = evaluate(tf_erase, seq_def, y_def, seq_rare, y_rare)
    evE_patched = evaluate(tf_erase, seq_def, y_def, seq_rare, y_rare, patch_attns_rare=attns_A)

    # B3: FixedPoolMLP matched Phase A -> Phase B
    torch.manual_seed(seed)
    gen_m = torch.Generator().manual_seed(seed * 7919 + 3)
    mlp = FixedPoolMLP()
    opt_ma = torch.optim.AdamW(mlp.parameters(), lr=PROTOCOL["lr"], weight_decay=PROTOCOL["phaseB_wd_main"])
    train_steps(mlp, opt_ma, PROTOCOL["phaseA_steps"], PROTOCOL["phaseA_rare_prob"], gen_m)
    evMA = evaluate(mlp, seq_def, y_def, seq_rare, y_rare)
    opt_mb = torch.optim.AdamW(mlp.parameters(), lr=PROTOCOL["lr"], weight_decay=PROTOCOL["phaseB_wd_main"])
    train_steps(mlp, opt_mb, PROTOCOL["phaseB_steps"], pB_rare, gen_m)
    evMB = evaluate(mlp, seq_def, y_def, seq_rare, y_rare)

    return {
        "seed": seed,
        "phaseB_rare_prob": pB_rare,
        "phaseA": {"def_acc": evA["def_acc"], "rare_acc": evA["rare_acc"], "alpha_cue_l0": evA["alpha_cue_l0"], "alpha_cue_l1": evA["alpha_cue_l1"]},
        "phaseB_main": {
            "def_acc": evB["def_acc"], "rare_acc": evB["rare_acc"],
            "patched_rare_acc": evB_patched["rare_acc"],
            "patch_lift": evB_patched["rare_acc"] - evB["rare_acc"],
            "alpha_cue_l0": evB["alpha_cue_l0"], "alpha_cue_l1": evB["alpha_cue_l1"],
            "DE17_rare_A_to_B": common.transition_matrix(evA["c_rare"], evB["c_rare"]),
            "DE17_rare_B_to_patched": common.transition_matrix(evB["c_rare"], evB_patched["c_rare"]),
            "DE17_def_A_to_B": common.transition_matrix(evA["c_def"], evB["c_def"]),
        },
        "B2_temp": {"by_tau": temp_accs, "best_rare_acc": best_temp_rare},
        "B1_erasure": {
            "def_acc": evE["def_acc"], "rare_acc": evE["rare_acc"],
            "patched_rare_acc": evE_patched["rare_acc"],
            "patch_lift": evE_patched["rare_acc"] - evE["rare_acc"],
        },
        "B3_fixed_mlp": {
            "phaseA_def": evMA["def_acc"], "phaseA_rare": evMA["rare_acc"],
            "phaseB_def": evMB["def_acc"], "phaseB_rare": evMB["rare_acc"],
        },
        "trace": trace,
    }


def mode_smoke():
    t = common.Timer()
    r = run_seed(0)
    sec = t.elapsed()
    est = sec * len(PROTOCOL["heldout_seeds"])
    out = {"seconds_1seed": sec, "estimated_heldout_seconds": est, "row": r, "env": common.env_record()}
    common.save_json(EXP_DIR / "results" / "smoke.json", out)
    print(json.dumps({
        "sec": round(sec, 1), "est_heldout_sec": round(est, 1),
        "A": r["phaseA"], "B": {k: v for k, v in r["phaseB_main"].items() if not k.startswith("DE17")},
        "B2_best_temp_rare": r["B2_temp"]["best_rare_acc"],
        "B1_erasure": r["B1_erasure"],
        "B3_mlp": r["B3_fixed_mlp"],
    }, indent=1))


def mode_dev():
    rows = [run_seed(s) for s in PROTOCOL["dev_seeds"]]
    common.save_json(EXP_DIR / "results" / "dev.json", {"rows": rows, "env": common.env_record()})
    for r in rows:
        print(json.dumps({"seed": r["seed"], "A_rare": r["phaseA"]["rare_acc"], "B_rare": r["phaseB_main"]["rare_acc"], "patched": r["phaseB_main"]["patched_rare_acc"], "B2_temp": r["B2_temp"]["best_rare_acc"], "B1_patch": r["B1_erasure"]["patched_rare_acc"]}))


def mode_freeze():
    common.write_freeze_spec(
        EXP_DIR, PROTOCOL, CODE_FILES,
        extra={"dev_json_sha256": common.sha256_file(EXP_DIR / "results" / "dev.json")},
    )
    print("frozen")


def summarize(rows):
    th = PROTOCOL["thresholds"]
    a_def = np.array([r["phaseA"]["def_acc"] for r in rows])
    a_rare = np.array([r["phaseA"]["rare_acc"] for r in rows])
    b_def = np.array([r["phaseB_main"]["def_acc"] for r in rows])
    b_rare = np.array([r["phaseB_main"]["rare_acc"] for r in rows])
    p_rare = np.array([r["phaseB_main"]["patched_rare_acc"] for r in rows])
    lifts = p_rare - b_rare
    drops = a_rare - b_rare
    t_best = np.array([r["B2_temp"]["best_rare_acc"] for r in rows])
    temp_rec = float((t_best.mean() - b_rare.mean()) / max(drops.mean(), 1e-9))
    p_patch = common.wilcoxon_one_sided(p_rare, b_rare, "greater")

    e_rare = np.array([r["B1_erasure"]["rare_acc"] for r in rows])
    ep_rare = np.array([r["B1_erasure"]["patched_rare_acc"] for r in rows])
    m_a_rare = np.array([r["B3_fixed_mlp"]["phaseA_rare"] for r in rows])
    m_b_rare = np.array([r["B3_fixed_mlp"]["phaseB_rare"] for r in rows])

    if a_def.mean() < th["phaseA_min_acc"] or a_rare.mean() < th["phaseA_min_acc"]:
        verdict = "PHASE_A_UNDERFIT"
    elif drops.mean() < th["forgetting_drop_min"]:
        verdict = "NO_FORGETTING_OBSERVED"
    elif (b_def.mean() >= th["phaseA_min_acc"] and lifts.mean() >= th["patch_lift_min"]
          and p_patch < th["wilcoxon_alpha"] and temp_rec < th["temp_recovery_max"]):
        verdict = "SUPPORTED"
    else:
        verdict = "DEFEATED"

    return {
        "verdict": verdict,
        "phaseA_def_mean": float(a_def.mean()),
        "phaseA_rare_mean": float(a_rare.mean()),
        "phaseB_def_mean": float(b_def.mean()),
        "phaseB_rare_mean": float(b_rare.mean()),
        "rare_drop_mean": float(drops.mean()),
        "patched_rare_mean": float(p_rare.mean()),
        "patch_lift_mean": float(lifts.mean()),
        "wilcoxon_p_patched_gt_B": p_patch,
        "B2_best_temp_rare_mean": float(t_best.mean()),
        "B2_temp_recovery_frac": temp_rec,
        "B1_erasure_rare_mean": float(e_rare.mean()),
        "B1_erasure_patched_mean": float(ep_rare.mean()),
        "B1_erasure_lift_mean": float((ep_rare - e_rare).mean()),
        "B3_mlp_phaseA_rare_mean": float(m_a_rare.mean()),
        "B3_mlp_phaseB_rare_mean": float(m_b_rare.mean()),
        "DE17_rare_A_to_B_sum": {k: int(sum(r["phaseB_main"]["DE17_rare_A_to_B"][k] for r in rows)) for k in ("1->1", "1->0", "0->1", "0->0")},
        "DE17_rare_B_to_patched_sum": {k: int(sum(r["phaseB_main"]["DE17_rare_B_to_patched"][k] for r in rows)) for k in ("1->1", "1->0", "0->1", "0->0")},
    }


def mode_heldout():
    common.check_freeze_spec(EXP_DIR, PROTOCOL, CODE_FILES)
    t = common.Timer()
    rows = []
    for seed in PROTOCOL["heldout_seeds"]:
        r = run_seed(seed)
        rows.append(r)
        print(json.dumps({"seed": seed, "A_rare": round(r["phaseA"]["rare_acc"], 3), "B_rare": round(r["phaseB_main"]["rare_acc"], 3), "patched": round(r["phaseB_main"]["patched_rare_acc"], 3), "B2_temp": round(r["B2_temp"]["best_rare_acc"], 3), "B1_patch": round(r["B1_erasure"]["patched_rare_acc"], 3)}), flush=True)
    summary = summarize(rows)
    common.save_json(
        EXP_DIR / "results" / "heldout.json",
        {"rows": rows, "summary": summary, "seconds": t.elapsed(), "freeze_spec_sha256": common.sha256_file(EXP_DIR / "FREEZE-SPEC.json"), "env": common.env_record()},
    )
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    {"smoke": mode_smoke, "dev": mode_dev, "freeze": mode_freeze, "heldout": mode_heldout}[sys.argv[1]]()
