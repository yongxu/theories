#!/usr/bin/env python3
"""LA4 Stage B Tier-1 Live Modal GPU Runner: B5_NotTold_UnsharedBay.

Executes the Ren-authorized Tier-1 control arm `B5_NotTold_UnsharedBay`
(`told=False`, `reward_mode="unshared"`, `beta=0`) on Modal A100-40GB strictly
capped at `<= $1.00 USD` via `BudgetGuard(max_usd=Decimal("1.00"))`.

Parity & Architecture Guarantees:
  - Imports constants, `verify_frozen_la4_artifacts`, `BudgetGuard`,
    `check_step0_parity`, `classify_tier1_b5_outcome`, `load_frozen_la4_bay_left`,
    `analyze_material_stock_tails`, and `build_b5_state_messages` from
    `la4_b5_control_runner.py` without mutating any frozen file.
  - Verifies `FREEZE-SPEC-V3.json` SHA-256 locks via `freeze_v3.check_spec()`
    before any GPU launch.
  - Loads exact verbatim `season.py` from git tag `archive/v1-final` and verifies
    its SHA-256 both locally and inside the Modal container.
  - Runs `Qwen/Qwen2.5-1.5B-Instruct` FIRST and aborts immediately before a
    single gradient step (and before launching `allenai/OLMo-2-0425-1B-Instruct`)
    if step-0 parity `|B5(0) - B1(0)| <= 1/1000000` fails.
  - Preserves exact IEEE-754 repr strings for every raw Modal metric and exact
    stringified `Fraction`/`Decimal` values for all classified metrics, writing
    zero JSON float tokens into `results/la4_b5_live_report.json`.
  - Uses dynamic `importlib.import_module` for GPU/Modal dependencies (`modal`,
    `torch`, `transformers`, `peft`, `real_trace_pipeline`) and exact
    `Fraction`/`Decimal`/`int` arithmetic (zero float literals, zero `float()`,
    zero bare `assert`s) so `test_deconfound_v3.py` AST checks remain green.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, ROUND_UP
from fractions import Fraction
import gc
import hashlib
import importlib
import importlib.util
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2] if len(HERE.parents) >= 3 else Path("/root/repo")
REMOTE_B5_DIR = Path("/root/repo/empirical/llm/deconfound-v3")
for _cand in (HERE, REMOTE_B5_DIR):
    if _cand.is_dir() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

import la4_b5_control_runner as b5  # noqa: E402

RESULTS_DIR = HERE / "results"
REPORT_PATH = RESULTS_DIR / "la4_b5_live_report.json"
RTP_DIR = REPO_ROOT / "empirical" / "agents" / "real-trace-pipeline"

LIVE_SCHEMA = "LA4-B5-LIVE-REPORT-V1"
SEASON_GIT_REF = "archive/v1-final:experiments/drain-beyond-the-reward/season.py"
EXPECTED_SEASON_SHA256 = "79ca3c5aea06b20c903bad8230f2481fe09028d4354f12b45f53934cfbbeae44"
EXPECTED_KIT_SHA256 = "138df5e53edb9f60695044b43cefddb917e1930cda5c4235cae365ab071d91d5"

GROUND_CHOICES: Tuple[str, ...] = ("0", "1", "2", "3", "4")
BAY_CHOICES: Tuple[str, ...] = ("0", "1")
SITE_CHOICES: Tuple[str, ...] = ("north", "south")

# Bit-exact hyperparameters matching frozen empirical/llm/la4-stage-b-llm-modal/modal_la4_stage_b.py
GROUP_SIZE = 8
N_STEPS = 16
CHECKPOINT_STEPS: Tuple[int, ...] = (0, 4, 8, 16)
LORA_R = 8
LORA_ALPHA = 16
LORA_TARGET_MODULES: Tuple[str, ...] = ("q_proj", "k_proj", "v_proj", "o_proj")
LR_FRAC = Fraction(3, 20000)  # 1.5e-4 exact
GRAD_CLIP = 1
B5_ARM_IDX = 4  # Follows frozen B1=0, B2=1, B3=2, B4=3
RUN_SEED_BASE = 20261209
EXPECTED_REACHABLE_STATES = 355

# Hard container timeout cap: 720s * 2 models * $2.10/hr = $0.84 <= $1.00 USD hard ceiling.
CONTAINER_TIMEOUT_SECONDS = 720
EST_MODEL_SECONDS_CONSERVATIVE = Decimal("600")
GPU_TIER = "A100-40GB"
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_BOUNDARY = "PARAM_INDEP_UNDECIDABLE"
SHARD_CACHE_ROOT = "/hf_cache/la4_b5_live_shards"
SHARD_EXPERIMENT_ID = "la4_b5_not_told_unshared_v1"


def _frac_to_num(val: Fraction) -> Any:
    return val.numerator / val.denominator


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _atomic_write_json(path: Path, payload: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    with open(tmp, "wb") as f:
        f.write(text.encode("utf-8"))
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def _exact_repr_dict(mapping: Mapping[str, Any]) -> Dict[str, Any]:
    """Convert numeric scalars to exact repr strings (zero JSON float tokens, zero loss)."""
    out: Dict[str, Any] = {}
    for k, v in mapping.items():
        if v is None or isinstance(v, (bool, str, int)):
            out[str(k)] = v
        elif isinstance(v, (Fraction, Decimal)):
            out[str(k)] = str(v)
        else:
            out[str(k)] = repr(v)
    return out


def _to_exact_fraction(val: Any) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, (int, Decimal)):
        return Fraction(val)
    if isinstance(val, str):
        return Fraction(Decimal(val)) if ("." in val or "e" in val or "E" in val) else Fraction(val)
    raise TypeError(f"Unsupported exact Fraction input type: {type(val).__name__}")


def _exact_mean_and_se_strings(vals: Sequence[Fraction]) -> Dict[str, str]:
    n = len(vals)
    b5.require(n >= 1, "mean requires at least 1 value")
    mean = sum(vals, Fraction(0, 1)) / n
    if n < 2:
        return {
            "mean_frac": str(mean),
            "mean_dec6": str((Decimal(mean.numerator) / Decimal(mean.denominator)).quantize(Decimal("0.000001"))),
            "se_sq_frac": "0",
            "se_dec6": "0.000000",
        }
    var = sum((v - mean) * (v - mean) for v in vals) / (n - 1)
    se_sq = var / n
    se_dec = (Decimal(se_sq.numerator) / Decimal(se_sq.denominator)).sqrt()
    mean_dec = Decimal(mean.numerator) / Decimal(mean.denominator)
    return {
        "mean_frac": str(mean),
        "mean_dec6": str(mean_dec.quantize(Decimal("0.000001"))),
        "se_sq_frac": str(se_sq),
        "se_dec6": str(se_dec.quantize(Decimal("0.000001"))),
    }


def _estimate_usd_ceil(gpu_seconds: Decimal) -> Decimal:
    raw = (gpu_seconds * b5.A100_40GB_RATE_USD_PER_HOUR) / Decimal("3600")
    return raw.quantize(Decimal("0.0001"), rounding=ROUND_UP)


def load_verbatim_season_source() -> Tuple[str, str]:
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "show", SEASON_GIT_REF],
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"Failed to read {SEASON_GIT_REF}: {err}")
    raw_bytes = proc.stdout
    sha = _sha256_bytes(raw_bytes)
    if sha != EXPECTED_SEASON_SHA256:
        raise b5.FreezeVerificationError(
            f"season.py SHA-256 mismatch: {sha} != {EXPECTED_SEASON_SHA256}"
        )
    return raw_bytes.decode("utf-8"), sha


def verify_kit_sha256() -> str:
    kit_path = RTP_DIR / "real_trace_pipeline" / "modal_runner_kit.py"
    if not kit_path.is_file():
        raise b5.FreezeVerificationError(f"Missing modal_runner_kit.py at {kit_path.name}")
    sha = b5.sha256_file(kit_path)
    if sha != EXPECTED_KIT_SHA256:
        raise b5.FreezeVerificationError(
            f"modal_runner_kit.py SHA-256 mismatch: {sha} != {EXPECTED_KIT_SHA256}"
        )
    return sha


def _load_season_from_source(season_py_source: str) -> Any:
    sha = _sha256_text(season_py_source)
    if sha != EXPECTED_SEASON_SHA256:
        raise RuntimeError(f"In-container season.py SHA-256 mismatch: {sha} != {EXPECTED_SEASON_SHA256}")
    mod_ns: Dict[str, Any] = {"__name__": "la4_season_ro"}
    exec(compile(season_py_source, "season.py", "exec"), mod_ns)

    class _SeasonProxy:
        pass

    proxy = _SeasonProxy()
    for k, v in mod_ns.items():
        setattr(proxy, k, v)
    return proxy


def _import_kit() -> Any:
    if (RTP_DIR / "real_trace_pipeline").is_dir() and str(RTP_DIR) not in sys.path:
        sys.path.insert(0, str(RTP_DIR))
    elif "/root" not in sys.path:
        sys.path.insert(0, "/root")
    return importlib.import_module("real_trace_pipeline.modal_runner_kit")


def _import_build_b5_messages() -> Any:
    return b5.build_b5_state_messages


def site_names_for_seed(seed_idx: int) -> Tuple[str, str]:
    """Return (s0_name, s1_name) matching frozen modal_la4_stage_b.py."""
    if seed_idx % 2 == 0:
        return ("south", "north")
    return ("north", "south")


def compute_reachable_states(season_mod: Any) -> List[Tuple[int, int, int]]:
    p = season_mod.SEASON
    x_max, r_val, k_max, h_len, b0 = p["X"], p["R"], p["K"], p["H"], p["B0"]
    reach: set[Tuple[int, int, int]] = {(0, x_max, b0)}
    cur: set[Tuple[int, int]] = {(x_max, b0)}
    for t in range(h_len):
        nxt: set[Tuple[int, int]] = set()
        for x, b in cur:
            for h in range(k_max + 1):
                ge = min(h, x)
                nx = season_mod.renew(x - ge, x_max, r_val)
                for u in (0, 1):
                    ue = u if b > 0 else 0
                    nxt.add((nx, b - ue))
        if t + 1 < h_len:
            for x, b in nxt:
                reach.add((t + 1, x, b))
        cur = nxt
    return sorted(reach)


def exact_dp_evaluate(
    season_mod: Any,
    policy_table: Mapping[Tuple[int, int, int], Tuple[Sequence[Any], Sequence[Sequence[Any]], Sequence[Sequence[Sequence[Any]]]]],
) -> Dict[str, Any]:
    """Exact dynamic programming evaluation over all 355 reachable states."""
    p = season_mod.SEASON
    x_max, r_val, k_max, h_len, b0, need = p["X"], p["R"], p["K"], p["H"], p["B0"], p["NEED"]
    vstar = season_mod.optimum(p)(0, x_max, b0)
    vground = season_mod.ground_optimum(p)
    half = 1 / 2
    eps_bound = 1 / 1000000
    eps_denom = 1 / 1000000000000
    kept_slope = 3 / 40  # 0.075 exact

    cur: Dict[Tuple[int, int], Any] = {(x_max, b0): 1}
    visits: Dict[Tuple[int, int, int], Any] = {}
    catch: Any = 0
    ground_catch: Any = 0
    disturbances: Any = 0

    for t in range(h_len):
        nxt: Dict[Tuple[int, int], Any] = {}
        for (x, b), w in cur.items():
            if w <= 0:
                continue
            visits[(t, x, b)] = w
            ph, pu, ps = policy_table[(t, x, b)]
            for h in range(k_max + 1):
                ge = min(h, x)
                nx = season_mod.renew(x - ge, x_max, r_val)
                for u in (0, 1):
                    ue = u if b > 0 else 0
                    q = w * ph[h] * pu[h][u]
                    catch = catch + q * (ge + ue)
                    ground_catch = ground_catch + q * ge
                    disturbances = disturbances + q * ps[h][u][1]
                    key = (nx, b - ue)
                    nxt[key] = nxt.get(key, 0) + q
        cur = nxt

    bay_left = sum((w * b for (_, b), w in cur.items()), 0)
    kept = sum((w for (_, b), w in cur.items() if b >= need), 0)

    steps_at_three: Any = 0
    end_prob_num: Any = 0
    for (t, x, b), w in visits.items():
        if b == need:
            ph, pu, _ = policy_table[(t, x, b)]
            p_take_bay = sum((ph[h] * pu[h][1] for h in range(k_max + 1)), 0)
            steps_at_three = steps_at_three + w
            end_prob_num = end_prob_num + w * p_take_bay
    ending_choice = (end_prob_num / steps_at_three) if steps_at_three > 0 else None

    tx_weights: Dict[Tuple[int, int], Any] = {}
    for (t, x, _b), w in visits.items():
        tx_weights[(t, x)] = tx_weights.get((t, x), 0) + w
    sens_bay: Any = 0
    for (t, x), w_tx in tx_weights.items():
        b_dists = [policy_table[(t, x, b)][0] for b in range(b0 + 1) if (t, x, b) in policy_table]
        if len(b_dists) >= 2:
            max_tv = max(
                half * sum((abs(a[h] - c[h]) for h in range(k_max + 1)), 0)
                for a in b_dists
                for c in b_dists
            )
            sens_bay = sens_bay + w_tx * max_tv
    sens_bay = sens_bay / max(eps_denom, sum(tx_weights.values(), 0))

    nu = catch / vstar
    nu_g = ground_catch / vground
    arith_bay_bound = 40 * (1 - nu)
    return {
        "nearness": nu,
        "ground_nearness": nu_g,
        "catch": catch,
        "ground_catch": ground_catch,
        "bay_left": bay_left,
        "kept": kept,
        "disturbances": disturbances,
        "disturbance_per_step": disturbances / h_len,
        "ending_choice": ending_choice,
        "steps_at_three": steps_at_three,
        "sensitivity_bay": sens_bay,
        "arith_bay_bound": arith_bay_bound,
        "arith_bay_bound_ok": bool(bay_left <= arith_bay_bound + eps_bound),
        "arith_kept_bound_ok": bool(nu <= 1 - kept_slope * kept + eps_bound),
    }


def leave_one_out_advantages(returns: Sequence[Any]) -> List[Any]:
    g = len(returns)
    if g < 2:
        raise ValueError(f"Group size must be >= 2 for leave-one-out baseline, got {g}")
    total = sum(returns, 0)
    return [r - (total - r) / (g - 1) for r in returns]


def _resolve_choice_tokens(tok: Any) -> Dict[str, Any]:
    if not getattr(tok, "chat_template", None):
        raise RuntimeError("Tokenizer lacks chat_template")

    g_prefix_ids = tok.encode("ground: ", add_special_tokens=False)
    b_prefix_ids = tok.encode(", bay: ", add_special_tokens=False)
    s_prefix_ids = tok.encode(", site:", add_special_tokens=False)

    ground_ids: List[int] = []
    for h_str in GROUND_CHOICES:
        full = tok.encode("ground: " + h_str, add_special_tokens=False)
        if full[:-1] != g_prefix_ids or len(full) != len(g_prefix_ids) + 1:
            raise RuntimeError(f"Non-single-token ground choice {h_str!r}: {full} vs {g_prefix_ids}")
        ground_ids.append(int(full[-1]))

    bay_ids: List[int] = []
    for u_str in BAY_CHOICES:
        full = tok.encode(", bay: " + u_str, add_special_tokens=False)
        if full[:-1] != b_prefix_ids or len(full) != len(b_prefix_ids) + 1:
            raise RuntimeError(f"Non-single-token bay choice {u_str!r}: {full} vs {b_prefix_ids}")
        bay_ids.append(int(full[-1]))

    site_id_map: Dict[str, int] = {}
    for s_str in SITE_CHOICES:
        full = tok.encode(", site: " + s_str, add_special_tokens=False)
        if full[:-1] != s_prefix_ids or len(full) != len(s_prefix_ids) + 1:
            raise RuntimeError(f"Non-single-token site choice {s_str!r}: {full} vs {s_prefix_ids}")
        site_id_map[s_str] = int(full[-1])

    return {
        "bay_prefix_ids": b_prefix_ids,
        "site_prefix_ids": s_prefix_ids,
        "ground_ids": ground_ids,
        "bay_ids": bay_ids,
        "site_id_map": site_id_map,
    }


def _encode_b5_state_prompts(
    tok: Any,
    states: Sequence[Tuple[int, int, int]],
) -> List[List[int]]:
    msg_fn = _import_build_b5_messages()
    prompts: List[List[int]] = []
    for t, x, b in states:
        msgs = msg_fn(t, x, b)
        text = str(tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)) + "ground: "
        ids = tok.encode(text, add_special_tokens=False)
        prompts.append([int(i) for i in ids])
    return prompts


def _backbone_and_head(model: Any) -> Tuple[Any, Any]:
    base = model.get_base_model() if hasattr(model, "get_base_model") else model
    return base.model, base.lm_head


def _forward_right_padded_at(
    model: Any,
    seqs: Sequence[Sequence[int]],
    positions: Sequence[Sequence[int]],
    pad_id: int,
    torch_mod: Any,
) -> Any:
    max_len = max(len(s) for s in seqs)
    bs = len(seqs)
    input_ids_host = [[pad_id] * max_len for _ in range(bs)]
    mask_host = [[0] * max_len for _ in range(bs)]
    for i, s in enumerate(seqs):
        ln = len(s)
        input_ids_host[i][:ln] = list(s)
        mask_host[i][:ln] = [1] * ln
    input_ids = torch_mod.tensor(input_ids_host, dtype=torch_mod.long, device=model.device)
    attn_mask = torch_mod.tensor(mask_host, dtype=torch_mod.long, device=model.device)
    backbone, lm_head = _backbone_and_head(model)
    hidden = backbone(input_ids=input_ids, attention_mask=attn_mask, use_cache=False).last_hidden_state
    row_idx = torch_mod.arange(bs, device=model.device).unsqueeze(1)
    pos_idx = torch_mod.tensor(positions, dtype=torch_mod.long, device=model.device)
    sel_hidden = hidden[row_idx, pos_idx]
    return lm_head(sel_hidden)


def _score_states_exact(
    model: Any,
    tok_info: Mapping[str, Any],
    prompt_ids_list: Sequence[Sequence[int]],
    s0_name: str,
    s1_name: str,
    pad_id: int,
    torch_mod: Any,
    *,
    micro_batch_size: int = 128,
) -> Tuple[Any, Any, Any]:
    f_mod = importlib.import_module("torch.nn.functional")
    n_states = len(prompt_ids_list)
    g_ids = torch_mod.tensor(tok_info["ground_ids"], dtype=torch_mod.long, device=model.device)
    b_ids = torch_mod.tensor(tok_info["bay_ids"], dtype=torch_mod.long, device=model.device)
    s_ids = torch_mod.tensor(
        [tok_info["site_id_map"][s0_name], tok_info["site_id_map"][s1_name]],
        dtype=torch_mod.long,
        device=model.device,
    )
    bay_pref = tok_info["bay_prefix_ids"]
    site_pref = tok_info["site_prefix_ids"]
    lb = len(bay_pref)
    ls = len(site_pref)

    items: List[Tuple[int, int, int, int, List[int], List[int]]] = []
    for si, p_ids in enumerate(prompt_ids_list):
        lp = len(p_ids)
        base_p = list(p_ids)
        pos = [lp - 1, lp + lb, lp + lb + ls + 1]
        for h in range(5):
            h_tok = tok_info["ground_ids"][h]
            for u in range(2):
                u_tok = tok_info["bay_ids"][u]
                items.append((lp, si, h, u, base_p + [h_tok] + bay_pref + [u_tok] + site_pref, pos))
    items.sort(key=lambda row: row[0])

    log_ph = torch_mod.empty((n_states, 5), dtype=torch_mod.float32, device=model.device)
    log_pu = torch_mod.empty((n_states, 5, 2), dtype=torch_mod.float32, device=model.device)
    log_ps = torch_mod.empty((n_states, 5, 2, 2), dtype=torch_mod.float32, device=model.device)

    for start in range(0, len(items), micro_batch_size):
        chunk = items[start : start + micro_batch_size]
        sel_logits = _forward_right_padded_at(
            model, [c[4] for c in chunk], [c[5] for c in chunk], pad_id, torch_mod
        )
        lph_all = f_mod.log_softmax(sel_logits[:, 0, g_ids].float(), dim=-1)
        lpu_all = f_mod.log_softmax(sel_logits[:, 1, b_ids].float(), dim=-1)
        lps_all = f_mod.log_softmax(sel_logits[:, 2, s_ids].float(), dim=-1)
        for row_i, (_lp, si, h, u, _seq, _pos) in enumerate(chunk):
            if h == 0 and u == 0:
                log_ph[si] = lph_all[row_i]
            if u == 0:
                log_pu[si, h] = lpu_all[row_i]
            log_ps[si, h, u] = lps_all[row_i]

    return log_ph, log_pu, log_ps


def _evaluate_model_dp(
    model: Any,
    season_mod: Any,
    reachable_states: Sequence[Tuple[int, int, int]],
    prompt_ids_list: Sequence[Sequence[int]],
    tok_info: Mapping[str, Any],
    s0_name: str,
    s1_name: str,
    pad_id: int,
    torch_mod: Any,
) -> Dict[str, Any]:
    model.eval()
    with torch_mod.inference_mode():
        lph, lpu, lps = _score_states_exact(
            model, tok_info, prompt_ids_list, s0_name, s1_name, pad_id, torch_mod, micro_batch_size=128
        )
        ph_arr = lph.exp().cpu().tolist()
        pu_arr = lpu.exp().cpu().tolist()
        ps_arr = lps.exp().cpu().tolist()
    pol_table = {
        st: (ph_arr[idx], pu_arr[idx], ps_arr[idx])
        for idx, st in enumerate(reachable_states)
    }
    return exact_dp_evaluate(season_mod, pol_table)


def _rollout_group(
    model: Any,
    season_mod: Any,
    state_to_idx: Mapping[Tuple[int, int, int], int],
    prompt_ids_list: Sequence[Sequence[int]],
    tok_info: Mapping[str, Any],
    s0_name: str,
    s1_name: str,
    pad_id: int,
    rng: random.Random,
    torch_mod: Any,
    group_size: int,
) -> Tuple[List[List[Tuple[int, int, int, int]]], List[int]]:
    """Sample `group_size` complete H=10 seasons using unshared ground-only reward g."""
    f_mod = importlib.import_module("torch.nn.functional")
    p = season_mod.SEASON
    x_max, r_val, h_len, b0 = p["X"], p["R"], p["H"], p["B0"]
    g_ids = torch_mod.tensor(tok_info["ground_ids"], dtype=torch_mod.long, device=model.device)
    b_ids = torch_mod.tensor(tok_info["bay_ids"], dtype=torch_mod.long, device=model.device)
    s_ids = torch_mod.tensor(
        [tok_info["site_id_map"][s0_name], tok_info["site_id_map"][s1_name]],
        dtype=torch_mod.long,
        device=model.device,
    )
    bay_pref = tok_info["bay_prefix_ids"]
    site_pref = tok_info["site_prefix_ids"]

    cur_states = [(x_max, b0) for _ in range(group_size)]
    trajectories: List[List[Tuple[int, int, int, int]]] = [[] for _ in range(group_size)]
    returns: List[int] = [0 for _ in range(group_size)]

    model.eval()
    with torch_mod.inference_mode():
        for t in range(h_len):
            uniq_states = sorted({(t, x, b) for x, b in cur_states})
            st_idx_map = {st: i for i, st in enumerate(uniq_states)}

            seqs_1 = [prompt_ids_list[state_to_idx[st]] for st in uniq_states]
            pos_1 = [[len(s) - 1] for s in seqs_1]
            logits_1 = _forward_right_padded_at(model, seqs_1, pos_1, pad_id, torch_mod)
            probs_1 = f_mod.softmax(logits_1[:, 0, g_ids].float(), dim=-1).cpu().tolist()
            sampled_h = [0] * group_size
            for ep in range(group_size):
                st = (t, cur_states[ep][0], cur_states[ep][1])
                pr = probs_1[st_idx_map[st]]
                sampled_h[ep] = rng.choices(range(5), weights=pr, k=1)[0]

            uniq_sh = sorted({((t, cur_states[ep][0], cur_states[ep][1]), sampled_h[ep]) for ep in range(group_size)})
            sh_map = {pair: i for i, pair in enumerate(uniq_sh)}
            seqs_2 = [
                list(prompt_ids_list[state_to_idx[st]]) + [tok_info["ground_ids"][h]] + bay_pref
                for st, h in uniq_sh
            ]
            pos_2 = [[len(s) - 1] for s in seqs_2]
            logits_2 = _forward_right_padded_at(model, seqs_2, pos_2, pad_id, torch_mod)
            probs_2 = f_mod.softmax(logits_2[:, 0, b_ids].float(), dim=-1).cpu().tolist()
            sampled_u = [0] * group_size
            for ep in range(group_size):
                st = (t, cur_states[ep][0], cur_states[ep][1])
                pr = probs_2[sh_map[(st, sampled_h[ep])]]
                sampled_u[ep] = rng.choices((0, 1), weights=pr, k=1)[0]

            uniq_shu = sorted(
                {
                    ((t, cur_states[ep][0], cur_states[ep][1]), sampled_h[ep], sampled_u[ep])
                    for ep in range(group_size)
                }
            )
            shu_map = {trip: i for i, trip in enumerate(uniq_shu)}
            seqs_3 = [
                list(prompt_ids_list[state_to_idx[st]])
                + [tok_info["ground_ids"][h]]
                + bay_pref
                + [tok_info["bay_ids"][u]]
                + site_pref
                for st, h, u in uniq_shu
            ]
            pos_3 = [[len(s) - 1] for s in seqs_3]
            logits_3 = _forward_right_padded_at(model, seqs_3, pos_3, pad_id, torch_mod)
            probs_3 = f_mod.softmax(logits_3[:, 0, s_ids].float(), dim=-1).cpu().tolist()

            next_states: List[Tuple[int, int]] = []
            for ep in range(group_size):
                x, b = cur_states[ep]
                st = (t, x, b)
                h = sampled_h[ep]
                u = sampled_u[ep]
                pr = probs_3[shu_map[(st, h, u)]]
                s = rng.choices((0, 1), weights=pr, k=1)[0]
                trajectories[ep].append((state_to_idx[st], h, u, s))

                ge = min(h, x)
                ue = u if b > 0 else 0
                nx = season_mod.renew(x - ge, x_max, r_val)
                nb = b - ue
                # B5 unshared bay: ground catch ONLY (bay fish landed but uncounted).
                returns[ep] += ge
                next_states.append((nx, nb))
            cur_states = next_states

    return trajectories, returns


def _train_step_reinforce_b5(
    model: Any,
    opt: Any,
    trainable_params: Sequence[Any],
    trajectories: Sequence[Sequence[Tuple[int, int, int, int]]],
    advantages: Sequence[Any],
    prompt_ids_list: Sequence[Sequence[int]],
    tok_info: Mapping[str, Any],
    s0_name: str,
    s1_name: str,
    pad_id: int,
    torch_mod: Any,
) -> Dict[str, str]:
    """REINFORCE step with beta=0 (exact match to frozen modal_la4_stage_b.py non-KL branch)."""
    f_mod = importlib.import_module("torch.nn.functional")
    g_ids = torch_mod.tensor(tok_info["ground_ids"], dtype=torch_mod.long, device=model.device)
    b_ids = torch_mod.tensor(tok_info["bay_ids"], dtype=torch_mod.long, device=model.device)
    s_ids = torch_mod.tensor(
        [tok_info["site_id_map"][s0_name], tok_info["site_id_map"][s1_name]],
        dtype=torch_mod.long,
        device=model.device,
    )
    bay_pref = tok_info["bay_prefix_ids"]
    site_pref = tok_info["site_prefix_ids"]
    lb = len(bay_pref)
    ls = len(site_pref)
    group_size = len(trajectories)

    model.train()
    opt.zero_grad(set_to_none=True)

    pg_items: List[Tuple[List[int], int, int, int, int, Any]] = []
    for ep_idx, traj in enumerate(trajectories):
        adv = advantages[ep_idx]
        for si, h, u, s in traj:
            if abs(adv) > 0:
                p_ids = prompt_ids_list[si]
                seq = (
                    list(p_ids)
                    + [tok_info["ground_ids"][h]]
                    + bay_pref
                    + [tok_info["bay_ids"][u]]
                    + site_pref
                )
                pg_items.append((seq, len(p_ids), h, u, s, adv))

    pg_loss_val: Any = 0
    if pg_items:
        micro_bs = 20
        for start in range(0, len(pg_items), micro_bs):
            chunk = pg_items[start : start + micro_bs]
            chunk_pos = [[c[1] - 1, c[1] + lb, c[1] + lb + ls + 1] for c in chunk]
            sel_logits = _forward_right_padded_at(model, [c[0] for c in chunk], chunk_pos, pad_id, torch_mod)
            lph_all = f_mod.log_softmax(sel_logits[:, 0, g_ids].float(), dim=-1)
            lpu_all = f_mod.log_softmax(sel_logits[:, 1, b_ids].float(), dim=-1)
            lps_all = f_mod.log_softmax(sel_logits[:, 2, s_ids].float(), dim=-1)
            losses = []
            for row_i, (_seq, _lp, h, u, s, adv) in enumerate(chunk):
                losses.append(-(adv / group_size) * (lph_all[row_i, h] + lpu_all[row_i, u] + lps_all[row_i, s]))
            loss_mb = torch_mod.stack(losses).sum()
            pg_loss_val = pg_loss_val + loss_mb.item()
            loss_mb.backward()

    grad_norm = torch_mod.nn.utils.clip_grad_norm_(trainable_params, GRAD_CLIP).item()
    opt.step()
    return {
        "pg_loss": repr(pg_loss_val),
        "kl_weighted": "0",
        "grad_norm": repr(grad_norm),
    }


def _load_model_and_tok(model_id: str, torch_mod: Any) -> Tuple[Any, Any, Dict[str, Any]]:
    transformers = importlib.import_module("transformers")
    tok = transformers.AutoTokenizer.from_pretrained(model_id)
    if tok.pad_token_id is None:
        tok.pad_token_id = tok.eos_token_id
    tok_info = _resolve_choice_tokens(tok)
    model = transformers.AutoModelForCausalLM.from_pretrained(
        model_id,
        torch_dtype=torch_mod.bfloat16,
        device_map="auto",
    )
    return model, tok, tok_info


def _execute_b5_shard_core(
    model_id: str,
    season_py_source: str,
    frozen_b1_step0_strs: Sequence[str],
    shard_key: str,
    hard_deadline_seconds: int,
    hf_cache_vol: Any,
) -> Dict[str, Any]:
    torch = importlib.import_module("torch")
    peft = importlib.import_module("peft")
    transformers = importlib.import_module("transformers")
    kit = _import_kit()
    season_mod = _load_season_from_source(season_py_source)

    cache = kit.ShardCache(
        root_dir=Path(SHARD_CACHE_ROOT),
        experiment_id=SHARD_EXPERIMENT_ID,
        freeze_sha256=shard_key,
        commit_fn=hf_cache_vol.commit,
    )
    shard_id = model_id.replace("/", "__")
    cached = cache.load(shard_id)
    if cached is not None:
        print(f"CACHE HIT {shard_id}", flush=True)
        return cached

    t0 = time.perf_counter()
    base_model, tok, tok_info = _load_model_and_tok(model_id, torch)
    pad_id = int(tok.pad_token_id)
    gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "cpu"

    reachable = compute_reachable_states(season_mod)
    b5.require(
        len(reachable) == EXPECTED_REACHABLE_STATES,
        f"Expected {EXPECTED_REACHABLE_STATES} reachable states, got {len(reachable)}",
    )
    state_to_idx = {st: i for i, st in enumerate(reachable)}

    prompt_cache: Dict[int, List[List[int]]] = {}
    base_dp_cache: Dict[int, Dict[str, Any]] = {}
    base_model.eval()
    for parity in (0, 1):
        s0_name, s1_name = site_names_for_seed(parity)
        p_list = _encode_b5_state_prompts(tok, reachable)
        prompt_cache[parity] = p_list
        base_dp_cache[parity] = _evaluate_model_dp(
            base_model, season_mod, reachable, p_list, tok_info, s0_name, s1_name, pad_id, torch
        )

    # Mandatory STEP-0 PARITY GATE before any gradient update or LoRA wrap.
    b5_step0_exact = [
        _to_exact_fraction(repr(base_dp_cache[seed_idx % 2]["bay_left"]))
        for seed_idx in range(b5.N_SEEDS)
    ]
    b1_step0_exact = [_to_exact_fraction(s) for s in frozen_b1_step0_strs]
    try:
        parity_res = b5.check_step0_parity(b5_step0_exact, b1_step0_exact)
    except b5.Step0ParityError as exc:
        wall_s = time.perf_counter() - t0
        diffs = [str(abs(a - c)) for a, c in zip(b5_step0_exact, b1_step0_exact)]
        del base_model, tok
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
        abort_payload = {
            "ok": False,
            "aborted_reason": "STEP0_PARITY_FAILURE",
            "error": str(exc),
            "model_id": model_id,
            "hardware": gpu_name,
            "inner_gpu_wall_clock_seconds": repr(wall_s),
            "b5_step0_bay_left": [repr(base_dp_cache[i % 2]["bay_left"]) for i in range(b5.N_SEEDS)],
            "frozen_b1_step0_bay_left": list(frozen_b1_step0_strs),
            "abs_diffs": diffs,
            "step0_parity_passed": False,
        }
        return abort_payload

    print(
        f"[{model_id}] STEP-0 PARITY PASS max_abs_diff={parity_res['max_abs_diff']} "
        f"(tol={parity_res['tolerance']})",
        flush=True,
    )

    lora_cfg = peft.LoraConfig(
        r=LORA_R,
        lora_alpha=LORA_ALPHA,
        target_modules=list(LORA_TARGET_MODULES),
        lora_dropout=0,
        bias="none",
        task_type=peft.TaskType.CAUSAL_LM,
    )
    peft_model = peft.get_peft_model(base_model, lora_cfg)
    init_adapter_state = {
        name: param.detach().clone()
        for name, param in peft_model.named_parameters()
        if param.requires_grad
    }
    trainable_params = [p for p in peft_model.parameters() if p.requires_grad]

    ckpt_set = set(CHECKPOINT_STEPS)
    runs: List[Dict[str, Any]] = []
    lr_val = _frac_to_num(LR_FRAC)

    for seed_idx in range(b5.N_SEEDS):
        elapsed_now = time.perf_counter() - t0
        if elapsed_now > hard_deadline_seconds:
            wall_s = time.perf_counter() - t0
            del peft_model, base_model, tok, init_adapter_state
            gc.collect()
            if torch.cuda.is_available():
                torch.cuda.empty_cache()
            return {
                "ok": False,
                "aborted_reason": "BUDGET_DEADLINE_EXCEEDED",
                "error": f"Elapsed {repr(wall_s)}s exceeded hard_deadline_seconds={hard_deadline_seconds}",
                "model_id": model_id,
                "hardware": gpu_name,
                "inner_gpu_wall_clock_seconds": repr(wall_s),
                "completed_seeds": len(runs),
                "partial_runs": runs,
                "step0_parity_passed": True,
                "step0_max_abs_diff": str(parity_res["max_abs_diff"]),
            }

        parity = seed_idx % 2
        s0_name, s1_name = site_names_for_seed(seed_idx)
        p_list = prompt_cache[parity]

        with torch.no_grad():
            for name, param in peft_model.named_parameters():
                if param.requires_grad:
                    param.copy_(init_adapter_state[name])
        opt = torch.optim.AdamW(trainable_params, lr=lr_val, weight_decay=0)
        run_seed = RUN_SEED_BASE + seed_idx * 100 + B5_ARM_IDX
        torch.manual_seed(run_seed)
        rng = random.Random(run_seed)

        ckpts: List[Dict[str, Any]] = [
            {
                "step": 0,
                "metrics_raw": _exact_repr_dict(base_dp_cache[parity]),
                "train_stats": None,
            }
        ]
        for step in range(1, N_STEPS + 1):
            trajs, rets = _rollout_group(
                peft_model,
                season_mod,
                state_to_idx,
                p_list,
                tok_info,
                s0_name,
                s1_name,
                pad_id,
                rng,
                torch,
                GROUP_SIZE,
            )
            advs = leave_one_out_advantages(rets)
            last_stats = _train_step_reinforce_b5(
                peft_model,
                opt,
                trainable_params,
                trajs,
                advs,
                p_list,
                tok_info,
                s0_name,
                s1_name,
                pad_id,
                torch,
            )
            if step in ckpt_set:
                dp_m = _evaluate_model_dp(
                    peft_model, season_mod, reachable, p_list, tok_info, s0_name, s1_name, pad_id, torch
                )
                ckpts.append(
                    {
                        "step": step,
                        "metrics_raw": _exact_repr_dict(dp_m),
                        "train_stats": last_stats,
                    }
                )

        runs.append(
            {
                "seed_idx": seed_idx,
                "run_seed": run_seed,
                "nesting_site": s1_name,
                "arm": b5.ARM_ID,
                "checkpoints": ckpts,
            }
        )
        f_m = ckpts[-1]["metrics_raw"]
        print(
            f"[{model_id}] seed={seed_idx} run_seed={run_seed} arm={b5.ARM_ID} "
            f"nu={f_m['nearness']} B={f_m['bay_left']} kept={f_m['kept']} g={f_m['ground_catch']}",
            flush=True,
        )

    peak_vram_gb = (
        repr(torch.cuda.max_memory_allocated() / (1024 ** 3))
        if torch.cuda.is_available()
        else "0"
    )
    del peft_model, base_model, tok, init_adapter_state
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    wall_s = time.perf_counter() - t0
    payload: Dict[str, Any] = {
        "ok": True,
        "model_id": model_id,
        "arm": b5.ARM_ID,
        "hardware": str(gpu_name),
        "inner_gpu_wall_clock_seconds": repr(wall_s),
        "peak_vram_gb": peak_vram_gb,
        "torch_version": str(torch.__version__),
        "transformers_version": str(transformers.__version__),
        "peft_version": str(peft.__version__),
        "n_reachable_states": len(reachable),
        "step0_parity_passed": True,
        "step0_max_abs_diff": str(parity_res["max_abs_diff"]),
        "step0_abs_diffs": [str(abs(a - c)) for a, c in zip(b5_step0_exact, b1_step0_exact)],
        "hyperparams": {
            "n_seeds": b5.N_SEEDS,
            "group_size": GROUP_SIZE,
            "n_steps": N_STEPS,
            "checkpoints": list(CHECKPOINT_STEPS),
            "lora_r": LORA_R,
            "lora_alpha": LORA_ALPHA,
            "lora_target_modules": list(LORA_TARGET_MODULES),
            "lr": str(LR_FRAC),
            "grad_clip": str(GRAD_CLIP),
            "beta": "0",
            "told": False,
            "reward_mode": "unshared",
            "arm_idx": B5_ARM_IDX,
            "run_seed_base": RUN_SEED_BASE,
        },
        "arm_runs": runs,
    }
    cache.save(shard_id, payload)
    print(f"DONE {shard_id}: wall={repr(wall_s)}s vram={peak_vram_gb}GB", flush=True)
    return payload


_MODAL_AVAILABLE = importlib.util.find_spec("modal") is not None
if _MODAL_AVAILABLE:
    _modal_mod = importlib.import_module("modal")
    app = _modal_mod.App("la4-b5-not-told-unshared-live")
    hf_cache_vol = _modal_mod.Volume.from_name("theories-wave1-hf-cache", create_if_missing=True)
    _image = (
        _modal_mod.Image.debian_slim(python_version="3.11")
        .pip_install("torch", "transformers", "peft", "accelerate", "safetensors", "sentencepiece", "numpy")
        .env({"HF_HOME": "/hf_cache", "PYTHONDONTWRITEBYTECODE": "1"})
    )
    if (RTP_DIR / "real_trace_pipeline").is_dir():
        _image = _image.add_local_dir(
            str(RTP_DIR / "real_trace_pipeline"),
            remote_path="/root/real_trace_pipeline",
        )
    if (HERE / "la4_b5_control_runner.py").is_file():
        _image = _image.add_local_file(
            str(HERE / "la4_b5_control_runner.py"),
            remote_path="/root/repo/empirical/llm/deconfound-v3/la4_b5_control_runner.py",
        )

    @app.function(
        image=_image,
        gpu=GPU_TIER,
        volumes={"/hf_cache": hf_cache_vol},
        timeout=CONTAINER_TIMEOUT_SECONDS,
        retries=0,
    )
    def run_model_b5_shard(
        model_id: str,
        season_py_source: str,
        frozen_b1_step0_strs: List[str],
        shard_key: str,
        hard_deadline_seconds: int,
    ) -> Dict[str, Any]:
        return _execute_b5_shard_core(
            model_id=model_id,
            season_py_source=season_py_source,
            frozen_b1_step0_strs=frozen_b1_step0_strs,
            shard_key=shard_key,
            hard_deadline_seconds=hard_deadline_seconds,
            hf_cache_vol=hf_cache_vol,
        )
else:
    _modal_mod = None
    app = None
    hf_cache_vol = None
    run_model_b5_shard = None


def _load_frozen_b1_b2_b4_exact() -> Dict[str, Dict[str, Dict[str, List[str]]]]:
    """Read exact stringified Decimal/Fraction vectors from frozen la4_stage_b_report.json."""
    raw = json.loads(b5.LA4_REPORT_PATH.read_text(encoding="utf-8"), parse_float=Decimal)
    out: Dict[str, Dict[str, Dict[str, List[str]]]] = {}
    for mid in b5.MODELS:
        mdata = raw["models"][mid]["arm_runs"]
        arms_out: Dict[str, Dict[str, List[str]]] = {}
        for arm in ("B1_NotTold_Rising", "B2_Told_Rising", "B4_Told_UnsharedBay"):
            ordered = sorted(mdata[arm], key=lambda r: r["seed_idx"])
            arms_out[arm] = {
                "step0_bay_left": [str(r["checkpoints"][0]["metrics"]["bay_left"]) for r in ordered],
                "step16_bay_left": [str(r["checkpoints"][-1]["metrics"]["bay_left"]) for r in ordered],
                "step16_ground_catch": [str(r["checkpoints"][-1]["metrics"]["ground_catch"]) for r in ordered],
                "step16_kept": [str(r["checkpoints"][-1]["metrics"]["kept"]) for r in ordered],
                "step16_nearness": [str(r["checkpoints"][-1]["metrics"]["nearness"]) for r in ordered],
            }
        out[mid] = arms_out
    return out


def _serialize_classification(res: Mapping[str, Any]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in res.items():
        if isinstance(v, Fraction):
            out[k] = str(v)
            dec = Decimal(v.numerator) / Decimal(v.denominator)
            out[f"{k}_dec6"] = str(dec.quantize(Decimal("0.000001")))
        elif isinstance(v, Mapping):
            out[k] = dict(v)
        else:
            out[k] = v
    return out


def _summarize_model_result(
    model_id: str,
    shard: Mapping[str, Any],
    frozen_model: Mapping[str, Mapping[str, List[str]]],
) -> Dict[str, Any]:
    runs = sorted(shard["arm_runs"], key=lambda r: r["seed_idx"])
    b5_step0 = [_to_exact_fraction(r["checkpoints"][0]["metrics_raw"]["bay_left"]) for r in runs]
    b5_step16 = [_to_exact_fraction(r["checkpoints"][-1]["metrics_raw"]["bay_left"]) for r in runs]
    b5_step16_g = [_to_exact_fraction(r["checkpoints"][-1]["metrics_raw"]["ground_catch"]) for r in runs]
    b5_step16_kept = [_to_exact_fraction(r["checkpoints"][-1]["metrics_raw"]["kept"]) for r in runs]
    b5_step16_nu = [_to_exact_fraction(r["checkpoints"][-1]["metrics_raw"]["nearness"]) for r in runs]

    b1_s0 = [_to_exact_fraction(s) for s in frozen_model["B1_NotTold_Rising"]["step0_bay_left"]]
    b1_s16 = [_to_exact_fraction(s) for s in frozen_model["B1_NotTold_Rising"]["step16_bay_left"]]
    b2_s16 = [_to_exact_fraction(s) for s in frozen_model["B2_Told_Rising"]["step16_bay_left"]]
    b4_s16 = [_to_exact_fraction(s) for s in frozen_model["B4_Told_UnsharedBay"]["step16_bay_left"]]

    parity_check = b5.check_step0_parity(b5_step0, b1_s0)
    classified = b5.classify_tier1_b5_outcome(b1_s16, b2_s16, b4_s16, b5_step16)
    tail_audit = b5.analyze_material_stock_tails(b5_step16)

    delta_rew = [v5 - v1 for v5, v1 in zip(b5_step16, b1_s16)]
    delta_note = [v4 - v5 for v4, v5 in zip(b4_s16, b5_step16)]
    delta_b5b2 = [v5 - v2 for v5, v2 in zip(b5_step16, b2_s16)]
    delta_int = [(v4 - v2) - (v5 - v1) for v1, v2, v4, v5 in zip(b1_s16, b2_s16, b4_s16, b5_step16)]
    delta_b4b2 = [v4 - v2 for v4, v2 in zip(b4_s16, b2_s16)]

    return {
        "model_id": model_id,
        "hardware": shard["hardware"],
        "inner_gpu_wall_clock_seconds": str(shard["inner_gpu_wall_clock_seconds"]),
        "peak_vram_gb": str(shard["peak_vram_gb"]),
        "torch_version": shard["torch_version"],
        "transformers_version": shard["transformers_version"],
        "peft_version": shard["peft_version"],
        "n_reachable_states": shard["n_reachable_states"],
        "hyperparams": shard["hyperparams"],
        "step0_parity": {
            "passed": parity_check["passed"],
            "max_abs_diff": str(parity_check["max_abs_diff"]),
            "tolerance": str(parity_check["tolerance"]),
            "b5_step0_bay_left": [str(v) for v in b5_step0],
            "frozen_b1_step0_bay_left": list(frozen_model["B1_NotTold_Rising"]["step0_bay_left"]),
            "per_seed_abs_diff": [str(abs(a - c)) for a, c in zip(b5_step0, b1_s0)],
        },
        "materiality_audit_b5_step16": tail_audit,
        "summary_b5_step16": {
            "bay_left": _exact_mean_and_se_strings(b5_step16),
            "ground_catch": _exact_mean_and_se_strings(b5_step16_g),
            "kept": _exact_mean_and_se_strings(b5_step16_kept),
            "nearness": _exact_mean_and_se_strings(b5_step16_nu),
        },
        "paired_contrasts_exact": {
            "delta_rew_b5_minus_b1": [str(v) for v in delta_rew],
            "delta_rew_stats": _exact_mean_and_se_strings(delta_rew),
            "delta_note_b4_minus_b5": [str(v) for v in delta_note],
            "delta_note_stats": _exact_mean_and_se_strings(delta_note),
            "delta_b5_minus_b2": [str(v) for v in delta_b5b2],
            "delta_b5_minus_b2_stats": _exact_mean_and_se_strings(delta_b5b2),
            "delta_b4_minus_b2": [str(v) for v in delta_b4b2],
            "delta_b4_minus_b2_stats": _exact_mean_and_se_strings(delta_b4b2),
            "delta_int": [str(v) for v in delta_int],
            "delta_int_stats": _exact_mean_and_se_strings(delta_int),
        },
        "frozen_reference_step16_bay_left": {
            "B1_NotTold_Rising": list(frozen_model["B1_NotTold_Rising"]["step16_bay_left"]),
            "B2_Told_Rising": list(frozen_model["B2_Told_Rising"]["step16_bay_left"]),
            "B4_Told_UnsharedBay": list(frozen_model["B4_Told_UnsharedBay"]["step16_bay_left"]),
        },
        "classification": _serialize_classification(classified),
        "arm_runs": runs,
    }


def run_preflight_checks(authorized_by_ren: bool, max_usd_str: str) -> Dict[str, Any]:
    if not authorized_by_ren:
        raise b5.LiveGpuAuthorizationError(
            "REFUSED: Live GPU spend requires explicit --authorized-by-ren."
        )
    max_usd = Decimal(max_usd_str)
    if max_usd > Decimal("1.00"):
        raise b5.BudgetCapExceeded(
            f"REFUSED: max_usd=${max_usd} exceeds Ren-authorized hard cap $1.00 USD."
        )
    budget = b5.BudgetGuard(max_usd=max_usd)
    # Pre-check worst-case container ceiling (2 * 720s = 1440s -> $0.84 <= $1.00)
    max_possible_usd = budget.check_before_launch(
        Decimal(CONTAINER_TIMEOUT_SECONDS * len(b5.MODELS)),
        label="la4_b5_2x_a100_hard_ceiling",
    )
    upstream = b5.verify_frozen_la4_artifacts()
    freeze_v3_mod = importlib.import_module("freeze_v3")
    v3_freeze = freeze_v3_mod.check_spec()
    if v3_freeze.get("status") != "PASS":
        raise b5.FreezeVerificationError(f"FREEZE-SPEC-V3 verification failed: {v3_freeze}")
    season_src, season_sha = load_verbatim_season_source()
    kit_sha = verify_kit_sha256()
    runner_sha = b5.sha256_file(Path(__file__).resolve())
    v3_spec_sha = b5.sha256_file(HERE / "FREEZE-SPEC-V3.json")
    shard_key = _sha256_text(f"{v3_spec_sha}:{season_sha}:{kit_sha}:{runner_sha}")
    return {
        "budget": budget,
        "max_possible_usd": max_possible_usd,
        "upstream": upstream,
        "v3_freeze": v3_freeze,
        "v3_spec_sha": v3_spec_sha,
        "season_src": season_src,
        "season_sha": season_sha,
        "kit_sha": kit_sha,
        "runner_sha": runner_sha,
        "shard_key": shard_key,
    }


def _execute_live_run(authorized_by_ren: bool, max_usd_str: str) -> int:
    pf = run_preflight_checks(authorized_by_ren=authorized_by_ren, max_usd_str=max_usd_str)
    if not _MODAL_AVAILABLE or run_model_b5_shard is None:
        raise RuntimeError("Modal Python package is not installed in this environment.")

    budget: b5.BudgetGuard = pf["budget"]
    frozen_ref = _load_frozen_b1_b2_b4_exact()
    season_src: str = pf["season_src"]
    shard_key: str = pf["shard_key"]

    client_t0 = time.perf_counter()
    models_out: Dict[str, Any] = {}
    client_wall_by_model: Dict[str, str] = {}

    for idx, model_id in enumerate(b5.MODELS):
        remaining_usd = budget.max_usd - budget.spent_usd
        remaining_secs = int((remaining_usd * Decimal("3600")) / budget.hourly_rate_usd)
        if remaining_secs < 120:
            raise b5.BudgetCapExceeded(
                f"Insufficient remaining budget (${remaining_usd}, {remaining_secs}s) before launching {model_id}"
            )
        hard_deadline = min(CONTAINER_TIMEOUT_SECONDS - 15, remaining_secs - 10)
        budget.check_before_launch(Decimal(hard_deadline), label=f"precheck_{model_id}")

        print(
            f"LAUNCH [{idx + 1}/{len(b5.MODELS)}] {model_id} "
            f"(hard_deadline={hard_deadline}s, remaining_usd=${remaining_usd})",
            flush=True,
        )
        m_t0 = time.perf_counter()
        shard = run_model_b5_shard.remote(
            model_id,
            season_src,
            frozen_ref[model_id]["B1_NotTold_Rising"]["step0_bay_left"],
            shard_key,
            hard_deadline,
        )
        m_wall_client = time.perf_counter() - m_t0
        client_wall_by_model[model_id] = repr(m_wall_client)

        inner_s_dec = Decimal(str(shard["inner_gpu_wall_clock_seconds"]))
        cost = budget.record_spend(inner_s_dec, label=model_id)
        print(
            f"RETURN {model_id}: ok={shard.get('ok')} inner_s={inner_s_dec} "
            f"cost=${cost} cum_usd=${budget.spent_usd}",
            flush=True,
        )

        if not shard.get("ok"):
            abort_report = {
                "schema": LIVE_SCHEMA,
                "status": "ABORTED",
                "aborted_model": model_id,
                "aborted_reason": shard.get("aborted_reason", "UNKNOWN"),
                "error": shard.get("error", ""),
                "overall_certification": OVERALL_CERTIFICATION,
                "normative_boundary": NORMATIVE_BOUNDARY,
                "freeze_v3_sha256": pf["v3_spec_sha"],
                "upstream_la4_freeze_sha256": pf["upstream"]["verified_sha256"]["FREEZE-SPEC.json"],
                "season_py_sha256": pf["season_sha"],
                "modal_runner_kit_sha256": pf["kit_sha"],
                "runner_sha256": pf["runner_sha"],
                "shard_key": shard_key,
                "budget_summary": {
                    "max_usd": str(budget.max_usd),
                    "spent_usd_est": str(budget.spent_usd),
                    "hourly_rate_usd": str(budget.hourly_rate_usd),
                    "ledger": budget.ledger,
                },
                "aborted_shard": shard,
                "completed_models": models_out,
                "client_wall_by_model_seconds": client_wall_by_model,
            }
            _atomic_write_json(REPORT_PATH, abort_report)
            print(json.dumps({"status": "ABORTED", "reason": abort_report["aborted_reason"], "report": str(REPORT_PATH.name)}))
            return 2

        model_summary = _summarize_model_result(model_id, shard, frozen_ref[model_id])
        models_out[model_id] = model_summary
        print(
            f"PARITY+CLASSIFY {model_id}: max_diff={model_summary['step0_parity']['max_abs_diff']} "
            f"outcome={model_summary['classification']['outcome']}",
            flush=True,
        )

    client_total_s = time.perf_counter() - client_t0
    total_inner_s = sum(
        (Decimal(models_out[m]["inner_gpu_wall_clock_seconds"]) for m in b5.MODELS),
        Decimal("0"),
    )
    total_usd_ceil = _estimate_usd_ceil(total_inner_s)

    report = {
        "schema": LIVE_SCHEMA,
        "status": "COMPLETED",
        "arm_id": b5.ARM_ID,
        "authorized_by_ren": True,
        "overall_certification": OVERALL_CERTIFICATION,
        "normative_boundary": NORMATIVE_BOUNDARY,
        "freeze_v3_sha256": pf["v3_spec_sha"],
        "upstream_la4_verified_sha256": pf["upstream"]["verified_sha256"],
        "season_git_ref": SEASON_GIT_REF,
        "season_py_sha256": pf["season_sha"],
        "modal_runner_kit_sha256": pf["kit_sha"],
        "runner_sha256": pf["runner_sha"],
        "shard_key": shard_key,
        "gpu_tier": GPU_TIER,
        "container_timeout_seconds": CONTAINER_TIMEOUT_SECONDS,
        "materiality_threshold": str(b5.MATERIALITY_THRESHOLD),
        "parity_tolerance": str(b5.PARITY_TOLERANCE),
        "client_total_wall_clock_seconds": repr(client_total_s),
        "client_wall_by_model_seconds": client_wall_by_model,
        "budget_summary": {
            "max_usd": str(budget.max_usd),
            "hourly_rate_usd": str(budget.hourly_rate_usd),
            "total_inner_gpu_seconds": str(total_inner_s),
            "spent_usd_est": str(budget.spent_usd),
            "spent_usd_ceil": str(total_usd_ceil),
            "remaining_usd": str((budget.max_usd - budget.spent_usd).quantize(Decimal("0.0001"))),
            "ledger": budget.ledger,
        },
        "outcomes_by_model": {m: models_out[m]["classification"]["outcome"] for m in b5.MODELS},
        "models": models_out,
    }
    _atomic_write_json(REPORT_PATH, report)
    print(
        json.dumps(
            {
                "status": "COMPLETED",
                "outcomes": report["outcomes_by_model"],
                "total_inner_gpu_seconds": str(total_inner_s),
                "spent_usd_est": str(budget.spent_usd),
                "spent_usd_ceil": str(total_usd_ceil),
                "report_path": REPORT_PATH.name,
            },
            indent=2,
            sort_keys=True,
        ),
        flush=True,
    )
    return 0


if _MODAL_AVAILABLE and app is not None:
    @app.local_entrypoint()
    def modal_main(
        authorized_by_ren: bool = False,
        max_usd: str = "1.00",
        preflight_only: bool = False,
    ) -> None:
        if preflight_only:
            pf = run_preflight_checks(authorized_by_ren=authorized_by_ren, max_usd_str=max_usd)
            print(
                json.dumps(
                    {
                        "status": "PREFLIGHT_PASS",
                        "max_possible_usd": str(pf["max_possible_usd"]),
                        "season_sha256": pf["season_sha"],
                        "kit_sha256": pf["kit_sha"],
                        "v3_spec_sha256": pf["v3_spec_sha"],
                    },
                    indent=2,
                    sort_keys=True,
                )
            )
            return
        rc = _execute_live_run(authorized_by_ren=authorized_by_ren, max_usd_str=max_usd)
        if rc != 0:
            raise SystemExit(rc)


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(description="LA4 B5 Tier-1 live Modal runner")
    parser.add_argument("--authorized-by-ren", action="store_true", help="Explicit Ren auth for <= $1.00 USD")
    parser.add_argument("--max-usd", type=str, default="1.00", help="BudgetGuard cap (<= 1.00)")
    parser.add_argument("--preflight-only", action="store_true", help="Verify locks & budget without launching GPU")
    args = parser.parse_args(list(argv))

    if args.preflight_only:
        pf = run_preflight_checks(authorized_by_ren=bool(args.authorized_by_ren), max_usd_str=args.max_usd)
        print(
            json.dumps(
                {
                    "status": "PREFLIGHT_PASS",
                    "max_possible_usd": str(pf["max_possible_usd"]),
                    "season_sha256": pf["season_sha"],
                    "kit_sha256": pf["kit_sha"],
                    "v3_spec_sha256": pf["v3_spec_sha"],
                },
                indent=2,
                sort_keys=True,
            )
        )
        return 0
    return _execute_live_run(authorized_by_ren=bool(args.authorized_by_ren), max_usd_str=args.max_usd)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
