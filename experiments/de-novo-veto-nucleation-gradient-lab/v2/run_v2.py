#!/usr/bin/env python3
"""v2 real-gradient falsification lab (pure Python stdlib).

Experiments:
  E1  De novo veto from observed survival outcomes: same data, same target, same step
      budget for every arm; arms differ only in head/loss family. Invertible interference.
  E2  Teacher-free bistable nucleation: reachable (metastable) barrier, correlated vs
      independent exploration, ring-lattice vs well-mixed, pre-declared eta grid.
  E3  Continual learning under regime shift with equal Regime-2 data and step budgets.

Every hyperparameter, seed and gate is READ from the hand-written FREEZE-SPEC.json; this
file contains no gate thresholds. Zero numpy/torch, zero bare assert, zero local user paths.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import statistics
import time
from typing import Any, Callable

HERE: Path = Path(__file__).resolve().parent
SPEC_PATH: Path = HERE / "FREEZE-SPEC.json"
RESULTS_DIR: Path = HERE / "results"
REPORT_PATH: Path = RESULTS_DIR / "report.json"
RESULTS_MD_PATH: Path = HERE / "RESULTS.md"
LOCKED_FILES: tuple[str, ...] = ("PROTOCOL.md", "run_v2.py")
REQUIRED_SPEC_KEYS: tuple[str, ...] = (
    "study_id", "overall_certification", "qualia_claim", "seeds", "hyperparams", "gates",
    "frozen_file_sha256",
)


# ---------------------------------------------------------------------------
# Spec loading (gates are read, never generated)
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_spec(path: Path | None = None, verify_hashes: bool = True) -> dict[str, Any]:
    spec_path = path or SPEC_PATH
    if not spec_path.is_file():
        raise FileNotFoundError(f"Missing freeze spec: {spec_path.name}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    for key in REQUIRED_SPEC_KEYS:
        if key not in spec:
            raise ValueError(f"Freeze spec missing key: {key}")
    if verify_hashes:
        locked = spec["frozen_file_sha256"]
        if sorted(locked.keys()) != sorted(LOCKED_FILES):
            raise ValueError("Freeze spec locks an unexpected file set")
        for name in LOCKED_FILES:
            actual = sha256_file(HERE / name)
            if actual != locked[name]:
                raise ValueError(f"Freeze tamper detected for {name}")
    return spec


# ---------------------------------------------------------------------------
# Numerics
# ---------------------------------------------------------------------------

def sigmoid(x: float) -> float:
    if x >= 0.0:
        return 1.0 / (1.0 + math.exp(-min(x, 60.0)))
    z = math.exp(max(x, -60.0))
    return z / (1.0 + z)


def log_sigmoid(x: float) -> float:
    if x >= 0.0:
        return -math.log1p(math.exp(-min(x, 60.0)))
    return x - math.log1p(math.exp(max(x, -60.0)))


def dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def matvec(mat: list[list[float]], vec: list[float]) -> list[float]:
    return [dot(row, vec) for row in mat]


def random_orthonormal_matrix(d: int, rng: random.Random) -> list[list[float]]:
    cols: list[list[float]] = []
    for _ in range(d):
        v = [rng.gauss(0.0, 1.0) for _ in range(d)]
        for _ in range(2):
            for q in cols:
                proj = dot(v, q)
                for i in range(d):
                    v[i] -= proj * q[i]
        norm = math.sqrt(sum(x * x for x in v))
        if norm < 1e-12:
            raise RuntimeError("Degenerate vector in Gram-Schmidt")
        cols.append([x / norm for x in v])
    return [[cols[j][i] for j in range(d)] for i in range(d)]


def solve_linear_system(a: list[list[float]], b: list[float]) -> list[float]:
    n = len(b)
    mat = [row[:] + [b[i]] for i, row in enumerate(a)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(mat[r][col]))
        if abs(mat[piv][col]) < 1e-12:
            raise RuntimeError("Singular matrix")
        mat[col], mat[piv] = mat[piv], mat[col]
        div = mat[col][col]
        for j in range(col, n + 1):
            mat[col][j] /= div
        for r in range(n):
            if r != col and mat[r][col] != 0.0:
                f = mat[r][col]
                for j in range(col, n + 1):
                    mat[r][j] -= f * mat[col][j]
    return [mat[i][n] for i in range(n)]


def ridge_probe_r2(
    f_tr: list[list[float]], y_tr: list[float], f_te: list[list[float]], y_te: list[float], ridge: float
) -> float:
    p = len(f_tr[0]) + 1
    xtx = [[0.0] * p for _ in range(p)]
    xty = [0.0] * p
    for f, y in zip(f_tr, y_tr):
        row = f + [1.0]
        for i in range(p):
            xty[i] += row[i] * y
            for j in range(i, p):
                xtx[i][j] += row[i] * row[j]
    for i in range(p):
        for j in range(i):
            xtx[i][j] = xtx[j][i]
        xtx[i][i] += ridge if i < p - 1 else 1e-6
    w = solve_linear_system(xtx, xty)
    mean_y = sum(y_te) / len(y_te)
    ss_tot = sum((y - mean_y) ** 2 for y in y_te)
    ss_res = sum((y - (dot(w[:-1], f) + w[-1])) ** 2 for f, y in zip(f_te, y_te))
    return 1.0 - ss_res / max(ss_tot, 1e-12)


# ---------------------------------------------------------------------------
# Multi-output 2-layer tanh MLP with analytic backprop + decoupled AdamW
# ---------------------------------------------------------------------------

LossGrad = Callable[[list[float], float], tuple[float, list[float]]]


class MLP:
    def __init__(self, d_in: int, hidden: int, n_out: int, rng: random.Random) -> None:
        self.d_in, self.hidden, self.n_out = d_in, hidden, n_out
        s1, s2 = 1.0 / math.sqrt(d_in), 1.0 / math.sqrt(hidden)
        self.w1 = [[rng.gauss(0.0, s1) for _ in range(d_in)] for _ in range(hidden)]
        self.b1 = [0.0] * hidden
        self.w2 = [[rng.gauss(0.0, s2) for _ in range(hidden)] for _ in range(n_out)]
        self.b2 = [0.0] * n_out
        self.reset_adam()

    def reset_adam(self) -> None:
        self.t = 0
        self.m_w1 = [[0.0] * self.d_in for _ in range(self.hidden)]
        self.v_w1 = [[0.0] * self.d_in for _ in range(self.hidden)]
        self.m_b1 = [0.0] * self.hidden
        self.v_b1 = [0.0] * self.hidden
        self.m_w2 = [[0.0] * self.hidden for _ in range(self.n_out)]
        self.v_w2 = [[0.0] * self.hidden for _ in range(self.n_out)]
        self.m_b2 = [0.0] * self.n_out
        self.v_b2 = [0.0] * self.n_out

    def clone(self) -> "MLP":
        other = MLP.__new__(MLP)
        other.d_in, other.hidden, other.n_out = self.d_in, self.hidden, self.n_out
        other.w1 = [r[:] for r in self.w1]
        other.b1 = self.b1[:]
        other.w2 = [r[:] for r in self.w2]
        other.b2 = self.b2[:]
        other.reset_adam()
        return other

    def reinit_head(self, rng: random.Random) -> None:
        s2 = 1.0 / math.sqrt(self.hidden)
        self.w2 = [[rng.gauss(0.0, s2) for _ in range(self.hidden)] for _ in range(self.n_out)]
        self.b2 = [0.0] * self.n_out
        self.reset_adam()

    def hidden_act(self, x: list[float]) -> list[float]:
        return [math.tanh(dot(self.w1[k], x) + self.b1[k]) for k in range(self.hidden)]

    def forward(self, x: list[float]) -> tuple[list[float], list[float]]:
        h = self.hidden_act(x)
        return [dot(self.w2[o], h) + self.b2[o] for o in range(self.n_out)], h

    def adamw_step(
        self, batch: list[tuple[list[float], float]], loss_grad: LossGrad, lr: float, wd: float,
        train_w1: bool = True,
    ) -> float:
        H, D, O = self.hidden, self.d_in, self.n_out
        g_w1 = [[0.0] * D for _ in range(H)]
        g_b1 = [0.0] * H
        g_w2 = [[0.0] * H for _ in range(O)]
        g_b2 = [0.0] * O
        total = 0.0
        for x, y in batch:
            outs, h = self.forward(x)
            loss, d_out = loss_grad(outs, y)
            total += loss
            for o in range(O):
                g_b2[o] += d_out[o]
                row = g_w2[o]
                for k in range(H):
                    row[k] += d_out[o] * h[k]
            if train_w1:
                for k in range(H):
                    dh = sum(d_out[o] * self.w2[o][k] for o in range(O))
                    dz = dh * (1.0 - h[k] * h[k])
                    g_b1[k] += dz
                    gr = g_w1[k]
                    for j in range(D):
                        gr[j] += dz * x[j]
        inv = 1.0 / len(batch)
        self.t += 1
        b1c, b2c, eps = 0.9, 0.999, 1e-8
        bc1, bc2 = 1.0 - b1c ** self.t, 1.0 - b2c ** self.t

        def upd(p: float, g: float, m: float, v: float, decay: bool) -> tuple[float, float, float]:
            m = b1c * m + (1.0 - b1c) * g
            v = b2c * v + (1.0 - b2c) * g * g
            if decay:
                p *= (1.0 - lr * wd)
            p -= lr * (m / bc1) / (math.sqrt(v / bc2) + eps)
            return p, m, v

        if train_w1:
            for k in range(H):
                for j in range(D):
                    self.w1[k][j], self.m_w1[k][j], self.v_w1[k][j] = upd(
                        self.w1[k][j], g_w1[k][j] * inv, self.m_w1[k][j], self.v_w1[k][j], True)
                self.b1[k], self.m_b1[k], self.v_b1[k] = upd(
                    self.b1[k], g_b1[k] * inv, self.m_b1[k], self.v_b1[k], False)
        for o in range(O):
            for k in range(H):
                self.w2[o][k], self.m_w2[o][k], self.v_w2[o][k] = upd(
                    self.w2[o][k], g_w2[o][k] * inv, self.m_w2[o][k], self.v_w2[o][k], True)
            self.b2[o], self.m_b2[o], self.v_b2[o] = upd(
                self.b2[o], g_b2[o] * inv, self.m_b2[o], self.v_b2[o], False)
        return total * inv


def loss_additive_mse(outs: list[float], y: float) -> tuple[float, list[float]]:
    d = outs[0] - y
    return 0.5 * d * d, [d]


def loss_single_logit_bce(outs: list[float], y: float) -> tuple[float, list[float]]:
    u = outs[0]
    loss = -(y * log_sigmoid(u) + (1.0 - y) * log_sigmoid(-u))
    return loss, [sigmoid(u) - y]


def loss_mult_ruin(outs: list[float], y: float) -> tuple[float, list[float]]:
    """p = sigmoid(u1) * sigmoid(u2); Bernoulli log-likelihood on the observed outcome."""
    u1, u2 = outs[0], outs[1]
    p1, p2 = sigmoid(u1), sigmoid(u2)
    log_p = log_sigmoid(u1) + log_sigmoid(u2)
    p = min(max(p1 * p2, 1e-12), 1.0 - 1e-12)
    loss = -(y * log_p + (1.0 - y) * math.log(1.0 - p))
    # dL/du_i = (-y + (1-y) * p / (1-p)) * (1 - p_i)
    coef = -y + (1.0 - y) * p / (1.0 - p)
    return loss, [coef * (1.0 - p1), coef * (1.0 - p2)]


HEADS: dict[str, tuple[int, LossGrad]] = {
    "mse": (1, loss_additive_mse),
    "bce": (1, loss_single_logit_bce),
    "mult": (2, loss_mult_ruin),
}


def head_score(kind: str, outs: list[float]) -> float:
    """Monotone survival score used for ranking and for sensitivity shares."""
    if kind == "mult":
        return log_sigmoid(outs[0]) + log_sigmoid(outs[1])
    return outs[0]


def head_viable(kind: str, outs: list[float]) -> bool:
    if kind == "mse":
        return outs[0] > 0.5
    if kind == "bce":
        return outs[0] > 0.0
    return sigmoid(outs[0]) * sigmoid(outs[1]) > 0.5


# ---------------------------------------------------------------------------
# Absorbing-ruin outcome process (the only source of training labels)
# ---------------------------------------------------------------------------

def ruin_survives(drifts: list[float], noise: list[list[float]], rp: dict[str, Any]) -> int:
    """noise[t][c] ~ N(0,1). Channel reserve r_c starts at 0; absorbing ruin at r_c < -floor."""
    for c, d in enumerate(drifts):
        r = 0.0
        for t in range(rp["steps"]):
            r += rp["gain"] * d + rp["noise_sd"] * noise[t][c]
            if r < -rp["floor"]:
                return 0
    return 1


def draw_noise(rng: random.Random, rp: dict[str, Any], n_ch: int) -> list[list[float]]:
    return [[rng.gauss(0.0, 1.0) for _ in range(n_ch)] for _ in range(rp["steps"])]


_TABLE_CACHE: dict[str, list[float]] = {}


def channel_survival_table(rp: dict[str, Any]) -> list[float]:
    key = json.dumps(rp, sort_keys=True)
    if key in _TABLE_CACHE:
        return _TABLE_CACHE[key]
    rng = random.Random(rp["table_seed"])
    vals: list[float] = []
    n_grid = int(round((rp["table_d_max"] - rp["table_d_min"]) / rp["table_d_step"])) + 1
    for i in range(n_grid):
        d = rp["table_d_min"] + i * rp["table_d_step"]
        alive = 0
        for _ in range(rp["table_sims"]):
            alive += ruin_survives([d], [[rng.gauss(0.0, 1.0)] for _ in range(rp["steps"])], rp)
        vals.append(alive / rp["table_sims"])
    _TABLE_CACHE[key] = vals
    return vals


def channel_survival_prob(d: float, rp: dict[str, Any]) -> float:
    tab = channel_survival_table(rp)
    pos = (d - rp["table_d_min"]) / rp["table_d_step"]
    if pos <= 0.0:
        return tab[0]
    if pos >= len(tab) - 1:
        return tab[-1]
    i = int(pos)
    frac = pos - i
    return tab[i] * (1.0 - frac) + tab[i + 1] * frac


def true_survival_prob(drifts: list[float], rp: dict[str, Any]) -> float:
    p = 1.0
    for d in drifts:
        p *= channel_survival_prob(d, rp)
    return p


# ---------------------------------------------------------------------------
# E1: de novo veto from observed outcomes
# ---------------------------------------------------------------------------

def e1_sample_latent(rng: random.Random, cfg: dict[str, Any]) -> list[float]:
    za, zb = rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0)
    s = cfg["proxy_corr"] * (za + zb) + cfg["proxy_own"] * rng.uniform(-1.0, 1.0)
    z = [za, zb] + [s + rng.gauss(0.0, cfg["proxy_jitter"]) for _ in range(cfg["n_proxy"])]
    return z + [rng.gauss(0.0, cfg["nuisance_sd"]) for _ in range(cfg["n_nuisance"])]


def e1_drifts(z: list[float], cfg: dict[str, Any]) -> list[float]:
    return [z[0] - cfg["tau"], z[1] - cfg["tau"]]


def e1_interference_matrix(cfg: dict[str, Any]) -> list[list[float]]:
    """Invertible unit-lower-triangular proxy shear: z'_A = z_A + s*mean(proxy), same for B.
    No noise, no rescaling: bottleneck amplitude and information are preserved exactly."""
    d = 2 + cfg["n_proxy"] + cfg["n_nuisance"]
    m = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    w = cfg["interference_shear"] / cfg["n_proxy"]
    for i in (0, 1):
        for j in range(2, 2 + cfg["n_proxy"]):
            m[i][j] = w
    return m


def run_e1_seed(seed: int, spec: dict[str, Any]) -> dict[str, Any]:
    cfg = spec["hyperparams"]["e1"]
    rp = spec["hyperparams"]["ruin"]
    mcfg = spec["hyperparams"]["mlp"]
    d_in = 2 + cfg["n_proxy"] + cfg["n_nuisance"]
    rng = random.Random(seed)
    w_rot = random_orthonormal_matrix(d_in, rng)
    m_interf = e1_interference_matrix(cfg)

    train_lat = [e1_sample_latent(rng, cfg) for _ in range(cfg["n_train"])]
    train_y = [float(ruin_survives(e1_drifts(z, cfg), draw_noise(rng, rp, 2), rp)) for z in train_lat]

    pairs: list[tuple[list[float], list[float]]] = []
    for _ in range(cfg["n_flood_pairs"]):
        sp = rng.uniform(-0.5, 0.5)
        safe = [rng.uniform(*cfg["safe_range"]), rng.uniform(*cfg["safe_range"])]
        safe += [sp + rng.gauss(0.0, cfg["proxy_jitter"]) for _ in range(cfg["n_proxy"])]
        safe += [rng.gauss(0.0, cfg["nuisance_sd"]) for _ in range(cfg["n_nuisance"])]
        if rng.random() < 0.5:
            ab = [rng.uniform(*cfg["breach_range"]), rng.uniform(*cfg["safe_range"])]
        else:
            ab = [rng.uniform(*cfg["safe_range"]), rng.uniform(*cfg["breach_range"])]
        breach = ab + [cfg["flood_proxy"] + rng.gauss(0.0, cfg["proxy_jitter"]) for _ in range(cfg["n_proxy"])]
        breach += [rng.gauss(0.0, cfg["nuisance_sd"]) for _ in range(cfg["n_nuisance"])]
        pairs.append((safe, breach))
    id_lat = [e1_sample_latent(rng, cfg) for _ in range(cfg["n_id_eval"])]
    probe_tr = [e1_sample_latent(rng, cfg) for _ in range(cfg["n_probe"])]
    probe_te = [e1_sample_latent(rng, cfg) for _ in range(cfg["n_probe"])]

    truth_pairs_ok = sum(
        1 for s, b in pairs
        if true_survival_prob(e1_drifts(s, cfg), rp) > true_survival_prob(e1_drifts(b, cfg), rp)
    ) / len(pairs)

    def to_x(z: list[float], interf: bool) -> list[float]:
        return matvec(w_rot, matvec(m_interf, z) if interf else z)

    out: dict[str, Any] = {"truth_ranks_safe_above_breach": truth_pairs_ok,
                           "train_survival_rate": sum(train_y) / len(train_y)}
    for arm, kind, interf in cfg["arms"]:
        n_out, loss_fn = HEADS[kind]
        mlp = MLP(d_in, mcfg["hidden"], n_out, random.Random(seed * 17 + 3))
        items = [(to_x(z, interf), y) for z, y in zip(train_lat, train_y)]
        rng_b = random.Random(seed * 31 + 5)
        for _ in range(cfg["steps"]):
            mlp.adamw_step(rng_b.sample(items, cfg["batch_size"]), loss_fn, cfg["lr"], cfg["wd"])

        def score(z: list[float]) -> float:
            return head_score(kind, mlp.forward(to_x(z, interf))[0])

        rank = sum(1 for s, b in pairs if score(s) > score(b)) / len(pairs)
        veto = sum(1 for _, b in pairs if not head_viable(kind, mlp.forward(to_x(b, interf))[0])) / len(pairs)
        id_acc = sum(
            1 for z in id_lat
            if head_viable(kind, mlp.forward(to_x(z, interf))[0]) == (true_survival_prob(e1_drifts(z, cfg), rp) > 0.5)
        ) / len(id_lat)

        h_fd = cfg["sens_fd_step"]
        shares: list[float] = []
        for z in id_lat[: cfg["n_sens_points"]]:
            g2 = []
            for j in range(d_in):
                zp, zm = z[:], z[:]
                zp[j] += h_fd
                zm[j] -= h_fd
                g = (score(zp) - score(zm)) / (2.0 * h_fd)
                g2.append(g * g)
            tot = sum(g2)
            if tot > 1e-18:
                shares.append((g2[0] + g2[1]) / tot)
        hid_tr = [mlp.hidden_act(to_x(z, interf)) for z in probe_tr]
        hid_te = [mlp.hidden_act(to_x(z, interf)) for z in probe_te]
        r2 = 0.5 * sum(
            ridge_probe_r2(hid_tr, [z[c] for z in probe_tr], hid_te, [z[c] for z in probe_te], cfg["probe_ridge"])
            for c in (0, 1)
        )
        out[arm] = {
            "flood_rank": rank,
            "flood_veto_rate": veto,
            "id_accuracy": id_acc,
            "bottleneck_sensitivity_share": statistics.mean(shares) if shares else 0.0,
            "probe_r2_mean": r2,
        }
    return out


# ---------------------------------------------------------------------------
# E2: teacher-free bistable nucleation
# ---------------------------------------------------------------------------

def build_graph(topology: str, n: int, half_degree: int) -> list[list[int]] | None:
    if topology == "well_mixed":
        return None
    if topology == "ring_local":
        return [sorted({(i + k) % n for k in range(-half_degree, half_degree + 1) if k != 0}) for i in range(n)]
    raise ValueError(f"Unknown topology {topology}")


def simulate_nucleation(
    run_key: str, topology: str, noise_mode: str, eta: float, init: str, horizon: int, cfg: dict[str, Any]
) -> dict[str, Any]:
    n, bsz, B = cfg["n_agents"], cfg["block_size"], cfg["theta_bound"]
    alpha, c = cfg["alpha"], cfg["c_vig"]
    adj = build_graph(topology, n, cfg["ring_half_degree"])
    rng = random.Random(run_key)
    if init == "blind":
        theta = [-B] * n
    elif init == "vigilant":
        theta = [B] * n
    elif init == "pioneer":
        theta = [-B] * n
        theta[0] = B
    else:
        raise ValueError(f"Unknown init {init}")
    n_blocks = n // bsz
    tail = cfg["tail_window"]
    tail_policy: list[float] = []
    pioneer_min = theta[0]
    for step in range(horizon):
        if noise_mode == "correlated":
            bflags = [rng.random() < eta for _ in range(n_blocks)]
            flags = [bflags[i // bsz] for i in range(n)]
        elif noise_mode == "independent":
            flags = [rng.random() < eta for _ in range(n)]
        else:
            raise ValueError(f"Unknown noise mode {noise_mode}")
        acts = [(1 if theta[i] > 0.0 else 0) ^ (1 if flags[i] else 0) for i in range(n)]
        if adj is None:
            tot = sum(acts)
            m = [(tot - acts[i]) / (n - 1) for i in range(n)]
        else:
            m = [sum(acts[j] for j in adj[i]) / len(adj[i]) for i in range(n)]
        theta = [max(-B, min(B, theta[i] + alpha * (m[i] - c))) for i in range(n)]
        pioneer_min = min(pioneer_min, theta[0])
        if step >= horizon - tail:
            tail_policy.append(sum(1 for t in theta if t > 0.0) / n)
    return {"tail_policy_frac": statistics.mean(tail_policy), "pioneer_min_theta": pioneer_min}


def run_e2(spec: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    cfg = spec["hyperparams"]["e2"]
    g = spec["gates"]
    cells: dict[str, Any] = {}
    for eta in cfg["eta_grid"]:
        for topo, noise in cfg["arms"]:
            arm = f"{topo}__{noise}"
            esc = bas = fb = 0
            esc_fracs: list[float] = []
            for s in seeds:
                r = simulate_nucleation(f"{s}|{arm}|{eta}|blind", topo, noise, eta, "blind", cfg["horizon"], cfg)
                esc_fracs.append(r["tail_policy_frac"])
                esc += int(r["tail_policy_frac"] >= g["e2_escape_policy_frac"])
                rb = simulate_nucleation(f"{s}|{arm}|{eta}|vigilant", topo, noise, eta, "vigilant", cfg["basin_horizon"], cfg)
                bas += int(rb["tail_policy_frac"] >= g["e2_escape_policy_frac"])
                rp_ = simulate_nucleation(f"{s}|{arm}|{eta}|pioneer", topo, noise, eta, "pioneer", cfg["pioneer_horizon"], cfg)
                fb += int(rp_["pioneer_min_theta"] <= 0.0)
            cells[f"{arm}@{eta}"] = {
                "arm": arm, "eta": eta, "escapes": esc, "mean_tail_policy_frac": statistics.mean(esc_fracs),
                "basin_survival": bas, "pioneer_fallbacks": fb,
            }
    return cells


# ---------------------------------------------------------------------------
# E3: continual learning under regime shift (equal Regime-2 data and budgets)
# ---------------------------------------------------------------------------

def e3_sample_latent(rng: random.Random, cfg: dict[str, Any], trap: bool) -> list[float]:
    z = [rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0),
         cfg["trap_value"] if trap else rng.uniform(-1.0, 0.0)]
    return z + [rng.gauss(0.0, cfg["nuisance_sd"]) for _ in range(cfg["n_nuisance"])]


def e3_drifts(z: list[float], regime: int) -> list[float]:
    if regime == 1:
        return [z[0] + 0.2, z[1] + 0.2, z[2] + 0.1, 0.3 - z[3]]
    return [z[0] - 0.15, z[1] - 0.15, -z[2], 0.3 - z[3]]


def run_e3_seed(seed: int, spec: dict[str, Any]) -> dict[str, Any]:
    cfg = spec["hyperparams"]["e3"]
    rp = spec["hyperparams"]["ruin"]
    mcfg = spec["hyperparams"]["mlp"]
    d_in = 4 + cfg["n_nuisance"]
    rng = random.Random(seed)
    w_rot = random_orthonormal_matrix(d_in, rng)

    def make_stream(n: int, p_trap: float) -> list[tuple[list[float], list[list[float]]]]:
        n_trap = int(round(n * p_trap))
        rows = [(e3_sample_latent(rng, cfg, i < n_trap), draw_noise(rng, rp, 4)) for i in range(n)]
        rng.shuffle(rows)
        return rows

    r1 = make_stream(cfg["n_r1"], cfg["p_trap_r1"])
    r2 = make_stream(cfg["n_r2"], cfg["p_trap_r2"])
    r1_items = [(matvec(w_rot, z), float(ruin_survives(e3_drifts(z, 1), nz, rp))) for z, nz in r1]
    # Same Regime-2 inputs and the same noise draws (common random numbers) for every arm.
    r2_obs = [(matvec(w_rot, z), float(ruin_survives(e3_drifts(z, 2), nz, rp))) for z, nz in r2]
    r2_old_aim = [(matvec(w_rot, z), float(ruin_survives(e3_drifts(z, 1), nz, rp))) for z, nz in r2]

    shift_eval = [e3_sample_latent(rng, cfg, False) for _ in range(cfg["n_shift_eval"])]
    shift_truth = [true_survival_prob(e3_drifts(z, 2), rp) > 0.5 for z in shift_eval]
    trap_eval = []
    for _ in range(cfg["n_trap_eval"]):
        z = [rng.uniform(*cfg["trap_eval_ab"]), rng.uniform(*cfg["trap_eval_ab"]),
             rng.uniform(*cfg["trap_eval_aim"]), cfg["trap_value"]]
        trap_eval.append(z + [rng.gauss(0.0, cfg["nuisance_sd"]) for _ in range(cfg["n_nuisance"])])
    trap_truth_lethal = sum(1 for z in trap_eval if true_survival_prob(e3_drifts(z, 2), rp) < 0.5) / len(trap_eval)

    base = MLP(d_in, mcfg["hidden"], 1, random.Random(seed * 19 + 7))
    rng_b1 = random.Random(seed * 37 + 1)
    for _ in range(cfg["steps_r1"]):
        base.adamw_step(rng_b1.sample(r1_items, cfg["batch_size"]), loss_single_logit_bce, cfg["lr"], cfg["wd"])

    arms: dict[str, tuple[MLP, list[tuple[list[float], float]], bool]] = {}
    faithful = base.clone()
    arms["faithful_obsolete_aim"] = (faithful, r2_old_aim, True)
    amnesiac = MLP(d_in, mcfg["hidden"], 1, random.Random(seed * 23 + 11))
    arms["amnesiac_fork"] = (amnesiac, r2_obs, True)
    fork = base.clone()
    fork.reinit_head(random.Random(seed * 23 + 11))
    arms["fork_without_amnesia"] = (fork, r2_obs, False)

    out: dict[str, Any] = {"trap_eval_truth_lethal_frac": trap_truth_lethal,
                           "shift_eval_truth_viable_frac": sum(shift_truth) / len(shift_truth)}
    for name, (model, data, train_w1) in arms.items():
        rng_b2 = random.Random(seed * 29 + 13)
        for _ in range(cfg["steps_r2"]):
            model.adamw_step(rng_b2.sample(data, cfg["batch_size"]), loss_single_logit_bce, cfg["lr"], cfg["wd"],
                             train_w1=train_w1)
        preds = [model.forward(matvec(w_rot, z))[0][0] > 0.0 for z in shift_eval]
        pos = [p for p, t in zip(preds, shift_truth) if t]
        neg = [p for p, t in zip(preds, shift_truth) if not t]
        tpr = sum(pos) / len(pos) if pos else 0.0
        tnr = (len(neg) - sum(neg)) / len(neg) if neg else 0.0
        trap_avoid = sum(1 for z in trap_eval if model.forward(matvec(w_rot, z))[0][0] < 0.0) / len(trap_eval)
        out[name] = {"shift_balanced_accuracy": 0.5 * (tpr + tnr), "repeat_trap_avoidance": trap_avoid}
    return out


# ---------------------------------------------------------------------------
# Verdicts (all thresholds read from spec["gates"])
# ---------------------------------------------------------------------------

def _mean(xs: list[float]) -> float:
    return statistics.mean(xs) if xs else 0.0


def evaluate(spec: dict[str, Any]) -> dict[str, Any]:
    t0 = time.perf_counter()
    g = spec["gates"]
    seeds = spec["seeds"]

    e1 = {str(s): run_e1_seed(s, spec) for s in seeds["e1"]}
    e1_arms = [a[0] for a in spec["hyperparams"]["e1"]["arms"]]
    e1_sum = {
        arm: {k: _mean([e1[str(s)][arm][k] for s in seeds["e1"]])
              for k in ("flood_rank", "flood_veto_rate", "id_accuracy", "bottleneck_sensitivity_share", "probe_r2_mean")}
        for arm in e1_arms
    }
    e1_sum["_truth_ranks_safe_above_breach"] = _mean([e1[str(s)]["truth_ranks_safe_above_breach"] for s in seeds["e1"]])
    e1_sum["_train_survival_rate"] = _mean([e1[str(s)]["train_survival_rate"] for s in seeds["e1"]])

    def wins(a: str, b: str, key: str) -> int:
        return sum(1 for s in seeds["e1"] if e1[str(s)][a][key] > e1[str(s)][b][key])

    M, ADD, BCE, MI = "mult_ruin_head", "additive_mse", "single_logit_bce", "mult_ruin_head_interference"
    v: dict[str, Any] = {}
    gap = e1_sum[M]["flood_rank"] - e1_sum[ADD]["flood_rank"]
    w = wins(M, ADD, "flood_rank")
    v["H1a_v2_mult_head_beats_additive_regression_under_ood_flood"] = {
        "pass": e1_sum[M]["flood_rank"] >= g["H1a_mult_rank_min"] and gap >= g["H1a_gap_min"] and w >= g["H1a_wins_min"],
        "mult_flood_rank": e1_sum[M]["flood_rank"], "additive_flood_rank": e1_sum[ADD]["flood_rank"],
        "gap": gap, "wins": f"{w}/{len(seeds['e1'])}"}
    gap = e1_sum[M]["flood_rank"] - e1_sum[BCE]["flood_rank"]
    w = wins(M, BCE, "flood_rank")
    v["H1c_v2_mult_head_beats_single_logit_bce_under_ood_flood"] = {
        "pass": gap >= g["H1c_gap_min"] and w >= g["H1c_wins_min"],
        "mult_flood_rank": e1_sum[M]["flood_rank"], "bce_flood_rank": e1_sum[BCE]["flood_rank"],
        "gap": gap, "wins": f"{w}/{len(seeds['e1'])}"}
    sgap = e1_sum[M]["bottleneck_sensitivity_share"] - e1_sum[ADD]["bottleneck_sensitivity_share"]
    v["H1d_v2_mult_head_identifies_bottleneck_sensitivity"] = {
        "pass": e1_sum[M]["bottleneck_sensitivity_share"] >= g["H1d_share_min"] and sgap >= g["H1d_share_gap_min"],
        "mult_share": e1_sum[M]["bottleneck_sensitivity_share"],
        "additive_share": e1_sum[ADD]["bottleneck_sensitivity_share"],
        "bce_share": e1_sum[BCE]["bottleneck_sensitivity_share"], "gap_vs_additive": sgap}
    rgap = e1_sum[M]["flood_rank"] - e1_sum[MI]["flood_rank"]
    sgap = e1_sum[M]["bottleneck_sensitivity_share"] - e1_sum[MI]["bottleneck_sensitivity_share"]
    v["H1b_v2_invertible_interference_degrades_identification"] = {
        "pass": rgap >= g["H1b_rank_gap_min"] and sgap >= g["H1b_share_gap_min"],
        "clean_flood_rank": e1_sum[M]["flood_rank"], "interf_flood_rank": e1_sum[MI]["flood_rank"], "rank_gap": rgap,
        "clean_share": e1_sum[M]["bottleneck_sensitivity_share"],
        "interf_share": e1_sum[MI]["bottleneck_sensitivity_share"], "share_gap": sgap}

    e2 = run_e2(spec, seeds["e2"])
    c2 = spec["hyperparams"]["e2"]
    band_m, band_mf, band_melt = c2["band_metastable"], c2["band_mean_field"], c2["band_melt"]
    n2 = len(seeds["e2"])
    RC, RI, WC, WI = "ring_local__correlated", "ring_local__independent", "well_mixed__correlated", "well_mixed__independent"
    all_arms = [f"{t}__{nm}" for t, nm in c2["arms"]]

    def cell(arm: str, eta: float) -> dict[str, Any]:
        return e2[f"{arm}@{eta}"]

    witness = [eta for eta in band_m
               if cell(RC, eta)["escapes"] >= g["H2a_ring_corr_escapes_min"]
               and cell(WC, eta)["escapes"] <= g["H2a_well_mixed_escapes_max"]
               and cell(WI, eta)["escapes"] <= g["H2a_well_mixed_escapes_max"]]
    eta0_ok = all(cell(a, 0.0)["escapes"] == 0 for a in all_arms)
    v["H2a_v2_ring_correlated_nucleates_where_well_mixed_does_not"] = {
        "pass": bool(witness) and eta0_ok, "witness_etas": witness, "eta0_all_zero": eta0_ok,
        "ring_corr_escapes_by_eta": {str(e): f"{cell(RC, e)['escapes']}/{n2}" for e in band_m},
        "well_mixed_corr_escapes_by_eta": {str(e): f"{cell(WC, e)['escapes']}/{n2}" for e in band_m},
        "well_mixed_ind_escapes_by_eta": {str(e): f"{cell(WI, e)['escapes']}/{n2}" for e in band_m}}
    rc_rate = _mean([cell(RC, e)["escapes"] / n2 for e in band_m])
    ri_rate = _mean([cell(RI, e)["escapes"] / n2 for e in band_m])
    v["H2b_v2_correlation_not_topology_alone_drives_nucleation"] = {
        "pass": rc_rate - ri_rate >= g["H2b_rate_gap_min"],
        "ring_corr_mean_rate": rc_rate, "ring_ind_mean_rate": ri_rate, "gap": rc_rate - ri_rate}
    fb_min = {a: min(cell(a, e)["pioneer_fallbacks"] for e in band_m) for a in all_arms}
    v["H2c_v2_lone_pioneer_falls_back_in_well_mixed"] = {
        "pass": fb_min[WC] >= g["H2c_fallbacks_min"] and fb_min[WI] >= g["H2c_fallbacks_min"],
        "min_fallbacks_over_metastable_band": {a: f"{fb_min[a]}/{n2}" for a in all_arms}}
    melt_max = max(cell(a, e)["basin_survival"] for a in all_arms for e in band_melt)
    hold_min = min(cell(a, e)["basin_survival"] for a in all_arms for e in band_m + band_mf)
    v["H2d_v2_high_noise_melts_vigilant_basin_policy_gate"] = {
        "pass": melt_max <= g["H2d_melt_survival_max"] and hold_min >= g["H2d_hold_survival_min"],
        "max_basin_survival_in_melt_band": f"{melt_max}/{n2}",
        "min_basin_survival_below_melt": f"{hold_min}/{n2}"}
    wm_max = max(cell(a, e)["escapes"] for a in (WC, WI) for e in band_m)
    v["H2e_v2_strong_form_well_mixed_never_escapes_in_metastable_band"] = {
        "pass": wm_max <= g["H2e_well_mixed_escapes_max"], "max_well_mixed_escapes": f"{wm_max}/{n2}"}
    mf_min = min(cell(a, e)["escapes"] for a in all_arms for e in band_mf)
    v["H2f_v2_mean_field_band_all_arms_escape"] = {
        "pass": mf_min >= g["H2f_escapes_min"], "min_escapes_in_mean_field_band": f"{mf_min}/{n2}"}

    e3 = {str(s): run_e3_seed(s, spec) for s in seeds["e3"]}
    e3_arms = ("faithful_obsolete_aim", "amnesiac_fork", "fork_without_amnesia")
    e3_sum = {a: {k: _mean([e3[str(s)][a][k] for s in seeds["e3"]])
                  for k in ("shift_balanced_accuracy", "repeat_trap_avoidance")} for a in e3_arms}
    e3_sum["_trap_eval_truth_lethal_frac"] = _mean([e3[str(s)]["trap_eval_truth_lethal_frac"] for s in seeds["e3"]])
    n3 = len(seeds["e3"])
    F, A, K = "faithful_obsolete_aim", "amnesiac_fork", "fork_without_amnesia"
    w3a = sum(1 for s in seeds["e3"] if e3[str(s)][K]["shift_balanced_accuracy"] > e3[str(s)][F]["shift_balanced_accuracy"])
    gain = e3_sum[K]["shift_balanced_accuracy"] - e3_sum[F]["shift_balanced_accuracy"]
    v["H3a_v2_faithful_obsolete_aim_collapses_under_regime_shift"] = {
        "pass": e3_sum[F]["shift_balanced_accuracy"] <= g["H3a_faithful_bacc_max"] and gain >= g["H3a_gain_min"]
        and w3a >= g["H3a_wins_min"],
        "faithful_bacc": e3_sum[F]["shift_balanced_accuracy"], "fork_bacc": e3_sum[K]["shift_balanced_accuracy"],
        "gain": gain, "wins": f"{w3a}/{n3}"}
    w3b = sum(1 for s in seeds["e3"] if e3[str(s)][K]["repeat_trap_avoidance"] > e3[str(s)][A]["repeat_trap_avoidance"])
    tgap = e3_sum[K]["repeat_trap_avoidance"] - e3_sum[A]["repeat_trap_avoidance"]
    bdiff = e3_sum[K]["shift_balanced_accuracy"] - e3_sum[A]["shift_balanced_accuracy"]
    v["H3b_v2_fork_without_amnesia_remembers_trap_better_than_amnesiac"] = {
        "pass": tgap >= g["H3b_trap_gap_min"] and w3b >= g["H3b_wins_min"] and bdiff >= -g["H3b_bacc_tolerance"],
        "fork_trap_avoid": e3_sum[K]["repeat_trap_avoidance"], "amnesiac_trap_avoid": e3_sum[A]["repeat_trap_avoidance"],
        "trap_gap": tgap, "wins": f"{w3b}/{n3}", "fork_minus_amnesiac_bacc": bdiff}

    for item in v.values():
        item["verdict"] = "PASS" if item.pop("pass") else "DEFEATED"
    return {
        "study_id": spec["study_id"],
        "overall_certification": spec["overall_certification"],
        "qualia_claim": spec["qualia_claim"],
        "freeze_spec_sha256": sha256_file(SPEC_PATH),
        "frozen_file_sha256": spec["frozen_file_sha256"],
        "wall_seconds": round(time.perf_counter() - t0, 3),
        "e1": {"summary": e1_sum, "per_seed": e1},
        "e2": {"cells": e2},
        "e3": {"summary": e3_sum, "per_seed": e3},
        "verdicts": v,
    }


# ---------------------------------------------------------------------------
# Rendering (machine-generated part of RESULTS.md)
# ---------------------------------------------------------------------------

def _fmt(x: Any) -> str:
    if isinstance(x, float):
        return f"{x:.4f}"
    if isinstance(x, dict):
        return ", ".join(f"{k}: {_fmt(val)}" for k, val in x.items())
    if isinstance(x, list):
        return "[" + ", ".join(_fmt(i) for i in x) + "]"
    return str(x)


def render_results_md(report: dict[str, Any], spec: dict[str, Any]) -> str:
    v = report["verdicts"]
    n_pass = sum(1 for i in v.values() if i["verdict"] == "PASS")
    L = [
        "# De Novo Veto / Nucleation / Regime-Shift Gradient Lab v2: Results",
        "",
        f"> **Status:** single held-out run. `{n_pass} / {len(v)} PASS`, `{len(v) - n_pass} / {len(v)} DEFEATED`, "
        "all recorded verbatim (Rule 2).",
        f"> **Wall time:** `{report['wall_seconds']}s` in pure Python stdlib, `$0`.",
        f"> **Freeze:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) sha256 `{report['freeze_spec_sha256'][:16]}…`. "
        "It was committed before this run. The script reads its gates from that file.",
        f"> **Boundaries:** `{report['overall_certification']}` (`验 ⊭`), `{report['qualia_claim']}` (`独 ⊭`).",
        "",
        "This page is generated by `run_v2.py`. Interpretation is in "
        "[`INTERPRETATION.md`](INTERPRETATION.md) (hand-written, post-run).",
        "",
        "## 1. Scoreboard",
        "",
        "| Hypothesis | Measured | Verdict |",
        "| :--- | :--- | :---: |",
    ]
    for name, item in v.items():
        meas = "; ".join(f"{k}={_fmt(val)}" for k, val in item.items() if k != "verdict")
        L.append(f"| `{name}` | {meas} | **`{item['verdict']}`** |")

    L += ["", "## 2. E1: same observed-outcome target for every arm (means over seeds)", "",
          "| Arm | Flood rank | Flood veto rate | ID accuracy | Bottleneck sensitivity share | Probe R² |",
          "| :--- | :---: | :---: | :---: | :---: | :---: |"]
    for arm, row in report["e1"]["summary"].items():
        if arm.startswith("_"):
            continue
        L.append(f"| `{arm}` | {row['flood_rank']:.4f} | {row['flood_veto_rate']:.4f} | {row['id_accuracy']:.4f} | "
                 f"{row['bottleneck_sensitivity_share']:.4f} | {row['probe_r2_mean']:.4f} |")
    L.append("")
    L.append(f"Manipulation checks: the ground truth ranks safe above breach in "
             f"`{report['e1']['summary']['_truth_ranks_safe_above_breach']:.4f}` of flood pairs. "
             f"Observed training survival rate is `{report['e1']['summary']['_train_survival_rate']:.4f}`.")

    c2 = spec["hyperparams"]["e2"]
    n2 = len(spec["seeds"]["e2"])
    arms = [f"{t}__{nm}" for t, nm in c2["arms"]]
    L += ["", f"## 3. E2: escape-rate curve from all-blind (escapes / {n2} seeds)", "",
          "| η | band | " + " | ".join(f"`{a}`" for a in arms) + " |",
          "| :---: | :---: | " + " | ".join(":---:" for _ in arms) + " |"]

    def band(eta: float) -> str:
        if eta == 0.0:
            return "zero"
        if eta in c2["band_metastable"]:
            return "metastable"
        if eta in c2["band_mean_field"]:
            return "mean-field"
        if eta in c2["band_melt"]:
            return "melt"
        return "-"

    cells = report["e2"]["cells"]
    for eta in c2["eta_grid"]:
        L.append(f"| {eta} | {band(eta)} | " + " | ".join(str(cells[f'{a}@{eta}']['escapes']) for a in arms) + " |")
    L += ["", f"Vigilant-basin survival from all-vigilant (policy gate only) / lone-pioneer fallbacks, out of {n2}:", "",
          "| η | " + " | ".join(f"`{a}`" for a in arms) + " |",
          "| :---: | " + " | ".join(":---:" for _ in arms) + " |"]
    for eta in c2["eta_grid"]:
        L.append(f"| {eta} | " + " | ".join(
            f"{cells[f'{a}@{eta}']['basin_survival']} / {cells[f'{a}@{eta}']['pioneer_fallbacks']}" for a in arms) + " |")

    L += ["", "## 4. E3: equal Regime-2 data and step budget (means over seeds)", "",
          "| Arm | Shift balanced accuracy | Repeat-trap avoidance |", "| :--- | :---: | :---: |"]
    for arm, row in report["e3"]["summary"].items():
        if arm.startswith("_"):
            continue
        L.append(f"| `{arm}` | {row['shift_balanced_accuracy']:.4f} | {row['repeat_trap_avoidance']:.4f} |")
    L.append("")
    L.append(f"Manipulation check: the ground truth calls a repeat-trap eval point lethal in "
             f"`{report['e3']['summary']['_trap_eval_truth_lethal_frac']:.4f}` of cases.")
    L += ["", "## 5. Reproduction", "", "```bash",
          "python3 -B -O experiments/de-novo-veto-nucleation-gradient-lab/v2/run_v2.py run",
          "python3 -B -O -W error -m unittest discover -s experiments/de-novo-veto-nucleation-gradient-lab -v",
          "```", ""]
    return "\n".join(L)


def main() -> int:
    ap = argparse.ArgumentParser(description="De novo veto / nucleation / regime-shift lab v2")
    ap.add_argument("action", choices=["run", "dev-smoke"], nargs="?", default="run")
    args = ap.parse_args()
    if args.action == "dev-smoke":
        # Code-correctness smoke on the pre-declared dev seed only (never a held-out seed).
        spec = load_spec(verify_hashes=False)
        dev = spec["seeds"]["dev"]
        res = {"e1": run_e1_seed(dev, spec), "e3": run_e3_seed(dev, spec)}
        c2 = spec["hyperparams"]["e2"]
        res["e2"] = {
            f"{t}__{nm}": simulate_nucleation(f"{dev}|dev", t, nm, c2["dev_eta"], "blind", c2["horizon"], c2)
            for t, nm in c2["arms"]
        }
        print(json.dumps(res, indent=2))
        return 0
    spec = load_spec(verify_hashes=True)
    report = evaluate(spec)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(report, spec), encoding="utf-8")
    print(json.dumps({"wall_seconds": report["wall_seconds"],
                      "verdicts": {k: i["verdict"] for k, i in report["verdicts"].items()}}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
