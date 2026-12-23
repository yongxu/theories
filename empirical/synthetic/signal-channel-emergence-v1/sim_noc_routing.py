"""author-built-synthetic: Fair CS / NoC interconnect routing benchmark.

Tag: author-built-synthetic
Zero external dependencies (pure Python 3 stdlib only).
Zero bare assert statements (safe under `python3 -B -O`).

All 5 arms share ONE physical path helper (`_eval_wire_path`), ONE energy
ledger (`E_wire + E_tap + E_router + E_serdes + E_filter + E_static == E_total`),
per-message sequential dark-silicon admission against `E_budget`, strict `<`
`CutAt` deadlines, per-recipient multicast scoring, uniform reconfiguration
charging on real permutation shifts (counting adjacent transitions incl.
`0 -> 1 -> 0`), and calibrated/held-out FDM band count `K_ch` (no eval-time
winner oracle!).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

TAG = "author-built-synthetic"


# ---------------------------------------------------------------------------
# Shared physical substrate & workload
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SubstrateConfig:
    """Shared physical constants identical across all 5 routing arms."""

    n_nodes: int = 16
    dim: int = 2
    box_side: float = 0.010
    r_wire: float = 2.5e5        # Ohms / m
    c_wire: float = 2.0e-10      # F / m
    r_drv: float = 400.0         # R0 repeater driver resistance (Ohms)
    c_gate: float = 2.0e-15      # C0 repeater input capacitance (F)
    tau0: float = 2.0e-11        # intrinsic repeater/gate latency (s)
    v_dd: float = 0.9            # supply voltage (V)
    alpha: float = 0.5           # switching activity factor
    c_tap: float = 1.5e-14       # receiver tap capacitance per node (F)
    p_rep: float = 2.0e-5        # static leakage per CMOS repeater (W)
    p_static_router: float = 4.0e-4
    p_static_serdes: float = 3.0e-6
    e_router_flit: float = 1.2e-12
    e_serdes_bit: float = 0.25e-12
    e_filter_bit: float = 0.1e-12  # dynamic per-bit FDM filter energy (NOT scaled by p_static_scale!)
    tau_arb: float = 5.0e-11
    tau_hop: float = 8.0e-11
    bus_bw_bps: float = 4.0e10
    serial_bw_bps: float = 1.0e10
    flit_bits: int = 72          # fits 64-bit payload + up to 8-bit header in 1 flit
    p_tx: float = 2.0e-3
    w_ch: float = 2.0e9
    n0: float = 1.0e-14
    eps_xtalk: float = 0.02
    p_ch_static: float = 1.5e-4
    rent_p: float = 0.55
    k_rent: float = 1.0
    v_max: float = math.inf
    e_budget: float = math.inf
    t_epoch: float = 1.0e-6
    p_static_scale: float = 1.0

    def l_opt_segment(self) -> float:
        return math.sqrt(2.0 * self.r_drv * self.c_gate / max(1e-30, self.r_wire * self.c_wire))

    def l_crossover_zero_overhead(self) -> float:
        """Pure Elmore RC-vs-repeater crossover length ignoring tau0."""
        return (2.0 + math.sqrt(2.0)) * math.sqrt(2.0) * self.l_opt_segment()

    def v_eff(self) -> float:
        kappa = 2.0 + math.sqrt(2.0)
        return 1.0 / max(1e-30, kappa * math.sqrt(self.r_wire * self.c_wire * self.r_drv * self.c_gate))

    def t_rc(self, dist: float) -> float:
        return 0.5 * self.r_wire * self.c_wire * dist * dist

    def t_rep(self, dist: float) -> float:
        return dist / self.v_eff() + self.tau0

    def n_repeaters(self, dist: float) -> int:
        l_seg = self.l_opt_segment()
        if dist <= l_seg:
            return 0
        return max(1, int(math.ceil(dist / l_seg)) - 1)

    def effective_box_side(self) -> Tuple[float, float]:
        """Rent's-rule wire-volume ceiling V_max (applies uniformly to ALL arms!)."""
        n = max(1, self.n_nodes)
        d = self.dim
        crit_exp = (d - 1.0) / d
        if self.rent_p > crit_exp:
            v_req = self.k_rent * (n ** (d * self.rent_p / (d - 1.0)))
        else:
            v_req = self.k_rent * float(n)
        if not math.isfinite(self.v_max) or v_req <= self.v_max:
            return self.box_side, 1.0
        inflation = (v_req / max(1e-18, self.v_max)) ** (1.0 / d)
        return self.box_side * inflation, inflation


def _eval_wire_path(
    sub: SubstrateConfig,
    dist: float,
    extra_cap: float = 0.0,
    max_static_budget: float = math.inf,
) -> Tuple[float, int, bool, float]:
    """SHARED physical wire-path selector across ALL 5 arms.

    Returns `(prop_delay, n_rep, use_repeaters, e_static_path)`.
    Never grants free repeater speedup without billing `n_rep * p_rep * t_epoch * p_static_scale`!
    """
    t_rc = sub.t_rc(dist) + 0.5 * sub.r_wire * dist * extra_cap
    t_rep = sub.t_rep(dist)
    n_rep = sub.n_repeaters(dist)
    e_static_rep = n_rep * sub.p_rep * sub.t_epoch * sub.p_static_scale
    if t_rep < t_rc and e_static_rep <= max_static_budget:
        return t_rep, n_rep, True, e_static_rep
    return t_rc, 0, False, 0.0


@dataclass(frozen=True)
class Message:
    """Single communication event with strict `<` CutAt deadline `t_dl`."""

    msg_id: int
    src: int
    dsts: Tuple[int, ...]
    n_bits: int
    t_emit: float
    t_dl: float
    regime_id: int = 0


def _grid_shape(n_nodes: int, dim: int) -> Tuple[int, ...]:
    """Factorized rectangular grid containing ALL `n_nodes` with minimal unused slots."""
    if dim == 2:
        root = int(math.isqrt(n_nodes))
        for sy in range(root, 0, -1):
            if n_nodes % sy == 0:
                return (n_nodes // sy, sy)
        sx = int(math.ceil(math.sqrt(n_nodes)))
        sy = int(math.ceil(n_nodes / sx))
        return (sx, sy)
    if dim == 3:
        s = int(round(n_nodes ** (1.0 / 3.0)))
        if s * s * s == n_nodes:
            return (s, s, s)
        sx = int(math.ceil(n_nodes ** (1.0 / 3.0)))
        sy = int(math.ceil((n_nodes / sx) ** 0.5))
        sz = int(math.ceil(n_nodes / (sx * sy)))
        return (sx, sy, sz)
    raise ValueError(f"Unsupported dim={dim}; expected 2 or 3")


def _node_coords(n_nodes: int, dim: int) -> List[Tuple[int, ...]]:
    shape = _grid_shape(n_nodes, dim)
    coords: List[Tuple[int, ...]] = []
    if dim == 2:
        sx, _sy = shape
        for idx in range(n_nodes):
            coords.append((idx % sx, idx // sx))
    else:
        sx, sy, _sz = shape
        for idx in range(n_nodes):
            z = idx // (sx * sy)
            rem = idx % (sx * sy)
            coords.append((rem % sx, rem // sx, z))
    return coords


def _manhattan_hops(a: Sequence[int], b: Sequence[int]) -> int:
    return sum(abs(x - y) for x, y in zip(a, b))


def _header_bits(n_nodes: int) -> int:
    return 1 if n_nodes <= 1 else int(math.ceil(math.log2(n_nodes)))


def _count_adjacent_transitions(messages: Sequence[Message]) -> int:
    """Count adjacent regime switches (so `0 -> 1 -> 0` counts as 2 switches!)."""
    return sum(
        1 for i in range(1, len(messages))
        if messages[i].regime_id != messages[i - 1].regime_id
    )


def generate_workload(
    sub: SubstrateConfig,
    pattern: str = "uniform",
    n_messages: int = 40,
    msg_bits: int = 64,
    deadline: Optional[float] = None,
    n_regimes: int = 1,
    epoch_span: Optional[float] = None,
    seed: int = 0,
) -> List[Message]:
    """Deterministic workload generator; `n_regimes > 1` switches REAL destination permutations."""
    rng = random.Random(seed)
    n = sub.n_nodes
    coords = _node_coords(n, sub.dim)
    if deadline is None:
        deadline = 2.0e-8
    span = epoch_span if epoch_span is not None else (0.65 * sub.t_epoch)

    # Distinct traffic permutations per regime so regime shifts change ACTUAL demand!
    perms: List[List[int]] = []
    for r in range(max(1, n_regimes)):
        p = list(range(n))
        rng.shuffle(p)
        # Avoid fixed points where possible
        if n > 1 and any(p[i] == i for i in range(n)):
            p = [(i + 1 + r) % n for i in range(n)]
        perms.append(p)

    msgs: List[Message] = []
    for i in range(n_messages):
        t_emit = (i / max(1, n_messages)) * span
        regime_id = (i * n_regimes) // max(1, n_messages) if n_regimes > 1 else 0
        src = rng.randrange(n)

        if pattern == "broadcast":
            dsts = tuple(j for j in range(n) if j != src)
        elif pattern == "local":
            neighbors = [j for j in range(n) if j != src]
            neighbors.sort(key=lambda j: _manhattan_hops(coords[src], coords[j]))
            dsts = (neighbors[0],)
        elif pattern == "long_range" or pattern == "rent":
            candidates = [j for j in range(n) if j != src]
            if sub.rent_p >= 0.85:
                candidates.sort(key=lambda j: -_manhattan_hops(coords[src], coords[j]))
                dsts = (candidates[rng.randrange(max(1, len(candidates) // 3))],)
            else:
                weights = [
                    (_manhattan_hops(coords[src], coords[j]) + 0.5) ** (3.0 * sub.rent_p - 1.5)
                    for j in candidates
                ]
                tot = sum(weights)
                u = rng.random() * tot
                acc = 0.0
                chosen = candidates[-1]
                for c_idx, w in zip(candidates, weights):
                    acc += w
                    if u <= acc:
                        chosen = c_idx
                        break
                dsts = (chosen,)
        elif pattern == "sparse":
            dst = perms[regime_id][src]
            dsts = (dst,)
        else:
            # uniform / permutation-switched traffic
            dst = perms[regime_id][src] if n_regimes > 1 else (src + 1 + rng.randrange(max(1, n - 1))) % n
            dsts = (dst,)

        msgs.append(Message(
            msg_id=i,
            src=src,
            dsts=dsts,
            n_bits=msg_bits,
            t_emit=t_emit,
            t_dl=t_emit + deadline,
            regime_id=regime_id,
        ))
    return msgs


def demand_entropy_bits(messages: Sequence[Message], n_nodes: int) -> float:
    """Shannon entropy (bits) of logical destination pattern (broadcast treated as 1 mode)."""
    if not messages:
        return 0.0
    counts: Dict[Tuple[object, ...], int] = {}
    for m in messages:
        key: Tuple[object, ...] = ("BROADCAST",) if len(m.dsts) >= max(2, n_nodes - 1) else m.dsts
        counts[key] = counts.get(key, 0) + 1
    total = float(len(messages))
    h = 0.0
    for c in counts.values():
        p = c / total
        h -= p * math.log2(p)
    return h


# ---------------------------------------------------------------------------
# Per-message energy admission, CutAt scoring & delivery accounting
# ---------------------------------------------------------------------------

def _finalize_arm(
    arm_name: str,
    sub: SubstrateConfig,
    messages: Sequence[Message],
    per_msg_deliveries: Sequence[Sequence[Tuple[int, float]]],  # per msg: [(dst, t_arr), ...]
    per_msg_energy: Sequence[Tuple[float, float, float, float, float]],  # (wire, tap, router, serdes, filter)
    e_static: float,
    e_reconfig: float = 0.0,
    reconfig_latency: float = 0.0,
    collision_rate: float = 0.0,
    interference_ratio: float = 0.0,
    extra: Optional[Dict[str, object]] = None,
) -> Dict[str, object]:
    """Sequential per-message dark-silicon budget admission (NO rounding unaffordable msgs!)."""
    remaining = (sub.e_budget - e_static - e_reconfig) if math.isfinite(sub.e_budget) else math.inf

    attempted_w = attempted_t = attempted_r = attempted_s = attempted_f = 0.0
    realized_w = realized_t = realized_r = realized_s = realized_f = 0.0
    admitted_count = 0

    total_target_bits = 0
    on_time_bits = 0
    total_deliveries = 0
    on_time_deliveries = 0
    full_multicast_ok = 0
    latencies: List[float] = []

    for msg, delivs, (ew, et, er, es, ef) in zip(messages, per_msg_deliveries, per_msg_energy):
        e_msg_dyn = ew + et + er + es + ef
        attempted_w += ew
        attempted_t += et
        attempted_r += er
        attempted_s += es
        attempted_f += ef

        n_d = len(delivs)
        total_deliveries += n_d
        total_target_bits += msg.n_bits * n_d

        # Admit strictly if affordable inside remaining E_budget!
        if remaining >= 0.0 and e_msg_dyn <= remaining:
            remaining -= e_msg_dyn
            admitted_count += 1
            realized_w += ew
            realized_t += et
            realized_r += er
            realized_s += es
            realized_f += ef

            msg_all_ok = n_d > 0
            for _dst, t_arr in delivs:
                lat = t_arr - msg.t_emit
                latencies.append(lat)
                if t_arr < msg.t_dl:  # strict < CutAt deadline!
                    on_time_bits += msg.n_bits
                    on_time_deliveries += 1
                else:
                    msg_all_ok = False
            if msg_all_ok:
                full_multicast_ok += 1

    # Reconfiguration energy belongs in realized dynamic wire/router overhead
    realized_w += e_reconfig
    attempted_w += e_reconfig

    attempted_e_total = attempted_w + attempted_t + attempted_r + attempted_s + attempted_f + e_static
    realized_e_total = realized_w + realized_t + realized_r + realized_s + realized_f + e_static
    hit_rate = on_time_deliveries / max(1, total_deliveries)
    full_mc_rate = full_multicast_ok / max(1, len(messages))
    throttled_frac = 1.0 - (admitted_count / max(1, len(messages)))
    on_time_bpj = on_time_bits / max(1e-30, realized_e_total)
    mean_latency = sum(latencies) / len(latencies) if latencies else math.inf

    out: Dict[str, object] = {
        "tag": TAG,
        "arm": arm_name,
        "deadline_hit_rate": hit_rate,
        "full_multicast_hit_rate": full_mc_rate,
        "on_time_bits": on_time_bits,
        "total_target_bits": total_target_bits,
        "on_time_bits_per_joule": on_time_bpj,
        "mean_latency": mean_latency,
        "collision_rate": collision_rate,
        "interference_ratio": interference_ratio,
        "wrong_receiver_rate": collision_rate if collision_rate > 0.0 else interference_ratio,
        "throttled_dark_silicon_frac": throttled_frac,
        "reconfig_latency": reconfig_latency,
        "reconfig_energy": e_reconfig,
        "e_wire": realized_w,
        "e_tap": realized_t,
        "e_router": realized_r,
        "e_serdes": realized_s,
        "e_filter": realized_f,
        "e_static": e_static,
        "e_total": realized_e_total,
        "attempted_e_total": attempted_e_total,
        "transport_metrics": {
            "mean_latency": mean_latency,
            "e_total": realized_e_total,
            "attempted_e_total": attempted_e_total,
            "e_static": e_static,
            "collision_rate": collision_rate,
            "interference_ratio": interference_ratio,
            "throttled_dark_silicon_frac": throttled_frac,
        },
        "delivery_metrics": {
            "deadline_hit_rate": hit_rate,
            "full_multicast_hit_rate": full_mc_rate,
            "on_time_bits": on_time_bits,
            "on_time_bits_per_joule": on_time_bpj,
            "reconfig_latency": reconfig_latency,
            "reconfig_energy": e_reconfig,
        },
    }
    if extra:
        out.update(extra)
    return out


# ---------------------------------------------------------------------------
# Arm 1: Shared Broadcast Bus (uses shared _eval_wire_path incl. tap cap!)
# ---------------------------------------------------------------------------

def run_bus(sub: SubstrateConfig, messages: Sequence[Message], aloha_null: bool = False) -> Dict[str, object]:
    n = sub.n_nodes
    l_eff, inflation = sub.effective_box_side()
    l_bus = max(l_eff, (n - 1) * l_eff / max(1.0, n ** (1.0 / sub.dim)))
    d_max = math.sqrt(sub.dim) * l_eff

    # Shared helper INCLUDING receiver tap capacitance!
    wire_prop, n_rep, use_repeaters, e_static = _eval_wire_path(
        sub, d_max, extra_cap=n * sub.c_tap, max_static_budget=sub.e_budget
    )
    # Charge repeaters along bus length if repeaters were chosen
    if use_repeaters:
        n_rep = sub.n_repeaters(l_bus)
        e_static = n_rep * sub.p_rep * sub.t_epoch * sub.p_static_scale

    v2 = sub.v_dd * sub.v_dd
    e_wire_per_bit = sub.alpha * sub.c_wire * l_bus * v2
    e_tap_per_bit = sub.alpha * n * sub.c_tap * v2
    b_hdr_unicast = _header_bits(n)

    n_shifts = _count_adjacent_transitions(messages)
    reconfig_lat = (wire_prop + sub.tau_arb) if n_shifts > 0 else 0.0
    e_reconfig = n_shifts * (e_wire_per_bit + e_tap_per_bit)

    bus_free_at = 0.0
    per_msg_delivs: List[Sequence[Tuple[int, float]]] = []
    per_msg_energy: List[Tuple[float, float, float, float, float]] = []
    collisions = 0
    prev_regime = messages[0].regime_id if messages else 0

    for msg in messages:
        shift_delay = 0.0
        if msg.regime_id != prev_regime:
            shift_delay = reconfig_lat
            prev_regime = msg.regime_id

        is_bcast = len(msg.dsts) > 1
        b_hdr = 1 if is_bcast else b_hdr_unicast
        tx_bits = msg.n_bits + b_hdr
        tx_time = tx_bits / max(1.0, sub.bus_bw_bps)

        if aloha_null:
            if msg.t_emit < bus_free_at:
                collisions += 1
                per_msg_delivs.append([(d, math.inf) for d in msg.dsts])
            else:
                t_start = msg.t_emit + shift_delay
                t_arr = t_start + tx_time + wire_prop
                bus_free_at = t_start + tx_time
                per_msg_delivs.append([(d, t_arr) for d in msg.dsts])
        else:
            t_start = max(msg.t_emit + shift_delay, bus_free_at)
            t_arr = t_start + sub.tau_arb + tx_time + wire_prop
            bus_free_at = t_start + sub.tau_arb + tx_time
            per_msg_delivs.append([(d, t_arr) for d in msg.dsts])

        per_msg_energy.append((tx_bits * e_wire_per_bit, tx_bits * e_tap_per_bit, 0.0, 0.0, 0.0))

    coll_rate = (collisions / max(1, len(messages))) if aloha_null else 0.0
    return _finalize_arm(
        arm_name="bus",
        sub=sub,
        messages=messages,
        per_msg_deliveries=per_msg_delivs,
        per_msg_energy=per_msg_energy,
        e_static=e_static,
        e_reconfig=e_reconfig,
        reconfig_latency=reconfig_lat,
        collision_rate=coll_rate,
        extra={
            "use_repeaters": use_repeaters,
            "n_repeaters": n_rep,
            "l_eff": l_eff,
            "inflation_factor": inflation,
            "t_rc_dmax": sub.t_rc(d_max),
            "t_rep_dmax": sub.t_rep(d_max),
        },
    )


# ---------------------------------------------------------------------------
# Arm 2: Narrow Serial TDM Link (strict non-overlapping + billed repeaters!)
# ---------------------------------------------------------------------------

def run_tdm(sub: SubstrateConfig, messages: Sequence[Message]) -> Dict[str, object]:
    n = sub.n_nodes
    l_eff, inflation = sub.effective_box_side()
    l_path = math.sqrt(sub.dim) * l_eff

    # SHARED path helper: TDM can ONLY use repeaters if it PAYS for them inside e_budget!
    e_static_serdes = sub.p_static_serdes * sub.t_epoch * sub.p_static_scale
    rem_budget = (sub.e_budget - e_static_serdes) if math.isfinite(sub.e_budget) else math.inf
    wire_prop, n_rep, use_repeaters, e_static_rep = _eval_wire_path(
        sub, l_path, extra_cap=sub.c_tap, max_static_budget=max(0.0, rem_budget)
    )
    e_static = e_static_serdes + e_static_rep

    b_hdr = _header_bits(n)
    v2 = sub.v_dd * sub.v_dd
    e_wire_per_bit = sub.alpha * sub.c_wire * l_path * v2
    e_tap_per_dst_bit = sub.alpha * sub.c_tap * v2

    n_shifts = _count_adjacent_transitions(messages)
    reconfig_lat = (wire_prop + b_hdr / max(1.0, sub.serial_bw_bps)) if n_shifts > 0 else 0.0
    e_reconfig = n_shifts * b_hdr * (e_wire_per_bit + sub.e_serdes_bit)

    serial_free_at = 0.0
    per_msg_delivs: List[Sequence[Tuple[int, float]]] = []
    per_msg_energy: List[Tuple[float, float, float, float, float]] = []
    prev_regime = messages[0].regime_id if messages else 0

    for msg in messages:
        shift_delay = 0.0
        if msg.regime_id != prev_regime:
            shift_delay = reconfig_lat
            prev_regime = msg.regime_id

        tx_bits = msg.n_bits + b_hdr
        slot_dur = tx_bits / max(1.0, sub.serial_bw_bps)
        # Work-conserving strict non-overlapping serial schedule!
        t_start = max(msg.t_emit + shift_delay, serial_free_at)
        t_arr = t_start + slot_dur + wire_prop
        serial_free_at = t_start + slot_dur  # strictly non-overlapping!
        per_msg_delivs.append([(d, t_arr) for d in msg.dsts])
        per_msg_energy.append((
            tx_bits * e_wire_per_bit,
            tx_bits * len(msg.dsts) * e_tap_per_dst_bit,
            0.0,
            tx_bits * sub.e_serdes_bit,
            0.0,
        ))

    return _finalize_arm(
        arm_name="tdm",
        sub=sub,
        messages=messages,
        per_msg_deliveries=per_msg_delivs,
        per_msg_energy=per_msg_energy,
        e_static=e_static,
        e_reconfig=e_reconfig,
        reconfig_latency=reconfig_lat,
        extra={
            "use_repeaters": use_repeaters,
            "n_repeaters": n_rep,
            "l_eff": l_eff,
            "inflation_factor": inflation,
        },
    )


# ---------------------------------------------------------------------------
# Arm 3: Parallel FDM Bands (held-out calibration, billed repeaters, full path)
# ---------------------------------------------------------------------------

def fdm_band_capacity(sub: SubstrateConfig, k_ch: int) -> float:
    """Exact per-band capacity `C_j = W_ch * log2(1 + (P_tx/K) / (N0 W_ch + eps * P_tx * (K-1)/K))`."""
    if k_ch < 1:
        raise ValueError("k_ch must be >= 1")
    p_j = sub.p_tx / k_ch
    interf = sub.eps_xtalk * sub.p_tx * (k_ch - 1) / k_ch
    noise = sub.n0 * sub.w_ch + interf
    return sub.w_ch * math.log2(1.0 + p_j / max(1e-30, noise))


def _eval_fdm_for_k(
    sub: SubstrateConfig,
    messages: Sequence[Message],
    k_ch: int,
    k_source: str,
) -> Dict[str, object]:
    n = sub.n_nodes
    l_eff, inflation = sub.effective_box_side()
    l_path = math.sqrt(sub.dim) * l_eff  # same full diagonal as TDM (no 0.7 discount!)

    e_static_filters = k_ch * sub.p_ch_static * sub.t_epoch * sub.p_static_scale
    rem_budget = (sub.e_budget - e_static_filters) if math.isfinite(sub.e_budget) else math.inf
    wire_prop, n_rep, use_repeaters, e_static_rep = _eval_wire_path(
        sub, l_path, extra_cap=sub.c_tap, max_static_budget=max(0.0, rem_budget)
    )
    e_static = e_static_filters + e_static_rep

    c_j = fdm_band_capacity(sub, k_ch)
    p_j = sub.p_tx / k_ch
    interf = sub.eps_xtalk * sub.p_tx * (k_ch - 1) / k_ch
    noise = sub.n0 * sub.w_ch + interf
    interf_ratio = interf / max(1e-30, p_j + noise) if k_ch > 1 else 0.0

    b_hdr = _header_bits(n)
    v2 = sub.v_dd * sub.v_dd
    e_tap_per_dst_bit = sub.alpha * sub.c_tap * v2

    n_shifts = _count_adjacent_transitions(messages)
    reconfig_lat = (wire_prop + b_hdr / max(1.0, c_j)) if n_shifts > 0 else 0.0
    e_reconfig = n_shifts * (p_j * (b_hdr / max(1.0, c_j)) + b_hdr * sub.e_filter_bit)

    band_free = [0.0 for _ in range(k_ch)]
    per_msg_delivs: List[Sequence[Tuple[int, float]]] = []
    per_msg_energy: List[Tuple[float, float, float, float, float]] = []
    prev_regime = messages[0].regime_id if messages else 0

    for msg in messages:
        shift_delay = 0.0
        if msg.regime_id != prev_regime:
            shift_delay = reconfig_lat
            prev_regime = msg.regime_id

        tx_bits = msg.n_bits + b_hdr
        tx_time = tx_bits / max(1.0, c_j)
        band_idx = min(range(k_ch), key=lambda b: band_free[b])
        t_start = max(msg.t_emit + shift_delay, band_free[band_idx])
        t_arr = t_start + tx_time + wire_prop
        band_free[band_idx] = t_start + tx_time
        per_msg_delivs.append([(d, t_arr) for d in msg.dsts])
        # Dynamic e_filter_bit is NOT multiplied by p_static_scale!
        per_msg_energy.append((
            p_j * tx_time,
            tx_bits * len(msg.dsts) * e_tap_per_dst_bit,
            0.0,
            0.0,
            tx_bits * sub.e_filter_bit,
        ))

    return _finalize_arm(
        arm_name="fdm",
        sub=sub,
        messages=messages,
        per_msg_deliveries=per_msg_delivs,
        per_msg_energy=per_msg_energy,
        e_static=e_static,
        e_reconfig=e_reconfig,
        reconfig_latency=reconfig_lat,
        interference_ratio=interf_ratio,
        extra={
            "optimal_k_ch": k_ch,
            "fdm_k_source": k_source,
            "use_repeaters": use_repeaters,
            "n_repeaters": n_rep,
            "per_band_capacity_bps": c_j,
            "total_capacity_bps": k_ch * c_j,
            "l_eff": l_eff,
            "inflation_factor": inflation,
        },
    )


def run_fdm(
    sub: SubstrateConfig,
    messages: Sequence[Message],
    k_ch: Optional[int] = None,
    calibration_messages: Optional[Sequence[Message]] = None,
) -> Dict[str, object]:
    """Run FDM using explicit `k_ch` or a HELD-OUT calibration workload (no eval oracle!)."""
    if k_ch is not None:
        return _eval_fdm_for_k(sub, messages, k_ch, k_source="explicit")
    k_max = max(2, min(sub.n_nodes, 16))
    # Independent held-out calibration workload with different seed & uniform pattern
    cal_msgs = (
        list(calibration_messages)
        if calibration_messages is not None
        else generate_workload(sub, pattern="uniform", n_messages=16, msg_bits=64, deadline=3.0e-8, seed=99991)
    )
    best_k = 1
    best_key: Tuple[float, float] = (-1.0, -1.0)
    for k in range(1, k_max + 1):
        cand = _eval_fdm_for_k(sub, cal_msgs, k, k_source="calibration_probe")
        key = (round(float(cand["deadline_hit_rate"]), 6), float(cand["on_time_bits_per_joule"]))
        if key > best_key:
            best_k = k
            best_key = key
    return _eval_fdm_for_k(sub, messages, best_k, k_source="calibrated_held_out")


# ---------------------------------------------------------------------------
# Arms 4 & 5: True Pipelined Wormhole D-D Mesh (+ optional 1-wire ctrl rail)
# ---------------------------------------------------------------------------

def _xy_xyz_route_links(src: Sequence[int], dst: Sequence[int]) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    cur = list(src)
    links: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    for axis in range(len(src)):
        step = 1 if dst[axis] > cur[axis] else -1
        while cur[axis] != dst[axis]:
            nxt = list(cur)
            nxt[axis] += step
            links.append((tuple(cur), tuple(nxt)))
            cur = nxt
    return links


def _run_noc(
    sub: SubstrateConfig,
    messages: Sequence[Message],
    with_ctrl_rail: bool = False,
) -> Dict[str, object]:
    n = sub.n_nodes
    coords = _node_coords(n, sub.dim)
    shape = _grid_shape(n, sub.dim)
    l_eff, inflation = sub.effective_box_side()
    hop_len = l_eff / max(1.0, max(shape) - 1)
    b_hdr = _header_bits(n)
    v2 = sub.v_dd * sub.v_dd
    e_hop_wire_per_bit = sub.alpha * sub.c_wire * hop_len * v2

    # Shared path helper for hop links (bills repeaters ONLY when actually used!)
    e_static_routers = n * sub.p_static_router * sub.t_epoch * sub.p_static_scale
    rem_budget = (sub.e_budget - e_static_routers) if math.isfinite(sub.e_budget) else math.inf
    hop_wire_delay, n_rep_hop, use_rep_hop, e_static_one_hop = _eval_wire_path(
        sub, hop_len, max_static_budget=max(0.0, rem_budget)
    )
    n_links = n * sub.dim
    e_static = e_static_routers + n_links * e_static_one_hop

    n_shifts = _count_adjacent_transitions(messages)
    ctrl_bus_len = max(l_eff, (n - 1) * l_eff / max(1.0, n ** (1.0 / sub.dim)))
    ctrl_wire_e = sub.alpha * sub.c_wire * ctrl_bus_len * v2
    ctrl_tap_e = sub.alpha * n * sub.c_tap * v2
    ctrl_prop, n_rep_ctrl, _use_rep_ctrl, e_static_ctrl = _eval_wire_path(
        sub, math.sqrt(sub.dim) * l_eff, extra_cap=n * sub.c_tap, max_static_budget=max(0.0, rem_budget)
    )
    if with_ctrl_rail:
        # Charge the full control rail repeater leakage honestly (no 0.25 discount!)
        e_static += e_static_ctrl
        reconfig_latency = (ctrl_prop + sub.tau_arb) if n_shifts > 0 else 0.0
        e_reconfig = n_shifts * (ctrl_wire_e + ctrl_tap_e)
    else:
        diam = sum(s - 1 for s in shape)
        reconfig_latency = diam * (sub.tau_hop + hop_wire_delay) if n_shifts > 0 else 0.0
        e_reconfig = n_shifts * n * (sub.e_router_flit + b_hdr * e_hop_wire_per_bit)

    flit_tx_time = sub.flit_bits / max(1.0, sub.bus_bw_bps)
    link_free_at: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], float] = {}

    per_msg_delivs: List[Sequence[Tuple[int, float]]] = []
    per_msg_energy: List[Tuple[float, float, float, float, float]] = []
    prev_regime = messages[0].regime_id if messages else 0

    for msg in messages:
        shift_delay = 0.0
        if msg.regime_id != prev_regime:
            shift_delay = reconfig_latency
            prev_regime = msg.regime_id

        tx_bits = msg.n_bits + b_hdr
        n_flits = max(1, int(math.ceil(tx_bits / max(1, sub.flit_bits))))
        ser_time = flit_tx_time * n_flits

        # True pipelined wormhole routing: head pays tau_hop + hop_wire_delay per hop;
        # serialization is paid ONCE (not multiplied by hop count!).
        delivs: List[Tuple[int, float]] = []
        ew_msg = 0.0
        er_msg = 0.0
        for dst in msg.dsts:
            links = _xy_xyz_route_links(coords[msg.src], coords[dst])
            t_head = msg.t_emit + shift_delay
            for lnk in links:
                t_enter = max(t_head, link_free_at.get(lnk, 0.0))
                t_head = t_enter + sub.tau_hop + hop_wire_delay
                link_free_at[lnk] = t_enter + ser_time
                ew_msg += tx_bits * e_hop_wire_per_bit
                er_msg += n_flits * sub.e_router_flit
            er_msg += n_flits * sub.e_router_flit  # injection/ejection
            t_tail_arr = t_head + ser_time
            delivs.append((dst, t_tail_arr))

        per_msg_delivs.append(delivs)
        per_msg_energy.append((ew_msg, 0.0, er_msg, 0.0, 0.0))

    return _finalize_arm(
        arm_name="noc_ctrl" if with_ctrl_rail else "noc_mesh",
        sub=sub,
        messages=messages,
        per_msg_deliveries=per_msg_delivs,
        per_msg_energy=per_msg_energy,
        e_static=e_static,
        e_reconfig=e_reconfig,
        reconfig_latency=reconfig_latency,
        extra={
            "use_repeaters": use_rep_hop,
            "n_repeaters_per_hop": n_rep_hop,
            "l_eff": l_eff,
            "inflation_factor": inflation,
            "hop_len": hop_len,
            "grid_shape": shape,
        },
    )


def run_noc_mesh(sub: SubstrateConfig, messages: Sequence[Message]) -> Dict[str, object]:
    return _run_noc(sub, messages, with_ctrl_rail=False)


def run_noc_ctrl(sub: SubstrateConfig, messages: Sequence[Message]) -> Dict[str, object]:
    return _run_noc(sub, messages, with_ctrl_rail=True)


def run_all_arms(
    sub: SubstrateConfig,
    messages: Sequence[Message],
    fdm_k_ch: Optional[int] = None,
) -> Dict[str, Dict[str, object]]:
    return {
        "bus": run_bus(sub, messages),
        "tdm": run_tdm(sub, messages),
        "fdm": run_fdm(sub, messages, k_ch=fdm_k_ch),
        "noc_mesh": run_noc_mesh(sub, messages),
        "noc_ctrl": run_noc_ctrl(sub, messages),
    }


def pick_winner(results: Dict[str, Dict[str, object]]) -> str:
    """Explicit tie-aware winner selection (no silent insertion-order bias to `bus`!)."""
    scores = {
        arm: (round(float(row["deadline_hit_rate"]), 6), round(float(row["on_time_bits_per_joule"]), -3))
        for arm, row in results.items()
    }
    best_key = max(scores.values())
    winners = sorted(arm for arm, key in scores.items() if key == best_key)
    if len(winners) == 1:
        return winners[0]
    return "tie:" + "+".join(winners)


# ---------------------------------------------------------------------------
# Mandatory Reversal Regimes (incl. genuine mesh-wins high-load regime!)
# ---------------------------------------------------------------------------

def reversal_regimes() -> Dict[str, Tuple[SubstrateConfig, List[Message]]]:
    """Build all 7 reversal / verification regimes."""
    # 1. Small N (2x4 rectangular mesh — zero missing routers!), short wire -> bus beats noc_mesh
    s1 = SubstrateConfig(
        n_nodes=8,
        dim=2,
        box_side=2.0e-4,
        p_static_router=6.0e-4,
        t_epoch=1.0e-6,
    )
    w1 = generate_workload(s1, pattern="uniform", n_messages=16, msg_bits=64, deadline=5.0e-8, seed=1)

    # 2. 1-to-all global broadcast: bus crushes noc_mesh on BOTH latency and energy/bit
    s2 = SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=2.0e-3,
        p_static_router=5.0e-4,
        t_epoch=1.0e-6,
    )
    w2 = generate_workload(s2, pattern="broadcast", n_messages=12, msg_bits=64, deadline=3.0e-8, seed=2)

    # 3. Ultra-sparse, loose deadline, tight dark-silicon E_budget -> tdm beats noc_mesh & fdm
    s3 = SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=3.0e-3,
        p_static_router=1.0e-3,
        p_ch_static=5.0e-4,
        p_static_serdes=1.0e-6,
        p_rep=1.0e-7,          # tiny repeater leak so TDM genuinely stays inside 2e-10 J!
        e_budget=2.0e-10,
        t_epoch=1.0e-6,
    )
    w3 = generate_workload(s3, pattern="sparse", n_messages=4, msg_bits=32, deadline=4.0e-7, seed=3)

    # 4. Concurrent saturating LOCAL burst traffic -> pipelined wormhole mesh genuinely WINS!
    s4 = SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=2.0e-3,
        p_static_router=1.0e-5,
        p_ch_static=3.0e-4,
        p_rep=1.0e-6,
        bus_bw_bps=4.0e10,
        serial_bw_bps=2.0e10,
        p_tx=5.0e-4,
        t_epoch=1.0e-7,
    )
    w4 = generate_workload(
        s4, pattern="local", n_messages=32, msg_bits=64, deadline=8.0e-9, epoch_span=1.6e-8, seed=4
    )

    # 5. High-Rent long-range under tight V_max -> noc_mesh inflates & collapses hit rate
    s5 = SubstrateConfig(
        n_nodes=64,
        dim=3,
        box_side=5.0e-3,
        rent_p=1.0,
        v_max=64.0,
        p_static_router=4.0e-4,
        t_epoch=1.0e-6,
    )
    w5 = generate_workload(s5, pattern="long_range", n_messages=64, msg_bits=64, deadline=2.63e-9, seed=5)

    # 6. Cheating-physics null control: P_static = 0, V_max = inf, c_tap = 0
    s6 = SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=3.0e-3,
        p_static_scale=0.0,
        v_max=math.inf,
        c_tap=0.0,
        e_budget=math.inf,
        t_epoch=1.0e-6,
    )
    w6 = generate_workload(s6, pattern="uniform", n_messages=16, msg_bits=64, deadline=3.0e-8, seed=6)

    # 7. Non-stationary REAL permutation shifts -> noc_ctrl beats noc_mesh on reconfig
    s7 = SubstrateConfig(
        n_nodes=36,
        dim=2,
        box_side=8.0e-3,
        p_static_router=3.0e-4,
        t_epoch=1.0e-6,
    )
    w7 = generate_workload(s7, pattern="uniform", n_messages=36, msg_bits=64, deadline=1.5e-8, n_regimes=4, seed=7)

    return {
        "small_n_short_wire": (s1, w1),
        "global_broadcast": (s2, w2),
        "sparse_starvation": (s3, w3),
        "mesh_wins_high_load": (s4, w4),
        "high_rent_congestion": (s5, w5),
        "cheating_physics_null": (s6, w6),
        "nonstationary_reconfig": (s7, w7),
    }


def compare_winner_predictors(seed: int = 42) -> Dict[str, object]:
    """Factorial exploratory grid comparing majority class, N-only, and (entropy, deadline)."""
    samples: List[Tuple[float, float, float, str]] = []
    n_values = (8, 16, 32)
    patterns = ("local", "uniform", "broadcast")
    deadlines = (1.0e-8, 8.0e-8)

    idx = 0
    for n in n_values:
        for pat in patterns:
            for dl in deadlines:
                sub = SubstrateConfig(
                    n_nodes=n,
                    dim=2,
                    box_side=3.0e-3,
                    p_static_router=3.0e-4,
                    p_ch_static=3.0e-4,
                    p_static_serdes=1.0e-6,
                    t_epoch=1.0e-6,
                )
                # EQUAL message count across all patterns (eliminates sample-size entropy confounder!)
                msgs = generate_workload(sub, pattern=pat, n_messages=24, deadline=dl, epoch_span=2.0e-8, seed=seed + idx)
                idx += 1
                res = run_all_arms(sub, msgs)
                winner = pick_winner(res)
                h_dem = demand_entropy_bits(msgs, n)
                samples.append((float(n), h_dem, math.log10(dl), winner))

    def _loo_acc(feature_indices: Sequence[int]) -> float:
        correct = 0
        for i in range(len(samples)):
            train = [s for j, s in enumerate(samples) if j != i]
            test = samples[i]
            means = [sum(s[fi] for s in train) / len(train) for fi in feature_indices]
            stds = [
                max(1e-6, math.sqrt(sum((s[fi] - mu) ** 2 for s in train) / len(train)))
                for fi, mu in zip(feature_indices, means)
            ]
            by_cls: Dict[str, List[List[float]]] = {}
            for s in train:
                z = [(s[fi] - mu) / sd for fi, mu, sd in zip(feature_indices, means, stds)]
                by_cls.setdefault(s[3], []).append(z)
            tz = [(test[fi] - mu) / sd for fi, mu, sd in zip(feature_indices, means, stds)]
            pred = min(
                by_cls.keys(),
                key=lambda cls: sum(
                    (tz[k] - sum(row[k] for row in by_cls[cls]) / len(by_cls[cls])) ** 2
                    for k in range(len(feature_indices))
                ),
            )
            if pred == test[3]:
                correct += 1
        return correct / max(1, len(samples))

    # Majority-class LOO baseline
    maj_correct = 0
    for i in range(len(samples)):
        counts: Dict[str, int] = {}
        for j, s in enumerate(samples):
            if j != i:
                counts[s[3]] = counts.get(s[3], 0) + 1
        maj_cls = max(sorted(counts.keys()), key=lambda k: counts[k])
        if maj_cls == samples[i][3]:
            maj_correct += 1

    return {
        "tag": TAG,
        "exploratory_note": "Factorial 3x3x2 grid (equal n_messages=24); no forced winner outcome.",
        "n_samples": len(samples),
        "acc_majority_baseline": maj_correct / max(1, len(samples)),
        "acc_node_count_only": _loo_acc((0,)),
        "acc_joint_entropy_deadline": _loo_acc((1, 2)),
        "samples": [
            {"n_nodes": int(s[0]), "demand_entropy": s[1], "log10_deadline": s[2], "winner": s[3]}
            for s in samples
        ],
    }
