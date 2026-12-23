"""author-built-synthetic: Fair CS / NoC interconnect routing benchmark.

Tag: author-built-synthetic
Zero external dependencies (pure Python 3 stdlib only).
Zero bare assert statements (safe under `python3 -B -O`).

Compares 5 interconnect arms on a SHARED physical substrate with exact
accounting `E_total = E_wire + E_tap + E_router + E_serdes + E_filter + E_static`,
hard `CutAt` deadlines (arriving at `t >= t_dl` scores 0 bits), dark-silicon
energy budget `E_budget`, and 3D/2D Rent's-rule wire-volume inflation under
ceiling `V_max`:

  1. `bus`      — shared broadcast tree, fair choice of unbuffered RC vs.
                  optimal CMOS repeaters (Bakoglu-Meindl / Elmore), tap load
  2. `tdm`      — narrow serial track, explicit header ceil(log2 N), SerDes,
                  slot wait, minimal static leakage
  3. `fdm`      — K_ch parallel unit-bandwidth bands sharing P_tx, adjacent-
                  channel crosstalk, per-band filter leakage p_ch > 0 giving
                  an endogenous finite optimal K_ch*
  4. `noc_mesh` — D-D wormhole mesh (XY/XYZ), radix 2D+1, explicit headers,
                  router dynamic + static leakage, Rent wire-volume inflation
  5. `noc_ctrl` — noc_mesh data plane + 1-wire global broadcast mode-switch
                  control rail for non-stationary regime shifts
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
    dim: int = 2                 # 2 or 3
    box_side: float = 0.010      # L in meters (e.g., 10 mm chip side)
    r_wire: float = 2.5e5        # Ohms / m (scaled on-chip wire)
    c_wire: float = 2.0e-10      # F / m
    r_drv: float = 400.0         # R0 repeater driver resistance (Ohms)
    c_gate: float = 2.0e-15      # C0 repeater input capacitance (F)
    tau0: float = 2.0e-11        # intrinsic repeater/gate latency (s)
    v_dd: float = 0.9            # supply voltage (V)
    alpha: float = 0.5           # switching activity factor
    c_tap: float = 1.5e-14       # receiver tap capacitance per node (F)
    p_rep: float = 2.0e-5        # static leakage per CMOS repeater (W)
    p_static_router: float = 4.0e-4  # static leakage per NoC router (W)
    p_static_serdes: float = 3.0e-6  # static leakage for TDM serial link (W)
    e_router_flit: float = 1.2e-12   # dynamic router energy per flit-hop (J)
    e_serdes_bit: float = 0.25e-12   # dynamic SerDes energy per bit (J)
    tau_arb: float = 5.0e-11     # bus arbitration setup latency (s)
    tau_hop: float = 8.0e-11     # per-hop router pipeline latency (s)
    bus_bw_bps: float = 4.0e10   # bus raw serialization bitrate (bits/s)
    serial_bw_bps: float = 1.0e10  # TDM serial bitrate (bits/s)
    flit_bits: int = 64          # flit width for NoC
    p_tx: float = 2.0e-3         # total FDM transmit power (W)
    w_ch: float = 2.0e9          # unit-band width per FDM channel (Hz)
    n0: float = 1.0e-14          # noise PSD (W/Hz)
    eps_xtalk: float = 0.02      # adjacent-band interference coupling
    p_ch_static: float = 1.5e-4  # per-band FDM filter/PLL static power (W)
    rent_p: float = 0.55         # Rent exponent p in [0.25, 1.0]
    k_rent: float = 1.0          # Rent constant
    v_max: float = math.inf      # Rent wire-volume ceiling (inf => unconstrained)
    e_budget: float = math.inf   # dark-silicon epoch energy ceiling (J)
    t_epoch: float = 1.0e-6      # epoch duration (s)
    p_static_scale: float = 1.0  # multiplier (0.0 for cheating-physics null control)

    def l_opt_segment(self) -> float:
        """Optimal Bakoglu-Meindl repeater segment spacing l* = sqrt(2 R0 C0 / (r c))."""
        return math.sqrt(2.0 * self.r_drv * self.c_gate / max(1e-30, self.r_wire * self.c_wire))

    def l_crossover(self) -> float:
        """Pure Elmore RC-vs-repeater crossover length L* = (2 + sqrt(2)) * sqrt(2) * l*."""
        return (2.0 + math.sqrt(2.0)) * math.sqrt(2.0) * self.l_opt_segment()

    def v_eff(self) -> float:
        """Effective linear velocity with optimal repeaters (pure Elmore kappa = 2 + sqrt(2))."""
        kappa = 2.0 + math.sqrt(2.0)
        return 1.0 / max(1e-30, kappa * math.sqrt(self.r_wire * self.c_wire * self.r_drv * self.c_gate))

    def t_rc(self, dist: float) -> float:
        """Unbuffered RC Elmore delay 0.5 * r * c * d^2 = d^2 / (2 D_RC)."""
        return 0.5 * self.r_wire * self.c_wire * dist * dist

    def t_rep(self, dist: float) -> float:
        """Optimally repeated wire delay d / v_eff + tau0."""
        return dist / self.v_eff() + self.tau0

    def n_repeaters(self, dist: float) -> int:
        l_seg = self.l_opt_segment()
        if dist <= l_seg:
            return 0
        return max(1, int(math.ceil(dist / l_seg)) - 1)

    def effective_box_side(self) -> Tuple[float, float]:
        """Apply Rent's-rule wire-volume ceiling V_max.

        Returns `(L_eff, inflation_factor)`.
        Volume demand scales as `k_rent * N^(D * p / (D - 1))` when p > (D - 1) / D,
        and `k_rent * N` below that threshold.
        """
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


@dataclass(frozen=True)
class Message:
    """Single communication event with hard CutAt deadline `t_dl`."""

    msg_id: int
    src: int
    dsts: Tuple[int, ...]
    n_bits: int
    t_emit: float
    t_dl: float
    regime_id: int = 0


def _grid_shape(n_nodes: int, dim: int) -> Tuple[int, ...]:
    if dim == 2:
        sx = int(math.ceil(math.sqrt(n_nodes)))
        sy = int(math.ceil(n_nodes / sx))
        return (sx, sy)
    if dim == 3:
        sx = int(math.ceil(n_nodes ** (1.0 / 3.0)))
        sy = int(math.ceil((n_nodes / sx) ** 0.5))
        sz = int(math.ceil(n_nodes / (sx * sy)))
        return (sx, sy, sz)
    raise ValueError(f"Unsupported dim={dim}; expected 2 or 3")


def _node_coords(n_nodes: int, dim: int) -> List[Tuple[int, ...]]:
    shape = _grid_shape(n_nodes, dim)
    coords: List[Tuple[int, ...]] = []
    if dim == 2:
        sx, sy = shape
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
    if n_nodes <= 1:
        return 1
    return int(math.ceil(math.log2(n_nodes)))


def generate_workload(
    sub: SubstrateConfig,
    pattern: str = "uniform",
    n_messages: int = 40,
    msg_bits: int = 64,
    deadline: Optional[float] = None,
    n_regimes: int = 1,
    seed: int = 0,
) -> List[Message]:
    """Deterministic workload generator for NoC / Bus / TDM / FDM comparisons."""
    rng = random.Random(seed)
    n = sub.n_nodes
    coords = _node_coords(n, sub.dim)
    if deadline is None:
        deadline = 2.0e-8

    msgs: List[Message] = []
    for i in range(n_messages):
        t_emit = (i / max(1, n_messages)) * (0.65 * sub.t_epoch)
        regime_id = (i * n_regimes) // max(1, n_messages) if n_regimes > 1 else 0
        src = rng.randrange(n)

        if pattern == "broadcast":
            dsts = tuple(j for j in range(n) if j != src)
        elif pattern == "local":
            # Pick nearest Manhattan neighbor
            neighbors = [j for j in range(n) if j != src]
            neighbors.sort(key=lambda j: _manhattan_hops(coords[src], coords[j]))
            dsts = (neighbors[0],)
        elif pattern == "all_to_all" or pattern == "rent":
            # Rent-weighted: higher rent_p picks farther destinations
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
            t_emit = (i / max(1, n_messages)) * (0.9 * sub.t_epoch)
            dst = (src + 1 + rng.randrange(max(1, n - 1))) % n
            dsts = (dst,)
        else:
            # uniform random pair
            dst = (src + 1 + rng.randrange(max(1, n - 1))) % n
            dsts = (dst,)

        msgs.append(
            Message(
                msg_id=i,
                src=src,
                dsts=dsts,
                n_bits=msg_bits,
                t_emit=t_emit,
                t_dl=t_emit + deadline,
                regime_id=regime_id,
            )
        )
    return msgs


def demand_entropy_bits(messages: Sequence[Message], n_nodes: int) -> float:
    """Shannon entropy (bits) of the destination-set demand distribution."""
    if not messages:
        return 0.0
    counts: Dict[Tuple[int, ...], int] = {}
    for m in messages:
        key = m.dsts
        counts[key] = counts.get(key, 0) + 1
    total = float(len(messages))
    h = 0.0
    for c in counts.values():
        p = c / total
        h -= p * math.log2(p)
    # Normalize caveat: pure broadcast always has high key diversity across src;
    # keep raw entropy so predictor tests see genuine diversity of destination sets.
    return h


# ---------------------------------------------------------------------------
# Energy accounting & dark-silicon budget enforcement
# ---------------------------------------------------------------------------

def _finalize_arm(
    arm_name: str,
    sub: SubstrateConfig,
    messages: Sequence[Message],
    arrivals: Sequence[Tuple[int, float, int]],  # (msg_idx, t_arr, n_deliveries)
    e_wire: float,
    e_tap: float,
    e_router: float,
    e_serdes: float,
    e_filter: float,
    e_static: float,
    wrong_receiver_rate: float = 0.0,
    reconfig_latency: float = 0.0,
    reconfig_energy: float = 0.0,
    extra: Optional[Dict[str, object]] = None,
) -> Dict[str, object]:
    """Assemble exact energy ledger, apply dark-silicon throttling and CutAt deadlines."""
    e_dyn = e_wire + e_tap + e_router + e_serdes + e_filter
    e_total = e_dyn + e_static

    # Dark-silicon budget throttling: if static leakage alone exhausts E_budget, 100% throttled!
    if math.isfinite(sub.e_budget):
        if e_static >= sub.e_budget:
            allowed_frac = 0.0
        elif e_total > sub.e_budget and e_dyn > 0.0:
            allowed_frac = max(0.0, (sub.e_budget - e_static) / e_dyn)
        else:
            allowed_frac = 1.0
    else:
        allowed_frac = 1.0

    throttled_frac = 1.0 - allowed_frac
    n_allowed = int(round(allowed_frac * len(messages))) if allowed_frac < 1.0 else len(messages)

    total_target_bits = 0
    on_time_bits = 0
    on_time_deliveries = 0
    total_deliveries = 0
    latencies: List[float] = []

    for rank, (m_idx, t_arr, n_deliv) in enumerate(arrivals):
        msg = messages[m_idx]
        total_deliveries += n_deliv
        total_target_bits += msg.n_bits * n_deliv
        if rank >= n_allowed:
            continue  # throttled by dark-silicon ceiling
        lat = t_arr - msg.t_emit
        latencies.append(lat)
        if t_arr < msg.t_dl:  # HARD CutAt! t_arr >= t_dl scores 0!
            on_time_bits += msg.n_bits * n_deliv
            on_time_deliveries += n_deliv

    hit_rate = on_time_deliveries / max(1, total_deliveries)
    effective_energy = e_total if not math.isfinite(sub.e_budget) else min(e_total, max(e_static, sub.e_budget))
    on_time_bpj = on_time_bits / max(1e-30, effective_energy)
    mean_latency = sum(latencies) / len(latencies) if latencies else math.inf

    out: Dict[str, object] = {
        "tag": TAG,
        "arm": arm_name,
        "deadline_hit_rate": hit_rate,
        "on_time_bits": on_time_bits,
        "total_target_bits": total_target_bits,
        "on_time_bits_per_joule": on_time_bpj,
        "mean_latency": mean_latency,
        "wrong_receiver_rate": wrong_receiver_rate,
        "throttled_dark_silicon_frac": throttled_frac,
        "reconfig_latency": reconfig_latency,
        "reconfig_energy": reconfig_energy,
        "e_wire": e_wire,
        "e_tap": e_tap,
        "e_router": e_router,
        "e_serdes": e_serdes,
        "e_filter": e_filter,
        "e_static": e_static,
        "e_total": e_total,
        "transport_metrics": {
            "mean_latency": mean_latency,
            "e_total": e_total,
            "e_static": e_static,
            "e_dynamic": e_dyn,
            "wrong_receiver_rate": wrong_receiver_rate,
            "throttled_dark_silicon_frac": throttled_frac,
        },
        "functional_metrics": {
            "deadline_hit_rate": hit_rate,
            "on_time_bits": on_time_bits,
            "on_time_bits_per_joule": on_time_bpj,
            "reconfig_latency": reconfig_latency,
            "reconfig_energy": reconfig_energy,
        },
    }
    if extra:
        out.update(extra)
    return out


# ---------------------------------------------------------------------------
# Arm 1: Shared Broadcast Bus (fair unbuffered RC vs optimal repeaters)
# ---------------------------------------------------------------------------

def run_bus(sub: SubstrateConfig, messages: Sequence[Message], aloha_null: bool = False) -> Dict[str, object]:
    n = sub.n_nodes
    l_eff, inflation = sub.effective_box_side()
    l_bus = max(l_eff, (n - 1) * l_eff / max(1.0, n ** (1.0 / sub.dim)))
    d_max = math.sqrt(sub.dim) * l_eff

    # Fair choice: compare unbuffered RC vs optimal repeaters
    t_rc = sub.t_rc(d_max)
    t_rep = sub.t_rep(d_max)
    n_rep = sub.n_repeaters(l_bus)
    e_static_rep = n_rep * sub.p_rep * sub.t_epoch * sub.p_static_scale
    use_repeaters = t_rep < t_rc
    wire_prop = t_rep if use_repeaters else t_rc
    e_static = e_static_rep if use_repeaters else 0.0

    # Shared bus capacitance: wire + ALL N receiver taps!
    v2 = sub.v_dd * sub.v_dd
    e_wire_per_bit = sub.alpha * sub.c_wire * l_bus * v2
    e_tap_per_bit = sub.alpha * n * sub.c_tap * v2

    b_hdr_unicast = _header_bits(n)
    bus_free_at = 0.0
    e_wire = 0.0
    e_tap = 0.0
    arrivals: List[Tuple[int, float, int]] = []
    collisions = 0

    for idx, msg in enumerate(messages):
        is_bcast = len(msg.dsts) > 1
        b_hdr = 1 if is_bcast else b_hdr_unicast
        tx_bits = msg.n_bits + b_hdr
        tx_time = tx_bits / max(1.0, sub.bus_bw_bps)

        if aloha_null:
            # Unarbitrated slotted-ALOHA null control: concurrent overlap causes collision!
            if msg.t_emit < bus_free_at:
                collisions += 1
                arrivals.append((idx, math.inf, len(msg.dsts)))
            else:
                t_start = msg.t_emit
                t_arr = t_start + tx_time + wire_prop
                bus_free_at = t_start + tx_time
                arrivals.append((idx, t_arr, len(msg.dsts)))
        else:
            t_start = max(msg.t_emit, bus_free_at)
            t_arr = t_start + sub.tau_arb + tx_time + wire_prop
            bus_free_at = t_start + sub.tau_arb + tx_time
            arrivals.append((idx, t_arr, len(msg.dsts)))

        e_wire += tx_bits * e_wire_per_bit
        e_tap += tx_bits * e_tap_per_bit

    wrong_rate = (collisions / max(1, len(messages))) if aloha_null else 0.0
    # Broadcast mode switch takes 1 wave on the shared bus
    n_shifts = len({m.regime_id for m in messages}) - 1
    reconfig_lat = wire_prop + sub.tau_arb if n_shifts > 0 else 0.0
    reconfig_e = n_shifts * (e_wire_per_bit + e_tap_per_bit)

    return _finalize_arm(
        arm_name="bus",
        sub=sub,
        messages=messages,
        arrivals=arrivals,
        e_wire=e_wire,
        e_tap=e_tap,
        e_router=0.0,
        e_serdes=0.0,
        e_filter=0.0,
        e_static=e_static,
        wrong_receiver_rate=wrong_rate,
        reconfig_latency=reconfig_lat,
        reconfig_energy=reconfig_e,
        extra={
            "use_repeaters": use_repeaters,
            "l_eff": l_eff,
            "inflation_factor": inflation,
            "t_rc_dmax": t_rc,
            "t_rep_dmax": t_rep,
        },
    )


# ---------------------------------------------------------------------------
# Arm 2: Narrow Serial TDM Link
# ---------------------------------------------------------------------------

def run_tdm(sub: SubstrateConfig, messages: Sequence[Message]) -> Dict[str, object]:
    n = sub.n_nodes
    l_eff, inflation = sub.effective_box_side()
    l_path = math.sqrt(sub.dim) * l_eff
    wire_prop = min(sub.t_rc(l_path), sub.t_rep(l_path))
    b_hdr = _header_bits(n)
    v2 = sub.v_dd * sub.v_dd
    e_wire_per_bit = sub.alpha * sub.c_wire * l_path * v2
    e_static = sub.p_static_serdes * sub.t_epoch * sub.p_static_scale

    # Active senders in the epoch determine round-robin slot wait
    active_senders = max(1, len({m.src for m in messages}))
    e_wire = 0.0
    e_serdes = 0.0
    e_tap = 0.0
    serial_free_at = 0.0
    arrivals: List[Tuple[int, float, int]] = []

    for idx, msg in enumerate(messages):
        tx_bits = msg.n_bits + b_hdr
        slot_dur = tx_bits / max(1.0, sub.serial_bw_bps)
        # Round-robin frame overhead only significant when multiple messages compete
        rr_wait = 0.5 * (active_senders - 1) * slot_dur if len(messages) > 1 else 0.0
        t_start = max(msg.t_emit + rr_wait, serial_free_at)
        t_arr = t_start + slot_dur + wire_prop
        serial_free_at = max(msg.t_emit, serial_free_at) + slot_dur
        arrivals.append((idx, t_arr, len(msg.dsts)))
        e_wire += tx_bits * e_wire_per_bit
        e_serdes += tx_bits * sub.e_serdes_bit
        # TDM still requires minimal receiver tap switching for broadcast / deserializer load
        e_tap += tx_bits * sub.alpha * sub.c_tap * v2

    return _finalize_arm(
        arm_name="tdm",
        sub=sub,
        messages=messages,
        arrivals=arrivals,
        e_wire=e_wire,
        e_tap=e_tap,
        e_router=0.0,
        e_serdes=e_serdes,
        e_filter=0.0,
        e_static=e_static,
        extra={"l_eff": l_eff, "inflation_factor": inflation, "active_senders": active_senders},
    )


# ---------------------------------------------------------------------------
# Arm 3: Parallel FDM Bands (endogenous optimal K_ch*)
# ---------------------------------------------------------------------------

def fdm_band_capacity(sub: SubstrateConfig, k_ch: int) -> float:
    """Exact per-band capacity `C_j = W_ch * log2(1 + (P_tx/K) / (N0 W_ch + eps * P_tx * (K-1)/K))`."""
    if k_ch < 1:
        raise ValueError("k_ch must be >= 1")
    p_j = sub.p_tx / k_ch
    interf = sub.eps_xtalk * sub.p_tx * (k_ch - 1) / k_ch
    noise = sub.n0 * sub.w_ch + interf
    snr = p_j / max(1e-30, noise)
    return sub.w_ch * math.log2(1.0 + snr)


def _eval_fdm_for_k(sub: SubstrateConfig, messages: Sequence[Message], k_ch: int) -> Dict[str, object]:
    n = sub.n_nodes
    l_eff, inflation = sub.effective_box_side()
    l_path = 0.7 * math.sqrt(sub.dim) * l_eff
    wire_prop = min(sub.t_rc(l_path), sub.t_rep(l_path))
    c_j = fdm_band_capacity(sub, k_ch)
    p_j = sub.p_tx / k_ch
    interf = sub.eps_xtalk * sub.p_tx * (k_ch - 1) / k_ch
    noise = sub.n0 * sub.w_ch + interf
    wrong_rate = interf / max(1e-30, p_j + noise) if k_ch > 1 else 0.0

    # Schedule messages across the K_ch parallel bands (earliest free band)
    band_free = [0.0 for _ in range(k_ch)]
    e_wire = 0.0
    e_filter = 0.0
    e_static = k_ch * sub.p_ch_static * sub.t_epoch * sub.p_static_scale
    b_hdr = _header_bits(n)
    arrivals: List[Tuple[int, float, int]] = []

    for idx, msg in enumerate(messages):
        tx_bits = msg.n_bits + b_hdr
        tx_time = tx_bits / max(1.0, c_j)
        band_idx = min(range(k_ch), key=lambda b: band_free[b])
        t_start = max(msg.t_emit, band_free[band_idx])
        t_arr = t_start + tx_time + wire_prop
        band_free[band_idx] = t_start + tx_time
        arrivals.append((idx, t_arr, len(msg.dsts)))
        e_wire += p_j * tx_time
        e_filter += tx_bits * 0.1e-12 * sub.p_static_scale

    return _finalize_arm(
        arm_name="fdm",
        sub=sub,
        messages=messages,
        arrivals=arrivals,
        e_wire=e_wire,
        e_tap=0.0,
        e_router=0.0,
        e_serdes=0.0,
        e_filter=e_filter,
        e_static=e_static,
        wrong_receiver_rate=wrong_rate,
        extra={
            "optimal_k_ch": k_ch,
            "per_band_capacity_bps": c_j,
            "total_capacity_bps": k_ch * c_j,
            "l_eff": l_eff,
            "inflation_factor": inflation,
        },
    )


def run_fdm(sub: SubstrateConfig, messages: Sequence[Message], k_ch: Optional[int] = None) -> Dict[str, object]:
    """Run FDM; when `k_ch` is None, endogenously pick optimal K_ch* maximizing net utility."""
    if k_ch is not None:
        return _eval_fdm_for_k(sub, messages, k_ch)
    k_max = max(2, min(sub.n_nodes, 16))
    best: Optional[Dict[str, object]] = None
    best_key: Tuple[float, float] = (-1.0, -1.0)
    for k in range(1, k_max + 1):
        cand = _eval_fdm_for_k(sub, messages, k)
        key = (float(cand["deadline_hit_rate"]), float(cand["on_time_bits_per_joule"]))
        if best is None or key > best_key:
            best = cand
            best_key = key
    return best  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# Arms 4 & 5: D-D Wormhole Mesh NoC (+ optional 1-wire global control rail)
# ---------------------------------------------------------------------------

def _xy_xyz_route_links(src: Sequence[int], dst: Sequence[int]) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Deterministic dimension-order XY / XYZ routing hops."""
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
    hop_wire_delay = min(sub.t_rc(hop_len), sub.t_rep(hop_len))
    b_hdr = _header_bits(n)
    v2 = sub.v_dd * sub.v_dd
    e_hop_wire_per_bit = sub.alpha * sub.c_wire * hop_len * v2

    # Static leakage across all N routers (+ repeaters if hop links require them)
    n_rep_hop = sub.n_repeaters(hop_len)
    n_links = n * sub.dim  # approximate directional mesh links
    e_static_routers = n * sub.p_static_router * sub.t_epoch * sub.p_static_scale
    e_static_reps = n_links * n_rep_hop * sub.p_rep * sub.t_epoch * sub.p_static_scale
    e_static = e_static_routers + e_static_reps

    # Track per-link occupancy for realistic contention & bisection congestion!
    link_free_at: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], float] = {}

    e_wire = 0.0
    e_router = 0.0
    e_tap = 0.0
    arrivals: List[Tuple[int, float, int]] = []
    n_shifts = len({m.regime_id for m in messages}) - 1
    reconfig_latency = 0.0
    reconfig_energy = 0.0

    # Extra cost for 1-wire global broadcast control rail (`noc_ctrl`)
    ctrl_bus_len = max(l_eff, (n - 1) * l_eff / max(1.0, n ** (1.0 / sub.dim)))
    ctrl_wire_e = sub.alpha * sub.c_wire * ctrl_bus_len * v2
    ctrl_tap_e = sub.alpha * n * sub.c_tap * v2
    ctrl_prop = min(sub.t_rc(math.sqrt(sub.dim) * l_eff), sub.t_rep(math.sqrt(sub.dim) * l_eff))

    if with_ctrl_rail:
        # Small dedicated driver leakage on control rail
        e_static += 0.25 * sub.p_rep * sub.t_epoch * sub.p_static_scale
        if n_shifts > 0:
            reconfig_latency = ctrl_prop + sub.tau_arb
            reconfig_energy = n_shifts * (ctrl_wire_e + ctrl_tap_e)
            e_wire += n_shifts * ctrl_wire_e
            e_tap += n_shifts * ctrl_tap_e
    elif n_shifts > 0:
        # Mesh without control rail must flood mode updates hop-by-hop across diameter!
        diam = sum(s - 1 for s in shape)
        reconfig_latency = diam * (sub.tau_hop + hop_wire_delay)
        reconfig_energy = n_shifts * n * (sub.e_router_flit + b_hdr * e_hop_wire_per_bit)
        e_router += n_shifts * n * sub.e_router_flit
        e_wire += n_shifts * n * b_hdr * e_hop_wire_per_bit

    # Rent congestion penalty on link bandwidth under severe wire-volume inflation
    congestion_slowdown = inflation * inflation if inflation > 1.0 else 1.0
    flit_tx_time = (sub.flit_bits / max(1.0, sub.bus_bw_bps)) * congestion_slowdown

    prev_regime = messages[0].regime_id if messages else 0
    for idx, msg in enumerate(messages):
        cur_regime = msg.regime_id
        shift_delay = 0.0
        if cur_regime != prev_regime:
            shift_delay = reconfig_latency
            prev_regime = cur_regime

        tx_bits = msg.n_bits + b_hdr
        n_flits = max(1, int(math.ceil(tx_bits / max(1, sub.flit_bits))))

        # Mesh has no native 1-cycle broadcast: must emit separate unicast copies to each dst
        worst_arr = msg.t_emit
        n_deliv = len(msg.dsts)
        for dst in msg.dsts:
            links = _xy_xyz_route_links(coords[msg.src], coords[dst])
            t_cur = msg.t_emit + shift_delay
            for lnk in links:
                t_enter = max(t_cur, link_free_at.get(lnk, 0.0))
                t_leave = t_enter + sub.tau_hop + hop_wire_delay + flit_tx_time * n_flits
                # Pipelined head occupies link for n_flits serialization time + hop overhead
                link_free_at[lnk] = t_enter + flit_tx_time * n_flits
                t_cur = t_leave
                e_wire += tx_bits * e_hop_wire_per_bit
                e_router += n_flits * sub.e_router_flit
            # Injection / ejection router traversal
            e_router += n_flits * sub.e_router_flit
            if t_cur > worst_arr:
                worst_arr = t_cur
        arrivals.append((idx, worst_arr, n_deliv))

    return _finalize_arm(
        arm_name="noc_ctrl" if with_ctrl_rail else "noc_mesh",
        sub=sub,
        messages=messages,
        arrivals=arrivals,
        e_wire=e_wire,
        e_tap=e_tap,
        e_router=e_router,
        e_serdes=0.0,
        e_filter=0.0,
        e_static=e_static,
        reconfig_latency=reconfig_latency,
        reconfig_energy=reconfig_energy,
        extra={
            "l_eff": l_eff,
            "inflation_factor": inflation,
            "hop_len": hop_len,
            "congestion_slowdown": congestion_slowdown,
        },
    )


def run_noc_mesh(sub: SubstrateConfig, messages: Sequence[Message]) -> Dict[str, object]:
    return _run_noc(sub, messages, with_ctrl_rail=False)


def run_noc_ctrl(sub: SubstrateConfig, messages: Sequence[Message]) -> Dict[str, object]:
    return _run_noc(sub, messages, with_ctrl_rail=True)


def run_all_arms(sub: SubstrateConfig, messages: Sequence[Message]) -> Dict[str, Dict[str, object]]:
    """Run all 5 routing arms on identical substrate and workload."""
    return {
        "bus": run_bus(sub, messages),
        "tdm": run_tdm(sub, messages),
        "fdm": run_fdm(sub, messages),
        "noc_mesh": run_noc_mesh(sub, messages),
        "noc_ctrl": run_noc_ctrl(sub, messages),
    }


def pick_winner(results: Dict[str, Dict[str, object]]) -> str:
    """Select winning arm by hard deadline_hit_rate, breaking ties by on_time_bits_per_joule."""
    return max(
        results.keys(),
        key=lambda arm: (
            round(float(results[arm]["deadline_hit_rate"]), 6),
            float(results[arm]["on_time_bits_per_joule"]),
        ),
    )


# ---------------------------------------------------------------------------
# Mandatory Reversal Regimes (#33 section 4)
# ---------------------------------------------------------------------------

def reversal_regimes() -> Dict[str, Tuple[SubstrateConfig, List[Message]]]:
    """Build the 5 mandatory reversal regimes + non-stationary control-plane test."""
    # 1. Small N, short wire (L << L*): bus must beat noc_mesh on BOTH latency and energy/bit
    s1 = SubstrateConfig(
        n_nodes=8,
        dim=2,
        box_side=2.0e-4,      # 0.2 mm << L*
        p_static_router=6.0e-4,
        t_epoch=1.0e-6,
    )
    w1 = generate_workload(s1, pattern="uniform", n_messages=16, msg_bits=64, deadline=5.0e-8, seed=1)

    # 2. 1-to-all global broadcast: bus crushes noc_mesh
    s2 = SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=2.0e-3,
        p_static_router=5.0e-4,
        t_epoch=1.0e-6,
    )
    w2 = generate_workload(s2, pattern="broadcast", n_messages=12, msg_bits=64, deadline=3.0e-8, seed=2)

    # 3. Ultra-sparse, loose deadline, tight dark-silicon E_budget: tdm beats noc_mesh & fdm
    s3 = SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=3.0e-3,
        p_static_router=1.0e-3,
        p_ch_static=5.0e-4,
        p_static_serdes=1.0e-6,
        e_budget=2.0e-10,     # starves noc_mesh (16 mW * 1us = 16 nJ) & fdm!
        t_epoch=1.0e-6,
    )
    w3 = generate_workload(s3, pattern="sparse", n_messages=4, msg_bits=32, deadline=4.0e-7, seed=3)

    # 4. High-Rent all-to-all (p = 1.0) under tight V_max: noc_mesh chokes from wire inflation
    s4 = SubstrateConfig(
        n_nodes=64,
        dim=3,
        box_side=5.0e-3,
        rent_p=1.0,
        v_max=64.0,           # 3D Rent volume 64^(3*1/2) = 512 >> 64 -> severe inflation!
        p_static_router=4.0e-4,
        t_epoch=1.0e-6,
    )
    w4 = generate_workload(s4, pattern="rent", n_messages=64, msg_bits=64, deadline=3.0e-8, seed=4)

    # 5. Cheating-physics null control: P_static = 0, V_max = inf, c_tap = 0
    s5 = SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=3.0e-3,
        p_static_scale=0.0,
        v_max=math.inf,
        c_tap=0.0,
        e_budget=math.inf,
        t_epoch=1.0e-6,
    )
    w5 = generate_workload(s5, pattern="uniform", n_messages=16, msg_bits=64, deadline=3.0e-8, seed=5)

    # 6. Non-stationary shifting traffic permutations: noc_ctrl beats noc_mesh on reconfig
    s6 = SubstrateConfig(
        n_nodes=36,
        dim=2,
        box_side=8.0e-3,
        p_static_router=3.0e-4,
        t_epoch=1.0e-6,
    )
    w6 = generate_workload(s6, pattern="uniform", n_messages=36, msg_bits=64, deadline=1.5e-8, n_regimes=4, seed=6)

    return {
        "small_n_short_wire": (s1, w1),
        "global_broadcast": (s2, w2),
        "sparse_starvation": (s3, w3),
        "high_rent_congestion": (s4, w4),
        "cheating_physics_null": (s5, w5),
        "nonstationary_reconfig": (s6, w6),
    }


def compare_winner_predictors(seed: int = 42) -> Dict[str, object]:
    """Compare winner prediction accuracy: joint (demand_entropy, deadline) vs. node-count (N) alone."""
    samples: List[Tuple[float, float, float, str]] = []  # (n_nodes, demand_entropy, deadline_ns, winner)
    rng = random.Random(seed)
    configs = [
        (8, "uniform", 4.0e-8, 2.0e-4, math.inf),
        (8, "broadcast", 4.0e-8, 2.0e-3, math.inf),
        (16, "broadcast", 3.0e-8, 2.0e-3, math.inf),
        (16, "sparse", 4.0e-7, 3.0e-3, 2.0e-10),
        (16, "uniform", 1.5e-8, 5.0e-3, math.inf),
        (16, "local", 5.0e-9, 8.0e-3, math.inf),
        (32, "broadcast", 3.0e-8, 3.0e-3, math.inf),
        (32, "sparse", 5.0e-7, 4.0e-3, 2.5e-10),
        (32, "local", 4.0e-9, 8.0e-3, math.inf),
        (32, "uniform", 2.0e-8, 8.0e-3, math.inf),
        (64, "sparse", 5.0e-7, 5.0e-3, 3.0e-10),
        (64, "broadcast", 4.0e-8, 4.0e-3, math.inf),
    ]
    for i, (n, pat, dl, side, ebud) in enumerate(configs):
        sub = SubstrateConfig(
            n_nodes=n,
            dim=2,
            box_side=side,
            e_budget=ebud,
            p_static_router=6.0e-4,
            p_ch_static=4.0e-4,
            p_static_serdes=1.0e-6,
            t_epoch=1.0e-6,
        )
        n_msgs = 4 if pat == "sparse" else 20
        msgs = generate_workload(sub, pattern=pat, n_messages=n_msgs, deadline=dl, seed=seed + i)
        res = run_all_arms(sub, msgs)
        winner = pick_winner(res)
        h_dem = demand_entropy_bits(msgs, n)
        samples.append((float(n), h_dem, math.log10(dl), winner))

    # Leave-one-out nearest-centroid accuracy (z-scored features)
    def _loo_acc(feature_indices: Sequence[int]) -> float:
        correct = 0
        for i in range(len(samples)):
            train = [s for j, s in enumerate(samples) if j != i]
            test = samples[i]
            # Standardize on train split
            means = []
            stds = []
            for fi in feature_indices:
                vals = [s[fi] for s in train]
                mu = sum(vals) / len(vals)
                var = sum((v - mu) ** 2 for v in vals) / len(vals)
                means.append(mu)
                stds.append(math.sqrt(var) if var > 1e-12 else 1.0)
            # Class centroids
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

    _ = rng  # reserved for deterministic extension
    acc_n_only = _loo_acc((0,))
    acc_entropy_deadline = _loo_acc((1, 2))
    return {
        "tag": TAG,
        "n_samples": len(samples),
        "acc_node_count_only": acc_n_only,
        "acc_joint_entropy_deadline": acc_entropy_deadline,
        "joint_beats_node_count": acc_entropy_deadline > acc_n_only,
        "samples": [
            {"n_nodes": int(s[0]), "demand_entropy": s[1], "log10_deadline": s[2], "winner": s[3]}
            for s in samples
        ],
    }
