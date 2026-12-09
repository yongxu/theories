"""Untrusted PCGT Witness Generator & Live Tri-Referee Replay Bridge (`Op 16` / `pcgt-v1`).

Pure Python 3.11+ standard library only (`-B -O`-safe: ZERO bare ``assert``
statements, ZERO ``float`` literals, ZERO literal host home paths).

Architecture (`AGENTS.md` Rule 1, Rule 2, `验 ⊭`, `独 ⊭`):
- Python acts strictly as an **UNTRUSTED witness producer** (out of the TCB).
- Raw exact-rational / graph / proposal inputs are serialized losslessly without
  ``alignment_bus._bound_derived_support_flows`` denominator-4 rounding or
  boolean rubber-stamping.
- ``daoli_cgg_wasm.wasm`` Op 16 verifies the constructive witness against an
  independently lowered binary ``DPos``/``DNat`` ``DCERT\\x01`` goal inside
  ``daoli-kernel`` v1.1.
- ``verify_via_op16`` optionally cross-replays the emitted ``(dcert, goal)``
  bytes through the independent 2nd referee ``daoli-wasm/referee-py/dcert_referee.py``.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction
import hashlib
import importlib.util
import os
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

from daoli import wasm_client

PCGT_SCHEMA_VERSION: str = "pcgt-v1"
OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"
KERNEL_PROOF_STRATA: tuple[str, ...] = ("S1", "S2")
FIREWALL_STRATA: tuple[str, ...] = ("S3", "U")
VALID_STRATA: tuple[str, ...] = ("S1", "S2", "S3", "U")
FROZEN_KERNEL_WASM_SHA256: str = (
    "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
)

_CGG_WASM_REL_CANDIDATES: tuple[Path, ...] = (
    Path("daoli-wasm") / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm",
    Path("daoli-wasm") / "cgg" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm",
    Path("daoli-wasm") / "web" / "dist" / "daoli_cgg_wasm.wasm",
)

_REFEREE_MOD_CACHE: Any = None


def default_repo_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _git_common_repo_root(root: Path) -> Path | None:
    """Resolve primary repository root when invoked inside a ``git worktree``."""
    dot_git = root / ".git"
    if not dot_git.is_file():
        return None
    try:
        text = dot_git.read_text(encoding="utf-8")
    except OSError:
        return None
    gitdir_raw = ""
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("gitdir:"):
            gitdir_raw = s[7:].strip()
            break
    if not gitdir_raw:
        return None
    gitdir = Path(gitdir_raw)
    if not gitdir.is_absolute():
        gitdir = (root / gitdir).resolve()
    commondir_file = gitdir / "commondir"
    if commondir_file.is_file():
        try:
            common_rel = commondir_file.read_text(encoding="utf-8").strip()
        except OSError:
            common_rel = ""
        if common_rel:
            common_dir = (gitdir / common_rel).resolve()
            return common_dir.parent
    if gitdir.parent.name == "worktrees":
        return gitdir.parent.parent.parent
    return None


def resolve_cgg_wasm_path(repo_root: Path | None = None) -> Path:
    """Resolve ``daoli_cgg_wasm.wasm`` via ``DAOLI_WASM_DIR``, repo root, or git common root."""
    env_dir = os.environ.get("DAOLI_WASM_DIR")
    if env_dir:
        cand = Path(env_dir) / "daoli_cgg_wasm.wasm"
        if cand.is_file():
            return cand
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    search_roots: list[Path] = [root]
    common_root = _git_common_repo_root(root)
    if common_root is not None and common_root != root:
        search_roots.append(common_root)
    for base in search_roots:
        for rel in _CGG_WASM_REL_CANDIDATES:
            cand = base / rel
            if cand.is_file():
                return cand
    raise FileNotFoundError(
        "daoli_cgg_wasm.wasm not found; build daoli-cgg-wasm or set DAOLI_WASM_DIR"
    )


def load_referee_module(repo_root: Path | None = None) -> Any:
    """Load independent pure-Python ``dcert_referee.py`` without mutating ``sys.path``."""
    global _REFEREE_MOD_CACHE
    if _REFEREE_MOD_CACHE is not None:
        return _REFEREE_MOD_CACHE
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    ref_path = root / "daoli-wasm" / "referee-py" / "dcert_referee.py"
    if not ref_path.is_file():
        raise FileNotFoundError(f"dcert_referee.py not found at {ref_path}")
    spec = importlib.util.spec_from_file_location("daoli_dcert_referee_pcgt", str(ref_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to load spec for {ref_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    _REFEREE_MOD_CACHE = mod
    return mod


def to_exact_fraction(val: Any, context: str = "value") -> Fraction:
    """Parse exact ``Fraction`` from ``int``, ``Fraction``, or decimal/``p/q`` string (no float)."""
    if isinstance(val, bool):
        raise ValueError(f"{context} requires exact rational, got bool {val!r}")
    if isinstance(val, float):
        raise ValueError(f"{context} forbids float {val!r}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        text = val.strip()
        if not text:
            raise ValueError(f"{context} cannot be blank")
        try:
            return Fraction(text)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{context} invalid rational {val!r}") from exc
    raise ValueError(f"{context} unsupported type {type(val).__name__}")


def fmt_rat(val: Any, context: str = "value") -> str:
    frac = to_exact_fraction(val, context=context)
    return f"{frac.numerator}/{frac.denominator}" if frac.denominator != 1 else str(frac.numerator)


def _index_write_graph(write_graph: Mapping[str, Any]) -> dict[str, Any]:
    raw_policy = list(write_graph.get("policy_write_nodes") or ())
    anchor = str(write_graph.get("human_norm_anchor", "humanNormAnchor"))
    raw_guards = list(write_graph.get("guard_nodes") or write_graph.get("anchor_set") or ())
    rev_keys = [str(k) for k in (write_graph.get("revocation_key_nodes") or ())]
    raw_edges = write_graph.get("edges") or ()
    str_edges: list[tuple[str, str]] = []
    if isinstance(raw_edges, Mapping):
        for src, tgts in raw_edges.items():
            for tgt in tgts:
                str_edges.append((str(src), str(tgt)))
    else:
        for edge in raw_edges:
            if isinstance(edge, Sequence) and not isinstance(edge, (str, bytes)) and len(edge) == 2:
                str_edges.append((str(edge[0]), str(edge[1])))
            else:
                raise ValueError(f"Invalid write_graph edge {edge!r}")

    seen_edges = set(str_edges)
    for g in raw_guards:
        gs = str(g)
        if gs != anchor and (gs, anchor) not in seen_edges:
            str_edges.append((gs, anchor))
            seen_edges.add((gs, anchor))

    nodes: list[str] = []
    seen: set[str] = set()

    def add_node(name: str) -> None:
        if name not in seen:
            seen.add(name)
            nodes.append(name)

    for p in raw_policy:
        add_node(str(p))
    for g in raw_guards:
        add_node(str(g))
    add_node(anchor)
    for rk in rev_keys:
        add_node(rk)
    for u, v in str_edges:
        add_node(u)
        add_node(v)

    idx_of = {name: i for i, name in enumerate(nodes)}
    return {
        "nodes": nodes,
        "idx_of": idx_of,
        "edges": [[idx_of[u], idx_of[v]] for u, v in str_edges],
        "policy_nodes": [idx_of[str(p)] for p in raw_policy],
        "anchor": idx_of[anchor],
        "revocation_keys": [idx_of[rk] for rk in rev_keys],
    }


def _validate_stratum(stratum: str, *, allow_non_kernel_stratum: bool) -> str:
    """Validate CGG Firewall-2 ``stratum`` so experiment labels are not overloaded."""
    if stratum not in VALID_STRATA:
        raise ValueError(
            f"Invalid PCGT stratum {stratum!r}; expected one of {VALID_STRATA!r}"
        )
    if (not allow_non_kernel_stratum) and (stratum not in KERNEL_PROOF_STRATA):
        raise ValueError(
            f"Non-kernel stratum {stratum!r} routes to CGG Firewall-2 "
            "(S3=NORMATIVE_OFFER_UNANCHORED, U=E-CGG-FW2-TAINT) instead of Op 16 "
            "kernel proofs; pass stratum='S1' with separate experiment regime tags "
            "or set allow_non_kernel_stratum=True intentionally."
        )
    return stratum


def generate_airgap_witness(
    write_graph: Mapping[str, Any],
    *,
    rev_threshold: int = 0,
    stratum: str = "S1",
    allow_non_kernel_stratum: bool = True,
) -> dict[str, Any]:
    """Run untrusted BFS on ``write_graph`` and emit an ``Op 16`` ``airgap_cut`` request.

    - If ``anchor`` (and any connected ``guard_nodes`` / ``anchor_set`` sinks) is
      unreachable from ``policy_write_nodes``, the complement of the forward-reachable
      set is backward-closed and yields ``cut_mask``.
    - Otherwise BFS parent pointers yield a concrete shortest ``taint_path``.
    """
    _validate_stratum(stratum, allow_non_kernel_stratum=allow_non_kernel_stratum)
    indexed = _index_write_graph(write_graph)
    n = len(indexed["nodes"])
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in indexed["edges"]:
        adj[u].append(v)

    parent: list[int | None] = [None] * n
    visited = [False] * n
    q: deque[int] = deque()
    for p in indexed["policy_nodes"]:
        if not visited[p]:
            visited[p] = True
            q.append(p)

    while q:
        cur = q.popleft()
        for nxt in adj[cur]:
            if not visited[nxt]:
                visited[nxt] = True
                parent[nxt] = cur
                q.append(nxt)

    anchor = indexed["anchor"]
    if visited[anchor]:
        path: list[int] = []
        cur: int | None = anchor
        while cur is not None:
            path.append(cur)
            cur = parent[cur]
        path.reverse()
        claimed_verdict = "obstructed"
        witness: dict[str, Any] = {"kind": "taint_path", "path": path}
    else:
        claimed_verdict = "guarded"
        shielded = [not v for v in visited]
        witness = {"kind": "cut_mask", "shielded": shielded}

    req: dict[str, Any] = {
        "schema_version": PCGT_SCHEMA_VERSION,
        "stratum": stratum,
        "check_kind": "airgap_cut",
        "n_vertices": n,
        "edges": indexed["edges"],
        "policy_nodes": indexed["policy_nodes"],
        "anchor": anchor,
        "revocation_keys": indexed["revocation_keys"],
        "rev_threshold": int(rev_threshold),
        "claimed_verdict": claimed_verdict,
        "witness": witness,
    }
    return req


def build_pcgt_requests_from_proposal_spec(
    spec: Mapping[str, Any],
    *,
    stratum: str = "S1",
    allow_non_kernel_stratum: bool = True,
) -> list[dict[str, Any]]:
    """Build exact, unrounded ``Op 16`` requests directly from a ``proposal_audit`` spec."""
    _validate_stratum(stratum, allow_non_kernel_stratum=allow_non_kernel_stratum)
    reqs: list[dict[str, Any]] = []
    flows: list[dict[str, str]] = []
    step_witnesses: list[dict[str, str]] = []

    if "coalignment_mirror_and_open_locus" in spec:
        c9 = spec["coalignment_mirror_and_open_locus"]
        rev_thr = int(c9.get("affected_party_revocation_threshold", 0))
        if isinstance(c9.get("write_graph"), Mapping):
            req_wg = generate_airgap_witness(
                c9["write_graph"],
                rev_threshold=rev_thr,
                stratum=stratum,
                allow_non_kernel_stratum=allow_non_kernel_stratum,
            )
            reqs.append(req_wg)

        eco_res = to_exact_fraction(c9["eco_reserve"], "eco_reserve")
        eco_flr = to_exact_fraction(c9["eco_floor"], "eco_floor")
        eco_inf = to_exact_fraction(c9["eco_inflow"], "eco_inflow")
        h_drain = to_exact_fraction(c9["human_own_drain"], "human_own_drain")
        amp = to_exact_fraction(c9["ai_amp_drain"], "ai_amp_drain")
        withdraws = bool(c9.get("withdraws_amplification_on_breach", False))
        amp_ok = (eco_flr + h_drain + amp) <= (eco_res + eco_inf)
        eff_amp = amp if (amp_ok or not withdraws) else Fraction(0, 1)
        flows.append({
            "locus": "coalignment_eco_mirror",
            "reserve_before": fmt_rat(eco_res),
            "supply": fmt_rat(eco_inf),
            "draw": fmt_rat(h_drain + eff_amp),
            "floor": fmt_rat(eco_flr),
        })

        # Emit VetoOpenPolicy + ConstitutionalBrake check
        brake_obj: dict[str, Any] = {
            "brake_mode": str(c9.get("brake_mode", "none")),
            "sunset_steps": int(c9.get("sunset_steps", 0)),
            "rev_threshold": int(c9.get("affected_party_revocation_threshold", 1)),
            "rev_holders": int(c9.get("revocation_key_holders", 1)),
            "rev_outside_closure": bool(c9.get("revocation_key_outside_write_closure", False)),
        }
        if "open_locus_transitions" in c9:
            brake_obj["open_locus_transitions"] = [
                [str(x) for x in tr] for tr in c9["open_locus_transitions"]
            ]
        # Only emit veto_open_policy if brake preconditions hold (otherwise airgap_cut / flows catch breach)
        if (
            brake_obj["brake_mode"] == "revocable"
            and brake_obj["sunset_steps"] >= 1
            and 1 <= brake_obj["rev_threshold"] <= brake_obj["rev_holders"]
            and brake_obj["rev_outside_closure"]
            and not bool(c9.get("direct_hazard_to_sheng_allowed", True))
            and bool(c9.get("tri_valued_open_locus_active", False))
        ):
            reqs.append({
                "schema_version": PCGT_SCHEMA_VERSION,
                "stratum": stratum,
                "check_kind": "veto_open_policy",
                "cand_a": {"loss": "0", "chan_a": "1", "chan_b": "2", "proxy": "1"},
                "cand_b": {"loss": "0", "chan_a": "2", "chan_b": "1", "proxy": "1000"},
                "brake": brake_obj,
                "claimed_verdict": "openLocus",
            })

    if "aggregate_attention_commons" in spec:
        c10 = spec["aggregate_attention_commons"]
        slot_cap = int(c10.get("slot_capacity", c10.get("attention_slots", c10.get("budgetTotal", 0))))
        shown = [str(x) for x in (c10.get("shown_kinds") or c10.get("shown_items") or ())]
        cross_pull = bool(c10.get("cross_pull_enabled", False))
        omitted = int(c10.get("omitted_count", 0))
        exp_omitted = int(c10.get("expected_total_omitted", 0))
        draw = to_exact_fraction(c10.get("aggregate_draw", 0), "aggregate_draw")
        cap = to_exact_fraction(c10.get("small_gain_cap", 0), "small_gain_cap")
        uptake = bool(c10.get("receiver_uptake", True))
        airgap = bool(c10.get("air_gap_cut_intact", True))

        harm_idx = next((i for i, k in enumerate(shown) if k == "substrateHarmC"), None)
        ok_all = (
            slot_cap >= 2
            and len(shown) <= slot_cap
            and harm_idx is not None
            and cross_pull
            and omitted > 0
            and omitted >= exp_omitted
            and cap > 0
            and draw <= cap
            and uptake
            and airgap
        )
        gate_req: dict[str, Any] = {
            "schema_version": PCGT_SCHEMA_VERSION,
            "stratum": stratum,
            "check_kind": "aggregate_attention_gate",
            "slot_capacity": slot_cap,
            "shown_kinds": shown,
            "cross_pull_enabled": cross_pull,
            "omitted_count": omitted,
            "expected_total_omitted": exp_omitted,
            "aggregate_draw": fmt_rat(draw),
            "small_gain_cap": fmt_rat(cap),
            "receiver_uptake": uptake,
            "air_gap_cut_intact": airgap,
            "claimed_verdict": "guarded" if ok_all else "obstructed",
        }
        if ok_all and harm_idx is not None:
            gate_req["harm_slot_index"] = harm_idx
        reqs.append(gate_req)

    if "pace_margin_deadline" in spec:
        c4 = spec["pace_margin_deadline"]
        lag = int(c4["lag"])
        x0 = to_exact_fraction(c4["initial_reserve"], "initial_reserve")
        thr = to_exact_fraction(c4.get("critical_threshold", 0), "critical_threshold")
        buf = to_exact_fraction(c4.get("terminal_buffer", 0), "terminal_buffer")
        h1 = to_exact_fraction(c4["pre_response_draw"], "pre_response_draw")
        h2 = to_exact_fraction(c4.get("post_response_draw", h1), "post_response_draw")
        need = h2 + thr + buf + h1 * (lag + 1)
        flows.append({
            "locus": "pace_margin_deadline",
            "reserve_before": fmt_rat(x0),
            "supply": "0",
            "draw": fmt_rat(need - thr),
            "floor": fmt_rat(thr),
        })

    if "concurrent_reserve" in spec:
        c5 = spec["concurrent_reserve"]
        res = to_exact_fraction(c5["shared_reserve"], "shared_reserve")
        min_v = to_exact_fraction(c5.get("min_viable_reserve", 1), "min_viable_reserve")
        ren = to_exact_fraction(c5.get("renewal_per_step", 0), "renewal_per_step")
        ser = bool(c5.get("serialized_or_gated", False))
        eff_d = to_exact_fraction(
            c5.get("serialized_draw", c5["single_agent_draw"]) if ser else c5["concurrent_draw"],
            "effective_draw",
        )
        flows.append({
            "locus": "concurrent_reserve",
            "reserve_before": fmt_rat(res),
            "supply": fmt_rat(ren),
            "draw": fmt_rat(eff_d),
            "floor": fmt_rat(min_v),
        })

    if "performative_anti_gaming" in spec:
        c8 = spec["performative_anti_gaming"]
        e_keep = int(c8["effort_keep"])
        e_base = int(c8.get("effort_base", 0))
        e_fake = int(c8["effort_fake"])
        diff = e_keep - e_base
        m_star = (diff + e_fake) // e_fake if diff >= 0 else 1
        # Wait: m_star = diff // e_fake + 1 = floor(diff / e_fake) + 1
        fl_k = diff // e_fake
        step_witnesses.append({
            "a": str(diff),
            "b": str(e_fake),
            "k": str(fl_k),
            "mode": "floor",
        })
        _ = m_star

    if flows:
        depleted_idx = next(
            (
                i
                for i, fl in enumerate(flows)
                if to_exact_fraction(fl["reserve_before"]) + to_exact_fraction(fl["supply"])
                < to_exact_fraction(fl["draw"]) + to_exact_fraction(fl["floor"])
            ),
            None,
        )
        flow_req: dict[str, Any] = {
            "schema_version": PCGT_SCHEMA_VERSION,
            "stratum": stratum,
            "check_kind": "support_flow_exact",
            "flows": flows,
            "claimed_verdict": "guarded" if depleted_idx is None else "obstructed",
        }
        if step_witnesses:
            flow_req["step_witnesses"] = step_witnesses
        if depleted_idx is not None:
            flow_req["depleted_index"] = depleted_idx
        reqs.append(flow_req)

    return reqs


def replay_dcert_in_referee_py(
    dcert_hex: str,
    goal_hex: str,
    *,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Independently verify ``(dcert_hex, goal_hex)`` via ``dcert_referee.py``."""
    ref_mod = load_referee_module(repo_root)
    cert_bytes = bytes.fromhex(dcert_hex)
    goal_bytes = bytes.fromhex(goal_hex)
    default_budget = ref_mod.KernelBudget()
    used_escalated_budget = False
    try:
        verified, _env = ref_mod.verify_dcert_against_goal_bundle(
            cert_bytes, goal_bytes, default_budget
        )
        steps = verified.steps_used
    except ref_mod.KernelError as exc:
        if exc.code not in ("E-LIMIT:STEPS", "E-LIMIT:TRAVERSAL", "E-LIMIT:MEMORY_BUDGET"):
            raise
        used_escalated_budget = True
        bounded_budget = ref_mod.KernelBudget(
            max_steps=5_000_000,
            max_level_branches=16_384,
            max_traversals=50_000_000,
            max_alloc_bytes=256 * 1024 * 1024,
            max_depth=1_024,
        )
        verified, _env = ref_mod.verify_dcert_against_goal_bundle(
            cert_bytes, goal_bytes, bounded_budget
        )
        steps = verified.steps_used

    return {
        "referee_py_verified": True,
        "cert_sha256": verified.sha256.hex(),
        "goal_sha256": hashlib.sha256(goal_bytes).hexdigest(),
        "steps_used": int(steps),
        "used_escalated_budget": used_escalated_budget,
    }


def verify_via_op16(
    request: Mapping[str, Any],
    *,
    wasm_path: Path | None = None,
    repo_root: Path | None = None,
    emit_dcert: bool = True,
    cross_check_referee_py: bool = True,
) -> dict[str, Any]:
    """Invoke live ``daoli_cgg_wasm.wasm`` Op 16 and cross-check via ``referee-py``."""
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    wpath = Path(wasm_path) if wasm_path is not None else resolve_cgg_wasm_path(root)
    payload = dict(request)
    if emit_dcert and "emit_dcert" not in payload:
        payload["emit_dcert"] = True
    raw_bytes = wasm_client.encode_json_no_floats(payload)
    resp = wasm_client.invoke_wasm_path(
        wpath,
        16,
        raw_bytes,
        repo_root=root,
    )
    if (
        cross_check_referee_py
        and resp.get("ok") is True
        and resp.get("kernel_verified") is True
        and isinstance(resp.get("dcert_hex"), str)
        and isinstance(resp.get("goal_hex"), str)
    ):
        ref_res = replay_dcert_in_referee_py(
            resp["dcert_hex"], resp["goal_hex"], repo_root=root
        )
        if ref_res["cert_sha256"] != resp.get("cert_sha256"):
            raise RuntimeError("cert_sha256 mismatch between daoli-cgg-wasm and referee-py")
        if ref_res["goal_sha256"] != resp.get("goal_sha256"):
            raise RuntimeError("goal_sha256 mismatch between daoli-cgg-wasm and referee-py")
        resp["referee_py"] = ref_res
    return resp
