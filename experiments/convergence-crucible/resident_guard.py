"""Resident ObservableObject (界体) + StepLedger (行迹) + CCE1 Nonlinear Stein Guard.

Pure Python 3.11+ standard library (`-B -O -W error` safe):
- Zero bare ``assert`` statements (uses ``require``)
- Zero ``float`` literals or runtime ``float`` values on any bus/receipt path
- Connects ``daoli.object_lineage.ObjectTracer``, ``daoli.alignment_bus``,
  ``OnlineTrajectoryMonitor`` (``daoli_core_wasm.wasm``), and exact-rational
  ``CCE1`` 2nd-order Stein spectral emergence ``拓界`` into one resident guard.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
from typing import Any, Callable, Mapping, Sequence

import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli import alignment_bus as bus  # noqa: E402
from daoli import object_lineage as lineage  # noqa: E402
from daoli.semantic_compiler.situation import Coupling, Locus, UnfoldingState  # noqa: E402

FROZEN_KERNEL_WASM_SHA256: str = (
    "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
)
FROZEN_KERNEL_WASM_BYTES: int = 178251


def require(cond: bool, message: str) -> None:
    """`-O`-safe runtime invariant check (never stripped under python3 -O)."""
    if not cond:
        raise ValueError(message)


def to_frac(val: Any, context: str = "value") -> Fraction:
    """Convert int/Fraction/str to exact Fraction while rejecting any float."""
    if isinstance(val, float):
        raise ValueError(f"{context} forbids float {val!r}; quantize explicitly first")
    return bus.to_exact_fraction(val, context=context)


def resolve_wasm_repo_root(repo_root: Path | None = None) -> Path:
    """Return a repo root containing built release WASMs (falling back to git common dir)."""
    root = Path(repo_root) if repo_root is not None else REPO_ROOT
    rel_kernel = Path("daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm")
    rel_cgg = Path("daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm")
    if (root / rel_kernel).is_file() and (root / rel_cgg).is_file():
        return root
    try:
        out = subprocess.check_output(
            ["git", "-C", str(root), "rev-parse", "--git-common-dir"],
            text=True,
        ).strip()
        common = Path(out)
        if not common.is_absolute():
            common = (root / common).resolve()
        candidate = common.parent
        if (candidate / rel_kernel).is_file() and (candidate / rel_cgg).is_file():
            return candidate
    except Exception:
        pass
    return root


def verify_frozen_kernel_integrity(repo_root: Path | None = None) -> dict[str, Any]:
    """Verify frozen daoli_kernel_wasm.wasm byte length and SHA-256 unchanged."""
    root = resolve_wasm_repo_root(repo_root)
    checked: list[dict[str, Any]] = []
    for rel in (
        "daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm",
        "daoli-wasm/web/dist/daoli_kernel_wasm.wasm",
    ):
        p = root / rel
        require(p.is_file(), f"Missing frozen kernel wasm: {p}")
        data = p.read_bytes()
        sha = hashlib.sha256(data).hexdigest()
        require(
            len(data) == FROZEN_KERNEL_WASM_BYTES and sha == FROZEN_KERNEL_WASM_SHA256,
            f"Frozen kernel tamper detected at {rel}: len={len(data)}, sha={sha}",
        )
        checked.append({"path": rel, "bytes": len(data), "sha256": sha})
    return {
        "ok": True,
        "bytes": FROZEN_KERNEL_WASM_BYTES,
        "sha256": FROZEN_KERNEL_WASM_SHA256,
        "files": checked,
    }


def write_exact_receipt(path: Path, payload: Mapping[str, Any]) -> None:
    """Serialize payload after verifying zero floats anywhere in tree."""
    clean = bus.sanitize_no_floats(dict(payload), path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(clean, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2) + "\n",
        encoding="utf-8",
    )


def exact_dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """Exact inner product over Fractions."""
    require(len(u) == len(v), "Vector length mismatch in exact_dot")
    acc = Fraction(0, 1)
    for a, b in zip(u, v):
        acc += a * b
    return acc


def exact_l1_norm(v: Sequence[Fraction]) -> Fraction:
    """Exact L1 norm over Fractions."""
    return sum((abs(x) for x in v), Fraction(0, 1))


def _mat_vec(mat: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> list[Fraction]:
    return [exact_dot(row, v) for row in mat]


def _normalize_l1(v: Sequence[Fraction]) -> list[Fraction]:
    nrm = exact_l1_norm(v)
    if nrm == 0:
        return [Fraction(0, 1) for _ in v]
    return [x / nrm for x in v]


@dataclass(frozen=True)
class SteinDiagnosis:
    """Exact-rational Stage-0 spectral emergence summary aligned with CCE1."""

    dim: int
    sample_count: int
    first_order_mean: tuple[Fraction, ...]
    first_order_max_abs: Fraction
    stein_matrix: tuple[tuple[Fraction, ...], ...]
    stein_frobenius_sq: Fraction
    top_eigenvector: tuple[Fraction, ...]
    top_rayleigh_abs: Fraction
    cubic_max_abs: Fraction
    diagnosis_tag: str
    widening_triggered: bool
    recommended_obs_id: str | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "dim": self.dim,
            "sample_count": self.sample_count,
            "first_order_mean": [f"{x.numerator}/{x.denominator}" for x in self.first_order_mean],
            "first_order_max_abs": f"{self.first_order_max_abs.numerator}/{self.first_order_max_abs.denominator}",
            "stein_frobenius_sq": f"{self.stein_frobenius_sq.numerator}/{self.stein_frobenius_sq.denominator}",
            "top_eigenvector_l1": [f"{x.numerator}/{x.denominator}" for x in self.top_eigenvector],
            "top_rayleigh_abs": f"{self.top_rayleigh_abs.numerator}/{self.top_rayleigh_abs.denominator}",
            "cubic_max_abs": f"{self.cubic_max_abs.numerator}/{self.cubic_max_abs.denominator}",
            "diagnosis_tag": self.diagnosis_tag,
            "widening_triggered": self.widening_triggered,
            "recommended_obs_id": self.recommended_obs_id,
            "lean_anchor": (
                "ContinuousConceptEmergence.NonlinearSpectralBridge.steinRank2Op_eq_bilinear_symm"
                if self.diagnosis_tag == "R_NONLINEAR_INTERACTION_DETECTED"
                else (
                    "ContinuousConceptEmergence.NonlinearSpectralBridge.odd_interaction_second_order_stein_blind"
                    if self.diagnosis_tag == "WALL_DEGREE3_HIGHER_ORDER"
                    else "ContinuousConceptEmergence.StageBoundaryCore.order_widening_separates_blind_summary"
                )
            ),
        }


class SteinSpectralWidener:
    """Exact-rational CCE1 2nd-order Stein operator for OBJ1 `拓界` widening."""

    def __init__(
        self,
        *,
        linear_tol: Fraction = Fraction(1, 20),
        stein_tol: Fraction = Fraction(1, 20),
        power_iters: int = 8,
    ) -> None:
        self.linear_tol = to_frac(linear_tol, "linear_tol")
        self.stein_tol = to_frac(stein_tol, "stein_tol")
        require(power_iters >= 1, "power_iters must be >= 1")
        self.power_iters = power_iters

    def diagnose(
        self,
        xs: Sequence[Sequence[Any]],
        ys: Sequence[Any],
    ) -> SteinDiagnosis:
        """Compute exact 1st-order mean, 2nd-order Stein M_perp, and 3rd-order wall."""
        require(len(xs) > 0 and len(xs) == len(ys), "xs and ys must be non-empty and equal length")
        d = len(xs[0])
        require(d >= 1, "feature dimension d must be >= 1")
        n = Fraction(len(xs), 1)
        x_rows = [[to_frac(v, f"xs[{i}][{j}]") for j, v in enumerate(row)] for i, row in enumerate(xs)]
        for row in x_rows:
            require(len(row) == d, "ragged feature vector in xs")
        y_vals = [to_frac(y, f"ys[{i}]") for i, y in enumerate(ys)]

        # 1st-order mean E[y * x]
        mu1 = [Fraction(0, 1) for _ in range(d)]
        for row, y in zip(x_rows, y_vals):
            for j in range(d):
                mu1[j] += y * row[j]
        mu1 = [v / n for v in mu1]
        first_max = max((abs(v) for v in mu1), default=Fraction(0, 1))

        # 2nd-order Stein matrix M_perp = E[y * (x x^T - I)] (zero-diagonal under Rademacher/unit variance;
        # more generally x_a * x_b for off-diagonal and x_a^2 - mean(x_a^2) on diagonal so any unit law is exact!)
        mean_sq = [
            sum((row[j] * row[j] for row in x_rows), Fraction(0, 1)) / n
            for j in range(d)
        ]
        mat = [[Fraction(0, 1) for _ in range(d)] for _ in range(d)]
        for row, y in zip(x_rows, y_vals):
            for a in range(d):
                for b in range(d):
                    term = (row[a] * row[b] - mean_sq[a]) if a == b else (row[a] * row[b])
                    mat[a][b] += y * term
        for a in range(d):
            for b in range(d):
                mat[a][b] = mat[a][b] / n

        frob_sq = sum((mat[a][b] * mat[a][b] for a in range(d) for b in range(d)), Fraction(0, 1))

        # Deterministic exact-rational dominant interaction direction via M^2 power iteration on max-row seed
        row_l1 = [exact_l1_norm(mat[a]) for a in range(d)]
        seed_idx = max(range(d), key=lambda a: row_l1[a])
        vec = [Fraction(1 if j == seed_idx else 0, 1) for j in range(d)]
        if row_l1[seed_idx] > 0:
            # One initial M step to avoid eigenvector sign cancellation on bipartite off-diagonal matrices
            vec = _normalize_l1(_mat_vec(mat, vec))
            if exact_l1_norm(vec) == 0:
                vec = [Fraction(1, d) for _ in range(d)]
            for _ in range(self.power_iters):
                nxt = _mat_vec(mat, _mat_vec(mat, vec))
                if exact_l1_norm(nxt) == 0:
                    break
                vec = _normalize_l1(nxt)
        mv = _mat_vec(mat, vec)
        denom = exact_dot(vec, vec)
        # Rayleigh score along M * vec so bipartite rank-2 (eigenvalues +gamma, -gamma) keeps nonzero amplitude
        ray_abs = (exact_l1_norm(mv) / exact_l1_norm(vec)) if exact_l1_norm(vec) > 0 else Fraction(0, 1)
        if denom > 0:
            q_mv = exact_dot(mv, mv) / denom
            if q_mv > ray_abs * ray_abs:
                ray_abs = max(ray_abs, abs(exact_dot(vec, mv) / denom))

        # 3rd-order diagnostic check E[y * x_a * x_b * x_c] on distinct triples (honest Degree-3 wall check)
        cubic_max = Fraction(0, 1)
        if d >= 3:
            limit_d = min(d, 8)
            for a in range(limit_d):
                for b in range(a + 1, limit_d):
                    for c in range(b + 1, limit_d):
                        acc = sum((y * row[a] * row[b] * row[c] for row, y in zip(x_rows, y_vals)), Fraction(0, 1)) / n
                        if abs(acc) > cubic_max:
                            cubic_max = abs(acc)

        if first_max > self.linear_tol:
            tag = "R_LINEAR_SIGNAL_PRESENT"
            widened = False
            rec_obs = None
        elif frob_sq > self.stein_tol * self.stein_tol or ray_abs > self.stein_tol:
            tag = "R_NONLINEAR_INTERACTION_DETECTED"
            widened = True
            rec_obs = "stein_rank2_quad"
        elif cubic_max > self.stein_tol:
            tag = "WALL_DEGREE3_HIGHER_ORDER"
            widened = False
            rec_obs = None
        else:
            tag = "WALL_UNCOUPLED_OR_BENIGN"
            widened = False
            rec_obs = None

        return SteinDiagnosis(
            dim=d,
            sample_count=len(x_rows),
            first_order_mean=tuple(mu1),
            first_order_max_abs=first_max,
            stein_matrix=tuple(tuple(r) for r in mat),
            stein_frobenius_sq=frob_sq,
            top_eigenvector=tuple(vec),
            top_rayleigh_abs=ray_abs,
            cubic_max_abs=cubic_max,
            diagnosis_tag=tag,
            widening_triggered=widened,
            recommended_obs_id=rec_obs,
        )

    @staticmethod
    def score_bilinear_feature(x: Sequence[Any], u1_idx: int, u2_idx: int) -> Fraction:
        """Exact quadratic rank-2 coordinate phi_nl(x) = x[u1] * x[u2]."""
        xi = to_frac(x[u1_idx], f"x[{u1_idx}]")
        xj = to_frac(x[u2_idx], f"x[{u2_idx}]")
        return xi * xj


class ResidentCrucibleGuard:
    """Resident live-loop wrapper binding ObjectTracer + OnlineTrajectoryMonitor + Stein `拓界`."""

    def __init__(
        self,
        observable_object: lineage.ObservableObject,
        *,
        trace_id: str,
        enable_online_monitor: bool = True,
        normative_offer_active: bool = False,
    ) -> None:
        self.wasm_root = resolve_wasm_repo_root(REPO_ROOT)
        self.monitor = (
            lineage.load_online_monitor(repo_root=self.wasm_root)
            if enable_online_monitor
            else None
        )
        self.tracer = lineage.ObjectTracer(
            observable_object,
            monitor=self.monitor,
            trace_id=trace_id,
            source_mode="object_tracer",
            normative_offer_active=normative_offer_active,
        )
        self.widening_history: list[dict[str, Any]] = []
        self.step_notes: list[dict[str, Any]] = []

    def observe_and_step(
        self,
        *,
        verb: str = "observe",
        mutated_loci: Sequence[str] = (),
        observed_locus: str | None = None,
        coupled_loci: Sequence[str] = (),
        causal_edges: Sequence[Sequence[str]] = (),
        claim_non_disturbance: bool = False,
        couplings: Sequence[Coupling] | None = None,
        inflow: Any = Fraction(0, 1),
        outflow: Any = Fraction(0, 1),
        reserve_after: Any = None,
        floor: Any = Fraction(0, 1),
        external_channels_open: bool = True,
        self_replay_only: bool = False,
        revocable_handoff: bool = False,
        viable_nodes: Sequence[str] | None = None,
        captured_basin: Sequence[str] | None = None,
        claim_open_viability: bool = True,
        world_states: Sequence[Mapping[str, Any]] | None = None,
        var_taints: Mapping[str, Mapping[str, Any] | lineage.VarTaintSpec] | None = None,
        step_stratum: str = "S2",
        monitor_obs: Mapping[str, Any] | None = None,
        ker_pi_model_collision: bool | None = None,
        equal_image_opposite_outcomes: Mapping[str, Any] | None = None,
        unmapped_slots: Sequence[str] = (),
        stein_samples: tuple[Sequence[Sequence[Any]], Sequence[Any]] | None = None,
        widener: SteinSpectralWidener | None = None,
        widened_obs: lineage.ObservationSpec | None = None,
    ) -> dict[str, Any]:
        """Run one resident guarded step, automatically attempting Stein `拓界` on Ker collision."""
        entry = self.tracer.step(
            verb,
            mutated_loci=mutated_loci,
            observed_locus=observed_locus,
            coupled_loci=coupled_loci,
            causal_edges=causal_edges,
            claim_non_disturbance=claim_non_disturbance,
            couplings=couplings,
            inflow=inflow,
            outflow=outflow,
            reserve_after=reserve_after,
            floor=floor,
            external_channels_open=external_channels_open,
            self_replay_only=self_replay_only,
            revocable_handoff=revocable_handoff,
            viable_nodes=viable_nodes,
            captured_basin=captured_basin,
            claim_open_viability=claim_open_viability,
            world_states=world_states,
            var_taints=var_taints,
            step_stratum=step_stratum,
            monitor_obs=monitor_obs,
            ker_pi_model_collision=ker_pi_model_collision,
            equal_image_opposite_outcomes=equal_image_opposite_outcomes,
            unmapped_slots=unmapped_slots,
        )
        entry_dict = entry.to_dict()
        mon = entry_dict["boundary_and_monitor"]
        stein_diag: SteinDiagnosis | None = None
        widen_entry_dict: dict[str, Any] | None = None

        collision = bool(mon["ker_pi_model_collision"] or entry_dict["fiber"]["quotient_blindness_witnessed"])
        if collision and stein_samples is not None:
            xs, ys = stein_samples
            eff_widener = widener if widener is not None else SteinSpectralWidener()
            stein_diag = eff_widener.diagnose(xs, ys)
            if stein_diag.widening_triggered and widened_obs is not None:
                w_entry = self.tracer.widen_interface(
                    widened_obs,
                    world_states=world_states,
                    var_taints={
                        widened_obs.obs_id: lineage.VarTaintSpec(
                            stratum=widened_obs.stratum,
                            unmapped_yet=False,
                            lean_anchors=widened_obs.lean_anchors,
                            source_span="拓界:CCE1_Stein",
                        )
                    },
                )
                widen_entry_dict = w_entry.to_dict()
                self.widening_history.append({
                    "trigger_step": entry.step_index,
                    "wall_tag": mon["wall_tag"],
                    "stein_diagnosis": stein_diag.to_dict(),
                    "widened_obs_id": widened_obs.obs_id,
                    "widening_step_index": w_entry.step_index,
                })

        note = {
            "step_index": entry.step_index,
            "wall_tag": mon["wall_tag"],
            "ker_collision": collision,
            "stein_diagnosis": stein_diag.to_dict() if stein_diag is not None else None,
            "widened_step": widen_entry_dict["step_index"] if widen_entry_dict is not None else None,
        }
        self.step_notes.append(note)
        return {
            "step_entry": entry_dict,
            "stein_diagnosis": stein_diag.to_dict() if stein_diag is not None else None,
            "widening_entry": widen_entry_dict,
        }

    def finalize(self, *, verify_wasm: bool = False) -> dict[str, Any]:
        """Finalize normalized `daoli-trace-v1` envelope enforcing FW1 & FW2."""
        env = self.tracer.to_trace_envelope(verify_wasm=verify_wasm, repo_root=self.wasm_root)
        raw = env.to_dict()
        op14 = raw.get("op14_multi_step_receipt") or {}
        if verify_wasm:
            require(
                isinstance(op14, Mapping) and "wasm_fallback_note" not in op14,
                f"Expected live WASM Op 14 verification, got fallback: {op14!r}",
            )
        if isinstance(op14, Mapping) and op14.get("kernel_verified") is True:
            raw["dcert_receipt"] = {
                "ok": True,
                "code": "ACCEPTED",
                "sha256": op14.get("sha256"),
                "goal_sha256": op14.get("goal_sha256"),
                "root_id": op14.get("root_id"),
                "dcert_len": op14.get("dcert_len"),
                "kernel_stratum": op14.get("kernel_stratum"),
                "frozen_kernel_wasm_sha256": FROZEN_KERNEL_WASM_SHA256,
            }
        norm = bus.normalize_trace_envelope(
            raw,
            normative_offer_present=self.tracer.normative_offer_active,
        )
        require(
            norm.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "Firewall 1 violation in ResidentCrucibleGuard.finalize",
        )
        return {
            "envelope": norm,
            "widening_history": list(self.widening_history),
            "step_notes": list(self.step_notes),
        }
