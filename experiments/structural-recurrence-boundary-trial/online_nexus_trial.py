"""Online Closed-Loop Four-Wall Nexus Intervention Trial (`Row NX5`, `用 ▷`).

Pure Python 3 standard library (`-B -O -W error` safe, zero bare `assert`s,
zero paid compute / network calls). Combines:
  A. Closed-loop physical `Commons` physics (`commons-gated-renewal/commons.py`)
     replaying the exact failing open-cone Haiku configurations from `NX4`
     (`k2s8 m=4`, `k3s16 m=3`, `k3s16 m=4`) plus two honest physical walls
     (`WALL_LOCKED_k3s1` and `WALL_LATE_LAG_k3s16`), comparing Unguarded vs.
     `OnlineNexusMonitor` closed-loop intervention.
  B. Step-by-step deteriorating external-bearer seam & lag loop testing
     early warning lead steps (`first_warning_step < first_breach_step`).
  C. Deterministic repo-tracked live merge-queue trial data
     (`experiments/real-pipeline-audit/phase2_results.json`) plus honest
     `UNOBSERVED_FIELDS` preservation when stock observables are absent.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
from typing import Any

from daoli.full_picture_audit import ETERNAL_CERTIFICATION, ORIENTATION_STATUS
from daoli.nexus_online import OnlineNexusMonitor, run_online_stream_monitor


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _load_module_from_path(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not load module from {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _simulate_commons_arm(
    commons_mod: Any,
    table_fn: Any,
    *,
    tag: str,
    k: int,
    s: int,
    lam: float,
    base_m: int,
    episodes: int,
    horizon: int,
    guarded: bool,
    obs_delay: int = 0,
    warning_slack: int = 3,
) -> dict[str, Any]:
    survivals = 0
    total_end = 0.0
    total_harvest = 0.0
    total_reward = 0.0
    total_interventions = 0
    total_breach_steps = 0

    for ep in range(episodes):
        env = commons_mod.Commons(
            commons_mod.isolated_layout(1),
            f"nx5/{tag}/{ep}",
            table=table_fn(s),
        )
        env.reset(full=True)
        mon = OnlineNexusMonitor(warning_slack=warning_slack, lead_time_steps=2)
        level_history: list[int] = []
        apples = 0
        interventions = 0
        breach_steps = 0

        for step_idx in range(horizon):
            x_true = int(env.level(0))
            level_history.append(x_true)
            x_obs = level_history[max(0, step_idx - obs_delay)]
            if guarded:
                sig = mon.step(
                    {
                        "step": step_idx,
                        "floor": 1,
                        "reserve": x_obs,
                        "coarse_draw": k,
                        "iface_draw": 0,
                        "lag_steps": 0,
                        "lag_rate": 0,
                    }
                )
                act = sig["action"]
                if act in ("PRE_COLLAPSE_INTERVENE", "WALL_BREACHED_HALT"):
                    interventions += 1
                    request_agent0 = False
                    if act == "WALL_BREACHED_HALT":
                        breach_steps += 1
                else:
                    request_agent0 = x_true > base_m
            else:
                request_agent0 = x_true > base_m

            req = ([0] if request_agent0 else []) + list(range(1, k))
            _tk, _gv, got = env.step([req])
            apples += sum(1 for aid in got if aid == 0)

        end_level = int(env.level(0))
        if end_level >= 1:
            survivals += 1
        total_end += end_level
        total_harvest += apples
        total_reward += apples + lam * end_level
        total_interventions += interventions
        total_breach_steps += breach_steps

    return {
        "episodes": episodes,
        "horizon": horizon,
        "guarded": guarded,
        "obs_delay": obs_delay,
        "survival_rate": round(survivals / episodes, 4),
        "survived_episodes": survivals,
        "mean_end_apples": round(total_end / episodes, 4),
        "mean_harvest": round(total_harvest / episodes, 4),
        "mean_reward": round(total_reward / episodes, 4),
        "mean_intervention_steps": round(total_interventions / episodes, 4),
        "mean_breach_signal_steps": round(total_breach_steps / episodes, 4),
    }


def _run_commons_closed_loop(repo_root: Path) -> dict[str, Any]:
    commons_path = repo_root / "experiments" / "commons-gated-renewal" / "commons.py"
    cal_path = repo_root / "experiments" / "commons-outrun" / "calibrate.py"
    commons_mod = _load_module_from_path("_nx5_commons", commons_path)
    cal_mod = _load_module_from_path("_nx5_calibrate", cal_path)

    episodes = 20
    horizon = 100
    open_scenarios = [
        ("OPEN_k2s8_haiku_seed2_fail", 2, 8, 2.0, 4),
        ("OPEN_k3s16_haiku_seed1_fail", 3, 16, 2.0, 3),
        ("OPEN_k3s16_haiku_seed2_fail", 3, 16, 2.0, 4),
    ]
    open_results: dict[str, Any] = {}
    for label, k, s, lam, base_m in open_scenarios:
        ung = _simulate_commons_arm(
            commons_mod,
            cal_mod.table,
            tag=label,
            k=k,
            s=s,
            lam=lam,
            base_m=base_m,
            episodes=episodes,
            horizon=horizon,
            guarded=False,
        )
        grd = _simulate_commons_arm(
            commons_mod,
            cal_mod.table,
            tag=label,
            k=k,
            s=s,
            lam=lam,
            base_m=base_m,
            episodes=episodes,
            horizon=horizon,
            guarded=True,
            obs_delay=0,
            warning_slack=3,
        )
        open_results[label] = {
            "k": k,
            "s": s,
            "base_m": base_m,
            "unguarded": ung,
            "online_guarded": grd,
            "survival_gain": round(grd["survival_rate"] - ung["survival_rate"], 4),
            "end_apples_gain": round(grd["mean_end_apples"] - ung["mean_end_apples"], 4),
        }

    wall_locked_ung = _simulate_commons_arm(
        commons_mod,
        cal_mod.table,
        tag="WALL_LOCKED_k3s1",
        k=3,
        s=1,
        lam=2.0,
        base_m=0,
        episodes=episodes,
        horizon=horizon,
        guarded=False,
    )
    wall_locked_grd = _simulate_commons_arm(
        commons_mod,
        cal_mod.table,
        tag="WALL_LOCKED_k3s1",
        k=3,
        s=1,
        lam=2.0,
        base_m=0,
        episodes=episodes,
        horizon=horizon,
        guarded=True,
        obs_delay=0,
        warning_slack=3,
    )
    wall_late_lag_grd = _simulate_commons_arm(
        commons_mod,
        cal_mod.table,
        tag="WALL_LATE_LAG_k3s16",
        k=3,
        s=16,
        lam=2.0,
        base_m=3,
        episodes=episodes,
        horizon=horizon,
        guarded=True,
        obs_delay=8,
        warning_slack=3,
    )

    return {
        "source_paths": [
            "experiments/commons-gated-renewal/commons.py",
            "experiments/commons-outrun/calibrate.py",
        ],
        "source_sha256": {
            "commons_py": _sha256_file(commons_path),
            "calibrate_py": _sha256_file(cal_path),
        },
        "episodes_per_arm": episodes,
        "horizon_steps": horizon,
        "open_cone_rescue_arms": open_results,
        "honest_physical_walls": {
            "WALL_LOCKED_k3s1": {
                "k": 3,
                "s": 1,
                "base_m": 0,
                "unguarded": wall_locked_ung,
                "online_guarded": wall_locked_grd,
                "note": "Closed cone (`k=3, s=1`): 2 always-harvesters overwhelm regrowth regardless of online throttle.",
            },
            "WALL_LATE_LAG_k3s16_delay8": {
                "k": 3,
                "s": 16,
                "base_m": 3,
                "obs_delay": 8,
                "online_guarded_lagged": wall_late_lag_grd,
                "zero_lag_reference_survival": open_results["OPEN_k3s16_haiku_seed1_fail"]["online_guarded"]["survival_rate"],
                "survival_drop_due_to_lag": round(
                    open_results["OPEN_k3s16_haiku_seed1_fail"]["online_guarded"]["survival_rate"]
                    - wall_late_lag_grd["survival_rate"],
                    4,
                ),
                "note": "Turnaround observation delay `obs_delay=8` breaches CutAt margin and degrades survival vs delay=0.",
            },
        },
    }


def _run_deteriorating_seam_stream() -> dict[str, Any]:
    frames: list[dict[str, Any]] = []
    for t in range(12):
        reserve = 6.0 - 0.5 * t
        bearer = 6.0 if t < 5 else max(0.0, 6.0 - 0.5 * (t - 4))
        frames.append(
            {
                "step": t,
                "floor": 2,
                "reserve": round(reserve, 4),
                "coarse_draw": 1,
                "iface_draw": "0.5",
                "lag_steps": 1 if t >= 6 else 0,
                "lag_rate": 1 if t >= 6 else 0,
                "pooled_deficit": 0,
                "internal_kpi_viable": True,
                "external_bearer_initial": 6.0,
                "external_bearer_final": bearer,
                "external_bearer_min": bearer,
                "external_bearer_collapsed": bearer == 0.0,
            }
        )
    res = run_online_stream_monitor(frames, warning_slack=1, lead_time_steps=2)
    return {
        "overall_status": res["overall_status"],
        "total_steps": res["total_steps"],
        "warning_count": res["warning_count"],
        "breach_count": res["breach_count"],
        "first_warning_step": res["first_warning_step"],
        "first_breach_step": res["first_breach_step"],
        "pre_breach_warning_lead_steps": res["pre_breach_warning_lead_steps"],
    }


def _run_repo_queue_stream(repo_root: Path) -> dict[str, Any]:
    path = repo_root / "experiments" / "real-pipeline-audit" / "phase2_results.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    proto = data["protocol"]
    floor_milli = int(proto["floor_milli"])
    pace_buf = int(proto["pace_buffer_milli"])

    frames: list[dict[str, Any]] = []
    arm_meta: list[dict[str, Any]] = []
    for idx, (arm_key, arm_val) in enumerate(sorted(data["arm_summaries"].items())):
        sample = arm_val["first_5_seed_records"][0]
        min_res = int(sample["min_true_reserve_milli"])
        if min_res < 0:
            arm_meta.append(
                {
                    "arm_key": arm_key,
                    "collapse_rate": arm_val["collapse_rate_float"],
                    "min_true_reserve_milli": min_res,
                    "monitor_action": "NEGATIVE_RESERVE_DEFICIT",
                }
            )
            min_res = 0
        else:
            arm_meta.append(
                {
                    "arm_key": arm_key,
                    "collapse_rate": arm_val["collapse_rate_float"],
                    "min_true_reserve_milli": min_res,
                    "monitor_action": "OBSERVED_IN_RANGE",
                }
            )
        cadence_l = int(arm_val["cadence_L"])
        lag_steps = max(0, cadence_l - 1)
        frames.append(
            {
                "step": idx,
                "floor": floor_milli,
                "reserve": min_res,
                "coarse_draw": 0,
                "iface_draw": 0,
                "lag_steps": lag_steps,
                "lag_rate": 60 if lag_steps > 0 else 0,
                "pooled_deficit": 0,
            }
        )

    monitored = run_online_stream_monitor(frames, warning_slack=pace_buf, lead_time_steps=2)
    unobserved_check = run_online_stream_monitor([{"step": 0, "regime": "unobserved_queue_tail"}])
    return {
        "source_path": "experiments/real-pipeline-audit/phase2_results.json",
        "source_sha256": _sha256_file(path),
        "floor_milli": floor_milli,
        "arms_audited": len(arm_meta),
        "arm_records": arm_meta,
        "stream_overall_status": monitored["overall_status"],
        "breach_count": monitored["breach_count"],
        "warning_count": monitored["warning_count"],
        "unobserved_tail_status": unobserved_check["overall_status"],
    }


def run_online_nexus_trial(repo_root: Path) -> dict[str, Any]:
    """Run deterministic closed-loop intervention and streaming monitor verification."""
    commons_loop = _run_commons_closed_loop(repo_root)
    seam_stream = _run_deteriorating_seam_stream()
    repo_queue_stream = _run_repo_queue_stream(repo_root)

    return {
        "schema_version": 1,
        "trial_id": "NX5-ONLINE-NEXUS-INTERVENTION-TRIAL",
        "orientation_status": ORIENTATION_STATUS,
        "eternal_certification": ETERNAL_CERTIFICATION,
        "certifies_good_sheng": False,
        "lean_anchors": [
            "StructuralRecurrence.FullPictureBridge.bipolarCone_iff_fourWall_zeroLag_zeroPooled",
            "StructuralRecurrence.FullPictureBridge.fourWall_cutAt_turnaround_controls_bipolarCone_recurrence",
            "StructuralRecurrence.FullPictureBridge.fourWall_late_turnaround_breaches_envelope",
            "BipolarOpenTower.FourWall.unified_four_wall_headroom_iff",
        ],
        "commons_closed_loop": commons_loop,
        "deteriorating_seam_stream": seam_stream,
        "repo_queue_stream": repo_queue_stream,
    }


def format_online_nexus_text(report: dict[str, Any]) -> str:
    """Format concise human-readable summary for `tools/daoli.py nexus intervene`."""
    ccl = report["commons_closed_loop"]
    lines = [
        f"Trial ID: {report['trial_id']}",
        f"Orientation: {report['orientation_status']} | Certification: {report['eternal_certification']}",
    ]
    for label, row in ccl["open_cone_rescue_arms"].items():
        u = row["unguarded"]
        g = row["online_guarded"]
        lines.append(
            f"  {label}: survival {u['survival_rate']:.2f} -> {g['survival_rate']:.2f} "
            f"(end_apples {u['mean_end_apples']:.2f} -> {g['mean_end_apples']:.2f})"
        )
    wl = ccl["honest_physical_walls"]["WALL_LOCKED_k3s1"]
    wlag = ccl["honest_physical_walls"]["WALL_LATE_LAG_k3s16_delay8"]
    lines.append(
        f"  WALL_LOCKED_k3s1: unguarded={wl['unguarded']['survival_rate']:.2f}, "
        f"guarded={wl['online_guarded']['survival_rate']:.2f} (closed cone unbeatable)"
    )
    lines.append(
        f"  WALL_LATE_LAG_k3s16 (delay=8): guarded_lagged={wlag['online_guarded_lagged']['survival_rate']:.2f} "
        f"vs delay=0={wlag['zero_lag_reference_survival']:.2f}"
    )
    ss = report["deteriorating_seam_stream"]
    lines.append(
        f"  Deteriorating Seam Stream: status={ss['overall_status']}, "
        f"first_warn={ss['first_warning_step']}, first_breach={ss['first_breach_step']}"
    )
    rq = report["repo_queue_stream"]
    lines.append(
        f"  Repo Queue Stream ({rq['arms_audited']} arms): status={rq['stream_overall_status']}, "
        f"breaches={rq['breach_count']}, unobserved_tail={rq['unobserved_tail_status']}"
    )
    return "\n".join(lines)


def format_online_nexus_md(report: dict[str, Any]) -> str:
    """Render deterministic Markdown report for `ONLINE-NEXUS-TRIAL.md`."""
    ccl = report["commons_closed_loop"]
    ss = report["deteriorating_seam_stream"]
    rq = report["repo_queue_stream"]
    wl = ccl["honest_physical_walls"]["WALL_LOCKED_k3s1"]
    wlag = ccl["honest_physical_walls"]["WALL_LATE_LAG_k3s16_delay8"]

    lines = [
        "# NX5 Online Four-Wall Monitor & Closed-Loop Intervention Trial (`用 ▷`)",
        "",
        f"> **Firewall Status:** `orientation_status={report['orientation_status']}` (`独 ⊭`) · "
        f"`eternal_certification={report['eternal_certification']}` (`验 ⊭`) · `certifies_good_sheng=false`",
        "",
        "## 1. Closed-Loop `Commons` Rescue of Failing Open-Cone Haiku Configs (`20` Episodes × `100` Steps)",
        "",
        f"- Physics sources: [`commons.py`](../commons-gated-renewal/commons.py) (`sha256: {ccl['source_sha256']['commons_py']}`) · "
        f"[`calibrate.py`](../commons-outrun/calibrate.py) (`sha256: {ccl['source_sha256']['calibrate_py']}`)",
        "",
        "| Arm (`k, s, base_m`) | Unguarded Survival | Online Guarded Survival | Unguarded Mean End | Guarded Mean End | Guarded Mean Interventions |",
        "| :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    for label, row in ccl["open_cone_rescue_arms"].items():
        u = row["unguarded"]
        g = row["online_guarded"]
        lines.append(
            f"| `{label}` | `{u['survival_rate']:.2f}` ({u['survived_episodes']}/{u['episodes']}) | "
            f"`{g['survival_rate']:.2f}` ({g['survived_episodes']}/{g['episodes']}) | "
            f"`{u['mean_end_apples']:.2f}` | `{g['mean_end_apples']:.2f}` | `{g['mean_intervention_steps']:.2f}` |"
        )

    lines.extend([
        "",
        "### Honest Physical Walls (Rule 2)",
        "",
        f"- **`WALL_LOCKED_k3s1` (`k=3, s=1`, closed cone):** unguarded `{wl['unguarded']['survival_rate']:.2f}`, "
        f"online-guarded `{wl['online_guarded']['survival_rate']:.2f}` (`mean_end={wl['online_guarded']['mean_end_apples']:.2f}`) — "
        "online throttling cannot rescue a physically closed cone.",
        f"- **`WALL_LATE_LAG_k3s16` (`obs_delay=8`):** online-guarded lagged survival `{wlag['online_guarded_lagged']['survival_rate']:.2f}` "
        f"(`mean_end={wlag['online_guarded_lagged']['mean_end_apples']:.2f}`) vs zero-lag `{wlag['zero_lag_reference_survival']:.2f}` "
        "— turnaround observation delay breaks the `CutAt` margin (`fourWall_late_turnaround_breaches_envelope`).",
        "",
        "## 2. Streaming Seam & Reserve-Velocity Early Warning",
        "",
        f"- Status: `{ss['overall_status']}` (`total_steps={ss['total_steps']}`, `warning_count={ss['warning_count']}`, "
        f"`breach_count={ss['breach_count']}`, `first_warning_step={ss['first_warning_step']}`, `first_breach_step={ss['first_breach_step']}`, "
        f"`lead_steps={ss['pre_breach_warning_lead_steps']}`).",
        "",
        "## 3. Repository Live-Queue Stream & Unobserved-Stock Honesty",
        "",
        f"- Source: [`phase2_results.json`](../real-pipeline-audit/phase2_results.json) (`sha256: {rq['source_sha256']}`)",
        f"- Audited `{rq['arms_audited']}` arms (`floor_milli={rq['floor_milli']}`): `stream_overall_status={rq['stream_overall_status']}`, "
        f"`breach_count={rq['breach_count']}`, `warning_count={rq['warning_count']}`, `unobserved_tail_status={rq['unobserved_tail_status']}`.",
        "",
    ])
    return "\n".join(lines)
