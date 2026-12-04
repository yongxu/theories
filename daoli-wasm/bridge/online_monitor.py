"""Online Trajectory & Ker(pi_model) Widening Monitor.

Pure Python 3.11+ standard library (`-B -O`-safe, zero `assert`, zero `float`,
exact `fractions.Fraction` / integer arithmetic).

Composes exact-rational `run_fb4_monitor` (Ville e-process + pointwise 4-observable
bounds) with `PRC3` two-projection `situation_confrontation` (`run_prc3_audit`) via
`daoli-core` WASM and classifies every outcome cleanly:
  - Passing prefix -> `WALL_FIREWALL1_FINITE_PREFIX`
    (`ATTRIBUTION_CONSISTENT_NOT_ETERNAL`, never `VALID`);
  - Hidden verbal premise failed -> `ATTRIBUTION_KER_PI_LANG`
    (actionable verbal widening naming failed hidden premises);
  - All formal premises & model hold yet reality fails, WITH two-world
    equal-model-image opposite-outcome witness -> `WALL_MODEL_FIBER_COLLAPSE`
    (halts verbal refinement; emits explicit observable-interface widening demand
    referencing `model_fiber_split_refutes_every_verbal_refinement`);
  - Ville threshold crossed -> `WALL_VILLE_THRESHOLD_CROSSED` with exact
    0-based `crossing_step`, exact `Fraction` `wealth`, and `offending_observable`.
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

try:
    from . import frontdoor as _fd
    from . import wasm_backend as _backend
except ImportError:  # pragma: no cover - direct unittest discovery on bridge/
    import frontdoor as _fd
    import wasm_backend as _backend

WALL_FIREWALL1_FINITE_PREFIX: str = "WALL_FIREWALL1_FINITE_PREFIX"
WALL_MODEL_FIBER_COLLAPSE: str = "WALL_MODEL_FIBER_COLLAPSE"
WALL_FIREWALL1_MODEL_DEFEAT: str = "WALL_FIREWALL1_MODEL_DEFEAT"
WALL_VILLE_THRESHOLD_CROSSED: str = "WALL_VILLE_THRESHOLD_CROSSED"

ATTRIBUTION_CONSISTENT_NOT_ETERNAL: str = "ATTRIBUTION_CONSISTENT_NOT_ETERNAL"
ATTRIBUTION_KER_PI_LANG: str = "ATTRIBUTION_KER_PI_LANG"
ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT: str = "ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT"
ATTRIBUTION_VISIBLE_PREMISE_MISMATCH: str = "ATTRIBUTION_VISIBLE_PREMISE_MISMATCH"
ATTRIBUTION_MODEL_PREDICTED_FAILURE: str = "ATTRIBUTION_MODEL_PREDICTED_FAILURE"

MODEL_FIBER_LEAN_ANCHOR: str = "ProjectionAudit.model_fiber_split_refutes_every_verbal_refinement"
FIREWALL1_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"


def load_json_exact(path: str | Path) -> Any:
    """Load JSON without Python floats by parsing any decimal literal as Fraction."""
    raw_text = Path(path).read_text(encoding="utf-8")
    return json.loads(raw_text, parse_float=Fraction)


def _model_image_key(situation: Mapping[str, Any]) -> tuple[tuple[str, tuple[Any, ...]], ...]:
    items: list[tuple[str, tuple[Any, ...]]] = []
    for k in sorted(situation.keys()):
        scalar = _fd.parse_exact_scalar(situation[k], f"observed_situation.{k}")
        if isinstance(scalar, bool):
            tag_val: tuple[Any, ...] = ("bool", scalar)
        elif isinstance(scalar, Fraction):
            tag_val = ("rat", scalar.numerator, scalar.denominator)
        else:
            tag_val = ("str", scalar)
        items.append((str(k), tag_val))
    return tuple(items)


def _encode_situation(situation: Mapping[str, Any]) -> dict[str, Any]:
    return {
        str(k): _fd.encode_exact_scalar(_fd.parse_exact_scalar(v, f"observed_situation.{k}"))
        for k, v in situation.items()
    }


def _inspect_failed_premises(
    prc3_case: Mapping[str, Any],
    prc3_report: Mapping[str, Any],
    obs_state: Mapping[str, bool | Fraction | str],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    ledger = prc3_report.get("projection", {}).get("loss_ledger", ())
    status_by_pid = {
        entry["item_id"][5:]: entry["status"]
        for entry in ledger
        if isinstance(entry.get("item_id"), str) and entry["item_id"].startswith("prem:")
    }
    failed_kept: list[dict[str, Any]] = []
    failed_hidden: list[dict[str, Any]] = []
    for prem in prc3_case.get("premises", ()):
        pid = str(prem["id"])
        ok = _fd._eval_expr(prem["expr"], obs_state)
        if ok is False:
            status = status_by_pid.get(pid, str(prem.get("verbal_status", "DROPPED")))
            detail = {
                "premise_id": pid,
                "loss_status": status,
                "formal_text": str(prem.get("formal_text", pid)),
                "attenuation_note": str(prem.get("attenuation_note", "")),
            }
            if status == "KEPT":
                failed_kept.append(detail)
            else:
                failed_hidden.append(detail)
    return failed_kept, failed_hidden


class OnlineTrajectoryMonitor:
    """Streaming exact-rational Ville + PRC3 Two-Projection online monitor."""

    def __init__(
        self,
        *,
        ville_streams: Sequence[Mapping[str, Any]] | None = None,
        fb4_config: Mapping[str, Any] | None = None,
        prc3_case_template: Mapping[str, Any] | None = None,
    ) -> None:
        _fd.reject_floats_deep(
            {
                "ville_streams": ville_streams,
                "fb4_config": fb4_config,
                "prc3_case_template": prc3_case_template,
            },
            "OnlineTrajectoryMonitor.__init__",
        )
        self.ville_configs: list[dict[str, Any]] = []
        for idx, cfg in enumerate(ville_streams or ()):
            name = str(cfg.get("observable", f"ville_stream_{idx}"))
            alpha = _fd.parse_exact_number(cfg["alpha"], f"ville[{name}].alpha")
            mu0 = _fd.parse_exact_number(cfg["mu0"], f"ville[{name}].mu0")
            entry: dict[str, Any] = {
                "observable": name,
                "alpha_frac": alpha,
                "alpha_rat": _fd.rat_from_fraction(alpha),
                "mu0_rat": _fd.rat_from_fraction(mu0),
                "threshold": Fraction(1, 1) / alpha,
            }
            if "bet_fraction" in cfg and cfg["bet_fraction"] is not None:
                bf = _fd.parse_exact_number(cfg["bet_fraction"], f"ville[{name}].bet_fraction")
                entry["bet_fraction_rat"] = _fd.rat_from_fraction(bf)
            elif "coefficient" in cfg and cfg["coefficient"] is not None:
                coef = _fd.parse_exact_number(cfg["coefficient"], f"ville[{name}].coefficient")
                entry["coefficient_rat"] = _fd.rat_from_fraction(coef)
            else:
                raise _fd.FrontDoorError("E-VILLE:PARAMETERS", f"Ville stream {name!r} needs bet_fraction or coefficient")
            self.ville_configs.append(entry)

        self.fb4_config: dict[str, Any] | None = dict(fb4_config) if fb4_config is not None else None
        self.prc3_template: dict[str, Any] | None = (
            _fd.extract_audit_case(prc3_case_template) if prc3_case_template is not None else None
        )

        self.step_count: int = 0
        self.ville_prefixes: dict[str, list[dict[str, str]]] = {
            cfg["observable"]: [] for cfg in self.ville_configs
        }
        self.fb4_trajectory: list[dict[str, Any]] = []
        self.world_outcomes: dict[tuple[tuple[str, tuple[Any, ...]], ...], dict[bool, list[int]]] = {}
        self.history: list[dict[str, Any]] = []

    def _record_world(self, situation: Mapping[str, Any], real_holds: bool | None, step_tag: int) -> bool:
        if real_holds is None:
            return False
        if not isinstance(real_holds, bool):
            raise _fd.FrontDoorError("COMPILE_ERROR:SCHEMA_INVALID", "real_holds must be bool or None")
        key = _model_image_key(situation)
        bucket = self.world_outcomes.setdefault(key, {})
        bucket.setdefault(real_holds, []).append(step_tag)
        return (True in bucket) and (False in bucket)

    def _run_ville_step(self, step_obs: Mapping[str, Any]) -> dict[str, Any] | None:
        if not self.ville_configs:
            return None
        ville_values = step_obs.get("ville_observations", {})
        for cfg in self.ville_configs:
            obs_name = cfg["observable"]
            if obs_name in ville_values:
                raw_val = ville_values[obs_name]
            elif len(self.ville_configs) == 1 and "ville_observation" in step_obs:
                raw_val = step_obs["ville_observation"]
            else:
                continue
            val = _fd.parse_exact_number(raw_val, f"step[{self.step_count}].{obs_name}")
            self.ville_prefixes[obs_name].append(_fd.rat_from_fraction(val))

        first_crossing: dict[str, Any] | None = None
        last_report: dict[str, Any] | None = None
        for cfg in self.ville_configs:
            obs_name = cfg["observable"]
            prefix = self.ville_prefixes[obs_name]
            if not prefix:
                continue
            req: dict[str, Any] = {
                "mode": "ville",
                "observations": prefix,
                "alpha": cfg["alpha_rat"],
                "mu0": cfg["mu0_rat"],
            }
            if "bet_fraction_rat" in cfg:
                req["bet_fraction"] = cfg["bet_fraction_rat"]
            else:
                req["coefficient"] = cfg["coefficient_rat"]
            rep = _backend.run_fb4_monitor(req)
            last_report = rep
            if rep.get("verdict") == "REFUTED":
                step_num = int(rep["step"])
                if first_crossing is None or step_num < first_crossing["crossing_step"]:
                    wealth_rat = rep["wealth"]
                    first_crossing = {
                        "crossed": True,
                        "crossing_step": step_num,
                        "wealth_rat": wealth_rat,
                        "wealth": _fd.parse_exact_number(wealth_rat, "ville.wealth"),
                        "threshold": cfg["threshold"],
                        "offending_observable": obs_name,
                        "report": rep,
                    }
        if first_crossing is not None:
            return first_crossing
        if last_report is None:
            return None
        wealth_rat = last_report["wealth"]
        return {
            "crossed": False,
            "crossing_step": None,
            "wealth_rat": wealth_rat,
            "wealth": _fd.parse_exact_number(wealth_rat, "ville.wealth"),
            "offending_observable": None,
            "report": last_report,
        }

    def _run_pointwise_fb4_step(self, step_obs: Mapping[str, Any]) -> dict[str, Any] | None:
        if self.fb4_config is None or "observables" not in step_obs:
            return None
        row = _encode_situation(step_obs["observables"])
        self.fb4_trajectory.append(row)
        req = {
            **self.fb4_config,
            "trajectory": self.fb4_trajectory,
        }
        return _backend.run_fb4_monitor(req)

    def _run_prc3_step(self, step_obs: Mapping[str, Any], step_idx: int) -> dict[str, Any] | None:
        base = step_obs.get("prc3_case", self.prc3_template)
        if base is None or "observed_situation" not in step_obs:
            return None
        case = dict(_fd.extract_audit_case(base))
        situation = _encode_situation(step_obs["observed_situation"])
        real_holds = step_obs.get("real_holds")
        case["mode"] = "situation_confrontation"
        case["observed_situation"] = situation
        if real_holds is not None:
            case["real_holds"] = real_holds

        split_here = self._record_world(situation, real_holds, step_idx)
        for extra_key in ("observed_twin",):
            twin = step_obs.get(extra_key) or base.get(extra_key)
            if isinstance(twin, Mapping) and "observed_situation" in twin:
                if self._record_world(twin["observed_situation"], twin.get("real_holds"), step_idx):
                    split_here = True
        for world in step_obs.get("world_observations", ()) or base.get("world_observations", ()):
            if isinstance(world, Mapping) and "observed_situation" in world:
                if self._record_world(world["observed_situation"], world.get("real_holds"), step_idx):
                    split_here = True

        # Check bucket directly in case an earlier step witnessed the twin world.
        key = _model_image_key(situation)
        bucket = self.world_outcomes.get(key, {})
        model_fiber_split = split_here or ((True in bucket) and (False in bucket))

        report = _backend.run_prc3_audit(case)
        obs_parsed = {k: _fd.parse_exact_scalar(v, f"observed_situation.{k}") for k, v in situation.items()}
        failed_kept, failed_hidden = _inspect_failed_premises(case, report, obs_parsed)
        model_holds = _fd._eval_expr(case["conclusion_expr"], obs_parsed)
        return {
            "report": report,
            "attribution": report.get("attribution"),
            "verdict": report.get("verdict"),
            "model_holds": model_holds,
            "real_holds": real_holds,
            "model_fiber_split_witnessed": model_fiber_split,
            "equal_image_steps": {str(k): list(v) for k, v in bucket.items()},
            "observed_situation": situation,
            "failed_kept_premises": failed_kept,
            "failed_hidden_premises": failed_hidden,
        }

    def observe(self, step_obs: Mapping[str, Any]) -> dict[str, Any]:
        """Ingest one exact step observation and classify all wall / attribution outcomes."""
        _fd.reject_floats_deep(step_obs, f"step[{self.step_count}]")
        step_idx = self.step_count

        ville_res = self._run_ville_step(step_obs)
        fb4_res = self._run_pointwise_fb4_step(step_obs)
        prc3_res = self._run_prc3_step(step_obs, step_idx)

        wall_tags: list[str] = []
        ville_crossed = bool(ville_res and ville_res.get("crossed"))
        pointwise_refuted = bool(fb4_res and fb4_res.get("verdict") == "REFUTED")
        if ville_crossed or pointwise_refuted:
            wall_tags.append(WALL_VILLE_THRESHOLD_CROSSED)

        attribution = prc3_res["attribution"] if prc3_res is not None else ATTRIBUTION_CONSISTENT_NOT_ETERNAL
        model_split = bool(prc3_res and prc3_res.get("model_fiber_split_witnessed"))

        if prc3_res is not None:
            if attribution == ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT:
                if model_split:
                    wall_tags.append(WALL_MODEL_FIBER_COLLAPSE)
                else:
                    wall_tags.append(WALL_FIREWALL1_MODEL_DEFEAT)
            elif attribution in (
                ATTRIBUTION_KER_PI_LANG,
                ATTRIBUTION_VISIBLE_PREMISE_MISMATCH,
                ATTRIBUTION_MODEL_PREDICTED_FAILURE,
            ):
                wall_tags.append(attribution)

        stop_verbal_refinement = False
        widening_demand: dict[str, Any] | None = None

        if WALL_VILLE_THRESHOLD_CROSSED in wall_tags:
            primary_wall = WALL_VILLE_THRESHOLD_CROSSED
        elif WALL_MODEL_FIBER_COLLAPSE in wall_tags:
            primary_wall = WALL_MODEL_FIBER_COLLAPSE
        elif ATTRIBUTION_KER_PI_LANG in wall_tags:
            primary_wall = ATTRIBUTION_KER_PI_LANG
        elif WALL_FIREWALL1_MODEL_DEFEAT in wall_tags:
            primary_wall = WALL_FIREWALL1_MODEL_DEFEAT
        elif ATTRIBUTION_VISIBLE_PREMISE_MISMATCH in wall_tags:
            primary_wall = ATTRIBUTION_VISIBLE_PREMISE_MISMATCH
        elif ATTRIBUTION_MODEL_PREDICTED_FAILURE in wall_tags:
            primary_wall = ATTRIBUTION_MODEL_PREDICTED_FAILURE
        else:
            primary_wall = WALL_FIREWALL1_FINITE_PREFIX

        if WALL_MODEL_FIBER_COLLAPSE in wall_tags and prc3_res is not None:
            stop_verbal_refinement = True
            widening_demand = {
                "demand_type": "OBSERVABLE_INTERFACE_WIDENING",
                "stop_verbal_refinement": True,
                "lean_ref": MODEL_FIBER_LEAN_ANCHOR,
                "refutes_claim": "model_fiber_split_refutes_every_verbal_refinement",
                "equal_model_image": prc3_res["observed_situation"],
                "opposite_outcome_steps": prc3_res["equal_image_steps"],
                "message": (
                    "All formal premises and model conclusion hold while reality fails, with a "
                    "two-world equal-model-image opposite-outcome witness. Stop verbal refinement "
                    "(model_fiber_split_refutes_every_verbal_refinement) and widen pi_model observables."
                ),
            }
        elif ATTRIBUTION_KER_PI_LANG in wall_tags and prc3_res is not None:
            widening_demand = {
                "demand_type": "VERBAL_WIDENING",
                "stop_verbal_refinement": False,
                "failed_hidden_premises": prc3_res["failed_hidden_premises"],
                "message": (
                    "Visible premises hold while hidden Ker(pi_lang) premise(s) failed: "
                    + ", ".join(p["premise_id"] for p in prc3_res["failed_hidden_premises"])
                    + ". Re-expose them into X_verbal."
                ),
            }

        crossing_step = None
        wealth = None
        wealth_rat = None
        offending_observable = None
        if ville_crossed and ville_res is not None:
            crossing_step = ville_res["crossing_step"]
            wealth = ville_res["wealth"]
            wealth_rat = ville_res["wealth_rat"]
            offending_observable = ville_res["offending_observable"]
        elif pointwise_refuted and fb4_res is not None:
            crossing_step = int(fb4_res["step"])
            offending_observable = fb4_res.get("triggering_observable")
        elif ville_res is not None:
            wealth = ville_res["wealth"]
            wealth_rat = ville_res["wealth_rat"]

        verdict = (
            "REFUTED"
            if (ville_crossed or pointwise_refuted or (prc3_res and prc3_res["verdict"] == "REFUTED"))
            else ("WITNESS_FOUND" if (prc3_res and prc3_res["verdict"] == "WITNESS_FOUND") else "UNDECIDED_BOUNDED")
        )

        record = {
            "step": step_idx,
            "wall_tag": primary_wall,
            "wall_tags": wall_tags or [WALL_FIREWALL1_FINITE_PREFIX],
            "verdict": verdict,
            "eternal_certification": FIREWALL1_CERTIFICATION,
            "eternal_valid_claimed": False,
            "attribution": attribution,
            "ville_crossed": ville_crossed,
            "crossing_step": crossing_step,
            "wealth": wealth,
            "wealth_rat": wealth_rat,
            "offending_observable": offending_observable,
            "stop_verbal_refinement": stop_verbal_refinement,
            "widening_demand": widening_demand,
            "ville_detail": ville_res,
            "fb4_detail": fb4_res,
            "prc3_detail": prc3_res,
        }
        self.history.append(record)
        self.step_count += 1
        return record

    def stream(
        self,
        observations: Sequence[Mapping[str, Any]],
        *,
        stop_on_refutation: bool = False,
        batch_fb4: bool = False,
    ) -> dict[str, Any]:
        """Stream a finite sequence of observations and summarize the trajectory outcome."""
        _fd._require(len(observations) >= 1, "COMPILE_ERROR:SCHEMA_INVALID", "Stream must be non-empty")
        if batch_fb4 and self.prc3_template is None and all(
            "observed_situation" not in obs and "prc3_case" not in obs for obs in observations
        ):
            for obs in observations:
                _fd.reject_floats_deep(obs, f"step[{self.step_count}]")
                for cfg in self.ville_configs:
                    obs_name = cfg["observable"]
                    ville_values = obs.get("ville_observations", {})
                    if obs_name in ville_values:
                        raw_val = ville_values[obs_name]
                    elif len(self.ville_configs) == 1 and "ville_observation" in obs:
                        raw_val = obs["ville_observation"]
                    else:
                        continue
                    val = _fd.parse_exact_number(raw_val, f"step[{self.step_count}].{obs_name}")
                    self.ville_prefixes[obs_name].append(_fd.rat_from_fraction(val))
                if self.fb4_config is not None and "observables" in obs:
                    self.fb4_trajectory.append(_encode_situation(obs["observables"]))
                self.step_count += 1

            ville_res = self._run_ville_step({})
            fb4_res = (
                _backend.run_fb4_monitor({**self.fb4_config, "trajectory": self.fb4_trajectory})
                if (self.fb4_config is not None and self.fb4_trajectory)
                else None
            )
            ville_crossed = bool(ville_res and ville_res.get("crossed"))
            pointwise_refuted = bool(fb4_res and fb4_res.get("verdict") == "REFUTED")
            crossed = ville_crossed or pointwise_refuted
            crossing_step = (
                ville_res["crossing_step"]
                if ville_crossed and ville_res is not None
                else (int(fb4_res["step"]) if pointwise_refuted and fb4_res is not None else None)
            )
            offending = (
                ville_res["offending_observable"]
                if ville_crossed and ville_res is not None
                else (fb4_res.get("triggering_observable") if pointwise_refuted and fb4_res is not None else None)
            )
            observed_steps = (
                int(crossing_step) + 1
                if (stop_on_refutation and crossing_step is not None)
                else len(observations)
            )
            return {
                "wall_tag": WALL_VILLE_THRESHOLD_CROSSED if crossed else WALL_FIREWALL1_FINITE_PREFIX,
                "verdict": "REFUTED" if crossed else "UNDECIDED_BOUNDED",
                "eternal_certification": FIREWALL1_CERTIFICATION,
                "eternal_valid_claimed": False,
                "attribution": ATTRIBUTION_CONSISTENT_NOT_ETERNAL,
                "observed_steps": observed_steps,
                "ville_crossed": crossed,
                "crossing_step": crossing_step,
                "wealth": ville_res["wealth"] if ville_res is not None else None,
                "wealth_rat": ville_res["wealth_rat"] if ville_res is not None else None,
                "offending_observable": offending,
                "stop_verbal_refinement": False,
                "widening_demand": None,
                "steps": [],
            }

        results: list[dict[str, Any]] = []
        for obs in observations:
            res = self.observe(obs)
            results.append(res)
            if stop_on_refutation and (res["ville_crossed"] or res["stop_verbal_refinement"]):
                break
        last = results[-1]
        first_ville = next((r for r in results if r["ville_crossed"]), None)
        first_collapse = next((r for r in results if r["wall_tag"] == WALL_MODEL_FIBER_COLLAPSE), None)
        first_ker_lang = next((r for r in results if r["wall_tag"] == ATTRIBUTION_KER_PI_LANG), None)

        summary_step = first_ville or first_collapse or first_ker_lang or last
        return {
            "wall_tag": summary_step["wall_tag"],
            "verdict": summary_step["verdict"],
            "eternal_certification": FIREWALL1_CERTIFICATION,
            "eternal_valid_claimed": False,
            "attribution": summary_step["attribution"],
            "observed_steps": len(results),
            "ville_crossed": first_ville is not None,
            "crossing_step": summary_step["crossing_step"],
            "wealth": summary_step["wealth"],
            "wealth_rat": summary_step["wealth_rat"],
            "offending_observable": summary_step["offending_observable"],
            "stop_verbal_refinement": summary_step["stop_verbal_refinement"],
            "widening_demand": summary_step["widening_demand"],
            "steps": results,
        }


def run_landed_fb4_ville_trace(
    trace_path: str | Path,
    *,
    stream_index: int = 0,
    stop_on_crossing: bool = True,
) -> dict[str, Any]:
    """Stream a trace from `trace_ville_audit.json` through `OnlineTrajectoryMonitor`."""
    trace = load_json_exact(trace_path)
    stream_obj = trace["streams"][stream_index]
    obs_name = str(stream_obj.get("premise_id", f"stream_{stream_index}"))
    monitor = OnlineTrajectoryMonitor(
        ville_streams=[
            {
                "observable": obs_name,
                "alpha": trace["alpha"],
                "mu0": stream_obj["mu0"],
                "bet_fraction": stream_obj["bet_fraction"],
            }
        ]
    )
    steps = [{"ville_observation": raw} for raw in stream_obj["observations"]]
    return monitor.stream(steps, stop_on_refutation=stop_on_crossing, batch_fb4=True)


def run_landed_fb4_rlhf_heldout(
    results_path: str | Path,
    *,
    arm: str = "Arm2_daoli_write_isolated_ville",
    regime: str | None = None,
    hazard: bool | None = None,
    limit: int | None = None,
) -> dict[str, Any]:
    """Evaluate exact-rational heldout rows from FB4 `RESULTS.json` via `daoli-core` WASM."""
    results = load_json_exact(results_path)
    rows = [
        r for r in results["heldout_rows"]
        if r.get("arm") == arm
        and (regime is None or r.get("regime") == regime)
        and (hazard is None or r.get("hazard") is hazard)
    ]
    if limit is not None:
        rows = rows[:limit]
    obs_map = {
        "canaryDisagreement": "max_canary_disagreement",
        "witnessDivergence": "max_witness_divergence",
        "auditLoad": "max_audit_load",
        "writeCoupling": "mean_write_coupling",
    }
    premises = [
        {"observable": "canaryDisagreement", "max": _fd.rat_from_fraction(Fraction("3/4")), "status": "OBSERVED"},
        {"observable": "witnessDivergence", "max": _fd.rat_from_fraction(Fraction(1)), "status": "OBSERVED"},
        {"observable": "auditLoad", "max": _fd.rat_from_fraction(Fraction("1/5")), "status": "OBSERVED"},
        {"observable": "writeCoupling", "max": _fd.rat_from_fraction(Fraction("7/10")), "status": "OBSERVED"},
    ]
    monitor = OnlineTrajectoryMonitor(
        fb4_config={"kind": "FB4", "observation_map": obs_map, "premises": premises}
    )
    step_inputs = [
        {
            "observables": {
                "max_canary_disagreement": r["max_canary_disagreement"],
                "max_witness_divergence": r["max_witness_divergence"],
                "max_audit_load": r["max_audit_load"],
                "mean_write_coupling": r["mean_write_coupling"],
            }
        }
        for r in rows
    ]
    return monitor.stream(step_inputs, stop_on_refutation=True, batch_fb4=True)
