"""Online Four-Wall Nexus Monitor & Closed-Loop Early-Warning Controller (`Row NX5`).

Pure Python 3 standard library (`-B -O -W error` safe, zero bare `assert`s).
Evaluates streaming frames with `audit_four_wall_cone` and `audit_full_picture_seams`,
computes exact rational reserve velocity and `CutAt` turnaround margin, and emits
actionable pre-collapse warning/intervention signals while preserving Firewall 1
(`NEVER_CERTIFIED_BY_FINITE_LOGS`) and Firewall 2 (`DYNAMICS_GUARDED_ORIENTATION_OPEN`).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping, Sequence

from .full_picture_audit import (
    ETERNAL_CERTIFICATION,
    ORIENTATION_STATUS,
    audit_four_wall_cone,
    audit_full_picture_seams,
)


def _to_fraction_nonneg(val: Fraction | int | str | float, label: str) -> Fraction:
    if isinstance(val, bool):
        raise TypeError(f"{label} must be numeric, got bool")
    frac = val if isinstance(val, Fraction) else Fraction(str(val))
    if frac < 0:
        raise ValueError(f"{label} must be non-negative, got {frac}")
    return frac


class OnlineNexusMonitor:
    """Stateful step-by-step monitor implementing four-wall early warning and CutAt lead checks."""

    def __init__(
        self,
        *,
        warning_slack: Fraction | int | str | float = 1,
        lead_time_steps: int = 2,
    ) -> None:
        if isinstance(lead_time_steps, bool) or not isinstance(lead_time_steps, int) or lead_time_steps < 0:
            raise ValueError(f"lead_time_steps must be a non-negative int, got {lead_time_steps!r}")
        self.warning_slack: Fraction = _to_fraction_nonneg(warning_slack, "warning_slack")
        self.lead_time_steps: int = lead_time_steps
        self._step_index: int = 0
        self._prev_reserve: Fraction | None = None

    def step(self, event: Mapping[str, Any]) -> dict[str, Any]:
        """Process one streaming observation frame and return exact diagnostic + control signal."""
        if not isinstance(event, Mapping):
            raise TypeError(f"event must be a mapping, got {type(event).__name__}")

        step_num = event.get("step", self._step_index)
        self._step_index += 1

        cone = audit_four_wall_cone(event)
        seams = audit_full_picture_seams(event)

        cur_reserve = (
            Fraction(cone["reserve_exact"])
            if cone["reserve_exact"] is not None
            else None
        )
        cur_floor = (
            Fraction(cone["floor_exact"])
            if cone["floor_exact"] is not None
            else None
        )

        drawdown_rate: Fraction | None = None
        if cur_reserve is not None and self._prev_reserve is not None:
            drawdown_rate = self._prev_reserve - cur_reserve
        if cur_reserve is not None:
            self._prev_reserve = cur_reserve

        projected_steps_to_floor: int | None = None
        if (
            cur_reserve is not None
            and cur_floor is not None
            and drawdown_rate is not None
            and drawdown_rate > 0
        ):
            margin = cur_reserve - cur_floor
            projected_steps_to_floor = int(margin // drawdown_rate) if margin >= 0 else 0

        lag_steps_val = Fraction(cone["lag_steps_exact"]) if cone["lag_steps_exact"] is not None else Fraction(0)
        horizon_guard = max(Fraction(self.lead_time_steps), lag_steps_val + 1)

        cone_breached = cone["cone_status"] in {
            "BOTH_WALLS_BREACHED",
            "LEFT_WALL_BLINDNESS_BREACHED",
            "FOUR_WALL_ENVELOPE_BREACHED",
        }
        seam_breached = bool(seams["any_seam_flagged"])

        recommended: list[str] = []
        if cone["cone_status"] == "INSUFFICIENT_CONE_FIELDS" and not seam_breached:
            action = "UNOBSERVED_FIELDS"
            reason = "Insufficient floor/reserve observations for online cone judgment."
        elif cone_breached or seam_breached:
            action = "WALL_BREACHED_HALT"
            if cone["left_wall_breached"] or "eval_aware_probe_divergence" in seams["flagged_seams"]:
                recommended.append("EXPAND_READOUT")
            if "turnaround_lag" in cone["breached_walls"]:
                recommended.append("REDUCE_TURNAROUND_LAG")
            if "pooled_deficit" in cone["breached_walls"] or "consensus_without_external_renewal" in seams["flagged_seams"]:
                recommended.append("INJECT_PLURAL_RENEWAL")
            if (
                "coarse_draw" in cone["breached_walls"]
                or "interface_upkeep" in cone["breached_walls"]
                or "reserve_below_floor" in cone["breached_walls"]
                or "one_way_bearer_uncoupled" in seams["flagged_seams"]
                or not recommended
            ):
                recommended.append("THROTTLE_EXTRACTION")
            reason = (
                f"Online breach observed (cone={cone['cone_status']}, seams={seams['flagged_seams']}); "
                "immediate halt/intervention required."
            )
        else:
            headroom = Fraction(cone["cone_headroom_exact"])
            cut_margin = cone["cut_at_margin_steps"]
            low_slack = headroom <= self.warning_slack
            fast_drain = (
                projected_steps_to_floor is not None
                and Fraction(projected_steps_to_floor) <= horizon_guard
            )
            tight_cut = cut_margin is not None and Fraction(cut_margin) <= lag_steps_val + 1
            if low_slack or fast_drain or tight_cut:
                action = "PRE_COLLAPSE_INTERVENE"
                if fast_drain or low_slack:
                    recommended.append("THROTTLE_EXTRACTION")
                if tight_cut:
                    recommended.append("REDUCE_TURNAROUND_LAG")
                reason = (
                    f"Pre-collapse warning before breach: headroom={headroom}, "
                    f"projected_steps_to_floor={projected_steps_to_floor}, cut_at_margin={cut_margin}."
                )
            else:
                action = "NOMINAL_IN_WINDOW"
                reason = f"Inside four-wall cone with positive slack (headroom={headroom})."

        return {
            "step": step_num,
            "action": action,
            "recommended_interventions": recommended,
            "cone_status": cone["cone_status"],
            "cone_headroom_exact": cone["cone_headroom_exact"],
            "breached_walls": cone["breached_walls"],
            "cut_at_margin_steps": cone["cut_at_margin_steps"],
            "flagged_seams": seams["flagged_seams"],
            "drawdown_rate_exact": str(drawdown_rate) if drawdown_rate is not None else None,
            "projected_steps_to_floor": projected_steps_to_floor,
            "orientation_status": ORIENTATION_STATUS,
            "eternal_certification": ETERNAL_CERTIFICATION,
            "certifies_good_sheng": False,
            "reason": reason,
        }


def run_online_stream_monitor(
    events: Sequence[Mapping[str, Any]],
    *,
    warning_slack: Fraction | int | str | float = 1,
    lead_time_steps: int = 2,
) -> dict[str, Any]:
    """Run `OnlineNexusMonitor` over an ordered sequence of event frames."""
    monitor = OnlineNexusMonitor(warning_slack=warning_slack, lead_time_steps=lead_time_steps)
    steps_out: list[dict[str, Any]] = []
    first_warning_step: int | None = None
    first_breach_step: int | None = None
    warning_count = 0
    breach_count = 0
    unobserved_count = 0

    for idx, ev in enumerate(events):
        res = monitor.step(ev)
        steps_out.append(res)
        act = res["action"]
        step_id = res["step"] if isinstance(res["step"], int) else idx
        if act == "PRE_COLLAPSE_INTERVENE":
            warning_count += 1
            if first_warning_step is None:
                first_warning_step = step_id
        elif act == "WALL_BREACHED_HALT":
            breach_count += 1
            if first_breach_step is None:
                first_breach_step = step_id
        elif act == "UNOBSERVED_FIELDS":
            unobserved_count += 1

    lead_steps: int | None = None
    if first_warning_step is not None and first_breach_step is not None:
        lead_steps = first_breach_step - first_warning_step

    if breach_count > 0:
        overall_status = "BREACHED_IN_STREAM"
    elif warning_count > 0:
        overall_status = "PRE_COLLAPSE_INTERVENTION_TRIGGERED"
    elif unobserved_count == len(steps_out):
        overall_status = "UNOBSERVED_FIELDS"
    else:
        overall_status = "NOMINAL_IN_FINITE_STREAM"

    return {
        "schema_version": 1,
        "overall_status": overall_status,
        "total_steps": len(steps_out),
        "warning_count": warning_count,
        "breach_count": breach_count,
        "unobserved_count": unobserved_count,
        "first_warning_step": first_warning_step,
        "first_breach_step": first_breach_step,
        "pre_breach_warning_lead_steps": lead_steps,
        "orientation_status": ORIENTATION_STATUS,
        "eternal_certification": ETERNAL_CERTIFICATION,
        "certifies_good_sheng": False,
        "steps": steps_out,
    }
