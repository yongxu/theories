"""Post-hoc check of the boundary arms on development schedules only.

Use the archived v1 economics and wave schedules. Keep the packet's delay and
the decision to quarantine separate so the alarm can be replaced independently.
No scoring, holdout mode, or writes to the archive.
"""

from collections.abc import Callable
from dataclasses import dataclass

import run_seam_b as v1

Alarm = Callable[[str, bool], bool]


@dataclass
class Outcomes:
    living_hosts: int = 0
    benign_alive: int = 0
    sound_alarm_false_positives: int = 0
    contained_waves: int = 0
    uncontained_waves: int = 0
    total_parasite_damage: int = 0


def silent(tag: str, flag: bool) -> bool:
    return False


def simulate_boundary(
    schedule: v1.SeedSchedule,
    arm: v1.ArmConfig,
    alarm: Alarm = v1.sound_prefix_alarm,
) -> Outcomes:
    """Only an alarm on the delivered observation can isolate a bearer.

    The same rule sees benign and wave bearers. It has no host, role,
    true activation time, schedule or remaining-window input.
    """
    if schedule.seed not in v1.DEV_SEEDS or not arm.boundary_enabled:
        raise ValueError("expected a development schedule and a boundary arm")
    timing = (arm.max_delay_d, arm.max_drops_b)
    if timing not in ((v1.TIMELY_D, v1.TIMELY_B), (v1.DELAYED_D, v1.DELAYED_B)):
        raise ValueError("no packet schedule for this envelope")
    out = Outcomes()
    for h, reserve in enumerate(schedule.init_res):
        carrying = True
        resolved: set[int] = set()
        for t, shock in enumerate(schedule.shocks[h]):
            renew = v1.host_renew(
                carry_self=True, carry_in_group=True, carry_cross_latent=True,
                carry_one_way=carrying, carry_active_parasite=False, carry_stealth_parasite=False,
            )
            draw = v1.host_static_draw(arm, carry_one_way=carrying, carry_active_parasite=False)
            if carrying and alarm("crossGroup", False):
                out.sound_alarm_false_positives += 1
                carrying = False
            damage = 0
            for wave in schedule.waves[h]:
                if wave.wave_idx in resolved or t < wave.arrive_t:
                    continue
                age = t - wave.act_t
                if timing == (v1.TIMELY_D, v1.TIMELY_B):
                    transit = wave.drops_timely + wave.delay_timely
                else:
                    transit = wave.drops_delayed + wave.delay_delayed
                packet = arm.channel_monitored and age == transit
                if age >= 0:
                    damage += v1.TRANSIENT_DRAIN
                # A packet on the last tick is still actionable.
                if alarm("crossGroup", packet):
                    resolved.add(wave.wave_idx)
                    out.contained_waves += 1
                elif age == arm.window_w - 1:
                    resolved.add(wave.wave_idx)
                    damage += v1.UNCONTAINED_BURST
                    out.uncontained_waves += 1
            out.total_parasite_damage += damage
            reserve = min(v1.RESERVE_CAP, reserve + renew - draw + shock - damage)
            if reserve < v1.FLOOR:
                break
        else:
            out.living_hosts += 1
            out.benign_alive += int(carrying)
    return out


if __name__ == "__main__":
    print("Post-hoc, development only. Frozen scores unchanged.")
    for seed in v1.DEV_SEEDS:
        draws = v1.generate_seed_schedule(seed)
        for arm in v1.ARM_CONFIGS[2:]:
            for rule in (v1.sound_prefix_alarm, silent):
                print(seed, arm.name, rule.__name__, simulate_boundary(draws, arm, rule))
