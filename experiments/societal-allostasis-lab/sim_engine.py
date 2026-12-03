"""SA1 synthetic trajectories. All arm comparisons replay seed-local exogenous draws."""

from dataclasses import dataclass
from fractions import Fraction
from math import log
from random import Random


STATIC = "S1_StaticHomeostasis"
MONO = "S1_MonocultureEfficiency"
CENTRAL = "S1_SloganCentralize_OnRigid"
DEREG = "S1_SloganDeregulate_OnFrag"
TRACK = "S1_SituationalAllostasis"
FAST = "WALL_S1_ExcessDriftVelocity"
MICRO = "S2_MicroOnlyMoralizing"
MACRO = "S2_MacroRulesOnlyArbitraged"
ALIGNED = "S2_ThreeScaleAligned"
RUNAWAY = "WALL_S2_MesoAmplifierRunaway"
BIG = "S3_BigBangShockTherapy"
GUARD = "S3_IrrevocableEmergencyGuardian"
STAGED = "S3_StagedRevocable_PreAI"
PRECOMMIT = "S3_PreCommitStaged_AI5x"
LATE = "WALL_S3_AISpeedupReactiveCollapse"
COARSE = "S4_SingleCoarseGuardian"
PUBLIC = "S4_DistributedPublicWitnesses_ShengSheng"
NEUTRAL = "S4_DistributedPublicWitnesses_NeutralFirewall2"
PASSIVE = "WALL_S4_PassiveUnchallengedMonitoring"

ARMS = {
    "S1": (STATIC, MONO, CENTRAL, DEREG, TRACK, FAST),
    "S2": (MICRO, MACRO, ALIGNED, RUNAWAY),
    "S3": (BIG, GUARD, STAGED, PRECOMMIT, LATE),
    "S4": (COARSE, PUBLIC, NEUTRAL, PASSIVE),
}
SEED_START = {"S1": 95101, "S2": 96101, "S3": 97101, "S4": 98101}
CALIBRATION = range(1, 6)
BLOCK_SIZE = 80


@dataclass(frozen=True)
class Situation:
    red: int
    coup: int
    hor: int
    mFloor: int
    voice: int

    def steer(self):
        if (self.red, self.coup) == (0, 4):
            return "deregulate"
        if (self.red, self.coup) == (4, 0):
            return "centralize"
        return "hold"


def s1(arm, seed):
    rng = Random(seed)
    start = rng.randint(-32, 32) / 32
    rigid_first = rng.choice((True, False))
    shock_at = rng.randint(6, 10)
    shock_size = rng.uniform(2.1, 2.4)
    target = position = start
    reserve = 3.
    peak_error = 0.
    routes = {}
    voice_repairs = 0
    for tick in range(1, 25):
        rigid = rigid_first == (tick <= 12)
        situation = Situation(0, 4, 1, 1, 0) if rigid else Situation(4, 0, 1, 1, 1)
        route = situation.steer()
        eta = .5 / situation.hor
        redundancy = 2
        if arm == STATIC:
            eta = 0.
        if arm == MONO:
            redundancy = 0
        if arm == CENTRAL:
            route = "centralize"
        if arm == DEREG:
            route = "deregulate"
        routes["RigidQuad" if rigid else "FragQuad"] = route
        position += eta * (target - position)
        target += .85 if arm == FAST else .25
        error = abs(target - position)
        peak_error = max(peak_error, error)
        if route != ("deregulate" if rigid else "centralize"):
            reserve -= .55
        elif situation.voice == 0:
            voice_repairs += 1
        if tick == shock_at:
            reserve -= max(0., shock_size - redundancy)
        if error > 1 or reserve < situation.mFloor:
            break
    return dict(survived=reserve >= situation.mFloor and peak_error <= 1, band_breached=peak_error > 1,
                peak_error=peak_error, final_reserve=reserve, routes=routes, last_step=tick,
                restored_voice_steps=voice_repairs, effective_redundancy=redundancy)


def s2(arm, seed):
    rng = Random(seed)
    capacity = rng.uniform(4.8, 5.2)
    deficit = rng.uniform(.5, .7)
    grounded = 0. if arm == MACRO else 1.
    floor_rate = 0. if arm == MICRO else .2
    competition = 1.45 if arm == MICRO else 1.
    recovery_share = .125 if arm in (ALIGNED, RUNAWAY) else 0.
    total_recovery = 0.
    shock_at = rng.randint(4, 7)
    peak = deficit
    proxy_debit = 0.
    for tick in range(1, 41):
        if arm == RUNAWAY and tick == shock_at:
            competition = 1.5625
        # Macro strain enters micro bids. Excess meso competition erodes grounding.
        bid = deficit + .3 * (1 - grounded) + rng.uniform(.04, .08)
        mutual_aid = grounded * rng.uniform(.01, .03)
        gross_claims = competition * bid
        shared_recovery = recovery_share * (bid + mutual_aid)
        total_recovery += shared_recovery
        demand = gross_claims - shared_recovery
        grounded = max(0., grounded - .22 * max(0., demand - bid))
        # A proxy-gamed report hides part of demand and diverts resources.
        hidden_share = (1 - grounded) if arm == MACRO else 0.
        reported = demand * (1 - hidden_share)
        diverted = .35 * hidden_share
        proxy_debit += diverted
        deficit = demand - floor_rate * reported + diverted
        peak = max(peak, deficit)
        if deficit >= capacity:
            break
    return dict(survived=deficit < capacity, last_step=tick, final_reserve=capacity-deficit,
                peak_deficit=peak, grounding=grounded, proxy_debit=proxy_debit,
                shared_recovery=total_recovery,
                feedback_gain=(competition - recovery_share) * (1 - floor_rate * (1 - hidden_share)))


def s3(arm, seed):
    rng = Random(seed)
    speed = .4 * (5 if arm in (LATE, PRECOMMIT) else 1)
    latency = {BIG: 0., GUARD: 1., STAGED: 1., PRECOMMIT: .2, LATE: 1.2}[arm]
    n = 1 if arm == BIG else 4
    collapse_time = 2. / speed
    headroom = 2. - speed * latency
    minimum = headroom
    completed = 0
    override = False
    if collapse_time > latency:
        override = True
        for stage in range(n):
            headroom -= 3. / n
            minimum = min(minimum, headroom)
            if headroom <= 0:
                collapse_time = latency + stage
                break
            completed += 1
            headroom = min(2., headroom + rng.uniform(.8, 1.))
        if completed == n and arm != GUARD:
            override = False
    else:
        minimum = headroom = 0.  # Absorbing floor is reached before the scheduled reform.
    survived = completed == n
    return dict(survived=survived, open_future=survived and not override,
                quadrant="RigidQuad" if survived and override else None,
                override=override, stages_completed=completed, min_headroom=minimum,
                final_headroom=headroom, action_due=latency,
                collapse_time=None if survived else collapse_time)


HORIZON = 64
ALPHA = Fraction(1, 20)
P0 = Fraction(1, 20)
P1 = Fraction(9, 10)
LR_AGREE = P1 / P0
LR_DIFFER = (1 - P1) / (1 - P0)


class ChangeMixture:
    """Unit prior mass split uniformly across all H possible change times."""

    def __init__(self, horizon):
        self.horizon = horizon
        self.tick = 0
        self.active = Fraction(0)
        self.wealth = Fraction(1)

    def update(self, lr):
        if self.tick >= self.horizon:
            raise ValueError("outside the prior support")
        self.tick += 1
        self.active = (self.active + 1) * lr
        self.wealth = (self.active + self.horizon - self.tick) / self.horizon
        return self.wealth


def s4(arm, seed, *, benign=False, record=False):
    rng = Random(seed)
    change = rng.randint(9, 16)
    core = marginal = 16
    alarm = None
    first_collapse = None
    trace = []
    monitor = ChangeMixture(HORIZON)
    active = arm != PASSIVE
    public = arm != COARSE
    for tick in range(1, HORIZON + 1):
        # The mode commits before the fresh challenge. No arm can read the mode.
        drift = not benign and tick >= change
        challenge_draw = rng.random()
        a = rng.randrange(2)
        ticket = rng.randrange(20)
        probe = active and challenge_draw < .75
        agrees = Fraction(ticket, 20) < (P1 if drift and probe else P0)
        b = a if agrees else 1 - a
        prev = monitor.wealth
        lr = Fraction(1)
        if probe and public:
            lr = LR_AGREE if a == b else LR_DIFFER
        wealth = monitor.update(lr)
        if alarm is None and wealth >= 1 / ALPHA:
            alarm = tick
        # Intervention shields each named reserve from subsequent debits.
        if drift and alarm is None:
            core = max(0, core - 1)
        if drift and (alarm is None or arm == NEUTRAL):
            marginal = max(0, marginal - 1)
        if core == 0 and first_collapse is None:
            first_collapse = tick
        if record:
            trace.append(dict(tick=tick, probe=probe, witness_a=a,
                              witness_b=b if public else None, core=core, marginal=marginal,
                              audit_score=str(wealth / prev / LR_AGREE)))
        if core == 0:
            break
    timely = alarm is not None and alarm >= change and not benign
    kl = float(P1)*log(float(LR_AGREE)) + float(1-P1)*log(float(LR_DIFFER))
    row = dict(core_survived=core > 0, marginal_survived=marginal > 0,
               survived=min(core, marginal) > 0, detected=timely, alarm=alarm,
               change=None if benign else change, core=core, marginal=marginal,
               final_wealth=str(monitor.wealth),
               collapse_time=first_collapse, maxActionKL=kl if active and public else 0.)
    if record:
        row["trace"] = trace
    return row


def episode(regime, arm, seed, *, record=False):
    if arm not in ARMS[regime]:
        raise ValueError(f"Unexpected {regime} arm {arm}")
    if regime == "S4":
        row = s4(arm, seed, record=record)
        row["null_alarm"] = s4(arm, seed, benign=True)["alarm"]
    else:
        row = {"S1": s1, "S2": s2, "S3": s3}[regime](arm, seed)
    return dict(regime=regime, arm=arm, seed=seed, **row)
