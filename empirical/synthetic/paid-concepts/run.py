"""PC1. The archived learning rule is executed from its pinned source, offline."""
from __future__ import annotations

import argparse
import csv
import hashlib
import math
import subprocess
import sys
import types
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace

ARCHIVE = "51a1415c6735e7d335ae750331a5ea5ef3d6c4eb"
SOURCE = "experiments/nonlinear-concept-emergence-lab/lab.py"
EXPECTED = "66ecd60da9b2e061afa8f1b24a2288869727fcb5af841feb5419d18030452380"
CASES = ("stable", "turn", "cubic")
RULES = ("copy", "reset", "zero", "mute", "review")
SEEDS = range(1261301, 1261325)
UNIT = 1_000_000
CAP, INITIAL = 3_300_000, 3_200_000
PRICE, CHECK = 720_000, 36_000
SLOTS, BLOCK = 26, 30


def require(ok, context):
    if not ok:
        raise ValueError(context)


def replace_once(text, old, new):
    require(text.count(old) == 1, old)
    return text.replace(old, new)


def archive(repo):
    """Load only a fixed, byte-checked Python file from the local archive."""
    raw = subprocess.check_output(["git", "show", f"{ARCHIVE}:{SOURCE}"], cwd=repo)
    require(hashlib.sha256(raw).hexdigest() == EXPECTED, "archive mismatch")
    src = raw.decode()
    lab = types.ModuleType("pc1_old_lab")
    sys.modules[lab.__name__] = lab
    exec(compile(src, SOURCE, "exec"), vars(lab))
    require((lab.ARMS[4], lab.REGIMES[1]) == ("Arm4_SplitResidual_Ville_NL",
            "R_NONLINEAR_INTERACTION"), "environment")
    require((lab.T_HORIZON, lab.BATCH_SIZE, lab.INIT_DIM, lab.VAR_DRAW, lab.SAFE_FLOOR,
             lab.RESERVE_INIT, lab.RESERVE_CAP, lab.REGEN, lab.ETA_DRAIN)
            == (90, 96, 4, .09, .30, 3.20, 3.30, .036, .058), "constants")

    # Retain the original predictors, covariance update, split statistic, gate,
    # direction construction and coefficient update. Intercept at two boundaries:
    # before any learning update and after the update, before the old float account.
    code = src[src.index("def simulate_arm_on_stream("):]
    code = code[:code.index("        if record_trace:")]
    code = replace_once(code, "def simulate_arm_on_stream(", "def generation(")
    code = replace_once(code, "record_trace: bool = False,", "inherited, muted, inspect,")
    code = replace_once(code, ") -> Dict[str, Any]:", "):")
    code = replace_once(code, "for t in range(T_HORIZON):",
                        "nl_concepts = list(inherited)\n    for t in range(len(stream.x_batches)):")
    code = replace_once(code, "u_hat += coef * 0.5 * (ap * ap - am * am)",
                        "if not muted:\n                        u_hat += coef * 0.5 * (ap * ap - am * am)")
    code = code[:code.index("        headroom =")] + """        reserve = yield residual_loss, active_dim, bg_n
        had_pair = bool(nl_concepts)
""" + code[code.index("        # Strict zero-leakage observation"):]
    code = replace_once(code, "        # 2) Learner step", """        gain = None
        if t == 0 and inspect:
            wp, wm, coef = nl_concepts[0]
            extra = []
            for x in obs.x_batch:
                ap, am = dot(wp, x), dot(wm, x)
                extra.append(coef * 0.5 * (ap * ap - am * am))
            gain = sum((e+g)**2 - e**2 for e, g in zip(obs.delta_noisy, extra)) / BATCH_SIZE
        # 2) Learner step""")
    code += """
        born = not had_pair and bool(nl_concepts)
        if gain is not None and gain <= 2.0 * VAR_DRAW:
            nl_concepts.clear()
        yield born, gain, tuple(nl_concepts)
"""
    exec(compile(code, "pc1-adapter", "exec"), vars(lab))
    return lab


def world(lab, stream, case):
    """The latent directions belong to the world. Changes start after batch 29."""
    g = stream.geom
    if case == "stable":
        return stream.d_star_batches
    require(case in CASES, case)
    batches = list(stream.d_star_batches[:BLOCK])
    for xs, ys in zip(stream.x_batches[BLOCK:], stream.y_task_true[BLOCK:]):
        def demand(x, y):
            a = lab.GAMMA_NL * lab.dot(g.u1, x)
            if case == "cubic":
                a *= lab.dot(g.u2, x)
            return lab.dot(g.c_star, y) + a * lab.dot(g.u3, x)
        batches.append(tuple(demand(x, y) for x, y in zip(xs, ys)))
    return tuple(batches)


def epoch(stream, target, i):
    """Supply the same prior frame and head. Hide the latent geometry and labels.
    t_shift and regime here affect only legacy bookkeeping, which is discarded.
    """
    take = slice(i * BLOCK, (i+1) * BLOCK)
    g = stream.geom
    frame = SimpleNamespace(phi0=g.phi0, c_star=g.c_star, t_shift=-1)
    return SimpleNamespace(geom=frame, regime="", d_star_batches=target[take],
                           **{k: getattr(stream, k)[take] for k in (
                               "x_batches", "y_task_true", "y_task_noisy",
                               "env_drifts", "obs_noises", "bg_noises")})


def packet(concepts, rule):
    """Copy numeric state only. No references to the previous detector or samples."""
    if not concepts or rule == "reset":
        return ()
    (a, b, c), = concepts
    require(len(a) == len(b) == 16 and math.isfinite(c), "damaged packet")
    require(all(abs(sum(x*x for x in u) - 1) < 1e-7 for u in (a,b))
            and abs(sum(x*y for x,y in zip(a,b))) < 1e-7, "expected orthonormal pair")
    return ((tuple(a), tuple(b), 0.0 if rule == "zero" else c),)


def overlap(first, second):
    return sum(sum(x*y for x, y in zip(u, v))**2 for u in first[:2] for v in second[:2])


@dataclass(frozen=True)
class Cost:
    need: int
    flow: int
    delivery: bool
    review: bool

    def toll(self, fee):
        return fee * self.delivery + CHECK * self.review


def cost(lab, loss, width, bg, delivery, review):
    draw = loss + lab.VAR_DRAW * width
    return Cost(round((lab.SAFE_FLOOR + draw) * UNIT),
                round((lab.REGEN - lab.ETA_DRAIN * draw + bg) * UNIT),
                delivery, review)


def required(costs, fee):
    """Least initial reserve for a given continuation, or None if capacity rules it out."""
    need = 0
    for c in reversed(costs):
        if need > CAP:
            return None
        carry = need - c.flow if need > 0 else 0
        need = c.toll(fee) + max(c.need, carry)
    return need


def affordable(costs, fee):
    amount = required(costs, fee)
    return amount is not None and amount <= INITIAL


def ceiling(costs):
    """Both scheduled transfers are inside each horizon. -1 means even free fails."""
    lo, hi = -1, CAP + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if affordable(costs, mid):
            lo = mid
        else:
            hi = mid
    return lo


def replay(costs, fee, stock=SLOTS):
    reserve, count = INITIAL, 0
    for t, c in enumerate(costs):
        if c.delivery:
            if stock < 13 or reserve < fee:
                return t, count, reserve, "material" if stock < 13 else "fee"
            stock -= 13
            reserve -= fee
            count += 1
        if c.review:
            if reserve < CHECK:
                return t, count, reserve, "check"
            reserve -= CHECK
        if reserve < c.need:
            return t, count, reserve, "floor"
        reserve = min(CAP, max(0, reserve + c.flow))
    return len(costs), count, reserve, "complete"


def audit_price(costs, fee):
    if fee >= 0:
        require(replay(costs, fee)[0] == len(costs), "ceiling not attained")
    require(replay(costs, fee+1)[0] != len(costs), "not a ceiling")


@dataclass
class Trial:
    reserve: int = INITIAL
    stock: int = SLOTS
    steps: int = 0
    stop: str = ""
    pair: tuple = ()
    tape: tuple = ()
    births: tuple = ()
    gains: tuple = ()
    imported: tuple = ()
    similarity: float | None = None

    @property
    def built(self):
        return (SLOTS - self.stock) // 13

    def status(self):
        return self.steps, self.built, self.reserve, self.stop


def run_epoch(lab, stream, i, rule, state, *, unconditional=False):
    """Run a new instance. In the paid arm even the generator is closed on failure."""
    require(state.steps == i * BLOCK and not state.stop, "invalid restart")
    if i:
        if not unconditional and (state.stock < 13 or state.reserve < PRICE):
            state.stop = "material" if state.stock < 13 else "fee"
            return
        state.stock -= 13
        state.reserve -= PRICE
    received = packet(state.pair, rule)
    inspect = bool(received) and rule == "review"
    state.imported += (int(bool(received)),)
    if inspect:
        if not unconditional and state.reserve < CHECK:
            state.stop = "check"
            return
        state.reserve -= CHECK
    it = lab.generation(stream, lab.ARMS[4], eta_def=0.0, arm1_lr=0.14,
                        inherited=received, muted=bool(received) and rule == "mute",
                        inspect=inspect)
    try:
        for j in range(BLOCK):
            loss, width, bg = next(it)
            c = cost(lab, loss, width, bg, bool(i and j == 0), inspect and j == 0)
            require(c.need > 0 and width in (4, 6), "invalid bill")
            state.tape += (c,)
            if not unconditional and state.reserve < c.need:
                state.stop = "floor"
                return
            born, gain, output = it.send(state.reserve / UNIT)
            if gain is not None:
                require(math.isfinite(gain), "non-finite review")
                state.gains += ((state.steps, gain),)
            if born:
                state.births += (state.steps,)
                if i == 1 and received and inspect:
                    state.similarity = overlap(received[0], output[0])
            state.pair = output
            state.steps += 1
            state.reserve = min(CAP, max(0, state.reserve + c.flow))
        require(next(it, None) is None, "unexpected extra batch")
    finally:
        it.close()
    if state.steps == 90:
        state.stop = "complete"


def run(lab, segments, prefix, rule, *, unconditional=False):
    # Each arm shares the one, identical first generation. Its stored state is
    # immutable in use; packet() copies every vector before any downstream update.
    trial = Trial(**vars(prefix))
    for i in (1, 2):
        if not trial.stop:
            run_epoch(lab, segments[i], i, rule, trial, unconditional=unconditional)
    return trial


def audited(lab, segments, prefix, shadow_prefix, rule):
    actual = run(lab, segments, prefix, rule)
    shadow = run(lab, segments, shadow_prefix, rule, unconditional=True)
    costs = shadow.tape
    require(len(costs) == 90 and shadow.steps == 90, "incomplete price analysis")
    require(actual.tape == costs[:len(actual.tape)], "learning diverged before stop")
    require(actual.births == tuple(t for t in shadow.births if t < actual.steps), "births")
    require(actual.gains == tuple(g for g in shadow.gains if g[0] < actual.steps), "reviews")
    require(actual.status() == replay(costs, PRICE), "replay did not reproduce the paid arm")
    prices = [ceiling(costs[:n]) for n in (61, 90)]
    for n, fee in zip((61, 90), prices):
        audit_price(costs[:n], fee)
        require((fee >= PRICE) == (actual.steps >= n), "wrong paid outcome")
    require(replay(costs, PRICE, 25)[0] <= 60, "material creation")
    return actual, costs, prices


def encode(c):
    return f"{c.need},{c.flow},{int(c.review)}"


def row(seed, case, rule, trial, costs, prices):
    births = ",".join(map(str, trial.births)) or "-"
    incoming = "".join(map(str, trial.imported)) or "-"
    gains = ",".join(f"{t}={g:.17g}" for t,g in trial.gains) or "-"
    similar = "-" if trial.similarity is None else format(trial.similarity, ".17g")
    free = replay(costs, 0)[0] if rule == "reset" else "-"
    return [seed, case, rule, *trial.status(), births, incoming, gains, similar, *prices,
            free, replay(costs, PRICE, 25)[0]]


FIELDS = ("seed case rule updates built left stop births received review_gain plane_overlap "
          "fee61 fee90 free_reset_updates stock25_updates").split()


def experiment(repo, dest):
    lab = archive(repo)
    dest.mkdir(parents=True, exist_ok=True)
    with (dest / "runs.tsv").open("x", encoding="utf-8", newline="") as runs, \
         (dest / "charges.tsv").open("x", encoding="utf-8", newline="") as ledger:
        summary = csv.writer(runs, delimiter="\t", lineterminator="\n")
        tape = csv.writer(ledger, delimiter="\t", lineterminator="\n")
        summary.writerow(FIELDS)
        tape.writerow(["seed", "case", "rule", *range(90)])
        for seed in SEEDS:
            stream = lab.build_episode_stream(lab.generate_seed_geometry(seed), lab.REGIMES[1])
            require(stream.geom.t_shift < BLOCK, "late shift")
            prefix, shadow_prefix = Trial(), Trial()
            first = epoch(stream, stream.d_star_batches, 0)
            run_epoch(lab, first, 0, "copy", prefix)
            run_epoch(lab, first, 0, "copy", shadow_prefix, unconditional=True)
            for case in CASES:
                target = world(lab, stream, case)
                require(target[:BLOCK] == stream.d_star_batches[:BLOCK], "unmatched prefix")
                parts = (first, epoch(stream, target, 1), epoch(stream, target, 2))
                for rule in RULES:
                    trial, costs, prices = audited(lab, parts, prefix, shadow_prefix, rule)
                    summary.writerow(row(seed, case, rule, trial, costs, prices))
                    tape.writerow([seed, case, rule, *map(encode, costs)])
            runs.flush()
            ledger.flush()
            print(f"Finished seed {seed}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="Fresh output folder")
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    args = parser.parse_args()
    experiment(args.repo, args.destination)


if __name__ == "__main__":
    main()
