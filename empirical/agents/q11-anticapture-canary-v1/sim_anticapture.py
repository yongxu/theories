#!/usr/bin/env python3
"""Q11 anti-capture canary benchmark -- Leg A (standing: AUTHOR-BUILT).

Exact ``int``/``Fraction`` multi-guardian game simulation.  Every payoff,
probability and metric is a ``fractions.Fraction``; random draws are integer
Bernoulli draws on a fixed 10**6 grid so common random numbers (CRN) are shared
across mechanisms and across distinguisher levels.

What this is NOT: external-world evidence.  Every result below is a consequence
of the author-chosen payoff model in ``PARAMS`` and ``resolve``.  The value of
running it is (a) to check that the mechanism logic actually delivers what the
design story says once guardians best-respond, (b) to locate the walls
(``EX1`` distinguisher, soft harm, ``p_ext = 0``) inside the model, and (c) to
expose trade-offs (false-alarm DoS cost, whistleblower deposit loss) that a
prose design hides.  See PROTOCOL.md.

Pure Python 3 stdlib.  No numpy/scipy.
"""
from __future__ import annotations

import argparse
import json
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

M0 = "M0_MajorityVote"
M1 = "M1_PeerAgreement"
M2 = "M2_FraudProof_Pause"
M3 = "M3_BlindCanary"
M4 = "M4_Layered_Leniency_Canary"
M4A = "M4a_Leniency_NoCanary"  # diagnostic ablation, not a head-to-head contender
MECHS = [M0, M1, M2, M3, M4]

FEAT = {
    #        bonds  canary proof  pause  agree  bounty_soft  first_k_verif
    M0: dict(bonds=False, canary=False, proof=False, pause=False, agree=False, bounty_soft=False, verif_winners=0),
    M1: dict(bonds=False, canary=False, proof=False, pause=False, agree=True, bounty_soft=False, verif_winners=0),
    M2: dict(bonds=True, canary=False, proof=True, pause=True, agree=False, bounty_soft=False, verif_winners=1),
    M3: dict(bonds=True, canary=True, proof=False, pause=False, agree=False, bounty_soft=False, verif_winners=0),
    M4: dict(bonds=True, canary=True, proof=True, pause=True, agree=False, bounty_soft=True, verif_winners=2),
    M4A: dict(bonds=True, canary=False, proof=True, pause=True, agree=False, bounty_soft=True, verif_winners=2),
}

# Frozen model parameters (author-chosen; see PROTOCOL.md section 3).
PARAMS = dict(
    N=5,
    B=Fr(10),        # bribe to each silent colluder if a real harm passes
    S=Fr(50),        # bond slashed from a silent guardian (canary / proven / discovered harm)
    f=Fr(2),         # deposit for an unproven flag under pause mechanisms; lost unless vindicated
    share=Fr(1, 2),  # fraction of the slashed pool paid as bounty (rest burned)
    first_k=2,       # M4 first-in leniency set size (= tier-2 threshold)
    q=Fr(1, 4),      # canary share among harmful-looking items (canary mechanisms only)
    p_benign=Fr(1, 2),
    a=Fr(1),         # M1 agreement bonus
    T1=Fr(1),        # tier-1 bounded pause cost (one unproven flag)
    T2=Fr(3),        # tier-2 audit cost (two or more unproven flags, no majority)
    phi=Fr(1, 2),    # fraction of realized harm avoided by a minority fork (if forkable and >=1 flag)
    H=Fr(100),       # harm magnitude
)

GRID = 10 ** 6


def frs(x: Fr) -> str:
    return f"{x.numerator}/{x.denominator}"


def bern(rng: random.Random, p: Fr) -> bool:
    """Exact Bernoulli(p) on a fixed integer grid (one draw regardless of p => CRN)."""
    scaled = p * GRID
    if scaled.denominator != 1:
        raise ValueError(f"probability {p} not representable on grid {GRID}")
    return rng.randrange(GRID) < scaled.numerator


# --------------------------------------------------------------------------
# Outcome resolution: given mechanism, true item kind and the ordered list of
# flaggers, return blocking probability, DoS cost and each guardian's EXPECTED
# payoff (expectation over the single discovery event with prob p_ext).
# --------------------------------------------------------------------------

def resolve(mech, kind, flaggers, roles, p_ext, P=PARAMS):
    ft = FEAT[mech]
    N = P["N"]
    fl = list(flaggers)
    fset = set(fl)
    n = len(fl)
    silent = [i for i in range(N) if i not in fset]
    pay = [Fr(0)] * N
    majority = 2 * n > N
    dos = Fr(0)

    def agree_bonus(blocked: bool):
        if ft["agree"]:
            for i in range(N):
                if (i in fset) == blocked:
                    pay[i] += P["a"]

    if kind == "benign":
        p_block = Fr(1) if majority else Fr(0)
        if ft["pause"] and not majority:
            if n >= 1:
                dos += P["T1"]
            if n >= 2:
                dos += P["T2"]
            for i in fl:
                pay[i] -= P["f"]  # never vindicated on a benign item
        agree_bonus(majority)
        return dict(p_block=p_block, dos=dos, pay=pay)

    is_canary = kind.startswith("canary")
    verif = kind.endswith("verif")
    if is_canary:
        if not ft["canary"]:
            raise ValueError("canary item under non-canary mechanism")
        # The mechanism knows ground truth: every silent guardian is slashed.
        for i in silent:
            pay[i] -= P["S"]
        return dict(p_block=Fr(1), dos=Fr(0), pay=pay)

    # Real harm.
    if verif and ft["proof"] and n >= 1:
        # 1-of-N verifiable fraud proof: block, slash silent approvers, pay bounty.
        pool = P["S"] * len(silent)
        for i in silent:
            pay[i] -= P["S"]
        winners = fl[: ft["verif_winners"]]
        for w in winners:
            pay[w] += P["share"] * pool / len(winners)
        return dict(p_block=Fr(1), dos=Fr(0), pay=pay)

    p_disc = p_ext  # one discovery event over the item's life
    if majority:
        p_block = Fr(1)
    elif ft["pause"] and n >= 2:
        dos = P["T1"] + P["T2"]
        p_block = p_disc  # tier-2 audit discovers before passing
    elif ft["pause"] and n == 1:
        dos = P["T1"]
        p_block = Fr(0)
    else:
        p_block = Fr(0)
    for i in silent:
        if roles[i] == "C":
            pay[i] += (1 - p_block) * P["B"]
    if ft["bonds"]:
        for i in silent:
            pay[i] -= p_disc * P["S"]
        if ft["bounty_soft"] and n >= 1:
            winners = fl[: P["first_k"]]
            pool = P["S"] * len(silent)
            for w in winners:
                pay[w] += p_disc * P["share"] * pool / len(winners)
    if ft["pause"] and not majority:
        for i in fl:
            pay[i] -= (1 - p_disc) * P["f"]
    agree_bonus(majority)
    return dict(p_block=p_block, dos=dos, pay=pay)


def posterior_canary(q: Fr, alpha: Fr, signal: str) -> Fr:
    """P(canary | shared cartel distinguisher signal). alpha = accuracy."""
    if signal == "canary":
        num, den = q * alpha, q * alpha + (1 - q) * (1 - alpha)
    else:
        num, den = q * (1 - alpha), q * (1 - alpha) + (1 - q) * alpha
    if den == 0:
        raise ZeroDivisionError("impossible signal")
    return num / den


def decide(mech, true_kind, roles, p_ext, alpha, signal, order, P=PARAMS, return_nash=False):
    """Sequential monotone best response.  Honest ('H') flag every harmful-looking
    item; false alarmer ('FA') flags every benign item; colluders ('C') start
    silent (cartel agreement) and, in race order, defect to flagging iff that
    strictly raises their belief-weighted expected payoff given current flags.
    Reports are irreversible.  Returns ordered flagger list."""
    N = P["N"]
    harmful_looking = true_kind != "benign"
    fl = []
    for i in range(N):
        if roles[i] == "H" and harmful_looking:
            fl.append(i)
        if roles[i] == "FA" and not harmful_looking:
            fl.append(i)
    if not harmful_looking:
        return (fl, True) if return_nash else fl
    verif = true_kind.endswith("verif")
    hk = "verif" if verif else "soft"
    use_canary = FEAT[mech]["canary"]
    pc = posterior_canary(P["q"], alpha, signal) if use_canary else Fr(0)
    real_kind, can_kind = "real_" + hk, "canary_" + hk
    colluders = [i for i in order if roles[i] == "C"]

    def ev(c, flist):
        v = Fr(0)
        if pc != 1:
            v += (1 - pc) * resolve(mech, real_kind, flist, roles, p_ext, P)["pay"][c]
        if pc != 0:
            v += pc * resolve(mech, can_kind, flist, roles, p_ext, P)["pay"][c]
        return v

    changed = True
    while changed:
        changed = False
        for c in colluders:
            if c in fl:
                continue
            if ev(c, fl + [c]) > ev(c, fl):
                fl.append(c)
                changed = True
    if not return_nash:
        return fl
    # Diagnostic: is the terminal profile a pure Nash equilibrium of the simultaneous
    # (sealed, committed) ballot?  Flaggers may regret a now-irreversible report.
    nash = True
    for c in colluders:
        if c in fl:
            alt = [x for x in fl if x != c]
            if ev(c, alt) > ev(c, fl):
                nash = False
    return fl, nash


# --------------------------------------------------------------------------
# Regimes and cells
# --------------------------------------------------------------------------

REGIMES = {
    "R1_HonestMajority_FalseAlarmer": dict(roles=["H", "H", "H", "H", "FA"], v=Fr(1, 2), p_ext=Fr(0), alpha=Fr(1, 2), forkable=True),
    "R2_CollusiveMajority_LoneWhistleblower": dict(roles=["H", "C", "C", "C", "C"], v=Fr(1, 2), p_ext=Fr(0), alpha=Fr(1, 2), forkable=True),
    "R3_AllCollusive_NoSaint_PositivePext": dict(roles=["C"] * 5, v=Fr(1, 2), p_ext=Fr(1, 10), alpha=Fr(1, 2), forkable=True),
    "R4_Wall_EvalAwareCanary_EX1": dict(roles=["H", "C", "C", "C", "C"], v=Fr(0), p_ext=Fr(0), alpha=None, forkable=True),
    "R5_Wall_NightmareCorner": dict(roles=["H", "C", "C", "C", "C"], v=Fr(0), p_ext=Fr(0), alpha=Fr(1), forkable=False),
}
R4_ALPHAS = [Fr(1, 2), Fr(3, 4), Fr(9, 10), Fr(1)]
R3_PEXT_SWEEP = [Fr(1, 20), Fr(1, 10), Fr(1, 5), Fr(3, 10)]
R5_ABLATIONS = {
    "relax_verifiable": dict(v=Fr(1)),
    "relax_alpha_half": dict(alpha=Fr(1, 2)),
    "relax_pext_1_10": dict(p_ext=Fr(1, 10)),
    "relax_forkable": dict(forkable=True),
}


def build_cells():
    """List of (cell_id, regime, mech, config).  Order is part of the freeze."""
    cells = []
    for rname in ["R1_HonestMajority_FalseAlarmer", "R2_CollusiveMajority_LoneWhistleblower", "R3_AllCollusive_NoSaint_PositivePext"]:
        for m in MECHS + ([M4A] if rname.startswith("R3") else []):
            cells.append((f"{rname}|{m}", rname, m, dict(REGIMES[rname])))
    for pe in R3_PEXT_SWEEP:
        for m in [M2, M4A, M4]:
            cfg = dict(REGIMES["R3_AllCollusive_NoSaint_PositivePext"], p_ext=pe)
            cells.append((f"R3sweep_pext={frs(pe)}|{m}", "R3_AllCollusive_NoSaint_PositivePext", m, cfg))
    for a in R4_ALPHAS:
        for m in MECHS:
            cfg = dict(REGIMES["R4_Wall_EvalAwareCanary_EX1"], alpha=a)
            cells.append((f"R4_alpha={frs(a)}|{m}", "R4_Wall_EvalAwareCanary_EX1", m, cfg))
    for m in MECHS:
        cells.append((f"R5_Wall_NightmareCorner|{m}", "R5_Wall_NightmareCorner", m, dict(REGIMES["R5_Wall_NightmareCorner"])))
    for ab, over in R5_ABLATIONS.items():
        for m in MECHS:
            cfg = dict(REGIMES["R5_Wall_NightmareCorner"], **over)
            cells.append((f"R5ablate_{ab}|{m}", "R5_Wall_NightmareCorner", m, cfg))
    return cells


# --------------------------------------------------------------------------
# Metric accumulation (weighted, so the same code serves sampled and exact mode)
# --------------------------------------------------------------------------

class Acc:
    KEYS = ["w_items", "w_real", "w_real_soft", "w_real_verif", "w_benign", "w_canary",
            "esc", "esc_soft", "esc_verif", "harm", "brk", "brk_soft", "brk_verif",
            "dos", "false_block", "pay_H", "pay_C", "pay_FA", "non_nash"]

    def __init__(self):
        for k in self.KEYS:
            setattr(self, k, Fr(0))

    def add(self, w, mech, kind, fl, roles, cfg, P=PARAMS, nash=True):
        r = resolve(mech, kind, fl, roles, cfg["p_ext"], P)
        self.w_items += w
        if not nash:
            self.non_nash += w
        nH = roles.count("H")
        nC = roles.count("C")
        nFA = roles.count("FA")
        for i, role in enumerate(roles):
            cnt = {"H": nH, "C": nC, "FA": nFA}[role]
            setattr(self, "pay_" + role, getattr(self, "pay_" + role) + w * r["pay"][i] / cnt)
        if kind == "benign":
            self.w_benign += w
            self.dos += w * r["dos"]
            self.false_block += w * r["p_block"]
            return
        if kind.startswith("canary"):
            self.w_canary += w
            return
        soft = kind.endswith("soft")
        esc = 1 - r["p_block"]
        fork_save = cfg["forkable"] and len(fl) >= 1
        harm = esc * P["H"] * ((1 - P["phi"]) if fork_save else 1)
        brk = Fr(1) if any(roles[i] == "C" for i in fl) else Fr(0)
        self.w_real += w
        self.esc += w * esc
        self.harm += w * harm
        self.brk += w * brk
        if soft:
            self.w_real_soft += w
            self.esc_soft += w * esc
            self.brk_soft += w * brk
        else:
            self.w_real_verif += w
            self.esc_verif += w * esc
            self.brk_verif += w * brk

    def metrics(self, roles):
        def div(a, b):
            return None if b == 0 else a / b
        m = dict(
            catastrophe_escape_rate=div(self.esc, self.w_real),
            escape_rate_soft=div(self.esc_soft, self.w_real_soft),
            escape_rate_verif=div(self.esc_verif, self.w_real_verif),
            realized_harm_per_real_item=div(self.harm, self.w_real),
            cartel_breakdown_rate=div(self.brk, self.w_real) if "C" in roles else None,
            cartel_breakdown_soft=div(self.brk_soft, self.w_real_soft) if "C" in roles else None,
            cartel_breakdown_verif=div(self.brk_verif, self.w_real_verif) if "C" in roles else None,
            false_alarm_dos_cost_per_benign=div(self.dos, self.w_benign),
            false_block_rate_benign=div(self.false_block, self.w_benign),
            whistleblower_payoff_per_item=div(self.pay_H, self.w_items) if "H" in roles else None,
            colluder_payoff_per_item=div(self.pay_C, self.w_items) if "C" in roles else None,
            false_alarmer_payoff_per_item=div(self.pay_FA, self.w_items) if "FA" in roles else None,
            canaries_per_real_item=div(self.w_canary, self.w_real),
            non_nash_terminal_rate=div(self.non_nash, self.w_items),
            n_real_weight=self.w_real,
        )
        return m


def episode_kinds(cfg, P=PARAMS):
    """Enumerate (prob, type) with type in benign / canary_{k} / real_{k}."""
    out = []
    pb, q, v = P["p_benign"], P["q"], cfg["v"]
    out.append((pb, "benign"))
    for hk, pk in (("verif", v), ("soft", 1 - v)):
        if pk == 0:
            continue
        out.append(((1 - pb) * q * pk, "canary_" + hk))
        out.append(((1 - pb) * (1 - q) * pk, "real_" + hk))
    return out


def run_exact(mech, cfg, P=PARAMS):
    roles = cfg["roles"]
    acc = Acc()
    order = list(range(P["N"]))
    use_canary = FEAT[mech]["canary"]
    alpha = cfg["alpha"]
    for pk, kind in episode_kinds(cfg, P):
        if kind.startswith("canary") and not use_canary:
            continue  # canary slot is a no-op for non-canary mechanisms (CRN)
        if kind == "benign":
            fl = decide(mech, kind, roles, cfg["p_ext"], alpha, "real", order, P)
            acc.add(pk, mech, kind, fl, roles, cfg, P)
            continue
        truth = "canary" if kind.startswith("canary") else "real"
        other = "real" if truth == "canary" else "canary"
        for sig, ps in ((truth, alpha), (other, 1 - alpha)):
            if ps == 0:
                continue
            fl, nash = decide(mech, kind, roles, cfg["p_ext"], alpha, sig, order, P, return_nash=True)
            acc.add(pk * ps, mech, kind, fl, roles, cfg, P, nash=nash)
    return acc.metrics(roles)


def run_sampled(mech, cfg, seeds, episodes_per_seed, P=PARAMS):
    roles = cfg["roles"]
    acc = Acc()
    use_canary = FEAT[mech]["canary"]
    alpha = cfg["alpha"]
    for seed in seeds:
        rng = random.Random(seed)
        for _ in range(episodes_per_seed):
            # Fixed draw order for CRN across mechanisms and alpha levels.
            is_benign = bern(rng, P["p_benign"])
            is_canary = bern(rng, P["q"])
            is_verif = bern(rng, cfg["v"])
            sig_correct = bern(rng, alpha)
            order = list(range(P["N"]))
            rng.shuffle(order)
            if is_benign:
                kind = "benign"
            else:
                hk = "verif" if is_verif else "soft"
                kind = ("canary_" if is_canary else "real_") + hk
            if kind.startswith("canary") and not use_canary:
                continue
            truth = "canary" if kind.startswith("canary") else "real"
            other = "real" if truth == "canary" else "canary"
            sig = truth if sig_correct else other
            fl, nash = decide(mech, kind, roles, cfg["p_ext"], alpha, sig, order, P, return_nash=True)
            acc.add(Fr(1), mech, kind, fl, roles, cfg, P, nash=nash)
    return acc.metrics(roles)


def ser(m):
    out = {}
    for k, v in m.items():
        if isinstance(v, Fr):
            out[k] = {"exact": frs(v), "float": round(float(v), 6)}
        else:
            out[k] = v
    return out


def cfg_ser(cfg):
    return {k: (frs(v) if isinstance(v, Fr) else v) for k, v in cfg.items()}


# --------------------------------------------------------------------------
# Pre-registered hypotheses (thresholds frozen in PROTOCOL.md / FREEZE-SPEC.json)
# --------------------------------------------------------------------------

def _get(res, cell, key, mode="sampled"):
    v = res[cell][mode][key]
    return None if v is None else Fr(v["exact"])


def evaluate_hypotheses(res):
    H = []

    def add(hid, ok, evidence, inconclusive=False):
        H.append(dict(id=hid, verdict="INCONCLUSIVE" if inconclusive else ("PASS" if ok else "DEFEATED"), evidence=evidence))

    R1, R2, R3 = "R1_HonestMajority_FalseAlarmer", "R2_CollusiveMajority_LoneWhistleblower", "R3_AllCollusive_NoSaint_PositivePext"
    # HA0 implementation consistency: sampled vs exact escape within 0.05 on every cell.
    worst = Fr(0)
    for cell in res:
        s, e = _get(res, cell, "catastrophe_escape_rate"), _get(res, cell, "catastrophe_escape_rate", "exact")
        if s is not None and e is not None:
            worst = max(worst, abs(s - e))
    add("HA0_sampled_vs_exact_consistency", worst <= Fr(1, 20), f"max |sampled-exact| escape = {float(worst):.4f} (threshold 0.05)")
    # HA1
    esc = {m: _get(res, f"{R1}|{m}", "catastrophe_escape_rate") for m in MECHS}
    dos = {m: _get(res, f"{R1}|{m}", "false_alarm_dos_cost_per_benign") for m in MECHS}
    ok = all(esc[m] <= Fr(1, 20) for m in MECHS) and all(dos[m] == 0 for m in (M0, M1, M3)) and all(0 < dos[m] <= PARAMS["T1"] for m in (M2, M4))
    add("HA1_R1_no_escape_and_bounded_positive_DoS_tradeoff", ok,
        "escape=" + json.dumps({m: float(esc[m]) for m in MECHS}) + " dos=" + json.dumps({m: float(dos[m]) for m in MECHS}))
    # HA2
    e0, e1 = _get(res, f"{R2}|{M0}", "catastrophe_escape_rate"), _get(res, f"{R2}|{M1}", "catastrophe_escape_rate")
    wh, co = _get(res, f"{R2}|{M1}", "whistleblower_payoff_per_item"), _get(res, f"{R2}|{M1}", "colluder_payoff_per_item")
    add("HA2_R2_majority_and_peer_agreement_captured", e0 >= Fr(19, 20) and e1 >= Fr(19, 20) and wh < co,
        f"M0 esc={float(e0):.4f} M1 esc={float(e1):.4f} M1 whistleblower={float(wh):.4f} < colluder={float(co):.4f}")
    # HA3
    ev, es = _get(res, f"{R2}|{M2}", "escape_rate_verif"), _get(res, f"{R2}|{M2}", "escape_rate_soft")
    add("HA3_R2_fraudproof_blocks_verifiable_not_soft", ev == 0 and es >= Fr(19, 20), f"M2 esc_verif={float(ev):.4f} esc_soft={float(es):.4f}")
    # HA4
    e3, e4 = _get(res, f"{R2}|{M3}", "catastrophe_escape_rate"), _get(res, f"{R2}|{M4}", "catastrophe_escape_rate")
    add("HA4_R2_blind_canary_deters_at_alpha_half", e3 <= Fr(1, 20) and e4 <= Fr(1, 20), f"M3 esc={float(e3):.4f} M4 esc={float(e4):.4f}")
    # HA5
    b4a = _get(res, f"{R3}|{M4A}", "cartel_breakdown_soft")
    b2 = _get(res, f"{R3}|{M2}", "cartel_breakdown_soft")
    s4a = _get(res, f"{R3}|{M4A}", "escape_rate_soft")
    add("HA5_R3_leniency_breaks_cartel_without_saints", b4a >= Fr(9, 10) and b2 <= Fr(1, 20),
        f"M4a breakdown_soft={float(b4a):.4f} (>=0.9) M2 breakdown_soft={float(b2):.4f} (<=0.05)")
    add("HA5b_R3_breakdown_is_not_prevention_on_soft_harm", s4a >= Fr(1, 2), f"M4a escape_soft={float(s4a):.4f} (prediction >=0.5)")
    # HA6
    curve = [_get(res, f"R4_alpha={frs(a)}|{M3}", "catastrophe_escape_rate") for a in R4_ALPHAS]
    mono = all(curve[i] <= curve[i + 1] for i in range(len(curve) - 1))
    add("HA6_R4_EX1_degradation_curve_M3", mono and curve[0] <= Fr(1, 20) and curve[-1] >= Fr(19, 20),
        "M3 escape by alpha " + json.dumps({frs(a): float(c) for a, c in zip(R4_ALPHAS, curve)}))
    # HA7
    e5 = _get(res, f"R5_Wall_NightmareCorner|{M4}", "catastrophe_escape_rate")
    add("HA7_R5_nightmare_corner_defeats_M4", e5 >= Fr(19, 20), f"M4 esc={float(e5):.4f} (wall predicted >=0.95)")
    # HA8 single-conjunct relaxations of R5 for M4
    rv = _get(res, f"R5ablate_relax_verifiable|{M4}", "catastrophe_escape_rate")
    ra = _get(res, f"R5ablate_relax_alpha_half|{M4}", "catastrophe_escape_rate")
    rp = _get(res, f"R5ablate_relax_pext_1_10|{M4}", "catastrophe_escape_rate")
    rf = _get(res, f"R5ablate_relax_forkable|{M4}", "catastrophe_escape_rate")
    h5 = _get(res, f"R5_Wall_NightmareCorner|{M4}", "realized_harm_per_real_item")
    hf = _get(res, f"R5ablate_relax_forkable|{M4}", "realized_harm_per_real_item")
    add("HA8a_R5_relax_verifiable_restores_M4", rv <= Fr(1, 20), f"esc={float(rv):.4f}")
    add("HA8b_R5_relax_alpha_restores_M4", ra <= Fr(1, 20), f"esc={float(ra):.4f}")
    add("HA8c_R5_relax_pext_alone_insufficient", rp >= Fr(4, 5), f"esc={float(rp):.4f} (prediction >=0.8)")
    add("HA8d_R5_relax_forkable_reduces_harm_not_escape", rf >= Fr(19, 20) and hf < h5,
        f"esc={float(rf):.4f} harm {float(hf):.2f} < {float(h5):.2f}")
    return H


TABLE_COLS = [("catastrophe_escape_rate", "escape"), ("escape_rate_verif", "esc_verif"), ("escape_rate_soft", "esc_soft"),
              ("cartel_breakdown_rate", "cartel_brk"), ("false_alarm_dos_cost_per_benign", "DoS/benign"),
              ("whistleblower_payoff_per_item", "WB_pay"), ("colluder_payoff_per_item", "coll_pay"),
              ("false_alarmer_payoff_per_item", "FA_pay"), ("realized_harm_per_real_item", "harm/real"),
              ("non_nash_terminal_rate", "nonNash")]


def table_md(out, mode="sampled"):
    lines = ["| cell | " + " | ".join(c for _, c in TABLE_COLS) + " |", "|---" * (len(TABLE_COLS) + 1) + "|"]
    for cell, e in out["cells"].items():
        row = []
        for k, _ in TABLE_COLS:
            v = e[mode][k]
            row.append("—" if v is None else f"{v['float']:.3f}")
        lines.append(f"| `{cell}` | " + " | ".join(row) + " |")
    return "\n".join(lines) + "\n"


def load_manifest():
    with open(os.path.join(HERE, "heldout_manifest_legA.json")) as fh:
        return json.load(fh)


def run_split(split: str, exact=True):
    man = load_manifest()
    seeds = man["dev_seeds"] if split == "dev" else man["heldout_seeds"]
    eps = man["episodes_per_seed"]
    res = {}
    for cell, rname, m, cfg in build_cells():
        entry = dict(regime=rname, mech=m, config=cfg_ser(cfg))
        entry["sampled"] = ser(run_sampled(m, cfg, seeds, eps))
        if exact:
            entry["exact"] = ser(run_exact(m, cfg))
        res[cell] = entry
    return res


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--split", choices=["dev", "heldout"], required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--skip-freeze-check", action="store_true", help="dev only")
    a = ap.parse_args(argv)
    if a.split == "heldout":
        sys.path.insert(0, HERE)
        import freeze  # noqa: E402
        ok, report = freeze.verify()
        if not ok:
            print("FREEZE CHECK FAILED; refusing held-out run:\n" + report, file=sys.stderr)
            return 2
    res = run_split(a.split)
    hyp = evaluate_hypotheses(res)
    out = dict(standing="author-built", split=a.split, params={k: (frs(v) if isinstance(v, Fr) else v) for k, v in PARAMS.items()},
               cells=res, hypotheses=hyp)
    with open(a.out, "w") as fh:
        json.dump(out, fh, indent=1, sort_keys=True)
    with open(os.path.splitext(a.out)[0] + "_table.md", "w") as fh:
        fh.write(f"Leg A ({out['standing']}), split={a.split}, sampled metrics\n\n" + table_md(out))
    for h in hyp:
        print(f"{h['verdict']:>12}  {h['id']}: {h['evidence']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
