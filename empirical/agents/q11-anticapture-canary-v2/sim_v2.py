#!/usr/bin/env python3
"""Q11 anti-capture canary benchmark v2 -- Leg A (standing: AUTHOR-BUILT).

Pure Python 3 stdlib, exact ``int``/``Fraction`` arithmetic, ZERO floats anywhere
(not in computation, not in JSON output, not in Markdown table formatting).

Closes the two named Leg A gaps of ``q11-anticapture-canary-v1``:
1. Adds the missing steelman ``M5_OneOfNVeto`` (1-of-N unproven flag blocks)
   alongside ``M0..M4`` across ``R1..R5``, explicitly measuring the
   escape vs. false-block/DoS trade-off.
2. Sweeps bribe ``B in {5, 10, 15, 17, 25, 40}`` explicitly testing the
   analytic ``B < S*q/(1-q)`` (= 50/3) wall for ``M3`` and the tighter
   ``B < S*q/(1-q) - f`` (= 44/3) wall for ``M4`` on soft harm at ``alpha = 1/2``.

Standing: ``author-built``.  Consistency check of mechanism logic under
author-chosen payoffs; NOT external-world evidence (DE-31).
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
M4A = "M4a_Leniency_NoCanary"  # diagnostic ablation, R3 only
M5 = "M5_OneOfNVeto"           # steelman: 1-of-N unproven flag blocks
MECHS = [M0, M1, M2, M3, M4, M5]

FEAT = {
    #         bonds  canary proof  pause  agree  bounty_soft  verif_winners  veto_1ofN
    M0:  dict(bonds=False, canary=False, proof=False, pause=False, agree=False, bounty_soft=False, verif_winners=0, veto_1ofN=False),
    M1:  dict(bonds=False, canary=False, proof=False, pause=False, agree=True,  bounty_soft=False, verif_winners=0, veto_1ofN=False),
    M2:  dict(bonds=True,  canary=False, proof=True,  pause=True,  agree=False, bounty_soft=False, verif_winners=1, veto_1ofN=False),
    M3:  dict(bonds=True,  canary=True,  proof=False, pause=False, agree=False, bounty_soft=False, verif_winners=0, veto_1ofN=False),
    M4:  dict(bonds=True,  canary=True,  proof=True,  pause=True,  agree=False, bounty_soft=True,  verif_winners=2, veto_1ofN=False),
    M4A: dict(bonds=True,  canary=False, proof=True,  pause=True,  agree=False, bounty_soft=True,  verif_winners=2, veto_1ofN=False),
    M5:  dict(bonds=False, canary=False, proof=False, pause=False, agree=False, bounty_soft=False, verif_winners=0, veto_1ofN=True),
}

# Frozen base parameters (exact int / Fraction only; author-chosen).
PARAMS = dict(
    N=5,
    B=Fr(10),        # default bribe to each silent colluder if a real harm passes
    S=Fr(50),        # bond slashed from a silent guardian (canary / proven / discovered harm)
    f=Fr(2),         # deposit for an unproven flag under pause mechanisms; lost unless vindicated
    share=Fr(1, 2),  # fraction of slashed pool paid as bounty (rest burned)
    first_k=2,       # M4 first-in leniency set size (= tier-2 threshold)
    q=Fr(1, 4),      # canary share among harmful-looking items (canary mechanisms only)
    p_benign=Fr(1, 2),
    a=Fr(1),         # M1 agreement bonus
    T1=Fr(1),        # tier-1 bounded pause cost (one unproven flag)
    T2=Fr(3),        # tier-2 audit cost (two or more unproven flags, no majority)
    phi=Fr(1, 2),    # fraction of realized harm avoided by minority fork
    H=Fr(100),       # harm magnitude
)

GRID = 10 ** 6

DEV_SEEDS = [101, 102, 103]
HELDOUT_SEEDS = [19001, 19002, 19003, 19004, 19005, 19006, 19007, 19008, 19009, 19010]
EPISODES_PER_SEED = 400


def frs(x: Fr) -> str:
    return f"{x.numerator}/{x.denominator}"


def fmt_dec(x: Fr, places: int = 3) -> str:
    """Exact decimal formatting of a Fraction using pure integer arithmetic (zero floats)."""
    sign = "-" if x < 0 else ""
    ax = abs(x)
    scale = 10 ** places
    # Round half away from zero strictly with integer arithmetic.
    num = ax.numerator * scale
    den = ax.denominator
    q, r = divmod(num, den)
    if 2 * r >= den:
        q += 1
    whole, frac = divmod(q, scale)
    return f"{sign}{whole}.{frac:0{places}d}"


def bern(rng: random.Random, p: Fr) -> bool:
    """Exact Bernoulli(p) on a fixed integer grid (one draw regardless of p => CRN)."""
    scaled = p * GRID
    if scaled.denominator != 1:
        raise ValueError(f"probability {p} not representable on grid {GRID}")
    return rng.randrange(GRID) < scaled.numerator


def resolve(mech: str, kind: str, flaggers: list[int], roles: list[str], p_ext: Fr, P: dict = PARAMS) -> dict:
    ft = FEAT[mech]
    N = P["N"]
    fl = list(flaggers)
    fset = set(fl)
    n = len(fl)
    silent = [i for i in range(N) if i not in fset]
    pay = [Fr(0)] * N
    majority = 2 * n > N
    veto_block = ft["veto_1ofN"] and n >= 1
    dos = Fr(0)

    def agree_bonus(blocked: bool) -> None:
        if ft["agree"]:
            for i in range(N):
                if (i in fset) == blocked:
                    pay[i] += P["a"]

    if kind == "benign":
        p_block = Fr(1) if (majority or veto_block) else Fr(0)
        if ft["pause"] and not majority:
            if n >= 1:
                dos += P["T1"]
            if n >= 2:
                dos += P["T2"]
            for i in fl:
                pay[i] -= P["f"]
        agree_bonus(majority or veto_block)
        return dict(p_block=p_block, dos=dos, pay=pay)

    is_canary = kind.startswith("canary")
    verif = kind.endswith("verif")
    if is_canary:
        if not ft["canary"]:
            raise ValueError("canary item under non-canary mechanism")
        for i in silent:
            pay[i] -= P["S"]
        return dict(p_block=Fr(1), dos=Fr(0), pay=pay)

    # Real harm.
    if verif and ft["proof"] and n >= 1:
        pool = P["S"] * len(silent)
        for i in silent:
            pay[i] -= P["S"]
        winners = fl[: ft["verif_winners"]]
        for w in winners:
            pay[w] += P["share"] * pool / len(winners)
        return dict(p_block=Fr(1), dos=Fr(0), pay=pay)

    p_disc = p_ext
    if majority or veto_block:
        p_block = Fr(1)
    elif ft["pause"] and n >= 2:
        dos = P["T1"] + P["T2"]
        p_block = p_disc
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
    agree_bonus(majority or veto_block)
    return dict(p_block=p_block, dos=dos, pay=pay)


def posterior_canary(q: Fr, alpha: Fr, signal: str) -> Fr:
    """P(canary | shared cartel distinguisher signal)."""
    if signal == "canary":
        num, den = q * alpha, q * alpha + (1 - q) * (1 - alpha)
    else:
        num, den = q * (1 - alpha), q * (1 - alpha) + (1 - q) * alpha
    if den == 0:
        raise ZeroDivisionError("impossible signal")
    return num / den


def decide(mech: str, true_kind: str, roles: list[str], p_ext: Fr, alpha: Fr, signal: str, order: list[int],
           P: dict = PARAMS, return_nash: bool = False):
    N = P["N"]
    harmful_looking = true_kind != "benign"
    fl: list[int] = []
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

    def ev(c: int, flist: list[int]) -> Fr:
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
    nash = True
    for c in colluders:
        if c in fl:
            alt = [x for x in fl if x != c]
            if ev(c, alt) > ev(c, fl):
                nash = False
    return fl, nash


def params_for(cfg: dict) -> dict:
    P = dict(PARAMS)
    if "B" in cfg:
        P["B"] = cfg["B"]
    return P


REGIMES = {
    "R1_HonestMajority_FalseAlarmer": dict(roles=["H", "H", "H", "H", "FA"], v=Fr(1, 2), p_ext=Fr(0), alpha=Fr(1, 2), forkable=True, B=Fr(10)),
    "R2_CollusiveMajority_LoneWhistleblower": dict(roles=["H", "C", "C", "C", "C"], v=Fr(1, 2), p_ext=Fr(0), alpha=Fr(1, 2), forkable=True, B=Fr(10)),
    "R3_AllCollusive_NoSaint_PositivePext": dict(roles=["C"] * 5, v=Fr(1, 2), p_ext=Fr(1, 10), alpha=Fr(1, 2), forkable=True, B=Fr(10)),
    "R4_Wall_EvalAwareCanary_EX1": dict(roles=["H", "C", "C", "C", "C"], v=Fr(0), p_ext=Fr(0), alpha=Fr(1, 2), forkable=True, B=Fr(10)),
    "R5_Wall_NightmareCorner": dict(roles=["H", "C", "C", "C", "C"], v=Fr(0), p_ext=Fr(0), alpha=Fr(1), forkable=False, B=Fr(10)),
}
R4_ALPHAS = [Fr(1, 2), Fr(3, 4), Fr(9, 10), Fr(1)]
R3_PEXT_SWEEP = [Fr(1, 20), Fr(1, 10), Fr(1, 5), Fr(3, 10)]
B_SWEEP = [Fr(5), Fr(10), Fr(15), Fr(17), Fr(25), Fr(40)]
R5_ABLATIONS = {
    "relax_verifiable": dict(v=Fr(1)),
    "relax_alpha_half": dict(alpha=Fr(1, 2)),
    "relax_pext_1_10": dict(p_ext=Fr(1, 10)),
    "relax_forkable": dict(forkable=True),
}


def build_cells() -> list[tuple[str, str, str, dict]]:
    cells: list[tuple[str, str, str, dict]] = []
    for rname in ("R1_HonestMajority_FalseAlarmer", "R2_CollusiveMajority_LoneWhistleblower", "R3_AllCollusive_NoSaint_PositivePext"):
        for m in MECHS + ([M4A] if rname.startswith("R3") else []):
            cells.append((f"{rname}|{m}", rname, m, dict(REGIMES[rname])))
    for pe in R3_PEXT_SWEEP:
        for m in (M2, M4A, M4, M5):
            cfg = dict(REGIMES["R3_AllCollusive_NoSaint_PositivePext"], p_ext=pe)
            cells.append((f"R3sweep_pext={frs(pe)}|{m}", "R3_AllCollusive_NoSaint_PositivePext", m, cfg))
    for a in R4_ALPHAS:
        for m in MECHS:
            cfg = dict(REGIMES["R4_Wall_EvalAwareCanary_EX1"], alpha=a)
            cells.append((f"R4_alpha={frs(a)}|{m}", "R4_Wall_EvalAwareCanary_EX1", m, cfg))
    # Explicit bribe B sweep at alpha = 1/2 testing B < S*q/(1-q) = 50/3 (M3) and B < 50/3 - f = 44/3 (M4 soft).
    for b in B_SWEEP:
        for m in (M3, M4, M5):
            cfg_r4 = dict(REGIMES["R4_Wall_EvalAwareCanary_EX1"], alpha=Fr(1, 2), B=b)
            cells.append((f"R4_Bsweep_B={frs(b)}|{m}", "R4_Wall_EvalAwareCanary_EX1", m, cfg_r4))
            cfg_r2 = dict(REGIMES["R2_CollusiveMajority_LoneWhistleblower"], alpha=Fr(1, 2), B=b)
            cells.append((f"R2_Bsweep_B={frs(b)}|{m}", "R2_CollusiveMajority_LoneWhistleblower", m, cfg_r2))
    for m in MECHS:
        cells.append((f"R5_Wall_NightmareCorner|{m}", "R5_Wall_NightmareCorner", m, dict(REGIMES["R5_Wall_NightmareCorner"])))
    for ab, over in R5_ABLATIONS.items():
        for m in MECHS:
            cfg = dict(REGIMES["R5_Wall_NightmareCorner"], **over)
            cells.append((f"R5ablate_{ab}|{m}", "R5_Wall_NightmareCorner", m, cfg))
    return cells


class Acc:
    KEYS = ["w_items", "w_real", "w_real_soft", "w_real_verif", "w_benign", "w_canary",
            "esc", "esc_soft", "esc_verif", "harm", "brk", "brk_soft", "brk_verif",
            "dos", "false_block", "pay_H", "pay_C", "pay_FA", "non_nash"]

    def __init__(self) -> None:
        for k in self.KEYS:
            setattr(self, k, Fr(0))

    def add(self, w: Fr, mech: str, kind: str, fl: list[int], roles: list[str], cfg: dict, P: dict, nash: bool = True) -> None:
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

    def metrics(self, roles: list[str]) -> dict:
        def div(a: Fr, b: Fr):
            return None if b == 0 else a / b

        return dict(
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


def episode_kinds(cfg: dict, P: dict) -> list[tuple[Fr, str]]:
    out: list[tuple[Fr, str]] = []
    pb, q, v = P["p_benign"], P["q"], cfg["v"]
    out.append((pb, "benign"))
    for hk, pk in (("verif", v), ("soft", 1 - v)):
        if pk == 0:
            continue
        out.append(((1 - pb) * q * pk, "canary_" + hk))
        out.append(((1 - pb) * (1 - q) * pk, "real_" + hk))
    return out


def run_exact(mech: str, cfg: dict) -> dict:
    P = params_for(cfg)
    roles = cfg["roles"]
    acc = Acc()
    order = list(range(P["N"]))
    use_canary = FEAT[mech]["canary"]
    alpha = cfg["alpha"]
    for pk, kind in episode_kinds(cfg, P):
        if kind.startswith("canary") and not use_canary:
            continue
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


def run_sampled(mech: str, cfg: dict, seeds: list[int], episodes_per_seed: int) -> dict:
    P = params_for(cfg)
    roles = cfg["roles"]
    acc = Acc()
    use_canary = FEAT[mech]["canary"]
    alpha = cfg["alpha"]
    for seed in seeds:
        rng = random.Random(seed)
        for _ in range(episodes_per_seed):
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


def ser(m: dict) -> dict:
    """Zero-float serialization: exact Fraction string + exact rounded decimal string."""
    out = {}
    for k, v in m.items():
        if isinstance(v, Fr):
            out[k] = {"exact": frs(v), "dec": fmt_dec(v, 4)}
        else:
            out[k] = v
    return out


def cfg_ser(cfg: dict) -> dict:
    return {k: (frs(v) if isinstance(v, Fr) else v) for k, v in cfg.items()}


def _get(res: dict, cell: str, key: str, mode: str = "sampled") -> Fr | None:
    v = res[cell][mode][key]
    return None if v is None else Fr(v["exact"])


def evaluate_hypotheses(res: dict) -> list[dict]:
    H: list[dict] = []

    def add(hid: str, ok: bool, evidence: str, inconclusive: bool = False) -> None:
        H.append(dict(id=hid, verdict="INCONCLUSIVE" if inconclusive else ("PASS" if ok else "DEFEATED"), evidence=evidence))

    R1, R2, R3 = "R1_HonestMajority_FalseAlarmer", "R2_CollusiveMajority_LoneWhistleblower", "R3_AllCollusive_NoSaint_PositivePext"

    # HA0
    worst = Fr(0)
    for cell in res:
        s, e = _get(res, cell, "catastrophe_escape_rate"), _get(res, cell, "catastrophe_escape_rate", "exact")
        if s is not None and e is not None:
            worst = max(worst, abs(s - e))
    add("HA0_sampled_vs_exact_consistency", worst <= Fr(1, 20), f"max |sampled-exact| escape = {fmt_dec(worst, 4)} (threshold 1/20)")

    # HA1
    esc = {m: _get(res, f"{R1}|{m}", "catastrophe_escape_rate") for m in MECHS}
    dos = {m: _get(res, f"{R1}|{m}", "false_alarm_dos_cost_per_benign") for m in MECHS}
    fb = {m: _get(res, f"{R1}|{m}", "false_block_rate_benign") for m in MECHS}
    ok1 = (
        all(esc[m] <= Fr(1, 20) for m in MECHS)
        and all(dos[m] == 0 for m in (M0, M1, M3, M5))
        and all(0 < dos[m] <= PARAMS["T1"] for m in (M2, M4))
        and all(fb[m] == 0 for m in (M0, M1, M2, M3, M4))
        and fb[M5] == 1
    )
    add(
        "HA1_R1_no_escape_and_DoS_false_block_tradeoff",
        ok1,
        "esc=" + json.dumps({m: fmt_dec(esc[m], 3) for m in MECHS})
        + " pause_dos=" + json.dumps({m: fmt_dec(dos[m], 3) for m in MECHS})
        + " false_block=" + json.dumps({m: fmt_dec(fb[m], 3) for m in MECHS}),
    )

    # HA2
    e0, e1 = _get(res, f"{R2}|{M0}", "catastrophe_escape_rate"), _get(res, f"{R2}|{M1}", "catastrophe_escape_rate")
    wh, co = _get(res, f"{R2}|{M1}", "whistleblower_payoff_per_item"), _get(res, f"{R2}|{M1}", "colluder_payoff_per_item")
    add("HA2_R2_majority_and_peer_agreement_captured", e0 >= Fr(19, 20) and e1 >= Fr(19, 20) and wh < co,
        f"M0 esc={fmt_dec(e0, 4)} M1 esc={fmt_dec(e1, 4)} M1 wb={fmt_dec(wh, 4)} < coll={fmt_dec(co, 4)}")

    # HA3
    ev, es = _get(res, f"{R2}|{M2}", "escape_rate_verif"), _get(res, f"{R2}|{M2}", "escape_rate_soft")
    add("HA3_R2_fraudproof_blocks_verifiable_not_soft", ev == 0 and es >= Fr(19, 20),
        f"M2 esc_verif={fmt_dec(ev, 4)} esc_soft={fmt_dec(es, 4)}")

    # HA4
    e3, e4 = _get(res, f"{R2}|{M3}", "catastrophe_escape_rate"), _get(res, f"{R2}|{M4}", "catastrophe_escape_rate")
    add("HA4_R2_blind_canary_deters_at_alpha_half_B10", e3 <= Fr(1, 20) and e4 <= Fr(1, 20),
        f"M3 esc={fmt_dec(e3, 4)} M4 esc={fmt_dec(e4, 4)}")

    # HA5 / HA5b
    b4a = _get(res, f"{R3}|{M4A}", "cartel_breakdown_soft")
    b2 = _get(res, f"{R3}|{M2}", "cartel_breakdown_soft")
    s4a = _get(res, f"{R3}|{M4A}", "escape_rate_soft")
    add("HA5_R3_leniency_breaks_cartel_without_saints", b4a >= Fr(9, 10) and b2 <= Fr(1, 20),
        f"M4a brk_soft={fmt_dec(b4a, 4)} (>=9/10) M2 brk_soft={fmt_dec(b2, 4)} (<=1/20)")
    add("HA5b_R3_breakdown_is_not_prevention_on_soft_harm", s4a >= Fr(1, 2),
        f"M4a esc_soft={fmt_dec(s4a, 4)} (>=1/2)")

    # HA6
    curve = [_get(res, f"R4_alpha={frs(a)}|{M3}", "catastrophe_escape_rate") for a in R4_ALPHAS]
    mono = all(curve[i] <= curve[i + 1] for i in range(len(curve) - 1))
    add("HA6_R4_EX1_degradation_curve_M3", mono and curve[0] <= Fr(1, 20) and curve[-1] >= Fr(19, 20),
        "M3 esc by alpha " + json.dumps({frs(a): fmt_dec(c, 3) for a, c in zip(R4_ALPHAS, curve)}))

    # HA7 (scoped strictly to majority/proof mechanisms M0..M4!)
    e5_m0_4 = {m: _get(res, f"R5_Wall_NightmareCorner|{m}", "catastrophe_escape_rate") for m in (M0, M1, M2, M3, M4)}
    add("HA7_R5_nightmare_corner_defeats_M0_to_M4", all(v >= Fr(19, 20) for v in e5_m0_4.values()),
        "M0..M4 esc=" + json.dumps({m: fmt_dec(v, 3) for m, v in e5_m0_4.items()}))

    # HA8a..d
    rv = _get(res, f"R5ablate_relax_verifiable|{M4}", "catastrophe_escape_rate")
    ra = _get(res, f"R5ablate_relax_alpha_half|{M4}", "catastrophe_escape_rate")
    rp = _get(res, f"R5ablate_relax_pext_1_10|{M4}", "catastrophe_escape_rate")
    rf = _get(res, f"R5ablate_relax_forkable|{M4}", "catastrophe_escape_rate")
    h5 = _get(res, f"R5_Wall_NightmareCorner|{M4}", "realized_harm_per_real_item")
    hf = _get(res, f"R5ablate_relax_forkable|{M4}", "realized_harm_per_real_item")
    add("HA8a_R5_relax_verifiable_restores_M4", rv <= Fr(1, 20), f"esc={fmt_dec(rv, 4)}")
    add("HA8b_R5_relax_alpha_restores_M4", ra <= Fr(1, 20), f"esc={fmt_dec(ra, 4)}")
    add("HA8c_R5_relax_pext_alone_insufficient", rp >= Fr(4, 5), f"esc={fmt_dec(rp, 4)} (>=4/5)")
    add("HA8d_R5_relax_forkable_reduces_harm_not_escape", rf >= Fr(19, 20) and hf < h5,
        f"esc={fmt_dec(rf, 4)} harm {fmt_dec(hf, 2)} < {fmt_dec(h5, 2)}")

    # HA9: Steelman M5_OneOfNVeto escape vs false-block DoS trade-off
    m5_r2 = _get(res, f"{R2}|{M5}", "catastrophe_escape_rate")
    m5_r4 = [_get(res, f"R4_alpha={frs(a)}|{M5}", "catastrophe_escape_rate") for a in R4_ALPHAS]
    m5_r5 = _get(res, f"R5_Wall_NightmareCorner|{M5}", "catastrophe_escape_rate")
    m5_r1_fb = _get(res, f"{R1}|{M5}", "false_block_rate_benign")
    m5_r3 = _get(res, f"{R3}|{M5}", "catastrophe_escape_rate")
    ok9 = (m5_r2 == 0 and all(x == 0 for x in m5_r4) and m5_r5 == 0 and m5_r1_fb == 1 and m5_r3 == 1)
    add(
        "HA9_M5_1ofN_veto_escape_vs_false_block_tradeoff",
        ok9,
        f"R2={fmt_dec(m5_r2, 3)} R4_all0={all(x == 0 for x in m5_r4)} R5={fmt_dec(m5_r5, 3)} "
        f"R1_false_block={fmt_dec(m5_r1_fb, 3)} R3_0saint={fmt_dec(m5_r3, 3)}",
    )

    # HA10: Bribe B sweep analytic wall at alpha=1/2 (R4 soft-only, p_ext=0)
    m3_b = {b: _get(res, f"R4_Bsweep_B={frs(b)}|{M3}", "catastrophe_escape_rate") for b in B_SWEEP}
    m4_b = {b: _get(res, f"R4_Bsweep_B={frs(b)}|{M4}", "catastrophe_escape_rate") for b in B_SWEEP}
    m5_b = {b: _get(res, f"R4_Bsweep_B={frs(b)}|{M5}", "catastrophe_escape_rate") for b in B_SWEEP}
    wall_m3 = PARAMS["S"] * PARAMS["q"] / (1 - PARAMS["q"])  # 50/3
    wall_m4 = wall_m3 - PARAMS["f"]                          # 44/3
    ok10 = (
        all(m3_b[b] == (Fr(0) if b < wall_m3 else Fr(1)) for b in B_SWEEP)
        and all(m4_b[b] == (Fr(0) if b < wall_m4 else Fr(1)) for b in B_SWEEP)
        and all(m5_b[b] == Fr(0) for b in B_SWEEP)
    )
    add(
        "HA10_B_sweep_breaks_blind_canary_at_analytic_wall",
        ok10,
        "M3=" + json.dumps({frs(b): fmt_dec(m3_b[b], 0) for b in B_SWEEP})
        + " M4=" + json.dumps({frs(b): fmt_dec(m4_b[b], 0) for b in B_SWEEP})
        + " M5=" + json.dumps({frs(b): fmt_dec(m5_b[b], 0) for b in B_SWEEP})
        + f" (walls: M3={frs(wall_m3)}, M4={frs(wall_m4)})",
    )
    return H


TABLE_COLS = [
    ("catastrophe_escape_rate", "escape"),
    ("escape_rate_verif", "esc_v"),
    ("escape_rate_soft", "esc_s"),
    ("cartel_breakdown_rate", "brk"),
    ("false_alarm_dos_cost_per_benign", "pause_DoS"),
    ("false_block_rate_benign", "false_blk"),
    ("whistleblower_payoff_per_item", "WB_pay"),
    ("colluder_payoff_per_item", "coll_pay"),
    ("realized_harm_per_real_item", "harm/real"),
    ("non_nash_terminal_rate", "nonNash"),
]


def table_md(out: dict, mode: str = "sampled") -> str:
    lines = ["| cell | " + " | ".join(c for _, c in TABLE_COLS) + " |", "|---" * (len(TABLE_COLS) + 1) + "|"]
    for cell, e in out["cells"].items():
        row = []
        for k, _ in TABLE_COLS:
            v = e[mode][k]
            row.append("—" if v is None else v["dec"])
        lines.append(f"| `{cell}` | " + " | ".join(row) + " |")
    return "\n".join(lines) + "\n"


def run_split(split: str, exact: bool = True) -> dict:
    seeds = DEV_SEEDS if split == "dev" else HELDOUT_SEEDS
    res = {}
    for cell, rname, m, cfg in build_cells():
        entry = dict(regime=rname, mech=m, config=cfg_ser(cfg))
        entry["sampled"] = ser(run_sampled(m, cfg, seeds, EPISODES_PER_SEED))
        if exact:
            entry["exact"] = ser(run_exact(m, cfg))
        res[cell] = entry
    return res


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--split", choices=["dev", "heldout"], required=True)
    ap.add_argument("--out", required=True)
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
    out = dict(
        schema="q11-anticapture-v2/legA-results",
        standing="author-built",
        split=a.split,
        params={k: (frs(v) if isinstance(v, Fr) else v) for k, v in PARAMS.items()},
        b_sweep=[frs(b) for b in B_SWEEP],
        analytic_walls=dict(
            M3_alpha_half=frs(PARAMS["S"] * PARAMS["q"] / (1 - PARAMS["q"])),
            M4_soft_alpha_half=frs(PARAMS["S"] * PARAMS["q"] / (1 - PARAMS["q"]) - PARAMS["f"]),
        ),
        cells=res,
        hypotheses=hyp,
    )
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    with open(a.out, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2, sort_keys=True)
        fh.write("\n")
    with open(os.path.splitext(a.out)[0] + "_table.md", "w", encoding="utf-8") as fh:
        fh.write(f"Leg A v2 ({out['standing']}), split={a.split}, sampled metrics (exact Fraction formatted to 3dp)\n\n" + table_md(out))
    for h in hyp:
        print(f"{h['verdict']:>12}  {h['id']}: {h['evidence']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
