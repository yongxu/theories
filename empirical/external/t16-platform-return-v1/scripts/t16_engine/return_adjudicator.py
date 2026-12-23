"""Algorithm 3: Retrospective multi-rival adjudicator, Holm-Bonferroni & Fragility Index.

Pure Python 3.11+ standard library only (`PATH=""` and `python3 -B -O` safe):
- ZERO floating-point literals or float() conversions
- ZERO bare `assert` statements
- Equal-length sequence validation (`LENGTH_MISMATCH_ERROR`)
- Hard Layer 1/2 contamination firewall (`CONTAMINATION_ERROR`)
- Exact Stage-1 predictors (`M_RP`, `R1`, `R2`, `B0_always_hold`,
  `B1_majority_class_loo`, `B2_shock_type_loo`) and crucible sets (`D1/D2/D3/D3_disagree`)
- Exact McNemar + dynamically re-sorted Holm-Bonferroni (`1/40`, `1/20`) after
  EVERY `K4` adversarial assignment and EVERY Fragility Index `f*` step
- Strict 4-state priority per rival (`UNDERPOWERED` highest priority -> `REVERSE_LOSS`
  -> `WIN` [unique `K4` home] -> `NULL_TIE`)
- Exact Jonckheere-Terpstra (`N <= 14` exact stratified enumeration when bounded;
  `N > 14` explicitly labeled Monte Carlo permutation seeded from
  `FREEZE-SPEC-STAGE1.json` SHA-256, `T_obs > 0 and p < 1/20`)
- Strictly mutually exclusive Step 1 -> Step 6b adjudication tree.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import math
from typing import Any, Mapping, Sequence

from .schemas import (
    CONTAMINATION_ERROR_CODE,
    ContaminationError,
    SchemaError,
    compute_s_recourse,
    format_fraction,
    parse_strict_bit,
)


def classify_regime(bits: Sequence[int]) -> str:
    """Classify Stage-1 Block B 6-tuple `(B1a, B1b, B2a, B2b, B2c, B3a)` into 3 regimes."""
    s_rec = compute_s_recourse(bits)
    b2a = parse_strict_bit(bits[2], "B2a")
    b3a = parse_strict_bit(bits[5], "B3a")
    if s_rec <= Fraction(1, 3) and b3a == 0:
        return "LOW_RECOURSE_LOCKED"
    if s_rec >= Fraction(2, 3) or (b3a == 1 and b2a == 1):
        return "HIGH_RECOURSE_CONTESTABLE"
    return "INTERMEDIATE"


def predict_m_rp(bits: Sequence[int]) -> int:
    regime = classify_regime(bits)
    if regime == "LOW_RECOURSE_LOCKED":
        return 1
    if regime == "HIGH_RECOURSE_CONTESTABLE":
        return -1
    return 0


def predict_r1(r1a: int, r1b: int) -> int:
    a = parse_strict_bit(r1a, "R1a_high_conc")
    b = parse_strict_bit(r1b, "R1b_fin_pressure")
    if a == 1 and b == 1:
        return 1
    if a == 0 and b == 0:
        return -1
    return 0


def predict_r2(r2a: int, r2b: int, r2c: int) -> int:
    a = parse_strict_bit(r2a, "R2a_subsidy_unwind")
    b = parse_strict_bit(r2b, "R2b_infra_cost_shock")
    c = parse_strict_bit(r2c, "R2c_lifecycle_mature")
    if a == 1 or b == 1:
        return 0
    if c == 0:
        return -1
    return 0


def predict_b0_always_hold(n: int) -> list[int]:
    return [0] * n


def _mode_tie_to_zero(vals: Sequence[int]) -> int:
    if not vals:
        return 0
    counts = Counter(vals)
    max_c = max(counts.values())
    winners = [k for k, v in counts.items() if v == max_c]
    if len(winners) == 1:
        return winners[0]
    return 0


def predict_b1_majority_class_loo(y_true: Sequence[int | None]) -> list[int]:
    """Leave-one-out majority class baseline (deterministic tie-break to 0)."""
    out: list[int] = []
    n = len(y_true)
    for i in range(n):
        others = [y for j, y in enumerate(y_true) if j != i and y is not None]
        out.append(_mode_tie_to_zero(others))
    return out


def predict_b2_shock_type_loo(
    triggers: Sequence[str],
    y_true: Sequence[int | None],
) -> list[int]:
    """Leave-one-out shock-type (`TRIG-1..5`) majority baseline (fallback global LOO)."""
    if len(triggers) != len(y_true):
        raise SchemaError("LENGTH_MISMATCH_ERROR: triggers and y_true length differ")
    global_loo = predict_b1_majority_class_loo(y_true)
    out: list[int] = []
    for i, trig in enumerate(triggers):
        same_grp = [
            y
            for j, (t, y) in enumerate(zip(triggers, y_true))
            if j != i and t == trig and y is not None
        ]
        if not same_grp:
            out.append(global_loo[i])
        else:
            counts = Counter(same_grp)
            max_c = max(counts.values())
            winners = [k for k, v in counts.items() if v == max_c]
            out.append(winners[0] if len(winners) == 1 else global_loo[i])
    return out


def classify_crucibles(
    bits: Sequence[int],
    r1a: int,
    r1b: int,
    r2a: int,
    r2b: int,
    r2c: int,
) -> dict[str, bool]:
    """Exact Stage-1 crucible membership (`D1`, `D2`, `D3`, `D_R1_disagree`, `D3_disagree`)."""
    regime = classify_regime(bits)
    p_rp = predict_m_rp(bits)
    p_r1 = predict_r1(r1a, r1b)
    p_r2 = predict_r2(r2a, r2b, r2c)
    d1 = (r1a == 1) and (r1b == 1) and (regime == "HIGH_RECOURSE_CONTESTABLE")
    d2 = ((r1a == 0) or (r1b == 0)) and (regime == "LOW_RECOURSE_LOCKED")
    d3 = ((r2a == 1) or (r2b == 1)) and (regime == "LOW_RECOURSE_LOCKED")
    return {
        "D1": d1,
        "D2": d2,
        "D3": d3,
        "D_R1_disagree": p_rp != p_r1,
        "D3_disagree": p_rp != p_r2,
    }


def check_layer_contamination(
    discovery_manifest: Mapping[str, Any],
    heldout_events: Sequence[Mapping[str, Any]],
) -> None:
    """Hard contamination firewall: raises ContaminationError on ANY Layer 1/2 overlap."""
    q = discovery_manifest.get("quarantine", {})
    q_slugs = {str(s).lower() for s in q.get("entity_slugs", ())}
    q_parents = {str(p).lower() for p in q.get("parent_ciks_or_ids", ())}
    q_domains = {str(d).lower() for d in q.get("domains", ())}
    q_hashes = {str(h).lower() for h in q.get("source_sha256s", ())}

    for ev in heldout_events:
        eid = ev.get("event_id", "<unknown>")
        slug = str(ev.get("entity_slug", "")).lower()
        parent = str(ev.get("parent_cik_or_id", "")).lower()
        conglom = bool(ev.get("conglomerate_sensitivity", False))
        if slug in q_slugs:
            raise ContaminationError(
                f"{CONTAMINATION_ERROR_CODE}: {eid} entity_slug {slug!r} in Layer 1 quarantine"
            )
        if (not conglom) and (parent in q_parents):
            raise ContaminationError(
                f"{CONTAMINATION_ERROR_CODE}: {eid} parent {parent!r} in Layer 1 quarantine"
            )
        for dom in ev.get("domains", ()):
            if str(dom).lower() in q_domains:
                raise ContaminationError(
                    f"{CONTAMINATION_ERROR_CODE}: {eid} domain {dom!r} in Layer 1 quarantine"
                )
        for art_key in ("stage1_artifacts", "stage2_artifacts"):
            for art in ev.get(art_key, ()):
                h = str(art.get("sha256", "")).lower()
                if h and h in q_hashes:
                    raise ContaminationError(
                        f"{CONTAMINATION_ERROR_CODE}: {eid} artifact sha256 {h} in Layer 1 quarantine"
                    )


def exact_mcnemar_from_bc(b: int, c: int) -> dict[str, Any]:
    if b < 0 or c < 0:
        raise SchemaError(f"McNemar counts must be >= 0, got b={b}, c={c}")
    m = b + c
    if m == 0:
        return {"b": 0, "c": 0, "m": 0, "p": "1/1", "_p_q": Fraction(1, 1)}
    k_min = b if b <= c else c
    tail = sum(math.comb(m, k) for k in range(k_min + 1))
    p_q = min(Fraction(1, 1), Fraction(2 * tail, 1 << m))
    return {"b": b, "c": c, "m": m, "p": format_fraction(p_q), "_p_q": p_q}


def exact_mcnemar(
    y_true: Sequence[int | None],
    pred_a: Sequence[int],
    pred_b: Sequence[int],
) -> dict[str, Any]:
    """Exact two-sided McNemar test with strict equal-length sequence validation."""
    if not (len(y_true) == len(pred_a) == len(pred_b)):
        raise SchemaError(
            f"LENGTH_MISMATCH_ERROR: y_true({len(y_true)}), "
            f"pred_a({len(pred_a)}), pred_b({len(pred_b)})"
        )
    b = 0
    c = 0
    for y, a, p in zip(y_true, pred_a, pred_b):
        if y is None:
            continue
        a_hit = a == y
        p_hit = p == y
        if a_hit and not p_hit:
            b += 1
        elif p_hit and not a_hit:
            c += 1
    return exact_mcnemar_from_bc(b, c)


def eval_holm_bonferroni_pair(
    p_r1: Fraction,
    p_r2: Fraction,
) -> dict[str, Any]:
    """Dynamically sort (p_r1, p_r2) and apply Holm-Bonferroni (1/40, 1/20)."""
    alpha_1 = Fraction(1, 40)
    alpha_2 = Fraction(1, 20)
    if p_r1 <= p_r2:
        pass_1 = p_r1 < alpha_1
        pass_2 = pass_1 and (p_r2 < alpha_2)
        return {
            "order": ["R1", "R2"],
            "R1_passes_holm": pass_1,
            "R2_passes_holm": pass_2,
            "R1_threshold": "1/40",
            "R2_threshold": "1/20",
        }
    pass_2 = p_r2 < alpha_1
    pass_1 = pass_2 and (p_r1 < alpha_2)
    return {
        "order": ["R2", "R1"],
        "R1_passes_holm": pass_1,
        "R2_passes_holm": pass_2,
        "R1_threshold": "1/20",
        "R2_threshold": "1/40",
    }


def _compute_rival_bc(
    y_true: Sequence[int | None],
    pred_rp: Sequence[int],
    pred_riv: Sequence[int],
    cruc_mask: Sequence[bool],
    unresolved_mask: Sequence[bool],
) -> dict[str, int]:
    """Compute observed (b, c) and K4 worst-case adversarial (b_adv, c_adv)."""
    b = c = b_cruc = c_cruc = 0
    miss_disagree = 0
    miss_cruc_disagree = 0
    for y, p_rp, p_riv, in_cruc, unres in zip(
        y_true, pred_rp, pred_riv, cruc_mask, unresolved_mask
    ):
        disagree = p_rp != p_riv
        if y is None or unres:
            if disagree:
                miss_disagree += 1
                if in_cruc:
                    miss_cruc_disagree += 1
            continue
        rp_hit = p_rp == y
        riv_hit = p_riv == y
        if rp_hit and not riv_hit:
            b += 1
            if in_cruc:
                b_cruc += 1
        elif riv_hit and not rp_hit:
            c += 1
            if in_cruc:
                c_cruc += 1
    return {
        "b": b,
        "c": c,
        "b_cruc": b_cruc,
        "c_cruc": c_cruc,
        "b_adv": b,
        "c_adv": c + miss_disagree,
        "b_cruc_adv": b_cruc,
        "c_cruc_adv": c_cruc + miss_cruc_disagree,
        "miss_disagree": miss_disagree,
    }


def _classify_single_rival_state(
    stats: Mapping[str, int],
    mc_obs_p: Fraction,
    holm_obs_pass: bool,
    holm_adv_pass: bool,
) -> str:
    """Strict 4-state priority: UNDERPOWERED -> REVERSE_LOSS -> WIN (unique K4) -> NULL_TIE."""
    b, c = stats["b"], stats["c"]
    m = b + c
    if m < 6:
        return "UNDERPOWERED"
    b_cruc, c_cruc = stats["b_cruc"], stats["c_cruc"]
    m_cruc = b_cruc + c_cruc
    if (c > b) or (m_cruc >= 4 and c_cruc > b_cruc):
        return "REVERSE_LOSS"

    b_adv, c_adv = stats["b_adv"], stats["c_adv"]
    m_adv = b_adv + c_adv
    obs_win = (b > c) and holm_obs_pass and (b_cruc > c_cruc)
    k4_survives = (
        (m_adv >= 6)
        and (b_adv > c_adv)
        and holm_adv_pass
        and (stats["b_cruc_adv"] > stats["c_cruc_adv"])
    )
    if obs_win and k4_survives:
        return "WIN"
    return "NULL_TIE"


def _compute_fragility_index(
    target_key: str,
    b_t: int,
    c_t: int,
    other_p: Fraction,
) -> int:
    """Minimal flips k >= 0 turning discordant wins (b-k, c+k) until Holm-resorted WIN breaks."""
    for k in range(b_t + 1):
        b_new = b_t - k
        c_new = c_t + k
        if b_new <= c_new:
            return k
        p_new = exact_mcnemar_from_bc(b_new, c_new)["_p_q"]
        if target_key == "R1":
            holm = eval_holm_bonferroni_pair(p_new, other_p)
            still_ok = holm["R1_passes_holm"]
        else:
            holm = eval_holm_bonferroni_pair(other_p, p_new)
            still_ok = holm["R2_passes_holm"]
        if not still_ok:
            return k
    return b_t


def evaluate_rival_pair(
    y_true: Sequence[int | None],
    pred_rp: Sequence[int],
    pred_r1: Sequence[int],
    pred_r2: Sequence[int],
    cruc_r1_mask: Sequence[bool],
    cruc_r2_mask: Sequence[bool],
    unresolved_mask: Sequence[bool] | None = None,
) -> dict[str, Any]:
    """Evaluate R1 and R2 jointly with dynamic Holm re-sorting on obs, K4, and Fragility Index."""
    n = len(y_true)
    if not (
        len(pred_rp)
        == len(pred_r1)
        == len(pred_r2)
        == len(cruc_r1_mask)
        == len(cruc_r2_mask)
        == n
    ):
        raise SchemaError("LENGTH_MISMATCH_ERROR in evaluate_rival_pair inputs")
    unres = list(unresolved_mask) if unresolved_mask is not None else [False] * n
    if len(unres) != n:
        raise SchemaError("LENGTH_MISMATCH_ERROR: unresolved_mask length differs")

    st1 = _compute_rival_bc(y_true, pred_rp, pred_r1, cruc_r1_mask, unres)
    st2 = _compute_rival_bc(y_true, pred_rp, pred_r2, cruc_r2_mask, unres)

    mc1_obs = exact_mcnemar_from_bc(st1["b"], st1["c"])
    mc2_obs = exact_mcnemar_from_bc(st2["b"], st2["c"])
    holm_obs = eval_holm_bonferroni_pair(mc1_obs["_p_q"], mc2_obs["_p_q"])

    mc1_adv = exact_mcnemar_from_bc(st1["b_adv"], st1["c_adv"])
    mc2_adv = exact_mcnemar_from_bc(st2["b_adv"], st2["c_adv"])
    holm_adv = eval_holm_bonferroni_pair(mc1_adv["_p_q"], mc2_adv["_p_q"])

    state_r1 = _classify_single_rival_state(
        st1, mc1_obs["_p_q"], holm_obs["R1_passes_holm"], holm_adv["R1_passes_holm"]
    )
    state_r2 = _classify_single_rival_state(
        st2, mc2_obs["_p_q"], holm_obs["R2_passes_holm"], holm_adv["R2_passes_holm"]
    )

    f_star_r1 = (
        _compute_fragility_index("R1", st1["b"], st1["c"], mc2_obs["_p_q"])
        if state_r1 == "WIN"
        else 0
    )
    f_star_r2 = (
        _compute_fragility_index("R2", st2["b"], st2["c"], mc1_obs["_p_q"])
        if state_r2 == "WIN"
        else 0
    )

    return {
        "R1": {
            "state": state_r1,
            "b": st1["b"],
            "c": st1["c"],
            "m": st1["b"] + st1["c"],
            "p_mcnemar": mc1_obs["p"],
            "b_cruc": st1["b_cruc"],
            "c_cruc": st1["c_cruc"],
            "k4_b_adv": st1["b_adv"],
            "k4_c_adv": st1["c_adv"],
            "k4_p_adv": mc1_adv["p"],
            "fragility_index": f_star_r1,
        },
        "R2": {
            "state": state_r2,
            "b": st2["b"],
            "c": st2["c"],
            "m": st2["b"] + st2["c"],
            "p_mcnemar": mc2_obs["p"],
            "b_cruc": st2["b_cruc"],
            "c_cruc": st2["c_cruc"],
            "k4_b_adv": st2["b_adv"],
            "k4_c_adv": st2["c_adv"],
            "k4_p_adv": mc2_adv["p"],
            "fragility_index": f_star_r2,
        },
        "holm_observed": holm_obs,
        "holm_k4_adversarial": holm_adv,
    }


def _jt_concordance_from_pairs(xs_idx: Sequence[int], ys_idx: Sequence[int]) -> int:
    """Exact integer C - D over 7x3 contingency table (O(N + 21))."""
    tab = [[0, 0, 0] for _ in range(7)]
    for xi, yi in zip(xs_idx, ys_idx):
        tab[xi][yi] += 1
    conc = 0
    disc = 0
    for i1 in range(7):
        row1 = tab[i1]
        for i2 in range(i1 + 1, 7):
            row2 = tab[i2]
            conc += row1[0] * (row2[1] + row2[2]) + row1[1] * row2[2]
            disc += row1[2] * (row2[0] + row2[1]) + row1[1] * row2[0]
    return conc - disc


class _Sha256DeterministicPRNG:
    """Pure-stdlib zero-float deterministic PRNG seeded from FREEZE-SPEC-STAGE1.json SHA-256."""

    def __init__(self, seed_hex: str) -> None:
        self._seed = seed_hex.encode("ascii")
        self._counter = 0

    def next_uint64(self) -> int:
        digest = hashlib.sha256(self._seed + self._counter.to_bytes(8, "big")).digest()
        self._counter += 1
        return int.from_bytes(digest[:8], "big")

    def randbelow(self, upper: int) -> int:
        if upper <= 1:
            return 0
        limit = (1 << 64) - ((1 << 64) % upper)
        while True:
            val = self.next_uint64()
            if val < limit:
                return val % upper

    def shuffle_inplace(self, seq: list[int]) -> None:
        for i in range(len(seq) - 1, 0, -1):
            j = self.randbelow(i + 1)
            seq[i], seq[j] = seq[j], seq[i]


def evaluate_t2_jonckheere_terpstra(
    s_recourse_list: Sequence[Fraction],
    y_true: Sequence[int | None],
    strata_list: Sequence[str],
    stage1_freeze_sha256: str,
    n_perm: int = 10000,
    exact_enum_cap: int = 500000,
) -> dict[str, Any]:
    """T2: Exact Jonckheere-Terpstra concordance (`S_recourse` vs `-R_e`).

    - When `N <= 14` and stratified permutation count <= `exact_enum_cap`: exact enumeration.
    - When `N > 14` (or permutation product exceeds cap): explicitly labeled
      `MONTE_CARLO_STRATIFIED_PERMUTATION` with deterministic seed from
      `FREEZE-SPEC-STAGE1.json` SHA-256.
    - Complexity: O(N^2 + K*N). Passes iff `T_obs > 0` and `p < 1/20`.
    """
    if not (len(s_recourse_list) == len(y_true) == len(strata_list)):
        raise SchemaError("LENGTH_MISMATCH_ERROR in evaluate_t2_jonckheere_terpstra")
    xs_idx: list[int] = []
    ys_idx: list[int] = []
    strata_clean: list[str] = []
    for s_q, y, st in zip(s_recourse_list, y_true, strata_list):
        if y is None:
            continue
        num6 = s_q * 6
        if num6.denominator != 1 or not (0 <= num6.numerator <= 6):
            raise SchemaError(f"S_recourse must be in {{0..6}}/6, got {s_q}")
        xs_idx.append(num6.numerator)
        # -R_e in {-1, 0, +1} -> index {0, 1, 2}
        ys_idx.append((-y) + 1)
        strata_clean.append(st)

    n = len(xs_idx)
    if n < 2:
        return {
            "n": n,
            "method": "INSUFFICIENT_SAMPLE",
            "T_obs": 0,
            "p_two_sided": "1/1",
            "pass_t2": False,
        }

    t_obs = _jt_concordance_from_pairs(xs_idx, ys_idx)
    abs_obs = abs(t_obs)

    by_stratum: dict[str, list[int]] = {}
    for pos, st in enumerate(strata_clean):
        by_stratum.setdefault(st, []).append(pos)
    ordered_groups = [by_stratum[k] for k in sorted(by_stratum.keys())]

    total_perms = 1
    for grp in ordered_groups:
        total_perms *= math.factorial(len(grp))

    if n <= 14 and total_perms <= exact_enum_cap:
        method = "EXACT_STRATIFIED_ENUMERATION"
        exceed = 0
        group_y_perms = [
            list(itertools.permutations([ys_idx[p] for p in grp])) for grp in ordered_groups
        ]
        for combo in itertools.product(*group_y_perms):
            y_perm = list(ys_idx)
            for grp, vals in zip(ordered_groups, combo):
                for pos, val in zip(grp, vals):
                    y_perm[pos] = val
            if abs(_jt_concordance_from_pairs(xs_idx, y_perm)) >= abs_obs:
                exceed += 1
        p_q = Fraction(exceed, total_perms)
        n_draws = total_perms
    else:
        method = "MONTE_CARLO_STRATIFIED_PERMUTATION"
        prng = _Sha256DeterministicPRNG(stage1_freeze_sha256)
        exceed = 0
        y_perm = list(ys_idx)
        for _ in range(n_perm):
            for grp in ordered_groups:
                vals = [ys_idx[p] for p in grp]
                prng.shuffle_inplace(vals)
                for pos, val in zip(grp, vals):
                    y_perm[pos] = val
            if abs(_jt_concordance_from_pairs(xs_idx, y_perm)) >= abs_obs:
                exceed += 1
        p_q = Fraction(1 + exceed, n_perm + 1)
        n_draws = n_perm

    pass_t2 = (t_obs > 0) and (p_q < Fraction(1, 20))
    return {
        "n": n,
        "method": method,
        "seed_source": "FREEZE-SPEC-STAGE1.json SHA-256" if method.startswith("MONTE") else "EXACT",
        "draws": n_draws,
        "T_obs": t_obs,
        "p_two_sided": format_fraction(p_q),
        "pass_t2": pass_t2,
    }


def exact_median(values: Sequence[Fraction]) -> Fraction | None:
    if not values:
        return None
    s = sorted(values)
    n = len(s)
    mid = n // 2
    if n % 2 == 1:
        return s[mid]
    return (s[mid - 1] + s[mid]) / 2


def compute_exact_accuracy(
    y_true: Sequence[int | None],
    preds: Sequence[int],
) -> Fraction | None:
    if len(y_true) != len(preds):
        raise SchemaError("LENGTH_MISMATCH_ERROR in compute_exact_accuracy")
    valid = [(y, p) for y, p in zip(y_true, preds) if y is not None]
    if not valid:
        return None
    hits = sum(1 for y, p in valid if y == p)
    return Fraction(hits, len(valid))


def check_k_fpr_inflation(
    y_true: Sequence[int | None],
    pred_rp: Sequence[int],
    pred_r1: Sequence[int],
) -> dict[str, Any]:
    """K_FPR: binary tightening classifier (+1 vs non-+1) FPR on true R_e == -1."""
    if not (len(y_true) == len(pred_rp) == len(pred_r1)):
        raise SchemaError("LENGTH_MISMATCH_ERROR in check_k_fpr_inflation")
    neg_idx = [i for i, y in enumerate(y_true) if y == -1]
    if not neg_idx:
        return {
            "n_true_rollback": 0,
            "fpr_rp": None,
            "fpr_r1": None,
            "p_mcnemar": "1/1",
            "triggered": False,
        }
    fp_rp = sum(1 for i in neg_idx if pred_rp[i] == 1)
    fp_r1 = sum(1 for i in neg_idx if pred_r1[i] == 1)
    # Discordant pairs on true rollback: rp_fp_only vs r1_fp_only
    b_fp = sum(1 for i in neg_idx if pred_rp[i] == 1 and pred_r1[i] != 1)
    c_fp = sum(1 for i in neg_idx if pred_rp[i] != 1 and pred_r1[i] == 1)
    mc = exact_mcnemar_from_bc(b_fp, c_fp)
    fpr_rp = Fraction(fp_rp, len(neg_idx))
    fpr_r1 = Fraction(fp_r1, len(neg_idx))
    triggered = (fpr_rp > fpr_r1) and (mc["_p_q"] < Fraction(1, 20))
    return {
        "n_true_rollback": len(neg_idx),
        "fpr_rp": format_fraction(fpr_rp),
        "fpr_r1": format_fraction(fpr_r1),
        "p_mcnemar": mc["p"],
        "triggered": triggered,
    }


def adjudicate_step1_to_step6b(
    *,
    gate0_passed: bool,
    g0_obs_ii_passed: bool,
    pr1_triggered: bool,
    pr2_triggered: bool,
    k_base_triggered: bool,
    k_fpr_triggered: bool,
    state_r1: str,
    state_r2: str,
    pass_t2: bool,
    pass_t4: bool,
) -> dict[str, Any]:
    """Strictly mutually exclusive deterministic Step 1 -> Step 6b decision tree."""
    # Step 1: SUPPLY_LIMITED
    if not gate0_passed:
        return {
            "step": "Step 1",
            "protocol_verdict": "SUPPLY_LIMITED",
            "status_manifest_overall_verdict": "INCONCLUSIVE",
            "reason": "Gate 0 hard supply/distinguishability threshold failed",
        }
    # Step 2: PREMISE_REJECTED (PR-2 evaluated ONLY when G0-OBS(ii) passed)
    pr2_active = g0_obs_ii_passed and pr2_triggered
    if pr1_triggered or pr2_active:
        reasons = []
        if pr1_triggered:
            reasons.append("PR-1 direction reversal")
        if pr2_active:
            reasons.append("PR-2 R3 substitution premise defeat")
        return {
            "step": "Step 2",
            "protocol_verdict": "PREMISE_REJECTED",
            "status_manifest_overall_verdict": "DEFEATED",
            "reason": "; ".join(reasons),
        }
    # Step 3: DEFEATED (K_BASE | K_FPR | K_REV | K_BOTH_FAIL)
    k_rev = (state_r1 == "REVERSE_LOSS") or (state_r2 == "REVERSE_LOSS")
    k_both_fail = (state_r1 != "WIN") and (state_r2 != "WIN") and (
        (state_r1 == "NULL_TIE") or (state_r2 == "NULL_TIE")
    )
    if k_base_triggered or k_fpr_triggered or k_rev or k_both_fail:
        triggers = []
        if k_base_triggered:
            triggers.append("K_BASE (acc(M_RP) <= acc(B0_always_hold))")
        if k_fpr_triggered:
            triggers.append("K_FPR (false-positive inflation vs R1)")
        if k_rev:
            triggers.append(f"K_REV (R1={state_r1}, R2={state_r2})")
        if k_both_fail:
            triggers.append(f"K_BOTH_FAIL (R1={state_r1}, R2={state_r2})")
        return {
            "step": "Step 3",
            "protocol_verdict": "DEFEATED",
            "status_manifest_overall_verdict": "DEFEATED",
            "reason": "; ".join(triggers),
        }
    # Step 4: INCONCLUSIVE (both rivals UNDERPOWERED)
    if state_r1 == "UNDERPOWERED" and state_r2 == "UNDERPOWERED":
        return {
            "step": "Step 4",
            "protocol_verdict": "INCONCLUSIVE",
            "status_manifest_overall_verdict": "INCONCLUSIVE",
            "reason": "Both R1 and R2 realized discordant pairs m < 6 (UNDERPOWERED)",
        }
    # Step 5: PASS (strict conjunction)
    if state_r1 == "WIN" and state_r2 == "WIN" and pass_t2 and pass_t4 and g0_obs_ii_passed:
        return {
            "step": "Step 5",
            "protocol_verdict": "PASS",
            "status_manifest_overall_verdict": "PASS",
            "reason": "WIN(R1) & WIN(R2) & T2 & T4 & G0-OBS(ii) all met",
        }
    # Step 6a: PARTIAL (all main tests met, capped ONLY by G0-OBS(ii) telemetry limit)
    if state_r1 == "WIN" and state_r2 == "WIN" and pass_t2 and pass_t4 and (not g0_obs_ii_passed):
        return {
            "step": "Step 6a",
            "protocol_verdict": "PARTIAL",
            "status_manifest_overall_verdict": "PARTIAL",
            "reason": "WIN(R1) & WIN(R2) & T2 & T4 met, capped by G0-OBS(ii) telemetry limit",
        }
    # Step 6b: MIXED (remaining non-contradictory splits)
    return {
        "step": "Step 6b",
        "protocol_verdict": "MIXED",
        "status_manifest_overall_verdict": "MIXED",
        "reason": f"Split outcome (R1={state_r1}, R2={state_r2}, T2={pass_t2}, T4={pass_t4})",
    }
