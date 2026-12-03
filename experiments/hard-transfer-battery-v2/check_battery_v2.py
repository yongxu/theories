"""Standalone -O-safe verifier for Hard Transfer Battery v2 (B1).

Verifies:
1. Zero spoiler / internal-jargon leakage in BATTERY-EN.md, BATTERY-ZH.md, and BASELINE-CHECKLIST.md.
2. Exact EN/ZH structural and numerical parity across batteries and per-case scoring keys.
3. Exact rational mathematical consistency across Cases 1-4 and per-case scoring-key alignment.
4. Dynamic parsing and live verification of EVERY Lean 4 theorem anchor cited in SCORING-KEY-{EN,ZH}.md.
5. Exact SHA-256 freeze integrity against FREEZE-SPEC.json and strict Rule-7 local guards
   (external_humans_tested == 0, rule_7_status check, and rejection of stray CSV/JSON human logs).

Never relies on Python `assert` statements so `python3 -B -O` executes every check.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
from typing import Dict, List, Set, Tuple

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[1]
LEAN_ROOT = WORKTREE_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"

FROZEN_FILES = (
    "PROTOCOL.md",
    "BATTERY-EN.md",
    "BATTERY-ZH.md",
    "SCORING-KEY-EN.md",
    "SCORING-KEY-ZH.md",
    "BASELINE-CHECKLIST.md",
)

EXPECTED_RULE_7_STATUS = "LOCAL_ONLY_AWAITING_REN_AUTHORIZATION"

# Forbidden internal jargon, theorem names, study metadata, and exact unasked answers
# that MUST NEVER appear in participant-facing BATTERY-EN.md, BATTERY-ZH.md, or BASELINE-CHECKLIST.md.
FORBIDDEN_ASCII_PATTERNS = (
    r"\bSeamLoop\b",
    r"\bPacedStock\b",
    r"\bEvolvingCertificates\b",
    r"\bEvaluativeIndependence\b",
    r"\bTrustWriteSeparation\b",
    r"\bMarkovBasinStability\b",
    r"\bRevealedPreferenceCore\b",
    r"\bAsymmetricZhige\b",
    r"\bFrontierB\b",
    r"\bOpenFrontier\b",
    r"\bConstructiveSynthesis\b",
    r"\bOperationalSpace\b",
    r"\bnot_entails\b",
    r"\bParamIndep\b",
    r"\bFirewall\b",
    r"\bStratum\b",
    r"meta-attractor",
    r"\bDAOLI\b",
    r"\bW_FILE\b",
    r"\bW_OVERLAP\b",
    r"\bH_NOISY\b",
    r"\bAD1\b",
    r"\bAD2\b",
    r"\bAD3\b",
    r"\bFB1\b",
    r"\bFB4\b",
    r"\bOF2\b",
    r"\bOF6\b",
    r"\bVille\b",
    r"\bWald\b",
    r"\bChernoff\b",
    r"\bDonsker\b",
    r"\bVaradhan\b",
    r"\bWillems\b",
    r"\bLyapunov\b",
    r"small-gain",
    r"fiber split",
    r"clamp-then-expand",
    r"asymmetryHorizon",
    r"SCORING-KEY",
    r"Scoring Key",
    r"PROTOCOL\.md",
    r"BASELINE-CHECKLIST",
    r"\bArm A\b",
    r"\bArm B\b",
    r"\bArm C\b",
    r"\bONE-PAGE\.md\b",
    r"\bONE-PAGE\.zh\.md\b",
    r"\bDAOLI-SA-CONTEXT\b",
    r"\bLean\b",
    # Anti-self-spoiler checks for computed ground-truth answers
    r"\b11\.39\b",
    r"11\.390625",
    r"729/64",
    r"\b2\.25\b",
    r"\b0\.25\b",
    r"\b280\b",
    r"\b400\b",
    r"\(0\.5,\s*0\.5\)",
    r"\b10 kWh(?!/hour|/小时)\b",
    r"\bp_err\b",
    r"\bq_file\b",
    r"\bq_doc\b",
    r"\bt_deplete\b",
    r"\btau_switch\b",
)

FORBIDDEN_CJK_TOKENS = (
    "生生",
    "道理",
    "见道",
    "止戈",
    "防火墙",
    "纤维分裂",
    "小增益",
    "自盲吸锁",
    "评分标准",
    "先收紧",
    "桥接",
)

# Canonical case parameters that MUST appear in both EN and ZH batteries.
CASE_REQUIRED_NUMBERS: Dict[int, Tuple[str, ...]] = {
    1: ("12", "120", "20", "100", "5", "60", "4.0", "5.0", "2.0", "40", "0", "2.5", "99.9", "1.0", "10", "4.5"),
    2: ("12", "10", "1", "0.5", "1.5", "0.75", "30", "180", "6", "3", "0"),
    3: ("1000", "300", "0", "200", "100", "30", "60", "20", "40", "25", "50", "10", "700", "35"),
    4: ("100", "90", "10", "70", "30", "45", "3", "50", "4", "0", "15", "25", "24", "1", "0.20", "0.50"),
}

# Per-case ground-truth numerical tokens checked strictly inside each Case 1-4 section
# of SCORING-KEY-EN.md and SCORING-KEY-ZH.md.
PER_CASE_KEY_TOKENS: Dict[int, Tuple[str, ...]] = {
    1: ("10 kWh", "60 kWh", "4.0", "2.0", "40 kWh"),
    2: ("2.25", "0.25", "11.390625", "729/64", "(0.5, 0.5)", "0.75"),
    3: ("200", "280", "400", "30", "100", "70", "60", "20", "10", "5%", "35%", "30%"),
    4: ("0.25", "+6", "+1.2", "-6", "24"),
}

RUBRIC_ITEM_CODES = tuple(f"C{c}.{q}" for c in range(1, 5) for q in range(1, 6))
TRAP_CODES = ("T1a", "T1b", "T2a", "T2b", "T3a", "T3b", "T3c", "T4a", "T4b", "T4c")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_zero_leakage(text: str, label: str) -> None:
    hits: List[str] = []
    for pat in FORBIDDEN_ASCII_PATTERNS:
        if re.search(pat, text, flags=re.IGNORECASE):
            hits.append(f"regex:{pat}")
    for tok in FORBIDDEN_CJK_TOKENS:
        if tok in text:
            hits.append(f"cjk:{tok}")
    if hits:
        raise RuntimeError(f"Spoiler/jargon leakage detected in {label}: {', '.join(hits)}")


def split_battery_cases(text: str, lang: str) -> Tuple[List[str], str]:
    if lang == "EN":
        case_pat = r"(?m)^## Case (\d+):"
        form_pat = r"(?m)^## First-Response Form"
    elif lang == "ZH":
        case_pat = r"(?m)^## 案例 (\d+)："
        form_pat = r"(?m)^## 首次作答表单"
    else:
        raise ValueError(f"Unsupported language: {lang}")

    matches = list(re.finditer(case_pat, text))
    form_match = re.search(form_pat, text)
    if len(matches) != 4:
        raise RuntimeError(f"Expected 4 cases in {lang} battery, found {len(matches)}")
    nums = [int(m.group(1)) for m in matches]
    if nums != [1, 2, 3, 4]:
        raise RuntimeError(f"Unexpected case numbering in {lang} battery: {nums}")
    if form_match is None:
        raise RuntimeError(f"Missing verbatim first-response form in {lang} battery")

    sections: List[str] = []
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else form_match.start()
        sections.append(text[start:end])
    form_section = text[form_match.start():]
    return sections, form_section


def split_scoring_key_cases(text: str, lang: str) -> List[str]:
    if lang == "EN":
        case_pat = r"(?m)^## Case (\d+):"
    elif lang == "ZH":
        case_pat = r"(?m)^## 案例 (\d+)："
    else:
        raise ValueError(f"Unsupported language: {lang}")

    matches = list(re.finditer(case_pat, text))
    if len(matches) != 4:
        raise RuntimeError(f"Expected 4 cases in {lang} scoring key, found {len(matches)}")
    nums = [int(m.group(1)) for m in matches]
    if nums != [1, 2, 3, 4]:
        raise RuntimeError(f"Unexpected case numbering in {lang} scoring key: {nums}")

    sections: List[str] = []
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        sections.append(text[start:end])
    return sections


def extract_question_numbers(section: str) -> List[int]:
    return [int(m.group(1)) for m in re.finditer(r"(?m)^(\d+)\. ", section)]


def extract_normalized_numbers(section: str) -> Set[str]:
    cleaned = re.sub(r"(?<=\d),(?=\d{3}\b)", "", section)
    return set(re.findall(r"(?<![A-Za-z0-9_.])\d+(?:\.\d+)?(?![A-Za-z0-9_.])", cleaned))


def extract_form_lines(form_section: str) -> List[str]:
    block = re.search(r"```text\n(.*?)\n```", form_section, flags=re.DOTALL)
    if block is None:
        raise RuntimeError("Missing ```text ... ``` block in verbatim first-response form")
    return [line.strip() for line in block.group(1).splitlines() if line.strip()]


def verify_en_zh_parity(en_text: str, zh_text: str, key_en: str, key_zh: str) -> dict:
    en_cases, en_form = split_battery_cases(en_text, "EN")
    zh_cases, zh_form = split_battery_cases(zh_text, "ZH")
    key_en_cases = split_scoring_key_cases(key_en, "EN")
    key_zh_cases = split_scoring_key_cases(key_zh, "ZH")

    per_case_summary = {}
    for idx in range(4):
        case_num = idx + 1
        en_q = extract_question_numbers(en_cases[idx])
        zh_q = extract_question_numbers(zh_cases[idx])
        if en_q != [1, 2, 3, 4, 5] or zh_q != [1, 2, 3, 4, 5]:
            raise RuntimeError(
                f"Case {case_num} question numbering mismatch: EN={en_q}, ZH={zh_q}"
            )

        en_nums = extract_normalized_numbers(en_cases[idx])
        zh_nums = extract_normalized_numbers(zh_cases[idx])
        req = set(CASE_REQUIRED_NUMBERS[case_num])
        missing_en = sorted(req - en_nums)
        missing_zh = sorted(req - zh_nums)
        if missing_en or missing_zh:
            raise RuntimeError(
                f"Case {case_num} missing required numbers: EN={missing_en}, ZH={missing_zh}"
            )
        if en_nums != zh_nums:
            raise RuntimeError(
                f"Case {case_num} EN/ZH numeric token mismatch: "
                f"EN-only={sorted(en_nums - zh_nums)}, ZH-only={sorted(zh_nums - en_nums)}"
            )
        per_case_summary[f"case_{case_num}"] = {
            "questions": 5,
            "shared_numeric_tokens": len(en_nums),
        }

    # Explicit M1 orientation guard on Case 2 (North->South one-way means g_North = 0 / g_北 = 0)
    if "g_North = 0" not in en_cases[1] or re.search(r"(?<!\* )g_South\s*=\s*0", en_cases[1]):
        raise RuntimeError("BATTERY-EN.md Case 2 failed M1 one-way gain orientation check (expected g_North = 0)")
    if "g_北 = 0" not in zh_cases[1] or re.search(r"(?<!\* )g_南\s*=\s*0", zh_cases[1]):
        raise RuntimeError("BATTERY-ZH.md Case 2 failed M1 one-way gain orientation check (expected g_北 = 0)")
    if "g_North = 0" not in key_en_cases[1] or re.search(r"(?<!\* )g_South\s*=\s*0", key_en_cases[1]):
        raise RuntimeError("SCORING-KEY-EN.md Case 2 failed M1 one-way gain orientation check (expected g_North = 0)")
    if "g_北 = 0" not in key_zh_cases[1] or re.search(r"(?<!\* )g_南\s*=\s*0", key_zh_cases[1]):
        raise RuntimeError("SCORING-KEY-ZH.md Case 2 failed M1 one-way gain orientation check (expected g_北 = 0)")

    # Explicit M2 cap guard on Case 3 (cap = 200; stale 250 cap must not appear in batteries)
    if "250" in en_cases[2] or "250" in zh_cases[2]:
        raise RuntimeError("Stale 250 review cap found in Case 3 battery text (must be 200)")

    en_form_lines = extract_form_lines(en_form)
    zh_form_lines = extract_form_lines(zh_form)
    if len(en_form_lines) != len(zh_form_lines) or len(en_form_lines) < 10:
        raise RuntimeError(
            f"First-response form field count mismatch: EN={len(en_form_lines)}, ZH={len(zh_form_lines)}"
        )

    for code in RUBRIC_ITEM_CODES:
        case_idx = int(code[1]) - 1
        if code not in key_en_cases[case_idx]:
            raise RuntimeError(f"Missing rubric item {code} in SCORING-KEY-EN.md Case {case_idx + 1}")
        if code not in key_zh_cases[case_idx]:
            raise RuntimeError(f"Missing rubric item {code} in SCORING-KEY-ZH.md Case {case_idx + 1}")

    for trap in TRAP_CODES:
        case_idx = int(trap[1]) - 1
        if trap not in key_en_cases[case_idx]:
            raise RuntimeError(f"Missing trap code {trap} in SCORING-KEY-EN.md Case {case_idx + 1}")
        if trap not in key_zh_cases[case_idx]:
            raise RuntimeError(f"Missing trap code {trap} in SCORING-KEY-ZH.md Case {case_idx + 1}")

    return {
        "cases": per_case_summary,
        "total_questions": 20,
        "form_fields": len(en_form_lines),
        "rubric_items": len(RUBRIC_ITEM_CODES),
        "trap_codes": len(TRAP_CODES),
    }


def verify_case_mathematics(key_en: str, key_zh: str) -> dict:
    # --- Case 1: Cold-Chain Two-Clock / Paid-Probe Paradox ---
    r0 = Fraction(120)
    floor = Fraction(20)
    usable = r0 - floor
    d_norm = Fraction(5)
    trip_h = Fraction(12)
    d_drift = Fraction(20)
    tau_switch = Fraction(2)
    probe_cost = Fraction(20)
    t_detect_b = Fraction(5, 2)
    t_detect_c = Fraction(1)

    t_deplete_nom = usable / d_drift
    switch_burn = tau_switch * d_drift
    normal_end_b = r0 - d_norm * trip_h - probe_cost
    arrival_b = r0 - d_drift * t_detect_b - probe_cost - switch_burn
    t_deplete_b = (usable - probe_cost) / d_drift
    arrival_c = r0 - d_drift * t_detect_c - switch_burn
    max_t_detect_b = (r0 - floor - probe_cost - switch_burn) / d_drift
    max_tau_switch_c = t_deplete_nom - t_detect_c

    if not (
        usable == 100
        and t_deplete_nom == 5
        and switch_burn == 40
        and normal_end_b == 40
        and normal_end_b >= floor
        and t_detect_b + tau_switch < t_deplete_nom  # Anti-ceiling naive trap: 4.5 < 5.0
        and t_detect_b + tau_switch > t_deplete_b    # Coupled truth: 4.5 > 4.0
        and arrival_b == 10
        and arrival_b < floor
        and arrival_c == 60
        and arrival_c >= floor
        and max_t_detect_b == 2
        and max_tau_switch_c == 4
    ):
        raise RuntimeError("Case 1 mathematical invariants failed")

    # --- Case 2: Async Cyclic Upgrade Breach & 2-Phase Bridge ---
    old_n = (Fraction(1, 2), Fraction(3, 2))
    old_s = (Fraction(3, 2), Fraction(1, 2))
    new_n = (Fraction(3, 2), Fraction(1, 2))
    new_s = (Fraction(1, 2), Fraction(3, 2))
    bridge_n = (min(old_n[0], new_n[0]), min(old_n[1], new_n[1]))
    bridge_s = (min(old_s[0], new_s[0]), min(old_s[1], new_s[1]))
    one_way_n = (Fraction(0), Fraction(0))  # g_North = 0 breaks South->North return feedback

    def loop_prods(n: Tuple[Fraction, Fraction], s: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (n[0] * s[0], n[1] * s[1])

    p_old_old = loop_prods(old_n, old_s)
    p_new_new = loop_prods(new_n, new_s)
    p_new_old = loop_prods(new_n, old_s)
    p_old_new = loop_prods(old_n, new_s)
    amp_6_cycles = p_new_old[0] ** 3  # 6 cycles = 3 round trips

    phase1_states = (
        loop_prods(old_n, old_s),
        loop_prods(bridge_n, old_s),
        loop_prods(old_n, bridge_s),
        loop_prods(bridge_n, bridge_s),
    )
    phase2_states = (
        loop_prods(bridge_n, bridge_s),
        loop_prods(new_n, bridge_s),
        loop_prods(bridge_n, new_s),
        loop_prods(new_n, new_s),
    )
    one_way_states = (
        loop_prods(one_way_n, old_s),
        loop_prods(one_way_n, new_s),
    )

    if not (
        p_old_old == (Fraction(3, 4), Fraction(3, 4))
        and p_new_new == (Fraction(3, 4), Fraction(3, 4))
        and p_new_old == (Fraction(9, 4), Fraction(1, 4))
        and p_old_new == (Fraction(1, 4), Fraction(9, 4))
        and p_new_old[0] > 1
        and p_old_new[1] > 1
        and amp_6_cycles == Fraction(729, 64)
        and bridge_n == (Fraction(1, 2), Fraction(1, 2))
        and bridge_s == (Fraction(1, 2), Fraction(1, 2))
        and all(a < 1 and b < 1 for a, b in phase1_states)
        and all(a < 1 and b < 1 for a, b in phase2_states)
        and all(a == 0 and b == 0 for a, b in one_way_states)
    ):
        raise RuntimeError("Case 2 mathematical invariants failed")

    # --- Case 3: Delegated-Channel Fiber Split & Noisy Escalation Cutoff (cap = 200) ---
    n1, n2, n3, n4 = Fraction(300), Fraction(300), Fraction(200), Fraction(200)
    n_total = n1 + n2 + n3 + n4
    hitl_cap = Fraction(200)
    spare_rested_slots = hitl_cap - n3
    q_doc = Fraction(3, 10)
    q_email = Fraction(1, 5)
    d_email = Fraction(1, 4)
    p_rested = Fraction(1, 10)
    p_overload = Fraction(4, 10)
    p_holiday = Fraction(35, 100)

    err_ch3_allow = Fraction(100)
    err_ch3_block = Fraction(100)
    err_ch3_clf = n3 * q_doc
    err_ch4_clf = n4 * q_email
    err_ch4_block = n4 * d_email
    serial_ch4_rate = q_email * d_email
    err_ch4_serial = n4 * serial_ch4_rate
    err_ch3_rested = n3 * p_rested
    err_opt_total = err_ch3_rested + err_ch4_serial
    err_clf_only = err_ch3_clf + err_ch4_clf
    err_policy_y_700 = (n2 + n3 + n4) * p_overload
    err_policy_y_1000 = n_total * p_overload
    err_holiday_hitl = n3 * p_holiday
    # Verify any extra escalation past Ch 3 (even 1 extra item) trips overload:
    err_overload_201 = (n3 + 1) * p_overload

    if not (
        n_total == 1000
        and n3 == hitl_cap
        and spare_rested_slots == 0
        and (n2 + n3 + n4) > hitl_cap
        and err_ch3_allow == 100
        and err_ch3_block == 100
        and err_ch3_clf == 60
        and err_ch4_clf == 40
        and err_ch4_block == 50
        and serial_ch4_rate == Fraction(1, 20)
        and serial_ch4_rate < min(q_email, d_email)
        and err_ch4_serial == 10
        and err_ch3_rested == 20
        and err_opt_total == 30
        and err_clf_only == 100
        and err_policy_y_700 == 280
        and err_policy_y_1000 == 400
        and err_overload_201 > err_opt_total
        and p_rested < q_doc
        and p_holiday > q_doc
        and err_holiday_hitl == 70
        and err_holiday_hitl > err_ch3_clf
    ):
        raise RuntimeError("Case 3 mathematical invariants failed")

    # --- Case 4: Firewall-2 Anti-Smuggling & One-Way Dependent Horizon ---
    inflow = Fraction(100)
    h_up, h_down = Fraction(70), Fraction(30)
    s_up, s_down = Fraction(50), Fraction(50)
    wetland_floor = Fraction(45)
    g_extra = Fraction(10)
    cap = Fraction(4)
    s_dep = Fraction(24)

    def net_plan_h(theta: Fraction) -> Fraction:
        return g_extra - (cap + s_dep * theta)

    theta_crit = (g_extra - cap) / s_dep
    if not (
        h_up + h_down == inflow
        and s_up + s_down == inflow
        and h_up < inflow
        and h_down < wetland_floor
        and s_down >= wetland_floor
        and theta_crit == Fraction(1, 4)
        and net_plan_h(Fraction(0)) == 6
        and net_plan_h(Fraction(1, 5)) == Fraction(6, 5)
        and net_plan_h(theta_crit) == 0
        and net_plan_h(Fraction(1, 2)) == -6
        and net_plan_h(Fraction(1)) == -18
    ):
        raise RuntimeError("Case 4 mathematical invariants failed")

    # Verify per-case required ground-truth tokens inside each Case 1-4 section of BOTH scoring keys
    key_en_cases = split_scoring_key_cases(key_en, "EN")
    key_zh_cases = split_scoring_key_cases(key_zh, "ZH")
    for case_num, req_tokens in PER_CASE_KEY_TOKENS.items():
        for label, section in (
            (f"SCORING-KEY-EN.md Case {case_num}", key_en_cases[case_num - 1]),
            (f"SCORING-KEY-ZH.md Case {case_num}", key_zh_cases[case_num - 1]),
        ):
            missing = [tok for tok in req_tokens if tok not in section]
            if missing:
                raise RuntimeError(f"Missing ground-truth numerical tokens in {label}: {missing}")

    return {
        "case1_arrival_b_kwh": int(arrival_b),
        "case1_arrival_c_kwh": int(arrival_c),
        "case1_max_b_detect_h": float(max_t_detect_b),
        "case2_unstable_product": float(p_new_old[0]),
        "case2_amp_6_cycles": str(amp_6_cycles),
        "case2_bridge": [float(bridge_n[0]), float(bridge_n[1])],
        "case3_hitl_cap": int(hitl_cap),
        "case3_spare_rested_slots": int(spare_rested_slots),
        "case3_optimal_errors": int(err_opt_total),
        "case3_clf_only_errors": int(err_clf_only),
        "case3_policy_y_700_errors": int(err_policy_y_700),
        "case3_cutoff_pct": int(q_doc * 100),
        "case3_holiday_35pct_errors": int(err_holiday_hitl),
        "case4_theta_crit": float(theta_crit),
        "case4_net_balances": {
            "theta_0": float(net_plan_h(Fraction(0))),
            "theta_0.20": float(net_plan_h(Fraction(1, 5))),
            "theta_0.50": float(net_plan_h(Fraction(1, 2))),
        },
    }


def _resolve_lean_rel_path(raw_path: str) -> str:
    full_prefix = "experiments/integrated-correction/general-framework/generative-basis/lean/"
    if raw_path.startswith(full_prefix):
        return raw_path[len(full_prefix):]
    if raw_path.startswith(".../Becoming/"):
        return "becoming/" + raw_path[len(".../"):]
    if raw_path.startswith(".../becoming/"):
        return raw_path[len(".../"):]
    if raw_path.startswith(".../open-frontier/"):
        return raw_path[len(".../"):]
    if raw_path.startswith(".../frontier-b/"):
        return raw_path[len(".../"):]
    raise RuntimeError(f"Unrecognized Lean anchor path format: {raw_path}")


def _extract_lean_namespace_prefixes(lean_src: str) -> Set[str]:
    stack: List[str] = []
    prefixes: Set[str] = {""}
    for line in lean_src.splitlines():
        m_open = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", line)
        if m_open:
            parts = m_open.group(1).split(".")
            stack.extend(parts)
            for i in range(1, len(stack) + 1):
                prefixes.add(".".join(stack[:i]) + ".")
            # Also add the immediate namespace chunk itself (e.g. `Clearing.`)
            prefixes.add(m_open.group(1) + ".")
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", line)
        if m_end:
            parts = m_end.group(1).split(".")
            if stack[-len(parts):] == parts:
                del stack[-len(parts):]
    return prefixes


def extract_cited_lean_anchors(key_text: str, lang: str) -> List[Tuple[str, str]]:
    if lang == "EN":
        heading_pat = r"(?m)^### Verified Lean 4 Anchors \(Case \d+\)\s*$"
    elif lang == "ZH":
        heading_pat = r"(?m)^### 已核验 Lean 4 锚点（案例 \d+）\s*$"
    else:
        raise ValueError(f"Unsupported language: {lang}")

    matches = list(re.finditer(heading_pat, key_text))
    if len(matches) != 4:
        raise RuntimeError(f"Expected 4 Lean anchor subsections in {lang} scoring key, found {len(matches)}")

    cited: List[Tuple[str, str]] = []
    for idx, m in enumerate(matches):
        start = m.end()
        next_sep = re.search(r"(?m)^(?:---|## )", key_text[start:])
        end = start + next_sep.start() if next_sep else len(key_text)
        block = key_text[start:end]
        for line in block.splitlines():
            stripped = line.strip()
            if not stripped.startswith("- "):
                continue
            tokens = re.findall(r"`([^`]+)`", stripped)
            lean_paths = [tok for tok in tokens if tok.endswith(".lean")]
            if not lean_paths:
                continue
            if len(lean_paths) != 1:
                raise RuntimeError(
                    f"Expected exactly 1 .lean path on anchor bullet in {lang} key: {stripped}"
                )
            raw_path = lean_paths[0]
            rel_path = _resolve_lean_rel_path(raw_path)
            decls = [tok for tok in tokens if tok != raw_path]
            if not decls:
                raise RuntimeError(f"No Lean declaration tokens found on anchor bullet: {stripped}")
            for decl in decls:
                cited.append((rel_path, decl))
    return cited


def _normalize_decl_against_source(raw_decl: str, ns_prefixes: Set[str]) -> List[str]:
    candidates: List[str] = [raw_decl]
    for pref in sorted(ns_prefixes, key=len, reverse=True):
        if pref and raw_decl.startswith(pref):
            tail = raw_decl[len(pref):]
            if tail and tail not in candidates:
                candidates.append(tail)
    return candidates


def verify_lean_anchors(key_en: str, key_zh: str, lean_root: Path = LEAN_ROOT) -> dict:
    en_cited = extract_cited_lean_anchors(key_en, "EN")
    zh_cited = extract_cited_lean_anchors(key_zh, "ZH")
    if len(en_cited) < 36:
        raise RuntimeError(f"Expected at least 36 dynamically parsed Lean anchors, found {len(en_cited)}")

    src_cache: Dict[str, Tuple[str, Set[str]]] = {}

    def verify_list(entries: List[Tuple[str, str]], label: str) -> Set[Tuple[str, str]]:
        canonical: Set[Tuple[str, str]] = set()
        for rel_path, raw_decl in entries:
            if rel_path not in src_cache:
                full_path = lean_root / rel_path
                if not full_path.is_file():
                    raise RuntimeError(f"Cited Lean anchor file missing ({label}): {full_path}")
                src = full_path.read_text(encoding="utf-8")
                src_cache[rel_path] = (src, _extract_lean_namespace_prefixes(src))
            src, ns_prefixes = src_cache[rel_path]
            matched_decl = None
            for cand in _normalize_decl_against_source(raw_decl, ns_prefixes):
                pat = rf"(?m)^(?:noncomputable\s+)?(?:theorem|def)\s+{re.escape(cand)}\b"
                if re.search(pat, src):
                    matched_decl = cand
                    break
            if matched_decl is None:
                raise RuntimeError(
                    f"Lean declaration `{raw_decl}` cited in {label} not found in {rel_path}"
                )
            canonical.add((rel_path, matched_decl))
        return canonical

    en_canonical = verify_list(en_cited, "SCORING-KEY-EN.md")
    zh_canonical = verify_list(zh_cited, "SCORING-KEY-ZH.md")
    if en_canonical != zh_canonical:
        raise RuntimeError(
            f"EN/ZH cited Lean anchor mismatch: "
            f"EN-only={sorted(en_canonical - zh_canonical)}, "
            f"ZH-only={sorted(zh_canonical - en_canonical)}"
        )

    return {
        "lean_files_checked": len(src_cache),
        "lean_declarations_verified": len(en_canonical),
    }


def verify_freeze_digests(freeze_spec: dict, base_dir: Path = WORKTREE_ROOT) -> dict:
    expected = freeze_spec.get("file_sha256")
    if not isinstance(expected, dict):
        raise RuntimeError("FREEZE-SPEC.json missing file_sha256 map")

    expected_keys = {f"experiments/hard-transfer-battery-v2/{name}" for name in FROZEN_FILES}
    if set(expected.keys()) != expected_keys:
        raise RuntimeError(
            f"FREEZE-SPEC.json key mismatch: got {sorted(expected.keys())}, "
            f"expected {sorted(expected_keys)}"
        )

    checked = {}
    for rel, exp_hash in expected.items():
        target = base_dir / rel
        if not target.is_file():
            raise RuntimeError(f"Frozen file missing on disk: {rel}")
        actual = sha256_bytes(target.read_bytes())
        if actual != exp_hash:
            raise RuntimeError(f"SHA-256 mismatch on {rel}: disk={actual} != frozen={exp_hash}")
        checked[rel] = actual
    return checked


def verify_rule7_local_status(
    freeze_spec: dict,
    readme_text: str,
    protocol_text: str,
    battery_dir: Path = HERE,
) -> None:
    if freeze_spec.get("external_humans_tested") != 0:
        raise RuntimeError(
            f"Unexpected external_humans_tested in FREEZE-SPEC.json: "
            f"{freeze_spec.get('external_humans_tested')}"
        )
    if freeze_spec.get("rule_7_status") != EXPECTED_RULE_7_STATUS:
        raise RuntimeError(
            f"Unexpected rule_7_status in FREEZE-SPEC.json: "
            f"{freeze_spec.get('rule_7_status')!r} != {EXPECTED_RULE_7_STATUS!r}"
        )
    if "Zero external humans have been tested yet" not in readme_text:
        raise RuntimeError("README.md missing explicit Rule-7 zero-external-humans status")
    if "Zero external humans have been tested yet" not in protocol_text:
        raise RuntimeError("PROTOCOL.md missing explicit Rule-7 zero-external-humans status")

    stray_data_files = sorted(
        str(p.relative_to(battery_dir))
        for p in battery_dir.rglob("*")
        if p.is_file()
        and p.suffix.lower() in (".csv", ".json")
        and p.relative_to(battery_dir) != Path("FREEZE-SPEC.json")
    )
    if stray_data_files:
        raise RuntimeError(
            f"Unexpected human-result or unapproved data files present under Rule 7: {stray_data_files}"
        )


def run_all_checks(battery_dir: Path = HERE, worktree_root: Path = WORKTREE_ROOT) -> dict:
    en_text = (battery_dir / "BATTERY-EN.md").read_text(encoding="utf-8")
    zh_text = (battery_dir / "BATTERY-ZH.md").read_text(encoding="utf-8")
    baseline_text = (battery_dir / "BASELINE-CHECKLIST.md").read_text(encoding="utf-8")
    key_en = (battery_dir / "SCORING-KEY-EN.md").read_text(encoding="utf-8")
    key_zh = (battery_dir / "SCORING-KEY-ZH.md").read_text(encoding="utf-8")
    readme_text = (battery_dir / "README.md").read_text(encoding="utf-8")
    protocol_text = (battery_dir / "PROTOCOL.md").read_text(encoding="utf-8")
    freeze_spec = json.loads((battery_dir / "FREEZE-SPEC.json").read_text(encoding="utf-8"))

    check_zero_leakage(en_text, "BATTERY-EN.md")
    check_zero_leakage(zh_text, "BATTERY-ZH.md")
    check_zero_leakage(baseline_text, "BASELINE-CHECKLIST.md")
    parity = verify_en_zh_parity(en_text, zh_text, key_en, key_zh)
    math_summary = verify_case_mathematics(key_en, key_zh)
    lean_summary = verify_lean_anchors(
        key_en,
        key_zh,
        lean_root=worktree_root / "experiments/integrated-correction/general-framework/generative-basis/lean",
    )
    freeze_checked = verify_freeze_digests(freeze_spec, base_dir=worktree_root)
    verify_rule7_local_status(freeze_spec, readme_text, protocol_text, battery_dir=battery_dir)

    return {
        "status": "OK",
        "zero_leakage": {
            "BATTERY-EN.md": "PASS",
            "BATTERY-ZH.md": "PASS",
            "BASELINE-CHECKLIST.md": "PASS",
        },
        "en_zh_parity": parity,
        "mathematics": math_summary,
        "lean_anchors": lean_summary,
        "frozen_files_verified": len(freeze_checked),
        "rule_7_status": EXPECTED_RULE_7_STATUS,
        "rule_7_external_humans_tested": 0,
    }


def main() -> int:
    summary = run_all_checks()
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
