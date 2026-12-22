#!/usr/bin/env python3
"""Zero-dependency static verifier for Wen 4.0 M3 15-module port
(wen4-li + wen4-meta + wen4-seed-spec).

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` (zero bare `assert` statements).
Checks all 15 bracketless Classical Wen 4.0 modules against:
- `wen/spec/wen4_canon_05.json` (`05-wen4-first-principles`)
- `wen/spec/wen4_grammar_v1.json` (`wen4_grammar_v1`)
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

EXPECTED_WEN4_LI = (
    "文理四律.wen4",
    "文理子蕴.wen4",
    "文理归契属.wen4",
    "文理覆贯.wen4",
    "文理混并.wen4",
    "文理施域.wen4",
)

EXPECTED_WEN4_META = (
    "层次代数.wen4",
    "格壁不干涉.wen4",
    "停机升格可靠.wen4",
    "施域单调细化.wen4",
    "归约保义.wen4",
    "全息轨迹完备.wen4",
)

EXPECTED_WEN4_SEED_SPEC = (
    "种机五律.wen4",
    "开放施域机.wen4",
    "全息差分机.wen4",
)

FORBIDDEN_EXTRA_TOKENS = (
    "（", "）", "〔", "〕", "《", "》", "·",
    "∀", "∃", "⟨", "⟩", "∧", "∨", "↔", "~", "→", "⇒", "≤", "≥", "⊥", "⊤", "⊢", "⊭",
)

BANNED_RETIRED_EXACT = ("称", "迭", "略", "谬", "并证", "本身")

BANNED_BIT_GOLF_TOKENS = (
    "W4TR", "2 B/glyph", "178,251", "178251", "bit[12]", "bit[13]", "u16",
    "二字节", "十六位", "定宽位图", "位掩码", "位打包", "定宽截断", "压缩位图",
)

FORBIDDEN_PATH_SNIPPETS = ("/" + "Users" + "/", "/" + "home" + "/", "C:" + "\\")

ASCII_ALNUM_RE = re.compile(r"[A-Za-z0-9]")

VALID_TOP_HEADS = (
    "立通域曰",
    "立定域曰",
    "立型曰",
    "立映曰",
    "立境曰",
    "立定曰",
    "立律曰",
    "归图曰",
    "立运曰",
    "立纪年曰",
    "辞曰",
    "闻曰",
    "愿曰",
    "处上格理",
)

PROOF_IDIOM_MARKERS = ("循", "分", "反设", "由", "易", "合证", "算得")

CHINESE_DIGITS = {
    "零": 0, "一": 1, "二": 2, "两": 2, "三": 3, "四": 4,
    "五": 5, "六": 6, "七": 7, "八": 8, "九": 9,
}

# Common field nouns that must never be attached directly after `其` without `之`
IMPLICIT_QI_FIELD_RE = re.compile(
    r"其(储|耗|补|重|刚界|温|位|壁|型|值|步|核|域|底线|污点|足迹|纤式|根号|分子|四壁|左函项|终态|留存差分|原壁标)"
)


class PortVerificationError(RuntimeError):
    """Raised when any Wen 4.0 M3 port invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise PortVerificationError(msg)


def parse_chinese_nat(token: str) -> int:
    s = token.strip()
    require(s != "", "Empty Chinese numeral in Wall-4 stratum header")
    if s == "零":
        return 0
    total = 0
    cur = 0
    saw_digit = False
    for ch in s:
        if ch in CHINESE_DIGITS:
            cur = CHINESE_DIGITS[ch]
            saw_digit = True
        elif ch == "十":
            total += (cur if (saw_digit and cur > 0) else 1) * 10
            cur = 0
            saw_digit = False
        elif ch == "百":
            total += (cur if (saw_digit and cur > 0) else 1) * 100
            cur = 0
            saw_digit = False
        elif ch == "千":
            total += (cur if (saw_digit and cur > 0) else 1) * 1000
            cur = 0
            saw_digit = False
        else:
            raise PortVerificationError(f"Invalid Chinese numeral {token!r}")
    return total + cur


def skip_ws(text: str, idx: int) -> int:
    n = len(text)
    while idx < n and text[idx].isspace():
        idx += 1
    return idx


def skip_quoted(text: str, start: int, fname: str) -> tuple[str, int]:
    open_ch = text[start]
    close_ch = "」" if open_ch == "「" else ("』" if open_ch == "『" else "")
    require(close_ch != "", f"{fname}: expected opening quote 「 or 『 at offset {start}")
    stack = [close_ch]
    idx = start + 1
    n = len(text)
    while idx < n:
        ch = text[idx]
        if ch == "「":
            stack.append("」")
        elif ch == "『":
            stack.append("』")
        elif ch in ("」", "』"):
            require(stack and stack[-1] == ch, f"{fname}: mismatched closing quote {ch!r}")
            stack.pop()
            if not stack:
                return text[start + 1 : idx], idx + 1
        idx += 1
    raise PortVerificationError(f"{fname}: unclosed quote starting at offset {start}")


def skip_proof_body_dfa(text: str, start_after_colon: int, fname: str, thm_name: str) -> tuple[str, int]:
    """Exact single-counter O(n) SkipProofBody DFA matching wen4_grammar_v1.json."""
    idx = start_after_colon
    depth = 1
    n = len(text)
    while idx < n:
        ch = text[idx]
        if ch in ("「", "『"):
            _, idx = skip_quoted(text, idx, fname)
            continue
        if text.startswith("先证", idx):
            depth += 1
            idx += 2
            continue
        if text.startswith("小毕", idx):
            require(depth > 1, f"{fname} ({thm_name}): unmatched 小毕 without open 先证")
            depth -= 1
            idx += 2
            continue
        if text.startswith("毕。", idx):
            require(depth == 1, f"{fname} ({thm_name}): outer 毕。 encountered with unclosed 先证")
            return text[start_after_colon:idx], idx + 2
        idx += 1
    raise PortVerificationError(f"{fname} ({thm_name}): unclosed proof body (missing 毕。)")


def skip_exec_body_dfa(text: str, start_after_colon: int, fname: str, exec_name: str) -> tuple[str, int]:
    """Exact single-counter O(n) SkipExecDecl DFA matching wen4_grammar_v1.json."""
    idx = start_after_colon
    pending_loop_cond = 0
    n = len(text)
    while idx < n:
        ch = text[idx]
        if ch in ("「", "『"):
            _, idx = skip_quoted(text, idx, fname)
            continue
        if text.startswith("循至", idx):
            pending_loop_cond += 1
            idx += 2
            continue
        if text.startswith("乃止：", idx):
            require(pending_loop_cond > 0, f"{fname} ({exec_name}): unexpected 乃止： without 循至")
            pending_loop_cond -= 1
            idx += 3
            continue
        if text.startswith("乃止。", idx):
            require(pending_loop_cond == 0, f"{fname} ({exec_name}): unclosed 循至 before 乃止。")
            return text[start_after_colon:idx], idx + 3
        idx += 1
    raise PortVerificationError(f"{fname} ({exec_name}): unclosed 立运曰 body (missing 乃止。)")


def segment_and_audit_file(path: Path, is_meta: bool, grammar: dict) -> dict:
    fname = f"{path.parent.name}/{path.name}"
    text = path.read_text(encoding="utf-8")
    require(text.strip() != "", f"Empty Wen 4.0 file: {fname}")

    # 1. Host path & bit-golf hygiene
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in text, f"Host path {bad!r} leaked in {fname}")
    for bit_golf in BANNED_BIT_GOLF_TOKENS:
        require(bit_golf not in text, f"Fixed-bit compression leftover {bit_golf!r} in {fname}")

    # 2. Zero Western brackets / ASCII / non-whitelisted punctuation
    forbidden_western = tuple(grammar["forbidden_western_tokens"]) + FORBIDDEN_EXTRA_TOKENS
    for tok in forbidden_western:
        require(tok not in text, f"Forbidden Western/bracket/math token {tok!r} in {fname}")
    m_ascii = ASCII_ALNUM_RE.search(text)
    if m_ascii is not None:
        raise PortVerificationError(f"Forbidden ASCII alphanumeric {m_ascii.group(0)!r} in {fname}")

    allowed_punct = set(grammar["allowed_punctuation"])
    for lineno, line in enumerate(text.splitlines(), start=1):
        for ch in line:
            if ch.isspace() or ("\u4e00" <= ch <= "\u9fff"):
                continue
            require(
                ch in allowed_punct,
                f"Non-whitelisted char {ch!r} (U+{ord(ch):04X}) in {fname}:{lineno}",
            )

    # 3. Zero retired tokens & standalone `化` outside `细化`
    for ret in BANNED_RETIRED_EXACT:
        if ret in text:
            for lineno, line in enumerate(text.splitlines(), start=1):
                if ret in line:
                    raise PortVerificationError(
                        f"Retired/banned token {ret!r} in {fname}:{lineno}: {line.strip()}"
                    )
    stripped_xihua = text.replace("细化", "")
    xihua_count = (len(text) - len(stripped_xihua)) // 2
    if "化" in stripped_xihua:
        for lineno, line in enumerate(text.splitlines(), start=1):
            if "化" in line.replace("细化", ""):
                raise PortVerificationError(
                    f"Standalone retired glyph '化' outside '细化' in {fname}:{lineno}: {line.strip()}"
                )

    # 4. Mandatory lexical laws: explicit `曰`, explicit `之`, no implicit `其<field>`
    require("曰" in text, f"Missing explicit symbol introducer '曰' in {fname}")
    require("之" in text, f"Missing explicit field projection particle '之' in {fname}")
    m_qi = IMPLICIT_QI_FIELD_RE.search(text)
    if m_qi is not None:
        raise PortVerificationError(
            f"Implicit field compound {m_qi.group(0)!r} without '之' in {fname} (use explicit '之')"
        )

    # 5. Top-level grammar segmentation + SkipProofBody / SkipExecDecl / Wall-4 strata checks
    idx = 0
    n = len(text)
    theorem_names: list[str] = []
    exec_names: list[str] = []
    carrier_count = 0
    def_count = 0
    guitu_count = 0
    wall4_seams: list[tuple[int, int]] = []
    sublemma_count = 0

    while idx < n:
        idx = skip_ws(text, idx)
        if idx >= n:
            break

        if text.startswith("辞曰", idx):
            after = skip_ws(text, idx + 2)
            _, idx = skip_quoted(text, after, fname)
            if idx < n and text[idx] == "。":
                idx += 1
            continue

        if text.startswith("立运曰", idx):
            hdr_start = idx + 3
            colon = text.find("：", hdr_start)
            require(colon != -1, f"{fname}: 立运曰 missing '：'")
            header = text[hdr_start:colon].strip()
            exec_name = header.split("，", 1)[0].strip()
            require(exec_name != "", f"{fname}: empty 立运曰 name")
            exec_names.append(exec_name)
            _, idx = skip_exec_body_dfa(text, colon + 1, fname, exec_name)
            continue

        if text.startswith("立律曰", idx):
            name_start = idx + 3
            colon = text.find("：", name_start)
            require(colon != -1, f"{fname}: 立律曰 missing '：'")
            thm_name = text[name_start:colon].strip()
            require(thm_name != "", f"{fname}: empty 立律曰 name")
            require(thm_name not in theorem_names, f"{fname}: duplicate 立律曰 name {thm_name!r}")
            theorem_names.append(thm_name)

            period = text.find("。", colon + 1)
            require(period != -1, f"{fname} ({thm_name}): 立律曰 goal missing '。'")
            goal_clause = text[colon + 1 : period].strip()
            require(goal_clause != "", f"{fname} ({thm_name}): empty goal proposition")

            after_goal = skip_ws(text, period + 1)
            require(
                text.startswith("证：", after_goal),
                f"{fname} ({thm_name}): 立律曰 must be followed immediately by '证：…毕。'",
            )
            proof_body, idx = skip_proof_body_dfa(text, after_goal + 2, fname, thm_name)
            require(proof_body.strip() != "", f"{fname} ({thm_name}): empty proof body")
            require(
                any(m in proof_body for m in PROOF_IDIOM_MARKERS),
                f"{fname} ({thm_name}): proof body lacks classical Wen 4.0 proof idiom",
            )
            sublemma_count += proof_body.count("先证")
            continue

        # General top-level sentence (handles `立型曰` semicolons and `; 立…` chained declarations)
        sent_start = idx
        is_adt = text.startswith("立型曰", idx)
        cur = idx
        ended = False
        while cur < n:
            ch = text[cur]
            if ch in ("「", "『"):
                _, cur = skip_quoted(text, cur, fname)
                continue
            if ch == "。":
                sent = text[sent_start:cur].strip()
                idx = cur + 1
                ended = True
                break
            if ch == "；" and not is_adt:
                look = skip_ws(text, cur + 1)
                if any(text.startswith(h, look) for h in VALID_TOP_HEADS):
                    sent = text[sent_start:cur].strip()
                    idx = look
                    ended = True
                    break
            cur += 1
        require(ended, f"{fname}: unterminated top-level declaration starting near offset {sent_start}")
        require(
            any(sent.startswith(h) for h in VALID_TOP_HEADS),
            f"{fname}: unrecognized top-level declaration head: {sent[:24]!r}",
        )

        if sent.startswith(("立通域曰", "立定域曰", "立型曰")):
            carrier_count += 1
        elif sent.startswith(("立映曰", "立境曰", "立定曰")):
            def_count += 1
        elif sent.startswith("归图曰"):
            require(
                "寄宿主" in sent and "验于" in sent,
                f"{fname}: 归图曰 must explicitly declare 寄宿主 and 验于: {sent}",
            )
            guitu_count += 1
        elif sent.startswith("愿曰"):
            require(
                "隶愿" in sent and "独不推义" in sent,
                f"{fname}: 愿曰 must declare 隶愿，独不推义: {sent}",
            )
        elif sent.startswith("处上格理"):
            require("，述下格理" in sent and "曰" in sent, f"{fname}: malformed Wall-4 header: {sent}")
            upper_part, rem = sent[len("处上格理") :].split("，述下格理", 1)
            lower_part, _ = rem.split("曰", 1)
            meta_rank = parse_chinese_nat(upper_part)
            obj_rank = parse_chinese_nat(lower_part)
            require(
                obj_rank < meta_rank,
                f"{fname}: Wall-4 strict stratification violated ({obj_rank} >= {meta_rank})",
            )
            wall4_seams.append((meta_rank, obj_rank))

    require(len(theorem_names) >= 5, f"{fname}: expected theorem declarations (>=5), got {len(theorem_names)}")

    if is_meta:
        require(
            len(wall4_seams) >= 1,
            f"{fname}: wen4-meta module must declare Wall-4 stratification '处上格理二，述下格理一曰「…」'",
        )
        require(
            any(m == 2 and v == 1 for m, v in wall4_seams),
            f"{fname}: wen4-meta module must lift upper 理二 over lower 理一",
        )

    return {
        "file": fname,
        "lines": len(text.splitlines()),
        "chars": len(text),
        "declarations": len(theorem_names),
        "sublemmas": sublemma_count,
        "defs": def_count,
        "carriers": carrier_count,
        "execs": len(exec_names),
        "guitu": guitu_count,
        "xihua": xihua_count,
        "wall4_seams": wall4_seams,
    }


def main() -> int:
    li_dir = Path(__file__).resolve().parent
    archive_dir = li_dir.parent
    wen_dir = archive_dir.parent.parent
    meta_dir = archive_dir / "wen4-meta"
    seed_spec_dir = archive_dir / "wen4-seed-spec"
    spec_dir = wen_dir / "spec"

    canon = json.loads((spec_dir / "wen4_canon_05.json").read_text(encoding="utf-8"))
    grammar = json.loads((spec_dir / "wen4_grammar_v1.json").read_text(encoding="utf-8"))
    require(canon.get("canon_version") == "05-wen4-first-principles", "canon_version mismatch")
    require(grammar.get("grammar_version") == "wen4_grammar_v1", "grammar_version mismatch")

    actual_li = sorted(p.name for p in li_dir.glob("*.wen4"))
    actual_meta = sorted(p.name for p in meta_dir.glob("*.wen4"))
    actual_seed_spec = sorted(p.name for p in seed_spec_dir.glob("*.wen4"))
    require(actual_li == sorted(EXPECTED_WEN4_LI), f"wen4-li file mismatch: {actual_li}")
    require(actual_meta == sorted(EXPECTED_WEN4_META), f"wen4-meta file mismatch: {actual_meta}")
    require(
        actual_seed_spec == sorted(EXPECTED_WEN4_SEED_SPEC),
        f"wen4-seed-spec file mismatch: {actual_seed_spec}",
    )

    # Also verify this verifier script itself contains zero host paths
    self_text = Path(__file__).read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in self_text, f"Host path {bad!r} leaked in verify_wen4_port.py")

    results = []
    for name in EXPECTED_WEN4_LI:
        results.append(segment_and_audit_file(li_dir / name, False, grammar))
    for name in EXPECTED_WEN4_META:
        results.append(segment_and_audit_file(meta_dir / name, True, grammar))
    for name in EXPECTED_WEN4_SEED_SPEC:
        results.append(segment_and_audit_file(seed_spec_dir / name, False, grammar))

    total_lines = sum(r["lines"] for r in results)
    total_chars = sum(r["chars"] for r in results)
    total_declarations = sum(r["declarations"] for r in results)
    total_sublemmas = sum(r["sublemmas"] for r in results)
    total_defs = sum(r["defs"] for r in results)
    total_carriers = sum(r["carriers"] for r in results)
    total_execs = sum(r["execs"] for r in results)
    total_xihua = sum(r["xihua"] for r in results)

    print("Wen 4.0 M3 15-Module Port Static Gate Report")
    print("=" * 84)
    for r in results:
        seams = ",".join(f"理{m}>理{v}" for m, v in r["wall4_seams"]) if r["wall4_seams"] else "-"
        print(
            f"  [OK] {r['file']:<28} | lines={r['lines']:>3} | declared={r['declarations']:>2} "
            f"(sub={r['sublemmas']:>2}) | def={r['defs']:>2} | car={r['carriers']:>2} | wall4={seams}"
        )
    print("=" * 84)
    print(
        "[PASS] verify_wen4_port.py | files=15 (6 wen4-li + 6 wen4-meta + 3 wen4-seed-spec) | "
        f"lines={total_lines} chars={total_chars} | "
        f"theorem_declarations={total_declarations} (sublemmas={total_sublemmas}) | "
        f"defs={total_defs} carriers={total_carriers} execs={total_execs} | "
        f"0 Western/brackets/ASCII | 0 retired tokens (DECL-05 '细化'={total_xihua}) | "
        "0 fixed-bit leftovers | 0 host paths | 6/6 Wall-4 理二>理一 PASS"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except PortVerificationError as exc:
        print(f"[FAIL] verify_wen4_port.py: {exc}", file=sys.stderr)
        sys.exit(1)
