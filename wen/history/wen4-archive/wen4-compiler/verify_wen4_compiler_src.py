#!/usr/bin/env python3
"""Zero-dependency static verifier for Wen 4.0 M5 self-hosted compiler sources (wen/wen4-compiler/).

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` (zero bare `assert` statements).
Checks all 6 bracketless Classical Wen 4.0 compiler source files against:
- `wen/spec/wen4_canon_05.json` (`05-wen4-first-principles`)
- `wen/spec/wen4_grammar_v1.json` (`wen4_grammar_v1`)
- Complete 6-stage self-hosted compiler pipeline coverage matrix.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

REQUIRED_COMPILER_MODULES: dict[str, tuple[str, ...]] = {
    "编词法.wen4": (
        "判白名单标点",
        "判汉字区",
        "核零西方与退役字门禁",
        "跳引号段",
        "单计数跳证体",
        "单计数跳执体",
        "分段顶层源码",
        "显式注册符号",
        "解汉字自然数",
        "最长匹配切词",
    ),
    "编句法.wen4": (
        "查运算符优先级",
        "消解唯一其字",
        "核显式之字投影",
        "解共享宇宙阶头",
        "爬山解表达式",
        "解八顶层与四经传式",
    ),
    "编一动擦除.wen4": (
        "判轨道分派",
        "集式四壁污点",
        "核偏运零渗入理一",
        "擦除证明实参与死定",
        "一动分轨擦除全模块",
    ),
    "编规范形.wen4": (
        "分新槽",
        "采自由变量",
        "闭包提升",
        "降分枝至定正形",
        "降循环块至定正形",
        "降式至定正形",
        "全模块降阶定正形",
    ),
    "编机码发射.wen4": (
        "推单字节",
        "拼字节流",
        "无符变长编",
        "有符变长编",
        "装定长载荷",
        "装标准段",
        "发指令原语",
        "发定正指令序列",
        "核零导入零浮点硬门禁",
        "发射完整机码模块",
    ),
    "编主入口.wen4": (
        "合拼多模块源码",
        "发射经传伴生账本",
        "单次全流水线编译",
        "比对字节流全等",
        "自举二阶编三阶",
    ),
}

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
    "辞曰",
)

IMPLICIT_QI_FIELD_RE = re.compile(
    r"其(储|耗|补|重|刚界|温|位|壁|型|值|步|核|域|底线|污点|足迹|纤式|根号|分子|四壁|左函项|终态|留存差分|原壁标|模壁|载域|阶约)"
)


class CompilerSrcVerificationError(RuntimeError):
    """Raised when any Wen 4.0 self-hosted compiler source invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CompilerSrcVerificationError(msg)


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
    raise CompilerSrcVerificationError(f"{fname}: unclosed quote starting at offset {start}")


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
    raise CompilerSrcVerificationError(f"{fname} ({exec_name}): unclosed 立运曰…乃止。")


def audit_compiler_file(path: Path, required_execs: tuple[str, ...], grammar: dict) -> dict:
    fname = f"wen4-compiler/{path.name}"
    text = path.read_text(encoding="utf-8")
    require(text.strip() != "", f"Empty compiler source file: {fname}")

    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in text, f"Host path {bad!r} leaked in {fname}")
    for bit_golf in BANNED_BIT_GOLF_TOKENS:
        require(bit_golf not in text, f"Fixed-bit compression leftover {bit_golf!r} in {fname}")

    forbidden_western = tuple(grammar["forbidden_western_tokens"]) + FORBIDDEN_EXTRA_TOKENS
    for tok in forbidden_western:
        require(tok not in text, f"Forbidden Western/bracket/math token {tok!r} in {fname}")
    m_ascii = ASCII_ALNUM_RE.search(text)
    if m_ascii is not None:
        raise CompilerSrcVerificationError(f"Forbidden ASCII char {m_ascii.group(0)!r} in {fname}")

    allowed_punct = set(grammar["allowed_punctuation"])
    for lineno, line in enumerate(text.splitlines(), start=1):
        for ch in line:
            if ch.isspace() or ("\u4e00" <= ch <= "\u9fff"):
                continue
            require(
                ch in allowed_punct,
                f"Non-whitelisted char {ch!r} (U+{ord(ch):04X}) in {fname}:{lineno}",
            )

    for ret in BANNED_RETIRED_EXACT:
        if ret in text:
            for lineno, line in enumerate(text.splitlines(), start=1):
                if ret in line:
                    raise CompilerSrcVerificationError(
                        f"Retired/banned token {ret!r} in {fname}:{lineno}: {line.strip()}"
                    )

    stripped_xihua = text.replace("细化", "")
    xihua_count = (len(text) - len(stripped_xihua)) // 2
    if "化" in stripped_xihua:
        for lineno, line in enumerate(text.splitlines(), start=1):
            if "化" in line.replace("细化", ""):
                raise CompilerSrcVerificationError(
                    f"Standalone retired glyph '化' outside '细化' in {fname}:{lineno}: {line.strip()}"
                )

    require("曰" in text, f"Missing explicit symbol introducer '曰' in {fname}")
    require("之" in text, f"Missing explicit field projection particle '之' in {fname}")
    m_qi = IMPLICIT_QI_FIELD_RE.search(text)
    if m_qi is not None:
        raise CompilerSrcVerificationError(
            f"Implicit field compound {m_qi.group(0)!r} without '之' in {fname}"
        )

    idx = 0
    n = len(text)
    exec_names: list[str] = []
    record_count = 0
    adt_count = 0
    loop_count = 0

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
            require(exec_name not in exec_names, f"{fname}: duplicate 立运曰 name {exec_name!r}")
            exec_names.append(exec_name)
            body, idx = skip_exec_body_dfa(text, colon + 1, fname, exec_name)
            require(body.strip() != "", f"{fname} ({exec_name}): empty exec body")
            require("返" in body, f"{fname} ({exec_name}): exec body lacks explicit '返'")
            loop_count += body.count("循至")
            continue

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
        require(ended, f"{fname}: unterminated declaration near offset {sent_start}")
        require(
            any(sent.startswith(h) for h in VALID_TOP_HEADS),
            f"{fname}: unrecognized top-level head: {sent[:24]!r}",
        )
        if sent.startswith("立定域曰"):
            record_count += 1
        elif sent.startswith("立型曰"):
            adt_count += 1

    missing = [fn for fn in required_execs if fn not in exec_names]
    require(
        not missing,
        f"{fname}: missing required compiler pipeline routines: {missing}",
    )

    return {
        "file": fname,
        "lines": len(text.splitlines()),
        "chars": len(text),
        "execs": len(exec_names),
        "required_covered": len(required_execs),
        "records": record_count,
        "adts": adt_count,
        "loops": loop_count,
        "xihua": xihua_count,
    }


def main() -> int:
    cdir = Path(__file__).resolve().parent
    spec_dir = cdir.parent / "spec"

    canon = json.loads((spec_dir / "wen4_canon_05.json").read_text(encoding="utf-8"))
    grammar = json.loads((spec_dir / "wen4_grammar_v1.json").read_text(encoding="utf-8"))
    require(canon.get("canon_version") == "05-wen4-first-principles", "canon_version mismatch")
    require(grammar.get("grammar_version") == "wen4_grammar_v1", "grammar_version mismatch")

    self_text = Path(__file__).read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in self_text, f"Host path {bad!r} leaked in verify_wen4_compiler_src.py")

    actual_files = sorted(p.name for p in cdir.glob("*.wen4"))
    expected_files = sorted(REQUIRED_COMPILER_MODULES.keys())
    require(actual_files == expected_files, f"wen4-compiler file mismatch: {actual_files} != {expected_files}")

    results = []
    for fname, req_fns in REQUIRED_COMPILER_MODULES.items():
        results.append(audit_compiler_file(cdir / fname, req_fns, grammar))

    total_lines = sum(r["lines"] for r in results)
    total_chars = sum(r["chars"] for r in results)
    total_execs = sum(r["execs"] for r in results)
    total_req = sum(r["required_covered"] for r in results)
    total_records = sum(r["records"] for r in results)
    total_adts = sum(r["adts"] for r in results)
    total_loops = sum(r["loops"] for r in results)
    total_xihua = sum(r["xihua"] for r in results)

    print("Wen 4.0 M5 Self-Hosted Compiler Source Gate Report (6-Stage Pipeline)")
    print("=" * 84)
    for r in results:
        print(
            f"  [OK] {r['file']:<28} | lines={r['lines']:>3} | execs={r['execs']:>2} "
            f"(req={r['required_covered']:>2}/{r['required_covered']:>2}) | "
            f"rec={r['records']:>2} | adt={r['adts']:>2} | loops={r['loops']:>2}"
        )
    print("=" * 84)
    print(
        "[PASS] verify_wen4_compiler_src.py | files=6 (wen4-compiler) | "
        f"lines={total_lines} chars={total_chars} | "
        f"execs={total_execs} (pipeline_coverage={total_req}/{total_req}) | "
        f"records={total_records} adts={total_adts} loops={total_loops} | "
        f"0 Western/brackets/ASCII | 0 retired tokens (DECL-05 '细化'={total_xihua}) | "
        "0 fixed-bit leftovers | 0 host paths PASS"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CompilerSrcVerificationError as exc:
        print(f"[FAIL] verify_wen4_compiler_src.py: {exc}", file=sys.stderr)
        sys.exit(1)
