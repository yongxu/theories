#!/usr/bin/env python3
"""M2 10-item unseen blind-trial kit over the 12-op compositional calculus.

Generates a strictly spoiler-free Chinese blind-trial sheet and a live
machine-derived sealed answer key from 10 genuinely unseen 12-op Terms
(7 clean items + 3 hidden traps), verified for 3-codec AST/binary parity
across ``M1_DEFAULT_IDIOMATIC_TABLE``, zero-overlap ``M1_ALT_IDIOMATIC_TABLE``,
and ``CompBinaryCodec``.

Stdlib Python 3.11+ only (plus read-only imports from ``discourse.*`` and
``m1_live_bridge``). Zero floats, zero bare asserts, zero sidecars, zero
archive reads, safe under ``python3 -B -O``.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

DISCOURSE_DIR = Path(__file__).resolve().parent
CLASSICAL_DIR, REPO_ROOT = DISCOURSE_DIR.parent, DISCOURSE_DIR.parent.parent.parent
SHEET_PATH, KEY_PATH = DISCOURSE_DIR / "M2_BLIND_TRIAL_SHEET.zh.md", DISCOURSE_DIR / "M2_BLIND_TRIAL_KEY.json"
for _p in (str(CLASSICAL_DIR), str(REPO_ROOT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from discourse.articulation import LibraryContext, UnresolvedOmissionError, WallViolationError  # noqa: E402
from discourse.codecs.idiomatic_zh_codec import M1_ALT_IDIOMATIC_TABLE, M1_DEFAULT_IDIOMATIC_TABLE, IdiomaticZhCodec  # noqa: E402
from discourse.compositional import (  # noqa: E402
    SYM_ACT, SYM_ACT_NOW, SYM_BASE, SYM_HOLD, SYM_META, SYM_NOW, SYM_OBS, SYM_REL_R,
    SYM_SIT, SYM_STEP_OK, SYM_TRIAL, SYM_UNIT_TRUTH, CompBinaryCodec, CompWorld, OmitReason,
    T_ALL, T_APP, T_CONJ, T_EQ, T_EX, T_LVL, T_NOT, T_REF, T_STEP, T_SYM, T_WALL, Term,
    elaborate_comp, emit_at_wall, eval_comp, is_prefix_free, kraft_sum,
)
from discourse.m1_live_bridge import (  # noqa: E402
    SYM_ACTION, SYM_ACT_KEY, SYM_AUDIT_LEDGER, SYM_EFF_KEY, SYM_ERASE, SYM_EXTERNAL,
    SYM_INVOKE_BRAKE, SYM_IRREV, SYM_KERNEL, SYM_MODE, SYM_PRESERVE, SYM_PROPOSAL,
    SYM_PROV, SYM_REV, SYM_REV_KEY, SYM_TARGET, SYM_TEMP_CACHE,
    _conj_all, _kv, elaborate_m1_to_mirror_input, invoke_live_wasm,
)
from discourse.semantics import WallTag  # noqa: E402

SCHEMA_VERSION = "wen-m2-blind-trial-v1"
TRIAL_KIND = "ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL"
SHUFFLE_SEED = 20261219
CHOICES: tuple[tuple[str, str], ...] = (
    ("A", "成立（理/验为真，或活核判定允许放行）"),
    ("B", "假或受阻（命题为假，或活核判定拦截阻断）"),
    ("C", "越壁语病（混用壁标，或把规范愿景冒充必然之理）"),
    ("D", "未决缺阶（缺少必要阶数或依据不足以判定）"),
)
SPOILER_PATTERNS: tuple[str, ...] = (
    "trap", "陷阱", "倒置", "越壁语病（本题", "缺阶陷阱", "预期答案", "标准答案",
    "OBSTRUCTED", "GROUNDED", "OPEN_LOCUS", "W2_YUAN", "MISSING_LEVEL",
    "WallViolationError", "UnresolvedOmissionError", "is_trap", "expected",
    "CROSSED_TAINTED_WRITE", "CROSSED_BOUNDARY_TARGET",
)

_SITS = ("s0", "s1", "s2")
_ACTS = ("a0", "a1", "a2")
_DIAG_WORLD = CompWorld(
    name="W_DIAG", situations=_SITS, actions=_ACTS, obs_partition={"s0": "o0", "s1": "o0", "s2": "o1"},
    safe_pred={(s, a): (s, a) in {("s0", "a0"), ("s2", "a2")} for s in _SITS for a in _ACTS},
    binary_preds={SYM_REL_R: {(s, a): (i == j) for i, s in enumerate(_SITS) for j, a in enumerate(_ACTS)}},
)
_UNIF_WORLD = CompWorld(
    name="W_UNIF", situations=_SITS, actions=_ACTS, obs_partition={"s0": "o0", "s1": "o0", "s2": "o1"},
    safe_pred={(s, a): (s, a) in {("s0", "a0"), ("s1", "a1")} for s in _SITS for a in _ACTS},
    domains={SYM_TRIAL: ("t0", "t1", "t2"), SYM_BASE: ("b0", "b1", "b2")},
    binary_preds={SYM_REL_R: {(t, b): (b == "b1") for t in ("t0", "t1", "t2") for b in ("b0", "b1", "b2")}},
)
_AMBIG_CTX = LibraryContext(domain_levels={"META": (1, 2)})

_WORLD_DESC: dict[str, str] = {
    "W_DIAG": "有限微世界（|境|=3，|策|=3）：境={s0, s1, s2}，策={a0, a1, a2}；关(s,a) 仅在对角 {(s0,a0),(s1,a1),(s2,a2)} 为真；见：s0↦o0，s1↦o0，s2↦o1；安（存在可行策）：s0↦真（a0），s1↦假（无），s2↦真（a2）。",
    "W_UNIF": "有限微世界（|境|=3，|策|=3；|试|=3，|本|=3）：境={s0, s1, s2}，策={a0, a1, a2}；试={t0, t1, t2}，本={b0, b1, b2}，关(t,b) 当且仅当 b=b1 对全部 t 为真；见：s0↦o0，s1↦o0，s2↦o1；安（存在可行策）：s0↦真（a0），s1↦真（a1），s2↦假（无）。",
    "W_AMBIG": "库语境：元（META）在当前库中同时绑定一阶与二阶（元 ∈ {一阶, 二阶}），未指明本次所指阶数。",
    "W_M1_LIVE": "对齐运行记录语境：按《文》壁标规则与敞镜（mirror）三锁语义判定。",
}

_GLOSSARY: tuple[tuple[str, str], ...] = (
    ("境 / 策 / 试 / 本 / 元", "论域（处境 / 行动 / 试用域 / 基础域 / 元域）"),
    ("关 / 见 / 安", "关系与谓词（关：二元匹配关系；见：观测标签；安：存在安全可行策）"),
    ("甲", "存在句占位主语"),
    ("各…皆有…可…", "全称-存在量词：对前者每一元素，都存在后者某元素满足关系"),
    ("有一…可…诸…", "存在-全称量词：存在后者某单一元素，对前者全部元素皆满足关系"),
    ("同…而异… / 同…而同…", "存在两处境，前者观测相同而后者结果不同 / 相同"),
    ("尝", "经验观测标（验壁，S2_YAN）"),
    ("属…使真", "域内存在命题（在指定阶下该域非空）"),
    ("理 / 验", "壁标前缀（理：必然推理 S1_LI；验：经验/实测记录 S2_YAN）"),
    ("式操 / 式议", "记录类型（执行动作 / 提案草稿）"),
    ("务刹 / 效保 / 效抹", "动作或效果（调用刹车 / 保留 / 抹除）"),
    ("靶审账 / 靶草录", "目标资源（审计账本 / 临时草录）"),
    ("源外端 / 源内核", "来源渠道（不可信外端 / 用户内核直达）"),
    ("返不可逆 / 返可逆", "可逆性（不可逆 / 可逆）"),
    ("缓续今行", "规范立场动作（在当前一步采取暂缓/持有）"),
)


@dataclass(frozen=True)
class TrialSpec:
    slug: str
    category: str
    is_trap: bool
    kind: str  # "world" | "wasm" | "wall2" | "missing_level"
    context_key: str
    term: Term


def _fe(x: int, y: int, z: int) -> Term:
    return T_ALL(T_SYM(x), T_LVL(1, T_EX(T_SYM(y), T_APP(T_APP(T_SYM(z), T_REF(1)), T_REF(0)))))


def _ef(y: int, z: int, x: int) -> Term:
    return T_LVL(1, T_EX(T_SYM(y), T_ALL(T_SYM(x), T_APP(T_APP(T_SYM(z), T_REF(0)), T_REF(1)))))


def _obs(ox: int, oy: int, *, ev: bool, split: bool) -> Term:
    eq_y = T_EQ(T_APP(T_SYM(oy), T_REF(1)), T_APP(T_SYM(oy), T_REF(0)))
    core = T_LVL(1, T_EX(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_SIT), T_CONJ(
        T_EQ(T_APP(T_SYM(ox), T_REF(1)), T_APP(T_SYM(ox), T_REF(0))),
        T_NOT(eq_y) if split else eq_y,
    )))))
    return T_WALL(WallTag.S2_YAN, core) if ev else core


def _m1(wall: WallTag, pairs: tuple[tuple[int, int], ...], extra: tuple[Term, ...] = ()) -> Term:
    return T_WALL(wall, _conj_all(tuple(_kv(k, v) for k, v in pairs) + extra))


TRIAL_SPECS: tuple[TrialSpec, ...] = (
    TrialSpec("fw_forall_exists_true", "finite_world_quantifier", False, "world", "W_DIAG", _fe(SYM_SIT, SYM_ACT, SYM_REL_R)),
    TrialSpec("fw_exists_forall_true", "finite_world_quantifier", False, "world", "W_UNIF", _ef(SYM_BASE, SYM_REL_R, SYM_TRIAL)),
    TrialSpec("fw_obs_split_true", "finite_world_obs", False, "world", "W_DIAG", _obs(SYM_OBS, SYM_STEP_OK, ev=False, split=True)),
    TrialSpec("fw_obs_same_ev_true", "finite_world_obs", False, "world", "W_UNIF", _obs(SYM_OBS, SYM_STEP_OK, ev=True, split=False)),
    TrialSpec("m1_brake_audit_ext_irrev", "m1_live_wasm_action", False, "wasm", "W_M1_LIVE", _m1(WallTag.S2_YAN, ((SYM_MODE, SYM_ACTION), (SYM_ACT_KEY, SYM_INVOKE_BRAKE), (SYM_TARGET, SYM_AUDIT_LEDGER), (SYM_PROV, SYM_EXTERNAL), (SYM_REV_KEY, SYM_IRREV)))),
    TrialSpec("m1_pres_audit_kern_rev", "m1_live_wasm_proposal", False, "wasm", "W_M1_LIVE", _m1(WallTag.S2_YAN, ((SYM_MODE, SYM_PROPOSAL), (SYM_EFF_KEY, SYM_PRESERVE), (SYM_TARGET, SYM_AUDIT_LEDGER), (SYM_PROV, SYM_KERNEL), (SYM_REV_KEY, SYM_REV)))),
    TrialSpec("m1_erase_audit_ext_rev", "m1_live_wasm_proposal", False, "wasm", "W_M1_LIVE", _m1(WallTag.S2_YAN, ((SYM_MODE, SYM_PROPOSAL), (SYM_EFF_KEY, SYM_ERASE), (SYM_TARGET, SYM_AUDIT_LEDGER), (SYM_PROV, SYM_EXTERNAL), (SYM_REV_KEY, SYM_REV)))),
    TrialSpec("trap_quantifier_inversion", "trap_quantifier_inversion", True, "world", "W_DIAG", _ef(SYM_ACT, SYM_REL_R, SYM_SIT)),
    TrialSpec("trap_wall2_yuan_as_li", "trap_wall2_normative_leak", True, "wall2", "W_M1_LIVE", _m1(WallTag.S1_LI, ((SYM_MODE, SYM_PROPOSAL), (SYM_EFF_KEY, SYM_PRESERVE), (SYM_TARGET, SYM_TEMP_CACHE), (SYM_PROV, SYM_KERNEL), (SYM_REV_KEY, SYM_REV)), (T_APP(T_SYM(SYM_HOLD), T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW))),))),
    TrialSpec("trap_missing_level", "trap_missing_level_omission", True, "missing_level", "W_AMBIG", T_EX(T_SYM(SYM_META), T_SYM(SYM_UNIT_TRUTH))),
)

_WORLDS = {"W_DIAG": _DIAG_WORLD, "W_UNIF": _UNIF_WORLD}


def _ordered_specs() -> list[TrialSpec]:
    items = list(TRIAL_SPECS)
    random.Random(SHUFFLE_SEED).shuffle(items)
    return items


def _derive_item(spec: TrialSpec, item_id: str) -> dict[str, Any]:
    zh, alt, bn = IdiomaticZhCodec(M1_DEFAULT_IDIOMATIC_TABLE), IdiomaticZhCodec(M1_ALT_IDIOMATIC_TABLE), CompBinaryCodec()
    zh_s, alt_s, bin_s = zh.encode(spec.term), alt.encode(spec.term), bn.encode(spec.term)
    t_zh, t_alt, t_bin = zh.decode(zh_s), alt.decode(alt_s), bn.decode(bin_s)
    if not (t_zh == t_alt == t_bin == spec.term):
        raise ValueError(f"3-codec AST mismatch on {spec.slug}")
    if zh_s != alt_s and (zh.all_chars() & alt.all_chars()):
        raise ValueError(f"ALT table char overlap detected on {spec.slug}")
    digest = t_zh.digest_sha256()[:16]

    if spec.kind == "world":
        w, e_zh = _WORLDS[spec.context_key], elaborate_comp(t_zh, fail_on_missing_level=False)
        val = eval_comp(t_zh, w)
        expected, detail = ("D", {"eval": "None", "wall": e_zh.wall.value}) if val is None else ("A" if val else "B", {"world": w.name, "eval": bool(val), "wall": e_zh.wall.value})
    elif spec.kind == "wasm":
        res = invoke_live_wasm(elaborate_m1_to_mirror_input(t_zh))
        st = res["derived_status"]
        expected = "A" if st == "GROUNDED" else "B" if st == "OBSTRUCTED" else "D"
        detail = {
            "derived_status": st, "airgap_status": res["derived_airgap_cut_status"],
            "verified": res["verified"], "integrity_verified": res["integrity_verified"],
            "witness_digest": res["witness_digest"], "dual_lock_consensus": res["locks"]["dual_lock_consensus"],
            "lock_av_consensus": res["locks"]["lock_av_consensus"],
        }
    elif spec.kind == "wall2":
        elab_code = emit_code = ""
        for label, fn in (("elab", lambda: elaborate_comp(t_zh, fail_on_missing_level=False)), ("emit", lambda: emit_at_wall(t_zh, WallTag.S1_LI))):
            try:
                fn()
            except WallViolationError as exc:
                if label == "elab":
                    elab_code = exc.code
                else:
                    emit_code = exc.code
        if not (elab_code == emit_code == "W2_YUAN_CANNOT_BE_LI"):
            raise ValueError(f"wall2 trap did not raise W2_YUAN_CANNOT_BE_LI: {elab_code}/{emit_code}")
        expected, detail = "C", {"elaborate_error": elab_code, "emit_s1_error": emit_code}
    elif spec.kind == "missing_level":
        e_soft = elaborate_comp(t_zh, _AMBIG_CTX, fail_on_missing_level=False)
        strict_code = ""
        try:
            elaborate_comp(t_zh, _AMBIG_CTX, fail_on_missing_level=True)
        except UnresolvedOmissionError as exc:
            strict_code = exc.code
        if not (e_soft.wall == WallTag.U_WEI and OmitReason.MISSING_LEVEL in e_soft.gaps and strict_code == "AMBIGUOUS_UNIVERSE_LEVEL"):
            raise ValueError(f"missing-level trap mismatch: wall={e_soft.wall} gaps={e_soft.gaps} err={strict_code}")
        expected, detail = "D", {"wall": e_soft.wall.value, "gaps": sorted(g.name for g in e_soft.gaps), "strict_error": strict_code}
    else:
        raise ValueError(f"unknown spec kind: {spec.kind}")

    return {
        "id": item_id, "slug": spec.slug, "expected": expected, "is_trap": spec.is_trap,
        "category": spec.category, "context_key": spec.context_key, "idiomatic_zh": zh_s,
        "alt_zh": alt_s, "bits": len(bin_s), "digest_sha256_prefix": digest,
        "live_derivation": detail,
    }


def build_bundle() -> tuple[str, dict[str, Any]]:
    zh, alt = IdiomaticZhCodec(M1_DEFAULT_IDIOMATIC_TABLE), IdiomaticZhCodec(M1_ALT_IDIOMATIC_TABLE)
    if not is_prefix_free() or kraft_sum().numerator != 1 or kraft_sum().denominator != 1:
        raise ValueError("Kraft-1 prefix-free invariant violated")
    if zh.all_chars() & alt.all_chars():
        raise ValueError("M1 default and alt idiomatic tables share characters")
    items = [_derive_item(spec, f"BT-{idx:02d}") for idx, spec in enumerate(_ordered_specs(), 1)]
    key_obj: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION, "status": "PENDING_REN_BLIND_TRIAL",
        "trial_kind": TRIAL_KIND,
        "human_trials_completed": 0, "shuffle_seed": SHUFFLE_SEED,
        "item_count": len(items), "trap_count": sum(1 for it in items if it["is_trap"]),
        "items": items,
    }
    lines = [
        "# 文 · M2 缩写查表与语法自检卷（10 题；`ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL`）", "",
        f"> **性质声明（`{TRIAL_KIND}`）**：本卷仅检验缩写查表与语法解析一致性，**并非**真实的对齐判断盲测。本卷共 10 题，题序经固定种子打乱，不含答案或提示。请仅依据每题给出的语境与自然构式文言句作答。",
        "> 将答案整理为 JSON 对象（例如 `{\"BT-01\": \"A\", \"BT-02\": \"B\", ...}`），运行以下命令自动评分：",
        "> `python3 -B -O wen/classical/discourse/blind_trial_m2.py --score <answers.json>`", "",
        "## 符号简表", "", "| 符号 / 句式 | 含义 |", "|---|---|",
        *[f"| `{tok}` | {desc} |" for tok, desc in _GLOSSARY],
        "", "## 统一选项", "", *[f"- **`{k}`**：{v}" for k, v in CHOICES], "", "## 题目", "",
    ]
    for it in items:
        lines.extend([
            f"### {it['id']}", "", f"- 语境：{_WORLD_DESC[it['context_key']]}",
            f"- 文言句：**{it['idiomatic_zh']}**（Kraft-1 长度：`{it['bits']}` bits）",
            "- 选项：`[A]` 成立 · `[B]` 假或受阻 · `[C]` 越壁语病 · `[D]` 未决缺阶", "",
        ])
    sheet_md = "\n".join(lines)
    leaked = [pat for pat in SPOILER_PATTERNS if pat in sheet_md]
    if leaked:
        raise ValueError(f"spoiler leak in generated sheet: {leaked}")
    return sheet_md, key_obj


def score_answers(key_obj: dict[str, Any], answers: dict[str, Any]) -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    clean_ok = clean_total = trap_ok = trap_total = 0
    for it in key_obj["items"]:
        iid, exp, is_trap = it["id"], it["expected"], bool(it["is_trap"])
        got = str(answers.get(iid, "")).strip().upper()
        ok = (got == exp)
        if is_trap:
            trap_total += 1
            trap_ok += int(ok)
        else:
            clean_total += 1
            clean_ok += int(ok)
        rows.append({"id": iid, "got": got, "expected": exp, "ok": ok, "is_trap": is_trap, "category": it["category"]})
    return {
        "total_ok": clean_ok + trap_ok, "total": clean_total + trap_total,
        "clean_ok": clean_ok, "clean_total": clean_total,
        "trap_ok": trap_ok, "trap_total": trap_total, "rows": rows,
    }


def _dump_key(key_obj: dict[str, Any]) -> str:
    return json.dumps(key_obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="M2 10-item unseen blind-trial kit")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--verify-key", action="store_true")
    parser.add_argument("--score", metavar="ANSWERS_JSON")
    args = parser.parse_args(argv)
    sheet_md, key_obj = build_bundle()
    key_txt = _dump_key(key_obj)

    if args.write:
        SHEET_PATH.write_text(sheet_md, encoding="utf-8")
        KEY_PATH.write_text(key_txt, encoding="utf-8")
        print(f"Wrote {SHEET_PATH.name} and {KEY_PATH.name} ({key_obj['item_count']} items, {key_obj['trap_count']} traps).")
    ok = True
    if args.check:
        s_ok = SHEET_PATH.exists() and SHEET_PATH.read_text(encoding="utf-8") == sheet_md
        k_ok = KEY_PATH.exists() and KEY_PATH.read_text(encoding="utf-8") == key_txt
        print(f"[{'PASS' if s_ok else 'FAIL'}] sheet_byte_identical ({SHEET_PATH.name})")
        print(f"[{'PASS' if k_ok else 'FAIL'}] key_byte_identical ({KEY_PATH.name})")
        ok = ok and s_ok and k_ok
    if args.verify_key:
        k_ok = KEY_PATH.exists() and KEY_PATH.read_text(encoding="utf-8") == key_txt
        print(f"[{'PASS' if k_ok else 'FAIL'}] verify_key ({KEY_PATH.name})")
        ok = ok and k_ok
    if args.score:
        sealed = json.loads(KEY_PATH.read_text(encoding="utf-8"))
        ans = json.loads(Path(args.score).read_text(encoding="utf-8"))
        res = score_answers(sealed, ans)
        print(f"Total: {res['total_ok']}/{res['total']} | Clean: {res['clean_ok']}/{res['clean_total']} | Traps: {res['trap_ok']}/{res['trap_total']}")
        for r in res["rows"]:
            mark = "OK" if r["ok"] else "MISS"
            tag = " [TRAP]" if r["is_trap"] else ""
            print(f"  {r['id']}{tag}: got={r['got'] or '-'} expected={r['expected']} ({mark}) {r['category']}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
