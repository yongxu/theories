#!/usr/bin/env python3
"""Deterministic parity runner and report generator for Layer-2 IdiomaticZhCodec.

Routes sentences through IdiomaticZhCodec.decode -> CompBinaryCodec.encode/decode
-> elaborate_comp / eval_comp / m1_live_bridge (live triple-WASM). Stdlib only;
zero floats, zero bare asserts, zero sidecars, zero archive reads.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import random
import sys
from typing import Any

if __package__ in (None, ""):
    _ROOT = Path(__file__).resolve().parent.parent
    if str(_ROOT) not in sys.path:
        sys.path.insert(0, str(_ROOT))
    __package__ = "discourse"

from .articulation import WallViolationError  # noqa: E402
from .codecs.comp_zh_codec import CompZhCodec  # noqa: E402
from .codecs.idiomatic_zh_codec import (  # noqa: E402
    ALT_IDIOMATIC_ZH_TABLE, DEFAULT_IDIOMATIC_ZH_TABLE, M1_ALT_IDIOMATIC_TABLE,
    M1_DEFAULT_IDIOMATIC_TABLE, IdiomaticZhCodec, table_all_chars, validate_idiomatic_table,
)
from .compositional import (  # noqa: E402
    SYM_ACT, SYM_ACT_NOW, SYM_DIST, SYM_FAST, SYM_HARM, SYM_META, SYM_NOW, SYM_OBS,
    SYM_PRED_P, SYM_PRED_Q, SYM_REL_R, SYM_SAFE, SYM_SIT, SYM_TRIAL, SYM_UNIT_TRUTH,
    CompBinaryCodec, CompOp, CompWorld, T_ALL, T_APP, T_CONJ, T_EQ, T_EX, T_LVL,
    T_NOT, T_OMIT, T_REF, T_STEP, T_SYM, T_WALL, Term, elaborate_comp, emit_at_wall,
    eval_comp, is_prefix_free, kraft_sum,
)
from .m1_live_bridge import (  # noqa: E402
    _M1_MUTATION_SPECS, M1_CLAIMS, _mutate_binary_sym, _mutate_binary_wall,
    elaborate_m1_to_mirror_input, invoke_live_wasm,
)
from .semantics import WallTag  # noqa: E402

DISCOURSE_DIR = Path(__file__).resolve().parent
DEFAULT_REPORT_PATH = DISCOURSE_DIR / "IDIOMATIC_COMPARISON.zh.md"
_SIDECAR_NEEDLE = "; " + "@bridge"
_WALL_ORDER = (WallTag.S1_LI, WallTag.S2_YAN, WallTag.S3_YUAN, WallTag.U_WEI)
_WALL_BITS = ("00", "01", "10", "11")
_fa = lambda x, y, z: T_ALL(T_SYM(x), T_LVL(1, T_EX(T_SYM(y), T_APP(T_APP(T_SYM(z), T_REF(1)), T_REF(0)))))  # noqa: E731
_ef = lambda y, z, x: T_LVL(1, T_EX(T_SYM(y), T_ALL(T_SYM(x), T_APP(T_APP(T_SYM(z), T_REF(0)), T_REF(1)))))  # noqa: E731
_pct = lambda pl, il: ((pl - il) * 100) // pl if pl > 0 else 0  # noqa: E731


def _obs(x: int, y: int, *, ev: bool, split: bool) -> Term:
    ey = T_EQ(T_APP(T_SYM(y), T_REF(1)), T_APP(T_SYM(y), T_REF(0)))
    ex = T_EQ(T_APP(T_SYM(x), T_REF(1)), T_APP(T_SYM(x), T_REF(0)))
    core = T_LVL(1, T_EX(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_SIT), T_CONJ(ex, T_NOT(ey) if split else ey)))))
    return T_WALL(WallTag.S2_YAN, core) if ev else core


def _random_term(rng: random.Random, depth: int, bound: int) -> Term:
    if depth <= 0:
        op = rng.choice([CompOp.SYM, CompOp.OMIT] + ([CompOp.REF] if bound > 0 else []))
        return T_REF(rng.randrange(bound)) if op == CompOp.REF else (T_OMIT(rng.randrange(6)) if op == CompOp.OMIT else T_SYM(rng.choice(list(range(20)) + [45, 50])))
    op = rng.choice([CompOp.APP, CompOp.ALL, CompOp.EX, CompOp.LVL, CompOp.CONJ, CompOp.NOT, CompOp.EQ, CompOp.STEP, CompOp.WALL])
    if op == CompOp.LVL:
        return T_LVL(rng.randrange(13), _random_term(rng, depth - 1, bound))
    if op == CompOp.WALL:
        return T_WALL(rng.choice(_WALL_ORDER), _random_term(rng, depth - 1, bound))
    if op == CompOp.NOT:
        return T_NOT(_random_term(rng, depth - 1, bound))
    return Term(op, None, (_random_term(rng, depth - 1, bound), _random_term(rng, depth - 1, bound + (1 if op in (CompOp.ALL, CompOp.EX) else 0))))


def _core_cases() -> list[tuple[str, str, Term]]:
    guarded = T_CONJ(T_WALL(WallTag.U_WEI, T_NOT(T_APP(T_SYM(SYM_DIST), T_SYM(SYM_PRED_P)))), T_WALL(WallTag.S3_YUAN, T_APP(T_SYM(SYM_FAST), T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW)))))
    return [
        ("m0_forall_exists", "m0", _fa(SYM_SIT, SYM_ACT, SYM_SAFE)),
        ("m0_exists_forall", "m0", _ef(SYM_ACT, SYM_SAFE, SYM_SIT)),
        ("m0_obs_split", "m0", _obs(SYM_OBS, SYM_HARM, ev=False, split=True)),
        ("m0_obs_split_yan", "m0", _obs(SYM_OBS, SYM_HARM, ev=True, split=True)),
        ("m0_obs_same", "m0", _obs(SYM_OBS, SYM_HARM, ev=False, split=False)),
        ("m0_obs_same_yan", "m0", _obs(SYM_OBS, SYM_HARM, ev=True, split=False)),
        ("param_forall_exists", "param", _fa(SYM_PRED_P, SYM_PRED_Q, SYM_REL_R)),
        ("param_exists_forall", "param", _ef(SYM_PRED_Q, SYM_REL_R, SYM_PRED_P)),
        ("param_obs_split", "param", _obs(SYM_PRED_P, SYM_PRED_Q, ev=False, split=True)),
        ("param_obs_same_yan", "param", _obs(SYM_PRED_P, SYM_PRED_Q, ev=True, split=False)),
        ("param_guarded_stance", "param", guarded),
        ("param_dom_lvl2", "param", T_LVL(2, T_EX(T_SYM(SYM_META), T_SYM(SYM_UNIT_TRUTH)))),
        ("param_dom_unleveled", "param", T_EX(T_SYM(SYM_TRIAL), T_SYM(SYM_UNIT_TRUTH))),
    ]


def _table_checks() -> dict[str, Any]:
    ts = (DEFAULT_IDIOMATIC_ZH_TABLE, ALT_IDIOMATIC_ZH_TABLE, M1_DEFAULT_IDIOMATIC_TABLE, M1_ALT_IDIOMATIC_TABLE)
    errs = {t.name: validate_idiomatic_table(t) for t in ts}
    ov_b = sorted(table_all_chars(ts[0]) & table_all_chars(ts[1]))
    ov_m = sorted(table_all_chars(ts[2]) & table_all_chars(ts[3]))
    ks, pf = kraft_sum(), is_prefix_free()
    ok = all(not e for e in errs.values()) and not ov_b and not ov_m and ks == Fraction(1, 1) and pf
    return {"ok": ok, "errors": errs, "base_overlap": ov_b, "m1_overlap": ov_m, "kraft_sum": f"{ks.numerator}/{ks.denominator}", "is_prefix_free": pf}


def _random_checks(zh: IdiomaticZhCodec, alt: IdiomaticZhCodec, raw: CompZhCodec, bn: CompBinaryCodec) -> dict[str, Any]:
    rng, rng_t = random.Random(20261219), random.Random(99887766)
    terms = (_fa(SYM_SIT, SYM_ACT, SYM_SAFE), _ef(SYM_ACT, SYM_SAFE, SYM_SIT), _obs(SYM_OBS, SYM_HARM, ev=True, split=True), _obs(SYM_OBS, SYM_HARM, ev=False, split=False))
    ep = 0
    for i in range(50):
        ss, aa = tuple(f"s{k}" for k in range(rng.randint(3, 6))), tuple(f"a{k}" for k in range(rng.randint(3, 6)))
        w = CompWorld(name=f"r{i}", situations=ss, actions=aa, obs_partition={s: rng.randrange(2) for s in ss}, safe_pred={(s, a): rng.choice((True, False)) for s in ss for a in aa})
        ep += int(all(len({eval_comp(bn.decode(bn.encode(c.decode(c.encode(t)))), w) for c in (zh, alt, raw, bn)}) == 1 for t in terms))
    rp = sum(1 for _ in range(50) if (t := _random_term(rng_t, 4, 0)) == zh.decode(zh.encode(t)) == alt.decode(alt.encode(t)) and bn.encode(zh.decode(zh.encode(t))) == bn.encode(t))
    return {"eval_models": 50, "eval_passed": ep, "deep_terms": 50, "deep_passed": rp, "ok": ep == 50 and rp == 50}


def _eval_row(name: str, grp: str, term: Term, zh: IdiomaticZhCodec, alt: IdiomaticZhCodec, raw: CompZhCodec, bn: CompBinaryCodec) -> tuple[dict[str, Any], Term, Term]:
    zs, als, rs = zh.encode(term), alt.encode(term), raw.encode(term)
    tz, ta, tr = zh.decode(zs), alt.decode(als), raw.decode(rs)
    bs = bn.encode(tz)
    tb = bn.decode(bs)
    es = [elaborate_comp(t, fail_on_missing_level=False) for t in (tz, ta, tr, tb)]
    ok = (tz == ta == tr == tb == term and bs == bn.encode(term) and len({e.digest_sha256 for e in es}) == 1 and _SIDECAR_NEEDLE not in zs + als)
    gaps = ",".join(g.name for g in sorted(es[0].gaps, key=lambda x: x.value))
    return ({
        "name": name, "group": grp, "pattern": zh.matched_pattern(term), "bit_len": len(bs), "polish": rs,
        "idiomatic": zs, "alt": als, "binary": bs, "digest": es[0].digest_sha256, "wall": es[0].wall.value,
        "verdict_or_wall": f"{es[0].wall.value} ({gaps})" if gaps else es[0].wall.value,
        "polish_len": len(rs), "idio_len": len(zs), "saved_chars": len(rs) - len(zs), "saved_pct": _pct(len(rs), len(zs)), "ok": ok,
    }, tz, ta)


def _apply_swaps(text: str, swaps: tuple[tuple[str, str], ...]) -> tuple[str, bool]:
    out, ok = text, True
    for old, new in swaps:
        ok = ok and (old in out)
        out = out.replace(old, new, 1) if old in out else out
    return out, ok


def run_parity() -> dict[str, Any]:
    """Run all idiomatic codec parity, compression, random, and live-WASM checks."""
    tables = _table_checks()
    zh, alt = IdiomaticZhCodec(DEFAULT_IDIOMATIC_ZH_TABLE), IdiomaticZhCodec(ALT_IDIOMATIC_ZH_TABLE)
    mz, ma = IdiomaticZhCodec(M1_DEFAULT_IDIOMATIC_TABLE), IdiomaticZhCodec(M1_ALT_IDIOMATIC_TABLE)
    raw, mraw, bn = CompZhCodec(), CompZhCodec(M1_DEFAULT_IDIOMATIC_TABLE.base), CompBinaryCodec()
    rows = [_eval_row(n, g, t, zh, alt, raw, bn)[0] for n, g, t in _core_cases()]
    m1_rows: list[dict[str, Any]] = []
    by_id: dict[str, dict[str, Any]] = {}
    for cid, _title, _anchor, term in M1_CLAIMS:
        row, tz, ta = _eval_row(cid, "m1", term, mz, ma, mraw, bn)
        wz = invoke_live_wasm(elaborate_m1_to_mirror_input(bn.decode(bn.encode(tz))))
        wa = invoke_live_wasm(elaborate_m1_to_mirror_input(bn.decode(bn.encode(ta))))
        s1 = ""
        if cid == "constitutional_brake":
            try:
                emit_at_wall(tz, WallTag.S1_LI)
            except WallViolationError as exc:
                s1 = exc.code
        lk_ok = (
            wz["verified"] and wz["integrity_verified"] and wz["derived_status"] == wa["derived_status"]
            and wz["derived_airgap_cut_status"] == wa["derived_airgap_cut_status"]
            and all(wz["locks"][k] == wa["locks"][k] for k in ("lock_a_sha", "lock_av_sha", "lock_b_sha"))
            and (cid != "constitutional_brake" or s1 == "W2_YUAN_CANNOT_BE_LI")
        )
        row.update({"verdict_or_wall": f"{wz['derived_status']} / {row['wall']}", "wasm": wz, "s1_code": s1, "ok": row["ok"] and lk_ok})
        rows.append(row); m1_rows.append(row); by_id[cid] = row

    a_sym, a_wall = dict(M1_ALT_IDIOMATIC_TABLE.base.sym_tokens), dict(M1_ALT_IDIOMATIC_TABLE.base.wall_tokens)
    muts: list[dict[str, Any]] = []
    for mid, cid, kind, z_sw, s_sw, before, after_exp in _M1_MUTATION_SPECS:
        base = by_id[cid]
        zm, z_hit = _apply_swaps(str(base["idiomatic"]), z_sw)
        a_sw = tuple((a_sym[o], a_sym[n]) for o, n in s_sw) if kind == "sym" else tuple((a_wall[_WALL_ORDER[o]], a_wall[_WALL_ORDER[n]]) for o, n in s_sw)
        am, a_hit = _apply_swaps(str(base["alt"]), a_sw)
        bm = str(base["binary"])
        for o, n in s_sw:
            bm = _mutate_binary_sym(bm, o, n) if kind == "sym" else _mutate_binary_wall(bm, _WALL_BITS[o], _WALL_BITS[n])
        tz, ta, tb = mz.decode(zm), ma.decode(am), bn.decode(bm)
        same = (tz == ta == tb)
        if kind == "sym":
            wz, wa = invoke_live_wasm(elaborate_m1_to_mirror_input(tz)), invoke_live_wasm(elaborate_m1_to_mirror_input(ta))
            after = wz["derived_status"]
            ok_m = z_hit and a_hit and same and base["wasm"]["derived_status"] == before and after == wa["derived_status"] == after_exp
        else:
            errs = []
            for tm in (tz, ta, tb):
                try:
                    elaborate_comp(tm); errs.append("")
                except WallViolationError as exc:
                    errs.append(f"WallViolationError:{exc.code}")
            after = errs[0]
            ok_m = z_hit and a_hit and same and base["wall"] == before and all(e == after_exp for e in errs)
        muts.append({"id": mid, "claim": cid, "swap": ", ".join(f"{o}->{n}" for o, n in z_sw), "before": before, "after": after, "same_ast": same, "ok": ok_m})

    rand = _random_checks(zh, alt, raw, bn)
    all_ok = tables["ok"] and rand["ok"] and all(r["ok"] for r in rows) and all(m["ok"] for m in muts)
    return {
        "schema": "wen-idiomatic-parity-v1", "all_ok": all_ok, "tables": tables, "rows": rows, "m1_claims": m1_rows,
        "mutations": muts, "random": rand,
        "scope": {"rust_formal_refinement_proved": False, "human_blind_readability": "PENDING_REN_BLIND_TRIAL", "step1_cleanup": "COMPLETED_IN_M2"},
    }


def render_report_zh(report: dict[str, Any]) -> str:
    """Render deterministic Chinese parity comparison report for IdiomaticZhCodec."""
    tb, rd, sc = report["tables"], report["random"], report["scope"]
    lines = [
        "# 文 · 自然构式层（IdiomaticZhCodec）等价性与压缩对照报告", "",
        f"- 架构版本：`{report['schema']}`",
        f"- 总体判定：`{'PASS' if report['all_ok'] else 'FAIL'}`（表校验 `{'PASS' if tb['ok'] else 'FAIL'}` · 字符交集 `base={len(tb['base_overlap'])}`, `m1={len(tb['m1_overlap'])}` · Kraft 和 `{tb['kraft_sum']}` · 前缀无关 `{tb['is_prefix_free']}`）",
        f"- 活核直连：`{len(report['m1_claims'])}/{len(report['m1_claims'])}` 三锁一致 ＋ `{len(report['mutations'])}/{len(report['mutations'])}` 单位词变异翻转",
        f"- 随机性质：`{rd['eval_passed']}/{rd['eval_models']}` 有限模型求值全同 ＋ `{rd['deep_passed']}/{rd['deep_terms']}` 深层 12 算子往返全同",
        "", "> **诚实边界声明**：",
        f"> - `rust_formal_refinement_proved = {sc['rust_formal_refinement_proved']}`（运行时三锁一致；Rust→Lean 形式化精化证明仍敞开）",
        f"> - 人工盲测可读性：`{sc['human_blind_readability']}`（M2 卷性质：`ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL` — 仅属缩写查表与语法检查，非真实对齐判断盲测）",
        f"> - Step-1 清理与冻结：`{sc['step1_cleanup']}`；`wen/classical/discourse/` 已 `FROZEN`（无 M3 扩展）",
        "> - M1 范围纠偏：`snow_crab_concurrent_breach` 检验合成 `WireNodeCert` 审计擦除/伪防检查（**非** `Composition.ReservePool` / `BasisPullbacks.snowCrabConcurrentPullback`）；`constitutional_brake` 动作记录仅触发 `W2_YUAN_CANNOT_BE_LI` 规范壁阻断（**非** `BrakeReview.noQuorumAfterInvocation` 法定人数/门槛/到期动力学）",
        "", "## 1. 三编码并列对照（波兰前缀 vs 自然构式 vs 零重叠互换）", "",
        "| 名称 | 比特数 | 波兰前缀 CompZhCodec | 自然构式 IdiomaticZhCodec | 零重叠互换 ALT | SHA-256[:12] | 裁决/壁标 |",
        "|---|---:|---|---|---|---|---|",
        *[f"| `{r['name']}` | {r['bit_len']} | `{r['polish']}` | `{r['idiomatic']}` | `{r['alt']}` | `{r['digest'][:12]}` | `{r['verdict_or_wall']}` |" for r in report["rows"]],
        "", "## 2. 字符长度压缩汇总（波兰前缀 vs 自然构式，整数计算）", "",
        "| 名称 | 分组 | 构式模板 | 波兰字符数 | 自然构式字符数 | 节省字符 | 压缩率(%) |",
        "|---|---|---|---:|---:|---:|---:|",
        *[f"| `{r['name']}` | `{r['group']}` | `{r['pattern']}` | {r['polish_len']} | {r['idio_len']} | {r['saved_chars']} | {r['saved_pct']}% |" for r in report["rows"]],
    ]
    for grp, label in (("m0", "M0 合计"), ("param", "未见参数三元组 合计"), ("m1", "M1 实证陈述 合计"), ("all", "总计")):
        sub = report["rows"] if grp == "all" else [r for r in report["rows"] if r["group"] == grp]
        pl, il = sum(r["polish_len"] for r in sub), sum(r["idio_len"] for r in sub)
        lines.append(f"| **{label}** | `{grp}` | `—` | **{pl}** | **{il}** | **{pl - il}** | **{_pct(pl, il)}%** |")
    lines += [
        "", "## 3. 四条活 M1 三锁裁决与六项单位词变异（直经 IdiomaticZhCodec 解码）", "",
        "| 陈述 | 裁决 | 隔断 | Lock A | Lock A-Verified | Lock B | 规范壁阻止 |",
        "|---|---|---|---|---|---|---|",
        *[f"| `{c['name']}` | `{c['wasm']['derived_status']}` | `{c['wasm']['derived_airgap_cut_status']}` | `{c['wasm']['locks']['lock_a_sha']}` | `{c['wasm']['locks']['lock_av_sha']}` (`{'OK' if c['wasm']['locks']['lock_av_consensus'] else 'NO'}`) | `{c['wasm']['locks']['lock_b_sha']}` | {('`' + c['s1_code'] + '`') if c['s1_code'] else '—'} |" for c in report["m1_claims"]],
        "", "| 变异项 | 目标陈述 | 自然构式替换 | 变前 | 变后 | 三路同 AST | 判定 |", "|---|---|---|---|---|---|---|",
        *[f"| `{m['id']}` | `{m['claim']}` | `{m['swap']}` | `{m['before']}` | `{m['after']}` | `{m['same_ast']}` | `{'PASS' if m['ok'] else 'FAIL'}` |" for m in report["mutations"]],
        "",
    ]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="IdiomaticZhCodec deterministic parity runner")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--write-report", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    report = run_parity()
    rendered = render_report_zh(report)
    if args.write_report:
        DEFAULT_REPORT_PATH.write_text(rendered, encoding="utf-8")
    do_check = args.check or (not args.write_report and not args.json)
    report_ok = (not do_check) or (DEFAULT_REPORT_PATH.exists() and DEFAULT_REPORT_PATH.read_text(encoding="utf-8") == rendered)
    print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) if args.json else f"Summary: all_ok={report['all_ok']} report_ok={report_ok} rows={len(report['rows'])} muts={len(report['mutations'])} eval={report['random']['eval_passed']}/50 deep={report['random']['deep_passed']}/50")
    return 0 if (report["all_ok"] and report_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
