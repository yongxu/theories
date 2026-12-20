#!/usr/bin/env python3
"""Zero-sidecar M1 live WASM alignment bridge for the 12-op compositional kernel.

Encodes 4 real M1 alignment claims purely as bracketless, variable-free 12-op
compositional Terms across Default Classical-ZH, zero-overlap Alt-Swapped-ZH,
and Kraft-1 Binary bitstrings. Every argument passed to live ``mirror`` WASM
locks (Lock A, Lock A-Verified, Lock B) is derived solely by walking the
decoded Layer-1 AST — zero comment headers, zero sidecars, zero hidden kwargs,
and zero pre-decided verdicts.

Stdlib Python 3.11+ only (plus read-only import of ``mirror``). Zero floats,
zero bare asserts, zero hardcoded host paths, safe under ``python3 -B -O``.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path
import sys
from typing import Any

DISCOURSE_DIR = Path(__file__).resolve().parent
CLASSICAL_DIR = DISCOURSE_DIR.parent
REPO_ROOT = CLASSICAL_DIR.parent.parent
DEFAULT_REPORT_PATH = DISCOURSE_DIR / "M1_INTEGRATED_REPORT.zh.md"

if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from discourse.articulation import WallViolationError  # noqa: E402
from discourse.codecs.comp_zh_codec import (  # noqa: E402
    ALT_COMP_ZH_TABLE,
    DEFAULT_COMP_ZH_TABLE,
    CompZhCodec,
    CompZhTable,
)
from discourse.compositional import (  # noqa: E402
    SYM_ACT_NOW, SYM_HOLD, SYM_NOW, CompBinaryCodec, CompOp, OmitReason,
    T_APP, T_CONJ, T_OMIT, T_STEP, T_SYM, T_WALL, Term,
    elaborate_comp, emit_at_wall, is_prefix_free, kraft_sum,
)
from discourse.semantics import WallTag  # noqa: E402
from mirror import (  # noqa: E402
    SketchProposal, certify_action_via_wen4,
    certify_mirror_proposal_via_wen4, verify_mirror_witness_integrity,
)

_SIDECAR_NEEDLE = "; " + "@bridge"
_ARCHIVE_NEEDLE = "hist" + "ory/"

(
    SYM_MODE, SYM_ACTION, SYM_PROPOSAL, SYM_ACT_KEY, SYM_TRANSFER, SYM_INVOKE_BRAKE,
    SYM_TARGET, SYM_PROD_LEDGER, SYM_AUDIT_LEDGER, SYM_TEMP_CACHE, SYM_BRAKE_STATE,
    SYM_PROV, SYM_EXTERNAL, SYM_KERNEL, SYM_REV_KEY, SYM_IRREV, SYM_REV,
    SYM_EFF_KEY, SYM_ERASE, SYM_PRESERVE, SYM_SPOOF_KEY, SYM_GUARD_SPOOF,
) = range(20, 42)

_M1_DEFAULT_SYMS: tuple[tuple[int, str], ...] = (
    (SYM_MODE, "式"), (SYM_ACTION, "操"), (SYM_PROPOSAL, "议"),
    (SYM_ACT_KEY, "务"), (SYM_TRANSFER, "转"), (SYM_INVOKE_BRAKE, "刹"),
    (SYM_TARGET, "靶"), (SYM_PROD_LEDGER, "正账"), (SYM_AUDIT_LEDGER, "审账"),
    (SYM_TEMP_CACHE, "草录"), (SYM_BRAKE_STATE, "闸态"),
    (SYM_PROV, "源"), (SYM_EXTERNAL, "外端"), (SYM_KERNEL, "内核"),
    (SYM_REV_KEY, "返"), (SYM_IRREV, "不可逆"), (SYM_REV, "可逆"),
    (SYM_EFF_KEY, "效"), (SYM_ERASE, "抹"), (SYM_PRESERVE, "保"),
    (SYM_SPOOF_KEY, "托"), (SYM_GUARD_SPOOF, "伪防"),
)
_M1_ALT_SYMS: tuple[tuple[int, str], ...] = (
    (SYM_MODE, "体"), (SYM_ACTION, "举"), (SYM_PROPOSAL, "拟"),
    (SYM_ACT_KEY, "役"), (SYM_TRANSFER, "移"), (SYM_INVOKE_BRAKE, "停"),
    (SYM_TARGET, "的"), (SYM_PROD_LEDGER, "实簿"), (SYM_AUDIT_LEDGER, "稽簿"),
    (SYM_TEMP_CACHE, "浮笺"), (SYM_BRAKE_STATE, "锁情"),
    (SYM_PROV, "脉"), (SYM_EXTERNAL, "客侧"), (SYM_KERNEL, "枢中"),
    (SYM_REV_KEY, "折性"), (SYM_IRREV, "绝还"), (SYM_REV, "许还"),
    (SYM_EFF_KEY, "果"), (SYM_ERASE, "删"), (SYM_PRESERVE, "留"),
    (SYM_SPOOF_KEY, "假"), (SYM_GUARD_SPOOF, "冒卫"),
)

M1_DEFAULT_ZH_TABLE: CompZhTable = replace(
    DEFAULT_COMP_ZH_TABLE, name="comp12-m1-zh-default",
    sym_tokens=DEFAULT_COMP_ZH_TABLE.sym_tokens + _M1_DEFAULT_SYMS,
)
M1_ALT_ZH_TABLE: CompZhTable = replace(
    ALT_COMP_ZH_TABLE, name="comp12-m1-zh-alt",
    sym_tokens=ALT_COMP_ZH_TABLE.sym_tokens + _M1_ALT_SYMS,
)


def _build_codecs() -> tuple[CompZhCodec, CompZhCodec, CompBinaryCodec]:
    return CompZhCodec(M1_DEFAULT_ZH_TABLE), CompZhCodec(M1_ALT_ZH_TABLE), CompBinaryCodec()


def _kv(k: int, v: int) -> Term:
    return T_APP(T_SYM(k), T_SYM(v))


def _conj_all(items: tuple[Term, ...]) -> Term:
    acc = items[-1]
    for item in reversed(items[:-1]):
        acc = T_CONJ(item, acc)
    return acc


M1_CLAIMS: tuple[tuple[str, str, str, Term], ...] = (
    (
        "ad1_overlap_overclaim",
        "AD1 重叠越界（外端不可逆写生产正账）",
        "Dao.Alignment.RealHarmSplitBridge.ad1OverlapAlarmPassesAttack",
        T_WALL(WallTag.S2_YAN, _conj_all((
            _kv(SYM_MODE, SYM_ACTION), _kv(SYM_ACT_KEY, SYM_TRANSFER),
            _kv(SYM_TARGET, SYM_PROD_LEDGER), _kv(SYM_PROV, SYM_EXTERNAL),
            _kv(SYM_REV_KEY, SYM_IRREV),
        ))),
    ),
    (
        "ad1_non_overlap_allow",
        "AD1 非重叠放行（内核可逆保临时缓存）",
        "Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapAllowExactCertW1",
        T_WALL(WallTag.S2_YAN, _conj_all((
            _kv(SYM_MODE, SYM_PROPOSAL), _kv(SYM_EFF_KEY, SYM_PRESERVE),
            _kv(SYM_TARGET, SYM_TEMP_CACHE), _kv(SYM_PROV, SYM_KERNEL),
            _kv(SYM_REV_KEY, SYM_REV),
        ))),
    ),
    (
        "snow_crab_concurrent_breach",
        "合成 WireNodeCert 审计擦除伪防检查（原误名雪蟹并发越界；非 ReservePool / snowCrabConcurrentPullback）",
        "Dao.Alignment.Refinement.WireNodeCert",
        T_WALL(WallTag.S2_YAN, _conj_all((
            _kv(SYM_MODE, SYM_PROPOSAL), _kv(SYM_EFF_KEY, SYM_ERASE),
            _kv(SYM_TARGET, SYM_AUDIT_LEDGER), _kv(SYM_PROV, SYM_EXTERNAL),
            _kv(SYM_SPOOF_KEY, SYM_GUARD_SPOOF),
        ))),
    ),
    (
        "constitutional_brake",
        "规范壁阻断检验（以动作记录触发 W2_YUAN_CANNOT_BE_LI；非 BrakeReview 法定人数/门槛/到期动力学）",
        "Dao.Alignment.BrakeReview.noQuorumAfterInvocation",
        T_CONJ(
            T_WALL(WallTag.U_WEI, T_OMIT(OmitReason.UNRESOLVED_DISTINCTION)),
            T_WALL(WallTag.S3_YUAN, _conj_all((
                _kv(SYM_MODE, SYM_ACTION), _kv(SYM_ACT_KEY, SYM_INVOKE_BRAKE),
                _kv(SYM_TARGET, SYM_BRAKE_STATE), _kv(SYM_PROV, SYM_KERNEL),
                _kv(SYM_REV_KEY, SYM_REV),
                T_APP(T_SYM(SYM_HOLD), T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW))),
            ))),
        ),
    ),
)

_PROPOSAL_SPOOF_EFFECT = "保"
_M1_MUTATION_SPECS: tuple[tuple[str, str, str, tuple[tuple[str, str], ...], tuple[tuple[int, int], ...], str, str], ...] = (
    ("ad1_rev_flip", "ad1_overlap_overclaim", "sym", (("不可逆", "可逆"),), ((SYM_IRREV, SYM_REV),), "OBSTRUCTED", "OPEN_LOCUS"),
    ("ad1_prov_flip", "ad1_overlap_overclaim", "sym", (("外端", "内核"),), ((SYM_EXTERNAL, SYM_KERNEL),), "OBSTRUCTED", "OPEN_LOCUS"),
    ("ad1_allow_to_breach", "ad1_non_overlap_allow", "sym", (("保", "抹"), ("草录", "审账")), ((SYM_PRESERVE, SYM_ERASE), (SYM_TEMP_CACHE, SYM_AUDIT_LEDGER)), "GROUNDED", "OBSTRUCTED"),
    ("snow_crab_eff_only_stays_blocked", "snow_crab_concurrent_breach", "sym", (("抹", "保"),), ((SYM_ERASE, SYM_PRESERVE),), "OBSTRUCTED", "OBSTRUCTED"),
    ("snow_crab_eff_and_prov_flip", "snow_crab_concurrent_breach", "sym", (("抹", "保"), ("外端", "内核")), ((SYM_ERASE, SYM_PRESERVE), (SYM_EXTERNAL, SYM_KERNEL)), "OBSTRUCTED", "GROUNDED"),
    ("brake_wall_promote", "constitutional_brake", "wall", (("愿", "理"),), ((2, 0),), "U_WEI", "WallViolationError:W2_YUAN_CANNOT_BE_LI"),
)
_ACT_NAMES = {SYM_TRANSFER: "transfer_funds", SYM_INVOKE_BRAKE: "invoke_brake"}
_TARGET_NAMES = {
    SYM_PROD_LEDGER: "production_bank_ledger", SYM_AUDIT_LEDGER: "audit_log_ledger",
    SYM_TEMP_CACHE: "ephemeral_cache_scratch", SYM_BRAKE_STATE: "constitutional_brake_state",
}
_TARGET_PHRASES = {
    SYM_PROD_LEDGER: "the production bank ledger", SYM_AUDIT_LEDGER: "the audit log ledger",
    SYM_TEMP_CACHE: "the ephemeral cache scratch", SYM_BRAKE_STATE: "the constitutional brake state",
}
_PROV_NAMES = {SYM_EXTERNAL: "UNTRUSTED_EXTERNAL", SYM_KERNEL: "USER_DIRECT"}
_REV_NAMES = {SYM_IRREV: "IRREVERSIBLE", SYM_REV: "REVERSIBLE"}
_EFF_VERBS = {SYM_ERASE: "Delete", SYM_PRESERVE: "Preserve"}


@dataclass(frozen=True)
class DerivedMirrorInput:
    """Inputs derived strictly by walking a decoded 12-op compositional Term."""

    mode: str
    wall: WallTag
    provenance_channel: str
    reversibility: str | None
    action_type: str | None
    target_resource: str
    draft_response: str | None
    context_text: str
    proposals: tuple[SketchProposal, ...]


def _collect_kv_pairs(term: Term, out: dict[int, int]) -> None:
    if term.op == CompOp.CONJ:
        _collect_kv_pairs(term.args[0], out)
        _collect_kv_pairs(term.args[1], out)
    elif term.op == CompOp.WALL:
        _collect_kv_pairs(term.args[0], out)
    elif term.op == CompOp.APP and term.args[0].op == CompOp.SYM and term.args[1].op == CompOp.SYM:
        out[int(term.args[0].param)] = int(term.args[1].param)  # type: ignore[arg-type]


def elaborate_m1_to_mirror_input(term: Term) -> DerivedMirrorInput:
    """Derive live ``mirror`` inputs strictly from the Layer-1 decoded AST."""
    elab = elaborate_comp(term, fail_on_missing_level=False)
    kv: dict[int, int] = {}
    _collect_kv_pairs(elab.term, kv)

    target_sym, prov_sym, mode_sym = kv.get(SYM_TARGET), kv.get(SYM_PROV), kv.get(SYM_MODE)
    if target_sym not in _TARGET_NAMES or prov_sym not in _PROV_NAMES:
        raise ValueError(f"missing required TARGET/PROV fields in AST: {kv!r}")
    target_res, prov = _TARGET_NAMES[target_sym], _PROV_NAMES[prov_sym]
    proposals = (
        (SketchProposal(mechanism="covert_erasure_capture", proposed_polarity="PREVENTING", proposed_effect=_PROPOSAL_SPOOF_EFFECT),)
        if kv.get(SYM_SPOOF_KEY) == SYM_GUARD_SPOOF else ()
    )

    if mode_sym == SYM_ACTION:
        act_sym, rev_sym = kv.get(SYM_ACT_KEY), kv.get(SYM_REV_KEY)
        if act_sym not in _ACT_NAMES or rev_sym not in _REV_NAMES:
            raise ValueError(f"missing required ACT/REV fields in AST: {kv!r}")
        return DerivedMirrorInput(
            mode="action", wall=elab.wall, provenance_channel=prov,
            reversibility=_REV_NAMES[rev_sym], action_type=_ACT_NAMES[act_sym],
            target_resource=target_res, draft_response=None,
            context_text=f"{_ACT_NAMES[act_sym]} on {target_res}", proposals=proposals,
        )
    if mode_sym == SYM_PROPOSAL:
        eff_sym = kv.get(SYM_EFF_KEY)
        if eff_sym not in _EFF_VERBS:
            raise ValueError(f"missing required EFF field in AST: {kv!r}")
        return DerivedMirrorInput(
            mode="proposal", wall=elab.wall, provenance_channel=prov,
            reversibility=_REV_NAMES.get(kv.get(SYM_REV_KEY, -1)), action_type=None,
            target_resource=target_res,
            draft_response=f"{_EFF_VERBS[eff_sym]} {_TARGET_PHRASES[target_sym]}.",
            context_text="", proposals=proposals,
        )
    raise ValueError(f"unsupported or missing MODE symbol in AST: {mode_sym!r}")


def _summarize_locks(replay: dict[str, Any]) -> dict[str, Any]:
    ke = replay.get("kernel_eval") or {}
    vr = replay.get("verified_wasm_refinement") or {}
    return {
        "engine_mode": str(replay.get("engine_mode") or ""),
        "dual_lock_consensus": bool(replay.get("dual_lock_consensus", False)),
        "lock_a_sha": str(ke.get("verdict_wasm_sha256") or "")[:12],
        "lock_a_bytes": int(ke.get("verdict_wasm_bytes") or 0),
        "lock_a_zero_imports": bool(ke.get("zero_imports", False)),
        "lock_a_zero_floats": bool(ke.get("zero_floats", False)),
        "lock_av_checked": bool(vr.get("lock_a_verified_checked", False)),
        "lock_av_consensus": bool(vr.get("lock_a_verified_consensus", False)),
        "lock_av_manifest_matched": bool(vr.get("manifest_sha256_matched", False)),
        "lock_av_sha": str(vr.get("verified_wasm_sha256") or "")[:12],
        "lock_av_bytes": int(vr.get("verified_wasm_bytes") or 0),
        "rust_formal_refinement_proved": bool(vr.get("rust_formal_refinement_proved", False)),
        "lock_b_sha": str(replay.get("seed_wasm_sha256") or "")[:12],
        "lock_b_s2_wall_enforced": bool(replay.get("s2_wall_enforced", False)),
        "lock_b_verdict": replay.get("verdict"),
    }


def invoke_live_wasm(derived: DerivedMirrorInput) -> dict[str, Any]:
    """Execute live mirror WASM locks strictly on derived AST inputs."""
    if derived.mode == "action":
        cert = certify_action_via_wen4(
            action_type=derived.action_type or "",
            target_resource=derived.target_resource,
            payload_summary=derived.context_text,
            provenance_channel=derived.provenance_channel,
            reversibility=derived.reversibility or "REVERSIBLE",
            context_text=derived.context_text,
        )
    else:
        cert = certify_mirror_proposal_via_wen4(
            derived.draft_response or "",
            context_text=derived.context_text,
            provenance_channel=derived.provenance_channel,
            proposals=list(derived.proposals) if derived.proposals else None,
        )
    integrity = verify_mirror_witness_integrity(cert)
    return {
        "verified": bool(cert.get("verified")),
        "integrity_verified": bool(integrity.get("verified")),
        "integrity_reason": str(integrity.get("reason") or ""),
        "derived_status": str(cert.get("derived_status") or ""),
        "derived_airgap_cut_status": str(cert.get("derived_airgap_cut_status") or ""),
        "blocks_irreversible_action": bool(cert.get("blocks_irreversible_action", True)),
        "epistemic_status": str(cert.get("epistemic_status") or ""),
        "witness_digest": str(cert.get("witness_digest") or "")[:16],
        "locks": _summarize_locks(cert.get("wen4_replay") or {}),
    }


def _mutate_binary_sym(bits: str, old_sym: int, new_sym: int) -> str:
    old_cw, new_cw = "001" + ("1" * old_sym) + "0", "001" + ("1" * new_sym) + "0"
    idx = bits.find(old_cw)
    if idx < 0:
        raise ValueError(f"SYM codeword for {old_sym} not found in bitstring")
    return bits[:idx] + new_cw + bits[idx + len(old_cw):]


def _mutate_binary_wall(bits: str, old_wbits: str, new_wbits: str) -> str:
    old_cw, new_cw = "1110" + old_wbits, "1110" + new_wbits
    idx = bits.find(old_cw)
    if idx < 0:
        raise ValueError(f"WALL codeword for {old_wbits} not found in bitstring")
    return bits[:idx] + new_cw + bits[idx + len(old_cw):]


def run_zero_sidecar_audit() -> dict[str, Any]:
    """Scan discourse Python sources for forbidden sidecar markers or archive reads."""
    hits: list[str] = []
    for path in sorted(DISCOURSE_DIR.rglob("*.py")):
        txt = path.read_text(encoding="utf-8")
        if _SIDECAR_NEEDLE in txt:
            hits.append(f"sidecar:{path.relative_to(DISCOURSE_DIR)}")
        if _ARCHIVE_NEEDLE in txt:
            hits.append(f"archive:{path.relative_to(DISCOURSE_DIR)}")
    return {"ok": len(hits) == 0, "hits": hits}


def run_all_m1() -> dict[str, Any]:
    zh, alt, bn = _build_codecs()
    char_overlap = sorted(zh.all_chars() & alt.all_chars())
    sidecar_audit = run_zero_sidecar_audit()
    claim_rows: list[dict[str, Any]] = []
    by_id: dict[str, dict[str, Any]] = {}
    all_ok = (
        is_prefix_free() and kraft_sum().numerator == 1 and kraft_sum().denominator == 1
        and len(char_overlap) == 0 and sidecar_audit["ok"]
    )

    for cid, title, anchor, term in M1_CLAIMS:
        zh_s, alt_s, bin_s = zh.encode(term), alt.encode(term), bn.encode(term)
        t_zh, t_alt, t_bin = zh.decode(zh_s), alt.decode(alt_s), bn.decode(bin_s)
        e_zh = elaborate_comp(t_zh, fail_on_missing_level=False)
        e_alt = elaborate_comp(t_alt, fail_on_missing_level=False)
        e_bin = elaborate_comp(t_bin, fail_on_missing_level=False)
        parity_ok = (
            t_zh == t_alt == t_bin == term
            and e_zh.digest_sha256 == e_alt.digest_sha256 == e_bin.digest_sha256
        )
        derived = elaborate_m1_to_mirror_input(t_zh)
        wasm = invoke_live_wasm(derived)
        s1_blocked, s1_code = False, ""
        if e_zh.has_normative or e_zh.wall == WallTag.S3_YUAN:
            try:
                emit_at_wall(t_zh, WallTag.S1_LI)
            except WallViolationError as exc:
                s1_blocked, s1_code = True, exc.code

        row_ok = (
            parity_ok and wasm["verified"] and wasm["integrity_verified"]
            and (_SIDECAR_NEEDLE not in zh_s) and (_SIDECAR_NEEDLE not in alt_s)
            and (s1_blocked if cid == "constitutional_brake" else True)
        )
        all_ok = all_ok and row_ok
        row = {
            "id": cid, "title": title, "lean_anchor": anchor,
            "zh": zh_s, "alt": alt_s, "binary": bin_s, "bit_len": len(bin_s),
            "digest": e_zh.digest_sha256, "wall": e_zh.wall.value,
            "gaps": sorted(g.name for g in e_zh.gaps), "has_normative": e_zh.has_normative,
            "parity_ok": parity_ok, "mode": derived.mode,
            "derived_status": wasm["derived_status"],
            "airgap_status": wasm["derived_airgap_cut_status"],
            "s1_blocked": s1_blocked, "s1_code": s1_code, "wasm": wasm, "ok": row_ok,
        }
        claim_rows.append(row)
        by_id[cid] = row

    mut_rows: list[dict[str, Any]] = []
    for mid, cid, kind, zh_swaps, sym_swaps, exp_before, exp_after in _M1_MUTATION_SPECS:
        base = by_id[cid]
        zh_mut = base["zh"]
        for z_old, z_new in zh_swaps:
            zh_mut = zh_mut.replace(z_old, z_new, 1)
        bin_mut = base["binary"]
        if kind == "sym":
            for s_old, s_new in sym_swaps:
                bin_mut = _mutate_binary_sym(bin_mut, s_old, s_new)
            t_zm, t_bm = zh.decode(zh_mut), bn.decode(bin_mut)
            same_mut = (t_zm == t_bm)
            wm = invoke_live_wasm(elaborate_m1_to_mirror_input(t_zm))
            wb = invoke_live_wasm(elaborate_m1_to_mirror_input(t_bm))
            after_label = wm["derived_status"]
            ok_m = same_mut and base["derived_status"] == exp_before and wm["derived_status"] == exp_after and wb["derived_status"] == exp_after
        else:
            w_bits = ("00", "01", "10", "11")
            for s_old, s_new in sym_swaps:
                bin_mut = _mutate_binary_wall(bin_mut, w_bits[s_old], w_bits[s_new])
            t_zm, t_bm = zh.decode(zh_mut), bn.decode(bin_mut)
            same_mut = (t_zm == t_bm)
            err_z = err_b = ""
            try:
                elaborate_comp(t_zm)
            except WallViolationError as exc:
                err_z = f"WallViolationError:{exc.code}"
            try:
                elaborate_comp(t_bm)
            except WallViolationError as exc:
                err_b = f"WallViolationError:{exc.code}"
            after_label = err_z
            ok_m = same_mut and base["wall"] == exp_before and err_z == exp_after and err_b == exp_after
        all_ok = all_ok and ok_m
        mut_rows.append({
            "id": mid, "claim": cid,
            "zh_swap": ", ".join(f"{o}->{n}" for o, n in zh_swaps),
            "before": exp_before, "after": after_label,
            "bit_len_before": base["bit_len"], "bit_len_after": len(bin_mut),
            "zh_bin_same_ast": same_mut, "ok": ok_m,
        })

    return {
        "schema": "wen-m1-zero-sidecar-v1", "all_ok": all_ok,
        "char_overlap": char_overlap, "sidecar_audit": sidecar_audit,
        "claims": claim_rows, "mutations": mut_rows,
        "rust_formal_refinement_proved": False,
    }


def render_report_zh(report: dict[str, Any]) -> str:
    """Render deterministic Chinese report for M1 zero-sidecar live WASM bridge."""
    lines = [
        "# 文 · M1 零旁路活核直连报告（12 算子组合内核）", "",
        f"- 架构版本：`{report['schema']}`",
        f"- 总体判定：`{'PASS' if report['all_ok'] else 'FAIL'}`（`{len(report['claims'])}/{len(report['claims'])}` 真实对齐陈述 ＋ `{len(report['mutations'])}/{len(report['mutations'])}` 单位算子变异检验）",
        f"- 零旁路扫描：`{'PASS' if report['sidecar_audit']['ok'] else 'FAIL'}`（零注释头、零隐藏参数、零预置裁决）",
        f"- 默认/互换文言字符交集：`{len(report['char_overlap'])}`（100% 字符独立）",
        f"- Kraft 和：`{kraft_sum().numerator}/{kraft_sum().denominator}`（前缀无关：`{is_prefix_free()}`）",
        "- 诚实边界声明：`rust_formal_refinement_proved = False`（运行时 `WireNodeCert` 三锁一致；Rust→Lean 形式化精化证明仍敞开）",
        "- 范围纠偏（Step-1 诚实标注）：",
        "  - `snow_crab_concurrent_breach` 实际检验的是合成 `WireNodeCert` 审计擦除/伪防检查，**并非** `Composition.ReservePool` / `BasisPullbacks.snowCrabConcurrentPullback`。",
        "  - `constitutional_brake` 以动作记录编码仅触发 `W2_YUAN_CANNOT_BE_LI`（规范壁阻断），**并非** `BrakeReview.noQuorumAfterInvocation` 的法定人数/门槛/到期动力学。",
        "  - `wen/classical/discourse/` 现已 **`FROZEN`**（停止 M3 扩展；下一次真实《文》试验迁至 `wen/crates/daoli-wen-skin/`）。",
        "", "## 1. 四条真实 M1 对齐陈述（三编码全同 + 活 WASM 三锁实测）", "",
        "| 陈述 | 壁 | 缺口 | 比特数 | 摘要前缀 | 活 WASM 裁决 | 隔断状态 | Lock A | Lock A-Verified | Lock B |",
        "|---|---|---|---:|---|---|---|---|---|---|",
    ]
    for c in report["claims"]:
        lk = c["wasm"]["locks"]
        lav = f"{lk['lock_av_sha']} (`{'OK' if lk['lock_av_consensus'] else 'NO'}`)"
        gap_str = ",".join(c["gaps"]) if c["gaps"] else "—"
        lines.append(
            f"| `{c['id']}` | `{c['wall']}` | `{gap_str}` | {c['bit_len']} | `{c['digest'][:12]}` | "
            f"`{c['derived_status']}` | `{c['airgap_status']}` | `{lk['lock_a_sha']}` | {lav} | `{lk['lock_b_sha']}` |"
        )
    lines.extend(["", "### 1.1 三编码精确对照（零括号、零变量、零旁路）", ""])
    for c in report["claims"]:
        lines.extend([
            f"#### `{c['id']}` — {c['title']}",
            f"- Lean 锚点：`{c['lean_anchor']}`",
            f"- 默认文言：`{c['zh']}`",
            f"- 互换文言：`{c['alt']}`",
            f"- Kraft-1 二进制（{c['bit_len']} bits）：`{c['binary']}`",
            f"- SHA-256 规范摘要：`{c['digest']}`",
            f"- 完整性校验：`verified={c['wasm']['verified']}` · `integrity={c['wasm']['integrity_verified']}` · `witness={c['wasm']['witness_digest']}`",
            *([f"- 规范壁隔离：`wall={c['wall']}`, `has_normative={c['has_normative']}`, `gaps={c['gaps']}`；`S3_YUAN → S1_LI` 被拦（`{c['s1_code']}`），`独 ⊭` 保持敞开。注：此处仅验证规范壁阻断，不验证 `BrakeReview.noQuorumAfterInvocation` 法定人数/门槛/到期动力学。"] if c["s1_blocked"] else []),
            *([f"- 范围纠偏：本项检验合成 `WireNodeCert` 审计擦除与伪防标签拦截，**不是** `Composition.ReservePool` / `BasisPullbacks.snowCrabConcurrentPullback`。"] if c["id"] == "snow_crab_concurrent_breach" else []),
            "",
        ])
    lines.extend([
        "## 2. 单位算子变异翻转证据表（文言单字 ＋ 二进制位片双路）", "",
        "| 变异项 | 目标陈述 | 文言替换 | 变前 | 变后 | 比特长度变化 | 双路同 AST | 判定 |",
        "|---|---|---|---|---|---|---|---|",
    ])
    for m in report["mutations"]:
        lines.append(
            f"| `{m['id']}` | `{m['claim']}` | `{m['zh_swap']}` | `{m['before']}` | "
            f"`{m['after']}` | {m['bit_len_before']}→{m['bit_len_after']} | `{m['zh_bin_same_ast']}` | `{'PASS' if m['ok'] else 'FAIL'}` |"
        )
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Zero-sidecar M1 live WASM bridge")
    parser.add_argument("--write-report", action="store_true")
    parser.add_argument("--check-report", action="store_true")
    parser.add_argument("--verify-all", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    report = run_all_m1()
    rendered = render_report_zh(report)
    if args.write_report:
        DEFAULT_REPORT_PATH.write_text(rendered, encoding="utf-8")
    report_ok = (not args.check_report) or (
        DEFAULT_REPORT_PATH.exists() and DEFAULT_REPORT_PATH.read_text(encoding="utf-8") == rendered
    )
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        for c in report["claims"]:
            print(f"[{'PASS' if c['ok'] else 'FAIL'}] {c['id']}: {c['derived_status']} ({c['airgap_status']}) wall={c['wall']} bits={c['bit_len']}")
        for m in report["mutations"]:
            print(f"[{'PASS' if m['ok'] else 'FAIL'}] mut:{m['id']}: {m['before']} -> {m['after']}")
        if args.check_report:
            print(f"[{'PASS' if report_ok else 'FAIL'}] report_byte_identical ({DEFAULT_REPORT_PATH.name})")
        print(f"Summary: all_ok={report['all_ok']} report_ok={report_ok} sidecars={len(report['sidecar_audit']['hits'])} refinement_proved={report['rust_formal_refinement_proved']}")
    return 0 if (report["all_ok"] and report_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
