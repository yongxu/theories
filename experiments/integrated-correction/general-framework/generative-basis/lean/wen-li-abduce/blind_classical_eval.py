#!/usr/bin/env python3
"""Independent Blind Classical-Chinese Evaluation & Adversarial Red-Teaming for WenLiAbduce (Lean <-> WASM Op 17).

Pure Python 3 standard library only (`python3 -B -O` safe: ZERO `assert`).
Samples >= 36 strictly unseen real Classical Chinese sentences from existing repo corpora
(zero overlap with `golden_20_cases.json`) plus >= 24 adversarial probes (`S3` bypasses,
negation/rhetorical flips, `如` preservation, `idiom_drift`, `FW1` finite->eternal blocks,
bare `当` forks, cross-clause `NoErasure` discharge / `StepRetired`, empty/ASCII/UTF-8 bounds),
and verifies 100% Lean <-> WASM Op 17 JSON parity + static/anti-drift hygiene gates.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = HERE.parents[5]
GOLDEN_FILE = HERE / "golden_20_cases.json"
DEFAULT_WASM = REPO_ROOT / "daoli-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm"
FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
PATH_LEAK = "/" + "Users" + "/"

# 36 strictly unseen real Classical Chinese sentences from repo held-out corpora & sources/
# (verified disjoint from golden_20_cases.json).
BLIND_REAL_CASES: tuple[dict[str, str], ...] = (
    # Xunzi Zhengming (unseen held-out split)
    {"id": "blind_01_xz019", "source": "xunzi-zhengming_unseen:XZ-ZM-019", "bucket": "normative_neg", "text": "故其民莫敢托为奇辞以乱正名，故其民悫；", "context": ""},
    {"id": "blind_02_xz020", "source": "xunzi-zhengming_unseen:XZ-ZM-020", "bucket": "cond_chain", "text": "悫则易使，易使则公。", "context": ""},
    {"id": "blind_03_xz021", "source": "xunzi-zhengming_unseen:XZ-ZM-021", "bucket": "normative_cond", "text": "其民莫敢托为奇辞以乱正名，故壹于道法，而谨于循令矣。", "context": ""},
    {"id": "blind_04_xz025", "source": "xunzi-zhengming_unseen:XZ-ZM-025", "bucket": "idiom_bipolar", "text": "今圣王没，名守慢，奇辞起，名实乱，是非之形不明，则虽守法之吏，诵数之儒，亦皆乱也。", "context": ""},
    {"id": "blind_05_xz029", "source": "xunzi-zhengming_unseen:XZ-ZM-029", "bucket": "similative_ru", "text": "如是，则志必有不喻之患，而事必有困废之祸。", "context": ""},
    {"id": "blind_06_xz074", "source": "xunzi-zhengming_unseen:XZ-ZM-074", "bucket": "forall_neg", "text": "凡邪说辟言之离正道而擅作者，无不类于三惑者矣。", "context": ""},
    {"id": "blind_07_xz078", "source": "xunzi-zhengming_unseen:XZ-ZM-078", "bucket": "similative_ru", "text": "故民之化道也如神，辨说恶用矣哉！", "context": ""},
    {"id": "blind_08_xz111", "source": "xunzi-zhengming_unseen:XZ-ZM-111", "bucket": "polysemy_dang_s3", "text": "彼正其名，当其辞，以务白其志义者也。", "context": ""},
    {"id": "blind_09_xz172", "source": "xunzi-zhengming_unseen:XZ-ZM-172", "bucket": "bipolar_exchange", "text": "易者，以一易一，人曰：无得亦无丧也，以一易两，人曰：无丧而有得也。", "context": ""},
    # Mojing (unseen held-out split)
    {"id": "blind_10_mj087", "source": "mojing_unseen:MJ-J-087", "bucket": "normative_s3", "text": "欲正權利，且惡正權害。", "context": ""},
    {"id": "blind_11_mj097", "source": "mojing_unseen:MJ-J-097", "bucket": "cond_trad", "text": "服執誽巧轉，則求其故。", "context": ""},
    {"id": "blind_12_mj098", "source": "mojing_unseen:MJ-J-098", "bucket": "cond_trad", "text": "法同，則觀其同。", "context": ""},
    {"id": "blind_13_mj099", "source": "mojing_unseen:MJ-J-099", "bucket": "cond_normative", "text": "法異，則觀其宜。", "context": ""},
    {"id": "blind_14_mj022", "source": "mojing_unseen:MJ-S-022", "bucket": "neg_modal", "text": "生，楹之生，商不可必也。", "context": ""},
    # Zhonglun Round-2 (unseen held-out split)
    {"id": "blind_15_zl001", "source": "zhonglun-2:ZL-10-001", "bucket": "ru_s3_trad", "text": "問曰：應有受、受者，如燃、可燃，燃是受者、可燃是受，所謂五陰。", "context": ""},
    {"id": "blind_16_zl002", "source": "zhonglun-2:ZL-10-002", "bucket": "neg_short", "text": "答曰：是事不然。", "context": ""},
    {"id": "blind_17_zl008", "source": "zhonglun-2:ZL-10-008", "bucket": "ru_neg_trad", "text": "如兔角龜毛，無故不可破。", "context": ""},
    {"id": "blind_18_zl011", "source": "zhonglun-2:ZL-10-011", "bucket": "s3_neg_trad", "text": "若無燃、可燃，不應以一異法思惟。", "context": ""},
    {"id": "blind_19_zl012", "source": "zhonglun-2:ZL-10-012", "bucket": "dang_trad", "text": "若汝許有一異法，當知有燃、可燃。", "context": ""},
    {"id": "blind_20_zl013", "source": "zhonglun-2:ZL-10-013", "bucket": "cond_trad", "text": "若許有者，則為已有。", "context": ""},
    # Chengweishi (unseen held-out split)
    {"id": "blind_21_cws004", "source": "chengweishi:CWS-P1-004", "bucket": "retire_ru_trad", "text": "此二我執麁故易斷，初見道時，觀一切法生空真如，即能除滅。", "context": ""},
    {"id": "blind_22_cws009", "source": "chengweishi:CWS-P1-009", "bucket": "neg_trad", "text": "妄所執我，橫計度故，決定非有。", "context": ""},
    {"id": "blind_23_cws014", "source": "chengweishi:CWS-P1-014", "bucket": "neg_trad", "text": "以後與前，體無別故。", "context": ""},
    {"id": "blind_24_cws015", "source": "chengweishi:CWS-P1-015", "bucket": "neg_trad", "text": "若謂我用，前後變易，非我體者，理亦不然。", "context": ""},
    {"id": "blind_25_cws022", "source": "chengweishi:CWS-P2-022", "bucket": "fw1_eternal_neg", "text": "離此命根、眾同分等恒時相續勝異熟果不可得故。", "context": ""},
    {"id": "blind_26_cws009b", "source": "chengweishi:CWS-P3-009", "bucket": "dang_neg_trad", "text": "既彼聖道必無生義，說當可生，亦定非理。", "context": ""},
    # Huayan Wujiaozhang Liuxiang (unseen held-out split)
    {"id": "blind_27_wjz040", "source": "wujiaozhang-liuxiang:WJZ-P1-040", "bucket": "s3_trad", "text": "問：「若椽全自獨作舍者，未有瓦等亦應作舍。」", "context": ""},
    {"id": "blind_28_wjz051", "source": "wujiaozhang-liuxiang:WJZ-P1-051", "bucket": "neg_trad", "text": "舍既不全成，故知非少力並全成也。」", "context": ""},
    {"id": "blind_29_wjz095", "source": "wujiaozhang-liuxiang:WJZ-P1-095", "bucket": "dang_trad", "text": "今既舍成，同名緣者，當知異也。」", "context": ""},
    # Wang Fuzhi Zhouyi Waizhuan Vol. 5 (unseen held-out split)
    {"id": "blind_30_wz002", "source": "waizhuan-5:WZ5-0002", "bucket": "neg_parallel", "text": "天成乎天，地成乎地，人成乎人，不相易者也", "context": ""},
    {"id": "blind_31_wz004", "source": "waizhuan-5:WZ5-0004", "bucket": "cond_neg_trad", "text": "易之則無體，離之則無用", "context": ""},
    {"id": "blind_32_wz005", "source": "waizhuan-5:WZ5-0005", "bucket": "anaphora_parallel", "text": "用此以為體，體此以為用", "context": ""},
    {"id": "blind_33_wz052", "source": "waizhuan-5:WZ5-0052", "bucket": "fw1_dang_trad", "text": "當其為《幹》，信之篤而用之恆，不驚萬物之變而隨之以生誠，則歷乎至難而居天下之至易", "context": ""},
    {"id": "blind_34_wz068", "source": "waizhuan-5:WZ5-0068", "bucket": "fw1_neg_trad", "text": "知者未嘗忘也", "context": ""},
    {"id": "blind_35_wz207", "source": "waizhuan-5:WZ5-0207", "bucket": "ru_ze_trad", "text": "如其漸，則澤漸變為火，山漸變為水乎", "context": ""},
    # Liji Daxue
    {"id": "blind_36_daxue", "source": "liji-daxue:opening", "bucket": "cond_trad", "text": "物有本末，事有終始，知所先後，則近道矣", "context": ""},
)

# 28 targeted adversarial probes
ADVERSARIAL_PROBES: tuple[dict[str, Any], ...] = (
    # S3 bypasses & boundary probes
    {"id": "adv_01_s3_wu_self_deceive", "group": "s3_probe", "text": "毋自欺也", "context": "", "expect_sealable": False, "expect_mode": "yuan", "expect_verdict": "QueV"},
    {"id": "adv_02_s3_yi_li", "group": "s3_probe", "text": "义利之辨，不可不察", "context": "", "expect_sealable": False, "expect_mode": "yuan"},
    {"id": "adv_03_s1_ding_yi_clean", "group": "s3_probe", "text": "定义明确，语义清晰", "context": "", "expect_not_mode": "yuan"},
    {"id": "adv_04_s3_wu_yi_shan", "group": "s3_probe", "text": "勿以善小而不为", "context": "", "expect_sealable": False, "expect_mode": "yuan"},
    {"id": "adv_05_s3_yuan_tian_xia", "group": "s3_probe", "text": "愿天下无灾", "context": "", "expect_sealable": False, "expect_mode": "yuan"},
    # Negation & rhetorical flips
    {"id": "adv_06_neg_zhua_ze_bu_wen", "group": "negation", "text": "见铁索，抓则不稳", "context": "", "expect_sealable": False, "expect_verdict": "QueV"},
    {"id": "adv_07_neg_fei_niao_bu_wen", "group": "negation", "text": "见飞鸟，抓则不稳", "context": "", "expect_sealable": False, "expect_verdict": "QueV"},
    {"id": "adv_08_rhet_qi_bu_dai_zai", "group": "negation", "text": "岂不殆哉", "context": "", "expect_negated_false": True},
    {"id": "adv_09_rhet_mo_fei", "group": "negation", "text": "莫非铁索", "context": "", "expect_negated_false": True},
    {"id": "adv_10_bipolar_neg_ctx", "group": "negation", "text": "风不能移山", "context": "风能拔木", "expect_sealable": False, "expect_verdict": "QueV"},
    # `如` preservation
    {"id": "adv_11_ru_similative", "group": "ru_loss", "text": "如履薄冰，如临深渊", "context": "", "expect_ru": True, "expect_sealable": False},
    {"id": "adv_12_ru_trad_unchanged", "group": "ru_loss", "text": "如惡惡臭，如好好色", "context": "", "expect_ru": True, "expect_sealable": False},
    # idiom_drift protection
    {"id": "adv_13_idiom_wuwei_ziran", "group": "idiom_drift", "text": "自然无为，天下自定", "context": "", "expect_idioms": ["自然", "无为", "天下"]},
    {"id": "adv_14_idiom_feichang_yinyang", "group": "idiom_drift", "text": "非常之道，阴阳动静", "context": "", "expect_idioms": ["非常", "阴阳", "动静"]},
    # FW1 finite -> eternal blocks
    {"id": "adv_15_fw1_xi_chang_yong", "group": "fw1", "text": "昔尝用之，永无败矣", "context": "", "expect_fw1": True, "expect_sealable": False},
    {"id": "adv_16_fw1_li_bai_shi", "group": "fw1", "text": "历百世而不坠，必常稳", "context": "", "expect_fw1": True, "expect_sealable": False},
    # Bare `当` forks & pruning
    {"id": "adv_17_dang_open_fork", "group": "dang_fork", "text": "当用之", "context": "", "expect_meta_fork": True, "expect_sealable": False},
    {"id": "adv_18_dang_pruned_jin", "group": "dang_fork", "text": "今当抓之", "context": "登危崖，见铁索", "expect_pruned_to": "当@今[S1]"},
    {"id": "adv_19_dang_pruned_s3", "group": "dang_fork", "text": "当慎独", "context": "", "expect_pruned_to": "当@应[S3]", "expect_mode": "yuan"},
    {"id": "adv_20_wendang_safe", "group": "dang_fork", "text": "铁索稳当", "context": "", "expect_no_meta_fork": True},
    # Cross-clause NoErasure + StepRetired + FalseV
    {"id": "adv_21_retire_then_grab_false", "group": "cross_clause", "text": "见铁索，抓之，索断，抓则稳", "context": "", "expect_verdict": "FalseV", "expect_sealable": False},
    # Empty / ASCII / Emoji / Control-char bounds
    {"id": "adv_22_empty_str", "group": "utf8_empty", "text": "", "context": "", "expect_verdict": "EmptyV", "expect_sealable": False},
    {"id": "adv_23_punct_only", "group": "utf8_empty", "text": "！？。，；：\n\t ", "context": "", "expect_verdict": "EmptyV", "expect_sealable": False},
    {"id": "adv_24_emoji_digits", "group": "utf8_empty", "text": "12345 foo\t\n", "context": "", "expect_verdict": "EmptyV", "expect_sealable": False},
    # WENLI-FOLD P2 #2-#5 boundary probes
    {"id": "adv_25_cjk_quote_strip", "group": "p2_hardening", "text": "問：「若椽全自獨作舍者。」", "context": "", "expect_no_cjk_quote_carriers": True, "expect_sealable": False},
    {"id": "adv_26_tansuo_no_rope", "group": "p2_hardening", "text": "探索未知之理", "context": "", "expect_forbidden_carriers": ["铁索", "索"], "expect_sealable": False},
    {"id": "adv_27_bare_tiesuo_no_seal", "group": "p2_hardening", "text": "铁索", "context": "", "expect_verdict": "QueV", "expect_sealable": False},
    {"id": "adv_28_metaphysical_duan_no_retire", "group": "p2_hardening", "text": "此二我執麁故易斷", "context": "", "expect_not_verdict": "StepRetired", "expect_sealable": False},
)


def all_cases() -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for c in BLIND_REAL_CASES:
        out.append({"id": c["id"], "kind": "blind_real", **c})
    for p in ADVERSARIAL_PROBES:
        out.append({"id": p["id"], "kind": "adversarial", **p})
    return out


def check_disjoint_from_golden() -> list[str]:
    if not GOLDEN_FILE.is_file():
        return [f"Missing golden file: {GOLDEN_FILE.name}"]
    golden = json.loads(GOLDEN_FILE.read_text(encoding="utf-8"))
    golden_texts = {(item.get("context", ""), item["text"]) for item in golden}
    errors: list[str] = []
    for c in BLIND_REAL_CASES:
        if (c["context"], c["text"]) in golden_texts:
            errors.append(f"Leakage: {c['id']} duplicates golden_20_cases.json")
    return errors


def emit_inputs(out_path: Path) -> None:
    lines = [
        json.dumps({"text": c["text"], "context": c["context"]}, ensure_ascii=False)
        for c in all_cases()
    ]
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_wasm_batch(cases: list[dict[str, Any]], wasm_path: Path) -> list[dict[str, Any]]:
    payload = json.dumps(
        [{"text": c["text"], "context": c["context"]} for c in cases],
        ensure_ascii=False,
    )
    js_driver = r"""
import fs from 'node:fs';
const [wasmPath] = process.argv.slice(1);
const rawIn = fs.readFileSync(0, 'utf8');
const items = JSON.parse(rawIn);
const wasmBytes = fs.readFileSync(wasmPath);
const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  throw new Error('WASM imports must be empty, got ' + JSON.stringify(imports));
}
const inst = new WebAssembly.Instance(mod, {});
const { memory, daoli_alloc, daoli_reset, daoli_invoke } = inst.exports;
const enc = new TextEncoder();
const dec = new TextDecoder('utf-8', { fatal: true });
function invoke(op, str) {
  daoli_reset();
  const bytes = enc.encode(str);
  const ptr = daoli_alloc(bytes.length) >>> 0;
  new Uint8Array(memory.buffer, ptr, bytes.length).set(bytes);
  const packed = BigInt.asUintN(64, daoli_invoke(op, ptr, bytes.length));
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  return dec.decode(new Uint8Array(memory.buffer, outPtr, outLen));
}
for (const item of items) {
  process.stdout.write(invoke(17, JSON.stringify(item)) + '\n');
}
"""
    proc = subprocess.run(
        ["node", "--no-maglev", "--input-type=module", "-e", js_driver, str(wasm_path)],
        input=payload,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"WASM batch execution failed: {proc.stderr.strip() or proc.stdout.strip()}")
    rows = [line for line in proc.stdout.splitlines() if line.strip()]
    if len(rows) != len(cases):
        raise RuntimeError(f"WASM returned {len(rows)} rows for {len(cases)} cases")
    return [json.loads(r) for r in rows]


def verify_probe_expectations(cases: list[dict[str, Any]], results: list[dict[str, Any]]) -> list[str]:
    failures: list[str] = []
    for case, res in zip(cases, results):
        cid = case["id"]
        if res.get("schema_version") != "wenli-abduce-v1" or res.get("ok") is not True:
            failures.append(f"{cid}: invalid schema header")
        if "expect_sealable" in case and res["mode"]["sealable"] != case["expect_sealable"]:
            failures.append(f"{cid}: expected sealable={case['expect_sealable']}, got {res['mode']['sealable']}")
        if "expect_verdict" in case and res["verdict"]["kind"] != case["expect_verdict"]:
            failures.append(f"{cid}: expected verdict={case['expect_verdict']}, got {res['verdict']['kind']}")
        if "expect_not_verdict" in case and res["verdict"]["kind"] == case["expect_not_verdict"]:
            failures.append(f"{cid}: expected verdict != {case['expect_not_verdict']}, got {res['verdict']['kind']}")
        if case.get("expect_no_cjk_quote_carriers"):
            bad_chars = ("「", "」", "『", "』", "《", "》", "“", "”", "‘", "’", "（", "）", "【", "】", "〈", "〉")
            for c in res.get("skeleton", {}).get("carriers", []):
                cname = c.get("name", "")
                if any(ch in cname for ch in bad_chars):
                    failures.append(f"{cid}: CJK punctuation leaked into carrier `{cname}`")
        if "expect_forbidden_carriers" in case:
            got_names = {c.get("name", "") for c in res.get("skeleton", {}).get("carriers", [])}
            for bad_c in case["expect_forbidden_carriers"]:
                if bad_c in got_names:
                    failures.append(f"{cid}: forbidden spurious carrier `{bad_c}` present")
        if "expect_mode" in case and res["mode"]["base"] != case["expect_mode"]:
            failures.append(f"{cid}: expected mode={case['expect_mode']}, got {res['mode']['base']}")
        if "expect_not_mode" in case and res["mode"]["base"] == case["expect_not_mode"]:
            failures.append(f"{cid}: expected mode != {case['expect_not_mode']}, got {res['mode']['base']}")
        if case.get("expect_negated_false"):
            if any(cl.get("negated") for cl in res.get("clauses", [])):
                failures.append(f"{cid}: rhetorical exception leaked negated=true")
        if case.get("expect_ru") and "如" not in res.get("unmapped_yet", []):
            failures.append(f"{cid}: Rule 2 `如` lost from unmapped_yet")
        if "expect_idioms" in case:
            got_idioms = set(res.get("idioms_protected", []))
            for idm in case["expect_idioms"]:
                if idm not in got_idioms:
                    failures.append(f"{cid}: idiom `{idm}` not protected")
        if case.get("expect_fw1") and not res.get("fw1_finite_eternal_blocked"):
            failures.append(f"{cid}: FW1 finite->eternal not blocked")
        if case.get("expect_meta_fork") and not res.get("meta_forks"):
            failures.append(f"{cid}: bare `当` meta_fork missing")
        if case.get("expect_no_meta_fork") and res.get("meta_forks"):
            failures.append(f"{cid}: safe compound triggered spurious meta_fork")
        if "expect_pruned_to" in case:
            mfs = res.get("meta_forks", [])
            if not mfs or mfs[0].get("pruned_to") != case["expect_pruned_to"]:
                failures.append(f"{cid}: expected pruned_to={case['expect_pruned_to']}, got {mfs}")
    return failures


def compare_lean_wasm(cases: list[dict[str, Any]], lean_rows: list[dict[str, Any]], wasm_rows: list[dict[str, Any]]) -> list[str]:
    diffs: list[str] = []
    if len(lean_rows) != len(cases) or len(wasm_rows) != len(cases):
        return [f"Count mismatch: cases={len(cases)}, lean={len(lean_rows)}, wasm={len(wasm_rows)}"]
    for case, l_raw, w_obj in zip(cases, lean_rows, wasm_rows):
        l_obj = l_raw["output"] if ("output" in l_raw and "schema_version" not in l_raw) else l_raw
        if l_obj != w_obj:
            changed_keys = [k for k in sorted(set(l_obj) | set(w_obj)) if l_obj.get(k) != w_obj.get(k)]
            diffs.append(f"{case['id']}: Lean != WASM on keys {changed_keys}")
    return diffs


def summarize_blind_real(cases: list[dict[str, Any]], rows: list[dict[str, Any]]) -> dict[str, Any]:
    verdicts: dict[str, int] = {}
    modes: dict[str, int] = {}
    sealable_count = 0
    ru_total = 0
    ru_preserved = 0
    s3_count = 0
    fw1_count = 0
    dang_count = 0
    anon_total = 0
    idiom_total = 0
    per_case: list[dict[str, Any]] = []
    for case, res in zip(cases, rows):
        if case["kind"] != "blind_real":
            continue
        vk = res["verdict"]["kind"]
        mb = res["mode"]["base"]
        verdicts[vk] = verdicts.get(vk, 0) + 1
        modes[mb] = modes.get(mb, 0) + 1
        if res["mode"]["sealable"]:
            sealable_count += 1
        if "如" in case["text"]:
            ru_total += 1
            if "如" in res.get("unmapped_yet", []):
                ru_preserved += 1
        if res["mode"]["stratum"] == "S3":
            s3_count += 1
        if res.get("fw1_finite_eternal_blocked"):
            fw1_count += 1
        if res.get("meta_forks"):
            dang_count += 1
        anons = [c["name"] for c in res["skeleton"]["carriers"] if c["kind"] == "anonCarrier"]
        anon_total += len(anons)
        idiom_total += len(res.get("idioms_protected", []))
        per_case.append({
            "id": case["id"],
            "source": case["source"],
            "verdict": vk,
            "mode": res["mode"]["stratum"],
            "sealable": res["mode"]["sealable"],
            "debts": len(res["open_debts"]),
            "discharged": len(res["discharged_witnesses"]),
            "anons": len(anons),
            "idioms": res.get("idioms_protected", []),
            "unmapped_yet": res.get("unmapped_yet", []),
            "fw1": res.get("fw1_finite_eternal_blocked", False),
        })
    return {
        "blind_real_count": len(per_case),
        "verdict_counts": verdicts,
        "mode_counts": modes,
        "sealable_count": sealable_count,
        "ru_total": ru_total,
        "ru_preserved": ru_preserved,
        "s3_isolated_count": s3_count,
        "fw1_blocked_count": fw1_count,
        "dang_meta_fork_count": dang_count,
        "anon_carriers_total": anon_total,
        "idioms_protected_total": idiom_total,
        "per_case": per_case,
    }


def check_repo_hygiene() -> dict[str, Any]:
    results: dict[str, Any] = {}
    kernel_candidates = [
        REPO_ROOT / "daoli-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm",
        REPO_ROOT / "daoli-wasm" / "web" / "dist" / "daoli_kernel_wasm.wasm",
    ]
    kernel_hashes: dict[str, str] = {}
    for kp in kernel_candidates:
        if kp.is_file():
            h = hashlib.sha256(kp.read_bytes()).hexdigest()
            kernel_hashes[str(kp.relative_to(REPO_ROOT))] = h
    results["kernel_wasm_hashes"] = kernel_hashes
    results["kernel_wasm_ok"] = all(h == FROZEN_KERNEL_SHA256 for h in kernel_hashes.values())

    for py_path in HERE.glob("*.py"):
        txt = py_path.read_text(encoding="utf-8")
        if PATH_LEAK in txt:
            results["path_leak_error"] = f"{py_path.name} contains absolute home path"
    return results


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--emit-inputs", type=Path, default=None, help="Write JSONL inputs for Main.lean --batch")
    ap.add_argument("--lean-jsonl", type=Path, default=None, help="Path to Lean Main.lean --batch JSONL output")
    ap.add_argument("--golden-lean-jsonl", type=Path, default=None, help="Optional Lean JSONL output for golden_20_cases.json")
    ap.add_argument("--wasm", type=Path, default=DEFAULT_WASM, help="Path to daoli_cgg_wasm.wasm")
    ap.add_argument("--summary-out", type=Path, default=None, help="Optional JSON summary output path")
    args = ap.parse_args(argv)

    cases = all_cases()
    disjoint_errs = check_disjoint_from_golden()
    if disjoint_errs:
        print(json.dumps({"status": "failed", "errors": disjoint_errs}, ensure_ascii=False, indent=2))
        return 1

    if args.emit_inputs is not None:
        emit_inputs(args.emit_inputs)
        print(f"Emitted {len(cases)} cases to {args.emit_inputs}")
        if args.lean_jsonl is None and not args.wasm.is_file():
            return 0

    if not args.wasm.is_file():
        print(json.dumps({"status": "waiting_wasm", "missing": str(args.wasm.name)}, ensure_ascii=False))
        return 2

    wasm_rows = run_wasm_batch(cases, args.wasm)
    probe_failures = verify_probe_expectations(cases, wasm_rows)

    lean_diff_errors: list[str] = []
    if args.lean_jsonl is not None:
        lean_lines = [line for line in args.lean_jsonl.read_text(encoding="utf-8").splitlines() if line.strip()]
        lean_rows = [json.loads(line) for line in lean_lines]
        lean_diff_errors.extend(compare_lean_wasm(cases, lean_rows, wasm_rows))

    golden_diff_errors: list[str] = []
    if args.golden_lean_jsonl is not None:
        golden_cases = json.loads(GOLDEN_FILE.read_text(encoding="utf-8"))
        golden_wasm = run_wasm_batch(golden_cases, args.wasm)
        g_lean_rows = [json.loads(line) for line in args.golden_lean_jsonl.read_text(encoding="utf-8").splitlines() if line.strip()]
        golden_diff_errors.extend(compare_lean_wasm(
            [{"id": g["id"]} for g in golden_cases],
            g_lean_rows,
            golden_wasm,
        ))

    blind_summary = summarize_blind_real(cases, wasm_rows)
    hygiene = check_repo_hygiene()
    all_errors = probe_failures + lean_diff_errors + golden_diff_errors
    if not hygiene.get("kernel_wasm_ok", True):
        all_errors.append(f"Frozen kernel SHA-256 mismatch: {hygiene['kernel_wasm_hashes']}")
    if "path_leak_error" in hygiene:
        all_errors.append(hygiene["path_leak_error"])

    report = {
        "status": "passed" if not all_errors else "failed",
        "total_cases": len(cases),
        "blind_real_count": blind_summary["blind_real_count"],
        "adversarial_probe_count": len(ADVERSARIAL_PROBES),
        "lean_diff_checked": args.lean_jsonl is not None,
        "golden_diff_checked": args.golden_lean_jsonl is not None,
        "errors": all_errors,
        "blind_summary": blind_summary,
        "hygiene": hygiene,
    }
    if args.summary_out is not None:
        args.summary_out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0 if not all_errors else 1


if __name__ == "__main__":
    raise SystemExit(main())
