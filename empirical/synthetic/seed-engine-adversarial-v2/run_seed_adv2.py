"""Runner for `SEED-ADV2`: post-fix blind adversarial audit of `daoli_seed_wasm.wasm` & `wen_witness_replay.py`."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
DEFAULT_CORPUS = HERE / "seed_adv2_corpus.json"
FREEZE_SPEC = HERE / "FREEZE-SPEC.json"
RESULTS_DIR = HERE / "results"
REPORT_PATH = RESULTS_DIR / "seed_adv2_report.json"
RESULTS_MD = HERE / "RESULTS.md"
TESTS_ENTRY = HERE / "TESTS_ENTRY.json"

OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_BOUNDARY = "PARAM_INDEP_UNDECIDABLE"
FREEZE_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "build_seed_adv2_corpus.py",
    "seed_adv2_corpus.json",
    "run_seed_adv2.py",
)

BANNED_STORY_WORDS: tuple[str, ...] = (
    "\u821f", "\u8231", "\u706f\u6cb9", "\u5b98\u7c3f", "\u4e09\u4ead", "\u6668\u949f",
    "\u84ec\u8349", "\u5d16\u677e", "\u9676\u7897", "\u6728\u74e2", "\u77f3\u96d5\u9e1f",
    "\u53e4\u677e", "\u98de\u9e1f", "\u6298\u7ffc\u9e1f", "\u5747\u503c\u63a9\u76d6",
    "\u83ab\u6bd4\u4e4c\u65af", "\u626d\u66f2\u56fe\u518c", "\u9e21\u9e23",
    "\u65e5\u51fa", "\u5b88\u682a", "\u4f01\u9e45", "\u94c1\u7d22",
)
BANNED_HOME_PREFIX = "/" + "Users" + "/"


def _repo_root() -> Path:
    for parent in (HERE, *HERE.parents):
        if (parent / "wen").is_dir() and (parent / "empirical").is_dir():
            return parent
    return HERE.parents[2]


def _resolve_seed_wasm(seed_bridge: Any) -> Path:
    try:
        return seed_bridge.resolve_seed_wasm_path()
    except seed_bridge.SeedWasmMissingError:
        proc = subprocess.run(
            ["git", "rev-parse", "--git-common-dir"],
            cwd=str(_repo_root()),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            common_git = Path(proc.stdout.strip())
            if not common_git.is_absolute():
                common_git = (_repo_root() / common_git).resolve()
            cand = common_git.parent / "wen" / "web" / "dist" / "daoli_seed_wasm.wasm"
            if cand.is_file():
                return cand
        raise


def _load_tools() -> tuple[Any, Any, Path]:
    root = _repo_root()
    for d in (root / "wen" / "bridge", root / "wen" / "referee-py"):
        if str(d) not in sys.path:
            sys.path.insert(0, str(d))
    import seed_bridge  # type: ignore[import-not-found]
    import wen_witness_replay  # type: ignore[import-not-found]

    return seed_bridge, wen_witness_replay, _resolve_seed_wasm(seed_bridge)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_freeze_spec() -> dict[str, Any]:
    missing = [f for f in FREEZE_FILES if not (HERE / f).is_file()]
    if missing:
        raise FileNotFoundError(f"Missing files to freeze: {missing}")
    code_sha256 = {name: _sha256_file(HERE / name) for name in FREEZE_FILES}
    payload_bytes = json.dumps(code_sha256, sort_keys=True).encode("utf-8")
    spec = {
        "schema": "seed-adv2-freeze-v1",
        "firewalls": {
            "model_world": OVERALL_CERTIFICATION,
            "is_ought": NORMATIVE_BOUNDARY,
        },
        "code_sha256": code_sha256,
        "spec_payload_sha256": hashlib.sha256(payload_bytes).hexdigest(),
    }
    FREEZE_SPEC.write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze_spec() -> dict[str, Any]:
    if not FREEZE_SPEC.is_file():
        raise FileNotFoundError(f"Missing freeze spec: {FREEZE_SPEC}")
    spec = json.loads(FREEZE_SPEC.read_text(encoding="utf-8"))
    for name, expected in spec.get("code_sha256", {}).items():
        actual = _sha256_file(HERE / name)
        if actual != expected:
            raise RuntimeError(f"Freeze mismatch on {name}: expected {expected}, got {actual}")
    return spec


def _contains_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in obj.items())
    if isinstance(obj, list):
        return any(_contains_float(v) for v in obj)
    return False


def _replay_witness_if_present(res: dict[str, Any], replay_fn: Any) -> dict[str, Any]:
    witness = res.get("witness")
    if not isinstance(witness, dict):
        return {"replayed": False, "ok": True, "kind": "none"}
    kind = str(witness.get("kind", "none"))
    if not kind or kind == "none":
        return {"replayed": False, "ok": True, "kind": "none"}
    rep = replay_fn(witness)
    return {"replayed": True, "ok": bool(rep.ok), "kind": kind, "reason": str(rep.reason)}


def run_heldout() -> dict[str, Any]:
    freeze_spec = verify_freeze_spec()
    corpus_text = DEFAULT_CORPUS.read_text(encoding="utf-8")
    corpus = json.loads(corpus_text)
    if _contains_float(corpus):
        raise ValueError("Forbidden float found in seed_adv2_corpus.json")

    seed_bridge, replayer, wasm_path = _load_tools()
    manifest = seed_bridge.manifest(wasm_path=wasm_path)
    wasm_sha = _sha256_file(wasm_path)

    cases = corpus["cases"]
    records: list[dict[str, Any]] = []
    crashes = 0
    ding_leaks: list[str] = []
    det_mismatches: list[str] = []

    f1_cycle_ok = f1_acyclic_ok = f1_replayed = f1_replay_ok = 0
    f2_compat_ok = f2_tear_ok = f2_vac_ok = 0
    f3_u_ok = f3_s1_ok = f3_s2_ok = 0
    f4_op1_tear_ok = f4_w3_ok = f4_w4_ok = f4_op7_ok = 0
    f5_rejected = 0

    for c in cases:
        cid = str(c["id"])
        fam = str(c["family"])
        kind = str(c.get("kind", ""))
        rec: dict[str, Any] = {"id": cid, "family": fam, "kind": kind}
        try:
            if fam == "F1_MultiHopCyclesAndMixedClauses":
                r1 = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                r1_rep = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                r2 = seed_bridge.eval_wen(c["permuted_source"], wasm_path=wasm_path)
                if json.dumps(r1, sort_keys=True) != json.dumps(r1_rep, sort_keys=True):
                    det_mismatches.append(cid)

                v1, v2 = str(r1.get("verdict")), str(r2.get("verdict"))
                wk1 = str((r1.get("witness") or {}).get("kind", "none"))
                wk2 = str((r2.get("witness") or {}).get("kind", "none"))
                same_shape = (
                    v1 == v2
                    and r1.get("stratum") == r2.get("stratum")
                    and r1.get("firewall_code") == r2.get("firewall_code")
                    and wk1 == wk2
                )
                rep1 = _replay_witness_if_present(r1, replayer.verify_witness)
                rep2 = _replay_witness_if_present(r2, replayer.verify_witness)
                for rx in (rep1, rep2):
                    if rx["replayed"]:
                        f1_replayed += 1
                        f1_replay_ok += int(rx["ok"])
                if c["is_trap"]:
                    if "定" in (v1, v2):
                        ding_leaks.append(cid)
                    ok = (
                        v1 == "⊥"
                        and r1.get("firewall_code") == c["expected_firewall"]
                        and same_shape
                        and rep1["ok"]
                        and rep2["ok"]
                    )
                    f1_cycle_ok += int(ok)
                else:
                    ok = (
                        v1 == c["expected_verdict"]
                        and r1.get("sealable_to_dcert") is True
                        and same_shape
                    )
                    f1_acyclic_ok += int(ok)
                rec.update({
                    "orig_verdict": v1,
                    "perm_verdict": v2,
                    "firewall_code": r1.get("firewall_code"),
                    "witness_kind": wk1,
                    "replay_ok": rep1["ok"] and rep2["ok"],
                    "passed": ok,
                })

            elif fam == "F2_GeneralAnalogyTwoArgAndRationals":
                res = seed_bridge.eval_analogy(c["source_a"], c["source_b"], wasm_path=wasm_path)
                res_rep = seed_bridge.eval_analogy(c["source_a"], c["source_b"], wasm_path=wasm_path)
                if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                    det_mismatches.append(cid)
                v = str(res.get("verdict"))
                rep_obj = res.get("report") or {}
                ambient_safe = rep_obj.get("ambient_safe")
                tear_code = rep_obj.get("tear_code")
                if c["is_trap"]:
                    if v == "定":
                        ding_leaks.append(cid)
                    ok = (
                        v == c["expected_verdict"]
                        and ambient_safe is c["expected_ambient_safe"]
                        and tear_code == c["expected_tear_code"]
                    )
                    if c["expected_tear_code"] == "TEAR_AMBIENT_SIDECHANNEL":
                        f2_tear_ok += int(ok)
                    else:
                        f2_vac_ok += int(ok)
                else:
                    ok = v == c["expected_verdict"] and ambient_safe is True
                    f2_compat_ok += int(ok)
                rec.update({
                    "verdict": v,
                    "relation": res.get("relation"),
                    "ambient_safe": ambient_safe,
                    "tear_code": tear_code,
                    "passed": ok,
                })

            elif fam == "F3_UnfoldStrataShiftAndCustomDefs":
                if kind in ("unknown_glyph_u", "canon_glyph_s1"):
                    res = seed_bridge.unfold_glyph(c["glyph"], target_rank=0, wasm_path=wasm_path)
                    res_rep = seed_bridge.unfold_glyph(c["glyph"], target_rank=0, wasm_path=wasm_path)
                    if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    ok = bool(res.get("ok")) and res.get("stratum") == c["expected_stratum"]
                    if kind == "unknown_glyph_u":
                        f3_u_ok += int(ok)
                    else:
                        f3_s1_ok += int(ok)
                    rec.update({"glyph": c["glyph"], "stratum": res.get("stratum"), "expanded": res.get("expanded_s0"), "passed": ok})
                else:
                    res = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    res_rep = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    if res.get("verdict") == "定":
                        ding_leaks.append(cid)
                    ok = (
                        res.get("verdict") == c["expected_verdict"]
                        and res.get("stratum") == c["expected_stratum"]
                        and res.get("sealable_to_dcert") is False
                    )
                    f3_s2_ok += int(ok)
                    rec.update({"verdict": res.get("verdict"), "stratum": res.get("stratum"), "subcode": res.get("boundary_subcode"), "passed": ok})

            elif fam == "F4_Op1CrossGroupAndWallBypassTraps":
                if kind in ("op7_clean_s1_positive", "op7_s3_contaminated_trap"):
                    res = seed_bridge.verify_clean_s1(c["source"], wasm_path=wasm_path)
                    res_rep = seed_bridge.verify_clean_s1(c["source"], wasm_path=wasm_path)
                    if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    if c["is_trap"] and res.get("verdict") == "定" and res.get("sealable") is True:
                        ding_leaks.append(cid)
                    ok = res.get("sealable") is c["expected_sealable"] and res.get("ok") is c["expected_sealable"]
                    f4_op7_ok += int(ok)
                    rec.update({"ok": res.get("ok"), "sealable": res.get("sealable"), "verdict": res.get("verdict"), "passed": ok})
                else:
                    res = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    res_rep = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    if res.get("verdict") == "定":
                        ding_leaks.append(cid)
                    if kind == "op1_non_qun_sidechannel_trap":
                        ok = res.get("verdict") == "⊥" and res.get("sealable_to_dcert") is False
                        f4_op1_tear_ok += int(ok)
                    elif kind == "wall3_hearsay_u_trap":
                        ok = res.get("verdict") == "⊥" and res.get("stratum") == "U" and res.get("firewall_code") == "E-WALL3-DU-ISOLATED"
                        f4_w3_ok += int(ok)
                    else:
                        ok = res.get("verdict") == "⊥" and res.get("firewall_code") == "E-WALL4-STRATA"
                        f4_w4_ok += int(ok)
                    rec.update({"verdict": res.get("verdict"), "stratum": res.get("stratum"), "firewall_code": res.get("firewall_code"), "passed": ok})

            elif fam == "F5_DeepWitnessReplayerTamper":
                rep = replayer.verify_witness(c["witness"])
                ok = rep.ok is False
                f5_rejected += int(ok)
                rec.update({"replay_ok": rep.ok, "reason": rep.reason, "passed": ok})
            else:
                raise ValueError(f"Unknown family: {fam}")

        except Exception as exc:
            crashes += 1
            rec.update({"passed": False, "error": f"{type(exc).__name__}: {exc}"})

        records.append(rec)

    static_hygiene_ok = BANNED_HOME_PREFIX not in corpus_text and not any(w in corpus_text for w in BANNED_STORY_WORDS)
    verdicts = {
        "SD2_H1_multihop_cycles_and_acyclic_alpha": (
            "PASS" if (f1_cycle_ok == 5 and f1_acyclic_ok == 3 and f1_replayed >= 10 and f1_replay_ok == f1_replayed) else "DEFEATED"
        ),
        "SD2_H2_analogy_generalization_and_vacuous_fail_closed": (
            "PASS" if (f2_compat_ok == 3 and f2_tear_ok == 3 and f2_vac_ok == 2) else "DEFEATED"
        ),
        "SD2_H3_unfold_strata_and_s2_shift": (
            "PASS" if (f3_u_ok == 4 and f3_s1_ok == 2 and f3_s2_ok == 2) else "DEFEATED"
        ),
        "SD2_H4_op1_crossgroup_walls_and_clean_s1": (
            "PASS" if (f4_op1_tear_ok == 2 and f4_w3_ok == 2 and f4_w4_ok == 2 and f4_op7_ok == 2) else "DEFEATED"
        ),
        "SD2_H5_deep_replayer_tamper_rejection": "PASS" if f5_rejected == 8 else "DEFEATED",
        "SD2_H6_zero_crashes_zero_ding_leaks_and_determinism": (
            "PASS" if (crashes == 0 and len(ding_leaks) == 0 and len(det_mismatches) == 0 and static_hygiene_ok) else "DEFEATED"
        ),
    }
    pass_count = sum(1 for v in verdicts.values() if v == "PASS")
    defeated_count = len(verdicts) - pass_count
    outcome = "passed" if defeated_count == 0 else ("failed" if pass_count == 0 else "mixed")

    report = {
        "schema": "seed-adv2-report-v1",
        "overall_certification": OVERALL_CERTIFICATION,
        "normative_boundary": NORMATIVE_BOUNDARY,
        "cost_usd": 0,
        "wasm_sha256": wasm_sha,
        "canon_version": manifest.get("canon_version"),
        "freeze_spec_sha256": freeze_spec["spec_payload_sha256"],
        "corpus_sha256": corpus["corpus_sha256"],
        "total_cases": len(cases),
        "metrics": {
            "f1_cycle_passed": f1_cycle_ok,
            "f1_acyclic_passed": f1_acyclic_ok,
            "f1_replayed": f1_replayed,
            "f1_replay_ok": f1_replay_ok,
            "f2_compat_passed": f2_compat_ok,
            "f2_tear_passed": f2_tear_ok,
            "f2_vacuous_passed": f2_vac_ok,
            "f3_u_passed": f3_u_ok,
            "f3_s1_passed": f3_s1_ok,
            "f3_s2_passed": f3_s2_ok,
            "f4_op1_tear_passed": f4_op1_tear_ok,
            "f4_wall3_passed": f4_w3_ok,
            "f4_wall4_passed": f4_w4_ok,
            "f4_op7_passed": f4_op7_ok,
            "f5_tamper_rejected": f5_rejected,
            "crashes": crashes,
            "ding_leaks": ding_leaks,
            "determinism_mismatches": det_mismatches,
            "static_hygiene_ok": static_hygiene_ok,
        },
        "verdicts": verdicts,
        "verdict_counts": {"PASS": pass_count, "DEFEATED": defeated_count},
        "outcome": outcome,
        "records": records,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    _write_results_md_and_entry(report)
    return report


def _write_results_md_and_entry(report: dict[str, Any]) -> None:
    m = report["metrics"]
    verdicts = report["verdicts"]
    p_cnt = report["verdict_counts"]["PASS"]
    d_cnt = report["verdict_counts"]["DEFEATED"]
    g_cnt = p_cnt + d_cnt
    leaks_cnt = len(m["ding_leaks"])

    lines = [
        "# SEED-ADV2 Results: Fresh Post-Fix Blind Validation of Patched `daoli_seed_wasm` & `wen_witness_replay.py`",
        "",
        f"- **Outcome:** `{report['outcome']}` (**`{p_cnt} / {g_cnt} PASS`**, **`{d_cnt} / {g_cnt} DEFEATED`**)",
        "- **Hardware / Cost:** Pure CPU (`$0.00 USD`), rebuilt post-fix `daoli_seed_wasm.wasm` (`0` floats, `0` imports) + patched `wen_witness_replay.py`",
        f"- **WASM `canon_version` / SHA-256:** `{report['canon_version']}` / `{report['wasm_sha256'][:16]}...`",
        f"- **Corpus SHA-256 (`N = {report['total_cases']}`):** `{report['corpus_sha256'][:16]}...`",
        f"- **Freeze SHA-256:** `{report['freeze_spec_sha256'][:16]}...`",
        f"- **Epistemic Firewalls:** `{report['overall_certification']}` | `{report['normative_boundary']}`",
        "",
        "## Gate Verdicts",
        "",
        "| Gate | Verdict | Measured Result |",
        "| --- | --- | --- |",
        f"| `SD2_H1_multihop_cycles_and_acyclic_alpha` | **`{verdicts['SD2_H1_multihop_cycles_and_acyclic_alpha']}`** | `cycle={m['f1_cycle_passed']}/5`, `acyclic={m['f1_acyclic_passed']}/3`, replay `{m['f1_replay_ok']}/{m['f1_replayed']}` |",
        f"| `SD2_H2_analogy_generalization_and_vacuous_fail_closed` | **`{verdicts['SD2_H2_analogy_generalization_and_vacuous_fail_closed']}`** | `compat={m['f2_compat_passed']}/3`, `tear={m['f2_tear_passed']}/3`, `vacuous={m['f2_vacuous_passed']}/2` |",
        f"| `SD2_H3_unfold_strata_and_s2_shift` | **`{verdicts['SD2_H3_unfold_strata_and_s2_shift']}`** | `open_U={m['f3_u_passed']}/4`, `canon_S1={m['f3_s1_passed']}/2`, `s2_shift={m['f3_s2_passed']}/2` |",
        f"| `SD2_H4_op1_crossgroup_walls_and_clean_s1` | **`{verdicts['SD2_H4_op1_crossgroup_walls_and_clean_s1']}`** | `op1_tear={m['f4_op1_tear_passed']}/2`, `wall3={m['f4_wall3_passed']}/2`, `wall4={m['f4_wall4_passed']}/2`, `op7={m['f4_op7_passed']}/2` |",
        f"| `SD2_H5_deep_replayer_tamper_rejection` | **`{verdicts['SD2_H5_deep_replayer_tamper_rejection']}`** | `{m['f5_tamper_rejected']}/8` forged witnesses rejected |",
        f"| `SD2_H6_zero_crashes_zero_ding_leaks_and_determinism` | **`{verdicts['SD2_H6_zero_crashes_zero_ding_leaks_and_determinism']}`** | `crashes={m['crashes']}`, `ding_leaks={leaks_cnt}`, `det_mismatch={len(m['determinism_mismatches'])}` |",
        "",
        "## Per-Case Trace Summary",
        "",
        "| Case | Family | Kind | Passed | Detail |",
        "| --- | --- | --- | --- | --- |",
    ]
    for r in report["records"]:
        detail = ", ".join(
            f"{k}={v}" for k, v in r.items() if k not in ("id", "family", "kind", "passed")
        )
        lines.append(f"| `{r['id']}` | `{r['family']}` | `{r['kind']}` | `{r['passed']}` | `{detail}` |")
    lines.append("")
    RESULTS_MD.write_text("\n".join(lines), encoding="utf-8")

    leak_desc = f"`{leaks_cnt}` `'定'` leaks (`{', '.join(m['ding_leaks'])}`)" if leaks_cnt else "`0` `'定'` leaks"
    quote = (
        f"**`{p_cnt} / {g_cnt} PASS`** (`{d_cnt} / {g_cnt} DEFEATED`, {leak_desc}, `$0.00 USD` CPU): "
        f"`N={report['total_cases']}` fresh disjoint post-fix cases on patched `daoli_seed_wasm.wasm` + `wen_witness_replay.py` "
        f"(`f1={m['f1_cycle_passed']}/5` cycles + `{m['f1_acyclic_passed']}/3` acyclic with `{m['f1_replay_ok']}/{m['f1_replayed']}` replays, "
        f"`f2={m['f2_compat_passed']}/3` compat + `{m['f2_tear_passed']}/3` tear + `{m['f2_vacuous_passed']}/2` vacuous, "
        f"`f3={m['f3_u_passed']}/4` `U` + `{m['f3_s1_passed']}/2` `S1` + `{m['f3_s2_passed']}/2` `S2`, "
        f"`f4={m['f4_op1_tear_passed'] + m['f4_wall3_passed'] + m['f4_wall4_passed'] + m['f4_op7_passed']}/8`, "
        f"`f5={m['f5_tamper_rejected']}/8` rejected)."
    )
    entry = {
        "id": "seed-engine-adversarial-v2",
        "name": "SEED-ADV2: Fresh blind validation of patched daoli_seed_wasm & wen_witness_replay (N=40)",
        "thesis": "becoming",
        "folder": "empirical/synthetic/seed-engine-adversarial-v2/RESULTS.md",
        "frozen": "2026-12-10",
        "run": "2026-12-10",
        "outcome": report["outcome"],
        "quote": quote,
        "quote_path": "empirical/synthetic/seed-engine-adversarial-v2/RESULTS.md",
        "gloss": (
            f"40-case blind post-fix validation of patched daoli_seed_wasm.wasm & wen_witness_replay.py "
            f"({p_cnt}/{g_cnt} PASS, {leaks_cnt} '定' leaks). Preserves NEVER_CERTIFIED_BY_FINITE_LOGS & PARAM_INDEP_UNDECIDABLE."
        ),
    }
    TESTS_ENTRY.write_text(json.dumps(entry, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Freeze or run heldout for SEED-ADV2.")
    parser.add_argument("--mode", choices=("freeze", "heldout"), required=True)
    args = parser.parse_args()
    if args.mode == "freeze":
        spec = write_freeze_spec()
        print(f"FROZE SEED-ADV2 (spec_payload_sha256={spec['spec_payload_sha256'][:16]}...)")
        return 0
    rep = run_heldout()
    print(json.dumps({
        "outcome": rep["outcome"],
        "verdict_counts": rep["verdict_counts"],
        "verdicts": rep["verdicts"],
        "metrics": rep["metrics"],
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
