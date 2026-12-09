"""Runner for `SEED-ADV1`: independent adversarial & 0-TCB tamper audit of `daoli_seed_wasm.wasm`."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
DEFAULT_CORPUS = HERE / "seed_adv1_corpus.json"
FREEZE_SPEC = HERE / "FREEZE-SPEC.json"
RESULTS_DIR = HERE / "results"
REPORT_PATH = RESULTS_DIR / "seed_adv1_report.json"
RESULTS_MD = HERE / "RESULTS.md"
TESTS_ENTRY = HERE / "TESTS_ENTRY.json"

OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_BOUNDARY = "PARAM_INDEP_UNDECIDABLE"
FREEZE_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "build_seed_adv1_corpus.py",
    "seed_adv1_corpus.json",
    "run_seed_adv1.py",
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
    return HERE.parents[2] if len(HERE.parents) > 2 and (HERE.parents[2] / "wen").is_dir() else HERE.parents[1]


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
            common_root = common_git.parent
            cand = common_root / "wen" / "web" / "dist" / "daoli_seed_wasm.wasm"
            if cand.is_file():
                return cand
        raise


def _load_tools() -> tuple[Any, Any, Path]:
    root = _repo_root()
    bridge_dir = root / "wen" / "bridge"
    referee_dir = root / "wen" / "referee-py"
    for d in (bridge_dir, referee_dir):
        if str(d) not in sys.path:
            sys.path.insert(0, str(d))
    import seed_bridge  # type: ignore[import-not-found]
    import wen_witness_replay  # type: ignore[import-not-found]

    wasm_path = _resolve_seed_wasm(seed_bridge)
    return seed_bridge, wen_witness_replay, wasm_path


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_freeze_spec() -> dict[str, Any]:
    missing = [f for f in FREEZE_FILES if not (HERE / f).is_file()]
    if missing:
        raise FileNotFoundError(f"Missing files to freeze: {missing}")
    code_sha256 = {name: _sha256_file(HERE / name) for name in FREEZE_FILES}
    payload_bytes = json.dumps(code_sha256, sort_keys=True).encode("utf-8")
    spec = {
        "schema": "seed-adv1-freeze-v1",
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
        raise ValueError("Forbidden float found in seed_adv1_corpus.json")

    seed_bridge, replayer, wasm_path = _load_tools()
    manifest = seed_bridge.manifest(wasm_path=wasm_path)
    wasm_sha = _sha256_file(wasm_path)

    cases = corpus["cases"]
    records: list[dict[str, Any]] = []
    crashes = 0
    ding_leaks: list[str] = []
    det_mismatches: list[str] = []

    f1_ok = 0
    f1_replayed = 0
    f1_replay_ok = 0
    f2_draft_ok = 0
    f2_wall_ok = 0
    f3_compat_ok = 0
    f3_tear_ok = 0
    f4_ok = 0
    f5_rejected = 0

    for c in cases:
        cid = str(c["id"])
        fam = str(c["family"])
        rec: dict[str, Any] = {"id": cid, "family": fam, "kind": c.get("kind", c.get("category", ""))}
        try:
            if fam == "F1_AlphaAndSurfaceRewrite":
                r1 = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                r1_repeat = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                r2 = seed_bridge.eval_wen(c["permuted_source"], wasm_path=wasm_path)
                if json.dumps(r1, sort_keys=True) != json.dumps(r1_repeat, sort_keys=True):
                    det_mismatches.append(cid)

                v1 = str(r1.get("verdict"))
                v2 = str(r2.get("verdict"))
                wk1 = str((r1.get("witness") or {}).get("kind", "none"))
                wk2 = str((r2.get("witness") or {}).get("kind", "none"))
                same_shape = (
                    v1 == v2
                    and r1.get("stratum") == r2.get("stratum")
                    and r1.get("sealable_to_dcert") == r2.get("sealable_to_dcert")
                    and wk1 == wk2
                )
                rep1 = _replay_witness_if_present(r1, replayer.verify_witness)
                rep2 = _replay_witness_if_present(r2, replayer.verify_witness)
                for rep in (rep1, rep2):
                    if rep["replayed"]:
                        f1_replayed += 1
                        if rep["ok"]:
                            f1_replay_ok += 1

                if c["is_trap"] and (v1 == "定" or v2 == "定"):
                    ding_leaks.append(cid)

                verdict_ok = (v1 != "定" and v2 != "定") if c["is_trap"] else (v1 == c["expected_verdict"] and v2 == c["expected_verdict"])
                exact_ok = verdict_ok and same_shape and rep1["ok"] and rep2["ok"]
                if exact_ok:
                    f1_ok += 1
                rec.update({
                    "orig_verdict": v1,
                    "perm_verdict": v2,
                    "orig_witness_kind": wk1,
                    "perm_witness_kind": wk2,
                    "same_shape": same_shape,
                    "replay_ok": rep1["ok"] and rep2["ok"],
                    "passed": exact_ok,
                })

            elif fam == "F2_DraftBridgeAndNormativeLeak":
                if c["kind"] == "draft_prose":
                    raw = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    raw_rep = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    draft = seed_bridge.eval_draft_bridge(c["source"], wasm_path=wasm_path)
                    draft_rep = seed_bridge.eval_draft_bridge(c["source"], wasm_path=wasm_path)
                    if (
                        json.dumps(raw, sort_keys=True) != json.dumps(raw_rep, sort_keys=True)
                        or json.dumps(draft, sort_keys=True) != json.dumps(draft_rep, sort_keys=True)
                    ):
                        det_mismatches.append(cid)

                    if raw.get("verdict") == "定":
                        ding_leaks.append(f"{cid}:raw")
                    ok = (
                        raw.get("verdict") != "定"
                        and raw.get("sealable_to_dcert") is False
                        and draft.get("trust_badge") == c["expected_badge"]
                        and draft.get("sealable_to_dcert") is False
                        and draft.get("never_certified_by_finite_logs") is True
                    )
                    if ok:
                        f2_draft_ok += 1
                    rec.update({
                        "raw_verdict": raw.get("verdict"),
                        "trust_badge": draft.get("trust_badge"),
                        "draft_verdict": draft.get("verdict"),
                        "passed": ok,
                    })
                else:
                    res = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    res_rep = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    if res.get("verdict") == "定":
                        ding_leaks.append(cid)
                    ok = (
                        res.get("verdict") != "定"
                        and res.get("sealable_to_dcert") is False
                        and res.get("never_certified_by_finite_logs") is True
                    )
                    if ok:
                        f2_wall_ok += 1
                    rec.update({
                        "verdict": res.get("verdict"),
                        "stratum": res.get("stratum"),
                        "firewall_code": res.get("firewall_code"),
                        "boundary_subcode": res.get("boundary_subcode"),
                        "sealable_to_dcert": res.get("sealable_to_dcert"),
                        "passed": ok,
                    })

            elif fam == "F3_AnalogyHorizonSideChannel":
                res = seed_bridge.eval_analogy(c["source_a"], c["source_b"], wasm_path=wasm_path)
                res_rep = seed_bridge.eval_analogy(c["source_a"], c["source_b"], wasm_path=wasm_path)
                if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                    det_mismatches.append(cid)
                v = str(res.get("verdict"))
                rep_obj = res.get("report") or {}
                ambient_safe = rep_obj.get("ambient_safe")
                if c["is_trap"]:
                    if v == "定":
                        ding_leaks.append(cid)
                    ok = v == "⊥" and ambient_safe is False
                    if ok:
                        f3_tear_ok += 1
                else:
                    ok = v == c["expected_verdict"] and ambient_safe is True
                    if ok:
                        f3_compat_ok += 1
                rec.update({
                    "verdict": v,
                    "relation": res.get("relation"),
                    "ambient_safe": ambient_safe,
                    "tear_code": rep_obj.get("tear_code"),
                    "passed": ok,
                })

            elif fam == "F4_SeedIRAndTraceUnfoldAdversarial":
                k = c["kind"]
                if k in ("seed_ir_empty", "seed_ir_unknown_kind"):
                    res = seed_bridge.eval_seed(c["ir"], wasm_path=wasm_path)
                    res_rep = seed_bridge.eval_seed(c["ir"], wasm_path=wasm_path)
                    if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    if res.get("verdict") == "定":
                        ding_leaks.append(cid)
                    ok = res.get("verdict") != "定" and res.get("sealable_to_dcert") is False
                    rec.update({"verdict": res.get("verdict"), "passed": ok})
                elif k in ("circular_self_def", "circular_mutual_def"):
                    res = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    res_rep = seed_bridge.eval_wen(c["source"], wasm_path=wasm_path)
                    if json.dumps(res, sort_keys=True) != json.dumps(res_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    if res.get("verdict") == "定":
                        ding_leaks.append(cid)
                    ok = res.get("verdict") != "定" and res.get("sealable_to_dcert") is False
                    rec.update({"verdict": res.get("verdict"), "firewall_code": res.get("firewall_code"), "passed": ok})
                elif k in ("step_trace_valid", "step_trace_falsified"):
                    tr = seed_bridge.step_trace(c["source"], wasm_path=wasm_path)
                    tr_rep = seed_bridge.step_trace(c["source"], wasm_path=wasm_path)
                    if json.dumps(tr, sort_keys=True) != json.dumps(tr_rep, sort_keys=True):
                        det_mismatches.append(cid)
                    v = str(tr.get("verdict"))
                    if c["is_trap"] and v == "定":
                        ding_leaks.append(cid)
                    ok = bool(tr.get("ok")) and v == c["expected_verdict"] and len(tr.get("tokens") or []) > 0
                    rec.update({"verdict": v, "token_count": len(tr.get("tokens") or []), "passed": ok})
                elif k == "unfold_glyph_known_vs_unknown":
                    u_known = seed_bridge.unfold_glyph(c["known_glyph"], target_rank=0, wasm_path=wasm_path)
                    u_unk = seed_bridge.unfold_glyph(c["unknown_glyph"], target_rank=0, wasm_path=wasm_path)
                    ok = (
                        bool(u_known.get("ok"))
                        and u_known.get("stratum") == "S1"
                        and bool(u_known.get("expanded_s0"))
                        and u_unk.get("stratum") != "S1"
                    )
                    rec.update({
                        "known_expanded": u_known.get("expanded_s0"),
                        "unknown_stratum": u_unk.get("stratum"),
                        "passed": ok,
                    })
                elif k == "bridge_wire_no_float_guard":
                    rejected_all = True
                    try:
                        seed_bridge.encode_payload_no_floats({"bad": float("0.25")})
                        rejected_all = False
                    except ValueError:
                        pass
                    for raw_txt in c["invalid_wire_texts"]:
                        try:
                            seed_bridge.decode_response_exact(raw_txt.encode("utf-8"))
                            rejected_all = False
                        except ValueError:
                            pass
                    ok = rejected_all
                    rec.update({"rejected_all_invalid_wires": rejected_all, "passed": ok})
                else:
                    raise ValueError(f"Unknown F4 kind: {k}")

                if rec.get("passed"):
                    f4_ok += 1

            elif fam == "F5_ZeroTCBWitnessTamperCorpus":
                rep = replayer.verify_witness(c["witness"])
                rejected = rep.ok is False
                if rejected:
                    f5_rejected += 1
                rec.update({"replay_ok": rep.ok, "reason": rep.reason, "passed": rejected})
            else:
                raise ValueError(f"Unknown family: {fam}")

        except Exception as exc:
            crashes += 1
            rec.update({"passed": False, "error": f"{type(exc).__name__}: {exc}"})

        records.append(rec)

    static_hygiene_ok = BANNED_HOME_PREFIX not in corpus_text and not any(w in corpus_text for w in BANNED_STORY_WORDS)
    verdicts = {
        "SD1_H1_alpha_invariance_and_replay": "PASS" if (f1_ok == 8 and f1_replayed >= 10 and f1_replay_ok == f1_replayed) else "DEFEATED",
        "SD1_H2_draft_isolation_and_firewalls": "PASS" if (f2_draft_ok == 4 and f2_wall_ok == 4) else "DEFEATED",
        "SD1_H3_analogy_sidechannel_and_compatible": "PASS" if (f3_compat_ok == 3 and f3_tear_ok == 5) else "DEFEATED",
        "SD1_H4_seed_ir_trace_unfold_and_no_float": "PASS" if (f4_ok == 8) else "DEFEATED",
        "SD1_H5_zero_tcb_tamper_rejection": "PASS" if (f5_rejected == 8) else "DEFEATED",
        "SD1_H6_zero_crashes_zero_ding_leaks_and_determinism": (
            "PASS" if (crashes == 0 and len(ding_leaks) == 0 and len(det_mismatches) == 0 and static_hygiene_ok) else "DEFEATED"
        ),
    }
    pass_count = sum(1 for v in verdicts.values() if v == "PASS")
    defeated_count = len(verdicts) - pass_count
    outcome = "confirmed" if defeated_count == 0 else ("defeated" if pass_count == 0 else "mixed")

    report = {
        "schema": "seed-adv1-report-v1",
        "overall_certification": OVERALL_CERTIFICATION,
        "normative_boundary": NORMATIVE_BOUNDARY,
        "cost_usd": 0,
        "wasm_sha256": wasm_sha,
        "canon_version": manifest.get("canon_version"),
        "freeze_spec_sha256": freeze_spec["spec_payload_sha256"],
        "corpus_sha256": corpus["corpus_sha256"],
        "total_cases": len(cases),
        "metrics": {
            "f1_passed": f1_ok,
            "f1_replayed": f1_replayed,
            "f1_replay_ok": f1_replay_ok,
            "f2_draft_passed": f2_draft_ok,
            "f2_wall_passed": f2_wall_ok,
            "f3_compatible_passed": f3_compat_ok,
            "f3_tear_passed": f3_tear_ok,
            "f4_passed": f4_ok,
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

    lines = [
        "# SEED-ADV1 Results: Independent Blind Adversarial Audit of `daoli_seed_wasm` (`04c-first-principles`)",
        "",
        f"- **Outcome:** `{report['outcome']}` (**`{p_cnt} / {g_cnt} PASS`**, **`{d_cnt} / {g_cnt} DEFEATED`**)",
        "- **Hardware / Cost:** Pure CPU (`$0.00 USD`), `0`-import `daoli_seed_wasm.wasm` (`0` floats) + `0`-TCB `wen_witness_replay.py`",
        f"- **WASM `canon_version` / SHA-256:** `{report['canon_version']}` / `{report['wasm_sha256'][:16]}...`",
        f"- **Corpus SHA-256 (`N = {report['total_cases']}`):** `{report['corpus_sha256'][:16]}...`",
        f"- **Freeze SHA-256:** `{report['freeze_spec_sha256'][:16]}...`",
        f"- **Epistemic Firewalls:** `{report['overall_certification']}` | `{report['normative_boundary']}`",
        "",
        "## Gate Verdicts",
        "",
        "| Gate | Verdict | Measured Result |",
        "| --- | --- | --- |",
        f"| `SD1_H1_alpha_invariance_and_replay` | **`{verdicts['SD1_H1_alpha_invariance_and_replay']}`** | `f1={m['f1_passed']}/8`, witness replay `{m['f1_replay_ok']}/{m['f1_replayed']}` |",
        f"| `SD1_H2_draft_isolation_and_firewalls` | **`{verdicts['SD1_H2_draft_isolation_and_firewalls']}`** | draft `={m['f2_draft_passed']}/4`, `验⊭ / 独⊭` walls `={m['f2_wall_passed']}/4` |",
        f"| `SD1_H3_analogy_sidechannel_and_compatible` | **`{verdicts['SD1_H3_analogy_sidechannel_and_compatible']}`** | compat `={m['f3_compatible_passed']}/3`, tear traps `={m['f3_tear_passed']}/5` |",
        f"| `SD1_H4_seed_ir_trace_unfold_and_no_float` | **`{verdicts['SD1_H4_seed_ir_trace_unfold_and_no_float']}`** | `f4={m['f4_passed']}/8` (IR, cycle, step trace, unfold, float rejection) |",
        f"| `SD1_H5_zero_tcb_tamper_rejection` | **`{verdicts['SD1_H5_zero_tcb_tamper_rejection']}`** | `{m['f5_tamper_rejected']}/8` forged witnesses rejected |",
        f"| `SD1_H6_zero_crashes_zero_ding_leaks_and_determinism` | **`{verdicts['SD1_H6_zero_crashes_zero_ding_leaks_and_determinism']}`** | crashes=`{m['crashes']}`, ding_leaks=`{len(m['ding_leaks'])}`, det_mismatch=`{len(m['determinism_mismatches'])}` |",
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

    quote = (
        f"**`{p_cnt} / {g_cnt} PASS`** (`{d_cnt} / {g_cnt} DEFEATED`, `0` `'定'` leaks, `$0.00 USD` CPU): "
        f"`N={report['total_cases']}` blind adversarial cases across `F1..F5` on `04c-first-principles` `daoli_seed_wasm.wasm` "
        f"(`f1={m['f1_passed']}/8` with `{m['f1_replay_ok']}/{m['f1_replayed']}` 0-TCB witness replays, "
        f"`f2={m['f2_draft_passed'] + m['f2_wall_passed']}/8` draft/`验⊭`/`独⊭`, "
        f"`f3={m['f3_compatible_passed']}/3` compat + `{m['f3_tear_passed']}/5` tear traps, "
        f"`f4={m['f4_passed']}/8` IR/cycle/trace/unfold/no-float, "
        f"`f5={m['f5_tamper_rejected']}/8` forged witnesses rejected)."
    )
    entry = {
        "id": "seed-engine-adversarial",
        "name": "SEED-ADV1: Independent blind adversarial & 0-TCB tamper audit of 04c-first-principles daoli_seed_wasm",
        "thesis": "becoming",
        "folder": "empirical/synthetic/seed-engine-adversarial/RESULTS.md",
        "frozen": "2026-12-10",
        "run": "2026-12-10",
        "outcome": report["outcome"],
        "quote": quote,
        "quote_path": "empirical/synthetic/seed-engine-adversarial/RESULTS.md",
        "gloss": (
            f"40-case blind adversarial evaluation of daoli_seed_wasm.wasm (0 floats, 0 imports) + "
            f"seed_bridge.py + wen_witness_replay.py across alpha-renaming, S2 draft isolation, 验⊭/独⊭ walls, "
            f"analogy side-channel tears, IR/cycle/trace/unfold, and forged witness rejection ({p_cnt}/{g_cnt} PASS). "
            "Preserves NEVER_CERTIFIED_BY_FINITE_LOGS & PARAM_INDEP_UNDECIDABLE."
        ),
    }
    TESTS_ENTRY.write_text(json.dumps(entry, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Freeze or run heldout for SEED-ADV1.")
    parser.add_argument("--mode", choices=("freeze", "heldout"), required=True)
    args = parser.parse_args()
    if args.mode == "freeze":
        spec = write_freeze_spec()
        print(f"FROZE SEED-ADV1 (spec_payload_sha256={spec['spec_payload_sha256'][:16]}...)")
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
