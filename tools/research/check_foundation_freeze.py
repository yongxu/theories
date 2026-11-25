#!/usr/bin/env python3
"""Machine-checkable verifier for the Lean Foundation v1 Freeze specification.

Reads `_process/FOUNDATION-FREEZE-v1.json` and inspects live repository state:
  - Tier A core receipt (`becoming-verification.json`): status, `core_compiles_from_prelude`,
    `0` nonempty authored axioms, required flagship core modules, and `market_names` debt.
  - Tier B periphery manifest (`periphery-manifest.json`): expected entry count and
    SHA-256 freshness across every receipt's `source_paths` (`0` stale).
  - Completion criterion (`COVERAGE.json` / `COMPLETION.md`): K1-K7 met with `0` findings.
  - Open-frontier 3-bucket classification: all 3 required buckets present and non-empty,
    all 12 ranked open items (`08-METHOD.md#open-items-ranked` items 1-12) mapped cleanly.
  - Flagship & surgery-tracked Lean files: comment-stripped scan for forbidden tokens
    (`sorry`, `admit`, `native_decide`), hollow `fun _ : Unit => True` firewalls, and
    `EndogenousDetectionRace` Part C promotion status.

Strictly `-O`-safe: uses explicit conditionals (zero `assert` statements).
Outputs structured JSON to stdout.

Modes:
  default               Exits 0 iff all base invariants hold; reports `post_surgery_ready`
                        accurately (e.g. `false` while pre-surgery debt exists).
  --strict-post-surgery Exits 0 iff all base invariants AND all post-surgery criteria hold
                        (0 hollow firewalls, Part C promoted, 0 unpinned market-name debt).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

DEFAULT_SPEC_REL = "_process/FOUNDATION-FREEZE-v1.json"

_STRIP_NEXT = {
    "code": re.compile(r"--|/-|\""),
    "string": re.compile(r"\""),
    "comment": re.compile(r"/-|-/"),
}


def _blank_preserve_newlines(text: str) -> str:
    return "\n".join(" " * len(line) for line in text.split("\n"))


def strip_lean_comments(src: str) -> str:
    """Blank Lean line (`--`) and nested block (`/- ... -/`) comments while preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        state = "comment" if depth else ("string" if in_str else "code")
        match = _STRIP_NEXT[state].search(src, i)
        if match is None:
            out.append(_blank_preserve_newlines(src[i:]) if depth else src[i:])
            break
        pos = match.start()
        mark = match.group()
        if depth:
            depth += 1 if mark == "/-" else -1
            out.append(_blank_preserve_newlines(src[i : pos + 2]))
            i = pos + 2
        elif mark == '"':
            if pos == 0 or src[pos - 1] not in "\\'":
                in_str = not in_str
            out.append(src[i : pos + 1])
            i = pos + 1
        elif mark == "/-":
            depth = 1
            out.append(src[i:pos] + "  ")
            i = pos + 2
        else:
            eol = src.find("\n", pos)
            if eol < 0:
                eol = n
            out.append(src[i:pos] + " " * (eol - pos))
            i = eol
    return "".join(out)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_json(path: Path, label: str, errors: list[str]) -> dict[str, Any] | None:
    if not path.is_file():
        errors.append(f"missing {label}: {path.as_posix()}")
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        errors.append(f"malformed {label}: {exc}")
        return None
    if not isinstance(data, dict):
        errors.append(f"invalid {label}: root must be a JSON object")
        return None
    return data


def _find_bar(spec: dict[str, Any], bar_id: str) -> dict[str, Any]:
    for entry in spec.get("freeze_bar") or []:
        if isinstance(entry, dict) and entry.get("id") == bar_id:
            return entry
    return {}


def check_spec_and_open_frontier(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    charter_rel = paths_cfg.get("charter_markdown", "_process/FOUNDATION-FREEZE-v1.md")
    charter_path = repo_root / charter_rel
    charter_exists = charter_path.is_file()
    charter_ai_marked = False
    if not charter_exists:
        base_errors.append(f"missing charter markdown: {charter_rel}")
    else:
        charter_text = charter_path.read_text(encoding="utf-8")
        charter_ai_marked = "AI-written" in charter_text
        if not charter_ai_marked:
            base_errors.append(f"charter markdown missing AI-written notice: {charter_rel}")

    freeze_bar = spec.get("freeze_bar")
    bar_ids: list[str] = []
    if not isinstance(freeze_bar, list) or len(freeze_bar) != 5:
        base_errors.append(
            f"freeze_bar must define exactly 5 pillars, found {len(freeze_bar) if isinstance(freeze_bar, list) else type(freeze_bar).__name__}"
        )
    else:
        bar_ids = [b.get("id", "") for b in freeze_bar if isinstance(b, dict)]

    bar4 = _find_bar(spec, "bar_4_open_frontier_classification")
    required_buckets = bar4.get("required_buckets")
    if not isinstance(required_buckets, list) or not required_buckets:
        required_buckets = [
            "outside_lean_by_theorem",
            "deferred_post_v1",
            "empirical_crack_maintenance_channel",
        ]
    required_items = bar4.get("required_ranked_open_items")
    if not isinstance(required_items, list) or not required_items:
        required_items = list(range(1, 13))

    open_frontier = spec.get("open_frontier")
    buckets_obj = open_frontier.get("buckets") if isinstance(open_frontier, dict) else None
    mapping_obj = open_frontier.get("ranked_open_items_mapping") if isinstance(open_frontier, dict) else None

    missing_buckets: list[str] = []
    empty_buckets: list[str] = []
    bucket_counts: dict[str, int] = {}
    if not isinstance(buckets_obj, dict):
        base_errors.append("open_frontier.buckets missing or not an object")
        missing_buckets = list(required_buckets)
    else:
        for bname in required_buckets:
            if bname not in buckets_obj or not isinstance(buckets_obj[bname], dict):
                missing_buckets.append(bname)
                base_errors.append(f"open_frontier missing required bucket: {bname}")
                continue
            entries = buckets_obj[bname].get("entries")
            if not isinstance(entries, list) or len(entries) == 0:
                empty_buckets.append(bname)
                base_errors.append(f"open_frontier bucket has no entries: {bname}")
                bucket_counts[bname] = 0
            else:
                bucket_counts[bname] = len(entries)

    missing_items: list[int] = []
    invalid_item_buckets: list[str] = []
    valid_bucket_set = set(required_buckets)
    if not isinstance(mapping_obj, dict):
        base_errors.append("open_frontier.ranked_open_items_mapping missing or not an object")
        missing_items = [int(i) for i in required_items]
    else:
        for item_num in required_items:
            key = str(item_num)
            info = mapping_obj.get(key)
            if not isinstance(info, dict):
                missing_items.append(int(item_num))
                base_errors.append(f"open_frontier missing classification for 08-METHOD ranked item {item_num}")
                continue
            primary = info.get("primary_bucket")
            if primary not in valid_bucket_set:
                invalid_item_buckets.append(f"{item_num}:{primary!r}")
                base_errors.append(
                    f"open_frontier item {item_num} has invalid primary_bucket {primary!r}"
                )
            for sec in info.get("secondary_buckets") or []:
                if sec not in valid_bucket_set:
                    invalid_item_buckets.append(f"{item_num}:{sec!r}")
                    base_errors.append(
                        f"open_frontier item {item_num} has invalid secondary_bucket {sec!r}"
                    )

    return {
        "charter_exists": charter_exists,
        "charter_ai_marked": charter_ai_marked,
        "freeze_bar_count": len(bar_ids),
        "freeze_bar_ids": bar_ids,
        "required_buckets": required_buckets,
        "bucket_entry_counts": bucket_counts,
        "missing_buckets": missing_buckets,
        "empty_buckets": empty_buckets,
        "ranked_open_items_expected": len(required_items),
        "ranked_open_items_missing": missing_items,
        "invalid_item_buckets": invalid_item_buckets,
    }


def check_tier_a_core(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
    post_surgery_gaps: list[str],
) -> dict[str, Any]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    verif_rel = paths_cfg.get(
        "core_verification",
        "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json",
    )
    verif_path = repo_root / verif_rel
    data = _load_json(verif_path, "Tier A becoming-verification.json", base_errors)
    if data is None:
        return {
            "path": verif_rel,
            "present": False,
            "status": None,
            "core_compiles_from_prelude": None,
            "nonempty_authored_axioms_count": None,
        }

    bar1 = _find_bar(spec, "bar_1_six_seam_loop")
    bar2 = _find_bar(spec, "bar_2_subtraction_honesty_surgery")
    bar3 = _find_bar(spec, "bar_3_three_tier_contracts")
    tier_a_cfg = bar3.get("tier_a") if isinstance(bar3.get("tier_a"), dict) else {}

    status = data.get("status")
    if tier_a_cfg.get("require_status_passed", True) and status != "passed":
        base_errors.append(f"Tier A verification status is {status!r}, expected 'passed'")

    prelude_ok = data.get("core_compiles_from_prelude")
    if tier_a_cfg.get("require_core_compiles_from_prelude", True) and prelude_ok is not True:
        base_errors.append(f"Tier A core_compiles_from_prelude is {prelude_ok!r}, expected True")

    nonempty_authored: dict[str, dict[str, list[str]]] = {}
    top_nonempty = data.get("non_empty_axiom_dependencies")
    if isinstance(top_nonempty, dict) and top_nonempty:
        nonempty_authored["<top_level>"] = {
            str(k): list(v) if isinstance(v, list) else [str(v)]
            for k, v in top_nonempty.items()
            if v
        }

    modules_list = data.get("modules")
    total_theorems = 0
    total_declarations = 0
    if not isinstance(modules_list, list) or not modules_list:
        base_errors.append("Tier A becoming-verification.json missing nonempty 'modules' list")
    else:
        for mod_entry in modules_list:
            if not isinstance(mod_entry, dict):
                continue
            mod_name = str(mod_entry.get("module", "<unknown>"))
            thms = mod_entry.get("theorems")
            if isinstance(thms, int):
                total_theorems += thms
            decls = mod_entry.get("declarations")
            if isinstance(decls, list):
                total_declarations += len(decls)
            ax_deps = mod_entry.get("axiom_dependencies")
            if isinstance(ax_deps, dict):
                bad = {
                    str(decl): list(axs)
                    for decl, axs in ax_deps.items()
                    if isinstance(axs, list) and len(axs) > 0
                }
                if bad:
                    nonempty_authored[mod_name] = bad

    nonempty_decl_count = sum(len(v) for v in nonempty_authored.values())
    max_allowed = int(tier_a_cfg.get("max_nonempty_authored_axioms", 0))
    if nonempty_decl_count > max_allowed:
        base_errors.append(
            f"Tier A has {nonempty_decl_count} declaration(s) with nonempty authored axiom dependencies "
            f"(modules: {sorted(nonempty_authored.keys())})"
        )

    core_modules = data.get("core_modules")
    core_set = set(core_modules) if isinstance(core_modules, list) else set()
    required_core = bar1.get("required_core_modules") or []
    missing_core_modules = [m for m in required_core if m not in core_set]
    if missing_core_modules:
        base_errors.append(
            f"Tier A missing required flagship core module(s): {missing_core_modules}"
        )

    market_names = data.get("market_names")
    market_dict = market_names if isinstance(market_names, dict) else {}
    unpinned_targets = bar2.get("unpinned_market_names_debt") or []
    remaining_unpinned_market = [name for name in unpinned_targets if name in market_dict]
    if remaining_unpinned_market:
        post_surgery_gaps.append(
            f"unpinned market_names debt still present in core receipt: {remaining_unpinned_market}"
        )

    return {
        "path": verif_rel,
        "present": True,
        "status": status,
        "utc": data.get("utc"),
        "toolchain": data.get("toolchain"),
        "retained_run": data.get("retained_run"),
        "core_compiles_from_prelude": prelude_ok,
        "core_module_count": len(core_set),
        "closure_module_count": len(data.get("core_closure") or []),
        "total_theorems": total_theorems,
        "total_declarations": total_declarations,
        "nonempty_authored_axioms_count": nonempty_decl_count,
        "nonempty_authored_axioms": nonempty_authored,
        "missing_required_core_modules": missing_core_modules,
        "market_names_total": len(market_dict),
        "remaining_unpinned_market_names": remaining_unpinned_market,
    }


def check_tier_b_periphery(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    manifest_rel = paths_cfg.get(
        "periphery_manifest",
        "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    )
    manifest_path = repo_root / manifest_rel
    lean_root = manifest_path.parent
    data = _load_json(manifest_path, "Tier B periphery-manifest.json", base_errors)
    if data is None:
        return {
            "path": manifest_rel,
            "present": False,
            "total": 0,
            "stale_count": None,
            "stale": [],
        }

    bar3 = _find_bar(spec, "bar_3_three_tier_contracts")
    tier_b_cfg = bar3.get("tier_b") if isinstance(bar3.get("tier_b"), dict) else {}
    expected_min = int(tier_b_cfg.get("expected_min_entries", 18))
    max_stale = int(tier_b_cfg.get("max_stale_entries", 0))

    entries = data.get("modules")
    if not isinstance(entries, list):
        base_errors.append("Tier B periphery-manifest.json missing 'modules' list")
        return {
            "path": manifest_rel,
            "present": True,
            "total": 0,
            "stale_count": None,
            "stale": [],
        }

    if len(entries) < expected_min:
        base_errors.append(
            f"Tier B periphery-manifest.json has {len(entries)} entries, expected at least {expected_min}"
        )

    audits: list[dict[str, Any]] = []
    stale_modules: list[str] = []
    mathlib_count = 0
    non_mathlib_count = 0

    for entry in entries:
        if not isinstance(entry, dict):
            base_errors.append("Tier B periphery manifest contains non-object entry")
            continue
        mod_name = str(entry.get("module", "<unknown>"))
        if entry.get("mathlib") is True:
            mathlib_count += 1
        else:
            non_mathlib_count += 1

        receipt_rel = entry.get("receipt")
        own_rel = entry.get("source")
        problems: list[str] = []
        status = None
        utc = None

        if not isinstance(receipt_rel, str) or not receipt_rel:
            problems.append("missing receipt path in manifest")
        else:
            receipt_path = lean_root / receipt_rel
            if not receipt_path.is_file():
                problems.append(f"missing receipt: {receipt_rel}")
            else:
                try:
                    rdata = json.loads(receipt_path.read_text(encoding="utf-8"))
                except (OSError, json.JSONDecodeError) as exc:
                    problems.append(f"malformed receipt: {exc}")
                    rdata = None
                if isinstance(rdata, dict):
                    status = rdata.get("status")
                    utc = rdata.get("utc")
                    if status != "passed":
                        problems.append(f"status={status!r}")
                    expected_hashes = rdata.get("source_sha256")
                    source_paths = rdata.get("source_paths")
                    if not isinstance(expected_hashes, dict) or not isinstance(source_paths, dict):
                        problems.append("receipt missing source_sha256/source_paths")
                    else:
                        if own_rel not in source_paths.values():
                            problems.append(f"own source {own_rel} missing from receipt")
                        for dep_mod, dep_rel in source_paths.items():
                            dep_file = lean_root / dep_rel
                            if not dep_file.is_file():
                                problems.append(f"missing {dep_rel}")
                            else:
                                live_sha = sha256_file(dep_file)
                                if live_sha != expected_hashes.get(dep_mod):
                                    kind = "own-source" if dep_rel == own_rel else "dependency"
                                    problems.append(f"stale {kind}: {dep_rel}")

        is_stale = bool(problems)
        if is_stale:
            stale_modules.append(mod_name)
        audits.append(
            {
                "module": mod_name,
                "status": status,
                "utc": utc,
                "stale": is_stale,
                "problems": problems,
            }
        )

    if len(stale_modules) > max_stale:
        base_errors.append(
            f"Tier B periphery has {len(stale_modules)} stale/failing module(s): {stale_modules}"
        )

    return {
        "path": manifest_rel,
        "present": True,
        "total": len(entries),
        "mathlib_count": mathlib_count,
        "non_mathlib_count": non_mathlib_count,
        "stale_count": len(stale_modules),
        "stale": stale_modules,
        "modules": audits,
    }


def check_completion(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    cov_rel = paths_cfg.get("coverage_json", "theories/becoming/results/completion/COVERAGE.json")
    comp_rel = paths_cfg.get("completion_md", "theories/becoming/results/completion/COMPLETION.md")

    cov_data = _load_json(repo_root / cov_rel, "COVERAGE.json", base_errors)
    rows_total = 0
    unproved_rows: list[str] = []
    if cov_data is not None:
        rows = cov_data.get("rows")
        if not isinstance(rows, list) or not rows:
            base_errors.append("COVERAGE.json missing nonempty 'rows' list")
        else:
            rows_total = len(rows)
            for row in rows:
                if not isinstance(row, dict):
                    base_errors.append("COVERAGE.json contains non-object row")
                    continue
                if row.get("status") != "proved":
                    unproved_rows.append(str(row.get("id", "<unknown>")))
                if not row.get("declarations"):
                    base_errors.append(f"COVERAGE.json row {row.get('id')!r} has no declarations")
                if not row.get("records"):
                    base_errors.append(f"COVERAGE.json row {row.get('id')!r} has no records")
            if unproved_rows:
                base_errors.append(f"COVERAGE.json has non-proved row(s): {unproved_rows}")

    bar5 = _find_bar(spec, "bar_5_full_gate_and_cross_model_verification")
    required_k = bar5.get("required_k_criteria") or ["K1", "K2", "K3", "K4", "K5", "K6", "K7"]
    comp_path = repo_root / comp_rel
    k_status: dict[str, dict[str, Any]] = {}
    if not comp_path.is_file():
        base_errors.append(f"missing COMPLETION.md: {comp_rel}")
    else:
        comp_text = comp_path.read_text(encoding="utf-8")
        row_re = re.compile(r"^\|\s*(K[1-7])\s*\|\s*[^|]+\|\s*(yes|no)\s*\|\s*(\d+)\s*\|$", re.M)
        for m in row_re.finditer(comp_text):
            k_status[m.group(1)] = {"met": m.group(2) == "yes", "findings": int(m.group(3))}
        for k in required_k:
            info = k_status.get(k)
            if info is None:
                base_errors.append(f"COMPLETION.md missing summary row for {k}")
            elif not info["met"] or info["findings"] != 0:
                base_errors.append(
                    f"COMPLETION.md criterion {k} not clean: met={info['met']}, findings={info['findings']}"
                )

    return {
        "coverage_path": cov_rel,
        "completion_path": comp_rel,
        "coverage_rows": rows_total,
        "unproved_rows": unproved_rows,
        "k_criteria": k_status,
    }


def scan_flagship_lean_files(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
    post_surgery_gaps: list[str],
) -> dict[str, Any]:
    bar1 = _find_bar(spec, "bar_1_six_seam_loop")
    bar2 = _find_bar(spec, "bar_2_subtraction_honesty_surgery")

    flagship_files = list(spec.get("flagship_lean_files") or [])
    tracked_files = list(bar2.get("surgery_tracked_lean_files") or flagship_files)
    all_scan_files: list[str] = []
    for rel in flagship_files + tracked_files:
        if rel not in all_scan_files:
            all_scan_files.append(rel)

    forbidden_tokens = bar2.get("forbidden_code_tokens") or ["sorry", "admit", "native_decide"]
    forbidden_re = re.compile(
        r"\b(" + "|".join(re.escape(tok) for tok in forbidden_tokens) + r")\b"
    )
    hollow_patterns = bar2.get("hollow_firewall_patterns") or [r"fun\s+_\s*:\s*Unit\s*=>\s*True"]
    hollow_res = [re.compile(pat) for pat in hollow_patterns]

    file_reports: list[dict[str, Any]] = []
    total_forbidden_hits = 0
    total_hollow_hits = 0
    hollow_files: list[str] = []

    for rel in all_scan_files:
        fpath = repo_root / rel
        if not fpath.is_file():
            base_errors.append(f"missing flagship/tracked Lean file: {rel}")
            file_reports.append({"path": rel, "exists": False, "forbidden_hits": [], "hollow_firewall_hits": []})
            continue
        raw_text = fpath.read_text(encoding="utf-8")
        code_only = strip_lean_comments(raw_text)
        code_lines = code_only.splitlines()

        f_hits: list[dict[str, Any]] = []
        h_hits: list[dict[str, Any]] = []
        for idx, line in enumerate(code_lines, start=1):
            for fm in forbidden_re.finditer(line):
                f_hits.append({"line": idx, "token": fm.group(1), "snippet": line.strip()[:160]})
            for hre in hollow_res:
                if hre.search(line):
                    h_hits.append({"line": idx, "snippet": line.strip()[:160]})
                    break

        if f_hits:
            total_forbidden_hits += len(f_hits)
            base_errors.append(
                f"forbidden proof token(s) in {rel}: "
                + ", ".join(f"{h['token']}@L{h['line']}" for h in f_hits[:5])
            )
        if h_hits:
            total_hollow_hits += len(h_hits)
            hollow_files.append(rel)
            post_surgery_gaps.append(
                f"hollow firewall (`fun _ : Unit => True`) in {rel} at lines {[h['line'] for h in h_hits]}"
            )

        file_reports.append(
            {
                "path": rel,
                "exists": True,
                "is_flagship": rel in flagship_files,
                "forbidden_hits": f_hits,
                "hollow_firewall_hits": h_hits,
            }
        )

    part_c_cfg = bar1.get("part_c_target") if isinstance(bar1.get("part_c_target"), dict) else {}
    part_c_rel = part_c_cfg.get(
        "file",
        "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean",
    )
    part_c_markers = part_c_cfg.get("promotion_markers") or ["Part C", "partC_", "endogenousDiscovery", "EndogenousDiscovery"]
    part_c_promoted = False
    part_c_matched_markers: list[str] = []
    part_c_path = repo_root / part_c_rel
    if part_c_path.is_file():
        part_c_text = part_c_path.read_text(encoding="utf-8")
        for marker in part_c_markers:
            if marker in part_c_text:
                part_c_matched_markers.append(marker)
        part_c_promoted = len(part_c_matched_markers) > 0
    if not part_c_promoted:
        post_surgery_gaps.append(
            f"EndogenousDetectionRace Part C target not yet promoted in {part_c_rel}"
        )

    return {
        "scanned_count": len(all_scan_files),
        "forbidden_hits_total": total_forbidden_hits,
        "hollow_firewall_hits_total": total_hollow_hits,
        "hollow_firewall_files": hollow_files,
        "part_c_target_file": part_c_rel,
        "part_c_promoted": part_c_promoted,
        "part_c_matched_markers": part_c_matched_markers,
        "files": file_reports,
    }


def evaluate_freeze(
    repo_root: Path,
    spec_path: Path | None = None,
    strict_post_surgery: bool = False,
) -> dict[str, Any]:
    repo_root = repo_root.resolve()
    resolved_spec = spec_path.resolve() if spec_path is not None else (repo_root / DEFAULT_SPEC_REL)

    base_errors: list[str] = []
    post_surgery_gaps: list[str] = []

    spec = _load_json(resolved_spec, "FOUNDATION-FREEZE-v1.json", base_errors)
    if spec is None:
        return {
            "schema_version": 1,
            "mode": "strict-post-surgery" if strict_post_surgery else "default",
            "ok": False,
            "base_invariants_ok": False,
            "post_surgery_ready": False,
            "base_errors": base_errors,
            "post_surgery_gaps": post_surgery_gaps,
        }

    open_frontier_report = check_spec_and_open_frontier(repo_root, spec, base_errors)
    tier_a_report = check_tier_a_core(repo_root, spec, base_errors, post_surgery_gaps)
    tier_b_report = check_tier_b_periphery(repo_root, spec, base_errors)
    completion_report = check_completion(repo_root, spec, base_errors)
    flagship_report = scan_flagship_lean_files(repo_root, spec, base_errors, post_surgery_gaps)

    base_invariants_ok = len(base_errors) == 0
    post_surgery_ready = base_invariants_ok and (len(post_surgery_gaps) == 0)
    ok = post_surgery_ready if strict_post_surgery else base_invariants_ok

    return {
        "schema_version": spec.get("schema_version", 1),
        "mode": "strict-post-surgery" if strict_post_surgery else "default",
        "ok": ok,
        "base_invariants_ok": base_invariants_ok,
        "post_surgery_ready": post_surgery_ready,
        "base_errors": base_errors,
        "post_surgery_gaps": post_surgery_gaps,
        "tier_a_core": tier_a_report,
        "tier_b_periphery": tier_b_report,
        "completion": completion_report,
        "open_frontier": open_frontier_report,
        "flagship_scan": flagship_report,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Lean Foundation v1 Freeze invariants.")
    parser.add_argument(
        "--spec",
        type=Path,
        default=None,
        help="Path to FOUNDATION-FREEZE-v1.json (defaults to <repo-root>/_process/FOUNDATION-FREEZE-v1.json).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Repository root directory (defaults to two levels above tools/research/).",
    )
    parser.add_argument(
        "--strict-post-surgery",
        action="store_true",
        help="Fail (exit 1) if any hollow `fun _ : Unit => True` firewall, unpromoted Part C gap, or post-surgery debt remains.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root if args.repo_root is not None else Path(__file__).resolve().parents[2]
    report = evaluate_freeze(
        repo_root=repo_root,
        spec_path=args.spec,
        strict_post_surgery=bool(args.strict_post_surgery),
    )
    print(json.dumps(report, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
