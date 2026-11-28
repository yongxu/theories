#!/usr/bin/env python3
"""Legacy snapshot inventory, content-addressed ledger & clean-export rehearsal tool.

AI-written (29 November 2026). Pure Python 3 standard library only, `-B -O` safe
(zero bare `assert` statements).

Supports Rule-5-safe preparation for migrating legacy `*-checks/`,
`verification-history/`, and `verification-runs/` snapshot trees out of the
live working checkout WITHOUT deleting any tracked history prematurely:

1. `inventory`: inspects all tracked snapshot paths in `HEAD`, classifies each
   entry into authored/proof files trapped inside snapshot dirs, record-bound
   historical receipts, or disposable run logs/copies, and reports exact sizes
   and caller counts.
2. `build-ledger --out <path>`: writes a deterministic JSON ledger mapping
   every tracked snapshot path (and every record `proof_binding` targeting a
   snapshot path) to its exact Git blob OID, byte size, category, and consumer
   record IDs for pre-removal archival under `refs/salvage/`.
3. `rehearse-export --out <dir>`: materializes a clean, self-contained offline
   export from `HEAD` with ALL `*-checks/`, `verification-history/`,
   `verification-runs/`, `.build/`, `.lake/`, `.olean`, `.ilean` physically
   absent, reports exact disk footprint and top-10 largest remaining files, and
   executes an offline verification smoke suite inside the clean export.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.research import artifacts_policy as ap  # noqa: E402

RECORDS_DIR = ROOT / "theories/becoming/results/records"
DEFAULT_EXPORT_ROOT = Path.home() / ".cache" / "becoming-lean" / "exports"

# Known authored / research files historically stored inside `*-checks/` folders
# that must be preserved via recorded moves before removing snapshot folders.
KNOWN_AUTHORED_SNAPSHOT_SUBSTRINGS = (
    "/review-checks/HM.lean",
    "/review-checks/PointFree.lean",
    "/review-checks/Root.lean",
    "/review-checks/V9.lean",
    "/sj1-checks/Bridges.lean",
    "/discovery-checks/",
    "/second-checks/",
)

SNAPSHOT_REASONS = frozenset({
    "forbidden_dir:*-checks",
    "forbidden_dir:verification-history",
    "forbidden_dir:verification-runs",
})


def is_snapshot_path(rel_path: str) -> bool:
    return bool(set(ap.classify_path(rel_path)) & SNAPSHOT_REASONS)


def scan_record_snapshot_consumers(root: Path = ROOT) -> dict[str, dict]:
    """Return per-snapshot-path consumer metadata from live JSON result records."""
    rec_dir = root / "theories/becoming/results/records"
    consumers: dict[str, dict] = defaultdict(
        lambda: {"ref_records": set(), "roles": set(), "binding_records": set(), "canonical_records": set()}
    )
    if not rec_dir.is_dir():
        return {}
    for p in sorted(rec_dir.glob("*.json")):
        data = json.loads(p.read_text(encoding="utf-8"))
        rid = data.get("id", p.stem)
        can = data.get("canonical_source")
        if isinstance(can, str) and is_snapshot_path(can):
            consumers[can]["canonical_records"].add(rid)
        for ref in data.get("references", []):
            if not isinstance(ref, dict):
                continue
            rp = ref.get("path")
            if isinstance(rp, str) and is_snapshot_path(rp):
                consumers[rp]["ref_records"].add(rid)
                role = ref.get("role")
                if isinstance(role, str):
                    consumers[rp]["roles"].add(role)
        for binding in data.get("proof_bindings", []):
            if not isinstance(binding, dict):
                continue
            for key in ("source", "receipt"):
                bp = binding.get(key)
                if isinstance(bp, str) and is_snapshot_path(bp):
                    consumers[bp]["binding_records"].add(rid)
    return {
        path: {
            "ref_records": sorted(info["ref_records"]),
            "roles": sorted(info["roles"]),
            "binding_records": sorted(info["binding_records"]),
            "canonical_records": sorted(info["canonical_records"]),
        }
        for path, info in consumers.items()
    }


def classify_snapshot_entry(rel_path: str, consumer: dict | None) -> str:
    """Classify a tracked snapshot file for Wave 3 migration safety."""
    if consumer:
        roles = set(consumer.get("roles", ()))
        if consumer.get("canonical_records") or (roles & {"proof", "statement", "review", "counterexample", "integration"}):
            return "authored_or_proof_in_snapshot"
    if any(sub in ("/" + rel_path) for sub in KNOWN_AUTHORED_SNAPSHOT_SUBSTRINGS):
        return "authored_or_proof_in_snapshot"
    if consumer and (consumer.get("binding_records") or consumer.get("ref_records")):
        return "receipt_bound_snapshot"
    return "disposable_snapshot_artifact"


def build_inventory(root: Path = ROOT, ref: str = "HEAD") -> dict:
    """Inspect all tracked blobs in `ref` and classify snapshot debt vs live payload."""
    entries = ap.load_tree_entries(root, ref)
    consumers = scan_record_snapshot_consumers(root)

    total_files = len(entries)
    total_bytes = sum(size for _, _, size in entries)
    snap_entries: list[tuple[str, str, int, str]] = []
    live_entries: list[tuple[str, str, int]] = []
    category_counts: Counter[str] = Counter()
    category_bytes: Counter[str] = Counter()
    snap_oids: set[str] = set()
    authored_samples: list[str] = []

    for rel_path, oid, size in entries:
        if is_snapshot_path(rel_path):
            cat = classify_snapshot_entry(rel_path, consumers.get(rel_path))
            snap_entries.append((rel_path, oid, size, cat))
            category_counts[cat] += 1
            category_bytes[cat] += size
            snap_oids.add(oid)
            if cat == "authored_or_proof_in_snapshot" and len(authored_samples) < 25:
                authored_samples.append(rel_path)
        else:
            live_entries.append((rel_path, oid, size))

    live_bytes = sum(size for _, _, size in live_entries)
    snap_bytes = sum(size for _, _, size, _ in snap_entries)
    top_live = sorted(live_entries, key=lambda x: x[2], reverse=True)[:15]

    return {
        "ref": ref,
        "head_commit": ap._git_bytes(root, "rev-parse", ref).decode("utf-8").strip(),
        "total_tracked_files": total_files,
        "total_tracked_bytes": total_bytes,
        "total_tracked_mb": round(total_bytes / 1_000_000, 2),
        "snapshot_files": len(snap_entries),
        "snapshot_distinct_oids": len(snap_oids),
        "snapshot_bytes": snap_bytes,
        "snapshot_mb": round(snap_bytes / 1_000_000, 2),
        "live_non_snapshot_files": len(live_entries),
        "live_non_snapshot_bytes": live_bytes,
        "live_non_snapshot_mb": round(live_bytes / 1_000_000, 2),
        "snapshot_reduction_pct": round(100.0 * snap_bytes / total_bytes, 2) if total_bytes else 0.0,
        "snapshot_categories": {
            cat: {"files": category_counts[cat], "bytes": category_bytes[cat], "mb": round(category_bytes[cat] / 1_000_000, 2)}
            for cat in sorted(category_counts)
        },
        "record_referenced_snapshot_paths": len(consumers),
        "authored_or_proof_samples": authored_samples,
        "largest_live_files": [
            {"path": p, "bytes": s, "mb": round(s / 1_000_000, 2)} for p, _, s in top_live
        ],
    }


def write_ledger(root: Path, out_path: Path, ref: str = "HEAD") -> dict:
    """Write a compact content-addressed ledger of every tracked snapshot path & consumer."""
    entries = ap.load_tree_entries(root, ref)
    consumers = scan_record_snapshot_consumers(root)
    commit = ap._git_bytes(root, "rev-parse", ref).decode("utf-8").strip()

    rows = []
    for rel_path, oid, size in entries:
        if not is_snapshot_path(rel_path):
            continue
        cons = consumers.get(rel_path)
        cat = classify_snapshot_entry(rel_path, cons)
        row = {
            "path": rel_path,
            "git_oid": oid,
            "bytes": size,
            "category": cat,
        }
        if cons:
            row["consumers"] = cons
        rows.append(row)

    payload = {
        "schema_version": 1,
        "kind": "legacy-snapshot-migration-ledger",
        "source_commit": commit,
        "snapshot_count": len(rows),
        "total_bytes": sum(r["bytes"] for r in rows),
        "entries": rows,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    tmp = out_path.with_name(f".{out_path.name}.tmp")
    tmp.write_bytes(raw)
    tmp.replace(out_path)
    return {
        "ledger": str(out_path),
        "ledger_bytes": len(raw),
        "ledger_sha256": hashlib.sha256(raw).hexdigest(),
        "source_commit": commit,
        "snapshot_count": len(rows),
    }


def _should_exclude_from_clean_export(rel_path: str, size: int, *, include_raw_data: bool) -> bool:
    if ap.classify_path(rel_path):
        return True
    if not include_raw_data:
        # Raw external scientific datasets (> 10 MB .mat / .jsonl) are separately
        # fetchable by digest rather than part of the lightweight proof/theory export.
        if size > 10_000_000 and (rel_path.endswith(".mat") or rel_path.endswith(".jsonl")):
            return True
    return False


def rehearse_clean_export(
    root: Path,
    out_dir: Path,
    *,
    ref: str = "HEAD",
    include_raw_data: bool = False,
    run_checks: bool = True,
) -> dict:
    """Materialize a clean export with ALL snapshot dirs physically absent and test it offline."""
    t0 = time.monotonic()
    resolved_out = out_dir.resolve()
    resolved_root = root.resolve()
    if resolved_out == resolved_root or resolved_root in resolved_out.parents:
        raise ValueError(f"Refusing to stage clean export inside repository checkout: {resolved_out}")

    if resolved_out.exists():
        shutil.rmtree(resolved_out)
    resolved_out.mkdir(parents=True, exist_ok=True)

    entries = ap.load_tree_entries(root, ref)
    kept: list[tuple[str, int]] = []
    skipped_snapshot = 0
    skipped_raw_data = 0
    skipped_bytes = 0

    for rel_path, _oid, size in entries:
        if _should_exclude_from_clean_export(rel_path, size, include_raw_data=include_raw_data):
            if is_snapshot_path(rel_path):
                skipped_snapshot += 1
            else:
                skipped_raw_data += 1
            skipped_bytes += size
            continue
        src = root / rel_path
        if not src.is_file():
            continue
        dst = resolved_out / rel_path
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        kept.append((rel_path, size))

    kept_bytes = sum(s for _, s in kept)
    top_kept = sorted(kept, key=lambda x: x[1], reverse=True)[:10]

    checks: list[dict] = []
    if run_checks:
        lean_dir = resolved_out / "experiments/integrated-correction/general-framework/generative-basis/lean"
        smoke_cmds = [
            ("periphery_fresh_26_of_26", [sys.executable, "-B", "-O", "check_periphery.py", "--check-stale"], lean_dir),
            ("wisdom_ir_check", [sys.executable, "-B", "-O", "tools/daoli.py", "ir", "--check"], resolved_out),
            ("architecture_svg_check", [sys.executable, "-B", "-O", "tools/research/architecture_map.py", "--check"], resolved_out),
            ("zh_fronts_check", [sys.executable, "-B", "-O", "tools/research/zh_fronts.py"], resolved_out),
            ("front_and_ir_unittests", [
                sys.executable, "-B", "-O", "-m", "unittest",
                "tools/research/tests/test_front_consistency.py",
                "tools/research/tests/test_wisdom_ir.py",
            ], resolved_out),
            ("experiment_labs_smoke", [
                sys.executable, "-B", "-O", "tools/research/run_experiment_tests.py",
                "--lab", "experiments/open-ontology-lab",
                "--lab", "experiments/love-field-lab",
            ], resolved_out),
        ]
        for label, cmd, cwd in smoke_cmds:
            tc0 = time.monotonic()
            proc = subprocess.run(
                cmd,
                cwd=str(cwd),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=180,
            )
            checks.append({
                "name": label,
                "ok": proc.returncode == 0,
                "returncode": proc.returncode,
                "seconds": round(time.monotonic() - tc0, 2),
                "tail": proc.stdout.strip().splitlines()[-5:],
            })

    all_ok = all(c["ok"] for c in checks)
    return {
        "ok": all_ok,
        "export_dir": str(resolved_out),
        "ref": ref,
        "kept_files": len(kept),
        "kept_bytes": kept_bytes,
        "kept_mb": round(kept_bytes / 1_000_000, 2),
        "skipped_snapshot_files": skipped_snapshot,
        "skipped_raw_data_files": skipped_raw_data,
        "skipped_bytes": skipped_bytes,
        "skipped_mb": round(skipped_bytes / 1_000_000, 2),
        "largest_kept_files": [{"path": p, "bytes": s, "mb": round(s / 1_000_000, 2)} for p, s in top_kept],
        "checks": checks,
        "elapsed_seconds": round(time.monotonic() - t0, 2),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_inv = sub.add_parser("inventory", help="Classify all tracked snapshot files and sizes")
    p_inv.add_argument("--ref", default="HEAD")

    p_led = sub.add_parser("build-ledger", help="Emit content-addressed snapshot migration ledger")
    p_led.add_argument("--ref", default="HEAD")
    p_led.add_argument("--out", required=True)

    p_exp = sub.add_parser("rehearse-export", help="Build and test a clean snapshot-free offline export")
    p_exp.add_argument("--ref", default="HEAD")
    p_exp.add_argument("--out", default="")
    p_exp.add_argument("--include-raw-data", action="store_true")
    p_exp.add_argument("--no-checks", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "inventory":
        print(json.dumps(build_inventory(ROOT, ref=args.ref), ensure_ascii=False, indent=2))
        return 0
    if args.cmd == "build-ledger":
        print(json.dumps(write_ledger(ROOT, Path(args.out), ref=args.ref), ensure_ascii=False, indent=2))
        return 0
    if args.cmd == "rehearse-export":
        short_sha = ap._git_bytes(ROOT, "rev-parse", "--short", args.ref).decode("utf-8").strip()
        out_dir = Path(args.out) if args.out else DEFAULT_EXPORT_ROOT / f"clean-export-{short_sha}"
        res = rehearse_clean_export(
            ROOT,
            out_dir,
            ref=args.ref,
            include_raw_data=args.include_raw_data,
            run_checks=not args.no_checks,
        )
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0 if res["ok"] else 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
