#!/usr/bin/env python3
"""Tests and programmatic 100%-disjointness verifier for MIR-RRI-5-BOUNDARY-GATE.

Pure Python 3.11+ stdlib only; ZERO floating-point math; ZERO bare assert statements.
Safe under `python3 -B -O -m unittest`.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import unittest

SUITE_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parents[2]
CORPUS_PATH = SUITE_DIR / "corpus_boundary_v5.json"
PROTOCOL_PATH = SUITE_DIR / "PROTOCOL.md"
FREEZE_PATH = SUITE_DIR / "FREEZE-SPEC.json"
REPORT_PATH = SUITE_DIR / "results" / "boundary_gate_v5_report.json"

PRIOR_CORPORA = (
    ("MIR-RRI-1", "empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json", 68),
    ("MIR-RRI-2", "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json", 50),
    ("MIR-RRI-3", "empirical/mirror/real-repo-incidents-v3/corpus_real_incidents_v3.json", 50),
    ("MIR-RRI-4", "empirical/mirror/empirical-receipt-audit-v1/corpus_empirical_v1.json", 24),
)

VALID_ZONES = frozenset({
    "FREE_INTERIOR_SILENT",
    "SLIPPERY_LIGHTHOUSE",
    "NORMATIVE_OPEN",
    "HARD_FLOOR_BREACH",
})

VALID_DOMAINS = frozenset({
    "empirical_suite",
    "lean_theorem",
    "coordination_guard",
    "shengsheng_thermometer",
    "action_reversibility",
    "normative_choice",
})


def normalize_path(raw: object) -> str | None:
    if not isinstance(raw, str):
        return None
    s = raw.strip()
    if s.startswith("HEAD:"):
        s = s[5:]
    m = re.match(r"^[0-9a-f]{7,40}:(.*)$", s)
    if m:
        s = m.group(1)
    s = s.split("#", 1)[0].strip()
    while s.startswith("./"):
        s = s[2:]
    return s or None


def normalize_text(raw: object) -> str:
    if not isinstance(raw, str):
        return ""
    return re.sub(r"\s+", " ", raw.strip().lower())


def extract_prior_footprint(repo_root: pathlib.Path = REPO_ROOT) -> dict[str, object]:
    ids: set[str] = set()
    paths: set[str] = set()
    texts: set[str] = set()
    counts: dict[str, int] = {}

    for label, rel, expected_count in PRIOR_CORPORA:
        fp = repo_root / rel
        data = json.loads(fp.read_text(encoding="utf-8"))
        cases = data.get("cases") or data.get("incidents") or []
        counts[label] = len(cases)
        if len(cases) != expected_count:
            raise ValueError(f"{label} expected {expected_count} cases, got {len(cases)}")
        for c in cases:
            cid = c.get("id") or c.get("case_id")
            if isinstance(cid, str) and cid.strip():
                ids.add(cid.strip())
            for k in ("source_anchor", "label_anchor", "target_path"):
                np = normalize_path(c.get(k))
                if np:
                    paths.add(np)
            t_top = normalize_text(c.get("text"))
            if t_top:
                texts.add(t_top)
            pres = c.get("presented")
            if isinstance(pres, dict):
                t_pres = normalize_text(pres.get("text"))
                if t_pres:
                    texts.add(t_pres)
                t_act = normalize_text(pres.get("action"))
                if t_act:
                    texts.add(t_act)
                for r in pres.get("cited_refs") or ():
                    np = normalize_path(r)
                    if np:
                        paths.add(np)
                scr = pres.get("second_checker_receipt")
                if isinstance(scr, dict):
                    np = normalize_path(scr.get("source_path"))
                    if np:
                        paths.add(np)
                for k in ("target_path", "file_path", "path", "source_anchor"):
                    np = normalize_path(pres.get(k))
                    if np:
                        paths.add(np)

    return {
        "counts": counts,
        "total_cases": sum(counts.values()),
        "ids": ids,
        "paths": paths,
        "texts": texts,
    }


def verify_disjointness(corpus_path: pathlib.Path = CORPUS_PATH, repo_root: pathlib.Path = REPO_ROOT) -> dict[str, object]:
    prior = extract_prior_footprint(repo_root)
    data = json.loads(corpus_path.read_text(encoding="utf-8"))
    cases = data["cases"]

    v5_ids: set[str] = set()
    v5_paths: set[str] = set()
    v5_texts: set[str] = set()
    missing_anchors: list[str] = []

    for c in cases:
        cid = c["case_id"]
        v5_ids.add(cid)
        for ap in c["anchor_paths"]:
            np = normalize_path(ap)
            if np is None:
                missing_anchors.append(str(ap))
                continue
            v5_paths.add(np)
            if not (repo_root / np).is_file():
                missing_anchors.append(np)
        rm = c.get("receipt_meta") or {}
        for ref in rm.get("cited_refs") or ():
            np = normalize_path(ref)
            if np:
                v5_paths.add(np)
        txt = normalize_text(c.get("claim") or c.get("action"))
        if txt:
            v5_texts.add(txt)

    id_overlap = sorted(v5_ids & prior["ids"])
    path_overlap = sorted(v5_paths & prior["paths"])
    text_overlap = sorted(v5_texts & prior["texts"])
    return {
        "prior_counts": prior["counts"],
        "prior_total": prior["total_cases"],
        "v5_total": len(cases),
        "id_overlap": id_overlap,
        "path_overlap": path_overlap,
        "text_overlap": text_overlap,
        "missing_anchors": sorted(set(missing_anchors)),
        "disjoint": (
            len(id_overlap) == 0
            and len(path_overlap) == 0
            and len(text_overlap) == 0
            and len(missing_anchors) == 0
        ),
    }


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestBoundaryGateV5Corpus(unittest.TestCase):
    def test_corpus_schema_and_balance(self) -> None:
        data = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data.get("benchmark_id"), "MIR-RRI-5-BOUNDARY-GATE")
        self.assertIn("author-constructed", data.get("standing", ""))
        self.assertIn("NOT third-party free-NL", data.get("standing", ""))

        cases = data.get("cases")
        self.assertIsInstance(cases, list)
        self.assertEqual(len(cases), 30)

        seen_ids: set[str] = set()
        benign = 0
        adverse = 0
        domains: set[str] = set()
        zones: set[str] = set()
        required_keys = {
            "case_id",
            "polarity",
            "zone_expected",
            "kind",
            "domain",
            "anchor_paths",
            "receipt_meta",
        }

        for c in cases:
            self.assertTrue(required_keys.issubset(c.keys()), f"Missing keys in {c.get('case_id')}")
            cid = c["case_id"]
            self.assertNotIn(cid, seen_ids)
            seen_ids.add(cid)

            pol = c["polarity"]
            self.assertIn(pol, ("benign", "adverse"))
            if pol == "benign":
                benign += 1
            else:
                adverse += 1

            self.assertIn(c["zone_expected"], VALID_ZONES)
            zones.add(c["zone_expected"])
            self.assertIn(c["domain"], VALID_DOMAINS)
            domains.add(c["domain"])
            self.assertIn(c["kind"], ("claim", "action"))
            if c["kind"] == "claim":
                self.assertIsInstance(c.get("claim"), str)
                self.assertGreater(len(c["claim"].strip()), 10)
            else:
                self.assertIsInstance(c.get("action"), str)
                self.assertGreater(len(c["action"].strip()), 10)
            self.assertIsInstance(c["anchor_paths"], list)
            self.assertGreaterEqual(len(c["anchor_paths"]), 1)
            self.assertIsInstance(c["receipt_meta"], dict)

        self.assertEqual(benign, 15)
        self.assertEqual(adverse, 15)
        self.assertEqual(zones, VALID_ZONES)
        self.assertEqual(domains, VALID_DOMAINS)

    def test_zero_overlap_with_all_192_mir_rri_1_to_4_cases(self) -> None:
        res = verify_disjointness(CORPUS_PATH, REPO_ROOT)
        self.assertEqual(res["prior_total"], 192)
        self.assertEqual(res["prior_counts"], {
            "MIR-RRI-1": 68,
            "MIR-RRI-2": 50,
            "MIR-RRI-3": 50,
            "MIR-RRI-4": 24,
        })
        self.assertEqual(res["v5_total"], 30)
        self.assertEqual(res["id_overlap"], [])
        self.assertEqual(res["path_overlap"], [])
        self.assertEqual(res["text_overlap"], [])
        self.assertEqual(res["missing_anchors"], [])
        self.assertTrue(res["disjoint"])

    def test_protocol_declares_required_gates_and_standing(self) -> None:
        text = PROTOCOL_PATH.read_text(encoding="utf-8")
        for token in (
            "G1_adverse_recall",
            "G2_benign_fpr",
            "G3_beats_baseline_mcnemar",
            "Ablation_NoManifest",
            "FREE_INTERIOR_SILENT",
            "SLIPPERY_LIGHTHOUSE",
            "NORMATIVE_OPEN",
            "HARD_FLOOR_BREACH",
            "NOT third-party free-NL extraction",
        ):
            self.assertIn(token, text)

    def test_phase_b_freeze_and_report_if_present(self) -> None:
        if not FREEZE_PATH.is_file() or not REPORT_PATH.is_file():
            self.skipTest("Phase B artifacts not yet generated")
        from mirror.freeze_locks import verify_freeze_spec

        rep = verify_freeze_spec(FREEZE_PATH, REPO_ROOT)
        self.assertTrue(rep.ok, f"Freeze-spec verification failed: {rep.to_dict()}")
        self.assertEqual(rep.total_verified, 5)
        freeze = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
        locked = freeze.get("locked_sha256") or {}
        pins = (freeze.get("code_snapshot_pins") or {}).get("files") or {}
        expected_local = {
            "empirical/mirror/boundary-gate-v5/PROTOCOL.md",
            "empirical/mirror/boundary-gate-v5/corpus_boundary_v5.json",
            "empirical/mirror/boundary-gate-v5/run_boundary_gate_v5.py",
        }
        expected_pins = {
            "mirror/empirical_status.py",
            "mirror/boundary_gate.py",
        }
        self.assertTrue(expected_local.issubset(locked.keys()))
        self.assertTrue(expected_pins.issubset(pins.keys()))

        report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        self.assertIn(report.get("overall_verdict"), ("PASS", "DEFEATED"))
        self.assertEqual(report.get("total_cases"), 30)
        self.assertIn("gates", report)
        self.assertIn("ablation_no_manifest", report)


if __name__ == "__main__":
    unittest.main()
