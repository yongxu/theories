"""Focused checks of the lookup, archived locators and two original failure records."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import gzip
import json
import re
import unittest

import earlier
import evidence
import recover
import replay
from sources import ARCHIVE, RESULTS, ROOT, changes, git, objects, tree


class ReceiptTests(unittest.TestCase):
    def test_detached_runs_do_not_imply_success_or_allow_drift(self):
        summary = {"receipt": "old.json", "passed": True, "empty_axiom_audits": 1}
        full = {"passed": True, "empty_axiom_audits": ["A.read"]}
        earlier.check_summary(summary, full)
        for change in ({"passed": False}, {"failure": "aborted"}, {"clean_audit": False},
                       {"empty_axiom_audits": []}, {"status": "stale"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                earlier.check_summary(summary, dict(full, **change))
        source = b"#print axioms read\n"
        log = b"'A.read' does not depend on any axioms\n"
        self.assertEqual(earlier.audit_log({}, full, source, log, False), {"A.read": []})
        for wrong_source, wrong_log in ((source, b""), (source, log.replace(b"read", b"see")),
                                       (source.replace(b"read", b"see"), log),
                                       (source, b"'A.read' depends on axioms: [propext]\n")):
            with self.assertRaises(ValueError):
                earlier.audit_log({}, full, wrong_source, wrong_log, False)
        before = b"import First\nbody"
        for current, kind in ((before, "same"), (b"import First -- note\nbody", "first-line-comment"),
                              (b"import First -- note\nnew body", "different"),
                              (b"import Other\nbody", "different")):
            self.assertEqual(earlier.difference(before, current), kind)

    def test_inconsistent_or_forbidden_audits_are_rejected(self):
        good = {"A.read": ["Quot.sound", "propext"], "A.use": []}
        self.assertEqual(replay.unique_reports([good, {"A.read": ["propext", "Quot.sound"]}]), good)
        for deps in (["propext"], ["sorryAx"], ["Lean.ofReduceBool"], ["assumed"]):
            with self.subTest(deps=deps), self.assertRaises(ValueError):
                key = "A.read" if deps == ["propext"] else "A.assume"
                replay.unique_reports([good, {key: deps}])
        module = {"clean": True, "exit_code": 0}
        for key in ("proof_holes", "custom_axioms", "forbidden_source", "native_decide_used",
                    "forbidden_axioms", "unaudited_new_declarations"):
            with self.subTest(key=key):
                bad = {key: True}
                self.assertTrue(evidence.failed(bad))
                self.assertTrue(evidence.failed({"lean": {"status": "passed", **bad, "modules": [module]}}))
                self.assertTrue(evidence.failed({"lean": {"status": "passed", "modules": [module | bad]}}))

    def test_replay_rejects_a_different_compiler(self):
        with TemporaryDirectory() as tmp, patch("replay.run", return_value="Lean (version 4.30.0, ...)"):
            with self.assertRaisesRegex(ValueError, "Unexpected compiler"):
                replay.compile_audits("example", Path(tmp) / "check", {}, {})

    def test_wrapped_axioms_require_every_exact_name_and_dependency(self):
        first = "'A.one' depends on axioms: [propext,\n  Quot.sound]\n"
        next_row = "'A.two' does not depend on any axioms\n"
        expected = {"A.one": ["Quot.sound", "propext"], "A.two": []}
        replay.check_reports(first + next_row, expected)
        report = dict(compiler_output=first + next_row, audits=2, clean=True, exit_code=0,
                      nonempty_audits={"A.one": ["propext", "Quot.sound"]})
        self.assertEqual(evidence.compiler_audits(report), expected)
        for changes in ({"clean": False}, {"exit_code": 1}, {"audits": 1},
                        {"nonempty_audits": {}}, {"forbidden_axioms": {"A.one": ["a"]}},
                        {"compiler_output": first + next_row * 2}):
            self.assertEqual(evidence.compiler_audits(report | changes), {})
        for bad in [first, first + next_row * 2, first + next_row + "unaccounted",
                    first.replace("propext", "other") + next_row, first + next_row.replace("two", "three")]:
            with self.subTest(report=bad), self.assertRaises(ValueError):
                replay.check_reports(bad, expected)

    def test_an_input_or_changed_artifact_is_not_a_module_receipt(self):
        name, path = "a/L.lean", "a/verification.json"
        source = b"theorem a : True := trivial"
        digest = sha256(source).hexdigest()
        row = dict(module="L", declarations=["a"], kernel_checked=True)
        receipt = dict(status="passed", modules=[row], source_sha256={"L": digest},
                       artifact_sha256={"L.lean": digest}, source_unchanged_during_check=True)

        def lookup(doc):
            data = {"f": source, "r": json.dumps(doc).encode()}
            return evidence.trace({name: "f", path: "r"}, data.__getitem__, {name: {"a"}})

        self.assertTrue(lookup(receipt)[name]["a"][0]["kernel_checked"])
        self.assertFalse(lookup(receipt | {"artifact_sha256": {"L.lean": "x"}}))
        self.assertFalse(lookup(receipt | {"source_unchanged_during_check": False}))
        self.assertFalse(lookup(dict(status="passed", modules=[row], source_hashes={name: digest})))
        self.assertFalse(lookup(receipt | {"modules": [row | {"exit_code": 1}]}))
        for loose in [dict(source_hashes={name: digest}), dict(sources={name: digest}, modules=[]),
                      dict(source=name, source_sha256=digest, declarations=["a"]),
                      dict(modules=[row], source_paths={"L": name}, source_hashes={"L": digest}),
                      dict(modules=[row], source_sha256={"L": "other"},
                           sources={"L": {"path": name, "sha256": digest}}),
                      dict(modules=[row | {"source": "elsewhere/L.lean", "source_sha256": digest}],
                           source_hashes={name: digest})]:
            with self.subTest(fields=list(loose)):
                self.assertFalse(lookup(dict(status="passed", **loose)))
        for bad in [dict(source_changed_during_run=True),
                    dict(lean={"status": "failed", "modules": [row]}),
                    dict(lean={"status": "passed", "modules": [row | {"exit_code": 1}]})]:
            with self.subTest(bad=bad):
                self.assertFalse(lookup(receipt | bad))

    def test_find_and_export_resolve_relative_paths_in_the_same_tree(self):
        data = b"theorem example := True"
        digest = sha256(data).hexdigest()
        root = replay.L + "example/"
        near, far = root + "checks/P.lean", root + "P.lean"
        rec = root + "checks/verification.json"
        report = dict(passed=True, modules={"P": dict(source="P.lean", source_sha256=digest)})
        blobs = {near: data, far: data, rec: json.dumps(report).encode()}
        old = {k: k for k in blobs}
        for requested in ({near: digest, far: digest}, {near: digest}, {far: digest}):
            _, mapping = evidence.scan(old, blobs.__getitem__, requested)
            self.assertEqual(set(mapping), {near} & set(requested))
        blobs[near] = b"changed"
        _, mapping = evidence.scan(old, blobs.__getitem__, {far: digest})
        self.assertEqual(set(mapping), {far})

    def test_manifest_does_not_become_a_lean_check_by_naming_a_module(self):
        for source in (dict(module="P", source_path="P.lean", source_sha256="d"),
                       dict(module="P", source_paths={"P": "P.lean"}, source_sha256={"P": "d"})):
            for checked in (False, True):
                receipt = dict(source, passed=True)
                if checked:
                    receipt["kernel_checked"] = True
                links = list(evidence.package_sources(receipt, "pkg/verification.json",
                             {"pkg/P.lean": "d"}, {"d"}, evidence.by_module(receipt)))
                self.assertEqual(links, [("pkg/P.lean", "P")] if checked else [])

    def test_old_command_rejects_conflicting_flags(self):
        root = "experiments/shared-renewal-capability/formal/"
        path = root + "Probe.lean"
        receipt = dict(command=["lean", "Probe.lean"], source_sha256="d", exit_code=0,
                       contains_custom_axiom_declaration=False, contains_sorry=False)

        def links(doc):
            return list(evidence.package_sources(doc, root + "verification.json",
                                                  {path: "d"}, {"d"}, evidence.by_module(doc)))

        self.assertEqual(links(receipt), [(path, "source")])
        self.assertFalse(links(receipt | {"command": ["lean", 1]}))
        for flag in ("contains_native_decide", "contains_sorry_token", "output_contains_sorryAx"):
            self.assertFalse(links(receipt | {flag: True}))

    def test_two_old_lean_build_schemas(self):
        source = b"def x := 0"
        key = "a/L.lean"
        row = dict(module="L", source=key, clean=True, source_sha256=sha256(source).hexdigest(),
                   checked=True, exit_code=0, audit_order_matches=True, unexpected_dependencies=[])
        old = {"a/verification.json": "r", key: "s"}
        for obj in [dict(lean=dict(status="passed", modules=[row])),
                    dict(build_status="passed", inputs_unchanged=True,
                         fresh_temporary_build=True, modules=[row])]:
            def trace(exit_code):
                row["exit_code"] = exit_code
                blobs = {"r": json.dumps(obj).encode(), "s": source}
                return evidence.trace(old, blobs.__getitem__, {key: {"x"}})

            self.assertTrue(trace(0))
            self.assertFalse(trace(1))

    def test_missing_namespace_is_only_a_lead(self):
        items = [[1, "theorem", "n", "A.B.n"], [7, "theorem", "h", "C.h"],
                 [8, "theorem", "h", "C.D.h"], [9, "def", "x", "A.x"]]
        result = evidence.check_names({"A.n", "C.h", "x"}, {"A.B.n", "C.D.h"}, items)
        self.assertEqual(result["not_listed"], ["A.n", "C.h", "x"])
        self.assertEqual(result["exact_source_lines"], {"C.h": [7]})
        self.assertEqual(result["check_namespace"], {"A.n": [{"line": 1, "candidate": "A.B.n"}]})

    def test_by_source_preserves_unresolved_names_and_original_status(self):
        files = [dict(path=k) for k in "abc"]
        request = ("old", "superseded", {"A.wanted"})
        links = {"a": [("a.json", "a", [request], {"A.other"}, None, {"A.wanted": []})],
                 "b": [("b.json", "b", [], {"B.name"}, True, {})]}
        a, b, c = evidence.by_source(files, links)
        self.assertEqual([x["relation"] for x in (a, b, c)], ["binding", "package", "unmapped_yet"])
        self.assertEqual(a["receipts"][0]["listed"], ["A.other"])
        self.assertEqual(a["receipts"][0]["records"], [
            {"id": "old", "status": "superseded", "requested": ["A.wanted"]}])
        self.assertIsNone(a["receipts"][0]["kernel_checked"])
        self.assertEqual(b["receipts"][0]["records"], [])
        self.assertEqual(c["receipts"], [])

    def test_audit_shapes(self):
        rows = {"audits": [{"name": "A.f", "axioms": []},
                           {"declaration": "A.g", "dependencies": ["propext"]}],
                "empty_axiom_audits": ["A.h"], "standard_dependency_audits": {"A.i": ["Quot.sound"]}}
        self.assertEqual(evidence.listed(rows), {"A.f", "A.g", "A.h", "A.i"})
        self.assertEqual(evidence.dependencies(rows)["A.g"], ["propext"])
        self.assertEqual(evidence.dependencies({"audits": 12, "empty_axiom_audits": 9}), {})
        with self.assertRaises(ValueError):
            evidence.dependencies(rows | {"axiom_dependencies": {"A.g": []}})
        pkg = {"package": "DaoliUCIC", "modules": {"Test": {"public_symbols": {"A.x": []}}}}
        self.assertEqual(evidence.dependencies(evidence.by_module(pkg)["DaoliUCIC.Test"]), {"A.x": []})
        full = dict(pkg, modules=evidence.by_module(pkg))
        self.assertEqual(evidence.by_module(full), evidence.by_module(pkg))
        self.assertIn("One", evidence.by_module(dict(source_sha256={"One": "d"}, theorems=["A.x"])))
        row = {"theorem": "A.x", "axioms": ["propext"]}
        self.assertEqual(evidence.audit_lists(dict(theorem_audits=[row], audit_count=1)),
                         {"A.x": ["propext"]})
        for logs in [[row, row], [row], [row, {}], [row, {"theorem": "A.y", "axioms": None}]]:
            self.assertFalse(evidence.audit_lists(dict(theorem_audits=logs, audit_count=2)))
        single = {"source_sha256": "d", "declarations": ["R.f"], "kernel_checked": True}
        self.assertEqual(evidence.listed(evidence.by_module(single)["source"]), {"R.f"})

    def test_pointers_and_modules(self):
        data = {"modules": [{"module": "A", "source_sha256": "d"}], "sources": {"a/b~": "d"}}
        self.assertEqual(evidence.pointer(data, "/sources/a~1b~0"), "d")
        for index in ("-1", "00", " 0"):
            with self.assertRaises(ValueError):
                evidence.pointer(data, f"/modules/{index}")
        link = {"sha256_pointer": "/modules/0/source_sha256"}
        self.assertEqual(evidence.module_key(data, link), "A")
        with self.assertRaises(ValueError):
            evidence.by_module({"modules": data["modules"] * 2})
        copies = {name: {"sha256": "d"} for name in ("A", "B")}
        self.assertEqual(evidence.resolve_key(copies, "file", "d"), "file")

    def test_bound_requires_both_hashes_success_and_scope(self):
        rec = {"id": "case", "references": [
            {"role": "proof", "path": "f", "sha256": "s", "declarations": ["A.f"]},
            {"role": "receipt", "path": "r", "sha256": "h"}]}
        link = {"source": "f", "receipt": "r", "sha256_pointer": "/modules/A/sha256",
                "success_value": True, "success_pointer": "/passed"}

        def check(passed=True, digest="s", rhash="h", name="A.f", **fields):
            mod = dict(declarations=[{"name": name}], sha256="s", **fields)
            return evidence.bound(rec, link, digest, {"modules": {"A": mod}, "passed": passed},
                                  rhash, mod)

        self.assertEqual(check(), {"A.f"})
        for bad in [dict(passed=1), dict(passed=False), dict(rhash="x"), dict(digest="x"),
                    dict(name="B.f"), dict(exit_code=1), dict(kernel_checked=False)]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check(**bad)

    def test_package_only_does_not_supply_a_kernel_check(self):
        p = "a/x.lean"
        receipt = "a/details/verification.json"
        body = b"theorem n : True := trivial"
        digest = sha256(body).hexdigest()
        src = {"source_path": "../x.lean", "source_sha256": digest,
               "theorems": ["A.n"], "axiom_dependencies": {"A.n": []}}
        doc = {"passed": True, "modules": {"X": src}}
        blobs = {"a": body}
        old = {p: "a", receipt: "b"}

        def trace():
            blobs["b"] = json.dumps(doc).encode()
            return evidence.trace(old, blobs.__getitem__, {p: {"n", "A.n"}})

        result = trace()[p]
        self.assertFalse(result["n"][0]["listed"])
        self.assertEqual(result["n"][0]["possible_qualified_name"], "A.n")
        self.assertEqual(result["A.n"][0]["axiom_dependencies"], [])
        self.assertIsNone(result["A.n"][0]["kernel_checked"])
        self.assertEqual(result["A.n"][0]["records"], [])
        for data in (dict(source_path="../y.lean"), dict(source_sha256="x"), dict(passed=False)):
            doc["modules"]["X"] = src | data
            self.assertFalse(trace())
        doc.update(modules={"X": src}, status="failed")
        self.assertFalse(trace())


class HistoryTests(unittest.TestCase):
    def test_changed_regular_files(self):
        def raw(mode, status, path):
            return b":100644 " + mode + b" a b " + status + b"\0" + path + b"\0"

        stream = (b"@old\0\n" + raw(b"100644", b"M", b"a\t\n.lean") +
                  raw(b"120000", b"T", b"alias.lean") + raw(b"000000", b"D", b"lost.lean") +
                  b"@new\0\n" + raw(b"100755", b"A", b"@file.lean.txt"))
        self.assertEqual(list(changes(stream)), [
            ("old", "a\t\n.lean", "b"), ("new", "@file.lean.txt", "b")])

    def test_cache_complete_private_and_exclusive(self):
        with self.assertRaises(ValueError):
            recover.build(ROOT / "out.gz", ARCHIVE, [], {}, [], None)
        with TemporaryDirectory() as folder:
            dest = Path(folder) / "out.gz"
            item = {"role": "past", "oid": "b", "decls": [[8, "lemma", "n", "A.n"]]}
            with patch("recover.supplemental", return_value=[item]), redirect_stdout(StringIO()):
                recover.build(dest, ARCHIVE, [ARCHIVE], {}, [], None)
            self.assertEqual(list(recover.read_cache(dest)), [item])
            self.assertEqual(dest.stat().st_mode & 0o777, 0o600)
            with self.assertRaises(FileExistsError):
                recover.build(dest, ARCHIVE, [], {}, [], None)
            with gzip.open(dest, "wt") as out:
                recover.emit({"format": 1, "archive": ARCHIVE}, out)
            with self.assertRaises(ValueError):
                list(recover.read_cache(dest))


class ArchiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = dict(tree(ARCHIVE))

    def test_directory_omitted_three_bindings(self):
        with objects() as get:
            catalogue = {f["path"] for f in recover.archive(self.old, get)}
            outside = {p for p in self.old if p.endswith((".lean", ".lean.txt"))} - catalogue
            names = {}
            for key in ("organizational-rule-inheritance", "wisdom-root"):
                record = json.loads(get(self.old[RESULTS + "records/" + key + ".json"]))
                for link in record["proof_bindings"]:
                    if link["source"] in outside:
                        names[link["source"]] = record["status"]
            self.assertEqual(len(outside), 1389)
            self.assertEqual(Counter(names.values()), {"open": 2, "recorded-checked": 1})
            selected = {p: self.old[p] for p in names}
            added = list(recover.archived_extra(selected, catalogue, get))
            self.assertEqual({x["path"] for x in added}, set(names))
            self.assertTrue(all(x["decls"] and x["role"] == "uncatalogued" for x in added))

    def test_topics(self):
        data = json.loads(git("show", ARCHIVE + ":" + RESULTS + "data/generativity-chain.json"))
        entries = [e for s in data["sections"] for e in s["entries"]]
        self.assertEqual(len(entries), 94)
        paths = [link["path"].partition("#")[0] for e in entries for link in e["links"]]
        self.assertEqual((len(paths), len(set(paths))), (1237, 869))
        self.assertEqual(set(paths) - self.old.keys(), set())

    def test_detached_and_retained_logs(self):
        with objects() as get:
            rows = list(earlier.rows(self.old, dict(tree(earlier.PRIOR)), get))
        self.assertEqual(Counter(x["kind"] for x in rows), {"detached": 332, "retained": 12})
        self.assertEqual(len({x["summary"] for x in rows}), 61)
        self.assertEqual(Counter(x["comparison"] for x in rows),
                         {"same": 290, "first-line-comment": 8, "different": 46})
        self.assertEqual({x["source"] for x in rows if x["comparison"] == "different"}, {replay.CORE})
        self.assertEqual({Path(x["summary"]).name for x in rows if x["passed"] is None},
                         {"deductive-necessity-verification.json", "relational-dynamics-verification.json"})
        self.assertEqual(sum(x["passed"] is None for x in rows), 5)
        self.assertEqual(sum(x["recorded_log_hash"] for x in rows), 133)
        self.assertEqual(Counter(x["snapshot_basis"] for x in rows),
                         {"run": 330, "archive": 9, "source-commit": 2, "cross-run-copy": 3})
        self.assertEqual(sum(not x["audits"] for x in rows), 3)
        self.assertEqual(sum(len(x["audits"]) for x in rows), 5768)
        reports = replay.unique_reports(x["audits"] for x in rows)
        self.assertEqual((len(reports), sum(not v for v in reports.values())), (1872, 1325))
        name = "Generative.FormationProfileGap.same_left_same_feasible"
        found = [x for x in rows if name in x["audits"]]
        self.assertEqual(len(found), 2)
        self.assertTrue(all(x["comparison"] == "same" and x["path_basis"] == "path"
                            and x["passed"] and x["audits"][name] == [] for x in found))

    def test_replay_inventory(self):
        with objects() as get:
            modules = replay.ordered(list(replay.MODULES), lambda path: get(self.old[path]))
            originals = {sha256(get(self.old[path])).hexdigest() for path in modules.values()}
            self.assertEqual(len(originals), 168)
            audit = json.loads(get(self.old[replay.APP_RUN + "receipt.json"]))
            sources = set(audit["source_hashes"].values())
            builds = {x["module"]: x["source_sha256"] for x in audit["builds"]}
            self.assertEqual({name for name, digest in builds.items() if digest not in sources},
                             {"ApplicabilityFixtures", "CorrespondenceAudit"})
            self.assertEqual(len(originals | set(builds.values())), 174)
            readings, declarations = replay.reading_sources(lambda p: get(self.old[p]))
            added = {sha256(src).hexdigest() for src in readings.values()}
            self.assertEqual((len(added), len(declarations)), (22, 600))
            self.assertEqual(len(originals | set(builds.values()) | added), 189)
            per_module = replay.port_sources(lambda p: get(self.old[p]), readings)
            audited = replay.unique_reports([declarations, *per_module.values()])
            self.assertEqual((len(audited), sum(not deps for deps in audited.values())), (1329, 1129))
            added = {sha256(src).hexdigest() for src in readings.values()}
            self.assertEqual((len(readings), len(added)), (44, 44))
            self.assertEqual(len(originals | set(builds.values()) | added), 211)
            recipes, reports = replay.recipe_sources(lambda p: get(self.old[p]))
            recipe_blobs = {sha256(src).hexdigest() for src in recipes.values()}
            audited = replay.unique_reports(reports.values())
            self.assertEqual((len(recipes), len(audited)), (8, 1767))
            self.assertEqual(sum(not deps for deps in audited.values()), 290)
            self.assertEqual(len(originals | set(builds.values()) | added | recipe_blobs), 216)

    def test_applicability_reading_and_use(self):
        base = replay.APP.removesuffix("formal/")
        data = json.loads(git("show", ARCHIVE + ":" + base + "results.json"))
        cases = data["cases"]
        self.assertEqual(len(cases), 17)
        self.assertEqual(Counter(x["result"]["status"] for x in data["grid"]),
                         {"sensory_prediction_mismatch": 24, "complete": 16, "receipt_missing": 8})
        results = [case["result"] for case in data["grid"]]
        self.assertEqual(Counter((x["status"], x["income"]) for x in results),
                         {("complete", "10"): 6, ("complete", "0"): 10,
                          ("receipt_missing", "10"): 2, ("receipt_missing", "0"): 6,
                          ("sensory_prediction_mismatch", "0"): 24})
        for result in results:
            if result["status"] == "receipt_missing":
                self.assertEqual(result["actual_attempts"], 1)
                self.assertIsNone(result["record"])
                self.assertFalse(result["retained"])
        used, masked = cases["primary_changed"], cases["primary_reader_clamped"]
        self.assertFalse(used["config"]["clamp"])
        self.assertEqual(used["config"] | {"clamp": True}, masked["config"])
        self.assertEqual(used["checkpoint"], masked["checkpoint"])
        control = used["checkpoint"]["controller"]
        self.assertEqual(control["record"], {"sensor": 1, "receipt": 0, "valid": True})
        self.assertEqual(control["candidates"], [1, 2])
        self.assertFalse(control["retained"])
        for row, word, amount, loss in [(used, "", "10", 10), (masked, "aaaaa", "0", 20)]:
            end = row["result"]
            self.assertEqual((end["word"], end["income"], end["wasted"]), (word, amount, loss))
            self.assertEqual(end["actual_attempts"], 2)
            self.assertTrue(end["original_H_unchanged"])
        self.assertIsNone(cases["missing_receipt"]["result"]["record"])
        self.assertFalse(cases["interrupted_final_retention"]["result"]["retained"])
        self.assertEqual(cases["misleading_receipt"]["result"]["candidates"], [0])

    def test_arrival_and_receipt_can_disagree(self):
        raw = git("show", replay.APP_REV + ":" + replay.APP_DATA)
        self.assertEqual(raw, git("show", ARCHIVE + ":" + replay.APP_DATA))
        data = json.loads(raw)
        grid = data["grid"]
        for first, second in [(2, 18), (44, 24)]:
            a, b = grid[first], grid[second]
            for key in ("prefix", "native_trace", "result"):
                self.assertEqual(a[key], b[key])
            self.assertEqual(a["checkpoint"]["controller"], b["checkpoint"]["controller"])
            self.assertEqual({k for k in a["config"] if a["config"][k] != b["config"][k]},
                             {"tau", "sigma", "receipt_mode"})
            self.assertEqual(a["config"]["receipt_mode"], "complemented")
            self.assertEqual(b["config"]["receipt_mode"], "faithful")
            if first == 2:
                self.assertEqual([(row["config"]["tau"], row["config"]["sigma"])
                                  for row in (a, b)], [(0, 0), (1, 1)])
            pa, pb = [row["trace"][-1]["state"]["physical"] for row in (a, b)]
            self.assertEqual({k for k in pa if pa[k] != pb[k]}, {"tau", "sigma", "receipt_mode"})
            self.assertEqual(pa["transferred"], pb["transferred"])
            self.assertEqual([x["observation"] for x in a["native_trace"]
                              if x["observation"] is not None], [1, 0, 0, 1])
            self.assertEqual(replay.deliveries(a), (10, 0))
            self.assertEqual(replay.deliveries(b), (0, 10))
            self.assertEqual(a["checkpoint"]["physical"]["transferred"], 10)
            self.assertEqual(b["checkpoint"]["physical"]["transferred"], 0)
        self.assertEqual(grid[18], data["cases"]["primary_changed"] | {"prefix": "ordinary"})
        rows = [*grid, *data["cases"].values()]
        self.assertEqual(replay.arrival_readings(rows), [(16, 6), (24, 2), (22, 0)])
        # Readout.firstJudge on a listed family. Use only the first example
        # of each reading and check the answer on every listed history.
        def reading(row):
            return row["native_trace"], next(iter(replay.transfer_bits(row)), False)

        table = [(reading(row), replay.deliveries(row)) for row in rows]
        for observation, actual in table:
            self.assertEqual(next((a for o, a in table if o == observation), ()), actual)
        # A supplied first-arrival bit need not settle the second one elsewhere.
        with patch.object(replay, "deliveries", side_effect=[(0, 10), (0, 0)]), \
                patch.object(replay, "transfer_bits", side_effect=[[False, True], [False, False]]):
            self.assertEqual(replay.arrival_readings([a, b])[-1], (1, 1))
        with patch.object(replay, "transfer_bits", return_value=[False, True]):
            with self.assertRaises(ValueError):
                replay.arrival_readings([a])
        a["result"]["income"] = "0"
        with self.assertRaises(ValueError):
            replay.deliveries(a)

    def test_generated_feedback_receipts(self):
        with objects() as get:
            for part, cases, edges, attempts, total in [
                    ("remaining-dependency", 28, 334, 333, 446),
                    ("calibration-revision", 25, 263, 262, 399),
                    ("recipe-grounding", 33, 615, 602, 800)]:
                key = replay.F + part + "/formal/verification.json"
                receipt = json.loads(get(self.old[key]))
                self.assertEqual(receipt["status"], "passed")
                self.assertIs(receipt["source_hashes_stable"], True)
                for field in ("generated_fixture", "independent_runtime_receipt"):
                    self.assertEqual(sha256(get(self.old[receipt[field]])).hexdigest(),
                                     receipt[field + "_sha256"])
                fixture = receipt["generated_fixture"]
                digest = receipt["generated_fixture_sha256"]
                modules = evidence.by_module(receipt)
                name = Path(fixture).stem
                self.assertIn((fixture, name), evidence.package_sources(
                    receipt, key, {fixture: digest}, {digest}, modules))
                if part == "recipe-grounding":
                    original = replay.F + "recipe-grounding/formal/RecipeGrounding.lean"
                    snapshot = str(Path(fixture).parent / "snapshots" / original)
                    original_hash = sha256(get(self.old[original])).hexdigest()
                    saved_hash = sha256(get(self.old[snapshot])).hexdigest()
                    self.assertNotEqual(original_hash, saved_hash)
                    inputs = {original: original_hash, snapshot: saved_hash}
                    self.assertEqual(list(evidence.package_sources(
                        receipt, key, inputs, set(inputs.values()), modules)), [(snapshot, "RecipeGrounding")])
                self.assertEqual(receipt["saved_correspondence_theorem_count"], total)
                audits = evidence.audit_lists(modules[name])
                self.assertEqual(len(audits), total)
                self.assertEqual(sum(n.endswith("_core_trace") for n in audits), cases)
                rows = receipt["coverage"]["cases"]
                self.assertEqual((len(rows), sum(r["event_attempts"] for r in rows)), (cases, attempts))
                independent = json.loads(get(self.old[receipt["independent_runtime_receipt"]]))
                self.assertEqual(independent["status"], "passed")
                path = replay.F + part + ("/results.json" if part == "recipe-grounding" else "-results.json")
                raw = get(self.old[path])
                self.assertEqual(sha256(raw).hexdigest(), independent["results_sha256"])
                self.assertEqual(receipt["source_hashes"][path], independent["results_sha256"])
                saved_rows = json.loads(raw)["cases"]
                self.assertEqual([(c["name"], len(c["trace"])) for c in saved_rows],
                                 [(r["name"], r["states"]) for r in rows])
                self.assertEqual(sum(len(c["trace"]) - 1 for c in saved_rows), edges)
                if part == "remaining-dependency":
                    self.assertEqual([r["name"] for r in rows if not r["ancestry_admissible"]],
                                     ["capacity_forty"])
                if part == "recipe-grounding":
                    counts = Counter((r["status"], r["retention_status"]) for r in rows)
                    self.assertEqual(counts["complete", "funding:calibration_retention"], 13)
                    self.assertEqual(counts["decoder_unresolved", "retained"], 11)
                    self.assertEqual(counts["complete", "retained"], 6)
                    saved = {r["name"] for r in rows if r["status"] == "complete"
                             and r["retention_status"] == "retained"}
                    self.assertEqual({n for n in saved if not n.startswith("positive_")},
                                     {"mismatch_raw_clamped", "old_report_error_raw_clamped"})

    def test_operating_the_acquired_reader_and_retaining_it_are_distinct(self):
        path = replay.F + "recipe-grounding/results.json"
        cases = {c["name"]: c for c in json.loads(git("show", ARCHIVE + ":" + path))["cases"]}
        for prefix, diagnosis in (("mismatch", "same_setting_discrepancy"),
                                  ("old_report_error", "old_weak_report_contradicted")):
            used, raw = (cases[prefix + suffix] for suffix in ("_inversion_learned", "_raw_clamped"))
            self.assertEqual(used["parameters"] | {"policy": "raw_clamped"}, raw["parameters"])
            self.assertEqual(used["trace"][:13], raw["trace"][:13])
            for case, decoded, answer, retained in [(used, 0, diagnosis, False), (raw, 1, "unobserved", True)]:
                contact, read = case["trace"][12:14]
                self.assertEqual(contact["kind"], "full_stock_contact")
                self.assertEqual(contact["state"]["recipe"]["wires"], [1, 0])
                self.assertEqual(contact["state"]["controller"]["contact"], [1, 1, 1])
                self.assertEqual(read["kind"], "formed_decoder_read")
                self.assertEqual(read["state"]["controller"]["contact"], [1, 1, decoded])
                controller = case["final"]["controller"]
                self.assertEqual(controller["diagnosis"], answer)
                self.assertIs(controller["retained"], retained)
                self.assertEqual(case["status"], "complete")
            self.assertEqual(used["trace"][13]["charge"], raw["trace"][13]["charge"])
            self.assertEqual(used["retention_status"], "funding:calibration_retention")
            self.assertIn("fresh_weak_contact", [s["kind"] for s in used["trace"]])
            self.assertNotIn("fresh_weak_contact", [s["kind"] for s in raw["trace"]])

    def test_applicability_supplementary_audit(self):
        raw = git("show", ARCHIVE + ":" + replay.APP_RUN + "receipt.json")
        receipt = json.loads(raw)
        modules = evidence.by_module(receipt)
        proof = modules["ApplicabilityProofs"]
        name = "AcquiredApplicability.policy_reads_acquired_failure"
        self.assertIn(name, evidence.listed(proof))
        self.assertEqual(evidence.dependencies(proof)[name], [])
        self.assertIsNone(proof.get("kernel_checked"))
        self.assertEqual(len(receipt["declaration_audit"]["complete_inventory"]), 454)
        self.assertNotIn(name, evidence.dependencies(modules["CorrespondenceAudit"]))
        self.assertEqual(sum(len(evidence.dependencies(m)) for m in modules.values()), 454)
        for invalid in ({"passed": False}, {"exit_code": 1}, {"audit_complete": False}):
            broken = dict(receipt, builds=[*receipt["builds"][:-1], receipt["builds"][-1] | invalid])
            self.assertNotIn(name, evidence.dependencies(evidence.by_module(broken)["ApplicabilityProofs"]))
        unstable = dict(receipt, source_hashes_stable=False)
        self.assertNotIn(name, evidence.dependencies(evidence.by_module(unstable)["ApplicabilityProofs"]))
        receipt["accepted"] = False
        self.assertTrue(evidence.failed(receipt))
        self.assertNotIn(name, evidence.listed(evidence.by_module(receipt)["ApplicabilityProofs"]))

    def test_old_checker_binding_keeps_failed_attempt_separate(self):
        root = "experiments/recipient-value-learning/formal/"
        with objects() as get:
            check = sha256(get(self.old[root + "check.py"])).hexdigest()
            path = root + "OddsEnvelope.lean"
            digest = sha256(get(self.old[path])).hexdigest()
            for stamp, ok in [("20261006T013020004465Z", False), ("20261006T013145216682Z", True)]:
                log = root + "development/" + stamp + "/audit.json"
                rec = json.loads(get(self.old[log]))
                if ok:
                    self.assertEqual(rec["checker_sha256"], check)
                self.assertEqual(rec["status"], "passed" if ok else "failed")
                found = list(evidence.package_sources(rec, log, {path: digest},
                                                       {digest}, evidence.by_module(rec)))
                self.assertEqual(found, [(path, "OddsEnvelope")] if ok else [])

    def test_citations(self):
        # Every locator exposed by guide must point to a real declaration at
        # that version, not just to the right basename or a namespace guess.
        prefix = r"^\s*(?:(?:noncomputable|private) )?(?:theorem|lemma|def|structure|inductive|abbrev)\s+"
        found, raw, count = set(), {}, 0
        with objects() as get:
            for group, body in recover.guide_entries():
                for ref in group["citations"]:
                    rev, path = ref["rev"], ref["path"]
                    if (rev, path) not in raw:
                        data = get(self.old[path]) if rev == ARCHIVE else git("show", rev + ":" + path)
                        raw[rev, path] = data.decode().splitlines()
                    with self.subTest(section=group["section"], **ref):
                        self.assertGreater(ref["line"], 0)
                        self.assertRegex(raw[rev, path][ref["line"] - 1],
                                         prefix + re.escape(ref["name"]) + r"(?=\s|:|$)")
                    found.add((group["section"], ref["name"]))
                    count += 1
        self.assertIn(("UNDERSTANDING.zh.md#use", "exact_possible_iff_resolves"), found)
        self.assertIn(("ORIGINS.zh.md#finite", "same_left_same_feasible"), found)
        self.assertIn(("UNDERSTANDING.zh.md#renewal", "revising_loop"), found)
        self.assertIn(("UNDERSTANDING.zh.md#recipe", "mismatch_raw_clamped_saved_run"), found)
        self.assertIn(("UNDERSTANDING.zh.md#recipe", "judges_iff_lumpedOn"), found)
        self.assertIn(("UNDERSTANDING.zh.md#correspondence", "revising_history_length"), found)
        docs = Path(__file__).parent.glob("*.zh.md")
        self.assertEqual(count, sum(row.count("`") // 2 - 1 for doc in docs
                                    for row in doc.read_text().splitlines() if row.startswith("> `")))

    def archived_trial(self, lab, freeze):
        base = "experiments/" + lab + "/"
        frozen = git("show", freeze + ":" + base + "FREEZE-SPEC.json")
        self.assertEqual(frozen, git("show", ARCHIVE + ":" + base + "FREEZE-SPEC.json"))
        plan = json.loads(frozen)
        result = json.loads(git("show", ARCHIVE + ":" + base + "results.json"))
        expected = plan.pop("freeze_payload_sha256")
        canonical = json.dumps(plan, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(sha256(canonical).hexdigest(), expected)
        self.assertEqual(expected, result["freeze_payload_sha256"])
        self.assertEqual(len(plan["heldout_seeds"]), result["heldout_seed_count"])
        for path, digest in plan["source_hashes"].items():
            for rev in [freeze, ARCHIVE]:
                self.assertEqual(sha256(git("show", rev + ":" + base + path)).hexdigest(), digest)
        return plan, result

    def test_generative_viability_original_counts(self):
        plan, result = self.archived_trial("generative-viability-lab", "8891d52364")
        self.assertEqual(len(result["episodes"]), 840)
        self.assertEqual(plan["heldout_seeds"], list(range(5001, 5041)))
        for key, expected in zip(("H1", "H2", "H3", "H4", "H5"), (34, 32, 22, 24, 0)):
            regime = plan["hypotheses"][key]["regime_id"]
            for model in (["OpenViability-J", "Ungated-Refine"] if key == "H3" else ["OpenViability-J"]):
                rows = [e for e in result["episodes"] if e["regime_id"] == regime and e["architecture"] == model]
                self.assertEqual(sorted(e["seed"] for e in rows), plan["heldout_seeds"])
                self.assertEqual(sum(e["survived"] for e in rows), 0 if model == "Ungated-Refine" else expected)
        h3, verdicts = plan["hypotheses"]["H3"], result["hypothesis_verdicts"]
        self.assertEqual(h3["min_openviability_survival"], .70)
        self.assertGreaterEqual(verdicts["H3"]["survival_gap"], h3["min_survival_gap"])
        self.assertLess(verdicts["H3"]["paired_sign_test"]["one_sided_sign_test_p"], h3["max_p_value"])
        self.assertEqual(verdicts["H5"]["clean_counterfactual_survival_rate"], 27 / 40)
        self.assertEqual(verdicts["H5"]["min_clean_counterfactual_survival"], .70)
        adverse = [e for e in result["episodes"] if e["seed"] == 5029 and
                   e["regime_id"] == plan["hypotheses"]["H4"]["regime_id"] and
                   e["architecture"] == "OpenViability-J"]
        trial, = adverse
        self.assertEqual((trial["collapse_tick"], trial["min_reserve"], trial["final_reserve"]),
                         (29, 3.909612, 4.705415))
        self.assertFalse(trial["survived"])

    def test_scale_irreducibility_original_summaries(self):
        plan, result = self.archived_trial("scale-irreducibility-lab", "87d9abebe8")
        self.assertEqual(result["heldout_seed_count"], 40)
        report = git("show", ARCHIVE + ":experiments/scale-irreducibility-lab/RESULTS.md").splitlines()
        self.assertEqual(report[13], report[18])
        self.assertEqual(report[13], report[23])
        for key, pair in [("H1", (.2, 0)), ("H2", (.15, 0)), ("H4", (.95, 1.15))]:
            config = plan["regimes"][plan["hypotheses"][key]["regime_id"]]
            self.assertEqual((config["obs_noise_std"], config["stealth_drain"]), pair)
        for key, threshold, actual in zip(("H1", "H2", "H3", "H4"), (.85, .85, .85, .65), (0, 0, 1, 0)):
            self.assertEqual(plan["hypotheses"][key]["min_primary_survival"], threshold)
            obs = result["hypotheses"][key]
            self.assertEqual(obs["metrics"]["primary_survival"], actual)
            self.assertEqual(obs["metrics"]["baseline_survival"], 0)
            self.assertEqual(obs["verdict"], "SUPPORTED" if actual else "DEFEATED")

    def test_scale_ceiling(self):
        # Rational reading of sim.py:125,147–152,158–192. Until the first loss
        # no stock is clamped to zero. Internal transfers cancel in the sum.
        lab = "scale-irreducibility-lab"
        plan, _ = self.archived_trial(lab, "87d9abebe8")
        plan = json.loads(json.dumps(plan), parse_float=Fraction)
        q = Fraction
        growth = q(".65")
        needs = [q(".52") + d * q(".15") for d in range(1, 4)]
        self.assertEqual(sum(needs), q("2.46"))
        bounds = [("H1", "1.2144", 11, 10), ("H2", "1.2236", 14, 12),
                  ("H4", "1.334", 11, 9)]
        policies = {"H1": "Hierarchical-Headroom", "H2": "Full-Depth-Policy",
                    "H4": "Hierarchical-Headroom-Widened"}
        for key, upper, t, last_two_time in bounds:
            cfg = plan["regimes"][plan["hypotheses"][key]["regime_id"]]
            self.assertEqual(plan["hypotheses"][key]["primary"], policies[key])
            self.assertEqual(plan["regime_policies"][cfg["regime_id"]][0], policies[key])
            self.assertEqual((cfg["max_depth"], cfg["horizon"]), (3, 40))
            allocation = cfg["headroom_reserve_frac"] * cfg["external_inflow"]
            extra = q(".20") if policies[key] == "Hierarchical-Headroom-Widened" else 0
            received = q(".92") * max(1, allocation + q(".55") + extra)
            self.assertEqual(received, q(upper))
            stocks = [cfg["init_reserve"] * growth ** d for d in range(1, 4)]
            # Even dropping all shocks and stealth costs cannot reach the horizon.
            self.assertGreater(t * (sum(needs) - received), sum(stocks))
            # Depths 2 and 3 alone lose at least .74 even with depth 1 unlimited.
            gap = sum(needs[1:]) - q("1.05")
            self.assertEqual(gap, q(".74"))
            self.assertGreater(last_two_time * gap, sum(stocks[1:]))
            self.assertLessEqual((last_two_time - 1) * gap, sum(stocks[1:]))
            if key == "H2":
                self.assertEqual(q(".85") * allocation, q(".663"))
            if key == "H4":
                self.assertEqual(sum(stocks), q("12.124125"))
                self.assertEqual(stocks[-1], q("2.471625"))
                deficit = needs[-1] + cfg["stealth_drain"] - q("1.05")
                self.assertEqual(deficit, q("1.07"))
                self.assertGreater(3 * deficit, stocks[-1])


if __name__ == "__main__":
    unittest.main()
