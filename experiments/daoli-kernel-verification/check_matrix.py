"""Check the PRC5 inventory against local sources; do not build or run the kernel."""

import hashlib
import json
import re
import sys
from functools import lru_cache
from pathlib import Path
from urllib.parse import unquote, urlsplit


HERE = Path(__file__).resolve().parent
LEAN = (HERE.parent / "integrated-correction/general-framework/generative-basis/lean"
        / "daoli-ucic-metatheory/DaoliUCIC")
WIDTHS = (6, 9, 4, 4, 4)
MODES = ("formal_metatheory", "formal_metatheory", "differential_property",
         "differential_property", "tcb_boundary")
TIERS = dict.fromkeys(("LevelAlgebra", "TaintLattice", "Syntax", "Typing", "NonInterference",
                       "Soundness", "Obstructions", "AczelModel", "ModelSoundness", "Consistency",
                       "Plane1Closure", "TaggedSoundness"), "zero_axiom_core")
TIERS.update(ClassicalConsistency="classical_choice", CarneiroSoundness="std3_classical")
NAME = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
STD3 = {"Classical.choice", "Quot.sound", "propext"}
CONTROLS = {"sorry", "axiom", "core_propext", "unsafe_char_literal"}
PROD_WASM_CAMPAIGNS = {
    "4A.prod_wasm_erasure",
    "4B.prod_wasm_exact_arithmetic",
    "4C.prod_wasm_kernel_arena",
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)


def check_axioms(axioms, tier, label):
    require(isinstance(axioms, list) and axioms == sorted(set(axioms)), f"{label}: malformed axiom list")
    valid = {"zero_axiom_core": axioms == [], "classical_choice": axioms == ["Classical.choice"],
             "std3_classical": set(axioms) <= STD3}
    require(valid[tier], f"{label}: audited axioms {axioms} outside tier {tier}")


def check_anchor(entry, modules):
    module, symbol, tier = entry["module"], entry["symbol"], entry["axiom_tier"]
    require(module in TIERS and tier == TIERS[module], f"{symbol}: wrong module or axiom tier {module}/{tier}")
    require(re.fullmatch(NAME, symbol) and symbol in modules[module]["public_symbols"],
            f"{module}: missing kernel declaration {symbol}")
    axioms = modules[module]["public_symbols"][symbol]
    check_axioms(axioms, tier, symbol)
    require(set(axioms) <= set(modules[module]["axioms"]), f"{symbol}: inconsistent module axiom inventory")
    return module, symbol


def check_receipt(receipt, markdown):
    require(receipt["passed"] is True and receipt["errors"] == {}, "kernel receipt did not pass")
    require(type(receipt["unsafe_declarations"]) is int and receipt["unsafe_declarations"] == 0, "unsafe declarations")
    controls = receipt["negative_controls"]
    require(controls.keys() == CONTROLS and all(flag is True for flag in controls.values()), "kernel negative controls")
    modules = receipt["modules"]
    require(modules.keys() == TIERS.keys() and receipt["module_count"] == len(modules), "kernel module inventory")
    for module, stats in modules.items():
        check_axioms(stats["axioms"], TIERS[module], module)
        require(all(type(stats[key]) is int for key in ("theorems", "declarations"))
                and 0 < stats["theorems"] <= stats["declarations"], f"{module}: invalid counts")
    core = [stats for module, stats in modules.items() if TIERS[module] == "zero_axiom_core"]
    totals = tuple(sum(stats[key] for stats in modules.values()) for key in ("declarations", "theorems"))
    require(totals == (receipt["declarations"], receipt["theorems"]), "kernel receipt total mismatch")
    for label, group in [("Core (12 modules)", core), ("ClassicalConsistency", [modules["ClassicalConsistency"]]),
                         ("CarneiroSoundness", [modules["CarneiroSoundness"]]), ("Total (14 modules)", modules.values())]:
        decls, thms = (sum(stats[key] for stats in group) for key in ("declarations", "theorems"))
        rows = [line for line in markdown.splitlines() if line.startswith(f"| {label} |")]
        require(rows == [f"| {label} | {decls:,} | {thms:,} |"], f"{label}: Markdown kernel counts")
    exported = receipt["carneiro_exported_theorems"]
    theorem_names = receipt["carneiro_kernel_theorems"]
    require(len(set(theorem_names)) == len(theorem_names) == modules["CarneiroSoundness"]["theorems"] and
            len(set(exported)) == len(exported) and set(exported) <= set(theorem_names), "Carneiro theorem counts")
    pins = receipt["pins"]
    require(pins and all(pin["checked"] is True for pin in pins.values()), "kernel theorem pins")
    require(f"{len(exported)} public exported theorems" in markdown and f"{len(pins)} pinned theorem signatures" in markdown,
            "Markdown export or pin count")
    expected_mods = {f"DaoliUCIC.{module}" for module in modules} | {"DaoliUCIC"}
    source_paths = receipt.get("source_paths") or {}
    require(source_paths.keys() == expected_mods, "kernel receipt source_paths inventory")
    require(receipt["source_sha256"].keys() == expected_mods, "kernel receipt source inventory")
    for mod_name, rel in source_paths.items():
        require(hashlib.sha256((LEAN.parents[1] / rel).read_bytes()).hexdigest() == receipt["source_sha256"][mod_name],
                f"stale kernel receipt: {rel}")


@lru_cache(maxsize=None)
def text(path):
    return path.read_text(encoding="utf-8")


def check_probe(probe):
    fuzz = HERE / "fuzz"
    siblings = HERE.parents[2]
    if probe.startswith("findings/"):
        require((fuzz / probe).is_file(), f"missing local finding: {probe}")
        return
    if probe.startswith("checker.rs::"):
        name = probe.removeprefix("checker.rs::")
        require(re.search(rf"\bfn\s+{re.escape(name)}\s*\(", text(fuzz / "rust_prop_runner/src/checker.rs")),
                f"missing local fixture: {probe}")
        return
    if probe.startswith("wasm_prod_probe.mjs::"):
        fn_name = probe.removeprefix("wasm_prod_probe.mjs::")
        require(re.search(rf"\basync\s+function\s+{re.escape(fn_name)}\s*\(", text(fuzz / "wasm_prod_probe.mjs")),
                f"missing local WASM probe: {probe}")
        return
    if probe == "axiom_guard_negative_control":
        require(probe in text(fuzz / "run_fuzz_suite.py"), f"missing local diagnostic: {probe}")
        return
    if probe.startswith(("k_atk_", "test_a", "test_p1_")):
        root = siblings / "prc4-kernel-fixes"
        suite = "k_atk_suite" if probe.startswith("k_atk_") else "audit_a1_a7_regressions"
        file = f"crates/daoli-kernel/tests/{suite}.rs"
        pattern = rf"\bfn\s+{re.escape(probe)}\s*\("
    elif probe in {"Fin false bound", "K-ATK-13 decls", "test_kernel_wasm.mjs", "test_bootstrap_phase4b.mjs",
                   "verify_lean4_zero_axiom.py"}:
        root = siblings / "prc4-wasm-bootstrap"
        file = {"Fin false bound": "tests/test_stage0_wasm.mjs", "K-ATK-13 decls": "tests/diff_harness.mjs",
                "verify_lean4_zero_axiom.py": f"scripts/{probe}"}.get(probe, f"tests/{probe}")
        pattern = None if file.endswith("/" + probe) else re.escape(probe)
    else:
        require(repr(probe) in text(fuzz / "runtime_models.py") or f'"{probe}"' in text(fuzz / "runtime_models.py"),
                f"missing local diagnostic: {probe}")
        return
    if not root.exists():
        return root.name
    path = root / "daoli-wasm" / file
    require(path.is_file() and (pattern is None or re.search(pattern, text(path))), f"missing external probe: {probe} in {path}")


def check_links(path):
    for href in re.findall(r"\]\(([^)\s]+)\)", text(path)):
        url = urlsplit(href)
        if not url.scheme and not url.netloc and url.path:
            require((path.parent / unquote(url.path)).exists(), f"{path.name}: broken link {href}")


def reject_control(check, message):
    try:
        check()
    except ValueError as error:
        require(message in str(error), f"control failed for wrong reason: {error}")
    else:
        raise ValueError(f"negative control accepted: {message}")


def string_list(cell, key, *, minimum=0, maximum=None):
    items = cell[key]
    label = f"{cell['id']}.{key}"
    require(isinstance(items, list) and len(items) >= minimum, f"{label}: expected list, min {minimum}")
    require(maximum is None or len(items) <= maximum, f"{label}: too many entries")
    require(all(isinstance(item, str) and item.strip() for item in items), f"{label}: empty/non-string")
    require(len(set(items)) == len(items), f"{label}: duplicate entry")
    return set(items)


def exact(label, seen, expected):
    require(seen == expected, f"{label}: missing {sorted(expected-seen)}, unexpected {sorted(seen-expected)}")


def main():
    cells = read_json(HERE / "matrix.json")["cells"]
    campaigns = read_json(HERE / "fuzz/fuzz-report.json")["campaigns"]
    prod_wasm_source = text(HERE / "fuzz/wasm_prod_probe.mjs")
    for campaign_key in sorted(PROD_WASM_CAMPAIGNS):
        require(f"'{campaign_key}'" in prod_wasm_source, f"missing prod WASM campaign in wasm_prod_probe.mjs: {campaign_key}")
    known_campaigns = campaigns.keys() | PROD_WASM_CAMPAIGNS
    markdown = (HERE / "FIVE-PLANE-INVARIANT-MATRIX.md").read_text(encoding="utf-8")
    receipt = read_json(LEAN.parent / "daoli-ucic-verification.json")
    check_receipt(receipt, markdown)
    for doc in ("FIVE-PLANE-INVARIANT-MATRIX.md", "PRC4-AUDIT-FINDINGS.md"):
        check_links(HERE / doc)
    ids = {f"P{plane}.{slot}": plane for plane, width in enumerate(WIDTHS, 1)
           for slot in range(1, width + 1)}
    rows = re.findall(r"^\| (P\d+\.\d+) \|", markdown, re.M)
    require(len(rows) == len(ids), f"Markdown: expected {len(ids)} cell rows, found {len(rows)}")
    exact("Markdown IDs", set(rows), set(ids))
    reader = set(markdown.splitlines())
    require(isinstance(cells, list) and len(cells) == len(ids), "matrix: expected exactly 27 cells")
    seen, attacks, audits, linked, probes, anchors = (set() for _ in range(6))
    totals = [[0, 0, 0, 0] for _ in WIDTHS]
    for cell in cells:
        require(isinstance(cell, dict), "expected a cell object")
        for key in ("id", "title", "positive_invariant", "status", "honest_boundary"):
            require(isinstance(cell.get(key), str) and cell[key].strip(), f"{cell.get('id')}: empty {key}")
        cell_id = cell["id"]
        require(cell_id in ids and cell_id not in seen, f"unknown or duplicate cell: {cell_id}")
        seen.add(cell_id)
        plane = ids[cell_id]
        require(type(cell["plane"]) is int and cell["plane"] == plane, f"{cell_id}: wrong plane")
        require(cell["closure_mode"] == MODES[plane-1], f"{cell_id}: wrong closure mode")
        attacks.update(string_list(cell, "k_atk_refs"))
        audits.update(string_list(cell, "audit_refs"))
        local_probes = string_list(cell, "minimal_probes", minimum=1, maximum=3)
        local_links = string_list(cell, "fuzz_campaigns", minimum=1)
        require(local_links <= known_campaigns, f"{cell_id}: unknown campaigns {local_links - known_campaigns}")
        probes.update(local_probes)
        linked.update(local_links)
        legacy = ", ".join(cell["k_atk_refs"] + cell["audit_refs"]) or "—"
        probe_text = "<br>".join(f"`{probe}`" for probe in cell["minimal_probes"])
        campaign_text = ", ".join(f"`{key}`" for key in cell["fuzz_campaigns"])
        row = " | ".join([cell_id, cell["title"], cell["positive_invariant"], legacy,
                          f"{probe_text}<br>→ {campaign_text}"])
        require(f"| {row} |" in reader, f"{cell_id}: Markdown row drift (text, IDs or evidence)")
        local_anchors = set()
        entries = cell["lean_anchors"]
        require(isinstance(entries, list) and bool(entries) == (plane <= 2), f"{cell_id}: wrong anchor coverage")
        for entry in entries:
            require(isinstance(entry, dict), f"{cell_id}: malformed anchor")
            anchor = check_anchor(entry, receipt["modules"])
            require(anchor not in local_anchors, f"{cell_id}: duplicate anchor: {anchor}")
            local_anchors.add(anchor)
        anchors.update(local_anchors)
        counts = totals[plane-1]
        for index, count in enumerate((1, len(entries), len(local_probes), len(local_links))):
            counts[index] += count
    exact("cell IDs", seen, set(ids))
    exact("attack coverage", attacks, {f"K-ATK-{number}" for number in range(1, 16)})
    exact("audit coverage", audits, {f"A-{number}" for number in range(1, 8)})
    p1_1 = next(cell for cell in cells if cell["id"] == "P1.1")
    require(p1_1["status"] == "oracle_known_quirk" and "findings/imax-max-reflexivity.lean" in p1_1["minimal_probes"],
            "P1.1 must record findings/imax-max-reflexivity.lean as oracle_known_quirk")
    require(PROD_WASM_CAMPAIGNS <= linked, f"unlinked prod WASM campaigns: {sorted(PROD_WASM_CAMPAIGNS - linked)}")
    absent = {worktree for probe in probes if (worktree := check_probe(probe))}
    reject_control(lambda: check_receipt({**receipt, "declarations": receipt["declarations"] + 1}, markdown),
                   "kernel receipt total mismatch")
    core_anchor = next(item for cell in cells for item in cell["lean_anchors"] if item["axiom_tier"] == "zero_axiom_core")
    reject_control(lambda: check_anchor({**core_anchor, "axiom_tier": "std3_classical"}, receipt["modules"]), "axiom tier")
    module = core_anchor["module"]
    tampered = {**receipt["modules"], module: {**receipt["modules"][module],
                "public_symbols": {core_anchor["symbol"]: ["propext"]}}}
    reject_control(lambda: check_anchor(core_anchor, tampered), "outside tier")
    reject_control(lambda: check_probe("erasure dropped effect [missing control]"), "missing local diagnostic")
    reject_control(lambda: check_probe("wasm_prod_probe.mjs::missing_probe_control"), "missing local WASM probe")
    print("Plane    Cells    Lean refs    Probe refs    Campaign refs")
    for plane, counts in enumerate(totals, 1):
        print(f"P{plane:<6} {counts[0]:>5} {counts[1]:>12} {counts[2]:>13} {counts[3]:>16}")
    print("Total   {:>5} {:>12} {:>13} {:>16}".format(*map(sum, zip(*totals))))
    print(f"PASS: {len(seen)}/27 cells and Markdown rows; {len(attacks)}/15 K-ATK; {len(audits)}/7 audit.")
    print(f"{len(anchors)} distinct live declarations in {len({module for module, _ in anchors})} modules; "
          f"{len(probes)} distinct probe IDs; {len(linked & campaigns.keys())}/{len(campaigns)} report + "
          f"{len(linked & PROD_WASM_CAMPAIGNS)}/{len(PROD_WASM_CAMPAIGNS)} prod-wasm campaigns linked.")
    print("Kernel receipt, local probes, relative links and five matrix negative controls passed.")
    print("External receipts only: " + ", ".join(sorted(absent)) if absent else "Both external worktrees' probes resolved.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, OSError, TypeError, ValueError) as error:
        sys.exit(f"FAIL: {error}")
