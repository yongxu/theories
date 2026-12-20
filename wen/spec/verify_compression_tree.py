#!/usr/bin/env python3
"""Zero-dependency static verifier for Wen Compression Tree v1.

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` (ZERO bare `assert`
statements so `-O` never strips invariants).

Checks:
1. Clean JSON load & schema metadata for `wen/spec/compression_tree_v1.json`.
2. Full Tier 0..6 coverage and exact 33 canonical node IDs.
3. Predecessor integrity (`pred in nodes`, `pred.tier <= node.tier`) and
   strict acyclicity via Kahn's topological sort.
4. Strict 1-to-1 bijection across `id`, `zh_handle`, and `en_handle`.
5. Non-empty coalescence fields (`zero_blackbox_ctor`, `coalescence_interface`,
   `lean_anchors`, `wen_core_module`, `epistemic_status`) and `mdl_stats` shape.
6. Zero host-path leaks (absolute user/home directory prefixes) across
   `compression_tree_v1.json`, `BLUEPRINT.zh.md`, and `docs/design/README.md`.
7. Optional `--check-links` to verify every relative Markdown link in
   `BLUEPRINT.zh.md` resolves to an existing repository target.
8. Honest leverage `mdl_stats` (`Dao.Core.Structure.CausalCompression.EarnsCoalescence` with
   `c_ref = 1`, `c_drift = 0`): identities per measured node, `is_terminal` iff no
   use, a terminal has no inline cost, Razor 3 (a cited contract must inline to more
   than `c_ref` per use), all-null for unmeasured nodes, per-node sums equal to
   `mdl_accounting.totals`, and the workspace expansion ratio. A cited contract that
   does not earn is reported, not rejected (the gates run the non-strict form).
9. Cross-check against `wen/wen-core/*.wenc` on disk: every `(凝 [NODE_ID ...])` contract
   ID is unique across files, exists in the JSON with identical zh/en handles, and is
   pointed to exactly by `wen_core_module`; every measured node has a contract.
10. `wen_core_module` honesty: a `.wenc` reference must name an existing file holding
    that node's contract; a Rust path (`daoli_kernel_v2::...` / `daoli_wen_core::...`) must
    resolve to an existing module file containing every further path segment; a composite
    repository reference (`dir/ + dir/ (label)`, for an unmeasured node with no contract) must
    name existing directories, each outside `wen/wen-core/` holding its `README.md`; anything
    else must read exactly `planned (pending Stage 2)`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter, deque
from pathlib import Path

EXPECTED_SCHEMA_VERSION = "wen-compression-tree-v1"
EXPECTED_CANON_ALIGNMENT = "05-wen4-first-principles"
EXPECTED_TIERS = [0, 1, 2, 3, 4, 5, 6]
EXPECTED_NODE_IDS = [
    "K0-SORT",
    "K0-PI",
    "K0-IND",
    "K0-WALL",
    "C1-LOGIC",
    "C1-NAT",
    "C1-SCALE",
    "C1-INT-RAT",
    "C2-UNFOLD",
    "C2-HORIZON",
    "C2-SURGERY",
    "C2-ISO",
    "C2-PERSIST",
    "C2-JOINT",
    "C2-COVER",
    "C2-POSET",
    "C2-OPEN",
    "C2-FIREWALL",
    "C3-ZI",
    "C3-UNIT",
    "C3-POOL",
    "C3-LIN",
    "C3-MING-YU",
    "C3-TUI",
    "C4-DBLIND",
    "C4-HE",
    "C4-KAIWEI",
    "C4-YUAN",
    "C5-ATTN-COMP",
    "C5-ADAPT",
    "C5-ORGANS",
    "C5-COALIGN",
    "C5-CONT-BRIDGE",
    "C6-COALESCE",
    "C6-SKIN",
    "C6-SYMBIOSIS",
]
ALLOWED_EPISTEMIC_STATUSES = {
    "[模内已证]",
    "[条件]",
    "[论证]",
    "[开放]",
    "【立】",
}
MDL_VALUE_KEYS = (
    "c_def",
    "uses",
    "inline_total_cost",
    "coalesced_total_cost",
    "net_savings",
    "leverage_ratio",
    "earns_leverage",
    "is_terminal",
)
REQUIRED_MDL_KEYS = set(MDL_VALUE_KEYS) | {"measured"}
MDL_TOTAL_KEYS = (
    ("c_def", "c_def"),
    ("uses", "uses"),
    ("inline_total_cost", "inline_total_cost"),
    ("coalesced_total_cost", "coalesced_total_cost"),
    ("net_savings", "net_savings"),
)
PLANNED_MODULE = "planned (pending Stage 2)"
WENC_MODULE_RE = re.compile(r"^wen/wen-core/([0-9A-Za-z_]+\.wenc) \(([A-Z0-9-]+)\)$")
# Composite repository reference, e.g. `wen/wen-core/ + mirror/ (Track A + Open Mirror)`.
REPO_REF_RE = re.compile(
    r"^((?:[A-Za-z0-9_.-]+/)+(?: \+ (?:[A-Za-z0-9_.-]+/)+)*) \(([^()]+)\)$"
)
RUST_PATH_RE = re.compile(r"\bdaoli_(kernel_v2|wen_core)((?:::[A-Za-z_][A-Za-z0-9_]*)+)")
RUST_CRATE_DIRS = {"kernel_v2": "daoli-kernel-v2", "wen_core": "daoli-wen-core"}
CONTRACT_RE = re.compile(
    r'\(凝\s*\[\s*([^\s:\]]+)\s*:\s*"([^"]*)"\s*\|\s*"([^"]*)"\s*\]'
)
# The `凝` keyword as a whole token (not the first glyph of a symbol such as `凝价` / `凝得`).
CONTRACT_KW_RE = re.compile(r"\(凝(?=[\s\[])")

# Constructed dynamically so this file itself contains zero home-path literals.
FORBIDDEN_PATH_SNIPPETS = (
    "/" + "Users" + "/",
    "/" + "home" + "/",
    "C:" + "\\",
)
MD_LINK_RE = re.compile(r"\[[^\]]*\]\(([^)]+)\)")


class CompressionTreeVerificationError(RuntimeError):
    """Raised when any compression tree specification invariant fails."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CompressionTreeVerificationError(message)


def check_no_private_paths(path: Path, label: str) -> str:
    require(path.is_file(), f"Missing required file: {label} ({path})")
    text = path.read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in text, f"Forbidden host path {bad!r} leaked in {label}")
    return text


def verify_dag_and_schema(data: dict) -> tuple[int, int, dict[int, int]]:
    require(
        data.get("schema_version") == EXPECTED_SCHEMA_VERSION,
        f"schema_version mismatch: {data.get('schema_version')!r}",
    )
    require(
        data.get("canon_alignment") == EXPECTED_CANON_ALIGNMENT,
        f"canon_alignment mismatch: {data.get('canon_alignment')!r}",
    )

    tiers_meta = data.get("tiers")
    require(isinstance(tiers_meta, list), "tiers must be a list")
    require(
        [t.get("tier") for t in tiers_meta] == EXPECTED_TIERS,
        f"tiers metadata must cover {EXPECTED_TIERS}",
    )

    nodes = data.get("nodes")
    require(isinstance(nodes, list), "nodes must be a list")
    require(
        len(nodes) == len(EXPECTED_NODE_IDS),
        f"Expected {len(EXPECTED_NODE_IDS)} nodes, found {len(nodes)}",
    )

    node_ids = [n.get("id") for n in nodes]
    require(len(set(node_ids)) == len(nodes), "Duplicate node id detected")
    require(
        set(node_ids) == set(EXPECTED_NODE_IDS),
        f"Node ID mismatch: missing={set(EXPECTED_NODE_IDS) - set(node_ids)}, "
        f"extra={set(node_ids) - set(EXPECTED_NODE_IDS)}",
    )

    by_id: dict[str, dict] = {n["id"]: n for n in nodes}

    # Bijection check across id <-> zh_handle <-> en_handle.
    zh_handles = [n.get("zh_handle") for n in nodes]
    en_handles = [n.get("en_handle") for n in nodes]
    require(
        all(isinstance(h, str) and bool(h.strip()) for h in zh_handles),
        "Every node must have a non-empty zh_handle",
    )
    require(
        all(isinstance(h, str) and bool(h.strip()) for h in en_handles),
        "Every node must have a non-empty en_handle",
    )
    require(
        len(set(zh_handles)) == len(nodes),
        f"Duplicate zh_handle detected: {[k for k, v in Counter(zh_handles).items() if v > 1]}",
    )
    require(
        len(set(en_handles)) == len(nodes),
        f"Duplicate en_handle detected: {[k for k, v in Counter(en_handles).items() if v > 1]}",
    )

    # Field completeness + tier monotonicity + adjacency build.
    tier_counts: Counter[int] = Counter()
    adj: dict[str, list[str]] = {nid: [] for nid in by_id}
    indegree: dict[str, int] = {nid: 0 for nid in by_id}
    edge_count = 0

    for n in nodes:
        nid = n["id"]
        tier = n.get("tier")
        require(
            isinstance(tier, int) and not isinstance(tier, bool) and tier in EXPECTED_TIERS,
            f"Invalid tier on {nid}: {tier!r}",
        )
        tier_counts[tier] += 1

        for str_field in ("math_sig", "zero_blackbox_ctor", "wen_core_module"):
            val = n.get(str_field)
            require(
                isinstance(val, str) and bool(val.strip()),
                f"Node {nid} missing non-empty {str_field}",
            )

        for list_field in ("coalescence_interface", "lean_anchors"):
            lst = n.get(list_field)
            require(
                isinstance(lst, list)
                and len(lst) > 0
                and all(isinstance(x, str) and bool(x.strip()) for x in lst),
                f"Node {nid} must have non-empty string list {list_field}",
            )

        status = n.get("epistemic_status")
        require(
            status in ALLOWED_EPISTEMIC_STATUSES,
            f"Node {nid} has invalid epistemic_status: {status!r}",
        )

        mdl = n.get("mdl_stats")
        require(
            isinstance(mdl, dict) and set(mdl.keys()) == REQUIRED_MDL_KEYS,
            f"Node {nid} mdl_stats must have exact keys {sorted(REQUIRED_MDL_KEYS)}",
        )
        require(
            isinstance(mdl.get("measured"), bool),
            f"Node {nid} mdl_stats.measured must be bool",
        )
        verify_mdl_stats(nid, mdl)

        preds = n.get("predecessors")
        require(isinstance(preds, list), f"Node {nid} predecessors must be a list")
        if tier == 0:
            require(
                len(preds) == 0,
                f"Tier 0 node {nid} must have empty predecessors, got {preds}",
            )
        else:
            require(
                len(preds) > 0,
                f"Tier {tier} node {nid} must declare >= 1 predecessor",
            )
        require(
            len(set(preds)) == len(preds),
            f"Node {nid} has duplicate predecessor entries: {preds}",
        )

        for pid in preds:
            require(pid in by_id, f"Node {nid} references unknown predecessor {pid!r}")
            require(pid != nid, f"Self-loop detected on {nid}")
            ptier = by_id[pid]["tier"]
            require(
                ptier <= tier,
                f"Tier ordering violated on {pid} (tier {ptier}) -> {nid} (tier {tier})",
            )
            adj[pid].append(nid)
            indegree[nid] += 1
            edge_count += 1

    require(
        all(tier_counts[t] > 0 for t in EXPECTED_TIERS),
        f"Every tier 0..6 must be populated, got {dict(tier_counts)}",
    )

    # Kahn topological sort to guarantee strict acyclicity.
    q: deque[str] = deque(sorted(nid for nid, deg in indegree.items() if deg == 0))
    visited = 0
    while q:
        cur = q.popleft()
        visited += 1
        for nxt in adj[cur]:
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                q.append(nxt)

    require(
        visited == len(nodes),
        f"Cycle detected in compression tree DAG (topological visit {visited}/{len(nodes)})",
    )

    return len(nodes), edge_count, dict(sorted(tier_counts.items()))


def _is_nat(v: object) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def format_ratio_x100(x100: int) -> str:
    return f"{x100 // 100}.{x100 % 100:02d}"


def verify_mdl_stats(nid: str, mdl: dict) -> None:
    """Leverage identities mirroring `EarnsCoalescence` with `c_ref = 1`, `c_drift = 0`."""
    if not mdl["measured"]:
        require(
            all(mdl[k] is None for k in MDL_VALUE_KEYS),
            f"Node {nid} is unmeasured, so every mdl_stats value must be null",
        )
        return
    for k in ("c_def", "uses", "inline_total_cost", "coalesced_total_cost", "net_savings"):
        require(_is_nat(mdl[k]), f"Node {nid} mdl_stats.{k} must be a natural number")
    for k in ("earns_leverage", "is_terminal"):
        require(isinstance(mdl[k], bool), f"Node {nid} {k} must be bool")
    require(isinstance(mdl["leverage_ratio"], str), f"Node {nid} leverage_ratio must be a string")
    c_def, uses, inline = mdl["c_def"], mdl["uses"], mdl["inline_total_cost"]
    coalesced = mdl["coalesced_total_cost"]
    require(coalesced == c_def + uses, f"Node {nid}: coalesced_total_cost != c_def + uses")
    require(
        mdl["earns_leverage"] == (coalesced < inline),
        f"Node {nid}: earns_leverage disagrees with coalesced < inline",
    )
    require(
        mdl["net_savings"] == max(inline - coalesced, 0),
        f"Node {nid}: net_savings != max(inline - coalesced, 0)",
    )
    expected_ratio = format_ratio_x100(inline * 100 // coalesced if coalesced > 0 else 100)
    require(
        mdl["leverage_ratio"] == expected_ratio,
        f"Node {nid}: leverage_ratio {mdl['leverage_ratio']!r} != {expected_ratio!r}",
    )
    if uses <= 1:
        require(
            not mdl["earns_leverage"],
            f"Node {nid}: a contract with uses <= 1 cannot earn leverage",
        )
    require(
        mdl["is_terminal"] == (uses == 0),
        f"Node {nid}: is_terminal must hold exactly when uses == 0",
    )
    if mdl["is_terminal"]:
        require(inline == 0, f"Node {nid}: a terminal contract has no inline cost")
    else:
        # Razor 3 (`zeroLeverageAliasNotOptimal`): at most c_ref = 1 node per use never pays.
        require(
            inline > uses,
            f"Node {nid}: zero-leverage alias (inline {inline} <= uses {uses})",
        )


def verify_mdl_totals(data: dict) -> int:
    acct = data.get("mdl_accounting")
    require(isinstance(acct, dict), "mdl_accounting must be an object")
    totals = acct.get("totals")
    require(isinstance(totals, dict), "mdl_accounting.totals must be an object")
    measured = [n["mdl_stats"] for n in data["nodes"] if n["mdl_stats"]["measured"]]
    require(
        totals.get("node_count") == len(measured),
        f"mdl_accounting.totals.node_count {totals.get('node_count')} != measured nodes {len(measured)}",
    )
    require(
        totals.get("earning_node_count") == sum(1 for m in measured if m["earns_leverage"]),
        "mdl_accounting.totals.earning_node_count disagrees with per-node earns_leverage",
    )
    for total_key, node_key in MDL_TOTAL_KEYS:
        require(
            totals.get(total_key) == sum(m[node_key] for m in measured),
            f"mdl_accounting.totals.{total_key} != sum of per-node {node_key}",
        )
    require(
        totals.get("terminal_node_count") == sum(1 for m in measured if m["is_terminal"]),
        "mdl_accounting.totals.terminal_node_count disagrees with per-node is_terminal",
    )
    kernel, expanded = totals.get("workspace_kernel_nodes"), totals.get("workspace_expanded_nodes")
    require(
        _is_nat(kernel) and _is_nat(expanded) and kernel > 0 and expanded >= kernel,
        "mdl_accounting.totals.workspace_* node counts must be naturals with expanded >= kernel > 0",
    )
    require(
        totals.get("workspace_expansion_ratio") == format_ratio_x100(expanded * 100 // kernel),
        "mdl_accounting.totals.workspace_expansion_ratio != expanded / kernel",
    )
    # 立封 / opaque abstraction barriers owned by contracts (gate4 asserts the exact count).
    barriers = totals.get("opaque_barriers")
    require(
        _is_nat(barriers) and barriers >= 1,
        "mdl_accounting.totals.opaque_barriers must be a natural >= 1 (a 立封 barrier in wen-core)",
    )
    return len(measured)


def strip_wenc_comments(text: str) -> str:
    """Drop `;` line comments outside string literals."""
    out_lines = []
    for line in text.splitlines():
        in_str = False
        cut = len(line)
        for i, ch in enumerate(line):
            if ch == '"':
                in_str = not in_str
            elif ch == ";" and not in_str:
                cut = i
                break
        out_lines.append(line[:cut])
    return "\n".join(out_lines)


def parse_wenc_contracts(wenc_dir: Path) -> dict[str, tuple[str, str, str]]:
    """Map contract NODE_ID -> (file name, zh_handle, en_handle) over `wen/wen-core/*.wenc`."""
    files = sorted(wenc_dir.glob("*.wenc"))
    require(len(files) > 0, f"No .wenc files found in {wenc_dir}")
    contracts: dict[str, tuple[str, str, str]] = {}
    for f in files:
        text = strip_wenc_comments(f.read_text(encoding="utf-8"))
        require(
            len(CONTRACT_KW_RE.findall(text)) == len(CONTRACT_RE.findall(text)),
            f"{f.name}: a `(凝 ...)` contract header does not parse as [ID : \"zh\" | \"en\"]",
        )
        for node_id, zh, en in CONTRACT_RE.findall(text):
            require(
                node_id not in contracts,
                f"Duplicate contract ID {node_id!r} in {f.name} "
                f"(already in {contracts.get(node_id, ('?',))[0]})",
            )
            contracts[node_id] = (f.name, zh, en)
    return contracts


def verify_rust_paths(module: str, repo_root: Path, nid: str) -> int:
    paths = RUST_PATH_RE.findall(module)
    for crate, tail in paths:
        segs = tail.split("::")[1:]
        src = repo_root / "wen" / "crates" / RUST_CRATE_DIRS[crate] / "src"
        mod_file = src / f"{segs[0]}.rs"
        require(
            mod_file.is_file(),
            f"Node {nid}: Rust path daoli_{crate}{tail} names missing module file "
            f"wen/crates/{RUST_CRATE_DIRS[crate]}/src/{segs[0]}.rs",
        )
        mod_text = mod_file.read_text(encoding="utf-8")
        for seg in segs[1:]:
            require(
                re.search(rf"\b{re.escape(seg)}\b", mod_text) is not None,
                f"Node {nid}: Rust path daoli_{crate}{tail}: `{seg}` not found in {mod_file.name}",
            )
    return len(paths)


def verify_wenc_cross_check(data: dict, repo_root: Path) -> tuple[int, int]:
    wenc_dir = repo_root / "wen" / "wen-core"
    contracts = parse_wenc_contracts(wenc_dir)
    by_id = {n["id"]: n for n in data["nodes"]}

    for node_id, (fname, zh, en) in contracts.items():
        require(node_id in by_id, f"Contract {node_id!r} in {fname} has no node in the JSON")
        node = by_id[node_id]
        require(
            (zh, en) == (node["zh_handle"], node["en_handle"]),
            f"Contract {node_id!r} handles ({zh!r} | {en!r}) != JSON "
            f"({node['zh_handle']!r} | {node['en_handle']!r})",
        )
        expected_module = f"wen/wen-core/{fname} ({node_id})"
        require(
            node["wen_core_module"] == expected_module,
            f"Node {node_id}: wen_core_module {node['wen_core_module']!r} != {expected_module!r}",
        )

    rust_refs = 0
    for n in data["nodes"]:
        nid, module = n["id"], n["wen_core_module"]
        if n["mdl_stats"]["measured"]:
            require(nid in contracts, f"Node {nid} is measured but has no (凝 [{nid} ...]) contract")
        require(
            "daoli_wen_core::tier" not in module,
            f"Node {nid} cites phantom path {module!r}",
        )
        if module == PLANNED_MODULE:
            require(nid not in contracts, f"Node {nid} is marked planned but has a contract")
            continue
        m = WENC_MODULE_RE.match(module)
        if m:
            fname, ref_id = m.groups()
            require((wenc_dir / fname).is_file(), f"Node {nid}: missing file wen/wen-core/{fname}")
            require(ref_id == nid, f"Node {nid}: wen_core_module names contract {ref_id!r}")
            require(nid in contracts, f"Node {nid}: no (凝 [{nid} ...]) in wen/wen-core/{fname}")
            continue
        m = REPO_REF_RE.match(module)
        if m:
            require(
                not n["mdl_stats"]["measured"] and nid not in contracts,
                f"Node {nid}: a composite repository reference cannot carry a measured contract",
            )
            for d in m.group(1).split(" + "):
                target = repo_root / d
                require(target.is_dir(), f"Node {nid}: composite reference names missing directory {d}")
                if d.rstrip("/") != "wen/wen-core":
                    require(
                        (target / "README.md").is_file(),
                        f"Node {nid}: composite reference directory {d} has no README.md",
                    )
            continue
        require(
            ".wenc" not in module and "wen/wen-core" not in module,
            f"Node {nid}: malformed .wenc reference {module!r} "
            "(expected `wen/wen-core/<file>.wenc (<NODE_ID>)`)",
        )
        n_paths = verify_rust_paths(module, repo_root, nid)
        require(
            n_paths > 0,
            f"Node {nid}: wen_core_module {module!r} is neither a .wenc contract, a resolvable "
            f"Rust path, nor {PLANNED_MODULE!r}",
        )
        rust_refs += n_paths
    return len(contracts), rust_refs


def verify_markdown_links(md_path: Path, repo_root: Path) -> int:
    text = md_path.read_text(encoding="utf-8")
    checked = 0
    in_fence = False
    for lineno, line in enumerate(text.splitlines(), 1):
        if line.strip().startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        for match in MD_LINK_RE.finditer(line):
            raw_target = match.group(1).strip()
            if not raw_target or raw_target.startswith(("#", "http://", "https://", "mailto:")):
                continue
            path_part = raw_target.split("#", 1)[0].split("?", 1)[0]
            if not path_part:
                continue
            checked += 1
            resolved = (md_path.parent / path_part).resolve()
            require(
                resolved.exists(),
                f"Broken relative link in {md_path.relative_to(repo_root)}:{lineno} -> {raw_target}",
            )
    return checked


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Static verifier for Wen Compression Tree v1."
    )
    parser.add_argument(
        "--check-links",
        action="store_true",
        help="Also verify every Markdown relative link in BLUEPRINT.zh.md and docs/design/README.md.",
    )
    args = parser.parse_args(argv)

    spec_dir = Path(__file__).resolve().parent
    repo_root = spec_dir.parent.parent

    tree_path = spec_dir / "compression_tree_v1.json"
    blueprint_path = repo_root / "docs" / "design" / "wen-compression-tree" / "BLUEPRINT.zh.md"
    design_index_path = repo_root / "docs" / "design" / "README.md"

    tree_raw = check_no_private_paths(tree_path, "wen/spec/compression_tree_v1.json")
    check_no_private_paths(blueprint_path, "docs/design/wen-compression-tree/BLUEPRINT.zh.md")
    check_no_private_paths(design_index_path, "docs/design/README.md")

    data = json.loads(tree_raw)
    node_count, edge_count, tier_counts = verify_dag_and_schema(data)
    measured_count = verify_mdl_totals(data)
    contract_count, rust_refs = verify_wenc_cross_check(data, repo_root)

    links_info = ""
    if args.check_links:
        bp_links = verify_markdown_links(blueprint_path, repo_root)
        idx_links = verify_markdown_links(design_index_path, repo_root)
        links_info = f" | links_verified={bp_links + idx_links}"

    print(
        "[PASS] verify_compression_tree.py | "
        f"schema={data['schema_version']} | nodes={node_count} edges={edge_count} (DAG acyclic) | "
        f"tiers={tier_counts} | zh/en bijection=100% | host_paths=0 | "
        f"wenc_contracts={contract_count} measured={measured_count} rust_paths={rust_refs}{links_info}"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CompressionTreeVerificationError as exc:
        print(f"[FAIL] verify_compression_tree.py: {exc}", file=sys.stderr)
        sys.exit(1)
