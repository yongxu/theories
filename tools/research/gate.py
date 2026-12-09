#!/usr/bin/env python3
"""The landing gate: the checks a change can reach, each run once per tree and several at a time, heavy runs a few
at a time.

A check's result is a function of what it reads. So a landing runs only the checks whose inputs its changed
paths touch (CHECKS), and a pass is kept with the tree it passed on: it holds again on the same tree, and on a
later commit when the passed one is its ancestor (history only grows, so what the drift check finds in history
is still found) and the diff between them touches nothing the check reads. A changed path outside every area
the rules know selects every check, and a rule naming a path the tree lacks fails: a missing rule costs time,
a stale one stops the gate, and neither lets a change past a check that reads it. Heavy runs, the core run and
the render included (`gate.py hold`), take one of a few slots shared by every worktree of the repository; a slot
is a lock the kernel frees when its holder dies. The gate's own heavy checks are single processes, so they take
slots of a second kind and do not queue behind a Lean run; a run does GATE_JOBS checks at once, and a check that
fails beside others is run again alone before it counts. Before taking a slot a run looks at what the machine
has left, its free disk and the swap in use, and waits where that is short (GATE_HEADROOM=off runs anyway).

What writes (the core run, the render) runs before the gate and is committed; the strict check then fails on a
page a render would change or a record bound to Lean bytes no receipt covers, and no cache here or in the
checks lets a stale page or a changed hash pass. The six directory indexes are the exception: they count files,
only the integrator's batch writes them (`research.py render --indexes`, seconds), and the `indexes` check, which
only a full run selects, fails on them. The design: _process/research/2026-10-05-repository-
reconciliation/architecture/gt/GATE.md.

usage (from a clean worktree of the merged commit, never the shared checkout):
  python3 -B tools/research/gate.py plan [--base main] [--train BRANCH ...]
  python3 -B tools/research/gate.py run [--base main] [--full [--fresh]] [--only NAME ...] [--train BRANCH ...]
  python3 -B tools/research/gate.py hold -- COMMAND ...   run a heavy command in a slot (the core run, the render)
settings: GATE_JOBS (checks one run does at once, 4), GATE_CHECK_SLOTS (heavy checks at once across worktrees, 4),
GATE_SLOTS (runs held by `hold` at once, 2); GATE_MIN_FREE_DISK_GB (10), GATE_MAX_SWAP_GB (24), GATE_HEADROOM_WAIT
(seconds a run waits for headroom before it is refused, 900), GATE_HEADROOM=off (no look at headroom).
  python3 -B tools/research/gate.py restated [--base main]
  python3 -B tools/research/gate.py status
"""
from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from functools import lru_cache
from dataclasses import dataclass
import datetime as _dt
import fcntl
import hashlib
import importlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import paths  # noqa: E402
from tools.research import stores  # noqa: E402  (the record stores and which of them strict skips)

LEAN = 'experiments/integrated-correction/general-framework/generative-basis/lean'
BECOMING = LEAN + '/becoming'
BOARD = '_process/BECOMING-WORKBOARD.md'
REVIEW = 'theories/becoming/review'
PACKET = '_process/research/2026-10-05-generative-foundation-review/root-foundation/development/review-packet'
CORPUS = '_process/research/2026-10-05-generative-foundation-review/root-foundation/development/one-unfolding-root/corpus'
PY = (sys.executable, '-B')
RESEARCH_TOOLS = ('tools/research/**', '_process/research-config.json', 'Makefile')
GLOB = re.compile(r'[*?\[]')
# check_dossiers.py's quotation pattern (its line 31), so the paths the dossiers quote are read as that checker reads them
QUOTE = re.compile(r'(原文|引|Source|Quote)\s*[〔\[]([^〕\]]+)[〕\]]\s*[：:]\s*[「"“]([^」"”]+)[」"”]')

# The repository's areas. A changed path outside all of them (a new top-level area) is placed by no rule, so it
# selects every check until a rule says what reads it.
AREAS = ('*', '.claude/**', '.github/**', '_process/**', 'daoli/**', 'daoli-wasm/**', 'drafts/**', 'experiments/**',
         'formal/**', 'output/**', 'papers/**', 'sources/**', 'theories/**', 'tmp/**', 'tools/**', 'work/**', 'worldbuilding/**')


@dataclass(frozen=True)
class Check:
    """A command and the paths that can change its result: `reads` (repository globs; a literal path must
    exist), `derived` (a function of the tree giving more paths, read from manifests), and `added` (any added
    or deleted path reaches it: a link target, a counted file)."""
    name: str
    command: tuple
    reads: tuple
    added: bool = False
    heavy: bool = False
    derived: str = ''        # name of a function in this module returning extra paths
    unread: tuple = ()       # globs whose modification (not addition or deletion) it never reads
    unread_when: tuple = ()  # (path, name of a predicate (before, path) -> bool): a modification it reads only when false
    unread_added: tuple = ()  # globs whose additions it does not read (an `added` check is otherwise reached by any)
    unread_deleted: tuple = ()  # globs whose deletions it does not read (a board row moved to closed/ is one and one)
    env: tuple = ()          # commands whose output (a version) is part of the pass's key
    full_only: bool = False  # selected only by a full run (`--full`: the batch's, and before a push), never by a path
    note: str = ''


@lru_cache(maxsize=None)
def frozen_paths() -> tuple:
    """Every path a freeze manifest lists, and the manifests: FROZEN.sha256, FREEZE*.json `files`, the pins."""
    out = list(FREEZE_RECORDS)  # a manifest or pin added or deleted anywhere reaches the check
    for m, entries in manifests().items():
        out.append(m)
        out.extend(p for p, _ in entries)
    for pin, folder in pins().items():
        out += [pin, folder + '/**']
    return tuple(out)


@lru_cache(maxsize=None)
def quoted_paths() -> tuple:
    """The repository files the dossiers quote (引〔PATH〕, Quote [PATH]), which check_dossiers.py reads."""
    found = set()
    for p in tracked(REVIEW + '/**/*.md'):
        for kind, ref, _ in QUOTE.findall((ROOT / p).read_text(errors='replace')):
            if kind in ('引', 'Quote'):
                found.add(ref.strip().split('#')[0])
    return tuple(sorted(found))


@lru_cache(maxsize=None)
def timed_paths() -> tuple:
    """The files README's first screen times ({{time:PATH}}), which navigation renders and a test reads."""
    text = (ROOT / '_process/navigation/README-FIRST-SCREEN.md').read_text(errors='replace')
    return tuple(sorted({m for m in re.findall(r'\{\{time:([^}]+)\}\}', text) if '/' in m or m.endswith('.md')}))


def _record_paths(data: dict) -> set:
    from tools.research import moves
    found = {r['path'] for r in data.get('references', []) if isinstance(r, dict) and isinstance(r.get('path'), str)}
    found |= {b['receipt'] for b in data.get('proof_bindings', []) if isinstance(b, dict) and isinstance(b.get('receipt'), str)}
    if isinstance(data.get('canonical_source'), str):
        found.add(data['canonical_source'])
    return {moves.current_path(p.split('#')[0], ROOT) for p in found}


@lru_cache(maxsize=None)
def registry_sources() -> tuple:
    """What test_registry reads beyond the records: the receipts any record's proof bindings name, and the
    canonical source of the first recorded-checked record by file name."""
    from tools.research import moves
    out, first = set(), None
    for p in sorted(tracked('theories/becoming/results/records/*.json')):
        try:
            data = json.loads((ROOT / p).read_text())
        except (OSError, ValueError):
            continue
        out |= {b['receipt'] for b in data.get('proof_bindings', []) if isinstance(b, dict) and isinstance(b.get('receipt'), str)}
        if first is None and data.get('status') == 'recorded-checked' and isinstance(data.get('canonical_source'), str):
            first = moves.current_path(data['canonical_source'].split('#')[0], ROOT)
    return tuple(sorted(out | ({first} if first else set())))


DRAFTS = '_process/research/2026-10-05-generative-foundation-review/history/root-foundation/development/becoming-general-laws-plan/readability/drafts'


@lru_cache(maxsize=None)
def draft_paths() -> tuple:
    """What the schema-2 migration drafts reference, which test_schema2 validates."""
    out = set()
    for p in tracked(DRAFTS + '/*.json'):
        try:
            out |= _record_paths(json.loads((ROOT / p).read_text()))
        except (OSError, ValueError, AttributeError):
            pass
    return tuple(sorted(out))


@lru_cache(maxsize=None)
def review_reads() -> tuple:
    return quoted_paths()


TOOLS = ('tools/research/*.py', '_process/research-config.json')
TEST_DIR = 'tools/research/tests'
TEST_PACKAGE = 'tools.research.tests'
DATA = 'theories/becoming/results/data/'
RECORDS = 'theories/becoming/results/records/*.json'
ROOTF = '_process/research/2026-10-05-generative-foundation-review/root-foundation'
# The print of the uses between proofs (an index and one file a module) and the tool that writes it, which the
# proof-uses check compares with the core receipt. Both are optional reads: the check can land before either exists.
PROOF_USES = 'theories/becoming/results/atlas/proof-uses'
PROOF_USES_TOOL = 'tools/research/proof_uses.py'
CORE_RECEIPT_FILE = BECOMING + '/becoming-verification.json'
PACKAGE_LEAN = ('becoming/Becoming.lean', 'becoming/Becoming/')  # the package's root module and its folder, below LEAN


@lru_cache(maxsize=None)
def proof_uses_sources() -> tuple:
    """The sources the core receipt lists that lie outside the package's root module and its Becoming/ folder
    (three on 22 November 2026: one under deeper/, GenerativeCore.lean, one under inquiry-root/). The print has
    rows for their modules too, so a change to one reaches the proof-uses check. Read from the receipt at each
    run; a receipt that is absent or does not parse gives none, and is the check's own error."""
    try:
        listed = json.loads((ROOT / CORE_RECEIPT_FILE).read_text()).get('source_paths')
    except (OSError, ValueError, AttributeError):
        return ()
    return tuple(sorted({f'{LEAN}/{rel}' for rel in (listed.values() if isinstance(listed, dict) else ())
                         if isinstance(rel, str) and rel != PACKAGE_LEAN[0] and not rel.startswith(PACKAGE_LEAN[1])}))


# The test-suite map (GATE.md §3.1) lists live files and explicit file reads. Python fixtures come from the
# imports below, and TOOLS covers the research tools. Live assertions already made by strict stay there.
# A test file with no entry here reads every path until it gets one.
TESTS = {
    'test_daoli_package_and_becoming_discovery': ('pyproject.toml', 'daoli/**', 'tools/daoli.py',
                                                  'experiments/guarded-alignment-runtime/guarded_alignment/**',
                                                  BECOMING + '/check_becoming.py', BECOMING + '/Becoming.lean',
                                                  LEAN + '/lakefile.toml', LEAN + '/lean-architecture.json'),
    'test_daoli_compiler_runtime': ('tools/daoli.py', 'daoli/**', 'experiments/guarded-alignment-runtime/**',
                                   LEAN + '/lean-toolchain', LEAN + '/lakefile.toml',
                                   LEAN + '/compiler-target/check_compiler_target.py',
                                   '?' + LEAN + '/compiler-target/**', 'daoli-wasm/**', DATA + 'daoli-glyph-dag.json',
                                   LEAN + '/daoli-l2/DaoliNativeKernel.lean',
                                   LEAN + '/daoli-l2/DaoliNativePeriphery.lean',
                                   LEAN + '/daoli-l2/check_daoli_native.py',
                                   BECOMING + '/Becoming/Kernel/**',
                                   LEAN + '/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean',
                                   LEAN + '/seeing-the-way/**',
                                   LEAN + '/operational-space/**',
                                   LEAN + '/umegaki-dpi/**',
                                   LEAN + '/symbolic-flow/**'),
    'test_atlas': (),
    'test_anti_drift_gates': (LEAN + '/lakefile.toml', LEAN + '/periphery-manifest.json',
                              LEAN + '/*/*verification.json', LEAN + '/**/*.lean', LEAN + '/**/check_*.py'),
    'test_lean_catalogue_links': (),
    'test_connection_map': (DATA + 'shared-laws.json',),
    # the Chinese fronts' navigation line: the fronts, their English editions and the line's targets
    'test_chinese_fronts': ('README.zh.md', 'README.md', 'GLOSSARY.zh.md', 'GLOSSARY.md', 'theories/LINEAGE.zh.md', 'theories/LINEAGE.md',
                            'theories/becoming/*.md', 'theories/becoming/topics/*.md', 'theories/becoming/daoli/*.md',
                            'theories/becoming/review/README*.md', 'theories/becoming/chapters/06-CLASSICAL-TEXTS.md'),
    # spine.json's phrases at their homes are checked by every render; the test's live check repeats that one
    'test_spine': (),
    # lineage.json's evidence is checked by every render; the test reads fixtures and the live data's shape
    'test_lineage': (),
    # the three diagrams built from their own SPECs with labels lengthened; architecture_map reads the live counts
    'test_diagram_fit': (BECOMING + '/becoming-verification.json', LEAN + '/periphery-manifest.json',
                         'theories/becoming/results/atlas/entries/*.json', 'daoli/**', 'experiments/guarded-alignment-runtime/**',
                         DATA + 'tests.json', RECORDS),
    # the Chiang Mai canvas built into a temporary folder from its draft; skipped where reportlab is not installed
    'test_chiang_mai_canvas': ('output/pdf/generative-chiang-mai-2045.md', 'tools/publishing/build_chiang_mai_canvas.py'),
    'test_architecture': ('tools/research/boundary_check.lean', RECORDS, DATA + 'law-families.json', DATA + 'shared-laws.json'),
    'test_boundary': ('tools/research/boundary_check.lean', RECORDS, DATA + 'law-families.json',
                      DATA + 'shared-laws.json', DATA + 'standard-boundaries.json', ROOTF + '/THEOREM-CONNECTIVITY-DUMP.lean',
                      ROOTF + '/THEOREM-CONNECTIVITY.py', ROOTF + '/development/ou3b-master-laws-on-the-grammar/measure_grammar.py',
                      BECOMING + '/lean-toolchain'),
    'test_checker_steps': (BECOMING + '/check_becoming.py', LEAN + '/audit_support.py'),
    # The three classical-text verifiers it runs, what each reads (their maps, the preserved texts, the records, 06,
    # the frozen 易传 chapter, the newest core receipt and the receipts beside it, the modules they name), and
    # beyond the tree only RO's atlas archives, read where present and bound by their SHA-256.
    'test_classical_verifiers': (ROOTF + '/development/y1-changes/**', ROOTF + '/development/ro-relational-sources/**',
                                 ROOTF + '/development/zhonghua/**', 'sources/zhouyi-yizhuan/**',
                                 'sources/chinese-classical-texts/**', 'sources/civilization-thought-v1.0/**', RECORDS,
                                 'theories/becoming/chapters/06-CLASSICAL-TEXTS.md',
                                 'theories/becoming/history/YI-ZHUAN-AND-BECOMING.md',
                                 BECOMING + '/becoming-verification.json', LEAN + '/*/*verification.json',
                                 BECOMING + '/Becoming/*.lean', 'experiments/integrated-correction/general-framework/generative-basis/noninstrumental-concern/SituatedPractice.lean'),
    'test_completion': ('theories/becoming/results/completion/COVERAGE.json', BECOMING + '/becoming-verification.json', LEAN + '/**/*.lean',
                        ROOTF + '/THEOREM-CONNECTIVITY.json', 'theories/becoming/chapters/08-METHOD.md', RECORDS),
    'test_credentials': (),
    'test_evidence_store': (),
    'test_gate': (),
    'test_featured_results': (RECORDS, DATA + 'law-families.json', DATA + 'shared-laws.json', DATA + 'standard-boundaries.json',
                              '_process/navigation/REPOSITORY.md', '_process/navigation/README-FIRST-SCREEN.md', '_process/navigation/README-LEAD.md',
                              'theories/becoming/topics/OPENING.md', 'README.md', '?MAP.md', '?' + ROOTF + '/FOUNDATION-COMPOSITION.md',
                              '_process/architecture/moves/*.json', 'tools/publishing/build_site.py'),
    'test_history_notes': (),
    'test_indexes': (RECORDS, DATA + 'session-results.json', DATA + 'lean-index.json', DATA + 'source-index.json',
                     '_process/research/2026-10-05-generative-foundation-review/history/root-foundation/SESSION-OUTCOME-SNAPSHOT.json',
                     '_process/research/2026-10-05-generative-foundation-review/history/root-foundation/SESSION-PROOF-OVERLAP.json'),
    'test_law_families': (),
    'test_lean_manifest_sync': (LEAN + '/lakefile.toml', LEAN + '/lean-architecture.json', LEAN + '/periphery-manifest.json',
                                LEAN + '/*/*verification.json', LEAN + '/**/*.lean'),
    'test_links': (),
    'test_map_sheet': ('tools/research/map_sheet.html', 'theories/becoming/results/map/**',
                       'theories/becoming/results/atlas/entries/dynamics.json', DATA + 'tests.json',
                       LEAN + '/**/*.lean', 'tools/publishing/build_site.py'),
    'test_moves': (),
    'test_navigation_pages': (RECORDS, DATA + 'law-families.json', DATA + 'shared-laws.json'),
    'test_navigation_tiered_spine': (RECORDS, 'tools/research/navigation.py'),
    # the periphery driver on a made-up manifest in a temporary folder; it runs no Lean and reads no live receipt
    'test_periphery_driver': (LEAN + '/check_periphery.py', 'tools/research/lean_receipts.py'),
    'test_lean_receipts': (LEAN + '/check_periphery.py', 'tools/research/check_foundation_freeze.py',
                           'tools/research/lean_receipts.py',
                           LEAN + '/cognitive-attractors/check_cognitive_attractors.py'),
    # the tool's pure parts on made-up receipts and rows in temporary folders; it reads no live file
    'test_proof_uses': (),
    'test_registry': (RECORDS,),
    'test_rename_ids': (RECORDS, DATA + 'generativity-chain.json', DATA + 'law-families.json', DATA + 'shared-laws.json'),
    'test_repoint': (),
    'test_review_packet': (PACKET + '/check_dossiers.py', PACKET + '/resync_report.py', REVIEW + '/**', CORPUS + '/**',
                           ROOTF + '/development/one-unfolding-root/review-scripts/**', BECOMING + '/Becoming/**', LEAN + '/physics/**',
                           LEAN + '/warning/**', LEAN + '/deeper/**'),
    'test_schema2': (RECORDS, DATA + 'law-families.json', DATA + 'shared-laws.json', DATA + 'standard-boundaries.json',
                     '_process/architecture/history/**', '_process/architecture/moves/*.json', DRAFTS + '/**'),
    'test_scoped_drift': (),
    'test_shared_laws': ('tools/research/boundary_check.lean', RECORDS, DATA + 'law-families.json', DATA + 'shared-laws.json', DATA + 'standard-boundaries.json'),
    'test_split_languages': (),
    'test_strict_fresh': ('theories/becoming/results/completion/**', BECOMING + '/becoming-verification.json', ROOTF + '/THEOREM-CONNECTIVITY.json',
                          'theories/becoming/chapters/08-METHOD.md', RECORDS),
    'test_style': (BECOMING + '/check_becoming.py', LEAN + '/audit_support.py', DATA + 'standard-boundaries.json', RECORDS),
    'test_the_map': ('tools/research/the_map.html', 'theories/becoming/results/map/**',
                     'theories/becoming/results/atlas/entries/dynamics.json',
                     'theories/becoming/results/atlas/entries/premises.json', DATA + 'tests.json',
                     'tools/publishing/build_site.py'),
    'test_theory_graph': (RECORDS, DATA + 'regions.json', CORPUS + '/**', ROOTF + '/development/one-unfolding-root/classify/**',
                          ROOTF + '/development/ou2-candidates/outcomes.tsv', ROOTF + '/development/ou7-conditional-laws/data/groups.tsv',
                          REVIEW + '/*.md', 'theories/becoming/chapters/*.md', BECOMING + '/Becoming/**'),
    'test_atlas_index': (RECORDS, 'theories/becoming/results/atlas/**', DATA + 'tests.json', BECOMING + '/becoming-verification.json'),
    'test_daoli_rosetta': ('theories/becoming/results/wisdom/**', '?' + DATA + 'wisdom-ir.json', 'theories/becoming/daoli/DAOLI-ROSETTA*.md',
                           BECOMING + '/becoming-verification.json', LEAN + '/periphery-manifest.json', LEAN + '/*/*verification.json'),
    'test_fast_check': ('tools/research/fast_check.py',),
    'test_merge_train': ('tools/research/merge_train.py',),
    'test_foundation_freeze': ('tools/research/lean_receipts.py', '_process/FOUNDATION-FREEZE-*.json', '_process/FOUNDATION-FREEZE-*.md',
                               BECOMING + '/becoming-verification.json', BECOMING + '/check_becoming.py',
                               LEAN + '/periphery-manifest.json', LEAN + '/lean-architecture.json', LEAN + '/lakefile.toml',
                               LEAN + '/lean-toolchain', LEAN + '/*/*verification.json',
                               'theories/becoming/results/completion/**', 'theories/becoming/chapters/08-METHOD.md'),
    'test_front_consistency': (BECOMING + '/becoming-verification.json', LEAN + '/periphery-manifest.json',
                               'theories/becoming/topics/CANONICAL-MAP.md', 'theories/becoming/ALIGNMENT-FOUNDATION.md',
                               'theories/becoming/topics/HUMAN-AUDIT-GUIDE.md', 'theories/becoming/chapters/08-METHOD.md',
                               '_process/navigation/REPOSITORY.md', 'README.md', '_process/BRIEF.md',
                               'daoli/**', 'experiments/guarded-alignment-runtime/**'),
    'test_mirror': ('_process/research-config.json',),
    'test_paper_collection': ('papers/**', LEAN + '/**/*.lean', LEAN + '/**/*-verification.json'),
    'test_site': ('_process/research-config.json', 'tools/publishing/**', 'theories/becoming/*.md',
                  'theories/becoming/topics/*.md', 'theories/becoming/daoli/*.md', 'README*.md', '?THEWAY.md'),
    'test_tests_page': (DATA + 'tests.json', DATA + 'tests.zh.json', 'TESTS.md', 'TESTS.zh.md', 'theories/becoming/chapters/08-METHOD.md'),
    'test_universal_kernel_tampers': (LEAN + '/universal-kernel/**', LEAN + '/operational-space/**',
                                      BECOMING + '/Becoming/Viability.lean', BECOMING + '/Becoming/Frame.lean',
                                      LEAN + '/quantum-operator-layer/**'),
    'test_uses_pages': ('theories/becoming/topics/USES*.md', 'theories/becoming/ONE-PAGE*.md', '_process/navigation/**'),
    'test_wave4_checkers': (LEAN + '/interface-bits/**', LEAN + '/moving-feature-cone/**', LEAN + '/periphery-manifest.json',
                            LEAN + '/module_checker.py', LEAN + '/audit_support.py', BECOMING + '/check_becoming.py'),
    'test_wen2_full_map': (DATA + 'daoli-glyph-dag.json', 'theories/becoming/daoli/DAOLI-WEN-FULL-MAP.wen',
                           'theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md',
                           'theories/becoming/daoli/DAOLI-WEN-FULL-MAP.zh.md', LEAN + '/**/*.lean'),
    'test_wisdom_ir': ('?' + DATA + 'wisdom-ir.json', DATA + 'tests.json', DATA + 'tests.zh.json',
                       'theories/becoming/daoli/WISDOM-KERNEL*.md', 'theories/becoming/daoli/DAOLI-ROSETTA*.md',
                       'theories/becoming/daoli/BREAKAGE-ATLAS*.md', BECOMING + '/becoming-verification.json',
                       LEAN + '/periphery-manifest.json', LEAN + '/*/*verification.json'),
    'test_board': ('tools/research/board.py', 'tools/research/moves.py', 'tools/research/stores.py'),
    'test_daoli_wasm_runner': ('daoli-wasm/tests/run_all.mjs', 'daoli-wasm/Cargo.toml'),
    'test_daoli_glyph_dag': (DATA + 'daoli-glyph-dag.json',
                             'theories/becoming/results/wisdom/wisdoms/*.json',
                             'daoli/zh_grammar.py',
                             'daoli/zh_grammar_golden_v1.json',
                             'daoli/prc_v3_adt_schema.json',
                             'experiments/guarded-alignment-runtime/guarded_alignment/zh_grammar.py',
                             'theories/becoming/daoli/DAOLI-*.zh.md', LEAN + '/**/*.lean',
                             LEAN + '/daoli-l2/**', 'daoli-wasm/**'),
    'test_daoli_glyph_semantics': (DATA + 'daoli-glyph-dag.json', LEAN + '/**/*.lean',
                                   'theories/becoming/review/BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md'),
    'test_index_render': (),
    'test_machine_disk': ('tools/machine/disk.py',),
    'test_machine_packages': ('tools/machine/packages.py', 'tools/machine/worktree.py'),
    'test_machine_worktree': ('tools/machine/worktree.py',),
    'test_migrate_wisdom': ('?theories/becoming/results/atlas/entries/correspondences.json',
                            '?theories/becoming/results/atlas/entries/correspondence_groups.json',
                            'theories/becoming/results/wisdom/**', '?' + DATA + 'wisdom-ir.json',
                            'theories/becoming/results/atlas/CROSSWALK*.md',
                            'theories/becoming/daoli/DAOLI-ROSETTA*.md',
                            'theories/becoming/daoli/WISDOM-KERNEL*.md',
                            'theories/becoming/daoli/BREAKAGE-ATLAS*.md'),
    'test_scratch_prune': (BECOMING + '/scratch_build.py', BECOMING + '/check_becoming.py'),
    'test_stores': (),
    'test_wisdom': ('theories/becoming/results/wisdom/**', 'theories/becoming/results/records/*.json', 'sources/**'),
    'test_wisdom_pages': ('theories/becoming/results/wisdom/**', 'theories/becoming/results/records/*.json'),
    'test_systemic_root_causes': (BECOMING + '/check_becoming.py', BECOMING + '/scratch_build.py',
                                  LEAN + '/module_checker.py', LEAN + '/check_periphery.py',
                                  LEAN + '/periphery-manifest.json', 'daoli/**',
                                  f'{TEST_DIR}/test_map_sheet.py', f'{TEST_DIR}/test_the_map.py',
                                  LEAN + '/audit_support.py', LEAN + '/universal-ethics/generative-capacity/check.py',
                                  'experiments/integrated-correction/general-framework/generative-basis/inquiry-correspondence/situated-recovery/fetch_sources.py'),
    'test_core_layers': (BECOMING + '/Becoming.lean', BECOMING + '/Becoming/**/*.lean',
                         BECOMING + '/becoming-verification.json', LEAN + '/periphery-manifest.json',
                         RECORDS, DATA + 'shared-laws.json',
                         LEAN + '/operational-space/operational-space-verification.json',
                         LEAN + '/constructive-synthesis/constructive-synthesis-verification.json'),
    'test_duplicate_theorems': ('tools/research/check_duplicate_theorems.py',
                                LEAN + '/periphery-manifest.json', LEAN + '/**/*.lean'),
    'test_li100_closure_gates': (BECOMING + '/becoming-verification.json', LEAN + '/periphery-manifest.json',
                                 DATA + 'living-lenses.json', ROOTF + '/THEOREM-CONNECTIVITY.py',
                                 ROOTF + '/THEOREM-CONNECTIVITY.json', ROOTF + '/DECIDABILITY-INVENTORY.py',
                                 'tools/research/check_foundation_freeze.py', '_process/FOUNDATION-FREEZE-*.json',
                                 '_process/FOUNDATION-FREEZE-*.md', LEAN + '/**/*.lean',
                                 LEAN + '/*/*verification.json', LEAN + '/lakefile.toml',
                                 LEAN + '/lean-architecture.json', LEAN + '/lean-toolchain',
                                 'theories/becoming/results/completion/**', 'theories/becoming/chapters/08-METHOD.md'),
    'test_living_lenses': ('tools/research/living_lenses.py', DATA + 'living-lenses.json',
                           LEAN + '/periphery-manifest.json', 'theories/becoming/LIVING-LENSES*.md',
                           LEAN + '/**/*.lean', BECOMING + '/becoming-verification.json'),
    'test_physics_fast_head': ('tools/research/physics_fast_head.py',),
}
TEST_DERIVED = {'test_featured_results': 'timed_paths', 'test_registry': 'registry_sources', 'test_schema2': 'draft_paths',
                'test_review_packet': 'review_reads'}
TEST_ENV = {'test_boundary': (('lean', '--version'),), 'test_moves': (('rg', '--version'),)}


def test_imports(node: ast.AST) -> tuple:
    """Names in an import, including siblings reached through a package's `from` form."""
    if isinstance(node, ast.Import):
        return tuple(alias.name for alias in node.names)
    if isinstance(node, ast.ImportFrom):
        if node.level > 1:
            return ('',)  # conservatively handle an unresolved relative import
        module = node.module or ''
        if node.level:
            module = '.'.join(filter(None, (TEST_PACKAGE, module)))
        if module in ('tools.research', 'tools.publishing', TEST_PACKAGE):
            return tuple(f'{module}.{alias.name}' for alias in node.names)
        return (module,)
    return ()


def test_sources(file: Path, has_packages: bool) -> tuple:
    """Read static sibling imports transitively. Dynamic or unresolved imports watch the entire test tree."""
    fallback = (f'{TEST_DIR}/**',)
    # Discovery can run a package's load_tests hook even if only one module matches -p.
    if has_packages:
        return fallback
    pending, seen = {file}, set()
    loaders = {'__import__', 'eval', 'exec', 'import_module', 'spec_from_file_location', 'find_spec',
               'SourceFileLoader', 'SourcelessFileLoader', 'load_module', 'exec_module',
               'runpy', 'run_module', 'run_path', 'discover'}
    while pending:
        source = pending.pop()
        seen.add(source)
        try:
            tree = ast.parse(source.read_bytes(), filename=str(source))
        except (OSError, SyntaxError, ValueError):
            return fallback
        for node in ast.walk(tree):
            if (isinstance(node, ast.Name) and node.id in loaders
                    or isinstance(node, ast.Attribute) and node.attr in loaders
                    or isinstance(node, ast.alias) and node.name in loaders):
                return fallback
            for name in test_imports(node):
                if name.startswith(TEST_PACKAGE + '.'):
                    sibling = name.removeprefix(TEST_PACKAGE + '.')
                    if not sibling.isidentifier() or not (source.parent / f'{sibling}.py').is_file():
                        return fallback
                elif name == 'tools.publishing' or name.startswith(('tools.research.', 'tools.publishing.')):
                    module = ROOT.joinpath(*name.split('.'))
                    if name == TEST_PACKAGE or not (module.with_suffix('.py').is_file() or module.is_dir()):
                        return fallback
                    continue  # production inputs are covered by TOOLS and the live-input map
                else:
                    sibling = name.split('.')[0]
                    if not sibling.isidentifier():
                        return fallback
                candidate = source.parent / f'{sibling}.py'
                if candidate.is_file():
                    pending.update({candidate} - seen)
                elif (sibling not in getattr(sys, 'stdlib_module_names', ())
                      and not (ROOT / 'tools/research' / candidate.name).is_file()):
                    return fallback
    return tuple(sorted(f'{TEST_DIR}/{source.name}' for source in seen))


def test_checks() -> tuple:
    out = []
    folder = ROOT / TEST_DIR
    has_packages = any(folder.rglob('__init__.py'))
    for f in sorted(folder.glob('test_*.py')):
        extra = TESTS.get(f.stem)
        out.append(Check(f'test:{f.stem}', (*PY, '-m', 'unittest', 'discover', '-s', TEST_DIR, '-p', f.name),
                         (*test_sources(f, has_packages), *extra) if extra is not None else ('**',), heavy=True,
                         derived=TEST_DERIVED.get(f.stem, ''),
                         env=TEST_ENV.get(f.stem, ()), note='a research test' if extra is not None else 'a test with no entry: every path'))
    return tuple(out)


CHECKS: tuple[Check, ...] = (
    Check('secrets', (*PY, 'tools/research/research.py', 'secrets'), ('**',),
          note='every tracked file, for credential patterns'),
    Check('strict', (*PY, 'tools/research/research.py', 'check', '--strict-fresh'), ('**',), added=True, heavy=True,
          env=(('rg', '--version'),), unread=('tools/research/tests/**', '.github/**', *stores.strict_unread()),
          unread_added=stores.strict_unread_added(), unread_deleted=stores.strict_unread(),
          unread_when=((BOARD, 'same_headings'),),
          note='records, their sources and receipts, every generated page, the directory indexes and the Lean catalogue; '
               'not the record stores it builds nothing from (tools/research/stores.py), whose own checks read them'),
    Check('links', (*PY, 'tools/research/research.py', 'links'), ('**/*.md', '**/.gitignore', '.gitattributes', *RESEARCH_TOOLS), added=True,
          note='relative links and anchors in Markdown: a target vanishes only by a deletion or a change to Markdown'),
    # Only the integrator's batch writes the six directory indexes (row NS, at Ren's word of 30 November 2026), so a
    # feature branch or a filing is never failed by indexes main has not yet caught up with; the batch's full run
    # fails on them until `research.py render --indexes` (seconds) has run after its last merge of main.
    Check('indexes', (*PY, 'tools/research/research.py', 'check', '--indexes'), ('**',), added=True, full_only=True,
          note='the six directory indexes against what `research.py render --indexes` would write; a full run only'),
    Check('wisdom', (*PY, 'tools/research/wisdom.py', 'check', '--quiet'),
          ('theories/becoming/results/wisdom/**', 'theories/becoming/results/records/*.json', 'sources/**',
           'tools/research/wisdom.py', 'tools/research/stores.py'), added=True,
          note="row WS's wisdom store: passes, ids unique across passes, links resolving, stored texts verbatim by their "
               'named decoder, languages and scripts against the ISO tables; seconds'),
    # Before row NS's cut-over the board is one tracked page; after it, files under _process/board/ and an untracked
    # view (tools/research/board.py). Both reads are optional, so neither state is a stale rule.
    Check('board', (*PY, 'tools/research/gate.py', 'board'), ('?' + BOARD, '?_process/board/**'),
          note='the board: its files parse and assemble into the page; a row leaves only to closed/, a clause is never '
               'deleted and a landed one never changes; each commit changes only its own row; before the cut-over, '
               'the one page and its Queue line'),
    Check('layout', (*PY, 'tools/research/gate.py', 'layout'), ('theories/becoming/*.md',), added=True,
          note='enforces theories/becoming/ <= 4 top-level core entrypoints layout'),
    Check('frozen', (*PY, 'tools/research/gate.py', 'frozen'), (), derived='frozen_paths',
          note='every frozen file is the bytes its manifest names; nothing a pin froze has changed'),
    Check('receipt', (*PY, 'tools/research/gate.py', 'receipt'), (LEAN + '/**',),
          note='the committed core receipt passed and binds the bytes of every module it checks, so the core run ran on them'),
    # Its result is a function of the core receipt, the print and the tool, so it reads those and what a core run
    # would follow: the package's root module and its Becoming/ folder, the receipt's sources outside that folder
    # (derived from the receipt) and the package's toolchain file. Nothing else under the wider Lean tree reaches it
    # (a README, physics/, another checker's runs), nor does text, the board or the atlas's entries; a research tool,
    # the config and a path no area places reach it as they reach every check.
    Check('proof-uses', (*PY, 'tools/research/gate.py', 'proof-uses'),
          (CORE_RECEIPT_FILE, BECOMING + '/Becoming.lean', BECOMING + '/Becoming/**', BECOMING + '/lean-toolchain',
           f'?{PROOF_USES}/**', f'?{PROOF_USES_TOOL}'), derived='proof_uses_sources',
          note="the print of the uses between proofs binds the core receipt's sources and toolchain, its printer and "
               'its format, and its files are whole; it runs no Lean'),
    Check('dossiers', (*PY, PACKET + '/check_dossiers.py'),
          (REVIEW + '/**', CORPUS + '/**', BECOMING + '/Becoming/**', LEAN + '/physics/**', LEAN + '/warning/**', LEAN + '/deeper/**',
           '_process/research/2026-10-05-generative-foundation-review/root-foundation/development/one-unfolding-root/review-scripts/**',
           PACKET + '/check_dossiers.py'), derived='quoted_paths',
          note="quotations, Lean names and Lean blocks in the review packet's dossiers"),
    # A refresh of a package receipt without its tamper suite rewrites `tampers_checked` to false, and records state
    # tamper counts for those receipts. The check reads the manifest, the checkers (one that takes --with-tampers
    # offers a suite) and their receipts; it runs no checker and no Lean.
    Check('tampers', (*PY, LEAN + '/check_periphery.py', '--check-tampers'),
          (LEAN + '/check_periphery.py', LEAN + '/periphery-manifest.json', LEAN + '/**/check_*.py', LEAN + '/**/*verification.json'),
          note='every package checker that offers a tamper suite has a receipt saying the suite ran, so a refresh '
               'that dropped the suite does not land unseen'),
)
CHECKS = CHECKS[:3] + test_checks() + CHECKS[3:]
BY_NAME = {c.name: c for c in CHECKS}


@dataclass(frozen=True)
class Step:
    """A step that writes what the landing commits, so it runs before the gate (in a slot, `gate.py hold`)
    and its output is committed; the strict check then verifies that it ran."""
    name: str
    command: str
    reads: tuple
    note: str = ''
    follows: str = ''        # needed exactly when this check is selected (the render, when the strict check reads the change)
    when: str = ''           # name of a predicate (start, changed) -> bool that also selects it


STEPS: tuple[Step, ...] = (
    Step('core run', f'python3 -B tools/research/gate.py hold -- python3 -B {BECOMING}/check_becoming.py', (LEAN + '/**',),
         'keep run logs outside git (BECOMING_OUT / ~/.cache/becoming-lean/runs) and commit only the named receipt; a record bound to a changed Lean file fails the strict check until then'),
    Step('shared laws', 'python3 -B tools/research/gate.py hold -- python3 -B tools/research/shared_laws.py',
         (LEAN + '/**', 'theories/becoming/results/completion/COVERAGE.json',
          '_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ou3b-master-laws-on-the-grammar/**',
          '_process/research/2026-10-05-generative-foundation-review/root-foundation/THEOREM-CONNECTIVITY*',
          'tools/research/shared_laws.py', 'tools/research/boundary.py', 'tools/research/boundary_check.lean'),
         'after the core run passes: commit shared-laws.json; the check reports it stale but never fails on it', when='laws_changed'),
    Step('proof uses', f'python3 -B tools/research/gate.py hold -- python3 -B {PROOF_USES_TOOL}', (),
         'after the core run, before the render: commit the files of the print it changes; where the Lean or the '
         'printer changed, the proof-uses check fails until then', follows='proof-uses'),
    Step('render', 'python3 -B tools/research/gate.py hold -- make research-render', (),
         'commit the pages it writes; the strict check fails on any page a render would change', follows='strict'),
)


# --- git -------------------------------------------------------------------------------------------------------

def git(*args, text=True, check=True, root=None):
    return subprocess.run(['git', *args], cwd=root or ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=text, check=check).stdout


def common_dir() -> Path:
    path = Path(git('rev-parse', '--git-common-dir').strip())
    return path if path.is_absolute() else (ROOT / path).resolve()


def shared_checkout() -> bool:
    """Whether ROOT is the repository's main checkout, which other sessions fast-forward under one."""
    path = Path(git('rev-parse', '--git-dir').strip())
    return (path if path.is_absolute() else ROOT / path).resolve() == common_dir()


def state_dir() -> Path:
    d = Path(os.environ.get('GATE_DIR') or common_dir() / 'gate')
    d.mkdir(parents=True, exist_ok=True)
    return d


def tree(rev='HEAD') -> str:
    return git('rev-parse', rev + '^{tree}').strip()


def dirty() -> list[str]:
    """What makes the worktree more than its commit: uncommitted or untracked files, and ignored .lean files the Lean
    catalogue would read (it walks ignored files too, outside its EXCLUDED components). A pass is kept only for a
    worktree that is exactly its commit."""
    out = [line for line in git('status', '--porcelain', '--untracked-files=normal').splitlines() if line.strip()]
    from tools.research.lean_catalogue import EXCLUDED
    ignored = git('ls-files', '--others', '--ignored', '--exclude-standard', '-z', '--', '*.lean', '*.md').split('\0')
    docs = ('theories/', '_process/research/', 'experiments/')  # the Lean catalogue's documents
    out += [f'!! {p}' for p in ignored if p and not any(f'/{x}/' in f'/{p}' for x in EXCLUDED)
            and (p.endswith('.lean') or p.startswith(docs) or '/' not in p)]
    tracked_top = {p.split('/')[1] for p in files_at() if p.startswith('sources/') and p.count('/') >= 2}
    out += [f'!! sources/{d.name}/ (the sources index lists it; git tracks nothing in it)' for d in sorted((ROOT / 'sources').iterdir())
            if d.is_dir() and d.name not in tracked_top] if (ROOT / 'sources').is_dir() else []
    return out


def matches(path: str, patterns) -> bool:
    """`paths.matches` for git's paths, which are already POSIX and relative: literal patterns by equality,
    globs by `paths.glob_regex`."""
    return any(path == q if not GLOB.search(q) else paths.glob_regex(q).match(path) for q in patterns)


@lru_cache(maxsize=8)
def files_at(rev='HEAD') -> tuple:
    return tuple(p for p in git('ls-tree', '-r', '--name-only', '-z', rev).split('\0') if p)


def tracked(pattern: str, rev='HEAD') -> list[str]:
    rx = paths.glob_regex(pattern)
    return [p for p in files_at(rev) if rx.match(p)]


def changes(a: str, b: str) -> list[tuple[str, str]]:
    """(status, path) between two commits; a rename is a deletion and an addition."""
    out = git('diff', '--name-status', '-z', '--no-renames', a, b).split('\0')
    return [(out[i], out[i + 1]) for i in range(0, len(out) - 1, 2) if out[i]]


def base_commit(base: str) -> str:
    return git('merge-base', base, 'HEAD').strip()


# --- selection -------------------------------------------------------------------------------------------------

CODE = ('tools/research/*.py', '_process/research-config.json')  # fallback when a script or its research-tool deps cannot be traced statically


def _resolve_tool_module(root: Path, name: str) -> Path | None:
    if name in ('tools.research', 'tools.publishing') or name.startswith(('tools.research.', 'tools.publishing.')):
        mod = root.joinpath(*name.split('.'))
        if mod.with_suffix('.py').is_file():
            return mod.with_suffix('.py')
        if (mod / '__init__.py').is_file():
            return mod / '__init__.py'
    return None


_DYN_LOADERS = frozenset({
    '__import__', 'eval', 'exec', 'import_module', 'spec_from_file_location',
    'find_spec', 'SourceFileLoader', 'SourcelessFileLoader', 'load_module', 'run_module', 'run_path',
})


@lru_cache(maxsize=None)
def _direct_tool_imports(root_str: str, rel: str) -> tuple[bool, tuple[str, ...]]:
    """Parse `root/rel` once per process and return `(fallback_to_CODE, direct_next_repo_rels)`."""
    root = Path(root_str)
    source = root / rel
    if not source.is_file():
        return True, ()
    is_tool = rel.startswith(('tools/research/', 'tools/publishing/')) and not rel.startswith(TEST_DIR + '/')
    try:
        tree = ast.parse(source.read_bytes(), filename=str(source))
    except (OSError, SyntaxError, ValueError):
        return True, ()
    nxt: set[str] = set()

    def add_path(p: Path) -> bool:
        try:
            nxt.add(p.relative_to(root).as_posix())
            return True
        except ValueError:
            return False

    for node in ast.walk(tree):
        if is_tool and isinstance(node, ast.Call):
            fn = (node.func.id if isinstance(node.func, ast.Name)
                  else (node.func.attr if isinstance(node.func, ast.Attribute) else ''))
            if fn in ('import_module', '__import__') and node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                target_name = node.args[0].value
                if target_name in ('tools.research', 'tools.publishing') or target_name.startswith(('tools.research.', 'tools.publishing.')):
                    m = _resolve_tool_module(root, target_name)
                    if m is None or not add_path(m):
                        return True, ()
                continue
            if fn == 'spec_from_file_location' and len(node.args) >= 2:
                arg1 = node.args[1]
                if (isinstance(arg1, ast.Call) and isinstance(arg1.func, ast.Attribute) and arg1.func.attr == 'with_name'
                        and arg1.args and isinstance(arg1.args[0], ast.Constant) and isinstance(arg1.args[0].value, str)):
                    cand = source.parent / arg1.args[0].value
                    if cand.is_file() and add_path(cand):
                        continue
                if isinstance(arg1, ast.Name) and arg1.id in ('TC', 'MEASURE', 'mod_path'):
                    continue  # external targets already tracked in check.reads
                return True, ()
            if fn in _DYN_LOADERS:
                return True, ()
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.ImportFrom) and node.level > 0:
                if node.level > 1:
                    return True, ()
                if is_tool:
                    pkg = '.'.join(source.relative_to(root).parent.parts)
                    base = f'{pkg}.{node.module}' if node.module else pkg
                    for alias in node.names:
                        m = _resolve_tool_module(root, f'{base}.{alias.name}') or _resolve_tool_module(root, base)
                        if m is None or not add_path(m):
                            return True, ()
                    continue
            for name in test_imports(node):
                if name == TEST_PACKAGE or name.startswith(TEST_PACKAGE + '.'):
                    sibling = name.removeprefix(TEST_PACKAGE + '.')
                    if sibling and sibling.isidentifier():
                        cand = root / TEST_DIR / f'{sibling}.py'
                        if cand.is_file() and not add_path(cand):
                            return True, ()
                elif name in ('tools.research', 'tools.publishing') or name.startswith(('tools.research.', 'tools.publishing.')):
                    m = _resolve_tool_module(root, name)
                    if m is None or not add_path(m):
                        return True, ()
                elif rel.startswith(TEST_DIR + '/') and name.split('.')[0].startswith('test_'):
                    cand = root / TEST_DIR / f"{name.split('.')[0]}.py"
                    if cand.is_file() and not add_path(cand):
                        return True, ()
    return False, tuple(sorted(nxt))


@lru_cache(maxsize=None)
def research_tool_deps(script: str | None) -> tuple[str, ...]:
    """Transitive `tools/research/` and `tools/publishing/` Python dependencies of `script`, plus `_process/research-config.json`.
    Falls back to `CODE` when `script` is absent (inline `-c`) or a tool module uses unresolvable dynamic imports."""
    if not script:
        return CODE
    root_str = str(ROOT)
    pending, seen, deps = [script], set(), set()
    while pending:
        rel = pending.pop()
        if rel in seen:
            continue
        seen.add(rel)
        if rel.startswith(('tools/research/', 'tools/publishing/')) and not rel.startswith(TEST_DIR + '/'):
            deps.add(rel)
        fallback, nxt = _direct_tool_imports(root_str, rel)
        if fallback:
            return CODE
        pending.extend(nxt)
    if deps and (ROOT / 'tools/research/__init__.py').is_file():
        deps.add('tools/research/__init__.py')
    return (*sorted(deps), '_process/research-config.json')


def reads(check: Check) -> tuple:
    """Its globs (an optional one, marked '?', watches for a path that may appear), its derived paths, and its own
    code: the research tools it imports and the script its command runs, which its pass's key holds too."""
    script = script_of(check)
    return (tuple(q.lstrip('?') for q in check.reads) + research_tool_deps(script) + ((script,) if script else ())
            + tuple(globals()[check.derived]() if check.derived else ()))


def placed(path: str) -> bool:
    return matches(path, AREAS)


def same_headings(before: str, path: str) -> bool:
    """Whether the file's headings, which generated pages link by anchor, are those it had at `before`."""
    heads = lambda text: [l for l in text.splitlines() if l.startswith('#')]
    return heads(git('show', f'{before}:{path}', check=False)) == heads((ROOT / path).read_text())


def unread(check: Check, status: str, path: str, before) -> bool:
    if status == 'A':
        return matches(path, check.unread_added)
    if status == 'D':
        return matches(path, check.unread_deleted)
    if status != 'M':
        return False
    if matches(path, check.unread):
        return True
    return bool(before) and any(path == q and globals()[f](before, path) for q, f in check.unread_when)


def shared_test_fixture(path: str) -> bool:
    """A Python file under the discovery root without its own separate suite check."""
    return matches(path, (f'{TEST_DIR}/**/*.py',)) and not matches(path, (f'{TEST_DIR}/test_*.py',))


def reached(check: Check, changed: list[tuple[str, str]], patterns=None, before=None) -> list[str]:
    """The changed paths that reach `check`; a path no area places reaches every check. `before` is the commit the
    changes are from, which a conditional unread rule needs; without it the rule does not apply."""
    patterns = reads(check) if patterns is None else patterns
    research_suite = check.name.startswith('test:')
    # Discovery adds the tests directory to sys.path. A fixture there can shadow imports within production code.
    return [p for s, p in changed if ((matches(p, patterns) or research_suite and shared_test_fixture(p))
                                     and not unread(check, s, p, before))
            or (check.added and s in ('A', 'D') and not unread(check, s, p, before)) or not placed(p)]


def script_of(check: Check) -> str | None:
    """The script a check's command runs, if it runs one; a test's command runs its test file. Neither a pattern
    argument (test_*.py) nor the value of -p is taken for a script."""
    args = list(check.command[len(PY):])
    if '-p' in args and args.index('-p') + 1 < len(args):
        name = args[args.index('-p') + 1]
        return None if GLOB.search(name) else f'{TEST_DIR}/{name}'
    return next((a for a in args if a.endswith('.py') and not GLOB.search(a)), None)


def stale_rules(checks=CHECKS) -> list[str]:
    """Rules naming what the tree lacks: a literal path that does not exist, a glob nothing tracked matches, a
    command's script that is gone. A stale rule could silently skip a check, so it fails the gate."""
    files = files_at()
    out = []
    for c in checks:
        for pattern in (q for q in c.reads if not q.startswith('?')):  # derived paths are their checks' own errors
            if GLOB.search(pattern):
                rx = paths.glob_regex(pattern)
                if not any(rx.match(p) for p in files):
                    out.append(f'{c.name}: no tracked file matches {pattern}')
            elif not (ROOT / pattern).exists():
                out.append(f'{c.name}: {pattern} does not exist')
        script = script_of(c)
        if script and not (ROOT / script).is_file():
            out.append(f'{c.name}: its command {script} does not exist')
    return out


def plan(base='main', checks=CHECKS, train=()) -> dict:
    start = base_commit(base)
    changed = changes(start, 'HEAD')
    selected = {}
    for c in checks:
        patterns = reads(c)
        hits = reached(c, changed, patterns, start)
        if hits and not c.full_only:
            selected[c.name] = {'paths': hits[:8], 'count': len(hits), 'heavy': c.heavy}
            if train:  # which landing's own change reaches it, so a red names the landing to take off
                selected[c.name]['landings'] = [b for b in train if reached(c, changes(git('merge-base', base, b).strip(), b), patterns)]
    before = [{'step': s.name, 'command': s.command, 'note': s.note} for s in STEPS
              if ((s.follows in selected) if s.follows else any(matches(p, s.reads) or not placed(p) for _, p in changed))
              or (s.when and globals()[s.when](start, changed))]
    board_only = bool(changed) and all(p == BOARD or p.startswith('_process/board/') for _, p in changed)
    return {'base': base, 'changed': len(changed), 'unplaced': [p for _, p in changed if not placed(p)][:20],
            'board_only': board_only, 'stale_rules': stale_rules(checks), 'before_the_gate': before,
            'selected': selected, 'skipped': [c.name for c in checks if c.name not in selected],
            'full_only': [c.name for c in checks if c.full_only]}


# --- passes kept -----------------------------------------------------------------------------------------------

def code_hash(check: Check) -> str:
    """The checkers' own code: the research tools it reaches and the command's script, by blob. The tree already
    holds them; keying on them too keeps a pass reused across commits from outliving a change to its checker."""
    script = script_of(check) or ''
    deps = research_tool_deps(script or None)
    if deps == CODE:
        listing = '\n'.join(l for l in git('ls-tree', '-r', 'HEAD', '--', 'tools/research', *([script] if script else [])).splitlines()
                             if '\ttools/research/tests/' not in l or (script and l.endswith('\t' + script)))  # not the tests, but a test's own file
    else:
        targets = sorted({p for p in deps if p.startswith(('tools/research/', 'tools/publishing/'))} | ({script} if script else set()))
        listing = git('ls-tree', 'HEAD', '--', *targets) if targets else ''
    return hashlib.sha256(listing.encode()).hexdigest()[:16]


def environment(check: Check, command=None) -> dict:
    """The pass's key beyond the tree: Python, the command as run (its arguments included), the checkers' code and any
    tool versions the check names."""
    env = {'python': platform.python_version(), 'command': list((command or check.command)[len(PY):]), 'code': code_hash(check)}
    for cmd in check.env:
        try:
            env[cmd[0]] = subprocess.run(list(cmd), cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                         text=True, timeout=60).stdout.strip()
        except (OSError, subprocess.SubprocessError):
            env[cmd[0]] = None
    if check.name == 'proof-uses':  # its escape is part of the key: a run without the variable reuses no pass made with it
        env['escape'] = os.environ.get('GATE_PROOF_USES', '').strip() or None
    return env


def key(check: Check, env: dict) -> str:
    return hashlib.sha256(json.dumps([check.name, env], sort_keys=True).encode()).hexdigest()[:16]


def passes_dir(check: Check, env: dict) -> Path:
    d = state_dir() / 'passes' / f'{check.name}-{key(check, env)}'
    d.mkdir(parents=True, exist_ok=True)
    return d


def is_ancestor(a: str, b: str = 'HEAD') -> bool:
    return subprocess.run(['git', 'merge-base', '--is-ancestor', a, b], cwd=ROOT,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0


def reusable(check: Check, env: dict, across=True, limit=40) -> dict | None:
    """A kept pass that holds for HEAD: on the same tree, or (with `across`) on an ancestor commit whose diff
    to HEAD reaches nothing this check reads."""
    here = tree()
    exact = passes_dir(check, env) / f'{here}.json'
    kept = ([exact] if exact.is_file() else []) + (sorted(passes_dir(check, env).glob('*.json'),
                                                         key=lambda p: p.stat().st_mtime, reverse=True)[:limit] if across else [])
    for p in kept:
        try:
            entry = json.loads(p.read_text())
        except (OSError, ValueError):
            continue
        commit = entry.get('commit')
        if not commit or not is_ancestor(commit):
            continue  # the drift check reads history: a pass holds only where its commit's history is HEAD's
        if entry.get('tree') == here:
            return entry
        if not reached(check, changes(commit, 'HEAD'), before=commit):
            return {**entry, 'reused_across': git('rev-parse', '--short', commit).strip()}
    return None


def keep(check: Check, env: dict, seconds: float, ran_on: tuple):
    """Keep a pass for the (tree, commit) the check began on, and only if HEAD is still that commit."""
    if (tree(), git('rev-parse', 'HEAD').strip()) != ran_on:
        return
    entry = {'check': check.name, 'tree': ran_on[0], 'commit': ran_on[1], 'seconds': round(seconds, 1),
             'utc': _dt.datetime.now(_dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ'), 'env': env}
    target = passes_dir(check, env) / f'{entry["tree"]}.json'
    temporary = target.with_name(f'.{target.name}.{os.getpid()}')
    temporary.write_text(json.dumps(entry, indent=1))
    os.replace(temporary, target)


# --- slots -----------------------------------------------------------------------------------------------------

# Two kinds of slot. A run slot is for what uses many cores, a Lean run or a render (`gate.py hold`): two keep the
# machine at most full from this repository. A check slot is for one of the gate's heavy checks, each a single
# process run at low priority: they are counted apart, so a gate does not wait behind a core run for a core it would
# not have used. The settings: GATE_SLOTS, GATE_CHECK_SLOTS.
SLOTS = {'run': ('slot', 'GATE_SLOTS', 2), 'check': ('check', 'GATE_CHECK_SLOTS', 4)}


def _count(variable: str, default: int) -> int:
    try:
        return max(1, int(os.environ.get(variable, default)))
    except ValueError:
        return default


def slot_count(kind='run') -> int:
    return _count(*SLOTS[kind][1:])


def jobs_count() -> int:
    """How many checks one gate run does at once; GATE_JOBS=1 runs them one after another, in order."""
    return _count('GATE_JOBS', 4)


# --- headroom ---------------------------------------------------------------------------------------------------
# On 30 November 2026 the machine stopped while heavy runs went on: its memory was full, the swap files had taken
# the free disk, and the load average showed neither. So a run looks at both before it takes a slot. Free disk is
# the early sign (swap grows into it); swap in use is read where the system tells it (`sysctl vm.swapusage`, macOS)
# and is not judged where it does not.

def _number(variable: str, default: float) -> float:
    try:
        return float(os.environ.get(variable, default))
    except ValueError:
        return default


def headroom() -> dict:
    """What the machine has left, read now: free disk on the repository's volume and swap in use, in GiB; None for
    one that cannot be read."""
    try:
        free = round(shutil.disk_usage(ROOT).free / 2**30, 1)
    except OSError:
        free = None
    swap = None
    try:
        said = subprocess.run(['sysctl', '-n', 'vm.swapusage'], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              text=True, timeout=10).stdout
        found = re.search(r'used = ([0-9.]+)([MG])', said)
        if found:
            swap = round(float(found.group(1)) / (1024 if found.group(2) == 'M' else 1), 1)
    except (OSError, subprocess.SubprocessError):
        pass
    return {'free_disk_gb': free, 'swap_used_gb': swap}


def short_of(room: dict | None = None) -> list[str]:
    """Why a heavy run should not start now, or [] where it may."""
    if os.environ.get('GATE_HEADROOM', '').strip().lower() == 'off':
        return []
    room = headroom() if room is None else room
    out = []
    least, most = _number('GATE_MIN_FREE_DISK_GB', 10.0), _number('GATE_MAX_SWAP_GB', 24.0)
    if room.get('free_disk_gb') is not None and room['free_disk_gb'] < least:
        out.append(f'free disk {room["free_disk_gb"]} GiB is under {least:g}')
    if room.get('swap_used_gb') is not None and room['swap_used_gb'] > most:
        out.append(f'swap in use {room["swap_used_gb"]} GiB is over {most:g}')
    return out


def await_headroom(label: str, wait: float):
    """Wait while the machine is short of headroom, saying so once a minute, and refuse the run if it still is after
    GATE_HEADROOM_WAIT seconds: a heavy run started then makes the shortage worse for every session."""
    limit = _number('GATE_HEADROOM_WAIT', 900.0)
    start, said = time.monotonic(), None
    while True:
        short = short_of()
        if not short:
            return
        waited = time.monotonic() - start
        if waited >= limit:
            raise ValueError(f'no headroom for {label}: {"; ".join(short)}. Stop heavy runs and free memory or disk '
                             '(memory_pressure, sysctl vm.swapusage, df -h), or set GATE_HEADROOM=off to run anyway')
        if said is None or waited - said >= 60:
            print(f'gate: waiting for headroom for {label}: {"; ".join(short)} (gate.py status)', file=sys.stderr, flush=True)
            said = waited
        time.sleep(min(max(wait, 0.01), max(limit - waited, 0.01)))


def holders() -> list[dict]:
    """What holds each slot now, of either kind. A lock whose holder died is free: the kernel releases it."""
    d = state_dir() / 'slots'
    out = []
    for p in sorted(q for prefix, _, _ in SLOTS.values() for q in d.glob(f'{prefix}-*.lock')) if d.is_dir() else []:
        with p.open('a+') as stream:
            try:
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                fcntl.flock(stream, fcntl.LOCK_UN)
            except BlockingIOError:
                stream.seek(0)
                try:
                    out.append(json.loads(stream.read() or '{}'))
                except ValueError:
                    out.append({'slot': p.name})
    return out


@contextmanager
def slot(label: str, wait=None, kind='run'):
    """One of the slots of a kind, held while the body runs; a run identical to one held now (same tree, same
    command) is refused rather than started twice. A taker that finds none free looks again every `wait` seconds:
    ten for a run, two for a check, which ends sooner. It first waits for the machine's headroom (`await_headroom`)."""
    d = state_dir() / 'slots'
    d.mkdir(exist_ok=True)
    wait = (10.0 if kind == 'run' else 2.0) if wait is None else wait
    await_headroom(label, wait)
    prefix, count = SLOTS[kind][0], slot_count(kind)
    me = {'pid': os.getpid(), 'run': label, 'kind': kind, 'root': str(ROOT), 'tree': tree()}
    waited, said = 0.0, -60.0
    while True:
        meta = (d / 'claim.lock').open('a+')
        fcntl.flock(meta, fcntl.LOCK_EX)  # the twin check and the taking of a slot as one step
        twin = next((h for h in holders() if h.get('run') == label and h.get('tree') == me['tree']), None)
        if twin:
            meta.close()
            raise ValueError(f'the same run is already in a slot (pid {twin.get("pid")}, {twin.get("root")}); '
                             'wait for it rather than starting a second copy')
        taken = None
        for i in range(count):
            stream = (d / f'{prefix}-{i}.lock').open('a+')
            try:
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                stream.close()
                continue
            stream.seek(0)
            stream.truncate()
            stream.write(json.dumps({**me, 'since': _dt.datetime.now(_dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ')}))
            stream.flush()
            taken = (i, stream)
            break
        meta.close()
        if taken:
            i, stream = taken
            try:
                yield i
            finally:
                stream.seek(0)
                stream.truncate()
                fcntl.flock(stream, fcntl.LOCK_UN)
                stream.close()
            return
        if waited - said >= 60:
            print(f'gate: waiting for a slot for {label} ({count} held: gate.py status)', file=sys.stderr, flush=True)
            said = waited
        time.sleep(wait)
        waited += wait


def hold(command: list[str]) -> int:
    with slot(' '.join(command)):
        return subprocess.run(command, cwd=ROOT).returncode


# --- the checks the gate itself runs ---------------------------------------------------------------------------

def queue_line(text: str) -> str:
    return next((l[len('- **Queue:**'):].strip() for l in text.splitlines() if l.startswith('- **Queue:**')), '')


def clauses(line: str) -> list[str]:
    """The Queue line cut at '.' or ';' outside brackets: a head clause is its first."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(line):
        depth += ch in '([' and 1 or ch in ')]' and -1 or 0
        if depth <= 0 and ch in '.;' and (i + 1 == len(line) or line[i + 1] == ' '):
            out.append(line[start:i + 1].strip())
            start = i + 1
            depth = 0
    if line[start:].strip():
        out.append(line[start:].strip())
    return out


ORDER = 'Then, in the coordinator'
HEAD_CLAUSE = re.compile(r'\blanding (?:run )?now\b|\b(?:at|holds) the head of the queue \(')  # how head clauses have been worded


def clause_key(clause: str) -> str:
    """A clause as compared: its closing '.' or ';' set aside, which changes as clauses move along the line, and its
    spaces collapsed."""
    return ' '.join(clause.rstrip('.;').split())


def item_of(clause: str) -> str:
    """The item a clause is about: its first word, a possessive set aside ("OU3d's landing run now" is OU3d's)."""
    word = clause.split(' ', 1)[0]
    return word[:-2] if word.endswith("'s") else word


def board_check(base='main', shrink=0.8) -> dict:
    """The board after the change against the board at the base: it has its sections and one Queue line; the
    Queue line keeps every clause but the head clause (a landed clause replaces only the head clause); it is not
    a fifth shorter (landed rows that move to history are a few kilobytes each). GATE_BOARD_REWRITE='reason'
    accepts a deliberate rewrite, and the reason is printed with the pass."""
    old = git('show', f'{base_commit(base)}:{BOARD}', check=False)
    new = (ROOT / BOARD).read_text()
    errors = []
    for heading in ('## Rules', '## Now', '## Open claims', '## Landing queue', '## Decisions pending Ren'):
        if heading not in new:
            errors.append(f'the board has lost its section "{heading}"')
    if sum(l.startswith('- **Queue:**') for l in new.splitlines()) != 1:
        errors.append('the board must have exactly one Queue line')
    a, bl = clauses(queue_line(old)), clauses(queue_line(new))
    b = {clause_key(c) for c in bl}
    promoted = {item_of(c) for c in bl if HEAD_CLAUSE.search(c)}
    # A head clause (one per landing of a train, wherever the rule of its day put it) is replaced by its landed clause,
    # and a waiting clause ("RAE behind GT and AA") by its item's head clause;
    # the closing order ("Then, in the coordinator's order …") is the coordinator's to rewrite. Every other clause
    # stays, whole: clauses are compared with clauses, so one recurring inside another is still missed when it goes.
    end = next((i for i, c in enumerate(a) if c.startswith(ORDER)), len(a))
    lost = [c for c in a[:end] if clause_key(c) not in b and not HEAD_CLAUSE.search(c) and item_of(c) not in promoted]
    if lost:
        errors.append(f'the Queue line lost {len(lost)} clause(s) besides the head clause, {sum(map(len, lost))} '
                      f'characters, beginning: {lost[0][:160]!r}')
    if old and len(new) < shrink * len(old):
        errors.append(f'the board shrank from {len(old)} to {len(new)} characters')
    rewrite = os.environ.get('GATE_BOARD_REWRITE', '').strip()
    held = []
    first = clauses(queue_line(old))[:1]
    if first and HEAD_CLAUSE.search(first[0]) and changes(base_commit(base), 'HEAD') == [('M', BOARD)]:
        held.append('a clause holds the head; a board-only commit waits for a gap')
    return {'errors': held + ([] if rewrite else errors), 'accepted_rewrite': rewrite or None, 'would_fail': errors if rewrite else []}


FREEZE_RECORDS = ('experiments/**/*FROZEN*.sha256', 'experiments/**/*.json', 'experiments/**/*FROZEN-AT')
SHA = re.compile(r'[0-9a-f]{64}')
FREEZE_JSON = re.compile(r'(?i)freeze[^/]*\.json$')  # FREEZE.json, DISPATCH-FREEZE.json, protocol-freeze.json


def show(rev: str, path: str) -> str | None:
    out = subprocess.run(['git', 'show', f'{rev}:{path}'], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return out.stdout.decode(errors='replace') if out.returncode == 0 else None


def entries_of(path: str, text: str) -> list[tuple[str, str]]:
    """A manifest's (path, sha256) entries: FROZEN.sha256 lines, or a freeze JSON's `files`, `sources` or
    `source_sha256`, each a list of {path, sha256} or a mapping of path to sha256 (or to {sha256}). A JSON whose hashes
    name no path yields none and is listed as unverified."""
    if path.endswith('.sha256'):
        return [(parts[1].strip().lstrip('*'), parts[0]) for parts in (line.split(None, 1) for line in text.splitlines() if line.strip())
                if len(parts) == 2]
    try:
        data = json.loads(text)
    except ValueError:
        return []
    out = []
    for files in (data.get(k) for k in ('files', 'sources', 'source_sha256', 'source_hashes', 'script_hashes')) if isinstance(data, dict) else ():
        if isinstance(files, dict):
            out += [(k, v if isinstance(v, str) else v.get('sha256')) for k, v in files.items()
                    if (isinstance(v, str) and SHA.fullmatch(v)) or (isinstance(v, dict) and isinstance(v.get('sha256'), str))]
        elif isinstance(files, list):
            out += [(f['path'], f['sha256']) for f in files
                    if isinstance(f, dict) and isinstance(f.get('path'), str) and isinstance(f.get('sha256'), str)]
    return out


@lru_cache(maxsize=8)
def manifests(rev='HEAD') -> dict:
    """Each freeze manifest at `rev` (a *FROZEN*.sha256, or a .json whose name contains 'freeze' in any case) and its
    (path, sha256) entries; an entry's path is repository-relative, or relative to the manifest's folder when the tree
    has no such repository path."""
    files = set(files_at(rev))
    out = {}
    for m in tracked(FREEZE_RECORDS[0], rev) + [p for p in tracked(FREEZE_RECORDS[1], rev) if FREEZE_JSON.search(p)]:
        if paths.role(m) != 'live':
            continue  # a record inside a run folder or history is evidence of that run, not a freeze on the live tree
        folder = m.rsplit('/', 1)[0]
        out[m] = [(e if e in files or f'{folder}/{e}' not in files else f'{folder}/{e}', sha)
                  for e, sha in entries_of(m, show(rev, m) or '')]
    return out


@lru_cache(maxsize=8)
def pins(rev='HEAD') -> dict:
    """Each pin at `rev` (FROZEN-AT, round2-FROZEN-AT, ...), with the experiment it froze (experiments/<name>)."""
    return {p: '/'.join(p.split('/')[:2]) for p in tracked(FREEZE_RECORDS[2], rev) if paths.role(p) == 'live'}


def pinned_commits(text: str) -> tuple[list[str], list[str]]:
    """The commits a pin names (it may name several, one per round), and the tokens that name none."""
    found, bad = [], []
    for token in dict.fromkeys(re.findall(r'\b[0-9a-f]{7,40}\b', text)):
        commit = git('rev-parse', '--verify', '-q', token + '^{commit}', check=False).strip()
        (found if commit else bad).append(commit or token)
    return found, bad


def salvaged(commit: str) -> bool:
    """Whether a commit is kept under refs/salvage/ (a pre-rebase original a pin names beside the rebased one)."""
    return bool(git('for-each-ref', '--contains', commit, '--format=%(refname)', 'refs/salvage/', check=False).strip())


LINK_TARGET = re.compile(r'\]\([^)\s]*\)')


def link_only(path: str, sha: str) -> bool:
    """Whether a frozen Markdown file differs from its frozen bytes only in link targets, as the repository's moves
    rewrite them: the frozen version is found in HEAD's history by its sha256 (registry.reviewed_version) and the two
    are compared with every `](…)` target set aside. Any other difference is a content change."""
    if not path.endswith('.md'):
        return False
    from tools.research import registry
    try:
        frozen = registry.reviewed_version(path, sha)
    except (OSError, ValueError, subprocess.CalledProcessError):
        return False
    if frozen is None:
        return False
    strip = lambda text: LINK_TARGET.sub('](…)', text)
    return strip(frozen) == strip((ROOT / path).read_text(errors='replace'))


def pinned_parent(manifest: str) -> str | None:
    """The commit a freeze JSON binds its sources to (`parent_commit`, `accepted_parent_commit`), if it names one."""
    try:
        data = json.loads(show('HEAD', manifest) or '{}')
    except ValueError:
        return None
    for k in ('parent_commit', 'accepted_parent_commit'):
        if isinstance(data, dict) and isinstance(data.get(k), str):
            commit = git('rev-parse', '--verify', '-q', data[k] + '^{commit}', check=False).strip()
            if commit:
                return commit
    return None


def sha_at(rev: str, path: str) -> str | None:
    out = subprocess.run(['git', 'show', f'{rev}:{path}'], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return hashlib.sha256(out.stdout).hexdigest() if out.returncode == 0 else None


def ever_frozen(path: str, sha: str) -> bool:
    """Whether the file was ever committed at the bytes its record names (HEAD's history, its former paths included)."""
    from tools.research import registry
    try:
        return registry.reviewed_version(path, sha) is not None
    except (OSError, ValueError, subprocess.CalledProcessError):
        return True  # unknown: judged as an ordinary change


REBASED = re.compile(r'(?:on main, rebased,|rebased onto main as)\s+([0-9a-f]{7,40})')


def acknowledged() -> set:
    """The paths GATE_FROZEN_ACK names: entries separated by ';' or new lines, each 'path' or 'path: reason'."""
    raw = os.environ.get('GATE_FROZEN_ACK', '')
    return {e.split(':', 1)[0].strip() for e in re.split(r'[;\n]', raw) if e.strip()}


def frozen_check(base='main', everything=False) -> dict:
    """Every freeze, read from its own files, judged by what this landing does to it. The landing fails if it deletes
    or edits a freeze record (a manifest or a pin); if it changes a file a manifest lists, or a file a pin's experiment
    held at a pinned commit, unless GATE_FROZEN_ACK names that file with the reason; if a manifest it touches has an
    entry that is not the bytes it names; or if it changes a folder whose freeze the check cannot read. What already
    stands on main (an entry whose bytes moved on long after its experiment ran, a pin naming no commit in main's
    history) is listed for its owner and never fails: a landing cannot cause it, and history is not undone by a gate.
    With `everything` (the full set) the standing list is given whole, with each pinned file changed since its pin."""
    errors, standing, unverified, links, moved, never = [], [], [], [], [], []
    start = base_commit(base)
    changed = changes(start, 'HEAD')
    touched = {p for _, p in changed}
    modified = {p for s, p in changed if s != 'A'}
    ack = acknowledged()
    disk_sha: dict[str, str | None] = {}
    git_sha_cache: dict[tuple[str, str], str | None] = {}
    anc_cache: dict[str, bool] = {}
    salvage_cache: dict[str, bool] = {}

    def disk_sha_of(path: str) -> str | None:
        if path not in disk_sha:
            f = ROOT / path
            disk_sha[path] = hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None
        return disk_sha[path]

    def git_sha_of(rev: str, path: str) -> str | None:
        key_pair = (rev, path)
        if key_pair not in git_sha_cache:
            git_sha_cache[key_pair] = sha_at(rev, path)
        return git_sha_cache[key_pair]

    def anc_of(commit: str) -> bool:
        if commit not in anc_cache:
            anc_cache[commit] = is_ancestor(commit)
        return anc_cache[commit]

    def salvage_of(commit: str) -> bool:
        if commit not in salvage_cache:
            salvage_cache[commit] = salvaged(commit)
        return salvage_cache[commit]

    before, now = manifests(start), manifests()
    for m in before:
        if m not in now and m not in ack:
            errors.append(f'{m}: a freeze manifest was deleted')
        elif m in now and before[m] != now[m] and m not in ack:
            errors.append(f'{m}: a freeze manifest was edited; name it in GATE_FROZEN_ACK with the reason if that is meant')
    unverified += [f'{p}: named like a freeze record, read by no rule' for p in files_at()
                   if p.startswith('experiments/') and paths.role(p) == 'live' and re.search(r'(?i)froze|freeze', p.rsplit('/', 1)[-1])
                   and p not in now and p not in pins() and not p.endswith(('.md', '.py'))][:40]
    for m, entries in now.items():
        if not entries:
            unverified.append(f'{m}: no entries read')
            if any(p.startswith(m.rsplit('/', 1)[0] + '/') for p in touched) and m not in ack:
                errors.append(f'{m}: a freeze the check cannot read, in a folder this landing changes; read it and name it '
                              'in GATE_FROZEN_ACK with the reason')
        mine = m in touched or any(p in touched for p, _ in entries)
        parent = pinned_parent(m)
        for p, sha in entries:
            cur = disk_sha_of(p)
            parent_sha = git_sha_of(parent, p) if parent else None
            if parent and parent_sha is not None:
                # a record bound to a parent commit: its sources are judged there, and may move on after it; one written
                # after the parent to its frozen bytes, or differing from them in link targets only, holds too
                if parent_sha == sha:
                    if cur != sha:
                        moved.append(f'{m}: {p} moved on since its pinned parent {parent[:9]}')
                elif cur == sha:
                    pass
                elif link_only(p, sha):
                    links.append(f'{m}: {p} differs from its frozen bytes in link targets only')
                else:
                    (errors if mine and p not in ack else standing).append(f'{m}: {p} is at its frozen bytes neither at its pinned parent {parent[:9]} nor now')
                continue
            if cur is not None and cur != sha and link_only(p, sha):
                links.append(f'{m}: {p} differs from its frozen bytes in link targets only')
                continue  # a move rewrote its links; its content is the frozen content
            if cur is not None and cur != sha and p not in modified and not ever_frozen(p, sha):
                never.append(f'{m}: {p} was never at its frozen bytes in history (the record states a state before its first commit)')
                continue
            if p in modified and p not in ack and m not in touched:
                errors.append(f'{m}: this landing changes {p}, which it froze; if that is meant, name it in GATE_FROZEN_ACK with the reason')
                continue
            problem = (f'{m}: {p} is missing' if cur is None else
                       f'{m}: {p} is not the bytes frozen' if cur != sha else None)
            if problem:
                (errors if mine and p not in ack else standing).append(problem)
    for pin in pins(start):
        if pin not in pins() and pin not in ack:
            errors.append(f'{pin}: a pin was deleted')
    for pin, folder in pins().items():
        mine = pin in touched  # a pin this landing adds is judged as this landing's
        commits, bad = pinned_commits((ROOT / pin).read_text(errors='replace'))
        if not commits:
            (errors if mine else standing).append(f'{pin}: names no commit')
            continue
        if not any(anc_of(c) for c in commits):  # a pin may name a pre-rebase or salvage commit beside the one on main
            (errors if mine else standing).append(f'{pin}: names no commit in HEAD\'s history')
        for x in REBASED.findall((ROOT / pin).read_text(errors='replace')):
            c = git('rev-parse', '--verify', '-q', x + '^{commit}', check=False).strip()
            if not c or not anc_of(c):
                (errors if mine else standing).append(f'{pin}: its rebased commit {x} is not in HEAD\'s history')
        for c in commits:
            if not anc_of(c) and not salvage_of(c):
                (errors if mine else standing).append(f'{pin}: {c[:9]} is neither in HEAD\'s history nor kept under refs/salvage/')
        if any(p == pin for s, p in changed if s != 'A'):
            errors.append(f'{pin}: a pin is committed once and never changed')
        held = set().union(*(set(git('ls-tree', '-r', '--name-only', '-z', c, '--', folder).split('\0')) - {''} for c in commits))
        for s, p in changed:
            if p in held and p != pin and p not in ack:
                errors.append(f'{pin}: changes {p}, which {folder} held at a pinned commit; if it is not frozen, '
                              'name it in GATE_FROZEN_ACK with the reason')
        if everything:
            since = {p for c in commits if anc_of(c) for _, p in changes(c, 'HEAD')} & held - {pin} - ack
            standing += [f'{pin}: {p} changed on main since its pin' for p in sorted(since)]
    by_record = {}
    for s in standing:
        by_record[s.split(':', 1)[0]] = by_record.get(s.split(':', 1)[0], 0) + 1
    return {'errors': errors, 'standing': standing if everything else sorted(f'{k}: {n}' for k, n in by_record.items()),
            'link_only': links, 'moved_on_since_parent': moved, 'never_at_frozen_bytes': never,
            'unverified': unverified, 'acknowledged': sorted(ack) or None}


def receipt_check(base='main') -> dict:
    """The package's receipts. The core's (becoming-verification.json) passed and binds the current bytes of every
    module it lists, so the core run ran on this Lean; a module under Becoming/ no receipt lists fails too. Other
    checkers' receipts (fallible-inquiry-verification.json and active periphery-manifest.json receipts) fail where a
    landing leaves their own source mismatched (or changes it unchecked); where only core imports moved on, they are
    listed under area_checks_to_rerun."""
    errors, rerun, listed, seen = [], [], set(), {}
    touched = {p for _, p in changes(base_commit(base), 'HEAD')}
    core = BECOMING + '/becoming-verification.json'
    receipts = sorted(str(r.relative_to(ROOT)) for r in (ROOT / BECOMING).glob('*-verification.json'))
    manifest_own = {}
    manifest_entries = {}
    manifest_file = ROOT / LEAN / 'periphery-manifest.json'
    if manifest_file.is_file():
        for entry in (json.loads(manifest_file.read_text()).get('modules') or []):
            r_rel = f'{LEAN}/{entry["receipt"]}'
            manifest_own[r_rel] = f'{LEAN}/{entry["source"]}'
            manifest_entries[r_rel] = entry
            if r_rel not in receipts:
                receipts.append(r_rel)
    core_sources = set((json.loads((ROOT / core).read_text()).get('source_paths') or {}).values()) if (ROOT / core).is_file() else set()
    for r in receipts:
        rf = ROOT / r
        if not rf.is_file():
            errors.append(f'{r}: missing active receipt')
            continue
        v = json.loads(rf.read_text())
        if r in manifest_entries:
            from tools.research.lean_receipts import normalize_sources
            entry = manifest_entries[r]
            try:
                v = normalize_sources(v, entry['module'], entry['source'])
            except ValueError as exc:
                errors.append(f'{r}: {exc}')
        seen[r.rsplit('/', 1)[-1]] = v.get('utc')
        (errors if r == core else rerun).extend([f'{r}: its status is {v.get("status")!r}'] if v.get('status') != 'passed' else [])
        own = manifest_own.get(r)
        for name, rel in (v.get('source_paths') or {}).items():
            path, f = f'{LEAN}/{rel}', ROOT / LEAN / rel
            listed.add(path)
            if f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest() == (v.get('source_sha256') or {}).get(name):
                continue
            problem = f'{r}: {path} is {"missing" if not f.is_file() else "not the bytes its checker ran on"}'
            if r == core or ((path in touched or (own and path == own)) and rel not in core_sources):
                errors.append(problem + ('; run the core run and commit its receipt' if r == core else '; run its checker'))
            else:
                rerun.append(problem)
        if own and own not in (f'{LEAN}/{rel}' for rel in (v.get('source_paths') or {}).values()):
            errors.append(f'{r}: own source {own} is missing from source_paths')
    errors += [f'{p}: a module under Becoming/ that no receipt lists' for p in tracked(BECOMING + '/Becoming/**/*.lean') if p not in listed]
    return {'errors': errors, 'area_checks_to_rerun': sorted({x.split(':', 1)[0] for x in rerun}),
            'stale': len(rerun), 'receipts': seen}


RUN_PROOF_USES = (f'run python3 -B {PROOF_USES_TOOL} after the core run and before the render, and commit the files '
                  'it changes with the pages')
# The first words of a failure of the proof-uses check, which tell its three kinds apart.
PROOF_USES_BEHIND = 'the print is behind the Lean'   # the landing left out the step: run the tool
PROOF_USES_DAMAGED = 'the print files are damaged'   # files of the print missing or cut: run the tool
PROOF_USES_FAILED = 'the tool failed'                # importing or calling the tool raised, or it answered no mapping
PROOF_USES_ESCAPE = ('GATE_PROOF_USES with a stated reason lets the landing through on a day the tool is wrong; the '
                     'reason goes into the landed clause, and the pages will then say the print is behind')


def proof_uses_status():
    """The status function of tools/research/proof_uses.py, imported only when the check runs (so the gate loads
    without it), or None when that module or its function is absent. Any other error of the import is raised: a
    tool that does not import is not an absent tool."""
    try:
        module = importlib.import_module('tools.research.proof_uses')
    except ModuleNotFoundError as exc:
        if exc.name in ('tools.research.proof_uses', None):
            return None
        raise
    return getattr(module, 'status', None)


def proof_uses_check(base='main') -> dict:
    """The print of the uses between proofs against the core receipt. AI-written (Claude Opus, for board row DJ),
    22 November 2026; mended by its review the same day (Claude Fable).

    It runs no Lean and reads no Lean source: proof_uses.status(root) compares the print's index with the core
    receipt, the printer and the format, and the check fails unless that says bound and names no damaged file.
    Where no index exists in the tree, none existed at the base and nothing else lies under the print's
    directory, there is no print yet and the check passes saying so; an index this landing deletes, or files of
    a print without their index, fail.

    The first words of a failure tell which kind it is: PROOF_USES_BEHIND (the index does not bind: the landing left
    out the step) and PROOF_USES_DAMAGED (files missing or cut), each with the command to run; PROOF_USES_FAILED
    (the tool is absent, does not import, raised, or answered something that is not a mapping with "bound"),
    with the exception and how the escape is used. GATE_PROOF_USES='reason' lets any of these pass: the reason,
    what would have failed and the modules behind are in its output. An empty value does nothing, and a reason
    given when nothing failed is not reported as accepted."""
    index = f'{PROOF_USES}/INDEX.json'
    folder = ROOT / PROOF_USES
    others = sorted(str(p.relative_to(ROOT)) for p in folder.rglob('*') if p.is_file()) if folder.is_dir() else []
    had = index in files_at(base_commit(base))
    errors, problems, behind, damage, bound, kind, note = [], [], [], [], None, None, None
    told = lambda value: [str(x) for x in value] if isinstance(value, (list, tuple)) else ([] if value is None else [str(value)])
    if not (ROOT / index).is_file():
        if not had and not others:
            kind = 'no index'
            note = f'no print of the uses between proofs exists yet ({index} is absent) and this landing adds none; nothing to compare'
        else:
            kind = 'damaged'
            errors.append(f'{PROOF_USES_DAMAGED}: {index} is missing'
                          + ('; this landing deletes it' if had else f', beside {len(others)} file(s) of a print') + '; ' + RUN_PROOF_USES)
    else:
        try:
            status = proof_uses_status()
        except Exception as exc:  # a tool that does not import (the printer is text inside it) is the day the escape is for
            status, kind = False, 'tool failed'
            errors.append(f'{PROOF_USES_FAILED}: {PROOF_USES_TOOL} does not import: {exc!r}; {PROOF_USES_ESCAPE}')
        if status is None:
            kind = 'tool failed'
            errors.append(f'{PROOF_USES_FAILED}: {PROOF_USES_TOOL} or its status() is absent, so the print cannot be compared '
                          f'with the core receipt; {PROOF_USES_ESCAPE}')
        elif status is not False:
            try:
                found = status(ROOT)
                if not isinstance(found, dict) or 'bound' not in found:
                    raise TypeError(f'status() returned {type(found).__name__}, not a mapping with "bound"')
                bound = found['bound'] is True
                problems, damage = told(found.get('problems')), told(found.get('damage'))
                behind = sorted(told(found.get('modules_behind')))
                kind = found.get('kind')
                if kind not in (None, 'bound', 'not bound', 'damaged'):  # "no index" too: the index is there
                    raise ValueError(f'status() gave the kind {kind!r} of a print whose index is at {index}')
            except Exception as exc:  # a malformed index or receipt, or an answer that cannot be read
                bound, kind = None, 'tool failed'
                errors.append(f'{PROOF_USES_FAILED}: {PROOF_USES_TOOL} status() failed: {exc!r}; {PROOF_USES_ESCAPE}')
            else:
                if bound and not damage and kind in (None, 'bound'):
                    kind = 'bound'
                else:  # the tool's own word for the kind where it gives one, else what bound and damage say
                    kind = kind if kind in ('not bound', 'damaged') else ('damaged' if bound else 'not bound')
                    errors.append(f'{PROOF_USES_BEHIND if kind == "not bound" else PROOF_USES_DAMAGED}: {RUN_PROOF_USES}')
                    errors.append(f'if the tool itself refuses or fails on that run: {PROOF_USES_ESCAPE}')
                    if not bound:
                        errors.append(f'the index does not bind the core receipt; behind for {len(behind)} module(s)'
                                      + (f': {", ".join(behind)}' if behind else ''))
                    errors += problems
                    errors += [f"the print's files: {d}" for d in damage]
    reason = os.environ.get('GATE_PROOF_USES', '').strip()
    escaped = bool(reason and errors)
    return {'errors': [] if escaped else errors, 'accepted_reason': reason if escaped else None,
            'would_fail': errors if escaped else [], 'kind': kind, 'bound': bound, 'modules_behind': behind,
            'problems': problems, 'damage': damage, 'note': note}


# --- run ---------------------------------------------------------------------------------------------------------

def run(base='main', full=False, fresh=False, only=None, checks=CHECKS, train=(), keep_passes=True) -> tuple[int, dict]:
    if shared_checkout() and not os.environ.get('GATE_IN_SHARED_CHECKOUT'):
        return 1, {'errors': ['run the gate in a clean worktree of the merged commit, never the shared checkout']}
    unclean = dirty()
    if unclean and keep_passes:
        return 1, {'errors': ['the tree has uncommitted or untracked files; commit them or move them aside, so a pass '
                              'belongs to one tree'] + unclean[:20]}
    from tools.research import artifacts_policy
    art_res = artifacts_policy.check_range(ROOT, f'{base}..HEAD', grandfather_ref=base)
    if not art_res['ok']:
        return 1, {'errors': [f"artifact admission policy rejected {art_res['violation_count']} introduced object(s) in {base}..HEAD"],
                   'artifacts': art_res}
    planned = plan(base, checks, train)
    if planned['stale_rules']:
        return 1, {'errors': ['a rule names what the tree lacks; fix the rule (GATE.md §3.1)'] + planned['stale_rules']}
    chosen = planned['selected'] if not full else {c.name: {'paths': ['(full)']} for c in checks}
    if only:
        chosen = {n: v for n, v in chosen.items() if n in only}
    results, failed, todo = {}, [], []
    logs = state_dir() / 'logs'
    logs.mkdir(exist_ok=True)
    for c in checks:
        if c.name not in chosen:
            continue
        command = [
            *c.command,
            *(('--base', base) if (c.name in ('board', 'frozen', 'receipt', 'proof-uses')
                                   or (not full and c.name in ('secrets', 'links') and 'tools/research/research.py' in c.command)) else ()),
            *(('--all',) if full and c.name == 'frozen' else ()),
        ]
        env = environment(c, command)
        prior = None if fresh else reusable(c, env, across=not full)
        if prior:
            results[c.name] = {'status': 'reused', 'from': prior.get('reused_across') or prior['tree'][:12], 'utc': prior['utc']}
            continue
        results[c.name] = None  # its place, in the checks' order
        todo.append((c, command, env))
    began = tree()

    def once(c: Check, command: list, log: Path) -> dict:
        """One run of a check, its output in its log: the exit, the seconds it ran (a wait for a slot aside) and the
        tree and commit it began on."""
        ran_on = (tree(), git('rev-parse', 'HEAD').strip())

        def execute():
            start = time.monotonic()
            with log.open('w') as out:
                code = subprocess.run(['nice', '-n', '10', *command], cwd=ROOT, stdout=out, stderr=subprocess.STDOUT).returncode
            return code, time.monotonic() - start
        if c.heavy:
            with slot(c.name, kind='check'):
                code, seconds = execute()
        else:
            code, seconds = execute()
        return {'exit': code, 'seconds': round(seconds, 1), 'ran_on': ran_on}

    def log_of(c: Check) -> Path:
        return logs / f'{c.name}-{began[:12]}.log'

    # Independent checks run at the same time: each reads the tree and writes only its own log. One that fails
    # beside others is run again alone before it counts, since load or another check's passing files can redden it;
    # what it did the first time stays in the result and in a log of its own.
    jobs = min(jobs_count(), len(todo))
    ran, refused = {}, None
    if jobs > 1:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = {c.name: pool.submit(once, c, command, log_of(c)) for c, command, _ in todo}
        for name, future in futures.items():
            try:
                ran[name] = future.result()
            except ValueError as exc:  # a twin of a held run: said once the others have ended
                refused = refused or exc
        if refused:
            raise refused
    for c, command, env in todo:
        log = log_of(c)
        first = None
        if jobs > 1 and ran[c.name]['exit'] != 0:
            first = {'exit': ran[c.name]['exit'], 'seconds': ran[c.name]['seconds'], 'log': str(log.with_suffix('.first.log'))}
            os.replace(log, first['log'])
            ran[c.name] = once(c, command, log)
        elif jobs <= 1:
            ran[c.name] = once(c, command, log)
        code, seconds, ran_on = ran[c.name]['exit'], ran[c.name]['seconds'], ran[c.name]['ran_on']
        results[c.name] = {'status': 'passed' if code == 0 else 'failed', 'exit': code, 'seconds': seconds,
                           'log': str(log), 'reached_by': chosen[c.name].get('paths'), 'landings': chosen[c.name].get('landings')}
        if first:
            results[c.name]['beside_others'] = first
        if c.name == 'proof-uses' and code == 0:
            # A pass by the escape says its reason in the run's summary, beside the check's log, and is not kept: each
            # run of a landing let through runs the check and says so itself.
            try:
                results[c.name]['accepted_reason'] = json.loads(log.read_text()).get('accepted_reason')
            except (OSError, ValueError, AttributeError):  # the log is not the check's JSON alone: a set escape counts as used
                results[c.name]['accepted_reason'] = env.get('escape')
        if code == 0 and keep_passes and not results[c.name].get('accepted_reason') and not dirty():
            keep(c, env, seconds, ran_on)
        if code != 0:
            failed.append(c.name)
    alone = [name for name, r in results.items() if r.get('beside_others') and r['status'] == 'passed']
    note = ('A red under load: rerun that check alone (--only NAME) before calling it a failure. '
            'In a train, the landings listed under a failing check are the ones whose change reaches it.')
    return (1 if failed else 0), {'tree': tree()[:12], 'base': base, 'full': full, 'jobs': jobs, 'results': results, 'failed': failed,
                                  'passed_alone_after_a_red_beside_others': alone,
                                  'before_the_gate': planned['before_the_gate'], 'note': note if failed else None}


# --- restatements --------------------------------------------------------------------------------------------------

ANCHOR = re.compile(r'<a id="(r-[^"]+)"></a>')
STUDIES = ('_process/research/',)
SAID = ('title', 'statement', 'laws', 'hypotheses', 'does_not_show', 'counterexamples', 'standard_boundaries', 'status', 'kind')


def said(rev: str, path: str) -> dict:
    """The fields of a record that a page restating it repeats."""
    try:
        data = json.loads(git('show', f'{rev}:{path}'))
    except (subprocess.CalledProcessError, ValueError):
        return {}
    return {k: data.get(k) for k in SAID} if isinstance(data, dict) else {}


ANY_ANCHOR = re.compile(r'<a id="[^"]+"></a>')


def bare_anchor(line: str) -> bool:
    return bool(ANY_ANCHOR.search(line)) and not ANY_ANCHOR.sub('', line).strip()


LAWS = ('laws', 'statements_at_model', 'boundary')


def laws_changed(start: str, changed) -> bool:
    """Whether a record's laws, its statements at the model or its boundary changed: what the shared-laws data reads
    of records (RESULT-WORKFLOW, "Shared laws under each law")."""
    def of(rev, p):
        text = show(rev, p)
        try:
            data = json.loads(text) if text else {}
        except ValueError:
            return None
        return {k: data.get(k) for k in LAWS} if isinstance(data, dict) else None
    return any(of(start, p) != of('HEAD', p) for s, p in changed
               if p.startswith('theories/becoming/results/records/') and p.endswith('.json'))


def blocks(lines: list[str]) -> list[tuple[set, int, int]]:
    """The home sections of a page, numbered from 1: a table row carrying `r-<id>` anchors is the home of those
    records; otherwise an anchor's block runs from it to the next anchor of any kind or heading. Anchors on bare lines
    stacked together, or over the heading they name, share one block, as do several anchors on one line."""
    out, current, first, previous = [], set(), 0, ''

    def close(last):
        nonlocal current
        if current:
            out.append((current, first, last))
            current = set()
    for n, line in enumerate(lines, 1):
        ids = set(ANCHOR.findall(line))
        if line.lstrip().startswith('|'):
            if ids:
                out.append((ids, n, n))
        else:
            if (ANY_ANCHOR.search(line) or line.startswith('#')) and not bare_anchor(previous):
                close(n - 1)
            if ids:
                if not current:
                    first = n
                current |= ids
        if line.strip():
            previous = line
    close(len(lines))
    return out


def restated(base='main') -> dict:
    """Live pages that restate what the change rewrote: for each home section (an `r-<id>` anchor's block) with a
    changed line, and each record whose said fields changed, the other live Markdown lines that link it, read at HEAD.
    Studies record past work and are left out, and so is the home section itself. A report for a reader other than the
    author, never a failure."""
    start = base_commit(base)
    touched, own = set(), {}
    for status, p in changes(start, 'HEAD'):
        if status == 'D':
            continue
        if p.startswith('theories/becoming/results/records/') and p.endswith('.json'):
            if status == 'A' or said(start, p) != said('HEAD', p):  # a re-point changes no field a page restates
                touched.add('r-' + Path(p).stem)
        elif p.endswith('.md') and paths.role(p) == 'live':
            lines = (show('HEAD', p) or '').splitlines()
            hunks = [tuple(int(x or 1) for x in m.groups()) for m in
                     re.finditer(r'^@@ -\S+ \+(\d+)(?:,(\d+))? @@', git('diff', '-U0', start, 'HEAD', '--', p), re.M)]
            changed = {n for first, count in hunks for n in range(first, first + max(count, 1))}
            for ids, first, last in blocks(lines):
                own.setdefault(p, []).append((ids, first, last))
                if changed & set(range(first, last + 1)):
                    touched |= ids
    found = {}
    if touched:
        pattern = '|'.join(re.escape(a) for a in sorted(touched)) + '|' + '|'.join(
            re.escape('records/' + a[2:] + '.md') for a in sorted(touched))
        out = subprocess.run(['git', 'grep', '-n', '-E', pattern, 'HEAD', '--', '*.md'], cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout
        for line in out.splitlines():
            _, p, n, text = line.split(':', 3)
            if paths.role(p) != 'live' or p.startswith(STUDIES):
                continue  # a study records past work; it is not kept in step with its sources
            for a in touched:
                links = re.search('#' + re.escape(a) + r'(?![\w-])', text) or f'records/{a[2:]}.md' in text
                home = any(a in ids and first <= int(n) <= last for ids, first, last in own.get(p, ()))
                if links and not home:
                    found.setdefault(a, []).append(f'{p}:{n}')
    return {'sections': sorted(touched), 'restated_at': {a: v[:30] for a, v in sorted(found.items())},
            'note': 'Re-read each line against its home, by a reader other than the author (RESULT-WORKFLOW, Integration and concurrent sessions).'}


REMOTE = os.environ.get('GATE_PUSH_REMOTE', 'git@github.com:yongxu/theories.git')


CORE_RECEIPT = re.compile(re.escape(BECOMING) + r'/becoming-checks/(\d{8}T\d{6}\.\d{6}Z)/verification\.json')


def core_receipt(path: str, tip: str) -> bool:
    """Whether a new file is a core run's receipt: at becoming-checks/<stamp>/verification.json, a JSON object whose
    `utc` is that stamp. Every core run adds one of about 5.3 MB, which the screen's size rule would flag."""
    m = CORE_RECEIPT.fullmatch(path)
    if not m:
        return False
    try:
        data = json.loads(git('show', f'{tip}:{path}'))
    except (ValueError, subprocess.CalledProcessError):
        return False
    return isinstance(data, dict) and data.get('utc') == m[1]


def push(tip='HEAD', base=None) -> tuple[int, dict]:
    """The push screen (tools/research/push_screen.sh, the coordinator's, unchanged) from the remote's main to `tip`.
    The base is read from the remote itself (`git ls-remote`), since a push by URL leaves refs/remotes stale. A binary
    or a new file over 2 MB is a finding to look at: one named in GATE_PUSH_ACK passes, and so does a core run's
    receipt (`core_receipt`); every other finding fails. Pushing stays Ren's."""
    if base is None:
        out = subprocess.run(['git', 'ls-remote', REMOTE, 'refs/heads/main'], cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True, timeout=120)
        if out.returncode != 0 or not out.stdout.split():
            return 1, {'errors': [f'cannot read the remote\'s main from {REMOTE}: {out.stderr.strip()[:200]}']}
        base = out.stdout.split()[0]
    if subprocess.run(['git', 'cat-file', '-e', base + '^{commit}'], cwd=ROOT, stderr=subprocess.DEVNULL).returncode != 0:
        return 1, {'errors': [f'the remote\'s main {base[:12]} is not here; fetch it first']}
    run_ = subprocess.run(['bash', str(ROOT / 'tools/research/push_screen.sh'), base, tip], cwd=ROOT,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    lines = run_.stdout.splitlines()
    ack = {e.split(':', 1)[0].strip() for e in re.split(r'[;\n]', os.environ.get('GATE_PUSH_ACK', '')) if e.strip()}
    sections, current = {}, None
    for line in lines:
        if line.endswith(':') and not line.startswith(' '):
            current = line[:-1]
            sections[current] = []
        elif current:
            sections[current].append(line)
    binaries = sections.pop('binary files (look at each)', [])
    large = [line.rsplit(' ', 1)[0] for line in sections.pop('files over 2 MB', [])]
    receipts = [f for f in large if core_receipt(f, tip)]
    other = {k: v for k, v in sections.items() if v} or ({'not a fast-forward': [l for l in lines if l.startswith('not a fast-forward')]}
                                                      if any(l.startswith('not a fast-forward') for l in lines) else {})
    unacked = [b for b in binaries if b not in ack]
    large_unacked = [f for f in large if f not in ack and f not in receipts]
    # Fail closed: if push_screen.sh exited nonzero without reporting recognized binary/large
    # findings (e.g. script error, missing binary, or unexpected output), never convert to pass.
    recognized_findings = bool(binaries or large or other)
    if run_.returncode != 0 and not recognized_findings:
        other = {'push_screen_error': lines or [f'push_screen.sh exited with code {run_.returncode}']}
    code = 0 if run_.returncode == 0 or (recognized_findings and not other and not unacked and not large_unacked) else 1
    return code, {'base': base[:12], 'tip': git('rev-parse', '--short', tip).strip(), 'screen': lines,
                  'binaries_acknowledged': sorted(set(binaries) & ack), 'binaries_to_look_at': unacked,
                  'core_receipts_passed': receipts, 'large_acknowledged': sorted(set(large) & ack - set(receipts)),
                  'large_to_look_at': large_unacked, 'other_findings': other}


ALLOWED_CORE_STEMS = frozenset({'ONE-PAGE', 'KERNEL', 'ALIGNMENT-FOUNDATION', 'THEWAY', 'LIVING-LENSES'})
ALLOWED_STUB_FILES = frozenset({'README.md'})


def layout_check(root: Path = ROOT) -> dict:
    """Enforce theories/becoming/ top-level <= 4 core entrypoints + generated README.md stub."""
    becoming_dir = Path(root) / 'theories/becoming'
    if not becoming_dir.is_dir():
        return {'errors': ['missing theories/becoming directory'], 'core_stems': [], 'files': []}
    files = sorted(p for p in becoming_dir.glob('*.md') if p.is_file())
    errors = []
    core_stems = set()
    for p in files:
        if p.name in ALLOWED_STUB_FILES:
            continue
        stem = p.name[:-len('.zh.md')] if p.name.endswith('.zh.md') else p.name[:-len('.md')]
        if stem not in ALLOWED_CORE_STEMS:
            errors.append(
                f'theories/becoming/{p.name}: stray top-level .md outside ALLOWED_CORE_STEMS {sorted(ALLOWED_CORE_STEMS)} / ALLOWED_STUB_FILES {sorted(ALLOWED_STUB_FILES)}'
            )
        core_stems.add(stem)
    if len(core_stems) > 4:
        errors.append(f'theories/becoming/: expected <= 4 core entrypoint stems, found {len(core_stems)}: {sorted(core_stems)}')
    return {'errors': errors, 'core_stems': sorted(core_stems), 'files': [p.name for p in files]}


def status() -> dict:
    d = state_dir()
    kept = {p.name: len(list(p.glob('*.json'))) for p in sorted((d / 'passes').glob('*'))} if (d / 'passes').is_dir() else {}
    room = headroom()
    return {'slots': slot_count(), 'check_slots': slot_count('check'), 'jobs': jobs_count(), 'held': holders(),
            'headroom': {**room, 'short': short_of(room)}, 'passes_kept': kept, 'dir': str(d)}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    for name in ('plan', 'run', 'restated', 'board', 'frozen', 'receipt', 'proof-uses'):
        p = sub.add_parser(name)
        p.add_argument('--base', default='main')
    sub.choices['frozen'].add_argument('--all', action='store_true', help='fail on every freeze, not only those the change touches')
    for name in ('plan', 'run'):
        sub.choices[name].add_argument('--train', nargs='+', default=(), help='the train\'s branches, in the Queue line\'s order')
    sub.choices['run'].add_argument('--full', action='store_true', help='every check: at a phase end, before a push')
    sub.choices['run'].add_argument('--fresh', action='store_true', help='with --full, reuse no pass')
    sub.choices['run'].add_argument('--only', nargs='+', choices=sorted(BY_NAME))
    p = sub.add_parser('push', help='the push screen from the remote\'s main to a tip (pushing itself is Ren\'s)')
    p.add_argument('--tip', default='HEAD')
    p.add_argument('--base', help='the remote main, where the remote cannot be read')
    p = sub.add_parser('hold')
    p.add_argument('cmd', nargs=argparse.REMAINDER)
    sub.add_parser('layout')
    sub.add_parser('status')
    args = parser.parse_args(argv)
    if args.command == 'hold':
        cmd = args.cmd[1:] if args.cmd[:1] == ['--'] else args.cmd
        if not cmd:
            parser.error('give the command after --')
        return hold(cmd)
    if args.command == 'push':
        code, result = push(args.tip, args.base)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return code
    if args.command == 'plan':
        result, code = plan(args.base, train=args.train), 0
    elif args.command == 'run':
        code, result = run(args.base, args.full, args.fresh, args.only, train=args.train)
        if not args.full:
            result['restated'] = restated(args.base)
    elif args.command == 'restated':
        result, code = restated(args.base), 0
    elif args.command == 'board':
        from tools.research import board
        result = board.check(args.base) if board.Files(ROOT, 'HEAD').exists() else board_check(args.base)
        code = 1 if result['errors'] else 0
    elif args.command == 'frozen':
        result = frozen_check(args.base, args.all)
        code = 1 if result['errors'] else 0
    elif args.command == 'receipt':
        result = receipt_check(args.base)
        code = 1 if result['errors'] else 0
    elif args.command == 'proof-uses':
        result = proof_uses_check(args.base)
        code = 1 if result['errors'] else 0
    elif args.command == 'layout':
        result = layout_check()
        code = 1 if result['errors'] else 0
    else:
        result, code = status(), 0
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return code


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(json.dumps({'errors': [str(exc)]}))
        raise SystemExit(1)
