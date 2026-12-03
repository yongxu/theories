# Paper 11 / ES1 — Pre-review audit log

Local manuscript only; not pushed, submitted, or sent out. Project authorship is centralized in [COMMONS.md](../../../COMMONS.md). The existing claim is on the durable [workboard](../../../_process/BECOMING-WORKBOARD.md). The authorized deliverable is a complete Chinese manuscript and a read-only citation gate, before independent blind cross-model review.

## Review status and scope

Independent blind cross-model peer review has **not** been performed for this manuscript. This log records author-side source, bibliography, and automated checks; it does not claim reviewer acceptance. No sub-agent review or paid external run was initiated.

All created/edited files are inside `papers/evolution-selecting-the-way-and-conscience/`. No Lean source, package receipt, catalog, root README, lakefile, workboard, or other repository directory was edited. No Lean or Lake command was run. No push, prune, garbage collection, or clean command was run. The existing untracked upstream `evolutionary-way/` directory belongs to the concurrent package work and was left read-only.

The manuscript [paper-zh.md](../paper-zh.md), [manifest](../citations.json), [verifier](../verify_citations.py), [tests](../test_verify_citations.py) and [README](../README.md) are the review packet. The local prospective EC-v1 protocols are in manuscript §6; no participant data, training results or external registry entry exists as part of this work.

## Source and semantic checks

The original [Lean receipt](../../../experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/evolutionary-way-verification.json) reports `status=passed`, `python_optimize=true`, `frozen_paths_checked_untouched=true`, `tampers_checked=true`, 39 public and 45 authored theorems, toolchain `leanprover/lean4:v4.30.0-rc2`. Those are upstream receipt claims, not newly executed Lean tests. The paper gate binds the receipt bytes and both current source files to those claims.

Source comparisons preserve: E1.8's actual `γ<1` premise versus the narrower nonnegative-discount interpretation; observation horizon versus extractor lifetime; the modeled shock resistance premise; a non-bijective substrate morphism; no historical-giving assumption in the retired-feeder theorem; isolated versus combined configuration failures; real recovery trajectories versus absorbing natural-number dynamics; the separately supplied null kernel in E5.8; and the conjunction status of the two master witnesses. The 36-row audit table and complete signatures make each of these distinctions reviewable.

The 25 zero-axiom anchors plus three public orbit helpers and six private helpers make Core's 34 authored theorems. Dynamics supplies 11 authored/public theorems. Core's eight compiler-generated `*.mk.injEq` proofs depending on `propext` remain separately disclosed, not counted as zero-axiom authored proofs.

## Bibliographic verification

Author, title, year, venue and page/DOI records were checked on publisher/article pages, original papers or author-hosted copies and bibliographic edition records on 2026-12-04. The manuscript is a targeted synthesis, not a systematic review. Links and exact entries are retained in manuscript §9.

Specific corrections retained in the paper: Bshary–Grutter 2006 image scoring is distinct from their 2005 punishment/partner-switching study; the Simard carbon-transfer account is paired with Karst–Jones–Hoeksema 2023 and its linked correction; the rat-release evidence is paired with Vasconcelos 2012 and Silberberg 2014 (online 2013); the 1995 Freeman/Spektrum first edition of The Major Transitions in Evolution is distinguished from the 1997 OUP edition; Wilson's observational evidence does not establish a universal male-infanticide rule or normative permission. The 20 references include empirical counter-evidence and the biodiversity stability debate.

Automated checks do not establish semantic truth of prose or empirical correspondence. Independent reviewers should concentrate on the EC operational definition and falsification thresholds, the distinction between selection accounting and evolutionary convergence, and the interpretation of cross-substrate viability transfer.

## Automated receipts

All final commands below exited with code `0` on 2026-12-04. Both citation modes produced identical JSON; the payload is reproduced once.

```bash
python3 -B -O papers/evolution-selecting-the-way-and-conscience/verify_citations.py --strict-lines
python3 -B -O papers/evolution-selecting-the-way-and-conscience/verify_citations.py --gate
```

```json
{
  "bare_asserts": 0,
  "citations_verified": 36,
  "markdown_files_checked": 3,
  "mathlib_std3_anchors": 11,
  "python_optimize": true,
  "receipt_sha256": "bb85de7590d2b12ca5a29e8729fe68ccacd07fd4fd331610b016ea7b872d8d96",
  "relative_links_checked": 71,
  "source_sha256": {
    "EvolutionaryWayCore": "bfa7d8ac4937b627a70f00c7d268eb18a0011b8af4f247a717d6c9ff73370c2e",
    "EvolutionaryWayDynamics": "c851b3834c8981159d2f791a0cac520122e22d87fa540ee9949d3ad0c776aa3e"
  },
  "status": "passed",
  "verified_anchors": 36,
  "zero_axiom_anchors": 25
}
```

```bash
python3 -B -O -m unittest papers/evolution-selecting-the-way-and-conscience/test_verify_citations.py -v
```

```text
test_audit_line_and_extra_column_rejected (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_audit_line_and_extra_column_rejected) ... ok
test_broken_relative_link (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_broken_relative_link) ... ok
test_duplicate_audit_id (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_duplicate_audit_id) ... ok
test_duplicate_manifest_id (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_duplicate_manifest_id) ... ok
test_equation_header (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_equation_header) ... ok
test_live_receipt_byte_tamper (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_live_receipt_byte_tamper) ... ok
test_live_strict_and_gate (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_live_strict_and_gate) ... ok
test_mismatched_manifest_receipt (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_mismatched_manifest_receipt) ... ok
test_nested_comments_strings_offsets (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_nested_comments_strings_offsets) ... ok
test_nested_let_header (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_nested_let_header) ... ok
test_nonexistent_source (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_nonexistent_source) ... ok
test_signature_line_axiom_and_name_tampers (papers.evolution-selecting-the-way-and-conscience.test_verify_citations.CitationTests.test_signature_line_axiom_and_name_tampers) ... ok

----------------------------------------------------------------------
Ran 12 tests in 0.640s

OK
```

The separate AST walk and independent Markdown file-target scan produced:

```text
bare_asserts=0; files=2
markdown_files_checked=3; relative_links_checked=71; broken_links=0
```

The full independent scan command (in addition to the verifier's built-in checks) was:

```bash
python3 -B -O - <<'PY'
import ast, re
from pathlib import Path
from urllib.parse import urlsplit, unquote
root=Path('papers/evolution-selecting-the-way-and-conscience')
repo=Path.cwd()
files=[root/'verify_citations.py',root/'test_verify_citations.py']
count=sum(isinstance(n,ast.Assert) for p in files for n in ast.walk(ast.parse(p.read_text())))
if count:
    raise RuntimeError(f'{count} bare assertions')
print('bare_asserts=0; files=2')
total=0
markdown=sorted(root.glob('*.md'))+sorted((root/'companion').glob('*.md'))
for p in markdown:
    raw=re.sub(r'```.*?```','',p.read_text(),flags=re.S)
    for href in re.findall(r'!?\[[^\]\n]*\]\(([^)]+)\)',raw):
        u=urlsplit(href.strip('<>'))
        if u.scheme or u.netloc:
            continue
        target=(p.parent/unquote(u.path)).resolve() if u.path else p.resolve()
        if not target.is_file() or not target.is_relative_to(repo):
            raise RuntimeError(f'Broken or external relative target: {p}: {href}')
        total+=1
print(f'markdown_files_checked={len(markdown)}; relative_links_checked={total}; broken_links=0')
PY
```

## SHA-256 snapshot

These are raw UTF-8 file-byte hashes. The manuscript digest also freezes the local EC-v1 protocol text before any new empirical data. It is a local provenance record, not an external preregistration timestamp.

| File | SHA-256 |
|---|---|
| `README.md` | `4bbbe101613d1ce5aa5e303f6f790a79f759176ba58b08b20c1eaf60db703026` |
| `citations.json` | `93defef59b288b20c8b1dd49825fa195f7fde5e9c1d3baf01d445f16cf8377dc` |
| `paper-zh.md` | `c21ae66dceedd1c83db61289fc3d0a8d3fcab71ee114c4b42a894373951ccb47` |
| `test_verify_citations.py` | `030dec5e9c18f40250712b13092cf7d31673e79b3e71a1a16d2986ad882a99ce` |
| `verify_citations.py` | `ba43e0412df487e3fc3fd249f40810f8e09dca2f370e74e8101145ad8a458442` |
| Upstream evolutionary-way-verification.json | `bb85de7590d2b12ca5a29e8729fe68ccacd07fd4fd331610b016ea7b872d8d96` |
| Upstream EvolutionaryWayCore.lean | `bfa7d8ac4937b627a70f00c7d268eb18a0011b8af4f247a717d6c9ff73370c2e` |
| Upstream EvolutionaryWayDynamics.lean | `c851b3834c8981159d2f791a0cac520122e22d87fa540ee9949d3ad0c776aa3e` |

The two upstream source digests and pinned receipt digest matched throughout the paper checks. The audit log's own final digest is supplied with delivery; it cannot contain its own byte hash. Independent review remains pending. Collection registration and integration are outside the authorized directory scope.
