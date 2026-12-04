# Paper 13 — Evolution selecting the Way and evolved conscience

> **Local-manuscript notice (AGENTS.md Rules 5 and 7):** This manuscript remains on Ren's local Mac. It has not been pushed, submitted, or sent out. No new license is granted here. Project authorship and the commons statement are centralized in [COMMONS.md](../../COMMONS.md).

[paper-zh.md](paper-zh.md) is the Chinese interdisciplinary manuscript: horizon-gated ecological selection, two limits of blind selection, conscience compression, three modeled alienation channels, balanced literature, and prospective EC / E1–E4 tests. Provenance and receipt details are recorded in [companion/PROVENANCE.md](companion/PROVENANCE.md).

The ledger covers 36 public theorems. Core contributes 25 anchors plus three public orbit lemmas and six private helpers. All 34 authored Core theorems (28 public + 6 private) and both verified `SubstrateMorphism` structure-field projections (`comm`, `viable_iff`) have exactly `[]` axioms. E4.3, `substrate_universal_conscience_simulation`, proves orbit commutation and viability-kernel equivalence for a faithful step-and-viability simulation. Its map may be many-to-one. [Citation ledger](citations.json)

`EvolutionaryWayCore.lean` directly imports `Becoming.*` modules and `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`. The former `GenerativeViability.Core` import was removed. The upstream checker restricts transitive import roots to the seven-root allowlist `{Becoming, ConstructiveSynthesis, GenerativeCore, Init, InquirySufficiency, RelationalRenewal, Std}`. The closure contains zero imports from `Mathlib`, `QuantumOperatorLayer`, `UniversalKernel`, or `GenerativeViability`.

The eight pinned Core `.mk.injEq` helpers each use `[propext]`. The upstream audit checks their kernel types by structural `Expr` modulo alpha-equivalence and `.mdata` payloads, with structural `Name` encoding (0 `.mdata` nodes appear in the 16 pinned types). Each of the 11 authored Dynamics theorems has exactly `{Classical.choice, Quot.sound, propext}`. Its three pinned `.eq_1` helpers use the same three axioms and its three pinned `._proof_*` auxiliary proofs use `[propext]` each. `total_source_associated_env_constants = 128` counts all non-helper environment constants carrying direct Lean source declaration ranges (45 authored theorems, two verified structure `Prop` projections, and 81 source-associated definitions, types, implicit structure constructors, and data-field projections — distinct from explicit top-level declaration commands). `total_env_non_helper_constants = 202` additionally includes 74 range-free generated constants, among them `_sizeOf_*` declarations and matchers.

[verify_citations.py](verify_citations.py) and [test_verify_citations.py](test_verify_citations.py) use only Python's standard library, work under `-O`, and invoke neither Lean nor Lake. Both verifier modes enforce exact lines. They check the pinned receipt bytes and flags, both live source hashes, all anchor identities/signatures/axioms, the six-column §8 table, prohibited Lean tokens outside comments/strings, zero Python assertion statements, and relative file links in all manuscript and companion Markdown. Header signatures end immediately before the outer `:=` or equation `|`, retaining nested `let ... :=` assignments. All manifest paths are repository-root-relative.

The paper verifier compares the manuscript and ledger with the pinned upstream receipt. Semantic review of the Chinese text and assessment of the prospective EC protocols remain separate. The referee log records the blind cross-model review rounds and corresponding revisions. [Referee audit log](companion/REFEREE-AUDIT-LOG.md)

Run from the repository root:

```bash
python3 -B -O papers/evolution-selecting-the-way-and-conscience/verify_citations.py --strict-lines
python3 -B -O papers/evolution-selecting-the-way-and-conscience/verify_citations.py --gate
python3 -B -O -m unittest papers/evolution-selecting-the-way-and-conscience/test_verify_citations.py -v
python3 -B -O - <<'PY'
import ast
from pathlib import Path
root = Path('papers/evolution-selecting-the-way-and-conscience')
files = [root / 'verify_citations.py', root / 'test_verify_citations.py']
count = sum(isinstance(n, ast.Assert) for p in files for n in ast.walk(ast.parse(p.read_text())))
if count:
    raise RuntimeError(f'{count} bare assertion statements')
print('bare_asserts=0; files=2')
PY
git diff --check
```

The first two commands also check every relative Markdown file link in `*.md` and `companion/*.md`. `--gate` emits collection-compatible JSON including `status`, `python_optimize`, `citations_verified`, `verified_anchors`, both axiom counts and `receipt_sha256`.

Pinned upstream receipt SHA-256:

```text
78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80
```

The provenance record is maintained in [companion/PROVENANCE.md](companion/PROVENANCE.md).
