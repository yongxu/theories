# Paper 11 — Evolution selecting the Way and evolved conscience (ES1)

> **Local-manuscript notice (AGENTS.md Rules 5 and 7):** This manuscript remains on Ren's local Mac. It has not been pushed, submitted, or sent out. No new license is granted here. Project authorship and the commons statement are centralized in [COMMONS.md](../../COMMONS.md).

[paper-zh.md](paper-zh.md) is the Chinese interdisciplinary manuscript: horizon-gated ecological selection, two limits of blind selection, conscience compression, three modeled alienation channels, balanced literature, and prospective EC / E1–E4 tests. Coordination is recorded on the durable [workboard](../../_process/BECOMING-WORKBOARD.md).

[citations.json](citations.json) pins 36 core public theorems, with complete normalized signatures, exact source lines and axiom lists: 25 zero-axiom Core anchors and 11 Dynamics anchors with exactly `Classical.choice`, `Quot.sound`, `propext`. The package totals are 39 public / 45 authored theorems, including three public orbit helpers and six private Core helpers. Compiler-generated helpers are separately reported in the original receipt.

[verify_citations.py](verify_citations.py) and [test_verify_citations.py](test_verify_citations.py) use only Python's standard library, work under `-O`, and invoke neither Lean nor Lake. Both verifier modes enforce exact lines. They check the pinned receipt bytes and flags, both live source hashes, all anchor identities/signatures/axioms, the six-column §8 table, prohibited Lean tokens outside comments/strings, zero Python assertion statements, and relative file links in all manuscript and companion Markdown. Header signatures end immediately before the outer `:=` or equation `|`, retaining nested `let ... :=` assignments. All manifest paths are repository-root-relative.

The verifier checks consistency with an existing machine-check receipt; it does not recompile proof terms, re-audit the entire imported source closure, prove Chinese prose faithful, or validate empirical claims. Literature interpretation and independent blind cross-model review remain separate. See [companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md) for receipts, digests, scope and review status. EC experiments are prospective local protocols; no empirical results or external registration are claimed.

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
```

The first two commands also check every relative Markdown file link in `*.md` and `companion/*.md`. `--gate` emits collection-compatible JSON including `status`, `python_optimize`, `citations_verified`, `verified_anchors`, both axiom counts and `receipt_sha256`.

Pinned upstream receipt SHA-256:

```text
bb85de7590d2b12ca5a29e8729fe68ccacd07fd4fd331610b016ea7b872d8d96
```

All work in this directory is local and preparatory to independent review; registration in the collection and integration elsewhere are outside this task's scope.
