# Paper 11 · From Affective & Cognitive Attractors to Interconnected Becoming (`EA4`: `EA1 + EA2 + EA3`)

One continuous three-act narrative organized around a single question — *what changes for ego when partner renewal stops?* — uniting **113 machine-checked Lean 4 (`v4.30.0-rc2`) theorems** (`81` strictly `[]` zero-axiom L1 + `32` Mathlib Std 3 L2) and **2,720 pre-registered stress-lab episodes** (`19/20` frozen criteria: `8/9` positive separations, `8/8` expected failure walls, `1/1` stipulated Firewall-2 witness, and `2/2` `daoli.py` software audit locks; `EA1` `H-A1-1` miss and historical `v1.1.0` `7/10` run reported upfront).

- **Main synthesis paper (Chinese):** [`paper-zh.md`](paper-zh.md) — *《从情绪与心智吸引子到缘起共舞：局部理性、无我边界与生生不息的完整形式化叙事》*
- **10-minute human-reader executive overviews:** [中文总览 (`FROM-AFFECT-TO-LIVING-DANCE.zh.md`)](../../theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.zh.md) · [English Overview (`FROM-AFFECT-TO-LIVING-DANCE.md`)](../../theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.md)
- **Component papers & technical guides:** [Paper 9 (`EA1`)](../affective-attractors-and-moral-alignment/paper-zh.md) · [Paper 10 (`EA2`)](../cognitive-attractors-and-theory-of-mind/paper-zh.md) · [Nine-Family Map (`EA1+EA2`)](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md) · [Interconnected Becoming (`EA3`)](../../theories/becoming/topics/INTERCONNECTED-BECOMING.zh.md)
- **Machine-checked cross-trilogy ledger (`38` flagship anchors across all 6 `.lean` files & 3 receipts):** [`citations.json`](citations.json) · [`verify_citations.py`](verify_citations.py) · [`test_verify_citations.py`](test_verify_citations.py)
- **Independent cross-model peer review audit log:** [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md)

## Local Verification Commands & Assurance Boundary (`AGENTS.md` Rule 7: local only)

`verify_citations.py` checks live structural consistency between `citations.json`, all 3 verification receipts, all 6 `.lean` source files, `paper-zh.md` §8 (binding every ID `S1.1`–`S5.8` to its pinned theorem and exact axiom set), and all relative links / `#L<line>` declaration anchors across Paper 11's 5 controlled Markdown files (enforcing a strict canonical inline-Markdown subset outside fenced & inline code spans — bare inline links `[label](dest)` only, rejecting raw HTML, HTML comments, URI/email autolinks, HTML entities, link titles/`<dest>`, Markdown images, reference-style link definitions, YAML/TOML front matter, indented code blocks, unclosed fences, lazy blockquote/list continuations, 4+ column indented continuations, ambiguous pipeless table headers/delimiters, non-ASCII layout whitespace like NBSP, and backslash-escaped Markdown punctuation; additionally rejecting escaped pipes `\|` and non-ASCII layout whitespace anywhere inside GFM table rows, including inside table code spans, and requiring strictly repository-relative, case-exact, Git-tracked link targets and ASCII `#L<line>` fragments so parser-differential smuggling fails hard). Independent kernel provenance of each frozen Lean receipt is verified separately by the three package checkers (`check_affective_attractors.py`, `check_cognitive_attractors.py`, and `check_interconnected_becoming.py` with `--check-only`).

Run from the repository root:

```bash
paper_dir=papers/from-affective-attractors-to-interconnected-becoming

# 1. Verify all 38 cross-trilogy citations, all 3 receipts, all 6 .lean source hashes,
#    complete normalized header signatures, §8 Audit Table sync, and overview links
python3 -B -O "$paper_dir/verify_citations.py" --strict-lines
python3 -B -O "$paper_dir/verify_citations.py" --gate

# 2. Run -O-safe negative tamper & parser tests
python3 -B -O -m unittest "$paper_dir/test_verify_citations.py" -v
```
