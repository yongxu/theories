# Raw Historical Archive (`archive/v1-final` & `refs/salvage/*`)

While [`history/pieces/`](pieces/MANIFEST.json) unpacks 31.10 MB (`642` curated, sanitized public-safe foundational works, A/B packages, papers, and manuscripts, including the `5` Tier-4 `formal-retired` files) and [`history/branches/`](branches/README.md) preserves `16.10 MB` (`1,353` pure-text files across all 4 unmerged branches) directly onto `main` HEAD, the full **~3.5 GB** raw private/binary archive remains safely isolated in local Git read-only refs — preserving complete historical provenance without bloating the working tree or leaking private transcripts, personal memories, raw logs, or binaries.

> **Integrated Public-Safe Completeness (`main` HEAD)**: All remaining public-safe foundational essays (`theories/` 15 topic dirs + *《中华变化论》* / *Civilization Thought* classics), standalone manuscripts (*《大同未来》*, `yi-handoff`), and unmerged branch code (`KERNEL-0`, `wen4-syntax-metaphor-ops`, `meos1`, `organizing-action` point-in-time snapshot) now live directly on `main` HEAD inside [`history/pieces/`](pieces/MANIFEST.json) and [`history/branches/`](branches/README.md). Only private conversations/memories (`sources/12,13,18`, `theories/memories-and-working-style/`), `_process/` raw logs, and binary assets remain exclusive to the local Git cold archive (`archive/v1-final`).

---

## 1. Primary Read-Only Git Refs

| Ref | Resolved Commit SHA | Contents & Role |
|---|---|---|
| `archive/v1-final` | `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb` (tag `cfd56a1796`) | Complete pre-cutover repository snapshot (`49,176` files / `3.95 GB`, `2026-12-10 02:17 +07:00`): 139 peripheral Lean packages, 225 experiment directories, `_process/`, `sources/`, `theories/`, `papers/`, `palomar/`, `daoli/`, `daoli-wasm/`. |
| `refs/salvage/37papers-remediated-20261210` | `add3cf57031f123d5ecee649e2e5015c8c825e55` | Post-FRZ1 remediated 37-paper collection + repaired `palomar/Challenge.lean` (`DE-01` fix; notably `P15` differs meaningfully from `archive/v1-final`). |
| `refs/salvage/*` | **1,599** salvage refs (**882** unique refs / **832** unique objects not in `main` or `archive/v1-final`; **717** reachable; `4` bare blobs), indexed in [`SALVAGE-INDEX.json`](SALVAGE-INDEX.json) (refreshed `2026-12-25` at `ff39c4897c`) | Protected snapshots of pre-cutover worktrees, `KERNEL-0` M2 dual-kernel staging (`kernel0-20261211/*`, `20261212-ready-two-keys`), Dec 12–16 research handoffs (`20261213-join-*`, `20261216-organizing-action-head`), and milestone blobs (`coord/datong-future-1120`, whose text is also unpacked in `pieces/foundations-and-logic/manuscripts/`). Never run `git prune`, `git gc --prune`, or `git clean`. |

### Salvage Highlights & Query Quickstart

All `1,599` salvage refs are queryable in `<0.15s` via [`history/query.py`](query.py) (`.ignore`-silent in normal `rg` searches):

```bash
python3 -B -O history/query.py --salvage 大同
python3 -B -O history/query.py --salvage kernel0 --limit 5
python3 -B -O history/query.py --salvage --unique-only --limit 10
python3 -B -O history/query.py --json --salvage datong
```

Key unique clusters preserved in `refs/salvage/*` (a few are also unpacked into `history/pieces/` or `history/branches/`, noted per item; the git ref remains the authoritative original):
- **`refs/salvage/coord/datong-future-1120`** (`blob`, `2026-11-18`): Ren's original 2026-11-18 words on *《大同未来》* (non-zero-sum AI cooperation for the common good; title and framing note by AI). An unpacked copy (`sanitized: false` in `pieces/MANIFEST.json`) is at [`pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md`](pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md) (atlas card `sub-datong-future-manuscript`); the original blob is still readable via `git -c core.fsmonitor=false cat-file -p refs/salvage/coord/datong-future-1120`.
- **`refs/salvage/yi-handoff/2026-12-13-before-panel`** (`blob`, `2026-12-13`): Pre-panel handoff note on bearable disagreement and falsification cost (also unpacked under `pieces/foundations-and-logic/manuscripts/`).
- **`refs/salvage/kernel0-20261211/{k0-lean,wf_6537e1fd-e15-1}` & `20261212-ready-two-keys`**: Dual-key `KERNEL-0` clean-room stack (`fork/k0-*`) paused on 2026-12-11 plus all 13 `two_keys` working files.
- **`refs/salvage/20261216-organizing-action-head` & `organizing-action/*`**: Live `codex/organizing-action` research branch snapshots (`c95dc6406b`, 138 new files under `organizing-action/feedback/`).
- **`refs/salvage/20261216-meos1-multi-eig-eos-tube`**: Unmerged Dec 10 `MEOS1` multi-eigenvalue EoS tube branch (`29d6783ebd`).
- **Dec 23–25 held, superseded-branch, and pre-retire snapshots (`22` refs, indexed `2026-12-25`)**: the four held Wen lines `reading-classical-chinese-1224`, `situation-words-probe-1224`, `situation-supplied-parameter-1224` and `situation-questions-1224` (why each stopped: [`NOT-MERGED-2026-12-24.zh.md`](../docs/design/wen-unification/NOT-MERGED-2026-12-24.zh.md)); `read-back-generator-1224` (one-file `read_back.py` random-sentence round-trip tool, kept off `main` and described nowhere else); `t16-platform-return-prefreeze-1223` (pre-freeze `t16-platform-return-v1` snapshot, `111` files); `pre-merge-integrator-1223`; `related-until-1225` (one-file `RelatedUntil.lean`, superseded on `main` by `Unfolding.relatedUntil`); `pre-merge-line-b-1223` (already reachable from `main`); `wen-skin-art-pre-archive-20261225` (`ba3773430a`, pre-archive snapshot of `daoli-wen-skin/src/classical/art/*`, reachable from `main`); `xing-legacy-meta-pre-retire-20261225` (`9dfd10a48b`, verbatim pre-retire snapshot of `CoreKernelMeta.lean`, `XingDependentMeta.lean`, and `XingInductiveMeta.lean`, reachable from `main`); `7` superseded local-branch snapshots (`agents-split-before-rebase-20261225`, `swarm-core-formal-20261225`, `swarm-evo-sim-20261225`, `swarm-f1-phase-20261225`, `swarm-f2-tribes-20261225`, `swarm-f3-twospeed-20261225`, `swarm-variational-math-20261225`); `3` pre-rebase Q11 draft snapshots (`meta-revision-pre-rebase-q11-drafts` `f3146d913f`, `mirror-usability-pre-rebase-q11-drafts` `5fffb911e6`, `q11-anticapture-canary-v2-orig-20261225` `3f2f5f6743`); and `xing-eta-paramind-line-b-20261225` (`051fc0b846`, verbatim archive of Line B `XingEtaMeta.lean` and `XingParamIndMeta.lean`, with Nederpelt's counterexample harvested into `XingEnvBoundary.lean`).
- **`refs/salvage/zh-landing-327` & `zh-rebase-trial`**: Classical Chinese *《中华思想脉络》* and *《变化论》* evolution milestones (`2026-10-22`).
- **`refs/salvage/20261213-join-*`, `20261214-learning-seed-original`, `20261215-learning-to-combine`**: Exact pre-integration draft snapshots across Dec 13–15 Codex exploration lanes.

---

## 2. What Stays in Raw Git Archive (Intentionally Excluded from `history/pieces/`)

To keep `history/` lightweight, clean, zero-binary, and privacy-safe, the following categories remain exclusively in the raw Git refs and are **never** unpacked into `history/pieces/`:

1. **Private conversations & personal memory logs**: `sources/12-claude-ai-chats/`, `sources/13-claude-memories/`, `sources/18-friend-conversations/`, `experiments/guardian-anarchy/`, and any derived corpus files embedding excerpts from them:
   - Specifically excluded from `cgg-empirical-falsification` (recorded in [`pieces/MANIFEST.json`](pieces/MANIFEST.json)): `bf1_nl_corpus.json`, `bf1_nl_results.json`, and `bf1_blind_backtranslation_results.json` (which embed 18 passages excerpted from `sources/18-friend-conversations/` and `sources/12-claude-ai-chats/`).
2. **Raw LLM & experiment execution logs**: All 46 raw transcript logs under `experiments/cgg-empirical-falsification/logs/`, plus `_process/` workboards, session transcripts, and `-checks/` build logs.
3. **Binaries, PDFs, images, and `.pages` bundles**:
   - Specifically excluded from `papers/multilevel-optimal-codes`: `paper6-universal-grammar-of-multilevel-codes.pdf` (6,205 B), plus all `.pdf`, `.jpg`, `.png`, `.pages`, `.wasm`, `.olean`, and model-weight artifacts in `archive/v1-final`.
4. **Private personal memories & superseded C/D prototypes**: `theories/memories-and-working-style/` (`personal-memory-excluded` in `MANIFEST.json`), `experiments/guardian-anarchy/`, plus peripheral packages and synthetic suites graded `C` or `D` in [`archaeology/data/atlas.json`](archaeology/data/atlas.json) (e.g. `LoopUnificationAndNucleation`, `GoalFormationRevision`, `living-mind-map`, `scale-irreducibility-lab`).

---

## 3. Read-Only Inspection Commands

Use standard read-only Git plumbing whenever you need to verify an original unmodified blob or inspect something left in the raw archive:

```bash
# List top-level archive directories
git ls-tree --name-only archive/v1-final

# Inspect a specific archived file verbatim (original unsanitized blob)
git show archive/v1-final:theories/LINEAGE.md

# Compare a remediated salvage file against archive/v1-final
git diff archive/v1-final refs/salvage/37papers-remediated-20261210 -- \
  papers/compositional-alignment-formal-answer-and-five-walls/

# Verify an original blob SHA recorded in history/pieces/MANIFEST.json
git cat-file -p <orig_blob_sha>
```

Never extract private directories (`sources/12-claude-ai-chats/`, `13-claude-memories/`, `18-friend-conversations/`, `experiments/guardian-anarchy/`) into tracked paths on `HEAD`.
