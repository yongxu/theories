# History — Living Historical Pieces Library & Full-History Atlas

`history/` preserves the curated historical pieces and full-history archaeological atlas of *Seeing the Way* directly in the repository — keeping the entire panorama of truth-seeking and situational wisdom inside **one living project** while remaining **context-silent** during routine active development.

> **Ren's Full-Picture Ruling (2026-12-16)**: Non-Alignment domains (physics/quantum, learning theory, life/ecology, foundations/logic, language/codes) are NOT evicted from the project; `history/` makes historical A/B pieces directly inspectable in this repository with `.ignore` isolation so future inquiry builds on genuine memory rather than amnesia or toy detours, while [`docs/LOOP.md`](../docs/LOOP.md) serves as a humble honesty check for current Alignment claims (never an endless loop to grind for its own sake).

---

## 1. Search Isolation (`.ignore`) & Explicit Lookup

For the [cognition, pain and learning collection](../docs/notes/COGNITION-AND-PAIN.zh.md#read), [restore the original texts locally](restore_cognition.py) in a new private directory outside the repository. [Replay the historical contrasts](replay_cognition.py) from the repository root with `python3 -B -O history/replay_cognition.py`. The live build uses neither the private files nor their index.

[Restore the separate Lean workspace](restore_mind_lean.py) for the [mind and interaction study](../docs/notes/MIND-IN-RELATION.zh.md#sources). Its local `START.zh.md` lists selected modules. [Replay the comparison](../docs/notes/MIND-IN-RELATION.zh.md#bridge) without making live code depend on the archive.

[`history/.ignore`](.ignore) contains `*`, so routine `rg` / `fd` searches skip `history/` automatically and do not flood active Alignment/Lean/Rust context with archived proofs or working notes.

Before writing a proof, or saying that something is missing, ask [`history/query.py`](query.py) with the statement itself, then once more in other words, such as its mathematical terms. Two or more words, without a filter, are looked for inside the present Lean library, the earlier ones (under `history/` and in the commit of `archive/v1-final`) and the old library's results as told in words. The output lists the words it looked for, how many files it read and what it left unread. It does not read scripts or Wen files. It takes a few seconds and ranks files by shared words, so a hit may be unrelated. Judge the hits yourself, and do not read an unhelpful list as proof that a result is new. The statement finds much more than a plain question does.

```bash
python3 -B -O history/query.py "Where someone sees only a reading, the largest set of states from which one action can always be chosen that keeps the guard"
```

One word queries the full-history atlas, red cards (`DE-01..DE-47`) and unpacked pieces by name (zero dependencies, read-only, human & `--json` output); add `--text` to look inside the files as well:

```bash
python3 -B -O history/query.py UmegakiDPI
python3 -B -O history/query.py --all 大同
python3 -B -O history/query.py DE-06
python3 -B -O history/query.py --red-cards --numbered --limit 47
python3 -B -O history/query.py --refs splitPassesBad
python3 -B -O history/query.py --branches 29d6783ebd
python3 -B -O history/query.py --pieces --grade A --limit 10
python3 -B -O history/query.py --lens dynamics --limit 5
python3 -B -O history/query.py --include-explorations BrakeReview --limit 5
python3 -B -O history/query.py --branches kernel0 --limit 5
python3 -B -O history/query.py --branches organizing-action --limit 5
python3 -B -O history/query.py --salvage 大同
python3 -B -O history/query.py --salvage --unique-only --limit 10
python3 -B -O history/query.py --json UmegakiDPI
```

Every query prints the atlas `snapshot_commit` and the red-card status refresh point; cards carry a verdict `status` (`[RESOLVED by R1/L1: ...]`, `[NARROWED: 458→434 ...]`, `[STANDING]`) and, where the local unpacked copy came from a different revision than the card's `location`, a `Revision note:`. A default search also prints `Other views with matches: --branches (n), --salvage (n) ...` when unsearched views hit, so a zero atlas hit is never silent. Bilingual aliases (`大同`↔`datong`, `中华变化论`↔`zhonghua`, `kernel-0`↔`kernel0`) and unified `--domain` labels are built in. Backlinks (`--refs KEY`) are derived live from [`docs/KEYS.toml`](../docs/KEYS.toml) (namespaces only), `formal/Dao/**/*.lean` declarations and a literal scan; no hand-written graph. The indexes cover paths and card fields, not file bodies; a query of two or more words without a filter, or `--text`, also looks inside the Lean files and the old results, as described above.

To full-text grep inside `history/` intentionally:

```bash
rg --no-ignore "<pattern>" history/
rg --no-ignore "<pattern>" history/pieces/
```

Note that `.ignore` is honored by `ripgrep`/`fd`, whereas `git grep` and custom Python directory walkers still traverse tracked files unless excluded explicitly.

---

## 2. Five-View Navigation

Choose the view that matches your question (or search all five at once with `python3 -B -O history/query.py --all <term>`):

### View A · Era Timeline & Red-Card Archaeology (`history/archaeology/`)

Start here to understand **when** an idea arose, **what** falsified or narrowed it, and **which dead ends (`DE-01..DE-47`) must not be repeated**:

- [**One-Page Synthesis (`archaeology/README.zh.md`)**](archaeology/README.zh.md) — Ten-epoch timeline (`2021-05 → 2026-12-16`), frozen atlas scorecard, dual-axis rubric, and Ren's Full-Picture Ruling.
- [**Offline Interactive Atlas (`archaeology/index.html`)**](archaeology/index.html) — Zero-dependency single-file browser (`file://`-safe) with filterable cards, direct links into unpacked `history/pieces/`, and copyable `git show` anchors.
- [**Five Historical Lenses (`archaeology/FIVE-LENSES.zh.md`)**](archaeology/FIVE-LENSES.zh.md) — Truth, Farthest Reach, Load-Bearing Connections, System Wisdom, and Clarified Dynamics.
- [**Red-Card Dead Ends & Retractions (`archaeology/ledgers/dead-ends-and-retractions.zh.md`)**](archaeology/ledgers/dead-ends-and-retractions.zh.md) — `DE-01..DE-47` historical incident ledger (active rules live in [`docs/RED-LINES.zh.md`](../docs/RED-LINES.zh.md)).
- [**Cross-Model Independent Review (`archaeology/ledgers/cross-model-review.zh.md`)**](archaeology/ledgers/cross-model-review.zh.md) — Warm/cold GPT Astra 6.3, independent Claude Opus 5.5, and Gemini Neon audit matrix.

### View B · Missing-Piece Domain Pull (`history/pieces/`)

Start here to inspect **curated, sanitized historical source pieces** (primarily A/B packages plus atlas-referenced C/D anchors) directly in the repository without hunting through Git tags (642 text files, 31.10 MB; full provenance & SHA-256 mapping in [`pieces/MANIFEST.json`](pieces/MANIFEST.json)):

| Domain Package | Descriptor (`PIECE.md`) | Unpacked Contents | Source & Status |
|---|---|---|---|
| **Alignment & Governance** | [`pieces/alignment-and-governance/PIECE.md`](pieces/alignment-and-governance/PIECE.md) | 4 archived Lean packages (`alignment-deep-frontiers`, `constructive-synthesis`, `compression-spillover`, `unification-frontiers`), remediated `palomar/`, 12 remediated alignment papers + catalog | `historical-unbuilt` |
| **Learning & ML** | [`pieces/learning-and-ml/PIECE.md`](pieces/learning-and-ml/PIECE.md) | `statistical-learning-bounds` (CMI/HRS/Attention-SVM/VC), grokking/superposition/robotics/spillover empirical reports | `historical-unbuilt` |
| **Physics & Quantum** | [`pieces/physics-and-quantum/PIECE.md`](pieces/physics-and-quantum/PIECE.md) | 7 archived Lean packages (`quantum-operator-layer`, `umegaki-dpi`, `quantum-uniqueness`, `causal-space-projection`, `cfp9-analytic-quantum-frontiers`, `typeiii-qnec`, `lorentzian-spacetime-gravity`) + 10 physics papers | `historical-unbuilt` |
| **Life & Ecology** | [`pieces/life-and-ecology/PIECE.md`](pieces/life-and-ecology/PIECE.md) | `free-energy` Lean bridge, 4 real ecological/behavioral reports (`margin-measured`, `state-named-in-advance`, `ev18-obligate-mutualism`, `self-rewarding-lock`), 4 life papers | `historical-unbuilt` |
| **Foundations & Logic** | [`pieces/foundations-and-logic/PIECE.md`](pieces/foundations-and-logic/PIECE.md) | `Becoming/Kernel`, `daoli-ucic-metatheory`, `krw-composition`, `operational-space`, `theories/` (chapters, Zhonghua/Civilization classics, 15 thematic essay dirs), `LINEAGE{.zh}.md`, `PROVENANCE{.zh}.md`, 2022 `World-of-Possibilities.txt`, *《大同未来》* & `yi-handoff` manuscripts | `historical-unbuilt` |
| **Language & Codes** | [`pieces/language-and-codes/PIECE.md`](pieces/language-and-codes/PIECE.md) | Remediated `multilevel-optimal-codes` (`P06`, PDF excluded) & sanitized `cgg-empirical-falsification` protocol/diagnosis/BF2/BF3 (private BF1 corpus & raw logs excluded) | `historical-unbuilt` |
| **Cognition & Aesthetics** | [`pieces/cognition-and-aesthetics/PIECE.md`](pieces/cognition-and-aesthetics/PIECE.md) | 8 remediated E6 working-note papers (affective/cognitive attractors, harmony, aesthetics, living-mind map) | **`historical-working-notes / see DE-21, DE-22`** |

#### Tier-4 Retired Formal Vault (`pieces/formal-retired/`, `RET-01..RET-04`)

Retired `formal/Dao/` wrappers and stitched conjunction bundles (`RET-01` `Dao.Core.Basis`, `RET-02` `Dao.Alignment.BasisPullbacks`, `RET-03` `relationalGenesisMasterTheorem`, `RET-04` spliced `Mechanistic` `"Vs"` bundles) are preserved verbatim under [`pieces/formal-retired/`](pieces/formal-retired/REACTIVATION.md) and indexed in [`archaeology/data/lean_retired.json`](archaeology/data/lean_retired.json) (backed by `refs/salvage/formal-retired/*`). Every retirement passed Gate 1 (all unique witnesses transplanted live with `#[]` zero axioms) and Gate 2 (triple-anchored vault registration). Query in `<0.15s` via `python3 -B -O history/query.py RET-01` or `history/query.py Basis`; follow [`pieces/formal-retired/REACTIVATION.md`](pieces/formal-retired/REACTIVATION.md) before promoting any fragment back into Tier-2 `formal/Dao/`.

### View C · Frozen Explorations (`history/explorations/`)

- [**Frozen Direction-Review Exploration (`explorations/direction-review-20261216/README.md`)**](explorations/direction-review-20261216/README.md) — The complete `2026-12-12 → 2026-12-16` exploration tree (**`4,058` payload files**: `4,048` previously tracked files + `10` sanitized `readers/` blind-review notes; `3,278` standalone `.lean` files; indexed in [`explorations/INVENTORY.json`](explorations/INVENTORY.json)), moved intact from `docs/design/direction-review/` with zero live build dependencies (`wen/` and `empirical/` fixtures extracted prior to move). Raw bytes (`4,048/4,048` tracked files) and intra-directory Markdown links are preserved verbatim; ~58 external relative links pointing out into `docs/`/`COMMONS.md` are intentionally left un-rebased inside this frozen snapshot. **Strictly frozen**: zero new files (across all extensions) may be added inside `history/explorations/direction-review-20261216/`.

### View D · Preserved Unmerged Branch Snapshots (`history/branches/`)

- [**Unmerged Branch Snapshots (`branches/README.md`)**](branches/README.md) — Public-safe pure-text **diff overlays relative to each branch's `merge-base`, not full repo copies**, extracted onto `main` HEAD (**`1,353` files, `16.10 MB`**, SHA-256 verified in [`branches/MANIFEST.json`](branches/MANIFEST.json)) from all 4 historically distinct unmerged branches: `kernel0-20261211/` (`two-keys` + `k0-lean-overlay`), `organizing-action-20261216/` (read-only snapshot alongside the active live branch), `wen4-syntax-metaphor-ops-20261210/`, and `meos1-multi-eig-eos-tube-20261210/`. Query via `python3 -B -O history/query.py --branches <keyword>`.

### View E · Raw Archive & Salvage Index (`RAW-ARCHIVE.md` & `SALVAGE-INDEX.json`)

For the ~3.5 GB raw process/transcript/log/PDF/binary archive that remains untouched in Git tags (`archive/v1-final` and `1,599` `refs/salvage/*` snapshots, **882** unique refs / **832** unique objects, `717` reachable, indexed in [`SALVAGE-INDEX.json`](SALVAGE-INDEX.json) and queryable via `history/query.py --salvage`), see [`RAW-ARCHIVE.md`](RAW-ARCHIVE.md).

### Wave 0 Archived Design Dossiers & Retired Protocols (`2026-12-22`)

Kept outside `history/pieces/` and `history/explorations/` (so pinned manifests and `INVENTORY.json` stay untouched) and covered by [`history/.ignore`](.ignore):

- [**Archived `(C)` Design Dossiers (`design-archive/README.md`)**](design-archive/README.md) — `10` superseded `docs/design/` archives moved intact (`wen4-master-plan`, `dao-ontology-100`, `deep-comb-probe`, `wen-bootstrapping-seed-design`, `wenli-4-plus-k-study`, `wenli-ultimate-form`, `radical-operator-compendium`, `operator-fiber-full-picture`, `formal-spine-review` 22 non-build `.lean` drafts, and `nature-of-wen/exp_{b,b2,c,theory}` prototypes).
- [**Retired 0-Run / 0-Byte Protocol Kits (`retired-protocols/README.md`)**](retired-protocols/README.md) — `4` retired `empirical/human/` kits (`24` files moved intact: `wen-mirror-pilot-v1`, `human-validation-workbench`, `reading-handoff`, `revision-handoff`); active-caller targets (`mir_hw1_*`, `prw_phi_*`, `q14-q15` `live_runs_ledger.jsonl`) remain in place and are explicitly listed there.
- [**`wen/` Legacy Compatibility Archive (`wen-legacy-archive-20261226/README.md`)**](wen-legacy-archive-20261226/README.md) — `16` retired Tier-3 legacy Rust crates (`daoli-wen-skin-legacy`, `daoli-wen4-goal`, `daoli-kernel`, `daoli-stage0`, `daoli-smt`, `daoli-core`, `daoli-elab`, `daoli-goal`, `daoli-spec`, `daoli-cgg` and their `-wasm` crates) plus Wen 3.0 / early Wen 4.0 gates, scripts, tests, frozen v1 micro-kernel wasm, and `legacy.yml` archived intact on `2026-12-26`.

---

## 3. Strict Non-Dependency & Anti-Borrowed-Prestige Rules

1. **Zero live dependency on `history/`**: `formal/`, `wen/`, `mirror/`, and `empirical/` **MUST NEVER** import, `include_str!`, load, or depend at build/runtime on any file under `history/`.
2. **Promote, never link-in-place**: To reuse a historical theorem, algorithm, or test fixture in active work, copy and adapt the minimal verified artifact into its live home (`formal/Dao/`, `wen/`, `mirror/`, or `empirical/`), satisfy all active gates (`formal/layers.toml`, `formal/Dao/Test/Axioms.lean`, `cutover_verify.py`), and record the provenance.
3. **Anti-borrowed-prestige firewall**: Mathematical depth in archived physics, quantum, or learning-theory packages (`UmegakiDPI`, `PalatiniVariation`, `StatisticalLearningBounds`) stands on its own merits (Axis 1) and **must never** be cited as proof of an Alignment claim (Axis 2) without an explicit verified bridge.
4. **Rebuilding the atlas**: After any update to `history/archaeology/data/*.json` or `history/pieces/MANIFEST.json`, rebuild and validate strictly from the repo root:

```bash
python3 -B -O history/archaeology/build_atlas.py --strict
```
