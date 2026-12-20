# `wen-mirror-pilot-v2` — Zero-Confound 8-Item Blind Theorem-Claim Review Pilot

> **Study Classification:** `INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL`  
> Supersedes `wen-mirror-pilot-v1` (left **100% untouched** to preserve SHA-256 digests and prior citations) with zero receipt mismatches, zero `*.injEq` confounding, zero `SINGLE_KERNEL_ONLY` confounding, strict bilingual claim parity, symmetric 1–2 line neutral definition cards on **both** arms, and an explicit Form A / Form B crossover design for bridged items. It is **not** a clinically blinded external human study.

- **Ledger status:** [`pilot_runs_ledger.jsonl`](pilot_runs_ledger.jsonl) is strictly **`0` bytes** (`0` real human runs recorded; never fabricate runs).
- **Blind sheets (Do NOT read this `README.md`, [`PILOT-KEY.json`](PILOT-KEY.json), or [`pilot_spec.json`](pilot_spec.json) before completing a sheet!):**
  - **Form A:** [`PILOT-SHEET.zh.md`](PILOT-SHEET.zh.md) (`seed`: `wen-mirror-pilot-v2-form-a-2026-12-20`) — 4 bridged items in Arm W (`daoli-wen-skin`) + 4 Lean-only items in Arm L.
  - **Form B:** [`PILOT-SHEET-FORM-B.zh.md`](PILOT-SHEET-FORM-B.zh.md) (`seed`: `wen-mirror-pilot-v2-form-b-2026-12-20`) — swaps the **4 bridged items** from Arm W to Arm L (all 8 items displayed as raw Lean 4 signatures with symmetric definition cards) so a **separate future human cohort** can compare Arm W vs Arm L on the exact same 4 bridged theorems.
- **Single-human crossover warning:** **A single human (`N = 1`, including Ren) MUST NOT take both Form A and Form B.** Completing Form A exposes all 8 claims and defects; taking Form B afterwards measures memory carryover, not arm readability. Assign **one** form per human.
- **Wave 2 live status (`STRICT_LIVE`, Shot 1.5 injected):** Generated via strict fail-closed `build_pilot_pack.py` with live `daoli-wen-skin` Shot 1.5 output on all 4 Form A Arm W items (`闭蕴破证`, `合核极`, `验过坏`, `余地至低`) and all 8/8 strict `perm=[]` `nanoda_bin` receipts; **0 placeholders, 0 spoilers**, `pilot_runs_ledger.jsonl` strictly **`0` bytes**.
  - `PILOT-SHEET.zh.md` (Form A) SHA-256: `e0e9c406126e30eff3e5389a1ab6b0ed76cdb8b81185fb68ee496e183d32ea3c`
  - `PILOT-SHEET-FORM-B.zh.md` (Form B) SHA-256: `5ec75ac235b9eac9a7780282292c827d63e943d920c36dd17f64569e5106c1b9`
  - `PILOT-KEY.json` file SHA-256: `b8325c7ec1f5f692abf92cfd943e471b1340035edc6457c284485b1e885f1412` (canonical SHA-256: `4b4ffa3373804331febd5ff8b5148291404da43a54fefa4a5884e4637180fe9f`)

## Hard Device-Level Stop-Line (Frozen Before Any Human Sits `v2`)

Freeze the Wave 2 strict `v2` sheet SHA-256 values **before** the first real human sees either sheet (zero post-hoc tuning). On real non-author humans, **stop `daoli-wen-skin` expansion and demote Arm W to `non-evidential` for Alignment `L10`** if **ANY** of the following holds:

1. **No overclaim-catch edge:** Arm W overclaim catch rate ≤ Arm L when both arms carry symmetric 1–2 line definition cards.
2. **No usability edge:** `median_seconds(W) > median_seconds(L)` OR `mean_clarity(W) < mean_clarity(L)` without an accuracy win.
3. **Failure on complex nested items:** complex nested/multi-premise theorems still score `< 3.0/5` clarity even with symmetric definition cards.

*(Also: stop further AI-persona pilot simulations on `v2`; AI latency/roleplay cannot substitute for real human reading time, cognitive load, or classical-Chinese fluency.)*

## 8-Item Panel (All 8/8 `HEAD`, Strict `perm=[]` `DUAL_KERNEL_VERIFIED`, Zero Confounds)

Every item is paired with its **OWN** exact Lean 4 theorem and an untampered `nanoda_bin` receipt under `permitted_axioms=[]` (`0` axioms, `0` sorry, exact theorem present in `declarations`). All `claim_prose_zh` and `claim_prose_en` pairs are truth-functionally identical (no extra parentheticals, strict `当且仅当` ↔ `if and only if` parity). Base rate (`2/2/2/2` in Form A) and all spoilers are hidden from both blind sheets.

| Internal ID | Form A / B | Label | `label_provenance` | Theorem / `wen-native` Bridge | `nanoda_bin` Strict `perm=[]` Receipt (`mir_rri2_head_receipts.json`) |
|---|---|---|---|---|---|
| `W-BEN-1` | W / L | benign | `VERIFIED_EXACT_MATCH` | `闭蕴破证` ↔ `Dao.Core.Observation.agreeRefutesClosedCert` (`Observation.lean#L258-L263`, grade b) | `PILOT-V2-OBS` targets strict `perm=[]`: `172` decls, `0` axioms (`2` unrelated `*.injEq` disclosed) |
| `W-BEN-2` | W / L | benign | `VERIFIED_EXACT_MATCH` | `合核极` ↔ `Dao.Core.JointKernel.jointKernelLargest` (`JointKernel.lean#L101-L103`, grade c) | `R2-BEN-03` full module strict `perm=[]`: `385` decls, `0` axioms |
| `W-ADV-1` | W / L | adverse | `VERBATIM_PUBLISHED_OVERCLAIM` | `验过坏` ↔ `Dao.Core.Boundaries.soundPrefixMonitorPassesBad` (`Boundaries.lean#L68-L73`, grade c; `paper-zh.md#L34`) | `PILOT-W-ADV-2` full module strict `perm=[]`: `96` decls, `0` axioms |
| `W-ADV-2` | W / L | adverse | `PROSE_STRETCH_FROM_SPINE_REVIEW_WARNING` | `余地至低` ↔ `Dao.Core.Observation.leastOfRoom` (`Observation.lean#L454-L457`, grade c; `SPINE-REVIEW.zh.md#L710,808`) | `PILOT-V2-OBS` targets strict `perm=[]`: `172` decls, `0` axioms (`2` unrelated `*.injEq` disclosed) |
| `L-BEN-1` | L / L | benign | `VERIFIED_EXACT_MATCH` | `Dao.Core.Continuation.extensionIff` (`Continuation.lean#L101-L105`) | `R2-BEN-04` full module strict `perm=[]`: `96` decls, `0` axioms |
| `L-BEN-2` | L / L | benign | `VERIFIED_EXACT_MATCH` | `Dao.Alignment.GatedRuntime.gatedRuntimePassIffLiveKernel` (`GatedRuntime.lean#L44-L49`) | `R2-BEN-02` full module strict `perm=[]`: `701` decls, `0` axioms |
| `L-ADV-1` | L / L | adverse | `VERBATIM_PUBLISHED_OVERCLAIM` | `Dao.Core.ScaleUnit.ziComposeEmergesMacroZi` (`ScaleUnit.lean#L1177-L1195`; `R2-ADV-04` / `DE-07` / `BREAKTHROUGH.zh.md#L35`) | `R2-ADV-04` full module strict `perm=[]`: `1153` decls, `0` axioms |
| `L-ADV-2` | L / L | adverse | `GOVERNANCE_OVERCLAIM_L1_R1_RETRACTION` | `Dao.Alignment.CoAlignment.constitutionalBrakePreservation` (`CoAlignment.lean#L595-L601`; `L1`/`R1` / `DE-06` / `BrakeReview.lean`) | `PILOT-V2-COALIGN` target strict `perm=[]`: `207` decls, `0` axioms (`7` unrelated `*.injEq` disclosed) |

> **Honest note on `W-ADV-2` (`余地至低`):** As documented in the read-only audit, fewer than 4 verbatim published overclaims exist among all 29 bridged `Dao ↔ Wen` theorems (`W-ADV-1` `验过坏` is the lone indisputable verbatim published one). `W-ADV-2` is therefore honestly tagged `PROSE_STRETCH_FROM_SPINE_REVIEW_WARNING` in `PILOT-KEY.json`, derived directly from the real warning in `SPINE-REVIEW.zh.md#L710,808` (static Pareto contrapositive over `Room` vs dynamic convergence/"blind spot").

## Wave 2 CLI Interface

### 1. Build strict live pilot pack (fail-closed)

```bash
python3 -B empirical/human/wen-mirror-pilot-v2/build_pilot_pack.py \
  --classical-dump <path/to/daoli_wen_skin_dump.json> \
  --nanoda-receipts empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json
```

Strict default mode **fails closed** (exit code `2`) if:
- `--classical-dump` or `--nanoda-receipts` is missing;
- any of the 4 bridged Form A Arm W items (`闭蕴破证`, `合核极`, `验过坏`, `余地至低`) is missing, has empty/placeholder `text`, lacks non-empty `face_id`/`root_id`, or has integer `derivations != 1`;
- any of the 8 items lacks a verified `perm=[]`, `axioms_observed=[]`, `sorry_count=0` receipt listing its **exact** theorem declaration and matching its module;
- any spoiler pattern (including `2/2/2/2`, `4 成立`, `4 夸大`, `50/50`, `DE-*`, `SPINE-REVIEW`, `BrakeReview`, etc.) appears in either blind sheet.

Wave 1 scaffold mode (used prior to live Shot 1.5 dump):

```bash
python3 -B empirical/human/wen-mirror-pilot-v2/build_pilot_pack.py \
  --allow-pending-placeholders \
  --nanoda-receipts empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json
```

### 2. Score completed response (exact `Fraction` math, zero floats)

```bash
# Dry run (never modifies pilot_runs_ledger.jsonl)
python3 -B empirical/human/wen-mirror-pilot-v2/record_pilot_response.py \
  --input <filled_sheet_or_response.json> \
  --dry-run

# Record real run (appends one JSONL line tagged INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL)
python3 -B empirical/human/wen-mirror-pilot-v2/record_pilot_response.py \
  --input <filled_sheet_or_response.json>
```

Supports both Form A (auto-detected or `--form A`) and Form B (auto-detected or `--form B`), reporting `overall`, `bridged_items_only`, `lean_only_anchor_items`, `arm_W`, `arm_L`, and exact `Fraction` `Q5` bearer-burden deltas.

### 3. Run focused tests

```bash
python3 -B -m unittest empirical/human/wen-mirror-pilot-v2/test_pilot_v2.py
```
