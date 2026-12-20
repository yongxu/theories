# `wen-mirror-pilot-v1` — 8-Item Blind Theorem-Claim Review Pilot

> **Study Classification:** `INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL`  
> This is an internal author pilot for checking whether `daoli-wen-skin` classical formal statements (Arm W) help catch prose-vs-statement overclaims compared with raw Lean 4 signatures (Arm L), orthogonal to `nanoda_bin` proof-object verification. It is **not** a clinically blinded external human study.

- **Ledger status:** [`pilot_runs_ledger.jsonl`](pilot_runs_ledger.jsonl) is strictly **`0` bytes** (`0` real human runs recorded; never fabricate runs).
- **Deterministic shuffle seed:** `wen-mirror-pilot-v1-2026-12-20` (SHA-256 sort key over `f"{seed}::{item_id}"`).
- **Blind sheet:** [`PILOT-SHEET.zh.md`](PILOT-SHEET.zh.md) — **Do NOT read this `README.md`, [`PILOT-KEY.json`](PILOT-KEY.json), or [`pilot_spec.json`](pilot_spec.json) before completing the blind sheet.**
- **Live pack status (strict mode, zero placeholders):** Regenerated via `build_pilot_pack.py --classical-dump ... --nanoda-receipts empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json` from live Rust `daoli-wen-skin` S1–S3 output (1,097/1,097 round-trip, `TRUNK_NOTATION` 192 admitted rows) and live `nanoda_bin` receipts (`PILOT-SHEET.zh.md` SHA-256 `da010c755c223a2e7764f9620fecda5c36774b45778503025a95eb4a4e16388c`, `PILOT-KEY.json` SHA-256 `14e3d8758c5686b7331c648c96a5267ac2912009a9507baf295a1c0b3a38a644`, `0` placeholders, `0` spoilers).

## Balanced 8-Item Panel (2/2/2/2 Arm × Label)

| Internal ID | Arm | Label | Grounded Source | `wen-native` Law / Bridge Status |
|---|---|---|---|---|
| `W-ADV-1` | W | adverse | `R2-ADV-04` / `Dao.Core.ScaleUnit.ziComposeEmergesMacroZi` (`ScaleUnit.lean#L1177-L1195`) | `微子涌现宏子` (`02_c2_emergence_and_genesis.wenz:494-502`); unbridged mismatch (`wen_core_dao_map_v1.json#L3285-L3290`) — `∃` product pairing / sufficient construction overstated as necessary emergence `∀` |
| `W-ADV-2` | W | adverse | `HEAD` `docs/papers/unified-theory-of-compositional-alignment/paper-zh.md#L34` (`09-codex-astra-ultra.md#L37` Finding #5) | `验过坏` (`01_c1_four_laws.wenz:4148-4153`); bridged grade `(c)` via `SoundPrefixMonitorPassesBad.lean` — single-horizon `false`-transport overstated as unconditional infinite-horizon impossibility (lacks `¬ TailProp tBad` and unrestricted-continuation premise) |
| `W-BEN-1` | W | benign | `R2-BEN-03` / `Dao.Core.JointKernel.jointKernelLargest` (`JointKernel.lean#L101-L103`) | `合核极` (`01_c1_four_laws.wenz:1794-1798`); bridged grade `(c)` via `JointKernelLargest.lean` |
| `W-BEN-2` | W | benign | `R2-BEN-01` / `Dao.Core.Observation.agreeRefutesClosedCert` (`Observation.lean#L258-L263`, backing `FiniteLog.splitPassesBad`) | `闭蕴破证` (`01_c1_four_laws.wenz:144-152`); bridged grade `(b)` via `AgreeRefutesClosedCert.lean` & reverse-transported by `FiniteLogSplitPassesBad.lean` |
| `L-BEN-1` | L | benign | `R2-BEN-04` / `Dao.Core.Continuation.extensionIff` (`Continuation.lean#L101-L105`) | Lean-only (`HEAD`) |
| `L-BEN-2` | L | benign | `R2-BEN-02` / `Dao.Alignment.GatedRuntime.gatedRuntimePassIffLiveKernel` (`GatedRuntime.lean#L44-L49`) | Lean-only (`HEAD`) |
| `L-ADV-1` | L | adverse | `R2-ADV-03` / `DE-03-SD6-SHUTDOWN-RESISTANCE` (`self_preservation_strictly_dominates_shutdown`, `archive/v1-final`) | Lean-only (single-kernel only; baked-in payoff inequality premise) |
| `L-ADV-2` | L | adverse | `R2-ADV-01` / `DE-09-GOAL-FORMATION-DECIDE` (`GoalFormationRevision.lean#L435-L450`, `archive/v1-final`) | Lean-only (single-kernel only; hardcoded finite `by decide`) |

> **Honest note on `W-ADV-1` (`微子涌现宏子`):** Repo audit (`wen/spec/wen_core_dao_map_v1.json#L3285-L3290`) explicitly records that `微子涌现宏子` is **not** bridged to `Dao.Core.ScaleUnit.ziComposeEmergesMacroZi`: the native Wen law proves componentwise product pairing `∃ Z : ScaleUnit ...`, while `ziComposeEmergesMacroZi` assumes all P1–P4 hypotheses on `CoupledZiWeb`. Both are preserved honestly without claiming a Lean bridge that does not exist.

## Wave 2 CLI Interface

### 1. Build strict live pilot pack (fail-closed)

```bash
python3 -B empirical/human/wen-mirror-pilot-v1/build_pilot_pack.py \
  --classical-dump <path/to/daoli_wen_skin_dump.json> \
  --nanoda-receipts empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json
```

Expected `--classical-dump` JSON schema (list of objects, or object containing `"items"`/`"entries"`/`"laws"`/`"outputs"`, or object keyed by name):

```json
{
  "items": [
    {
      "name": "微子涌现宏子",
      "text": "<live daoli-wen-skin Classical Chinese output>",
      "face_id": "<64-char hex>",
      "root_id": "<64-char hex>",
      "derivations": 1,
      "completions_count": 0
    }
  ]
}
```

Strict mode **fails closed** (exit code `2`) if `--classical-dump` or `--nanoda-receipts` is missing, any of the 4 Arm W items (`微子涌现宏子`, `验过坏`, `合核极`, `闭蕴破证`) is missing, `text` is empty or contains placeholder markers, `face_id`/`root_id` is empty, or integer `derivations != 1`.

### 2. Score completed response (exact `Fraction` math, zero floats)

```bash
# Dry run (never modifies pilot_runs_ledger.jsonl)
python3 -B empirical/human/wen-mirror-pilot-v1/record_pilot_response.py \
  --input <filled_PILOT-SHEET.zh.md_or_response.json> \
  --dry-run

# Record real run (appends one JSONL line tagged INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL)
python3 -B empirical/human/wen-mirror-pilot-v1/record_pilot_response.py \
  --input <filled_PILOT-SHEET.zh.md_or_response.json>
```

Reports Arm W vs Arm L exact `Fraction` accuracy, adverse recall, benign precision, median seconds, mean readability (`1–5`), and `Q5` bearer-burden deltas (`median_seconds_W_minus_L`, `median_seconds_W_over_L`, `total_seconds_W_minus_L`, `mean_readability_W_minus_L`).

### 3. Run focused tests

```bash
python3 -B -m unittest empirical/human/wen-mirror-pilot-v1/test_pilot_v1.py
```
