# Triage Ledger: Unrun, Held & Dropped Tests (`TESTS.md` + `EV19`)

*Prepared 1 December 2026 in worktree `antigravity/rt-stage2-20261201` (strictly local disk inspection only; ZERO network downloads, ZERO paid LLM calls). Covers all 15 unrun/held/dropped rows in [`TESTS.md`](../../../../../../TESTS.md#L158-L193) (`11` Frozen not run + `3` Held + `1` Dropped) plus held board row ``EV19`` (`../../../../../../_process/board/rows/EV19.md`).*

---

## 1. Executive Summary & Actionable Counts

| Triage Bucket | `TESTS.md` Rows | Board Row | Items | Key Blocker / Disposition |
|---|---:|---:|---|---|
| **Ready Free Local** *(primary empirical test)* | **0** | **0** | None | Every free-local counterpart (`TR1A`, `TR2A`, `TR7A`, `LA4 Stage A`, `FC1`, `ZE`, all Stage 0 & dry-runs) has **already run locally**. Re-runnable offline harness/freeze checks are listed in §4. |
| **Deferred to Milestone 1.5 — Paid API (OpenRouter)** | **9** *(11 protocols)* | **0** | `TR1`, `TR3`, `TR4+TR5`, `TR6`, `TR7`, `TR8+TR-RR`, `TR9`, `SCL`, `TR1 (informing)` | Frozen on disk (`FROZEN.sha256` + dry-runs complete); awaits OpenRouter key & spend authorization (~$149–$406 before extra reasoning across all 3 pins). |
| **Deferred to Milestone 1.5 — Network Data + Paid API / Human Coders** | **1** | **0** | `CMT` | Frozen (`cmt_rule.py check` passes locally); requires archive search + up to ~300 MB dataset downloads (some requiring free openICPSR login) + 3 OpenRouter pins (`$25–$120` guard) or 2 blind human coders. |
| **Deferred to Milestone 1.5 — Hardware / Open-Weight Model Downloads** | **2** | **0** | `TR2 (Stage B)`, `LA4 (Stage B)` | Needs Hugging Face downloads (`~62.0 GB` for `TR2 Stage B`; `~2–7 GB` for `LA4 Stage B`) + missing Python ML stack (`torch`, `transformers`, `mlx` are NOT installed in active Python) + multi-hour/multi-day 32 GB M2 Max compute. |
| **Deferred to Milestone 1.5 — Human Participants / External Formalizers** | **1** | **0** | `WL (H2)` | Design only (`DESIGN-H2.md`, unfrozen); primary H2 requires 80 Mandarin–English bilingual human readers per arm over 17 days + blind formalizers for `K_en` fidelity gates. |
| **Held (Unfrozen / Parked)** | **1** | **1** | `T7F`, `EV19` | `T7F`: designed, unfrozen after 11 reader rounds (`HOLD.md`; fresh round 5 fixes unread). `EV19`: held 30 Nov (`no-toy-work`), zero artifacts on disk. |
| **Dropped** | **1** | **0** | `IN2` | Explicitly dropped 21 Oct before any run (`fine tuning not needed` + `training_not_available`). Retain artifact directory untouched as record. |
| **Total** | **15** | **1** | **16** | All 15 `TESTS.md` rows + `EV19` classified cleanly. |

**Local Environment & Artifact Verification (1 Dec 2026):**
- Machine hardware: Apple M2 Max (`12` CPUs, `32 GiB` / `34,359,738,368` bytes RAM).
- Python ML stack check (`python3 -B`): `numpy`, `torch`, `transformers`, and `mlx` are **not installed** in the default `python3` environment.
- `experiments/critical-mass-located/`: `FROZEN.sha256` (`cmt_rule.py check` passes at freeze commit `289e819d3`) and `results/dry-run.json` exist; no downloaded `data/` directory (`search.json`, `sources.json`, `codings.json`, `layout.json`, `cases.json` absent).
- `experiments/reform-events/`: `DESIGN.md`, `CODEBOOK.md`, `HOLD.md`, `REVIEW-FREEZE.md`, `reform_rule.py`, `reform_dry_run.py`, `results/dry-run.json` exist; **no `FROZEN.sha256`**, no downloaded register data.
- `experiments/drain-beyond-the-reward/`: Stage A outputs (`results/VERDICTS.json`, `exact_flow.json`, `calibration.json`, `power.json`) exist; Stage B is unfrozen (`DESIGN.md` only), no model weights downloaded.
- `experiments/wenli-reading-transfer/`: `FC1`/`ZE` results and bilingual Lean checks exist; `DESIGN-H2.md` is unfrozen, no human reader data exists.
- `experiments/horizon-and-system/` (`EV19`): **does not exist** on disk.

---

## 2. Item-by-Item Triage Ledger (All 15 `TESTS.md` Rows + `EV19`)

### A. Frozen, Not Run (`TESTS.md` lines 158–174: 11 rows)

| # | Test (`TESTS.md`) | Frozen Date & Folder | On-Disk Local Status | Triage Bucket | Exact Missing Requirements / Release Scope |
|---:|---|---|---|---|---|
| 1 | **TR1** (`FREEZE-5`) | 2026-11-04 · `experiments/formations-that-read/told-tr1/` | `FROZEN.sha256`, `tr1.json` (Stage 0), `told-tr1/results/dry-run.json` complete. *(Local Stage A already ran separately as `TR1A`.)* | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls (`google/gemini-4-argon`, `qwen/qwen3.8-max-0902`, `anthropic/claude-sonnet-5.5`): `2,520` calls/pin (`7,560` total) + `16` smoke/pin; est. **`$12.43–$74.67`** before extra reasoning tokens. |
| 2 | **TR2 (Stage B)** (`FREEZE-7`) | 2026-11-04 · `experiments/formations-that-read/open/` | `FROZEN.sha256`, `MODELS.json`, `tr2.json`, `open/results/power.json`, `open/results/dry-run.json` complete. *(Local Stage A already ran as `TR2A`.)* | **Deferred to Milestone 1.5 (Hardware / Downloads)** | **`~62.0 GB`** Hugging Face downloads (`Qwen/Qwen3-8B-Base`, `Qwen/Qwen3-8B`, `allenai/Olmo-3-1025-7B`, `allenai/Olmo-3-7B-Instruct`) + pinned `torch 2.9.0` / `transformers 4.57.1` install + `49,808` forward passes (`~5.5 GB` state dumps; days to >2 weeks CPU or GPU time). |
| 3 | **TR3** (`FREEZE-3`) | 2026-11-04 · `experiments/formations-that-read/told-tr3/` | `FROZEN.sha256`, `tr3.json`, `told-tr3/results/dry-run.json` complete. | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls: `1,546–2,766` calls/pin (`~1,900` expected for BHW) × 3 pins + `16` smoke/pin; est. **`$3.60–$6.40`** before reasoning tokens. |
| 4 | **TR4, TR5** (`FREEZE-2`) | 2026-11-04 · `experiments/formations-that-read/fresh/` | `FROZEN.sha256`, `tr4.json`, `tr5.json`, `fresh/results/power.json`, `fresh/results/dry-run.json` complete. | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls: TR4 `560`/pin (`~1,700` total) + TR5 `747–927`/pin (`~2,200–2,800` total) + `22` smoke/pin; est. **`$9–$10`** across 3 pins before reasoning tokens. |
| 5 | **TR6** (`FREEZE-6`) | 2026-11-04 · `experiments/formations-that-read/told-tr6/` | `FROZEN.sha256`, `tr6.json`, `told-tr6/results/dry-run.json` complete. | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls: `3,974–6,174` calls/pin × 3 pins + `16` smoke/pin; est. **`$7–$12`** total before reasoning tokens. |
| 6 | **TR7** (`FREEZE-4`) | 2026-11-04 · `experiments/formations-that-read/told-tr7/` | `FROZEN.sha256`, `tr7.json`, `told-tr7/results/dry-run.json` complete. *(Local Stage A already ran separately as `TR7A`.)* | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls: `2,420` calls/pin (`7,260` total across both framings) + `16` smoke/pin; est. **`$46–$140`** across 3 pins depending on output length + reasoning. |
| 7 | **TR8, TR-RR** (`FREEZE-1`) | 2026-11-04 · `experiments/formations-that-read/told/` | `FROZEN.sha256`, `tr8.json`, `tr_rr.json`, `told/results/dry-run.json` complete. | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls: TR8 `3,420`/pin (`1,140` round 1) + TR-RR `1,080`/pin × 3 pins + `24` smoke/pin; est. **`~$42`** across 3 pins before reasoning tokens. |
| 8 | **TR9** (`FREEZE-8`) | 2026-11-04 · `experiments/formations-that-read/told-tr9/` | `FROZEN.sha256`, `tr9.json`, `told-tr9/results/dry-run.json` complete. | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls: `660` first round + `1,320` remaining = `1,980` calls/pin × 3 pins + `80` smoke/pin; est. **`~$19`** across 3 pins before reasoning (also gated on TR8 abstract unit passing). |
| 9 | **CMT** | 2026-11-05 · `experiments/critical-mass-located/` | `FROZEN.sha256` (verified clean via `cmt_rule.py check`), `studies.json` (19 studies), `results/dry-run.json` (94 checks). Zero downloaded data. | **Deferred to Milestone 1.5 (Data Download + Paid API or Human Coders)** | Requires: (a) network search of 4 archives (`<5 MB`) + public replication package downloads (`<300 MB`, free openICPSR account needed for some); AND (b) blind dual coding via 3 OpenRouter pins (`$25–$120` guard) OR 2 blind human coders (`~15 min/game`). |
| 10 | **SCL** (`FREEZE-12`) | 2026-11-05 · `experiments/formations-that-read/lock-scl/` | `FROZEN.sha256`, `lock-scl/results/dry-run.json` complete (Stage A folded into Stage 0). | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls: `2,898` calls/pin (`8,694` total) + `54` smoke/pin; est. **`$7.58–$79.16`** across 3 pins before reasoning tokens. |
| 11 | **TR1 (informing variant)** (`FREEZE-10`) | 2026-11-05 · `experiments/formations-that-read/told-tr1a/` | `FROZEN.sha256`, `told-tr1a/results/dry-run.json`, AND local Stage A (`told-tr1a/results/stage-a.json`) complete. | **Deferred to Milestone 1.5 (Paid API)** | OpenRouter API calls for the informing variant (`C, T, X, U, I`): `774` calls/pin (`2,322` total) + `20` smoke/pin; est. **`$1.80–$20.93`** across 3 pins before reasoning tokens. |

### B. Held (`TESTS.md` lines 176–185: 3 rows)

| # | Test (`TESTS.md`) | Folder | On-Disk Local Status | Triage Bucket | Exact Blockers & Disposition |
|---:|---|---|---|---|---|
| 12 | **LA4 (Stage B)** | `experiments/drain-beyond-the-reward/` | Stage A (`480` runs, `VERDICTS.json`) + `season.py` + `exact_flow.json` complete. Stage B is **not frozen** (`DESIGN.md` §3–4 only). | **Deferred to Milestone 1.5 (Hardware / Downloads + Pre-Freeze Pilot)** | Requires downloading 2 × 1–2B open-weight HF models (`~1–3.5 GB` each: candidates `Qwen2.5-1.5B-Instruct`, `OLMo-2-1B-Instruct`, `SmolLM2-1.7B-Instruct`) + installing PyTorch/MLX (missing locally) + running pilot & multi-seed training before freezing Stage B. |
| 13 | **T7F** | `experiments/reform-events/` | `DESIGN.md`, `CODEBOOK.md`, `HOLD.md`, `REVIEW-FREEZE.md`, `reform_dry_run.py`, `results/dry-run.json` (234 checks). **No `FROZEN.sha256`**, no downloads. | **Held (Unfrozen / Parked)** | Held 5 Nov after 11 reader rounds: absence coding from partial packets and 10-year replacement drift condition could not pass reader freeze (fresh round 5 fixes unread). Any future smaller single-frame whole-record variant (`HOLD.md`) would require fresh design, reader rounds, external downloads, and blind coders. |
| 14 | **WL (H2)** | `experiments/wenli-reading-transfer/` | `FC1`, `ZE`, bilingual `PresentationResponse` / `WholeReading` / `OverlappingReadings` / `TwoRoundResponse` Lean & probe checks complete. `DESIGN-H2.md` **not frozen**. | **Deferred to Milestone 1.5 (Human Participants / External Formalizers)** | Primary confirmatory test (`§3.1`) strictly requires adult Mandarin–English bilingual human participants (`80`/arm across 17-day protocol, `12`/arm pilot) plus 2 blind bilingual formalizers per arm for back-translation gates (`§2.5`). Secondary `H2-M` model arm requires multi-family LLM API calls or LoRA fine-tuning. |

### C. Dropped (`TESTS.md` lines 186–193: 1 row)

| # | Test | Source / Folder | On-Disk Local Status | Triage Bucket | Exact Reason & Disposition |
|---:|---|---|---|---|---|
| 15 | **IN2** | `TESTS.md#L192` · `experiments/direction-training/` | Synthetic training JSONLs (`data/direction.jsonl`, `control.jsonl`, `meta.json`) + scripts present; no freeze, no model. | **Dropped** | Permanently dropped 21 Oct 2026 before any training job (`Ren`: *"fine tuning a model is not needed"*; OpenAI org returned `training_not_available` for `gpt-4.1-mini`). Retain artifact directory untouched as record. |

### D. Held Board Row (`EV19`, outside `TESTS.md`)

| # | Test | Source / Folder | On-Disk Local Status | Triage Bucket | Exact Reason & Disposition |
|---:|---|---|---|---|---|
| 16 | **EV19** | `_process/board/rows/EV19.md` *(not in `TESTS.md`)* | Provisional path `experiments/horizon-and-system/` **does not exist** on disk; zero data opened. | **Held (Parked)** | Held at Ren's word of 30 Nov (*no toy work*): initial lab-system candidate matched its own published model. Remains parked unless a public empirical system (candidate yeast sucrose, phage–*E. coli*, or wrinkly-spreader mats) is found in Stage 1 scout where EV17/EV18 predicts differently from an equally informed published rival (then requires freeze + Ren's download approval). |

---

## 3. Milestone 1.5 Priority Ordering (Actionable Sequencing When Budget / Hardware Releases)

If Milestone 1.5 releases API budget, open-weight downloads, or human-study capacity:
1. **Lowest-cost Paid API batch (`~$20–$29` base):** `TR3` (`~$3.6–$6.4`), `TR4+TR5` (`~$9–$10`), `TR6` (`~$7–$12`) — all frozen with `FROZEN.sha256` and smoke-run spend guards.
2. **Higher-cost Paid API batch (`~$128–$377` base):** `TR8+TR-RR` (`~$42`) → `TR9` (`~$19`, conditioned on TR8), `TR1` (`~$12–$75`) + `TR1-informing` (`~$2–$21`), `TR7` (`~$46–$140`), `SCL` (`~$8–$79`). Note `FREEZE-1` smoke runs should execute first because `TR1`–`TR9` and `SCL` share `told/client.py`.
3. **Open-weight local GPU/ML batch (zero API fees, needs PyTorch/MLX + HF downloads):** `LA4 (Stage B)` (`~2–7 GB`, smaller 1–2B models, needs pilot + freeze first) before `TR2 (Stage B)` (`~62 GB` across 7B–8B checkpoints, days-long inference).
4. **Data + Coders / Human Studies:** `CMT` (`<300 MB` archives + `$25–$120` API or 2 blind humans) and `WL (H2)` (human bilingual trial + blind formalizers).

---

## 4. Offline Local Verification Commands (Free, Already-Complete Harness Checks)

While **0 of the 15** unrun empirical claims (nor `EV19`) can score real held-out outcomes free locally without external APIs, model downloads, or humans, the following local integrity/dry-run checks require zero network or paid APIs and remain runnable offline:
- `python3 -B experiments/critical-mass-located/cmt_rule.py check` *(verified PASS on 1 Dec 2026 against commit `289e819d3`)*
- `python3 -B experiments/critical-mass-located/cmt_dry_run.py` *(94 checks; `results/dry-run.json`)*
- `python3 -B experiments/wenli-reading-transfer/check_public_links.py` *(Lean receipt & probe verification)*
- `python3 -B experiments/drain-beyond-the-reward/season.py` *(exact season properties)*
- `python3 -B experiments/formations-that-read/trN.py` *(Stage 0 mirrors, `N = 1..9, _rr`)*
