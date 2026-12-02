# Frozen Human Cold-Read Kit Audit

*Audited 2 December 2026 in worktree `p1-p3-synergy` (`c7ec187131`, row `WS2` / `FD`). Read-only audit: zero edits made to `theories/becoming/review/`, `experiments/wenli-reading-transfer/`, or `theories/becoming/ONE-PAGE(.zh).md`.*

---

## 1. Executive Verdict

- **Kit files untouched since `49fa46faa` (`7/9` + `REPAIR-COOP-TRANSFER-KEY.zh.md`):** `review/README.md`, `review/README.zh.md`, `REPAIR-COOP-TRANSFER.md`, `REPAIR-COOP-TRANSFER.zh.md`, `REPAIR-COOP-TRANSFER-KEY.md`, `REPAIR-COOP-TRANSFER-KEY.zh.md`, `PUBLIC-MAP-TRANSFER.md`, and `PUBLIC-MAP-TRANSFER-KEY.md` match both the pinned kit revision `49fa46faa1b5e7a8087ff74aac238a5a240ea7a9` and the original 29 Nov freeze commits (`3d1f69988` EN, `2eecc2b6b` ZH) **byte for byte**.
- **Link integrity (`0` broken links, `0` missing `#anchor` warnings):** Every relative Markdown link and fragment across all audited files resolves cleanly on disk at HEAD (`c7ec187131`).
- **One expected post-pin divergence (`ONE-PAGE(.zh).md`):** Both `theories/becoming/ONE-PAGE.md` and `theories/becoming/ONE-PAGE.zh.md` changed **only in one paragraph (line 49)** after `49fa46faa`, during row `NP` stage B (`0b490ed999`, `e27946baf7`, `df01acb428`), to update renamed module/record IDs (`PeriodicTable` → `ClassicalitySeparations`, `CognitiveFlow` → `ReserveCoupledReading`, `ConcernEmergence` → `OpenConcern`) so live record links resolve on disk.
- **Administration verdict:** Safe to administer from **HEAD** (all live links resolve; `ONE-PAGE(.zh).md` mathematical content is identical to `49fa46faa` except the line-49 names) **or** from `git show 49fa46faa1b5e7a8087ff74aac238a5a240ea7a9` if strict hash identity of `ONE-PAGE(.zh).md` is required (noting that on disk, the pre-NP record filenames in `49fa46faa` were renamed by `e27946baf7`). Minor drift between `ONE-PAGE(.zh).md` and `DIRECTION.md` is documented in §5 below and queued for `FD` *after* cold-read data or Ren's read.

---

## 2. Hash & Revision Verification

Pinned participant kit commit in [`_process/reviews/2026-11-30/SIX-DECISIONS.md`](../../../../reviews/2026-11-30/SIX-DECISIONS.md#L22): `49fa46faa1b5e7a8087ff74aac238a5a240ea7a9`.
Original repair co-op freeze commits cited in `SIX-DECISIONS.md`:
- `3d1f69988` = commit `3d1f6998866ac5b7e38fcefa182626788084a68e` (*"Freeze repair co-op reader transfer case and scoring key"*, 29 Nov 2026).
- `2eecc2b6b` = commit `2eecc2b6b4f3d18a5ad0f544744c4d88db9d72c2` (*"Translate repair co-op transfer exercise and scoring key into Chinese"*, 29 Nov 2026).
*(Note: `3d1f69988` and `2eecc2b6b` are **commit hashes**, not blob hashes; each file's disk SHA-256 and git blob hash match those commits byte for byte.)*

| File | Disk SHA-256 (HEAD `c7ec187131`) | Disk Git Blob | `49fa46faa` Blob | Matches `49fa46faa`? | Matches `3d1f69988` / `2eecc2b6b`? |
|---|---|---|---|---|---|
| `theories/becoming/review/README.md` | `f8ae35624b533bd90341185b981d49cd3a8f5df08b604928e107f45f6826a050` | `5d3e50576` | `5d3e50576` | **YES** | n/a |
| `theories/becoming/review/README.zh.md` | `ca528f1f717e6dbacc4f619d2c56ccf27d5dbb6fc608324aaf3e04d732f233f8` | `411e51d45` | `411e51d45` | **YES** | n/a |
| `experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.md` | `9067c03478e15f856425b3f8c05fc616b49ae03212586e58d9e2caadd6eabff3` | `1b8622f58` | `1b8622f58` | **YES** | **YES** (`3d1f69988`) |
| `experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.zh.md` | `6e341b73eaf2300303fa4fde5dd290e4dcfd220cd72fdb6cc574453120433231` | `24fda9199` | `24fda9199` | **YES** | **YES** (`2eecc2b6b`) |
| `experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.md` | `8591787ac40a12e3722a940d06e3c3d176ed99dc34d1ac309234e31f717aa35b` | `06a954365` | `06a954365` | **YES** | **YES** (`3d1f69988`) |
| `experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.zh.md` *(linked by `review/README.zh.md`)* | `f72688cc1c6f...` *(full checked)* | `24719747f` | `24719747f` | **YES** | **YES** (`2eecc2b6b`) |
| `experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER.md` | `d188ddbd717dcfada8b325985fd89a41a7dca1484f42ada7eba999c37bbc286e` | `07d4d5091` | `07d4d5091` | **YES** | n/a |
| `experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER-KEY.md` | `b98c0ccd80992507d74662b31120a34dfba00ce9c12460c99e6c3cc4efe9dbac` | `776cdb087` | `776cdb087` | **YES** | n/a |
| `theories/becoming/ONE-PAGE.md` | `6297550847a67f72197f7a934af35eab3a4dc76e02d3033c87272abd54d0df42` | `c376d8a61` | `39f8b6aa4` | **NO** (`NP` stage B L49) | n/a |
| `theories/becoming/ONE-PAGE.zh.md` | `9014cc11a169a6f6a1820249772666d5c9096896b03126011923b2d8c51300b2` | `e83615c6d` | `49d0474e5` | **NO** (`NP` stage B L49) | n/a |

---

## 3. Relative Markdown Link & Anchor Check

Checked programmatically across all 9 target files on disk at `c7ec187131`:

| File | Relative Links Checked | Broken File Paths | Missing `#anchor` Warnings | Notes |
|---|---:|---:|---:|---|
| `theories/becoming/review/README.md` | `52` | `0` | `0` | `#first-attempt` & `#what-is-asked` anchors present |
| `theories/becoming/review/README.zh.md` | `48` | `0` | `0` | `#first-attempt` & `#请审什么` anchors present |
| `experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.md` | `0` | `0` | `0` | Self-contained plain text + table |
| `experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.zh.md` | `0` | `0` | `0` | Self-contained plain text + table |
| `experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.md` | `0` | `0` | `0` | Self-contained scoring rubric |
| `experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER.md` | `0` | `0` | `0` | Self-contained plain text + table |
| `experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER-KEY.md` | `4` | `0` | `0` | `../../theories/becoming/ONE-PAGE.md`, `PUBLIC-MAP-TRANSFER.md`, `../../sources/.../2026-11-27-cold-read-and-prototype-promotion.md`, `README.md#questions-and-actions` all resolve |
| `theories/becoming/ONE-PAGE.md` | `93` | `0` | `0` | `NP` stage B updated record links on L49 |
| `theories/becoming/ONE-PAGE.zh.md` | `89` | `0` | `0` | `NP` stage B updated record links on L49 |

---

## 4. Copyable Response Form & EN / ZH Parity Audit

### 4.1 Copyable First-Attempt Form (`review/README.md` L14–21 vs `review/README.zh.md` L14–21)

| # | English Field (`review/README.md`) | Chinese Field (`review/README.zh.md`) | Parity & Coverage Check |
|---:|---|---|---|
| 1 | `Language used` | `作答语言` | Exact 1-to-1 parity |
| 2 | `Prior exposure to the map or case` | `此前对这张图或这个案例的接触情况` | Exact 1-to-1 parity |
| 3 | `First answer (verbatim)` | `首次作答原文` | Exact 1-to-1 parity |
| 4 | `What I could verify` | `我能核实什么` | Exact 1-to-1 parity |
| 5 | `Where I got stuck` | `我卡在哪里` | Exact 1-to-1 parity |
| 6 | `Help I received` | `我得到了什么帮助` | Exact 1-to-1 parity |

- **Completeness check against `SIX-DECISIONS.md` L22:** Covers all required items (*prior exposure, what they could verify, where they got stuck, any help, verbatim first answer before opening key*).
- **Minor administrative note (if used for `PUBLIC-MAP-TRANSFER.md`):** `PUBLIC-MAP-TRANSFER-KEY.md` L7 asks an attempt record to identify `commit, reader type (human or AI), prior familiarity, assigned materials and language`. The administrator collecting a `PUBLIC-MAP-TRANSFER` run should record `commit`, `reader type`, and `assigned materials` alongside the 6-field form.

### 4.2 EN / ZH Kit Parity Across Files

- **`review/README.md` (`67` lines) vs `review/README.zh.md` (`67` lines):** Exact section-by-section parity. Link count differs only in the top header bar (`17` EN nav links vs `13` ZH nav links, standard site-wide nav pattern). Line 25 of `review/README.zh.md` properly marks `[两张裁切台（英文）]` and `[评分标准（英文）]` as English-only because `PUBLIC-MAP-TRANSFER(.md/-KEY.md)` have no `.zh.md` translations.
- **`REPAIR-COOP-TRANSFER.md` (`26` lines) vs `REPAIR-COOP-TRANSFER.zh.md` (`26` lines):** Exact 1-to-1 parity across story numbers (`12` weekly repairs, `1` specialist slot, Elm `Wheels`/`Gears`, Quay `Wheels`/`Wheels`, `4` routine drop-in repairs), constraints, and all `5` numbered prompts + final reading-passage question.
- **`ONE-PAGE.md` (`55` lines) vs `ONE-PAGE.zh.md` (`55` lines):** Exact structural parity across all `55` lines; minor EN/ZH phrasing note on line 13 (`ONE-PAGE.zh.md` L13 includes the explicit alignment sentence *"力求这样一种对齐：人与 AI 赖以延续的，始终及时地对他们怎样一同选择造成差别；塑造他们怎样选择，也不成为他们为之而选的"*, whereas `ONE-PAGE.md` L13 links directly to `[why this matters]` and places that wording in line 49/README).

---

## 5. `ONE-PAGE(.zh).md` Drift Relative to `DIRECTION.md` (and `AGENTS.md` / `DW`)

Because `ONE-PAGE(.zh).md` is part of the frozen participant kit, **do not edit it before or during the frozen first-attempt baseline**, but note these exact points for post-cold-read `FD` consolidation (or Ren's read):

1. **Pre-28-Nov "three cooperating layers" phrasing (`ONE-PAGE(.zh).md` line 49):**
   - *Current:* *"The programme stands in three cooperating layers ([direction](../../_process/DIRECTION.md)): coupled adaptive alignment dynamics; a `0`-axiom Lean core..., an isolated Mathlib periphery...; and wisdom... plus 生生 across `not_entails`."*
   - *Drift vs `DIRECTION.md`:* `DIRECTION.md` was upgraded on 28 November to **3 Strata + 2 Firewalls + 1 Orthogonal Plane** (with the four faces `理 · 用 · 公 · 道` seated across them).
2. **Missing 2 Dec updates (`DIRECTION.md` lines 8 & 44):**
   - Does not yet state the **2 Dec immanent causal-flow & cross-scale pass-through foundation** (`2026-12-02-immanent-causal-flow-and-pass-through.md`).
   - Does not yet mention `FS1–FS4` / `CL2–CL6` / `EV20–EV29` / `RT` Stage 2 `TIE` or Priority 4 (`OB1–OB2`, pending train). (Understandable for a 1-page intro, and deliberately excluded from the frozen baseline.)
3. **Stale link label on line 49 (`ONE-PAGE.md` & `ONE-PAGE.zh.md`):**
   - Link text still reads `[cognitive flow]` / `[认知流]` while pointing to `results/records/reserve-coupled-reading.md` (renamed in `NP` stage B).
4. **Minor `DW` subject-object phrase on line 11 (`ONE-PAGE.md`):**
   - `"so languages, people, and AI can see the way together"` (`DW` flagged `"see the way"` as subject-object framing).
5. **Minor reading-time label mismatch vs `README.md`:**
   - `ONE-PAGE.md` line 7 says `"Sixteen to twenty minutes to read"` (which matches `README.md` line 27 `(16–20 minutes)`).

---

## 6. Readiness Checklist for Human Administration

- [x] `theories/becoming/review/README.md` & `README.zh.md` verified byte-identical to `49fa46faa`.
- [x] `REPAIR-COOP-TRANSFER.md`, `REPAIR-COOP-TRANSFER.zh.md`, `REPAIR-COOP-TRANSFER-KEY.md`, `REPAIR-COOP-TRANSFER-KEY.zh.md` verified byte-identical to `49fa46faa` and `3d1f69988` / `2eecc2b6b`.
- [x] `PUBLIC-MAP-TRANSFER.md` & `PUBLIC-MAP-TRANSFER-KEY.md` verified byte-identical to `49fa46faa`.
- [x] `0` broken links and `0` missing `#anchor` warnings across all audited files at `c7ec187131`.
- [x] Copyable 6-field response forms complete and symmetric in EN and ZH.
- [ ] **Action when administering:** Instruct participant to open *only* `ONE-PAGE(.zh).md` + `REPAIR-COOP-TRANSFER(.zh).md`, save the 6-field form verbatim **before** opening `REPAIR-COOP-TRANSFER-KEY(.zh).md`, and record the checkout commit (`c7ec187131` or `49fa46faa`) in the evaluation log.
