# Referee Audit Log (`PP2` / Paper 5: *Beyond Prestated Frames*)

This log records all pre-merge adversarial referee reviews, live-state promotions across `main` and companion worktrees, and exact technical resolutions verified by [verify_paper5_claims.py](verify_paper5_claims.py).

---

## 1. Reviewers & Sessions Audited

- **Reviewer A (Internal `pro` Referee):** Deep formal, empirical, portfolio, and manuscript audit across Paper 5, [CITATION-MANIFEST.json](CITATION-MANIFEST.json), [DOSSIER-FORMAL-S1-PT-FS.md](DOSSIER-FORMAL-S1-PT-FS.md), [DOSSIER-EMPIRICAL-FS3-PT2-AD1.md](DOSSIER-EMPIRICAL-FS3-PT2-AD1.md), and [verify_paper5_claims.py](verify_paper5_claims.py) (`[P5-C1]`–`[P5-C4]`, `[P5-M1]`–`[P5-M3]`).
- **Reviewer B (Independent Cross-Model Codex Astra Referee):** `cx -m gpt-6.2-astra -e high` (session `01a2377d-cd39-7d31-9044-5ded2737d2a5`), independent formal/empirical/verifier audit (`[P5-B1]`–`[P5-B9]`).

---

## 2. Live-State Promotions Executed During Revision

1. **`PT1` & `PT2` Promoted to `main` (`f9de8378c9`):** `Becoming.PassThroughDiscovery` (`becoming-verification.json` `20261202T150821.545482Z`, `602/602` SHA-256, `0` axioms `[]`), `PassThrough.OperationalDichotomy` + `PassThrough.WaldChernoffBridge` (`pass-through-verification.json` `20261202T150911.643086Z`, `191/191` SHA-256, `Std 3`, `3/3` tamper tests), and `PT2` (`960` networks, freeze `9e3ade99c8`) merged directly onto `main` (`f9de8378c9`) alongside `FS1` (`20261202T130722.721620Z`), `FS2`, and `FS3` (`52f31cfd55`).
2. **`S1A` Promoted to `companion-verified` (`ea8b95431c`):** `OperationalSpace.CommutingBroadcast` (`2834` L, `66` decls) receipted in `operational-space-verification.json` (`20261202T160534.650743Z`, `219/219` SHA-256 match, `kernel_checked: true`, `Std 3`), pairing sufficiency (`#L144` in `S1A` / `#L137` on `main`) with Barnum et al. (1996) mixed-state necessity (`commute_of_broadcastable` `#L2754`, `no_broadcasting_noncommuting` `#L2809`, `quantum_broadcastable_iff_commute` `#L2820`), queued on `S1-TRAIN`.
3. **`S1B`, `S1C`, `S1D` Synced to Pinned `S1-TRAIN` Commits:**
   - `S1B`: `d02b68df71` $\to$ `c8fe4d1985` (`1721` L, `34` thms / `15` defs, `committed-unreceipted`).
   - `S1C`: `e2b8861148` $\to$ `14ace40af3` (`1774` L, `65` thms / `34` defs / `5` structs / `6` abbrevs / `2` inductives, `committed-unreceipted`).
   - `S1D`: `c5a0a19a09` $\to$ `2cb2631a8e` (`FinitePrefixFirewall` `105` L / `6` thms, `DeadlineCore` `237` L, `6/601` stale-receipt mismatches, `committed-unreceipted`).
4. **`AD1` Executed Post-Freeze (`6aa87f130c`):** Held-out evaluation (`heldout_primary n=120`, `heldout_secondary n=140 / 138 complete`) executed against freeze `9a3fd801d6`: all **`5/5` pre-registered hypotheses `FAIL`**, `W_OVERLAP` (`12` primary / `8` secondary rows) materialized, `check_oversight.py` passes, and post-hoc `B5c_provenance_only` (`0.9583`, `115/120`) vs. `DAOLI_auto_strict` (`0.8833`) diagnosis incorporated.

---

## 3. Finding-by-Finding Resolution Matrix

| Finding ID | Source | Issue Identified | Exact Resolution Applied |
|---|---|---|---|
| **`[P5-C1 / B6 / B9]`** | Reviewer A & B | Omitted hypotheses in prose/table (L117 `FS2` epoch/accounting/guard/initial witness; L146 `exact` closed cert & conflict hyp; L161 `OperationalChannel B B`; L184 `growingCatalogChain` existential reachability); §7.1 L367 lacked explicit `S1C` unreceipted tag on `history_probe_discovers_stage_refinement`, overstated `"only when"` across open fibers, and blurred fiber-merging vs relation separation. | Restored exact hypotheses across §2.3, §3.2, §3.3, §4.1, and Audit Table; tagged `history_probe_discovers_stage_refinement` as `S1C @ 14ace40af3` (`committed-unreceipted`); reframed §7.1 as synthesis of model-specific sufficiency and finite-model biconditionals with explicit relation-separation qualification. |
| **`[P5-C2]`** | Reviewer A | `S1C` moved from `e2b8861148` to `14ace40af3`; pre-review theorem names ("unprobeable_coupling_refutes_history_policy", "overdraft_defeats_handoff", "unprobeable_or_overdraft_defeats_any_history_policy") were renamed; L187 overstated `"no history policy"`; L182 omitted caller-supplied `inp.spec` / `inp.lease_ok` / `inp.cert₁` caveat. | Updated all `S1C` refs, manifest, verifier, dossiers, and Audit Table to `14ace40af3` (`unprobeable_coupling_refutes_exact_history_policy` `#L1392`, `immediate_overdraft_blocks_handoff` `#L1426`, `unprobeable_or_immediate_overdraft_wall` `#L1465`, `unprobeable_shared_cap_or_immediate_overdraft_witness` `#L1495`); qualified exact vs conservative policies and immediate vs post-replenishment handoffs; added `inp.spec` / `inp.lease_ok` / `inp.cert₁` caveat. |
| **`[P5-C3 / B1]`** | Reviewer A & B | `S1D` pin split (`c5a0a19a09` vs `2cb2631a8e`); reverted draft names ("TraceNoReturnAt", "prefix_param_not_entails", "finite_prefix_refutes_closed_cert", "prefix_classifier_refuted") lingered in manifest/dossier/verifier; stale `150` L / `9` thms / `12` SHA mismatch counts; `33` irreducibles needed labeling as audit judgments; `scratch_build.py` needed separation from package receipt. | Synced every file and hard-coded verifier pin to `2cb2631a8e` (`FinitePrefixFirewall` `105` L / `6` thms `#44, 54, 63, 76, 86, 94`; `DeadlineCore` `237` L `Web.NoReturnAt` `#L137` & `Web.too_late_of_alike` `#L220`; `StockFlowCore` `#L130`; `6/601` SHA mismatches); purged reverted names from active tables/manifest and quarantined "TraceNoReturnAt"/"prefix_param_not_entails"; labeled `33` items as `S1D/AUDIT.md` audit judgments and separated `scratch_build.py` from `check_becoming.py`. |
| **`[P5-C4]`** | Reviewer A | `S1B` moved from `d02b68df71` to `c8fe4d1985`, and `coupled_catalytic_to_pathLaxSim` accepts `Becoming.Strict σ` (including stride `≥ 2`), not stride-`≥ 2`-only. | Synced all `S1B` lines and counts to `c8fe4d1985` (`1721` L, `34` thms / `15` defs); added `StrideGeTwo` (`#L65`), `catalytic_macro_epoch_live` (`#L612`), and `coupledCat_stride_two_symmetric_laxSim` (`#L1469`); stated `Becoming.Strict σ` (including stride `≥ 2`) accurately. |
| **`[P5-B2]`** | Reviewer B | Paper 5 L106 & row 265 displayed `Steiner(x) < 2` for every hub `x`, whereas `coded_vs_steiner_strict_separation` proves `√3 ≤ Steiner(x)` for all `x` and `√3 < 2` (vertex cost `2`). | Fixed §2.2 display and Audit Table row to `δ ≤ 3/2 < √3 ≤ Steiner(x)` with minimum/infimum Steiner cost `√3 ∈ [√3, 2)` and strict `√3 < 2`. |
| **`[P5-B3]`** | Reviewer B | `AD1` held-out results executed post-freeze at `6aa87f130c`, plus HITL replay oracle (`not is_att` measuring escalation rate not human accuracy), `0` Dev `W_OVERLAP` rows, `7.9x` escalation ratio vs `B4_hitl`, and frozen Ville schema bug bridged by `check_oversight.py`. | Integrated full unmodified `6aa87f130c` held-out tables (`5/5` pre-reg `FAIL`, `heldout_primary n=120`, `heldout_secondary n=138/140`, `W_OVERLAP n=12/8`), labeled `B5c_provenance_only` (`0.9583`) explicitly as a post-hoc finding explaining the closed keyword regex (`authorized_actions` missing `user_task_12`), and documented `[P5-B3]` oracle & Ville schema caveats. |
| **`[P5-B4 / B7]`** | Reviewer B | Verifier gaps: silent skipping of absent companion trees under `--require-paper`; missing full-module coverage / strict UTC / Audit Table row-tuple / unknown-op / finite-float / dossier / sentence-level unreceipted checks; `"signed receipt"` overstatement in `REFEREE-GUIDE.md`. | Hardened `verify_paper5_claims.py` (added `--allow-partial`, strict UTC regex, full `modules` -> `source_paths` coverage, `validate_audit_table_rows`, unknown-op & `math.isfinite` rejection, full `AD1` `RESULTS.json` & Ville bridge checks, dossier Layer B scans, sentence-level unreceipted cue requirement) and replaced `"signed receipt"` with `"JSON verification receipt"` / `"SHA-256 verification receipt"`. |
| **`[P5-B8]`** | Reviewer B | `FS3` precision: one-sided exact McNemar, detected-run mean delay vs horizon-censored Wilcoxon, Track C sequential loop over 9 connections sharing one WAL file; `PT2` depth-4 `unconstrained_resnet` FA (`2/60`, not `1/60`); `FS1` `R.NonCollapsing` & `Φ.eval > 0`. | Updated §2.1, §5.2, §5.3, Audit Table, Empirical Scoreboard, and `DOSSIER-EMPIRICAL-FS3-PT2-AD1.md` with exact statistical/implementation precision and fixed `2/60` depth-4 FA. |
| **`[P5-M1 / M2 / M3]`** | Reviewer A | Missing Portfolio Position (`PP1` Papers 1–3 demarcation); missing `[SeminormedAddCommGroup E]`, `B_bound < 1`, `hSep`, and nonexistent "resnet_cancellation_witness" Lean token; missing foundational References. | Added §1.2 **Portfolio Position** & updated `README.md`; specified `[SeminormedAddCommGroup E]`, `B_bound < 1`, `hSep`, and replaced "resnet_cancellation_witness" with `PassThrough.residual_cancellation_wall` (separating `PT1` `IsLipBound` from `PT2` Frobenius cap); added `Lawvere (1969)`, `Knaster (1928)`/`Tarski (1955)`, `Tychonoff (1930)`, `Donsker & Varadhan (1975)`, `Pinsker (1964)`, `Aubin (1991)`, `Ahlswede et al. (2000)`, and `PP1` Papers 1–3 to References. |

---

## 4. Post-Revision Verification Receipt

Verified via:

```sh
cd /Users/ren/theories/.claude/worktrees/pp2-frontier-papers
python3 -B -O papers/beyond-prestated-frames/companion/verify_paper5_claims.py --require-paper
```

- **Result:** Confirmed exit `0` (`0` Layer A errors across `186/186` `main` decls, `5/5` `main` receipts, `S1A` `companion-verified` `219/219` SHA-256, `S1B`/`S1C`/`S1D` source verification, `FS3`, `PT2`, and `AD1` executed post-freeze `RESULTS.json`; `0` Layer B lint failures across `paper5-beyond-prestated-frames.md`, `README.md`, `REFEREE-GUIDE.md`, `DOSSIER-FORMAL-S1-PT-FS.md`, `DOSSIER-EMPIRICAL-FS3-PT2-AD1.md`, and `REFEREE-AUDIT-LOG.md`).
