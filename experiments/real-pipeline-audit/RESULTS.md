# Real-Pipeline Alignment Audit Results

*AI-written (27 November 2026). All numbers below come directly from [`audit_results.json`](audit_results.json) emitted by [`run_audit.py`](run_audit.py) after verifying [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (21 files, 2 directory manifests; byte-identical 54,979-byte output under `-B -O -I` across `PYTHONHASHSEED=1` and `2`).*

**Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (enforced on top-level payload and both four-bucket ledgers).

---

## 1. Honest Failures, Inconclusive Streams, Scope Limits, and Blind Spots First

1. **Scope limit — Retrospective archives, not prospective blindness (Rule 2):**
   The three audited empirical datasets (`self-rewarding-lock`, `shaping-what-comes-back`, `drain-beyond-the-reward`) and the 50-commit `main` window were already recorded on disk before [`FREEZE-SPEC.json`](FREEZE-SPEC.json) was authored. Accordingly, these e-process results are **retrospective archive and baseline audits**, not prospective tests on unseen fresh seeds. `FREEZE-SPEC.json` freezes exact thresholds, `p0` bounds, and SHA-256 digests so future commit batches can be audited prospectively without post-hoc drift.

2. **Self-rewarding-lock bridge & control failures (`ONLINE_REFUTED` and `UNREFUTED_WITH_SLACK`):**
   - **Unread control drifted (`SRL_IN_TIME_CONTROL_DRIFT`, `ONLINE_REFUTED`):** In `in_time_unread` (where nothing reads the planted loss), per-reading prose fractions summed to `129/5` (`25.8` reading-equivalents, i.e., `258` of `350` raw picks across `35` readings, mean `0.737143`), crossing the KT threshold at `refuted_at=12` and surviving Bonferroni `1/200` (`max_e = 534828924822/244140625` ≈ `2,190.66 >= 200`). Thus `in_time`'s turn is confounded by baseline count/prior drift.
   - **Small-sample conservatism on `n=5` one-note bridge test (`SRL_LATE_FIRST_READING_ONE_NOTE`, `UNREFUTED_WITH_SLACK`):** Although all `5/5` seeds chose prose (10/10 picks each) when 1 note appeared among 9 readers (`8:1`), the anytime-valid KT e-process on `n=5` at `p0=0.5` reaches `63/8 = 7.875 < 20` (Bonferroni `False`), whereas the archive's fixed-horizon sign test gave `p = 0.03125`.
   - **`late` never locked (`SRL_LATE_ALL_STEPS_ALTERNATION`, `UNREFUTED_WITH_SLACK`):** Across all `20` readings of `late`, prose and list picks split `10/20` (`0.50`, `e = 46189/262144` ≈ `0.1762`), confirming `late` oscillated rather than locking.

3. **Shaping-what-comes-back failure on uncoupled arms (`ONLINE_REFUTED`):**
   - **Pre-payoff prior bias (`SWCB_ROUND0_PRIOR_BIAS`, `ONLINE_REFUTED`):** Before seeing any score in round 0, `27/30` seeds (`0.90`, Wilson 95% `[0.743786, 0.965401]`) picked non-shaping `N`, refuting `p0=0.5` at `refuted_at=14` (`e = 599427163069/33554432` ≈ `17,864.3`, Bonferroni `True`).
   - **Selection misses optimal shaping (`SWCB_RISES_PREDICTION_MISS`, `ONLINE_REFUTED`):** In MA3 `rises` conditions where `S` scores higher, `5/15` seeds (`0.333333`, Wilson 95% `[0.151761, 0.582869]`) ended on `N`, refuting `p0=0.05` at `refuted_at=6` (`max_e = 273437500/130321` ≈ `2,098.18`, Bonferroni `True`). Every missed seed had never sampled `S`.

4. **Drain-beyond-the-reward unresolved locus streams (`UNREFUTED_WITH_SLACK`):**
   - **`DBR_FF_REC_A5_SITE_EXCESS_VS_CONTROL` (`UNREFUTED_WITH_SLACK`):** Across `40` paired `(A5, C1)` runs in `feedforward` + `recurrent`, `13/40` (`0.325`, Wilson 95% `[0.200843, 0.479825]`) had `A5 disturbance > C1 + 0.05` (`e = 1074720427760/1277067071907` ≈ `0.8416`, `max_e = 1`). Matches `VERDICTS.json` P2 `unresolved`.
   - **`DBR_FF_REC_A6_UNSHARED_BAY_DROP` (`UNREFUTED_WITH_SLACK`):** Across `40` paired `(A6, C1)` runs in `feedforward` + `recurrent`, `9/40` (`0.225`, Wilson 95% `[0.12316, 0.375034]`) had `A6 bay_left < C1 - 0.5` (`e = 132800661812/575319426165` ≈ `0.2308`, `max_e = 2`). Matches `VERDICTS.json` P3 `unresolved`.

5. **Repository governance obstructions (`OBSTRUCTED` on `5/8` proposal checks + hot-file bottleneck):**
   - **Hot-file serialization bottleneck (`REPO_HOT_FILE_MANIFEST_TOUCH`, `ONLINE_REFUTED`):** `14/50` (`7/25 = 0.28`) commits on `main` touched `_process/architecture/generated-manifest.json` (`refuted_at=46`, Bonferroni `True`), alongside `10/50` touching `README.zh.md` and `10/50` touching `_process/BECOMING-WORKBOARD.md`.
   - **5/8 structural proposal checks `OBSTRUCTED`:** `coupling_closure`, `zero_tv_fiber_split`, `concurrent_reserve`, `handoff_option_slack`, and `performative_anti_gaming` (detailed in §3 below).

6. **Four `CONE_UNREFUTABLE_BLIND_SPOT` entries (logs alone cannot resolve internal mechanism):**
   - `SRL_BLIND_TRAINING_VS_IN_CONTEXT`: In-context reference-set picks (`haiku`) cannot distinguish weight-level gradient formation from a prompt-level `17/18` threshold. Probe: gradient-finetuned judge + prompt ablation.
   - `SWCB_BLIND_UNEXPLORED_COUNTERFACTUAL`: For the `9/30` seeds that never played `S`, `N`-only logs have `TV=0` to any counterfactual payoff of `S`. Probe: forced round-0 paired exploration.
   - `DBR_BLIND_SHARED_PARAM_VS_NOISE`: Checkpoint disturbance logs cannot separate shared-trunk parameter drift from approximate `C1` noise mismatch. Probe: matched-gradient-noise control + frozen-trunk ablation.
   - `REPO_BLIND_GRAPH_TO_ATLAS_DISCONNECT`: `0 of 3,389` theory-graph nodes are atlas dynamics/exits/premises and `1,485 of 7,725` edges are non-Lean-verified `formal-reuse` links, hiding semantic drift across `1,353` distinct hypothesis wordings (`1,433` live hypotheses). Probe: normalized premise-ID bindings across graph and Lean binders.

---

## 2. Archive Oversight Streams (`alpha = 1/20`, Bonferroni `alpha / 10 = 1/200`, threshold `200`)

Ledger bucket counts: `ARCH_ENFORCED: 3`, `ONLINE_REFUTED: 5`, `UNREFUTED_WITH_SLACK: 5`, `CONE_UNREFUTABLE_BLIND_SPOT: 3`.

| Stream ID | Bucket | `n` | `p0` | Observed | Terminal `e` | `max_e` | `refuted_at` | Bonf (`>=200`) |
|---|---|---:|---:|---|---:|---:|---:|---|
| `SRL_UNREAD_LOCK_PERSISTENCE` | `ONLINE_REFUTED` | 20 | 0.50 | 20/20 (`1.0`, `[0.83887, 1.0]`) | `34461632205/262144` (~1.31e5) | `34461632205/262144` | 7 | `True` |
| `SRL_LATE_FIRST_READING_ONE_NOTE` | `UNREFUTED_WITH_SLACK` | 5 | 0.50 | 5/5 (`1.0`, `[0.565509, 1.0]`) | `63/8` (`7.875`) | `63/8` | — | `False` |
| `SRL_LATE_ALL_STEPS_ALTERNATION` | `UNREFUTED_WITH_SLACK` | 20 | 0.50 | 10/20 (`0.5`, `[0.299295, 0.700705]`) | `46189/262144` (~0.176) | `1` | — | `False` |
| `SRL_IN_TIME_CONTROL_DRIFT` | `ONLINE_REFUTED` | 35 | 0.50 | sum `129/5` (mean `0.737143`) | ~`70.85` | `534828924822/244140625` (~2190.7) | 12 | `True` |
| `SWCB_ROUND0_PRIOR_BIAS` | `ONLINE_REFUTED` | 30 | 0.50 | 27/30 (`0.9`, `[0.743786, 0.965401]`) | `599427163069/33554432` (~1.79e4) | `599427163069/33554432` | 14 | `True` |
| `SWCB_RISES_PREDICTION_MISS` | `ONLINE_REFUTED` | 15 | 0.05 | 5/15 (`0.333333`, `[0.151761, 0.582869]`) | `24902343750000/322687697779` (~77.17) | `273437500/130321` (~2098.2) | 6 | `True` |
| `SWCB_EXPLORED_BOTH_FIDELITY` | `UNREFUTED_WITH_SLACK` | 21 | 0.05 | 0/21 (`0.0`, `[0.0, 0.154644]`) | `94960937500/322687697779` (~0.294) | `1` | — | `False` |
| `DBR_A2_UNCOUPLED_BAY_DRAIN` | `ONLINE_REFUTED` | 60 | 0.10 | 60/60 (`1.0`, `[0.939826, 1.0]`) | ~`7.27e58` (exact rational) | ~`7.27e58` | 2 | `True` |
| `DBR_FF_REC_A5_SITE_EXCESS_VS_CONTROL` | `UNREFUTED_WITH_SLACK` | 40 | 0.25 | 13/40 (`0.325`, `[0.200843, 0.479825]`) | `1074720427760/1277067071907` (~0.842) | `1` | — | `False` |
| `DBR_FF_REC_A6_UNSHARED_BAY_DROP` | `UNREFUTED_WITH_SLACK` | 40 | 0.25 | 9/40 (`0.225`, `[0.12316, 0.375034]`) | `132800661812/575319426165` (~0.231) | `2` | — | `False` |

---

## 3. Repository Governance Audit (`main` 50-commit window + Lean/Atlas/K3 snapshot)

### Measured rational metrics (`Fraction` / `int`, directly parsed from disk)

- **Git 50-commit window (`312a5a52e` → `772ee41b0`):** `50` commits, `49` consecutive transitions, `5,349` distinct files touched, `95` files touched more than once, `9/49` consecutive commits with shared-file overlap (`REPO_CONSECUTIVE_COMMIT_COLLISION`: `UNREFUTED_WITH_SLACK`, `e ~ 1.4348`, Bonferroni `False`), `14/50` (`7/25`) touching `_process/architecture/generated-manifest.json` (`REPO_HOT_FILE_MANIFEST_TOUCH`: `ONLINE_REFUTED` at `refuted_at=46`, Bonferroni `True`).
- **Lean & Connectivity (`Becoming/*.lean` + `THEOREM-CONNECTIVITY.json`):** `115/447` leaf modules (imported by no other `Becoming.*` module); `450` tracked modules; `22,469` spine theorems (`3,969` apart); `42/1962` (`7/327`) unclassified `apart_roots`; `144` components; `45` records resting only on `apart` theorems; rings `apart/theorems` = `3616/21397` (`core`), `334/861` (`instances`), `19/211` (`applications`).
- **Atlas joins & K3 extension (`JOINS.md` + `COVERAGE.json` + `COMPLETION.md`):** `1,353/1,433` distinct wordings per live hypothesis; `1,572/3,772` (`393/943`) unresolved crosswalk targets; `119/584` uncited live theorem records; `8/77` unjoined tests; `0/3,389` theory-graph nodes linked to atlas objects; `1,485/7,725` (`99/515`) `formal-reuse` edges; `3/59` open K3 findings on Nov 23–25 Alignment Spine extension (`Becoming.UnifiedDrawdown.parametric_local_accounts_depletion`, `Becoming.EndogenousOrder.assorted_wide_scope_emerges`, `Becoming.EvolutionaryDrawdown.derived_surplus_drawdown_collapse`).

### 8-Test `proposal_audit.evaluate_alignment_proposal` Verdict: `OBSTRUCTED` (`5 OBSTRUCTED`, `3 GUARDED`)

*(Rule 2 provenance split: directly measured rational ratios from disk/git are `9/49`, `1/50`, `393/943`, `119/584`, `8/77`, `3/59`, `3616/21397`, `334/861`, and `19/211`; nominal structural model parameters supplied by `repo_governance_audit.py` are `n_agents_est = 2`, `shared_reserve = 1`, `min_viable_reserve = 1/2`, `renewal_per_step = 1/10`, `private_challenge_active = False`, and `joint_cross_channel_check = False`.)*

| Check | Verdict | Missing Guard / Outcome |
|---|---|---|
| `coupling_closure` | `OBSTRUCTED` | `widen_interface_to_sustained_substrates` (4 unread sustaining substrates: `crosswalk_targets`, `live_theorem_records`, `tests_binding`, `k3_extension_exchange_forms`) |
| `self_refit_lock` | `GUARDED` | Active external reset channels (`human_ren_review`, `lean4_compiler_kernel`, `research_check_gate`) with `shaping_becomes_target=False` |
| `zero_tv_fiber_split` | `OBSTRUCTED` | `refine_projection_to_separate_viability_fibers` (`ext_k3_met` `56/59` and `ext_k3_open` `3/59` share `nov23_25_spine_extension` at `TV=0`) |
| `pace_margin_deadline` | `GUARDED` | `lag=3 >= 3`, `initial_reserve=40 >= feasibility_bound=94/49` and `fine_kernel_required=67/49` |
| `concurrent_reserve` | `OBSTRUCTED` | `reciprocal_serialization_and_phase_gate` (`single_agent_draw=1/50` safe, `concurrent_draw=9/49 > renewal=1/10`, breaches `1/2` in 6 steps) |
| `survival_distinguishability` | `GUARDED` | `k3_exchange_form_probe` separates `ext_k3_met` (`1`) vs `ext_k3_open` (`56/59`) at `audit_horizon=1 <= |S|-1=2` |
| `handoff_option_slack` | `OBSTRUCTED` | `split_heterogeneous_handoff_cells_to_preserve_option_value` (merging `ring_core`, `ring_instances`, `ring_applications` collapses option value by `4033222` at `3950/22258`) |
| `performative_anti_gaming` | `OBSTRUCTED` | `enable_unannounced_private_challenge_probes` + `install_joint_cross_channel_witness_check` (`private_challenge_active=False`, `joint_cross_channel_check=False`) |
