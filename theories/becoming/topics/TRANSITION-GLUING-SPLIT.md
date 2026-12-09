# Transition-Gluing Split & Four Structural Lessons from the SPC4 Audit (`Row TGS1`)

[Home](../../../README.md) · [中文](TRANSITION-GLUING-SPLIT.zh.md) · [The Way](../../../THEWAY.md) · [Formal Kernel](../KERNEL.md) · [Living Lenses](../LIVING-LENSES.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [Terminology](../../../TERMINOLOGY.md) · [Bipolar Open Tower](BIPOLAR-OPEN-TOWER.md) · [Tests](../../../TESTS.md)

*9 December 2026 (`Row TGS1`). Grounded in the technical audit of `openai/math` Result Family 381 / SPC4 ([TGS1 source](../../../sources/15-codex-theory-conversations/2026-12-09-tgs1-transition-gluing-split-and-spc4-lessons.md)). Every claim marks its epistemic register (`理 ⊢` machine-checked `0`-axiom theorem, `验 ⊭` Model–World Boundary, `用 ▷` pre-registered empirical boundary trial, `独 ⊭` Is–Ought Boundary, `向〔生〕` uncoerced orientation, `公 ⇄` Common Ground bridge). [`THEWAY.md`](../../../THEWAY.md) remains verbatim untouched.*

---

## 1. Why Transition-Gluing Split Extends the `P1–P4` Warp (`公 ⇄`)

Across [`KERNEL.md`](../KERNEL.md) (`P1–P4`) and [`LIVING-LENSES.md`](../LIVING-LENSES.md), **Pillar 1 (`P1`, Observation & Closure)** has classically centered on **point-merging quotient blindness** (`FiberSplit`: `q x = q y` while `P x ∧ ¬ P y`). Yet the technical audit of `openai/math` Family 381 (commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, `2,545` `.lean` files, `417,326` LOC; three complementary routes: `OAI.Yamabe` in Lean 4, the 61-page Yamabe paper, and the 177-page Khovanov / Skein Lasagna paper) exposes a sharper structural phenomenon:

- In SPC4, the explicit surgery 4-manifold `X(3,4,0)` is **homeomorphic** to $S^4$ (`filling ≃ₜ Sphere4` proved internally via $\pi_1 = 1$, $\chi = 2$, Bing shrinking, Casson tower disk filling, and Whitney elimination) yet **not diffeomorphic** to $S^4$ (`¬ Nonempty (filling ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)`).
- Point-level states correspond **bijectively** (`≃ₜ`, zero point-merging), and abelian/homological invariants ($b_2^+ = 0$, $\pi_1 = 1$, $\chi = 2$) agree identically—yet **local transition gluing** across chart overlaps splits them apart.
- Lifting this lesson into our open-system mother structures (`TGS1`, packaged in `0`-axiom `Init`-only `TransitionGluingSplit` with `161` verified declarations = `76` theorems, `63` defs/abbrevs, `22` inductive/structures, `#print axioms = []`, paired with pre-registered pure-CPU lab `LAB-TGS-v1`) neither claims that our kernel proves 4-manifold differential topology nor adds ad-hoc special cases; instead, it extends `P1–P4` along four coupled axes:
  1. **Transition-Gluing Split (`交胶裂`, `P1` + `P3`):** Bijective state correspondence blinds static/pointwise readouts while incompatible local transition gluing breaks `Modal.Gfp` viability or creates strictly positive dissipative debt.
  2. **Finite Unstabilized Irreversibility vs. Stabilization Illusion (`实身无逆 / 扩容掩障`, `P2` + `P3`):** External stabilization/padding can erase obstructions in stabilized quotients (or over-parameterized surface loss) while the embodied unstabilized monoid keeps an irreversible non-invertible scar.
  3. **Closed-Finite Unattained Optimum & Pinch-Off Slack Wall (`闭限无极 / 余量必存`, `P2` + `P3`):** Under a global gluing/representation ceiling forbidding zero defect, every closed finite realization carries strictly positive residual defect, and squeezing slack/cap-measure toward zero triggers pinch-off / headroom blow-up.
  4. **Paired Opposite-Orientation Probes & Codimension Wall-Avoidance (`反偶破盲 / 维障绕墙`, `P1` + `P3` + `P4`):** Linear/abelian probes vanish on twisted gluing, whereas **paired opposite-orientation commutator probes** (`[Δ_a, Δ_b]`) break blindness; simultaneously, lifting the reducible locus to **codimension $\ge 3$** lets 1D continuation paths route around codimension-1 walls while pairing local sensitivity with global homotopy rigidity.

---

## 2. Placement in the 2D Epistemic Skeleton & `P1–P4` Warp

| Register / Pillar | Content in `TGS1` | Anchor |
|---|---|---|
| **`Formal Theory` (`理 ⊢`)** | `0`-axiom `Init`-only `TransitionGluingSplit` (`layer: L1-discrete`, `role: living-lens`, Path A root-manifest layout: `5` `.lean` modules + `check_transition_gluing_split.py` + `test_transition_gluing_split_tampers.py` + `transition-gluing-split-verification.json`, `8` files total; `161` declarations: `76` theorems, `63` defs/abbrevs, `22` inductive/structures; `check_transition_gluing_split.py --with-tampers` `-j1` live `lean` `v4.30.0-rc2` `-DwarningAsError=true` `passed`, `161/161` `#print axioms = []`, `8/8` tamper controls rejected, `receipt_sha256`: `294edbdf36dea3bcb97afb007bcbd0ddc7bba940ecde571edcfdc204e32ef92f`): `GluingSplit` (`13` thms, `12` defs, `6` types), `IrreversibleMonoid` (`12` thms, `16` defs, `4` types), `UnattainedOptimum` (`16` thms, `7` defs, `2` types), `AntisymmetricProbe` (`31` thms, `28` defs, `9` types), and `TransitionGluingSplit` (`4` thms, `0` defs, `1` type), folded directly onto `Becoming.Kernel.Modal`, `Becoming.Kernel.DissipativeOpen`, `Becoming.Kernel.Enriched`, `Becoming.Kernel.FiniteCounting`, and `Becoming.FinitePrefixFirewall`. | `experiments/integrated-correction/general-framework/generative-basis/lean/transition-gluing-split/TransitionGluingSplit.lean` (`TransitionGluingSplit/*.lean`) |
| **`Empirical Contact` (`用 ▷`)** | Pre-registered pure-CPU continuous/neural boundary trial `LAB-TGS-v1` (`37.425s`, `DESIGN.md` SHA-256 `c2e631d9e8a7f6abcc7f2a6a69d06bef1ddda6025c1f3cff258b44ce532133f1`, `run_lab.py` SHA-256 `b3ac09a362682f595ba65862ec26644d0949b574b4cbe8ef22ef52ec8eeede98`): `10/10` pre-registered hypotheses `PASS`, including `4/4` mandatory adversarial failure walls (`W1a`, `W1b`, `W2`, `W3`) confirmed where probes/routing are defeated; `3/3` unit tests `OK` under `-B -O -W error`. | `experiments/transition-gluing-split-lab/` (`DESIGN.md`, `run_lab.py`, `test_lab.py`, `RESULTS.md`, `RESULTS.json`) |
| **`Model–World Boundary` (`验 ⊭`)** | Finite-prefix passes never certify smooth equivalence, unscarred dynamics, or eternal viability (`gluing_finite_prefix_non_certification`, `fin4_finite_prefix_non_certification_witness` via `Becoming.FinitePrefixFirewall`; `NEVER_CERTIFIED_BY_FINITE_LOGS`; Rule 2). Mirroring `spc4_openai_audit.md` §4, static source closure never replaces independent Lean `v4.34.1` kernel replay (`#print axioms`), semantic definition review, or peer review; and distinct routes (`OAI.Yamabe` Lean, Yamabe PDF, Khovanov PDF) do not cross-guarantee one another. | `TransitionGluingSplit.lean`, `RESULTS.json` |
| **`Is–Ought Boundary` (`独 ⊭`)** | Gluing obstructions, non-invertible monoid scars, positive defect floors, and codimension barriers are structural/dynamical facts (`gluing_external_stance_unentailed`, `fin4_stance_openness_witness` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`); they entail zero normative preference over `ExternalStance`. | `TransitionGluingSplit.lean` |
| **`Normative Orientation` (`向〔生〕 ∅_dyn`)** | Uncoerced orientation (`生生`, counting irreversible losses and keeping open futures for life and AI) remains strictly outside dynamics in [`THEWAY.md`](../../../THEWAY.md), untouched verbatim. | [`THEWAY.md`](../../../THEWAY.md) |
| **`Common Ground` (`公 ⇄`)** | Structural bridge between SPC4 mechanisms (`OAI.Yamabe`, Yamabe 61p, Khovanov 177p), `P1–P4` warp, `Irreducible Carrier Razor`, and `BipolarOpenTower.GroupSlice` / `FourWallEnvelope`. | §3–§6 below |

---

## 3. Mechanism 1: Transition-Gluing Split (`交胶裂` — `P1` + `P3`)

### 3.1 From Point-Merging (`FiberSplit`) to Bijective-State Gluing Blindness

- **Classical `P1` (`FiberSplit`):** Two distinct micro-states $x \neq y$ collapse under summary $q(x) = q(y)$ while differing on target property $P(x) \wedge \neg P(y)$.
- **Generalized `P1` × `P3` (`Transition-Gluing Split`):** Even when a map between two open systems is a **state-level bijection** (`StateBijection`, zero point-merging: `stateBijection_zero_point_merging`, `stateBijection_preserves_readout`) with identical state-level profiles (`StateBijectivePair`), incompatible **local transition gluing** (`TransitionAtlas` / `HasGluingObstruction`) renders every state-level summary blind while flipping closed-loop viability (`Modal.Gfp`) and forcing strictly positive dissipative debt (`Becoming.Kernel.DissipativeOpen`).
- **SPC4 correspondence (`公 ⇄`):** `X(3,4,0) ≃ₜ S⁴` vs. `¬ (X(3,4,0) ≃ₘ S⁴)`: topological homeomorphism is an exact point-level bijection (with identical $\pi_1=1, \chi=2, b_2^+=0$), while smooth transition gluing (`≃ₘ`) diverges with absolute monopole degree `2` vs. `0`.
- **Lean formal anchors (`理 ⊢`, `TransitionGluingSplit/GluingSplit.lean`, `13` theorems / `12` defs / `6` types):**
  - `stateBijection_zero_point_merging` & `stateBijection_preserves_readout`: state-level bijections merge zero states and preserve arbitrary state-level readouts.
  - `gluing_compatible_certifies_gfp`: compatible local transition gluing (`GluingCompatible`) certifies model-internal `Becoming.Kernel.Modal.Gfp` viability.
  - `gluing_obstruction_forces_dissipative_debt`, `gluing_obstruction_pooled_debt`, & `gluing_obstruction_breaks_gfp`: a `HasGluingObstruction` across overlapping charts forces strictly positive dissipative seam debt (and pooled network debt) and breaks `Modal.Gfp` viability.
  - `state_bijection_blinds_state_readouts` & `fin4_gluing_split_witness`: general blindness theorem via `Becoming.Kernel.Modal.FiberSplit` (`fiberSplit_refutes_reads_off`, `fiberSplit_refutes_closed_cert`, and `merged_refutes_judge`) on `StateBijectivePair`, instantiated constructively on the 4-state 2-chart witness (`fin4CompatibleSys` vs. `fin4ObstructedSys` on `ChartState` via `bij := Bij.refl ChartState`, while `fin4Swap13` defines `fin4ObstructedSys.atlas.glue false true` and `fin4StateBijection`).
- **Empirical contact (`用 ▷`, Exp 1 in `LAB-TGS-v1`, `N = 12` seeds `60001..60012`):**
  Two continuous 8D nonlinear flows $F_A$ (`s_glue = +1`, integrable Lie bracket `[v_1, v_2] = 0`) and $F_B$ (`s_glue = -1`, non-zero holonomy) hidden behind a fresh random orthogonal mixing matrix $Q \in O(8)$ share an exact state-level diffeomorphism $\Phi$ preserving $\mathcal{N}(0, I_8)$ and 1-step marginals. Under Clean Orthogonal (`noise_std = 0.015`, $\theta = \pi/2$):
  - **Static/linear/abelian probes stay near chance (`H1_static_and_abelian_blind = PASS`):** `static_mlp_auc = 0.5027 ± 0.0224`, `linear_step_auc = 0.5117 ± 0.0303`, `abelian_sym_auc = 0.5166 ± 0.0226` (all `<= 0.58`).
  - **Paired opposite-orientation commutator separates (`H2_paired_commutator_separates = PASS`):** `paired_comm_auc = 0.9033 ± 0.0089` (`||anti||_A = 0.0298`, `||anti||_B = 0.0805`), gap `+0.3723 ± 0.0174` over max blind probe, `12/12` wins (`p = 0.000244`, paired `t = 70.91`).

---

## 4. Mechanism 2: Finite Unstabilized Irreversibility vs. Stabilization Illusion (`实身无逆 / 扩容掩障` — `P2` + `P3`)

- **SPC4 & `GroupSlice` structural link (`公 ⇄`):** In `BipolarOpenTower.GroupSlice` (`group_slice_degeneration_iff`), reversible `V4` group structure requires zero dissipation and Beck–Chevalley bijectivity (`unit_dissipation_breaks_group_inverse`). In SPC4's Khovanov / Kirby 4.18 line, finite unstabilized 4-manifolds retain non-removable handle/embedding obstructions (`1`-handles and `3`-handles in every decomposition of $X_i \# S$; non-embeddable exotic $B^4$) even though external stabilization sums can erase differences in stabilized quotients.
- **Lean formal anchors (`理 ⊢`, `TransitionGluingSplit/IrreversibleMonoid.lean`, `12` theorems / `16` defs / `4` types):**
  - `obstructed_persists_under_comp` & `obstructed_no_inverse`: in any commutative composition monoid `CommDefectMonoid` over `PosScale V`, non-trivial obstructions persist under composition (`∀ y, Obstructed (x + y)`) and admit **no inverse** (`实身无逆`).
  - `reversible_slice_is_group_submonoid` & `reversible_zero_defect`: elements admitting an inverse form the zero-defect reversible group submonoid (`LosslessGroupSlice` counterpart).
  - `stabilization_masks_embodied_obstruction` & `fin4Defect_stabilization_illusion_witness`: a `StabilizationExtension` (`PaddedStabEq`, `StabilizationMasked`) can collapse an obstructed embodied element to zero defect in the stabilized quotient (`扩容掩障`) while leaving the embodied element obstructed, witnessed concretely by `Fin4Defect := Z4 × Nat` vs. `Fin4Stabilized := Z4 × Nat × Nat` (`fin4Stabilization`).
- **Empirical contact (`用 ▷`, Exp 2a in `LAB-TGS-v1`, `N = 8` seeds `61001..61008`):**
  Residual MLPs trained on a nonlinear multi-constraint conflict task followed by a `180`-step same-class clean fine-tuning patch (`360` total AdamW steps):
  - **Finite embodied width `W = 12` retains surface scar (`H3a_embodied_irreversible_scar = PASS`):** `base_te_mse = 0.0603` -> `post_te_mse = 0.2491`, leaving `surface_scar_gap = 0.1888 ± 0.0659` (`flip_sens_clean = 0.0191`, `flip_sens_post = 0.0814`, `flip_ratio = 10.0620 ± 4.2320`; `8/8` larger than `W = 128`, `p = 0.003906`).
  - **Stabilized width `W = 128` masks surface loss yet hides internal scar (`H3b_stabilization_masks_hidden_scar = PASS`):** `base_te_mse = 0.0338` -> `post_te_mse = 0.0776` (`surface_scar_gap = 0.0438 ± 0.0111 <= 0.06`), yet conflict-coordinate flip sensitivity stays `flip_ratio = 2.5416 ± 0.6878` (`flip_sens_post = 0.0453` vs. `flip_sens_clean = 0.0192`, `8/8` wins, `p = 0.003906`).

---

## 5. Mechanism 3: Closed-Finite Unattained Optimum & Pinch-Off Slack Wall (`闭限无极 / 余量必存` — `P2` + `P3`)

- **SPC4 source (`公 ⇄`):** In the 61-page Yamabe route ($\overline{M}_{0,5}$ orbifold truncation + 4 bars + 4 $T^2 \times D^2$ fillings, $SU(2)^4$ Airy monopole $|\mu(\psi)|^2 \ge |\psi|^4/24$), $Y(X) = -8\sqrt{2}\pi$ proves that the round-$S^4$ supremum is **unattained** across every conformal class of $X$; pinching neck/cap geometry toward zero defect forces energy/curvature concentration.
- **Lean formal anchors (`理 ⊢`, `TransitionGluingSplit/UnattainedOptimum.lean`, `16` theorems / `7` defs / `2` types):**
  - `DefectDecomposition.totalDefect_zero_iff_zeroDefect`: `totalDefect = 0` iff every non-negative local term vanishes (`ZeroSumSplit`).
  - `unattained_optimum_positive_residual` & `closed_finite_minimum_positive_residual`: whenever a global gluing ceiling excludes `ZeroDefect` (`∀ s, ¬ ZeroDefect s`), every realizable configuration—and the minimum over any closed finite list—retains a strictly positive residual defect (`exists_listMinBy`).
  - `positive_slack_forces_strict_margin`, `nat_positive_slack_lt_headroom`, `squeeze_forces_headroom_breach`, `monotone_squeeze_reaches_breach`, & `triangle_frustrated_gluing_witness`: squeezing capacity/slack monotonically beneath the positive defect floor inevitably forces a headroom breach, witnessed constructively on the frustrated 3-edge Boolean cycle `TriEdge` (`tri_no_zero_defect`).
- **Empirical contact (`用 ▷`, Exp 3 in `LAB-TGS-v1`, `N = 8` seeds `62001..62008`):**
  2D saturated nonlinear closed-loop plant ($T = 6$, $U_{\text{cap}} = 1.8$) controlled by a `2 -> 24 -> 24 -> 2` Tanh MLP trained across $\beta \in \{0.1, 0.5, 2.0, 8.0, 30.0, 120.0\}$ (`H5_unattained_optimum_and_pinch_off = PASS`):
  - **Unattained positive floor:** `min d_proxy = 0.0441 ± 0.0058` (at `beta = 30.0`, `120.0`, `>= 0.02`); interior U-shaped perturbed minimum `min d_pert = 0.1118 ± 0.0059` (`>= 0.05`) at `beta* = 8.0`.
  - **Slack pinch-off & gain/sensitivity blow-up (`beta = 0.1` -> `120.0`):** `slack_p05` drops from `0.7003 ± 0.0532` to `0.0430 ± 0.0033` (`8/8 < 0.12`); `raw_gain_sq` blows up **`84.85×`** (`0.2960 ± 0.0684` -> `25.1149 ± 1.0193`); closed-loop perturbation amplification `sens_amp` ($\sigma = 0.10$) rises from `2.0598 ± 0.9816` to `7.4767 ± 0.2270` (`8/8`, `p = 0.003906`).

---

## 6. Mechanism 4: Paired Opposite-Orientation Probes, Codimension Routing & Irreducible Carrier Razor (`反偶破盲 / 维障绕墙` — `P1` + `P3` + `P4`)

### 6.1 Why `Irreducible Carrier Razor` Demands Carrier Upgrades, Not Axioms (`公 ⇄`)

As noted in `spc4_openai_audit.md` §5 and [`LIVING-LENSES.md`](../LIVING-LENSES.md), our four-pillar warp explains *why* $b_2^+ = 0$ blinds classical invariants (`P1`) and *why* continuation paths need codimension clearance (`P2`/`P3`), yet >95% of the 417,326 LOC in `OAI.Yamabe` consists of irreducible domain carriers (4-manifold surgery, group representations, elliptic PDEs, Uhlenbeck compactness, Casson towers). `TGS1` formalizes and tests two portable carrier-upgrade mechanisms in `TransitionGluingSplit/AntisymmetricProbe.lean` (`31` theorems / `28` defs / `9` types):

1. **Paired Opposite-Orientation Probes (`反偶破盲`):**
   - *Lean (`理 ⊢`):* `paired_probe_abelian_blind` proves any homomorphism `LinearHom` into an `AbelianTarget` collapses `commPair G g h` to identity (`0`), whereas `paired_probe_commutator_separates` uses a non-abelian `QuadCommInvariant` to separate non-commuting gluing, witnessed non-trivially by `S3` with `Mat2Int` squared trace `s3TrSqDefect` vs. `Z2` sign homomorphism (`s3_mat2_paired_probe_witness`).
   - *Empirical (`用 ▷`):* Exp 1 (`paired_comm_auc = 0.9033 ± 0.0089` vs. `0.5027–0.5166` blind probes).
2. **Global Rigidity vs. Local Sensitivity & Codimension Wall-Avoidance (`维障绕墙`):**
   - *Lean (`理 ⊢`):* `coarse_rigidity_coexists_with_local_sensitivity` & `s3_coarse_rigid_local_sensitive_witness` prove a `CoarseSensitiveSystem` can be globally coarse-rigid while locally sensitive (`QuasiDist`); `codim_one_wall_unavoidable` proves any `SignedWall` forces 1D crossing; `avoid_sparse_locus_of_card_lt` proves finite-cardinality avoidance (`Becoming.Kernel.FiniteCounting`); and `codim_three_explicit_detour` + `codim_three_box_avoidance` construct explicit `OffLocusPath3` detours in `Int × Int × Int` (and `2×2×2` `Bool` triples) around codimension-3 degenerate loci (`fixed_index_bound ≤ -3` counterpart).
   - *Empirical (`用 ▷`, Exp 2b in `LAB-TGS-v1`, `N = 8` seeds `61001..61008`):** At `W = 16`, 1D linear interpolation between independently trained minima crosses `barrier_1d = 0.8904 ± 0.4036`, whereas `K = 3` orthogonal codimension routing drops the barrier **`24.8×`** to `barrier_routed = 0.0360 ± 0.0122` (`peak_routed_mse = 0.0758 ± 0.0104`, `end_mean_mse = 0.0399`, `8/8` wins, `p = 0.003906`; `H4_codimension_routing_avoids_barrier = PASS`).

---

## 7. Honest Failure Walls (`DEFEATED` Ledger) & Dual Non-Entailments (`验 ⊭` / `独 ⊭`)

Following `AGENTS.md` Rule 2 and [`TESTS.md`](../../../TESTS.md), **paired commutator probes, codimension routing, and defect minimization all break cleanly at sharp adversarial walls**. In `LAB-TGS-v1`, all `4/4` pre-registered adversarial failure walls triggered (`PASS` on the wall hypotheses, proving defeat of the probes/routing in those regimes):

| Failure Wall ID | Regime | Observed Defeat (Verbatim from `RESULTS.md` / `RESULTS.json`) |
|---|---|---|
| **`W1a_high_noise_wall`** | Exp 1 (`N = 12`, `noise_std = 0.25`, $\theta = \pi/2$) | `paired_comm_auc` collapses from `0.9033 ± 0.0089` to **`0.5103 ± 0.0233`** (drop `-0.3930`; `||anti||_A = 0.4831`, `||anti||_B = 0.4879`; `W1a_high_noise_wall = PASS` — commutator probe defeated by observation noise) |
| **`W1b_aliased_axis_wall`** | Exp 1 (`N = 12`, `noise_std = 0.015`, `axis_angle = 0.05` rad) | `paired_comm_auc` collapses from `0.9033 ± 0.0089` to **`0.5136 ± 0.0188`** (drop `-0.3897`; `||anti||_A = 0.0291`, `||anti||_B = 0.0294`; `W1b_aliased_axis_wall = PASS` — commutator probe defeated by collinear axis aliasing) |
| **`W2_capacity_crunch_wall`** | Exp 2b (`N = 8`, severe capacity crunch `W = 2`, `K = 3`) | Even `K = 3` codimension routing fails `<= 0.12` on **`8/8` seeds** (`end_mean_mse = 0.2888`, `barrier_1d = 0.1793 ± 0.1427`, `barrier_routed = 0.0442 ± 0.0307`, **`peak_routed_mse = 0.3330 ± 0.0429`**, `p = 0.003906`; `W2_capacity_crunch_wall = PASS` — codimension routing defeated by width crunch) |
| **`W3_aggressive_pinch_off_wall`** | Exp 3 (`N = 8`, aggressive pinch-off `beta = 120.0`) | `d_pert(120.0) = 0.1160 ± 0.0060 > 0.1118` (`beta* = 8.0`), `sens_amp` amplifies `2.0598 -> 7.4767` (`8/8`, `p = 0.003906`), `slack_p05` pinched to `0.0430 ± 0.0033` (`8/8 < 0.12`; `W3_aggressive_pinch_off_wall = PASS` — aggressive proxy minimization defeated by closed-loop pinch-off) |

- **Formal `验 ⊭` & `独 ⊭` Gates (`理 ⊢`, `TransitionGluingSplit.lean`):**
  - `gluing_finite_prefix_non_certification` & `fin4_finite_prefix_non_certification_witness` (`验 ⊭` via `Becoming.FinitePrefixFirewall`): finite prefix agreement or state-profile invariance never certifies `GluedViable`.
  - `gluing_external_stance_unentailed` & `fin4_stance_openness_witness` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`): `GluingCompatible` dynamics never entails `ExternalStance.towardOpenGluing`.
- **SPC4 Audit Caveats Retained (`验 ⊭`):** Static zero-`sorry` closure never replaces independent Lean `v4.34.1` kernel replay (`#print axioms`), deep semantic definition review, or peer review of the two informal PDFs.

---

## 8. Reproduction & Verification Receipts

- **Lean 4 Package (`0`-axiom `Init`-only, Path A, board `#7` -> `#17`):**
  - Workspace branch: `swarm-kernel-architect-baddff5b` (share worktree)
  - Commit SHA: `5319c5b3bae874c3ea8d85a3090fe41c2d63dd14`
  - Package dir: `experiments/integrated-correction/general-framework/generative-basis/lean/transition-gluing-split/` (`layer: L1-discrete`, `role: living-lens`, `8` files = `5` `.lean` modules + `check_transition_gluing_split.py` + `test_transition_gluing_split_tampers.py` + `transition-gluing-split-verification.json`; `161` declarations = `76` theorems, `63` defs/abbrevs, `22` inductive/structures)
  - Verification: `check_transition_gluing_split.py --with-tampers` (`-j1` live `lean` `v4.30.0-rc2`, `-DwarningAsError=true`): `status: passed`, `161/161` `[]` axioms, `8/8` tamper controls rejected, `receipt_sha256`: `294edbdf36dea3bcb97afb007bcbd0ddc7bba940ecde571edcfdc204e32ef92f`; `EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/check_duplicate_theorems.py --check`: `status: passed`, `ratchet_violations: []`.
- **Empirical Lab (`LAB-TGS-v1`, pure CPU, board `#6`):**
  - Workspace branch: `swarm-empirical-lab-8410dd41` (share worktree)
  - Commit SHA: `1f512e66fcab79a9353768a36abaebcb67c1c740`
  - Run: `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/transition-gluing-split-lab/run_lab.py` (`37.425s`, `10/10` `PASS`, `4/4` adversarial failure walls confirmed, `NEVER_CERTIFIED_BY_FINITE_LOGS`)
  - Tests: `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/transition-gluing-split-lab/test_lab.py -v` (`Ran 3 tests in 0.009s ... OK`).
- **Board & Synthesis Checks:** `EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/zh_fronts.py --check` and `PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/board.py check` (`_process/board/rows/TGS1.md`).
