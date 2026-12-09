import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Dynamic Open-Carrier Spectral Emergence & Supercritical Over-Splitting Wall
(`Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence`)

Row `IT12I`, Pillar 3 (`L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`,
zero unproved stubs, zero external kernel escapes, zero financial vocabulary).

Formalizes endogenous spectral blanket emergence, coarse-graining contraction, and over-splitting
dissociation walls on dynamic open-carrier coupling graphs over `ℕ` and `ℝ`:

1. **Unified Dynamic Open-Carrier Graph (`OpenCouplingGraph`, `OpenGraphValid`):**
   - `OpenCouplingGraph` packages an active finite carrier set `active : Finset ℕ`, symmetric
     coupling `weight : ℕ → ℕ → ℝ`, and per-carrier `reserve : ℕ → ℝ`.
   - `OpenGraphValid G` enforces symmetry, non-negativity, zero self-loops, and exact support on
     `G.active × G.active`.
   - Defines `dynGraph_deg`, `dynGraph_vol`, `dynGraph_cut`, `dynGraph_conductance`,
     `dynGraph_cheegerRatio`, `dynGraph_dirichlet`, `dynGraph_volNormSq`, `dynGraph_rayleighQuotient`,
     `dynGraph_centeredMode`, and `dynGraph_totalReserve`, proving exact `Equiv.Perm ℕ` permutation
     invariance (`dynGraph_permute`) of `vol`, `cut`, `conductance`, `dirichlet`, `volNormSq`,
     `rayleighQuotient`, and `totalReserve`.
2. **Unified Graph Operators (`dynGraph_birth`, `dynGraph_split`, `dynGraph_merge`,
   `dynGraph_plasticityStep`):**
   - `dynGraph_birth`: inserts fresh `u_new ∉ G.active` with non-negative attachment `w_attach`,
     preserving `OpenGraphValid` and shifting `dynGraph_totalReserve` by `r₀`.
   - `dynGraph_split`: replaces `u ∈ G.active` with distinct fresh daughters `u₁, u₂ ∉ G.active`
     under ratio `0 < alpha < 1` and sibling coupling `0 ≤ w_sib`, preserving `OpenGraphValid`,
     conserving exact `dynGraph_totalReserve`, and preserving external cut for any `B ⊆ G.active`
     with `u ∈ B` mapped to `B' = (B.erase u) ∪ {u₁, u₂}`.
   - `dynGraph_merge`: contracts distinct `u, v ∈ G.active` into fresh `u_m ∉ G.active` summing
     reserves and external weights, preserving `OpenGraphValid` and `dynGraph_totalReserve`,
     preserving `dynGraph_dirichlet` identically on every pullback `f_tilde` (`f_tilde u = f_tilde v = f u_m`),
     contracting `volNormSq` (`dynGraph_volNormSq_merge_le`) and Rayleigh quotient
     (`dynGraph_merge_rayleigh_contraction`), and preserving `dynGraph_cut` on every cut keeping
     `{u, v}` together.
   - `dynGraph_plasticityStep`: endogenous symmetric reinforcement (`κ` intra-blanket, `τ` cross-cut)
     preserving `OpenGraphValid` and `dynGraph_totalReserve`, scaling cut by `τ` and intra-volume by `κ`.
3. **Budding Blanket Preservation Theorem (Mitosis Strengthens Blanket):**
   - For `B ⊆ G.active` with `u ∈ B`, `0 < dynGraph_cut G B`, and `0 < w_sib`, `dynGraph_split`
     keeps external cut strictly invariant, increases `dynGraph_vol` of `B'` by `2 * w_sib` while
     leaving complement volume invariant, strictly lowers `dynGraph_conductance G' B' < dynGraph_conductance G B`
     (and lowers `dynGraph_cheegerRatio` whenever `vol(B') ≤ vol(complement)`), and keeps both
     daughters viable (`≥ floor`) under renewal `r_u + r_renew ≥ floor / min alpha (1 - alpha)`.
4. **Supercritical Over-Splitting Dissociation Wall (`WALL_DYN_OVERSPLIT`):**
   - Without sufficient renewal (`G.reserve u < 2 * floor`), ANY `dynGraph_split` forces
     `min (G'.reserve u₁) (G'.reserve u₂) < floor` (split-dilution collapse).
   - Weak sibling coupling wall: for daughter `u₁`, external escape ratio
     `dynGraph_escapeRatio G' u₁ {u₁, u₂} = (alpha * deg_ext) / (alpha * deg_ext + w_sib)` exceeds
     `phi_max < 1` iff `w_sib < ((1 - phi_max) / phi_max) * alpha * deg_ext`, while singleton
     conductance `dynGraph_conductance G' {u₁} = 1` always exceeds `phi_max`.
5. **Concrete Dynamic Growth + Plasticity + Kernel Bridge Witness:**
   - Evolves a 2-node seed `{0, 3}` via `dynGraph_split` + `dynGraph_birth` + `dynGraph_plasticityStep`
     into a 4-node two-blanket carrier `{1, 2}` vs `{3, 4}` with proved spectral separation
     (`conductance = 1 / 41` vs cross-cut `81 / 82`, centered Rayleigh `2 / 41`), bridged directly
     to `Becoming.Kernel.Modal.Closed` (zero cut) and `Becoming.Kernel.Modal.FiberSplit` (positive cut).
6. **Boundary Separations & Master Theorem (`验 ⊭`, `独 ⊭`, `dynamic_graph_spectral_emergence_master`):**
   - Standalone `验 ⊭` via `Becoming.FinitePrefixFirewall`, standalone `独 ⊭` via
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, and `DynamicGraphMasterWitness`.

## Limitations & Failure Walls
- All theorems hold inside explicit finite dynamic open-carrier coupling graphs over `ℕ` and `ℝ`;
  empirical correspondence with biological cell division, neural graphs, or deployed AI networks lies
  outside these formal proofs (Rule 2 boundary).
- **Over-Splitting Wall (`WALL_DYN_OVERSPLIT`):** Sub-threshold reserve (`r_u < 2 * floor`) forces
  daughter floor breach, and weak sibling coupling `w_sib < ((1 - phi_max) / phi_max) * alpha * deg_ext`
  breaches daughter retention threshold `phi_max`.
- **Permanent Boundaries (`验 ⊭`, `独 ⊭`):** Finite passing graph prefixes never certify eternal
  low-conductance blankets against post-horizon mixing, and dynamic graph emergence laws never
  entail normative stances toward uncoupled outsiders (`ParamIndep.cannot_entail`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: Dynamic Open-Carrier Coupling Graph & `Equiv.Perm ℕ` Invariance -/

/-- Unified dynamic open-carrier coupling graph over natural-number carrier identifiers. -/
structure OpenCouplingGraph where
  active : Finset ℕ
  weight : ℕ → ℕ → ℝ
  reserve : ℕ → ℝ

/-- Validity predicate for `OpenCouplingGraph`: symmetric non-negative coupling weights, zero
self-loops, and exact support inside `G.active × G.active`. -/
structure OpenGraphValid (G : OpenCouplingGraph) : Prop where
  symm : ∀ u v, G.weight u v = G.weight v u
  nonneg : ∀ u v, 0 ≤ G.weight u v
  no_loop : ∀ u, G.weight u u = 0
  support : ∀ u v, u ∉ G.active ∨ v ∉ G.active → G.weight u v = 0

/-- Weighted active degree of carrier `u` in `G`. -/
def dynGraph_deg (G : OpenCouplingGraph) (u : ℕ) : ℝ :=
  ∑ v ∈ G.active, G.weight u v

/-- Active subset volume `∑ u ∈ B ∩ G.active, dynGraph_deg G u`. -/
def dynGraph_vol (G : OpenCouplingGraph) (B : Finset ℕ) : ℝ :=
  ∑ u ∈ B ∩ G.active, dynGraph_deg G u

/-- Boundary cut flux between `B ∩ G.active` and `G.active \ B`. -/
def dynGraph_cut (G : OpenCouplingGraph) (B : Finset ℕ) : ℝ :=
  ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v

/-- Intra-subset coupling volume `∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v`. -/
def dynGraph_intraVol (G : OpenCouplingGraph) (B : Finset ℕ) : ℝ :=
  ∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v

/-- Endogenous Cheeger conductance `dynGraph_cut G B / dynGraph_vol G B`. -/
noncomputable def dynGraph_conductance (G : OpenCouplingGraph) (B : Finset ℕ) : ℝ :=
  dynGraph_cut G B / dynGraph_vol G B

/-- Two-sided Cheeger conductance normalized by `min (vol B) (vol (active \ B))`. -/
noncomputable def dynGraph_cheegerRatio (G : OpenCouplingGraph) (B : Finset ℕ) : ℝ :=
  dynGraph_cut G B / min (dynGraph_vol G B) (dynGraph_vol G (G.active \ B))

/-- Discrete Dirichlet energy `(1 / 2) * ∑ u ∈ G.active, ∑ v ∈ G.active, G.weight u v * (f u - f v)^2`. -/
noncomputable def dynGraph_dirichlet (G : OpenCouplingGraph) (f : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ G.active, ∑ v ∈ G.active, G.weight u v * (f u - f v) ^ 2

/-- Volume-weighted `L²` squared norm over `G.active`. -/
def dynGraph_volNormSq (G : OpenCouplingGraph) (f : ℕ → ℝ) : ℝ :=
  ∑ u ∈ G.active, dynGraph_deg G u * (f u) ^ 2

/-- Rayleigh quotient `dynGraph_dirichlet G f / dynGraph_volNormSq G f`. -/
noncomputable def dynGraph_rayleighQuotient (G : OpenCouplingGraph) (f : ℕ → ℝ) : ℝ :=
  dynGraph_dirichlet G f / dynGraph_volNormSq G f

/-- Total carrier reserve `∑ u ∈ G.active, G.reserve u`. -/
def dynGraph_totalReserve (G : OpenCouplingGraph) : ℝ :=
  ∑ u ∈ G.active, G.reserve u

/-- Volume-orthogonal centered bipartition mode on `G`. -/
def dynGraph_centeredMode (G : OpenCouplingGraph) (B : Finset ℕ) (u : ℕ) : ℝ :=
  if u ∈ B then dynGraph_vol G (G.active \ B) else -(dynGraph_vol G B)

/-- Indicator function of subset `B : Finset ℕ`. -/
def dynGraph_indSet (B : Finset ℕ) (u : ℕ) : ℝ :=
  if u ∈ B then 1 else 0

/-- External escape ratio of vertex `u` out of subset `S` relative to `dynGraph_deg G u`. -/
noncomputable def dynGraph_escapeRatio (G : OpenCouplingGraph) (u : ℕ) (S : Finset ℕ) : ℝ :=
  (∑ v ∈ G.active \ S, G.weight u v) / dynGraph_deg G u

/-- Finset sum splitting helper over `B ∩ A` and `A \ B`. -/
theorem dynGraph_sum_split (A B : Finset ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ B ∩ A, f x) + (∑ x ∈ A \ B, f x) = ∑ x ∈ A, f x := by
  have h1 : B ∩ A = A.filter (fun x => x ∈ B) := by
    ext x
    simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  have h2 : A \ B = A.filter (fun x => ¬ x ∈ B) := by
    ext x
    simp [Finset.mem_sdiff, Finset.mem_filter]
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not A (fun x => x ∈ B) f

theorem dynGraph_deg_nonneg {G : OpenCouplingGraph} (hValid : OpenGraphValid G) (u : ℕ) :
    0 ≤ dynGraph_deg G u :=
  Finset.sum_nonneg fun v _ => hValid.nonneg u v

theorem dynGraph_vol_nonneg {G : OpenCouplingGraph} (hValid : OpenGraphValid G) (B : Finset ℕ) :
    0 ≤ dynGraph_vol G B :=
  Finset.sum_nonneg fun u _ => dynGraph_deg_nonneg hValid u

theorem dynGraph_cut_nonneg {G : OpenCouplingGraph} (hValid : OpenGraphValid G) (B : Finset ℕ) :
    0 ≤ dynGraph_cut G B :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hValid.nonneg u v

theorem dynGraph_dirichlet_nonneg {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    (f : ℕ → ℝ) :
    0 ≤ dynGraph_dirichlet G f := by
  unfold dynGraph_dirichlet
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hValid.nonneg u v) (sq_nonneg _)

theorem dynGraph_volNormSq_nonneg {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    (f : ℕ → ℝ) :
    0 ≤ dynGraph_volNormSq G f :=
  Finset.sum_nonneg fun u _ => mul_nonneg (dynGraph_deg_nonneg hValid u) (sq_nonneg _)

theorem dynGraph_vol_eq_intra_add_cut (G : OpenCouplingGraph) (B : Finset ℕ) :
    dynGraph_vol G B = dynGraph_intraVol G B + dynGraph_cut G B := by
  unfold dynGraph_vol dynGraph_intraVol dynGraph_cut dynGraph_deg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (dynGraph_sum_split G.active B (G.weight u)).symm

theorem dynGraph_vol_add_compl (G : OpenCouplingGraph) (B : Finset ℕ) :
    dynGraph_vol G B + dynGraph_vol G (G.active \ B) = dynGraph_vol G G.active := by
  unfold dynGraph_vol
  have h1 : (G.active \ B) ∩ G.active = G.active \ B := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h2 : G.active ∩ G.active = G.active := Finset.inter_self G.active
  rw [h1, h2]
  exact dynGraph_sum_split G.active B (dynGraph_deg G)

theorem dynGraph_cut_compl {G : OpenCouplingGraph} (hValid : OpenGraphValid G) (B : Finset ℕ) :
    dynGraph_cut G (G.active \ B) = dynGraph_cut G B := by
  unfold dynGraph_cut
  have h1 : (G.active \ B) ∩ G.active = G.active \ B := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h2 : G.active \ (G.active \ B) = B ∩ G.active := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact hValid.symm v u

theorem dynGraph_cut_le_vol {G : OpenCouplingGraph} (hValid : OpenGraphValid G) (B : Finset ℕ) :
    dynGraph_cut G B ≤ dynGraph_vol G B := by
  have hIntra : 0 ≤ dynGraph_intraVol G B :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hValid.nonneg u v
  linarith [dynGraph_vol_eq_intra_add_cut G B]

theorem dynGraph_conductance_nonneg {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    (B : Finset ℕ) :
    0 ≤ dynGraph_conductance G B :=
  div_nonneg (dynGraph_cut_nonneg hValid B) (dynGraph_vol_nonneg hValid B)

theorem dynGraph_conductance_le_one {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    (B : Finset ℕ) :
    dynGraph_conductance G B ≤ 1 := by
  unfold dynGraph_conductance
  by_cases hZero : dynGraph_vol G B = 0
  · rw [hZero, div_zero]
    norm_num
  · have hPos : 0 < dynGraph_vol G B :=
      lt_of_le_of_ne (dynGraph_vol_nonneg hValid B) (Ne.symm hZero)
    exact (div_le_one hPos).mpr (dynGraph_cut_le_vol hValid B)

/-- Relabeling action of `σ : Equiv.Perm ℕ` on an `OpenCouplingGraph`. -/
def dynGraph_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) : OpenCouplingGraph where
  active := G.active.map σ.toEmbedding
  weight u v := G.weight (σ.symm u) (σ.symm v)
  reserve u := G.reserve (σ.symm u)

theorem dynGraph_permute_valid (σ : Equiv.Perm ℕ) {G : OpenCouplingGraph}
    (hValid : OpenGraphValid G) :
    OpenGraphValid (dynGraph_permute σ G) where
  symm u v := hValid.symm (σ.symm u) (σ.symm v)
  nonneg u v := hValid.nonneg (σ.symm u) (σ.symm v)
  no_loop u := hValid.no_loop (σ.symm u)
  support u v huv := by
    apply hValid.support
    rcases huv with hu | hv
    · left
      intro hMem
      exact hu (Finset.mem_map.mpr ⟨σ.symm u, hMem, by simp⟩)
    · right
      intro hMem
      exact hv (Finset.mem_map.mpr ⟨σ.symm v, hMem, by simp⟩)

theorem dynGraph_inter_map_perm (σ : Equiv.Perm ℕ) (B A : Finset ℕ) :
    B.map σ.toEmbedding ∩ A.map σ.toEmbedding = (B ∩ A).map σ.toEmbedding := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨x, hxB, hxy⟩, ⟨z, hzA, hzy⟩⟩
    have hxz : x = z := σ.injective (hxy.trans hzy.symm)
    exact ⟨x, ⟨hxB, hxz ▸ hzA⟩, hxy⟩
  · rintro ⟨x, ⟨hxB, hxA⟩, hxy⟩
    exact ⟨⟨x, hxB, hxy⟩, ⟨x, hxA, hxy⟩⟩

theorem dynGraph_sdiff_map_perm (σ : Equiv.Perm ℕ) (A B : Finset ℕ) :
    A.map σ.toEmbedding \ B.map σ.toEmbedding = (A \ B).map σ.toEmbedding := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨x, hxA, rfl⟩, hNotB⟩
    refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
    intro hxB
    exact hNotB ⟨x, hxB, rfl⟩
  · rintro ⟨x, ⟨hxA, hxNotB⟩, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, ?_⟩
    rintro ⟨z, hzB, hzx⟩
    exact hxNotB (σ.injective hzx ▸ hzB)

theorem dynGraph_deg_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (u : ℕ) :
    dynGraph_deg (dynGraph_permute σ G) (σ u) = dynGraph_deg G u := by
  unfold dynGraph_deg dynGraph_permute
  dsimp only
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [Equiv.toEmbedding_apply]

theorem dynGraph_vol_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (B : Finset ℕ) :
    dynGraph_vol (dynGraph_permute σ G) (B.map σ.toEmbedding) = dynGraph_vol G B := by
  unfold dynGraph_vol
  dsimp only [dynGraph_permute]
  rw [dynGraph_inter_map_perm, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  simpa [Equiv.toEmbedding_apply] using dynGraph_deg_permute σ G u

theorem dynGraph_cut_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (B : Finset ℕ) :
    dynGraph_cut (dynGraph_permute σ G) (B.map σ.toEmbedding) = dynGraph_cut G B := by
  unfold dynGraph_cut
  dsimp only [dynGraph_permute]
  rw [dynGraph_inter_map_perm, dynGraph_sdiff_map_perm, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [Equiv.toEmbedding_apply]

theorem dynGraph_conductance_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (B : Finset ℕ) :
    dynGraph_conductance (dynGraph_permute σ G) (B.map σ.toEmbedding) = dynGraph_conductance G B := by
  unfold dynGraph_conductance
  rw [dynGraph_cut_permute, dynGraph_vol_permute]

theorem dynGraph_dirichlet_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (f : ℕ → ℝ) :
    dynGraph_dirichlet (dynGraph_permute σ G) (fun v => f (σ.symm v)) = dynGraph_dirichlet G f := by
  unfold dynGraph_dirichlet
  dsimp only [dynGraph_permute]
  congr 1
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [Equiv.toEmbedding_apply]

theorem dynGraph_volNormSq_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (f : ℕ → ℝ) :
    dynGraph_volNormSq (dynGraph_permute σ G) (fun v => f (σ.symm v)) = dynGraph_volNormSq G f := by
  unfold dynGraph_volNormSq
  dsimp only [dynGraph_permute]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  have hDeg : dynGraph_deg (dynGraph_permute σ G) (σ u) = dynGraph_deg G u :=
    dynGraph_deg_permute σ G u
  dsimp only [dynGraph_permute] at hDeg
  rw [hDeg]

theorem dynGraph_rayleighQuotient_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (f : ℕ → ℝ) :
    dynGraph_rayleighQuotient (dynGraph_permute σ G) (fun v => f (σ.symm v)) =
      dynGraph_rayleighQuotient G f := by
  unfold dynGraph_rayleighQuotient
  rw [dynGraph_dirichlet_permute, dynGraph_volNormSq_permute]

theorem dynGraph_totalReserve_permute (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) :
    dynGraph_totalReserve (dynGraph_permute σ G) = dynGraph_totalReserve G := by
  unfold dynGraph_totalReserve
  dsimp only [dynGraph_permute]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [Equiv.toEmbedding_apply]

/-! ## Section 2: Centered Mode & Rayleigh Spectral Identities on `OpenCouplingGraph` -/

theorem dynGraph_dirichlet_bipartition {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {B : Finset ℕ} (hBSub : B ⊆ G.active) (a b : ℝ) :
    dynGraph_dirichlet G (fun u => if u ∈ B then a else b) = (a - b) ^ 2 * dynGraph_cut G B := by
  have hInter : B ∩ G.active = B := Finset.inter_eq_left.mpr hBSub
  have hCutEq : dynGraph_cut G B = ∑ u ∈ B, ∑ v ∈ G.active \ B, G.weight u v := by
    unfold dynGraph_cut
    rw [hInter]
  have hCutCompl : dynGraph_cut G B = ∑ u ∈ G.active \ B, ∑ v ∈ B, G.weight u v := by
    rw [hCutEq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hValid.symm v u
  have hPartB :
      ∑ u ∈ B, ∑ v ∈ G.active,
          G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (a - b) ^ 2 * dynGraph_cut G B := by
    calc
      ∑ u ∈ B, ∑ v ∈ G.active,
          G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2
          = ∑ u ∈ B,
              ((∑ v ∈ B ∩ G.active,
                  G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
               ∑ v ∈ G.active \ B,
                  G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              exact (dynGraph_sum_split G.active B _).symm
      _ = ∑ u ∈ B, (0 + ∑ v ∈ G.active \ B, G.weight u v * (a - b) ^ 2) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            congr 1
            · rw [hInter]
              exact Finset.sum_eq_zero fun v hv => by simp [hu, hv]
            · refine Finset.sum_congr rfl fun v hv => ?_
              have hvNot : v ∉ B := (Finset.mem_sdiff.mp hv).2
              simp [hu, hvNot]
      _ = (a - b) ^ 2 * dynGraph_cut G B := by
            rw [hCutEq]
            simp only [zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hPartC :
      ∑ u ∈ G.active \ B, ∑ v ∈ G.active,
          G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (a - b) ^ 2 * dynGraph_cut G B := by
    calc
      ∑ u ∈ G.active \ B, ∑ v ∈ G.active,
          G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2
          = ∑ u ∈ G.active \ B,
              ((∑ v ∈ B ∩ G.active,
                  G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
               ∑ v ∈ G.active \ B,
                  G.weight u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              exact (dynGraph_sum_split G.active B _).symm
      _ = ∑ u ∈ G.active \ B, ((∑ v ∈ B, G.weight u v * (b - a) ^ 2) + 0) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huNot : u ∉ B := (Finset.mem_sdiff.mp hu).2
            congr 1
            · rw [hInter]
              refine Finset.sum_congr rfl fun v hv => by simp [huNot, hv]
            · exact Finset.sum_eq_zero fun v hv => by
                have hvNot : v ∉ B := (Finset.mem_sdiff.mp hv).2
                simp [huNot, hvNot]
      _ = (a - b) ^ 2 * dynGraph_cut G B := by
            rw [hCutCompl]
            simp only [add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  unfold dynGraph_dirichlet
  rw [← dynGraph_sum_split G.active B, hInter, hPartB, hPartC]
  ring

theorem dynGraph_centeredMode_orthogonal (G : OpenCouplingGraph) (B : Finset ℕ) :
    ∑ u ∈ G.active, dynGraph_deg G u * dynGraph_centeredMode G B u = 0 := by
  rw [← dynGraph_sum_split G.active B]
  have hB :
      ∑ u ∈ B ∩ G.active, dynGraph_deg G u * dynGraph_centeredMode G B u =
        dynGraph_vol G B * dynGraph_vol G (G.active \ B) := by
    calc
      ∑ u ∈ B ∩ G.active, dynGraph_deg G u * dynGraph_centeredMode G B u
          = ∑ u ∈ B ∩ G.active, dynGraph_deg G u * dynGraph_vol G (G.active \ B) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            simp [dynGraph_centeredMode, (Finset.mem_inter.mp hu).1]
      _ = (∑ u ∈ B ∩ G.active, dynGraph_deg G u) * dynGraph_vol G (G.active \ B) :=
            (Finset.sum_mul _ _ _).symm
      _ = dynGraph_vol G B * dynGraph_vol G (G.active \ B) := rfl
  have hC :
      ∑ u ∈ G.active \ B, dynGraph_deg G u * dynGraph_centeredMode G B u =
        -(dynGraph_vol G (G.active \ B) * dynGraph_vol G B) := by
    calc
      ∑ u ∈ G.active \ B, dynGraph_deg G u * dynGraph_centeredMode G B u
          = ∑ u ∈ G.active \ B, dynGraph_deg G u * (-(dynGraph_vol G B)) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            simp [dynGraph_centeredMode, (Finset.mem_sdiff.mp hu).2]
      _ = (∑ u ∈ G.active \ B, dynGraph_deg G u) * (-(dynGraph_vol G B)) :=
            (Finset.sum_mul _ _ _).symm
      _ = -(dynGraph_vol G (G.active \ B) * dynGraph_vol G B) := by
            unfold dynGraph_vol
            have h1 : (G.active \ B) ∩ G.active = G.active \ B := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_sdiff]
              tauto
            rw [h1]
            ring
  rw [hB, hC]
  ring

theorem dynGraph_centeredMode_rayleigh_eq {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {B : Finset ℕ} (hBSub : B ⊆ G.active)
    (hVolB : 0 < dynGraph_vol G B) (hVolC : 0 < dynGraph_vol G (G.active \ B)) :
    0 < dynGraph_volNormSq G (dynGraph_centeredMode G B) ∧
      dynGraph_rayleighQuotient G (dynGraph_centeredMode G B) =
        dynGraph_conductance G B + dynGraph_conductance G (G.active \ B) := by
  have hTot : 0 < dynGraph_vol G G.active := by linarith [dynGraph_vol_add_compl G B]
  have hDir :
      dynGraph_dirichlet G (dynGraph_centeredMode G B) =
        (dynGraph_vol G G.active) ^ 2 * dynGraph_cut G B := by
    have hEq :
        dynGraph_centeredMode G B =
          fun u => if u ∈ B then dynGraph_vol G (G.active \ B) else -(dynGraph_vol G B) := rfl
    rw [hEq, dynGraph_dirichlet_bipartition hValid hBSub]
    have hSum : dynGraph_vol G (G.active \ B) - -(dynGraph_vol G B) = dynGraph_vol G G.active := by
      linarith [dynGraph_vol_add_compl G B]
    rw [hSum]
  have hNorm :
      dynGraph_volNormSq G (dynGraph_centeredMode G B) =
        dynGraph_vol G B * dynGraph_vol G (G.active \ B) * dynGraph_vol G G.active := by
    unfold dynGraph_volNormSq
    rw [← dynGraph_sum_split G.active B]
    have hB :
        ∑ u ∈ B ∩ G.active, dynGraph_deg G u * (dynGraph_centeredMode G B u) ^ 2 =
          dynGraph_vol G B * (dynGraph_vol G (G.active \ B)) ^ 2 := by
      calc
        ∑ u ∈ B ∩ G.active, dynGraph_deg G u * (dynGraph_centeredMode G B u) ^ 2
            = ∑ u ∈ B ∩ G.active, dynGraph_deg G u * (dynGraph_vol G (G.active \ B)) ^ 2 := by
              refine Finset.sum_congr rfl fun u hu => ?_
              simp [dynGraph_centeredMode, (Finset.mem_inter.mp hu).1]
        _ = (∑ u ∈ B ∩ G.active, dynGraph_deg G u) * (dynGraph_vol G (G.active \ B)) ^ 2 :=
              (Finset.sum_mul _ _ _).symm
        _ = dynGraph_vol G B * (dynGraph_vol G (G.active \ B)) ^ 2 := rfl
    have hC :
        ∑ u ∈ G.active \ B, dynGraph_deg G u * (dynGraph_centeredMode G B u) ^ 2 =
          dynGraph_vol G (G.active \ B) * (dynGraph_vol G B) ^ 2 := by
      calc
        ∑ u ∈ G.active \ B, dynGraph_deg G u * (dynGraph_centeredMode G B u) ^ 2
            = ∑ u ∈ G.active \ B, dynGraph_deg G u * (dynGraph_vol G B) ^ 2 := by
              refine Finset.sum_congr rfl fun u hu => ?_
              simp [dynGraph_centeredMode, (Finset.mem_sdiff.mp hu).2]
        _ = (∑ u ∈ G.active \ B, dynGraph_deg G u) * (dynGraph_vol G B) ^ 2 :=
              (Finset.sum_mul _ _ _).symm
        _ = dynGraph_vol G (G.active \ B) * (dynGraph_vol G B) ^ 2 := by
              unfold dynGraph_vol
              have h1 : (G.active \ B) ∩ G.active = G.active \ B := by
                ext x
                simp only [Finset.mem_inter, Finset.mem_sdiff]
                tauto
              rw [h1]
    rw [hB, hC, ← dynGraph_vol_add_compl G B]
    ring
  have hNormPos : 0 < dynGraph_volNormSq G (dynGraph_centeredMode G B) := by
    rw [hNorm]
    exact mul_pos (mul_pos hVolB hVolC) hTot
  refine ⟨hNormPos, ?_⟩
  unfold dynGraph_rayleighQuotient dynGraph_conductance
  rw [hDir, hNorm, dynGraph_cut_compl hValid B]
  have hSum : dynGraph_vol G B + dynGraph_vol G (G.active \ B) = dynGraph_vol G G.active :=
    dynGraph_vol_add_compl G B
  field_simp [hVolB.ne', hVolC.ne', hTot.ne']
  rw [← hSum]
  ring

/-! ## Section 3: Unified Graph Operators (`birth`, `split`, `merge`, `plasticityStep`) -/

/-- Dynamic carrier birth inserting a fresh carrier `u_new` with reserve `r₀` and symmetric
attachment vector `w_attach` to `G.active`. -/
def dynGraph_birth (G : OpenCouplingGraph) (u_new : ℕ) (r₀ : ℝ) (w_attach : ℕ → ℝ) :
    OpenCouplingGraph where
  active := insert u_new G.active
  weight x y :=
    if x = u_new then
      if y ∈ G.active then w_attach y else 0
    else if y = u_new then
      if x ∈ G.active then w_attach x else 0
    else if x ∈ G.active ∧ y ∈ G.active then G.weight x y
    else 0
  reserve x := if x = u_new then r₀ else G.reserve x

theorem dynGraph_birth_valid {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u_new : ℕ} (hFresh : u_new ∉ G.active) (r₀ : ℝ)
    {w_attach : ℕ → ℝ} (hw : ∀ v ∈ G.active, 0 ≤ w_attach v) :
    OpenGraphValid (dynGraph_birth G u_new r₀ w_attach) where
  symm x y := by
    dsimp only [dynGraph_birth]
    by_cases hx : x = u_new
    · by_cases hy : y = u_new
      · simp [hx, hy, hFresh]
      · simp [hx, hy]
    · by_cases hy : y = u_new
      · simp [hx, hy]
      · simp [hx, hy, and_comm, hValid.symm x y]
  nonneg x y := by
    dsimp only [dynGraph_birth]
    by_cases hx : x = u_new
    · subst hx
      by_cases hy : y ∈ G.active
      · simp [hy, hw y hy]
      · simp [hy]
    · by_cases hy : y = u_new
      · subst hy
        by_cases hxG : x ∈ G.active
        · simp [hx, hxG, hw x hxG]
        · simp [hx, hxG]
      · by_cases hxy : x ∈ G.active ∧ y ∈ G.active
        · simp [hx, hy, hxy, hValid.nonneg x y]
        · simp [hx, hy, hxy]
  no_loop x := by
    dsimp only [dynGraph_birth]
    by_cases hx : x = u_new
    · subst hx
      simp [hFresh]
    · simp [hx, hValid.no_loop x]
  support x y huv := by
    dsimp only [dynGraph_birth]
    rcases huv with hxNot | hyNot
    · have hx1 : x ≠ u_new := fun h => hxNot (h ▸ Finset.mem_insert_self u_new G.active)
      have hx2 : x ∉ G.active := fun h => hxNot (Finset.mem_insert_of_mem h)
      by_cases hy : y = u_new <;> simp [hx1, hy, hx2]
    · have hy1 : y ≠ u_new := by
        intro h
        subst h
        exact hyNot (Finset.mem_insert_self y G.active)
      have hy2 : y ∉ G.active := fun h => hyNot (Finset.mem_insert_of_mem h)
      by_cases hx : x = u_new
      · simp [hx, hy2]
      · simp [hx, hy1, hy2]

theorem dynGraph_birth_totalReserve (G : OpenCouplingGraph) {u_new : ℕ} (hFresh : u_new ∉ G.active)
    (r₀ : ℝ) (w_attach : ℕ → ℝ) :
    dynGraph_totalReserve (dynGraph_birth G u_new r₀ w_attach) =
      dynGraph_totalReserve G + r₀ := by
  unfold dynGraph_totalReserve dynGraph_birth
  dsimp only
  rw [Finset.sum_insert hFresh, if_pos rfl]
  have hCongr :
      ∑ x ∈ G.active, (if x = u_new then r₀ else G.reserve x) = ∑ x ∈ G.active, G.reserve x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hNe : x ≠ u_new := fun h => hFresh (h ▸ hx)
    simp [hNe]
  rw [hCongr]
  ring

/-- Mass-conserving and cut-preserving carrier split replacing `u` with fresh daughters `u₁, u₂`,
distributing external weights and reserve by `(alpha, 1 - alpha)` and adding sibling coupling `w_sib`. -/
def dynGraph_split (G : OpenCouplingGraph) (u u₁ u₂ : ℕ) (alpha w_sib : ℝ) :
    OpenCouplingGraph where
  active := insert u₁ (insert u₂ (G.active.erase u))
  weight x y :=
    if x = u₁ then
      if y = u₂ then w_sib
      else if y ∈ G.active.erase u then alpha * G.weight u y
      else 0
    else if x = u₂ then
      if y = u₁ then w_sib
      else if y ∈ G.active.erase u then (1 - alpha) * G.weight u y
      else 0
    else if x ∈ G.active.erase u then
      if y = u₁ then alpha * G.weight x u
      else if y = u₂ then (1 - alpha) * G.weight x u
      else if y ∈ G.active.erase u then G.weight x y
      else 0
    else 0
  reserve x :=
    if x = u₁ then alpha * G.reserve u
    else if x = u₂ then (1 - alpha) * G.reserve u
    else G.reserve x

theorem dynGraph_split_valid {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u u₁ u₂ : ℕ} (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active) (hDiff : u₁ ≠ u₂)
    {alpha w_sib : ℝ} (hAlpha0 : 0 < alpha) (hAlpha1 : alpha < 1) (hw : 0 ≤ w_sib) :
    OpenGraphValid (dynGraph_split G u u₁ u₂ alpha w_sib) := by
  have hu₁NotS : u₁ ∉ G.active.erase u := fun h => hu₁ (Finset.mem_of_mem_erase h)
  have hu₂NotS : u₂ ∉ G.active.erase u := fun h => hu₂ (Finset.mem_of_mem_erase h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [dynGraph_split]
    by_cases hx1 : x = u₁
    · by_cases hy1 : y = u₁
      · simp [hx1, hy1, hDiff, hu₁NotS]
      · by_cases hy2 : y = u₂
        · simp [hx1, hy2, hDiff.symm]
        · by_cases hyS : y ∈ G.active.erase u
          · simp [hx1, hy1, hy2, hyS, hValid.symm u y]
          · simp [hx1, hy1, hy2, hyS]
    · by_cases hx2 : x = u₂
      · by_cases hy1 : y = u₁
        · simp [hx2, hy1, hDiff.symm]
        · by_cases hy2 : y = u₂
          · simp [hx2, hy2, hDiff.symm, hu₂NotS]
          · by_cases hyS : y ∈ G.active.erase u
            · simp [hx2, hy1, hy2, hyS, hValid.symm u y]
            · simp [hx2, hy1, hy2, hyS]
      · by_cases hxS : x ∈ G.active.erase u
        · by_cases hy1 : y = u₁
          · simp [hx1, hx2, hxS, hy1, hValid.symm x u]
          · by_cases hy2 : y = u₂
            · simp [hx1, hx2, hxS, hy2, hValid.symm x u]
            · by_cases hyS : y ∈ G.active.erase u
              · simp [hx1, hx2, hxS, hy1, hy2, hyS, hValid.symm x y]
              · simp [hx1, hx2, hxS, hy1, hy2, hyS]
        · by_cases hy1 : y = u₁
          · simp [hx1, hx2, hxS, hy1]
          · by_cases hy2 : y = u₂
            · simp [hx1, hx2, hxS, hy2]
            · by_cases hyS : y ∈ G.active.erase u
              · simp [hx1, hx2, hxS, hy1, hy2, hyS]
              · simp [hx1, hx2, hxS, hy1, hy2, hyS]
  · intro x y
    dsimp only [dynGraph_split]
    split_ifs <;> first
      | exact hw
      | exact mul_nonneg hAlpha0.le (hValid.nonneg _ _)
      | exact mul_nonneg (sub_nonneg.mpr hAlpha1.le) (hValid.nonneg _ _)
      | exact hValid.nonneg _ _
      | norm_num
  · intro x
    dsimp only [dynGraph_split]
    by_cases hx1 : x = u₁
    · subst hx1
      simp [hDiff, hu₁NotS]
    · by_cases hx2 : x = u₂
      · subst hx2
        simp [hDiff.symm, hu₂NotS]
      · by_cases hxS : x ∈ G.active.erase u
        · simp [hx1, hx2, hxS, hValid.no_loop x]
        · simp [hx1, hx2, hxS]
  · intro x y huv
    dsimp only [dynGraph_split]
    rcases huv with hxNot | hyNot
    · have hx1 : x ≠ u₁ := fun h => hxNot (by simp [dynGraph_split, h])
      have hx2 : x ≠ u₂ := fun h => hxNot (by simp [dynGraph_split, h])
      have hxS : x ∉ G.active.erase u := fun h => hxNot (by simp [dynGraph_split, h])
      simp [hx1, hx2, hxS]
    · have hy1 : y ≠ u₁ := fun h => hyNot (by simp [dynGraph_split, h])
      have hy2 : y ≠ u₂ := fun h => hyNot (by simp [dynGraph_split, h])
      have hyS : y ∉ G.active.erase u := fun h => hyNot (by simp [dynGraph_split, h])
      simp [hy1, hy2, hyS]

theorem dynGraph_split_totalReserve (G : OpenCouplingGraph) {u u₁ u₂ : ℕ}
    (hu : u ∈ G.active) (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active) (hDiff : u₁ ≠ u₂)
    (alpha w_sib : ℝ) :
    dynGraph_totalReserve (dynGraph_split G u u₁ u₂ alpha w_sib) = dynGraph_totalReserve G := by
  have hu₂NotS : u₂ ∉ G.active.erase u := fun h => hu₂ (Finset.mem_of_mem_erase h)
  have hu₁NotIns : u₁ ∉ insert u₂ (G.active.erase u) := by
    intro h
    rcases Finset.mem_insert.mp h with hEq | hMem
    · exact hDiff hEq
    · exact hu₁ (Finset.mem_of_mem_erase hMem)
  unfold dynGraph_totalReserve dynGraph_split
  dsimp only
  rw [Finset.sum_insert hu₁NotIns, Finset.sum_insert hu₂NotS,
    if_pos rfl, if_neg hDiff.symm, if_pos rfl]
  have hCongr :
      ∑ x ∈ G.active.erase u,
          (if x = u₁ then alpha * G.reserve u
           else if x = u₂ then (1 - alpha) * G.reserve u
           else G.reserve x) =
        ∑ x ∈ G.active.erase u, G.reserve x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxG : x ∈ G.active := Finset.mem_of_mem_erase hx
    have hx1 : x ≠ u₁ := fun h => hu₁ (h ▸ hxG)
    have hx2 : x ≠ u₂ := fun h => hu₂ (h ▸ hxG)
    simp [hx1, hx2]
  rw [hCongr]
  have hErase := Finset.add_sum_erase G.active G.reserve hu
  linarith

theorem dynGraph_split_deg_daughters {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u u₁ u₂ : ℕ} (hu : u ∈ G.active) (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active)
    (hDiff : u₁ ≠ u₂) (alpha w_sib : ℝ) :
    dynGraph_deg (dynGraph_split G u u₁ u₂ alpha w_sib) u₁ =
      w_sib + alpha * dynGraph_deg G u ∧
    dynGraph_deg (dynGraph_split G u u₁ u₂ alpha w_sib) u₂ =
      w_sib + (1 - alpha) * dynGraph_deg G u := by
  have hu₁NotS : u₁ ∉ G.active.erase u := fun h => hu₁ (Finset.mem_of_mem_erase h)
  have hu₂NotS : u₂ ∉ G.active.erase u := fun h => hu₂ (Finset.mem_of_mem_erase h)
  have hu₁NotIns : u₁ ∉ insert u₂ (G.active.erase u) := by
    intro h
    rcases Finset.mem_insert.mp h with hEq | hMem
    · exact hDiff hEq
    · exact hu₁ (Finset.mem_of_mem_erase hMem)
  have hDegErase : ∑ v ∈ G.active.erase u, G.weight u v = dynGraph_deg G u := by
    unfold dynGraph_deg
    have hErase := Finset.add_sum_erase G.active (fun v => G.weight u v) hu
    dsimp only at hErase
    rw [hValid.no_loop u, zero_add] at hErase
    exact hErase
  refine ⟨?_, ?_⟩
  · unfold dynGraph_deg dynGraph_split
    dsimp only
    rw [Finset.sum_insert hu₁NotIns, Finset.sum_insert hu₂NotS]
    simp only [if_neg hDiff, if_neg hu₁NotS, ↓reduceIte]
    have hS :
        ∑ v ∈ G.active.erase u,
            (if v = u₂ then w_sib else if v ∈ G.active.erase u then alpha * G.weight u v else 0) =
          alpha * dynGraph_deg G u := by
      have hCongr :
          ∑ v ∈ G.active.erase u,
              (if v = u₂ then w_sib else if v ∈ G.active.erase u then alpha * G.weight u v else 0) =
            ∑ v ∈ G.active.erase u, alpha * G.weight u v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv2 : v ≠ u₂ := fun h => hu₂ (h ▸ Finset.mem_of_mem_erase hv)
        simp [hv2, hv]
      rw [hCongr, ← Finset.mul_sum, hDegErase]
    rw [hS]
    unfold dynGraph_deg
    ring
  · unfold dynGraph_deg dynGraph_split
    dsimp only
    rw [Finset.sum_insert hu₁NotIns, Finset.sum_insert hu₂NotS]
    simp only [if_neg hDiff.symm, if_neg hDiff, if_neg hu₂NotS, ↓reduceIte]
    have hS :
        ∑ v ∈ G.active.erase u,
            (if v = u₁ then w_sib
             else if v ∈ G.active.erase u then (1 - alpha) * G.weight u v
             else 0) =
          (1 - alpha) * dynGraph_deg G u := by
      have hCongr :
          ∑ v ∈ G.active.erase u,
              (if v = u₁ then w_sib
               else if v ∈ G.active.erase u then (1 - alpha) * G.weight u v
               else 0) =
            ∑ v ∈ G.active.erase u, (1 - alpha) * G.weight u v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv1 : v ≠ u₁ := fun h => hu₁ (h ▸ Finset.mem_of_mem_erase hv)
        simp [hv1, hv]
      rw [hCongr, ← Finset.mul_sum, hDegErase]
    rw [hS]
    unfold dynGraph_deg
    ring

theorem dynGraph_split_deg_other {G : OpenCouplingGraph}
    {u u₁ u₂ : ℕ} (hu : u ∈ G.active) (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active)
    (hDiff : u₁ ≠ u₂) (alpha w_sib : ℝ) {x : ℕ} (hx : x ∈ G.active.erase u) :
    dynGraph_deg (dynGraph_split G u u₁ u₂ alpha w_sib) x = dynGraph_deg G x := by
  have hu₂NotS : u₂ ∉ G.active.erase u := fun h => hu₂ (Finset.mem_of_mem_erase h)
  have hu₁NotIns : u₁ ∉ insert u₂ (G.active.erase u) := by
    intro h
    rcases Finset.mem_insert.mp h with hEq | hMem
    · exact hDiff hEq
    · exact hu₁ (Finset.mem_of_mem_erase hMem)
  have hxG : x ∈ G.active := Finset.mem_of_mem_erase hx
  have hx1 : x ≠ u₁ := fun h => hu₁ (h ▸ hxG)
  have hx2 : x ≠ u₂ := fun h => hu₂ (h ▸ hxG)
  unfold dynGraph_deg dynGraph_split
  dsimp only
  rw [Finset.sum_insert hu₁NotIns, Finset.sum_insert hu₂NotS]
  simp only [if_neg hx1, if_neg hx2, if_pos hx, if_neg hDiff.symm, ↓reduceIte]
  have hS :
      ∑ v ∈ G.active.erase u,
          (if v = u₁ then alpha * G.weight x u
           else if v = u₂ then (1 - alpha) * G.weight x u
           else if v ∈ G.active.erase u then G.weight x v
           else 0) =
        ∑ v ∈ G.active.erase u, G.weight x v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvG : v ∈ G.active := Finset.mem_of_mem_erase hv
    have hv1 : v ≠ u₁ := fun h => hu₁ (h ▸ hvG)
    have hv2 : v ≠ u₂ := fun h => hu₂ (h ▸ hvG)
    simp [hv1, hv2, hv]
  rw [hS]
  have hErase := Finset.add_sum_erase G.active (fun v => G.weight x v) hu
  linarith

theorem dynGraph_split_sets {G : OpenCouplingGraph} {u u₁ u₂ : ℕ} {B : Finset ℕ}
    (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active) (hBSub : B ⊆ G.active) (huB : u ∈ B)
    (alpha w_sib : ℝ) :
    let G' := dynGraph_split G u u₁ u₂ alpha w_sib
    let B' := insert u₁ (insert u₂ (B.erase u))
    B' ∩ G'.active = B' ∧ G'.active \ B' = G.active \ B := by
  intro G' B'
  refine ⟨?_, ?_⟩
  · rw [Finset.inter_eq_left]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hx2 with rfl | hxS
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hxBE := Finset.mem_erase.mp hxS
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hxBE.1, hBSub hxBE.2⟩))
  · ext z
    dsimp only [G', B', dynGraph_split]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hzG', hzNotB'⟩
      rcases hzG' with rfl | rfl | ⟨hzu, hzG⟩
      · exfalso
        exact hzNotB' (Or.inl rfl)
      · exfalso
        exact hzNotB' (Or.inr (Or.inl rfl))
      · exact ⟨hzG, fun hzB => hzNotB' (Or.inr (Or.inr ⟨hzu, hzB⟩))⟩
    · rintro ⟨hzG, hzNotB⟩
      have hzu : z ≠ u := fun h => hzNotB (h ▸ huB)
      have hz1 : z ≠ u₁ := fun h => hu₁ (h ▸ hzG)
      have hz2 : z ≠ u₂ := fun h => hu₂ (h ▸ hzG)
      refine ⟨Or.inr (Or.inr ⟨hzu, hzG⟩), ?_⟩
      rintro (rfl | rfl | ⟨_, hzB⟩)
      · exact hz1 rfl
      · exact hz2 rfl
      · exact hzNotB hzB

theorem dynGraph_split_cut_and_vol {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u u₁ u₂ : ℕ} {B : Finset ℕ}
    (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active) (hDiff : u₁ ≠ u₂)
    (hBSub : B ⊆ G.active) (huB : u ∈ B) (alpha w_sib : ℝ) :
    let G' := dynGraph_split G u u₁ u₂ alpha w_sib
    let B' := insert u₁ (insert u₂ (B.erase u))
    dynGraph_cut G' B' = dynGraph_cut G B ∧
    dynGraph_vol G' B' = dynGraph_vol G B + 2 * w_sib ∧
    dynGraph_vol G' (G'.active \ B') = dynGraph_vol G (G.active \ B) := by
  intro G' B'
  have hu : u ∈ G.active := hBSub huB
  have hSets := dynGraph_split_sets hu₁ hu₂ hBSub huB alpha w_sib
  have hInter : B' ∩ G'.active = B' := hSets.1
  have hCompl : G'.active \ B' = G.active \ B := hSets.2
  have hu₂NotB : u₂ ∉ B.erase u := fun h => hu₂ (hBSub (Finset.mem_of_mem_erase h))
  have hu₁NotB : u₁ ∉ insert u₂ (B.erase u) := by
    intro h
    rcases Finset.mem_insert.mp h with hEq | hMem
    · exact hDiff hEq
    · exact hu₁ (hBSub (Finset.mem_of_mem_erase hMem))
  have hCut : dynGraph_cut G' B' = dynGraph_cut G B := by
    unfold dynGraph_cut
    rw [hInter, hCompl]
    dsimp only [B']
    rw [Finset.sum_insert hu₁NotB, Finset.sum_insert hu₂NotB]
    have hU1 :
        ∑ v ∈ G.active \ B, G'.weight u₁ v = ∑ v ∈ G.active \ B, alpha * G.weight u v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvG : v ∈ G.active := (Finset.mem_sdiff.mp hv).1
      have hvNotB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      have hvNeU : v ≠ u := fun h => hvNotB (h ▸ huB)
      have hv2 : v ≠ u₂ := fun h => hu₂ (h ▸ hvG)
      have hvS : v ∈ G.active.erase u := Finset.mem_erase.mpr ⟨hvNeU, hvG⟩
      dsimp only [G', dynGraph_split]
      simp [hv2, hvS]
    have hU2 :
        ∑ v ∈ G.active \ B, G'.weight u₂ v = ∑ v ∈ G.active \ B, (1 - alpha) * G.weight u v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvG : v ∈ G.active := (Finset.mem_sdiff.mp hv).1
      have hvNotB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      have hvNeU : v ≠ u := fun h => hvNotB (h ▸ huB)
      have hv1 : v ≠ u₁ := fun h => hu₁ (h ▸ hvG)
      have hvS : v ∈ G.active.erase u := Finset.mem_erase.mpr ⟨hvNeU, hvG⟩
      dsimp only [G', dynGraph_split]
      simp [hDiff.symm, hv1, hvS]
    have hRest :
        ∑ x ∈ B.erase u, ∑ v ∈ G.active \ B, G'.weight x v =
          ∑ x ∈ B.erase u, ∑ v ∈ G.active \ B, G.weight x v := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun v hv => ?_
      have hxG : x ∈ G.active := hBSub (Finset.mem_of_mem_erase hx)
      have hxNeU : x ≠ u := (Finset.mem_erase.mp hx).1
      have hxS : x ∈ G.active.erase u := Finset.mem_erase.mpr ⟨hxNeU, hxG⟩
      have hx1 : x ≠ u₁ := fun h => hu₁ (h ▸ hxG)
      have hx2 : x ≠ u₂ := fun h => hu₂ (h ▸ hxG)
      have hvG : v ∈ G.active := (Finset.mem_sdiff.mp hv).1
      have hvNotB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      have hvNeU : v ≠ u := fun h => hvNotB (h ▸ huB)
      have hv1 : v ≠ u₁ := fun h => hu₁ (h ▸ hvG)
      have hv2 : v ≠ u₂ := fun h => hu₂ (h ▸ hvG)
      have hvS : v ∈ G.active.erase u := Finset.mem_erase.mpr ⟨hvNeU, hvG⟩
      dsimp only [G', dynGraph_split]
      simp [hx1, hx2, hxS, hv1, hv2, hvS]
    rw [hU1, hU2, hRest]
    have hComb :
        (∑ v ∈ G.active \ B, alpha * G.weight u v) +
            ∑ v ∈ G.active \ B, (1 - alpha) * G.weight u v =
          ∑ v ∈ G.active \ B, G.weight u v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hErase := Finset.add_sum_erase B (fun x => ∑ v ∈ G.active \ B, G.weight x v) huB
    have hBInter : B ∩ G.active = B := Finset.inter_eq_left.mpr hBSub
    rw [← add_assoc, hComb, hErase, hBInter]
  have hVolB : dynGraph_vol G' B' = dynGraph_vol G B + 2 * w_sib := by
    unfold dynGraph_vol
    rw [hInter]
    dsimp only [B']
    rw [Finset.sum_insert hu₁NotB, Finset.sum_insert hu₂NotB]
    have hDeg := dynGraph_split_deg_daughters hValid hu hu₁ hu₂ hDiff alpha w_sib
    change dynGraph_deg G' u₁ + (dynGraph_deg G' u₂ + ∑ x ∈ B.erase u, dynGraph_deg G' x) = _
    rw [hDeg.1, hDeg.2]
    have hRest : ∑ x ∈ B.erase u, dynGraph_deg G' x = ∑ x ∈ B.erase u, dynGraph_deg G x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxNeU : x ≠ u := (Finset.mem_erase.mp hx).1
      have hxG : x ∈ G.active := hBSub (Finset.mem_of_mem_erase hx)
      exact dynGraph_split_deg_other hu hu₁ hu₂ hDiff alpha w_sib
        (Finset.mem_erase.mpr ⟨hxNeU, hxG⟩)
    rw [hRest]
    have hErase := Finset.add_sum_erase B (dynGraph_deg G) huB
    have hBInter : B ∩ G.active = B := Finset.inter_eq_left.mpr hBSub
    rw [hBInter]
    linarith
  have hVolC : dynGraph_vol G' (G'.active \ B') = dynGraph_vol G (G.active \ B) := by
    unfold dynGraph_vol
    have hCInter1 : (G'.active \ B') ∩ G'.active = G'.active \ B' := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hCInter2 : (G.active \ B) ∩ G.active = G.active \ B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [hCInter1, hCInter2, hCompl]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxG : x ∈ G.active := (Finset.mem_sdiff.mp hx).1
    have hxNotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    have hxNeU : x ≠ u := fun h => hxNotB (h ▸ huB)
    exact dynGraph_split_deg_other hu hu₁ hu₂ hDiff alpha w_sib
      (Finset.mem_erase.mpr ⟨hxNeU, hxG⟩)
  exact ⟨hCut, hVolB, hVolC⟩

/-- Coarse-graining carrier merge contracting distinct `u, v ∈ G.active` into fresh `u_m ∉ G.active`,
summing their reserves and external weights. -/
def dynGraph_merge (G : OpenCouplingGraph) (u v u_m : ℕ) : OpenCouplingGraph where
  active := insert u_m ((G.active.erase u).erase v)
  weight x y :=
    if x = u_m then
      if y ∈ (G.active.erase u).erase v then G.weight u y + G.weight v y else 0
    else if x ∈ (G.active.erase u).erase v then
      if y = u_m then G.weight x u + G.weight x v
      else if y ∈ (G.active.erase u).erase v then G.weight x y
      else 0
    else 0
  reserve x :=
    if x = u_m then G.reserve u + G.reserve v else G.reserve x

theorem dynGraph_merge_valid {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u v u_m : ℕ} (hm : u_m ∉ G.active) :
    OpenGraphValid (dynGraph_merge G u v u_m) := by
  have hmNotS : u_m ∉ (G.active.erase u).erase v := fun h =>
    hm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [dynGraph_merge]
    by_cases hxm : x = u_m
    · by_cases hym : y = u_m
      · simp [hxm, hym, hmNotS]
      · by_cases hyS : y ∈ (G.active.erase u).erase v
        · simp [hxm, hym, hyS, hValid.symm u y, hValid.symm v y]
        · simp [hxm, hym, hyS]
    · by_cases hxS : x ∈ (G.active.erase u).erase v
      · by_cases hym : y = u_m
        · simp [hxm, hxS, hym, hValid.symm x u, hValid.symm x v]
        · by_cases hyS : y ∈ (G.active.erase u).erase v
          · simp [hxm, hxS, hym, hyS, hValid.symm x y]
          · simp [hxm, hxS, hym, hyS]
      · by_cases hym : y = u_m
        · simp [hxm, hxS, hym]
        · by_cases hyS : y ∈ (G.active.erase u).erase v
          · simp [hxm, hxS, hym, hyS]
          · simp [hxm, hxS, hym, hyS]
  · intro x y
    dsimp only [dynGraph_merge]
    split_ifs <;> first
      | exact add_nonneg (hValid.nonneg _ _) (hValid.nonneg _ _)
      | exact hValid.nonneg _ _
      | norm_num
  · intro x
    dsimp only [dynGraph_merge]
    by_cases hxm : x = u_m
    · subst hxm
      simp [hmNotS]
    · by_cases hxS : x ∈ (G.active.erase u).erase v
      · simp [hxm, hxS, hValid.no_loop x]
      · simp [hxm, hxS]
  · intro x y huv
    dsimp only [dynGraph_merge]
    rcases huv with hxNot | hyNot
    · have hxm : x ≠ u_m := fun h => hxNot (by simp [dynGraph_merge, h])
      have hxS : x ∉ (G.active.erase u).erase v := fun h => hxNot (by simp [dynGraph_merge, h])
      simp [hxm, hxS]
    · have hym : y ≠ u_m := fun h => hyNot (by simp [dynGraph_merge, h])
      have hyS : y ∉ (G.active.erase u).erase v := fun h => hyNot (by simp [dynGraph_merge, h])
      simp [hym, hyS]

theorem dynGraph_merge_totalReserve (G : OpenCouplingGraph) {u v u_m : ℕ}
    (hu : u ∈ G.active) (hv : v ∈ G.active) (huv : u ≠ v) (hm : u_m ∉ G.active) :
    dynGraph_totalReserve (dynGraph_merge G u v u_m) = dynGraph_totalReserve G := by
  have hmNotS : u_m ∉ (G.active.erase u).erase v := fun h =>
    hm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hvErase : v ∈ G.active.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  unfold dynGraph_totalReserve dynGraph_merge
  dsimp only
  rw [Finset.sum_insert hmNotS, if_pos rfl]
  have hCongr :
      ∑ x ∈ (G.active.erase u).erase v,
          (if x = u_m then G.reserve u + G.reserve v else G.reserve x) =
        ∑ x ∈ (G.active.erase u).erase v, G.reserve x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxG : x ∈ G.active := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxm : x ≠ u_m := fun h => hm (h ▸ hxG)
    simp [hxm]
  rw [hCongr]
  have hEraseB := Finset.add_sum_erase (G.active.erase u) G.reserve hvErase
  have hEraseA := Finset.add_sum_erase G.active G.reserve hu
  linarith

theorem dynGraph_merge_sum_split {A : Finset ℕ} {u v : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (Φ : ℕ → ℝ) :
    ∑ x ∈ A, Φ x = Φ u + Φ v + ∑ x ∈ (A.erase u).erase v, Φ x := by
  have hvErase : v ∈ A.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have h1 := Finset.add_sum_erase A Φ hu
  have h2 := Finset.add_sum_erase (A.erase u) Φ hvErase
  linarith

theorem dynGraph_merge_dirichlet_pullback (G : OpenCouplingGraph) {u v u_m : ℕ}
    (hu : u ∈ G.active) (hv : v ∈ G.active) (huv : u ≠ v) (hm : u_m ∉ G.active)
    (f f_tilde : ℕ → ℝ)
    (hfu : f_tilde u = f u_m) (hfv : f_tilde v = f u_m)
    (hfS : ∀ x ∈ (G.active.erase u).erase v, f_tilde x = f x) :
    dynGraph_dirichlet G f_tilde = dynGraph_dirichlet (dynGraph_merge G u v u_m) f := by
  let S := (G.active.erase u).erase v
  have hmNotS : u_m ∉ S := fun h =>
    hm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  let T : ℕ → ℕ → ℝ := fun x y => G.weight x y * (f_tilde x - f_tilde y) ^ 2
  have hTuv : T u v = 0 := by simp [T, hfu, hfv]
  have hTvu : T v u = 0 := by simp [T, hfu, hfv]
  have hTuu : T u u = 0 := by simp [T]
  have hTvv : T v v = 0 := by simp [T]
  have hInnerU : ∑ y ∈ G.active, T u y = ∑ y ∈ S, G.weight u y * (f u_m - f y) ^ 2 := by
    rw [dynGraph_merge_sum_split hu hv huv (T u), hTuu, hTuv, zero_add, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [T, hfu, hfS y hy]
  have hInnerV : ∑ y ∈ G.active, T v y = ∑ y ∈ S, G.weight v y * (f u_m - f y) ^ 2 := by
    rw [dynGraph_merge_sum_split hu hv huv (T v), hTvu, hTvv, zero_add, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [T, hfv, hfS y hy]
  have hInnerS : ∀ x ∈ S, ∑ y ∈ G.active, T x y =
      (G.weight x u + G.weight x v) * (f x - f u_m) ^ 2 +
        ∑ y ∈ S, G.weight x y * (f x - f y) ^ 2 := by
    intro x hx
    rw [dynGraph_merge_sum_split hu hv huv (T x)]
    have h1 : T x u + T x v = (G.weight x u + G.weight x v) * (f x - f u_m) ^ 2 := by
      simp [T, hfS x hx, hfu, hfv]
      ring
    have h2 : ∑ y ∈ S, T x y = ∑ y ∈ S, G.weight x y * (f x - f y) ^ 2 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [T, hfS x hx, hfS y hy]
    rw [h1, h2]
  have hLHS :
      ∑ x ∈ G.active, ∑ y ∈ G.active, T x y =
        (∑ y ∈ S, (G.weight u y + G.weight v y) * (f u_m - f y) ^ 2) +
          ∑ x ∈ S, ((G.weight x u + G.weight x v) * (f x - f u_m) ^ 2 +
            ∑ y ∈ S, G.weight x y * (f x - f y) ^ 2) := by
    rw [dynGraph_merge_sum_split hu hv huv (fun x => ∑ y ∈ G.active, T x y), hInnerU, hInnerV]
    have hComb :
        (∑ y ∈ S, G.weight u y * (f u_m - f y) ^ 2) +
            ∑ y ∈ S, G.weight v y * (f u_m - f y) ^ 2 =
          ∑ y ∈ S, (G.weight u y + G.weight v y) * (f u_m - f y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hRest :
        ∑ x ∈ S, ∑ y ∈ G.active, T x y =
          ∑ x ∈ S, ((G.weight x u + G.weight x v) * (f x - f u_m) ^ 2 +
            ∑ y ∈ S, G.weight x y * (f x - f y) ^ 2) :=
      Finset.sum_congr rfl hInnerS
    rw [hComb, hRest]
  have hRHS :
      ∑ x ∈ (dynGraph_merge G u v u_m).active,
          ∑ y ∈ (dynGraph_merge G u v u_m).active,
            (dynGraph_merge G u v u_m).weight x y * (f x - f y) ^ 2 =
        (∑ y ∈ S, (G.weight u y + G.weight v y) * (f u_m - f y) ^ 2) +
          ∑ x ∈ S, ((G.weight x u + G.weight x v) * (f x - f u_m) ^ 2 +
            ∑ y ∈ S, G.weight x y * (f x - f y) ^ 2) := by
    dsimp only [dynGraph_merge]
    change ∑ x ∈ insert u_m S, ∑ y ∈ insert u_m S, _ = _
    rw [Finset.sum_insert hmNotS]
    congr 1
    · rw [Finset.sum_insert hmNotS]
      have hSelfZero :
          (if u_m ∈ (G.active.erase u).erase v then G.weight u u_m + G.weight v u_m else 0) *
              (f u_m - f u_m) ^ 2 = 0 := by
        simp [S, hmNotS]
      simp only [↓reduceIte, hSelfZero, zero_add]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [S, hy]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxm : x ≠ u_m := fun h => hm (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      rw [Finset.sum_insert hmNotS]
      have hxMem : x ∈ (G.active.erase u).erase v := hx
      simp only [if_neg hxm, if_pos hxMem, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have hym : y ≠ u_m := fun h => hm (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      simp [S, hym, hy]
  unfold dynGraph_dirichlet
  change (1 / 2 : ℝ) * ∑ x ∈ G.active, ∑ y ∈ G.active, T x y = _
  rw [hLHS, hRHS]

theorem dynGraph_volNormSq_merge_le {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u v u_m : ℕ} (hu : u ∈ G.active) (hv : v ∈ G.active) (huv : u ≠ v) (hm : u_m ∉ G.active)
    (f f_tilde : ℕ → ℝ)
    (hfu : f_tilde u = f u_m) (hfv : f_tilde v = f u_m)
    (hfS : ∀ x ∈ (G.active.erase u).erase v, f_tilde x = f x) :
    dynGraph_volNormSq (dynGraph_merge G u v u_m) f ≤ dynGraph_volNormSq G f_tilde ∧
    dynGraph_volNormSq G f_tilde =
      dynGraph_volNormSq (dynGraph_merge G u v u_m) f + 2 * G.weight u v * (f u_m) ^ 2 := by
  let S := (G.active.erase u).erase v
  have hmNotS : u_m ∉ S := fun h =>
    hm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hDegM :
      dynGraph_deg (dynGraph_merge G u v u_m) u_m =
        dynGraph_deg G u + dynGraph_deg G v - 2 * G.weight u v := by
    unfold dynGraph_deg dynGraph_merge
    dsimp only
    change ∑ y ∈ insert u_m S, _ = _
    rw [Finset.sum_insert hmNotS]
    have hmZero : (if u_m ∈ S then G.weight u u_m + G.weight v u_m else 0) = 0 := if_neg hmNotS
    simp only [↓reduceIte, show (G.active.erase u).erase v = S from rfl, hmZero, zero_add]
    have hS :
        ∑ y ∈ S, (if y ∈ S then G.weight u y + G.weight v y else 0) =
          (∑ y ∈ S, G.weight u y) + ∑ y ∈ S, G.weight v y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => by simp [hy]
    have hU := dynGraph_merge_sum_split hu hv huv (G.weight u)
    have hV := dynGraph_merge_sum_split hu hv huv (G.weight v)
    rw [hS]
    rw [hValid.no_loop u, zero_add] at hU
    rw [hValid.no_loop v, add_zero, hValid.symm v u] at hV
    linarith
  have hDegS : ∀ x ∈ S, dynGraph_deg (dynGraph_merge G u v u_m) x = dynGraph_deg G x := by
    intro x hx
    have hxm : x ≠ u_m := fun h => hm (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    unfold dynGraph_deg dynGraph_merge
    dsimp only
    change ∑ y ∈ insert u_m S, _ = _
    rw [Finset.sum_insert hmNotS]
    have hxMem : x ∈ (G.active.erase u).erase v := hx
    simp only [if_neg hxm, if_pos hxMem, ↓reduceIte]
    have hRest :
        ∑ y ∈ S,
            (if y = u_m then G.weight x u + G.weight x v
             else if y ∈ (G.active.erase u).erase v then G.weight x y else 0) =
          ∑ y ∈ S, G.weight x y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hym : y ≠ u_m := fun h => hm (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      simp [S, hym, hy]
    rw [hRest]
    have hX := dynGraph_merge_sum_split hu hv huv (G.weight x)
    linarith
  have hNormEq :
      dynGraph_volNormSq G f_tilde =
        dynGraph_volNormSq (dynGraph_merge G u v u_m) f + 2 * G.weight u v * (f u_m) ^ 2 := by
    unfold dynGraph_volNormSq
    rw [dynGraph_merge_sum_split hu hv huv (fun x => dynGraph_deg G x * (f_tilde x) ^ 2)]
    have hLHS_S :
        ∑ x ∈ S, dynGraph_deg G x * (f_tilde x) ^ 2 = ∑ x ∈ S, dynGraph_deg G x * (f x) ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hfS x hx]
    have hRHS_split :
        ∑ x ∈ (dynGraph_merge G u v u_m).active,
            dynGraph_deg (dynGraph_merge G u v u_m) x * (f x) ^ 2 =
          dynGraph_deg (dynGraph_merge G u v u_m) u_m * (f u_m) ^ 2 +
            ∑ x ∈ S, dynGraph_deg G x * (f x) ^ 2 := by
      change ∑ x ∈ insert u_m S, dynGraph_deg (dynGraph_merge G u v u_m) x * (f x) ^ 2 = _
      rw [Finset.sum_insert hmNotS]
      congr 1
      refine Finset.sum_congr rfl fun x hx => by rw [hDegS x hx]
    rw [hLHS_S, hRHS_split, hDegM, hfu, hfv]
    ring
  have hDiffNonneg : 0 ≤ 2 * G.weight u v * (f u_m) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (hValid.nonneg u v)) (sq_nonneg _)
  exact ⟨by linarith, hNormEq⟩

theorem dynGraph_merge_rayleigh_contraction {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u v u_m : ℕ} (hu : u ∈ G.active) (hv : v ∈ G.active) (huv : u ≠ v) (hm : u_m ∉ G.active)
    (f f_tilde : ℕ → ℝ)
    (hfu : f_tilde u = f u_m) (hfv : f_tilde v = f u_m)
    (hfS : ∀ x ∈ (G.active.erase u).erase v, f_tilde x = f x)
    (hNormPos : 0 < dynGraph_volNormSq (dynGraph_merge G u v u_m) f) :
    dynGraph_rayleighQuotient G f_tilde ≤ dynGraph_rayleighQuotient (dynGraph_merge G u v u_m) f := by
  unfold dynGraph_rayleighQuotient
  rw [dynGraph_merge_dirichlet_pullback G hu hv huv hm f f_tilde hfu hfv hfS]
  have hNormLe := (dynGraph_volNormSq_merge_le hValid hu hv huv hm f f_tilde hfu hfv hfS).1
  have hDirNonneg : 0 ≤ dynGraph_dirichlet (dynGraph_merge G u v u_m) f :=
    dynGraph_dirichlet_nonneg (dynGraph_merge_valid hValid hm) f
  exact div_le_div_of_nonneg_left hDirNonneg hNormPos hNormLe

theorem dynGraph_merge_cut_together_in (G : OpenCouplingGraph) {u v u_m : ℕ}
    {B : Finset ℕ} (hBSub : B ⊆ G.active) (huB : u ∈ B) (hvB : v ∈ B) (huv : u ≠ v)
    (hm : u_m ∉ G.active) :
    let G_m := dynGraph_merge G u v u_m
    let B_m := insert u_m ((B.erase u).erase v)
    dynGraph_cut G_m B_m = dynGraph_cut G B := by
  intro G_m B_m
  let S := (G.active.erase u).erase v
  have hmNotS : u_m ∉ S := fun h => hm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hmNotBS : u_m ∉ (B.erase u).erase v := fun h =>
    hm (hBSub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  have hInterM : B_m ∩ G_m.active = B_m := by
    rw [Finset.inter_eq_left]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxBS
    · exact Finset.mem_insert_self _ _
    · have hx1 := Finset.mem_erase.mp hxBS
      have hx2 := Finset.mem_erase.mp hx1.2
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_erase.mpr ⟨hx2.1, hBSub hx2.2⟩⟩)
  have hComplM : G_m.active \ B_m = G.active \ B := by
    ext z
    dsimp only [G_m, B_m, dynGraph_merge]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hzG, hzNotB⟩
      rcases hzG with rfl | ⟨hzv, hzu, hzA⟩
      · exfalso
        exact hzNotB (Or.inl rfl)
      · exact ⟨hzA, fun hzB => hzNotB (Or.inr ⟨hzv, hzu, hzB⟩)⟩
    · rintro ⟨hzA, hzNotB⟩
      have hzu : z ≠ u := fun h => hzNotB (h ▸ huB)
      have hzv : z ≠ v := fun h => hzNotB (h ▸ hvB)
      have hzm : z ≠ u_m := fun h => hm (h ▸ hzA)
      refine ⟨Or.inr ⟨hzv, hzu, hzA⟩, ?_⟩
      rintro (rfl | ⟨_, _, hzB⟩)
      · exact hzm rfl
      · exact hzNotB hzB
  unfold dynGraph_cut
  rw [hInterM, hComplM]
  dsimp only [B_m]
  rw [Finset.sum_insert hmNotBS]
  have hUm :
      ∑ y ∈ G.active \ B, G_m.weight u_m y =
        (∑ y ∈ G.active \ B, G.weight u y) + ∑ y ∈ G.active \ B, G.weight v y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyA : y ∈ G.active := (Finset.mem_sdiff.mp hy).1
    have hyNotB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    have hyu : y ≠ u := fun h => hyNotB (h ▸ huB)
    have hyv : y ≠ v := fun h => hyNotB (h ▸ hvB)
    have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, hyA⟩⟩
    dsimp only [G_m, dynGraph_merge]
    simp [S, hyS]
  have hRest :
      ∑ x ∈ (B.erase u).erase v, ∑ y ∈ G.active \ B, G_m.weight x y =
        ∑ x ∈ (B.erase u).erase v, ∑ y ∈ G.active \ B, G.weight x y := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hxA : x ∈ G.active := hBSub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hxA⟩⟩
    have hxm : x ≠ u_m := fun h => hm (h ▸ hxA)
    have hyA : y ∈ G.active := (Finset.mem_sdiff.mp hy).1
    have hyNotB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    have hyu : y ≠ u := fun h => hyNotB (h ▸ huB)
    have hyv : y ≠ v := fun h => hyNotB (h ▸ hvB)
    have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, hyA⟩⟩
    have hym : y ≠ u_m := fun h => hm (h ▸ hyA)
    dsimp only [G_m, dynGraph_merge]
    simp [S, hxm, hxS, hym, hyS]
  rw [hUm, hRest]
  have hSplit := dynGraph_merge_sum_split huB hvB huv (fun x => ∑ y ∈ G.active \ B, G.weight x y)
  have hBInter : B ∩ G.active = B := Finset.inter_eq_left.mpr hBSub
  rw [hBInter]
  linarith

theorem dynGraph_merge_cut_together_out (G : OpenCouplingGraph) {u v u_m : ℕ}
    {B : Finset ℕ} (hBSub : B ⊆ G.active) (huNotB : u ∉ B) (hvNotB : v ∉ B)
    (hu : u ∈ G.active) (hv : v ∈ G.active) (huv : u ≠ v) (hm : u_m ∉ G.active) :
    dynGraph_cut (dynGraph_merge G u v u_m) B = dynGraph_cut G B := by
  let G_m := dynGraph_merge G u v u_m
  let S := (G.active.erase u).erase v
  have hInterM : B ∩ G_m.active = B := by
    rw [Finset.inter_eq_left]
    intro x hx
    have hxA : x ∈ G.active := hBSub hx
    have hxu : x ≠ u := fun h => huNotB (h ▸ hx)
    have hxv : x ≠ v := fun h => hvNotB (h ▸ hx)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hxA⟩⟩)
  have hComplM : G_m.active \ B = insert u_m (S \ B) := by
    ext z
    dsimp only [G_m, S, dynGraph_merge]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hzG, hzNotB⟩
      rcases hzG with rfl | ⟨hzv, hzu, hzA⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hzv, hzu, hzA⟩, hzNotB⟩
    · rintro (rfl | ⟨⟨hzv, hzu, hzA⟩, hzNotB⟩)
      · exact ⟨Or.inl rfl, fun hzB => hm (hBSub hzB)⟩
      · exact ⟨Or.inr ⟨hzv, hzu, hzA⟩, hzNotB⟩
  have hmNotSB : u_m ∉ S \ B := fun h =>
    hm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1))
  have hInner : ∀ x ∈ B,
      ∑ y ∈ insert u_m (S \ B), G_m.weight x y =
        (G.weight x u + G.weight x v) + ∑ y ∈ S \ B, G.weight x y := by
    intro x hx
    have hxA : x ∈ G.active := hBSub hx
    have hxu : x ≠ u := fun h => huNotB (h ▸ hx)
    have hxv : x ≠ v := fun h => hvNotB (h ▸ hx)
    have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hxA⟩⟩
    have hxm : x ≠ u_m := fun h => hm (h ▸ hxA)
    rw [Finset.sum_insert hmNotSB]
    congr 1
    · dsimp only [G_m, dynGraph_merge]
      simp [S, hxm, hxS]
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
      have hyA : y ∈ G.active := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyS)
      have hym : y ≠ u_m := fun h => hm (h ▸ hyA)
      dsimp only [G_m, dynGraph_merge]
      simp [S, hxm, hxS, hym, hyS]
  have hComplRHS : ∀ x ∈ B,
      ∑ y ∈ G.active \ B, G.weight x y =
        (G.weight x u + G.weight x v) + ∑ y ∈ S \ B, G.weight x y := by
    intro x hx
    have huC : u ∈ G.active \ B := Finset.mem_sdiff.mpr ⟨hu, huNotB⟩
    have hvC : v ∈ G.active \ B := Finset.mem_sdiff.mpr ⟨hv, hvNotB⟩
    have hSEq : ((G.active \ B).erase u).erase v = S \ B := by
      ext z
      simp only [S, Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hSplit := dynGraph_merge_sum_split huC hvC huv (G.weight x)
    rw [hSEq] at hSplit
    exact hSplit
  unfold dynGraph_cut
  change ∑ x ∈ B ∩ G_m.active, ∑ y ∈ G_m.active \ B, G_m.weight x y =
    ∑ x ∈ B ∩ G.active, ∑ y ∈ G.active \ B, G.weight x y
  rw [hInterM, hComplM, Finset.inter_eq_left.mpr hBSub]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hInner x hx, hComplRHS x hx]

/-- Endogenous symmetric Hebbian/multiplicative plasticity step on `G.active`: scales intra-`B`
couplings by `κ` and cross-cut couplings by `τ`, preserving `OpenGraphValid` and `totalReserve`. -/
def dynGraph_plasticityStep (G : OpenCouplingGraph) (B : Finset ℕ) (κ τ : ℝ) :
    OpenCouplingGraph where
  active := G.active
  weight u v := if (u ∈ B ↔ v ∈ B) then κ * G.weight u v else τ * G.weight u v
  reserve := G.reserve

theorem dynGraph_plasticityStep_valid {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    (B : Finset ℕ) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    OpenGraphValid (dynGraph_plasticityStep G B κ τ) where
  symm u v := by
    dsimp only [dynGraph_plasticityStep]
    simp only [iff_comm, hValid.symm u v]
  nonneg u v := by
    dsimp only [dynGraph_plasticityStep]
    split_ifs
    · exact mul_nonneg hκ (hValid.nonneg u v)
    · exact mul_nonneg hτ (hValid.nonneg u v)
  no_loop u := by
    dsimp only [dynGraph_plasticityStep]
    split_ifs <;> simp [hValid.no_loop u]
  support u v huv := by
    dsimp only [dynGraph_plasticityStep]
    split_ifs <;> simp [hValid.support u v huv]

theorem dynGraph_plasticityStep_cut_and_vol (G : OpenCouplingGraph) (B : Finset ℕ) (κ τ : ℝ) :
    dynGraph_cut (dynGraph_plasticityStep G B κ τ) B = τ * dynGraph_cut G B ∧
    dynGraph_intraVol (dynGraph_plasticityStep G B κ τ) B = κ * dynGraph_intraVol G B ∧
    dynGraph_totalReserve (dynGraph_plasticityStep G B κ τ) = dynGraph_totalReserve G := by
  refine ⟨?_, ?_, rfl⟩
  · unfold dynGraph_cut dynGraph_plasticityStep
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have huB : u ∈ B := (Finset.mem_inter.mp hu).1
    have hvNotB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    simp [huB, hvNotB]
  · unfold dynGraph_intraVol dynGraph_plasticityStep
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have huB : u ∈ B := (Finset.mem_inter.mp hu).1
    have hvB : v ∈ B := (Finset.mem_inter.mp hv).1
    simp [huB, hvB]

/-! ## Section 4: Budding Blanket Preservation & Over-Splitting Wall (`WALL_DYN_OVERSPLIT`) -/

/-- **Budding Blanket Preservation Theorem (Mitosis Strengthens Blanket):**
Splitting a carrier `u ∈ B ⊆ G.active` into `u₁, u₂` with `0 < w_sib` leaves external cut strictly
invariant, increases `dynGraph_vol` of `B'` by `2 * w_sib` (leaving complement volume unchanged),
and strictly reduces both `dynGraph_conductance` (unconditionally when `0 < cut`) and
`dynGraph_cheegerRatio` (when `vol(B') ≤ vol(complement)`). Under renewal
`floor / min alpha (1 - alpha) ≤ G.reserve u + r_renew`, both daughters remain strictly viable. -/
theorem dynGraph_budding_blanket_preservation {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u u₁ u₂ : ℕ} {B : Finset ℕ}
    (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active) (hDiff : u₁ ≠ u₂)
    (hBSub : B ⊆ G.active) (huB : u ∈ B)
    {alpha w_sib floor r_renew : ℝ}
    (hAlpha0 : 0 < alpha) (hAlpha1 : alpha < 1) (hwPos : 0 < w_sib)
    (hCutPos : 0 < dynGraph_cut G B)
    (hSmall' : dynGraph_vol G B + 2 * w_sib ≤ dynGraph_vol G (G.active \ B))
    (hFloorNonneg : 0 ≤ floor)
    (hRenew : floor / min alpha (1 - alpha) ≤ G.reserve u + r_renew) :
    let G' := dynGraph_split G u u₁ u₂ alpha w_sib
    let B' := insert u₁ (insert u₂ (B.erase u))
    dynGraph_cut G' B' = dynGraph_cut G B ∧
    dynGraph_vol G' B' = dynGraph_vol G B + 2 * w_sib ∧
    dynGraph_vol G' (G'.active \ B') = dynGraph_vol G (G.active \ B) ∧
    dynGraph_conductance G' B' < dynGraph_conductance G B ∧
    dynGraph_cheegerRatio G' B' < dynGraph_cheegerRatio G B ∧
    (floor ≤ alpha * (G.reserve u + r_renew) ∧ floor ≤ (1 - alpha) * (G.reserve u + r_renew)) := by
  intro G' B'
  have hSplit := dynGraph_split_cut_and_vol hValid hu₁ hu₂ hDiff hBSub huB alpha w_sib
  have hVolBPos : 0 < dynGraph_vol G B := lt_of_lt_of_le hCutPos (dynGraph_cut_le_vol hValid B)
  have hVolBLt : dynGraph_vol G B < dynGraph_vol G' B' := by linarith [hSplit.2.1]
  have hCondDrop : dynGraph_conductance G' B' < dynGraph_conductance G B := by
    unfold dynGraph_conductance
    rw [hSplit.1]
    exact div_lt_div_of_pos_left hCutPos hVolBPos hVolBLt
  have hCheegerDrop : dynGraph_cheegerRatio G' B' < dynGraph_cheegerRatio G B := by
    unfold dynGraph_cheegerRatio
    have hSmallOrig : dynGraph_vol G B ≤ dynGraph_vol G (G.active \ B) := by linarith
    have hSmallNew : dynGraph_vol G' B' ≤ dynGraph_vol G' (G'.active \ B') := by
      rw [hSplit.2.1, hSplit.2.2]
      exact hSmall'
    rw [min_eq_left hSmallOrig, min_eq_left hSmallNew, hSplit.1]
    exact div_lt_div_of_pos_left hCutPos hVolBPos hVolBLt
  have h1mAlpha : 0 < 1 - alpha := sub_pos.mpr hAlpha1
  have hMinPos : 0 < min alpha (1 - alpha) := lt_min hAlpha0 h1mAlpha
  have hFloorDiv1 : floor / alpha ≤ floor / min alpha (1 - alpha) :=
    div_le_div_of_nonneg_left hFloorNonneg hMinPos (min_le_left _ _)
  have hFloorDiv2 : floor / (1 - alpha) ≤ floor / min alpha (1 - alpha) :=
    div_le_div_of_nonneg_left hFloorNonneg hMinPos (min_le_right _ _)
  have hVia1 : floor ≤ alpha * (G.reserve u + r_renew) := by
    have hMul : floor ≤ (G.reserve u + r_renew) * alpha :=
      (div_le_iff₀ hAlpha0).mp (le_trans hFloorDiv1 hRenew)
    linarith
  have hVia2 : floor ≤ (1 - alpha) * (G.reserve u + r_renew) := by
    have hMul : floor ≤ (G.reserve u + r_renew) * (1 - alpha) :=
      (div_le_iff₀ h1mAlpha).mp (le_trans hFloorDiv2 hRenew)
    linarith
  exact ⟨hSplit.1, hSplit.2.1, hSplit.2.2, hCondDrop, hCheegerDrop, ⟨hVia1, hVia2⟩⟩

/-- **`WALL_DYN_OVERSPLIT` (Part 1 — Split-Dilution Floor Collapse):**
Without external renewal (`G.reserve u < 2 * floor`), ANY `dynGraph_split` forces at least one
daughter's reserve strictly below `floor`. -/
theorem dynGraph_wall_oversplit_dilution (G : OpenCouplingGraph)
    {u u₁ u₂ : ℕ} (hDiff : u₁ ≠ u₂) {alpha w_sib floor : ℝ}
    (hBelow : G.reserve u < 2 * floor) :
    let G' := dynGraph_split G u u₁ u₂ alpha w_sib
    min (G'.reserve u₁) (G'.reserve u₂) < floor := by
  intro G'
  have hR1 : G'.reserve u₁ = alpha * G.reserve u := by
    dsimp only [G', dynGraph_split]
    simp
  have hR2 : G'.reserve u₂ = (1 - alpha) * G.reserve u := by
    dsimp only [G', dynGraph_split]
    simp [hDiff.symm]
  by_contra hGe
  push Not at hGe
  have h1 : floor ≤ G'.reserve u₁ := le_trans hGe (min_le_left _ _)
  have h2 : floor ≤ G'.reserve u₂ := le_trans hGe (min_le_right _ _)
  rw [hR1] at h1
  rw [hR2] at h2
  linarith

/-- Exact closed-form daughter escape ratio under `dynGraph_split` out of `{u₁, u₂}`. -/
theorem dynGraph_daughter_escapeRatio_eq {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u u₁ u₂ : ℕ} (hu : u ∈ G.active) (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active)
    (hDiff : u₁ ≠ u₂) (alpha w_sib : ℝ) :
    let G' := dynGraph_split G u u₁ u₂ alpha w_sib
    dynGraph_escapeRatio G' u₁ ({u₁, u₂} : Finset ℕ) =
      (alpha * dynGraph_deg G u) / (alpha * dynGraph_deg G u + w_sib) := by
  intro G'
  have hDeg := (dynGraph_split_deg_daughters hValid hu hu₁ hu₂ hDiff alpha w_sib).1
  have hDiffSet : G'.active \ ({u₁, u₂} : Finset ℕ) = G.active.erase u := by
    ext z
    dsimp only [G', dynGraph_split]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨hzG', hzNot⟩
      rcases hzG' with rfl | rfl | ⟨hzu, hzG⟩
      · exfalso
        exact hzNot (Or.inl rfl)
      · exfalso
        exact hzNot (Or.inr rfl)
      · exact ⟨hzu, hzG⟩
    · rintro ⟨hzu, hzG⟩
      have hz1 : z ≠ u₁ := fun h => hu₁ (h ▸ hzG)
      have hz2 : z ≠ u₂ := fun h => hu₂ (h ▸ hzG)
      refine ⟨Or.inr (Or.inr ⟨hzu, hzG⟩), ?_⟩
      rintro (rfl | rfl)
      · exact hz1 rfl
      · exact hz2 rfl
  have hNum :
      ∑ v ∈ G'.active \ ({u₁, u₂} : Finset ℕ), G'.weight u₁ v = alpha * dynGraph_deg G u := by
    rw [hDiffSet]
    have hCongr :
        ∑ v ∈ G.active.erase u, G'.weight u₁ v = ∑ v ∈ G.active.erase u, alpha * G.weight u v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv2 : v ≠ u₂ := fun h => hu₂ (h ▸ Finset.mem_of_mem_erase hv)
      dsimp only [G', dynGraph_split]
      simp [hv2, hv]
    rw [hCongr, ← Finset.mul_sum]
    have hErase := Finset.add_sum_erase G.active (fun v => G.weight u v) hu
    dsimp only at hErase
    rw [hValid.no_loop u, zero_add] at hErase
    unfold dynGraph_deg
    rw [hErase]
  unfold dynGraph_escapeRatio
  rw [hNum, hDeg, add_comm w_sib]

/-- Singleton `{u₁}` in any valid `OpenCouplingGraph` with positive degree has conductance `1`. -/
theorem dynGraph_singleton_conductance_eq_one {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u : ℕ} (hu : u ∈ G.active) (hDegPos : 0 < dynGraph_deg G u) :
    dynGraph_conductance G {u} = 1 := by
  have hInter : ({u} : Finset ℕ) ∩ G.active = {u} := by
    ext x
    simp [hu]
  have hVol : dynGraph_vol G {u} = dynGraph_deg G u := by
    unfold dynGraph_vol
    rw [hInter, Finset.sum_singleton]
  have hCut : dynGraph_cut G {u} = dynGraph_deg G u := by
    unfold dynGraph_cut dynGraph_deg
    rw [hInter, Finset.sum_singleton]
    have hErase : G.active \ ({u} : Finset ℕ) = G.active.erase u := by
      ext x
      simp [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase, and_comm]
    rw [hErase]
    have hSum := Finset.add_sum_erase G.active (fun v => G.weight u v) hu
    dsimp only at hSum
    rw [hValid.no_loop u, zero_add] at hSum
    exact hSum
  unfold dynGraph_conductance
  rw [hCut, hVol]
  exact div_self hDegPos.ne'

/-- **`WALL_DYN_OVERSPLIT` (Part 2 — Weak Sibling Coupling Fragmentation Wall):**
Whenever `0 < phi_max < 1`, `0 < alpha * dynGraph_deg G u`, and `0 ≤ w_sib`, daughter `u₁`'s
external escape ratio strictly exceeds `phi_max` **iff** `w_sib < ((1 - phi_max) / phi_max) * alpha * dynGraph_deg G u`,
and standalone singleton conductance `dynGraph_conductance G' {u₁} = 1` strictly exceeds `phi_max`. -/
theorem dynGraph_wall_weak_sibling_fragmentation {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {u u₁ u₂ : ℕ} (hu : u ∈ G.active) (hu₁ : u₁ ∉ G.active) (hu₂ : u₂ ∉ G.active)
    (hDiff : u₁ ≠ u₂) {alpha w_sib phi_max : ℝ}
    (hAlpha0 : 0 < alpha) (hAlpha1 : alpha < 1) (hw : 0 ≤ w_sib)
    (hDegPos : 0 < dynGraph_deg G u) (hPhi0 : 0 < phi_max) (hPhi1 : phi_max < 1) :
    let G' := dynGraph_split G u u₁ u₂ alpha w_sib
    (w_sib < ((1 - phi_max) / phi_max) * (alpha * dynGraph_deg G u) ↔
      phi_max < dynGraph_escapeRatio G' u₁ ({u₁, u₂} : Finset ℕ)) ∧
    phi_max < dynGraph_conductance G' {u₁} := by
  intro G'
  have hValid' := dynGraph_split_valid hValid (u := u) hu₁ hu₂ hDiff hAlpha0 hAlpha1 hw
  have hEsc := dynGraph_daughter_escapeRatio_eq hValid hu hu₁ hu₂ hDiff alpha w_sib
  have hDeg' := (dynGraph_split_deg_daughters hValid hu hu₁ hu₂ hDiff alpha w_sib).1
  have hExtPos : 0 < alpha * dynGraph_deg G u := mul_pos hAlpha0 hDegPos
  have hDenPos : 0 < alpha * dynGraph_deg G u + w_sib := by linarith
  have hDeg'Pos : 0 < dynGraph_deg G' u₁ := by
    rw [hDeg']
    linarith
  have hu₁Mem : u₁ ∈ G'.active := Finset.mem_insert_self u₁ _
  have hSingle := dynGraph_singleton_conductance_eq_one hValid' hu₁Mem hDeg'Pos
  refine ⟨?_, ?_⟩
  · change _ ↔ phi_max < dynGraph_escapeRatio G' u₁ ({u₁, u₂} : Finset ℕ)
    rw [hEsc, lt_div_iff₀ hDenPos]
    have hEqR : ((1 - phi_max) / phi_max) * (alpha * dynGraph_deg G u) =
        ((1 - phi_max) * (alpha * dynGraph_deg G u)) / phi_max := by ring
    have hMulIff :
        w_sib < ((1 - phi_max) / phi_max) * (alpha * dynGraph_deg G u) ↔
          phi_max * w_sib < (1 - phi_max) * (alpha * dynGraph_deg G u) := by
      rw [hEqR, lt_div_iff₀ hPhi0]
      constructor <;> intro h <;> linarith
    rw [hMulIff]
    constructor <;> intro h <;> linarith
  · change phi_max < dynGraph_conductance G' {u₁}
    rw [hSingle]
    exact hPhi1

/-! ## Section 5: Concrete Dynamic Growth + Plasticity + Kernel Bridge Witness -/

/-- Two-node initial seed on `{0, 3}` with symmetric edge weight `1` and reserve `10` each. -/
def dynGraph_seed2 : OpenCouplingGraph where
  active := {0, 3}
  weight x y := if (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) then 1 else 0
  reserve x := if x = 0 ∨ x = 3 then 10 else 0

theorem dynGraph_seed2_valid : OpenGraphValid dynGraph_seed2 where
  symm x y := by
    dsimp only [dynGraph_seed2]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h2
    · exfalso; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1
    · rfl
  nonneg x y := by
    dsimp only [dynGraph_seed2]
    split_ifs <;> norm_num
  no_loop x := by
    dsimp only [dynGraph_seed2]
    split_ifs with h
    · omega
    · rfl
  support x y huv := by
    dsimp only [dynGraph_seed2] at huv ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at huv
    split_ifs with h
    · rcases huv with hx | hy <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · rfl

/-- Step 1: Split carrier `0` into `{1, 2}` with ratio `1 / 2` and sibling coupling `10`. -/
noncomputable def dynGraph_step1Split : OpenCouplingGraph :=
  dynGraph_split dynGraph_seed2 0 1 2 (1 / 2) 10

/-- Step 2: Birth carrier `4` with reserve `5` attached strongly (`10`) to `3` and weakly (`1 / 2`)
to `{1, 2}`. -/
noncomputable def dynGraph_step2Birth : OpenCouplingGraph :=
  dynGraph_birth dynGraph_step1Split 4 5
    (fun v => if v = 3 then 10 else if v = 1 ∨ v = 2 then 1 / 2 else 0)

/-- Step 3: Endogenous plasticity step reinforcing `{1, 2}` vs `{3, 4}` (`κ = 2`, `τ = 1 / 2`). -/
noncomputable def dynGraph_twoBlanket : OpenCouplingGraph :=
  dynGraph_plasticityStep dynGraph_step2Birth {1, 2} 2 (1 / 2)

theorem dynGraph_step1Split_active : dynGraph_step1Split.active = {1, 2, 3} := by
  ext x
  simp only [dynGraph_step1Split, dynGraph_split, dynGraph_seed2,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  omega

theorem dynGraph_twoBlanket_active : dynGraph_twoBlanket.active = {1, 2, 3, 4} := by
  ext x
  simp only [dynGraph_twoBlanket, dynGraph_plasticityStep, dynGraph_step2Birth, dynGraph_birth]
  rw [dynGraph_step1Split_active]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem dynGraph_twoBlanket_valid : OpenGraphValid dynGraph_twoBlanket := by
  have h1 : OpenGraphValid dynGraph_step1Split :=
    dynGraph_split_valid dynGraph_seed2_valid (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : OpenGraphValid dynGraph_step2Birth := by
    refine dynGraph_birth_valid h1 ?_ 5 ?_
    · rw [dynGraph_step1Split_active]
      decide
    · intro v _
      split_ifs <;> norm_num
  exact dynGraph_plasticityStep_valid h2 {1, 2} (by norm_num) (by norm_num)

theorem dynGraph_twoBlanket_weight_eval (x y : ℕ) :
    dynGraph_twoBlanket.weight x y =
      if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) then 20
      else if (x ∈ ({1, 2} : Finset ℕ) ∧ y ∈ ({3, 4} : Finset ℕ)) ∨
              (x ∈ ({3, 4} : Finset ℕ) ∧ y ∈ ({1, 2} : Finset ℕ)) then 1 / 4
      else 0 := by
  by_cases hxMem : x ∈ ({1, 2, 3, 4} : Finset ℕ)
  · by_cases hyMem : y ∈ ({1, 2, 3, 4} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem hyMem
      rcases hxMem with rfl | rfl | rfl | rfl <;>
        rcases hyMem with rfl | rfl | rfl | rfl <;>
        (simp only [dynGraph_twoBlanket, dynGraph_plasticityStep, dynGraph_step2Birth,
          dynGraph_birth, dynGraph_step1Split, dynGraph_split, dynGraph_seed2,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; norm_num)
    · have hZero := dynGraph_twoBlanket_valid.support x y
        (Or.inr (by rw [dynGraph_twoBlanket_active]; exact hyMem))
      rw [hZero]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyMem ⊢
      split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all
      · exfalso; rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with rfl | rfl <;> simp_all
      · rfl
  · have hZero := dynGraph_twoBlanket_valid.support x y
      (Or.inl (by rw [dynGraph_twoBlanket_active]; exact hxMem))
    rw [hZero]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem ⊢
    split_ifs with h1 h2
    · exfalso; rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
    · exfalso; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with rfl | rfl <;> simp_all
    · rfl

theorem dynGraph_twoBlanket_spectral_separation :
    dynGraph_totalReserve dynGraph_twoBlanket = 25 ∧
    dynGraph_conductance dynGraph_twoBlanket {1, 2} = 1 / 41 ∧
    dynGraph_conductance dynGraph_twoBlanket {3, 4} = 1 / 41 ∧
    dynGraph_conductance dynGraph_twoBlanket {1, 3} = 81 / 82 ∧
    dynGraph_rayleighQuotient dynGraph_twoBlanket
      (dynGraph_centeredMode dynGraph_twoBlanket {1, 2}) = 2 / 41 := by
  have hRes : dynGraph_totalReserve dynGraph_twoBlanket = 25 := by
    have hRes0 : dynGraph_totalReserve dynGraph_seed2 = 20 := by
      unfold dynGraph_totalReserve dynGraph_seed2
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    have hRes1 : dynGraph_totalReserve dynGraph_step1Split = 20 := by
      rw [dynGraph_step1Split, dynGraph_split_totalReserve dynGraph_seed2
        (by decide) (by decide) (by decide) (by decide) (1 / 2) 10, hRes0]
    have hRes2 : dynGraph_totalReserve dynGraph_step2Birth = 25 := by
      rw [dynGraph_step2Birth, dynGraph_birth_totalReserve dynGraph_step1Split
        (by rw [dynGraph_step1Split_active]; decide) 5 _, hRes1]
      norm_num
    rw [dynGraph_twoBlanket, (dynGraph_plasticityStep_cut_and_vol _ _ _ _).2.2, hRes2]
  have hDeg : ∀ u ∈ ({1, 2, 3, 4} : Finset ℕ),
      dynGraph_deg dynGraph_twoBlanket u = 41 / 2 := by
    intro u hu
    unfold dynGraph_deg
    rw [dynGraph_twoBlanket_active]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp only [dynGraph_twoBlanket_weight_eval] <;> norm_num
  have hVol12 : dynGraph_vol dynGraph_twoBlanket {1, 2} = 41 := by
    unfold dynGraph_vol
    have hInter : ({1, 2} : Finset ℕ) ∩ dynGraph_twoBlanket.active = {1, 2} := by
      rw [dynGraph_twoBlanket_active]
      decide
    rw [hInter, Finset.sum_insert (by decide), Finset.sum_singleton,
      hDeg 1 (by decide), hDeg 2 (by decide)]
    norm_num
  have hVol34 : dynGraph_vol dynGraph_twoBlanket {3, 4} = 41 := by
    unfold dynGraph_vol
    have hInter : ({3, 4} : Finset ℕ) ∩ dynGraph_twoBlanket.active = {3, 4} := by
      rw [dynGraph_twoBlanket_active]
      decide
    rw [hInter, Finset.sum_insert (by decide), Finset.sum_singleton,
      hDeg 3 (by decide), hDeg 4 (by decide)]
    norm_num
  have hVol13 : dynGraph_vol dynGraph_twoBlanket {1, 3} = 41 := by
    unfold dynGraph_vol
    have hInter : ({1, 3} : Finset ℕ) ∩ dynGraph_twoBlanket.active = {1, 3} := by
      rw [dynGraph_twoBlanket_active]
      decide
    rw [hInter, Finset.sum_insert (by decide), Finset.sum_singleton,
      hDeg 1 (by decide), hDeg 3 (by decide)]
    norm_num
  have hCut12 : dynGraph_cut dynGraph_twoBlanket {1, 2} = 1 := by
    unfold dynGraph_cut
    have hInter : ({1, 2} : Finset ℕ) ∩ dynGraph_twoBlanket.active = {1, 2} := by
      rw [dynGraph_twoBlanket_active]
      decide
    have hCompl : dynGraph_twoBlanket.active \ {1, 2} = {3, 4} := by
      rw [dynGraph_twoBlanket_active]
      decide
    rw [hInter, hCompl, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [dynGraph_twoBlanket_weight_eval]
    norm_num
  have hCut34 : dynGraph_cut dynGraph_twoBlanket {3, 4} = 1 := by
    have hCompl : dynGraph_twoBlanket.active \ {1, 2} = {3, 4} := by
      rw [dynGraph_twoBlanket_active]
      decide
    rw [← hCompl, dynGraph_cut_compl dynGraph_twoBlanket_valid {1, 2}, hCut12]
  have hCut13 : dynGraph_cut dynGraph_twoBlanket {1, 3} = 81 / 2 := by
    unfold dynGraph_cut
    have hInter : ({1, 3} : Finset ℕ) ∩ dynGraph_twoBlanket.active = {1, 3} := by
      rw [dynGraph_twoBlanket_active]
      decide
    have hCompl : dynGraph_twoBlanket.active \ {1, 3} = {2, 4} := by
      rw [dynGraph_twoBlanket_active]
      decide
    rw [hInter, hCompl, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [dynGraph_twoBlanket_weight_eval]
    norm_num
  have hCond12 : dynGraph_conductance dynGraph_twoBlanket {1, 2} = 1 / 41 := by
    unfold dynGraph_conductance
    rw [hCut12, hVol12]
  have hCond34 : dynGraph_conductance dynGraph_twoBlanket {3, 4} = 1 / 41 := by
    unfold dynGraph_conductance
    rw [hCut34, hVol34]
  have hCond13 : dynGraph_conductance dynGraph_twoBlanket {1, 3} = 81 / 82 := by
    unfold dynGraph_conductance
    rw [hCut13, hVol13]
    norm_num
  have hCompl12 : dynGraph_twoBlanket.active \ {1, 2} = {3, 4} := by
    rw [dynGraph_twoBlanket_active]
    decide
  have hBSub12 : ({1, 2} : Finset ℕ) ⊆ dynGraph_twoBlanket.active := by
    rw [dynGraph_twoBlanket_active]
    decide
  have hRay := (dynGraph_centeredMode_rayleigh_eq dynGraph_twoBlanket_valid hBSub12
    (by linarith [hVol12]) (by rw [hCompl12]; linarith [hVol34])).2
  rw [hCompl12, hCond12, hCond34] at hRay
  have hRayVal :
      dynGraph_rayleighQuotient dynGraph_twoBlanket
        (dynGraph_centeredMode dynGraph_twoBlanket {1, 2}) = 2 / 41 := by
    linarith
  exact ⟨hRes, hCond12, hCond34, hCond13, hRayVal⟩

theorem dynGraph_twoBlanket_vol_cut_intra :
    dynGraph_vol dynGraph_twoBlanket {1, 2} = 41 ∧
    dynGraph_cut dynGraph_twoBlanket {1, 2} = 1 ∧
    dynGraph_intraVol dynGraph_twoBlanket {1, 2} = 40 := by
  have hDeg : ∀ u ∈ ({1, 2, 3, 4} : Finset ℕ),
      dynGraph_deg dynGraph_twoBlanket u = 41 / 2 := by
    intro u hu
    unfold dynGraph_deg
    rw [dynGraph_twoBlanket_active]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp only [dynGraph_twoBlanket_weight_eval] <;> norm_num
  have hInter : ({1, 2} : Finset ℕ) ∩ dynGraph_twoBlanket.active = {1, 2} := by
    rw [dynGraph_twoBlanket_active]
    decide
  have hVol12 : dynGraph_vol dynGraph_twoBlanket {1, 2} = 41 := by
    unfold dynGraph_vol
    rw [hInter, Finset.sum_insert (by decide), Finset.sum_singleton,
      hDeg 1 (by decide), hDeg 2 (by decide)]
    norm_num
  have hCut12 : dynGraph_cut dynGraph_twoBlanket {1, 2} = 1 := by
    unfold dynGraph_cut
    have hCompl : dynGraph_twoBlanket.active \ {1, 2} = {3, 4} := by
      rw [dynGraph_twoBlanket_active]
      decide
    rw [hInter, hCompl, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [dynGraph_twoBlanket_weight_eval]
    norm_num
  have hIntra12 : dynGraph_intraVol dynGraph_twoBlanket {1, 2} = 40 := by
    linarith [dynGraph_vol_eq_intra_add_cut dynGraph_twoBlanket {1, 2}]
  exact ⟨hVol12, hCut12, hIntra12⟩

/-! ### Kernel Bridge: Zero Cut -> `Becoming.Kernel.Modal.Closed`, Positive Cut -> `FiberSplit` -/

/-- Macro-quotient block average observable `obsB` on an `OpenCouplingGraph`. -/
noncomputable def dynGraph_obsB (G : OpenCouplingGraph) (B : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ u ∈ B ∩ G.active, dynGraph_deg G u * x u) / dynGraph_vol G B

/-- Reversible degree-normalized Markov transition step on `G`. -/
noncomputable def dynGraph_markovStep (G : OpenCouplingGraph) (x : ℕ → ℝ) (u : ℕ) : ℝ :=
  if dynGraph_deg G u = 0 then 0 else (∑ v ∈ G.active, G.weight u v * x v) / dynGraph_deg G u

/-- Lazy Markov transition step `(1 / 2) * x + (1 / 2) * dynGraph_markovStep G x`. -/
noncomputable def dynGraph_lazyStep (G : OpenCouplingGraph) (x : ℕ → ℝ) (u : ℕ) : ℝ :=
  (1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * dynGraph_markovStep G x u

/-- One-step lazy Markov transition relation on vertex observables `ℕ → ℝ`. -/
def dynGraph_lazyMarkovStepRel (G : OpenCouplingGraph) (x y : ℕ → ℝ) : Prop :=
  y = dynGraph_lazyStep G x

/-- `obsB`-fiber equivalence relation on vertex observables `ℕ → ℝ`. -/
def dynGraph_blanketQuotEq (G : OpenCouplingGraph) (B : Finset ℕ) (x y : ℕ → ℝ) : Prop :=
  dynGraph_obsB G B x = dynGraph_obsB G B y

/-- Threshold predicate reading off `dynGraph_obsB G B`. -/
def dynGraph_macroThreshold (G : OpenCouplingGraph) (B : Finset ℕ) (thresh : ℝ) (x : ℕ → ℝ) :
    Prop :=
  thresh ≤ dynGraph_obsB G B x

/-- One-step lazy persistence predicate `thresh ≤ dynGraph_obsB G B (dynGraph_lazyStep G x)`. -/
def dynGraph_macroStableAt (G : OpenCouplingGraph) (B : Finset ℕ) (thresh : ℝ) (x : ℕ → ℝ) :
    Prop :=
  thresh ≤ dynGraph_obsB G B (dynGraph_lazyStep G x)

theorem dynGraph_deg_mul_markovStep {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    (x : ℕ → ℝ) (u : ℕ) :
    dynGraph_deg G u * dynGraph_markovStep G x u = ∑ v ∈ G.active, G.weight u v * x v := by
  unfold dynGraph_markovStep
  by_cases hZero : dynGraph_deg G u = 0
  · simp only [hZero, ↓reduceIte, mul_zero]
    have hEachZero : ∀ v ∈ G.active, G.weight u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hValid.nonneg u v).mp hZero
    symm
    exact Finset.sum_eq_zero fun v hv => by simp [hEachZero v hv]
  · simp only [hZero, ↓reduceIte]
    exact mul_div_cancel₀ _ hZero

theorem dynGraph_obsB_markovStep_sub {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    (B : Finset ℕ) (x : ℕ → ℝ) :
    dynGraph_obsB G B (dynGraph_markovStep G x) - dynGraph_obsB G B x =
      (∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * (x v - x u)) /
        dynGraph_vol G B := by
  unfold dynGraph_obsB
  rw [← sub_div]
  congr 1
  have hStepSum :
      ∑ u ∈ B ∩ G.active, dynGraph_deg G u * dynGraph_markovStep G x u =
        (∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v * x v) +
          ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * x v := by
    calc
      ∑ u ∈ B ∩ G.active, dynGraph_deg G u * dynGraph_markovStep G x u
          = ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active, G.weight u v * x v :=
            Finset.sum_congr rfl fun u _ => dynGraph_deg_mul_markovStep hValid x u
      _ = ∑ u ∈ B ∩ G.active,
            ((∑ v ∈ B ∩ G.active, G.weight u v * x v) +
              ∑ v ∈ G.active \ B, G.weight u v * x v) :=
            Finset.sum_congr rfl fun u _ => (dynGraph_sum_split G.active B _).symm
      _ = _ := Finset.sum_add_distrib
  have hOrigSum :
      ∑ u ∈ B ∩ G.active, dynGraph_deg G u * x u =
        (∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v * x u) +
          ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * x u := by
    calc
      ∑ u ∈ B ∩ G.active, dynGraph_deg G u * x u
          = ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active, G.weight u v * x u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold dynGraph_deg
            rw [Finset.sum_mul]
      _ = ∑ u ∈ B ∩ G.active,
            ((∑ v ∈ B ∩ G.active, G.weight u v * x u) +
              ∑ v ∈ G.active \ B, G.weight u v * x u) :=
            Finset.sum_congr rfl fun u _ => (dynGraph_sum_split G.active B _).symm
      _ = _ := Finset.sum_add_distrib
  have hInnerEq :
      ∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v * x v =
        ∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v * x u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hValid.symm u v]
  rw [hStepSum, hOrigSum, hInnerEq]
  have hSubCut :
      ((∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v * x u) +
          ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * x v) -
        ((∑ u ∈ B ∩ G.active, ∑ v ∈ B ∩ G.active, G.weight u v * x u) +
          ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * x u) =
        (∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * x v) -
          ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * x u := by
    ring
  rw [hSubCut, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => by ring

theorem dynGraph_obsB_lazyStep_sub (G : OpenCouplingGraph) (B : Finset ℕ) (x : ℕ → ℝ) :
    dynGraph_obsB G B (dynGraph_lazyStep G x) - dynGraph_obsB G B x =
      (1 / 2 : ℝ) * (dynGraph_obsB G B (dynGraph_markovStep G x) - dynGraph_obsB G B x) := by
  unfold dynGraph_obsB dynGraph_lazyStep
  have hNum :
      ∑ u ∈ B ∩ G.active,
          dynGraph_deg G u * ((1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * dynGraph_markovStep G x u) =
        (1 / 2 : ℝ) * (∑ u ∈ B ∩ G.active, dynGraph_deg G u * x u) +
          (1 / 2 : ℝ) * (∑ u ∈ B ∩ G.active, dynGraph_deg G u * dynGraph_markovStep G x u) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hNum]
  ring

theorem dynGraph_obsB_const_one {G : OpenCouplingGraph} {B : Finset ℕ}
    (hVol : 0 < dynGraph_vol G B) :
    dynGraph_obsB G B (fun _ => (1 : ℝ)) = 1 := by
  unfold dynGraph_obsB dynGraph_vol
  have hNum : ∑ u ∈ B ∩ G.active, dynGraph_deg G u * (1 : ℝ) = ∑ u ∈ B ∩ G.active, dynGraph_deg G u :=
    Finset.sum_congr rfl fun _ _ => mul_one _
  rw [hNum]
  exact div_self hVol.ne'

theorem dynGraph_obsB_indSet_eq_one {G : OpenCouplingGraph} {B : Finset ℕ}
    (hVol : 0 < dynGraph_vol G B) :
    dynGraph_obsB G B (dynGraph_indSet B) = 1 := by
  unfold dynGraph_obsB dynGraph_vol
  have hNum : ∑ u ∈ B ∩ G.active, dynGraph_deg G u * dynGraph_indSet B u =
      ∑ u ∈ B ∩ G.active, dynGraph_deg G u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp [dynGraph_indSet, (Finset.mem_inter.mp hu).1]
  rw [hNum]
  exact div_self hVol.ne'

/-- **Zero Cut -> `Becoming.Kernel.Modal.Closed` & Functional `quotRel`:**
When `dynGraph_cut G B = 0`, `dynGraph_obsB G B` is strictly invariant under `dynGraph_lazyStep G`,
making every `dynGraph_macroThreshold` predicate `Modal.Closed` under `dynGraph_lazyMarkovStepRel G`
and collapsing `quotRel` to equality. -/
theorem dynGraph_zero_cut_modal_closed {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {B : Finset ℕ} (hCutZero : dynGraph_cut G B = 0) :
    (∀ thresh : ℝ, Closed (dynGraph_lazyMarkovStepRel G) (dynGraph_macroThreshold G B thresh)) ∧
    (∀ P : (ℕ → ℝ) → Prop,
      Closed (dynGraph_blanketQuotEq G B) P → Closed (dynGraph_lazyMarkovStepRel G) P) ∧
    (∀ k k' : ℝ, quotRel (dynGraph_obsB G B) (dynGraph_lazyMarkovStepRel G) k k' → k = k') := by
  have hEdges : ∀ u ∈ B ∩ G.active, ∀ v ∈ G.active \ B, G.weight u v = 0 := by
    unfold dynGraph_cut at hCutZero
    have hOuter : ∀ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
        Finset.sum_nonneg fun v _ => hValid.nonneg u v).mp hCutZero
    intro u hu v hv
    exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hValid.nonneg u w).mp (hOuter u hu) v hv
  have hStep : ∀ x : ℕ → ℝ, dynGraph_obsB G B (dynGraph_lazyStep G x) = dynGraph_obsB G B x := by
    intro x
    have hM := dynGraph_obsB_markovStep_sub hValid B x
    have hSumZero : ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * (x v - x u) = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      rw [hEdges u hu v hv, zero_mul]
    rw [hSumZero, zero_div] at hM
    have hL := dynGraph_obsB_lazyStep_sub G B x
    rw [hM, mul_zero] at hL
    linarith
  have h1 : ∀ thresh : ℝ, Closed (dynGraph_lazyMarkovStepRel G) (dynGraph_macroThreshold G B thresh) := by
    intro thresh x hx y hy
    unfold dynGraph_lazyMarkovStepRel at hy
    unfold dynGraph_macroThreshold at *
    rw [hy, hStep x]
    exact hx
  have h2 : ∀ P : (ℕ → ℝ) → Prop,
      Closed (dynGraph_blanketQuotEq G B) P → Closed (dynGraph_lazyMarkovStepRel G) P := by
    intro P hQuot x hx y hy
    unfold dynGraph_lazyMarkovStepRel at hy
    refine hQuot x hx y ?_
    unfold dynGraph_blanketQuotEq
    rw [hy, hStep x]
  have h3 : ∀ k k' : ℝ,
      quotRel (dynGraph_obsB G B) (dynGraph_lazyMarkovStepRel G) k k' → k = k' := by
    rintro k k' ⟨x, y, hx, hy, hky⟩
    unfold dynGraph_lazyMarkovStepRel at hy
    rw [← hx, ← hky, hy, hStep x]
  exact ⟨h1, h2, h3⟩

/-- **Positive Cut -> `Becoming.Kernel.Modal.FiberSplit`:**
When `0 < dynGraph_cut G B` and `0 < dynGraph_vol G B`, `fun _ => 1` and `dynGraph_indSet B` share
`dynGraph_obsB G B = 1`, yet `dynGraph_lazyStep` keeps `1` on `fun _ => 1` while dropping to
`1 - dynGraph_conductance G B / 2` on `dynGraph_indSet B`, witnessing `FiberSplit`. -/
theorem dynGraph_positive_cut_fiberSplit {G : OpenCouplingGraph} (hValid : OpenGraphValid G)
    {B : Finset ℕ} (hVol : 0 < dynGraph_vol G B) (hCutPos : 0 < dynGraph_cut G B) :
    let thresh := 1 - dynGraph_conductance G B / 4
    FiberSplit (dynGraph_obsB G B) (dynGraph_macroStableAt G B thresh) ∧
    ¬ Closed (dynGraph_blanketQuotEq G B) (dynGraph_macroStableAt G B thresh) ∧
    (¬ ∃ monitor : ℝ → Prop, ∀ x, dynGraph_macroStableAt G B thresh x ↔ monitor (dynGraph_obsB G B x)) := by
  intro thresh
  have hCondPos : 0 < dynGraph_conductance G B := div_pos hCutPos hVol
  have hObs1 : dynGraph_obsB G B (fun _ => (1 : ℝ)) = 1 := dynGraph_obsB_const_one hVol
  have hObs2 : dynGraph_obsB G B (dynGraph_indSet B) = 1 := dynGraph_obsB_indSet_eq_one hVol
  have hSame : dynGraph_obsB G B (fun _ => (1 : ℝ)) = dynGraph_obsB G B (dynGraph_indSet B) := by
    rw [hObs1, hObs2]
  have hM1 : dynGraph_obsB G B (dynGraph_markovStep G (fun _ => (1 : ℝ))) = 1 := by
    have hDiff := dynGraph_obsB_markovStep_sub hValid B (fun _ => (1 : ℝ))
    have hZero : ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B, G.weight u v * ((1 : ℝ) - 1) = 0 := by
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by ring
    rw [hZero, zero_div, hObs1] at hDiff
    linarith
  have hL1 : dynGraph_obsB G B (dynGraph_lazyStep G (fun _ => (1 : ℝ))) = 1 := by
    have hL := dynGraph_obsB_lazyStep_sub G B (fun _ => (1 : ℝ))
    rw [hObs1, hM1, sub_self, mul_zero] at hL
    linarith
  have hM2 : dynGraph_obsB G B (dynGraph_markovStep G (dynGraph_indSet B)) =
      1 - dynGraph_conductance G B := by
    have hDiff := dynGraph_obsB_markovStep_sub hValid B (dynGraph_indSet B)
    have hNeg :
        ∑ u ∈ B ∩ G.active, ∑ v ∈ G.active \ B,
            G.weight u v * (dynGraph_indSet B v - dynGraph_indSet B u) =
          -dynGraph_cut G B := by
      unfold dynGraph_cut
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have huB : u ∈ B := (Finset.mem_inter.mp hu).1
      have hvNotB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      simp [dynGraph_indSet, huB, hvNotB]
    rw [hNeg, neg_div, hObs2] at hDiff
    unfold dynGraph_conductance
    linarith
  have hL2 : dynGraph_obsB G B (dynGraph_lazyStep G (dynGraph_indSet B)) =
      1 - dynGraph_conductance G B / 2 := by
    have hL := dynGraph_obsB_lazyStep_sub G B (dynGraph_indSet B)
    rw [hObs2, hM2] at hL
    linarith
  have hYes : dynGraph_macroStableAt G B thresh (fun _ => (1 : ℝ)) := by
    unfold dynGraph_macroStableAt
    rw [hL1]
    dsimp [thresh]
    linarith
  have hNo : ¬ dynGraph_macroStableAt G B thresh (dynGraph_indSet B) := by
    unfold dynGraph_macroStableAt
    rw [hL2]
    dsimp [thresh]
    linarith
  have hSplit : FiberSplit (dynGraph_obsB G B) (dynGraph_macroStableAt G B thresh) :=
    ⟨fun _ => 1, dynGraph_indSet B, hSame, hYes, hNo⟩
  exact ⟨hSplit, not_closed_of_fiberSplit hSplit, fiberSplit_refutes_reads_off hSplit⟩

/-- Concrete kernel bridge instantiation on `dynGraph_twoBlanket` (`FiberSplit`) and its
zero-cross-cut plasticity image (`Kernel.Modal.Closed`). -/
theorem dynGraph_concrete_kernel_bridge :
    FiberSplit (dynGraph_obsB dynGraph_twoBlanket {1, 2})
      (dynGraph_macroStableAt dynGraph_twoBlanket {1, 2}
        (1 - dynGraph_conductance dynGraph_twoBlanket {1, 2} / 4)) ∧
    (∀ thresh : ℝ,
      Closed (dynGraph_lazyMarkovStepRel (dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 2 0))
        (dynGraph_macroThreshold (dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 2 0)
          {1, 2} thresh)) := by
  have hVCI := dynGraph_twoBlanket_vol_cut_intra
  have hVolPos : 0 < dynGraph_vol dynGraph_twoBlanket {1, 2} := by linarith [hVCI.1]
  have hCutPos : 0 < dynGraph_cut dynGraph_twoBlanket {1, 2} := by linarith [hVCI.2.1]
  have hSplit := (dynGraph_positive_cut_fiberSplit dynGraph_twoBlanket_valid hVolPos hCutPos).1
  let G0 := dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 2 0
  have hValid0 : OpenGraphValid G0 :=
    dynGraph_plasticityStep_valid dynGraph_twoBlanket_valid {1, 2} (by norm_num) (by norm_num)
  have hScale := dynGraph_plasticityStep_cut_and_vol dynGraph_twoBlanket {1, 2} 2 0
  have hCut0 : dynGraph_cut G0 {1, 2} = 0 := by
    have hCutEq : dynGraph_cut G0 {1, 2} = 0 * dynGraph_cut dynGraph_twoBlanket {1, 2} := hScale.1
    linarith
  exact ⟨hSplit, (dynGraph_zero_cut_modal_closed hValid0 hCut0).1⟩

/-! ## Section 6: Boundary Separations (`验 ⊭`, `独 ⊭`) & Master Theorem -/

/-- Finite trajectory prefix over steps `0 .. T - 1` of a dynamic `OpenCouplingGraph` trace. -/
def dynGraph_tracePrefix (T : ℕ) (tr : ℕ → OpenCouplingGraph) : List OpenCouplingGraph :=
  (List.range T).map tr

/-- Eternal low-conductance spectral blanket predicate on a graph trajectory `tr`. -/
def dynGraph_eternalBlanket (B : Finset ℕ) (η : ℝ) (tr : ℕ → OpenCouplingGraph) : Prop :=
  ∀ t : ℕ, OpenGraphValid (tr t) ∧ 0 < dynGraph_vol (tr t) B ∧ dynGraph_conductance (tr t) B ≤ η

/-- Eternally coherent two-blanket trace. -/
noncomputable def dynGraph_foreverBlanketTrace (_ : ℕ) : OpenCouplingGraph :=
  dynGraph_twoBlanket

/-- Post-horizon thermal mixing trace agreeing with `dynGraph_twoBlanket` for `t < T` and
amplifying cross-cut coupling (`τ = 40`) from `t ≥ T`, raising conductance from `1 / 41` to `1 / 2`. -/
noncomputable def dynGraph_postHorizonMixingTrace (T t : ℕ) : OpenCouplingGraph :=
  if t < T then dynGraph_twoBlanket else dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 1 40

theorem dynGraph_tracePrefix_agree_before (T : ℕ) :
    dynGraph_tracePrefix T dynGraph_foreverBlanketTrace =
      dynGraph_tracePrefix T (dynGraph_postHorizonMixingTrace T) := by
  unfold dynGraph_tracePrefix
  apply List.map_congr_left
  intro t ht
  have hLt : t < T := List.mem_range.mp ht
  simp [dynGraph_foreverBlanketTrace, dynGraph_postHorizonMixingTrace, hLt]

/-- **`验 ⊭` (`dynGraph_finite_prefix_wall`):**
Finite passing prefixes of dynamic open-carrier trajectories never certify eternal spectral-blanket
viability (`Becoming.FinitePrefixFirewall`). -/
theorem dynGraph_finite_prefix_wall (T : ℕ) :
    (∀ refutes : List OpenCouplingGraph → Bool,
      (∀ tr, dynGraph_eternalBlanket {1, 2} (1 / 10) tr →
        refutes (dynGraph_tracePrefix T tr) = false) →
      refutes (dynGraph_tracePrefix T (dynGraph_postHorizonMixingTrace T)) = false) ∧
    (∀ cert : (ℕ → OpenCouplingGraph) → Prop,
      Closed (fun a b => dynGraph_tracePrefix T a = dynGraph_tracePrefix T b) cert →
      ¬ ((∀ tr, dynGraph_eternalBlanket {1, 2} (1 / 10) tr → cert tr) ∧
         (∀ tr, cert tr → dynGraph_eternalBlanket {1, 2} (1 / 10) tr))) := by
  have hAgree := dynGraph_tracePrefix_agree_before T
  have hSep := dynGraph_twoBlanket_spectral_separation
  have hVCI := dynGraph_twoBlanket_vol_cut_intra
  have hYes : dynGraph_eternalBlanket {1, 2} (1 / 10) dynGraph_foreverBlanketTrace := by
    intro _
    refine ⟨dynGraph_twoBlanket_valid, ?_, ?_⟩
    · show 0 < dynGraph_vol dynGraph_twoBlanket {1, 2}
      linarith [hVCI.1]
    · change dynGraph_conductance dynGraph_twoBlanket {1, 2} ≤ 1 / 10
      rw [hSep.2.1]
      norm_num
  have hNo : ¬ dynGraph_eternalBlanket {1, 2} (1 / 10) (dynGraph_postHorizonMixingTrace T) := by
    intro hAll
    have hCondAtT := (hAll T).2.2
    have hAtT :
        dynGraph_postHorizonMixingTrace T T =
          dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 1 40 := by
      simp [dynGraph_postHorizonMixingTrace]
    rw [hAtT] at hCondAtT
    have hScale := dynGraph_plasticityStep_cut_and_vol dynGraph_twoBlanket {1, 2} 1 40
    let Gmix := dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 1 40
    have hCutMix : dynGraph_cut Gmix {1, 2} = 40 := by
      have hCutEq : dynGraph_cut Gmix {1, 2} = 40 * dynGraph_cut dynGraph_twoBlanket {1, 2} := hScale.1
      linarith [hVCI.2.1]
    have hVolMix : dynGraph_vol Gmix {1, 2} = 80 := by
      rw [dynGraph_vol_eq_intra_add_cut Gmix {1, 2}, hCutMix]
      have hIntraMix : dynGraph_intraVol Gmix {1, 2} = 1 * dynGraph_intraVol dynGraph_twoBlanket {1, 2} :=
        hScale.2.1
      linarith [hVCI.2.2]
    have hCondMix : dynGraph_conductance Gmix {1, 2} = 1 / 2 := by
      unfold dynGraph_conductance
      rw [hCutMix, hVolMix]
      norm_num
    change dynGraph_conductance Gmix {1, 2} ≤ 1 / 10 at hCondAtT
    rw [hCondMix] at hCondAtT
    norm_num at hCondAtT
  refine ⟨fun refutes hSound =>
      FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        dynGraph_tracePrefix T hAgree hYes refutes hSound,
    fun cert hClosed =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => dynGraph_tracePrefix T a = dynGraph_tracePrefix T b)
        hAgree hYes hNo cert hClosed).2.2⟩

/-- Dynamical spectral blanket law over `(G, B, η)` independent of an evaluative choice `care : Bool`
toward an uncoupled outsider `99 ∉ G.active`. -/
def dynGraph_coreLaw (d : OpenCouplingGraph × Finset ℕ × ℝ) (_ : Bool) : Prop :=
  OpenGraphValid d.1 ∧
  d.2.1 ⊆ d.1.active ∧
  0 < dynGraph_vol d.1 d.2.1 ∧
  dynGraph_conductance d.1 d.2.1 ≤ d.2.2

/-- **`独 ⊭` (`dynGraph_evaluative_nonentailment`):**
Dynamic graph spectral emergence satisfies `Kernel.Modal.ParamIndep` (`EvaluativeIndependence.Independent`)
with respect to assigning reserve/care to an uncoupled outsider `99 ∉ G.active`, preserves
`dynGraph_conductance` identically under uncoupled outsider birth, and never entails `Target care`
(`ParamIndep.cannot_entail`). -/
theorem dynGraph_evaluative_nonentailment :
    ParamIndep dynGraph_coreLaw ∧
    (∀ care : Bool,
      let G_ext := dynGraph_birth dynGraph_twoBlanket 99 (if care then 1 else 0) (fun _ => 0)
      dynGraph_coreLaw (dynGraph_twoBlanket, {1, 2}, 1 / 10) care ∧
      OpenGraphValid G_ext ∧
      dynGraph_conductance G_ext {1, 2} = dynGraph_conductance dynGraph_twoBlanket {1, 2}) ∧
    ¬ (∀ d' care, dynGraph_coreLaw d' care → care = true) := by
  have hInd : ParamIndep dynGraph_coreLaw := fun _ _ _ h => h
  have hSep := dynGraph_twoBlanket_spectral_separation
  have hVCI := dynGraph_twoBlanket_vol_cut_intra
  have hBSub : ({1, 2} : Finset ℕ) ⊆ dynGraph_twoBlanket.active := by
    rw [dynGraph_twoBlanket_active]
    decide
  have hVolPos : 0 < dynGraph_vol dynGraph_twoBlanket {1, 2} := by linarith [hVCI.1]
  have hd0 : dynGraph_coreLaw (dynGraph_twoBlanket, {1, 2}, 1 / 10) false :=
    ⟨dynGraph_twoBlanket_valid, hBSub, hVolPos, by rw [hSep.2.1]; norm_num⟩
  have hFresh99 : (99 : ℕ) ∉ dynGraph_twoBlanket.active := by
    rw [dynGraph_twoBlanket_active]
    decide
  have hBoth : ∀ care : Bool,
      let G_ext := dynGraph_birth dynGraph_twoBlanket 99 (if care then 1 else 0) (fun _ => 0)
      dynGraph_coreLaw (dynGraph_twoBlanket, {1, 2}, 1 / 10) care ∧
      OpenGraphValid G_ext ∧
      dynGraph_conductance G_ext {1, 2} = dynGraph_conductance dynGraph_twoBlanket {1, 2} := by
    intro care G_ext
    have hValidExt : OpenGraphValid G_ext :=
      dynGraph_birth_valid dynGraph_twoBlanket_valid hFresh99 _ (fun _ _ => le_rfl)
    have hWeightEq : ∀ x y, x ∈ dynGraph_twoBlanket.active → y ∈ dynGraph_twoBlanket.active →
        G_ext.weight x y = dynGraph_twoBlanket.weight x y := by
      intro x y hx hy
      have hx99 : x ≠ 99 := fun h => hFresh99 (h ▸ hx)
      have hy99 : y ≠ 99 := fun h => hFresh99 (h ▸ hy)
      dsimp only [G_ext, dynGraph_birth]
      simp [hx99, hy99, hx, hy]
    have hDegEq : ∀ x ∈ dynGraph_twoBlanket.active,
        dynGraph_deg G_ext x = dynGraph_deg dynGraph_twoBlanket x := by
      intro x hx
      unfold dynGraph_deg
      have hAct : G_ext.active = insert 99 dynGraph_twoBlanket.active := rfl
      rw [hAct, Finset.sum_insert hFresh99]
      have hx99 : x ≠ 99 := fun h => hFresh99 (h ▸ hx)
      have hAt99 : G_ext.weight x 99 = 0 := by
        dsimp only [G_ext, dynGraph_birth]
        simp [hx99, hx]
      have hRest : ∑ v ∈ dynGraph_twoBlanket.active, G_ext.weight x v =
          ∑ v ∈ dynGraph_twoBlanket.active, dynGraph_twoBlanket.weight x v :=
        Finset.sum_congr rfl fun v hv => hWeightEq x v hx hv
      rw [hAt99, hRest, zero_add]
    have hInterExt : ({1, 2} : Finset ℕ) ∩ G_ext.active = {1, 2} := by
      dsimp only [G_ext, dynGraph_birth]
      rw [dynGraph_twoBlanket_active]
      decide
    have hInterOrig : ({1, 2} : Finset ℕ) ∩ dynGraph_twoBlanket.active = {1, 2} :=
      Finset.inter_eq_left.mpr hBSub
    have hVolExt : dynGraph_vol G_ext {1, 2} = dynGraph_vol dynGraph_twoBlanket {1, 2} := by
      unfold dynGraph_vol
      rw [hInterExt, hInterOrig]
      refine Finset.sum_congr rfl fun u hu => hDegEq u (hBSub hu)
    have hComplExt : G_ext.active \ {1, 2} = insert 99 (dynGraph_twoBlanket.active \ {1, 2}) := by
      ext z
      dsimp only [G_ext, dynGraph_birth]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hzA, hzNot⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzA, hzNot⟩
      · rintro (rfl | ⟨hzA, hzNot⟩)
        · exact ⟨Or.inl rfl, by decide⟩
        · exact ⟨Or.inr hzA, hzNot⟩
    have h99NotDiff : (99 : ℕ) ∉ dynGraph_twoBlanket.active \ {1, 2} := fun h =>
      hFresh99 (Finset.mem_sdiff.mp h).1
    have hCutExt : dynGraph_cut G_ext {1, 2} = dynGraph_cut dynGraph_twoBlanket {1, 2} := by
      unfold dynGraph_cut
      rw [hInterExt, hInterOrig, hComplExt]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_insert h99NotDiff]
      have huA := hBSub hu
      have hu99 : u ≠ 99 := fun h => hFresh99 (h ▸ huA)
      have hU99 : G_ext.weight u 99 = 0 := by
        dsimp only [G_ext, dynGraph_birth]
        simp [hu99, huA]
      have hRest :
          ∑ v ∈ dynGraph_twoBlanket.active \ {1, 2}, G_ext.weight u v =
            ∑ v ∈ dynGraph_twoBlanket.active \ {1, 2}, dynGraph_twoBlanket.weight u v := by
        refine Finset.sum_congr rfl fun v hv => hWeightEq u v huA (Finset.mem_sdiff.mp hv).1
      rw [hU99, hRest, zero_add]
    have hCondEq : dynGraph_conductance G_ext {1, 2} = dynGraph_conductance dynGraph_twoBlanket {1, 2} := by
      unfold dynGraph_conductance
      rw [hCutExt, hVolExt]
    exact ⟨hInd (dynGraph_twoBlanket, {1, 2}, 1 / 10) false care hd0, hValidExt, hCondEq⟩
  have hNoEnt : ¬ (∀ d' care, dynGraph_coreLaw d' care → care = true) :=
    ParamIndep.cannot_entail (law := dynGraph_coreLaw) hInd
      (d := (dynGraph_twoBlanket, {1, 2}, 1 / 10)) (v := false) hd0 (v₀ := false) Bool.noConfusion
  exact ⟨hInd, hBoth, hNoEnt⟩

/-- Named Prop master witness packaging all six dynamic-graph spectral emergence pillars. -/
structure DynamicGraphMasterWitness : Prop where
  perm_invariance :
    ∀ (σ : Equiv.Perm ℕ) (G : OpenCouplingGraph) (B : Finset ℕ) (f : ℕ → ℝ),
      dynGraph_conductance (dynGraph_permute σ G) (B.map σ.toEmbedding) = dynGraph_conductance G B ∧
      dynGraph_dirichlet (dynGraph_permute σ G) (fun v => f (σ.symm v)) = dynGraph_dirichlet G f ∧
      dynGraph_totalReserve (dynGraph_permute σ G) = dynGraph_totalReserve G
  merge_coarse_grain :
    ∀ (G : OpenCouplingGraph), OpenGraphValid G →
      ∀ (u v u_m : ℕ), u ∈ G.active → v ∈ G.active → u ≠ v → u_m ∉ G.active →
      ∀ (f f_tilde : ℕ → ℝ),
        f_tilde u = f u_m → f_tilde v = f u_m →
        (∀ x ∈ (G.active.erase u).erase v, f_tilde x = f x) →
        0 < dynGraph_volNormSq (dynGraph_merge G u v u_m) f →
        dynGraph_dirichlet G f_tilde = dynGraph_dirichlet (dynGraph_merge G u v u_m) f ∧
        dynGraph_rayleighQuotient G f_tilde ≤ dynGraph_rayleighQuotient (dynGraph_merge G u v u_m) f
  budding_strengthens :
    ∀ (G : OpenCouplingGraph), OpenGraphValid G →
      ∀ (u u₁ u₂ : ℕ) (B : Finset ℕ),
        u₁ ∉ G.active → u₂ ∉ G.active → u₁ ≠ u₂ → B ⊆ G.active → u ∈ B →
        ∀ (alpha w_sib : ℝ), 0 < alpha → alpha < 1 → 0 < w_sib → 0 < dynGraph_cut G B →
        dynGraph_conductance (dynGraph_split G u u₁ u₂ alpha w_sib)
          (insert u₁ (insert u₂ (B.erase u))) < dynGraph_conductance G B
  oversplit_wall :
    (∀ (G : OpenCouplingGraph) (u u₁ u₂ : ℕ), u₁ ≠ u₂ → ∀ (alpha w_sib floor : ℝ),
      G.reserve u < 2 * floor →
      min ((dynGraph_split G u u₁ u₂ alpha w_sib).reserve u₁)
          ((dynGraph_split G u u₁ u₂ alpha w_sib).reserve u₂) < floor) ∧
    (∀ (G : OpenCouplingGraph), OpenGraphValid G →
      ∀ (u u₁ u₂ : ℕ), u ∈ G.active → u₁ ∉ G.active → u₂ ∉ G.active → u₁ ≠ u₂ →
      ∀ (alpha w_sib phi_max : ℝ), 0 < alpha → alpha < 1 → 0 ≤ w_sib →
      0 < dynGraph_deg G u → 0 < phi_max → phi_max < 1 →
      w_sib < ((1 - phi_max) / phi_max) * (alpha * dynGraph_deg G u) →
      phi_max < dynGraph_escapeRatio (dynGraph_split G u u₁ u₂ alpha w_sib) u₁ {u₁, u₂})
  concrete_and_kernel_bridge :
    dynGraph_conductance dynGraph_twoBlanket {1, 2} = 1 / 41 ∧
    dynGraph_conductance dynGraph_twoBlanket {1, 3} = 81 / 82 ∧
    FiberSplit (dynGraph_obsB dynGraph_twoBlanket {1, 2})
      (dynGraph_macroStableAt dynGraph_twoBlanket {1, 2}
        (1 - dynGraph_conductance dynGraph_twoBlanket {1, 2} / 4)) ∧
    (∀ thresh : ℝ,
      Closed (dynGraph_lazyMarkovStepRel (dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 2 0))
        (dynGraph_macroThreshold (dynGraph_plasticityStep dynGraph_twoBlanket {1, 2} 2 0)
          {1, 2} thresh))
  boundary_separations :
    (∀ (T : ℕ) (cert : (ℕ → OpenCouplingGraph) → Prop),
      Closed (fun a b => dynGraph_tracePrefix T a = dynGraph_tracePrefix T b) cert →
      ¬ ((∀ tr, dynGraph_eternalBlanket {1, 2} (1 / 10) tr → cert tr) ∧
         (∀ tr, cert tr → dynGraph_eternalBlanket {1, 2} (1 / 10) tr))) ∧
    (ParamIndep dynGraph_coreLaw ∧ ¬ (∀ d' care, dynGraph_coreLaw d' care → care = true))

/-- Master theorem constructing `DynamicGraphMasterWitness` across permutation invariance,
coarse-graining Rayleigh contraction, mitosis strengthening, `WALL_DYN_OVERSPLIT`, concrete
dynamic 2-to-4 spectral separation + `Modal.Closed`/`FiberSplit` bridge, and `验 ⊭` / `独 ⊭`. -/
theorem dynamic_graph_spectral_emergence_master : DynamicGraphMasterWitness := by
  have hSep := dynGraph_twoBlanket_spectral_separation
  have hBridge := dynGraph_concrete_kernel_bridge
  have hEval := dynGraph_evaluative_nonentailment
  refine {
    perm_invariance := fun σ G B f =>
      ⟨dynGraph_conductance_permute σ G B,
       dynGraph_dirichlet_permute σ G f,
       dynGraph_totalReserve_permute σ G⟩
    merge_coarse_grain := fun G hValid u v u_m hu hv huv hm f f_tilde hfu hfv hfS hNormPos =>
      ⟨dynGraph_merge_dirichlet_pullback G hu hv huv hm f f_tilde hfu hfv hfS,
       dynGraph_merge_rayleigh_contraction hValid hu hv huv hm f f_tilde hfu hfv hfS hNormPos⟩
    budding_strengthens := fun G hValid u u₁ u₂ B hu₁ hu₂ hDiff hBSub huB alpha w_sib _ _ hwPos hCutPos => by
      have hSplit := dynGraph_split_cut_and_vol hValid hu₁ hu₂ hDiff hBSub huB alpha w_sib
      have hVolPos : 0 < dynGraph_vol G B := lt_of_lt_of_le hCutPos (dynGraph_cut_le_vol hValid B)
      have hVolLt : dynGraph_vol G B < dynGraph_vol (dynGraph_split G u u₁ u₂ alpha w_sib)
          (insert u₁ (insert u₂ (B.erase u))) := by
        linarith [hSplit.2.1]
      unfold dynGraph_conductance
      rw [hSplit.1]
      exact div_lt_div_of_pos_left hCutPos hVolPos hVolLt
    oversplit_wall := ⟨fun G u u₁ u₂ hDiff alpha w_sib floor hBelow =>
      dynGraph_wall_oversplit_dilution G hDiff hBelow,
      fun G hValid u u₁ u₂ hu hu₁ hu₂ hDiff alpha w_sib phi_max hA0 hA1 hw hDeg hP0 hP1 hLt =>
      (dynGraph_wall_weak_sibling_fragmentation hValid hu hu₁ hu₂ hDiff hA0 hA1 hw hDeg hP0 hP1).1.mp hLt⟩
    concrete_and_kernel_bridge := ⟨hSep.2.1, hSep.2.2.2.1, hBridge.1, hBridge.2⟩
    boundary_separations := ⟨fun T => (dynGraph_finite_prefix_wall T).2, ⟨hEval.1, hEval.2.2⟩⟩
  }

end Item12ScopePhaseBoundary.DynamicGraphSpectralEmergence
