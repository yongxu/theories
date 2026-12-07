import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import CausalMetricEquivalence.CausalOrderToConformalMetric

/-!
# Inertial Geodesics, Weak Equivalence Principle, and Tidal Curvature (`CausalMetricEquivalence.GeodesicAndEquivalencePrinciple`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal`,
`Becoming.FinitePrefixFirewall`, `CFP9DiscreteGaugeGravity.DynamicCausalSets`, and
`CausalMetricEquivalence.CausalOrderToConformalMetric`.

Formalizes:
1. **Inertial geodesics (`IsInertialGeodesic`):**
   Causal chains maximizing discrete proper time (`c.len = properTime C x y`), existence whenever
   `C.prec x y`, global chain maximality, and `CausalIso` invariance.
2. **Weak Equivalence Principle from carrier-blindness (`weak_equivalence_principle_from_carrier_blindness`):**
   Any internal `Species` labels evolving purely under the shared causal relation `C.rel` maximize
   the identical proper-time functional and share identical geodesic classes (`Modal.Closed` and
   `Modal.ParamIndep` over species exchange).
3. **Species-coupled force countermodel (`species_coupled_force_breaks_wep`):**
   Any species-dependent coupling `q : Species → Int` separating a neutral species (`q s₀ = 0`)
   from a coupled species (`1 ≤ q s₁`) splits optimal trajectories on identical underlying causal
   chains, refuting every purely geometric (`SameCausalChain`-closed) optimality classifier via
   `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
4. **Local flatness vs. global tidal geodesic deviation (`local_flatness_vs_global_tidal_deviation`):**
   Constructs `flatDiamond2D` (`discreteCurvature = 0`) and `curvedDiamond2D` (`discreteCurvature = -8`)
   whose single-worldline observations along `0 ≺ 1 ≺ 5` coincide identically:
   `Modal.agree_refutes_closed_cert` refutes every single-worldline curvature classifier, while
   `Modal.widening_refines_separates` separates flat vs. curved regimes once paired-geodesic
   tidal separation on `(0, 4)` / `(2, 4)` is observed.
-/

namespace CausalMetricEquivalence

open Becoming
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-! ## 1. Inertial Geodesics -/

/-- A causal chain `c : CausalChain C x y` is an inertial geodesic when it maximizes discrete
proper time between `x` and `y` (`c.len = properTime C x y`). -/
def IsInertialGeodesic (C : CausalPoset) (x y : Nat) (c : CausalChain C x y) : Prop :=
  c.len = properTime C x y

/-- Whenever `C.prec x y`, an inertial geodesic `CausalChain C x y` exists. -/
theorem exists_inertial_geodesic (C : CausalPoset) {x y : Nat} (hxy : C.prec x y) :
    ∃ c : CausalChain C x y, IsInertialGeodesic C x y c :=
  exists_max_causalChain C hxy

/-- Every inertial geodesic maximizes chain step length over all causal chains from `x` to `y`. -/
theorem inertialGeodesic_maximizes {C : CausalPoset} {x y : Nat} {g : CausalChain C x y}
    (hg : IsInertialGeodesic C x y g) (c : CausalChain C x y) :
    c.len ≤ g.len :=
  hg ▸ causalChain_len_le_properTime c

/-- Order-preserving causal isomorphisms preserve inertial geodesics. -/
theorem causalIso_preserves_inertialGeodesic {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x y : Nat} (hx : x < C₁.size) (hy : y < C₁.size) {g : CausalChain C₁ x y}
    (hg : IsInertialGeodesic C₁ x y g) :
    IsInertialGeodesic C₂ (iso.fwd x) (iso.fwd y) (mapCausalChain iso g) := by
  change (mapCausalChain iso g).len = properTime C₂ (iso.fwd x) (iso.fwd y)
  rw [mapCausalChain_len iso g, hg, causalIso_preserves_properTime iso hx hy]

/-! ## 2. Weak Equivalence Principle from Carrier-Blindness -/

/-- A particle worldline pairing an underlying causal trajectory `chain` with an internal
species/carrier label `species : Species`. -/
structure ParticleWorldline (C : CausalPoset) (Species : Type) (x y : Nat) where
  chain : CausalChain C x y
  species : Species

/-- Proper-time objective evaluated on a free-falling particle worldline. -/
def freeProperTime {C : CausalPoset} {Species : Type} {x y : Nat}
    (w : ParticleWorldline C Species x y) : Nat :=
  w.chain.len

/-- A particle worldline follows a free geodesic iff its underlying causal chain is an inertial geodesic. -/
def IsFreeGeodesic {C : CausalPoset} {Species : Type} {x y : Nat}
    (w : ParticleWorldline C Species x y) : Prop :=
  IsInertialGeodesic C x y w.chain

/-- Geometric chain equivalence between two worldlines ignoring internal species labels. -/
def SameCausalChain {C : CausalPoset} {Species : Type} {x y : Nat}
    (w₁ w₂ : ParticleWorldline C Species x y) : Prop :=
  w₁.chain = w₂.chain

/-- A general species-indexed trajectory objective is carrier-blind when it evaluates identically
across all internal species labels on every causal chain. -/
def CarrierBlindObjective (C : CausalPoset) (Species : Type)
    (obj : Species → {x y : Nat} → CausalChain C x y → Int) : Prop :=
  ∀ (s₁ s₂ : Species) (x y : Nat) (c : CausalChain C x y), obj s₁ c = obj s₂ c

/-- **Weak Equivalence Principle from Carrier-Blindness (`weak_equivalence_principle_from_carrier_blindness`, `0` axioms):**
Distinct internal `Species` evolving purely under shared causal order `C.rel` (and any
carrier-blind objective `obj`):
1. assign identical free proper time (`freeProperTime ⟨c, s₁⟩ = freeProperTime ⟨c, s₂⟩`),
2. share identical inertial geodesic classes (`IsFreeGeodesic ⟨c, s₁⟩ ↔ IsFreeGeodesic ⟨c, s₂⟩`),
3. make `IsFreeGeodesic` `Modal.Closed` under `SameCausalChain` and `Modal.ParamIndep` over `Species`,
4. preserve identical objective values across any `CarrierBlindObjective`. -/
theorem weak_equivalence_principle_from_carrier_blindness
    (C : CausalPoset) (Species : Type) {x y : Nat}
    (c : CausalChain C x y) (s₁ s₂ : Species)
    (obj : Species → {u v : Nat} → CausalChain C u v → Int)
    (hBlind : CarrierBlindObjective C Species obj) :
    (freeProperTime ⟨c, s₁⟩ = freeProperTime ⟨c, s₂⟩ ∧
     (IsFreeGeodesic ⟨c, s₁⟩ ↔ IsFreeGeodesic ⟨c, s₂⟩)) ∧
    (Closed (SameCausalChain (C := C) (Species := Species) (x := x) (y := y)) IsFreeGeodesic ∧
     ParamIndep (fun (c' : CausalChain C x y) (s : Species) => IsFreeGeodesic ⟨c', s⟩)) ∧
    obj s₁ c = obj s₂ c :=
  ⟨⟨rfl, Iff.rfl⟩,
   ⟨fun _ h _ hEq => by
      change IsInertialGeodesic C x y _
      change _ = _ at hEq
      exact hEq ▸ h,
    fun _ _ _ h => h⟩,
   hBlind s₁ s₂ x y c⟩

/-! ## 3. Species-Coupled Force Countermodel Breaking WEP -/

/-- Canonical two-species type for concrete WEP-breaking demonstration. -/
inductive ChargeSpecies where
  | neutral
  | charged

/-- Canonical coupling charge (`neutral ↦ 0`, `charged ↦ 1`). -/
def canonicalCharge : ChargeSpecies → Int
  | .neutral => 0
  | .charged => 1

/-- Two-step inertial chain `0 ≺ 2 ≺ 1` inside `thinDiamondWitness`. -/
def thinInertialChain : CausalChain thinDiamondWitness 0 1 :=
  .cons (w := 2) rfl (.step rfl)

/-- One-step direct link `0 ≺ 1` inside `thinDiamondWitness`. -/
def thinDirectChain : CausalChain thinDiamondWitness 0 1 :=
  .step rfl

/-- Background external field flux along a `thinDiamondWitness` chain (`2` on direct link,
`0` on composite chain). -/
def thinFieldFlux : {x y : Nat} → CausalChain thinDiamondWitness x y → Int
  | _, _, .step _ => 2
  | _, _, .cons _ _ => 0

/-- Species-coupled trajectory action `Int.ofNat c.len + q s * thinFieldFlux c`. -/
def speciesCoupledAction {Species : Type} (q : Species → Int) (s : Species)
    {x y : Nat} (c : CausalChain thinDiamondWitness x y) : Int :=
  Int.ofNat c.len + q s * thinFieldFlux c

/-- Optimality of a particle worldline under a species-coupled action on `thinDiamondWitness`. -/
def IsCoupledOptimal {Species : Type} (q : Species → Int)
    (w : ParticleWorldline thinDiamondWitness Species 0 1) : Prop :=
  ∀ c' : CausalChain thinDiamondWitness 0 1,
    speciesCoupledAction q w.species c' ≤ speciesCoupledAction q w.species w.chain

/-- For any species `s₀` with zero coupling `q s₀ = 0`, `thinInertialChain` is optimal. -/
theorem neutral_inertial_optimal {Species : Type} (q : Species → Int) {s₀ : Species}
    (hZero : q s₀ = 0) :
    IsCoupledOptimal q ⟨thinInertialChain, s₀⟩ := by
  intro c'
  have hLen : c'.len ≤ 2 := by
    have h1 := causalChain_len_le_properTime c'
    rw [thinDiamond_values.1] at h1
    exact h1
  have hAct' : speciesCoupledAction q s₀ c' = Int.ofNat c'.len := by
    change Int.ofNat c'.len + q s₀ * thinFieldFlux c' = Int.ofNat c'.len
    rw [hZero]
    have hZM : (0 : Int) * thinFieldFlux c' = 0 := by
      cases c' <;> rfl
    rw [hZM, Int.add_zero]
  have hActInert : speciesCoupledAction q s₀ thinInertialChain = Int.ofNat 2 := by
    change Int.ofNat (1 + 1) + q s₀ * 0 = Int.ofNat 2
    rw [hZero, Int.mul_zero, Int.add_zero]
  rw [hAct', hActInert]
  cases hc : c'.len with
  | zero => exact ⟨2⟩
  | succ m =>
    cases m with
    | zero => exact ⟨1⟩
    | succ p =>
      cases p with
      | zero => exact ⟨0⟩
      | succ r =>
        rw [hc] at hLen
        exact absurd hLen (Nat.not_succ_le_self 2 |>.imp (fun h => Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r)))) h))

/-- For any species `s₁` with positive coupling `1 ≤ q s₁`, `thinInertialChain` fails optimality
because `thinDirectChain` strictly beats it. -/
theorem coupled_inertial_not_optimal {Species : Type} (q : Species → Int) {s₁ : Species}
    (hPos : (1 : Int) ≤ q s₁) :
    ¬ IsCoupledOptimal q ⟨thinInertialChain, s₁⟩ := by
  intro hOpt
  have hCmp := hOpt thinDirectChain
  have hActDir : speciesCoupledAction q s₁ thinDirectChain = 1 + q s₁ * 2 := rfl
  have hActInert : speciesCoupledAction q s₁ thinInertialChain = 2 := by
    change Int.ofNat (1 + 1) + q s₁ * 0 = 2
    rw [Int.mul_zero, Int.add_zero]
    rfl
  rw [hActDir, hActInert] at hCmp
  cases hq : q s₁ with
  | negSucc n =>
    rw [hq] at hPos
    have hNeg : Int.negSucc n - (1 : Int) = Int.negSucc (n + 1) := rfl
    have hAbs : Int.NonNeg (Int.negSucc (n + 1)) := hNeg ▸ hPos
    exact nomatch hAbs
  | ofNat n =>
    cases n with
    | zero =>
      rw [hq] at hPos
      exact nomatch hPos
    | succ k =>
      rw [hq] at hCmp
      have hSubEq : 1 + (k + 1) * 2 - 2 = (k + k) + 1 := by
        have hMul : (k + 1) * 2 = k * 2 + 2 := Nat.succ_mul k 2
        have hTwo : k * 2 = k + k := Nat.mul_two k
        rw [hMul, hTwo, ← Nat.add_assoc 1 (k + k) 2, Nat.add_comm 1 (k + k)]
        exact Naturals.add_sub_cancel (k + k + 1) 2
      have hNeg : (2 : Int) - (1 + Int.ofNat (k + 1) * 2) = Int.negSucc (k + k) := by
        change Int.subNatNat 2 (1 + (k + 1) * 2) = Int.negSucc (k + k)
        exact Int.subNatNat_of_sub_eq_succ hSubEq
      have hAbs : Int.NonNeg (Int.negSucc (k + k)) := hNeg ▸ hCmp
      exact nomatch hAbs

/-- **Species-Coupled Force Breaks WEP (`species_coupled_force_breaks_wep`, `0` axioms):**
Whenever `q : Species → Int` vanishes at `s₀` and satisfies `1 ≤ q s₁`, worldlines
`⟨thinInertialChain, s₀⟩` and `⟨thinInertialChain, s₁⟩` share the identical causal chain
(`SameCausalChain`) while splitting `IsCoupledOptimal q`. Via
`Becoming.Kernel.Modal.agree_refutes_closed_cert`, no geometric (`SameCausalChain`-closed)
classifier `cert` can be both complete and sound for species-coupled optimal trajectories. -/
theorem species_coupled_force_breaks_wep {Species : Type} (q : Species → Int)
    {s₀ s₁ : Species} (hZero : q s₀ = 0) (hPos : (1 : Int) ≤ q s₁)
    (cert : ParticleWorldline thinDiamondWitness Species 0 1 → Prop)
    (hClosed : Closed SameCausalChain cert) :
    SameCausalChain ⟨thinInertialChain, s₀⟩ ⟨thinInertialChain, s₁⟩ ∧
    ((∀ w, cert w → IsCoupledOptimal q w) → ¬ cert ⟨thinInertialChain, s₀⟩) ∧
    ¬ ((∀ w, IsCoupledOptimal q w → cert w) ∧ (∀ w, cert w → IsCoupledOptimal q w)) := by
  have hAgree : SameCausalChain ⟨thinInertialChain, s₀⟩ ⟨thinInertialChain, s₁⟩ := rfl
  have hYes : IsCoupledOptimal q ⟨thinInertialChain, s₀⟩ := neutral_inertial_optimal q hZero
  have hNo : ¬ IsCoupledOptimal q ⟨thinInertialChain, s₁⟩ := coupled_inertial_not_optimal q hPos
  have hRef := agree_refutes_closed_cert hAgree hYes hNo cert hClosed
  exact ⟨hAgree, hRef.1, hRef.2.2⟩

/-! ## 4. Local Flatness vs. Global Tidal Geodesic Deviation -/

/-- Flat 6-event 2D causal poset with `discreteCurvature = 0` (`N₀ = 6, N₁ = 2, N₂ = 1`) and
inertial geodesic `0 ≺ 1 ≺ 5`. -/
def flatDiamond2DRel (x y : Nat) : Bool :=
  match x, y with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 => true
  | 1, 3 | 1, 4 | 1, 5 => true
  | 2, 3 => true
  | _, _ => false

/-- Flat 6-event 2D causal poset (`discreteCurvature = 0`). -/
def flatDiamond2D : CausalPoset where
  size := 6
  rel := flatDiamond2DRel
  bounded := by
    intro x y h
    match x, y with
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 3 | 1, 4 | 1, 5
    | 2, 3 => exact ⟨by decide, by decide⟩
    | 0, 0 | 0, _ + 6
    | 1, 0 | 1, 1 | 1, 2 | 1, _ + 6
    | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, 5 | 2, _ + 6
    | 3, _ | 4, _ | 5, _ | _ + 6, _ => exact Bool.noConfusion h
  irrefl := by
    intro x hx
    match x with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 6 _))
  trans := by
    intro x y z _ _ _ hxy hyz
    match x, y, z with
    | 0, 1, 3 | 0, 1, 4 | 0, 1, 5 | 0, 2, 3 => rfl
    | 0, 0, _ | 0, _ + 6, _
    | 1, 0, _ | 1, 1, _ | 1, 2, _ | 1, _ + 6, _
    | 2, 0, _ | 2, 1, _ | 2, 2, _ | 2, 4, _ | 2, 5, _ | 2, _ + 6, _
    | 3, _, _ | 4, _, _ | 5, _, _ | _ + 6, _, _ => exact Bool.noConfusion hxy
    | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, _ + 6
    | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 4 | 0, 2, 5 | 0, 2, _ + 6
    | 0, 3, _ | 0, 4, _ | 0, 5, _
    | 1, 3, _ | 1, 4, _ | 1, 5, _
    | 2, 3, _ =>
      match z with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact Bool.noConfusion hyz

/-- Curved 6-event causal poset obtained by adding the tidal convergence link `2 ≺ 4`
outside the observer worldline `0 ≺ 1 ≺ 5` (`discreteCurvature = -8`). -/
def curvedDiamond2DRel (x y : Nat) : Bool :=
  match x, y with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 => true
  | 1, 3 | 1, 4 | 1, 5 => true
  | 2, 3 | 2, 4 => true
  | _, _ => false

/-- Curved 6-event causal poset (`discreteCurvature = -8 ≠ 0`). -/
def curvedDiamond2D : CausalPoset where
  size := 6
  rel := curvedDiamond2DRel
  bounded := by
    intro x y h
    match x, y with
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 3 | 1, 4 | 1, 5
    | 2, 3 | 2, 4 => exact ⟨by decide, by decide⟩
    | 0, 0 | 0, _ + 6
    | 1, 0 | 1, 1 | 1, 2 | 1, _ + 6
    | 2, 0 | 2, 1 | 2, 2 | 2, 5 | 2, _ + 6
    | 3, _ | 4, _ | 5, _ | _ + 6, _ => exact Bool.noConfusion h
  irrefl := by
    intro x hx
    match x with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 6 _))
  trans := by
    intro x y z _ _ _ hxy hyz
    match x, y, z with
    | 0, 1, 3 | 0, 1, 4 | 0, 1, 5 | 0, 2, 3 | 0, 2, 4 => rfl
    | 0, 0, _ | 0, _ + 6, _
    | 1, 0, _ | 1, 1, _ | 1, 2, _ | 1, _ + 6, _
    | 2, 0, _ | 2, 1, _ | 2, 2, _ | 2, 5, _ | 2, _ + 6, _
    | 3, _, _ | 4, _, _ | 5, _, _ | _ + 6, _, _ => exact Bool.noConfusion hxy
    | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, _ + 6
    | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 5 | 0, 2, _ + 6
    | 0, 3, _ | 0, 4, _ | 0, 5, _
    | 1, 3, _ | 1, 4, _ | 1, 5, _
    | 2, 3, _ | 2, 4, _ =>
      match z with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact Bool.noConfusion hyz

/-- Computed discrete curvatures: `flatDiamond2D` has curvature `0`, `curvedDiamond2D` has `-8`. -/
theorem flat_vs_curved_curvature_values :
    discreteCurvature flatDiamond2D = 0 ∧
    discreteCurvature curvedDiamond2D = -8 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Single-worldline local observation along the inertial trajectory `0 ≺ 1 ≺ 5`. -/
def SingleWorldlineAgree (C₁ C₂ : CausalPoset) : Prop :=
  C₁.rel 0 1 = C₂.rel 0 1 ∧
  C₁.rel 1 5 = C₂.rel 1 5 ∧
  C₁.rel 0 5 = C₂.rel 0 5 ∧
  properTime C₁ 0 5 = properTime C₂ 0 5 ∧
  alexandrovIntervalCard C₁ 0 5 = alexandrovIntervalCard C₂ 0 5

/-- Paired-geodesic tidal observation adding the neighboring geodesic separation `(2, 4)` and
Alexandrov volume `|A(0, 4)|`. -/
def PairedTidalAgree (C₁ C₂ : CausalPoset) : Prop :=
  SingleWorldlineAgree C₁ C₂ ∧
  C₁.rel 2 4 = C₂.rel 2 4 ∧
  alexandrovIntervalCard C₁ 0 4 = alexandrovIntervalCard C₂ 0 4

/-- Zero discrete curvature predicate (`discreteCurvature C = 0`). -/
def IsZeroCurvature (C : CausalPoset) : Prop :=
  discreteCurvature C = 0

/-- Paired-geodesic tidal flatness predicate (neighboring geodesics remain tidally unlinked). -/
def TidalUnlinkedPair (C : CausalPoset) : Prop :=
  C.rel 2 4 = false ∧ alexandrovIntervalCard C 0 4 = 1

/-- Single-worldline agreement and paired-geodesic tidal split between `flatDiamond2D` and `curvedDiamond2D`. -/
theorem flat_curved_worldline_vs_tidal_values :
    SingleWorldlineAgree flatDiamond2D curvedDiamond2D ∧
    (TidalUnlinkedPair flatDiamond2D ∧ ¬ TidalUnlinkedPair curvedDiamond2D) := by
  refine ⟨⟨rfl, rfl, rfl, ?_, ?_⟩, ⟨⟨rfl, ?_⟩, ?_⟩⟩
  · decide
  · decide
  · decide
  · intro h
    have hRel : curvedDiamond2D.rel 2 4 = false := h.1
    exact Bool.noConfusion hRel

/-- **Local Flatness vs. Global Tidal Deviation (`local_flatness_vs_global_tidal_deviation`, `0` axioms):**
1. `flatDiamond2D` (`discreteCurvature = 0`) and `curvedDiamond2D` (`discreteCurvature = -8`)
   agree identically on single-worldline observations (`SingleWorldlineAgree`), so via
   `Becoming.Kernel.Modal.agree_refutes_closed_cert`, no `SingleWorldlineAgree`-closed
   certificate `cert` can detect zero vs. nonzero `discreteCurvature` (`IsZeroCurvature`).
2. Adding a second paired geodesic (`PairedTidalAgree`) strictly refines `SingleWorldlineAgree`
   (`Becoming.Kernel.Modal.widening_refines_separates`), refuting single-worldline classifiers
   for `TidalUnlinkedPair` while admitting an exact `PairedTidalAgree`-closed separator. -/
theorem local_flatness_vs_global_tidal_deviation
    (cert : CausalPoset → Prop)
    (hClosed : Closed SingleWorldlineAgree cert) :
    ((∀ C, cert C → IsZeroCurvature C) → ¬ cert flatDiamond2D) ∧
    ¬ ((∀ C, IsZeroCurvature C → cert C) ∧ (∀ C, cert C → IsZeroCurvature C)) ∧
    ((¬ ∃ c : CausalPoset → Prop, Closed SingleWorldlineAgree c ∧ ∀ C, c C ↔ TidalUnlinkedPair C) ∧
     (¬ PairedTidalAgree flatDiamond2D curvedDiamond2D)) := by
  have hCurv := flat_vs_curved_curvature_values
  have hObs := flat_curved_worldline_vs_tidal_values
  have hAgree : SingleWorldlineAgree flatDiamond2D curvedDiamond2D := hObs.1
  have hFlat : IsZeroCurvature flatDiamond2D := hCurv.1
  have hNotFlat : ¬ IsZeroCurvature curvedDiamond2D := by
    intro h
    change discreteCurvature curvedDiamond2D = 0 at h
    rw [hCurv.2] at h
    exact absurd h (by decide)
  have hRef := agree_refutes_closed_cert hAgree hFlat hNotFlat cert hClosed
  have hExactTidal : ∃ c : CausalPoset → Prop,
      Closed PairedTidalAgree c ∧ ∀ C, c C ↔ TidalUnlinkedPair C :=
    ⟨TidalUnlinkedPair,
     fun _ hT _ hPair => ⟨hPair.2.1.symm.trans hT.1, hPair.2.2.symm.trans hT.2⟩,
     fun _ => Iff.rfl⟩
  have hWide := widening_refines_separates
    (AgreeCoarse := SingleWorldlineAgree) (AgreeWide := PairedTidalAgree)
    (PropU := TidalUnlinkedPair)
    (fun _ _ h => h.1) hAgree hObs.2.1 hObs.2.2 hExactTidal
  exact ⟨hRef.1, hRef.2.2, ⟨hWide.2.1, hWide.2.2.1⟩⟩

end CausalMetricEquivalence
