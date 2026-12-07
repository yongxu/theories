import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets

/-!
# Causal Order, Proper Time, WEP, and Causal Dimension (`DiscreteCausalSpacetime.CausalOrderAndProperTime`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal`,
`Becoming.Kernel.FiniteCounting`, `Becoming.FinitePrefixFirewall`, `Becoming.Viability`,
and `CFP9DiscreteGaugeGravity.DynamicCausalSets` without `Mathlib`, `Std`, `Lean`,
`propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Absorbs `CFP10A` (`CausalMetricEquivalence`) in full:
1. **Causal chains and computable Lorentzian proper time (`CausalChain`, `properTime`, `IsCausalLink`):**
   Finite strict causal chains, computable discrete proper time `properTime C x y : Nat`,
   soundness (`exists_chain_of_longestChainAux`), completeness (`causalChain_len_le_properTime`),
   Lorentzian reverse triangle inequality (`properTime_reverse_triangle`), and causal isomorphism
   invariance (`causalIso_preserves_properTime`, `causalIso_preserves_links`).
2. **Malament order-alone blindness vs. order + Alexandrov volume (`order_alone_misses_conformal_volume`,
   `order_plus_volume_separates_conformal_fibers`):**
   Constructs `thinDiamondWitness` vs. `wideDiamondWitness` agreeing on boundary causal order and
   maximal proper time (`2`), yet splitting Alexandrov interval volume (`1` vs. `2`).
3. **Inertial geodesics, carrier-blind WEP, and tidal deviation (`IsInertialGeodesic`,
   `weak_equivalence_principle_from_carrier_blindness`, `species_coupled_force_breaks_wep`,
   `local_flatness_vs_global_tidal_deviation`):**
   Establishes Weak Equivalence Principle from carrier-blindness, sharp species-coupled force
   countermodel breaking WEP, and single-worldline flatness blindness vs. paired-geodesic tidal
   deviation (`flatDiamond2D` vs. `curvedDiamond2D`).
4. **Spacelike no-signaling, Myrheim–Meyer 1D/2D/3D dimension split, and `Viability.Kernel` /
   `OpenFuture` persistence (`spacelike_no_causal_path`, `spacelike_cannot_influence`,
   `dimension_split_1d_2d_3d`, `geodesic_persists_in_viability_kernel`,
   `seqGrowth_open_future_unbounded`).
-/

namespace DiscreteCausalSpacetime

open Becoming
open Generative
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-! ## 1. Causal Chains, Links, and Computable Proper Time -/

/-- A finite strict causal chain `x = v₀ ≺ v₁ ≺ ... ≺ v_k = y` inside `C : CausalPoset`. -/
inductive CausalChain (C : CausalPoset) : Nat → Nat → Type where
  | step : {x y : Nat} → C.rel x y = true → CausalChain C x y
  | cons : {x w y : Nat} → C.rel x w = true → CausalChain C w y → CausalChain C x y

/-- Number of causal steps (edges) along a `CausalChain`. -/
def CausalChain.len {C : CausalPoset} : {x y : Nat} → CausalChain C x y → Nat
  | _, _, .step _ => 1
  | _, _, .cons _ rest => 1 + rest.len

/-- Concatenation of two adjacent `CausalChain` segments `x ⋯ y` and `y ⋯ z`. -/
def CausalChain.append {C : CausalPoset} :
    {x y z : Nat} → CausalChain C x y → CausalChain C y z → CausalChain C x z
  | _, _, _, .step hxy, c₂ => .cons hxy c₂
  | _, _, _, .cons hxw rest, c₂ => .cons hxw (rest.append c₂)

/-- Concatenation adds chain step lengths exactly. -/
theorem CausalChain.len_append {C : CausalPoset} :
    ∀ {x y z : Nat} (c₁ : CausalChain C x y) (c₂ : CausalChain C y z),
      (c₁.append c₂).len = c₁.len + c₂.len
  | _, _, _, .step _, _ => rfl
  | _, _, _, .cons _ rest, c₂ => by
    change 1 + (rest.append c₂).len = (1 + rest.len) + c₂.len
    rw [rest.len_append c₂, Nat.add_assoc]

/-- Every `CausalChain C x y` witnesses strict causal precedence `C.rel x y = true`. -/
theorem CausalChain.prec {C : CausalPoset} :
    ∀ {x y : Nat}, CausalChain C x y → C.rel x y = true
  | _, _, .step hxy => hxy
  | x, y, .cons (w := w) hxw rest =>
    have hwy : C.rel w y = true := rest.prec
    have hx : x < C.size := (C.bounded x w hxw).1
    have hw : w < C.size := (C.bounded x w hxw).2
    have hy : y < C.size := (C.bounded w y hwy).2
    C.trans x w y hx hw hy hxw hwy

/-- Ordered vertex list `[x, ..., y]` traversed by a `CausalChain C x y`. -/
def CausalChain.vertices {C : CausalPoset} : {x y : Nat} → CausalChain C x y → List Nat
  | x, y, .step _ => [x, y]
  | x, _, .cons _ rest => x :: rest.vertices

/-- Vertex list length equals `c.len + 1`. -/
theorem CausalChain.vertices_length {C : CausalPoset} :
    ∀ {x y : Nat} (c : CausalChain C x y), c.vertices.length = c.len + 1
  | _, _, .step _ => rfl
  | _, _, .cons _ rest => by
    change rest.vertices.length + 1 = (1 + rest.len) + 1
    rw [rest.vertices_length, Nat.add_comm 1 rest.len]

/-- Every vertex in `c.vertices` is bounded below `C.size`. -/
theorem CausalChain.vertices_lt {C : CausalPoset} :
    ∀ {x y : Nat} (c : CausalChain C x y) {u : Nat}, u ∈ c.vertices → u < C.size
  | x, y, .step hxy, u, hu => by
    change u ∈ [x, y] at hu
    cases hu with
    | head _ => exact (C.bounded x y hxy).1
    | tail _ h =>
      cases h with
      | head _ => exact (C.bounded x y hxy).2
      | tail _ h' => nomatch h'
  | x, _, .cons hxw rest, u, hu => by
    change u ∈ x :: rest.vertices at hu
    cases hu with
    | head _ => exact (C.bounded x _ hxw).1
    | tail _ hTail => exact rest.vertices_lt hTail

/-- The head vertex `x` strictly precedes every later vertex in `c.vertices`. -/
theorem CausalChain.head_prec_tail {C : CausalPoset} :
    ∀ {x y : Nat} (c : CausalChain C x y) {u : Nat},
      u ∈ c.vertices.tail → C.rel x u = true
  | x, y, .step hxy, u, hu => by
    change u ∈ [y] at hu
    cases hu with
    | head _ => exact hxy
    | tail _ h => nomatch h
  | x, y, .cons (w := w) hxw rest, u, hu => by
    change u ∈ rest.vertices at hu
    match rest with
    | .step hwy =>
      change u ∈ [w, y] at hu
      match ListTests.mem_cons_iff.mp hu with
      | .inl huw => exact huw ▸ hxw
      | .inr huRest =>
        match ListTests.mem_cons_iff.mp huRest with
        | .inl huy =>
          have hxy := C.trans x w y (C.bounded x w hxw).1 (C.bounded x w hxw).2
            (C.bounded w y hwy).2 hxw hwy
          exact huy ▸ hxy
        | .inr hNil => nomatch hNil
    | .cons hww' r' =>
      change u ∈ w :: r'.vertices at hu
      match ListTests.mem_cons_iff.mp hu with
      | .inl huw => exact huw ▸ hxw
      | .inr hTail =>
        have hw : C.rel w u = true := (CausalChain.cons hww' r').head_prec_tail hTail
        have hxLt : x < C.size := (C.bounded x w hxw).1
        have hwLt : w < C.size := (C.bounded x w hxw).2
        have huLt : u < C.size := (C.bounded w u hw).2
        exact C.trans x w u hxLt hwLt huLt hxw hw

/-- Every `CausalChain` vertex list is duplicate-free (`Becoming.Distinct`). -/
theorem CausalChain.vertices_distinct {C : CausalPoset} :
    ∀ {x y : Nat} (c : CausalChain C x y), Distinct c.vertices
  | x, y, .step hxy => by
    change ¬ x ∈ [y] ∧ (¬ y ∈ [] ∧ True)
    refine ⟨fun hMem => ?_, ⟨(fun h => nomatch h), trivial⟩⟩
    match ListTests.mem_cons_iff.mp hMem with
    | .inl hEq =>
      have hxx : C.rel x x = true := hEq ▸ hxy
      exact Bool.noConfusion (hxx.symm.trans (C.irrefl x (C.bounded x y hxy).1))
    | .inr hNil => nomatch hNil
  | x, _, .cons (w := w) hxw rest => by
    change ¬ x ∈ rest.vertices ∧ Distinct rest.vertices
    refine ⟨fun hMem => ?_, rest.vertices_distinct⟩
    have hPrec : C.rel x x = true := by
      change x ∈ rest.vertices at hMem
      match rest with
      | .step hwy =>
        cases hMem with
        | head _ => exact hxw
        | tail _ h =>
          cases h with
          | head _ =>
            exact C.trans x w x (C.bounded x w hxw).1 (C.bounded x w hxw).2
              (C.bounded w x hwy).2 hxw hwy
          | tail _ h' => nomatch h'
      | .cons (w := w') hww' r' =>
        cases hMem with
        | head _ => exact hxw
        | tail _ hTail =>
          have hwx : C.rel w x = true :=
            (CausalChain.cons hww' r').head_prec_tail hTail
          exact C.trans x w x (C.bounded x w hxw).1 (C.bounded x w hxw).2
            (C.bounded w x hwx).2 hxw hwx
    exact Bool.noConfusion (hPrec.symm.trans (C.irrefl x (C.bounded x w hxw).1))

/-- Any `CausalChain C x y` has step length bounded by `C.size`. -/
theorem CausalChain.len_lt_size {C : CausalPoset} {x y : Nat} (c : CausalChain C x y) :
    c.len + 1 ≤ C.size := by
  have hLe : c.vertices.length ≤ (Undecided.upto C.size).length :=
    length_le_of_matched (S := fun a b => a = b) c.vertices_distinct
      (fun a ha => ⟨a, Undecided.mem_upto (c.vertices_lt ha), rfl⟩)
      (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
  rw [c.vertices_length, Kernel.FiniteCounting.upto_length] at hLe
  exact hLe

/-- Transport a `CausalChain` forward across an order-preserving `CausalIso C₁ C₂`. -/
def mapCausalChain {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) :
    {x y : Nat} → CausalChain C₁ x y → CausalChain C₂ (iso.fwd x) (iso.fwd y)
  | x, y, .step hxy =>
    have hx : x < C₁.size := (C₁.bounded x y hxy).1
    have hy : y < C₁.size := (C₁.bounded x y hxy).2
    .step ((iso.preserves_rel x y hx hy).trans hxy)
  | x, _, .cons (w := w) hxw rest =>
    have hx : x < C₁.size := (C₁.bounded x w hxw).1
    have hw : w < C₁.size := (C₁.bounded x w hxw).2
    .cons ((iso.preserves_rel x w hx hw).trans hxw) (mapCausalChain iso rest)

/-- Mapping a chain across `CausalIso` preserves its exact step length. -/
theorem mapCausalChain_len {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) :
    ∀ {x y : Nat} (c : CausalChain C₁ x y), (mapCausalChain iso c).len = c.len
  | _, _, .step _ => rfl
  | _, _, .cons _ rest => congrArg (1 + ·) (mapCausalChain_len iso rest)

/-- Transport a `CausalChain` backward across an order-preserving `CausalIso C₁ C₂`. -/
def unmapCausalChain {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) :
    {x' y' : Nat} → CausalChain C₂ x' y' → CausalChain C₁ (iso.bwd x') (iso.bwd y')
  | x', y', .step hxy =>
    have hx : x' < C₂.size := (C₂.bounded x' y' hxy).1
    have hy : y' < C₂.size := (C₂.bounded x' y' hxy).2
    .step ((iso.reflects_rel hx hy).trans hxy)
  | x', _, .cons (w := w') hxw rest =>
    have hx : x' < C₂.size := (C₂.bounded x' w' hxw).1
    have hw : w' < C₂.size := (C₂.bounded x' w' hxw).2
    .cons ((iso.reflects_rel hx hw).trans hxw) (unmapCausalChain iso rest)

/-- Backward transport across `CausalIso` preserves exact step length. -/
theorem unmapCausalChain_len {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) :
    ∀ {x' y' : Nat} (c : CausalChain C₂ x' y'), (unmapCausalChain iso c).len = c.len
  | _, _, .step _ => rfl
  | _, _, .cons _ rest => congrArg (1 + ·) (unmapCausalChain_len iso rest)

/-- Computable maximum chain step length from `x` to `y` with intermediate-vertex fuel `fuel`. -/
def longestChainAux (C : CausalPoset) : Nat → Nat → Nat → Nat
  | 0, x, y => match C.rel x y with | true => 1 | false => 0
  | fuel + 1, x, y =>
    match C.rel x y with
    | true =>
      CoreHelpers.natMax 1
        (CoreHelpers.foldNatMax (Undecided.upto C.size) fun z =>
          match C.rel x z && C.rel z y with
          | true => 1 + longestChainAux C fuel z y
          | false => 0)
    | false => 0

/-- Computable discrete Lorentzian proper time `properTime C x y : Nat` (maximal causal chain
step length between `x` and `y` in `C`). -/
def properTime (C : CausalPoset) (x y : Nat) : Nat :=
  longestChainAux C C.size x y

/-- `natMax a b` equals either `a` or `b`. -/
theorem natMax_eq_left_or_right (a b : Nat) :
    CoreHelpers.natMax a b = a ∨ CoreHelpers.natMax a b = b :=
  match Nat.decLe a b with
  | isTrue le => .inr (by change (if a ≤ b then b else a) = b; rw [if_pos le])
  | isFalse nle => .inl (by change (if a ≤ b then b else a) = a; rw [if_neg nle])

/-- Any positive `foldNatMax xs f` is attained at some element `i ∈ xs`. -/
theorem exists_mem_eq_foldNatMax {α : Type} (f : α → Nat) :
    ∀ (xs : List α), 0 < CoreHelpers.foldNatMax xs f →
      ∃ i, i ∈ xs ∧ f i = CoreHelpers.foldNatMax xs f
  | [], h => absurd h (Nat.lt_irrefl 0)
  | a :: rest, hPos => by
    change 0 < CoreHelpers.natMax (f a) (CoreHelpers.foldNatMax rest f) at hPos
    change ∃ i, i ∈ a :: rest ∧ f i = CoreHelpers.natMax (f a) (CoreHelpers.foldNatMax rest f)
    match natMax_eq_left_or_right (f a) (CoreHelpers.foldNatMax rest f) with
    | .inl hL => exact ⟨a, .head _, hL.symm⟩
    | .inr hR =>
      have hRestPos : 0 < CoreHelpers.foldNatMax rest f := hR ▸ hPos
      match exists_mem_eq_foldNatMax f rest hRestPos with
      | ⟨i, hMem, hEq⟩ => exact ⟨i, .tail _ hMem, hEq.trans hR.symm⟩

/-- Soundness of `longestChainAux`: whenever `C.rel x y = true`, `longestChainAux C fuel x y`
is realized by a concrete `CausalChain C x y`. -/
theorem exists_chain_of_longestChainAux (C : CausalPoset) :
    ∀ (fuel x y : Nat), C.rel x y = true →
      ∃ c : CausalChain C x y, c.len = longestChainAux C fuel x y
  | 0, x, y, hxy =>
    ⟨.step hxy, by
      change 1 = match C.rel x y with | true => 1 | false => 0
      rw [hxy]⟩
  | fuel + 1, x, y, hxy => by
    let g : Nat → Nat := fun z =>
      match C.rel x z && C.rel z y with
      | true => 1 + longestChainAux C fuel z y
      | false => 0
    have hDef : longestChainAux C (fuel + 1) x y =
        CoreHelpers.natMax 1 (CoreHelpers.foldNatMax (Undecided.upto C.size) g) := by
      change (match C.rel x y with
        | true => CoreHelpers.natMax 1 (CoreHelpers.foldNatMax (Undecided.upto C.size) g)
        | false => 0) = _
      rw [hxy]
    match natMax_eq_left_or_right 1 (CoreHelpers.foldNatMax (Undecided.upto C.size) g) with
    | .inl hOne =>
      exact ⟨.step hxy, hDef.trans hOne |>.symm⟩
    | .inr hFold =>
      have hGeOne : 1 ≤ CoreHelpers.foldNatMax (Undecided.upto C.size) g :=
        hFold ▸ CoreHelpers.le_natMax_left 1 (CoreHelpers.foldNatMax (Undecided.upto C.size) g)
      have hPos : 0 < CoreHelpers.foldNatMax (Undecided.upto C.size) g :=
        Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hGeOne
      match exists_mem_eq_foldNatMax g (Undecided.upto C.size) hPos with
      | ⟨z, _, hGz⟩ =>
        have hGzPos : 0 < g z := hGz.symm ▸ hPos
        cases hCond : (C.rel x z && C.rel z y) with
        | false =>
          have hZero : g z = 0 := by
            change (match C.rel x z && C.rel z y with
              | true => 1 + longestChainAux C fuel z y | false => 0) = 0
            rw [hCond]
          exact absurd (hZero ▸ hGzPos) (Nat.lt_irrefl 0)
        | true =>
          have hxz : C.rel x z = true := by
            cases h1 : C.rel x z with
            | false =>
              rw [h1] at hCond
              exact Bool.noConfusion hCond
            | true => rfl
          have hzy : C.rel z y = true := by
            rw [hxz] at hCond
            exact hCond
          match exists_chain_of_longestChainAux C fuel z y hzy with
          | ⟨cRest, hcRest⟩ =>
            refine ⟨.cons hxz cRest, ?_⟩
            change 1 + cRest.len = longestChainAux C (fuel + 1) x y
            rw [hcRest, hDef, hFold, ← hGz]
            change 1 + longestChainAux C fuel z y =
              match C.rel x z && C.rel z y with
              | true => 1 + longestChainAux C fuel z y | false => 0
            rw [hCond]

/-- Completeness of `longestChainAux`: any `c : CausalChain C x y` has `c.len ≤ longestChainAux C fuel x y`
provided `c.len ≤ fuel + 1`. -/
theorem causalChain_len_le_longestChainAux {C : CausalPoset} :
    ∀ {x y : Nat} (c : CausalChain C x y) (fuel : Nat),
      c.len ≤ fuel + 1 → c.len ≤ longestChainAux C fuel x y
  | x, y, .step hxy, 0, _ => by
    change 1 ≤ match C.rel x y with | true => 1 | false => 0
    rw [hxy]
    exact Nat.le_refl 1
  | x, y, .step hxy, fuel + 1, _ => by
    change 1 ≤ match C.rel x y with
      | true => CoreHelpers.natMax 1 (CoreHelpers.foldNatMax (Undecided.upto C.size) _)
      | false => 0
    rw [hxy]
    exact CoreHelpers.le_natMax_left 1 _
  | x, y, .cons (w := w) hxw rest, 0, hLen =>
    have hPos : 1 ≤ rest.len := by
      cases rest with
      | step _ => exact Nat.le_refl 1
      | cons _ _ => exact Nat.le_add_right 1 _
    absurd (Nat.le_trans (Nat.add_le_add_left hPos 1) hLen) (Nat.not_succ_le_self 1)
  | x, y, .cons (w := w) hxw rest, fuel + 1, hLen => by
    have hRestLen : rest.len ≤ fuel + 1 := Nat.le_of_succ_le_succ (by
      change rest.len + 1 ≤ (fuel + 1) + 1
      rw [Nat.add_comm rest.len 1]
      exact hLen)
    have ih := causalChain_len_le_longestChainAux rest fuel hRestLen
    have hwy : C.rel w y = true := rest.prec
    have hx : x < C.size := (C.bounded x w hxw).1
    have hw : w < C.size := (C.bounded x w hxw).2
    have hy : y < C.size := (C.bounded w y hwy).2
    have hxy : C.rel x y = true := C.trans x w y hx hw hy hxw hwy
    let g : Nat → Nat := fun z =>
      match C.rel x z && C.rel z y with
      | true => 1 + longestChainAux C fuel z y
      | false => 0
    have hMem : w ∈ Undecided.upto C.size := Undecided.mem_upto hw
    have hGz : g w = 1 + longestChainAux C fuel w y := by
      change (match C.rel x w && C.rel w y with
        | true => 1 + longestChainAux C fuel w y | false => 0) = _
      rw [hxw, hwy]
      rfl
    have hLeFold : 1 + longestChainAux C fuel w y ≤
        CoreHelpers.foldNatMax (Undecided.upto C.size) g :=
      hGz ▸ CoreHelpers.le_foldNatMax_of_mem hMem
    have hLeAux : 1 + longestChainAux C fuel w y ≤ longestChainAux C (fuel + 1) x y := by
      change _ ≤ match C.rel x y with
        | true => CoreHelpers.natMax 1 (CoreHelpers.foldNatMax (Undecided.upto C.size) g)
        | false => 0
      rw [hxy]
      exact Nat.le_trans hLeFold (CoreHelpers.le_natMax_right 1 _)
    exact Nat.le_trans (Nat.add_le_add_left ih 1) hLeAux

/-- Every causal chain `c : CausalChain C x y` has step length `≤ properTime C x y`. -/
theorem causalChain_len_le_properTime {C : CausalPoset} {x y : Nat} (c : CausalChain C x y) :
    c.len ≤ properTime C x y :=
  causalChain_len_le_longestChainAux c C.size
    (Nat.le_trans (Nat.le_of_lt c.len_lt_size) (Nat.le_succ C.size))

/-- Whenever `C.prec x y`, `properTime C x y` is attained by an actual `CausalChain C x y`. -/
theorem exists_max_causalChain (C : CausalPoset) {x y : Nat} (hxy : C.prec x y) :
    ∃ c : CausalChain C x y, c.len = properTime C x y :=
  exists_chain_of_longestChainAux C C.size x y hxy

/-- When `C.rel x y = false`, `properTime C x y = 0`. -/
theorem properTime_eq_zero_of_not_prec (C : CausalPoset) {x y : Nat} (hFalse : C.rel x y = false) :
    properTime C x y = 0 := by
  unfold properTime
  cases hSz : C.size with
  | zero =>
    change (match C.rel x y with | true => 1 | false => 0) = 0
    rw [hFalse]
  | succ m =>
    change (match C.rel x y with | true => _ | false => 0) = 0
    rw [hFalse]

/-- **Lorentzian Reverse Triangle Inequality (`properTime_reverse_triangle`, `0` axioms):**
Whenever `x ≺ y` and `y ≺ z` in `C : CausalPoset`, discrete proper time is superadditive:
`properTime C x y + properTime C y z ≤ properTime C x z`. -/
theorem properTime_reverse_triangle (C : CausalPoset) {x y z : Nat}
    (hxy : C.prec x y) (hyz : C.prec y z) :
    properTime C x y + properTime C y z ≤ properTime C x z := by
  match exists_max_causalChain C hxy, exists_max_causalChain C hyz with
  | ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩ =>
    have hc : (c₁.append c₂).len = properTime C x y + properTime C y z := by
      rw [c₁.len_append c₂, hc₁, hc₂]
    exact hc ▸ causalChain_len_le_properTime (c₁.append c₂)

/-- **Causal Isomorphism Invariance of Proper Time (`causalIso_preserves_properTime`):**
Every order-preserving causal isomorphism `iso : CausalIso C₁ C₂` preserves `properTime` exactly. -/
theorem causalIso_preserves_properTime {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x y : Nat} (hx : x < C₁.size) (hy : y < C₁.size) :
    properTime C₁ x y = properTime C₂ (iso.fwd x) (iso.fwd y) := by
  cases hRel : C₁.rel x y with
  | false =>
    have hRel' : C₂.rel (iso.fwd x) (iso.fwd y) = false :=
      (iso.preserves_rel x y hx hy).trans hRel
    rw [properTime_eq_zero_of_not_prec C₁ hRel, properTime_eq_zero_of_not_prec C₂ hRel']
  | true =>
    have hRel' : C₂.rel (iso.fwd x) (iso.fwd y) = true :=
      (iso.preserves_rel x y hx hy).trans hRel
    match exists_max_causalChain C₁ hRel, exists_max_causalChain C₂ hRel' with
    | ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩ =>
      have hLe₁ : properTime C₁ x y ≤ properTime C₂ (iso.fwd x) (iso.fwd y) := by
        rw [← hc₁, ← mapCausalChain_len iso c₁]
        exact causalChain_len_le_properTime (mapCausalChain iso c₁)
      have hLe₂ : properTime C₂ (iso.fwd x) (iso.fwd y) ≤ properTime C₁ x y := by
        have hEq := causalChain_len_le_properTime (unmapCausalChain iso c₂)
        rw [unmapCausalChain_len iso c₂, hc₂, iso.bwd_fwd x hx, iso.bwd_fwd y hy] at hEq
        exact hEq
      exact Nat.le_antisymm hLe₁ hLe₂

/-! ## 2. Causal Links and Isomorphism Invariance -/

/-- Direct irreducible causal link `x ≺* y`: `x ≺ y` with empty Alexandrov interval `A(x, y)`. -/
def IsCausalLink (C : CausalPoset) (x y : Nat) : Prop :=
  C.prec x y ∧ ∀ z, ¬ alexandrovInterval C x y z

/-- Equivalence between `IsCausalLink C x y` and `alexandrovIntervalCard C x y = 0` when `C.prec x y`. -/
theorem isCausalLink_iff_card_zero (C : CausalPoset) {x y : Nat} (hxy : C.prec x y) :
    IsCausalLink C x y ↔ alexandrovIntervalCard C x y = 0 := by
  constructor
  · intro ⟨_, hEmpty⟩
    apply sumUpTo_zero_of_false
    intro z _
    cases hb : alexandrovIntervalBool C x y z with
    | false => rfl
    | true =>
      exact absurd ((alexandrovIntervalBool_true_iff C x y z).mp hb) (hEmpty z)
  · intro hCard
    refine ⟨hxy, fun z hInt => ?_⟩
    have hz : z < C.size := (C.bounded x z hInt.1).2
    have hBool : alexandrovIntervalBool C x y z = true :=
      (alexandrovIntervalBool_true_iff C x y z).mpr hInt
    have hPos : 1 ≤ alexandrovIntervalCard C x y := by
      have hSumPos : ∀ n, z < n →
          1 ≤ sumUpTo (alexandrovIntervalBool C x y) (fun _ => 1) n := by
        intro n
        induction n with
        | zero => intro hLt; exact absurd hLt (Nat.not_lt_zero z)
        | succ m ih =>
          intro hLt
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLt) with
          | .inl hLtM =>
            exact Nat.le_trans (ih hLtM) (Nat.le_add_right _ _)
          | .inr hEqM =>
            have hBm : alexandrovIntervalBool C x y m = true := hEqM ▸ hBool
            change 1 ≤ sumUpTo (alexandrovIntervalBool C x y) (fun _ => 1) m +
              (match alexandrovIntervalBool C x y m with | true => 1 | false => 0)
            rw [hBm]
            exact Nat.le_add_left 1 _
      exact hSumPos C.size hz
    rw [hCard] at hPos
    exact Nat.not_succ_le_zero 0 hPos

/-- **Causal Isomorphism Invariance of Causal Links (`causalIso_preserves_links`):**
Every `CausalIso C₁ C₂` preserves and reflects `IsCausalLink`. -/
theorem causalIso_preserves_links {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x y : Nat} (hx : x < C₁.size) (hy : y < C₁.size) :
    IsCausalLink C₁ x y ↔ IsCausalLink C₂ (iso.fwd x) (iso.fwd y) := by
  have hRel := iso.preserves_rel x y hx hy
  constructor
  · intro ⟨hxy, hEmpty⟩
    refine ⟨hRel.trans hxy, fun z' hInt' => ?_⟩
    have hz' : z' < C₂.size := (C₂.bounded (iso.fwd x) z' hInt'.1).2
    have hz1 : iso.bwd z' < C₁.size := iso.bwd_lt z' hz'
    have hInt1 : alexandrovInterval C₁ x y (iso.bwd z') :=
      (alexandrov_interval_order_invariant iso hx hy hz1).mpr
        ((iso.fwd_bwd z' hz').symm ▸ hInt')
    exact hEmpty (iso.bwd z') hInt1
  · intro ⟨hxy', hEmpty'⟩
    refine ⟨hRel.symm.trans hxy', fun z hInt => ?_⟩
    have hz : z < C₁.size := (C₁.bounded x z hInt.1).2
    have hInt' := (alexandrov_interval_order_invariant iso hx hy hz).mp hInt
    exact hEmpty' (iso.fwd z) hInt'

/-! ## 3. Order-Only Blindness vs. Order + Volume Conformal Separation (Malament) -/

/-- Minimal 3-event diamond (`0 ≺ 2 ≺ 1`): boundary `(0, 1)` has `0 ≺ 1`, `properTime = 2`,
and Alexandrov volume `1`. -/
def thinDiamondRel (x y : Nat) : Bool :=
  match x, y with
  | 0, 1 => true
  | 0, 2 => true
  | 2, 1 => true
  | _, _ => false

/-- 3-event causal poset with single interior point `2` in `A(0, 1)`. -/
def thinDiamondWitness : CausalPoset where
  size := 3
  rel := thinDiamondRel
  bounded := by
    intro x y h
    match x, y with
    | 0, 1 => exact ⟨Nat.zero_lt_succ 2, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
    | 0, 2 => exact ⟨Nat.zero_lt_succ 2, Nat.lt_succ_self 2⟩
    | 2, 1 => exact ⟨Nat.lt_succ_self 2, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
    | 0, 0 | 0, _ + 3 | 1, _ | 2, 0 | 2, _ + 2 | _ + 3, _ => exact Bool.noConfusion h
  irrefl := by
    intro x hx
    match x with
    | 0 | 1 | 2 => rfl
    | _ + 3 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 3 _))
  trans := by
    intro x y z _ _ _ hxy hyz
    match x, y, z with
    | 0, 2, 1 => rfl
    | 0, 1, _ =>
      match z with
      | 0 | 1 | 2 | _ + 3 => exact Bool.noConfusion hyz
    | 0, 2, 0 | 0, 2, 2 | 0, 2, _ + 3 => exact Bool.noConfusion hyz
    | 2, 1, _ =>
      match z with
      | 0 | 1 | 2 | _ + 3 => exact Bool.noConfusion hyz
    | 0, 0, _ | 0, _ + 3, _ | 1, _, _ | 2, 0, _ | 2, _ + 2, _ | _ + 3, _, _ =>
      exact Bool.noConfusion hxy

/-- 4-event diamond (`0 ≺ 2 ≺ 1` and `0 ≺ 3 ≺ 1` with `2, 3` spacelike): identical boundary
order `(0, 1)` and identical `properTime = 2`, yet Alexandrov volume `2`. -/
def wideDiamondRel (x y : Nat) : Bool :=
  match x, y with
  | 0, 1 => true
  | 0, 2 => true
  | 0, 3 => true
  | 2, 1 => true
  | 3, 1 => true
  | _, _ => false

/-- 4-event causal poset with two spacelike interior points `{2, 3}` in `A(0, 1)`. -/
def wideDiamondWitness : CausalPoset where
  size := 4
  rel := wideDiamondRel
  bounded := by
    intro x y h
    match x, y with
    | 0, 1 => exact ⟨by decide, by decide⟩
    | 0, 2 => exact ⟨by decide, by decide⟩
    | 0, 3 => exact ⟨by decide, by decide⟩
    | 2, 1 => exact ⟨by decide, by decide⟩
    | 3, 1 => exact ⟨by decide, by decide⟩
    | 0, 0 | 0, _ + 4 | 1, _ | 2, 0 | 2, _ + 2 | 3, 0 | 3, _ + 2 | _ + 4, _ => exact Bool.noConfusion h
  irrefl := by
    intro x hx
    match x with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => exact absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 _))
  trans := by
    intro x y z _ _ _ hxy hyz
    match x, y, z with
    | 0, 2, 1 => rfl
    | 0, 3, 1 => rfl
    | 0, 1, _ =>
      match z with
      | 0 | 1 | 2 | 3 | _ + 4 => exact Bool.noConfusion hyz
    | 0, 2, 0 | 0, 2, 2 | 0, 2, 3 | 0, 2, _ + 4 => exact Bool.noConfusion hyz
    | 0, 3, 0 | 0, 3, 2 | 0, 3, 3 | 0, 3, _ + 4 => exact Bool.noConfusion hyz
    | 2, 1, _ =>
      match z with
      | 0 | 1 | 2 | 3 | _ + 4 => exact Bool.noConfusion hyz
    | 3, 1, _ =>
      match z with
      | 0 | 1 | 2 | 3 | _ + 4 => exact Bool.noConfusion hyz
    | 0, 0, _ | 0, _ + 4, _ | 1, _, _ | 2, 0, _ | 2, _ + 2, _ | 3, 0, _ | 3, _ + 2, _ | _ + 4, _, _ =>
      exact Bool.noConfusion hxy

/-- Observed boundary/chain order agreement on anchor pair `(0, 1)` (both causal relation and
maximal chain proper time agree). -/
def BoundaryOrderAgree (C₁ C₂ : CausalPoset) : Prop :=
  C₁.rel 0 1 = C₂.rel 0 1 ∧ properTime C₁ 0 1 = properTime C₂ 0 1

/-- Order + Alexandrov conformal volume agreement on anchor pair `(0, 1)`. -/
def OrderAndVolumeAgree (C₁ C₂ : CausalPoset) : Prop :=
  BoundaryOrderAgree C₁ C₂ ∧ alexandrovIntervalCard C₁ 0 1 = alexandrovIntervalCard C₂ 0 1

/-- Target conformal-volume predicate: unit Alexandrov interval volume `|A(0, 1)| = 1`. -/
def UnitConformalVolume (C : CausalPoset) : Prop :=
  alexandrovIntervalCard C 0 1 = 1

/-- Computed proper time and interval volume on `thinDiamondWitness`. -/
theorem thinDiamond_values :
    properTime thinDiamondWitness 0 1 = 2 ∧
    alexandrovIntervalCard thinDiamondWitness 0 1 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Computed proper time and interval volume on `wideDiamondWitness`. -/
theorem wideDiamond_values :
    properTime wideDiamondWitness 0 1 = 2 ∧
    alexandrovIntervalCard wideDiamondWitness 0 1 = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **Order Alone Misses Conformal Volume (`order_alone_misses_conformal_volume`, `0` axioms):**
`thinDiamondWitness` and `wideDiamondWitness` share identical boundary causal order and maximal
chain proper time (`BoundaryOrderAgree`), yet split `UnitConformalVolume` (`1` vs `2`). Via
`Becoming.Kernel.Modal.agree_refutes_closed_cert`, no `BoundaryOrderAgree`-closed certificate
`cert` can be both complete and sound for conformal volume. -/
theorem order_alone_misses_conformal_volume
    (cert : CausalPoset → Prop)
    (hClosed : Closed BoundaryOrderAgree cert) :
    BoundaryOrderAgree thinDiamondWitness wideDiamondWitness ∧
    ((∀ C, cert C → UnitConformalVolume C) → ¬ cert thinDiamondWitness) ∧
    ¬ ((∀ C, UnitConformalVolume C → cert C) ∧ (∀ C, cert C → UnitConformalVolume C)) := by
  have hThin := thinDiamond_values
  have hWide := wideDiamond_values
  have hAgree : BoundaryOrderAgree thinDiamondWitness wideDiamondWitness :=
    ⟨rfl, hThin.1.trans hWide.1.symm⟩
  have hYes : UnitConformalVolume thinDiamondWitness := hThin.2
  have hNo : ¬ UnitConformalVolume wideDiamondWitness := fun h => by
    change alexandrovIntervalCard wideDiamondWitness 0 1 = 1 at h
    rw [hWide.2] at h
    exact absurd h (by decide)
  have hRef := agree_refutes_closed_cert hAgree hYes hNo cert hClosed
  exact ⟨hAgree, hRef.1, hRef.2.2⟩

/-- **Order + Volume Separates Conformal Fibers (`order_plus_volume_separates_conformal_fibers`, `0` axioms):**
Joining Alexandrov interval volume counting (`OrderAndVolumeAgree`) strictly refines
`BoundaryOrderAgree` (`Becoming.Kernel.Modal.widening_refines_separates`), admitting an exact
closed certificate for `UnitConformalVolume` and separating `thinDiamondWitness` from
`wideDiamondWitness`. -/
theorem order_plus_volume_separates_conformal_fibers :
    (∀ cert : CausalPoset → Prop, Closed BoundaryOrderAgree cert → Closed OrderAndVolumeAgree cert) ∧
    (¬ ∃ cert : CausalPoset → Prop, Closed BoundaryOrderAgree cert ∧ ∀ C, cert C ↔ UnitConformalVolume C) ∧
    (¬ OrderAndVolumeAgree thinDiamondWitness wideDiamondWitness) ∧
    (∃ C₁ C₂, BoundaryOrderAgree C₁ C₂ ∧ ¬ OrderAndVolumeAgree C₁ C₂) := by
  have hThin := thinDiamond_values
  have hWide := wideDiamond_values
  have hAgree : BoundaryOrderAgree thinDiamondWitness wideDiamondWitness :=
    ⟨rfl, hThin.1.trans hWide.1.symm⟩
  have hYes : UnitConformalVolume thinDiamondWitness := hThin.2
  have hNo : ¬ UnitConformalVolume wideDiamondWitness := fun h => by
    change alexandrovIntervalCard wideDiamondWitness 0 1 = 1 at h
    rw [hWide.2] at h
    exact absurd h (by decide)
  have hExact : ∃ cert : CausalPoset → Prop,
      Closed OrderAndVolumeAgree cert ∧ ∀ C, cert C ↔ UnitConformalVolume C :=
    ⟨UnitConformalVolume, fun _ hC _ hAV => hAV.2.symm.trans hC, fun _ => Iff.rfl⟩
  exact widening_refines_separates
    (AgreeCoarse := BoundaryOrderAgree) (AgreeWide := OrderAndVolumeAgree)
    (PropU := UnitConformalVolume)
    (fun _ _ h => h.1) hAgree hYes hNo hExact

/-! ## 4. Inertial Geodesics and Weak Equivalence Principle -/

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

/-! ## 5. Species-Coupled Force Countermodel Breaking WEP -/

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

/-! ## 6. Local Flatness vs. Global Tidal Geodesic Deviation -/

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

/-! ## 7. Spacelike Separation and No-Signaling -/

/-- Two events `x, y < C.size` are spacelike-separated when they are distinct and neither
causally precedes the other. -/
def Spacelike (C : CausalPoset) (x y : Nat) : Prop :=
  x < C.size ∧ y < C.size ∧ x ≠ y ∧ C.rel x y = false ∧ C.rel y x = false

/-- Inclusive causal future `J⁺(x)` of `x` in `C`: `{y < C.size | y = x ∨ x ≺ y}`. -/
def causalFuture (C : CausalPoset) (x y : Nat) : Prop :=
  (y < C.size ∧ y = x) ∨ C.prec x y

/-- **Spacelike Events Have No Causal Path (`spacelike_no_causal_path`):**
No `CausalChain` exists in either direction between spacelike-separated events `x` and `y`. -/
theorem spacelike_no_causal_path {C : CausalPoset} {x y : Nat} (hSp : Spacelike C x y) :
    (CausalChain C x y → False) ∧ (CausalChain C y x → False) :=
  ⟨fun c => Bool.noConfusion (c.prec.symm.trans hSp.2.2.2.1),
   fun c => Bool.noConfusion (c.prec.symm.trans hSp.2.2.2.2)⟩

/-- For spacelike `x` and `y`, the causal future `J⁺(y)` and causal past `J⁻(x)` are disjoint. -/
theorem spacelike_future_past_disjoint {C : CausalPoset} {x y : Nat}
    (hSp : Spacelike C x y) :
    ∀ w, causalFuture C y w → ¬ causalPast C x w := by
  intro w hFut hPast
  match hFut, hPast with
  | .inl ⟨_, hwy⟩, .inl ⟨_, hwx⟩ =>
    exact hSp.2.2.1 (hwx.symm.trans hwy)
  | .inl ⟨_, hwy⟩, .inr hPrec =>
    have hyx : C.rel y x = true := hwy ▸ hPrec
    exact Bool.noConfusion (hyx.symm.trans hSp.2.2.2.2)
  | .inr hyw, .inl ⟨_, hwx⟩ =>
    have hyx : C.rel y x = true := hwx ▸ hyw
    exact Bool.noConfusion (hyx.symm.trans hSp.2.2.2.2)
  | .inr hyw, .inr hwx =>
    have hy : y < C.size := hSp.2.1
    have hw : w < C.size := (C.bounded y w hyw).2
    have hx : x < C.size := hSp.1
    have hyx : C.rel y x = true := C.trans y w x hy hw hx hyw hwx
    exact Bool.noConfusion (hyx.symm.trans hSp.2.2.2.2)

/-- A local update rule at site `x` depends solely on values inside `causalPast C x`. -/
def LocalCausalRule (C : CausalPoset) (α : Type) (x : Nat) (upd : (Nat → α) → α) : Prop :=
  ∀ s₁ s₂, (∀ z, causalPast C x z → s₁ z = s₂ z) → upd s₁ = upd s₂

/-- Pointwise site update replacing only coordinate `x` by `upd s`. -/
def applyLocalUpdate {α : Type} (x : Nat) (upd : (Nat → α) → α) (s : Nat → α) (z : Nat) : α :=
  match Nat.beq z x with
  | true => upd s
  | false => s z

/-- **Spacelike Cannot Influence (`spacelike_cannot_influence`, `0` axioms):**
For spacelike `x` and `y` in `C`:
1. Any intervention `s'` differing from `s` solely inside `J⁺(y)` leaves every site in `J⁻(x)`
   invariant and leaves any local causal rule `updX` at `x` unchanged.
2. Local causal updates at `x` and `y` commute pointwise (`∀ z`). -/
theorem spacelike_cannot_influence {C : CausalPoset} {α : Type} {x y : Nat}
    (hSp : Spacelike C x y)
    (updX updY : (Nat → α) → α)
    (hRuleX : LocalCausalRule C α x updX)
    (hRuleY : LocalCausalRule C α y updY)
    (s s' : Nat → α)
    (hSupport : ∀ w, ¬ causalFuture C y w → s' w = s w) :
    (∀ w, causalPast C x w → s' w = s w) ∧
    updX s' = updX s ∧
    (∀ z, applyLocalUpdate x updX (applyLocalUpdate y updY s) z =
          applyLocalUpdate y updY (applyLocalUpdate x updX s) z) := by
  have hPastSame : ∀ w, causalPast C x w → s' w = s w := fun w hPast =>
    hSupport w (fun hFut => spacelike_future_past_disjoint hSp w hFut hPast)
  have hUpdXEq : updX s' = updX s := hRuleX s' s hPastSame
  have hXPast : ∀ w, causalPast C x w → applyLocalUpdate y updY s w = s w := by
    intro w hPast
    have hNe : w ≠ y := fun hEq =>
      spacelike_future_past_disjoint hSp y (.inl ⟨hSp.2.1, rfl⟩) (hEq ▸ hPast)
    have hBeq : Nat.beq w y = false :=
      match hb : Nat.beq w y with
      | true => absurd (CoreHelpers.natBeq_true_iff.mp hb) hNe
      | false => rfl
    change (match Nat.beq w y with | true => updY s | false => s w) = s w
    rw [hBeq]
  have hYPast : ∀ w, causalPast C y w → applyLocalUpdate x updX s w = s w := by
    intro w hPast
    have hSpSymm : Spacelike C y x := ⟨hSp.2.1, hSp.1, hSp.2.2.1.symm, hSp.2.2.2.2, hSp.2.2.2.1⟩
    have hNe : w ≠ x := fun hEq =>
      spacelike_future_past_disjoint hSpSymm x (.inl ⟨hSp.1, rfl⟩) (hEq ▸ hPast)
    have hBeq : Nat.beq w x = false :=
      match hb : Nat.beq w x with
      | true => absurd (CoreHelpers.natBeq_true_iff.mp hb) hNe
      | false => rfl
    unfold applyLocalUpdate
    rw [hBeq]
  have hRuleXStep : updX (applyLocalUpdate y updY s) = updX s := hRuleX _ _ hXPast
  have hRuleYStep : updY (applyLocalUpdate x updX s) = updY s := hRuleY _ _ hYPast
  refine ⟨hPastSame, hUpdXEq, fun z => ?_⟩
  cases hzx : Nat.beq z x with
  | true =>
    have hzxEq : z = x := CoreHelpers.natBeq_true_iff.mp hzx
    have hzy : Nat.beq z y = false :=
      match hb : Nat.beq z y with
      | true => absurd (hzxEq.symm.trans (CoreHelpers.natBeq_true_iff.mp hb)) hSp.2.2.1
      | false => rfl
    have hStep1 : applyLocalUpdate x updX (applyLocalUpdate y updY s) z = updX s := by
      change (match Nat.beq z x with | true => updX (applyLocalUpdate y updY s) | false => applyLocalUpdate y updY s z) = updX s
      rw [hzx]
      exact hRuleXStep
    have hStep2 : applyLocalUpdate y updY (applyLocalUpdate x updX s) z = updX s := by
      change (match Nat.beq z y with | true => updY (applyLocalUpdate x updX s) | false => applyLocalUpdate x updX s z) = updX s
      rw [hzy]
      unfold applyLocalUpdate
      rw [hzx]
    exact hStep1.trans hStep2.symm
  | false =>
    cases hzy : Nat.beq z y with
    | true =>
      have hStep1 : applyLocalUpdate x updX (applyLocalUpdate y updY s) z = updY s := by
        change (match Nat.beq z x with | true => updX (applyLocalUpdate y updY s) | false => applyLocalUpdate y updY s z) = updY s
        rw [hzx]
        unfold applyLocalUpdate
        rw [hzy]
      have hStep2 : applyLocalUpdate y updY (applyLocalUpdate x updX s) z = updY s := by
        change (match Nat.beq z y with | true => updY (applyLocalUpdate x updX s) | false => applyLocalUpdate x updX s z) = updY s
        rw [hzy]
        exact hRuleYStep
      exact hStep1.trans hStep2.symm
    | false =>
      unfold applyLocalUpdate
      rw [hzx, hzy]

/-! ## 8. Myrheim–Meyer Causal Dimension Separation (1D vs. 2D vs. 3D) -/

/-- Per-source comparable-pair count `{y < C.size | C.rel x y = true}`. -/
def comparablePairsFrom (C : CausalPoset) (x : Nat) : Nat :=
  sumUpTo (C.rel x) (fun _ => 1) C.size

/-- Total comparable pairs `C₂(C)` across `C : CausalPoset`. -/
def comparablePairs (C : CausalPoset) : Nat :=
  sumUpTo (fun _ => true) (comparablePairsFrom C) C.size

/-- Total unordered distinct pairs `n * (n - 1) / 2` in an `n`-element poset. -/
def totalPairs (n : Nat) : Nat :=
  (n * (n - 1)) / 2

/-- `CausalIso` preserves `comparablePairsFrom x`. -/
theorem causalIso_preserves_comparablePairsFrom {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x : Nat} (hx : x < C₁.size) :
    comparablePairsFrom C₁ x = comparablePairsFrom C₂ (iso.fwd x) :=
  sumUpTo_bij C₁.size C₂.size (C₁.rel x) (C₂.rel (iso.fwd x))
    (fun _ => 1) (fun _ => 1) iso.fwd iso.bwd
    (fun y hy hRel => ⟨iso.fwd_lt y hy, (iso.preserves_rel x y hx hy).trans hRel, iso.bwd_fwd y hy, rfl⟩)
    (fun y' hy' hRel' =>
      have hx' : iso.fwd x < C₂.size := iso.fwd_lt x hx
      have hy1 : iso.bwd y' < C₁.size := iso.bwd_lt y' hy'
      have hBack : C₁.rel x (iso.bwd y') = true := by
        have hRef := iso.reflects_rel hx' hy'
        rw [iso.bwd_fwd x hx] at hRef
        exact hRef.trans hRel'
      ⟨hy1, hBack, iso.fwd_bwd y' hy'⟩)

/-- `CausalIso` preserves total comparable pairs `comparablePairs C` (`C₂`). -/
theorem causalIso_preserves_comparablePairs {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) :
    comparablePairs C₁ = comparablePairs C₂ :=
  sumUpTo_bij C₁.size C₂.size (fun _ => true) (fun _ => true)
    (comparablePairsFrom C₁) (comparablePairsFrom C₂) iso.fwd iso.bwd
    (fun x hx _ => ⟨iso.fwd_lt x hx, rfl, iso.bwd_fwd x hx,
      causalIso_preserves_comparablePairsFrom iso hx⟩)
    (fun y hy _ => ⟨iso.bwd_lt y hy, rfl, iso.fwd_bwd y hy⟩)

/-- 1D total causal chain of size `8` (`x ≺ y ↔ x < y < 8`). -/
def chain1DRel (x y : Nat) : Bool :=
  Nat.blt x y && Nat.blt y 8

/-- Constructive 1D chain poset (`size = 8`, `C₂ = 28`). -/
def chain1DPoset : CausalPoset where
  size := 8
  rel := chain1DRel
  bounded := by
    intro x y h
    cases hxy : Nat.blt x y with
    | false =>
      change (Nat.blt x y && Nat.blt y 8) = true at h
      rw [hxy] at h
      exact Bool.noConfusion h
    | true =>
      cases hy8 : Nat.blt y 8 with
      | false =>
        change (Nat.blt x y && Nat.blt y 8) = true at h
        rw [hxy, hy8] at h
        exact Bool.noConfusion h
      | true =>
        have h1 : x < y := CoreHelpers.natBlt_true_iff.mp hxy
        have h2 : y < 8 := CoreHelpers.natBlt_true_iff.mp hy8
        exact ⟨Nat.lt_trans h1 h2, h2⟩
  irrefl := by
    intro x _
    have hxx : Nat.blt x x = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl x)
    change (Nat.blt x x && Nat.blt x 8) = false
    rw [hxx]
    rfl
  trans := by
    intro x y z hx hy hz hxy hyz
    have h1 : x < y := by
      cases hb : Nat.blt x y with
      | true => exact CoreHelpers.natBlt_true_iff.mp hb
      | false =>
        change (Nat.blt x y && Nat.blt y 8) = true at hxy
        rw [hb] at hxy
        exact Bool.noConfusion hxy
    have h2 : y < z := by
      cases hb : Nat.blt y z with
      | true => exact CoreHelpers.natBlt_true_iff.mp hb
      | false =>
        change (Nat.blt y z && Nat.blt z 8) = true at hyz
        rw [hb] at hyz
        exact Bool.noConfusion hyz
    have hxz : Nat.blt x z = true := CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans h1 h2)
    have hz8 : Nat.blt z 8 = true := CoreHelpers.natBlt_true_iff.mpr hz
    change (Nat.blt x z && Nat.blt z 8) = true
    rw [hxz, hz8]
    rfl

/-- 2D causal grid `{0, 1} × {0, 1, 2, 3}` of size `8` (`x = 4 * u + v`). -/
def grid2DRel (x y : Nat) : Bool :=
  Nat.blt x 8 && Nat.blt y 8 && Nat.blt x y &&
  Nat.ble (x / 4) (y / 4) && Nat.ble (x % 4) (y % 4)

/-- Constructive 2D causal grid poset (`size = 8`, `C₂ = 22`). -/
def grid2DPoset : CausalPoset where
  size := 8
  rel := grid2DRel
  bounded := by
    intro x y h
    have h1 := ListTests.and_left (ListTests.and_left (ListTests.and_left (ListTests.and_left h)))
    have h2 := ListTests.and_right (ListTests.and_left (ListTests.and_left (ListTests.and_left h)))
    exact ⟨CoreHelpers.natBlt_true_iff.mp h1, CoreHelpers.natBlt_true_iff.mp h2⟩
  irrefl := by
    intro x _
    have hxx : Nat.blt x x = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl x)
    change (Nat.blt x 8 && Nat.blt x 8 && Nat.blt x x &&
      Nat.ble (x / 4) (x / 4) && Nat.ble (x % 4) (x % 4)) = false
    rw [hxx]
    cases Nat.blt x 8 <;> rfl
  trans := by
    intro x y z hx hy hz hxy hyz
    have hxyLt : x < y := CoreHelpers.natBlt_true_iff.mp
      (ListTests.and_right (ListTests.and_left (ListTests.and_left hxy)))
    have hyzLt : y < z := CoreHelpers.natBlt_true_iff.mp
      (ListTests.and_right (ListTests.and_left (ListTests.and_left hyz)))
    have hx4 : x / 4 ≤ y / 4 := (CoreHelpers.natBle_true_iff (x / 4) (y / 4)).mp
      (ListTests.and_right (ListTests.and_left hxy))
    have hy4 : y / 4 ≤ z / 4 := (CoreHelpers.natBle_true_iff (y / 4) (z / 4)).mp
      (ListTests.and_right (ListTests.and_left hyz))
    have hxm4 : x % 4 ≤ y % 4 := (CoreHelpers.natBle_true_iff (x % 4) (y % 4)).mp
      (ListTests.and_right hxy)
    have hym4 : y % 4 ≤ z % 4 := (CoreHelpers.natBle_true_iff (y % 4) (z % 4)).mp
      (ListTests.and_right hyz)
    change (Nat.blt x 8 && Nat.blt z 8 && Nat.blt x z &&
      Nat.ble (x / 4) (z / 4) && Nat.ble (x % 4) (z % 4)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hx, CoreHelpers.natBlt_true_iff.mpr hz,
        CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans hxyLt hyzLt),
        (CoreHelpers.natBle_true_iff (x / 4) (z / 4)).mpr (Nat.le_trans hx4 hy4),
        (CoreHelpers.natBle_true_iff (x % 4) (z % 4)).mpr (Nat.le_trans hxm4 hym4)]
    rfl

/-- 3D Boolean causal cube `{0, 1}³` of size `8`. -/
def cube3DRel (x y : Nat) : Bool :=
  Nat.blt x 8 && Nat.blt y 8 && Nat.blt x y &&
  Nat.ble (x % 2) (y % 2) &&
  Nat.ble ((x / 2) % 2) ((y / 2) % 2) &&
  Nat.ble ((x / 4) % 2) ((y / 4) % 2)

/-- Constructive 3D causal cube poset (`size = 8`, `C₂ = 19`). -/
def cube3DPoset : CausalPoset where
  size := 8
  rel := cube3DRel
  bounded := by
    intro x y h
    have h1 := ListTests.and_left (ListTests.and_left (ListTests.and_left (ListTests.and_left (ListTests.and_left h))))
    have h2 := ListTests.and_right (ListTests.and_left (ListTests.and_left (ListTests.and_left (ListTests.and_left h))))
    exact ⟨CoreHelpers.natBlt_true_iff.mp h1, CoreHelpers.natBlt_true_iff.mp h2⟩
  irrefl := by
    intro x _
    have hxx : Nat.blt x x = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl x)
    change (Nat.blt x 8 && Nat.blt x 8 && Nat.blt x x &&
      Nat.ble (x % 2) (x % 2) &&
      Nat.ble ((x / 2) % 2) ((x / 2) % 2) &&
      Nat.ble ((x / 4) % 2) ((x / 4) % 2)) = false
    rw [hxx]
    cases Nat.blt x 8 <;> rfl
  trans := by
    intro x y z hx hy hz hxy hyz
    have hxyLt : x < y := CoreHelpers.natBlt_true_iff.mp
      (ListTests.and_right (ListTests.and_left (ListTests.and_left (ListTests.and_left hxy))))
    have hyzLt : y < z := CoreHelpers.natBlt_true_iff.mp
      (ListTests.and_right (ListTests.and_left (ListTests.and_left (ListTests.and_left hyz))))
    have hb0xy : x % 2 ≤ y % 2 := (CoreHelpers.natBle_true_iff (x % 2) (y % 2)).mp
      (ListTests.and_right (ListTests.and_left (ListTests.and_left hxy)))
    have hb0yz : y % 2 ≤ z % 2 := (CoreHelpers.natBle_true_iff (y % 2) (z % 2)).mp
      (ListTests.and_right (ListTests.and_left (ListTests.and_left hyz)))
    have hb1xy : (x / 2) % 2 ≤ (y / 2) % 2 :=
      (CoreHelpers.natBle_true_iff ((x / 2) % 2) ((y / 2) % 2)).mp
        (ListTests.and_right (ListTests.and_left hxy))
    have hb1yz : (y / 2) % 2 ≤ (z / 2) % 2 :=
      (CoreHelpers.natBle_true_iff ((y / 2) % 2) ((z / 2) % 2)).mp
        (ListTests.and_right (ListTests.and_left hyz))
    have hb2xy : (x / 4) % 2 ≤ (y / 4) % 2 :=
      (CoreHelpers.natBle_true_iff ((x / 4) % 2) ((y / 4) % 2)).mp (ListTests.and_right hxy)
    have hb2yz : (y / 4) % 2 ≤ (z / 4) % 2 :=
      (CoreHelpers.natBle_true_iff ((y / 4) % 2) ((z / 4) % 2)).mp (ListTests.and_right hyz)
    change (Nat.blt x 8 && Nat.blt z 8 && Nat.blt x z &&
      Nat.ble (x % 2) (z % 2) &&
      Nat.ble ((x / 2) % 2) ((z / 2) % 2) &&
      Nat.ble ((x / 4) % 2) ((z / 4) % 2)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hx, CoreHelpers.natBlt_true_iff.mpr hz,
        CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans hxyLt hyzLt),
        (CoreHelpers.natBle_true_iff (x % 2) (z % 2)).mpr (Nat.le_trans hb0xy hb0yz),
        (CoreHelpers.natBle_true_iff ((x / 2) % 2) ((z / 2) % 2)).mpr (Nat.le_trans hb1xy hb1yz),
        (CoreHelpers.natBle_true_iff ((x / 4) % 2) ((z / 4) % 2)).mpr (Nat.le_trans hb2xy hb2yz)]
    rfl

/-- Exact comparable-pair counts (`C₂`) on equal-size (`size = 8`, `totalPairs = 28`) 1D/2D/3D witnesses. -/
theorem dimension_comparable_pair_counts :
    comparablePairs chain1DPoset = 28 ∧
    comparablePairs grid2DPoset = 22 ∧
    comparablePairs cube3DPoset = 19 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **Myrheim–Meyer Causal Dimension Split (`dimension_split_1d_2d_3d`, `0` axioms):**
On equal-cardinality (`size = 8`, `totalPairs = 28`) constructive 1D chain, 2D causal grid, and
3D causal cube witnesses:
1. Exact `Nat` cross-multiplication strictly separates their Myrheim–Meyer ordering fractions:
   `C₂(3D) / P(3D) < C₂(2D) / P(2D) < C₂(1D) / P(1D)` (`19 * 28 < 22 * 28 < 28 * 28`).
2. Because `CausalIso` preserves `comparablePairs`, no two of these equal-size posets are
   causally isomorphic (`CausalIso ... → False`). -/
theorem dimension_split_1d_2d_3d :
    (comparablePairs cube3DPoset * totalPairs grid2DPoset.size <
     comparablePairs grid2DPoset * totalPairs cube3DPoset.size ∧
     comparablePairs grid2DPoset * totalPairs chain1DPoset.size <
     comparablePairs chain1DPoset * totalPairs grid2DPoset.size) ∧
    ((CausalIso chain1DPoset grid2DPoset → False) ∧
     (CausalIso grid2DPoset cube3DPoset → False) ∧
     (CausalIso chain1DPoset cube3DPoset → False)) := by
  have hCounts := dimension_comparable_pair_counts
  have h32 : comparablePairs cube3DPoset * totalPairs grid2DPoset.size <
      comparablePairs grid2DPoset * totalPairs cube3DPoset.size := by
    rw [hCounts.2.2, hCounts.2.1]
    decide
  have h21 : comparablePairs grid2DPoset * totalPairs chain1DPoset.size <
      comparablePairs chain1DPoset * totalPairs grid2DPoset.size := by
    rw [hCounts.2.1, hCounts.1]
    decide
  refine ⟨⟨h32, h21⟩, ⟨fun iso => ?_, fun iso => ?_, fun iso => ?_⟩⟩
  · have hEq := causalIso_preserves_comparablePairs iso
    rw [hCounts.1, hCounts.2.1] at hEq
    exact absurd hEq (by decide)
  · have hEq := causalIso_preserves_comparablePairs iso
    rw [hCounts.2.1, hCounts.2.2] at hEq
    exact absurd hEq (by decide)
  · have hEq := causalIso_preserves_comparablePairs iso
    rw [hCounts.1, hCounts.2.2] at hEq
    exact absurd hEq (by decide)

/-! ## 9. Bridge to `Becoming.Viability.Kernel` (`Gfp`) and `OpenFuture` (`SeqGrowthStep`) -/

/-- Under a Rideout–Sorkin `SeqGrowthStep C C'`, every causal relation from any element `w` to an
existing element `y < C.size` forces `w < C.size`. -/
theorem seqGrowthStep_pred_lt {C C' : CausalPoset} (hStep : SeqGrowthStep C C')
    {w y : Nat} (hy : y < C.size) (hwy : C'.rel w y = true) : w < C.size := by
  have hwLt' : w < C.size + 1 := hStep.size_eq ▸ (C'.bounded w y hwy).1
  match Nat.lt_or_ge w C.size with
  | .inl h => exact h
  | .inr hGe =>
    have hwEq : w = C.size := Nat.le_antisymm (Nat.le_of_lt_succ hwLt') hGe
    have hBad : C'.rel C.size y = true := hwEq ▸ hwy
    exact Bool.noConfusion (hBad.symm.trans (hStep.no_future_to_old y hy))

/-- Forward transport of a `CausalChain C x y` across a `SeqGrowthStep C C'`. -/
def seqGrowth_liftChain {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    {x y : Nat} → CausalChain C x y → CausalChain C' x y
  | x, y, .step hxy =>
    .step ((hStep.old_equiv x y (C.bounded x y hxy).1 (C.bounded x y hxy).2).trans hxy)
  | x, _, .cons hxw rest =>
    .cons ((hStep.old_equiv x _ (C.bounded x _ hxw).1 (C.bounded x _ hxw).2).trans hxw)
      (seqGrowth_liftChain hStep rest)

theorem seqGrowth_liftChain_len {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    ∀ {x y : Nat} (c : CausalChain C x y), (seqGrowth_liftChain hStep c).len = c.len
  | _, _, .step _ => rfl
  | _, _, .cons _ rest => congrArg (1 + ·) (seqGrowth_liftChain_len hStep rest)

/-- Backward restriction of a `CausalChain C' x y` to `C` whenever `y < C.size`. -/
def seqGrowth_restrictChain {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    ∀ {x y : Nat}, y < C.size → CausalChain C' x y → CausalChain C x y
  | x, y, hy, .step hxy =>
    have hx : x < C.size := seqGrowthStep_pred_lt hStep hy hxy
    .step ((hStep.old_equiv x y hx hy).symm.trans hxy)
  | x, y, hy, .cons (w := w) hxw rest =>
    have hwy : C'.rel w y = true := rest.prec
    have hw : w < C.size := seqGrowthStep_pred_lt hStep hy hwy
    have hx : x < C.size := seqGrowthStep_pred_lt hStep hw hxw
    .cons ((hStep.old_equiv x w hx hw).symm.trans hxw)
      (seqGrowth_restrictChain hStep hy rest)

theorem seqGrowth_restrictChain_len {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    ∀ {x y : Nat} (hy : y < C.size) (c : CausalChain C' x y),
      (seqGrowth_restrictChain hStep hy c).len = c.len
  | _, _, _, .step _ => rfl
  | _, _, hy, .cons _ rest => congrArg (1 + ·) (seqGrowth_restrictChain_len hStep hy rest)

/-- A single Rideout–Sorkin `SeqGrowthStep C C'` preserves `properTime C x y` for all existing
events `x, y < C.size`. -/
theorem seqGrowthStep_preserves_properTime {C C' : CausalPoset} (hStep : SeqGrowthStep C C')
    {x y : Nat} (hx : x < C.size) (hy : y < C.size) :
    properTime C' x y = properTime C x y := by
  cases hRel : C.rel x y with
  | false =>
    have hRel' : C'.rel x y = false := (hStep.old_equiv x y hx hy).trans hRel
    rw [properTime_eq_zero_of_not_prec C' hRel', properTime_eq_zero_of_not_prec C hRel]
  | true =>
    have hRel' : C'.rel x y = true := (hStep.old_equiv x y hx hy).trans hRel
    match exists_max_causalChain C hRel, exists_max_causalChain C' hRel' with
    | ⟨c, hc⟩, ⟨c', hc'⟩ =>
      have hLe1 : properTime C x y ≤ properTime C' x y := by
        rw [← hc, ← seqGrowth_liftChain_len hStep c]
        exact causalChain_len_le_properTime (seqGrowth_liftChain hStep c)
      have hLe2 : properTime C' x y ≤ properTime C x y := by
        rw [← hc', ← seqGrowth_restrictChain_len hStep hy c']
        exact causalChain_len_le_properTime (seqGrowth_restrictChain hStep hy c')
      exact Nat.le_antisymm hLe2 hLe1

/-- Existing-pair geodesic proper-time invariant under `seqGrowthProcess`. -/
def GeodesicTimeAnchor (x y len : Nat) (C : CausalPoset) : Prop :=
  x < C.size ∧ y < C.size ∧ properTime C x y = len

/-- Shared `Viability.Kernel` + `Modal.Gfp` lift from any `Becoming.Invariant P G`. -/
theorem viability_gfp_of_invariant {S A : Type} {P : Process S A} {G : S → Prop}
    (hInv : Invariant P G) :
    Closed (procStepRel P) G ∧
    (∀ s : S, G s → Viability.Kernel P G s ∧ Gfp (guardBoxOp (procStepRel P) G) s) := by
  have hClosed : Closed (procStepRel P) G := closed_iff_process_invariant.mpr hInv
  have hCert : Viability.Certificate P G G := ⟨fun _ h => h, hInv⟩
  refine ⟨hClosed, fun s hs => ?_⟩
  have hKern := hCert.kernel hs
  exact ⟨hKern, (Viability.kernel_iff_gfp).mp hKern⟩

/-- **Geodesic Persistence in `Becoming.Viability.Kernel` (`Gfp`) (`geodesic_persists_in_viability_kernel`):**
Whenever `GeodesicTimeAnchor x y len C` holds, it is `Modal.Closed` under `procStepRel seqGrowthProcess`,
and `C` lies inside both `Becoming.Viability.Kernel seqGrowthProcess (GeodesicTimeAnchor x y len)`
and `Becoming.Kernel.Modal.Gfp (guardBoxOp (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len))`. -/
theorem geodesic_persists_in_viability_kernel (x y len : Nat) :
    Closed (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len) ∧
    (∀ C, GeodesicTimeAnchor x y len C →
      Viability.Kernel seqGrowthProcess (GeodesicTimeAnchor x y len) C ∧
      Gfp (guardBoxOp (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len)) C) :=
  viability_gfp_of_invariant fun _ _ _ hStep ⟨hx, hy, hEq⟩ =>
    ⟨hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hx,
     hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hy,
     (seqGrowthStep_preserves_properTime hStep hx hy).trans hEq⟩

/-- `AG EF` open-future reachability over `seqGrowthProcess` (defined via `Becoming.Reach` and
equivalent to `Viability.Kernel` / `Modal.Gfp` of reachability guards). -/
def CausalOpenFuture (targets : (CausalPoset → Prop) → Prop) (C : CausalPoset) : Prop :=
  ∀ D, Reach seqGrowthProcess C D → ∀ g, targets g → ∃ E, Reach seqGrowthProcess D E ∧ g E

/-- Target family of unbounded causal-poset cardinalities `k ≤ E.size`. -/
def UnboundedGrowthTarget (g : CausalPoset → Prop) : Prop :=
  ∃ k : Nat, ∀ E : CausalPoset, k ≤ E.size → g E

/-- Constructive `n`-step isolated growth path increasing `C.size` by `n`. -/
theorem isolated_growth_reach (C : CausalPoset) :
    ∀ n : Nat, ∃ E : CausalPoset, Reach seqGrowthProcess C E ∧ E.size = C.size + n
  | 0 => ⟨C, Reach.refl seqGrowthProcess C, rfl⟩
  | n + 1 =>
    match isolated_growth_reach C n with
    | ⟨E, hReach, hSz⟩ =>
      have hStep : SeqGrowthStep E (isolatedBirthPoset E) :=
        birthPoset_step E (fun _ => false) (fun _ _ _ _ _ h => Bool.noConfusion h)
      ⟨isolatedBirthPoset E, Reach.trans hReach (Reach.of_step (a := ()) hStep),
       by change E.size + 1 = C.size + (n + 1); rw [hSz, Nat.add_assoc]⟩

/-- **Unbounded Open Future under `SeqGrowthStep` (`seqGrowth_open_future_unbounded`, `0` axioms):**
Every `C : CausalPoset` satisfies `CausalOpenFuture UnboundedGrowthTarget C` and lies in the
corresponding `Becoming.Viability.Kernel` / `Modal.Gfp` of `seqGrowthProcess`. -/
theorem seqGrowth_open_future_unbounded (C : CausalPoset) :
    CausalOpenFuture UnboundedGrowthTarget C ∧
    Gfp (guardBoxOp (procStepRel seqGrowthProcess)
      (fun D => ∀ g, UnboundedGrowthTarget g → ∃ E, Reach seqGrowthProcess D E ∧ g E)) C := by
  have hOpen : CausalOpenFuture UnboundedGrowthTarget C := by
    intro D _ g ⟨k, hk⟩
    match isolated_growth_reach D k with
    | ⟨E, hDE, hSz⟩ =>
      exact ⟨E, hDE, hk E (hSz ▸ Nat.le_add_left k D.size)⟩
  have hKern : Viability.Kernel seqGrowthProcess
      (fun D => ∀ g, UnboundedGrowthTarget g → ∃ E, Reach seqGrowthProcess D E ∧ g E) C :=
    fun D hCD => hOpen D hCD
  exact ⟨hOpen, (Viability.kernel_iff_gfp).mp hKern⟩

end DiscreteCausalSpacetime
