import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import CFP9DiscreteGaugeGravity.DynamicCausalSets

/-!
# Causal Order, Proper Time, and Conformal Volume (`CausalMetricEquivalence.CausalOrderToConformalMetric`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal`,
`Becoming.Kernel.FiniteCounting`, `Becoming.FinitePrefixFirewall`, and
`CFP9DiscreteGaugeGravity.DynamicCausalSets`.

Formalizes the discrete causal-order to conformal-metric correspondence:
1. **Causal chains and computable Lorentzian proper time (`CausalChain`, `properTime`, `IsCausalLink`):**
   Models finite causal chains `x = v₀ ≺ v₁ ≺ ... ≺ v_k = y` and defines computable discrete
   proper time `properTime C x y : Nat` as maximum chain step length via `CoreHelpers.foldNatMax`
   over `Undecided.upto C.size`, proving both soundness (`exists_chain_of_longestChainAux`) and
   completeness (`causalChain_len_le_properTime`) using `Becoming.length_le_of_matched` and
   `Distinct`.
2. **Lorentzian reverse triangle inequality (`properTime_reverse_triangle`):**
   Whenever `x ≺ y` and `y ≺ z`, `properTime C x y + properTime C y z ≤ properTime C x z`.
3. **Order-isomorphism invariance (`causalIso_preserves_properTime`, `causalIso_preserves_links`):**
   Every `CausalIso C₁ C₂` preserves `properTime`, causal links `IsCausalLink`, and Alexandrov
   interval volumes.
4. **Order-alone blindness vs. order + volume conformal separation (`order_alone_misses_conformal_volume`,
   `order_plus_volume_separates_conformal_fibers`):**
   Constructs two finite causal posets (`thinDiamondWitness`, `wideDiamondWitness`) that agree
   identically on boundary causal order and even maximal geodesic proper time (`2`), yet split
   Alexandrov interval volume (`1` vs. `2`): `Becoming.Kernel.Modal.agree_refutes_closed_cert`
   refutes every order-only volume classifier, while `Becoming.Kernel.Modal.widening_refines_separates`
   establishes strict separation once Alexandrov interval counting is joined.
-/

namespace CausalMetricEquivalence

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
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
  rw [c.vertices_length, upto_length] at hLe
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

/-! ## 3. Order-Only Blindness vs. Order + Volume Conformal Separation -/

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

end CausalMetricEquivalence
