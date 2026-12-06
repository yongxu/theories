import Becoming.Kernel.Enriched
import Becoming.ContinuedClasses
import Becoming.WhatLasts
import StructuralRecurrence.Core
import StructuralRecurrence.DynamicalVitality
import StructuralRecurrence.VitalitySpectrum

/-!
# StructuralRecurrence.RoleEquivalence — Dynamical Bisimulation, Role Quotients, & Whole Loops (`L1`, `0` axioms)

AI-written (Row `SR3`, 7 December 2026). Pure `0`-axiom, `Init`-only formalization of structural
equivalence across dynamical realizations without `propext`, `Classical.choice`, or `Quot.sound`:

1. **Dynamical Bisimulation & `Gfp` Viability (`VSimulation` ↔ `Becoming.«核»`, `Becoming.«位核»`):**
   - `zeroRadius_vsim_bisim_iff_grammar_core`: identifies symmetric radius-`0` `VSimulation`s
     over `natOrderedScale` inside `E` with the grammar core `Becoming.«核» (procStepRel P) E`.
   - `core_preserves_gfp_viability`: transfers `Becoming.Kernel.Modal.Gfp` step-viability across
     `Becoming.«核»` via `VSimulation.absorbing_radius_transfer`.
   - `twoWay_seat_core_is_intrinsic_role`: proves two-way seat equivalence `Becoming.«位核»`
     preserves beginning (`«生»`), ending (`«亡»`), abiding (`«住»`), and `Gfp` viability.
2. **Role-Class Recurrence & Zero-`Quot.sound` Canonical Representative (`BoolEquiv` / `canonRep`):**
   - `RoleClassArises`, `RoleClassUnceasing`, and `RoleDiverseReinstantiation` over equivalence
     relations `E : Becoming.«际» F`.
   - Constructive `[DecidableEq Ctx]` characterization `diverseReinstantiation_iff_unceasing_and_unfrozen`
     with zero `Classical.choice`.
   - Self-contained finite-domain `BoolEquiv` / `canonRep` realization proving `canonRep_eq_iff` and
     transferring `ClassUnceasing` / `FedFromBeyond` laws without `Quot` or `Quot.sound`.
3. **Lineage & Whole-Scale Bridges (`Becoming.ContinuedClasses`, `Becoming.WhatLasts`):**
   - `roleClassUnceasing_reidentify` and `lineage_split_preserves_renewing_and_merge_propagates_consuming`.
   - `role_wholes_close_loops_in_time` (via `Becoming.WhatLasts.wholes_loops_in_time`) and
     `whole_role_recurrence_without_member_loop` (via `WholeLoopInTime.lift` and
     `two_wholes_loop_without_member_loop`).

Not proved and outside this module (Rule 2 limitations): empirical identification of real carriers
or role classes on biological, neural, or AI weights; finite-log certification of eternal recurrence
(`NEVER_CERTIFIED_BY_FINITE_LOGS`); or derivation of normative commitments (`智 ⊭ 仁`).
-/

namespace StructuralRecurrence

universe u

/-! ## 1. Dynamical Bisimulation (`VSimulation` ↔ `«核»`), `Gfp` Transfer, & Two-Way Seat (`«位核»`) -/

/-- **Radius-`0` Bisimulation ↔ Grammar Core:**
A symmetric `natOrderedScale` `VSimulation` with `gain 0 = 0` inside `E` relates `x` and `y` at
radius `0` if and only if `Becoming.«核» (procStepRel P) E x y`. -/
theorem zeroRadius_vsim_bisim_iff_grammar_core {S A : Type}
    (P : Generative.Process S A) (E : Becoming.«际» S) (x y : S) :
    (∃ sim : Becoming.Kernel.Enriched.VSimulation
        Becoming.Kernel.DissipativeOpen.natOrderedScale P P,
      sim.gain 0 = 0 ∧
      (∀ u v, sim.near u v 0 → E u v) ∧
      (∀ u v, sim.near u v 0 → sim.near v u 0) ∧
      sim.near x y 0) ↔
    Becoming.«核» (Becoming.Kernel.Modal.procStepRel P) E x y := by
  constructor
  · intro ⟨sim, hGain, hSub, hSym, hNear⟩
    refine ⟨fun u v => sim.near u v 0, hSub, hSym, ?_, hNear⟩
    apply (Becoming.«有常之逐点» (Becoming.Kernel.Modal.procStepRel P)
      (fun u v => sim.near u v 0)).mpr
    intro u u' hU v ⟨a, hStep⟩
    match sim.step_sim hStep hU with
    | ⟨b, v', hStep', hNear'⟩ =>
      exact ⟨v', ⟨b, hStep'⟩, sim.near_mono (Nat.le_of_eq hGain) hNear'⟩
  · intro ⟨T, hTE, hSym, hConst, hTxy⟩
    refine ⟨{
      near := fun u v _ => T u v
      gain := fun _ => 0
      near_mono := fun _ h => h
      gain_mono := fun _ => Nat.le_refl 0
      step_sim := fun {s a s' q _} hStep hNear =>
        match (Becoming.«有常之逐点» (Becoming.Kernel.Modal.procStepRel P) T).mp
            hConst s q hNear s' ⟨a, hStep⟩ with
        | ⟨v', ⟨b, hStep'⟩, hTv'⟩ => ⟨b, v', hStep', hTv'⟩
    }, rfl, hTE, hSym, hTxy⟩

/-- **Core Preserves Eternal `Gfp` Viability (`VSimulation.absorbing_radius_transfer`):**
Whenever `E` respects `guard` and `Becoming.«核» (procStepRel P) E x y`, eternal `Gfp`
step-viability at `x` transfers to `y` and along every finite `Trace P` from `y`. -/
theorem core_preserves_gfp_viability {S A : Type}
    (P : Generative.Process S A) (E : Becoming.«际» S) (guard : S → Prop)
    (hGuard : ∀ x y, E x y → guard x → guard y)
    {x y : S} (hk : Becoming.«核» (Becoming.Kernel.Modal.procStepRel P) E x y)
    (hx : Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) x) :
    Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) y ∧
    (∀ y', (∃ as, Generative.Trace P y as y') → guard y') := by
  have hkSym : Becoming.«核» (Becoming.Kernel.Modal.procStepRel P) E y x :=
    (Becoming.«根» (Becoming.Kernel.Modal.procStepRel P) E).2.2.1 x y hk
  obtain ⟨sim, hGain, hSub, hSym, hNearYX⟩ :=
    (zeroRadius_vsim_bisim_iff_grammar_core P E y x).mpr hkSym
  exact sim.absorbing_radius_transfer
    (radius := 0)
    (fun {r} hr => Nat.le_trans (sim.gain_mono hr) (Nat.le_of_eq hGain))
    (fun s q hq hNear => hGuard q s (hSub q s (hSym s q hNear)) hq)
    hx hNearYX (Nat.le_refl 0)

/-- **Two-Way Seat Core Is the Intrinsic Role (`Becoming.«位核»`):**
Occurrences related by `Becoming.«位核» (procStepRel P) E` for a class `hE : Becoming.«类» E`
respecting `guard` share exact beginning (`«生»`), ending (`«亡»`), abiding (`«住»`), and eternal
`Gfp` step-viability. -/
theorem twoWay_seat_core_is_intrinsic_role {S A : Type}
    (P : Generative.Process S A) (E : Becoming.«际» S) (hE : Becoming.«类» E)
    (guard : S → Prop) (hGuard : ∀ x y, E x y → guard x → guard y)
    {y y' : S} (hk : Becoming.«位核» (Becoming.Kernel.Modal.procStepRel P) E y y') :
    ((Becoming.«生» (Becoming.Kernel.Modal.procStepRel P) E y ↔
      Becoming.«生» (Becoming.Kernel.Modal.procStepRel P) E y') ∧
     (Becoming.«亡» (Becoming.Kernel.Modal.procStepRel P) E y ↔
      Becoming.«亡» (Becoming.Kernel.Modal.procStepRel P) E y') ∧
     (Becoming.«住» (Becoming.Kernel.Modal.procStepRel P) E y ↔
      Becoming.«住» (Becoming.Kernel.Modal.procStepRel P) E y')) ∧
    (Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) y ↔
     Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guard) y') := by
  have hkSym : Becoming.«位核» (Becoming.Kernel.Modal.procStepRel P) E y' y :=
    (Becoming.«位根» (Becoming.Kernel.Modal.procStepRel P) E).2.2.2.1 y y' hk
  have h1 := Becoming.«位同则生亡同» hE hk
  have h2 := Becoming.«位同则生亡同» hE hkSym
  have hZ1 := Becoming.«位同则住同» hE hk
  have hZ2 := Becoming.«位同则住同» hE hkSym
  have hG1 := core_preserves_gfp_viability P E guard hGuard
    (Becoming.«位核含于核» (Becoming.Kernel.Modal.procStepRel P) E y y' hk)
  have hG2 := core_preserves_gfp_viability P E guard hGuard
    (Becoming.«位核含于核» (Becoming.Kernel.Modal.procStepRel P) E y' y hkSym)
  exact ⟨⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩, ⟨hZ1, hZ2⟩⟩, ⟨fun hy => (hG1 hy).1, fun hy' => (hG2 hy').1⟩⟩

/-! ## 2. Role-Class Recurrence & Zero-`Quot.sound` Canonical Representative (`BoolEquiv` / `canonRep`) -/

section RoleRecurrence

variable {F C : Type}

/-- Role class of `f₀ : F` under relation `E` arises at step `t` when some `E`-related carrier
`f` arises across step `t`. -/
def RoleClassArises (W : Becoming.Web F C) (E : Becoming.«际» F)
    (f₀ : F) (t : Nat) : Prop :=
  ∃ f, E f₀ f ∧ W.Arises t f

/-- Role class of `f₀` under `E` recurs unceasingly when it arises at arbitrarily late steps. -/
def RoleClassUnceasing (W : Becoming.Web F C) (E : Becoming.«际» F)
    (f₀ : F) : Prop :=
  ∀ N, ∃ t, N ≤ t ∧ RoleClassArises W E f₀ t

/-- Diverse reinstantiation of role class `f₀` under `E`: arbitrarily late instantiations realizing
distinct contingent contexts `ctx t₁ f₁ ≠ ctx t₂ f₂`. -/
def RoleDiverseReinstantiation (W : Becoming.Web F C) (E : Becoming.«际» F)
    {Ctx : Type u} (ctx : Nat → F → Ctx) (f₀ : F) : Prop :=
  ∀ N, ∃ t₁ t₂ f₁ f₂,
    N ≤ t₁ ∧ N ≤ t₂ ∧
    E f₀ f₁ ∧ E f₀ f₂ ∧
    W.Arises t₁ f₁ ∧ W.Arises t₂ f₂ ∧
    ctx t₁ f₁ ≠ ctx t₂ f₂

/-- Constructive unfrozenness of contingent contexts for role class `f₀`: from any horizon `T` and
reference context `c₀`, some later `E`-related arising realizes a different context `ctx t f ≠ c₀`. -/
def RoleContextUnfrozen (W : Becoming.Web F C) (E : Becoming.«际» F)
    {Ctx : Type u} (ctx : Nat → F → Ctx) (f₀ : F) : Prop :=
  ∀ T (c₀ : Ctx), ∃ t f, T ≤ t ∧ E f₀ f ∧ W.Arises t f ∧ ctx t f ≠ c₀

/-- Constructive `[DecidableEq Ctx]` characterization of `RoleDiverseReinstantiation` without
`Classical.choice`: diverse reinstantiation holds iff the role class recurs unceasingly and its
contexts remain unfrozen. -/
theorem diverseReinstantiation_iff_unceasing_and_unfrozen
    (W : Becoming.Web F C) (E : Becoming.«际» F)
    {Ctx : Type u} [DecidableEq Ctx] (ctx : Nat → F → Ctx) (f₀ : F) :
    RoleDiverseReinstantiation W E ctx f₀ ↔
    RoleClassUnceasing W E f₀ ∧ RoleContextUnfrozen W E ctx f₀ := by
  constructor
  · intro hDiv
    refine ⟨?_, ?_⟩
    · intro N
      match hDiv N with
      | ⟨t₁, _, f₁, _, hLe₁, _, hE₁, _, hA₁, _, _⟩ => exact ⟨t₁, hLe₁, f₁, hE₁, hA₁⟩
    · intro T c₀
      match hDiv T with
      | ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, hE₁, hE₂, hA₁, hA₂, hNe⟩ =>
        match decEq (ctx t₁ f₁) c₀ with
        | isTrue hEq => exact ⟨t₂, f₂, hLe₂, hE₂, hA₂, fun h => hNe (hEq.trans h.symm)⟩
        | isFalse hNe₁ => exact ⟨t₁, f₁, hLe₁, hE₁, hA₁, hNe₁⟩
  · intro ⟨hUnc, hUnf⟩ N
    match hUnc N with
    | ⟨t₁, hLe₁, f₁, hE₁, hA₁⟩ =>
      match hUnf N (ctx t₁ f₁) with
      | ⟨t₂, f₂, hLe₂, hE₂, hA₂, hNe⟩ =>
        exact ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, hE₁, hE₂, hA₁, hA₂, fun h => hNe h.symm⟩

/-- `RoleContextUnfrozen` refutes eventual context freezing. -/
theorem roleContextUnfrozen_not_eventually_frozen
    (W : Becoming.Web F C) (E : Becoming.«际» F)
    {Ctx : Type u} (ctx : Nat → F → Ctx) (f₀ : F)
    (hUnf : RoleContextUnfrozen W E ctx f₀) :
    ¬ ∃ (T : Nat) (c₀ : Ctx), ∀ t f, T ≤ t → E f₀ f → W.Arises t f → ctx t f = c₀ :=
  fun ⟨T, c₀, hFrozen⟩ =>
    match hUnf T c₀ with
    | ⟨t, f, hLe, hE, hA, hNe⟩ => hNe (hFrozen t f hLe hE hA)

end RoleRecurrence

/-- Self-contained zero-`Quot.sound` finite-domain boolean equivalence backing a canonical
representative `canonRep : F → F`. -/
structure BoolEquiv (F : Type) (E : Becoming.«际» F) : Type where
  elems : List F
  complete : ∀ x : F, x ∈ elems
  hClass : Becoming.«类» E
  equivb : F → F → Bool
  sound : ∀ x y, equivb x y = true → E x y
  complete_bool : ∀ x y, E x y → equivb x y = true

/-- First element in `xs` satisfying boolean predicate `p`. -/
def firstMatch {F : Type} (p : F → Bool) : List F → Option F
  | [] => none
  | x :: xs => match p x with
    | true => some x
    | false => firstMatch p xs

theorem firstMatch_some_aux {F : Type} {p : F → Bool} (x : F) (xs : List F) {r : F}
    (next_prop : ∀ {r' : F}, firstMatch p xs = some r' → p r' = true) :
    ∀ (b : Bool), p x = b →
    (match b with | true => some x | false => firstMatch p xs) = some r →
    p r = true
  | true, hb, h => Eq.subst (motive := fun z => p z = true) (Option.some.inj h) hb
  | false, _, h => next_prop h

theorem firstMatch_some_prop {F : Type} {p : F → Bool} :
    ∀ (xs : List F) {r : F}, firstMatch p xs = some r → p r = true
  | [], _, h => nomatch h
  | x :: xs, _, h => firstMatch_some_aux x xs (firstMatch_some_prop xs) (p x) rfl h

theorem firstMatch_eq_of_ext {F : Type} {p q : F → Bool} :
    ∀ (xs : List F), (∀ z, z ∈ xs → p z = q z) → firstMatch p xs = firstMatch q xs
  | [], _ => rfl
  | x :: xs, hExt =>
    have hHead : p x = q x := hExt x (.head xs)
    have hTail : firstMatch p xs = firstMatch q xs :=
      firstMatch_eq_of_ext xs fun z hz => hExt z (.tail x hz)
    (congrArg (fun b => match b with | true => some x | false => firstMatch p xs) hHead).trans
      (congrArg (fun rest => match q x with | true => some x | false => rest) hTail)

theorem firstMatch_mem_aux {F : Type} {p : F → Bool} (y : F) (xs : List F) {x : F}
    (next_mem : x ∈ xs → p x = true → ∃ r, firstMatch p xs = some r) :
    ∀ (b : Bool), p y = b → x ∈ y :: xs → p x = true → ∃ r, firstMatch p (y :: xs) = some r
  | true, hb, _, _ =>
    ⟨y, Eq.subst (motive := fun b =>
      (match b with | true => some y | false => firstMatch p xs) = some y) hb.symm rfl⟩
  | false, hb, hx, hp =>
    match Becoming.mem_cons_cases hx with
    | .inl hEq =>
      absurd (Eq.subst (motive := fun z => p z = true) hEq hp)
        (Eq.subst (motive := fun b => b ≠ true) hb.symm (fun h => Bool.noConfusion h))
    | .inr hxTail =>
      match next_mem hxTail hp with
      | ⟨r, hr⟩ =>
        ⟨r, Eq.subst (motive := fun b =>
          (match b with | true => some y | false => firstMatch p xs) = some r) hb.symm hr⟩

theorem firstMatch_mem_some {F : Type} {p : F → Bool} :
    ∀ (xs : List F) {x : F}, x ∈ xs → p x = true → ∃ r, firstMatch p xs = some r
  | [], _, hx, _ => nomatch hx
  | y :: xs, _, hx, hp =>
    firstMatch_mem_aux y xs (firstMatch_mem_some xs) (p y) rfl hx hp

/-- Canonical representative of `x` in its `E`-class without `Quot` or `Quot.sound`. -/
def BoolEquiv.canonRep {F : Type} {E : Becoming.«际» F} (Q : BoolEquiv F E) (x : F) : F :=
  match firstMatch (fun y => Q.equivb x y) Q.elems with
  | some r => r
  | none => x

theorem canonRep_equiv_aux {F : Type} {E : Becoming.«际» F} (Q : BoolEquiv F E) (x : F) :
    ∀ (o : Option F), firstMatch (fun y => Q.equivb x y) Q.elems = o →
    E x (match o with | some r => r | none => x)
  | some r, ho => Q.sound x r (firstMatch_some_prop Q.elems ho)
  | none, _ => Q.hClass.refl x

theorem BoolEquiv.canonRep_sound {F : Type} {E : Becoming.«际» F} (Q : BoolEquiv F E) (x : F) :
    E x (Q.canonRep x) :=
  canonRep_equiv_aux Q x (firstMatch (fun y => Q.equivb x y) Q.elems) rfl

/-- Zero-`Quot.sound` quotient realization: `Q.canonRep x = Q.canonRep y ↔ E x y`. -/
theorem BoolEquiv.canonRep_eq_iff {F : Type} {E : Becoming.«际» F} (Q : BoolEquiv F E) (x y : F) :
    Q.canonRep x = Q.canonRep y ↔ E x y := by
  constructor
  · intro hEq
    have hx := Q.canonRep_sound x
    have hy := Q.canonRep_sound y
    exact Q.hClass.trans (Eq.subst (motive := fun z => E x z) hEq hx) (Q.hClass.symm hy)
  · intro hxy
    have hMatch : firstMatch (fun z => Q.equivb x z) Q.elems =
        firstMatch (fun z => Q.equivb y z) Q.elems :=
      firstMatch_eq_of_ext Q.elems fun z _ =>
        Becoming.bool_eq_of_iff
          ⟨fun hx => Q.complete_bool y z (Q.hClass.trans (Q.hClass.symm hxy) (Q.sound x z hx)),
           fun hy => Q.complete_bool x z (Q.hClass.trans hxy (Q.sound y z hy))⟩
    match firstMatch_mem_some Q.elems (Q.complete x) (Q.complete_bool x x (Q.hClass.refl x)) with
    | ⟨r, hr⟩ =>
      have hr' : firstMatch (fun z => Q.equivb y z) Q.elems = some r := hMatch.symm.trans hr
      have hRx : Q.canonRep x = r :=
        congrArg (fun o => match o with | some v => v | none => x) hr
      have hRy : Q.canonRep y = r :=
        congrArg (fun o => match o with | some v => v | none => y) hr'
      exact hRx.trans hRy.symm

theorem BoolEquiv.canonRep_idem {F : Type} {E : Becoming.«际» F} (Q : BoolEquiv F E) (x : F) :
    Q.canonRep (Q.canonRep x) = Q.canonRep x :=
  (Q.canonRep_eq_iff (Q.canonRep x) x).mpr (Q.hClass.symm (Q.canonRep_sound x))

theorem roleClassArises_iff_canonRep {F C : Type} (W : Becoming.Web F C) {E : Becoming.«际» F}
    (Q : BoolEquiv F E) (f₀ : F) (t : Nat) :
    RoleClassArises W E f₀ t ↔ ClassArises W Q.canonRep (Q.canonRep f₀) t :=
  ⟨fun ⟨f, hE, hA⟩ => ⟨f, ((Q.canonRep_eq_iff f₀ f).mpr hE).symm, hA⟩,
   fun ⟨f, hRep, hA⟩ => ⟨f, (Q.canonRep_eq_iff f₀ f).mp hRep.symm, hA⟩⟩

theorem roleClassUnceasing_iff_canonRep {F C : Type} (W : Becoming.Web F C) {E : Becoming.«际» F}
    (Q : BoolEquiv F E) (f₀ : F) :
    RoleClassUnceasing W E f₀ ↔ ClassUnceasing W Q.canonRep (Q.canonRep f₀) :=
  ⟨fun hUnc N => match hUnc N with
     | ⟨t, hLe, hAr⟩ => ⟨t, hLe, (roleClassArises_iff_canonRep W Q f₀ t).mp hAr⟩,
   fun hCls N => match hCls N with
     | ⟨t, hLe, hAr⟩ => ⟨t, hLe, (roleClassArises_iff_canonRep W Q f₀ t).mpr hAr⟩⟩

theorem roleDiverseReinstantiation_iff_canonRep {F C : Type} (W : Becoming.Web F C)
    {E : Becoming.«际» F} (Q : BoolEquiv F E) {Ctx : Type u} (ctx : Nat → F → Ctx) (f₀ : F) :
    RoleDiverseReinstantiation W E ctx f₀ ↔
    DiverseReinstantiation W Q.canonRep ctx (Q.canonRep f₀) :=
  ⟨fun hDiv N => match hDiv N with
     | ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, hE₁, hE₂, hA₁, hA₂, hNe⟩ =>
       ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, ((Q.canonRep_eq_iff f₀ f₁).mpr hE₁).symm,
        ((Q.canonRep_eq_iff f₀ f₂).mpr hE₂).symm, hA₁, hA₂, hNe⟩,
   fun hDiv N => match hDiv N with
     | ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, hR₁, hR₂, hA₁, hA₂, hNe⟩ =>
       ⟨t₁, t₂, f₁, f₂, hLe₁, hLe₂, (Q.canonRep_eq_iff f₀ f₁).mp hR₁.symm,
        (Q.canonRep_eq_iff f₀ f₂).mp hR₂.symm, hA₁, hA₂, hNe⟩⟩

/-- **External Feeding Necessity for Role Classes (`BoolEquiv.canonRep` → `Core`):**
Any `RoleClassUnceasing` backed by a `BoolEquiv` realization forces external feeding
`L.FedFromBeyond ds t` at arbitrarily late steps whenever carriers of the role draw on `ds`. -/
theorem roleClassUnceasing_needs_fed_from_beyond
    {F C : Type} [DecidableEq C] {L : Becoming.Flow F C} {W : Becoming.Web F C} {E : Becoming.«际» F}
    (Q : BoolEquiv F E) {f₀ : F} {ds : List C} {T₀ : Nat}
    (balances : L.Balances W) (dissipative : L.Dissipative)
    (distinct : Becoming.Distinct ds)
    (around : ∀ t, T₀ ≤ t → L.Around ds t)
    (hTakes : ∀ t f, E f₀ f → W.Arises t f → 0 < L.takers ds t)
    (hRole : RoleClassUnceasing W E f₀) (N : Nat) :
    ¬ ∀ t, N ≤ t → ¬ L.FedFromBeyond ds t :=
  classUnceasing_needs_fed_from_beyond
    (cls := Q.canonRep) (s := Q.canonRep f₀)
    balances dissipative distinct around
    (fun t f hRep hAr => hTakes t f ((Q.canonRep_eq_iff f₀ f).mp hRep.symm) hAr)
    ((roleClassUnceasing_iff_canonRep W Q f₀).mp hRole) N

/-! ## 3. Lineage (`Becoming.ContinuedClasses`) & Whole-Scale Loops (`Becoming.WhatLasts`) -/

/-- **Role-Class Recurrence Invariance Under `Becoming.Reidentify`:**
When a re-identification `σ` preserves continuing activity both ways and intertwines role classes
`E` and `E'` across steps (`E' x₀ y ↔ E f₀ (σ.old (t + 1) y)`), `RoleClassUnceasing` is preserved
exactly. -/
theorem roleClassUnceasing_reidentify {F F' C : Type}
    (W : Becoming.Web F C) (E : Becoming.«际» F) (E' : Becoming.«际» F')
    (σ : Becoming.Reidentify F F')
    (hKeeps : σ.KeepsActive W) (hKept : σ.back.KeepsActive (W.reidentify σ))
    (f₀ : F) (x₀ : F')
    (hEquiv : ∀ t y, E' x₀ y ↔ E f₀ (σ.old (t + 1) y)) :
    RoleClassUnceasing (W.reidentify σ) E' x₀ ↔ RoleClassUnceasing W E f₀ := by
  constructor
  · intro hUnc N
    match hUnc N with
    | ⟨t, hLe, y, hE', hArise⟩ =>
      exact ⟨t, hLe, σ.old (t + 1) y, (hEquiv t y).mp hE',
        (Becoming.Web.arises_iff_of_keepsActive_both (W := W) (σ := σ) hKeeps hKept t y).mp hArise⟩
  · intro hUnc N
    match hUnc N with
    | ⟨t, hLe, f, hE, hArise⟩ =>
      have hArise' :=
        Becoming.Web.arises_of_back_keepsActive (W := W) (σ := σ) hKept hArise
      have hE' : E' x₀ (σ.new (t + 1) f) :=
        (hEquiv t (σ.new (t + 1) f)).mpr
          (Eq.subst (motive := fun z => E f₀ z) (σ.old_new (t + 1) f).symm hE)
      exact ⟨t, hLe, σ.new (t + 1) f, hE', hArise'⟩

/-- Constant renaming specialization of `roleClassUnceasing_reidentify` (requiring no `KeepsActive`
side condition). -/
theorem roleClassUnceasing_rename {F F' C : Type}
    (W : Becoming.Web F C) (E : Becoming.«际» F)
    (old : F' → F) (new : F → F')
    (old_new : ∀ f, old (new f) = f) (new_old : ∀ x, new (old x) = x)
    (x₀ : F') :
    RoleClassUnceasing (W.reidentify (Becoming.Reidentify.rename old new old_new new_old))
      (fun x y => E (old x) (old y)) x₀ ↔ RoleClassUnceasing W E (old x₀) := by
  constructor
  · intro hUnc N
    match hUnc N with
    | ⟨t, hLe, y, hE, hArise⟩ => exact ⟨t, hLe, old y, hE, hArise⟩
  · intro hUnc N
    match hUnc N with
    | ⟨t, hLe, f, hE, hArise⟩ =>
      have hE' : E (old x₀) (old (new f)) :=
        Eq.subst (motive := fun z => E (old x₀) z) (old_new f).symm hE
      have hArise' :
          (W.reidentify (Becoming.Reidentify.rename old new old_new new_old)).Arises t (new f) :=
        Eq.subst (motive := fun z => W.Arises t z) (old_new f).symm hArise
      exact ⟨t, hLe, new f, hE', hArise'⟩

/-- **Lineage Split & Merge Laws (`Becoming.ContinuedClasses`):**
Along any continuation `R`, renewing propagates forward into every split branch (`RenewingAlong.branch`),
consuming propagates backward into every merged contributor (`ConsumingAlong.merged`), and both
classes are invariant under any re-identification carrying `R` (`renewingAlong_reidentify`,
`consumingAlong_reidentify`). -/
theorem lineage_split_preserves_renewing_and_merge_propagates_consuming {F F' C : Type}
    (W : Becoming.Web F C) (R : Nat → F → F → Prop) (σ : Becoming.Reidentify F F')
    {t : Nat} {g f₁ f₂ m : F}
    (hRen : W.RenewingAlong R t g)
    (hG : W.active t g) (hR1 : R t g f₁) (hR2 : R t g f₂)
    (hF1 : W.active (t + 1) f₁) (hF2 : W.active (t + 1) f₂)
    (hConM : W.ConsumingAlong R (t + 2) m)
    (hM1 : R (t + 1) f₁ m) (hM2 : R (t + 1) f₂ m) (hM : W.active (t + 2) m) :
    ((W.reidentify σ).RenewingAlong (σ.carry R) (t + 1) (σ.new (t + 1) f₁) ∧
     (W.reidentify σ).RenewingAlong (σ.carry R) (t + 1) (σ.new (t + 1) f₂)) ∧
    ((W.reidentify σ).ConsumingAlong (σ.carry R) (t + 1) (σ.new (t + 1) f₁) ∧
     (W.reidentify σ).ConsumingAlong (σ.carry R) (t + 1) (σ.new (t + 1) f₂)) := by
  have hRen₁ : W.RenewingAlong R (t + 1) f₁ := hRen.branch hG hR1 hF1
  have hRen₂ : W.RenewingAlong R (t + 1) f₂ := hRen.branch hG hR2 hF2
  have hCon₁ : W.ConsumingAlong R (t + 1) f₁ := hConM.merged hF1 hM1 hM
  have hCon₂ : W.ConsumingAlong R (t + 1) f₂ := hConM.merged hF2 hM2 hM
  have hReR1 := (Becoming.Web.renewingAlong_reidentify (W := W) (R := R) σ
    (t := t + 1) (x := σ.new (t + 1) f₁)).mpr
    (Eq.subst (motive := fun z => W.RenewingAlong R (t + 1) z) (σ.old_new (t + 1) f₁).symm hRen₁)
  have hReR2 := (Becoming.Web.renewingAlong_reidentify (W := W) (R := R) σ
    (t := t + 1) (x := σ.new (t + 1) f₂)).mpr
    (Eq.subst (motive := fun z => W.RenewingAlong R (t + 1) z) (σ.old_new (t + 1) f₂).symm hRen₂)
  have hReC1 := (Becoming.Web.consumingAlong_reidentify (W := W) (R := R) σ
    (t := t + 1) (x := σ.new (t + 1) f₁)).mpr
    (Eq.subst (motive := fun z => W.ConsumingAlong R (t + 1) z) (σ.old_new (t + 1) f₁).symm hCon₁)
  have hReC2 := (Becoming.Web.consumingAlong_reidentify (W := W) (R := R) σ
    (t := t + 1) (x := σ.new (t + 1) f₂)).mpr
    (Eq.subst (motive := fun z => W.ConsumingAlong R (t + 1) z) (σ.old_new (t + 1) f₂).symm hCon₂)
  exact ⟨⟨hReR1, hReR2⟩, ⟨hReC1, hReC2⟩⟩

/-- **Role-Wholes Close Loops in Time (`Becoming.WhatLasts.wholes_loops_in_time`):**
Under feeding closure, balance, and bounded drawdown across window `w`, any grouping `q : F → D` of
members into role-wholes `wholes` closes loops of role-wholes in time within every `wholes.length * w`
window. -/
theorem role_wholes_close_loops_in_time {F C D : Type}
    {L : Becoming.Flow F C} {W : Becoming.Web F C} {members : List F}
    {T N w : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (keeps : ∀ f ∈ members, ∀ k, k + w ≤ N →
      W.level (T + k) (need f) < W.level (T + k + w) (need f) + w)
    (q : F → D) {wholes : List D}
    (into : ∀ f, f ∈ members → q f ∈ wholes)
    (onto : ∀ d, d ∈ wholes → ∃ f, f ∈ members ∧ q f = d) :
    ∀ d ∈ wholes, ∀ t, T + wholes.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ wholes ∧ t ≤ s + wholes.length * w ∧ s' ≤ t ∧
        Becoming.WhatLasts.WholeLoopInTime L W members q e s s' ∧
          Becoming.«所闭» (Becoming.WhatLasts.WholesFeedBefore L W members q) (e, s') (d, t) :=
  Becoming.WhatLasts.wholes_loops_in_time need closed balances consumes keeps q into onto

/-- **Whole-Role Recurrence Without Member Loop (`WholeLoopInTime.lift` & `two_wholes_loop_without_member_loop`):**
When a role grouping `q` keeps distinct members apart, every loop of role-wholes lifts to a loop of
individual members (`WholeLoopInTime.lift`); when distinct members share a role-whole, two wholes
can close a loop in time with zero member loops (`two_wholes_loop_without_member_loop`). -/
theorem whole_role_recurrence_without_member_loop :
    (∀ {F C D : Type} {L : Becoming.Flow F C} {W : Becoming.Web F C} {members : List F}
      (q : F → D),
      (∀ f g, f ∈ members → g ∈ members → q f = q g → f = g) →
      ∀ {f : F}, f ∈ members → ∀ {s s' : Nat},
        Becoming.WhatLasts.WholeLoopInTime L W members q (q f) s s' →
        Becoming.WhatLasts.LoopInTime L W members f s s') ∧
    (Becoming.«及»
      (fun a b : Bool × Nat => a.1 ≠ b.1 ∧
        Becoming.WhatLasts.WholesFeedBefore Becoming.WhatLasts.TwoWholes.flow
          Becoming.WhatLasts.TwoWholes.web Becoming.WhatLasts.TwoWholes.all
          Becoming.WhatLasts.TwoWholes.whole a b)
      (true, 0) (true, 2) ∧
     ¬ ∃ g s s',
       Becoming.WhatLasts.LoopInTime Becoming.WhatLasts.TwoWholes.flow
         Becoming.WhatLasts.TwoWholes.web Becoming.WhatLasts.TwoWholes.all g s s') := by
  have hLift : ∀ {F C D : Type} {L : Becoming.Flow F C} {W : Becoming.Web F C}
      {members : List F} (q : F → D),
      (∀ f g, f ∈ members → g ∈ members → q f = q g → f = g) →
      ∀ {f : F}, f ∈ members → ∀ {s s' : Nat},
        Becoming.WhatLasts.WholeLoopInTime L W members q (q f) s s' →
        Becoming.WhatLasts.LoopInTime L W members f s s' :=
    fun {_ _ _ _ _ _} q apart {_} mem {_ _} loop =>
      Becoming.WhatLasts.WholeLoopInTime.lift q apart mem loop
  have hGap := Becoming.WhatLasts.two_wholes_loop_without_member_loop
  exact ⟨hLift, hGap⟩

end StructuralRecurrence
