import DaoliGrammar.Semantics

/-!
# DaoliGrammar.ClassicalClosure — Formal Closure of `06-CLASSICAL-TEXTS.md ## 未决` (Track CLF1)

Pure `Init`-only, strictly `0`-axiom (`[]`), zero-`sorry` formalization folded into
`DaoliGrammar` (`Becoming.Kernel.*` + `CognitiveGrammar`):
1. **Huayan Six Aspects (`华严六相`: 总/别/同/异/成/坏) & Round-2 Conditional/Countermodel Splits:**
   Two-grain relational duality over `(R, E_coarse, E_fine)`, conditional Huayan laws (`同依于异`,
   `成依于坏`, part-necessity `去椽无舍`), Madhyamaka/Yogacara conditional splits (`定性→不灭`,
   `常法无生用`, `不生→不灭` countermodel, mutual ring vs acyclicity).
2. **Optional Simultaneity (`同在`, `CoPresent`) & Gap-Bridged Continuation (`空缺后再现`, L659):**
   Padoa independence of `CoPresent` from `(R, E)`; Madhyamaka Second Horn (`若至若失`:
   causal simultaneity + strict non-coexistence collapses `R`, while dropping `CoPresent` yields
   a concrete `因灭而续` witness); Yogacara `GapContinued R E M x z` witness and proof that
   bare `E`-reappearance without mediating carrier `M` cannot separate `续` from independent `新生`.
3. **`文理生生` G1 Decidable Query Equivalence (L666):**
   Finite query AST `G1Query` (`AtomRel`, `AtomClass`, `And`, `Or`, `Not`, `StepEx`, `StepAll`,
   `BoundedReach`), executable `Bool` evaluator `G1Query.eval`, `Prop` semantics `G1Query.Holds`,
   exact equivalence `clf1_g1_eval_iff_holds`, decidability, and concrete witnesses.
4. **Stance-Dependent Closure-Hierarchy Ranking & Finite Constructive Hall Split (L660):**
   `0`-axiom countermodel proving minimal closure-hierarchy ranking inverts across stances, plus
   full constructive bidirectional Hall-type criterion (`clf1_hall_criterion_iff`) and concrete
   obstruction / augmented split witnesses.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace DaoliGrammar.ClassicalClosure

open CognitiveSubstrate
open CognitiveGrammar (Rel ClassRel contRel domProjSem memNat)

universe u

/-! ## Shared `0`-Axiom `Bool` / `Nat` / `List Nat` Helpers -/

theorem clf1_bool_and_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false =>
    constructor
    · intro h
      exact Bool.noConfusion h
    · intro h
      exact Bool.noConfusion h.1
  | true =>
    cases b with
    | false =>
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro h
        exact Bool.noConfusion h.2
    | true =>
      constructor
      · intro _
        exact ⟨rfl, rfl⟩
      · intro _
        rfl

theorem clf1_bool_or_iff (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a with
  | true =>
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      rfl
  | false =>
    cases b with
    | true =>
      constructor
      · intro _
        exact Or.inr rfl
      · intro _
        rfl
    | false =>
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro h
        cases h with
        | inl h1 => exact Bool.noConfusion h1
        | inr h2 => exact Bool.noConfusion h2

theorem clf1_bool_not_iff (a : Bool) : (!a) = true ↔ ¬ (a = true) := by
  cases a with
  | false =>
    constructor
    · intro _ h
      exact Bool.noConfusion h
    · intro _
      rfl
  | true =>
    constructor
    · intro h _
      exact Bool.noConfusion h
    · intro h
      exact absurd rfl h

theorem clf1_nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  cases h : natLe a b with
  | true => exact Or.inl ((natLe_true_iff_le a b).mp h)
  | false => exact Or.inr (natLe_false_le a b h)

theorem clf1_memNat_iff (x : Nat) : ∀ xs : List Nat, memNat x xs = true ↔ x ∈ xs
  | [] =>
    ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | y :: ys => by
    change (match natEq x y with | true => true | false => memNat x ys) = true ↔ x ∈ y :: ys
    cases hy : natEq x y with
    | true =>
      have hEq : x = y := (natEq_true_iff x y).mp hy
      exact Iff.intro (fun _ => hEq ▸ List.Mem.head ys) (fun _ => rfl)
    | false =>
      have hNe : x ≠ y := natEq_false_iff.mp hy
      have ih := clf1_memNat_iff x ys
      exact Iff.intro (fun h => List.Mem.tail y (ih.mp h)) (fun h =>
        match Becoming.mem_cons_cases h with
        | .inl hEq => absurd hEq hNe
        | .inr hMem => ih.mpr hMem)

theorem clf1_memNat_false_iff (x : Nat) (xs : List Nat) :
    memNat x xs = false ↔ ¬ (x ∈ xs) := by
  cases h : memNat x xs with
  | false =>
    constructor
    · intro _ hm
      exact Bool.noConfusion (h.symm.trans ((clf1_memNat_iff x xs).mpr hm))
    · intro _
      rfl
  | true =>
    constructor
    · intro hf
      exact Bool.noConfusion hf
    · intro hNot
      exact absurd ((clf1_memNat_iff x xs).mp h) hNot

def anyNat (f : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => f x || anyNat f xs

def allNat (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => f x && allNat f xs

theorem clf1_anyNat_iff (f : Nat → Bool) :
    ∀ xs : List Nat, anyNat f xs = true ↔ ∃ x, x ∈ xs ∧ f x = true
  | [] => Iff.intro (fun h => Bool.noConfusion h) (fun h => match h with | ⟨_, hm, _⟩ => nomatch hm)
  | x :: xs => by
    unfold anyNat
    have ih := clf1_anyNat_iff f xs
    constructor
    · intro h
      cases (clf1_bool_or_iff (f x) (anyNat f xs)).mp h with
      | inl hx => exact ⟨x, List.Mem.head xs, hx⟩
      | inr hxs =>
        match ih.mp hxs with
        | ⟨y, hy, hfy⟩ => exact ⟨y, List.Mem.tail x hy, hfy⟩
    · intro ⟨y, hy, hfy⟩
      apply (clf1_bool_or_iff (f x) (anyNat f xs)).mpr
      cases Becoming.mem_cons_cases hy with
      | inl hEq => exact Or.inl (hEq ▸ hfy)
      | inr hMem => exact Or.inr (ih.mpr ⟨y, hMem, hfy⟩)

theorem clf1_allNat_iff (f : Nat → Bool) :
    ∀ xs : List Nat, allNat f xs = true ↔ ∀ x, x ∈ xs → f x = true
  | [] => Iff.intro (fun _ _ hm => nomatch hm) (fun _ => rfl)
  | x :: xs => by
    unfold allNat
    have ih := clf1_allNat_iff f xs
    constructor
    · intro h y hy
      have hPair := (clf1_bool_and_iff (f x) (allNat f xs)).mp h
      cases Becoming.mem_cons_cases hy with
      | inl hEq => exact hEq ▸ hPair.1
      | inr hMem => exact ih.mp hPair.2 y hMem
    · intro h
      exact (clf1_bool_and_iff (f x) (allNat f xs)).mpr
        ⟨h x (List.Mem.head xs), ih.mpr fun y hy => h y (List.Mem.tail x hy)⟩

def filterNat (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match p x with
    | true => x :: filterNat p xs
    | false => filterNat p xs

theorem clf1_mem_filterNat (p : Nat → Bool) (x : Nat) :
    ∀ xs : List Nat, x ∈ filterNat p xs ↔ x ∈ xs ∧ p x = true
  | [] => Iff.intro (fun hm => nomatch hm) (fun h => nomatch h.1)
  | y :: ys => by
    unfold filterNat
    have ih := clf1_mem_filterNat p x ys
    cases hp : p y with
    | true =>
      constructor
      · intro hm
        cases Becoming.mem_cons_cases hm with
        | inl hEq => exact ⟨hEq ▸ List.Mem.head ys, hEq ▸ hp⟩
        | inr hRest =>
          have r := ih.mp hRest
          exact ⟨List.Mem.tail y r.1, r.2⟩
      · intro ⟨hm, hpx⟩
        cases Becoming.mem_cons_cases hm with
        | inl hEq => exact hEq ▸ List.Mem.head (filterNat p ys)
        | inr hRest => exact List.Mem.tail y (ih.mpr ⟨hRest, hpx⟩)
    | false =>
      constructor
      · intro hm
        have r := ih.mp hm
        exact ⟨List.Mem.tail y r.1, r.2⟩
      · intro ⟨hm, hpx⟩
        cases Becoming.mem_cons_cases hm with
        | inl hEq => exact absurd (hEq ▸ hpx) (fun h => Bool.noConfusion (hp.symm.trans h))
        | inr hRest => exact ih.mpr ⟨hRest, hpx⟩

theorem clf1_distinct_filterNat (p : Nat → Bool) :
    ∀ {xs : List Nat}, Becoming.Distinct xs → Becoming.Distinct (filterNat p xs)
  | [], _ => trivial
  | y :: ys, ⟨hFresh, hDist⟩ => by
    unfold filterNat
    cases p y with
    | true =>
      refine ⟨fun hm => hFresh ((clf1_mem_filterNat p y ys).mp hm).1,
              clf1_distinct_filterNat p hDist⟩
    | false =>
      exact clf1_distinct_filterNat p hDist

theorem clf1_filterNat_length_le (p : Nat → Bool) :
    ∀ xs : List Nat, (filterNat p xs).length ≤ xs.length
  | [] => Nat.zero_le 0
  | y :: ys => by
    unfold filterNat
    have ih := clf1_filterNat_length_le p ys
    cases p y with
    | true => exact Nat.succ_le_succ ih
    | false => exact Nat.le_trans ih (Nat.le_succ ys.length)

theorem clf1_filterNat_length_lt_of_witness (p : Nat → Bool) {x : Nat} :
    ∀ {xs : List Nat}, x ∈ xs → p x = false → (filterNat p xs).length < xs.length
  | [], hm, _ => nomatch hm
  | y :: ys, hm, hpx => by
    unfold filterNat
    cases Becoming.mem_cons_cases hm with
    | inl hEq =>
      have hpy : p y = false := hEq ▸ hpx
      cases hpy' : p y with
      | true => exact absurd (hpy'.symm.trans hpy) (fun h => Bool.noConfusion h)
      | false => exact Nat.lt_of_le_of_lt (clf1_filterNat_length_le p ys) (Nat.lt_succ_self ys.length)
    | inr hRest =>
      have ih := clf1_filterNat_length_lt_of_witness p hRest hpx
      cases p y with
      | true => exact Nat.succ_lt_succ ih
      | false => exact Nat.lt_trans ih (Nat.lt_succ_self ys.length)

theorem clf1_filterNat_congr {p q : Nat → Bool} :
    ∀ {xs : List Nat}, (∀ x, x ∈ xs → p x = q x) → filterNat p xs = filterNat q xs
  | [], _ => rfl
  | y :: ys, h => by
    unfold filterNat
    have hy : p y = q y := h y (List.Mem.head ys)
    have ih := clf1_filterNat_congr (p := p) (q := q) (xs := ys) fun z hz => h z (List.Mem.tail y hz)
    cases hpy : p y with
    | true =>
      have hqy : q y = true := hy.symm.trans hpy
      rw [hqy, ih]
    | false =>
      have hqy : q y = false := hy.symm.trans hpy
      rw [hqy, ih]

theorem clf1_subset_length_le {xs ys : List Nat}
    (hDx : Becoming.Distinct xs) (hSub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length :=
  Becoming.length_le_of_matched (S := fun a b => a = b) hDx
    (fun a ha => ⟨a, hSub a ha, rfl⟩)
    (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)

theorem clf1_distinct_set_length_eq {xs ys : List Nat}
    (hDx : Becoming.Distinct xs) (hDy : Becoming.Distinct ys)
    (hEq : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm
    (clf1_subset_length_le hDx fun x hx => (hEq x).mp hx)
    (clf1_subset_length_le hDy fun x hx => (hEq x).mpr hx)

/-! ## Part A: Huayan Six Aspects (`华严六相`) & Round-2 Conditional / Countermodel Splits -/

/-- Two-grain relational context `(R, E_coarse, E_fine)` underlying Huayan Six Aspects and
Madhyamaka/Yogacara non-one/non-different readings. -/
structure TwoGrainContext (α : Type u) where
  rel : Rel α
  coarse : ClassRel α
  fine : ClassRel α

/-- Synchronic Huayan Six Aspects (`总/同/成` at `coarse` vs `别/异/坏` at `fine`):
the parts unite in `coarse` while each retains its distinct aspect under `¬ fine`. -/
def huayanSixAspectsSynchronic {α : Type u} (ctx : TwoGrainContext α) (x y : α) : Prop :=
  ctx.coarse.rel x y ∧ ¬ ctx.fine.rel x y

/-- Diachronic Huayan co-formation along `rel`: `x` conditions `y` (`rel x y`), united under
`coarse` (`总/同/成`) and separated under `fine` (`别/异/坏`). -/
def huayanSixAspectsDynamic {α : Type u} (ctx : TwoGrainContext α) (x y : α) : Prop :=
  ctx.rel x y ∧ ctx.coarse.rel x y ∧ ¬ ctx.fine.rel x y

/-- Explicit Huayan conditional premise (`秖由異故，所以同耳` `WJZ-P1-093`):
any distinct elements united in `coarse` must remain differentiated under `fine`. -/
def CoarseDependsOnFineSep {α : Type u} (ctx : TwoGrainContext α) : Prop :=
  ∀ x y, ctx.coarse.rel x y → x ≠ y → ¬ ctx.fine.rel x y

/-- Explicit Huayan part-whole necessity (`去却椽即無舍` `WJZ-P1-058`, `WJZ-P1-038`):
every required part in `parts` must be active for the whole to form. -/
def WholeFormed {α : Type u} (parts : List α) (active : α → Prop) : Prop :=
  ∀ p, p ∈ parts → active p

/-- **Huayan Six-Aspect Compatibility (`clf1_huayan_six_aspects_compatible`):**
In any two-grain context, dynamic co-formation yields coarse continuation, synchronic six-aspect
duality (`成坏`), and absence of fine-grain continuation simultaneously, plus a concrete `Bool` witness. -/
theorem clf1_huayan_six_aspects_compatible :
    (∀ {α : Type u} (ctx : TwoGrainContext α) (x y : α),
      huayanSixAspectsDynamic ctx x y →
      contRel ctx.rel ctx.coarse x y ∧
      huayanSixAspectsSynchronic ctx x y ∧
      ¬ contRel ctx.rel ctx.fine x y) ∧
    (∃ (ctx : TwoGrainContext Bool),
      huayanSixAspectsDynamic ctx false true ∧ ctx.coarse.rel false false ∧ ctx.fine.rel false false) := by
  constructor
  · intro α ctx x y ⟨hR, hC, hNF⟩
    exact ⟨⟨hR, hC⟩, ⟨hC, hNF⟩, fun ⟨_, hF⟩ => hNF hF⟩
  · let ctx : TwoGrainContext Bool :=
      { rel := fun a b => a = false ∧ b = true
        coarse :=
          { rel := fun _ _ => True
            refl := fun _ => trivial
            symm := fun _ => trivial
            trans := fun _ _ => trivial }
        fine :=
          { rel := fun a b => a = b
            refl := fun _ => rfl
            symm := fun h => h.symm
            trans := fun h1 h2 => h1.trans h2 } }
    exact ⟨ctx, ⟨⟨rfl, rfl⟩, trivial, fun h => Bool.noConfusion h⟩, trivial, rfl⟩

/-- **Unconditional Countermodel (`clf1_huayan_tong_not_necessarily_yi`):**
Without `CoarseDependsOnFineSep`, coarse unity (`同`/`总`) does NOT imply fine separation (`异`/`别`):
a `Bool` context with `coarse = fine = 一` satisfies both `coarse false true` and `fine false true`. -/
theorem clf1_huayan_tong_not_necessarily_yi :
    ∃ (ctx : TwoGrainContext Bool),
      ctx.coarse.rel false true ∧ ctx.fine.rel false true ∧ ¬ huayanSixAspectsSynchronic ctx false true := by
  let oneCls : ClassRel Bool :=
    { rel := fun _ _ => True
      refl := fun _ => trivial
      symm := fun _ => trivial
      trans := fun _ _ => trivial }
  let ctx : TwoGrainContext Bool := { rel := fun _ _ => True, coarse := oneCls, fine := oneCls }
  exact ⟨ctx, trivial, trivial, fun ⟨_, hNF⟩ => hNF trivial⟩

/-- **Conditional Huayan Law (`clf1_huayan_tong_of_yi_conditional`):**
Under `CoarseDependsOnFineSep` (`WJZ-P1-093`), coarse unity of distinct parts implies fine
separation and synchronic Six Aspects (`成坏`). -/
theorem clf1_huayan_tong_of_yi_conditional {α : Type u} (ctx : TwoGrainContext α)
    (hPrem : CoarseDependsOnFineSep ctx) {x y : α} (hNe : x ≠ y) (hCoarse : ctx.coarse.rel x y) :
    huayanSixAspectsSynchronic ctx x y :=
  ⟨hCoarse, hPrem x y hCoarse hNe⟩

/-- **Huayan Part-Removal Refutation (`去却椽即無舍`, `WJZ-P1-058`):**
Removing a single required rafter `p` falsifies `WholeFormed`. -/
theorem clf1_huayan_remove_rafter_breaks_whole {α : Type u} (parts : List α) (active : α → Prop)
    {p : α} (hp : p ∈ parts) (hGone : ¬ active p) : ¬ WholeFormed parts active :=
  fun hWhole => hGone (hWhole p hp)

/-- **Two-Grain Persistence After Part Loss (`但是破舍，無好舍也`, `WJZ-P1-053`):**
Removing one rafter breaks the fine `goodHouse` condition while coarse `brokenHouse` persists along `R`. -/
theorem clf1_huayan_broken_house_persists_coarse :
    ∃ (R : Rel Bool) (goodPart brokenHouse : Bool → Prop),
      let parts := [false, true]
      R false true ∧ ¬ WholeFormed parts goodPart ∧ (brokenHouse false ∧ brokenHouse true) := by
  refine ⟨fun a b => a = false ∧ b = true, fun b => b = false, fun _ => True, ?_⟩
  refine ⟨⟨rfl, rfl⟩, ?_, ⟨trivial, trivial⟩⟩
  intro hWhole
  exact Bool.noConfusion (hWhole true (List.Mem.tail false (List.Mem.head [])))

/-- Constancy of class `E` under transition relation `R` (`有常`). -/
def ClassConstant {α : Type u} (R E : Rel α) : Prop :=
  ∀ x y z, R x z → E x y → ∃ w, R y w ∧ E z w

theorem clf1_contRel_step_succ {α : Type u} {R : Rel α} {E : ClassRel α}
    (hConst : ClassConstant R E.rel) {u v : α} (h : contRel R E u v) :
    ∃ w, contRel R E v w := by
  match hConst u v v h.1 h.2 with
  | ⟨w, hRvw, hEvw⟩ => exact ⟨w, hRvw, hEvw⟩

theorem clf1_reach_succ {α : Type u} {R : Rel α} {E : ClassRel α}
    (hConst : ClassConstant R E.rel) :
    ∀ {x y : α}, Becoming.Kernel.FiniteCounting.Reach (contRel R E) x y → ∃ s, contRel R E y s
  | _, _, .one hxy => clf1_contRel_step_succ hConst hxy
  | _, _, .more _ hRest => clf1_reach_succ hConst hRest

/-- **Madhyamaka Constant-Nature Implies Non-Cessation (`ZL-24-181`, `G16`):**
If `E` is constant under `R` (`有常`) and `x` has a predecessor under `contRel R E`, then every
reachable state along `contRel R E` has a successor (`不灭`). -/
theorem clf1_madhyamaka_constancy_no_cessation {α : Type u} {R : Rel α} {E : ClassRel α}
    (hConst : ClassConstant R E.rel) {x : α} (hx : ∃ p, contRel R E p x) :
    (∃ s, contRel R E x s) ∧
    (∀ y, Becoming.Kernel.FiniteCounting.Reach (contRel R E) x y → ∃ s, contRel R E y s) :=
  ⟨match hx with | ⟨_, hp⟩ => clf1_contRel_step_succ hConst hp,
   fun _ hy => clf1_reach_succ hConst hy⟩

/-- **Contrapositive (`ZL-24-185` / `G16`):**
Any observed cessation along a continuation reach refutes `ClassConstant R E.rel`. -/
theorem clf1_madhyamaka_observed_cessation_refutes_constancy {α : Type u} {R : Rel α} {E : ClassRel α}
    {x y : α} (hReach : Becoming.Kernel.FiniteCounting.Reach (contRel R E) x y)
    (hCease : ¬ ∃ s, contRel R E y s) : ¬ ClassConstant R E.rel :=
  fun hConst => hCease (clf1_reach_succ hConst hReach)

/-- **Madhyamaka Unborn-Does-Not-Entail-NonCeasing Countermodel (`ZL-17-116`):**
Unconditionally, having no predecessor (`生`) does NOT imply endless continuation: on `Bool`
with `false → true`, `false` has no predecessor and `true` ceases (`亡`). -/
theorem clf1_madhyamaka_zl17_116_unborn_not_necessarily_endless :
    ∃ (R : Rel Bool) (E : ClassRel Bool),
      (¬ ∃ p, contRel R E p false) ∧
      contRel R E false true ∧
      (¬ ∃ s, contRel R E true s) := by
  let R : Rel Bool := fun a b => a = false ∧ b = true
  let E : ClassRel Bool :=
    { rel := fun _ _ => True
      refl := fun _ => trivial
      symm := fun _ => trivial
      trans := fun _ _ => trivial }
  refine ⟨R, E, ?_, ⟨⟨rfl, rfl⟩, trivial⟩, ?_⟩
  · intro ⟨_, ⟨_, hFalse⟩, _⟩
    exact Bool.noConfusion hFalse
  · intro ⟨_, ⟨hTrue, _⟩, _⟩
    exact Bool.noConfusion hTrue

/-- **Unchanging Self-Loop Countermodel (`CWS-P1-022` / `CWS-P3-015` / `ZL-17-120`):**
Unconditionally, a self-conditioning occurrence (`R () ()`) has active causal step `domProjSem R ()`
with zero alteration under `Eq`. -/
theorem clf1_unchanging_self_loop_countermodel :
    ∃ (R : Rel Unit), domProjSem R () ∧ (∀ x y, R x y → x = y) :=
  ⟨fun _ _ => True, ⟨(), trivial⟩, fun _ _ _ => rfl⟩

/-- **Conditional Yogacara/Madhyamaka Production Law (`CWS-P3-015`):**
Under explicit no-self-conditioning (`∀ z, ¬ R z z`), any active causal step `R x y` requires
fine-grain change (`x ≠ y`). -/
theorem clf1_yogacara_productive_requires_change_conditional {α : Type u} {R : Rel α}
    (hIrr : ∀ z, ¬ R z z) {x : α} (hAct : domProjSem R x) :
    ∃ y, R x y ∧ x ≠ y :=
  match hAct with
  | ⟨y, hRxy⟩ => ⟨y, hRxy, fun hEq => hIrr x (hEq ▸ hRxy)⟩

/-- **Mutual Simultaneous Ring vs. Acyclicity (`CWS-P3-076` / `CWS-P6+P7+P8-052` vs `ZL-07-066`):**
Unconditionally, a 2-node cycle satisfies mutual dependence and endless continuation; under explicit
acyclicity (`∀ x, ¬ Reach R x x`), no mutual conditioning (`R x y ∧ R y x`) can occur. -/
theorem clf1_yogacara_mutual_ring_vs_acyclic :
    (∃ (R : Rel Bool),
      R false true ∧ R true false ∧ ∀ x, ∃ y, R x y) ∧
    (∀ {α : Type u} (R : Rel α),
      (∀ x, ¬ Becoming.Kernel.FiniteCounting.Reach R x x) →
      ∀ x y, ¬ (R x y ∧ R y x)) := by
  refine ⟨⟨fun a b => a != b, rfl, rfl, fun x => by cases x with | false => exact ⟨true, rfl⟩ | true => exact ⟨false, rfl⟩⟩, ?_⟩
  intro α R hAcyc x y ⟨hxy, hyx⟩
  exact hAcyc x (.more hxy (.one hyx))

/-! ## Part B: Optional Simultaneity (`同在`, `CoPresent`) & Gap-Bridged Continuation (`空缺后再现`) -/

/-- Causal simultaneity premise (`若至` / `隨所因處有法成`): condition `x` must be co-present when `y` arises. -/
def CausalSimultaneity {α : Type u} (R CoPresent : Rel α) : Prop :=
  ∀ x y, R x y → CoPresent x y

/-- Strict non-coexistence premise (`因滅` / `若失`): condition `x` has ceased and is not co-present with `y`. -/
def StrictNonCoexistence {α : Type u} (R CoPresent : Rel α) : Prop :=
  ∀ x y, R x y → ¬ CoPresent x y

/-- **Padoa Independence of `CoPresent` from `(R, E)` (`06-CLASSICAL-TEXTS.md` L659):**
Two models share the exact same `(R, E)` on `Bool`, yet take opposite truth values on `CoPresent`,
so NO relation operator `F R E` can define `CoPresent`. -/
theorem clf1_copresent_padoa_independent :
    ∃ (R E cp₁ cp₂ : Rel Bool),
      cp₁ false true ∧ ¬ cp₂ false true ∧
      (∀ F : Rel Bool → Rel Bool → Rel Bool,
        ¬ ((∀ x y, cp₁ x y ↔ F R E x y) ∧ (∀ x y, cp₂ x y ↔ F R E x y))) := by
  let R : Rel Bool := fun a b => a = false ∧ b = true
  let E : Rel Bool := fun _ _ => True
  let cp₁ : Rel Bool := fun _ _ => True
  let cp₂ : Rel Bool := fun _ _ => False
  refine ⟨R, E, cp₁, cp₂, trivial, fun h => h, ?_⟩
  intro F ⟨h1, h2⟩
  exact (h2 false true).mpr ((h1 false true).mp trivial)

/-- **Madhyamaka Second Horn (`若至若失`, `ZL-21-088..092`):**
Combining causal simultaneity (`CausalSimultaneity R CoPresent`) with strict non-coexistence
(`StrictNonCoexistence R CoPresent`) forces `R` to be empty. -/
theorem clf1_madhyamaka_second_horn_empty {α : Type u} {R CoPresent : Rel α}
    (hSim : CausalSimultaneity R CoPresent) (hNon : StrictNonCoexistence R CoPresent) :
    ∀ x y, ¬ R x y :=
  fun x y hR => hNon x y hR (hSim x y hR)

/-- **Resolution by Dropping `CoPresent` (`因灭而续`, L659 & `ZL-21-120`):**
Dropping `CausalSimultaneity` admits a concrete `Bool` witness where `StrictNonCoexistence` holds,
`false` ceases under identity (`Eq`), `true` arises under identity (`Eq`), and `false` continues
to `true` under coarse class `E`. -/
theorem clf1_yin_mie_er_xu_without_copresent :
    ∃ (R CoPresent : Rel Bool) (E : ClassRel Bool),
      StrictNonCoexistence R CoPresent ∧
      (¬ ∃ y, R false y ∧ false = y) ∧
      (¬ ∃ x, R x true ∧ x = true) ∧
      contRel R E false true := by
  let R : Rel Bool := fun a b => a = false ∧ b = true
  let CoPresent : Rel Bool := fun _ _ => False
  let E : ClassRel Bool :=
    { rel := fun _ _ => True
      refl := fun _ => trivial
      symm := fun _ => trivial
      trans := fun _ _ => trivial }
  refine ⟨R, CoPresent, E, fun _ _ _ h => h, ?_, ?_, ⟨⟨rfl, rfl⟩, trivial⟩⟩
  · intro ⟨y, ⟨_, hyt⟩, hfy⟩
    exact Bool.noConfusion (hyt.symm.trans hfy.symm)
  · intro ⟨x, ⟨hxf, _⟩, hxt⟩
    exact Bool.noConfusion (hxf.symm.trans hxt)

/-- Bare reappearance across a direct-edge gap (`¬ R x z ∧ E x z`) without a mediating carrier. -/
def BareGapReappear {α : Type u} (R E : Rel α) (x z : α) : Prop :=
  ¬ R x z ∧ E x z

/-- Yogacara gap-bridged continuation (`空缺后再现`, `CWS-P4-059`):
no direct link `R x z`, coarse class likeness `E x z`, AND an explicit mediating carrier `m`
satisfying `R x m ∧ M m z` (e.g., latent seed chain in `M`). -/
def GapContinued {α : Type u} (R E M : Rel α) (x z : α) : Prop :=
  ¬ R x z ∧ E x z ∧ (∃ m, R x m ∧ M m z)

/-- **Yogacara Gap-Bridged Continuation Witness (`clf1_yogacara_gap_bridged_witness`):**
On `Nat`, `0` conditions latent carrier `1`, `1` manifests `2` via `M`, with `¬ R 0 2` and `E 0 2`. -/
theorem clf1_yogacara_gap_bridged_witness :
    ∃ (R E M : Rel Nat), GapContinued R E M 0 2 ∧ BareGapReappear R E 0 2 := by
  let R : Rel Nat := fun a b => a = 0 ∧ b = 1
  let E : Rel Nat := fun _ _ => True
  let M : Rel Nat := fun a b => a = 1 ∧ b = 2
  refine ⟨R, E, M, ⟨?_, trivial, ⟨1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩, ⟨?_, trivial⟩⟩
  · intro ⟨_, h12⟩
    exact Nat.noConfusion (Nat.succ.inj h12)
  · intro ⟨_, h12⟩
    exact Nat.noConfusion (Nat.succ.inj h12)

/-- **Bare `E`-Reappearance Cannot Separate `续` from `新生` (`clf1_bare_reappearance_cannot_separate_xu_from_xinsheng`):**
Two `Nat` systems have identical `(E, R 0 2)` (`¬ R₁ 0 2`, `¬ R₂ 0 2`, `E 0 2`), yet system 1 is
gap-continued (`GapContinued R₁ E M₁ 0 2`) while system 2 is independent new arising (`¬ GapContinued R₂ E M₂ 0 2`);
hence NO predicate reading only `(E, direct R 0 2)` separates `续` from `新生`. -/
theorem clf1_bare_reappearance_cannot_separate_xu_from_xinsheng :
    ∃ (r₁B r₂B eB : Nat → Nat → Bool) (M₁ M₂ : Rel Nat),
      let R₁ : Rel Nat := fun a b => r₁B a b = true
      let R₂ : Rel Nat := fun a b => r₂B a b = true
      let E : Rel Nat := fun a b => eB a b = true
      r₁B 0 2 = r₂B 0 2 ∧
      GapContinued R₁ E M₁ 0 2 ∧
      BareGapReappear R₂ E 0 2 ∧
      ¬ GapContinued R₂ E M₂ 0 2 ∧
      (∀ (Judge : Bool → Bool → Prop),
        ¬ (Judge (eB 0 2) (r₁B 0 2) ∧ ¬ Judge (eB 0 2) (r₂B 0 2))) := by
  let r₁B : Nat → Nat → Bool := fun a b => natEq a 0 && natEq b 1
  let r₂B : Nat → Nat → Bool := fun _ _ => false
  let eB : Nat → Nat → Bool := fun _ _ => true
  let M₁ : Rel Nat := fun a b => a = 1 ∧ b = 2
  let M₂ : Rel Nat := fun _ _ => False
  have hNot1 : ¬ (r₁B 0 2 = true) := fun h => Bool.noConfusion h
  have hNot2 : ¬ (r₂B 0 2 = true) := fun h => Bool.noConfusion h
  refine ⟨r₁B, r₂B, eB, M₁, M₂, rfl,
    ⟨hNot1, rfl, ⟨1, rfl, ⟨rfl, rfl⟩⟩⟩, ⟨hNot2, rfl⟩,
    fun ⟨_, _, ⟨_, h, _⟩⟩ => Bool.noConfusion h, ?_⟩
  intro Judge ⟨hJ1, hJ2⟩
  exact hJ2 hJ1

/-! ## Part C: `文理生生` G1 Decidable Query Equivalence (`06-CLASSICAL-TEXTS.md` L666) -/

/-- Bounded finite transition/class system for `文理生生` G1 queries over `Nat` nodes. -/
structure G1Sys where
  nodes : List Nat
  relB : Nat → Nat → Nat → Bool
  classB : Nat → Nat → Nat → Bool

/-- Finite query AST (`G1Query`) covering atomic relations/classes, Boolean connectives,
one-step existential/universal modalities, and bounded reachability. -/
inductive G1Query where
  | AtomRel (rid : Nat) (target : Nat)
  | AtomClass (cid : Nat) (target : Nat)
  | And (lhs rhs : G1Query)
  | Or (lhs rhs : G1Query)
  | Not (body : G1Query)
  | StepEx (rid : Nat) (body : G1Query)
  | StepAll (rid : Nat) (body : G1Query)
  | BoundedReach (rid : Nat) (bound : Nat) (body : G1Query)

/-- Executable bounded reachability evaluator on `G1Sys`. -/
def evalBoundedReach (sys : G1Sys) (rid : Nat) (evalBody : Nat → Bool) : Nat → Nat → Bool
  | 0, x => evalBody x
  | k + 1, x =>
    evalBoundedReach sys rid evalBody k x ||
    anyNat (fun y => sys.relB rid x y && evalBoundedReach sys rid evalBody k y) sys.nodes

/-- Prop-level bounded reachability semantics matching `evalBoundedReach`. -/
def HoldsBoundedReach (sys : G1Sys) (rid : Nat) (P : Nat → Prop) : Nat → Nat → Prop
  | 0, x => P x
  | k + 1, x =>
    HoldsBoundedReach sys rid P k x ∨
    ∃ y, y ∈ sys.nodes ∧ sys.relB rid x y = true ∧ HoldsBoundedReach sys rid P k y

theorem clf1_evalBoundedReach_iff (sys : G1Sys) (rid : Nat)
    (evalBody : Nat → Bool) (P : Nat → Prop)
    (hBody : ∀ z, evalBody z = true ↔ P z) :
    ∀ (k : Nat) (x : Nat), evalBoundedReach sys rid evalBody k x = true ↔ HoldsBoundedReach sys rid P k x
  | 0, x => hBody x
  | k + 1, x => by
    unfold evalBoundedReach HoldsBoundedReach
    have ih := clf1_evalBoundedReach_iff sys rid evalBody P hBody k
    constructor
    · intro h
      cases (clf1_bool_or_iff _ _).mp h with
      | inl hNow => exact Or.inl ((ih x).mp hNow)
      | inr hStep =>
        apply Or.inr
        match (clf1_anyNat_iff _ sys.nodes).mp hStep with
        | ⟨y, hy, hPair⟩ =>
          have hAnd := (clf1_bool_and_iff _ _).mp hPair
          exact ⟨y, hy, hAnd.1, (ih y).mp hAnd.2⟩
    · intro h
      apply (clf1_bool_or_iff _ _).mpr
      cases h with
      | inl hNow => exact Or.inl ((ih x).mpr hNow)
      | inr hStep =>
        apply Or.inr
        apply (clf1_anyNat_iff _ sys.nodes).mpr
        match hStep with
        | ⟨y, hy, hRel, hHold⟩ =>
          exact ⟨y, hy, (clf1_bool_and_iff _ _).mpr ⟨hRel, (ih y).mpr hHold⟩⟩

/-- Executable `Bool` evaluator for `G1Query`. -/
def G1Query.eval (sys : G1Sys) : G1Query → Nat → Bool
  | .AtomRel rid target, x => sys.relB rid x target
  | .AtomClass cid target, x => sys.classB cid x target
  | .And lhs rhs, x => G1Query.eval sys lhs x && G1Query.eval sys rhs x
  | .Or lhs rhs, x => G1Query.eval sys lhs x || G1Query.eval sys rhs x
  | .Not body, x => !G1Query.eval sys body x
  | .StepEx rid body, x => anyNat (fun y => sys.relB rid x y && G1Query.eval sys body y) sys.nodes
  | .StepAll rid body, x => allNat (fun y => !(sys.relB rid x y) || G1Query.eval sys body y) sys.nodes
  | .BoundedReach rid bound body, x => evalBoundedReach sys rid (G1Query.eval sys body) bound x

/-- Declarative `Prop` semantics for `G1Query`. -/
def G1Query.Holds (sys : G1Sys) : G1Query → Nat → Prop
  | .AtomRel rid target, x => sys.relB rid x target = true
  | .AtomClass cid target, x => sys.classB cid x target = true
  | .And lhs rhs, x => G1Query.Holds sys lhs x ∧ G1Query.Holds sys rhs x
  | .Or lhs rhs, x => G1Query.Holds sys lhs x ∨ G1Query.Holds sys rhs x
  | .Not body, x => ¬ G1Query.Holds sys body x
  | .StepEx rid body, x => ∃ y, y ∈ sys.nodes ∧ sys.relB rid x y = true ∧ G1Query.Holds sys body y
  | .StepAll rid body, x => ∀ y, y ∈ sys.nodes → sys.relB rid x y = true → G1Query.Holds sys body y
  | .BoundedReach rid bound body, x => HoldsBoundedReach sys rid (G1Query.Holds sys body) bound x

/-- **Exact `文理生生` G1 Soundness & Completeness (`clf1_g1_eval_iff_holds`):**
For every `G1Sys`, query `q : G1Query`, and node `x : Nat`, executable evaluation matches `Holds`
with `0` axioms. -/
theorem clf1_g1_eval_iff_holds (sys : G1Sys) :
    ∀ (q : G1Query) (x : Nat), G1Query.eval sys q x = true ↔ G1Query.Holds sys q x
  | .AtomRel _ _, _ => Iff.rfl
  | .AtomClass _ _, _ => Iff.rfl
  | .And lhs rhs, x => by
    unfold G1Query.eval G1Query.Holds
    have ihl := clf1_g1_eval_iff_holds sys lhs x
    have ihr := clf1_g1_eval_iff_holds sys rhs x
    constructor
    · intro h
      have hAnd := (clf1_bool_and_iff _ _).mp h
      exact ⟨ihl.mp hAnd.1, ihr.mp hAnd.2⟩
    · intro ⟨hl, hr⟩
      exact (clf1_bool_and_iff _ _).mpr ⟨ihl.mpr hl, ihr.mpr hr⟩
  | .Or lhs rhs, x => by
    unfold G1Query.eval G1Query.Holds
    have ihl := clf1_g1_eval_iff_holds sys lhs x
    have ihr := clf1_g1_eval_iff_holds sys rhs x
    constructor
    · intro h
      cases (clf1_bool_or_iff _ _).mp h with
      | inl hl => exact Or.inl (ihl.mp hl)
      | inr hr => exact Or.inr (ihr.mp hr)
    · intro h
      apply (clf1_bool_or_iff _ _).mpr
      cases h with
      | inl hl => exact Or.inl (ihl.mpr hl)
      | inr hr => exact Or.inr (ihr.mpr hr)
  | .Not body, x => by
    unfold G1Query.eval G1Query.Holds
    have ih := clf1_g1_eval_iff_holds sys body x
    constructor
    · intro h hHold
      exact (clf1_bool_not_iff _).mp h (ih.mpr hHold)
    · intro hNot
      exact (clf1_bool_not_iff _).mpr (fun hTrue => hNot (ih.mp hTrue))
  | .StepEx rid body, x => by
    unfold G1Query.eval G1Query.Holds
    constructor
    · intro h
      match (clf1_anyNat_iff _ sys.nodes).mp h with
      | ⟨y, hy, hPair⟩ =>
        have hAnd := (clf1_bool_and_iff _ _).mp hPair
        exact ⟨y, hy, hAnd.1, (clf1_g1_eval_iff_holds sys body y).mp hAnd.2⟩
    · intro ⟨y, hy, hRel, hHold⟩
      apply (clf1_anyNat_iff _ sys.nodes).mpr
      exact ⟨y, hy, (clf1_bool_and_iff _ _).mpr ⟨hRel, (clf1_g1_eval_iff_holds sys body y).mpr hHold⟩⟩
  | .StepAll rid body, x => by
    unfold G1Query.eval G1Query.Holds
    constructor
    · intro h y hy hRel
      have hElem := (clf1_allNat_iff _ sys.nodes).mp h y hy
      cases (clf1_bool_or_iff _ _).mp hElem with
      | inl hNeg => exact absurd hRel ((clf1_bool_not_iff _).mp hNeg)
      | inr hBody => exact (clf1_g1_eval_iff_holds sys body y).mp hBody
    · intro h
      apply (clf1_allNat_iff _ sys.nodes).mpr
      intro y hy
      apply (clf1_bool_or_iff _ _).mpr
      cases hRel : sys.relB rid x y with
      | false => exact Or.inl ((clf1_bool_not_iff _).mpr (fun hT => Bool.noConfusion hT))
      | true => exact Or.inr ((clf1_g1_eval_iff_holds sys body y).mpr (h y hy hRel))
  | .BoundedReach rid bound body, x =>
    clf1_evalBoundedReach_iff sys rid (G1Query.eval sys body) (G1Query.Holds sys body)
      (fun z => clf1_g1_eval_iff_holds sys body z) bound x

/-- **Constructive Decidability of `G1Query.Holds` (`clf1_g1_holds_decidable`):**
Follows with `0` axioms directly from `clf1_g1_eval_iff_holds`. -/
theorem clf1_g1_holds_decidable (sys : G1Sys) (q : G1Query) (x : Nat) :
    G1Query.Holds sys q x ∨ ¬ G1Query.Holds sys q x := by
  cases h : G1Query.eval sys q x with
  | true => exact Or.inl ((clf1_g1_eval_iff_holds sys q x).mp h)
  | false =>
    exact Or.inr fun hHold =>
      Bool.noConfusion (h.symm.trans ((clf1_g1_eval_iff_holds sys q x).mpr hHold))

/-- Concrete `G1Sys` transition graph witnessing positive and negative `G1Query` evaluations. -/
def sampleG1Sys : G1Sys where
  nodes := [0, 1, 2]
  relB _ a b := (natEq a 0 && natEq b 1) || (natEq a 1 && natEq b 2)
  classB _ a b := natEq a b

theorem clf1_g1_concrete_witnesses :
    G1Query.Holds sampleG1Sys (.BoundedReach 0 2 (.AtomClass 0 2)) 0 ∧
    G1Query.Holds sampleG1Sys (.StepEx 0 (.AtomRel 0 2)) 0 ∧
    ¬ G1Query.Holds sampleG1Sys (.StepAll 0 (.AtomClass 0 2)) 0 ∧
    G1Query.Holds sampleG1Sys (.Not (.AtomRel 0 2)) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (clf1_g1_eval_iff_holds sampleG1Sys (.BoundedReach 0 2 (.AtomClass 0 2)) 0).mp rfl
  · exact (clf1_g1_eval_iff_holds sampleG1Sys (.StepEx 0 (.AtomRel 0 2)) 0).mp rfl
  · intro hAll
    have hBad : G1Query.eval sampleG1Sys (.StepAll 0 (.AtomClass 0 2)) 0 = true :=
      (clf1_g1_eval_iff_holds sampleG1Sys (.StepAll 0 (.AtomClass 0 2)) 0).mpr hAll
    exact Bool.noConfusion hBad
  · exact (clf1_g1_eval_iff_holds sampleG1Sys (.Not (.AtomRel 0 2)) 0).mp rfl

/-! ## Part D: Stance-Dependent Closure-Hierarchy Ranking & Finite Constructive Hall Split (L660) -/

/-- `k`-step closure layer generated from `center` along `dep`. -/
def InClosureLayer {α : Type u} (dep : Rel α) (center : α) : Nat → α → Prop
  | 0, x => x = center
  | k + 1, x => InClosureLayer dep center k x ∨ ∃ u, InClosureLayer dep center k u ∧ dep u x

theorem clf1_inClosureLayer_mono {α : Type u} {dep : Rel α} {center x : α} :
    ∀ {k m : Nat}, k ≤ m → InClosureLayer dep center k x → InClosureLayer dep center m x := by
  intro k m hkm hk
  induction hkm with
  | refl => exact hk
  | step _ ih => exact Or.inl ih

/-- Minimal closure-hierarchy priority from `center`: `a` enters some closure layer strictly
earlier than `b`. -/
def StrictlyPriorInHierarchy {α : Type u} (dep : Rel α) (center a b : α) : Prop :=
  ∃ k, InClosureLayer dep center k a ∧ ¬ InClosureLayer dep center k b

/-- Within any fixed stance `center`, `StrictlyPriorInHierarchy` is asymmetric. -/
theorem clf1_closure_hierarchy_asymm {α : Type u} (dep : Rel α) (center a b : α) :
    StrictlyPriorInHierarchy dep center a b → ¬ StrictlyPriorInHierarchy dep center b a := by
  intro ⟨k1, ha1, hnb1⟩ ⟨k2, hb2, hna2⟩
  cases clf1_nat_le_total k1 k2 with
  | inl h12 => exact hna2 (clf1_inClosureLayer_mono h12 ha1)
  | inr h21 => exact hnb1 (clf1_inClosureLayer_mono h21 hb2)

/-- **Stance-Dependent Closure-Hierarchy Countermodel (`06-CLASSICAL-TEXTS.md` L660):**
On a 4-node graph `0 → 1 → 2` and `3 → 2 → 1`, stance `0` ranks `1` strictly before `2`, while
stance `3` inverts the ranking (`2` strictly before `1`). -/
theorem clf1_closure_hierarchy_ranking_stance_dependent :
    ∃ (dep : Rel Nat),
      StrictlyPriorInHierarchy dep 0 1 2 ∧
      StrictlyPriorInHierarchy dep 3 2 1 := by
  let dep : Rel Nat := fun u v =>
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  refine ⟨dep, ?_, ?_⟩
  · refine ⟨1, Or.inr ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro h2
    cases h2 with
    | inl h0 => exact Nat.noConfusion h0
    | inr hStep =>
      match hStep with
      | ⟨u, hu, hdu⟩ =>
        have hu0 : u = 0 := hu
        cases hu0
        cases hdu with
        | inl h => exact Nat.noConfusion (Nat.succ.inj h.2)
        | inr h =>
          cases h with
          | inl h1 => exact Nat.noConfusion h1.1
          | inr h =>
            cases h with
            | inl h3 => exact Nat.noConfusion h3.1
            | inr h2 => exact Nat.noConfusion h2.1
  · refine ⟨1, Or.inr ⟨3, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ?_⟩
    intro h1
    cases h1 with
    | inl h0 => exact Bool.noConfusion ((natEq_true_iff 1 3).mpr h0)
    | inr hStep =>
      match hStep with
      | ⟨u, hu, hdu⟩ =>
        have hu3 : u = 3 := hu
        cases hu3
        cases hdu with
        | inl h => exact Nat.noConfusion h.1
        | inr h =>
          cases h with
          | inl h1 => exact Bool.noConfusion ((natEq_true_iff 3 1).mpr h1.1)
          | inr h =>
            cases h with
            | inl h3 => exact Nat.noConfusion (Nat.succ.inj h3.2)
            | inr h2 => exact Bool.noConfusion ((natEq_true_iff 3 2).mpr h2.1)

/-- Neighborhood of `sub` inside `agents` under decidable capability `canServe`. -/
def neighborhood (agents : List Nat) (canServe : Nat → Nat → Bool) (sub : List Nat) : List Nat :=
  filterNat (fun a => anyNat (fun c => canServe c a) sub) agents

theorem clf1_mem_neighborhood (agents : List Nat) (canServe : Nat → Nat → Bool) (sub : List Nat) (a : Nat) :
    a ∈ neighborhood agents canServe sub ↔ a ∈ agents ∧ ∃ c, c ∈ sub ∧ canServe c a = true := by
  unfold neighborhood
  constructor
  · intro hm
    have h := (clf1_mem_filterNat _ a agents).mp hm
    exact ⟨h.1, (clf1_anyNat_iff _ sub).mp h.2⟩
  · intro ⟨ha, hEx⟩
    exact (clf1_mem_filterNat _ a agents).mpr ⟨ha, (clf1_anyNat_iff _ sub).mpr hEx⟩

theorem clf1_distinct_neighborhood (agents : List Nat) (canServe : Nat → Nat → Bool) (sub : List Nat)
    (hDa : Becoming.Distinct agents) : Becoming.Distinct (neighborhood agents canServe sub) :=
  clf1_distinct_filterNat _ hDa

/-- Hall's condition over finite lists: every duplicate-free subset `sub` of `conds` has
neighborhood at least as large as `sub.length`. -/
def HallHolds (conds agents : List Nat) (canServe : Nat → Nat → Bool) : Prop :=
  ∀ sub : List Nat, Becoming.Distinct sub → (∀ c, c ∈ sub → c ∈ conds) →
    sub.length ≤ (neighborhood agents canServe sub).length

/-- Valid exclusive multi-condition split (`分`): each condition gets an injective, capable agent. -/
def ValidSplit (conds agents : List Nat) (canServe : Nat → Nat → Bool) (assign : Nat → Nat) : Prop :=
  (∀ c, c ∈ conds → assign c ∈ agents ∧ canServe c (assign c) = true) ∧
  (∀ c₁ c₂, c₁ ∈ conds → c₂ ∈ conds → assign c₁ = assign c₂ → c₁ = c₂)

theorem clf1_distinct_singleton (x : Nat) : Becoming.Distinct [x] := by
  unfold Becoming.Distinct
  refine And.intro (fun hm => nomatch hm) ?_
  unfold Becoming.Distinct
  exact trivial

/-- **Hall Necessity (`clf1_hall_split_necessity`):**
Any valid exclusive split `assign` satisfies `HallHolds`. -/
theorem clf1_hall_split_necessity {conds agents : List Nat} {canServe : Nat → Nat → Bool}
    {assign : Nat → Nat} (hValid : ValidSplit conds agents canServe assign) :
    HallHolds conds agents canServe := by
  intro sub hDsub hSub
  exact Becoming.length_le_of_matched (S := fun c a => assign c = a) hDsub
    (fun c hc =>
      have hInfo := hValid.1 c (hSub c hc)
      ⟨assign c, (clf1_mem_neighborhood agents canServe sub (assign c)).mpr ⟨hInfo.1, c, hc, hInfo.2⟩, rfl⟩)
    (fun c1 c2 _ hc1 hc2 h1 h2 => hValid.2 c1 c2 (hSub c1 hc1) (hSub c2 hc2) (h1.trans h2.symm))

def mapCons (x : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | ys :: yss => (x :: ys) :: mapCons x yss

def sublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => sublists xs ++ mapCons x (sublists xs)

theorem clf1_mem_mapCons (x : Nat) (ys : List Nat) :
    ∀ yss : List (List Nat), ys ∈ yss → (x :: ys) ∈ mapCons x yss
  | [], hm => nomatch hm
  | z :: zs, hm => by
    unfold mapCons
    cases Becoming.mem_cons_cases hm with
    | inl hEq => exact hEq ▸ List.Mem.head (mapCons x zs)
    | inr hRest => exact List.Mem.tail (x :: z) (clf1_mem_mapCons x ys zs hRest)

theorem clf1_mem_mapCons_cases {x : Nat} {sub : List Nat} :
    ∀ {yss : List (List Nat)}, sub ∈ mapCons x yss → ∃ ys, ys ∈ yss ∧ sub = x :: ys
  | [], hm => nomatch hm
  | z :: zs, hm => by
    unfold mapCons at hm
    cases Becoming.mem_cons_cases hm with
    | inl hEq => exact ⟨z, List.Mem.head zs, hEq⟩
    | inr hRest =>
      match clf1_mem_mapCons_cases hRest with
      | ⟨ys, hMem, hEq⟩ => exact ⟨ys, List.Mem.tail z hMem, hEq⟩

theorem clf1_filterNat_mem_sublists (p : Nat → Bool) :
    ∀ xs : List Nat, filterNat p xs ∈ sublists xs
  | [] => List.Mem.head []
  | x :: xs => by
    unfold filterNat sublists
    cases p x with
    | true =>
      exact Becoming.ListTests.mem_append_iff.mpr
        (Or.inr (clf1_mem_mapCons x (filterNat p xs) (sublists xs) (clf1_filterNat_mem_sublists p xs)))
    | false =>
      exact Becoming.ListTests.mem_append_iff.mpr
        (Or.inl (clf1_filterNat_mem_sublists p xs))

theorem clf1_mem_sublists_props :
    ∀ {xs sub : List Nat}, sub ∈ sublists xs →
      (∀ c, c ∈ sub → c ∈ xs) ∧ (Becoming.Distinct xs → Becoming.Distinct sub)
  | [], sub, hm => by
    cases Becoming.mem_cons_cases hm with
    | inl hEq =>
      subst hEq
      exact And.intro (fun _ hm0 => nomatch hm0) (fun _ => trivial)
    | inr hBad => exact nomatch hBad
  | x :: xs, sub, hm => by
    unfold sublists at hm
    cases Becoming.ListTests.mem_append_iff.mp hm with
    | inl hIn =>
      have r := clf1_mem_sublists_props hIn
      exact ⟨fun c hc => List.Mem.tail x (r.1 c hc), fun ⟨_, hD⟩ => r.2 hD⟩
    | inr hMap =>
      match clf1_mem_mapCons_cases hMap with
      | ⟨ys, hMem, hEq⟩ =>
        have r := clf1_mem_sublists_props hMem
        subst hEq
        constructor
        · intro c hc
          cases Becoming.mem_cons_cases hc with
          | inl hcEq => exact hcEq ▸ List.Mem.head xs
          | inr hcRest => exact List.Mem.tail x (r.1 c hcRest)
        · intro ⟨hFresh, hD⟩
          exact ⟨fun hx => hFresh (r.1 x hx), r.2 hD⟩

def isCriticalSubset (conds agents : List Nat) (canServe : Nat → Nat → Bool) (sub : List Nat) : Bool :=
  natLe 1 sub.length &&
  natLe (sub.length + 1) conds.length &&
  natEq (neighborhood agents canServe sub).length sub.length

def findCriticalAux (conds agents : List Nat) (canServe : Nat → Nat → Bool) :
    List (List Nat) → Option (List Nat)
  | [] => none
  | s :: rest =>
    match isCriticalSubset conds agents canServe s with
    | true => some s
    | false => findCriticalAux conds agents canServe rest

def findCritical? (conds agents : List Nat) (canServe : Nat → Nat → Bool) : Option (List Nat) :=
  findCriticalAux conds agents canServe (sublists conds)

theorem clf1_findCriticalAux_some (conds agents : List Nat) (canServe : Nat → Nat → Bool) :
    ∀ {cands : List (List Nat)} {s : List Nat},
      findCriticalAux conds agents canServe cands = some s →
      s ∈ cands ∧ isCriticalSubset conds agents canServe s = true
  | [], _, h => nomatch h
  | x :: xs, s, h => by
    unfold findCriticalAux at h
    cases hc : isCriticalSubset conds agents canServe x with
    | true =>
      rw [hc] at h
      cases h
      exact ⟨List.Mem.head xs, hc⟩
    | false =>
      rw [hc] at h
      have ih := clf1_findCriticalAux_some conds agents canServe h
      exact ⟨List.Mem.tail x ih.1, ih.2⟩

theorem clf1_findCriticalAux_none (conds agents : List Nat) (canServe : Nat → Nat → Bool) :
    ∀ {cands : List (List Nat)},
      findCriticalAux conds agents canServe cands = none →
      ∀ s, s ∈ cands → isCriticalSubset conds agents canServe s = false
  | [], _, _, hm => nomatch hm
  | x :: xs, h, s, hm => by
    unfold findCriticalAux at h
    cases hc : isCriticalSubset conds agents canServe x with
    | true =>
      rw [hc] at h
      exact nomatch h
    | false =>
      rw [hc] at h
      cases Becoming.mem_cons_cases hm with
      | inl hEq => exact hEq ▸ hc
      | inr hRest => exact clf1_findCriticalAux_none conds agents canServe h s hRest

/-- Constructive fuel-indexed Halmos-Vaughan Hall matching builder. -/
def hallBuildSplit : Nat → List Nat → List Nat → (Nat → Nat → Bool) → Nat → Nat
  | 0, _, _, _ => fun _ => 0
  | fuel + 1, conds, agents, canServe =>
    match conds with
    | [] => fun _ => 0
    | c0 :: rest =>
      match findCritical? (c0 :: rest) agents canServe with
      | some s =>
        let nb := neighborhood agents canServe s
        let conds' := filterNat (fun c => !memNat c s) (c0 :: rest)
        let agents' := filterNat (fun a => !memNat a nb) agents
        let f1 := hallBuildSplit fuel s nb canServe
        let f2 := hallBuildSplit fuel conds' agents' canServe
        fun c => match memNat c s with | true => f1 c | false => f2 c
      | none =>
        match neighborhood agents canServe [c0] with
        | [] => fun _ => 0
        | a0 :: _ =>
          let agents' := filterNat (fun a => !natEq a a0) agents
          let fRest := hallBuildSplit fuel rest agents' canServe
          fun c => match natEq c c0 with | true => a0 | false => fRest c

theorem clf1_hall_build_valid :
    ∀ (fuel : Nat) (conds agents : List Nat) (canServe : Nat → Nat → Bool),
      conds.length ≤ fuel →
      Becoming.Distinct conds →
      Becoming.Distinct agents →
      HallHolds conds agents canServe →
      ValidSplit conds agents canServe (hallBuildSplit fuel conds agents canServe)
  | 0, conds, _, _, hLen, _, _, _ => by
    cases conds with
    | nil =>
      unfold ValidSplit
      exact And.intro (fun _ hm => nomatch hm) (fun _ _ hm _ _ => nomatch hm)
    | cons _ _ => exact absurd hLen (Nat.not_succ_le_zero _)
  | fuel + 1, conds, agents, canServe, hLen, hDc, hDa, hHall => by
    cases conds with
    | nil =>
      unfold ValidSplit
      exact And.intro (fun _ hm => nomatch hm) (fun _ _ hm _ _ => nomatch hm)
    | cons c0 rest =>
      unfold hallBuildSplit
      dsimp only
      cases hCrit : findCritical? (c0 :: rest) agents canServe with
      | some s =>
        dsimp only
        have hCritPair := clf1_findCriticalAux_some (c0 :: rest) agents canServe hCrit
        have hsProps := clf1_mem_sublists_props hCritPair.1
        have hSubS : ∀ c, c ∈ s → c ∈ c0 :: rest := hsProps.1
        have hDs : Becoming.Distinct s := hsProps.2 hDc
        have hCritAnd := (clf1_bool_and_iff _ _).mp hCritPair.2
        have hCritB := (clf1_bool_and_iff _ _).mp hCritAnd.1
        have hsPos : 1 ≤ s.length := (natLe_true_iff_le 1 s.length).mp hCritB.1
        have hsLt : s.length + 1 ≤ (c0 :: rest).length := (natLe_true_iff_le _ _).mp hCritB.2
        have hNbEq : (neighborhood agents canServe s).length = s.length :=
          (natEq_true_iff _ _).mp hCritAnd.2
        have hsFuel : s.length ≤ fuel := Nat.le_of_succ_le_succ (Nat.le_trans hsLt hLen)
        let nb := neighborhood agents canServe s
        let conds' := filterNat (fun c => !memNat c s) (c0 :: rest)
        let agents' := filterNat (fun a => !memNat a nb) agents
        have hDnb : Becoming.Distinct nb := clf1_distinct_neighborhood agents canServe s hDa
        have hDc' : Becoming.Distinct conds' := clf1_distinct_filterNat _ hDc
        have hDa' : Becoming.Distinct agents' := clf1_distinct_filterNat _ hDa
        have hConds'Lt : conds'.length < (c0 :: rest).length := by
          cases s with
          | nil => exact absurd hsPos (Nat.not_succ_le_zero _)
          | cons s0 sTail =>
            have hs0Mem : s0 ∈ c0 :: rest := hSubS s0 (List.Mem.head sTail)
            have hs0False : (!memNat s0 (s0 :: sTail)) = false := by
              rw [(clf1_memNat_iff s0 (s0 :: sTail)).mpr (List.Mem.head sTail)]
              rfl
            exact clf1_filterNat_length_lt_of_witness _ hs0Mem hs0False
        have hConds'Fuel : conds'.length ≤ fuel := Nat.le_of_succ_le_succ (Nat.le_trans hConds'Lt hLen)
        have hHall1 : HallHolds s nb canServe := by
          intro u hDu huSub
          have hUc : ∀ c, c ∈ u → c ∈ c0 :: rest := fun c hc => hSubS c (huSub c hc)
          have hEqNb : ∀ a, a ∈ neighborhood nb canServe u ↔ a ∈ neighborhood agents canServe u := by
            intro a
            constructor
            · intro ha
              match (clf1_mem_neighborhood nb canServe u a).mp ha with
              | ⟨hanb, c, hcu, hServe⟩ =>
                have haAg := ((clf1_mem_neighborhood agents canServe s a).mp hanb).1
                exact (clf1_mem_neighborhood agents canServe u a).mpr ⟨haAg, c, hcu, hServe⟩
            · intro ha
              match (clf1_mem_neighborhood agents canServe u a).mp ha with
              | ⟨haAg, c, hcu, hServe⟩ =>
                have hanb : a ∈ nb :=
                  (clf1_mem_neighborhood agents canServe s a).mpr ⟨haAg, c, huSub c hcu, hServe⟩
                exact (clf1_mem_neighborhood nb canServe u a).mpr ⟨hanb, c, hcu, hServe⟩
          have hLenEq := clf1_distinct_set_length_eq
            (clf1_distinct_neighborhood nb canServe u hDnb)
            (clf1_distinct_neighborhood agents canServe u hDa) hEqNb
          exact hLenEq ▸ hHall u hDu hUc
        have hHall2 : HallHolds conds' agents' canServe := by
          intro t hDt htSub
          have hApart : ∀ c, c ∈ s → ¬ c ∈ t := fun c hcs hct => by
            have hF := (clf1_mem_filterNat _ c (c0 :: rest)).mp (htSub c hct)
            exact ((clf1_bool_not_iff _).mp hF.2) ((clf1_memNat_iff c s).mpr hcs)
          have hDst : Becoming.Distinct (s ++ t) := Becoming.distinct_append hDs hDt hApart
          have hSTc : ∀ c, c ∈ s ++ t → c ∈ c0 :: rest := fun c hc =>
            match Becoming.ListTests.mem_append_iff.mp hc with
            | .inl hcs => hSubS c hcs
            | .inr hct => ((clf1_mem_filterNat _ c (c0 :: rest)).mp (htSub c hct)).1
          have hHallST := hHall (s ++ t) hDst hSTc
          have hSubNb : ∀ a, a ∈ neighborhood agents canServe (s ++ t) →
              a ∈ nb ++ neighborhood agents' canServe t := by
            intro a ha
            match (clf1_mem_neighborhood agents canServe (s ++ t) a).mp ha with
            | ⟨haAg, c, hcst, hServe⟩ =>
              apply Becoming.ListTests.mem_append_iff.mpr
              cases hMemNb : memNat a nb with
              | true => exact Or.inl ((clf1_memNat_iff a nb).mp hMemNb)
              | false =>
                apply Or.inr
                have haAg' : a ∈ agents' :=
                  (clf1_mem_filterNat _ a agents).mpr ⟨haAg, (clf1_bool_not_iff _).mpr
                    fun hT => Bool.noConfusion (hMemNb.symm.trans hT)⟩
                cases Becoming.ListTests.mem_append_iff.mp hcst with
                | inl hcs =>
                  have haInNb : a ∈ nb := (clf1_mem_neighborhood agents canServe s a).mpr ⟨haAg, c, hcs, hServe⟩
                  exact absurd ((clf1_memNat_iff a nb).mpr haInNb)
                    (fun hT => Bool.noConfusion (hMemNb.symm.trans hT))
                | inr hct =>
                  exact (clf1_mem_neighborhood agents' canServe t a).mpr ⟨haAg', c, hct, hServe⟩
          have hNbUnionLe := clf1_subset_length_le
            (clf1_distinct_neighborhood agents canServe (s ++ t) hDa) hSubNb
          have hLenApp1 : (s ++ t).length = s.length + t.length :=
            Becoming.ListTests.length_append s t
          have hLenApp2 : (nb ++ neighborhood agents' canServe t).length =
              nb.length + (neighborhood agents' canServe t).length :=
            Becoming.ListTests.length_append nb (neighborhood agents' canServe t)
          have hSumLe : s.length + t.length ≤ s.length + (neighborhood agents' canServe t).length := by
            rw [← hLenApp1, ← hNbEq, ← hLenApp2]
            exact Nat.le_trans hHallST hNbUnionLe
          rw [Nat.add_comm s.length t.length, Nat.add_comm s.length _] at hSumLe
          exact Becoming.le_of_add_le_add_right s.length hSumLe
        have ih1 := clf1_hall_build_valid fuel s nb canServe hsFuel hDs hDnb hHall1
        have ih2 := clf1_hall_build_valid fuel conds' agents' canServe hConds'Fuel hDc' hDa' hHall2
        let f1 := hallBuildSplit fuel s nb canServe
        let f2 := hallBuildSplit fuel conds' agents' canServe
        constructor
        · intro c hc
          dsimp only
          cases hcs : memNat c s with
          | true =>
            have hcS : c ∈ s := (clf1_memNat_iff c s).mp hcs
            have h1 := ih1.1 c hcS
            have haAg : f1 c ∈ agents := ((clf1_mem_neighborhood agents canServe s (f1 c)).mp h1.1).1
            exact ⟨haAg, h1.2⟩
          | false =>
            have hcC' : c ∈ conds' :=
              (clf1_mem_filterNat _ c (c0 :: rest)).mpr ⟨hc, (clf1_bool_not_iff _).mpr
                fun hT => Bool.noConfusion (hcs.symm.trans hT)⟩
            have h2 := ih2.1 c hcC'
            have haAg : f2 c ∈ agents := ((clf1_mem_filterNat _ (f2 c) agents).mp h2.1).1
            exact ⟨haAg, h2.2⟩
        · intro c1 c2 hc1 hc2 hEq
          dsimp only at hEq
          cases h1s : memNat c1 s with
          | true =>
            rw [h1s] at hEq
            have hc1S : c1 ∈ s := (clf1_memNat_iff c1 s).mp h1s
            cases h2s : memNat c2 s with
            | true =>
              rw [h2s] at hEq
              dsimp only at hEq
              have hc2S : c2 ∈ s := (clf1_memNat_iff c2 s).mp h2s
              exact ih1.2 c1 c2 hc1S hc2S hEq
            | false =>
              rw [h2s] at hEq
              dsimp only at hEq
              have hc2C' : c2 ∈ conds' :=
                (clf1_mem_filterNat _ c2 (c0 :: rest)).mpr ⟨hc2, (clf1_bool_not_iff _).mpr
                  fun hT => Bool.noConfusion (h2s.symm.trans hT)⟩
              have hf1 : f1 c1 ∈ nb := (ih1.1 c1 hc1S).1
              have hf2 : f2 c2 ∈ agents' := (ih2.1 c2 hc2C').1
              have hNotNb : ¬ (f2 c2 ∈ nb) :=
                (clf1_memNat_false_iff (f2 c2) nb).mp
                  (by
                    have hF := ((clf1_mem_filterNat _ (f2 c2) agents).mp hf2).2
                    cases hM : memNat (f2 c2) nb with
                    | false => rfl
                    | true =>
                      rw [hM] at hF
                      exact Bool.noConfusion hF)
              have hEq' : f1 c1 = f2 c2 := hEq
              exact absurd (hEq' ▸ hf1) hNotNb
          | false =>
            rw [h1s] at hEq
            have hc1C' : c1 ∈ conds' :=
              (clf1_mem_filterNat _ c1 (c0 :: rest)).mpr ⟨hc1, (clf1_bool_not_iff _).mpr
                fun hT => Bool.noConfusion (h1s.symm.trans hT)⟩
            cases h2s : memNat c2 s with
            | true =>
              rw [h2s] at hEq
              dsimp only at hEq
              have hc2S : c2 ∈ s := (clf1_memNat_iff c2 s).mp h2s
              have hf1 : f2 c1 ∈ agents' := (ih2.1 c1 hc1C').1
              have hf2 : f1 c2 ∈ nb := (ih1.1 c2 hc2S).1
              have hNotNb : ¬ (f2 c1 ∈ nb) :=
                (clf1_memNat_false_iff (f2 c1) nb).mp
                  (by
                    have hF := ((clf1_mem_filterNat _ (f2 c1) agents).mp hf1).2
                    cases hM : memNat (f2 c1) nb with
                    | false => rfl
                    | true =>
                      rw [hM] at hF
                      exact Bool.noConfusion hF)
              have hEq' : f1 c2 = f2 c1 := hEq.symm
              exact absurd (hEq' ▸ hf2) hNotNb
            | false =>
              rw [h2s] at hEq
              dsimp only at hEq
              have hc2C' : c2 ∈ conds' :=
                (clf1_mem_filterNat _ c2 (c0 :: rest)).mpr ⟨hc2, (clf1_bool_not_iff _).mpr
                  fun hT => Bool.noConfusion (h2s.symm.trans hT)⟩
              exact ih2.2 c1 c2 hc1C' hc2C' hEq
      | none =>
        dsimp only
        have hNbC0 := hHall [c0] (clf1_distinct_singleton c0) (fun c hc => by
          cases Becoming.mem_cons_cases hc with
          | inl hEq => exact hEq ▸ List.Mem.head rest
          | inr hBad => exact nomatch hBad)
        cases hNbList : neighborhood agents canServe [c0] with
        | nil =>
          rw [hNbList] at hNbC0
          exact absurd hNbC0 (Nat.not_succ_le_zero _)
        | cons a0 as0 =>
          dsimp only
          have ha0Pair := (clf1_mem_neighborhood agents canServe [c0] a0).mp
            (hNbList ▸ List.Mem.head as0)
          have ha0Ag : a0 ∈ agents := ha0Pair.1
          have hServe0 : canServe c0 a0 = true := by
            match ha0Pair.2 with
            | ⟨c, hc, hS⟩ =>
              cases Becoming.mem_cons_cases hc with
              | inl hEq => exact hEq ▸ hS
              | inr hBad => exact nomatch hBad
          let agents' := filterNat (fun a => !natEq a a0) agents
          have hRestLen : rest.length ≤ fuel := Nat.le_of_succ_le_succ hLen
          have hDr : Becoming.Distinct rest := hDc.2
          have hDa' : Becoming.Distinct agents' := clf1_distinct_filterNat _ hDa
          have hHallRest : HallHolds rest agents' canServe := by
            intro t hDt htSub
            cases t with
            | nil => exact Nat.zero_le _
            | cons t0 ts =>
              let t' := filterNat (fun c => memNat c (t0 :: ts)) (c0 :: rest)
              have ht'Mem : t' ∈ sublists (c0 :: rest) := clf1_filterNat_mem_sublists _ (c0 :: rest)
              have ht'Eq : ∀ c, c ∈ t' ↔ c ∈ t0 :: ts := by
                intro c
                constructor
                · intro hc
                  exact (clf1_memNat_iff c (t0 :: ts)).mp ((clf1_mem_filterNat _ c (c0 :: rest)).mp hc).2
                · intro hc
                  exact (clf1_mem_filterNat _ c (c0 :: rest)).mpr
                    ⟨List.Mem.tail c0 (htSub c hc), (clf1_memNat_iff c (t0 :: ts)).mpr hc⟩
              have hDt' : Becoming.Distinct t' := (clf1_mem_sublists_props ht'Mem).2 hDc
              have ht'LenEq : t'.length = (t0 :: ts).length :=
                clf1_distinct_set_length_eq hDt' hDt ht'Eq
              have hc0NotT : memNat c0 (t0 :: ts) = false :=
                (clf1_memNat_false_iff c0 (t0 :: ts)).mpr fun hMem => hDc.1 (htSub c0 hMem)
              have ht'Lt : t'.length < (c0 :: rest).length :=
                clf1_filterNat_length_lt_of_witness _ (List.Mem.head rest) hc0NotT
              have ht'Pos : 1 ≤ t'.length := ht'LenEq ▸ Nat.succ_le_succ (Nat.zero_le ts.length)
              have hNotCrit := clf1_findCriticalAux_none (c0 :: rest) agents canServe hCrit t' ht'Mem
              have hNbGe : t'.length ≤ (neighborhood agents canServe t').length :=
                hHall t' hDt' fun c hc => (clf1_mem_sublists_props ht'Mem).1 c hc
              have hNbNe : (neighborhood agents canServe t').length ≠ t'.length := by
                intro hEqLen
                have hTrue : isCriticalSubset (c0 :: rest) agents canServe t' = true := by
                  unfold isCriticalSubset
                  apply (clf1_bool_and_iff _ _).mpr
                  constructor
                  · apply (clf1_bool_and_iff _ _).mpr
                    exact ⟨(natLe_true_iff_le _ _).mpr ht'Pos, (natLe_true_iff_le _ _).mpr ht'Lt⟩
                  · exact (natEq_true_iff _ _).mpr hEqLen
                exact Bool.noConfusion (hTrue.symm.trans hNotCrit)
              have hNbGt : t'.length + 1 ≤ (neighborhood agents canServe t').length :=
                match Nat.eq_or_lt_of_le hNbGe with
                | .inl hEq => absurd hEq.symm hNbNe
                | .inr hLt => hLt
              have hNbEqT : (neighborhood agents canServe t').length =
                  (neighborhood agents canServe (t0 :: ts)).length := by
                apply clf1_distinct_set_length_eq
                  (clf1_distinct_neighborhood agents canServe t' hDa)
                  (clf1_distinct_neighborhood agents canServe (t0 :: ts) hDa)
                intro a
                constructor
                · intro ha
                  match (clf1_mem_neighborhood agents canServe t' a).mp ha with
                  | ⟨haAg, c, hc, hS⟩ =>
                    exact (clf1_mem_neighborhood agents canServe (t0 :: ts) a).mpr
                      ⟨haAg, c, (ht'Eq c).mp hc, hS⟩
                · intro ha
                  match (clf1_mem_neighborhood agents canServe (t0 :: ts) a).mp ha with
                  | ⟨haAg, c, hc, hS⟩ =>
                    exact (clf1_mem_neighborhood agents canServe t' a).mpr
                      ⟨haAg, c, (ht'Eq c).mpr hc, hS⟩
              have hSubA0 : ∀ a, a ∈ neighborhood agents canServe (t0 :: ts) →
                  a ∈ a0 :: neighborhood agents' canServe (t0 :: ts) := by
                intro a ha
                match (clf1_mem_neighborhood agents canServe (t0 :: ts) a).mp ha with
                | ⟨haAg, c, hc, hS⟩ =>
                  cases hEqA : natEq a a0 with
                  | true => exact (natEq_true_iff a a0).mp hEqA ▸ List.Mem.head _
                  | false =>
                    apply List.Mem.tail a0
                    have haAg' : a ∈ agents' :=
                      (clf1_mem_filterNat _ a agents).mpr
                        ⟨haAg, (clf1_bool_not_iff _).mpr fun hT => Bool.noConfusion (hEqA.symm.trans hT)⟩
                    exact (clf1_mem_neighborhood agents' canServe (t0 :: ts) a).mpr ⟨haAg', c, hc, hS⟩
              have hNbBound : (neighborhood agents canServe (t0 :: ts)).length ≤
                  (neighborhood agents' canServe (t0 :: ts)).length + 1 :=
                clf1_subset_length_le (clf1_distinct_neighborhood agents canServe (t0 :: ts) hDa) hSubA0
              have hTotal : (t0 :: ts).length + 1 ≤ (neighborhood agents' canServe (t0 :: ts)).length + 1 :=
                Nat.le_trans (ht'LenEq ▸ (hNbEqT ▸ hNbGt)) hNbBound
              exact Nat.le_of_succ_le_succ hTotal
          have ihRest := clf1_hall_build_valid fuel rest agents' canServe hRestLen hDr hDa' hHallRest
          let fRest := hallBuildSplit fuel rest agents' canServe
          constructor
          · intro c hc
            dsimp only
            cases hc0 : natEq c c0 with
            | true =>
              have hEq : c = c0 := (natEq_true_iff c c0).mp hc0
              exact ⟨ha0Ag, hEq ▸ hServe0⟩
            | false =>
              have hNe : c ≠ c0 := natEq_false_iff.mp hc0
              have hcRest : c ∈ rest := by
                cases Becoming.mem_cons_cases hc with
                | inl hEq => exact absurd hEq hNe
                | inr hMem => exact hMem
              have hr := ihRest.1 c hcRest
              exact ⟨((clf1_mem_filterNat _ (fRest c) agents).mp hr.1).1, hr.2⟩
          · intro c1 c2 hc1 hc2 hEq
            dsimp only at hEq
            cases h1c : natEq c1 c0 with
            | true =>
              rw [h1c] at hEq
              have hEq1 : c1 = c0 := (natEq_true_iff c1 c0).mp h1c
              cases h2c : natEq c2 c0 with
              | true => exact hEq1.trans ((natEq_true_iff c2 c0).mp h2c).symm
              | false =>
                rw [h2c] at hEq
                dsimp only at hEq
                have hc2Rest : c2 ∈ rest := by
                  cases Becoming.mem_cons_cases hc2 with
                  | inl hEq2 => exact absurd ((natEq_true_iff c2 c0).mpr hEq2) (fun hT => Bool.noConfusion (h2c.symm.trans hT))
                  | inr hMem => exact hMem
                have hr2 := (ihRest.1 c2 hc2Rest).1
                have hNotA0 := ((clf1_mem_filterNat _ (fRest c2) agents).mp hr2).2
                have hEqA0 : fRest c2 = a0 := hEq.symm
                rw [hEqA0, natEq_refl] at hNotA0
                exact Bool.noConfusion hNotA0
            | false =>
              rw [h1c] at hEq
              have hc1Rest : c1 ∈ rest := by
                cases Becoming.mem_cons_cases hc1 with
                | inl hEq1 => exact absurd ((natEq_true_iff c1 c0).mpr hEq1) (fun hT => Bool.noConfusion (h1c.symm.trans hT))
                | inr hMem => exact hMem
              cases h2c : natEq c2 c0 with
              | true =>
                rw [h2c] at hEq
                dsimp only at hEq
                have hr1 := (ihRest.1 c1 hc1Rest).1
                have hNotA0 := ((clf1_mem_filterNat _ (fRest c1) agents).mp hr1).2
                have hEqA0 : fRest c1 = a0 := hEq
                rw [hEqA0, natEq_refl] at hNotA0
                exact Bool.noConfusion hNotA0
              | false =>
                rw [h2c] at hEq
                dsimp only at hEq
                have hc2Rest : c2 ∈ rest := by
                  cases Becoming.mem_cons_cases hc2 with
                  | inl hEq2 => exact absurd ((natEq_true_iff c2 c0).mpr hEq2) (fun hT => Bool.noConfusion (h2c.symm.trans hT))
                  | inr hMem => exact hMem
                exact ihRest.2 c1 c2 hc1Rest hc2Rest hEq

/-- **Hall Sufficiency (`clf1_hall_split_sufficiency`):**
For any duplicate-free finite lists `conds` and `agents`, if `HallHolds`, then `hallBuildSplit`
produces a `ValidSplit`. -/
theorem clf1_hall_split_sufficiency {conds agents : List Nat} {canServe : Nat → Nat → Bool}
    (hDc : Becoming.Distinct conds) (hDa : Becoming.Distinct agents)
    (hHall : HallHolds conds agents canServe) :
    ∃ assign : Nat → Nat, ValidSplit conds agents canServe assign :=
  ⟨hallBuildSplit conds.length conds agents canServe,
   clf1_hall_build_valid conds.length conds agents canServe (Nat.le_refl _) hDc hDa hHall⟩

/-- **Exact Constructive Finite Hall-Type Criterion (`clf1_hall_criterion_iff`):**
For duplicate-free `conds` and `agents`, an exclusive multi-condition split (`分`) exists if and
only if `HallHolds`. -/
theorem clf1_hall_criterion_iff {conds agents : List Nat} {canServe : Nat → Nat → Bool}
    (hDc : Becoming.Distinct conds) (hDa : Becoming.Distinct agents) :
    (∃ assign : Nat → Nat, ValidSplit conds agents canServe assign) ↔
      HallHolds conds agents canServe :=
  ⟨fun ⟨_, hV⟩ => clf1_hall_split_necessity hV,
   fun hH => clf1_hall_split_sufficiency hDc hDa hH⟩

/-- **Hall Obstruction Witness (`clf1_hall_obstruction_witness`):**
3 conditions `[0, 1, 2]` whose capabilities lie inside 2 agents `[10, 11]` violate `HallHolds`
(`3 > 2`) and admit NO valid exclusive split. -/
theorem clf1_hall_obstruction_witness :
    let conds := [0, 1, 2]
    let agents := [10, 11]
    let canServe : Nat → Nat → Bool := fun _ a => natEq a 10 || natEq a 11
    ¬ HallHolds conds agents canServe ∧
    ¬ ∃ assign : Nat → Nat, ValidSplit conds agents canServe assign := by
  let conds := [0, 1, 2]
  let agents := [10, 11]
  let canServe : Nat → Nat → Bool := fun _ a => natEq a 10 || natEq a 11
  have hD2 : Becoming.Distinct [2] := clf1_distinct_singleton 2
  have hD12 : Becoming.Distinct [1, 2] := by
    unfold Becoming.Distinct
    exact And.intro (fun hm => match Becoming.mem_cons_cases hm with
      | .inl h => Nat.noConfusion (Nat.succ.inj h)
      | .inr h => nomatch h) hD2
  have hDc : Becoming.Distinct conds := by
    unfold Becoming.Distinct
    exact And.intro (fun hm => match Becoming.mem_cons_cases hm with
      | .inl h => Nat.noConfusion h
      | .inr h => match Becoming.mem_cons_cases h with
        | .inl h2 => Nat.noConfusion h2
        | .inr h3 => nomatch h3) hD12
  have hDa1 : Becoming.Distinct [11] := clf1_distinct_singleton 11
  have hDa : Becoming.Distinct agents := by
    unfold Becoming.Distinct
    exact And.intro (fun hm => match Becoming.mem_cons_cases hm with
      | .inl h => Bool.noConfusion ((natEq_true_iff 10 11).mpr h)
      | .inr h2 => nomatch h2) hDa1
  have hNotHall : ¬ HallHolds conds agents canServe := by
    intro hHall
    have hLe := hHall conds hDc fun _ hc => hc
    have hNb : neighborhood agents canServe conds = [10, 11] := rfl
    rw [hNb] at hLe
    exact Nat.not_le_of_gt (Nat.lt_succ_self 2) hLe
  exact ⟨hNotHall, fun ⟨_, hV⟩ => hNotHall (clf1_hall_split_necessity hV)⟩

/-- **Augmented Split Witness (`clf1_hall_augmented_split_witness`):**
Adding agent `12` capable of condition `2` restores capability coverage and yields an explicit
valid exclusive split `[0 ↦ 10, 1 ↦ 11, 2 ↦ 12]`. -/
theorem clf1_hall_augmented_split_witness :
    let conds := [0, 1, 2]
    let agents := [10, 11, 12]
    let canServe : Nat → Nat → Bool := fun c a =>
      (natEq a 10 || natEq a 11) || (natEq c 2 && natEq a 12)
    ∃ assign : Nat → Nat, ValidSplit conds agents canServe assign := by
  let conds := [0, 1, 2]
  let agents := [10, 11, 12]
  let canServe : Nat → Nat → Bool := fun c a =>
    (natEq a 10 || natEq a 11) || (natEq c 2 && natEq a 12)
  let assign : Nat → Nat := fun c =>
    match c with
    | 0 => 10
    | 1 => 11
    | _ => 12
  refine ⟨assign, ?_, ?_⟩
  · intro c hc
    cases Becoming.mem_cons_cases hc with
    | inl h0 =>
      cases h0
      exact ⟨List.Mem.head [11, 12], rfl⟩
    | inr hc1 =>
      cases Becoming.mem_cons_cases hc1 with
      | inl h1 =>
        cases h1
        exact ⟨List.Mem.tail 10 (List.Mem.head [12]), rfl⟩
      | inr hc2 =>
        cases Becoming.mem_cons_cases hc2 with
        | inl h2 =>
          cases h2
          exact ⟨List.Mem.tail 10 (List.Mem.tail 11 (List.Mem.head [])), rfl⟩
        | inr hBad => exact nomatch hBad
  · intro c1 c2 hc1 hc2 hEq
    cases Becoming.mem_cons_cases hc1 with
    | inl h10 =>
      subst h10
      cases Becoming.mem_cons_cases hc2 with
      | inl h20 => exact h20.symm
      | inr hc21 =>
        cases Becoming.mem_cons_cases hc21 with
        | inl h21 =>
          subst h21
          exact absurd ((natEq_true_iff 10 11).mpr hEq) (fun h => Bool.noConfusion h)
        | inr hc22 =>
          cases Becoming.mem_cons_cases hc22 with
          | inl h22 =>
            subst h22
            exact absurd ((natEq_true_iff 10 12).mpr hEq) (fun h => Bool.noConfusion h)
          | inr hBad => exact nomatch hBad
    | inr hc11 =>
      cases Becoming.mem_cons_cases hc11 with
      | inl h11 =>
        subst h11
        cases Becoming.mem_cons_cases hc2 with
        | inl h20 =>
          subst h20
          exact absurd ((natEq_true_iff 10 11).mpr hEq.symm) (fun h => Bool.noConfusion h)
        | inr hc21 =>
          cases Becoming.mem_cons_cases hc21 with
          | inl h21 => exact h21.symm
          | inr hc22 =>
            cases Becoming.mem_cons_cases hc22 with
            | inl h22 =>
              subst h22
              exact absurd ((natEq_true_iff 11 12).mpr hEq) (fun h => Bool.noConfusion h)
            | inr hBad => exact nomatch hBad
      | inr hc12 =>
        cases Becoming.mem_cons_cases hc12 with
        | inl h12 =>
          subst h12
          cases Becoming.mem_cons_cases hc2 with
          | inl h20 =>
            subst h20
            exact absurd ((natEq_true_iff 10 12).mpr hEq.symm) (fun h => Bool.noConfusion h)
          | inr hc21 =>
            cases Becoming.mem_cons_cases hc21 with
            | inl h21 =>
              subst h21
              exact absurd ((natEq_true_iff 11 12).mpr hEq.symm) (fun h => Bool.noConfusion h)
            | inr hc22 =>
              cases Becoming.mem_cons_cases hc22 with
              | inl h22 => exact h22.symm
              | inr hBad => exact nomatch hBad
        | inr hBad => exact nomatch hBad

/-! ## Master Synthesis Theorem (`clf1_classical_closure_master`) -/

/-- Unified `0`-axiom synthesis across all four Track CLF1 pillars (Huayan Six Aspects &
Round-2 splits, `CoPresent` Padoa independence & gap bridge, `文理生生` G1 query equivalence,
and stance-dependent hierarchy + constructive Hall split). -/
theorem clf1_classical_closure_master :
    (∃ (ctx : TwoGrainContext Bool),
      ctx.coarse.rel false true ∧ ctx.fine.rel false true ∧ ¬ huayanSixAspectsSynchronic ctx false true) ∧
    (∃ (R E cp₁ cp₂ : Rel Bool),
      cp₁ false true ∧ ¬ cp₂ false true ∧
      (∀ F : Rel Bool → Rel Bool → Rel Bool,
        ¬ ((∀ x y, cp₁ x y ↔ F R E x y) ∧ (∀ x y, cp₂ x y ↔ F R E x y)))) ∧
    (∀ (sys : G1Sys) (q : G1Query) (x : Nat),
      G1Query.eval sys q x = true ↔ G1Query.Holds sys q x) ∧
    (∃ (dep : Rel Nat),
      StrictlyPriorInHierarchy dep 0 1 2 ∧
      StrictlyPriorInHierarchy dep 3 2 1) ∧
    (∀ (conds agents : List Nat) (canServe : Nat → Nat → Bool),
      Becoming.Distinct conds → Becoming.Distinct agents →
      ((∃ assign : Nat → Nat, ValidSplit conds agents canServe assign) ↔
        HallHolds conds agents canServe)) :=
  ⟨clf1_huayan_tong_not_necessarily_yi,
   clf1_copresent_padoa_independent,
   clf1_g1_eval_iff_holds,
   clf1_closure_hierarchy_ranking_stance_dependent,
   fun _ _ _ hDc hDa => clf1_hall_criterion_iff hDc hDa⟩

end DaoliGrammar.ClassicalClosure
