import Becoming.Viability
import Becoming.SeamLoop
import Becoming.Optimum
import Becoming.CoreHelpers
import Becoming.Grammar
import Becoming.OplaxHistory

/-!
# Scale Irreducibility and Constructive Recursive Hierarchy (`ScaleIrreducibility.Core`)

AI-written (27 November 2026). Pure `0`-axiom `L1` core compiled from Lean's prelude + frozen
`Becoming.*` modules (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `funext`, `0` `sorry`, `0` `private`, `0` `lemma`, `0` market-word declaration names).

Fuses **General Irreducibility** (`#1`) and **Constructive Resource-Accounted Recursive Scale-Lift**
(`#2`) into one unified architecture across six parts:
1. **Universal contextual viability & rescue obstruction:** `kernel_projects_of_adversaryLift`,
   `ContextEq`, `contextEq_is_grammar_class`, `exactSummary_iff_fibers`, `nonExact_gives_fiberSplit`.
2. **Irreducibility & anti-ranking fortress:** `crossed_contexts_no_total_safe`,
   `total_safe_iff_nested_profiles`, `monotone_scalar_collapse`, `monotone_aggregator_clone_dominates`,
   constructive `0`-axiom `exactSummary_card_lower_bound` (via `Becoming.length_le_of_matched`),
   and `finite_code_complementarity_wall`.
3. **Conservative exposure & symmetric-pooling boundary:** `conservative_mfold_clone_impossible`
   (exposure conservation) and `twoCoupler_dead_partner_exposes` (no corpse shielding), paired with
   the explicit boundary `symmetric_harvest_pooling_rescues` (showing why component-type difference
   is NOT needed for symmetric resource pooling).
4. **Causal resource-accounted crossfeeding engine:** `crossSupply_solo_exhausts`,
   `crossSupply_context_iff` (debit-before-credit causal scheduling), `crossSupply_dominance_iff_pointwise`,
   `crossSupply_anti_ranking`, sharp exponential interface bound `(m + 1) ^ d`
   (`crossSupply_exact_summary_sharp_bound`), `crossSupply_withdrawal_kills_both`, and
   `rigid_info_empty_intersection_fails`.
5. **Constructive recursive catalytic hierarchy:** `chain_allowance_reach_bound`,
   `catalytic_chain_causally_live`, `generated_context_hierarchy_strict`,
   `catalytic_hierarchy_exponential_interface_bound`, `dissipation_depth_ceiling`, and
   `greedy_scale_k_drain_blocks_lift` (via `Becoming.Optimum.least_of_room`).
6. **Metaethical firewall (`not_entails`):** `scaleIrreducibility_not_entails` via
   `Becoming.SeamLoop.seamLoop_metaethical_firewall`.
-/

namespace Becoming

namespace ScaleIrreducibility

open Generative

/-! ## Part 0: Constructive `0`-Axiom Arithmetic & List Helpers -/

def sumList {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumList rest f

theorem exists_pos_of_pos_sumList {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, 1 ≤ sumList xs f → ∃ x, x ∈ xs ∧ 1 ≤ f x
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | x :: rest, h =>
      match Nat.lt_or_ge 0 (f x) with
      | .inl hPos => ⟨x, .head rest, hPos⟩
      | .inr hZero =>
          have hFx0 : f x = 0 := Nat.le_antisymm hZero (Nat.zero_le _)
          have hRest : 1 ≤ sumList rest f := by
            dsimp only [sumList] at h
            rw [hFx0, Nat.zero_add] at h
            exact h
          match exists_pos_of_pos_sumList hRest with
          | ⟨y, hMem, hY⟩ => ⟨y, .tail x hMem, hY⟩

theorem eq_of_natBeq : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (eq_of_natBeq h)

theorem mem_flatMap_iff {α β : Type} {f : α → List β} {b : β} :
    ∀ {xs : List α}, b ∈ xs.flatMap f ↔ ∃ a, a ∈ xs ∧ b ∈ f a
  | [] => Iff.intro (fun h => nomatch h) (fun ⟨_, ha, _⟩ => nomatch ha)
  | a :: rest =>
      Iff.intro
        (fun h => match ListTests.mem_append_iff.mp h with
          | .inl hb => ⟨a, .head rest, hb⟩
          | .inr hb => match mem_flatMap_iff.mp hb with
            | ⟨a', ha', hb'⟩ => ⟨a', .tail a ha', hb'⟩)
        (fun ⟨a', ha', hb'⟩ => match ListTests.mem_cons_iff.mp ha' with
          | .inl heq => ListTests.mem_append_iff.mpr (.inl (heq ▸ hb'))
          | .inr htl => ListTests.mem_append_iff.mpr (.inr (mem_flatMap_iff.mpr ⟨a', htl, hb'⟩)))

/-! ## Part 1: Universal Contextual Viability & Rescue Obstruction -/

/-- Lifting every solo transition into the composite implies composite viability projects to solo viability:
a necessary condition for rescue is that at least one solo failure continuation be excluded. -/
theorem kernel_projects_of_adversaryLift {X W A B : Type}
    (PA : Process X A) (PW : Process W B)
    (proj : W → X) (VA : X → Prop) (VW : W → Prop)
    (guardReflect : ∀ w, VW w → VA (proj w))
    (lift : ∀ w a x', PA.step (proj w) a x' → ∃ b w', PW.step w b w' ∧ proj w' = x')
    {w : W} :
    Viability.Kernel PW VW w → Viability.Kernel PA VA (proj w) := by
  intro hKern t hReach
  obtain ⟨as, hTrace⟩ := hReach
  have liftTrace : ∀ {x t' : X} {xs : List A}, Trace PA x xs t' →
      ∀ u : W, proj u = x → ∃ u' : W, Reach PW u u' ∧ proj u' = t' := by
    intro x t' xs hTr
    induction hTr with
    | nil x0 =>
        intro u hu
        exact ⟨u, Reach.refl PW u, hu⟩
    | cons hStep _ ih =>
        intro u hu
        rw [← hu] at hStep
        obtain ⟨b, w1, hWStep, hProj1⟩ := lift u _ _ hStep
        obtain ⟨u', hWReach, hProjEnd⟩ := ih w1 hProj1
        exact ⟨u', Reach.trans (Reach.of_step hWStep) hWReach, hProjEnd⟩
  obtain ⟨w', hWReach, hProj⟩ := liftTrace hTrace w rfl
  rw [← hProj]
  exact guardReflect w' (hKern w' hWReach)

abbrev ContextEq {C S : Type} (live : C → S → Prop) (s t : S) : Prop :=
  _root_.Becoming.ContextEq live s t

abbrev ContextDominates {C S : Type} (live : C → S → Prop) (s t : S) : Prop :=
  _root_.Becoming.ContextDominates live s t

abbrev ExactSummary {C S Q : Type} (live : C → S → Prop) (q : S → Q) : Prop :=
  _root_.Becoming.ExactSummary live q

theorem contextEq_is_grammar_class {C S : Type} (live : C → S → Prop) :
    «类» (ContextEq live) :=
  _root_.Becoming.contextEq_is_grammar_class live

/-- Pointwise exactness theorem (`0` axioms, delegated downward to `Becoming.Frame`). -/
theorem exactSummary_iff_fibers {C S Q : Type} (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t :=
  _root_.Becoming.exactSummary_iff_fibers live q

theorem nonExact_gives_fiberSplit {C S Q : Type} (live : C → S → Prop) (q : S → Q)
    {s t : S} {c : C} (hEq : q s = q t) (hs : live c s) (hnt : ¬ live c t) :
    OplaxHistory.FiberViabilitySplit q (live c) ∧
    ∀ cert : S → Prop, (∀ x y, q x = q y → cert x → cert y) →
      ¬ ((∀ x, live c x → cert x) ∧ (∀ x, cert x → live c x)) :=
  ⟨⟨s, t, hEq, hs, hnt⟩,
   fun cert hResp => (_root_.Becoming.agree_refutes_factorizing_cert (PropU := live c) hEq hs hnt cert hResp).2.2⟩

/-! ## Part 2: General Irreducibility & Anti-Ranking Fortress -/

structure TotalPreorder (S : Type) where
  le : S → S → Prop
  refl : ∀ s, le s s
  trans : ∀ {a b c}, le a b → le b c → le a c
  total : ∀ s t, le s t ∨ le t s

structure Preorder (S : Type) where
  le : S → S → Prop
  refl : ∀ s, le s s
  trans : ∀ {a b c}, le a b → le b c → le a c

def SafeOrder {C S : Type} (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ∀ c s t, le s t → live c s → live c t

def NestedProfiles {C S : Type} (live : C → S → Prop) : Prop :=
  ∀ s t, ContextDominates live s t ∨ ContextDominates live t s

/-- Crossed contexts defeat every context-independent total preorder. -/
theorem crossed_contexts_no_total_safe {C S : Type} (live : C → S → Prop)
    (le : S → S → Prop) (total : ∀ s t, le s t ∨ le t s)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ SafeOrder live le := by
  intro hSafe
  cases total a b with
  | inl hAB => exact hCnB (hSafe c a b hAB hCA)
  | inr hBA => exact hDnA (hSafe d b a hBA hDB)

theorem total_safe_iff_nested_profiles {C S : Type} (live : C → S → Prop) :
    (∃ P : TotalPreorder S, SafeOrder live P.le) ↔ NestedProfiles live := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hSafe⟩ s t
    cases P.total s t with
    | inl hST => exact .inl (fun c hc => hSafe c s t hST hc)
    | inr hTS => exact .inr (fun c hc => hSafe c t s hTS hc)
  · intro hNest
    refine ⟨{ le := ContextDominates live
              refl := fun _ _ h => h
              trans := fun h1 h2 c hc => h2 c (h1 c hc)
              total := hNest }, ?_⟩
    intro c s t hDom hs
    exact hDom c hs

def UpwardClosed {V : Type} (P : TotalPreorder V) (Cert : V → V → Prop) : Prop :=
  ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Cert x1 y1 → Cert x2 y2

/-- Monotone scalar collapse: defeats ANY total-preorder solo score + upward-closed cert. -/
theorem monotone_scalar_collapse {α V : Type}
    (P : TotalPreorder V) (Viab : α → α → Prop)
    {a b : α} (hComp : Viab a b) (hCloneA : ¬ Viab a a) (hCloneB : ¬ Viab b b)
    (J : α → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y)) := by
  intro ⟨hCompC, hSoundC⟩
  have hCab : Cert (J a) (J b) := hCompC a b hComp
  cases P.total (J a) (J b) with
  | inl hAB =>
      have hCbb : Cert (J b) (J b) := hUp (J a) (J b) (J b) (J b) hAB (P.refl (J b)) hCab
      exact hCloneB (hSoundC b b hCbb)
  | inr hBA =>
      have hCaa : Cert (J a) (J a) := hUp (J a) (J a) (J b) (J a) (P.refl (J a)) hBA hCab
      exact hCloneA (hSoundC a a hCaa)

/-- Monotone aggregator collapse: any componentwise-monotone `G : V → V → W` scores some clone at
least as high as the complementary pair `(a, b)`. -/
theorem monotone_aggregator_clone_dominates {α V W : Type}
    (P : TotalPreorder V) (Q : Preorder W) (G : V → V → W)
    (hMono : ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Q.le (G x1 y1) (G x2 y2))
    (J : α → V) (a b : α) :
    Q.le (G (J a) (J b)) (G (J a) (J a)) ∨ Q.le (G (J a) (J b)) (G (J b) (J b)) := by
  cases P.total (J a) (J b) with
  | inl hAB => exact .inr (hMono (J a) (J b) (J b) (J b) hAB (P.refl (J b)))
  | inr hBA => exact .inl (hMono (J a) (J a) (J b) (J a) (P.refl (J a)) hBA)

def PairwiseContextDistinct {C S : Type} (live : C → S → Prop) : List S → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → ¬ ContextEq live x y) ∧ PairwiseContextDistinct live xs

theorem distinct_of_pairwiseContextDistinct {C S : Type} {live : C → S → Prop} :
    ∀ {xs : List S}, PairwiseContextDistinct live xs → Distinct xs
  | [], _ => trivial
  | x :: _, ⟨hApart, hRest⟩ =>
      ⟨fun hMem => hApart x hMem ((contextEq_is_grammar_class live).refl x),
       distinct_of_pairwiseContextDistinct hRest⟩

/-- Constructive `0`-axiom summary lower bound via `Becoming.length_le_of_matched`. -/
theorem exactSummary_card_lower_bound {C S Q : Type} (live : C → S → Prop)
    (q : S → Q) (xs : List S) (codes : List Q)
    (hDistinct : PairwiseContextDistinct live xs)
    (hCover : ∀ x, x ∈ xs → q x ∈ codes)
    (hExact : ExactSummary live q) :
    xs.length ≤ codes.length := by
  have hDist : Distinct xs := distinct_of_pairwiseContextDistinct hDistinct
  have hFib : ∀ s t, q s = q t → ContextEq live s t := (exactSummary_iff_fibers live q).mp hExact
  have hWalk : ∀ {l : List S}, PairwiseContextDistinct live l →
      ∀ a b', a ∈ l → b' ∈ l → ContextEq live a b' → a = b' := by
    intro l
    induction l with
    | nil =>
        intro _ _ _ ha
        exact nomatch ha
    | cons hd tl ih =>
        intro ⟨hHdApart, hTlDist⟩ a b' ha hb' hC
        cases ListTests.mem_cons_iff.mp ha with
        | inl haHd =>
            cases ListTests.mem_cons_iff.mp hb' with
            | inl hbHd => exact haHd.trans hbHd.symm
            | inr hbTl =>
                have hC' : ContextEq live hd b' := haHd ▸ hC
                exact absurd hC' (hHdApart b' hbTl)
        | inr haTl =>
            cases ListTests.mem_cons_iff.mp hb' with
            | inl hbHd =>
                have hC' : ContextEq live hd a :=
                  (contextEq_is_grammar_class live).symm (hbHd ▸ hC)
                exact absurd hC' (hHdApart a haTl)
            | inr hbTl => exact ih hTlDist a b' haTl hbTl hC
  exact length_le_of_matched (S := fun x b => q x = b) hDist
    (fun x hx => ⟨q x, hCover x hx, rfl⟩)
    (fun x y b hx hy hqx hqy => hWalk hDistinct x y hx hy (hFib x y (hqx.trans hqy.symm)))

def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeList n

theorem mem_rangeList_iff {k : Nat} : ∀ {n : Nat}, k ∈ rangeList n ↔ k < n
  | 0 => Iff.intro (fun h => nomatch h) (fun h => absurd h (Nat.not_lt_zero k))
  | n + 1 =>
      Iff.intro
        (fun h => match ListTests.mem_cons_iff.mp h with
          | .inl heq => heq ▸ Nat.lt_succ_self n
          | .inr htl => Nat.lt_trans (mem_rangeList_iff.mp htl) (Nat.lt_succ_self n))
        (fun hlt => match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
          | .inl heq => by
              rw [heq]
              exact .head (rangeList n)
          | .inr hlt' => .tail n (mem_rangeList_iff.mpr hlt'))

theorem distinct_rangeList : ∀ n : Nat, Distinct (rangeList n)
  | 0 => trivial
  | n + 1 => ⟨fun hMem => Nat.lt_irrefl n (mem_rangeList_iff.mp hMem), distinct_rangeList n⟩

theorem rangeList_length : ∀ n : Nat, (rangeList n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (rangeList_length n)

theorem list_find?_some {α : Type} {p : α → Bool} :
    ∀ {l : List α} {y : α}, l.find? p = some y → y ∈ l ∧ p y = true
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      dsimp only [List.find?] at h
      cases hpx : p x with
      | true =>
          rw [hpx] at h
          have hEq := Option.some.inj h
          rw [← hEq]
          exact ⟨.head xs, hpx⟩
      | false =>
          rw [hpx] at h
          obtain ⟨hMem, hPy⟩ := list_find?_some h
          exact ⟨.tail x hMem, hPy⟩

theorem list_find?_none {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.find? p = none → ∀ y, y ∈ l → p y = false
  | [], _, _, hy => nomatch hy
  | x :: xs, h, y, hy => by
      dsimp only [List.find?] at h
      cases hpx : p x with
      | true =>
          rw [hpx] at h
          exact nomatch h
      | false =>
          rw [hpx] at h
          cases ListTests.mem_cons_iff.mp hy with
          | inl hyx => exact hyx ▸ hpx
          | inr hys => exact list_find?_none h y hys

def findCollidingPair (J : Nat → Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | a :: rest =>
      match rest.find? (fun y => Nat.beq (J a) (J y)) with
      | some y => some (a, y)
      | none => findCollidingPair J rest

theorem findCollidingPair_some (J : Nat → Nat) :
    ∀ {l : List Nat} {a b : Nat}, Distinct l → findCollidingPair J l = some (a, b) →
      a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ J a = J b
  | [], _, _, _, h => nomatch h
  | x :: rest, a, b, ⟨hFresh, hDistRest⟩, h => by
      dsimp only [findCollidingPair] at h
      cases hFind : rest.find? (fun y => Nat.beq (J x) (J y)) with
      | some y =>
          rw [hFind] at h
          have hPair := Option.some.inj h
          have hax : x = a := congrArg Prod.fst hPair
          have hby : y = b := congrArg Prod.snd hPair
          have hSome := list_find?_some (p := fun z => Nat.beq (J x) (J z)) hFind
          have hEqJ : J x = J y := eq_of_natBeq hSome.2
          have hNe : x ≠ y := fun hEq => hFresh (hEq ▸ hSome.1)
          rw [← hax, ← hby]
          exact ⟨.head rest, .tail x hSome.1, hNe, hEqJ⟩
      | none =>
          rw [hFind] at h
          obtain ⟨ha, hb, hNe, hEqJ⟩ := findCollidingPair_some J hDistRest h
          exact ⟨.tail x ha, .tail x hb, hNe, hEqJ⟩

theorem findCollidingPair_none (J : Nat → Nat) :
    ∀ {l : List Nat}, findCollidingPair J l = none →
      ∀ a b, a ∈ l → b ∈ l → J a = J b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: rest, h, a, b, ha, hb, hEqJ => by
      dsimp only [findCollidingPair] at h
      cases hFind : rest.find? (fun y => Nat.beq (J x) (J y)) with
      | some y =>
          rw [hFind] at h
          exact nomatch h
      | none =>
          rw [hFind] at h
          have hNoMatch : ∀ y, y ∈ rest → J x ≠ J y := by
            intro y hy hEq
            have hNone := list_find?_none (p := fun z => Nat.beq (J x) (J z)) hFind y hy
            have hBeq : Nat.beq (J x) (J y) = true := hEq ▸ beq_self (J x)
            dsimp only at hNone
            rw [hBeq] at hNone
            exact Bool.noConfusion hNone
          cases ListTests.mem_cons_iff.mp ha with
          | inl hax =>
              cases ListTests.mem_cons_iff.mp hb with
              | inl hbx => exact hax.trans hbx.symm
              | inr hbrest =>
                  have hEq' : J x = J b := hax ▸ hEqJ
                  exact absurd hEq' (hNoMatch b hbrest)
          | inr harest =>
              cases ListTests.mem_cons_iff.mp hb with
              | inl hbx =>
                  have hEq' : J x = J a := hbx ▸ hEqJ.symm
                  exact absurd hEq' (hNoMatch a harest)
              | inr hbrest =>
                  exact findCollidingPair_none J h a b harest hbrest hEqJ

/-- Constructive `0`-axiom pigeonhole for `J : Nat → Nat` bounded below `M`. -/
theorem nat_pigeonhole_bounded (M : Nat) (J : Nat → Nat) (hBound : ∀ i, i ≤ M → J i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ J i = J j := by
  let xs : List Nat := rangeList (M + 1)
  let codes : List Nat := rangeList M
  cases hColl : findCollidingPair J xs with
  | some p =>
      obtain ⟨ha, hb, hNe, hEqJ⟩ := findCollidingPair_some J (distinct_rangeList (M + 1)) hColl
      have haLe : p.1 ≤ M := Nat.le_of_lt_succ (mem_rangeList_iff.mp ha)
      have hbLe : p.2 ≤ M := Nat.le_of_lt_succ (mem_rangeList_iff.mp hb)
      cases Nat.lt_or_ge p.1 p.2 with
      | inl hLt => exact ⟨p.1, p.2, hLt, hbLe, hEqJ⟩
      | inr hGe =>
          cases Nat.eq_or_lt_of_le hGe with
          | inl hEq => exact absurd hEq.symm hNe
          | inr hGt => exact ⟨p.2, p.1, hGt, haLe, hEqJ.symm⟩
  | none =>
      have hInj := findCollidingPair_none J hColl
      have hCov : ∀ x, x ∈ xs → ∃ c, c ∈ codes ∧ J x = c := by
        intro x hx
        have hxLe : x ≤ M := Nat.le_of_lt_succ (mem_rangeList_iff.mp hx)
        exact ⟨J x, mem_rangeList_iff.mpr (hBound x hxLe), rfl⟩
      have hLen : xs.length ≤ codes.length :=
        length_le_of_matched (S := fun x c => J x = c) (distinct_rangeList (M + 1)) hCov
          (fun x y _ hx hy hqx hqy => hInj x y hx hy (hqx.trans hqy.symm))
      rw [rangeList_length (M + 1), rangeList_length M] at hLen
      exact absurd hLen (Nat.not_le_of_gt (Nat.lt_succ_self M))

/-- Finite-code complementarity wall: any `M`-valued solo code on `M + 1` pairwise complementary
lineages merges some `i < j`, refuting every `Cert : Nat → Nat → Prop` via `SeamLoop`. -/
theorem finite_code_complementarity_wall {α : Type} (Viab : α → α → Prop)
    (L : Nat → α) (hDiff : ∀ i j, i ≠ j → Viab (L i) (L j)) (hSame : ∀ i, ¬ Viab (L i) (L i))
    (M : Nat) (J : Nat → Nat) (hRange : ∀ i, i ≤ M → J i < M)
    (Cert : Nat → Nat → Prop) :
    ¬ ((∀ i j, Viab (L i) (L j) → Cert (J i) (J j)) ∧
       (∀ i j, Cert (J i) (J j) → Viab (L i) (L j))) := by
  intro ⟨hComp, hSound⟩
  obtain ⟨i, j, hLt, _, hEqJ⟩ := nat_pigeonhole_bounded M J hRange
  have hNe : i ≠ j := Naturals.ne_of_lt hLt
  have hVia : Viab (L i) (L j) := hDiff i j hNe
  have hNot : ¬ Viab (L i) (L i) := hSame i
  let fCert : Nat → Prop := fun k => Cert (J i) (J k)
  have hResp : ∀ x y, J x = J y → fCert x → fCert y := by
    intro x y hxy hx
    dsimp only [fCert] at hx ⊢
    rw [← hxy]
    exact hx
  have hBus := _root_.Becoming.agree_refutes_factorizing_cert
    (Agree := fun x y => J x = J y) (PropU := fun k => Viab (L i) (L k))
    hEqJ.symm hVia hNot fCert hResp
  exact hBus.2.2 ⟨fun k hk => hComp i k hk, fun k hk => hSound i k hk⟩

/-! ## Part 3: Conservative Exposure, No Corpse Shielding, and Symmetric Pooling Boundary -/

structure OpenSys (E : Type) where
  S : Type
  adm : E → Prop
  next : S → E → S
  guard : S → Prop

def mfoldStep {E : Type} (A : OpenSys E) (route : E → List A.S → List E)
    (ss : List A.S) (e : E) : List A.S :=
  List.zipWith A.next ss (route e ss)

def allGuard {E : Type} (A : OpenSys E) (ss : List A.S) : Prop :=
  ∀ s, s ∈ ss → A.guard s

theorem mem_zipWith_of_mem_left {α β γ : Type} (f : α → β → γ) :
    ∀ {xs : List α} {ys : List β} {y : β}, xs.length = ys.length → y ∈ ys →
      ∃ x, f x y ∈ List.zipWith f xs ys
  | [], [], _, _, hy => nomatch hy
  | _ :: _, [], _, hLen, _ => Nat.noConfusion hLen
  | [], _ :: _, _, hLen, _ => Nat.noConfusion hLen
  | x :: _, _ :: _, _, hLen, hy0 =>
      match ListTests.mem_cons_iff.mp hy0 with
      | .inl heq => ⟨x, heq ▸ .head _⟩
      | .inr htl =>
          let ⟨x', hx'⟩ := mem_zipWith_of_mem_left f (Nat.succ.inj hLen) htl
          ⟨x', .tail _ hx'⟩

/-- Exposure conservation kills every `m`-fold monoculture (`1 ≤ m`) when a single intolerant
channel is exposed to shock `e0`. -/
theorem conservative_mfold_clone_impossible {E : Type} (A : OpenSys E)
    (stress : E → Nat → Nat) (c : Nat)
    (hIntol : ∀ s e, 1 ≤ stress e c → ¬ A.guard (A.next s e))
    {e0 : E} (hAdm : A.adm e0) (hShock : 1 ≤ stress e0 c)
    (route : E → List A.S → List E)
    (hLen : ∀ e ss, (route e ss).length = ss.length)
    (hCons : ∀ e ss, stress e c ≤ sumList (route e ss) (fun e' => stress e' c))
    {ss : List A.S} (_hNonempty : 1 ≤ ss.length) :
    ¬ Viability.Kernel (Viability.disturbed (mfoldStep A route) A.adm) (allGuard A) ss := by
  intro hKern
  have hLen0 : ss.length = (route e0 ss).length := (hLen e0 ss).symm
  have hSumPos : 1 ≤ sumList (route e0 ss) (fun e' => stress e' c) :=
    Nat.le_trans hShock (hCons e0 ss)
  obtain ⟨e', hMemE, hStress⟩ := exists_pos_of_pos_sumList hSumPos
  obtain ⟨s, hMemNext⟩ := mem_zipWith_of_mem_left A.next hLen0 hMemE
  have hReach : Reach (Viability.disturbed (mfoldStep A route) A.adm) ss (mfoldStep A route ss e0) :=
    Reach.of_step (a := e0) ⟨hAdm, rfl⟩
  have hGuardNext : A.guard (A.next s e') := hKern (mfoldStep A route ss e0) hReach _ hMemNext
  exact hIntol s e' hStress hGuardNext

/-- Two-component coupler with exposure conservation and No Corpse Shielding (fixing Catch 1). -/
structure TwoCoupler (E : Type) (A B : OpenSys E) (stress : E → Nat → Nat) where
  toA : E → A.S → B.S → E
  toB : E → A.S → B.S → E
  conserves : ∀ e sA sB c, stress e c ≤ stress (toA e sA sB) c + stress (toB e sA sB) c
  noCorpseA : ∀ e sA sB c, ¬ B.guard sB → stress e c ≤ stress (toA e sA sB) c
  noCorpseB : ∀ e sA sB c, ¬ A.guard sA → stress e c ≤ stress (toB e sA sB) c

theorem twoCoupler_dead_partner_exposes {E : Type} {A B : OpenSys E}
    {stress : E → Nat → Nat} (Φ : TwoCoupler E A B stress)
    {e : E} {sA : A.S} {sB : B.S} {c : Nat}
    (hDeadB : ¬ B.guard sB) (hShock : 1 ≤ stress e c) :
    1 ≤ stress (Φ.toA e sA sB) c :=
  Nat.le_trans hShock (Φ.noCorpseA e sA sB c hDeadB)

/-- Explicit boundary (Astra counterexample): identical consumers CAN rescue each other via
symmetric resource pooling without component-type asymmetry. -/
theorem symmetric_harvest_pooling_rescues :
    (∀ r0 : Nat, ∃ t : Nat, ∀ r : Nat → Nat, r 0 = r0 →
      (∀ k, r (k + 1) + 1 = r k) → ¬ (1 ≤ r t)) ∧
    (∃ r1 r2 : Nat → Nat, r1 0 = 1 ∧ r2 0 = 1 ∧
      ∀ (h : Nat → Bool) (t : Nat),
        let h1 := fun k => if h k then 2 else 0
        let h2 := fun k => if h k then 0 else 2
        1 ≤ r1 t ∧ 1 ≤ r2 t ∧
        r1 (t + 1) + 1 = r1 t + (h1 t + h2 t) / 2 ∧
        r2 (t + 1) + 1 = r2 t + (h1 t + h2 t) / 2) := by
  refine ⟨?_, ?_⟩
  · intro r0
    refine ⟨r0, ?_⟩
    intro r hr0 hStep hAlive
    have hInv : ∀ k, r k + k = r0 := by
      intro k
      induction k with
      | zero => exact hr0
      | succ k ih =>
          have hS : r (k + 1) + 1 = r k := hStep k
          calc r (k + 1) + (k + 1) = (r (k + 1) + k) + 1 := (Nat.add_assoc _ k 1).symm
            _ = (r (k + 1) + 1) + k := Nat.add_right_comm _ k 1
            _ = r k + k := congrArg (· + k) hS
            _ = r0 := ih
    have hEq := hInv r0
    have hLe : r r0 + r0 ≤ r0 := Nat.le_of_eq hEq
    have hPos : r0 + 1 ≤ r r0 + r0 := Nat.add_comm 1 r0 ▸ Nat.add_le_add_right hAlive r0
    exact Nat.not_lt_of_le (Nat.le_trans hPos hLe) (Nat.lt_succ_self r0)
  · refine ⟨fun _ => 1, fun _ => 1, rfl, rfl, ?_⟩
    intro h t
    refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_⟩ <;>
    · dsimp only
      cases h t <;> rfl

/-! ## Part 4: Causal Resource-Accounted CrossSupplying Engine -/

def getNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getNat xs i

def allWords : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | d + 1, m => (rangeList (m + 1)).flatMap (fun v => (allWords d m).map (v :: ·))

theorem length_flatMap_const {α β : Type} {f : α → List β} {k : Nat} :
    ∀ {xs : List α}, (∀ a, a ∈ xs → (f a).length = k) → (xs.flatMap f).length = xs.length * k
  | [], _ => (Nat.zero_mul k).symm
  | a :: rest, hEach => by
      have hRest := length_flatMap_const (xs := rest) (fun x hx => hEach x (.tail a hx))
      have hStep : ((a :: rest).flatMap f).length = (f a ++ rest.flatMap f).length := rfl
      rw [hStep, ListTests.length_append, hEach a (.head rest), hRest]
      exact ((Nat.succ_mul rest.length k).trans (Nat.add_comm (rest.length * k) k)).symm

theorem allWords_length (d m : Nat) : (allWords d m).length = (m + 1) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp only [allWords]
      have hEach : ∀ v, v ∈ rangeList (m + 1) → ((allWords d m).map (v :: ·)).length = (m + 1) ^ d := by
        intro v _
        rw [length_map, ih]
      rw [length_flatMap_const hEach, rangeList_length (m + 1), Nat.pow_succ, Nat.mul_comm]

theorem distinct_append_flatMap : ∀ {xs : List Nat} {f : Nat → List (List Nat)},
    Distinct xs → (∀ a, a ∈ xs → Distinct (f a)) →
    (∀ a a' b, a ∈ xs → a' ∈ xs → a ≠ a' → b ∈ f a → ¬ b ∈ f a') →
    Distinct (xs.flatMap f)
  | [], _, _, _, _ => trivial
  | a :: rest, _, ⟨hFresh, hDistRest⟩, hEach, hDisj =>
      distinct_append (hEach a (.head rest))
        (distinct_append_flatMap hDistRest (fun x hx => hEach x (.tail a hx))
          (fun x y b hx hy => hDisj x y b (.tail a hx) (.tail a hy)))
        (fun b hb hMemRest =>
          let ⟨a', ha', hb'⟩ := mem_flatMap_iff.mp hMemRest
          have hNe : a ≠ a' := fun hEq => hFresh (hEq ▸ ha')
          hDisj a a' b (.head rest) (.tail a ha') hNe hb hb')

theorem allWords_distinct (d m : Nat) : Distinct (allWords d m) := by
  induction d with
  | zero =>
      dsimp only [allWords, Distinct]
      exact And.intro (fun h => nomatch h) True.intro
  | succ d ih =>
      dsimp only [allWords]
      refine distinct_append_flatMap (distinct_rangeList (m + 1)) ?_ ?_
      · intro v _
        exact distinct_map_on (fun w1 w2 _ _ hEq => (List.cons.inj hEq).2) ih
      · intro v1 v2 w _ _ hNe hIn1 hIn2
        obtain ⟨w1, _, hEq1⟩ := preimage_of_mem_map hIn1
        obtain ⟨w2, _, hEq2⟩ := preimage_of_mem_map hIn2
        have hEqCons : v1 :: w1 = v2 :: w2 := hEq1.trans hEq2.symm
        exact hNe (List.cons.inj hEqCons).1

theorem allWords_mem_iff : ∀ {d m : Nat} {w : List Nat},
    w ∈ allWords d m ↔ w.length = d ∧ ∀ i, i < d → getNat w i ≤ m
  | 0, _, w =>
      Iff.intro
        (fun hw => match ListTests.mem_cons_iff.mp hw with
          | .inl heq => ⟨congrArg List.length heq, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
          | .inr h => nomatch h)
        (fun ⟨hLen, _⟩ => match w, hLen with | [], _ => .head _)
  | d + 1, m, w =>
      ⟨fun hw => by
        obtain ⟨v, hv, hMap⟩ := mem_flatMap_iff.mp hw
        obtain ⟨tl, htl, hEq⟩ := preimage_of_mem_map hMap
        have hTail := (allWords_mem_iff (d := d) (m := m) (w := tl)).mp htl
        have hvLe : v ≤ m := Nat.le_of_lt_succ (mem_rangeList_iff.mp hv)
        rw [← hEq]
        refine ⟨congrArg Nat.succ hTail.1, ?_⟩
        intro i hi
        cases i with
        | zero => exact hvLe
        | succ i' => exact hTail.2 i' (Nat.lt_of_succ_lt_succ hi),
       fun ⟨hLen, hBnd⟩ => by
        cases w with
        | nil => exact absurd hLen Nat.noConfusion
        | cons v tl =>
            have hTailLen : tl.length = d := Nat.succ.inj hLen
            have hvLe : v ≤ m := hBnd 0 (Nat.succ_pos d)
            have hTailBnd : ∀ i, i < d → getNat tl i ≤ m :=
              fun i hi => hBnd (i + 1) (Nat.succ_lt_succ hi)
            have htl : tl ∈ allWords d m :=
              (allWords_mem_iff (d := d) (m := m) (w := tl)).mpr ⟨hTailLen, hTailBnd⟩
            have hv : v ∈ rangeList (m + 1) := mem_rangeList_iff.mpr (Nat.lt_succ_of_le hvLe)
            exact mem_flatMap_iff.mpr ⟨v, hv, ListTests.mem_map_iff.mpr ⟨tl, htl, rfl⟩⟩⟩

/-- Causal debit-before-credit crossfeeding run (`1` unit of `b` per round for A, `q` units of `a_i`
per round for B). -/
structure CrossSupplyRun (u : List Nat) (i q : Nat) where
  rA_b : Nat → Nat
  rB_a : Nat → Nat
  sendA : Nat → Nat
  sendB : Nat → Nat
  stepOk : ∀ t,
    1 ≤ rA_b t ∧ q ≤ rB_a t ∧
    sendA t ≤ getNat u i ∧ sendB t ≤ 1 ∧
    rA_b (t + 1) + 1 = rA_b t + sendB t ∧
    rB_a (t + 1) + q = rB_a t + sendA t

def CrossSupplyLive (ctx : Nat × Nat) (u : List Nat) : Prop :=
  Nonempty (CrossSupplyRun u ctx.1 ctx.2)

structure SoloRunA where
  rA_b : Nat → Nat
  stepOk : ∀ t, 1 ≤ rA_b t ∧ rA_b (t + 1) + 1 = rA_b t

structure SoloRunB (q : Nat) where
  rB_a : Nat → Nat
  stepOk : ∀ t, q ≤ rB_a t ∧ rB_a (t + 1) + q = rB_a t

theorem crossSupply_solo_exhausts :
    (¬ Nonempty SoloRunA) ∧ (∀ q, 0 < q → ¬ Nonempty (SoloRunB q)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨run⟩
    have hInv : ∀ t, run.rA_b t + t = run.rA_b 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          calc run.rA_b (t + 1) + (t + 1) = (run.rA_b (t + 1) + t) + 1 := (Nat.add_assoc _ t 1).symm
            _ = (run.rA_b (t + 1) + 1) + t := Nat.add_right_comm _ t 1
            _ = run.rA_b t + t := congrArg (· + t) (run.stepOk t).2
            _ = run.rA_b 0 := ih
    have hLe : run.rA_b (run.rA_b 0) + run.rA_b 0 ≤ run.rA_b 0 := Nat.le_of_eq (hInv (run.rA_b 0))
    have hPos : run.rA_b 0 + 1 ≤ run.rA_b (run.rA_b 0) + run.rA_b 0 :=
      Nat.add_comm 1 (run.rA_b 0) ▸ Nat.add_le_add_right (run.stepOk (run.rA_b 0)).1 (run.rA_b 0)
    exact Nat.not_lt_of_le (Nat.le_trans hPos hLe) (Nat.lt_succ_self (run.rA_b 0))
  · intro q hq ⟨run⟩
    have hInv : ∀ t, run.rB_a t + t * q = run.rB_a 0 := by
      intro t
      induction t with
      | zero =>
          rw [Nat.zero_mul, Nat.add_zero]
      | succ t ih =>
          calc run.rB_a (t + 1) + (t + 1) * q
              = run.rB_a (t + 1) + (t * q + q) := congrArg (run.rB_a (t + 1) + ·) (Nat.succ_mul t q)
            _ = (run.rB_a (t + 1) + t * q) + q := (Nat.add_assoc _ (t * q) q).symm
            _ = (run.rB_a (t + 1) + q) + t * q := Nat.add_right_comm _ (t * q) q
            _ = run.rB_a t + t * q := congrArg (· + t * q) (run.stepOk t).2
            _ = run.rB_a 0 := ih
    have hEq := hInv (run.rB_a 0)
    have hMul : run.rB_a 0 ≤ run.rB_a 0 * q := by
      calc run.rB_a 0 = run.rB_a 0 * 1 := (Nat.mul_one _).symm
        _ ≤ run.rB_a 0 * q := Nat.mul_le_mul_left _ hq
    have hLe : run.rB_a (run.rB_a 0) + run.rB_a 0 ≤ run.rB_a 0 :=
      Nat.le_trans (Nat.add_le_add_left hMul _) (Nat.le_of_eq hEq)
    have hQ : 1 ≤ run.rB_a (run.rB_a 0) := Nat.le_trans hq (run.stepOk (run.rB_a 0)).1
    have hPos : run.rB_a 0 + 1 ≤ run.rB_a (run.rB_a 0) + run.rB_a 0 :=
      Nat.add_comm 1 (run.rB_a 0) ▸ Nat.add_le_add_right hQ (run.rB_a 0)
    exact Nat.not_lt_of_le (Nat.le_trans hPos hLe) (Nat.lt_succ_self (run.rB_a 0))

/-- Exact crossfeeding theorem: mutual causal viability holds iff `q ≤ getNat u i`. -/
theorem crossSupply_context_iff (u : List Nat) (i q : Nat) (hq : 0 < q) :
    CrossSupplyLive (i, q) u ↔ q ≤ getNat u i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨run⟩
    cases Nat.lt_or_ge (getNat u i) q with
    | inr hGe => exact hGe
    | inl hLt =>
        have hδ : 1 ≤ q - getNat u i := SupportGated.sub_pos_of_lt hLt
        have hInv : ∀ t, run.rB_a t + t * (q - getNat u i) ≤ run.rB_a 0 := by
          intro t
          induction t with
          | zero =>
              rw [Nat.zero_mul, Nat.add_zero]
              exact Nat.le_refl _
          | succ t ih =>
              have hStep := run.stepOk t
              have hSend : run.sendA t + (q - getNat u i) ≤ q := by
                have h1 : run.sendA t + (q - getNat u i) ≤ getNat u i + (q - getNat u i) :=
                  Nat.add_le_add_right hStep.2.2.1 (q - getNat u i)
                have h2 : getNat u i + (q - getNat u i) = q := add_sub_of_le (Nat.le_of_lt hLt)
                exact Nat.le_trans h1 (Nat.le_of_eq h2)
              have hDrop : run.rB_a (t + 1) + (q - getNat u i) ≤ run.rB_a t := by
                have hBal : run.rB_a (t + 1) + q = run.rB_a t + run.sendA t := hStep.2.2.2.2.2
                have hSum1 : run.rB_a (t + 1) + q + (q - getNat u i) ≤ run.rB_a t + q := by
                  rw [hBal, Nat.add_assoc]
                  exact Nat.add_le_add_left hSend (run.rB_a t)
                have hSum2 : run.rB_a (t + 1) + (q - getNat u i) + q ≤ run.rB_a t + q :=
                  Nat.add_right_comm (run.rB_a (t + 1)) (q - getNat u i) q ▸ hSum1
                exact le_of_add_le_add_right q hSum2
              calc run.rB_a (t + 1) + (t + 1) * (q - getNat u i)
                  = run.rB_a (t + 1) + (t * (q - getNat u i) + (q - getNat u i)) :=
                      congrArg (run.rB_a (t + 1) + ·) (Nat.succ_mul t (q - getNat u i))
                _ = (run.rB_a (t + 1) + t * (q - getNat u i)) + (q - getNat u i) :=
                    (Nat.add_assoc _ (t * (q - getNat u i)) (q - getNat u i)).symm
                _ = (run.rB_a (t + 1) + (q - getNat u i)) + t * (q - getNat u i) :=
                    Nat.add_right_comm _ (t * (q - getNat u i)) (q - getNat u i)
                _ ≤ run.rB_a t + t * (q - getNat u i) :=
                    Nat.add_le_add_right hDrop (t * (q - getNat u i))
                _ ≤ run.rB_a 0 := ih
        have hMul : run.rB_a 0 ≤ run.rB_a 0 * (q - getNat u i) := by
          calc run.rB_a 0 = run.rB_a 0 * 1 := (Nat.mul_one _).symm
            _ ≤ run.rB_a 0 * (q - getNat u i) := Nat.mul_le_mul_left _ hδ
        have hLe : run.rB_a (run.rB_a 0) + run.rB_a 0 ≤ run.rB_a 0 :=
          Nat.le_trans (Nat.add_le_add_left hMul _) (hInv (run.rB_a 0))
        have hPos : run.rB_a 0 + 1 ≤ run.rB_a (run.rB_a 0) + run.rB_a 0 :=
          Nat.add_comm 1 (run.rB_a 0) ▸
            Nat.add_le_add_right (Nat.le_trans hq (run.stepOk (run.rB_a 0)).2.1) (run.rB_a 0)
        exact absurd (Nat.le_trans hPos hLe) (Nat.not_lt_of_le (Nat.le_refl _))
  · intro hGe
    refine ⟨{ rA_b := fun _ => 1
              rB_a := fun _ => q
              sendA := fun _ => q
              sendB := fun _ => 1
              stepOk := fun _ => ⟨Nat.le_refl 1, Nat.le_refl q, hGe, Nat.le_refl 1, rfl, rfl⟩ }⟩

theorem crossSupply_dominance_iff_pointwise (u v : List Nat) :
    (∀ ctx, 0 < ctx.2 → CrossSupplyLive ctx v → CrossSupplyLive ctx u) ↔
      ∀ i, getNat v i ≤ getNat u i := by
  refine ⟨?_, ?_⟩
  · intro hDom i
    cases Nat.eq_zero_or_pos (getNat v i) with
    | inl hZero => exact hZero ▸ Nat.zero_le _
    | inr hPos =>
        have hLiveV : CrossSupplyLive (i, getNat v i) v :=
          (crossSupply_context_iff v i (getNat v i) hPos).mpr (Nat.le_refl _)
        exact (crossSupply_context_iff u i (getNat v i) hPos).mp (hDom (i, getNat v i) hPos hLiveV)
  · intro hPt ctx hq hLiveV
    have hLeV := (crossSupply_context_iff v ctx.1 ctx.2 hq).mp hLiveV
    exact (crossSupply_context_iff u ctx.1 ctx.2 hq).mpr (Nat.le_trans hLeV (hPt ctx.1))

theorem crossSupply_anti_ranking (le : List Nat → List Nat → Prop)
    (total : ∀ u v, le u v ∨ le v u) :
    ¬ SafeOrder CrossSupplyLive le := by
  let a : List Nat := [1, 0]
  let b : List Nat := [0, 1]
  have hCA : CrossSupplyLive (0, 1) a := (crossSupply_context_iff a 0 1 (Nat.succ_pos 0)).mpr (Nat.le_refl 1)
  have hCnB : ¬ CrossSupplyLive (0, 1) b := fun h =>
    Nat.not_succ_le_zero 0 ((crossSupply_context_iff b 0 1 (Nat.succ_pos 0)).mp h)
  have hDB : CrossSupplyLive (1, 1) b := (crossSupply_context_iff b 1 1 (Nat.succ_pos 0)).mpr (Nat.le_refl 1)
  have hDnA : ¬ CrossSupplyLive (1, 1) a := fun h =>
    Nat.not_succ_le_zero 0 ((crossSupply_context_iff a 1 1 (Nat.succ_pos 0)).mp h)
  exact crossed_contexts_no_total_safe CrossSupplyLive le total hCA hCnB hDB hDnA

theorem getNat_eq_of_lt_length : ∀ {u v : List Nat} {d : Nat},
    u.length = d → v.length = d → (∀ i, i < d → getNat u i = getNat v i) → u = v
  | [], [], 0, _, _, _ => rfl
  | [], _ :: _, 0, _, hV, _ => Nat.noConfusion hV
  | _ :: _, [], 0, hU, _, _ => Nat.noConfusion hU
  | [], _, _ + 1, hU, _, _ => Nat.noConfusion hU
  | _, [], _ + 1, _, hV, _ => Nat.noConfusion hV
  | x :: xs, y :: ys, d + 1, hU, hV, hEq => by
      have hHead : x = y := hEq 0 (Nat.succ_pos d)
      have hTail : xs = ys :=
        getNat_eq_of_lt_length (Nat.succ.inj hU) (Nat.succ.inj hV)
          (fun i hi => hEq (i + 1) (Nat.succ_lt_succ hi))
      rw [hHead, hTail]

/-- Sharp exponential interface bound `(m + 1) ^ d`: lower bound AND constructive attainment. -/
theorem crossSupply_exact_summary_sharp_bound (d m : Nat) (_hm : 1 ≤ m) :
    (∀ {Q : Type} (q : List Nat → Q) (codes : List Q),
      (∀ w, w ∈ allWords d m → q w ∈ codes) →
      ExactSummary (fun (ctx : Nat × Nat) (u : List Nat) =>
        ctx.1 < d ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧ CrossSupplyLive ctx u) q →
      (m + 1) ^ d ≤ codes.length) ∧
    (ExactSummary (fun (ctx : Nat × Nat) (u : List Nat) =>
        ctx.1 < d ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧ CrossSupplyLive ctx u) (fun u => u) ∧
      (∀ w, w ∈ allWords d m → w ∈ allWords d m) ∧
      (allWords d m).length = (m + 1) ^ d) := by
  let liveD : Nat × Nat → List Nat → Prop := fun ctx u =>
    ctx.1 < d ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧ CrossSupplyLive ctx u
  refine ⟨?_, ?_⟩
  · intro Q q codes hCover hExact
    have hDistCtx : ∀ {xs : List (List Nat)}, Distinct xs → (∀ w, w ∈ xs → w ∈ allWords d m) →
        PairwiseContextDistinct liveD xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x rest ih =>
          intro ⟨hFresh, hDistRest⟩ hIn
          refine ⟨?_, ih hDistRest (fun y hy => hIn y (.tail x hy))⟩
          intro y hy hCtx
          have hxMem := (allWords_mem_iff (d := d) (m := m) (w := x)).mp (hIn x (.head rest))
          have hyMem := (allWords_mem_iff (d := d) (m := m) (w := y)).mp (hIn y (.tail x hy))
          have hAllGet : ∀ i, i < d → getNat x i = getNat y i := by
            intro i hi
            cases Nat.lt_or_ge (getNat x i) (getNat y i) with
            | inl hLt =>
                have hyPos : 0 < getNat y i := Nat.lt_of_le_of_lt (Nat.zero_le _) hLt
                have hyLe : getNat y i ≤ m := hyMem.2 i hi
                have hyLive : liveD (i, getNat y i) y :=
                  ⟨hi, hyPos, hyLe, (crossSupply_context_iff y i (getNat y i) hyPos).mpr (Nat.le_refl _)⟩
                have hxLive := (hCtx (i, getNat y i)).mpr hyLive
                have hLeX := (crossSupply_context_iff x i (getNat y i) hyPos).mp hxLive.2.2.2
                exact absurd hLt (Nat.not_lt_of_le hLeX)
            | inr hGe =>
                cases Nat.eq_or_lt_of_le hGe with
                | inl hEq => exact hEq.symm
                | inr hGt =>
                    have hxPos : 0 < getNat x i := Nat.lt_of_le_of_lt (Nat.zero_le _) hGt
                    have hxLe : getNat x i ≤ m := hxMem.2 i hi
                    have hxLive : liveD (i, getNat x i) x :=
                      ⟨hi, hxPos, hxLe, (crossSupply_context_iff x i (getNat x i) hxPos).mpr (Nat.le_refl _)⟩
                    have hyLive := (hCtx (i, getNat x i)).mp hxLive
                    have hLeY := (crossSupply_context_iff y i (getNat x i) hxPos).mp hyLive.2.2.2
                    exact absurd hGt (Nat.not_lt_of_le hLeY)
          have hEqXY : x = y := getNat_eq_of_lt_length hxMem.1 hyMem.1 hAllGet
          exact hFresh (hEqXY ▸ hy)
    have hLen : (allWords d m).length ≤ codes.length :=
      exactSummary_card_lower_bound liveD q (allWords d m) codes
        (hDistCtx (allWords_distinct d m) (fun _ hw => hw)) hCover hExact
    rw [allWords_length d m] at hLen
    exact hLen
  · refine ⟨⟨fun ctx u => liveD ctx u, fun _ _ => ⟨fun h => h, fun h => h⟩⟩,
      fun _ hw => hw, allWords_length d m⟩

/-- Causal pathology corollary: withdrawing export stops partner `B_{i, q}` in finite time,
halting return `sendB`, which then drains the withdrawer `A` after another finite interval. -/
theorem crossSupply_withdrawal_kills_both (q T0 rB0 rA0 : Nat) (hq : 0 < q)
    (rA_b rB_a sendA sendB : Nat → Nat)
    (hBalB : ∀ t, rB_a (t + 1) + q = rB_a t + sendA t)
    (hBalA : ∀ t, rA_b (t + 1) + 1 = rA_b t + sendB t)
    (hWithdrawn : ∀ t, T0 ≤ t → sendA t = 0)
    (_hNoAltB : ∀ t, rB_a t < q → sendB t = 0)
    (hrB0 : rB_a T0 = rB0) :
    (∃ tB, T0 ≤ tB ∧ rB_a tB < q) ∧
    (∀ T1, T0 ≤ T1 → (∀ t, T1 ≤ t → sendB t = 0) → rA_b T1 = rA0 →
      ∃ tA, T1 ≤ tA ∧ ¬ (1 ≤ rA_b tA)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨T0 + rB0, Nat.le_add_right T0 rB0, ?_⟩
    have hInvB : ∀ d, rB_a (T0 + d) + d * q = rB0 := by
      intro d
      induction d with
      | zero =>
          rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
          exact hrB0
      | succ d ih =>
          have hS0 : sendA (T0 + d) = 0 := hWithdrawn (T0 + d) (Nat.le_add_right T0 d)
          have hStep : rB_a (T0 + (d + 1)) + q = rB_a (T0 + d) := by
            have hb := hBalB (T0 + d)
            rw [hS0, Nat.add_zero] at hb
            exact hb
          calc rB_a (T0 + (d + 1)) + (d + 1) * q
              = rB_a (T0 + (d + 1)) + (d * q + q) :=
                  congrArg (rB_a (T0 + (d + 1)) + ·) (Nat.succ_mul d q)
            _ = (rB_a (T0 + (d + 1)) + d * q) + q := (Nat.add_assoc _ (d * q) q).symm
            _ = (rB_a (T0 + (d + 1)) + q) + d * q := Nat.add_right_comm _ (d * q) q
            _ = rB_a (T0 + d) + d * q := congrArg (· + d * q) hStep
            _ = rB0 := ih
    have hEq := hInvB rB0
    have hMul : rB0 ≤ rB0 * q := by
      calc rB0 = rB0 * 1 := (Nat.mul_one _).symm
        _ ≤ rB0 * q := Nat.mul_le_mul_left _ hq
    cases Nat.lt_or_ge (rB_a (T0 + rB0)) q with
    | inl hLt => exact hLt
    | inr hGe =>
        cases rB0 with
        | zero =>
            rw [Nat.zero_mul, Nat.add_zero] at hEq
            have h0 : rB_a T0 = 0 := hEq
            exact absurd (h0 ▸ hGe) (Nat.not_le_of_gt hq)
        | succ rB0' =>
            have hPos : (rB0' + 1) + 1 ≤ rB_a (T0 + (rB0' + 1)) + (rB0' + 1) * q :=
              Nat.add_comm 1 (rB0' + 1) ▸ Nat.add_le_add (Nat.le_trans hq hGe) hMul
            exact absurd (Nat.le_trans hPos (Nat.le_of_eq hEq)) (Nat.not_lt_of_le (Nat.le_refl _))
  · intro T1 _ hZeroB hrA1
    refine ⟨T1 + rA0, Nat.le_add_right T1 rA0, ?_⟩
    have hInvA : ∀ d, rA_b (T1 + d) + d = rA0 := by
      intro d
      induction d with
      | zero =>
          rw [Nat.add_zero, Nat.add_zero]
          exact hrA1
      | succ d ih =>
          have hS0 : sendB (T1 + d) = 0 := hZeroB (T1 + d) (Nat.le_add_right T1 d)
          have hStep : rA_b (T1 + (d + 1)) + 1 = rA_b (T1 + d) := by
            have hb := hBalA (T1 + d)
            rw [hS0, Nat.add_zero] at hb
            exact hb
          calc rA_b (T1 + (d + 1)) + (d + 1)
              = (rA_b (T1 + (d + 1)) + d) + 1 := (Nat.add_assoc _ d 1).symm
            _ = (rA_b (T1 + (d + 1)) + 1) + d := Nat.add_right_comm _ d 1
            _ = rA_b (T1 + d) + d := congrArg (· + d) hStep
            _ = rA0 := ih
    intro hAlive
    have hLe : rA_b (T1 + rA0) + rA0 ≤ rA0 := Nat.le_of_eq (hInvA rA0)
    have hPos : rA0 + 1 ≤ rA_b (T1 + rA0) + rA0 :=
      Nat.add_comm 1 rA0 ▸ Nat.add_le_add_right hAlive rA0
    exact Nat.not_lt_of_le (Nat.le_trans hPos hLe) (Nat.lt_succ_self rA0)

/-- Information-class obstruction: no single controller action works across an unresolved
information class `B` whose safe-action intersection is empty. -/
theorem rigid_info_empty_intersection_fails {X Act : Type} (B : X → Prop) (SafeAct : X → Act → Prop)
    (hEmpty : ∀ a : Act, ∃ x, B x ∧ ¬ SafeAct x a) :
    ¬ ∃ ctrl : Act, ∀ x, B x → SafeAct x ctrl := by
  rintro ⟨ctrl, hSafe⟩
  obtain ⟨x, hx, hNot⟩ := hEmpty ctrl
  exact hNot (hSafe x hx)

/-! ## Part 5: Constructive Resource-Accounted Recursive Catalytic Hierarchy -/

def evalStages (avail : Nat → Prop) : List Nat → (Nat → Prop)
  | [] => avail
  | s :: rest => evalStages (fun t => avail t ∨ (avail s ∧ t = s + 1)) rest

theorem evalStages_reach_bound : ∀ (steps : List Nat) (avail : Nat → Prop) (bound : Nat),
    (∀ t, avail t → t ≤ bound) → ∀ t, evalStages avail steps t → t ≤ bound + steps.length
  | [], avail, bound, hBnd, t, ht => hBnd t ht
  | s :: rest, avail, bound, hBnd, t, ht => by
      have hStepBnd : ∀ x, (avail x ∨ (avail s ∧ x = s + 1)) → x ≤ bound + 1 := by
        intro x hx
        cases hx with
        | inl hA => exact Nat.le_trans (hBnd x hA) (Nat.le_succ bound)
        | inr hS => exact hS.2 ▸ Nat.succ_le_succ (hBnd s hS.1)
      have ih := evalStages_reach_bound rest (fun x => avail x ∨ (avail s ∧ x = s + 1))
        (bound + 1) hStepBnd t ht
      calc t ≤ bound + 1 + rest.length := ih
        _ = bound + (rest.length + 1) := Nat.add_right_comm bound 1 rest.length
        _ = bound + (s :: rest).length := rfl

theorem evalStages_mono : ∀ (steps : List Nat) (avail1 avail2 : Nat → Prop),
    (∀ t, avail1 t → avail2 t) → ∀ t, evalStages avail1 steps t → evalStages avail2 steps t
  | [], _, _, hSub, t, ht => hSub t ht
  | s :: rest, _, _, hSub, t, ht =>
      evalStages_mono rest _ _
        (fun x hx => match hx with
          | .inl h => .inl (hSub x h)
          | .inr h => .inr ⟨hSub s h.1, h.2⟩) t ht

theorem evalStages_append (steps1 steps2 : List Nat) (avail : Nat → Prop) :
    ∀ t, evalStages (evalStages avail steps1) steps2 t ↔ evalStages avail (steps1 ++ steps2) t := by
  induction steps1 generalizing avail with
  | nil => intro t; exact ⟨fun h => h, fun h => h⟩
  | cons s rest ih =>
      intro t
      exact ih (fun x => avail x ∨ (avail s ∧ x = s + 1)) t

/-- Any causal assembly of `≤ k` primitive `+1` converters reaches at most stage `k`. -/
theorem chain_allowance_reach_bound (steps : List Nat) (k : Nat) (hAllow : steps.length ≤ k) :
    ∀ s, evalStages (fun x => x = 0) steps s → s ≤ k := by
  intro s hs
  have hBnd := evalStages_reach_bound steps (fun x => x = 0) 0 (fun t ht => ht ▸ Nat.le_refl 0) s hs
  rw [Nat.zero_add] at hBnd
  exact Nat.le_trans hBnd hAllow

def buildChain : Nat → List Nat
  | 0 => []
  | k + 1 => buildChain k ++ [k]

theorem buildChain_length : ∀ k : Nat, (buildChain k).length = k
  | 0 => rfl
  | k + 1 => by
      dsimp only [buildChain]
      rw [ListTests.length_append, buildChain_length k]
      rfl

theorem buildChain_reaches : ∀ k j : Nat, j ≤ k →
    evalStages (fun x => x = 0) (buildChain k) j := by
  intro k
  induction k with
  | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.le_antisymm hj (Nat.zero_le j)
      exact hj0
  | succ k ih =>
      intro j hj
      dsimp only [buildChain]
      apply (evalStages_append (buildChain k) [k] (fun x => x = 0) j).mp
      cases Nat.eq_or_lt_of_le hj with
      | inl hEq =>
          exact .inr ⟨ih k (Nat.le_refl k), hEq⟩
      | inr hLt =>
          exact .inl (ih j (Nat.le_of_lt_succ hLt))

/-- Explicit causal debit-before-credit flow run along a `k`-stage catalytic ladder with
per-converter dissipation upkeep `μ` drawn from raw stage-`0` external supply `S_ext`. -/
structure CatalyticFlowRun (k q S_ext μ : Nat) where
  r : Nat → Nat → Nat
  send : Nat → Nat → Nat
  inflow0 : Nat → Nat
  stepOk : ∀ t,
    (∀ j, j ≤ k → q ≤ r j t) ∧
    (k * μ + inflow0 t ≤ S_ext) ∧
    (∀ j, j < k → send j t ≤ r j t) ∧
    (r 0 (t + 1) + send 0 t = r 0 t + inflow0 t) ∧
    (∀ j, j + 1 < k → r (j + 1) (t + 1) + send (j + 1) t = r (j + 1) t + send j t) ∧
    (0 < k → r k (t + 1) + q = r k t + send (k - 1) t)

theorem catalytic_chain_causally_live (k q S_ext μ : Nat) (hSupply : k * μ + q ≤ S_ext) :
    Nonempty (CatalyticFlowRun k q S_ext μ) := by
  refine ⟨{ r := fun _ _ => q
            send := fun _ _ => q
            inflow0 := fun _ => q
            stepOk := fun _ =>
              ⟨fun _ _ => Nat.le_refl q, hSupply, fun _ _ => Nat.le_refl q,
               rfl, fun _ _ => rfl, fun _ => rfl⟩ }⟩

theorem dissipation_depth_ceiling (k q S_ext μ : Nat)
    (hRun : Nonempty (CatalyticFlowRun k q S_ext μ)) :
    k * μ ≤ S_ext := by
  obtain ⟨run⟩ := hRun
  exact Nat.le_trans (Nat.le_add_right (k * μ) (run.inflow0 0)) (run.stepOk 0).2.1

def AdmissibleWithin (k : Nat) (asm : List Nat) : Prop := asm.length ≤ k

def CatalyticLive (asm : List Nat) (u : List Nat) : Prop :=
  ∃ s, 1 ≤ s ∧ evalStages (fun x => x = 0) asm s ∧ 1 ≤ getNat u (s - 1)

def ContextEqWithin {C S : Type} (adm : C → Prop) (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, adm c → (live c s ↔ live c t)

def replicateZero : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: replicateZero n

theorem getNat_replicateZero : ∀ n i : Nat, getNat (replicateZero n) i = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => getNat_replicateZero n i

theorem getNat_append_left : ∀ (xs ys : List Nat) {i : Nat}, i < xs.length →
    getNat (xs ++ ys) i = getNat xs i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, _ + 1, hi => getNat_append_left xs ys (Nat.lt_of_succ_lt_succ hi)

theorem getNat_append_exact : ∀ (xs ys : List Nat), getNat (xs ++ ys) xs.length = getNat ys 0
  | [], _ => rfl
  | _ :: xs, ys => getNat_append_exact xs ys

theorem replicateZero_length : ∀ n : Nat, (replicateZero n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (replicateZero_length n)

def leftSystem (k : Nat) : List Nat := replicateZero k ++ [1]
def rightSystem (k : Nat) : List Nat := replicateZero (k + 1)
def separator (k : Nat) : List Nat := buildChain (k + 1)

/-- **Crown Jewel (`generated_context_hierarchy_strict`):** Constructive resource-accounted
hierarchy strictly separating context class `k` from `k + 1` at every scale `k : Nat`. -/
theorem generated_context_hierarchy_strict (k : Nat) :
    ContextEqWithin (AdmissibleWithin k) CatalyticLive (leftSystem k) (rightSystem k) ∧
    AdmissibleWithin (k + 1) (separator k) ∧
    CatalyticLive (separator k) (leftSystem k) ∧
    ¬ CatalyticLive (separator k) (rightSystem k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro asm hAdm
    have hMatch : ∀ s, 1 ≤ s → s ≤ k →
        getNat (leftSystem k) (s - 1) = getNat (rightSystem k) (s - 1) := by
      intro s hs1 hsk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_trans hs1 hsk)
      have hLt : s - 1 < (replicateZero k).length := by
        rw [replicateZero_length k]
        exact CoreHelpers.sub_lt_of_lt_add (Nat.le_refl 1) hs1
          (Nat.add_comm 1 k ▸ Nat.lt_of_le_of_lt hsk (Nat.lt_succ_self k))
      dsimp only [leftSystem, rightSystem]
      rw [getNat_append_left (replicateZero k) [1] hLt, getNat_replicateZero, getNat_replicateZero]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs1, hEv, hGet⟩
      have hsk := chain_allowance_reach_bound asm k hAdm s hEv
      refine ⟨s, hs1, hEv, ?_⟩
      rw [← hMatch s hs1 hsk]
      exact hGet
    · rintro ⟨s, hs1, hEv, hGet⟩
      have hsk := chain_allowance_reach_bound asm k hAdm s hEv
      refine ⟨s, hs1, hEv, ?_⟩
      rw [hMatch s hs1 hsk]
      exact hGet
  · dsimp only [AdmissibleWithin, separator]
    rw [buildChain_length (k + 1)]
    exact Nat.le_refl (k + 1)
  · refine ⟨k + 1, Nat.succ_pos k, buildChain_reaches (k + 1) (k + 1) (Nat.le_refl (k + 1)), ?_⟩
    dsimp only [leftSystem]
    have hEqIdx : (k + 1) - 1 = (replicateZero k).length := by
      rw [replicateZero_length k]
      exact Naturals.add_sub_cancel k 1
    rw [hEqIdx, getNat_append_exact]
    exact Nat.le_refl 1
  · rintro ⟨s, _, _, hGet⟩
    dsimp only [rightSystem] at hGet
    rw [getNat_replicateZero] at hGet
    exact Nat.not_succ_le_zero 0 hGet

/-- Parametric catalytic rate test (`RateLive (i, q) u`) combining depth `i + 1` chain reachability
with crossfeed throughput `q`, yielding exact exponential lower bound `(m + 1) ^ k`. -/
def CatalyticRateLive (ctx : (List Nat × Nat) × Nat) (u : List Nat) : Prop :=
  let asm := ctx.1.1
  let s := ctx.1.2
  let q := ctx.2
  1 ≤ s ∧ evalStages (fun x => x = 0) asm s ∧ CrossSupplyLive (s - 1, q) u

theorem catalytic_hierarchy_exponential_interface_bound (k m : Nat) (hm : 1 ≤ m) :
    ∀ {Q : Type} (q : List Nat → Q) (codes : List Q),
      (∀ w, w ∈ allWords k m → q w ∈ codes) →
      ExactSummary (fun (ctx : (List Nat × Nat) × Nat) (u : List Nat) =>
        AdmissibleWithin k ctx.1.1 ∧ 1 ≤ ctx.1.2 ∧ ctx.1.2 ≤ k ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧
        CatalyticRateLive ctx u) q →
      (m + 1) ^ k ≤ codes.length := by
  intro Q q codes hCover ⟨decode, hDec⟩
  let liveD : Nat × Nat → List Nat → Prop := fun ctx u =>
    ctx.1 < k ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧ CrossSupplyLive ctx u
  have hExactD : ExactSummary liveD q := by
    refine ⟨fun c z => decode ((buildChain (c.1 + 1), c.1 + 1), c.2) z, ?_⟩
    intro c u
    have hIff := hDec ((buildChain (c.1 + 1), c.1 + 1), c.2) u
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hOut := hIff.mp h
      have hAdm : c.1 + 1 ≤ k := by
        dsimp only [AdmissibleWithin] at hOut
        rw [buildChain_length (c.1 + 1)] at hOut
        exact hOut.1
      have hCross : CrossSupplyLive (c.1, c.2) u := by
        have hRate := hOut.2.2.2.2.2
        dsimp only [CatalyticRateLive] at hRate
        have hSub : (c.1 + 1) - 1 = c.1 := Naturals.add_sub_cancel c.1 1
        rw [hSub] at hRate
        exact hRate.2.2
      exact ⟨hAdm, hOut.2.2.2.1, hOut.2.2.2.2.1, hCross⟩
    · obtain ⟨hLt, hPos, hLeM, hCross⟩ := h
      apply hIff.mpr
      have hAdm : AdmissibleWithin k (buildChain (c.1 + 1)) := by
        dsimp only [AdmissibleWithin]
        rw [buildChain_length (c.1 + 1)]
        exact hLt
      refine ⟨hAdm, Nat.succ_pos c.1, hLt, hPos, hLeM, ?_⟩
      dsimp only [CatalyticRateLive]
      have hSub : (c.1 + 1) - 1 = c.1 := Naturals.add_sub_cancel c.1 1
      refine ⟨Nat.succ_pos c.1, buildChain_reaches (c.1 + 1) (c.1 + 1) (Nat.le_refl _), ?_⟩
      rw [hSub]
      exact hCross
  exact (crossSupply_exact_summary_sharp_bound k m hm).1 q codes hCover hExactD

/-- Direct join to `Becoming.Optimum.least_of_room`: any optimizer of a scale-`k` rising order
with `Room` over an uncoupled scale-`(k + 1)` niche reserve (`true`) drives `o true = 0`,
falling below the causal startup reserve `1` needed for `separator k`. -/
theorem greedy_scale_k_drain_blocks_lift
    {better : (Bool → Nat) → (Bool → Nat) → Prop}
    {eligible : (Bool → Nat) → Prop}
    (hRising : Optimum.Rising [false] better)
    (hRoom : Optimum.Room [false] [true] eligible)
    {o0 oOpt : Bool → Nat}
    (hBaseEligible : eligible o0) (hBaseZero : o0 true = 0)
    (hOpt : Requirement.Frontier eligible better oOpt) :
    oOpt true = 0 ∧ oOpt true < 1 := by
  have hLeast := Optimum.least_of_room hRising hRoom hOpt
  have hLe0 : oOpt true ≤ o0 true := hLeast true (.head []) o0 hBaseEligible
  have hEq0 : oOpt true = 0 := Nat.le_antisymm (hBaseZero ▸ hLe0) (Nat.zero_le _)
  exact ⟨hEq0, hEq0 ▸ Nat.succ_pos 0⟩

/-! ## Part 6: Metaethical Firewall (`not_entails`) -/

def ScaleLiftHierarchyLaw (k : Nat) : Prop :=
  ContextEqWithin (AdmissibleWithin k) CatalyticLive (leftSystem k) (rightSystem k) ∧
  AdmissibleWithin (k + 1) (separator k) ∧
  CatalyticLive (separator k) (leftSystem k) ∧
  ¬ CatalyticLive (separator k) (rightSystem k)

theorem scaleLiftHierarchyLaw_holds (k : Nat) : ScaleLiftHierarchyLaw k :=
  generated_context_hierarchy_strict k

/-- Even an unbounded constructive resource-accounted Scale-Lift Hierarchy NEVER entails
`Unrestricted` significance across arbitrary assignments (`not_entails`). -/
theorem scaleIrreducibility_not_entails :
    ¬ (∀ k : Nat, ∀ sig : Bool → Nat → Bool → Prop,
        ScaleLiftHierarchyLaw k → Unrestricted sig) ∧
    (Rival (bounded (Pos := Clearing.Formation) CausalConeDownstream.downstreamExcludedRegion) ∧
      ¬ Unrestricted (bounded (Pos := Clearing.Formation) CausalConeDownstream.downstreamExcludedRegion)) ∧
    (ScaleLiftHierarchyLaw 0 ∧
      Rival (bounded (fun (pos _ : Bool) => pos = true)) ∧
      ¬ Unrestricted (bounded (fun (pos _ : Bool) => pos = true))) := by
  have hFire := SeamLoop.seamLoop_metaethical_firewall
    (Pos := Bool) (F := Bool) (D := Nat)
    false false ScaleLiftHierarchyLaw (scaleLiftHierarchyLaw_holds 0)
    (fun _ _ _ => True)
    (region := fun pos _ => pos = true)
    ⟨false, false, fun h => Bool.noConfusion h⟩
  exact ⟨hFire.1, hFire.2.1, hFire.2.2.1⟩

end ScaleIrreducibility

end Becoming
