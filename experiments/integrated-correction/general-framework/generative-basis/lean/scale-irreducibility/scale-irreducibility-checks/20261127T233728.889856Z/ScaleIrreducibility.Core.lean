import Becoming.Viability
import Becoming.DownstreamFirewall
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
4. **Causal resource-accounted cross-supply engine:** `crossSupply_solo_exhausts`,
   `crossSupply_context_iff` (draw-before-replenishment scheduling), `crossSupply_dominance_iff_pointwise`,
   `crossSupply_anti_ranking`, sharp exponential interface bound `(m + 1) ^ d` with globally
   finite `clampWord` attainment (`crossSupply_exact_summary_sharp_bound`), derived two-stage
   withdrawal cascade (`crossSupply_withdrawal_kills_both`, non-vacuously inhabited), and
   `rigid_info_empty_intersection_fails`.
5. **Constructive recursive catalytic hierarchy:** `chain_depth_reach_bound`,
   `catalytic_chain_causally_live`, unified `CatalyticRateLive` hierarchy
   (`generated_context_hierarchy_strict` + `catalyticRate_anti_ranking`),
   `catalytic_hierarchy_exponential_interface_bound`, `dissipation_depth_ceiling`, and
   `greedy_scale_k_drain_blocks_lift` (via `Becoming.Optimum.least_of_room`, directly
   blocking `separator k` on `scaleProfile k`).
6. **Metaethical firewall (`not_entails`):** `scaleIrreducibility_not_entails` via
   `Becoming.SeamLoop.seamLoop_metaethical_firewall`.
-/

namespace Becoming

namespace ScaleIrreducibility

open Generative

/-! ## Part 0: Constructive `0`-Axiom Arithmetic & List Helpers -/

theorem natBle_true_to_le : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (@natBle_true_to_le a b h)

theorem le_to_natBle_true : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | Nat.succ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | Nat.succ a, Nat.succ b, h => @le_to_natBle_true a b (Nat.le_of_succ_le_succ h)

theorem nat_add_one_sub_of_le : ∀ {t T0 : Nat}, T0 ≤ t → t + 1 - T0 = (t - T0) + 1
  | _, 0, _ => rfl
  | 0, Nat.succ _, h => absurd h (Nat.not_succ_le_zero _)
  | Nat.succ t, Nat.succ T0, h =>
      (Nat.succ_sub_succ (t + 1) T0).trans
        ((nat_add_one_sub_of_le (Nat.le_of_succ_le_succ h)).trans
          (congrArg (· + 1) (Nat.succ_sub_succ t T0).symm))

theorem nat_sub_add_eq_sub_sub : ∀ (a c b : Nat), a - (b + c) = a - b - c
  | a, _, 0 => (Nat.zero_add _).symm ▸ (Nat.sub_zero a).symm ▸ rfl
  | 0, c, Nat.succ _ => (Nat.zero_sub _).trans ((Nat.zero_sub _).symm ▸ (Nat.zero_sub c).symm)
  | Nat.succ a, c, Nat.succ b =>
      (Nat.succ_add b c).symm ▸ (Nat.succ_sub_succ a (b + c)).symm ▸
        (Nat.succ_sub_succ a b).symm ▸ nat_sub_add_eq_sub_sub a c b

theorem nat_sub_mono_left : ∀ {a b c : Nat}, a ≤ b → a - c ≤ b - c
  | _, _, 0, h => h
  | 0, _, c + 1, _ => (Nat.zero_sub (c + 1)).symm ▸ Nat.zero_le _
  | a + 1, b + 1, c + 1, h =>
      (Nat.succ_sub_succ a c).symm ▸ (Nat.succ_sub_succ b c).symm ▸
        nat_sub_mono_left (Nat.le_of_succ_le_succ h)

theorem nat_sub_anti_right : ∀ {x a b : Nat}, a ≤ b → x - b ≤ x - a
  | _, 0, _, _ => Nat.sub_le _ _
  | 0, a + 1, b + 1, _ =>
      (Nat.zero_sub (b + 1)).symm ▸ (Nat.zero_sub (a + 1)).symm ▸ Nat.le_refl 0
  | x + 1, a + 1, b + 1, h =>
      (Nat.succ_sub_succ x b).symm ▸ (Nat.succ_sub_succ x a).symm ▸
        nat_sub_anti_right (Nat.le_of_succ_le_succ h)

theorem nat_le_sub_of_add_le : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | _, 0, _, h => h
  | _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a, b + 1, c + 1, h =>
      let step : a + b + 1 ≤ c + 1 := (Nat.add_assoc a b 1).symm ▸ h
      let subLe : a + b ≤ c := Nat.le_of_succ_le_succ step
      (Nat.succ_sub_succ c b).symm ▸ nat_le_sub_of_add_le subLe

theorem nat_sub_lt_of_lt_add : ∀ {a b c : Nat}, 0 < b → a < b + c → a - c < b
  | _, _, 0, _, h => h
  | 0, b' + 1, c' + 1, _, _ => (Nat.zero_sub (c' + 1)).symm ▸ Nat.zero_lt_succ b'
  | a' + 1, b' + 1, c' + 1, hb, h =>
      let step : a' + 1 < ((b' + 1) + c') + 1 := (Nat.add_assoc (b' + 1) c' 1).symm ▸ h
      let subLt : a' < (b' + 1) + c' := Nat.lt_of_succ_lt_succ step
      (Nat.succ_sub_succ a' c').symm ▸ nat_sub_lt_of_lt_add hb subLt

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

def ContextEq {C S : Type} (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, live c s ↔ live c t

def ContextDominates {C S : Type} (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, live c s → live c t

def ExactSummary {C S Q : Type} (live : C → S → Prop) (q : S → Q) : Prop :=
  ∃ decode : C → Q → Prop, ∀ c s, decode c (q s) ↔ live c s

theorem contextEq_is_grammar_class {C S : Type} (live : C → S → Prop) :
    «类» (ContextEq live) :=
  { refl := fun _ _ => ⟨fun h => h, fun h => h⟩
    symm := fun h c => ⟨fun hc => (h c).mpr hc, fun hc => (h c).mp hc⟩
    trans := fun h1 h2 c => ⟨fun hc => (h2 c).mp ((h1 c).mp hc), fun hc => (h1 c).mpr ((h2 c).mpr hc)⟩ }

/-- Pointwise exactness theorem (`0` axioms, no `propext`, `funext`, or `Quot`). -/
theorem exactSummary_iff_fibers {C S Q : Type} (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨decode, hDec⟩ s t hEq c
    refine ⟨fun hs => ?_, fun ht => ?_⟩
    · have h1 := (hDec c s).mpr hs
      rw [hEq] at h1
      exact (hDec c t).mp h1
    · have h1 := (hDec c t).mpr ht
      rw [← hEq] at h1
      exact (hDec c s).mp h1
  · intro hFib
    refine ⟨fun c z => ∃ s, q s = z ∧ live c s, ?_⟩
    intro c s
    refine ⟨?_, ?_⟩
    · rintro ⟨s', hEq, hLive⟩
      exact (hFib s' s hEq c).mp hLive
    · intro hs
      exact ⟨s, rfl, hs⟩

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

/-- Exposure conservation restricted to nonempty lists kills every `m`-fold monoculture (`1 ≤ m`)
when a single intolerant channel is exposed to shock `e0`. -/
theorem conservative_mfold_clone_impossible {E : Type} (A : OpenSys E)
    (stress : E → Nat → Nat) (c : Nat)
    (hIntol : ∀ s e, 1 ≤ stress e c → ¬ A.guard (A.next s e))
    {e0 : E} (hAdm : A.adm e0) (hShock : 1 ≤ stress e0 c)
    (route : E → List A.S → List E)
    (hLen : ∀ e ss, (route e ss).length = ss.length)
    (hCons : ∀ e ss, 1 ≤ ss.length → stress e c ≤ sumList (route e ss) (fun e' => stress e' c))
    {ss : List A.S} (hNonempty : 1 ≤ ss.length) :
    ¬ Viability.Kernel (Viability.disturbed (mfoldStep A route) A.adm) (allGuard A) ss := by
  intro hKern
  have hLen0 : ss.length = (route e0 ss).length := (hLen e0 ss).symm
  have hSumPos : 1 ≤ sumList (route e0 ss) (fun e' => stress e' c) :=
    Nat.le_trans hShock (hCons e0 ss hNonempty)
  obtain ⟨e', hMemE, hStress⟩ := exists_pos_of_pos_sumList hSumPos
  obtain ⟨s, hMemNext⟩ := mem_zipWith_of_mem_left A.next hLen0 hMemE
  have hReach : Reach (Viability.disturbed (mfoldStep A route) A.adm) ss (mfoldStep A route ss e0) :=
    Reach.of_step (a := e0) ⟨hAdm, rfl⟩
  have hGuardNext : A.guard (A.next s e') := hKern (mfoldStep A route ss e0) hReach _ hMemNext
  exact hIntol s e' hStress hGuardNext

/-- Non-vacuity witness for `conservative_mfold_clone_impossible`: broadcast routing
`fun e ss => ss.map (fun _ => e)` preserves length and satisfies nonempty stress conservation. -/
theorem conservative_mfold_route_inhabited {E : Type} (A : OpenSys E) (stress : E → Nat → Nat) (c : Nat) :
    let route : E → List A.S → List E := fun e ss => ss.map (fun _ => e)
    (∀ e ss, (route e ss).length = ss.length) ∧
    (∀ e ss, 1 ≤ ss.length → stress e c ≤ sumList (route e ss) (fun e' => stress e' c)) := by
  refine ⟨fun e ss => length_map _ ss, ?_⟩
  intro e ss hNe
  cases ss with
  | nil => exact absurd hNe (Nat.not_succ_le_zero 0)
  | cons _ _ => exact Nat.le_add_right (stress e c) _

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

theorem nat_sub_le_sub_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a - c ≤ b - c
  | 0 => h
  | c + 1 => by
    have ih := nat_sub_le_sub_right h c
    have ha : a - (c + 1) = a - c - 1 := (Naturals.sub_sub a c 1).symm
    have hb : b - (c + 1) = b - c - 1 := (Naturals.sub_sub b c 1).symm
    rw [ha, hb]
    cases hx : a - c with
    | zero => exact Nat.zero_le _
    | succ x =>
      cases hy : b - c with
      | zero =>
        rw [hx, hy] at ih
        exact absurd ih (Nat.not_succ_le_zero x)
      | succ y =>
        rw [hx, hy] at ih
        exact Nat.le_of_succ_le_succ ih

/-- Additive saturating drain conservation (`0` axioms, inhabited by `r t := r₀ - t * δ`):
any reserve sequence dropping by at least `δ > 0` each step (`r (t + 1) ≤ r t - δ`) reaches `0`
by step `r 0`. -/

theorem additive_drain_breaches_pos (r : Nat → Nat) (δ : Nat) (hδ : 0 < δ)
    (hStep : ∀ t, r (t + 1) ≤ r t - δ) :
    r (r 0) = 0 := by
  have hInv : ∀ t, r t ≤ r 0 - t * δ := by
    intro t
    induction t with
    | zero => rw [Nat.zero_mul]; exact Nat.le_refl _
    | succ t ih =>
      have h1 : r (t + 1) ≤ (r 0 - t * δ) - δ :=
        Nat.le_trans (hStep t) (nat_sub_le_sub_right ih δ)
      have h2 : (r 0 - t * δ) - δ = r 0 - (t + 1) * δ :=
        (Naturals.sub_sub (r 0) (t * δ) δ).trans (congrArg (r 0 - ·) (Nat.succ_mul t δ).symm)
      exact h2 ▸ h1
  have hMul : r 0 ≤ r 0 * δ :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one (r 0)).symm) (Nat.mul_le_mul_left (r 0) hδ)
  have hZ : r 0 - r 0 * δ = 0 := sub_eq_zero_of_le hMul
  have hLe0 : r (r 0) ≤ 0 := Nat.le_trans (hInv (r 0)) (Nat.le_of_eq hZ)
  cases hEq : r (r 0) with
  | zero => rfl
  | succ k =>
    rw [hEq] at hLe0
    exact absurd hLe0 (Nat.not_succ_le_zero k)

/-- Non-vacuity witness for `additive_drain_breaches_pos`: `r t := r₀ - t * δ` satisfies the
saturating drain premise for every `r₀, δ : Nat`. -/
theorem additive_drain_breaches_pos_witness (r₀ δ : Nat) :
    ∀ t, r₀ - (t + 1) * δ ≤ (r₀ - t * δ) - δ := fun t =>
  Nat.le_of_eq ((congrArg (r₀ - ·) (Nat.succ_mul t δ)).trans (Naturals.sub_sub r₀ (t * δ) δ).symm)

/-- Explicit boundary (Astra counterexample): identical solo consumers exhaust under clamped
draining dynamics (non-vacuously inhabited for every `r0`), whereas identical consumers CAN rescue
each other via symmetric resource pooling without component-type asymmetry. -/
theorem symmetric_harvest_pooling_rescues :
    (∀ r0 : Nat, ∃ r : Nat → Nat, r 0 = r0 ∧ ∀ k, r (k + 1) = r k - 1) ∧
    (∀ r0 : Nat, ∀ r : Nat → Nat, r 0 = r0 →
      (∀ k, r (k + 1) = r k - 1) → r r0 = 0 ∧ ¬ (1 ≤ r r0)) ∧
    (∃ r1 r2 : Nat → Nat, r1 0 = 1 ∧ r2 0 = 1 ∧
      ∀ (h : Nat → Bool) (t : Nat),
        let h1 := fun k => if h k then 2 else 0
        let h2 := fun k => if h k then 0 else 2
        1 ≤ r1 t ∧ 1 ≤ r2 t ∧
        r1 (t + 1) + 1 = r1 t + (h1 t + h2 t) / 2 ∧
        r2 (t + 1) + 1 = r2 t + (h1 t + h2 t) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r0
    exact ⟨fun k => r0 - k, Nat.sub_zero r0, fun _ => rfl⟩
  · intro r0 r hr0 hStep
    have hInv : ∀ k, r k = r0 - k := by
      intro k
      induction k with
      | zero => exact hr0
      | succ k ih => rw [hStep k, ih]; rfl
    have hZ : r r0 = 0 := by rw [hInv r0, Nat.sub_self]
    refine ⟨hZ, fun h1 => ?_⟩
    have hBad : 1 ≤ 0 := hZ ▸ h1
    exact Nat.not_succ_le_zero 0 hBad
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

/-- Causal draw-before-replenishment cross-supply run (`1` unit of `b` per round for A, `q` units
of `a_i` per round for B). -/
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

/-- Exact cross-supply theorem: mutual causal viability holds iff `q ≤ getNat u i`. -/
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

def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  dsimp only [natMin]
  cases h : Nat.ble a b with
  | true => exact natBle_true_to_le h
  | false => exact Nat.le_refl b

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  dsimp only [natMin]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false =>
      cases Nat.lt_or_ge b a with
      | inl hLt => exact Nat.le_of_lt hLt
      | inr hGe =>
          have hTrue : Nat.ble a b = true := le_to_natBle_true hGe
          rw [h] at hTrue
          exact Bool.noConfusion hTrue

theorem natMin_eq_left_of_le {a b : Nat} (h : a ≤ b) : natMin a b = a := by
  dsimp only [natMin]
  have hTrue : Nat.ble a b = true := le_to_natBle_true h
  rw [hTrue]

def clampWordFrom (start : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | d + 1, m, u => natMin (getNat u start) m :: clampWordFrom (start + 1) d m u

/-- Globally finite summary encoder projecting ANY list `u` into `allWords d m` of cardinality
`(m + 1) ^ d`. -/
def clampWord (d m : Nat) (u : List Nat) : List Nat :=
  clampWordFrom 0 d m u

theorem clampWordFrom_length (start : Nat) : ∀ d m : Nat, ∀ u : List Nat,
    (clampWordFrom start d m u).length = d
  | 0, _, _ => rfl
  | d + 1, m, u => congrArg Nat.succ (clampWordFrom_length (start + 1) d m u)

theorem getNat_clampWordFrom : ∀ (d start m i : Nat) (u : List Nat), i < d →
    getNat (clampWordFrom start d m u) i = natMin (getNat u (start + i)) m
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, start, m, 0, u, _ =>
      (Nat.add_zero start).symm ▸ rfl
  | d + 1, start, m, i + 1, u, hi => by
      have hRec := getNat_clampWordFrom d (start + 1) m i u (Nat.lt_of_succ_lt_succ hi)
      have hAssoc : start + 1 + i = start + (i + 1) := Nat.add_right_comm start 1 i
      exact hRec.trans (congrArg (fun idx => natMin (getNat u idx) m) hAssoc)

theorem clampWord_mem_allWords (d m : Nat) (u : List Nat) : clampWord d m u ∈ allWords d m := by
  apply (allWords_mem_iff (d := d) (m := m) (w := clampWord d m u)).mpr
  refine ⟨clampWordFrom_length 0 d m u, ?_⟩
  intro i hi
  rw [clampWord, getNat_clampWordFrom d 0 m i u hi]
  exact natMin_le_right _ m

/-- Sharp exponential interface bound `(m + 1) ^ d`: lower bound AND globally finite constructive
attainment via `clampWord d m`. -/
theorem crossSupply_exact_summary_sharp_bound (d m : Nat) :
    (∀ {Q : Type} (q : List Nat → Q) (codes : List Q),
      (∀ w, w ∈ allWords d m → q w ∈ codes) →
      ExactSummary (fun (ctx : Nat × Nat) (u : List Nat) =>
        ctx.1 < d ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧ CrossSupplyLive ctx u) q →
      (m + 1) ^ d ≤ codes.length) ∧
    (ExactSummary (fun (ctx : Nat × Nat) (u : List Nat) =>
        ctx.1 < d ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧ CrossSupplyLive ctx u) (clampWord d m) ∧
      (∀ u : List Nat, clampWord d m u ∈ allWords d m) ∧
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
  · refine ⟨⟨fun ctx z => liveD ctx z, ?_⟩, clampWord_mem_allWords d m, allWords_length d m⟩
    intro ctx u
    dsimp only [liveD]
    refine ⟨?_, ?_⟩
    · rintro ⟨hi, hqPos, hqLe, hLiveZ⟩
      refine ⟨hi, hqPos, hqLe, (crossSupply_context_iff u ctx.1 ctx.2 hqPos).mpr ?_⟩
      have hLeClamp : ctx.2 ≤ getNat (clampWord d m u) ctx.1 :=
        (crossSupply_context_iff (clampWord d m u) ctx.1 ctx.2 hqPos).mp hLiveZ
      rw [clampWord, getNat_clampWordFrom d 0 m ctx.1 u hi, Nat.zero_add] at hLeClamp
      exact Nat.le_trans hLeClamp (natMin_le_left _ m)
    · rintro ⟨hi, hqPos, hqLe, hLiveU⟩
      refine ⟨hi, hqPos, hqLe, (crossSupply_context_iff (clampWord d m u) ctx.1 ctx.2 hqPos).mpr ?_⟩
      have hLeU : ctx.2 ≤ getNat u ctx.1 := (crossSupply_context_iff u ctx.1 ctx.2 hqPos).mp hLiveU
      rw [clampWord, getNat_clampWordFrom d 0 m ctx.1 u hi, Nat.zero_add]
      dsimp only [natMin]
      cases hCmp : Nat.ble (getNat u ctx.1) m with
      | true => exact hLeU
      | false => exact hqLe

theorem sat_drain_bound (f g : Nat → Nat) (q T0 r0 : Nat) (hq : 1 ≤ q)
    (hDyn : ∀ t, f (t + 1) = f t + g t - q) (hZ : ∀ t, T0 ≤ t → g t = 0) (hf0 : f T0 = r0) :
    ∀ d, f (T0 + d) ≤ r0 - d := by
  intro d
  induction d with
  | zero => exact hf0 ▸ Nat.le_refl r0
  | succ d ih =>
      have hG0 : g (T0 + d) = 0 := hZ (T0 + d) (Nat.le_add_right T0 d)
      have hStep : f (T0 + (d + 1)) = f (T0 + d) - q := by
        have hD := hDyn (T0 + d)
        rw [hG0, Nat.add_zero] at hD
        exact hD
      calc f (T0 + (d + 1)) = f (T0 + d) - q := hStep
        _ ≤ f (T0 + d) - 1 := nat_sub_anti_right hq
        _ ≤ (r0 - d) - 1 := nat_sub_mono_left ih
        _ = r0 - (d + 1) := rfl

theorem sat_drain_hits_zero_forever (f g : Nat → Nat) (q T0 r0 : Nat) (hq : 1 ≤ q)
    (hDyn : ∀ t, f (t + 1) = f t + g t - q) (hZ : ∀ t, T0 ≤ t → g t = 0) (hf0 : f T0 = r0) :
    ∀ t, T0 + r0 ≤ t → f t = 0 := by
  intro t ht
  have hSum : T0 + (r0 + (t - (T0 + r0))) = t :=
    (Nat.add_assoc T0 r0 (t - (T0 + r0))).symm ▸ add_sub_of_le ht
  have hBnd := sat_drain_bound f g q T0 r0 hq hDyn hZ hf0 (r0 + (t - (T0 + r0)))
  have hZero : r0 - (r0 + (t - (T0 + r0))) = 0 :=
    Nat.le_antisymm (Nat.le_trans (nat_sub_anti_right (Nat.le_add_right r0 _))
      (Nat.le_of_eq (Nat.sub_self r0))) (Nat.zero_le _)
  rw [hSum] at hBnd
  exact Nat.le_antisymm (hZero ▸ hBnd) (Nat.zero_le _)

/-- Causal two-stage withdrawal cascade under clamped saturating dynamics: withdrawing export
`sendA` forces partner `B` to zero by `T0 + rB0`, which via `hStopB` cuts `sendB` permanently,
which in turn drains withdrawer `A` to zero at a finite time `tA ≥ T0 + rB0`. -/
theorem crossSupply_withdrawal_kills_both (q T0 rB0 : Nat) (hq : 0 < q)
    (rA_b rB_a sendA sendB : Nat → Nat)
    (hDynB : ∀ t, rB_a (t + 1) = rB_a t + sendA t - q)
    (hDynA : ∀ t, rA_b (t + 1) = rA_b t + sendB t - 1)
    (hWithdrawn : ∀ t, T0 ≤ t → sendA t = 0)
    (hStopB : ∀ t, rB_a t < q → sendB t = 0)
    (hrB0 : rB_a T0 = rB0) :
    (∀ t, T0 + rB0 ≤ t → rB_a t = 0 ∧ rB_a t < q ∧ sendB t = 0) ∧
    (∃ tA, T0 + rB0 ≤ tA ∧ rA_b tA = 0 ∧ ¬ (1 ≤ rA_b tA)) := by
  have hBZero : ∀ t, T0 + rB0 ≤ t → rB_a t = 0 :=
    sat_drain_hits_zero_forever rB_a sendA q T0 rB0 hq hDynB hWithdrawn hrB0
  have hBCascade : ∀ t, T0 + rB0 ≤ t → rB_a t = 0 ∧ rB_a t < q ∧ sendB t = 0 := by
    intro t ht
    have hZ := hBZero t ht
    have hLt : rB_a t < q := hZ ▸ hq
    exact ⟨hZ, hLt, hStopB t hLt⟩
  refine ⟨hBCascade, ?_⟩
  let T1 := T0 + rB0
  let rA1 := rA_b T1
  refine ⟨T1 + rA1, Nat.le_add_right T1 rA1, ?_⟩
  have hAZ := sat_drain_hits_zero_forever rA_b sendB 1 T1 rA1 (Nat.le_refl 1) hDynA
    (fun t ht => (hBCascade t ht).2.2) rfl (T1 + rA1) (Nat.le_refl (T1 + rA1))
  refine ⟨hAZ, fun h1 => ?_⟩
  have hBad : 1 ≤ 0 := hAZ ▸ h1
  exact Nat.not_succ_le_zero 0 hBad

def simClampTraj (r0 : Nat) (step : Nat → Nat → Nat) : Nat → Nat
  | 0 => r0
  | t + 1 => step t (simClampTraj r0 step t)

/-- Non-vacuity witness for `crossSupply_withdrawal_kills_both`: explicitly inhabits
`(rA_b, rB_a, sendA, sendB)` satisfying every hypothesis of `crossSupply_withdrawal_kills_both`
for arbitrary positive `q`, cutoff time `T0`, and initial reserves `(rB0, rA0)`. -/
theorem crossSupply_withdrawal_witness_inhabited (q T0 rB0 rA0 : Nat) :
    ∃ rA_b rB_a sendA sendB : Nat → Nat,
      (∀ t, rB_a (t + 1) = rB_a t + sendA t - q) ∧
      (∀ t, rA_b (t + 1) = rA_b t + sendB t - 1) ∧
      (∀ t, T0 ≤ t → sendA t = 0) ∧
      (∀ t, rB_a t < q → sendB t = 0) ∧
      rB_a T0 = rB0 ∧ rA_b 0 = rA0 := by
  let rB_a : Nat → Nat := fun t => match Nat.ble (t + 1) T0 with | true => rB0 | false => rB0 - (t - T0) * q
  let sendA : Nat → Nat := fun t => match Nat.ble (t + 1) T0 with | true => q | false => 0
  let sendB : Nat → Nat := fun t => match Nat.ble (rB_a t + 1) q with | true => 0 | false => 1
  let rA_b : Nat → Nat := simClampTraj rA0 (fun t cur => cur + sendB t - 1)
  refine ⟨rA_b, rB_a, sendA, sendB, ?_, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro t
    dsimp only [rB_a, sendA]
    cases h1 : Nat.ble (t + 1 + 1) T0 with
    | true =>
        have ht1 : t + 1 ≤ T0 := Nat.le_trans (Nat.le_succ _) (natBle_true_to_le h1)
        have hTrue1 : Nat.ble (t + 1) T0 = true := le_to_natBle_true ht1
        rw [hTrue1]
        exact (Naturals.add_sub_cancel rB0 q).symm
    | false =>
        cases h0 : Nat.ble (t + 1) T0 with
        | true =>
            have hLe : t + 1 ≤ T0 := natBle_true_to_le h0
            have hNotSucc : ¬ (t + 1 + 1 ≤ T0) := fun h => by
              have hFalse := h1
              rw [le_to_natBle_true h] at hFalse
              exact Bool.noConfusion hFalse
            have hT0Eq : t + 1 = T0 := Nat.le_antisymm hLe (Nat.not_lt.mp fun hLt => hNotSucc hLt)
            rw [hT0Eq, Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
            exact (Naturals.add_sub_cancel rB0 q).symm
        | false =>
            have hGt : T0 < t + 1 := Nat.lt_of_not_ge (fun h => by
              have hb := le_to_natBle_true h
              rw [h0] at hb
              exact Bool.noConfusion hb)
            have hGe : T0 ≤ t := Nat.le_of_lt_succ hGt
            have hSub : t + 1 - T0 = (t - T0) + 1 := nat_add_one_sub_of_le hGe
            dsimp only
            rw [hSub, Nat.succ_mul, nat_sub_add_eq_sub_sub, Nat.add_zero]
  · intro t ht
    dsimp only [sendA]
    cases h : Nat.ble (t + 1) T0 with
    | false => rfl
    | true => exact absurd (natBle_true_to_le h) (Nat.not_le_of_gt (Nat.lt_succ_of_le ht))
  · intro t ht
    dsimp only [sendB]
    have hBle : Nat.ble (rB_a t + 1) q = true := le_to_natBle_true ht
    rw [hBle]
  · dsimp only [rB_a]
    cases h : Nat.ble (T0 + 1) T0 with
    | false => rw [Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
    | true => exact absurd (natBle_true_to_le h) (Nat.not_le_of_gt (Nat.lt_succ_self T0))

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
theorem chain_depth_reach_bound (steps : List Nat) (k : Nat) (hDepth : steps.length ≤ k) :
    ∀ s, evalStages (fun x => x = 0) steps s → s ≤ k := by
  intro s hs
  have hBnd := evalStages_reach_bound steps (fun x => x = 0) 0 (fun t ht => ht ▸ Nat.le_refl 0) s hs
  rw [Nat.zero_add] at hBnd
  exact Nat.le_trans hBnd hDepth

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

/-- Explicit causal draw-before-replenishment flow run along a `k`-stage catalytic ladder with
per-converter dissipation upkeep `μ` drawn from raw stage-`0` external supply `S_ext`
(and active terminal outflow `q` at all `k ≥ 0`). -/
structure CatalyticFlowRun (k q S_ext μ : Nat) where
  r : Nat → Nat → Nat
  send : Nat → Nat → Nat
  inflow0 : Nat → Nat
  stepOk : ∀ t,
    (∀ j, j ≤ k → q ≤ r j t) ∧
    (k * μ + inflow0 t ≤ S_ext) ∧
    (∀ j, j < k → send j t ≤ r j t) ∧
    (k = 0 → r 0 (t + 1) + q = r 0 t + inflow0 t) ∧
    (0 < k → r 0 (t + 1) + send 0 t = r 0 t + inflow0 t) ∧
    (∀ j, j + 1 < k → r (j + 1) (t + 1) + send (j + 1) t = r (j + 1) t + send j t) ∧
    (0 < k → r k (t + 1) + q = r k t + send (k - 1) t)

theorem catalytic_chain_causally_live (k q S_ext μ : Nat) (hSupply : k * μ + q ≤ S_ext) :
    Nonempty (CatalyticFlowRun k q S_ext μ) := by
  refine ⟨{ r := fun _ _ => q
            send := fun _ _ => q
            inflow0 := fun _ => q
            stepOk := fun _ =>
              ⟨fun _ _ => Nat.le_refl q, hSupply, fun _ _ => Nat.le_refl q,
               fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ }⟩

theorem catalytic_flow_zero_depth_supply_bound {q S_ext μ : Nat}
    (hRun : Nonempty (CatalyticFlowRun 0 q S_ext μ)) :
    q ≤ S_ext := by
  obtain ⟨run⟩ := hRun
  cases Nat.lt_or_ge S_ext q with
  | inr hGe => exact hGe
  | inl hLt =>
      have hδ : 1 ≤ q - S_ext := SupportGated.sub_pos_of_lt hLt
      have hInv : ∀ t, run.r 0 t + t * (q - S_ext) ≤ run.r 0 0 := by
        intro t
        induction t with
        | zero =>
            rw [Nat.zero_mul, Nat.add_zero]
            exact Nat.le_refl _
        | succ t ih =>
            have hStep := run.stepOk t
            have hIn : run.inflow0 t ≤ S_ext := by
              have hS := hStep.2.1
              rw [Nat.zero_mul, Nat.zero_add] at hS
              exact hS
            have hAdd : run.inflow0 t + (q - S_ext) ≤ q :=
              Nat.le_trans (Nat.add_le_add_right hIn (q - S_ext))
                (Nat.le_of_eq (add_sub_of_le (Nat.le_of_lt hLt)))
            have hBal : run.r 0 (t + 1) + q = run.r 0 t + run.inflow0 t := hStep.2.2.2.1 rfl
            have hSum1 : run.r 0 (t + 1) + q + (q - S_ext) ≤ run.r 0 t + q := by
              rw [hBal, Nat.add_assoc]
              exact Nat.add_le_add_left hAdd (run.r 0 t)
            have hDrop : run.r 0 (t + 1) + (q - S_ext) ≤ run.r 0 t :=
              le_of_add_le_add_right q (Nat.add_right_comm (run.r 0 (t + 1)) (q - S_ext) q ▸ hSum1)
            calc run.r 0 (t + 1) + (t + 1) * (q - S_ext)
                = run.r 0 (t + 1) + (t * (q - S_ext) + (q - S_ext)) :=
                    congrArg (run.r 0 (t + 1) + ·) (Nat.succ_mul t (q - S_ext))
              _ = (run.r 0 (t + 1) + t * (q - S_ext)) + (q - S_ext) :=
                  (Nat.add_assoc _ (t * (q - S_ext)) (q - S_ext)).symm
              _ = (run.r 0 (t + 1) + (q - S_ext)) + t * (q - S_ext) :=
                  Nat.add_right_comm _ (t * (q - S_ext)) (q - S_ext)
              _ ≤ run.r 0 t + t * (q - S_ext) := Nat.add_le_add_right hDrop (t * (q - S_ext))
              _ ≤ run.r 0 0 := ih
      have hMul : run.r 0 0 ≤ run.r 0 0 * (q - S_ext) := by
        calc run.r 0 0 = run.r 0 0 * 1 := (Nat.mul_one _).symm
          _ ≤ run.r 0 0 * (q - S_ext) := Nat.mul_le_mul_left _ hδ
      have hLe : run.r 0 (run.r 0 0) + run.r 0 0 ≤ run.r 0 0 :=
        Nat.le_trans (Nat.add_le_add_left hMul _) (hInv (run.r 0 0))
      have hQ : 1 ≤ run.r 0 (run.r 0 0) :=
        Nat.le_trans (Nat.lt_of_le_of_lt (Nat.zero_le _) hLt) ((run.stepOk (run.r 0 0)).1 0 (Nat.le_refl 0))
      have hPos : run.r 0 0 + 1 ≤ run.r 0 (run.r 0 0) + run.r 0 0 :=
        Nat.add_comm 1 (run.r 0 0) ▸ Nat.add_le_add_right hQ (run.r 0 0)
      exact absurd (Nat.le_trans hPos hLe) (Nat.not_lt_of_le (Nat.le_refl _))

theorem dissipation_depth_ceiling (k q S_ext μ : Nat)
    (hRun : Nonempty (CatalyticFlowRun k q S_ext μ)) :
    k * μ ≤ S_ext := by
  obtain ⟨run⟩ := hRun
  exact Nat.le_trans (Nat.le_add_right (k * μ) (run.inflow0 0)) (run.stepOk 0).2.1

def AdmissibleWithin (k : Nat) (asm : List Nat) : Prop := asm.length ≤ k

/-- Unified parametric catalytic rate test (`CatalyticRateLive ((asm, s), q) u`) combining
assembly `asm` reaching stage `s` (`1 ≤ s`) with cross-supply throughput `q` at stage `s - 1`. -/
def CatalyticRateLive (ctx : (List Nat × Nat) × Nat) (u : List Nat) : Prop :=
  let asm := ctx.1.1
  let s := ctx.1.2
  let q := ctx.2
  1 ≤ s ∧ evalStages (fun x => x = 0) asm s ∧ CrossSupplyLive (s - 1, q) u

def RateContextWithin (k : Nat) (ctx : (List Nat × Nat) × Nat) : Prop :=
  AdmissibleWithin k ctx.1.1 ∧ 0 < ctx.2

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

/-- **Crown Jewel (`generated_context_hierarchy_strict`):** Unified `CatalyticRateLive` hierarchy
strictly separating scale class `k` from `k + 1` at every depth `k : Nat`. -/
theorem generated_context_hierarchy_strict (k : Nat) :
    ContextEqWithin (RateContextWithin k) CatalyticRateLive (leftSystem k) (rightSystem k) ∧
    RateContextWithin (k + 1) ((separator k, k + 1), 1) ∧
    CatalyticRateLive ((separator k, k + 1), 1) (leftSystem k) ∧
    ¬ CatalyticRateLive ((separator k, k + 1), 1) (rightSystem k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨⟨asm, s⟩, q⟩ ⟨hAdm, hqPos⟩
    have hMatch : ∀ s', 1 ≤ s' → s' ≤ k →
        getNat (leftSystem k) (s' - 1) = getNat (rightSystem k) (s' - 1) := by
      intro s' hs1 hsk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_trans hs1 hsk)
      have hLt : s' - 1 < (replicateZero k).length := by
        rw [replicateZero_length k]
        exact nat_sub_lt_of_lt_add hkPos (Nat.lt_of_le_of_lt hsk (Nat.lt_succ_self k))
      dsimp only [leftSystem, rightSystem]
      rw [getNat_append_left (replicateZero k) [1] hLt, getNat_replicateZero, getNat_replicateZero]
    refine ⟨?_, ?_⟩
    · rintro ⟨hs1, hEv, hCross⟩
      have hsk := chain_depth_reach_bound asm k hAdm s hEv
      have hQ : q ≤ getNat (leftSystem k) (s - 1) :=
        (crossSupply_context_iff (leftSystem k) (s - 1) q hqPos).mp hCross
      rw [hMatch s hs1 hsk] at hQ
      exact ⟨hs1, hEv, (crossSupply_context_iff (rightSystem k) (s - 1) q hqPos).mpr hQ⟩
    · rintro ⟨hs1, hEv, hCross⟩
      have hsk := chain_depth_reach_bound asm k hAdm s hEv
      have hQ : q ≤ getNat (rightSystem k) (s - 1) :=
        (crossSupply_context_iff (rightSystem k) (s - 1) q hqPos).mp hCross
      rw [← hMatch s hs1 hsk] at hQ
      exact ⟨hs1, hEv, (crossSupply_context_iff (leftSystem k) (s - 1) q hqPos).mpr hQ⟩
  · dsimp only [RateContextWithin, AdmissibleWithin, separator]
    rw [buildChain_length (k + 1)]
    exact ⟨Nat.le_refl (k + 1), Nat.succ_pos 0⟩
  · refine ⟨Nat.succ_pos k, buildChain_reaches (k + 1) (k + 1) (Nat.le_refl (k + 1)), ?_⟩
    have hEqIdx : (k + 1) - 1 = (replicateZero k).length := by
      rw [replicateZero_length k]
      exact Naturals.add_sub_cancel k 1
    refine (crossSupply_context_iff (leftSystem k) ((k + 1) - 1) 1 (Nat.succ_pos 0)).mpr ?_
    dsimp only [leftSystem]
    rw [hEqIdx, getNat_append_exact]
    exact Nat.le_refl 1
  · rintro ⟨_, _, hCross⟩
    have hQ := (crossSupply_context_iff (rightSystem k) ((k + 1) - 1) 1 (Nat.succ_pos 0)).mp hCross
    dsimp only [rightSystem] at hQ
    rw [getNat_replicateZero] at hQ
    exact Nat.not_succ_le_zero 0 hQ

/-- Anti-ranking directly inside the SAME `CatalyticRateLive` hierarchy once `2 ≤ k`: no total
preorder respects `CatalyticRateLive` across `RateContextWithin k`. -/
theorem catalyticRate_anti_ranking (k : Nat) (hk : 2 ≤ k)
    (le : List Nat → List Nat → Prop) (total : ∀ u v, le u v ∨ le v u) :
    ¬ SafeOrder (fun ctx u => RateContextWithin k ctx ∧ CatalyticRateLive ctx u) le := by
  let a : List Nat := [1, 0]
  let b : List Nat := [0, 1]
  let ctx1 : (List Nat × Nat) × Nat := ((buildChain 1, 1), 1)
  let ctx2 : (List Nat × Nat) × Nat := ((buildChain 2, 2), 1)
  have hAdm1 : RateContextWithin k ctx1 := by
    dsimp only [RateContextWithin, AdmissibleWithin, ctx1]
    rw [buildChain_length 1]
    exact ⟨Nat.le_trans (Nat.le_succ 1) hk, Nat.succ_pos 0⟩
  have hAdm2 : RateContextWithin k ctx2 := by
    dsimp only [RateContextWithin, AdmissibleWithin, ctx2]
    rw [buildChain_length 2]
    exact ⟨hk, Nat.succ_pos 0⟩
  have hCA : RateContextWithin k ctx1 ∧ CatalyticRateLive ctx1 a :=
    ⟨hAdm1, Nat.succ_pos 0, buildChain_reaches 1 1 (Nat.le_refl 1),
      (crossSupply_context_iff a 0 1 (Nat.succ_pos 0)).mpr (Nat.le_refl 1)⟩
  have hCnB : ¬ (RateContextWithin k ctx1 ∧ CatalyticRateLive ctx1 b) := fun h =>
    Nat.not_succ_le_zero 0 ((crossSupply_context_iff b 0 1 (Nat.succ_pos 0)).mp h.2.2.2)
  have hDB : RateContextWithin k ctx2 ∧ CatalyticRateLive ctx2 b :=
    ⟨hAdm2, Nat.succ_pos 1, buildChain_reaches 2 2 (Nat.le_refl 2),
      (crossSupply_context_iff b 1 1 (Nat.succ_pos 0)).mpr (Nat.le_refl 1)⟩
  have hDnA : ¬ (RateContextWithin k ctx2 ∧ CatalyticRateLive ctx2 a) := fun h =>
    Nat.not_succ_le_zero 0 ((crossSupply_context_iff a 1 1 (Nat.succ_pos 0)).mp h.2.2.2)
  exact crossed_contexts_no_total_safe
    (fun ctx u => RateContextWithin k ctx ∧ CatalyticRateLive ctx u) le total hCA hCnB hDB hDnA

theorem catalytic_hierarchy_exponential_interface_bound (k m : Nat) :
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
  exact (crossSupply_exact_summary_sharp_bound k m).1 q codes hCover hExactD

/-- Maps a `Bool → Nat` allocation to its scale-`k` capability profile with `o true` placed at the
scale-`(k + 1)` separator stage `k`. -/
def scaleProfile (k : Nat) (o : Bool → Nat) : List Nat :=
  replicateZero k ++ [o true]

/-- Direct join to `Becoming.Optimum.least_of_room`: any optimizer of a scale-`k` rising order
with `Room` over an uncoupled scale-`(k + 1)` niche reserve (`true`) drives `oOpt true = 0`,
directly killing `CatalyticRateLive` on `separator k` for EVERY `q > 0`, whereas any reserve-keeping
allocation `oAlt` (`1 ≤ oAlt true`) sustains `separator k`. -/
theorem greedy_scale_k_drain_blocks_lift (k : Nat)
    {better : (Bool → Nat) → (Bool → Nat) → Prop}
    {eligible : (Bool → Nat) → Prop}
    (hRising : Optimum.Rising [false] better)
    (hRoom : Optimum.Room [false] [true] eligible)
    {o0 oOpt : Bool → Nat}
    (hBaseEligible : eligible o0) (hBaseZero : o0 true = 0)
    (hOpt : Requirement.Frontier eligible better oOpt) :
    oOpt true = 0 ∧
    (∀ q, 0 < q → ¬ CatalyticRateLive ((separator k, k + 1), q) (scaleProfile k oOpt)) ∧
    (∀ oAlt : Bool → Nat, 1 ≤ oAlt true →
      CatalyticRateLive ((separator k, k + 1), 1) (scaleProfile k oAlt)) := by
  have hLeast := Optimum.least_of_room hRising hRoom hOpt
  have hLe0 : oOpt true ≤ o0 true := hLeast true (.head []) o0 hBaseEligible
  have hEq0 : oOpt true = 0 := Nat.le_antisymm (hBaseZero ▸ hLe0) (Nat.zero_le _)
  have hEqIdx : (k + 1) - 1 = (replicateZero k).length := by
    rw [replicateZero_length k]
    exact Naturals.add_sub_cancel k 1
  refine ⟨hEq0, ?_, ?_⟩
  · rintro q hq ⟨_, _, hCross⟩
    have hLe := (crossSupply_context_iff (scaleProfile k oOpt) ((k + 1) - 1) q hq).mp hCross
    dsimp only [scaleProfile] at hLe
    rw [hEqIdx, getNat_append_exact] at hLe
    change q ≤ oOpt true at hLe
    rw [hEq0] at hLe
    exact Nat.not_lt_of_le hLe hq
  · intro oAlt hReserve
    refine ⟨Nat.succ_pos k, buildChain_reaches (k + 1) (k + 1) (Nat.le_refl (k + 1)), ?_⟩
    refine (crossSupply_context_iff (scaleProfile k oAlt) ((k + 1) - 1) 1 (Nat.succ_pos 0)).mpr ?_
    dsimp only [scaleProfile]
    rw [hEqIdx, getNat_append_exact]
    exact hReserve

/-! ## Part 6: Metaethical Firewall (`not_entails`) -/

def ScaleLiftHierarchyLaw (k : Nat) : Prop :=
  ContextEqWithin (RateContextWithin k) CatalyticRateLive (leftSystem k) (rightSystem k) ∧
  RateContextWithin (k + 1) ((separator k, k + 1), 1) ∧
  CatalyticRateLive ((separator k, k + 1), 1) (leftSystem k) ∧
  ¬ CatalyticRateLive ((separator k, k + 1), 1) (rightSystem k)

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
      ¬ Unrestricted (bounded (fun (pos _ : Bool) => pos = true))) :=
  let hFire := CausalConeDownstream.causal_cone_metaethical_firewall
    (Pos := Bool) (F := Bool) false false ScaleLiftHierarchyLaw (scaleLiftHierarchyLaw_holds 0)
  ⟨hFire.2.2,
   hFire.1,
   dynamicsLaw_admits_rival (scaleLiftHierarchyLaw_holds 0) ⟨false, false, fun h => Bool.noConfusion h⟩⟩

end ScaleIrreducibility

end Becoming
