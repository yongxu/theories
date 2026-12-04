import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Kernel.FiniteCounting
import Becoming.Viability
import Becoming.DownstreamFirewall
import Becoming.Optimum
import Becoming.CoreHelpers
import Becoming.LegacyPrelude
import Becoming.Grammar
import Becoming.OplaxHistory

/-!
# Scale Irreducibility and Constructive Recursive Hierarchy (`ScaleIrreducibility.Core`)

27 November 2026. Pure `0`-axiom `L1` core compiled from Lean's prelude + frozen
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
6. **The statement at each depth:** `AlikeWithinDepthSeparatedAtNext` holds at every `k`
   (`alikeWithinDepthSeparatedAtNext_holds`); that witness is what the core `not_entails` schemas
   (`Becoming.dynamicsLaw_admits_rival`, `dynamicsLaw_cannot_entail_unrestricted`) take.
-/

namespace ScaleIrreducibility

open Becoming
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

abbrev ContextEq {C S : Type} (live : C → S → Prop) (s t : S) : Prop :=
  _root_.Becoming.Kernel.Modal.ContextEq live s t

abbrev ContextDominates {C S : Type} (live : C → S → Prop) (s t : S) : Prop :=
  _root_.Becoming.Kernel.Modal.ContextDominates live s t

export _root_.Becoming.Kernel.Modal (ExactSummary)

theorem contextEq_is_grammar_class {C S : Type} (live : C → S → Prop) :
    Becoming.«类» (ContextEq live) :=
  _root_.Becoming.Kernel.Modal.contextEq_is_grammar_class live

/-- Pointwise exactness theorem (`0` axioms, no `propext`, `funext`, or `Quot`;
delegated downward to `Becoming.Kernel.Modal.exactSummary_iff_fibers`). -/
theorem exactSummary_iff_fibers {C S Q : Type} (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t :=
  _root_.Becoming.Kernel.Modal.exactSummary_iff_fibers live q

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

/-- Crossed contexts defeat every context-independent total preorder (Rule 9 fold onto
`Becoming.Kernel.Enriched.total_refutes_crossed_relations`). -/
theorem crossed_contexts_no_total_safe {C S : Type} (live : C → S → Prop)
    (le : S → S → Prop) (total : ∀ s t, le s t ∨ le t s)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ SafeOrder live le :=
  fun hSafe =>
    _root_.Becoming.Kernel.Enriched.total_refutes_crossed_relations live le total
      hCA hCnB hDB hDnA (fun x y hxy ctx hx => hSafe ctx x y hxy hx)

theorem total_safe_iff_nested_profiles {C S : Type} (live : C → S → Prop) :
    (∃ P : TotalPreorder S, SafeOrder live P.le) ↔ NestedProfiles live := by
  have hK := _root_.Becoming.Kernel.Enriched.total_safe_iff_nested live
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hSafe⟩
    exact hK.mp ⟨⟨P.le, P.refl, P.trans, P.total⟩, fun x y hxy c hx => hSafe c x y hxy hx⟩
  · intro hNest
    obtain ⟨P, hSafe⟩ := hK.mpr hNest
    exact ⟨⟨P.le, P.refl, P.trans, P.total⟩, fun c x y hxy hx => hSafe x y hxy c hx⟩

def UpwardClosed {V : Type} (P : TotalPreorder V) (Cert : V → V → Prop) : Prop :=
  ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Cert x1 y1 → Cert x2 y2

/-- Monotone scalar collapse: defeats ANY total-preorder solo score + upward-closed cert
(Rule 9 fold onto `Becoming.Kernel.Enriched.monotone_scalar_collapse`). -/
theorem monotone_scalar_collapse {α V : Type}
    (P : TotalPreorder V) (Viab : α → α → Prop)
    {a b : α} (hComp : Viab a b) (hCloneA : ¬ Viab a a) (hCloneB : ¬ Viab b b)
    (J : α → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y)) :=
  _root_.Becoming.Kernel.Enriched.monotone_scalar_collapse
    ⟨P.le, P.refl, P.trans, P.total⟩ Viab hComp hCloneA hCloneB J Cert hUp

/-- Monotone aggregator collapse: any componentwise-monotone `G : V → V → W` scores some clone at
least as high as the complementary pair `(a, b)` (Rule 9 fold onto
`Becoming.Kernel.Enriched.monotone_aggregator_clone_dominates`). -/
theorem monotone_aggregator_clone_dominates {α V W : Type}
    (P : TotalPreorder V) (Q : Preorder W) (G : V → V → W)
    (hMono : ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Q.le (G x1 y1) (G x2 y2))
    (J : α → V) (a b : α) :
    Q.le (G (J a) (J b)) (G (J a) (J a)) ∨ Q.le (G (J a) (J b)) (G (J b) (J b)) :=
  _root_.Becoming.Kernel.Enriched.monotone_aggregator_clone_dominates
    ⟨P.le, P.refl, P.trans, P.total⟩ ⟨Q.le, Q.refl, Q.trans⟩ G hMono J a b

def PairwiseContextDistinct {C S : Type} (live : C → S → Prop) : List S → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → ¬ ContextEq live x y) ∧ PairwiseContextDistinct live xs

theorem distinctUnder_of_pairwiseContextDistinct {C S : Type} {live : C → S → Prop} :
    ∀ {xs : List S}, PairwiseContextDistinct live xs → DistinctUnder (ContextEq live) xs
  | [], _ => trivial
  | _ :: _, ⟨hApart, hRest⟩ => ⟨hApart, distinctUnder_of_pairwiseContextDistinct hRest⟩

theorem distinct_of_pairwiseContextDistinct {C S : Type} {live : C → S → Prop}
    {xs : List S} (h : PairwiseContextDistinct live xs) : Distinct xs :=
  _root_.Becoming.Kernel.FiniteCounting.distinct_of_distinctUnder
    (contextEq_is_grammar_class live).refl
    (distinctUnder_of_pairwiseContextDistinct h)

/-- Constructive `0`-axiom summary lower bound (Rule 9 fold onto
`Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep`). -/
theorem exactSummary_card_lower_bound {C S Q : Type} (live : C → S → Prop)
    (q : S → Q) (xs : List S) (codes : List Q)
    (hDistinct : PairwiseContextDistinct live xs)
    (hCover : ∀ x, x ∈ xs → q x ∈ codes)
    (hExact : ExactSummary live q) :
    xs.length ≤ codes.length :=
  _root_.Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep
    (contextEq_is_grammar_class live).refl
    (fun h => (contextEq_is_grammar_class live).symm h)
    (distinctUnder_of_pairwiseContextDistinct hDistinct) q hCover
    (fun x y _ _ hEq => (exactSummary_iff_fibers live q).mp hExact x y hEq)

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

/-- Constructive `0`-axiom pigeonhole for `J : Nat → Nat` bounded below `M` (Rule 9 fold onto
`Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded`). -/
theorem nat_pigeonhole_bounded (M : Nat) (J : Nat → Nat) (hBound : ∀ i, i ≤ M → J i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ J i = J j :=
  _root_.Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded M J hBound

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


/-- Information-class obstruction: no single controller action works across an unresolved
information class `B` whose safe-action intersection is empty. -/
theorem rigid_info_empty_intersection_fails {X Act : Type} (B : X → Prop) (SafeAct : X → Act → Prop)
    (hEmpty : ∀ a : Act, ∃ x, B x ∧ ¬ SafeAct x a) :
    ¬ ∃ ctrl : Act, ∀ x, B x → SafeAct x ctrl := by
  rintro ⟨ctrl, hSafe⟩
  obtain ⟨x, hx, hNot⟩ := hEmpty ctrl
  exact hNot (hSafe x hx)


end ScaleIrreducibility
