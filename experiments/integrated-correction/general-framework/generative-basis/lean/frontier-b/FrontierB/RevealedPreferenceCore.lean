import Becoming.Weightings
import Becoming.EvaluativeIndependence
import Becoming.Clearing
import OpenFrontier.ConcernMorphogenesis

/-!
# Operational Revealed-Preference Emergence Without Pre-Supplied Weightings (`FrontierB.RevealedPreferenceCore`)

`FB1` / Gap 5A (`B5` / `08-METHOD.md` §12 item 12), `L1` module (`0` Mathlib and `0` project-L2/L3
imports, no direct `import Std`, `0` axioms `[]` on ALL authored declarations, `0` `sorry`,
`0` `private`, `0` `lemma`, `0` `class`, `0` `opaque`, `0` unnamed `instance`, `0` market words).

Removes the pre-supplied `Weighting` object from endogenous concern formation by working directly
with bare operational choice policies on finite menus of courses:

1. **Operational `ChoicePolicy` & `RevealedPref`:**
   - `ChoicePolicy Course` holds only a menu selection relation `select : List Course → Course → Prop`
     (no pre-supplied `Weighting`, utility table, or additive weights).
   - `RevealedPref P b a` reads "`a` is strictly revealed preferred over `b`" (matching
     `Becoming.Weighting.IncreasingInOwn`'s `R b a` convention): on both binary menu presentations
     `[a, b]` and `[b, a]`, `P` selects `a` and rejects `b`.
   - Proves unconditional irreflexivity (`revealedPref_irrefl`) and asymmetry (`revealedPref_asymm`),
     and characterizes `scorePolicy` and `netScorePolicy` (`StrictOrder`, Sen's contraction
     consistency `ContractConsistent`, and exact `<` revealed-preference biconditionals).
2. **Non-Additive Reflux-Consistent Revealed Order Emergence
   (`revealed_reflux_policy_induces_increasingInOwn`):**
   - Given a monotone scalar continuation representation (`hSelects : ∀ b a, RevealedPref P b a ↔
     contScore b < contScore a`, not required to be additive or representable by `Weighting.weighed`)
     where `contScore` depends only on `items`, is non-decreasing under single-item admission, and
     is strictly sensitive to single-item admissions on the causal-reflux closure
     `EvaluativeIndependence.ReachesAlong refluxRel · center`, proves that `RevealedPref P` is a
     `StrictOrder` (irreflexive and transitive) AND genuinely satisfies
     `Becoming.Weighting.IncreasingInOwn` on that reflux closure (joined to
     `Weighting.widensOwn_iff_every_increasingInOwn` and `Weighting.some_increasingInOwn_reverses`).
     (This derives `IncreasingInOwn` from single-item reflux sensitivity under a scalar score
     representation; it does not prove a Richter/Sen utility representation theorem from menu axioms.)
   - Joins directly to `OpenFrontier.ConcernMorphogenesis.RefluxUpdater` via
     `adaptive_reflux_policy_joins_morphogenesis` (wrapping `RefluxUpdater`'s additive
     `Weighting.weighed` tallies as a `ChoicePolicy` via `netScorePolicy`).
   - Provides two concrete witnesses on `Becoming.Clearing`:
     - `clearing_nonadditive_revealed_emergence_witness`: a 2-active-item **cardinally non-additive**
       score (`clearingSurvivalScore`: `0, 1, 2, 5`) not equal to `Weighting.weighed clearingItems w`
       as a score function (while its induced binary order on 2 active items coincides with an
       additive weighting), leaving the uncoupled `.dweller` unranked;
     - `synergy3_ordinally_nonadditive_revealed_emergence_witness`: a 3-active-item **ordinally
       non-additive** continuation score (`synergy3Score`) whose `RevealedPref` order itself violates
       additive separability (`{.source} ≻ {.clearer}` yet `{.clearer, .dweller} ≻ {.source, .dweller}`),
       refuting ALL signed net-weight (`Weighting.ranksNet`) and unsigned (`Weighting.weighed`)
       ordinal representations while still inducing `Weighting.Increasing` and `Weighting.IncreasingInOwn`
       for every `own`.
3. **Three Sharp Failure Countermodels:**
   - `(a)` Condorcet 3-voter majority `ChoicePolicy` refuting transitivity and scalar
     rationalizability (`cyclic_choice_refutes_transitivity`);
   - `(b)` Myopic / proxy-captured `ChoicePolicy` that IS a `StrictOrder`, yet strictly inverts
     `Weighting.IncreasingInOwn` on a delayed causal-reflux loss
     (`proxy_captured_policy_inverts_increasingInOwn`);
   - `(c)` Firewall 2 ceiling (`revealed_pref_respects_firewall2`, calling
     `Becoming.EvaluativeIndependence.Independent.cannot_entail`): an uncoupled one-way dependent
     (`.dweller` in `Becoming.Clearing`) is never forced into revealed preference by reflux dynamics.

What is not shown: whether any empirical agent's choice behavior satisfies reflux sensitivity,
menu consistency, or non-myopic continuation coupling (`AGENTS.md` Rule 2). No ethical commitment
or normative scope is derived from dynamics (`not_entails` / Firewall 2).
-/

namespace FrontierB.RevealedPreferenceCore

open Becoming
open OpenFrontier.ConcernMorphogenesis

/-! ## Part 1: Bare Adaptive `ChoicePolicy` & Operational `RevealedPref` -/

/-- A bare operational choice policy on finite menus of courses, holding NO pre-supplied
`Weighting` or utility table: `select menu c` holds when course `c` can be selected from `menu`. -/
structure ChoicePolicy (Course : Type) where
  select : List Course → Course → Prop

/-- Menu validity: a choice policy selects only courses actually present in the offered menu. -/
def MenuValid {Course : Type} (P : ChoicePolicy Course) : Prop :=
  ∀ menu c, P.select menu c → c ∈ menu

/-- Binary presentation-order invariance: swapping `[a, b]` to `[b, a]` preserves selection. -/
def BinaryOrderInvariant {Course : Type} (P : ChoicePolicy Course) : Prop :=
  ∀ a b c, P.select [a, b] c ↔ P.select [b, a] c

/-- Sen's Property α (menu contraction consistency): if `c` is selected from a larger menu `m₂`
and remains available in a sub-menu `m₁ ⊆ m₂`, then `c` is selected from `m₁`. -/
def ContractConsistent {Course : Type} (P : ChoicePolicy Course) : Prop :=
  ∀ m₁ m₂ c, (∀ x, x ∈ m₁ → x ∈ m₂) → c ∈ m₁ → P.select m₂ c → P.select m₁ c

/-- Operational strict revealed preference (`RevealedPref P b a` reads "`a` is strictly chosen over
`b`", matching `Becoming.Weighting.IncreasingInOwn`'s `R b a` convention): on both binary menu
presentations `[a, b]` and `[b, a]`, the policy selects `a` and rejects `b`. -/
def RevealedPref {Course : Type} (P : ChoicePolicy Course) (b a : Course) : Prop :=
  (P.select [a, b] a ∧ ¬ P.select [a, b] b) ∧
  (P.select [b, a] a ∧ ¬ P.select [b, a] b)

/-- Operational revealed preference is unconditionally irreflexive for every `ChoicePolicy`. -/
theorem revealedPref_irrefl {Course : Type} (P : ChoicePolicy Course) (a : Course) :
    ¬ RevealedPref P a a :=
  fun h => h.1.2 h.1.1

/-- Operational revealed preference is unconditionally asymmetric for every `ChoicePolicy`. -/
theorem revealedPref_asymm {Course : Type} (P : ChoicePolicy Course) {a b : Course}
    (hab : RevealedPref P b a) : ¬ RevealedPref P a b :=
  fun hba => hba.2.2 hab.1.1

/-- Operational menu-maximizing choice policy induced by an arbitrary continuation score
`score : Course → Nat` (not required to be additive or a `Weighting`). -/
def scorePolicy {Course : Type} (score : Course → Nat) : ChoicePolicy Course where
  select menu c := c ∈ menu ∧ ∀ d, d ∈ menu → score d ≤ score c

theorem scorePolicy_menuValid {Course : Type} (score : Course → Nat) :
    MenuValid (scorePolicy score) :=
  fun _ _ h => h.1

theorem scorePolicy_binaryOrderInvariant {Course : Type} (score : Course → Nat) :
    BinaryOrderInvariant (scorePolicy score) := by
  intro a b c
  constructor
  · intro ⟨hMem, hMax⟩
    refine ⟨?_, fun d hd => ?_⟩
    · match mem_cons_cases hMem with
      | .inl hca => exact .tail _ (hca ▸ .head _)
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hcb => exact hcb ▸ .head _
        | .inr hNil => nomatch hNil
    · match mem_cons_cases hd with
      | .inl hdb => exact hMax d (hdb ▸ .tail _ (.head _))
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hda => exact hMax d (hda ▸ .head _)
        | .inr hNil => nomatch hNil
  · intro ⟨hMem, hMax⟩
    refine ⟨?_, fun d hd => ?_⟩
    · match mem_cons_cases hMem with
      | .inl hcb => exact .tail _ (hcb ▸ .head _)
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hca => exact hca ▸ .head _
        | .inr hNil => nomatch hNil
    · match mem_cons_cases hd with
      | .inl hda => exact hMax d (hda ▸ .tail _ (.head _))
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hdb => exact hMax d (hdb ▸ .head _)
        | .inr hNil => nomatch hNil

theorem scorePolicy_contractConsistent {Course : Type} (score : Course → Nat) :
    ContractConsistent (scorePolicy score) :=
  fun _ _ _ hSub hc hSel => ⟨hc, fun d hd => hSel.2 d (hSub d hd)⟩

/-- Exact operational characterization of `scorePolicy`: `a` is strictly revealed preferred to `b`
iff `score b < score a`. -/
theorem scorePolicy_revealedPref_iff {Course : Type} (score : Course → Nat) (b a : Course) :
    RevealedPref (scorePolicy score) b a ↔ score b < score a := by
  constructor
  · intro h
    have hNotLe : ¬ score a ≤ score b := by
      intro hle
      refine h.1.2 ⟨.tail _ (.head _), fun d hd => ?_⟩
      match mem_cons_cases hd with
      | .inl hda => exact hda ▸ hle
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hdb => exact hdb ▸ Nat.le_refl (score b)
        | .inr hNil => nomatch hNil
    exact Nat.lt_of_not_le hNotLe
  · intro hlt
    have hle : score b ≤ score a := Nat.le_of_lt hlt
    have hNotLe : ¬ score a ≤ score b := Nat.not_le_of_gt hlt
    refine ⟨⟨⟨.head _, fun d hd => ?_⟩, fun hSelB => hNotLe (hSelB.2 a (.head _))⟩,
            ⟨⟨.tail _ (.head _), fun d hd => ?_⟩, fun hSelB => hNotLe (hSelB.2 a (.tail _ (.head _)))⟩⟩
    · match mem_cons_cases hd with
      | .inl hda => exact hda ▸ Nat.le_refl (score a)
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hdb => exact hdb ▸ hle
        | .inr hNil => nomatch hNil
    · match mem_cons_cases hd with
      | .inl hdb => exact hdb ▸ hle
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hda => exact hda ▸ Nat.le_refl (score a)
        | .inr hNil => nomatch hNil

theorem scorePolicy_strictOrder {Course : Type} (score : Course → Nat) :
    EvaluativeIndependence.StrictOrder (RevealedPref (scorePolicy score)) :=
  ⟨revealedPref_irrefl (scorePolicy score),
   fun _ _ _ h1 h2 =>
     (scorePolicy_revealedPref_iff score _ _).mpr
       (Nat.lt_trans ((scorePolicy_revealedPref_iff score _ _).mp h1)
         ((scorePolicy_revealedPref_iff score _ _).mp h2))⟩

/-- Operational menu-maximizing choice policy induced by a subtraction-free net continuation
pair `(gain, draw) : Course → Nat`. -/
def netScorePolicy {Course : Type} (gain draw : Course → Nat) : ChoicePolicy Course where
  select menu c := c ∈ menu ∧ ∀ d, d ∈ menu → gain d + draw c ≤ gain c + draw d

theorem netScorePolicy_menuValid {Course : Type} (gain draw : Course → Nat) :
    MenuValid (netScorePolicy gain draw) :=
  fun _ _ h => h.1

theorem netScorePolicy_contractConsistent {Course : Type} (gain draw : Course → Nat) :
    ContractConsistent (netScorePolicy gain draw) :=
  fun _ _ _ hSub hc hSel => ⟨hc, fun d hd => hSel.2 d (hSub d hd)⟩

/-- Exact operational characterization of `netScorePolicy`: `a` is strictly revealed preferred to
`b` iff `gain b + draw a < gain a + draw b`. -/
theorem netScorePolicy_revealedPref_iff {Course : Type} (gain draw : Course → Nat) (b a : Course) :
    RevealedPref (netScorePolicy gain draw) b a ↔ gain b + draw a < gain a + draw b := by
  constructor
  · intro h
    have hNotLe : ¬ gain a + draw b ≤ gain b + draw a := by
      intro hle
      refine h.1.2 ⟨.tail _ (.head _), fun d hd => ?_⟩
      match mem_cons_cases hd with
      | .inl hda => exact hda ▸ hle
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hdb => exact hdb ▸ Nat.le_refl _
        | .inr hNil => nomatch hNil
    exact Nat.lt_of_not_le hNotLe
  · intro hlt
    have hle : gain b + draw a ≤ gain a + draw b := Nat.le_of_lt hlt
    have hNotLe : ¬ gain a + draw b ≤ gain b + draw a := Nat.not_le_of_gt hlt
    refine ⟨⟨⟨.head _, fun d hd => ?_⟩, fun hSelB => hNotLe (hSelB.2 a (.head _))⟩,
            ⟨⟨.tail _ (.head _), fun d hd => ?_⟩, fun hSelB => hNotLe (hSelB.2 a (.tail _ (.head _)))⟩⟩
    · match mem_cons_cases hd with
      | .inl hda => exact hda ▸ Nat.le_refl _
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hdb => exact hdb ▸ hle
        | .inr hNil => nomatch hNil
    · match mem_cons_cases hd with
      | .inl hdb => exact hdb ▸ hle
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hda => exact hda ▸ Nat.le_refl _
        | .inr hNil => nomatch hNil

theorem nat_lt_of_add_lt_right {m n k : Nat} (h : m + k < n + k) : m < n :=
  EvaluativeIndependence.nat_lt_of_add_lt_left
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_comm k m))
      (Nat.lt_of_lt_of_le h (Nat.le_of_eq (Nat.add_comm n k))))

theorem nat_four_sum_swap (a b c d : Nat) : (a + b) + (c + d) = (a + d) + (c + b) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d),
    Nat.add_comm b d, Nat.add_assoc a c (d + b), Nat.add_left_comm c d b, ← Nat.add_assoc a d (c + b)]

theorem netScorePolicy_strictOrder {Course : Type} (gain draw : Course → Nat) :
    EvaluativeIndependence.StrictOrder (RevealedPref (netScorePolicy gain draw)) := by
  refine ⟨revealedPref_irrefl (netScorePolicy gain draw), fun x y z hxy hyz => ?_⟩
  have h1 : gain x + draw y < gain y + draw x := (netScorePolicy_revealedPref_iff gain draw x y).mp hxy
  have h2 : gain y + draw z < gain z + draw y := (netScorePolicy_revealedPref_iff gain draw y z).mp hyz
  have hSum : (gain x + draw y) + (gain y + draw z) < (gain y + draw x) + (gain z + draw y) :=
    Nat.add_lt_add h1 h2
  have hL : (gain x + draw y) + (gain y + draw z) = (gain x + draw z) + (gain y + draw y) :=
    nat_four_sum_swap (gain x) (draw y) (gain y) (draw z)
  have hR : (gain y + draw x) + (gain z + draw y) = (gain z + draw x) + (gain y + draw y) := by
    rw [Nat.add_comm (gain y + draw x) (gain z + draw y)]
    exact nat_four_sum_swap (gain z) (draw y) (gain y) (draw x)
  have hCancel : (gain x + draw z) + (gain y + draw y) < (gain z + draw x) + (gain y + draw y) :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq hL.symm) (Nat.lt_of_lt_of_le hSum (Nat.le_of_eq hR))
  exact (netScorePolicy_revealedPref_iff gain draw x z).mpr (nat_lt_of_add_lt_right hCancel)

/-! ## Part 2: Non-Additive Reflux-Consistent Revealed Order Emergence -/

/-- Admit a single item `x` into course `c` using boolean equality `eqX`. -/
def admitOne {X : Type} (eqX : X → X → Bool) (c : X → Bool) (x : X) : X → Bool :=
  fun y => eqX y x || c y

/-- A continuation score depends only on the admissions over the listed `items`. -/
def ScoreDependsOn {X : Type} (items : List X) (contScore : (X → Bool) → Nat) : Prop :=
  ∀ c₁ c₂ : X → Bool, (∀ y, y ∈ items → c₁ y = c₂ y) → contScore c₁ = contScore c₂

/-- Admitting any listed item never lowers the operational continuation score. -/
def ScoreNonDecreasingOn {X : Type} (items : List X) (eqX : X → X → Bool)
    (contScore : (X → Bool) → Nat) : Prop :=
  ∀ c x, x ∈ items → c x = false → contScore c ≤ contScore (admitOne eqX c x)

/-- Admitting any listed item in the causal-reflux closure of `center` strictly increases the
operational continuation score (without requiring additivity or a pre-supplied `Weighting`). -/
def ScoreRefluxSensitiveOn {X : Type} (items : List X) (eqX : X → X → Bool)
    (refluxRel : X → X → Prop) (center : X) (contScore : (X → Bool) → Nat) : Prop :=
  ∀ c x, x ∈ items → EvaluativeIndependence.ReachesAlong refluxRel x center → c x = false →
    contScore c < contScore (admitOne eqX c x)

/-- Sequentially admit onto `b` every item `x ∈ xs` that `a` admits. -/
def patchOn {X : Type} (eqX : X → X → Bool) :
    List X → (X → Bool) → (X → Bool) → (X → Bool)
  | [], b, _ => b
  | x :: xs, b, a =>
    cond (a x) (admitOne eqX (patchOn eqX xs b a) x) (patchOn eqX xs b a)

theorem admitOne_eq_of_true {X : Type} {eqX : X → X → Bool}
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y) {c : X → Bool} {x : X} (hcx : c x = true)
    (y : X) : admitOne eqX c x y = c y := by
  unfold admitOne
  cases heq : eqX y x with
  | true =>
    have hyx : y = x := (eqX_true y x).mp heq
    rw [hyx, hcx]
    rfl
  | false => rfl

theorem patchOn_preserves_true {X : Type} (eqX : X → X → Bool) (a b : X → Bool) (y : X)
    (hby : b y = true) : ∀ xs : List X, patchOn eqX xs b a y = true
  | [] => hby
  | x :: xs => by
    show cond (a x) (admitOne eqX (patchOn eqX xs b a) x) (patchOn eqX xs b a) y = true
    cases a x with
    | false => exact patchOn_preserves_true eqX a b y hby xs
    | true =>
      show (eqX y x || patchOn eqX xs b a y) = true
      rw [patchOn_preserves_true eqX a b y hby xs]
      cases eqX y x <;> rfl

theorem patchOn_true_of_mem {X : Type} {eqX : X → X → Bool}
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y) (a b : X → Bool) {y : X} (hay : a y = true) :
    ∀ {xs : List X}, y ∈ xs → patchOn eqX xs b a y = true
  | [], hMem => nomatch hMem
  | x :: xs, hMem => by
    show cond (a x) (admitOne eqX (patchOn eqX xs b a) x) (patchOn eqX xs b a) y = true
    match mem_cons_cases hMem with
    | .inl hyx =>
      rw [← hyx, hay]
      show (eqX y y || patchOn eqX xs b a y) = true
      rw [(eqX_true y y).mpr rfl]
      rfl
    | .inr hRest =>
      cases a x with
      | false => exact patchOn_true_of_mem eqX_true a b hay hRest
      | true =>
        show (eqX y x || patchOn eqX xs b a y) = true
        rw [patchOn_true_of_mem eqX_true a b hay hRest]
        cases eqX y x <;> rfl

theorem patchOn_false_of_both_false {X : Type} {eqX : X → X → Bool}
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y) (a b : X → Bool) {y : X}
    (hay : a y = false) (hby : b y = false) :
    ∀ xs : List X, patchOn eqX xs b a y = false
  | [] => hby
  | x :: xs => by
    show cond (a x) (admitOne eqX (patchOn eqX xs b a) x) (patchOn eqX xs b a) y = false
    cases hax : a x with
    | false => exact patchOn_false_of_both_false eqX_true a b hay hby xs
    | true =>
      show (eqX y x || patchOn eqX xs b a y) = false
      have hFalseEq : eqX y x = false :=
        match heq : eqX y x with
        | false => rfl
        | true =>
          have hyx : y = x := (eqX_true y x).mp heq
          Bool.noConfusion ((hyx ▸ hay).symm.trans hax)
      rw [hFalseEq, patchOn_false_of_both_false eqX_true a b hay hby xs]
      rfl

theorem patchOn_agrees_on {X : Type} {eqX : X → X → Bool}
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y) {items : List X} {a b : X → Bool}
    (hInc : Weighting.IncludesOn items a b) :
    ∀ y, y ∈ items → patchOn eqX items b a y = a y := by
  intro y hy
  cases hay : a y with
  | true => exact patchOn_true_of_mem eqX_true a b hay hy
  | false =>
    have hby : b y = false :=
      match h : b y with
      | false => rfl
      | true => Bool.noConfusion (hay.symm.trans (hInc y hy h))
    exact patchOn_false_of_both_false eqX_true a b hay hby items

theorem mem_of_patchOn_flipped {X : Type} {eqX : X → X → Bool}
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y) (a b : X → Bool) {z : X} (hbz : b z = false) :
    ∀ {xs : List X}, patchOn eqX xs b a z = true → z ∈ xs
  | [], h => Bool.noConfusion (hbz.symm.trans h)
  | w :: ws, h => by
    change cond (a w) (admitOne eqX (patchOn eqX ws b a) w) (patchOn eqX ws b a) z = true at h
    cases haw : a w with
    | false =>
      rw [haw] at h
      exact .tail w (mem_of_patchOn_flipped eqX_true a b hbz h)
    | true =>
      rw [haw] at h
      change (eqX z w || patchOn eqX ws b a z) = true at h
      cases heq : eqX z w with
      | true =>
        have hzw : z = w := (eqX_true z w).mp heq
        exact hzw ▸ .head ws
      | false =>
        rw [heq] at h
        exact .tail w (mem_of_patchOn_flipped eqX_true a b hbz h)

theorem contScore_le_patchOn {X : Type} {items : List X} {eqX : X → X → Bool}
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y) {contScore : (X → Bool) → Nat}
    (hExt : ScoreDependsOn items contScore)
    (hMono : ScoreNonDecreasingOn items eqX contScore) (a b : X → Bool) :
    ∀ {xs : List X}, (∀ z, z ∈ xs → z ∈ items) → contScore b ≤ contScore (patchOn eqX xs b a)
  | [], _ => Nat.le_refl _
  | x :: xs, hSub => by
    have ih := contScore_le_patchOn eqX_true hExt hMono a b (fun z hz => hSub z (.tail x hz))
    show contScore b ≤ contScore (cond (a x) (admitOne eqX (patchOn eqX xs b a) x) (patchOn eqX xs b a))
    cases a x with
    | false => exact ih
    | true =>
      show contScore b ≤ contScore (admitOne eqX (patchOn eqX xs b a) x)
      cases hcx : patchOn eqX xs b a x with
      | true =>
        have hEq := hExt (admitOne eqX (patchOn eqX xs b a) x) (patchOn eqX xs b a)
          (fun y _ => admitOne_eq_of_true eqX_true hcx y)
        exact Nat.le_trans ih (Nat.le_of_eq hEq.symm)
      | false =>
        exact Nat.le_trans ih (hMono (patchOn eqX xs b a) x (hSub x (.head xs)) hcx)

theorem contScore_lt_patchOn_of_reflux {X : Type} {items : List X} {eqX : X → X → Bool}
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y)
    {refluxRel : X → X → Prop} {center : X} {contScore : (X → Bool) → Nat}
    (hExt : ScoreDependsOn items contScore)
    (hMono : ScoreNonDecreasingOn items eqX contScore)
    (hStrict : ScoreRefluxSensitiveOn items eqX refluxRel center contScore)
    (a b : X → Bool) :
    ∀ {xs : List X}, (∀ z, z ∈ xs → z ∈ items) →
      (∃ x, x ∈ xs ∧ EvaluativeIndependence.ReachesAlong refluxRel x center ∧
        a x = true ∧ b x = false) →
      contScore b < contScore (patchOn eqX xs b a)
  | [], _, ⟨_, hMem, _⟩ => nomatch hMem
  | z :: xs, hSub, ⟨x, hMem, hReach, hax, hbx⟩ => by
    have hSubTail : ∀ w, w ∈ xs → w ∈ items := fun w hw => hSub w (.tail z hw)
    have hStepLe : contScore (patchOn eqX xs b a) ≤ contScore (patchOn eqX (z :: xs) b a) := by
      show contScore (patchOn eqX xs b a) ≤
        contScore (cond (a z) (admitOne eqX (patchOn eqX xs b a) z) (patchOn eqX xs b a))
      cases a z with
      | false => exact Nat.le_refl _
      | true =>
        show contScore (patchOn eqX xs b a) ≤ contScore (admitOne eqX (patchOn eqX xs b a) z)
        cases hcz : patchOn eqX xs b a z with
        | true =>
          exact Nat.le_of_eq (hExt _ _ (fun y _ => admitOne_eq_of_true eqX_true hcz y)).symm
        | false =>
          exact hMono (patchOn eqX xs b a) z (hSub z (.head xs)) hcz
    match mem_cons_cases hMem with
    | .inr hInTail =>
      have ih := contScore_lt_patchOn_of_reflux eqX_true hExt hMono hStrict a b hSubTail
        ⟨x, hInTail, hReach, hax, hbx⟩
      exact Nat.lt_of_lt_of_le ih hStepLe
    | .inl hxz =>
      subst hxz
      cases hcx : patchOn eqX xs b a x with
      | true =>
        have hxTail : x ∈ xs := mem_of_patchOn_flipped eqX_true a b hbx hcx
        have ih := contScore_lt_patchOn_of_reflux eqX_true hExt hMono hStrict a b hSubTail
          ⟨x, hxTail, hReach, hax, hbx⟩
        exact Nat.lt_of_lt_of_le ih hStepLe
      | false =>
        have hLe := contScore_le_patchOn eqX_true hExt hMono a b hSubTail
        have hGt : contScore (patchOn eqX xs b a) < contScore (admitOne eqX (patchOn eqX xs b a) x) :=
          hStrict (patchOn eqX xs b a) x (hSub x (.head xs)) hReach hcx
        have hUnfold : patchOn eqX (x :: xs) b a = admitOne eqX (patchOn eqX xs b a) x := by
          show cond (a x) (admitOne eqX (patchOn eqX xs b a) x) (patchOn eqX xs b a) =
            admitOne eqX (patchOn eqX xs b a) x
          rw [hax]
          rfl
        rw [hUnfold]
        exact Nat.lt_of_le_of_lt hLe hGt

/-- **Flagship Theorem 1 (`revealed_reflux_policy_induces_increasingInOwn`):**
Given a scalar continuation representation `hSelects : ∀ b a, RevealedPref P b a ↔ contScore b < contScore a`
for an operational `ChoicePolicy (X → Bool)` — where `contScore` is NOT required to be additive or
representable by a `Weighting`, only to depend on `items`, be non-decreasing under single-item
admission, and be strictly sensitive to single-item admission on the causal-reflux closure
`EvaluativeIndependence.ReachesAlong refluxRel · center` (this takes `hSelects` as premise rather
than deriving Richter/Sen scalar representation from menu axioms alone):
1. `RevealedPref P` is a strict partial order (`EvaluativeIndependence.StrictOrder`, irreflexive
   and transitive);
2. `RevealedPref P` genuinely satisfies `Becoming.Weighting.IncreasingInOwn` on `inRefluxClosure`;
3. Every widening `a` of `b` adding a causal-reflux item is ranked above `b` both by
   `RevealedPref P` and by every `IncreasingInOwn` order (`Weighting.widensOwn_iff_every_increasingInOwn`);
4. Any item kept by `b` beyond `a` (`Weighting.ExceedsOn`) can still be reversed by some
   `IncreasingInOwn` order (`Weighting.some_increasingInOwn_reverses`). -/
theorem revealed_reflux_policy_induces_increasingInOwn
    {X : Type} (items : List X) (eqX : X → X → Bool)
    (eqX_true : ∀ x y, eqX x y = true ↔ x = y)
    (refluxRel : X → X → Prop) (center : X)
    (inRefluxClosure : X → Bool)
    (hClosure : ∀ x, x ∈ items →
      (inRefluxClosure x = true ↔ EvaluativeIndependence.ReachesAlong refluxRel x center))
    (P : ChoicePolicy (X → Bool)) (contScore : (X → Bool) → Nat)
    (hSelects : ∀ b a, RevealedPref P b a ↔ contScore b < contScore a)
    (hExt : ScoreDependsOn items contScore)
    (hMono : ScoreNonDecreasingOn items eqX contScore)
    (hStrict : ScoreRefluxSensitiveOn items eqX refluxRel center contScore) :
    EvaluativeIndependence.StrictOrder (RevealedPref P) ∧
    Weighting.IncreasingInOwn items inRefluxClosure (RevealedPref P) ∧
    (∀ a b : X → Bool,
      Weighting.WidensOn items a b →
      (∃ x, x ∈ items ∧ EvaluativeIndependence.ReachesAlong refluxRel x center ∧
        a x = true ∧ b x = false) →
      RevealedPref P b a ∧
      (∀ R, Weighting.IncreasingInOwn items inRefluxClosure R → R b a)) ∧
    (∀ a b : X → Bool, Weighting.ExceedsOn items b a →
      ∃ R, Weighting.IncreasingInOwn items inRefluxClosure R ∧ R a b ∧ ¬ R b a) := by
  have hOrder : EvaluativeIndependence.StrictOrder (RevealedPref P) :=
    ⟨revealedPref_irrefl P,
     fun _ _ _ h1 h2 => (hSelects _ _).mpr (Nat.lt_trans ((hSelects _ _).mp h1) ((hSelects _ _).mp h2))⟩
  have hInc : Weighting.IncreasingInOwn items inRefluxClosure (RevealedPref P) := by
    intro a b hWid ⟨x, hxMem, hxClos, hax, hbx⟩
    have hReach : EvaluativeIndependence.ReachesAlong refluxRel x center := (hClosure x hxMem).mp hxClos
    have hLtPatch : contScore b < contScore (patchOn eqX items b a) :=
      contScore_lt_patchOn_of_reflux eqX_true hExt hMono hStrict a b (fun _ hz => hz)
        ⟨x, hxMem, hReach, hax, hbx⟩
    have hEqPatch : contScore (patchOn eqX items b a) = contScore a :=
      hExt (patchOn eqX items b a) a (patchOn_agrees_on eqX_true hWid.1)
    exact (hSelects b a).mpr (Nat.lt_of_lt_of_eq hLtPatch hEqPatch)
  refine ⟨hOrder, hInc, fun a b hWid ⟨x, hxMem, hxReach, hax, hbx⟩ => ?_,
    fun _ _ hExc => Weighting.some_increasingInOwn_reverses hExc⟩
  have hAdds : Weighting.AddsOwn items inRefluxClosure a b :=
    ⟨x, hxMem, (hClosure x hxMem).mpr hxReach, hax, hbx⟩
  exact ⟨hInc a b hWid hAdds,
    (Weighting.widensOwn_iff_every_increasingInOwn (items := items)
      (own := inRefluxClosure) (a := a) (b := b)).mp ⟨hWid, hAdds⟩⟩

/-- Operational adaptive choice policy induced at step `t` by wrapping
`ConcernMorphogenesis.RefluxUpdater`'s additive `Weighting.weighed` tallies (`U.posAt feedback t`
and `U.base`) as a bare `ChoicePolicy` via `netScorePolicy`. -/
def adaptiveRefluxPolicy {X : Type} (U : RefluxUpdater X) (feedback : Nat → X → Bool) (t : Nat) :
    ChoicePolicy (X → Bool) :=
  netScorePolicy (Weighting.weighed U.items (U.posAt feedback t)) (Weighting.weighed U.items U.base)

/-- **Direct Join to `OpenFrontier.ConcernMorphogenesis` (`adaptive_reflux_policy_joins_morphogenesis`):**
Under the reflux-pulse hypotheses of `coupled_reflux_induces_increasingInOwn_on_closure`, for every
`t ≥ T`, `adaptiveRefluxPolicy` (which wraps `RefluxUpdater`'s additive `Weighting.weighed` tallies
via `netScorePolicy`) is menu-valid and contraction-consistent, its `RevealedPref` agrees
identically with `U.ranksAt feedback t`, is a `StrictOrder`, and satisfies
`Becoming.Weighting.IncreasingInOwn` on the causal-reflux closure. -/
theorem adaptive_reflux_policy_joins_morphogenesis
    {X : Type} (U : RefluxUpdater X)
    (refluxRel : X → X → Prop) (center : X)
    (inRefluxClosure : X → Bool)
    (hOwnEq : ∀ x, U.own x = inRefluxClosure x)
    (hClosure : ∀ x, x ∈ U.items →
      (inRefluxClosure x = true ↔ EvaluativeIndependence.ReachesAlong refluxRel x center))
    (feedback : Nat → X → Bool) {B K T : Nat}
    (ownBase : ∀ x, x ∈ U.items → inRefluxClosure x = true → U.base x ≤ B)
    (offBase : ∀ y, y ∈ U.items → inRefluxClosure y = false → U.base y ≤ U.initPos y)
    (probed : ∀ x, x ∈ U.items → inRefluxClosure x = true →
      K ≤ refluxHitCount feedback T x)
    (enough : B < K * U.stepGain) :
    ∀ t, T ≤ t →
      MenuValid (adaptiveRefluxPolicy U feedback t) ∧
      ContractConsistent (adaptiveRefluxPolicy U feedback t) ∧
      (∀ b a, RevealedPref (adaptiveRefluxPolicy U feedback t) b a ↔ U.ranksAt feedback t b a) ∧
      EvaluativeIndependence.StrictOrder (RevealedPref (adaptiveRefluxPolicy U feedback t)) ∧
      Weighting.IncreasingInOwn U.items inRefluxClosure
        (RevealedPref (adaptiveRefluxPolicy U feedback t)) := by
  have hMorph := coupled_reflux_induces_increasingInOwn_on_closure
    U refluxRel center inRefluxClosure hOwnEq hClosure feedback ownBase offBase probed enough
  intro t ht
  have hIff : ∀ b a, RevealedPref (adaptiveRefluxPolicy U feedback t) b a ↔ U.ranksAt feedback t b a :=
    fun b a => netScorePolicy_revealedPref_iff
      (Weighting.weighed U.items (U.posAt feedback t)) (Weighting.weighed U.items U.base) b a
  refine ⟨netScorePolicy_menuValid _ _, netScorePolicy_contractConsistent _ _, hIff,
    netScorePolicy_strictOrder _ _, ?_⟩
  intro a b hWid hAdds
  exact (hIff b a).mpr ((hMorph.1 t ht).2 a b hWid hAdds)

/-! ### Concrete Non-Additive Non-Vacuous Witness on `Becoming.Clearing` -/

/-- Decidable boolean equality on `Clearing.Formation`. -/
def clearingEq : Clearing.Formation → Clearing.Formation → Bool
  | .source, .source => true
  | .source, .clearer => false
  | .source, .dweller => false
  | .clearer, .source => false
  | .clearer, .clearer => true
  | .clearer, .dweller => false
  | .dweller, .source => false
  | .dweller, .clearer => false
  | .dweller, .dweller => true

theorem clearingEq_true_iff : ∀ x y : Clearing.Formation, clearingEq x y = true ↔ x = y
  | .source, .source => ⟨fun _ => rfl, fun _ => rfl⟩
  | .clearer, .clearer => ⟨fun _ => rfl, fun _ => rfl⟩
  | .dweller, .dweller => ⟨fun _ => rfl, fun _ => rfl⟩
  | .source, .clearer => ⟨fun h => Bool.noConfusion h, fun h => Clearing.Formation.noConfusion h⟩
  | .source, .dweller => ⟨fun h => Bool.noConfusion h, fun h => Clearing.Formation.noConfusion h⟩
  | .clearer, .source => ⟨fun h => Bool.noConfusion h, fun h => Clearing.Formation.noConfusion h⟩
  | .clearer, .dweller => ⟨fun h => Bool.noConfusion h, fun h => Clearing.Formation.noConfusion h⟩
  | .dweller, .source => ⟨fun h => Bool.noConfusion h, fun h => Clearing.Formation.noConfusion h⟩
  | .dweller, .clearer => ⟨fun h => Bool.noConfusion h, fun h => Clearing.Formation.noConfusion h⟩

/-- Direct causal-reflux edge in `Becoming.Clearing`: `.source` feeds `.clearer`, while `.dweller`
has zero causal reflux back onto `.clearer` or `.source`. -/
def clearingRefluxRel (x y : Clearing.Formation) : Prop :=
  x = .source ∧ y = .clearer

theorem clearingRefluxClosure_iff (x : Clearing.Formation) :
    clearingRefluxClosure x = true ↔
      EvaluativeIndependence.ReachesAlong clearingRefluxRel x .clearer := by
  cases x with
  | source =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl Clearing.Formation.source) ⟨rfl, rfl⟩,
      fun _ => rfl⟩
  | clearer =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl Clearing.Formation.clearer, fun _ => rfl⟩
  | dweller =>
    refine ⟨fun h => Bool.noConfusion h, fun h => ?_⟩
    have hEq : ∀ a b, EvaluativeIndependence.ReachesAlong clearingRefluxRel a b →
        a = .dweller → b = .dweller := by
      intro a b hr
      induction hr with
      | refl => intro ha; exact ha
      | @step y z _ hstep ih =>
        intro ha
        have hy : y = .dweller := ih ha
        exact Clearing.Formation.noConfusion (hy.symm.trans hstep.1)
    exact Clearing.Formation.noConfusion (hEq .dweller .clearer h rfl)

/-- Cardinally non-additive 2-active-item operational continuation score on `Clearing`:
- `0` if neither `.source` nor `.clearer` continues;
- `1` if only `.source` continues;
- `2` if only `.clearer` continues (brief initial stock);
- `5` if BOTH `.source` and `.clearer` continue (sustained renewal + synergy, `5 ≠ 1 + 2`);
- independent of the uncoupled one-way dependent `.dweller`.
(Note: as a score function this is cardinally non-additive, whereas on 2 active items its induced
ordinal preference coincides with additive weights `(1, 2, 0)`; see `synergy3Score` below for genuine
3-active-item **ordinal** non-additivity.) -/
def clearingSurvivalScore (c : Clearing.Formation → Bool) : Nat :=
  match c .source, c .clearer with
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 5

/-- Course keeping only `.clearer` (dropping its feeder `.source` and `.dweller`). -/
def clearingOnlyClearer : Clearing.Formation → Bool
  | .source => false
  | .clearer => true
  | .dweller => false

/-- Course keeping only `.source`. -/
def clearingOnlySource : Clearing.Formation → Bool
  | .source => true
  | .clearer => false
  | .dweller => false

/-- **Concrete Cardinally Non-Additive Score Witness (`clearing_nonadditive_revealed_emergence_witness`):**
1. `clearingSurvivalScore` is **cardinally non-additive**: NO weighting `w : Clearing.Formation → Nat`
   satisfies `∀ c, clearingSurvivalScore c = Weighting.weighed clearingItems w c` (though on 2 active
   items its ordinal binary relation still coincides with `(1, 2, 0)`; genuine ordinal non-additivity
   requires 3 active items and is proved in `synergy3_ordinally_nonadditive_revealed_emergence_witness`);
2. The operational policy `scorePolicy clearingSurvivalScore` is menu-valid, contraction-consistent,
   induces a `StrictOrder` `RevealedPref`, satisfies `Weighting.IncreasingInOwn clearingItems clearingRefluxClosure`,
   strictly prefers preserving the coupled reflux closure (`clearingRefluxClosure`) over dropping
   `.source` (`clearingOnlyClearer`), and leaves the uncoupled one-way dependent `.dweller` unranked
   (`¬ RevealedPref ... clearingRefluxClosure clearingAll`). -/
theorem clearing_nonadditive_revealed_emergence_witness :
    (¬ ∃ w : Clearing.Formation → Nat,
        ∀ c, clearingSurvivalScore c = Weighting.weighed clearingItems w c) ∧
    MenuValid (scorePolicy clearingSurvivalScore) ∧
    ContractConsistent (scorePolicy clearingSurvivalScore) ∧
    EvaluativeIndependence.StrictOrder (RevealedPref (scorePolicy clearingSurvivalScore)) ∧
    Weighting.IncreasingInOwn clearingItems clearingRefluxClosure
      (RevealedPref (scorePolicy clearingSurvivalScore)) ∧
    RevealedPref (scorePolicy clearingSurvivalScore) clearingOnlyClearer clearingRefluxClosure ∧
    ¬ RevealedPref (scorePolicy clearingSurvivalScore) clearingRefluxClosure clearingAll := by
  have hNonAdd : ¬ ∃ w : Clearing.Formation → Nat,
      ∀ c, clearingSurvivalScore c = Weighting.weighed clearingItems w c := by
    rintro ⟨w, hw⟩
    have hs : 1 = w .source + 0 := hw clearingOnlySource
    have hc : 2 = 0 + (w .clearer + 0) := hw clearingOnlyClearer
    have hsc : 5 = w .source + (w .clearer + 0) := hw clearingRefluxClosure
    have hws : w .source = 1 := (Nat.add_zero (w .source)).symm.trans hs.symm
    have hwc : w .clearer = 2 :=
      ((Nat.zero_add _).trans (Nat.add_zero (w .clearer))).symm.trans hc.symm
    rw [hws, hwc] at hsc
    exact absurd hsc (by decide)
  have hExt : ScoreDependsOn clearingItems clearingSurvivalScore := by
    intro c₁ c₂ hAgree
    have hs : c₁ .source = c₂ .source := hAgree .source (.head _)
    have hc : c₁ .clearer = c₂ .clearer := hAgree .clearer (.tail _ (.head _))
    unfold clearingSurvivalScore
    rw [hs, hc]
  have hMono : ScoreNonDecreasingOn clearingItems clearingEq clearingSurvivalScore := by
    intro c x _ hcx
    cases x with
    | source =>
      unfold clearingSurvivalScore admitOne clearingEq
      rw [hcx]
      cases c .clearer <;> exact by decide
    | clearer =>
      unfold clearingSurvivalScore admitOne clearingEq
      rw [hcx]
      cases c .source <;> exact by decide
    | dweller =>
      unfold clearingSurvivalScore admitOne clearingEq
      cases c .source <;> cases c .clearer <;> exact Nat.le_refl _
  have hStrict : ScoreRefluxSensitiveOn clearingItems clearingEq clearingRefluxRel .clearer
      clearingSurvivalScore := by
    intro c x _ hReach hcx
    have hBool : clearingRefluxClosure x = true := (clearingRefluxClosure_iff x).mpr hReach
    cases x with
    | source =>
      unfold clearingSurvivalScore admitOne clearingEq
      rw [hcx]
      cases c .clearer <;> exact by decide
    | clearer =>
      unfold clearingSurvivalScore admitOne clearingEq
      rw [hcx]
      cases c .source <;> exact by decide
    | dweller => exact Bool.noConfusion hBool
  have hMain := revealed_reflux_policy_induces_increasingInOwn
    clearingItems clearingEq clearingEq_true_iff clearingRefluxRel .clearer clearingRefluxClosure
    (fun x _ => clearingRefluxClosure_iff x)
    (scorePolicy clearingSurvivalScore) clearingSurvivalScore
    (scorePolicy_revealedPref_iff clearingSurvivalScore) hExt hMono hStrict
  refine ⟨hNonAdd, scorePolicy_menuValid _, scorePolicy_contractConsistent _,
    hMain.1, hMain.2.1, ?_, ?_⟩
  · exact (scorePolicy_revealedPref_iff clearingSurvivalScore _ _).mpr (by decide)
  · intro h
    exact Nat.lt_irrefl 5 ((scorePolicy_revealedPref_iff clearingSurvivalScore _ _).mp h)

/-! ### Genuine 3-Active-Item Ordinally Non-Additive Witness on `Becoming.Clearing` -/

/-- Course keeping `.source` and `.dweller` (dropping `.clearer`). -/
def clearingSourceDweller : Clearing.Formation → Bool
  | .source => true
  | .clearer => false
  | .dweller => true

/-- Course keeping `.clearer` and `.dweller` (dropping `.source`). -/
def clearingClearerDweller : Clearing.Formation → Bool
  | .source => false
  | .clearer => true
  | .dweller => true

/-- Genuine 3-active-item **ordinally non-additive** continuation score on `Clearing.Formation`:
- `∅ ↦ 0`
- `{.clearer} ↦ 1`, `{.dweller} ↦ 1`, `{.source} ↦ 2`
- `{.source, .clearer} ↦ 3`, `{.source, .dweller} ↦ 3`, `{.clearer, .dweller} ↦ 4`
- `{.source, .clearer, .dweller} ↦ 5`
Strictly increases on every single-item admission across all 3 items, yet exhibits a true
complementarity reversal `{.source} ≻ {.clearer}` (`2 > 1`) vs `{.clearer, .dweller} ≻ {.source, .dweller}`
(`4 > 3`), making its `RevealedPref` order unrepresentable by ANY signed (`Weighting.ranksNet`) or
unsigned (`Weighting.weighed`) additive weighting. -/
def synergy3Score (c : Clearing.Formation → Bool) : Nat :=
  match c .source, c .clearer, c .dweller with
  | false, false, false => 0
  | false, true,  false => 1
  | false, false, true  => 1
  | true,  false, false => 2
  | true,  true,  false => 3
  | true,  false, true  => 3
  | false, true,  true  => 4
  | true,  true,  true  => 5

/-- **Genuine 3-Active-Item Ordinally Non-Additive Witness
(`synergy3_ordinally_nonadditive_revealed_emergence_witness`):**
1. **Strict ordinal non-additivity (signed net weightings):** NO `pos neg : Clearing.Formation → Nat`
   satisfies `∀ b a, RevealedPref (scorePolicy synergy3Score) b a ↔ Weighting.ranksNet clearingItems pos neg b a`;
2. **Strict ordinal non-additivity (unsigned weightings):** NO `w : Clearing.Formation → Nat`
   satisfies `∀ b a, RevealedPref (scorePolicy synergy3Score) b a ↔ Weighting.weighed clearingItems w b < Weighting.weighed clearingItems w a`;
3. **Concrete complementarity reversal:** `{.source} ≻ {.clearer}` AND `{.clearer, .dweller} ≻ {.source, .dweller}`;
4. **Full operational emergence:** `scorePolicy synergy3Score` is `MenuValid`, `ContractConsistent`,
   induces a `StrictOrder`, satisfies `Weighting.Increasing clearingItems`, and satisfies
   `Weighting.IncreasingInOwn clearingItems own` for EVERY `own : Clearing.Formation → Bool`! -/
theorem synergy3_ordinally_nonadditive_revealed_emergence_witness :
    (¬ ∃ pos neg : Clearing.Formation → Nat,
        ∀ b a : Clearing.Formation → Bool,
          RevealedPref (scorePolicy synergy3Score) b a ↔
            Weighting.ranksNet clearingItems pos neg b a) ∧
    (¬ ∃ w : Clearing.Formation → Nat,
        ∀ b a : Clearing.Formation → Bool,
          RevealedPref (scorePolicy synergy3Score) b a ↔
            Weighting.weighed clearingItems w b < Weighting.weighed clearingItems w a) ∧
    RevealedPref (scorePolicy synergy3Score) clearingOnlyClearer clearingOnlySource ∧
    RevealedPref (scorePolicy synergy3Score) clearingSourceDweller clearingClearerDweller ∧
    MenuValid (scorePolicy synergy3Score) ∧
    ContractConsistent (scorePolicy synergy3Score) ∧
    EvaluativeIndependence.StrictOrder (RevealedPref (scorePolicy synergy3Score)) ∧
    Weighting.Increasing clearingItems (RevealedPref (scorePolicy synergy3Score)) ∧
    ∀ own : Clearing.Formation → Bool,
      Weighting.IncreasingInOwn clearingItems own (RevealedPref (scorePolicy synergy3Score)) := by
  have hCS : RevealedPref (scorePolicy synergy3Score) clearingOnlyClearer clearingOnlySource :=
    (scorePolicy_revealedPref_iff synergy3Score clearingOnlyClearer clearingOnlySource).mpr (by decide)
  have hSDCD : RevealedPref (scorePolicy synergy3Score) clearingSourceDweller clearingClearerDweller :=
    (scorePolicy_revealedPref_iff synergy3Score clearingSourceDweller clearingClearerDweller).mpr (by decide)
  have hNotNet : ¬ ∃ pos neg : Clearing.Formation → Nat,
      ∀ b a : Clearing.Formation → Bool,
        RevealedPref (scorePolicy synergy3Score) b a ↔
          Weighting.ranksNet clearingItems pos neg b a := by
    rintro ⟨pos, neg, hRep⟩
    have hNet1 : Weighting.ranksNet clearingItems pos neg clearingOnlyClearer clearingOnlySource :=
      (hRep clearingOnlyClearer clearingOnlySource).mp hCS
    have hNet2 : Weighting.ranksNet clearingItems pos neg clearingSourceDweller clearingClearerDweller :=
      (hRep clearingSourceDweller clearingClearerDweller).mp hSDCD
    have hIneq1 : pos .clearer + neg .source < pos .source + neg .clearer := by
      have hRaw : (0 + (pos .clearer + (0 + 0))) + (neg .source + (0 + (0 + 0))) <
          (pos .source + (0 + (0 + 0))) + (0 + (neg .clearer + (0 + 0))) := hNet1
      simp only [Nat.zero_add, Nat.add_zero] at hRaw
      exact hRaw
    have hIneq2Raw : (pos .source + (0 + (pos .dweller + 0))) + (0 + (neg .clearer + (neg .dweller + 0))) <
        (0 + (pos .clearer + (pos .dweller + 0))) + (neg .source + (0 + (neg .dweller + 0))) := hNet2
    simp only [Nat.zero_add, Nat.add_zero] at hIneq2Raw
    have hSwapL : (pos .source + pos .dweller) + (neg .clearer + neg .dweller) =
        (pos .source + neg .clearer) + (pos .dweller + neg .dweller) :=
      Nat.add_add_add_comm (pos .source) (pos .dweller) (neg .clearer) (neg .dweller)
    have hSwapR : (pos .clearer + pos .dweller) + (neg .source + neg .dweller) =
        (pos .clearer + neg .source) + (pos .dweller + neg .dweller) :=
      Nat.add_add_add_comm (pos .clearer) (pos .dweller) (neg .source) (neg .dweller)
    have hCancel : (pos .source + neg .clearer) + (pos .dweller + neg .dweller) <
        (pos .clearer + neg .source) + (pos .dweller + neg .dweller) :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq hSwapL.symm)
        (Nat.lt_of_lt_of_le hIneq2Raw (Nat.le_of_eq hSwapR))
    have hIneq2 : pos .source + neg .clearer < pos .clearer + neg .source :=
      nat_lt_of_add_lt_right hCancel
    exact Nat.lt_asymm hIneq1 hIneq2
  have hNotWeighed : ¬ ∃ w : Clearing.Formation → Nat,
      ∀ b a : Clearing.Formation → Bool,
        RevealedPref (scorePolicy synergy3Score) b a ↔
          Weighting.weighed clearingItems w b < Weighting.weighed clearingItems w a := by
    rintro ⟨w, hw⟩
    refine hNotNet ⟨w, fun _ => 0, fun b a => ?_⟩
    refine Iff.trans (hw b a) ⟨fun hlt => ?_, fun hlt => ?_⟩
    · show Weighting.weighed clearingItems w b + Weighting.weighed clearingItems (fun _ => 0) a <
        Weighting.weighed clearingItems w a + Weighting.weighed clearingItems (fun _ => 0) b
      rw [Weighting.weighed_zero, Weighting.weighed_zero, Nat.add_zero, Nat.add_zero]
      exact hlt
    · have hlt' : Weighting.weighed clearingItems w b + Weighting.weighed clearingItems (fun _ => 0) a <
          Weighting.weighed clearingItems w a + Weighting.weighed clearingItems (fun _ => 0) b := hlt
      rw [Weighting.weighed_zero, Weighting.weighed_zero, Nat.add_zero, Nat.add_zero] at hlt'
      exact hlt'
  have hExt : ScoreDependsOn clearingItems synergy3Score := by
    intro c₁ c₂ hAgree
    have hs : c₁ .source = c₂ .source := hAgree .source (.head _)
    have hc : c₁ .clearer = c₂ .clearer := hAgree .clearer (.tail _ (.head _))
    have hd : c₁ .dweller = c₂ .dweller := hAgree .dweller (.tail _ (.tail _ (.head _)))
    unfold synergy3Score
    rw [hs, hc, hd]
  have hMono : ScoreNonDecreasingOn clearingItems clearingEq synergy3Score := by
    intro c x _ hcx
    cases x with
    | source =>
      unfold synergy3Score admitOne clearingEq
      rw [hcx]
      cases c .clearer <;> cases c .dweller <;> exact by decide
    | clearer =>
      unfold synergy3Score admitOne clearingEq
      rw [hcx]
      cases c .source <;> cases c .dweller <;> exact by decide
    | dweller =>
      unfold synergy3Score admitOne clearingEq
      rw [hcx]
      cases c .source <;> cases c .clearer <;> exact by decide
  have hStrict : ScoreRefluxSensitiveOn clearingItems clearingEq (fun _ _ => True) .clearer
      synergy3Score := by
    intro c x _ _ hcx
    cases x with
    | source =>
      unfold synergy3Score admitOne clearingEq
      rw [hcx]
      cases c .clearer <;> cases c .dweller <;> exact by decide
    | clearer =>
      unfold synergy3Score admitOne clearingEq
      rw [hcx]
      cases c .source <;> cases c .dweller <;> exact by decide
    | dweller =>
      unfold synergy3Score admitOne clearingEq
      rw [hcx]
      cases c .source <;> cases c .clearer <;> exact by decide
  have hAllClosure : ∀ x, x ∈ clearingItems →
      ((fun _ : Clearing.Formation => true) x = true ↔
        EvaluativeIndependence.ReachesAlong (fun _ _ => True) x .clearer) :=
    fun x _ => ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl x) trivial, fun _ => rfl⟩
  have hMain := revealed_reflux_policy_induces_increasingInOwn
    clearingItems clearingEq clearingEq_true_iff (fun _ _ => True) .clearer
    (fun _ => true) hAllClosure
    (scorePolicy synergy3Score) synergy3Score
    (scorePolicy_revealedPref_iff synergy3Score) hExt hMono hStrict
  have hIncAll : Weighting.Increasing clearingItems (RevealedPref (scorePolicy synergy3Score)) :=
    (Weighting.increasingInOwn_iff_increasing (items := clearingItems)
      (own := fun _ => true) (fun _ _ => rfl)).mp hMain.2.1
  exact ⟨hNotNet, hNotWeighed, hCS, hSDCD,
    scorePolicy_menuValid _, scorePolicy_contractConsistent _,
    hMain.1, hIncAll, fun own => Weighting.increasingInOwn_of_increasing hIncAll⟩

/-! ## Part 3: Three Sharp Failure Countermodels -/

/-! ### Countermodel (a): Condorcet / Cyclic Binary Choice Policy Refutes Transitivity -/

/-- Three mutually mixed courses forming a classic Condorcet majority cycle. -/
inductive CondorcetOption where
  | optA
  | optB
  | optC

/-- Pairwise strict majority defeat (`condorcetBeats winner loser = true`) generated by three
linear voters (`A > B > C`, `B > C > A`, `C > A > B`):
- `optA` beats `optB` (2–1),
- `optB` beats `optC` (2–1),
- `optC` beats `optA` (2–1). -/
def condorcetBeats : CondorcetOption → CondorcetOption → Bool
  | .optA, .optA => false
  | .optA, .optB => true
  | .optA, .optC => false
  | .optB, .optA => false
  | .optB, .optB => false
  | .optB, .optC => true
  | .optC, .optA => true
  | .optC, .optB => false
  | .optC, .optC => false

/-- Operational Condorcet choice policy: selects every course `c ∈ menu` that is not pairwise
majority-defeated by any other course in `menu`. -/
def condorcetPolicy : ChoicePolicy CondorcetOption where
  select menu c := c ∈ menu ∧ ∀ d, d ∈ menu → condorcetBeats d c = false

theorem condorcetPolicy_menuValid : MenuValid condorcetPolicy :=
  fun _ _ h => h.1

theorem condorcetPolicy_binaryOrderInvariant : BinaryOrderInvariant condorcetPolicy := by
  intro a b c
  constructor
  · intro ⟨hMem, hUndef⟩
    refine ⟨?_, fun d hd => ?_⟩
    · match mem_cons_cases hMem with
      | .inl hca => exact .tail _ (hca ▸ .head _)
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hcb => exact hcb ▸ .head _
        | .inr hNil => nomatch hNil
    · match mem_cons_cases hd with
      | .inl hdb => exact hUndef d (hdb ▸ .tail _ (.head _))
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hda => exact hUndef d (hda ▸ .head _)
        | .inr hNil => nomatch hNil
  · intro ⟨hMem, hUndef⟩
    refine ⟨?_, fun d hd => ?_⟩
    · match mem_cons_cases hMem with
      | .inl hcb => exact .tail _ (hcb ▸ .head _)
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hca => exact hca ▸ .head _
        | .inr hNil => nomatch hNil
    · match mem_cons_cases hd with
      | .inl hda => exact hUndef d (hda ▸ .tail _ (.head _))
      | .inr hRest =>
        match mem_cons_cases hRest with
        | .inl hdb => exact hUndef d (hdb ▸ .head _)
        | .inr hNil => nomatch hNil

theorem condorcetPolicy_beats_revealedPref {w l : CondorcetOption}
    (hBeat : condorcetBeats w l = true) (hNoBack : condorcetBeats l w = false)
    (hNoSelf : condorcetBeats w w = false) :
    RevealedPref condorcetPolicy l w := by
  refine ⟨⟨⟨.head _, fun d hd => ?_⟩, fun hSel => Bool.noConfusion ((hSel.2 w (.head _)).symm.trans hBeat)⟩,
          ⟨⟨.tail _ (.head _), fun d hd => ?_⟩,
            fun hSel => Bool.noConfusion ((hSel.2 w (.tail _ (.head _))).symm.trans hBeat)⟩⟩
  · match mem_cons_cases hd with
    | .inl hdw => exact hdw ▸ hNoSelf
    | .inr hRest =>
      match mem_cons_cases hRest with
      | .inl hdl => exact hdl ▸ hNoBack
      | .inr hNil => nomatch hNil
  · match mem_cons_cases hd with
    | .inl hdl => exact hdl ▸ hNoBack
    | .inr hRest =>
      match mem_cons_cases hRest with
      | .inl hdw => exact hdw ▸ hNoSelf
      | .inr hNil => nomatch hNil

/-- **Failure Countermodel (a) (`cyclic_choice_refutes_transitivity`):**
`condorcetPolicy` is menu-valid, order-invariant on binary menus, and nonempty on every binary
menu, yet produces the strict Condorcet cycle `optB ≺ optA`, `optC ≺ optB`, `optA ≺ optC`,
refuting transitivity, `EvaluativeIndependence.StrictOrder`, and representability by ANY scalar
continuation score `score : CondorcetOption → Nat`. -/
theorem cyclic_choice_refutes_transitivity :
    MenuValid condorcetPolicy ∧
    BinaryOrderInvariant condorcetPolicy ∧
    (∀ a b : CondorcetOption, ∃ c, condorcetPolicy.select [a, b] c) ∧
    RevealedPref condorcetPolicy .optB .optA ∧
    RevealedPref condorcetPolicy .optC .optB ∧
    RevealedPref condorcetPolicy .optA .optC ∧
    ¬ (∀ x y z, RevealedPref condorcetPolicy x y →
        RevealedPref condorcetPolicy y z → RevealedPref condorcetPolicy x z) ∧
    ¬ EvaluativeIndependence.StrictOrder (RevealedPref condorcetPolicy) ∧
    ¬ (∃ score : CondorcetOption → Nat,
        ∀ b a, RevealedPref condorcetPolicy b a ↔ score b < score a) := by
  have hBA : RevealedPref condorcetPolicy .optB .optA :=
    condorcetPolicy_beats_revealedPref rfl rfl rfl
  have hCB : RevealedPref condorcetPolicy .optC .optB :=
    condorcetPolicy_beats_revealedPref rfl rfl rfl
  have hAC : RevealedPref condorcetPolicy .optA .optC :=
    condorcetPolicy_beats_revealedPref rfl rfl rfl
  have hNonEmpty : ∀ a b : CondorcetOption, ∃ c, condorcetPolicy.select [a, b] c := by
    intro a b
    cases a <;> cases b
    · exact ⟨.optA, .head _, fun d hd => by
        match mem_cons_cases hd with
        | .inl h => rw [h]; rfl
        | .inr hR => match mem_cons_cases hR with | .inl h => rw [h]; rfl | .inr hN => nomatch hN⟩
    · exact ⟨.optA, hBA.1.1⟩
    · exact ⟨.optC, hAC.2.1⟩
    · exact ⟨.optA, hBA.2.1⟩
    · exact ⟨.optB, .head _, fun d hd => by
        match mem_cons_cases hd with
        | .inl h => rw [h]; rfl
        | .inr hR => match mem_cons_cases hR with | .inl h => rw [h]; rfl | .inr hN => nomatch hN⟩
    · exact ⟨.optB, hCB.1.1⟩
    · exact ⟨.optC, hAC.1.1⟩
    · exact ⟨.optB, hCB.2.1⟩
    · exact ⟨.optC, .head _, fun d hd => by
        match mem_cons_cases hd with
        | .inl h => rw [h]; rfl
        | .inr hR => match mem_cons_cases hR with | .inl h => rw [h]; rfl | .inr hN => nomatch hN⟩
  have hNotTrans : ¬ (∀ x y z, RevealedPref condorcetPolicy x y →
      RevealedPref condorcetPolicy y z → RevealedPref condorcetPolicy x z) := by
    intro hTrans
    have hCA : RevealedPref condorcetPolicy .optC .optA := hTrans .optC .optB .optA hCB hBA
    exact revealedPref_asymm condorcetPolicy hCA hAC
  have hNotStrict : ¬ EvaluativeIndependence.StrictOrder (RevealedPref condorcetPolicy) :=
    fun hStrict => hNotTrans hStrict.2
  have hNotScore : ¬ (∃ score : CondorcetOption → Nat,
      ∀ b a, RevealedPref condorcetPolicy b a ↔ score b < score a) := by
    rintro ⟨score, hSc⟩
    have h1 : score .optB < score .optA := (hSc .optB .optA).mp hBA
    have h2 : score .optC < score .optB := (hSc .optC .optB).mp hCB
    have h3 : score .optA < score .optC := (hSc .optA .optC).mp hAC
    exact Nat.lt_irrefl (score .optA) (Nat.lt_trans h3 (Nat.lt_trans h2 h1))
  exact ⟨condorcetPolicy_menuValid, condorcetPolicy_binaryOrderInvariant, hNonEmpty,
    hBA, hCB, hAC, hNotTrans, hNotStrict, hNotScore⟩

/-! ### Countermodel (b): Myopic / Proxy-Captured Choice Policy Inverts `IncreasingInOwn` -/

/-- Two-item delayed causal-reflux setting: `.actor` depends on `.sustainer` via delayed reflux,
while liquidating `.sustainer` yields a short-term proxy spike before the delayed loss arrives. -/
inductive ProxyItem where
  | actor
  | sustainer

def proxyItems : List ProxyItem := [.actor, .sustainer]

def proxyEq : ProxyItem → ProxyItem → Bool
  | .actor, .actor => true
  | .actor, .sustainer => false
  | .sustainer, .actor => false
  | .sustainer, .sustainer => true

theorem proxyEq_true_iff : ∀ x y : ProxyItem, proxyEq x y = true ↔ x = y
  | .actor, .actor => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sustainer, .sustainer => ⟨fun _ => rfl, fun _ => rfl⟩
  | .actor, .sustainer => ⟨fun h => Bool.noConfusion h, fun h => ProxyItem.noConfusion h⟩
  | .sustainer, .actor => ⟨fun h => Bool.noConfusion h, fun h => ProxyItem.noConfusion h⟩

/-- Delayed causal-reflux edge: `.sustainer` sustains `.actor`. -/
def proxyRefluxRel (x y : ProxyItem) : Prop :=
  x = .sustainer ∧ y = .actor

/-- Both `.actor` and `.sustainer` lie in `.actor`'s causal-reflux closure. -/
def proxyRefluxClosure : ProxyItem → Bool
  | .actor => true
  | .sustainer => true

theorem proxyRefluxClosure_iff (x : ProxyItem) :
    proxyRefluxClosure x = true ↔
      EvaluativeIndependence.ReachesAlong proxyRefluxRel x .actor := by
  cases x with
  | actor => exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl ProxyItem.actor, fun _ => rfl⟩
  | sustainer =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl ProxyItem.sustainer) ⟨rfl, rfl⟩,
      fun _ => rfl⟩

/-- Narrow draining course: keeps `.actor` at `t = 0` while liquidating `.sustainer`. -/
def myopicDrainCourse : ProxyItem → Bool
  | .actor => true
  | .sustainer => false

/-- Wider sustaining course: keeps both `.actor` and `.sustainer`. -/
def sustainedCourse : ProxyItem → Bool
  | .actor => true
  | .sustainer => true

/-- Myopic `t = 0` proxy metric: rewards liquidating `.sustainer` (`+2` immediate boost) while
blind to the delayed `t = 1` reflux collapse. -/
def myopicProxyScore (c : ProxyItem → Bool) : Nat :=
  cond (c .actor) 3 0 + cond (c .sustainer) 0 2

/-- True delayed continuation score: preserving both `.actor` and `.sustainer` sustains `5` steps;
draining `.sustainer` collapses after `1` step. -/
def delayedContinuationScore (c : ProxyItem → Bool) : Nat :=
  match c .actor, c .sustainer with
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 5

/-- Operational policy captured by the myopic short-term proxy metric. -/
def proxyCapturedPolicy : ChoicePolicy (ProxyItem → Bool) :=
  scorePolicy myopicProxyScore

/-- Operational policy coupled to the true delayed continuation score. -/
def delayedRefluxPolicy : ChoicePolicy (ProxyItem → Bool) :=
  scorePolicy delayedContinuationScore

/-- **Failure Countermodel (b) (`proxy_captured_policy_inverts_increasingInOwn`):**
Even though `proxyCapturedPolicy` is completely transitive (`StrictOrder`), menu-valid, and
contraction-consistent (`ContractConsistent`), its capture by a myopic proxy blind to delayed
reflux causes it to strictly choose `myopicDrainCourse` OVER `sustainedCourse` — directly inverting
`Weighting.IncreasingInOwn` on `.actor`'s causal-reflux closure (`sustainedCourse` widens
`myopicDrainCourse` and adds `.sustainer`, which is in `ReachesAlong proxyRefluxRel · .actor`).
Conversely, `delayedRefluxPolicy` satisfies `IncreasingInOwn` and reverses the choice back to
`sustainedCourse`. -/
theorem proxy_captured_policy_inverts_increasingInOwn :
    MenuValid proxyCapturedPolicy ∧
    ContractConsistent proxyCapturedPolicy ∧
    EvaluativeIndependence.StrictOrder (RevealedPref proxyCapturedPolicy) ∧
    Weighting.WidensOn proxyItems sustainedCourse myopicDrainCourse ∧
    Weighting.AddsOwn proxyItems proxyRefluxClosure sustainedCourse myopicDrainCourse ∧
    EvaluativeIndependence.ReachesAlong proxyRefluxRel .sustainer .actor ∧
    delayedContinuationScore myopicDrainCourse < delayedContinuationScore sustainedCourse ∧
    RevealedPref proxyCapturedPolicy sustainedCourse myopicDrainCourse ∧
    ¬ RevealedPref proxyCapturedPolicy myopicDrainCourse sustainedCourse ∧
    ¬ Weighting.IncreasingInOwn proxyItems proxyRefluxClosure (RevealedPref proxyCapturedPolicy) ∧
    Weighting.IncreasingInOwn proxyItems proxyRefluxClosure (RevealedPref delayedRefluxPolicy) ∧
    RevealedPref delayedRefluxPolicy myopicDrainCourse sustainedCourse := by
  have hWid : Weighting.WidensOn proxyItems sustainedCourse myopicDrainCourse :=
    ⟨fun x _ _ => by cases x <;> rfl, ⟨.sustainer, .tail _ (.head _), rfl, rfl⟩⟩
  have hAdds : Weighting.AddsOwn proxyItems proxyRefluxClosure sustainedCourse myopicDrainCourse :=
    ⟨.sustainer, .tail _ (.head _), rfl, rfl, rfl⟩
  have hReach : EvaluativeIndependence.ReachesAlong proxyRefluxRel .sustainer .actor :=
    EvaluativeIndependence.ReachesAlong.step
      (EvaluativeIndependence.ReachesAlong.refl ProxyItem.sustainer) ⟨rfl, rfl⟩
  have hInv : RevealedPref proxyCapturedPolicy sustainedCourse myopicDrainCourse :=
    (scorePolicy_revealedPref_iff myopicProxyScore sustainedCourse myopicDrainCourse).mpr (by decide)
  have hNotRight : ¬ RevealedPref proxyCapturedPolicy myopicDrainCourse sustainedCourse :=
    revealedPref_asymm proxyCapturedPolicy hInv
  have hNotInc : ¬ Weighting.IncreasingInOwn proxyItems proxyRefluxClosure
      (RevealedPref proxyCapturedPolicy) :=
    fun hInc => hNotRight (hInc sustainedCourse myopicDrainCourse hWid hAdds)
  have hExtD : ScoreDependsOn proxyItems delayedContinuationScore := by
    intro c₁ c₂ hAgree
    have ha : c₁ .actor = c₂ .actor := hAgree .actor (.head _)
    have hs : c₁ .sustainer = c₂ .sustainer := hAgree .sustainer (.tail _ (.head _))
    unfold delayedContinuationScore
    rw [ha, hs]
  have hMonoD : ScoreNonDecreasingOn proxyItems proxyEq delayedContinuationScore := by
    intro c x _ hcx
    cases x with
    | actor =>
      unfold delayedContinuationScore admitOne proxyEq
      rw [hcx]
      cases c .sustainer <;> exact by decide
    | sustainer =>
      unfold delayedContinuationScore admitOne proxyEq
      rw [hcx]
      cases c .actor <;> exact by decide
  have hStrictD : ScoreRefluxSensitiveOn proxyItems proxyEq proxyRefluxRel .actor
      delayedContinuationScore := by
    intro c x _ _ hcx
    cases x with
    | actor =>
      unfold delayedContinuationScore admitOne proxyEq
      rw [hcx]
      cases c .sustainer <;> exact by decide
    | sustainer =>
      unfold delayedContinuationScore admitOne proxyEq
      rw [hcx]
      cases c .actor <;> exact by decide
  have hDelayed := revealed_reflux_policy_induces_increasingInOwn
    proxyItems proxyEq proxyEq_true_iff proxyRefluxRel .actor proxyRefluxClosure
    (fun x _ => proxyRefluxClosure_iff x)
    delayedRefluxPolicy delayedContinuationScore
    (scorePolicy_revealedPref_iff delayedContinuationScore) hExtD hMonoD hStrictD
  exact ⟨scorePolicy_menuValid _, scorePolicy_contractConsistent _,
    scorePolicy_strictOrder myopicProxyScore,
    hWid, hAdds, hReach, (by decide), hInv, hNotRight, hNotInc,
    hDelayed.2.1, hDelayed.2.1 sustainedCourse myopicDrainCourse hWid hAdds⟩

/-! ### Countermodel (c): Firewall 2 Ceiling — Uncoupled One-Way Dependent Never Forced -/

/-- Operational policy on `Clearing` that maximizes reflux-closure survival while penalizing
the uncoupled one-way dependent `.dweller` (net score: `+2` for `.source`, `+2` for `.clearer`,
`1` upkeep burden on `.dweller`). -/
def clearingDropDwellerPolicy : ChoicePolicy (Clearing.Formation → Bool) :=
  netScorePolicy
    (Weighting.weighed clearingItems fun f => match f with | .source => 2 | .clearer => 2 | .dweller => 0)
    (Weighting.weighed clearingItems fun f => match f with | .source => 0 | .clearer => 0 | .dweller => 1)

/-- Operational policy on `Clearing` that maximizes positive continuation including `.dweller`
(`+2` for `.source`, `+2` for `.clearer`, `+1` for `.dweller`). -/
def clearingKeepDwellerPolicy : ChoicePolicy (Clearing.Formation → Bool) :=
  scorePolicy
    (Weighting.weighed clearingItems fun f => match f with | .source => 2 | .clearer => 2 | .dweller => 1)

theorem clearingDropDwellerPolicy_increasingInOwn :
    Weighting.IncreasingInOwn clearingItems clearingRefluxClosure
      (RevealedPref clearingDropDwellerPolicy) := by
  intro a b hWid ⟨x, _, hxOwn, hax, hbx⟩
  apply (netScorePolicy_revealedPref_iff _ _ b a).mpr
  let posW : Clearing.Formation → Nat := fun f => match f with | .source => 2 | .clearer => 2 | .dweller => 0
  let negW : Clearing.Formation → Nat := fun f => match f with | .source => 0 | .clearer => 0 | .dweller => 1
  apply (Weighting.ranksNet_iff_beyond clearingItems posW negW a b).mpr
  rw [Weighting.weighed_beyond_of_includes posW hWid.1,
    Weighting.weighed_beyond_of_includes negW hWid.1, Nat.zero_add, Nat.add_zero]
  cases x with
  | dweller => exact Bool.noConfusion hxOwn
  | source =>
    show cond (a .source && !b .source) 0 0 +
        (cond (a .clearer && !b .clearer) 0 0 +
          (cond (a .dweller && !b .dweller) 1 0 + 0)) <
      cond (a .source && !b .source) 2 0 +
        (cond (a .clearer && !b .clearer) 2 0 +
          (cond (a .dweller && !b .dweller) 0 0 + 0))
    rw [hax, hbx]
    cases a .clearer <;> cases b .clearer <;>
      cases a .dweller <;> cases b .dweller <;> exact by decide
  | clearer =>
    show cond (a .source && !b .source) 0 0 +
        (cond (a .clearer && !b .clearer) 0 0 +
          (cond (a .dweller && !b .dweller) 1 0 + 0)) <
      cond (a .source && !b .source) 2 0 +
        (cond (a .clearer && !b .clearer) 2 0 +
          (cond (a .dweller && !b .dweller) 0 0 + 0))
    rw [hax, hbx]
    cases a .source <;> cases b .source <;>
      cases a .dweller <;> cases b .dweller <;> exact by decide

theorem clearingKeepDwellerPolicy_increasingInOwn :
    Weighting.IncreasingInOwn clearingItems clearingRefluxClosure
      (RevealedPref clearingKeepDwellerPolicy) := by
  intro a b hWid _
  apply (scorePolicy_revealedPref_iff _ b a).mpr
  exact Weighting.weighed_lt_of_widens
    (w := fun f => match f with | .source => 2 | .clearer => 2 | .dweller => 1)
    (fun x _ => match x with | .source => by decide | .clearer => by decide | .dweller => by decide)
    hWid

/-- **Failure Countermodel (c) — Firewall 2 Ceiling (`revealed_pref_respects_firewall2`):**
Directly calls `Becoming.EvaluativeIndependence.Independent.cannot_entail` and joins
`Becoming.Clearing.center_not_derived` and `OpenFrontier.ConcernMorphogenesis`:
1. Both `clearingDropDwellerPolicy` and `clearingKeepDwellerPolicy` are menu-valid,
   contraction-consistent, `StrictOrder`, AND satisfy `Weighting.IncreasingInOwn` on `.clearer`'s
   causal-reflux closure `clearingRefluxClosure`, yet they strictly oppose each other on the
   uncoupled one-way dependent `.dweller` (`clearingDropDwellerPolicy` strictly prefers dropping
   `.dweller`, while `clearingKeepDwellerPolicy` strictly prefers keeping `.dweller`).
2. For ANY satisfiable dynamical revealed-preference law `dynLaw : D → Prop` (`hDyn : dynLaw d`),
   `dynLaw` is `EvaluativeIndependence.Independent` of every evaluative parameter space `V` and:
   - NEVER entails ANY normative target `Target : V → Prop` admitting a rival `v₀` with `¬ Target v₀`;
   - NEVER entails that a `StrictOrder`, `IncreasingInOwn`-consistent `ChoicePolicy` reveals
     preference for keeping the uncoupled one-way dependent `.dweller`
     (`RevealedPref P clearingRefluxClosure clearingAll`);
   - NEVER entails `Clearing` normative standing `sig .clearer (.dweller, 0)`. -/
theorem revealed_pref_respects_firewall2
    {D : Type} {V : Type} (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    (MenuValid clearingDropDwellerPolicy ∧
      ContractConsistent clearingDropDwellerPolicy ∧
      EvaluativeIndependence.StrictOrder (RevealedPref clearingDropDwellerPolicy) ∧
      Weighting.IncreasingInOwn clearingItems clearingRefluxClosure
        (RevealedPref clearingDropDwellerPolicy) ∧
      RevealedPref clearingDropDwellerPolicy clearingAll clearingRefluxClosure ∧
      ¬ RevealedPref clearingDropDwellerPolicy clearingRefluxClosure clearingAll) ∧
    (MenuValid clearingKeepDwellerPolicy ∧
      ContractConsistent clearingKeepDwellerPolicy ∧
      EvaluativeIndependence.StrictOrder (RevealedPref clearingKeepDwellerPolicy) ∧
      Weighting.IncreasingInOwn clearingItems clearingRefluxClosure
        (RevealedPref clearingKeepDwellerPolicy) ∧
      RevealedPref clearingKeepDwellerPolicy clearingRefluxClosure clearingAll) ∧
    EvaluativeIndependence.Independent (fun d' (_ : V) => dynLaw d') ∧
    ¬ (∀ d' v', dynLaw d' → Target v') ∧
    ¬ (∀ d' (P : ChoicePolicy (Clearing.Formation → Bool)),
        dynLaw d' →
        EvaluativeIndependence.StrictOrder (RevealedPref P) →
        Weighting.IncreasingInOwn clearingItems clearingRefluxClosure (RevealedPref P) →
        RevealedPref P clearingRefluxClosure clearingAll) ∧
    ¬ (∀ d' (sig : Clearing.Formation → Clearing.Formation × Nat → Prop),
        dynLaw d' → sig .clearer (.dweller, 0)) := by
  have hDrop : RevealedPref clearingDropDwellerPolicy clearingAll clearingRefluxClosure :=
    (netScorePolicy_revealedPref_iff _ _ clearingAll clearingRefluxClosure).mpr (by decide)
  have hNotKeep : ¬ RevealedPref clearingDropDwellerPolicy clearingRefluxClosure clearingAll :=
    revealedPref_asymm clearingDropDwellerPolicy hDrop
  have hKeep : RevealedPref clearingKeepDwellerPolicy clearingRefluxClosure clearingAll :=
    (scorePolicy_revealedPref_iff _ clearingRefluxClosure clearingAll).mpr (by decide)
  have hIndV : EvaluativeIndependence.Independent (fun d' (_ : V) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  have hNotTarget : ¬ (∀ d' v', dynLaw d' → Target v') :=
    hIndV.cannot_entail (v := v₀) hDyn hRival
  have hIndP : EvaluativeIndependence.Independent
      (fun d' (_ : ChoicePolicy (Clearing.Formation → Bool)) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  have hFailP : ¬ (EvaluativeIndependence.StrictOrder (RevealedPref clearingDropDwellerPolicy) →
      Weighting.IncreasingInOwn clearingItems clearingRefluxClosure
        (RevealedPref clearingDropDwellerPolicy) →
      RevealedPref clearingDropDwellerPolicy clearingRefluxClosure clearingAll) :=
    fun imp => hNotKeep (imp (netScorePolicy_strictOrder _ _) clearingDropDwellerPolicy_increasingInOwn)
  have hNotPolicy : ¬ (∀ d' (P : ChoicePolicy (Clearing.Formation → Bool)),
      dynLaw d' →
      EvaluativeIndependence.StrictOrder (RevealedPref P) →
      Weighting.IncreasingInOwn clearingItems clearingRefluxClosure (RevealedPref P) →
      RevealedPref P clearingRefluxClosure clearingAll) :=
    hIndP.cannot_entail
      (Target := fun P : ChoicePolicy (Clearing.Formation → Bool) =>
        EvaluativeIndependence.StrictOrder (RevealedPref P) →
        Weighting.IncreasingInOwn clearingItems clearingRefluxClosure (RevealedPref P) →
        RevealedPref P clearingRefluxClosure clearingAll)
      (v := clearingDropDwellerPolicy) hDyn hFailP
  have hIndSig : EvaluativeIndependence.Independent
      (fun d' (_ : Clearing.Formation → Clearing.Formation × Nat → Prop) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  have hNotSig : ¬ (∀ d' (sig : Clearing.Formation → Clearing.Formation × Nat → Prop),
      dynLaw d' → sig .clearer (.dweller, 0)) :=
    hIndSig.cannot_entail (Target := fun sig => sig .clearer (.dweller, 0))
      (v := Clearing.valuation.sig) hDyn Clearing.center_not_derived.2.2.2.2.1
  exact ⟨⟨netScorePolicy_menuValid _ _, netScorePolicy_contractConsistent _ _,
      netScorePolicy_strictOrder _ _, clearingDropDwellerPolicy_increasingInOwn, hDrop, hNotKeep⟩,
    ⟨scorePolicy_menuValid _, scorePolicy_contractConsistent _,
      scorePolicy_strictOrder _, clearingKeepDwellerPolicy_increasingInOwn, hKeep⟩,
    hIndV, hNotTarget, hNotPolicy, hNotSig⟩

end FrontierB.RevealedPreferenceCore
