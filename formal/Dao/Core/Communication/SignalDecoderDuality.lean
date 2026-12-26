import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.FiniteReading
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Structure.SurgicalIntervention

set_option autoImplicit false
set_option genInjectivity false

/-!
# Signals and Decoders: Symbol Counts, Reconfiguration, Wires & Deadlines

(`Dao.Core.Communication.SignalDecoderDuality`)

**Main theorem.** `oneBitSufficientIffTwoCover`: a one-bit signal suffices for a shared response on a domain iff the domain is covered by two regions that each admit a single safe action.

Formalization of the facts below. Despite the module
name, no duality between signals and decoders is stated:

1. **What one bit needs behind it, and two of the four who-knows-the-regime cases:**
   - `TwoCover`, `oneBitSufficientIffTwoCover`, `oneBitModeSwitchIffTwoDecoders`,
     `oneBitShiftsComplexityToDecoder`, `oneBitFailsThreeConflictClique`;
   - `readerKnowsIff`, `senderKnowsIff`, `configurationCount`, `extraMessageMustSeparate`;
   - Sharp countermodels: `pickOneBit` (context-aware reader does not replace sender knowledge),
     `disjointPairs` (context-aware reader saves everything), `fiveCycleNeedsThree` (exact
     chromatic bound `3` exceeds clique number `2` on `C₅`), `onePulseManySlots` (timing breaks
     a bare "1-bit" count under a shared clock).
   - Section 1b: `exactIffConflictFree`, `queryCapacityIff` (`n ≤ B * min k m`).
2. **Conflict Clique & Reconfigurability Tradeoff (strictly pointwise, zero `funext`):**
   - `ActionCompatible`, `conflictCliqueForcesAlphabetLowerBound`,
     `conflictCliqueForcesAlphabetOrDecoderGrowth`, `conflictCliqueRefutesSmallProduct`;
   - `PolicyEq`, `reconfigurabilityTradeoff`, `reconfigurabilityForcedMismatch`,
     `cfgAlphabetProductRealizes`.
3. **Temporal Serial Multiplexing vs. `Deadlines.CutAt`:**
   - `allWordsOfLen` (`length = natPow k T`), `distinctWordsOfLenLePow`,
     `serialMultiplexingDeadlineWall`, `serialFramingTaxWall`,
     `natPowMulExp`, `natPowPow`, `parallelWiresBeatSerialDeadline` (`2 ≤ k`, rules out all
     serial durations carrying `k^(p*T)` messages).
4. **Broadcast Crosstalk vs. Spatial Write-Isolation:**
   - `broadcastReuseCollapsesAirGapCut`, `broadcastBusTapCollapsesCut`,
     `broadcastModularSystem` (both receivers copy one symbol, by definition),
     `broadcastReuseBreaksModularIsolation`, `broadcastJointAlphabetExplosion`;
   - `isolatedPairsGraph`, `isolatedPairsAirGapCut`, `localIsolatedSystem`,
     `spatialIsolationReusesTinyAlphabet` (graph cut and multi-step write isolation, stated side by
     side over `Fin n`; neither is derived from the other).
5. **Two architectures under one reserve and one deadline, and where each fails:**
   - `CommArch`, `CommEnv`, `reserveStep`, `reserveProc`, `archLive` (joint resource + deadline
     liveness), `balancedOnTimeOutlives`, `crossedFrontierConcreteWitness`
     (non-vacuous concrete crossing refuting any total preorder via `totalRefutesCrossedRelations`);
   - `wiringUpkeepStarvesLeanNiche`, `specializedWireSeveringWall` (that a receiver with no way to it is
     not affected is assumed there, as `hNoLink`; `Differences.cutKeeps` proves it for a system whose
     places behind the cut keep to their drawing).

**Not proved (external scope):** how a signal, a reader or a wire first forms; physical noise models, continuous diffusion, and empirical
realization of any declared graph or resource budget.
-/

namespace Dao.Core.Communication.SignalDecoderDuality

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.FiniteReading
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Structure.SurgicalIntervention

universe u v w z

/-! ## 0. List, Product, Exponent & Iteration Helpers -/

private def listProd {α : Type u} {β : Type v} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ listProd xs ys

private theorem listProdLength {α : Type u} {β : Type v} :
    ∀ (xs : List α) (ys : List β), (listProd xs ys).length = xs.length * ys.length
  | [], ys => (Nat.zero_mul ys.length).symm
  | x :: xs, ys => by
    change (ys.map (fun y => (x, y)) ++ listProd xs ys).length = (xs.length + 1) * ys.length
    have hApp : (ys.map (fun y => (x, y)) ++ listProd xs ys).length =
        (ys.map (fun y => (x, y))).length + (listProd xs ys).length :=
      lengthAppend _ _
    have hMap : (ys.map (fun y => (x, y))).length = ys.length :=
      lengthMap _ _
    have hIH := listProdLength xs ys
    have hMul : (xs.length + 1) * ys.length = xs.length * ys.length + ys.length :=
      Nat.succ_mul xs.length ys.length
    exact hApp.trans
      ((addCongr hMap hIH).trans
        ((Nat.add_comm ys.length (xs.length * ys.length)).trans hMul.symm))

private theorem memListProd {α : Type u} {β : Type v} {xs : List α} {ys : List β}
    {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ ys) : (x, y) ∈ listProd xs ys := by
  induction xs with
  | nil => exact absurd hx notMemNil
  | cons a as ih =>
    change (x, y) ∈ ys.map (fun b => (a, b)) ++ listProd as ys
    cases memConsCases hx with
    | inl hEq =>
      exact memAppendIff.mpr (Or.inl (Eq.subst (motive := fun z => (z, y) ∈ _) hEq.symm (memMapOf hy)))
    | inr hTail =>
      exact memAppendIff.mpr (Or.inr (ih hTail))

theorem natPowMulExp (k : Nat) : ∀ a b : Nat, natPow k (a + b) = natPow k a * natPow k b
  | 0, b => (congrArg (natPow k) (Nat.zero_add b)).trans (Nat.one_mul (natPow k b)).symm
  | a + 1, b => by
    have hIdx : a + 1 + b = (a + b) + 1 := Nat.add_right_comm a 1 b
    have hStep : natPow k (a + 1 + b) = k * natPow k (a + b) := congrArg (natPow k) hIdx
    have hIH := natPowMulExp k a b
    calc natPow k (a + 1 + b)
        = k * natPow k (a + b) := hStep
      _ = k * (natPow k a * natPow k b) := congrArg (k * ·) hIH
      _ = (k * natPow k a) * natPow k b := (mulAssocNat k (natPow k a) (natPow k b)).symm
      _ = natPow k (a + 1) * natPow k b := rfl

theorem natPowPow (k p : Nat) : ∀ T : Nat, natPow (natPow k p) T = natPow k (p * T)
  | 0 => rfl
  | T + 1 => by
    change natPow k p * natPow (natPow k p) T = natPow k (p * (T + 1))
    have hIH := natPowPow k p T
    have h1 : natPow k p * natPow (natPow k p) T = natPow k p * natPow k (p * T) :=
      congrArg (natPow k p * ·) hIH
    have h2 : natPow k p * natPow k (p * T) = natPow k (p + p * T) :=
      (natPowMulExp k p (p * T)).symm
    have h3 : p + p * T = p * (T + 1) :=
      (Nat.add_comm p (p * T)).trans (Nat.mul_succ p T).symm
    exact h1.trans (h2.trans (congrArg (natPow k) h3))

private theorem distinctFromEq {α : Type u} {xs : List α} {ys : List α}
    (hDist : Distinct xs) (hCov : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length :=
  lengthLeOfMatched (S := Eq) hDist
    (fun x hx => ⟨x, hCov x hx, rfl⟩)
    (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)

private theorem distinctUnderOrEq {α : Type u} {R : α → α → Prop} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → R x x) → DistinctUnder R xs →
      DistinctUnder (fun a b => a = b ∨ R a b) xs
  | [], _, _ => trivial
  | x :: xs, hRefl, ⟨hApart, hRest⟩ =>
    ⟨fun y hy hRel =>
      match hRel with
      | .inl hEq => hApart y hy (Eq.subst (motive := fun z => R x z) hEq (hRefl x (List.Mem.head xs)))
      | .inr hR => hApart y hy hR,
     distinctUnderOrEq (fun a ha => hRefl a (List.Mem.tail x ha)) hRest⟩

private theorem distinctUnderEqOfDistinct {α : Type u} :
    ∀ {xs : List α}, Distinct xs → DistinctUnder Eq xs
  | [], _ => trivial
  | x :: xs, ⟨hFresh, hRest⟩ =>
    ⟨fun y hy hEq => hFresh (Eq.subst (motive := (· ∈ xs)) hEq.symm hy),
     distinctUnderEqOfDistinct hRest⟩

private theorem prodExt {α : Type u} {β : Type v} {p q : α × β}
    (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p
  cases q
  cases h1
  cases h2
  rfl

private theorem finEqOfValEq {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem notLtOfGeSucc5 {n : Nat} (h : n + 5 < 5) : False :=
  Nat.not_succ_le_zero n
    (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ h)))))

private theorem notSuccLeTwo {n : Nat} (h : n + 3 ≤ 2) : False :=
  Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))

private def finList : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨k, Nat.lt_succ_self k⟩ :: (finList k).map (fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)

private theorem finListLength : ∀ k : Nat, (finList k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ ((lengthMap _ (finList k)).trans (finListLength k))

private theorem memFinList : ∀ {k : Nat} (i : Fin k), i ∈ finList k
  | 0, i => absurd i.isLt (Nat.not_lt_zero i.val)
  | k + 1, i =>
    match Nat.lt_or_ge i.val k with
    | .inl hLt =>
      let j : Fin k := ⟨i.val, hLt⟩
      have hMap : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ∈
          (finList k).map (fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) :=
        memMapOf (memFinList j)
      have hEq : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = i := finEqOfValEq rfl
      List.Mem.tail _ (Eq.subst (motive := fun z => z ∈ _) hEq hMap)
    | .inr hGe =>
      have hEq : i = ⟨k, Nat.lt_succ_self k⟩ :=
        finEqOfValEq (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) hGe)
      Eq.subst (motive := fun z => z ∈ _) hEq.symm (List.Mem.head _)

private theorem distinctFinList : ∀ k : Nat, Distinct (finList k)
  | 0 => trivial
  | k + 1 => by
    refine ⟨?_, ?_⟩
    · intro hMem
      match memMapIff.mp hMem with
      | ⟨x, _, hEq⟩ =>
        have hVal : x.val = k := congrArg Fin.val hEq
        exact absurd (Eq.subst (motive := fun z => z < k) hVal x.isLt) (Nat.lt_irrefl k)
    · exact distinctMapOn
        (fun _ _ _ _ hEq => finEqOfValEq (congrArg (fun z : Fin (k + 1) => z.val) hEq))
        (distinctFinList k)

/-- Iterated step endomap (`0`-axiom safe replacement for `Nat.iterate`). -/
def iterStep {S : Type u} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => step (iterStep step n s)

private theorem iterStepDetReach {S : Type u} (step : S → S) (s₀ : S) :
    ∀ n : Nat, Reach (detProcess step) s₀ (iterStep step n s₀)
  | 0 => Reach.refl (detProcess step) s₀
  | n + 1 => Reach.trans (iterStepDetReach step s₀ n) (Reach.ofStep (a := ()) rfl)

private def findListCollisionRel {α : Type u} {β : Type v} [DecidableEq β]
    {R : α → α → Prop} (hRefl : ∀ x, R x x)
    (f : α → β) : ∀ (xs : List α), DistinctUnder R xs →
      (∃ a b, a ∈ xs ∧ b ∈ xs ∧ ¬ R a b ∧ f a = f b) ∨
      (∀ a b, a ∈ xs → b ∈ xs → f a = f b → R a b)
  | [], _ => Or.inr (fun _ _ ha => absurd ha notMemNil)
  | x :: xs, ⟨hApart, hRest⟩ =>
    match findOrRefute (fun y => f y = f x) xs with
    | .inl ⟨y, hyMem, hFy⟩ =>
      Or.inl ⟨x, y, List.Mem.head xs, List.Mem.tail x hyMem, hApart y hyMem, hFy.symm⟩
    | .inr ⟨hNo⟩ =>
      match findListCollisionRel hRefl f xs hRest with
      | .inl ⟨a, b, ha, hb, hNotR, hFab⟩ =>
        Or.inl ⟨a, b, List.Mem.tail x ha, List.Mem.tail x hb, hNotR, hFab⟩
      | .inr hOk =>
        Or.inr fun a b ha hb hFab =>
          match memConsCases ha, memConsCases hb with
          | .inl haX, .inl hbX =>
            Eq.subst (motive := fun z => R a z) (haX.trans hbX.symm) (hRefl a)
          | .inl haX, .inr hbTl =>
            absurd (hFab.symm.trans (congrArg f haX)) (hNo b hbTl)
          | .inr haTl, .inl hbX =>
            absurd (hFab.trans (congrArg f hbX)) (hNo a haTl)
          | .inr haTl, .inr hbTl => hOk a b haTl hbTl hFab

/-! ## 1. What One Bit Needs Behind It, and Who Knows the Regime -/

/-- Two actions cover every admitted state in `B`. -/
def TwoCover {S : Type u} {A : Type v} (B : S → Prop) (ok : S → A → Prop) : Prop :=
  ∃ aF aT : A, ∀ s, B s → ok s aF ∨ ok s aT

/-- Exact characterization of when a 1-bit (`Bool`) signal suffices for `ok` on `B`. -/
theorem oneBitSufficientIffTwoCover {S : Type u} {A : Type v}
    (B : S → Prop) (ok : S → A → Prop) [decOk : ∀ s a, Decidable (ok s a)] :
    (∃ sig : S → Bool, Response.Shared B sig ok) ↔ TwoCover B ok := by
  constructor
  · rintro ⟨sig, f, hf⟩
    refine ⟨f false, f true, fun s hs => ?_⟩
    have hOk := hf s hs
    cases hSig : sig s with
    | false => exact Or.inl (Eq.subst (motive := fun b => ok s (f b)) hSig hOk)
    | true => exact Or.inr (Eq.subst (motive := fun b => ok s (f b)) hSig hOk)
  · rintro ⟨aF, aT, hCov⟩
    refine ⟨fun s => match decOk s aT with | .isTrue _ => true | .isFalse _ => false,
      fun b => Bool.casesOn b aF aT, fun s hs => ?_⟩
    dsimp only
    cases decOk s aT with
    | isTrue hT => exact hT
    | isFalse hNT =>
      match hCov s hs with
      | .inl hF => exact hF
      | .inr hT => exact absurd hT hNT

/-- A 1-bit signal selects between two local decoders `dF, dT : E → A` iff those two decoders
already cover every admitted state in `B`. -/
theorem oneBitModeSwitchIffTwoDecoders {S : Type u} {E : Type w} {A : Type v}
    (B : S → Prop) (obs : S → E) (ok : S → A → Prop) [decOk : ∀ s a, Decidable (ok s a)] :
    (∃ (sig : S → Bool) (dF dT : E → A),
      ∀ s, B s → ok s (Bool.casesOn (sig s) (dF (obs s)) (dT (obs s)))) ↔
    ∃ dF dT : E → A, ∀ s, B s → ok s (dF (obs s)) ∨ ok s (dT (obs s)) := by
  constructor
  · rintro ⟨sig, dF, dT, h⟩
    refine ⟨dF, dT, fun s hs => ?_⟩
    have hOk := h s hs
    cases hSig : sig s with
    | false =>
      exact Or.inl (Eq.subst (motive := fun b => ok s (Bool.casesOn b (dF (obs s)) (dT (obs s)))) hSig hOk)
    | true =>
      exact Or.inr (Eq.subst (motive := fun b => ok s (Bool.casesOn b (dF (obs s)) (dT (obs s)))) hSig hOk)
  · rintro ⟨dF, dT, hCov⟩
    refine ⟨fun s => match decOk s (dT (obs s)) with | .isTrue _ => true | .isFalse _ => false,
      dF, dT, fun s hs => ?_⟩
    dsimp only
    cases decOk s (dT (obs s)) with
    | isTrue hT => exact hT
    | isFalse hNT =>
      match hCov s hs with
      | .inl hF => exact hF
      | .inr hT => exact absurd hT hNT

/-- Any repairing 1-bit signal on an `obs`-unsplit `Obstruction` must split `b` AND force two
distinct pre-committed decoder outputs `f (z₀, false) ≠ f (z₀, true)`. -/
theorem oneBitShiftsComplexityToDecoder {S : Type u} {E : Type w} {A : Type v}
    {states : List S} {menu : List A} {obs : S → E} {ok : S → A → Prop}
    (b : Obstruction states menu ok) {z₀ : E}
    (hUnsplit : ∀ s, s ∈ b.rows → obs s = z₀)
    (sig : S → Bool) (f : E × Bool → A)
    (hChoice : ∀ z, Occupied states (fun s => (obs s, sig s)) z →
      f z ∈ menu ∧ Response.Common (· ∈ states) (fun s => (obs s, sig s)) ok z (f z)) :
    b.Split sig ∧ f (z₀, false) ≠ f (z₀, true) := by
  have hPairSplit : b.Split (fun s => (obs s, sig s)) :=
    b.mustSplit (fun z hOcc => ⟨f z, hChoice z hOcc⟩)
  have hSigSplit : b.Split sig :=
    match hPairSplit with
    | ⟨s, hs, t, ht, hNe⟩ =>
      ⟨s, hs, t, ht, fun hEq => hNe (prodExt ((hUnsplit s hs).trans (hUnsplit t ht).symm) hEq)⟩
  have hDiffOut : f (z₀, false) ≠ f (z₀, true) := by
    intro hSame
    obtain ⟨s₀, hs₀, _, _, _⟩ := hSigSplit
    have hOcc₀ : Occupied states (fun s => (obs s, sig s)) (z₀, sig s₀) :=
      ⟨s₀, b.listed s₀ hs₀, prodExt (hUnsplit s₀ hs₀) rfl⟩
    have hMenu : f (z₀, false) ∈ menu := by
      have hM₀ := (hChoice (z₀, sig s₀) hOcc₀).1
      cases hS : sig s₀ with
      | false => exact Eq.subst (motive := fun c => f (z₀, c) ∈ menu) hS hM₀
      | true =>
        have hT : f (z₀, true) ∈ menu := Eq.subst (motive := fun c => f (z₀, c) ∈ menu) hS hM₀
        exact Eq.subst (motive := fun a => a ∈ menu) hSame.symm hT
    obtain ⟨u, hu, hBad⟩ := b.rejects (f (z₀, false)) hMenu
    have hOccU : Occupied states (fun s => (obs s, sig s)) (z₀, sig u) :=
      ⟨u, b.listed u hu, prodExt (hUnsplit u hu) rfl⟩
    have hGoodU : ok u (f (z₀, sig u)) :=
      (hChoice (z₀, sig u) hOccU).2 u (b.listed u hu) (prodExt (hUnsplit u hu) rfl)
    cases hU : sig u with
    | false =>
      exact hBad (Eq.subst (motive := fun c => ok u (f (z₀, c))) hU hGoodU)
    | true =>
      have hGoodT : ok u (f (z₀, true)) :=
        Eq.subst (motive := fun c => ok u (f (z₀, c))) hU hGoodU
      exact hBad (Eq.subst (motive := fun a => ok u a) hSame.symm hGoodT)
  exact ⟨hSigSplit, hDiffOut⟩

/-- Two states share no common acceptable action. -/
def ActionConflict {S : Type u} {A : Type v} (ok : S → A → Prop) (s t : S) : Prop :=
  ∀ a : A, ok s a → ok t a → False

/-- Any 3 pairwise-conflicting states in `B` refute every 1-bit (`Bool`) signal. -/
theorem oneBitFailsThreeConflictClique {S : Type u} {A : Type v}
    {B : S → Prop} {ok : S → A → Prop} {s₀ s₁ s₂ : S}
    (hB₀ : B s₀) (hB₁ : B s₁) (hB₂ : B s₂)
    (h₀₁ : ActionConflict ok s₀ s₁)
    (h₀₂ : ActionConflict ok s₀ s₂)
    (h₁₂ : ActionConflict ok s₁ s₂) :
    ¬ ∃ sig : S → Bool, Response.Shared B sig ok := by
  rintro ⟨sig, hSh⟩
  let st : Nat → S := fun
    | 0 => s₀
    | 1 => s₁
    | _ => s₂
  have hMem : ∀ n, n ≤ ([false, true] : List Bool).length →
      sig (st n) ∈ ([false, true] : List Bool) :=
    fun n _ => by
      cases sig (st n) with
      | false => exact List.Mem.head _
      | true => exact List.Mem.tail _ (List.Mem.head _)
  obtain ⟨i, j, hLt, hLe, hEq⟩ := revisitsWithin [false, true] (fun n => sig (st n)) hMem
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd hLt (Nat.lt_irrefl 0)
    | succ j' =>
      cases j' with
      | zero => exact Response.conflict hB₀ hB₁ hEq h₀₁ hSh
      | succ j'' =>
        cases j'' with
        | zero => exact Response.conflict hB₀ hB₂ hEq h₀₂ hSh
        | succ k => exact notSuccLeTwo (n := k) hLe
  | succ i' =>
    cases i' with
    | zero =>
      cases j with
      | zero => exact absurd hLt (Nat.not_lt_zero _)
      | succ j' =>
        cases j' with
        | zero => exact absurd hLt (Nat.lt_irrefl 1)
        | succ j'' =>
          cases j'' with
          | zero => exact Response.conflict hB₁ hB₂ hEq h₁₂ hSh
          | succ k => exact notSuccLeTwo (n := k) hLe
    | succ i'' =>
      have hGe : 3 ≤ j := Nat.lt_of_le_of_lt (Nat.le_add_left 2 i'') hLt
      exact notSuccLeTwo (n := 0) (Nat.le_trans hGe hLe)

/-- Direct bridge to `FiniteReading.mustSeparate`: any extra message repairing a split pair
must distinguish those two rows. -/
theorem extraMessageMustSeparate {S : Type u} {O : Type v} {M : Type w}
    {xs : List S} {see : S → O} {q : S → Bool} {a b : Row xs}
    (indist : see a = see b) (yes : q a = true) (no : q b ≠ true)
    (msg : S → M) (d : O × M → Bool) (ok : ∀ s : Row xs, d (see s, msg s) = q s) :
    msg a ≠ msg b :=
  mustSeparate indist yes no msg d ok

/-- **2×2 Table (Reader Knows Regime `θ`):** a decoder reading `(sig w, θ)` succeeds across all
regimes iff every regime admits a per-message common action selector `f θ`. -/
theorem readerKnowsIff {Θ : Type u} {W : Type v} {M : Type w} {A : Type z}
    (B : Θ → W → Prop) (sig : W → M) (ok : Θ → W → A → Prop) :
    (∃ dec : M × Θ → A, ∀ θ w, B θ w → ok θ w (dec (sig w, θ))) ↔
    (∃ f : Θ → M → A, ∀ θ m, Response.Common (B θ) sig (ok θ) m (f θ m)) := by
  constructor
  · rintro ⟨dec, hDec⟩
    exact ⟨fun θ m => dec (m, θ), fun θ m w hB hSig => hSig ▸ hDec θ w hB⟩
  · rintro ⟨f, hF⟩
    exact ⟨fun p => f p.2 p.1, fun θ w hB => hF θ (sig w) w hB rfl⟩

/-- **2×2 Table (Sender Knows Regime `θ`):** a regime-blind decoder reading only `sig θ w`
succeeds across all regimes iff each emitted message admits a single action valid across all
compatible `(θ, w)` pairs producing that message. -/
theorem senderKnowsIff {Θ : Type u} {W : Type v} {M : Type w} {A : Type z}
    (B : Θ → W → Prop) (sig : Θ → W → M) (ok : Θ → W → A → Prop) :
    (∃ dec : M → A, ∀ θ w, B θ w → ok θ w (dec (sig θ w))) ↔
    (∃ f : M → A, ∀ m,
      Response.Common (fun p : Θ × W => B p.1 p.2) (fun p => sig p.1 p.2)
        (fun p a => ok p.1 p.2 a) m (f m)) := by
  constructor
  · rintro ⟨dec, hDec⟩
    exact ⟨dec, fun m p hB hSig => Eq.subst (motive := fun z => ok p.1 p.2 (dec z)) hSig (hDec p.1 p.2 hB)⟩
  · rintro ⟨f, hF⟩
    exact ⟨f, fun θ w hB => hF (sig θ w) (θ, w) hB rfl⟩

/-- **Configuration Count Bound (`n ≤ |cfgs| * |syms|`):** if `n` pairwise-incompatible tasks
are decoded from `(cfg t, sym t)` with `cfg t ∈ cfgs` and `sym t ∈ syms`, then the product of
decoder configurations and message symbols must be at least `n`. -/
theorem configurationCount {T : Type u} {Cfg : Type v} {Sym : Type w} {A : Type z}
    (tasks : List T) (cfgs : List Cfg) (syms : List Sym)
    (ok : T → A → Prop)
    (cfg : T → Cfg) (sym : T → Sym) (dec : Cfg → Sym → A)
    (hViab : ∀ t, t ∈ tasks → ∃ a, ok t a)
    (hIncompat : DistinctUnder (fun t₁ t₂ => ∃ a, ok t₁ a ∧ ok t₂ a) tasks)
    (hCfgCov : ∀ t, t ∈ tasks → cfg t ∈ cfgs)
    (hSymCov : ∀ t, t ∈ tasks → sym t ∈ syms)
    (hDec : ∀ t, t ∈ tasks → ok t (dec (cfg t) (sym t))) :
    tasks.length ≤ cfgs.length * syms.length := by
  have hBound : tasks.length ≤ (listProd cfgs syms).length :=
    cardLowerBoundOfPairwiseSep (R := fun t₁ t₂ => t₁ = t₂ ∨ ∃ a, ok t₁ a ∧ ok t₂ a)
      (fun _ => Or.inl rfl)
      (fun h => match h with
        | .inl hEq => Or.inl hEq.symm
        | .inr ⟨a, h1, h2⟩ => Or.inr ⟨a, h2, h1⟩)
      (distinctUnderOrEq (fun t ht => let ⟨a, ha⟩ := hViab t ht; ⟨a, ha, ha⟩) hIncompat)
      (fun t => (cfg t, sym t))
      (fun t ht => memListProd (hCfgCov t ht) (hSymCov t ht))
      (fun t₁ t₂ h₁ h₂ hPair =>
        Or.inr ⟨dec (cfg t₁) (sym t₁), hDec t₁ h₁,
          Eq.subst (motive := fun p : Cfg × Sym => ok t₂ (dec p.1 p.2)) hPair.symm (hDec t₂ h₂)⟩)
  exact Eq.subst (motive := fun n => tasks.length ≤ n) (listProdLength cfgs syms) hBound

/-- Constructive enumeration of all `2^k` Boolean words of length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

theorem allBoolListsLength : ∀ k : Nat, (allBoolLists k).length = natPow 2 k
  | 0 => rfl
  | k + 1 => by
    change ((allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)).length =
      2 * natPow 2 k
    have hApp := lengthAppend ((allBoolLists k).map (false :: ·)) ((allBoolLists k).map (true :: ·))
    have hL := lengthMap (false :: ·) (allBoolLists k)
    have hR := lengthMap (true :: ·) (allBoolLists k)
    have hIH := allBoolListsLength k
    have hTwo : 2 * natPow 2 k = natPow 2 k + natPow 2 k :=
      (Nat.succ_mul 1 (natPow 2 k)).trans (congrArg (· + natPow 2 k) (Nat.one_mul (natPow 2 k)))
    exact hApp.trans ((addCongr (hL.trans hIH) (hR.trans hIH)).trans hTwo.symm)

theorem allBoolListsLenEq : ∀ {k : Nat} {w : List Bool}, w ∈ allBoolLists k → w.length = k
  | 0, _, hMem => congrArg List.length (memSingletonIff.mp hMem)
  | k + 1, _, hMem =>
    match memAppendCases hMem with
    | .inl hF =>
      match memMapIff.mp hF with
      | ⟨_, hTail, hEq⟩ =>
        Eq.subst (motive := fun l => l.length = k + 1) hEq
          (congrArg Nat.succ (allBoolListsLenEq hTail))
    | .inr hT =>
      match memMapIff.mp hT with
      | ⟨_, hTail, hEq⟩ =>
        Eq.subst (motive := fun l => l.length = k + 1) hEq
          (congrArg Nat.succ (allBoolListsLenEq hTail))

private theorem distinctAllBoolLists : ∀ k : Nat, Distinct (allBoolLists k)
  | 0 => ⟨notMemNil, trivial⟩
  | k + 1 =>
    distinctAppend
      (distinctMapOn (fun _ _ _ _ hEq => (List.cons.inj hEq).2) (distinctAllBoolLists k))
      (distinctMapOn (fun _ _ _ _ hEq => (List.cons.inj hEq).2) (distinctAllBoolLists k))
      (fun _ ha hb =>
        match memMapIff.mp ha, memMapIff.mp hb with
        | ⟨_, _, hEqF⟩, ⟨_, _, hEqT⟩ =>
          Bool.noConfusion (List.cons.inj (hEqF.trans hEqT.symm)).1)

private def boolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => boolAt bs n

private theorem eqOfBoolAtEq :
    ∀ {k : Nat} {w₁ w₂ : List Bool},
      w₁.length = k → w₂.length = k →
      (∀ i : Fin k, boolAt w₁ i.val = boolAt w₂ i.val) → w₁ = w₂
  | 0, w₁, w₂, h₁, h₂, _ => (nilOfLengthZero h₁).trans (nilOfLengthZero h₂).symm
  | _ + 1, [], _, h₁, _, _ => absurd h₁ (fun h => Nat.noConfusion h)
  | _ + 1, _, [], _, h₂, _ => absurd h₂ (fun h => Nat.noConfusion h)
  | k + 1, b₁ :: t₁, b₂ :: t₂, h₁, h₂, hAll => by
    have hHead : b₁ = b₂ := hAll ⟨0, Nat.zero_lt_succ k⟩
    have hTail : t₁ = t₂ :=
      eqOfBoolAtEq (Nat.succ.inj h₁) (Nat.succ.inj h₂)
        (fun i => hAll ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [hHead, hTail]

/-- **Sharp Countermodel 1 — `pickOneBit` (context-aware reader does not replace sender knowledge):**
On event `w : List Bool` of length `k`, regime `θ : Fin k` asks for bit `w[θ]`.
1. An **informed sender** (knowing `θ`) succeeds with a 1-bit (`Bool`) signal and the identity reader.
2. A **blind sender** (`sig : List Bool → Sym` covering `alpha`) needs `natPow 2 k ≤ alpha.length`
   even when the reader knows `θ : Fin k` perfectly. -/
theorem pickOneBit (k : Nat) :
    (∃ (sig : Fin k → List Bool → Bool) (dec : Bool → Bool),
      ∀ (θ : Fin k) (w : List Bool), dec (sig θ w) = boolAt w θ.val) ∧
    (∀ {Sym : Type u} (alpha : List Sym) (sig : List Bool → Sym) (dec : Sym × Fin k → Bool),
      (∀ w, w ∈ allBoolLists k → sig w ∈ alpha) →
      (∀ (θ : Fin k) (w : List Bool), w ∈ allBoolLists k → dec (sig w, θ) = boolAt w θ.val) →
      natPow 2 k ≤ alpha.length) := by
  refine ⟨⟨fun θ w => boolAt w θ.val, id, fun _ _ => rfl⟩, ?_⟩
  intro Sym alpha sig dec hCov hOk
  have hLe : (allBoolLists k).length ≤ alpha.length :=
    cardLowerBoundOfPairwiseSep (R := Eq) (fun _ => rfl) (fun h => h.symm)
      (distinctUnderEqOfDistinct (distinctAllBoolLists k))
      sig hCov
      (fun w₁ w₂ h₁ h₂ hEq =>
        eqOfBoolAtEq (allBoolListsLenEq h₁) (allBoolListsLenEq h₂) fun θ =>
          (hOk θ w₁ h₁).symm.trans
            ((congrArg (fun s => dec (s, θ)) hEq).trans (hOk θ w₂ h₂)))
  exact Eq.subst (motive := fun n => n ≤ alpha.length) (allBoolListsLength k) hLe

private theorem memFstOfMemListProd {α : Type u} {β : Type v} {zs : List α} {ys : List β}
    {q : α × β} (hq : q ∈ listProd zs ys) : q.1 ∈ zs := by
  induction zs with
  | nil => exact absurd hq notMemNil
  | cons z zs' ihz =>
    cases memAppendCases hq with
    | inl hL =>
      match memMapIff.mp hL with
      | ⟨_, _, hEqZ⟩ =>
        exact Eq.subst (motive := (· ∈ z :: zs')) (congrArg Prod.fst hEqZ) (List.Mem.head _)
    | inr hR => exact List.Mem.tail _ (ihz hR)

private theorem distinctListProdBool {α : Type u} :
    ∀ (xs : List α), Distinct xs → Distinct (listProd xs [false, true])
  | [], _ => trivial
  | x :: rest, ⟨hFresh, hRest⟩ =>
    distinctAppend
      (distinctMapOn
        (fun _ _ _ _ hEq => congrArg Prod.snd hEq)
        ⟨fun hMem => Bool.noConfusion (memSingletonIff.mp hMem), ⟨notMemNil, trivial⟩⟩)
      (distinctListProdBool rest hRest)
      (fun _ hp hInRest =>
        match memMapIff.mp hp with
        | ⟨_, _, hEq⟩ =>
          hFresh (Eq.subst (motive := (· ∈ rest)) (congrArg Prod.fst hEq).symm (memFstOfMemListProd hInRest)))

/-- **Sharp Countermodel 2 — `disjointPairs` (context-aware reader saves EVERYTHING):**
For `m` regimes, each asking for a regime-tagged binary action `(θ, b)`:
1. A **context-aware reader** succeeds with a 1-bit (`Bool`) signal for ALL `m`.
2. Any **context-blind reader** needs at least `2 * m` symbols (`m = 8` gives `2` vs `16`). -/
theorem disjointPairs (m : Nat) :
    (∃ (sig : Bool → Bool) (dec : Bool × Fin m → Fin m × Bool),
      ∀ (θ : Fin m) (b : Bool), dec (sig b, θ) = (θ, b)) ∧
    (∀ {Sym : Type u} (alpha : List Sym) (sig : Fin m × Bool → Sym) (dec : Sym → Fin m × Bool),
      (∀ p : Fin m × Bool, sig p ∈ alpha) →
      (∀ p : Fin m × Bool, dec (sig p) = p) →
      2 * m ≤ alpha.length) ∧
    (∀ {Sym : Type u} (alpha : List Sym) (sig : Fin 8 × Bool → Sym) (dec : Sym → Fin 8 × Bool),
      (∀ p : Fin 8 × Bool, sig p ∈ alpha) →
      (∀ p : Fin 8 × Bool, dec (sig p) = p) →
      16 ≤ alpha.length) := by
  have hBound : ∀ (n : Nat) {Sym : Type u} (alpha : List Sym)
      (sig : Fin n × Bool → Sym) (dec : Sym → Fin n × Bool),
      (∀ p : Fin n × Bool, sig p ∈ alpha) →
      (∀ p : Fin n × Bool, dec (sig p) = p) →
      2 * n ≤ alpha.length := by
    intro n Sym alpha sig dec hCov hOk
    let pairs := listProd (finList n) [false, true]
    have hLe : pairs.length ≤ alpha.length :=
      lengthLeOfMatched (S := fun p s => sig p = s)
        (distinctListProdBool (finList n) (distinctFinList n))
        (fun p _ => ⟨sig p, hCov p, rfl⟩)
        (fun p₁ p₂ _ _ _ h₁ h₂ =>
          (hOk p₁).symm.trans ((congrArg dec (h₁.trans h₂.symm)).trans (hOk p₂)))
    have hLen : pairs.length = 2 * n :=
      (listProdLength (finList n) [false, true]).trans
        ((congrArg (· * 2) (finListLength n)).trans (Nat.mul_comm n 2))
    exact Eq.subst (motive := fun k => k ≤ alpha.length) hLen hLe
  exact ⟨⟨id, fun p => (p.2, p.1), fun _ _ => rfl⟩, hBound m, hBound 8⟩

/-- Adjacency relation of the 5-cycle `C₅` on `Fin 5`. -/
def cycle5Adj (i j : Fin 5) : Prop :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

/-- Independent-set action task induced by `C₅`: valid actions for vertex `v` are indicator
functions of independent sets containing `v`, so adjacent vertices conflict. -/
def cycle5Ok (v : Fin 5) (ind : Fin 5 → Bool) : Prop :=
  ind v = true ∧ ∀ x y : Fin 5, cycle5Adj x y → ind x = true → ind y = true → False

private def c5Next : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | _ => 0

private theorem mod5SelfZero : (4 + 1) % 5 = 0 := by
  have h1 : (0 + 5) % 5 = 0 % 5 := modAddSelf 5 (Nat.zero_lt_succ 4) 0
  have h2 : 0 % 5 = 0 := modEqSelfOfLt (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 4)
  exact h1.trans h2

private theorem mod5SuccEq : ∀ a : Nat, a < 5 → (a + 1) % 5 = c5Next a
  | 0, _ => modEqSelfOfLt (Nat.zero_lt_succ 4) (Nat.succ_lt_succ (Nat.zero_lt_succ 3))
  | 1, _ => modEqSelfOfLt (Nat.zero_lt_succ 4) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))
  | 2, _ => modEqSelfOfLt (Nat.zero_lt_succ 4) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))
  | 3, _ => modEqSelfOfLt (Nat.zero_lt_succ 4) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))))
  | 4, _ => mod5SelfZero
  | _ + 1 + 1 + 1 + 1 + 1, ha => absurd ha notLtOfGeSucc5

private theorem lt5Cases {a : Nat} (ha : a < 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  refine Nat.casesOn (motive := fun x => x < 5 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) a
    (fun _ => Or.inl rfl) (fun a1 h1 => ?_) ha
  refine Nat.casesOn (motive := fun x => x + 1 < 5 → x + 1 = 0 ∨ x + 1 = 1 ∨ x + 1 = 2 ∨ x + 1 = 3 ∨ x + 1 = 4) a1
    (fun _ => Or.inr (Or.inl rfl)) (fun a2 h2 => ?_) h1
  refine Nat.casesOn (motive := fun x => x + 2 < 5 → x + 2 = 0 ∨ x + 2 = 1 ∨ x + 2 = 2 ∨ x + 2 = 3 ∨ x + 2 = 4) a2
    (fun _ => Or.inr (Or.inr (Or.inl rfl))) (fun a3 h3 => ?_) h2
  refine Nat.casesOn (motive := fun x => x + 3 < 5 → x + 3 = 0 ∨ x + 3 = 1 ∨ x + 3 = 2 ∨ x + 3 = 3 ∨ x + 3 = 4) a3
    (fun _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun a4 h4 => ?_) h3
  refine Nat.casesOn (motive := fun x => x + 4 < 5 → x + 4 = 0 ∨ x + 4 = 1 ∨ x + 4 = 2 ∨ x + 4 = 3 ∨ x + 4 = 4) a4
    (fun _ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun n h5 => False.elim (notLtOfGeSucc5 (n := n) h5)) h4

private theorem cycle5AdjSymm {u v : Nat} (hu : u < 5) (hv : v < 5)
    (h : (u + 1) % 5 = v ∨ (v + 1) % 5 = u) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) := by
  have h : c5Next u = v ∨ c5Next v = u :=
    h.imp (fun e => (mod5SuccEq u hu).symm.trans e) (fun e => (mod5SuccEq v hv).symm.trans e)
  rcases lt5Cases hu with rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases lt5Cases hv with rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
      | exact False.elim (by
          rcases h with h | h <;>
            first
            | exact Nat.noConfusion h
            | exact Nat.noConfusion (Nat.succ.inj h)
            | exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
            | exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

/-- **Sharp Countermodel 3 — `fiveCycleNeedsThree`:**
The exact zero-error alphabet size of `C₅` is chromatic number `3`, strictly exceeding its
clique number `2`:
1. `C₅` contains no 3-clique;
2. No 1-bit (`Bool`) signal solves `cycle5Ok` (no 2-coloring of `C₅`);
3. A 3-symbol (`Fin 3`) signal solves `cycle5Ok` (explicit 3-coloring `0,1,0,1,2`). -/
theorem fiveCycleNeedsThree :
    (∀ a b c : Fin 5, ¬ (cycle5Adj a b ∧ cycle5Adj b c ∧ cycle5Adj a c)) ∧
    (¬ ∃ sig : Fin 5 → Bool, Response.Shared (fun _ => True) sig cycle5Ok) ∧
    (∃ sig : Fin 5 → Fin 3, Response.Shared (fun _ => True) sig cycle5Ok) := by
  let v0 : Fin 5 := ⟨0, Nat.zero_lt_succ 4⟩
  let v1 : Fin 5 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
  let v2 : Fin 5 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩
  let v3 : Fin 5 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩
  let v4 : Fin 5 := ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩
  have hAdj01 : cycle5Adj v0 v1 := Or.inl rfl
  have hAdj12 : cycle5Adj v1 v2 := Or.inl rfl
  have hAdj23 : cycle5Adj v2 v3 := Or.inl rfl
  have hAdj34 : cycle5Adj v3 v4 := Or.inl rfl
  have hAdj40 : cycle5Adj v4 v0 := Or.inl mod5SelfZero
  have hNoTri : ∀ a b c : Fin 5, ¬ (cycle5Adj a b ∧ cycle5Adj b c ∧ cycle5Adj a c) := by
    intro a b c ⟨hab, hbc, hac⟩
    have c1 : (a.val + 1) % 5 = c5Next a.val := mod5SuccEq a.val a.isLt
    have c2 : (b.val + 1) % 5 = c5Next b.val := mod5SuccEq b.val b.isLt
    have c3 : (c.val + 1) % 5 = c5Next c.val := mod5SuccEq c.val c.isLt
    unfold cycle5Adj at hab hbc hac
    rw [c1, c2] at hab
    rw [c2, c3] at hbc
    rw [c1, c3] at hac
    have hNextC : ∀ (x y z : Nat), x < 5 → y < 5 → z < 5 →
        (c5Next x = y ∨ c5Next y = x) → (c5Next y = z ∨ c5Next z = y) →
        (c5Next x = z ∨ c5Next z = x) → False := by
      intro x y z hx hy hz h1 h2 h3
      rcases cycle5AdjSymm hx hy
          (h1.imp (fun h => (mod5SuccEq x hx).trans h) (fun h => (mod5SuccEq y hy).trans h)) with
        ⟨px, py⟩ | ⟨px, py⟩ | ⟨px, py⟩ | ⟨px, py⟩ | ⟨px, py⟩ |
        ⟨px, py⟩ | ⟨px, py⟩ | ⟨px, py⟩ | ⟨px, py⟩ | ⟨px, py⟩
      all_goals
        subst px; subst py
        rcases cycle5AdjSymm hy hz
            (h2.imp (fun h => (mod5SuccEq _ hy).trans h) (fun h => (mod5SuccEq z hz).trans h)) with
          ⟨py2, pz⟩ | ⟨py2, pz⟩ | ⟨py2, pz⟩ | ⟨py2, pz⟩ | ⟨py2, pz⟩ |
          ⟨py2, pz⟩ | ⟨py2, pz⟩ | ⟨py2, pz⟩ | ⟨py2, pz⟩ | ⟨py2, pz⟩
        all_goals
          first
          | exact Nat.noConfusion py2
          | exact Nat.noConfusion (Nat.succ.inj py2)
          | exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj py2))
          | exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj py2)))
          | (subst pz; rcases h3 with h3 | h3 <;>
              first
              | exact Nat.noConfusion h3
              | exact Nat.noConfusion (Nat.succ.inj h3)
              | exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h3))
              | exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h3))))
    exact hNextC a.val b.val c.val a.isLt b.isLt c.isLt hab hbc hac
  have hConflictAdj : ∀ u v : Fin 5, cycle5Adj u v → ActionConflict cycle5Ok u v :=
    fun u v hAdj _ hu hv => hu.2 u v hAdj hu.1 hv.1
  have hNoTwo : ¬ ∃ sig : Fin 5 → Bool, Response.Shared (fun _ => True) sig cycle5Ok := by
    rintro ⟨sig, hSh⟩
    have hNe : ∀ u v : Fin 5, cycle5Adj u v → sig u ≠ sig v :=
      fun u v hAdj hEq => Response.conflict trivial trivial hEq (hConflictAdj u v hAdj) hSh
    have h01 := hNe v0 v1 hAdj01
    have h12 := hNe v1 v2 hAdj12
    have h23 := hNe v2 v3 hAdj23
    have h34 := hNe v3 v4 hAdj34
    have h40 := hNe v4 v0 hAdj40
    cases h0 : sig v0 <;> cases h1 : sig v1 <;> cases h2 : sig v2 <;>
    cases h3 : sig v3 <;> cases h4 : sig v4
    all_goals first
      | exact h01 (h0.trans h1.symm)
      | exact h12 (h1.trans h2.symm)
      | exact h23 (h2.trans h3.symm)
      | exact h34 (h3.trans h4.symm)
      | exact h40 (h4.trans h0.symm)
  let colVal : Nat → Nat := fun v =>
    match v with
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | _ => 2
  let col : Fin 5 → Fin 3 := fun v =>
    match v.val with
    | 0 => ⟨0, Nat.zero_lt_succ 2⟩
    | 1 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    | 2 => ⟨0, Nat.zero_lt_succ 2⟩
    | 3 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    | _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  have hColVal : ∀ v : Fin 5, (col v).val = colVal v.val := fun ⟨v, _⟩ => by
    cases v with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => rfl
  have hColProper : ∀ x y : Fin 5, cycle5Adj x y → col x ≠ col y := by
    intro x y hAdj hEq
    have hVal : colVal x.val = colVal y.val :=
      (hColVal x).symm.trans ((congrArg Fin.val hEq).trans (hColVal y))
    rcases cycle5AdjSymm x.isLt y.isLt hAdj with
      ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
      ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    all_goals
      rw [hx, hy] at hVal
      first
      | exact Nat.noConfusion hVal
      | exact Nat.noConfusion (Nat.succ.inj hVal)
      | exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hVal))
  let dec : Fin 3 → Fin 5 → Bool := fun c x => Nat.beq (col x).val c.val
  have hThree : ∃ sig : Fin 5 → Fin 3, Response.Shared (fun _ => True) sig cycle5Ok := by
    refine ⟨col, dec, fun v _ => ⟨beqSelf (col v).val, ?_⟩⟩
    intro x y hAdj hX hY
    have hxEq : (col x).val = (col v).val := natBeqTrueIff.mp hX
    have hyEq : (col y).val = (col v).val := natBeqTrueIff.mp hY
    exact hColProper x y hAdj (finEqOfValEq (hxEq.trans hyEq.symm))
  exact ⟨hNoTri, hNoTwo, hThree⟩

/-- A single binary pulse placed at slot `t₀` in a `T`-slot shared-clock frame. -/
def pulseAt {T : Nat} (t₀ t : Fin T) : Bool :=
  Nat.beq t.val t₀.val

private def findSlot {T : Nat} (w : Fin T → Bool) : List (Fin T) → Option (Fin T)
  | [] => none
  | a :: rest => match w a with
    | true => some a
    | false => findSlot w rest

/-- **Sharp Countermodel 4 — `onePulseManySlots` (timing breaks a bare "1-bit" count):**
Even though the wire carries only `Bool` at each individual clock tick, under a shared `T`-slot
clock (`0 < T`) a single pulse distinguishes all `T` distinct messages, while any clockless
single `Bool` fails whenever `3 ≤ T`. -/
theorem onePulseManySlots (T : Nat) (hT : 0 < T) :
    (∀ t₁ t₂ : Fin T, (∀ t : Fin T, pulseAt t₁ t = pulseAt t₂ t) → t₁ = t₂) ∧
    (∃ (dec : (Fin T → Bool) → Fin T), ∀ t₀ : Fin T, dec (pulseAt t₀) = t₀) ∧
    (∀ (alpha : List Bool) (sig : Fin T → Bool) (dec : Bool → Fin T),
      3 ≤ T → (∀ t₀ : Fin T, sig t₀ ∈ alpha) →
      (∀ t₀ : Fin T, dec (sig t₀) = t₀) → False) := by
  have hInj : ∀ t₁ t₂ : Fin T, (∀ t : Fin T, pulseAt t₁ t = pulseAt t₂ t) → t₁ = t₂ := by
    intro t₁ t₂ hEq
    have hT2 : Nat.beq t₁.val t₂.val = true := (hEq t₁).symm.trans (beqSelf t₁.val)
    exact finEqOfValEq (natBeqTrueIff.mp hT2)
  have hClockDec : ∃ dec : (Fin T → Bool) → Fin T, ∀ t₀ : Fin T, dec (pulseAt t₀) = t₀ := by
    have hFind : ∀ (w : Fin T → Bool) (t₀ : Fin T) (xs : List (Fin T)),
        t₀ ∈ xs → (∀ t, t ∈ xs → w t = true → t = t₀) →
        w t₀ = true → findSlot w xs = some t₀ := by
      intro w t₀ xs hMem hUniq hHit
      induction xs with
      | nil => exact absurd hMem notMemNil
      | cons a rest ih =>
        have hUnf : findSlot w (a :: rest) =
            (match w a with | true => some a | false => findSlot w rest) := rfl
        rw [hUnf]
        cases hWa : w a with
        | true =>
          exact congrArg some (hUniq a (List.Mem.head _) hWa)
        | false =>
          cases memConsCases hMem with
          | inl hEq =>
            have hFalse : w t₀ = false := Eq.subst (motive := fun z => w z = false) hEq.symm hWa
            exact absurd (hFalse.symm.trans hHit) (fun h => Bool.noConfusion h)
          | inr hTail =>
            exact ih hTail (fun t ht hw => hUniq t (List.Mem.tail _ ht) hw)
    let fallback : Fin T := ⟨0, hT⟩
    refine ⟨fun w => (findSlot w (finList T)).getD fallback, fun t₀ => ?_⟩
    have hFound := hFind (pulseAt t₀) t₀ (finList T) (memFinList t₀)
      (fun _ _ hW => finEqOfValEq (natBeqTrueIff.mp hW))
      (beqSelf t₀.val)
    exact congrArg (fun o => o.getD fallback) hFound
  have hClocklessFail : ∀ (alpha : List Bool) (sig : Fin T → Bool) (dec : Bool → Fin T),
      3 ≤ T → (∀ t₀ : Fin T, sig t₀ ∈ alpha) →
      (∀ t₀ : Fin T, dec (sig t₀) = t₀) → False := by
    intro _ sig dec hGe3 _ hOk
    let t₀ : Fin T := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hGe3⟩
    let t₁ : Fin T := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hGe3⟩
    let t₂ : Fin T := ⟨2, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) hGe3⟩
    have hNo := oneBitFailsThreeConflictClique (B := fun _ => True)
      (ok := fun t a => a = t) (s₀ := t₀) (s₁ := t₁) (s₂ := t₂)
      trivial trivial trivial
      (fun _ h1 h2 => Nat.noConfusion (congrArg Fin.val (h1.symm.trans h2)))
      (fun _ h1 h2 => Nat.noConfusion (congrArg Fin.val (h1.symm.trans h2)))
      (fun _ h1 h2 => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val (h1.symm.trans h2))))
    exact hNo ⟨sig, dec, fun t _ => hOk t⟩
  exact ⟨hInj, hClockDec, hClocklessFail⟩

/-! ## 1b. Exact Split-Cue Query Capacity (`n ≤ B * min k m`) & Conflict-Free Characterization -/

/-- Constructive exactness characterization for **functional** tasks `target : W → Q → A` on finite
listed carriers: a decoder exists iff no two admitted `(w₁, q₁), (w₂, q₂)` colliding on
`(set q, send (cue q) w)` disagree on `target`. For general relational tasks, pairwise
compatibility does not imply common choice (`pairwiseIntersectingEmptyTriple`). -/
theorem exactIffConflictFree {W : Type u} {Q : Type v} {B : Type w} {S : Type z}
    {M : Type u} {A : Type v} [DecidableEq S] [DecidableEq M]
    (ws : List W) (qs : List Q) (adm : W → Q → Prop) [decAdm : ∀ w q, Decidable (adm w q)]
    (cue : Q → B) (send : B → W → M) (set : Q → S) (target : W → Q → A) (fallback : A) :
    (∃ dec : S → M → A,
      ∀ w q, w ∈ ws → q ∈ qs → adm w q →
        dec (set q) (send (cue q) w) = target w q) ↔
    (∀ w₁ q₁ w₂ q₂, w₁ ∈ ws → q₁ ∈ qs → w₂ ∈ ws → q₂ ∈ qs →
      adm w₁ q₁ → adm w₂ q₂ →
      set q₁ = set q₂ → send (cue q₁) w₁ = send (cue q₂) w₂ →
      target w₁ q₁ = target w₂ q₂) := by
  constructor
  · rintro ⟨dec, hOk⟩ w₁ q₁ w₂ q₂ hw₁ hq₁ hw₂ hq₂ ha₁ ha₂ hSet hSend
    exact (hOk w₁ q₁ hw₁ hq₁ ha₁).symm.trans
      ((congrArg (fun p : S × M => dec p.1 p.2) (prodExt (p := (set q₁, send (cue q₁) w₁)) (q := (set q₂, send (cue q₂) w₂)) hSet hSend)).trans
        (hOk w₂ q₂ hw₂ hq₂ ha₂))
  · intro hNoConf
    let lookup : S → M → List (W × Q) → A := fun s m =>
      List.foldr (fun p acc =>
        match decAdm p.1 p.2 with
        | .isTrue _ =>
          if set p.2 = s ∧ send (cue p.2) p.1 = m then target p.1 p.2 else acc
        | .isFalse _ => acc) fallback
    have hLookup : ∀ (l : List (W × Q)) (w : W) (q : Q),
        (∀ p, p ∈ l → p.1 ∈ ws ∧ p.2 ∈ qs) →
        (w, q) ∈ l → w ∈ ws → q ∈ qs → adm w q →
        lookup (set q) (send (cue q) w) l = target w q := by
      intro l w q hSub hMem hw hq hAdm
      induction l with
      | nil => exact absurd hMem notMemNil
      | cons p rest ih =>
        show (match decAdm p.1 p.2 with
              | .isTrue _ =>
                if set p.2 = set q ∧ send (cue p.2) p.1 = send (cue q) w
                then target p.1 p.2 else lookup (set q) (send (cue q) w) rest
              | .isFalse _ => lookup (set q) (send (cue q) w) rest) = target w q
        have hSubRest : ∀ p', p' ∈ rest → p'.1 ∈ ws ∧ p'.2 ∈ qs :=
          fun p' hp' => hSub p' (List.Mem.tail p hp')
        cases hD : decAdm p.1 p.2 with
        | isTrue hPA =>
          cases hM : (inferInstance : Decidable (set p.2 = set q ∧ send (cue p.2) p.1 = send (cue q) w)) with
          | isTrue hEq =>
            have hIf : (if set p.2 = set q ∧ send (cue p.2) p.1 = send (cue q) w
                then target p.1 p.2 else lookup (set q) (send (cue q) w) rest) = target p.1 p.2 :=
              itePos' hEq
            have hP := hSub p (List.Mem.head rest)
            exact hIf.trans (hNoConf p.1 p.2 w q hP.1 hP.2 hw hq hPA hAdm hEq.1 hEq.2)
          | isFalse hNe =>
            have hIf : (if set p.2 = set q ∧ send (cue p.2) p.1 = send (cue q) w
                then target p.1 p.2 else lookup (set q) (send (cue q) w) rest) =
                lookup (set q) (send (cue q) w) rest :=
              iteNeg' hNe
            cases memConsCases hMem with
            | inl hEq =>
              have hP2 : p.2 = q := congrArg Prod.snd hEq.symm
              have hP1 : p.1 = w := congrArg Prod.fst hEq.symm
              exact absurd ⟨congrArg set hP2, congrArg (fun z : W × Q => send (cue z.2) z.1) hEq.symm⟩ hNe
            | inr hTail => exact hIf.trans (ih hSubRest hTail)
        | isFalse hNPA =>
          cases memConsCases hMem with
          | inl hEq =>
            have hAdmP : adm p.1 p.2 := Eq.subst (motive := fun z : W × Q => adm z.1 z.2) hEq hAdm
            exact absurd hAdmP hNPA
          | inr hTail => exact ih hSubRest hTail
    refine ⟨fun s m => lookup s m (listProd ws qs), fun w q hw hq hAdm => ?_⟩
    exact hLookup (listProd ws qs) w q
      (fun p hp => ⟨memFstOfMemListProd hp, by
        have hSnd : ∀ {xs : List W} {ys : List Q} {r : W × Q}, r ∈ listProd xs ys → r.2 ∈ ys := by
          intro xs ys r hr
          induction xs with
          | nil => exact absurd hr notMemNil
          | cons a as ih =>
            cases memAppendCases hr with
            | inl hL =>
              match memMapIff.mp hL with
              | ⟨y, hy, hEq⟩ =>
                exact Eq.subst (motive := (· ∈ ys)) (congrArg Prod.snd hEq) hy
            | inr hR => exact ih hR
        exact hSnd hp⟩)
      (memListProd hw hq) hw hq hAdm

/-- **Compact Countermodel (Pairwise ≠ Common Choice):** three subsets `{0,1}`, `{1,2}`, `{0,2}`
of `Fin 3` intersect pairwise yet have empty triple intersection, separating pairwise
conflict-freedom from `Response.Shared`. -/
theorem pairwiseIntersectingEmptyTriple :
    let ok : Fin 3 → Fin 3 → Prop := fun s a => s.val ≠ a.val
    (∀ s t : Fin 3, ∃ a : Fin 3, ok s a ∧ ok t a) ∧
    (¬ ∃ a : Fin 3, ∀ s : Fin 3, ok s a) := by
  intro ok
  let f0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let f1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let f2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  have hPair : ∀ s t : Fin 3, ∃ a : Fin 3, s.val ≠ a.val ∧ t.val ≠ a.val := by
    intro ⟨s, hs⟩ ⟨t, ht⟩
    match s, hs, t, ht with
    | 0, _, 0, _ => exact ⟨f1, fun h => Nat.noConfusion h, fun h => Nat.noConfusion h⟩
    | 0, _, 1, _ => exact ⟨f2, fun h => Nat.noConfusion h, fun h => Nat.noConfusion (Nat.succ.inj h)⟩
    | 0, _, 2, _ => exact ⟨f1, fun h => Nat.noConfusion h, fun h => Nat.noConfusion (Nat.succ.inj h)⟩
    | 1, _, 0, _ => exact ⟨f2, fun h => Nat.noConfusion (Nat.succ.inj h), fun h => Nat.noConfusion h⟩
    | 1, _, 1, _ => exact ⟨f0, fun h => Nat.noConfusion h, fun h => Nat.noConfusion h⟩
    | 1, _, 2, _ => exact ⟨f0, fun h => Nat.noConfusion h, fun h => Nat.noConfusion h⟩
    | 2, _, 0, _ => exact ⟨f1, fun h => Nat.noConfusion (Nat.succ.inj h), fun h => Nat.noConfusion h⟩
    | 2, _, 1, _ => exact ⟨f0, fun h => Nat.noConfusion h, fun h => Nat.noConfusion h⟩
    | 2, _, 2, _ => exact ⟨f0, fun h => Nat.noConfusion h, fun h => Nat.noConfusion h⟩
    | _ + 3, hs, _, _ => exact False.elim (notSuccLeTwo (Nat.le_of_lt_succ hs))
    | _, _, _ + 3, ht => exact False.elim (notSuccLeTwo (Nat.le_of_lt_succ ht))
  have hEmpty : ¬ ∃ a : Fin 3, ∀ s : Fin 3, s.val ≠ a.val := by
    rintro ⟨a, ha⟩
    exact ha a rfl
  exact ⟨hPair, hEmpty⟩

private def setBoolAt : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: bs, 0, v => v :: bs
  | b :: bs, n + 1, v => b :: setBoolAt bs n v

private theorem setBoolAtLength : ∀ (w : List Bool) (n : Nat) (v : Bool),
    (setBoolAt w n v).length = w.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: bs, n + 1, v => congrArg Nat.succ (setBoolAtLength bs n v)

private theorem boolAtSetSame : ∀ (w : List Bool) (n : Nat) (v : Bool),
    n < w.length → boolAt (setBoolAt w n v) n = v
  | [], _, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: bs, n + 1, v, hLt => boolAtSetSame bs n v (Nat.lt_of_succ_lt_succ hLt)

private theorem boolAtSetNe : ∀ (w : List Bool) (n m : Nat) (v : Bool),
    n ≠ m → boolAt (setBoolAt w n v) m = boolAt w m
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hNe => absurd rfl hNe
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: bs, n + 1, m + 1, v, hNe =>
    boolAtSetNe bs n m v (fun h => hNe (congrArg Nat.succ h))

private def zeroBools : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeroBools n

private theorem zeroBoolsLength : ∀ n : Nat, (zeroBools n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zeroBoolsLength n)

private def sliceBools (w : List Bool) (start : Nat) : Nat → List Bool
  | 0 => []
  | len + 1 => boolAt w start :: sliceBools w (start + 1) len

private theorem sliceBoolsLength (w : List Bool) :
    ∀ (start len : Nat), (sliceBools w start len).length = len
  | _, 0 => rfl
  | start, len + 1 => congrArg Nat.succ (sliceBoolsLength w (start + 1) len)

private theorem boolAtSlice (w : List Bool) :
    ∀ (start len idx : Nat), idx < len → boolAt (sliceBools w start len) idx = boolAt w (start + idx)
  | _, 0, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | start, _ + 1, 0, _ => congrArg (boolAt w) (Nat.add_zero start).symm
  | start, len + 1, idx + 1, hLt => by
    have hIH := boolAtSlice w (start + 1) len idx (Nat.lt_of_succ_lt_succ hLt)
    have hIdx : start + 1 + idx = start + (idx + 1) :=
      (Nat.add_right_comm start 1 idx)
    exact hIH.trans (congrArg (boolAt w) hIdx)

private theorem natPowTwoStrictMono {a b : Nat} (hLt : a < b) : natPow 2 a < natPow 2 b := by
  obtain ⟨d, hd⟩ := gapOfLt hLt
  have hEq : natPow 2 b = natPow 2 a * natPow 2 (d + 1) :=
    (congrArg (natPow 2) hd).trans (natPowMulExp 2 a (d + 1))
  have hPos : 0 < natPow 2 a := natPowPos (Nat.zero_lt_succ 1) a
  have hGe2 : 2 ≤ natPow 2 (d + 1) := by
    change 2 ≤ 2 * natPow 2 d
    have hP : 1 ≤ natPow 2 d := natPowPos (Nat.zero_lt_succ 1) d
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm) (Nat.mul_le_mul_left 2 hP)
  have hMul : natPow 2 a * 2 ≤ natPow 2 a * natPow 2 (d + 1) := Nat.mul_le_mul_left _ hGe2
  have hStrict : natPow 2 a < natPow 2 a * 2 := by
    have hTwo : natPow 2 a * 2 = natPow 2 a + natPow 2 a := by
      rw [Nat.mul_comm, Nat.succ_mul 1, Nat.one_mul]
    rw [hTwo]
    exact Nat.lt_add_of_pos_right hPos
  exact Eq.subst (motive := fun z => natPow 2 a < z) hEq.symm (Nat.lt_of_lt_of_le hStrict hMul)

private theorem leOfNatPowTwoLe {a b : Nat} (h : natPow 2 a ≤ natPow 2 b) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inl hLt => absurd (Nat.lt_of_le_of_lt h (natPowTwoStrictMono hLt)) (Nat.lt_irrefl _)
  | .inr hGe => hGe

private def keepIf {α : Type u} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => match p x with
    | true => x :: keepIf p xs
    | false => keepIf p xs

private theorem memKeepIf {α : Type u} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ keepIf p xs → x ∈ xs ∧ p x = true
  | [], _, hM => absurd hM notMemNil
  | a :: as, x, hM => by
    change x ∈ (match p a with | true => a :: keepIf p as | false => keepIf p as) at hM
    cases hPa : p a with
    | true =>
      have hM' : x ∈ a :: keepIf p as :=
        Eq.subst (motive := fun z => x ∈ z) (by rw [hPa]) hM
      cases memConsCases hM' with
      | inl hEq => exact ⟨Eq.subst (motive := (· ∈ a :: as)) hEq.symm (List.Mem.head _),
                          Eq.subst (motive := fun z => p z = true) hEq.symm hPa⟩
      | inr hT =>
        have ⟨hIn, hP⟩ := memKeepIf hT
        exact ⟨List.Mem.tail _ hIn, hP⟩
    | false =>
      have hM' : x ∈ keepIf p as :=
        Eq.subst (motive := fun z => x ∈ z) (by rw [hPa]) hM
      have ⟨hIn, hP⟩ := memKeepIf hM'
      exact ⟨List.Mem.tail _ hIn, hP⟩

private theorem distinctKeepIf {α : Type u} (p : α → Bool) :
    ∀ {xs : List α}, Distinct xs → Distinct (keepIf p xs)
  | [], _ => trivial
  | a :: as, ⟨hFresh, hRest⟩ => by
    change Distinct (match p a with | true => a :: keepIf p as | false => keepIf p as)
    cases hPa : p a with
    | true =>
      exact ⟨fun hM => hFresh (memKeepIf hM).1, distinctKeepIf p hRest⟩
    | false =>
      exact distinctKeepIf p hRest

private theorem filterLengthSum {α : Type u} {B : Nat} (f : α → Fin B) :
    ∀ (xs : List α),
      total (finList B) (fun b => (keepIf (fun x => Nat.beq (f x).val b.val) xs).length) = xs.length
  | [] => by
    have aux : ∀ bs : List (Fin B), total bs (fun _ => 0) = 0 := fun bs => by
      induction bs with
      | nil => rfl
      | cons _ rest ih => exact (Nat.zero_add _).trans ih
    exact aux (finList B)
  | x :: xs => by
    have hStep : ∀ (bs : List (Fin B)),
        total bs (fun b => (keepIf (fun y => Nat.beq (f y).val b.val) (x :: xs)).length) =
        total bs (fun b => (keepIf (fun y => Nat.beq (f y).val b.val) xs).length) +
          total bs (fun b => if (f x).val = b.val then 1 else 0) := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b rest ih =>
        have hHead : (keepIf (fun y => Nat.beq (f y).val b.val) (x :: xs)).length =
            (keepIf (fun y => Nat.beq (f y).val b.val) xs).length +
              (if (f x).val = b.val then 1 else 0) := by
          show (match Nat.beq (f x).val b.val with
                | true => x :: keepIf (fun y => Nat.beq (f y).val b.val) xs
                | false => keepIf (fun y => Nat.beq (f y).val b.val) xs).length = _
          cases hB : Nat.beq (f x).val b.val with
          | true =>
            have hIf : (if (f x).val = b.val then 1 else 0) = 1 := itePos' (natBeqTrueIff.mp hB)
            exact hIf.symm ▸ rfl
          | false =>
            have hNe : (f x).val ≠ b.val := fun hEq =>
              Bool.noConfusion ((natBeqTrueIff.mpr hEq).symm.trans hB)
            have hIf : (if (f x).val = b.val then 1 else 0) = 0 := iteNeg' hNe
            exact hIf.symm ▸ (Nat.add_zero _).symm
        change (keepIf (fun y => Nat.beq (f y).val b.val) (x :: xs)).length + _ = _
        rw [hHead, ih]
        exact Nat.add_add_add_comm _ _ _ _
    have hOne : ∀ (bs : List (Fin B)) (target : Fin B),
        Distinct bs → target ∈ bs → total bs (fun b => if target.val = b.val then 1 else 0) = 1 := by
      intro bs target hD hMem
      induction bs with
      | nil => exact absurd hMem notMemNil
      | cons b rest ih =>
        change (if target.val = b.val then 1 else 0) +
          total rest (fun c => if target.val = c.val then 1 else 0) = 1
        cases memConsCases hMem with
        | inl hEq =>
          have hIf : (if target.val = b.val then 1 else 0) = 1 := itePos' (congrArg Fin.val hEq)
          have hZero : ∀ cs : List (Fin B), ¬ target ∈ cs →
              total cs (fun c => if target.val = c.val then 1 else 0) = 0 := by
            intro cs hNot
            induction cs with
            | nil => rfl
            | cons c cs' ihc =>
              have hNe : target.val ≠ c.val := fun hVal =>
                hNot (Eq.subst (motive := (· ∈ c :: cs')) (finEqOfValEq hVal).symm (List.Mem.head _))
              have hIf0 : (if target.val = c.val then 1 else 0) = 0 := iteNeg' hNe
              change (if target.val = c.val then 1 else 0) + _ = 0
              rw [hIf0, Nat.zero_add]
              exact ihc (fun hM => hNot (List.Mem.tail _ hM))
          rw [hIf, hZero rest (hEq ▸ hD.1)]
        | inr hTail =>
          have hNe : target.val ≠ b.val := fun hVal =>
            hD.1 (Eq.subst (motive := (· ∈ rest)) (finEqOfValEq hVal) hTail)
          have hIf0 : (if target.val = b.val then 1 else 0) = 0 := iteNeg' hNe
          rw [hIf0, Nat.zero_add]
          exact ih hD.2 hTail
    exact (hStep (finList B)).trans
      (by rw [filterLengthSum f xs, hOne (finList B) (f x) (distinctFinList B) (memFinList (f x))]; rfl)

private theorem totalLeConstMul {α : Type u} (c : Nat) :
    ∀ (xs : List α) (f : α → Nat), (∀ x, x ∈ xs → f x ≤ c) → total xs f ≤ xs.length * c
  | [], _, _ => by
    change 0 ≤ 0 * c
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | x :: xs, f, hBd => by
    change f x + total xs f ≤ (xs.length + 1) * c
    have h1 := hBd x (List.Mem.head xs)
    have h2 := totalLeConstMul c xs f (fun y hy => hBd y (List.Mem.tail x hy))
    have hMul : (xs.length + 1) * c = c + xs.length * c :=
      (Nat.succ_mul xs.length c).trans (Nat.add_comm _ c)
    exact Eq.subst (motive := fun z => f x + total xs f ≤ z) hMul.symm (Nat.add_le_add h1 h2)

/-- Constructive embedding of any subset of indices `grp` into `allBoolLists n` (flipping only
bits in `grp`), yielding `natPow 2 grp.length` pairwise-distinct worlds. -/
private def embedSubsetWorlds (n : Nat) : List (Fin n) → List (List Bool)
  | [] => [zeroBools n]
  | q :: qs =>
    let rest := embedSubsetWorlds n qs
    rest ++ rest.map (fun w => setBoolAt w q.val true)

private theorem embedSubsetWorldsLength (n : Nat) :
    ∀ (qs : List (Fin n)), (embedSubsetWorlds n qs).length = natPow 2 qs.length
  | [] => rfl
  | q :: qs => by
    change (embedSubsetWorlds n qs ++ (embedSubsetWorlds n qs).map (fun w => setBoolAt w q.val true)).length =
      2 * natPow 2 qs.length
    have hApp := lengthAppend (embedSubsetWorlds n qs) ((embedSubsetWorlds n qs).map (fun w => setBoolAt w q.val true))
    have hMap := lengthMap (fun w => setBoolAt w q.val true) (embedSubsetWorlds n qs)
    have hIH := embedSubsetWorldsLength n qs
    have hTwo : 2 * natPow 2 qs.length = natPow 2 qs.length + natPow 2 qs.length :=
      (Nat.succ_mul 1 _).trans (congrArg (· + natPow 2 qs.length) (Nat.one_mul _))
    exact hApp.trans ((addCongr hIH (hMap.trans hIH)).trans hTwo.symm)

private theorem embedSubsetWorldsProps (n : Nat) :
    ∀ (qs : List (Fin n)), Distinct qs →
      (∀ w, w ∈ embedSubsetWorlds n qs → w.length = n) ∧
      (∀ w, w ∈ embedSubsetWorlds n qs → ∀ i : Fin n, ¬ i ∈ qs → boolAt w i.val = false) ∧
      DistinctUnder (fun w₁ w₂ => ∀ q, q ∈ qs → boolAt w₁ q.val = boolAt w₂ q.val)
        (embedSubsetWorlds n qs)
  | [], _ =>
    ⟨fun _ h => by rw [memSingletonIff.mp h]; exact zeroBoolsLength n,
     fun _ h i _ => by
       rw [memSingletonIff.mp h]
       have aux : ∀ m k : Nat, boolAt (zeroBools m) k = false := by
         intro m k
         induction m generalizing k with
         | zero => rfl
         | succ m' ih => cases k with | zero => rfl | succ k' => exact ih k'
       exact aux n i.val,
     ⟨fun _ h => absurd h notMemNil, trivial⟩⟩
  | q :: qs, ⟨hQFresh, hQsDist⟩ => by
    obtain ⟨hLen, hZeroOut, hSep⟩ := embedSubsetWorldsProps n qs hQsDist
    have hLenAll : ∀ w, w ∈ embedSubsetWorlds n (q :: qs) → w.length = n := by
      intro w hw
      cases memAppendCases hw with
      | inl hL => exact hLen w hL
      | inr hR =>
        match memMapIff.mp hR with
        | ⟨u, hu, hEq⟩ =>
          exact Eq.subst (motive := fun l => l.length = n) hEq
            ((setBoolAtLength u q.val true).trans (hLen u hu))
    have hZeroAll : ∀ w, w ∈ embedSubsetWorlds n (q :: qs) →
        ∀ i : Fin n, ¬ i ∈ q :: qs → boolAt w i.val = false := by
      intro w hw i hNot
      have hNeQ : q.val ≠ i.val := fun hVal =>
        hNot (Eq.subst (motive := (· ∈ q :: qs)) (finEqOfValEq hVal) (List.Mem.head _))
      have hNotQs : ¬ i ∈ qs := fun hM => hNot (List.Mem.tail _ hM)
      cases memAppendCases hw with
      | inl hL => exact hZeroOut w hL i hNotQs
      | inr hR =>
        match memMapIff.mp hR with
        | ⟨u, hu, hEq⟩ =>
          exact (congrArg (fun l => boolAt l i.val) hEq.symm).trans
            ((boolAtSetNe u q.val i.val true hNeQ).trans (hZeroOut u hu i hNotQs))
    have hApart : ∀ {R : List Bool → List Bool → Prop} {l₁ l₂ : List (List Bool)},
        DistinctUnder R l₁ → DistinctUnder R l₂ →
        (∀ x y, x ∈ l₁ → y ∈ l₂ → ¬ R x y) → DistinctUnder R (l₁ ++ l₂) := by
      intro R l₁ l₂ h1 h2 hCross
      induction l₁ with
      | nil => exact h2
      | cons a as ih =>
        refine ⟨fun y hy hR => ?_, ih h1.2 (fun x y hx => hCross x y (List.Mem.tail _ hx))⟩
        cases memAppendCases hy with
        | inl hA => exact h1.1 y hA hR
        | inr hB => exact hCross a y (List.Mem.head _) hB hR
    have hSepL : DistinctUnder (fun w₁ w₂ => ∀ r, r ∈ q :: qs → boolAt w₁ r.val = boolAt w₂ r.val)
        (embedSubsetWorlds n qs) := by
      have mono : ∀ {l : List (List Bool)},
          DistinctUnder (fun w₁ w₂ => ∀ r, r ∈ qs → boolAt w₁ r.val = boolAt w₂ r.val) l →
          DistinctUnder (fun w₁ w₂ => ∀ r, r ∈ q :: qs → boolAt w₁ r.val = boolAt w₂ r.val) l := by
        intro l hD
        induction l with
        | nil => exact trivial
        | cons x xs ih =>
          exact ⟨fun y hy hAll => hD.1 y hy (fun r hr => hAll r (List.Mem.tail _ hr)), ih hD.2⟩
      exact mono hSep
    have hSepR : DistinctUnder (fun w₁ w₂ => ∀ r, r ∈ q :: qs → boolAt w₁ r.val = boolAt w₂ r.val)
        ((embedSubsetWorlds n qs).map (fun w => setBoolAt w q.val true)) := by
      have mapMono : ∀ {l : List (List Bool)},
          (∀ w, w ∈ l → w.length = n) →
          DistinctUnder (fun w₁ w₂ => ∀ r, r ∈ qs → boolAt w₁ r.val = boolAt w₂ r.val) l →
          DistinctUnder (fun w₁ w₂ => ∀ r, r ∈ q :: qs → boolAt w₁ r.val = boolAt w₂ r.val)
            (l.map (fun w => setBoolAt w q.val true)) := by
        intro l hLl hD
        induction l with
        | nil => exact trivial
        | cons x xs ih =>
          refine ⟨fun y hy hAll => ?_, ih (fun w hw => hLl w (List.Mem.tail _ hw)) hD.2⟩
          match memMapIff.mp hy with
          | ⟨u, hu, hEq⟩ =>
            apply hD.1 u hu
            intro r hr
            have hNeQ : q.val ≠ r.val := fun hVal =>
              hQFresh (Eq.subst (motive := (· ∈ qs)) (finEqOfValEq hVal).symm hr)
            have h1 := hAll r (List.Mem.tail _ hr)
            have hX := boolAtSetNe x q.val r.val true hNeQ
            have hU := boolAtSetNe u q.val r.val true hNeQ
            exact hX.symm.trans (h1.trans ((congrArg (fun z => boolAt z r.val) hEq.symm).trans hU))
      exact mapMono hLen hSep
    have hCross : ∀ x y, x ∈ embedSubsetWorlds n qs →
        y ∈ (embedSubsetWorlds n qs).map (fun w => setBoolAt w q.val true) →
        ¬ (∀ r, r ∈ q :: qs → boolAt x r.val = boolAt y r.val) := by
      intro x y hx hy hAll
      match memMapIff.mp hy with
      | ⟨u, hu, hEq⟩ =>
        have hAtQ := hAll q (List.Mem.head _)
        have hXF : boolAt x q.val = false := hZeroOut x hx q hQFresh
        have hYT : boolAt y q.val = true :=
          (congrArg (fun z => boolAt z q.val) hEq.symm).trans
            (boolAtSetSame u q.val true (Eq.subst (motive := fun l => q.val < l) (hLen u hu).symm q.isLt))
        exact Bool.noConfusion (hXF.symm.trans (hAtQ.trans hYT))
    exact ⟨hLenAll, hZeroAll, hApart hSepL hSepR hCross⟩

/-- **Exact Split-Cue Query Capacity Theorem (`queryCapacityIff`, `n ≤ B * min k m`):**
For the `n`-bit `INDEX` query task with `B` sender cues, `k` decoder settings, and `m`-bit
online messages (`List Bool` of length `m`), an exact split-cue scheme exists iff
`n ≤ B * natMin k m`. -/
theorem queryCapacityIff (n B k m : Nat) :
    (∃ (cue : Fin n → Fin B) (send : Fin B → List Bool → List Bool)
       (set : Fin n → Fin k) (dec : Fin k → List Bool → Bool),
      (∀ (b : Fin B) (w : List Bool), w.length = n → (send b w).length = m) ∧
      (∀ (w : List Bool) (q : Fin n), w.length = n →
        dec (set q) (send (cue q) w) = boolAt w q.val)) ↔
    n ≤ B * natMin k m := by
  constructor
  · rintro ⟨cue, send, set, dec, hMsgLen, hOk⟩
    have hPerCue : ∀ b : Fin B,
        (keepIf (fun q => Nat.beq (cue q).val b.val) (finList n)).length ≤ natMin k m := by
      intro b
      let grp := keepIf (fun q => Nat.beq (cue q).val b.val) (finList n)
      have hGrpSub : ∀ q, q ∈ grp → cue q = b :=
        fun q hq => finEqOfValEq (natBeqTrueIff.mp (memKeepIf hq).2)
      have hGrpDist : Distinct grp :=
        distinctKeepIf (fun x => Nat.beq (cue x).val b.val) (distinctFinList n)
      -- 1. Setting bound: grp.length ≤ k
      have hLeK : grp.length ≤ k := by
        have hInj : ∀ q₁ q₂, q₁ ∈ grp → q₂ ∈ grp → set q₁ = set q₂ → q₁ = q₂ := by
          intro q₁ q₂ hq₁ hq₂ hSetEq
          cases Nat.decEq q₁.val q₂.val with
          | isTrue hEq => exact finEqOfValEq hEq
          | isFalse hNeV =>
            let w : List Bool := setBoolAt (zeroBools n) q₁.val true
            have hWLen : w.length = n := (setBoolAtLength _ _ _).trans (zeroBoolsLength n)
            have h1 : dec (set q₁) (send b w) = true := by
              have hOk₁ := hOk w q₁ hWLen
              rw [hGrpSub q₁ hq₁] at hOk₁
              exact hOk₁.trans (boolAtSetSame _ _ _ (Eq.subst (motive := fun l => q₁.val < l) (zeroBoolsLength n).symm q₁.isLt))
            have h2 : dec (set q₂) (send b w) = false := by
              have hOk₂ := hOk w q₂ hWLen
              rw [hGrpSub q₂ hq₂] at hOk₂
              have hZ : boolAt (zeroBools n) q₂.val = false := by
                have aux : ∀ r idx : Nat, boolAt (zeroBools r) idx = false := by
                  intro r idx
                  induction r generalizing idx with
                  | zero => rfl
                  | succ r' ih => cases idx with | zero => rfl | succ idx' => exact ih idx'
                exact aux n q₂.val
              exact hOk₂.trans ((boolAtSetNe _ _ _ _ hNeV).trans hZ)
            exact absurd (h1.symm.trans ((congrArg (fun s => dec s (send b w)) hSetEq).trans h2))
              (fun h => Bool.noConfusion h)
        have hLe := lengthLeOfMatched (S := fun q s => set q = s) hGrpDist
          (fun q _ => ⟨set q, memFinList (set q), rfl⟩)
          (fun q₁ q₂ _ h1 h2 hs1 hs2 => hInj q₁ q₂ h1 h2 (hs1.trans hs2.symm))
        exact Eq.subst (motive := fun l => grp.length ≤ l) (finListLength k) hLe
      -- 2. Message bound: grp.length ≤ m
      have hLeM : grp.length ≤ m := by
        obtain ⟨hLenW, _, hSepW⟩ := embedSubsetWorldsProps n grp hGrpDist
        have hPowLe : (embedSubsetWorlds n grp).length ≤ (allBoolLists m).length :=
          cardLowerBoundOfPairwiseSep
            (R := fun w₁ w₂ => ∀ q, q ∈ grp → boolAt w₁ q.val = boolAt w₂ q.val)
            (fun _ _ _ => rfl) (fun h q hq => (h q hq).symm)
            hSepW (send b)
            (fun w hw =>
              let hML := hMsgLen b w (hLenW w hw)
              have memOfLen : ∀ (l : List Bool) (r : Nat), l.length = r → l ∈ allBoolLists r := by
                intro l r hLr
                induction r generalizing l with
                | zero => exact memSingletonIff.mpr (nilOfLengthZero hLr)
                | succ r' ih =>
                  cases l with
                  | nil => exact absurd hLr (fun h => Nat.noConfusion h)
                  | cons bit rest =>
                    cases bit with
                    | false => exact memAppendIff.mpr (Or.inl (memMapOf (ih rest (Nat.succ.inj hLr))))
                    | true => exact memAppendIff.mpr (Or.inr (memMapOf (ih rest (Nat.succ.inj hLr))))
              memOfLen (send b w) m hML)
            (fun w₁ w₂ hw₁ hw₂ hMsgEq q hq => by
              have h1 := hOk w₁ q (hLenW w₁ hw₁)
              have h2 := hOk w₂ q (hLenW w₂ hw₂)
              rw [hGrpSub q hq] at h1 h2
              exact h1.symm.trans ((congrArg (dec (set q)) hMsgEq).trans h2))
        have hPow : natPow 2 grp.length ≤ natPow 2 m :=
          Eq.subst (motive := fun x => x ≤ natPow 2 m) (embedSubsetWorldsLength n grp)
            (Eq.subst (motive := fun y => (embedSubsetWorlds n grp).length ≤ y)
              (allBoolListsLength m) hPowLe)
        exact leOfNatPowTwoLe hPow
      exact leNatMin hLeK hLeM
    have hSum := filterLengthSum cue (finList n)
    have hBound := totalLeConstMul (natMin k m) (finList B)
      (fun b => (keepIf (fun q => Nat.beq (cue q).val b.val) (finList n)).length)
      (fun b _ => hPerCue b)
    rw [hSum, finListLength n, finListLength B] at hBound
    exact hBound
  · intro hLe
    cases hC : natMin k m with
    | zero =>
      rw [hC, Nat.mul_zero] at hLe
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hLe
      subst hn0
      cases k with
      | zero =>
        exact ⟨fun q => Fin.elim0 q, fun _ _ => zeroBools m, fun q => Fin.elim0 q,
               fun s => Fin.elim0 s, fun _ _ _ => zeroBoolsLength m, fun _ q => Fin.elim0 q⟩
      | succ k' =>
        cases B with
        | zero =>
          exact ⟨fun q => Fin.elim0 q, fun b => Fin.elim0 b, fun q => Fin.elim0 q,
                 fun _ _ => false, fun b => Fin.elim0 b, fun _ q => Fin.elim0 q⟩
        | succ B' =>
          exact ⟨fun q => Fin.elim0 q, fun _ _ => zeroBools m, fun q => Fin.elim0 q,
                 fun _ _ => false, fun _ _ _ => zeroBoolsLength m, fun _ q => Fin.elim0 q⟩
    | succ c' =>
      have hcK : c' + 1 ≤ k := hC ▸ natMinLeLeft k m
      have hcM : c' + 1 ≤ m := hC ▸ natMinLeRight k m
      have hLeC : n ≤ B * (c' + 1) := hC ▸ hLe
      have hPos : 0 < c' + 1 := Nat.succ_pos c'
      have hCueLt : ∀ q : Fin n, q.val / (c' + 1) < B := by
        intro q
        cases Nat.lt_or_ge (q.val / (c' + 1)) B with
        | inl hLt => exact hLt
        | inr hGe =>
          have hMul : B * (c' + 1) ≤ (q.val / (c' + 1)) * (c' + 1) :=
            Nat.mul_le_mul_right (c' + 1) hGe
          have hDecomp := (divModDecomp hPos q.val).1
          have hLeQ : (q.val / (c' + 1)) * (c' + 1) ≤ q.val :=
            Eq.subst (motive := fun z => (q.val / (c' + 1)) * (c' + 1) ≤ z) hDecomp.symm
              (Nat.le_add_right _ _)
          exact absurd (Nat.lt_of_lt_of_le q.isLt (Nat.le_trans hLeC (Nat.le_trans hMul hLeQ)))
            (Nat.lt_irrefl _)
      have hSetLt : ∀ q : Fin n, q.val % (c' + 1) < k :=
        fun q => Nat.lt_of_lt_of_le (divModDecomp hPos q.val).2 hcK
      refine ⟨fun q => ⟨q.val / (c' + 1), hCueLt q⟩,
              fun b w => sliceBools w (b.val * (c' + 1)) m,
              fun q => ⟨q.val % (c' + 1), hSetLt q⟩,
              fun s msg => boolAt msg s.val,
              fun _ w _ => sliceBoolsLength w _ m,
              fun w q _ => ?_⟩
      have hIdxLt : q.val % (c' + 1) < m := Nat.lt_of_lt_of_le (divModDecomp hPos q.val).2 hcM
      have hAt := boolAtSlice w ((q.val / (c' + 1)) * (c' + 1)) m (q.val % (c' + 1)) hIdxLt
      exact hAt.trans (congrArg (boolAt w) (divModDecomp hPos q.val).1.symm)

/-! ## 2. Conflict Clique & Reconfigurability Tradeoff (Strictly Pointwise, Zero `funext`) -/

/-- Two states admit a common acceptable action. -/
def ActionCompatible {S : Type u} {A : Type v} (ok : S → A → Prop) (s t : S) : Prop :=
  ∃ a : A, ok s a ∧ ok t a

/-- Any pairwise-incompatible `clique` forces the signal alphabet to be at least `clique.length`. -/
theorem conflictCliqueForcesAlphabetLowerBound {S : Type u} {A : Type v} {Sym : Type w}
    {B : S → Prop} {ok : S → A → Prop} {sig : S → Sym}
    {clique : List S} {alpha : List Sym}
    (hInB : ∀ s, s ∈ clique → B s)
    (hViab : ∀ s, s ∈ clique → ∃ a, ok s a)
    (hClique : DistinctUnder (ActionCompatible ok) clique)
    (hCover : ∀ s, s ∈ clique → sig s ∈ alpha)
    (hShared : Response.Shared B sig ok) :
    clique.length ≤ alpha.length := by
  obtain ⟨f, hf⟩ := hShared
  exact cardLowerBoundOfPairwiseSep (R := fun s t => s = t ∨ ActionCompatible ok s t)
    (fun _ => Or.inl rfl)
    (fun h => match h with
      | .inl hEq => Or.inl hEq.symm
      | .inr ⟨a, h1, h2⟩ => Or.inr ⟨a, h2, h1⟩)
    (distinctUnderOrEq (fun s hs => let ⟨a, ha⟩ := hViab s hs; ⟨a, ha, ha⟩) hClique)
    sig hCover
    (fun s t hs ht hEq =>
      Or.inr ⟨f (sig s), hf s (hInB s hs),
        Eq.subst (motive := fun z => ok t (f z)) hEq.symm (hf t (hInB t ht))⟩)

/-- Adding decoder context `ctx : S → Ctx` (covering `ctxs`) shifts the lower bound from
`|α|` to `|α| * |ctxs|`. -/
theorem conflictCliqueForcesAlphabetOrDecoderGrowth {S : Type u} {A : Type v}
    {Sym : Type w} {Ctx : Type z}
    {B : S → Prop} {ok : S → A → Prop} {sig : S → Sym} {ctx : S → Ctx}
    {clique : List S} {alpha : List Sym} {ctxs : List Ctx}
    (hInB : ∀ s, s ∈ clique → B s)
    (hViab : ∀ s, s ∈ clique → ∃ a, ok s a)
    (hClique : DistinctUnder (ActionCompatible ok) clique)
    (hCover : ∀ s, s ∈ clique → sig s ∈ alpha)
    (hCtxCover : ∀ s, s ∈ clique → ctx s ∈ ctxs)
    (hShared : Response.Shared B (fun s => (sig s, ctx s)) ok) :
    clique.length ≤ alpha.length * ctxs.length := by
  have hLe : clique.length ≤ (listProd alpha ctxs).length :=
    conflictCliqueForcesAlphabetLowerBound hInB hViab hClique
      (fun s hs => memListProd (hCover s hs) (hCtxCover s hs)) hShared
  exact Eq.subst (motive := fun n => clique.length ≤ n) (listProdLength alpha ctxs) hLe

/-- Negation form: when `|α| * |ctxs| < |clique|`, no paired `(sig, ctx)` rule exists. -/
theorem conflictCliqueRefutesSmallProduct {S : Type u} {A : Type v}
    {Sym : Type w} {Ctx : Type z}
    {B : S → Prop} {ok : S → A → Prop} {sig : S → Sym} {ctx : S → Ctx}
    {clique : List S} {alpha : List Sym} {ctxs : List Ctx}
    (hInB : ∀ s, s ∈ clique → B s)
    (hViab : ∀ s, s ∈ clique → ∃ a, ok s a)
    (hClique : DistinctUnder (ActionCompatible ok) clique)
    (hCover : ∀ s, s ∈ clique → sig s ∈ alpha)
    (hCtxCover : ∀ s, s ∈ clique → ctx s ∈ ctxs)
    (hSmall : alpha.length * ctxs.length < clique.length) :
    ¬ Response.Shared B (fun s => (sig s, ctx s)) ok :=
  fun hSh => Nat.not_le_of_gt hSmall
    (conflictCliqueForcesAlphabetOrDecoderGrowth hInB hViab hClique hCover hCtxCover hSh)

/-- Pointwise policy equality (zero `funext`). -/
def PolicyEq {X : Type u} {A : Type v} (p₁ p₂ : X → A) : Prop :=
  ∀ x : X, p₁ x = p₂ x

/-- Reconfiguring a single decoder across `tasks.length` pointwise-distinct target policies via
messages from `alpha` forces `tasks.length ≤ alpha.length`. -/
theorem reconfigurabilityTradeoff {Θ : Type u} {Sym : Type v} {X : Type w} {A : Type z}
    (tasks : List Θ) (alpha : List Sym)
    (target : Θ → X → A) (enc : Θ → Sym) (dec : Sym → X → A)
    (hDist : DistinctUnder (fun θ₁ θ₂ => PolicyEq (target θ₁) (target θ₂)) tasks)
    (hCover : ∀ θ, θ ∈ tasks → enc θ ∈ alpha)
    (hReal : ∀ θ, θ ∈ tasks → PolicyEq (dec (enc θ)) (target θ)) :
    tasks.length ≤ alpha.length :=
  cardLowerBoundOfPairwiseSep (R := fun θ₁ θ₂ => PolicyEq (target θ₁) (target θ₂))
    (fun _ _ => rfl)
    (fun h x => (h x).symm)
    hDist enc hCover
    (fun θ₁ θ₂ h₁ h₂ hEq x =>
      (hReal θ₁ h₁ x).symm.trans
        ((congrArg (fun s => dec s x) hEq).trans (hReal θ₂ h₂ x)))

/-- Forced collision and mismatch whenever `alpha.length < tasks.length`. -/
theorem reconfigurabilityForcedMismatch {Θ : Type u} {Sym : Type v} {X : Type w} {A : Type z}
    [DecidableEq Sym] [decA : DecidableEq A]
    (tasks : List Θ) (alpha : List Sym)
    (target : Θ → X → A) (enc : Θ → Sym) (dec : Sym → X → A)
    (hDist : DistinctUnder (fun θ₁ θ₂ => PolicyEq (target θ₁) (target θ₂)) tasks)
    (hCover : ∀ θ, θ ∈ tasks → enc θ ∈ alpha)
    (hShort : alpha.length < tasks.length)
    (hDiffWit : ∀ θ₁ θ₂, θ₁ ∈ tasks → θ₂ ∈ tasks →
      ¬ PolicyEq (target θ₁) (target θ₂) → ∃ x : X, target θ₁ x ≠ target θ₂ x) :
    ∃ θ₁ θ₂ : Θ, ∃ x : X,
      θ₁ ∈ tasks ∧ θ₂ ∈ tasks ∧
      enc θ₁ = enc θ₂ ∧
      target θ₁ x ≠ target θ₂ x ∧
      (dec (enc θ₁) x ≠ target θ₁ x ∨ dec (enc θ₂) x ≠ target θ₂ x) ∧
      FiberSplit enc (fun θ => target θ x = target θ₁ x) := by
  have hRefl : ∀ θ : Θ, PolicyEq (target θ) (target θ) := fun _ _ => rfl
  match findListCollisionRel hRefl enc tasks hDist with
  | .inr hNoColl =>
    have hLe : tasks.length ≤ alpha.length :=
      cardLowerBoundOfPairwiseSep hRefl (fun h x => (h x).symm) hDist enc hCover hNoColl
    exact absurd (Nat.lt_of_lt_of_le hShort hLe) (Nat.lt_irrefl _)
  | .inl ⟨θ₁, θ₂, h₁, h₂, hNotEq, hEncEq⟩ =>
    obtain ⟨x, hxNe⟩ := hDiffWit θ₁ θ₂ h₁ h₂ hNotEq
    have hMismatch : dec (enc θ₁) x ≠ target θ₁ x ∨ dec (enc θ₂) x ≠ target θ₂ x :=
      match decA (dec (enc θ₁) x) (target θ₁ x) with
      | .isTrue hMatch =>
        Or.inr fun hMatch₂ =>
          hxNe (hMatch.symm.trans ((congrArg (fun s => dec s x) hEncEq).trans hMatch₂))
      | .isFalse hMiss => Or.inl hMiss
    exact ⟨θ₁, θ₂, x, h₁, h₂, hEncEq, hxNe, hMismatch,
      ⟨θ₁, θ₂, hEncEq, rfl, fun hEq => hxNe hEq.symm⟩⟩

/-- Configuration-channel shift: adding a configuration channel `cfg : Θ → Cfg` covering `cfgs`
shifts the lower bound to `|tasks| ≤ |α| * |cfgs|`, and taking `Cfg := X → A`, `Sym := Unit`
trivially realizes any task family. -/
theorem cfgAlphabetProductRealizes {Θ : Type u} {Sym : Type v} {Cfg : Type w}
    {X : Type z} {A : Type z}
    (tasks : List Θ) (alpha : List Sym) (cfgs : List Cfg)
    (target : Θ → X → A) (enc : Θ → Sym) (cfg : Θ → Cfg) (uDec : Cfg → Sym → X → A)
    (hDist : DistinctUnder (fun θ₁ θ₂ => PolicyEq (target θ₁) (target θ₂)) tasks)
    (hCover : ∀ θ, θ ∈ tasks → enc θ ∈ alpha)
    (hCfgCover : ∀ θ, θ ∈ tasks → cfg θ ∈ cfgs)
    (hReal : ∀ θ, θ ∈ tasks → PolicyEq (uDec (cfg θ) (enc θ)) (target θ)) :
    tasks.length ≤ alpha.length * cfgs.length ∧
    (∃ (trivialDec : (X → A) → Unit → X → A),
      ∀ θ : Θ, PolicyEq (trivialDec (target θ) ()) (target θ)) := by
  have hLe : tasks.length ≤ (listProd alpha cfgs).length :=
    reconfigurabilityTradeoff tasks (listProd alpha cfgs) target
      (fun θ => (enc θ, cfg θ)) (fun p => uDec p.2 p.1) hDist
      (fun θ hθ => memListProd (hCover θ hθ) (hCfgCover θ hθ)) hReal
  exact ⟨Eq.subst (motive := fun n => tasks.length ≤ n) (listProdLength alpha cfgs) hLe,
    ⟨fun p _ => p, fun _ _ => rfl⟩⟩

/-! ## 3. Temporal Serial Multiplexing vs. `Deadlines.CutAt` -/

private def prependAll {α : Type u} : List α → List (List α) → List (List α)
  | [], _ => []
  | c :: cs, ws => ws.map (c :: ·) ++ prependAll cs ws

/-- Zero-axiom constructive enumeration of all length-`T` words over `Fin k`. -/
def allWordsOfLen (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | T + 1 => prependAll (finList k) (allWordsOfLen k T)

private theorem prependAllLength {α : Type u} :
    ∀ (cs : List α) (ws : List (List α)), (prependAll cs ws).length = cs.length * ws.length
  | [], ws => (Nat.zero_mul ws.length).symm
  | c :: cs, ws => by
    change (ws.map (c :: ·) ++ prependAll cs ws).length = (cs.length + 1) * ws.length
    have hApp := lengthAppend (ws.map (c :: ·)) (prependAll cs ws)
    have hMap := lengthMap (c :: ·) ws
    have hIH := prependAllLength cs ws
    have hMul := Nat.succ_mul cs.length ws.length
    exact hApp.trans
      ((addCongr hMap hIH).trans
        ((Nat.add_comm ws.length (cs.length * ws.length)).trans hMul.symm))

private theorem memPrependAll {α : Type u} {cs : List α} {ws : List (List α)}
    {c : α} {w : List α} (hc : c ∈ cs) (hw : w ∈ ws) : c :: w ∈ prependAll cs ws := by
  induction cs with
  | nil => exact absurd hc notMemNil
  | cons a rest ih =>
    change c :: w ∈ ws.map (a :: ·) ++ prependAll rest ws
    cases memConsCases hc with
    | inl hEq =>
      exact memAppendIff.mpr (Or.inl (Eq.subst (motive := fun z => z :: w ∈ _) hEq.symm (memMapOf hw)))
    | inr hTail =>
      exact memAppendIff.mpr (Or.inr (ih hTail))

theorem allWordsOfLenLength (k : Nat) : ∀ T : Nat, (allWordsOfLen k T).length = natPow k T
  | 0 => rfl
  | T + 1 => by
    change (prependAll (finList k) (allWordsOfLen k T)).length = k * natPow k T
    exact (prependAllLength (finList k) (allWordsOfLen k T)).trans
      (by rw [finListLength k, allWordsOfLenLength k T])

theorem memAllWordsOfLen (k : Nat) :
    ∀ {T : Nat} {w : List (Fin k)}, w.length = T → w ∈ allWordsOfLen k T
  | 0, w, hLen => memSingletonIff.mpr (nilOfLengthZero hLen)
  | _ + 1, [], hLen => absurd hLen (fun h => Nat.noConfusion h)
  | T + 1, c :: w, hLen =>
    memPrependAll (memFinList c) (memAllWordsOfLen k (Nat.succ.inj hLen))

theorem distinctWordsOfLenLePow {k T : Nat} {ws : List (List (Fin k))}
    (hDist : Distinct ws) (hLen : ∀ w, w ∈ ws → w.length = T) :
    ws.length ≤ natPow k T :=
  Eq.subst (motive := fun n => ws.length ≤ n) (allWordsOfLenLength k T)
    (distinctFromEq hDist (fun w hw => memAllWordsOfLen k (hLen w hw)))

/-- **Serial Multiplexing Deadline Wall:** if every transmission duration `T` finishing before
deadline `N` carries fewer than `reqMsgs` messages (`natPow k T < reqMsgs`), then any duration
long enough to carry `reqMsgs` misses the `CutAt` deadline. -/
theorem serialMultiplexingDeadlineWall {Rec : Nat → Prop} (hAnti : AntitoneNat Rec)
    {N t0 propDelay k reqMsgs : Nat} (cut : CutAt Rec N)
    (hTooFew : ∀ T : Nat, t0 + propDelay + T < N → natPow k T < reqMsgs) :
    ∀ T : Nat, reqMsgs ≤ natPow k T → ¬ Rec (t0 + propDelay + T) := by
  intro T hCap
  have hLate : N ≤ t0 + propDelay + T :=
    match Nat.lt_or_ge (t0 + propDelay + T) N with
    | .inl hLt => absurd (Nat.lt_of_le_of_lt hCap (hTooFew T hLt)) (Nat.lt_irrefl reqMsgs)
    | .inr hGe => hGe
  exact cut.lateTurnFails hAnti hLate

/-- Framing-tax arrival application of `CutAt.iffLt`: `m` messages of length `len` with inter-frame
gap `gap` arrive at `t0 + propDelay + m * (len + gap)`, succeeding iff strictly before `N`. -/
theorem serialFramingTaxWall {Rec : Nat → Prop} (hAnti : AntitoneNat Rec)
    {N t0 propDelay m len gap : Nat} (cut : CutAt Rec N) :
    (Rec (t0 + propDelay + m * (len + gap)) ↔ t0 + propDelay + m * (len + gap) < N) ∧
    (N ≤ t0 + propDelay + m * (len + gap) → ¬ Rec (t0 + propDelay + m * (len + gap))) :=
  ⟨cut.iffLt hAnti, fun hLate => cut.lateTurnFails hAnti hLate⟩

private theorem natPowStrictMonoBase {k a b : Nat} (hk : 2 ≤ k) (hLt : a < b) :
    natPow k a < natPow k b := by
  obtain ⟨d, hd⟩ := gapOfLt hLt
  have hKPos : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  have hEq : natPow k b = natPow k a * natPow k (d + 1) :=
    (congrArg (natPow k) hd).trans (natPowMulExp k a (d + 1))
  have hPos : 0 < natPow k a := natPowPos hKPos a
  have hGeK : k ≤ natPow k (d + 1) := by
    change k ≤ k * natPow k d
    have hP : 1 ≤ natPow k d := natPowPos hKPos d
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one k).symm) (Nat.mul_le_mul_left k hP)
  have hGe2 : 2 ≤ natPow k (d + 1) := Nat.le_trans hk hGeK
  have hMul : natPow k a * 2 ≤ natPow k a * natPow k (d + 1) := Nat.mul_le_mul_left _ hGe2
  have hStrict : natPow k a < natPow k a * 2 := by
    have hTwo : natPow k a * 2 = natPow k a + natPow k a := by
      rw [Nat.mul_comm, Nat.succ_mul 1, Nat.one_mul]
    rw [hTwo]
    exact Nat.lt_add_of_pos_right hPos
  exact Eq.subst (motive := fun z => natPow k a < z) hEq.symm (Nat.lt_of_lt_of_le hStrict hMul)

/-- **Parallel Wires Beat Serial Deadlines (`2 ≤ k`):** `p` parallel `k`-ary wires over `T` ticks
carry exact capacity `natPow (natPow k p) T = natPow k (p * T)`. When
`t0 + propDelay + T < N ≤ t0 + propDelay + p * T`, parallel wires succeed before the deadline,
while **every** serial duration `T'` on one wire capable of carrying `natPow k (p * T)` distinct messages
(and every `Distinct` list of `natPow k (p * T)` serial words of length `T'`) misses the deadline.
The parallel side is an exponent identity and the premise `hParInTime`; no parallel code is built,
and the cost of `p` wires against one is not part of the statement. -/
theorem parallelWiresBeatSerialDeadline {Rec : Nat → Prop} (hAnti : AntitoneNat Rec)
    {N t0 propDelay k p T : Nat} (hk : 2 ≤ k) (cut : CutAt Rec N)
    (hParInTime : t0 + propDelay + T < N)
    (hSerLate : N ≤ t0 + propDelay + p * T) :
    natPow (natPow k p) T = natPow k (p * T) ∧
    Rec (t0 + propDelay + T) ∧
    (∀ T' : Nat, natPow k (p * T) ≤ natPow k T' → ¬ Rec (t0 + propDelay + T')) ∧
    (∀ (T' : Nat) (ws : List (List (Fin k))),
      Distinct ws → (∀ w, w ∈ ws → w.length = T') →
      ws.length = natPow k (p * T) → ¬ Rec (t0 + propDelay + T')) := by
  have hNoSer : ∀ T' : Nat, natPow k (p * T) ≤ natPow k T' → ¬ Rec (t0 + propDelay + T') := by
    intro T' hCap
    have hGe : p * T ≤ T' :=
      match Nat.lt_or_ge T' (p * T) with
      | .inl hLt => absurd (Nat.lt_of_le_of_lt hCap (natPowStrictMonoBase hk hLt)) (Nat.lt_irrefl _)
      | .inr hGe => hGe
    exact cut.lateTurnFails hAnti (Nat.le_trans hSerLate (Nat.add_le_add_left hGe (t0 + propDelay)))
  refine ⟨natPowPow k p T, (cut.iffLt hAnti).mpr hParInTime, hNoSer, ?_⟩
  intro T' ws hDist hLen hCard
  have hCap : natPow k (p * T) ≤ natPow k T' :=
    Eq.subst (motive := fun n => n ≤ natPow k T') hCard (distinctWordsOfLenLePow hDist hLen)
  exact hNoSer T' hCap

/-! ## 4. Broadcast Crosstalk vs. Spatial Write-Isolation -/

/-- **Broadcast Hub Collapses `AirGapCut`:** any write-reachable hub routing from `policyWrite`
to `anchor` destroys every `AirGapCut G policyWrite anchor`. -/
theorem broadcastReuseCollapsesAirGapCut {V : Type u} (G : WriteGraph V)
    (policyWrite : V → Prop) {src hub anchor : V}
    (hSrc : policyWrite src) (hToHub : WriteReach G src hub) (hToAnchor : WriteReach G hub anchor) :
    ¬ Nonempty (AirGapCut G policyWrite anchor) := by
  intro hCut
  have hNotCl : ¬ WriteClosure G policyWrite anchor :=
    (notWriteClosureIffNonemptyAirGapCut G policyWrite anchor).mpr hCut
  exact hNotCl (Or.inr ⟨src, hSrc, WriteReach.trans hToHub hToAnchor⟩)

/-- Single-edge bus-tap collapse via `DynamicWriteGraph.singleEdgeCutPreservationIff`. -/
theorem broadcastBusTapCollapsesCut {V : Type u} (G : WriteGraph V)
    (policyWrite : V → Prop) {u v anchor : V}
    (hSafe : ¬ WriteClosure G policyWrite anchor)
    (hTainted : WriteClosure G policyWrite u)
    (hCone : upstreamCone G anchor v) :
    ¬ Nonempty (AirGapCut (addEdge G u v) policyWrite anchor) :=
  fun hCut => (singleEdgeCutPreservationIff G policyWrite u v anchor hSafe).mp hCut ⟨hTainted, hCone⟩

/-- Shared-wire broadcast system over any alphabet `Sym`: **both** receivers read the single
shared bus symbol `msg := sys false s.1`. Copying to both receivers is part of the definition: the
receivers have no decoder of their own, and `stepOf` never uses `sys true` or `s.2`. -/
def broadcastModularSystem (Sym : Type u) :
    ModularSystem (Sym × Sym) Bool (fun _ => Sym) (Sym → Sym) where
  channel b s := Bool.casesOn b s.1 s.2
  mech _ s := s
  stepOf sys s :=
    let msg := sys false s.1
    (msg, msg)
  override sys i m' j := Bool.casesOn i
    (Bool.casesOn j m' (sys true))
    (Bool.casesOn j (sys false) m')
  overrideEq _ i _ := by cases i <;> rfl
  overrideNe _ i _ j hNe := by
    cases i <;> cases j
    · exact absurd rfl hNe
    · rfl
    · rfl
    · exact absurd rfl hNe

/-- **Shared-Wire Broadcast Breaks Modular Isolation & Joint Addressing:**
1. Overriding channel `false` to `const s₁` (`s₁ ≠ s₀`) overwrites sibling receiver `true` on the
   shared bus (`s₁ ≠ s₀`), refuting `ModularWriteIsolated` and `ModularSurgicalQuotient`;
2. No mechanism family can produce a distinct pair `(a, b)` with `a ≠ b`, since both outputs are
   the same copied symbol.
Receivers with different fixed responses to one symbol are outside this model; the one-step
alphabet they need is bounded by `broadcastJointAlphabetExplosion`. -/
theorem broadcastReuseBreaksModularIsolation {Sym : Type u} (s₀ s₁ : Sym) (hNe : s₁ ≠ s₀) :
    let M := broadcastModularSystem Sym
    let sys : Bool → Sym → Sym := fun _ _ => s₀
    let scope : Bool → Bool → Prop := fun i j => i = j
    let I : Bool → (Sym → Sym) → Prop := fun i m' => i = false ∧ m' = fun _ => s₁
    ¬ ModularWriteIsolated M sys scope I ∧
    ¬ ModularSurgicalQuotient (fun s => s) M sys scope I ∧
    (∀ (sys' : Bool → Sym → Sym) (s : Sym × Sym) (a b : Sym),
      a ≠ b → M.stepOf sys' s ≠ (a, b)) := by
  intro M sys scope I
  have hNotIso : ¬ ModularWriteIsolated M sys scope I := by
    intro ⟨_, hIso⟩
    exact hNe (hIso false (fun _ => s₁) true (s₀, s₀) ⟨rfl, rfl⟩ (fun h => Bool.noConfusion h))
  have hNoDiff : ∀ (sys' : Bool → Sym → Sym) (s : Sym × Sym) (a b : Sym),
      a ≠ b → M.stepOf sys' s ≠ (a, b) := by
    intro sys' s a b hAB hEq
    exact hAB ((congrArg Prod.fst hEq).symm.trans (congrArg Prod.snd hEq))
  exact ⟨hNotIso, fun ⟨_, hIso⟩ => hNotIso hIso, hNoDiff⟩

/-- **Broadcast Joint Alphabet Explosion:** distinguishing all `2^n` joint binary commands on a
single broadcast wire forces `natPow 2 n ≤ alpha.length`. -/
theorem broadcastJointAlphabetExplosion {Sym : Type u} (n : Nat)
    (alpha : List Sym) (enc : List Bool → Sym) (dec : Sym → List Bool)
    (hCover : ∀ cmd, cmd ∈ allBoolLists n → enc cmd ∈ alpha)
    (hDecode : ∀ cmd, cmd ∈ allBoolLists n → dec (enc cmd) = cmd) :
    natPow 2 n ≤ alpha.length := by
  have hLe : (allBoolLists n).length ≤ alpha.length :=
    lengthLeOfMatched (S := fun cmd s => enc cmd = s) (distinctAllBoolLists n)
      (fun cmd hCmd => ⟨enc cmd, hCover cmd hCmd, rfl⟩)
      (fun c₁ c₂ _ h₁ h₂ hE₁ hE₂ =>
        (hDecode c₁ h₁).symm.trans ((congrArg dec (hE₁.trans hE₂.symm)).trans (hDecode c₂ h₂)))
  exact Eq.subst (motive := fun k => k ≤ alpha.length) (allBoolListsLength n) hLe

/-- Disjoint point-to-point pair graph: each channel `i` has only the single edge `(i, false) → (i, true)`. -/
def isolatedPairsGraph (Idx : Type u) : WriteGraph (Idx × Bool) where
  edge u v := u.1 = v.1 ∧ u.2 = false ∧ v.2 = true

/-- Exact `AirGapCut` isolating channel `i`'s receiver `(i, true)` from every other channel `j ≠ i`. -/
def isolatedPairsAirGapCut {Idx : Type u} (i : Idx) :
    AirGapCut (isolatedPairsGraph Idx) (fun u => u.1 ≠ i) (i, true) where
  shielded u := u.1 = i
  anchorIn := rfl
  policyDisjoint _ hNe hEq := hNe hEq
  backwardClosed _ hV _ hEdge := hEdge.1.trans hV

/-- Strictly local point-to-point modular system over `Fin n`: each channel `i`'s mechanism
reads **only** `s i` (zero hidden cross-channel coupling). -/
def localIsolatedSystem (n : Nat) (Sym : Type v) :
    ModularSystem (Fin n → Sym) (Fin n) (fun _ => Sym) (Sym → Sym) where
  channel i s := s i
  mech _ x := x
  stepOf sys s i := sys i (s i)
  override sys i m' j := if j.val = i.val then m' else sys j
  overrideEq _ _ _ := itePos' rfl
  overrideNe _ i _ j hNe := iteNeg' (fun hVal => hNe (finEqOfValEq hVal))

/-- Multi-step write isolation for `localIsolatedSystem`: overriding channel `i` leaves every
other channel `j ≠ i` identical across **every** iteration count `t : Nat`. -/
theorem localIsolatedMultiStepIsolated (n : Nat) {Sym : Type v}
    (sys : Fin n → Sym → Sym) (i : Fin n) (m' : Sym → Sym) (j : Fin n) (hNe : j ≠ i) (s : Fin n → Sym) :
    ∀ t : Nat,
      iterStep (doStep (localIsolatedSystem n Sym) sys i m') t s j =
      iterStep (passiveStep (localIsolatedSystem n Sym) sys) t s j
  | 0 => rfl
  | t + 1 => by
    have hIH := localIsolatedMultiStepIsolated n sys i m' j hNe s t
    have hNeVal : j.val ≠ i.val := fun hV => hNe (finEqOfValEq hV)
    show (if j.val = i.val then m' else sys j)
          (iterStep (doStep (localIsolatedSystem n Sym) sys i m') t s j) =
        sys j (iterStep (passiveStep (localIsolatedSystem n Sym) sys) t s j)
    rw [iteNeg' hNeVal, hIH]

/-- Point-to-point per-wire binary encoding of a length-`n` Boolean word onto `Fin n` wires. -/
def wireVecOfList (n : Nat) (w : List Bool) : Fin n → Bool :=
  fun i => boolAt w i.val

/-- **Spatial Write-Isolation Reuses a Constant 2-Symbol Alphabet (Connected to `Fin n`):**
On `n` isolated binary channels (`Fin n`):
1. Every channel `i : Fin n` admits an `AirGapCut` on `isolatedPairsGraph (Fin n)` (and adding
   an inter-channel edge between two shielded receivers preserves the outer cut via
   `addEdgeBetweenShieldsPreservesCut`);
2. `localIsolatedSystem n Bool` satisfies **multi-step** write isolation across all `t : Nat`,
   1-step `ModularWriteIsolated`, and `ModularSurgicalQuotient` (`CausalScope i j := i = j`);
3. Sending each wire only a symbol from the constant 2-symbol alphabet `[false, true]` through
   `localIsolatedSystem n Bool` realizes **all** `natPow 2 n` pointwise-distinct joint policies
   (`allBoolLists n` mapped via `wireVecOfList n`, `DistinctUnder PolicyEq`) in 1 step from ANY
   initial state `s : Fin n → Bool`, by taking wire `i`'s mechanism to be the constant `w i`.
Clause 3 encodes and decodes nothing. `n` binary wires and one `2^n`-ary wire carry the same `n`
bits per use: the alphabet per wire shrinks because there are `n` wires. The graph clauses (1) and
the dynamics clauses (2) concern different objects and are only conjoined. -/
theorem spatialIsolationReusesTinyAlphabet (n : Nat)
    (sys : Fin n → Bool → Bool) (I : Fin n → (Bool → Bool) → Prop) :
    let M := localIsolatedSystem n Bool
    (∀ i : Fin n, Nonempty (AirGapCut (isolatedPairsGraph (Fin n)) (fun u => u.1 ≠ i) (i, true))) ∧
    (∀ i j : Fin n,
      Nonempty (AirGapCut
        (addEdge (isolatedPairsGraph (Fin n)) (i, true) (j, true))
        (fun u => u.1 ≠ i ∧ u.1 ≠ j) (j, true))) ∧
    ModularWriteIsolated M sys (fun i j => i = j) I ∧
    ModularSurgicalQuotient (fun s => s) M sys (fun i j => i = j) I ∧
    (∀ (i j : Fin n) (m' : Bool → Bool) (s : Fin n → Bool) (t : Nat),
      j ≠ i → iterStep (doStep M sys i m') t s j = iterStep (passiveStep M sys) t s j) ∧
    (([false, true] : List Bool).length = 2 ∧
      ((allBoolLists n).map (wireVecOfList n)).length = natPow 2 n ∧
      DistinctUnder PolicyEq ((allBoolLists n).map (wireVecOfList n)) ∧
      (∀ w, w ∈ allBoolLists n →
        (∀ i : Fin n, wireVecOfList n w i ∈ ([false, true] : List Bool)) ∧
        (∀ s : Fin n → Bool,
          PolicyEq (M.stepOf (fun i _ => wireVecOfList n w i) s) (wireVecOfList n w)))) := by
  intro M
  have hCut : ∀ i : Fin n,
      Nonempty (AirGapCut (isolatedPairsGraph (Fin n)) (fun u => u.1 ≠ i) (i, true)) :=
    fun i => ⟨isolatedPairsAirGapCut i⟩
  have hCrossShield : ∀ i j : Fin n,
      Nonempty (AirGapCut
        (addEdge (isolatedPairsGraph (Fin n)) (i, true) (j, true))
        (fun u => u.1 ≠ i ∧ u.1 ≠ j) (j, true)) := by
    intro i j
    let cI : AirGapCut (isolatedPairsGraph (Fin n)) (fun u => u.1 ≠ i ∧ u.1 ≠ j) (i, true) :=
      { shielded := fun u => u.1 = i
        anchorIn := rfl
        policyDisjoint := fun _ hNe hEq => hNe.1 hEq
        backwardClosed := fun _ hV _ hEdge => hEdge.1.trans hV }
    let cJ : AirGapCut (isolatedPairsGraph (Fin n)) (fun u => u.1 ≠ i ∧ u.1 ≠ j) (j, true) :=
      { shielded := fun u => u.1 = j
        anchorIn := rfl
        policyDisjoint := fun _ hNe hEq => hNe.2 hEq
        backwardClosed := fun _ hV _ hEdge => hEdge.1.trans hV }
    exact ⟨addEdgeBetweenShieldsPreservesCut cI cJ rfl rfl⟩
  have hIso : ModularWriteIsolated M sys (fun i j => i = j) I :=
    ⟨fun _ => rfl, fun i m' j s _ hNe => by
      have hNeVal : j.val ≠ i.val := fun hV => hNe (finEqOfValEq hV.symm)
      show (if j.val = i.val then m' else sys j) (s j) = sys j (s j)
      rw [iteNeg' hNeVal]⟩
  have hQuot : ModularSurgicalQuotient (fun s => s) M sys (fun i j => i = j) I :=
    ⟨⟨fun s i m' => doStep M sys i m' s, fun _ _ _ _ => rfl⟩, hIso⟩
  have hMulti : ∀ (i j : Fin n) (m' : Bool → Bool) (s : Fin n → Bool) (t : Nat),
      j ≠ i → iterStep (doStep M sys i m') t s j = iterStep (passiveStep M sys) t s j :=
    fun i j m' s t hNe => localIsolatedMultiStepIsolated n sys i m' j hNe s t
  have hDistPol : DistinctUnder PolicyEq ((allBoolLists n).map (wireVecOfList n)) := by
    have aux : ∀ (ls : List (List Bool)),
        (∀ w, w ∈ ls → w.length = n) → Distinct ls →
        DistinctUnder PolicyEq (ls.map (wireVecOfList n)) := by
      intro ls hLens hD
      induction ls with
      | nil => exact trivial
      | cons w ws ih =>
        refine ⟨fun p hp hEq => ?_, ih (fun u hu => hLens u (List.Mem.tail _ hu)) hD.2⟩
        match memMapIff.mp hp with
        | ⟨u, hu, hPU⟩ =>
          have hWU : w = u :=
            eqOfBoolAtEq (hLens w (List.Mem.head _)) (hLens u (List.Mem.tail _ hu))
              (fun i => (hEq i).trans (congrArg (fun f : Fin n → Bool => f i) hPU.symm))
          exact hD.1 (Eq.subst (motive := (· ∈ ws)) hWU.symm hu)
    exact aux (allBoolLists n) (fun _ hw => allBoolListsLenEq hw) (distinctAllBoolLists n)
  have hSymIn : ∀ (w : List Bool) (i : Fin n), wireVecOfList n w i ∈ ([false, true] : List Bool) :=
    fun w i => by
      cases wireVecOfList n w i with
      | false => exact List.Mem.head _
      | true => exact List.Mem.tail _ (List.Mem.head _)
  exact ⟨hCut, hCrossShield, hIso, hQuot, hMulti,
    ⟨rfl, (lengthMap _ _).trans (allBoolListsLength n), hDistPol,
     fun w _ => ⟨fun i => hSymIn w i, fun _ _ => rfl⟩⟩⟩

/-! ## 5. Non-Monotonic Viable Frontier & Sharp Negative Countermodels -/

/-- Declared parameters of one architecture. `latency`, `upkeep` and `leakCost` are inputs, not
derived from a mechanism; `alphabetCard` and `wireCount` are labels that no result below uses. -/
structure CommArch where
  alphabetCard : Nat
  wireCount : Nat
  latency : Nat
  upkeep : Nat
  leakCost : Nat

/-- Concrete operating environment parameters. -/
structure CommEnv where
  income : Nat
  floor : Nat
  deadline : Nat

/-- One step of resource-reserve dynamics under environment `env` and architecture `arch`. -/
def reserveStep (env : CommEnv) (arch : CommArch) (r : Nat) : Nat :=
  (r + env.income) - (arch.upkeep + arch.leakCost)

/-- Autonomous deterministic reserve process induced by `reserveStep`. -/
def reserveProc (env : CommEnv) (arch : CommArch) : Process Nat Unit :=
  detProcess (reserveStep env arch)

private theorem reserveStepIterDeficit (env : CommEnv) (arch : CommArch) (deficit : Nat)
    (hDef : arch.upkeep + arch.leakCost = env.income + deficit) (r₀ : Nat) :
    ∀ n : Nat, iterStep (reserveStep env arch) n r₀ = r₀ - n * deficit
  | 0 => by
    change r₀ = r₀ - 0 * deficit
    rw [Nat.zero_mul, Nat.sub_zero]
  | n + 1 => by
    change ((iterStep (reserveStep env arch) n r₀ + env.income) - (arch.upkeep + arch.leakCost)) =
      r₀ - (n + 1) * deficit
    rw [reserveStepIterDeficit env arch deficit hDef r₀ n, hDef]
    have hAssoc : env.income + deficit = deficit + env.income := Nat.add_comm env.income deficit
    rw [hAssoc]
    have hCancel : (r₀ - n * deficit + env.income) - (deficit + env.income) =
        (r₀ - n * deficit) - deficit :=
      natAddSubAddRight (r₀ - n * deficit) deficit env.income
    rw [hCancel, subSub, ← Nat.succ_mul n deficit]

private theorem reserveStepSurvives (env : CommEnv) (arch : CommArch)
    (hBal : arch.upkeep + arch.leakCost ≤ env.income) {r₀ : Nat} (hInit : env.floor ≤ r₀) :
    ViabilityKernel (reserveProc env arch) (fun r => env.floor ≤ r) r₀ := by
  let cert : ViabilityCert (reserveProc env arch) (fun r => env.floor ≤ r) (fun r => env.floor ≤ r) :=
    { within := fun _ h => h
      closed := fun r _ r' hStep hR => by
        have hEq : r' = (r + env.income) - (arch.upkeep + arch.leakCost) := hStep
        have hStay : r ≤ (r + env.income) - (arch.upkeep + arch.leakCost) :=
          leSubOfAddLe (Eq.subst (motive := fun z => z ≤ r + env.income)
            (Nat.add_comm r (arch.upkeep + arch.leakCost)) (Nat.add_le_add_left hBal r))
        exact Eq.subst (motive := fun z => env.floor ≤ z) hEq.symm (Nat.le_trans hR hStay) }
  exact cert.kernel hInit

/-- Joint architecture liveness: resource viability (`ViabilityKernel`) **and** meeting
`env.deadline` (`t0 + arch.latency < env.deadline`). -/
def archLive (t0 r₀ : Nat) (env : CommEnv) (arch : CommArch) : Prop :=
  ViabilityKernel (reserveProc env arch) (fun r => env.floor ≤ r) r₀ ∧
  t0 + arch.latency < env.deadline

/-- **A balanced, on-time architecture lives where a late or losing one does not
(`balancedOnTimeOutlives`).** This compares two architectures in one environment. It defines no
frontier and proves no inclusion; `crossedFrontierConcreteWitness` shows that each of two
architectures can live where the other dies.
1. When `arch₂` balances income (`upkeep + leakCost ≤ income`), starts at `floor ≤ r₀`, and
   arrives before `env.deadline`, it satisfies joint liveness `archLive` and `Rec (t0 + arch₂.latency)`;
2. If `arch₁` either misses `env.deadline` OR runs a positive reserve deficit
   (`income < upkeep + leakCost`), then `¬ archLive t0 r₀ env arch₁` (failing either `Rec` or
   `ViabilityKernel` in finite steps);
3. Across any two crossed environments (`envLean`, `envComplex`) for joint liveness `archLive`,
   `totalRefutesCrossedRelations` rules out any total relation that preserves `archLive` in every
   environment at once (an ordering fixed to one environment is not ruled out).
   (See `crossedFrontierConcreteWitness` below for a concrete non-vacuous witness!) -/
theorem balancedOnTimeOutlives {Rec : Nat → Prop} (hAnti : AntitoneNat Rec)
    {env : CommEnv} {arch₁ arch₂ : CommArch} {t0 r₀ : Nat}
    (cut : CutAt Rec env.deadline) (hPosFloor : 0 < env.floor) (hInit : env.floor ≤ r₀)
    (hBal₂ : arch₂.upkeep + arch₂.leakCost ≤ env.income)
    (hTime₂ : t0 + arch₂.latency < env.deadline)
    (hFail₁ : env.deadline ≤ t0 + arch₁.latency ∨ env.income < arch₁.upkeep + arch₁.leakCost) :
    (archLive t0 r₀ env arch₂ ∧ Rec (t0 + arch₂.latency)) ∧
    (¬ archLive t0 r₀ env arch₁) ∧
    (¬ Rec (t0 + arch₁.latency) ∨
      ¬ ViabilityKernel (reserveProc env arch₁) (fun r => env.floor ≤ r) r₀) ∧
    (∀ (envLean envComplex : CommEnv) (le : CommArch → CommArch → Prop),
      (∀ x y, le x y → ∀ e, archLive t0 r₀ e x → archLive t0 r₀ e y) →
      (∀ x y, le x y ∨ le y x) →
      archLive t0 r₀ envLean arch₁ →
      ¬ archLive t0 r₀ envLean arch₂ →
      archLive t0 r₀ envComplex arch₂ →
      ¬ archLive t0 r₀ envComplex arch₁ →
      False) := by
  have hViab₂ := reserveStepSurvives env arch₂ hBal₂ hInit
  have hRec₂ := (cut.iffLt hAnti).mpr hTime₂
  have hArch₁Out : ¬ Rec (t0 + arch₁.latency) ∨
      ¬ ViabilityKernel (reserveProc env arch₁) (fun r => env.floor ≤ r) r₀ := by
    cases hFail₁ with
    | inl hLate => exact Or.inl (cut.lateTurnFails hAnti hLate)
    | inr hDeficitLt =>
      right
      intro hViab₁
      let deficit := (arch₁.upkeep + arch₁.leakCost) - env.income
      have hDefPos : 0 < deficit := subPosOfLt hDeficitLt
      have hDefEq : arch₁.upkeep + arch₁.leakCost = env.income + deficit :=
        (addSubOfLe (Nat.le_of_lt hDeficitLt)).symm
      let n := (r₀ - env.floor) + 1
      have hDrainGt : r₀ - env.floor < n * deficit := by
        have hGe : n ≤ n * deficit :=
          Nat.le_trans (Nat.le_of_eq (Nat.mul_one n).symm) (Nat.mul_le_mul_left n hDefPos)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (r₀ - env.floor)) hGe
      have hBreach : r₀ - n * deficit < env.floor :=
        lateMarginBreach hPosFloor hInit hDrainGt
      have hReach := iterStepDetReach (reserveStep env arch₁) r₀ n
      have hKept := hViab₁ _ hReach
      rw [reserveStepIterDeficit env arch₁ deficit hDefEq r₀ n] at hKept
      exact Nat.not_lt_of_ge hKept hBreach
  have hNotLive₁ : ¬ archLive t0 r₀ env arch₁ := by
    intro ⟨hV, hT⟩
    cases hArch₁Out with
    | inl hNoR => exact hNoR ((cut.iffLt hAnti).mpr hT)
    | inr hNoV => exact hNoV hV
  have hNoTotal : ∀ (envLean envComplex : CommEnv) (le : CommArch → CommArch → Prop),
      (∀ x y, le x y → ∀ e, archLive t0 r₀ e x → archLive t0 r₀ e y) →
      (∀ x y, le x y ∨ le y x) →
      archLive t0 r₀ envLean arch₁ →
      ¬ archLive t0 r₀ envLean arch₂ →
      archLive t0 r₀ envComplex arch₂ →
      ¬ archLive t0 r₀ envComplex arch₁ →
      False := fun envLean envComplex le hSafe hTot hLA hLB hCB hCA =>
    totalRefutesCrossedRelations (archLive t0 r₀) le hTot hLA hLB hCB hCA hSafe
  exact ⟨⟨⟨hViab₂, hTime₂⟩, hRec₂⟩, hNotLive₁, hArch₁Out, hNoTotal⟩

/-- **Non-Vacuous Crossed-Frontier Witness (`crossedFrontierConcreteWitness`):**
With `archBroadcast = (upkeep 1, latency 10)` and `archWired = (upkeep 5, latency 1)`,
in `envLean = (income 2, floor 1, deadline 20)` broadcast lives and wired starves;
in `envComplex = (income 6, floor 1, deadline 5)` wired lives and broadcast misses the deadline.
Hence **no** total relation on `CommArch` preserves `archLive 0 2` across all environments. -/
theorem crossedFrontierConcreteWitness :
    let archBroadcast : CommArch := ⟨2, 0, 10, 1, 0⟩
    let archWired     : CommArch := ⟨2, 4, 1,  5, 0⟩
    let envLean       : CommEnv  := ⟨2, 1, 20⟩
    let envComplex    : CommEnv  := ⟨6, 1, 5⟩
    archLive 0 2 envLean archBroadcast ∧
    ¬ archLive 0 2 envLean archWired ∧
    archLive 0 2 envComplex archWired ∧
    ¬ archLive 0 2 envComplex archBroadcast ∧
    ¬ ∃ le : CommArch → CommArch → Prop,
      (∀ x y, le x y ∨ le y x) ∧
      (∀ x y, le x y → ∀ e, archLive 0 2 e x → archLive 0 2 e y) := by
  intro archBroadcast archWired envLean envComplex
  have hL1 : archLive 0 2 envLean archBroadcast :=
    ⟨reserveStepSurvives envLean archBroadcast (Nat.succ_le_succ (Nat.zero_le 1))
        (Nat.succ_le_succ (Nat.zero_le 1)),
     by change 10 < 20; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ 9)⟩
  have hNotL2 : ¬ archLive 0 2 envLean archWired := by
    rintro ⟨hViab, _⟩
    have hReach := iterStepDetReach (reserveStep envLean archWired) 2 1
    have hKept := hViab _ hReach
    exact Nat.not_lt_of_ge hKept (Nat.zero_lt_succ 0)
  have hC2 : archLive 0 2 envComplex archWired :=
    ⟨reserveStepSurvives envComplex archWired (Nat.le_succ 5)
        (Nat.succ_le_succ (Nat.zero_le 1)),
     by change 1 < 5; exact Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
  have hNotC1 : ¬ archLive 0 2 envComplex archBroadcast := by
    rintro ⟨_, hTime⟩
    have hGe : 5 ≤ 10 := Nat.le_add_right 5 5
    exact Nat.not_lt_of_ge hGe hTime
  have hNoTotal : ¬ ∃ le : CommArch → CommArch → Prop,
      (∀ x y, le x y ∨ le y x) ∧
      (∀ x y, le x y → ∀ e, archLive 0 2 e x → archLive 0 2 e y) :=
    fun ⟨le, hTot, hSafe⟩ =>
      totalRefutesCrossedRelations (archLive 0 2) le hTot hL1 hNotL2 hC2 hNotC1 hSafe
  exact ⟨hL1, hNotL2, hC2, hNotC1, hNoTotal⟩

/-- **Negative Countermodel 1 — `wiringUpkeepStarvesLeanNiche`:**
In a lean niche where `income < cWire * d`, wired architecture `arch₂` (paying `cWire * d`
upkeep + leak) drops strictly below `floor` in ANY step count `n` with
`r₀ - floor < n * (cWire * d - income)`, failing `ViabilityKernel`, while low-upkeep broadcast
`arch₁` (`upkeep + leakCost ≤ income`) survives indefinitely. -/
theorem wiringUpkeepStarvesLeanNiche {env : CommEnv} {arch₁ arch₂ : CommArch}
    {cWire d r₀ : Nat}
    (hPosFloor : 0 < env.floor) (hInit : env.floor ≤ r₀)
    (hCost₂ : arch₂.upkeep + arch₂.leakCost = cWire * d)
    (hStarve : env.income < cWire * d)
    (hBal₁ : arch₁.upkeep + arch₁.leakCost ≤ env.income) :
    ViabilityKernel (reserveProc env arch₁) (fun r => env.floor ≤ r) r₀ ∧
    (∀ n : Nat, r₀ - env.floor < n * (cWire * d - env.income) →
      iterStep (reserveStep env arch₂) n r₀ < env.floor) ∧
    ¬ ViabilityKernel (reserveProc env arch₂) (fun r => env.floor ≤ r) r₀ := by
  let deficit := cWire * d - env.income
  have hDefPos : 0 < deficit := subPosOfLt hStarve
  have hDefEq : arch₂.upkeep + arch₂.leakCost = env.income + deficit :=
    hCost₂.trans (addSubOfLe (Nat.le_of_lt hStarve)).symm
  have hDrop : ∀ n : Nat, r₀ - env.floor < n * deficit →
      iterStep (reserveStep env arch₂) n r₀ < env.floor := by
    intro n hGt
    rw [reserveStepIterDeficit env arch₂ deficit hDefEq r₀ n]
    exact lateMarginBreach hPosFloor hInit hGt
  have hNotViab₂ : ¬ ViabilityKernel (reserveProc env arch₂) (fun r => env.floor ≤ r) r₀ := by
    intro hViab
    let n := (r₀ - env.floor) + 1
    have hGt : r₀ - env.floor < n * deficit :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (r₀ - env.floor))
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one n).symm) (Nat.mul_le_mul_left n hDefPos))
    have hLt := hDrop n hGt
    have hKept := hViab _ (iterStepDetReach (reserveStep env arch₂) r₀ n)
    exact Nat.not_lt_of_ge hKept hLt
  exact ⟨reserveStepSurvives env arch₁ hBal₁ hInit, hDrop, hNotViab₂⟩

/-- Four-node diamond graph supporting two edge-disjoint paths `src → r₁ → dst` and `src → r₂ → dst`. -/
inductive TwoPathNode where
  | src | r1 | r2 | dst

/-- Edge-disjoint 2-path redundant write graph. -/
def redundantTwoPathGraph : WriteGraph TwoPathNode where
  edge u v :=
    (u = .src ∧ v = .r1) ∨ (u = .r1 ∧ v = .dst) ∨
    (u = .src ∧ v = .r2) ∨ (u = .r2 ∧ v = .dst)

/-- **Negative Countermodel 2 — `specializedWireSeveringWall`:**
1. Deleting the sole edge `(i, false) → (i, true)` in `isolatedPairsGraph Idx` severs reachability;
   for **any** causally faithful readout `read : WriteGraph (Idx × Bool) → Bool → Out` (whose
   output cannot depend on input `s` when `¬ WriteReach G (i, false) (i, true)`, which is assumed as
   `hNoLink` and used only at the severed graph), severing the edge **derives** `FiberSplit` and `Response.conflict` on the binary identity task;
2. By contrast, `redundantTwoPathGraph` preserves `WriteReach` from `.src` to `.dst` under
   deleting ANY single edge `(u, v)`;
3. If repair takes `repairTime` with `N ≤ t0 + repairTime`, `CutAt.lateTurnFails` rules out
   timely recovery. -/
theorem specializedWireSeveringWall {Idx : Type u} {Out : Type v} (i : Idx)
    (read : WriteGraph (Idx × Bool) → Bool → Out)
    (hNoLink : ∀ G, ¬ WriteReach G (i, false) (i, true) → ∀ s₁ s₂, read G s₁ = read G s₂)
    {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N t0 repairTime : Nat}
    (cut : CutAt Rec N) (hLate : N ≤ t0 + repairTime) :
    let G' := delEdge (isolatedPairsGraph Idx) (i, false) (i, true)
    (¬ WriteReach G' (i, false) (i, true)) ∧
    FiberSplit (read G') (fun b => b = true) ∧
    (¬ Response.Shared (fun _ => True) (read G') (fun b a => a = b)) ∧
    (∀ u v : TwoPathNode, WriteReach (delEdge redundantTwoPathGraph u v) .src .dst) ∧
    ¬ Rec (t0 + repairTime) := by
  intro G'
  have hSevered : ¬ WriteReach G' (i, false) (i, true) := by
    intro hReach
    cases hReach with
    | one hE => exact hE.2 ⟨rfl, rfl⟩
    | more hE _ =>
      rcases hE with ⟨⟨hEq1, _, hV⟩, hNot⟩
      exact hNot ⟨prodExt rfl rfl, prodExt hEq1.symm hV⟩
  have hIndist : read G' true = read G' false := hNoLink G' hSevered true false
  have hSplit : FiberSplit (read G') (fun b => b = true) :=
    ⟨true, false, hIndist, rfl, fun h => Bool.noConfusion h⟩
  have hConf : ¬ Response.Shared (fun _ => True) (read G') (fun b a => a = b) :=
    Response.conflict trivial trivial hIndist (fun _ h1 h2 => by
      have : true = false := h1.symm.trans h2
      exact Bool.noConfusion this)
  have hRedundant : ∀ u v : TwoPathNode,
      WriteReach (delEdge redundantTwoPathGraph u v) .src .dst := by
    intro u v
    let useP1 : (¬ (.src = u ∧ .r1 = v)) → (¬ (.r1 = u ∧ .dst = v)) →
        WriteReach (delEdge redundantTwoPathGraph u v) .src .dst :=
      fun h1 h2 =>
        WriteReach.more ⟨Or.inl ⟨rfl, rfl⟩, h1⟩ (WriteReach.one ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), h2⟩)
    let useP2 : (¬ (.src = u ∧ .r2 = v)) → (¬ (.r2 = u ∧ .dst = v)) →
        WriteReach (delEdge redundantTwoPathGraph u v) .src .dst :=
      fun h1 h2 =>
        WriteReach.more ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h1⟩
          (WriteReach.one ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), h2⟩)
    cases u <;> cases v
    · exact useP1 (fun h => nomatch h.2) (fun h => nomatch h.1)
    · exact useP2 (fun h => nomatch h.2) (fun h => nomatch h.1)
    · exact useP1 (fun h => nomatch h.2) (fun h => nomatch h.1)
    · exact useP1 (fun h => nomatch h.2) (fun h => nomatch h.1)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.2)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.2)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.2)
    · exact useP2 (fun h => nomatch h.1) (fun h => nomatch h.1)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.2)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.2)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.1)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.1)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.2)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.2)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.1)
    · exact useP1 (fun h => nomatch h.1) (fun h => nomatch h.1)
  exact ⟨hSevered, hSplit, hConf, hRedundant, cut.lateTurnFails hAnti hLate⟩

end Dao.Core.Communication.SignalDecoderDuality
