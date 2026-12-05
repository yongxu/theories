import Becoming.UnifiedDrawdown
import Becoming.AdaptiveLoops
import Becoming.LegacyPrelude

/-!
# Unified Drawdown — `AdaptiveLoops` & `FreeEnergyGuarantees` Bridges (`Becoming.UnifiedDrawdownBridges`)

Upward bridge joining `Becoming.UnifiedDrawdown` onto `Becoming.AdaptiveLoops` and
`Becoming.FreeEnergyGuarantees`:

* `Flow.held_excess_ends_within`, `sumDraws_eq_total`, `localError`,
  `parametric_local_accounts_depletion`, `heldPair_as_parametric_instance`;
* `pooled_restraint_restores_viability`, `restraint_adapter_restores_viability`;
* `SpineHooks.JointDepletionBridge`.

Separated from `Becoming.UnifiedDrawdown` so the core pre-overdraw, temporal-aliasing, and
`OpenCompositionBridge` theory compiles without pulling in `AdaptiveLoops` or
`FreeEnergyGuarantees` (while `Becoming.UnifiedDrawdown` retains `SetPointOptimum` for its
`HeldPair` witness). Opens `namespace Becoming.UnifiedDrawdown` so every fully qualified
declaration name is preserved. All declarations compile with `0` axioms.

Explanatory Compression Wave 3, 27 November 2026.
-/

namespace Becoming

open Generative

namespace Flow

theorem held_excess_ends_within {F C : Type} [DecidableEq F] {L : Flow F C} {W : Web F C}
    {c : C} {m T n k d : Nat} {g : F} (dPos : 0 < d)
    {holders : F → Bool} {fam : F → List C} {lose : Nat → F → Nat}
    (balancesC : ∀ j, j < n + k → L.BalancesOn W [c] (T + j))
    (balancesFam : ∀ j, j < n → ∀ h, h ∈ L.present (T + j) → holders h = true →
      L.BalancesOn W (fam h) (T + j))
    (gated : ∀ j f, j < n + k → f ∈ L.present (T + j) → 0 < L.give (T + j) f c →
      W.requires (T + j) f c ∧ m ≤ W.need (T + j) f c)
    (givers : ∀ j, j < n + k → L.GiversSupported W (T + j) c)
    (distinct : ∀ j, j < n → Distinct (L.present (T + j)))
    (alone : ∀ j, j < n → ∀ h, h ∈ L.present (T + j) → holders h = true →
      ∀ q, q ∈ L.present (T + j) → ¬ q = h → ∀ x, x ∈ fam h →
        L.take (T + j) q x = 0 ∧ L.give (T + j) q x = 0)
    (held : ∀ j, j < n → ∀ h, h ∈ L.present (T + j) → holders h = true →
      W.stock (fam h) (T + j + 1) = W.stock (fam h) (T + j))
    (loses : ∀ j, j < n → ∀ h, h ∈ L.present (T + j) → holders h = true →
      lose (T + j) h + total (fam h) (L.give (T + j) h) + L.give (T + j) h c ≤
        total (fam h) (L.take (T + j) h) + L.take (T + j) h c)
    (exceeds : ∀ j, j < n → L.restGiven holders (T + j) c + d ≤
      total (L.present (T + j)) fun h => bif holders h then lose (T + j) h else 0)
    (start : W.level T c < n * d + m)
    (dependent : W.active (T + n + k) g → W.Supported (T + n + k) g)
    (req : W.requires (T + n + k) g c) (needGe : m ≤ W.need (T + n + k) g c)
    {obs : F → C → Prop}
    (listed : ∀ h x, holders h = true → W.CoupledInto obs h x → x ∈ fam h)
    (apart : ∀ h, holders h = true → ¬ c ∈ fam h) :
    ¬ W.active (T + n + k) g ∧
      W.level (T + n) c < m ∧
      (∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ n → W.level (T + j₂) c + (j₂ - j₁) * d ≤ W.level (T + j₁) c) ∧
      (∀ j₁ j₂, j₁ < j₂ → j₂ ≤ n → W.level (T + j₂) c < W.level (T + j₁) c) ∧
      ∀ h, holders h = true → ¬ W.CoupledInto obs h c := by
  have deficitStep : ∀ j, j < n → L.replenishment [c] (T + j) + d ≤ L.uptake [c] (T + j) := by
    intro j below
    have draws : ∀ h, h ∈ L.present (T + j) →
        (bif holders h then lose (T + j) h + L.give (T + j) h c else 0) ≤
          (bif holders h then L.take (T + j) h c else 0) := fun h mem => by
      cases holds : holders h
      · exact Nat.le_refl 0
      · exact held_draws (balancesFam j below h mem holds) (distinct j below) mem
          (alone j below h mem holds) (held j below h mem holds) (loses j below h mem holds)
    have split : (total (L.present (T + j)) fun h =>
        bif holders h then lose (T + j) h + L.give (T + j) h c else 0) =
        (total (L.present (T + j)) fun h => bif holders h then lose (T + j) h else 0) +
          total (L.present (T + j)) fun h => bif holders h then L.give (T + j) h c else 0 :=
      (total_congr (fun h => by cases holders h <;> rfl) _).trans (total_add _ _ _)
    have takenEq := total_split holders (fun h => L.take (T + j) h c) (L.present (T + j))
    have givenEq := total_split holders (fun h => L.give (T + j) h c) (L.present (T + j))
    have hGiven : L.given (T + j) c + d ≤ L.taken (T + j) c := by
      have step1 : L.given (T + j) c + d =
          L.restGiven holders (T + j) c +
            total (L.present (T + j)) (fun h => bif holders h then L.give (T + j) h c else 0) + d :=
        congrArg (· + d) givenEq
      have step2 : L.restGiven holders (T + j) c +
            total (L.present (T + j)) (fun h => bif holders h then L.give (T + j) h c else 0) + d =
          L.restGiven holders (T + j) c + d +
            total (L.present (T + j)) (fun h => bif holders h then L.give (T + j) h c else 0) :=
        Nat.add_right_comm _ _ _
      have step3 : L.restGiven holders (T + j) c + d +
            total (L.present (T + j)) (fun h => bif holders h then L.give (T + j) h c else 0) ≤
          (total (L.present (T + j)) fun h => bif holders h then lose (T + j) h else 0) +
            total (L.present (T + j)) (fun h => bif holders h then L.give (T + j) h c else 0) :=
        Nat.add_le_add_right (exceeds j below) _
      have step4 : (total (L.present (T + j)) fun h =>
            bif holders h then lose (T + j) h + L.give (T + j) h c else 0) ≤
          L.taken (T + j) c :=
        Nat.le_trans (total_le _ draws) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq takenEq.symm))
      exact Nat.le_trans (Nat.le_of_eq (step1.trans step2))
        (Nat.le_trans step3 (Nat.le_trans (Nat.le_of_eq split.symm) step4))
    show L.given (T + j) c + 0 + d ≤ L.taken (T + j) c + 0
    rw [Nat.add_zero, Nat.add_zero]
    exact hGiven
  have early : ∀ j, j < n → j < n + k := fun _ lt => Nat.lt_of_lt_of_le lt (Nat.le_add_right n k)
  have hBounded := deficit_bounded_within (fun j lt => balancesC j (early j lt)) deficitStep
  have hLow : W.level (T + n) c < m :=
    below_of_deficit_within (ds := [c]) (fun j lt => balancesC j (early j lt)) deficitStep start
  have hEnds : ¬ W.active (T + n + k) g :=
    family_deficit_ends_within balancesC
      (fun j f lt mem => gate_single (gated j f lt mem))
      (fun j lt => of_single (givers j lt))
      deficitStep start dependent (.head []) req needGe
  refine ⟨hEnds, hLow, ?_, ?_, fun h holds couples => apart h holds (listed h c holds couples)⟩
  · intro j₁ j₂ le12 le2n
    exact hBounded.2 j₁ j₂ le12 le2n
  · intro j₁ j₂ lt12 le2n
    have hDiffPos : 0 < j₂ - j₁ := SupportGated.sub_pos_of_lt lt12
    have hMulPos : 0 < (j₂ - j₁) * d := by
      have h1 : 1 * d ≤ (j₂ - j₁) * d := Nat.mul_le_mul_right d hDiffPos
      rw [Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le dPos h1
    have hBound := hBounded.2 j₁ j₂ (Nat.le_of_lt lt12) le2n
    have hLe : W.level (T + j₂) c + (j₂ - j₁) * d ≤ W.level (T + j₁) c := hBound
    exact Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hMulPos (W.level (T + j₂) c))
        (Nat.le_of_eq (Nat.add_zero _)))
      hLe

end Flow

namespace UnifiedDrawdown

def eraseOne {F : Type} [DecidableEq F] (x : F) : List F → List F
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseOne x ys

theorem mem_eraseOne_of_ne {F : Type} [DecidableEq F] {a x : F} (ne : a ≠ x) :
    ∀ {l : List F}, a ∈ l → a ∈ eraseOne x l
  | [], m => nomatch m
  | y :: ys, m => by
    show a ∈ (if y = x then ys else y :: eraseOne x ys)
    cases h : decEq y x with
    | isTrue same =>
      rw [if_pos same]
      cases m with
      | head => exact absurd same ne
      | tail _ m' => exact m'
    | isFalse other =>
      rw [if_neg other]
      cases m with
      | head => exact .head _
      | tail _ m' => exact .tail y (mem_eraseOne_of_ne ne m')

theorem total_eraseOne {F : Type} [DecidableEq F] (q : F → Nat) {x : F} :
    ∀ {l : List F}, x ∈ l → total (eraseOne x l) q + q x = total l q
  | [], m => nomatch m
  | y :: ys, m => by
    show total (if y = x then ys else y :: eraseOne x ys) q + q x = q y + total ys q
    cases h : decEq y x with
    | isTrue same =>
      rw [if_pos same, same, Nat.add_comm]
    | isFalse other =>
      rw [if_neg other]
      cases m with
      | head => exact absurd rfl other
      | tail _ m' =>
        have ih := total_eraseOne q m'
        show q y + total (eraseOne x ys) q + q x = q y + total ys q
        rw [Nat.add_assoc, ih]

theorem total_map_le {α F : Type} [DecidableEq F] :
    ∀ {agents : List α}, Distinct agents →
      ∀ {P : List F} {toF : α → F},
      (∀ i j, i ∈ agents → j ∈ agents → toF i = toF j → i = j) →
      (∀ i, i ∈ agents → toF i ∈ P) → (q : F → Nat) →
      total agents (fun i => q (toF i)) ≤ total P q
  | [], _, _, _, _, _, _ => Nat.zero_le _
  | a :: rest, ⟨fresh, dist⟩, P, toF, injOn, memP, q => by
    have memA : toF a ∈ P := memP a (.head rest)
    have memRest : ∀ i, i ∈ rest → toF i ∈ eraseOne (toF a) P := fun i mi =>
      have neq : toF i ≠ toF a := fun same =>
        fresh (injOn i a (.tail a mi) (.head rest) same ▸ mi)
      mem_eraseOne_of_ne neq (memP i (.tail a mi))
    have ih := total_map_le dist
      (fun i j mi mj => injOn i j (.tail a mi) (.tail a mj)) memRest q
    have hSplit : total (eraseOne (toF a) P) q + q (toF a) = total P q := total_eraseOne q memA
    show q (toF a) + total rest (fun i => q (toF i)) ≤ total P q
    rw [← hSplit, Nat.add_comm (q (toF a))]
    exact Nat.add_le_add_right ih (q (toF a))

theorem total_only_eq {α : Type} [DecidableEq α] {q : α → Nat} {a : α} {l : List α}
    (distinct : Distinct l) (mem : a ∈ l) (only : ∀ b, b ∈ l → ¬ b = a → q b = 0) :
    total l q = q a :=
  Nat.le_antisymm (Optimum.total_le_of_only distinct only) (le_total_of_mem mem)

def lookupBy {α F : Type} [DecidableEq F] (toF : α → F) (val : α → Nat) : List α → F → Nat
  | [], _ => 0
  | a :: rest, f => if toF a = f then val a else lookupBy toF val rest f

theorem lookupBy_eq_of_mem {α F : Type} [DecidableEq F] {toF : α → F} (val : α → Nat) :
    ∀ {agents : List α},
      (∀ i j, i ∈ agents → j ∈ agents → toF i = toF j → i = j) →
      ∀ {i : α}, i ∈ agents → lookupBy toF val agents (toF i) = val i
  | [], _, _, mi => nomatch mi
  | a :: rest, injOn, i, mi => by
    show (if toF a = toF i then val a else lookupBy toF val rest (toF i)) = val i
    cases h : decEq (toF a) (toF i) with
    | isTrue same =>
      rw [if_pos same]
      exact congrArg val (injOn a i (.head rest) mi same)
    | isFalse other =>
      rw [if_neg other]
      cases mi with
      | head => exact absurd rfl other
      | tail _ mi' =>
        exact lookupBy_eq_of_mem val (fun x y mx my => injOn x y (.tail a mx) (.tail a my)) mi'

def holdersOf {α F : Type} [DecidableEq F] (agents : List α) (toF : α → F) (f : F) : Bool :=
  agents.any (fun i => decide (toF i = f))

theorem holdersOf_true_iff {α F : Type} [DecidableEq F]
    {agents : List α} {toF : α → F} {f : F} :
    holdersOf agents toF f = true ↔ ∃ i, i ∈ agents ∧ toF i = f :=
  ListTests.any_true_iff.trans
    ⟨fun ⟨i, mi, hd⟩ => ⟨i, mi, of_decide_eq_true hd⟩,
     fun ⟨i, mi, eq⟩ => ⟨i, mi, decide_eq_true eq⟩⟩

theorem holdersOf_mem {α F : Type} [DecidableEq F]
    {agents : List α} {toF : α → F} {i : α} (mem : i ∈ agents) :
    holdersOf agents toF (toF i) = true :=
  holdersOf_true_iff.mpr ⟨i, mem, rfl⟩

theorem sumDraws_eq_total {α : Type} (agents : List α) (f : α → Nat) :
    AdaptiveLoops.sumDraws agents (fun i _ => f i) () = total agents f := by
  induction agents with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ + ·) ih


/-- Local predictive discrepancy between a chooser's prediction and the next local view. -/
def localError (ch : FreeEnergyGuarantees.RiskAndNeeds.Chooser Nat)
    (view draw : Nat → Nat) (t : Nat) : Nat :=
  gap (ch.predict (view t) (draw t)) (view (t + 1))

/-- **Part A1 (`parametric_local_accounts_depletion`).**
For an arbitrary finite list of distinct agents `agents` holding private stores `fam i` away from a
shared substrate `cSub`:
- **Derives** (without assuming `storeEq`) local store transition conservation `storeEq`, exact
  draw equality `L.take t (toF i) cSub = lose i`, identically zero local prediction error
  `localError = 0`, and zero choice risk `risk = 0` from local exchange conservation `exchangeEq`,
  `BalancesOn (fam i)`, `alone`, `held`, `prefEq`, and `menuMem`.
- **Proves** individual headroom `L.WithinOwn` alongside joint overdraw `¬ L.WithinJoint`,
  uncoupled substrate blindness (`¬ W.CoupledInto obs (toF i) cSub` and `AlikeThroughAll`
  indistinguishability against safe counterfactuals agreeing on `fam i`), monotonic substrate
  drain at rate `d`, `W.level n cSub < m`, and finite-horizon collapse `¬ W.active (n + k) g`. -/
theorem parametric_local_accounts_depletion {α F C : Type} [DecidableEq F]
    {L : Flow F C} {W : Web F C} {obs : F → C → Prop}
    {agents : List α} (distinctA : Distinct agents)
    (toF : α → F) (injOn : ∀ i j, i ∈ agents → j ∈ agents → toF i = toF j → i = j)
    (fam : α → List C) (cSub : C) (lose : α → Nat)
    (model : (i : α) → FreeEnergyGuarantees.RiskAndNeeds.Chooser Nat)
    {n k m d : Nat} {g : F} (dPos : 0 < d)
    (present : ∀ t, t < n → ∀ i, i ∈ agents → toF i ∈ L.present t)
    (distinctP : ∀ t, t < n → Distinct (L.present t))
    (balancesC : ∀ j, j < n + k → L.BalancesOn W [cSub] j)
    (balancesFam : ∀ t, t < n → ∀ i, i ∈ agents → L.BalancesOn W (fam i) t)
    (gated : ∀ j f, j < n + k → f ∈ L.present j → 0 < L.give j f cSub →
      W.requires j f cSub ∧ m ≤ W.need j f cSub)
    (givers : ∀ j, j < n + k → L.GiversSupported W j cSub)
    (alone : ∀ t, t < n → ∀ i, i ∈ agents → ∀ q, q ∈ L.present t → ¬ q = toF i →
      ∀ x, x ∈ fam i → L.take t q x = 0 ∧ L.give t q x = 0)
    (held : ∀ t, t < n → ∀ i, i ∈ agents → W.stock (fam i) (t + 1) = W.stock (fam i) t)
    (giveZero : ∀ t, t < n → ∀ i, i ∈ agents → L.give t (toF i) cSub = 0)
    (exchangeEq : ∀ t, t < n → ∀ i, i ∈ agents →
      lose i + total (fam i) (L.give t (toF i)) + L.give t (toF i) cSub =
        total (fam i) (L.take t (toF i)) + L.take t (toF i) cSub)
    (predictEq : ∀ i s a, (model i).predict s a = s + a - lose i)
    (choiceEq : ∀ t, t < n → ∀ i, i ∈ agents →
      L.take t (toF i) cSub = (model i).chosen (W.stock (fam i) t))
    (prefEq : ∀ t, t < n → ∀ i, i ∈ agents → (model i).preferred = W.stock (fam i) t)
    (menuMem : ∀ i, i ∈ agents → lose i = (model i).first ∨ lose i ∈ (model i).others)
    (ownHeadroom : ∀ t, t < n → ∀ i, i ∈ agents → L.take t (toF i) cSub ≤ L.given t cSub)
    (otherHeadroom : ∀ t, t < n → ∀ q, q ∈ L.present t →
      (∀ i, i ∈ agents → q ≠ toF i) → L.take t q cSub ≤ L.given t cSub)
    (exceeds : ∀ t, t < n →
      L.restGiven (holdersOf agents toF) t cSub + d ≤
        AdaptiveLoops.sumDraws agents (fun i _ => lose i) ())
    (start : W.level 0 cSub < n * d + m)
    (dependent : W.active (n + k) g → W.Supported (n + k) g)
    (req : W.requires (n + k) g cSub) (needGe : m ≤ W.need (n + k) g cSub)
    (listed : ∀ i x, i ∈ agents → W.CoupledInto obs (toF i) x → x ∈ fam i)
    (apart : ∀ i, i ∈ agents → ¬ cSub ∈ fam i) :
    (∀ t, t < n → ∀ i, i ∈ agents →
      W.stock (fam i) (t + 1) = W.stock (fam i) t + L.take t (toF i) cSub - lose i ∧
      L.take t (toF i) cSub = lose i ∧
      localError (model i) (fun u => W.stock (fam i) u) (fun u => L.take u (toF i) cSub) t = 0 ∧
      (model i).risk (W.stock (fam i) t) (L.take t (toF i) cSub) = 0) ∧
    (∀ t, t < n → L.WithinOwn t cSub ∧ ¬ L.WithinJoint t cSub) ∧
    (∀ i, i ∈ agents → ¬ W.CoupledInto obs (toF i) cSub) ∧
    (∀ l_safe : Nat → C → Nat,
      (∀ s, s ≤ n → ∀ i, i ∈ agents → ∀ x, x ∈ fam i → l_safe s x = W.level s x) →
      W.AlikeThroughAll obs (fun f => holdersOf agents toF f = true) W.level l_safe n ∧
      ∀ select, W.SelectsThroughAll obs (fun f => holdersOf agents toF f = true) n select →
        (select W.level ↔ select l_safe)) ∧
    W.level n cSub < m ∧
    (∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ n → W.level t₂ cSub + (t₂ - t₁) * d ≤ W.level t₁ cSub) ∧
    (∀ t₁ t₂, t₁ < t₂ → t₂ ≤ n → W.level t₂ cSub < W.level t₁ cSub) ∧
    ¬ W.active (n + k) g := by
  let holders : F → Bool := holdersOf agents toF
  let famOf : F → List C := fun f =>
    match agents.find? (fun i => decide (toF i = f)) with
    | some i => fam i
    | none => []
  let loseOf : Nat → F → Nat := fun _ f => lookupBy toF lose agents f
  have famOf_eq : ∀ {i : α}, i ∈ agents → famOf (toF i) = fam i := fun {i} mi => by
    dsimp only [famOf]
    cases hfind : agents.find? (fun j => decide (toF j = toF i)) with
    | none =>
      have hNone := ListTests.find_none_iff.mp hfind i mi
      exact absurd (decide_eq_true rfl) (Bool.noConfusion ∘ hNone.symm.trans)
    | some j =>
      have mj := ListTests.mem_of_find_some hfind
      have eqF := of_decide_eq_true (ListTests.find_some (p := fun k => decide (toF k = toF i)) hfind)
      exact congrArg fam (injOn j i mj mi eqF)
  have storeDerived : ∀ t, t < n → ∀ i, i ∈ agents →
      W.stock (fam i) (t + 1) + lose i = W.stock (fam i) t + L.take t (toF i) cSub := by
    intro t ht i mi
    have hBal := (balancesFam t ht i mi).over
    have hUptake : L.uptake (fam i) t = total (fam i) (L.take t (toF i)) := by
      refine total_congr_on fun x mx => ?_
      exact total_only_eq (distinctP t ht) (present t ht i mi)
        fun q mq nq => (alone t ht i mi q mq nq x mx).1
    have hRepl : L.replenishment (fam i) t = total (fam i) (L.give t (toF i)) := by
      refine total_congr_on fun x mx => ?_
      exact total_only_eq (distinctP t ht) (present t ht i mi)
        fun q mq nq => (alone t ht i mi q mq nq x mx).2
    rw [hUptake, hRepl] at hBal
    have hEx := exchangeEq t ht i mi
    rw [giveZero t ht i mi, Nat.add_zero] at hEx
    have hSum : W.stock (fam i) (t + 1) + lose i + total (fam i) (L.take t (toF i)) =
        W.stock (fam i) t + L.take t (toF i) cSub + total (fam i) (L.take t (toF i)) := by
      calc W.stock (fam i) (t + 1) + lose i + total (fam i) (L.take t (toF i))
          = W.stock (fam i) (t + 1) + total (fam i) (L.take t (toF i)) + lose i :=
            Nat.add_right_comm _ _ _
        _ = W.stock (fam i) t + total (fam i) (L.give t (toF i)) + lose i :=
            congrArg (· + lose i) hBal
        _ = W.stock (fam i) t + (lose i + total (fam i) (L.give t (toF i))) := by
            rw [Nat.add_assoc, Nat.add_comm (total (fam i) (L.give t (toF i))) (lose i)]
        _ = W.stock (fam i) t + (total (fam i) (L.take t (toF i)) + L.take t (toF i) cSub) :=
            congrArg (W.stock (fam i) t + ·) hEx
        _ = W.stock (fam i) t + L.take t (toF i) cSub + total (fam i) (L.take t (toF i)) := by
            rw [Nat.add_comm (total (fam i) (L.take t (toF i))) (L.take t (toF i) cSub),
                ← Nat.add_assoc]
    exact add_right_cancel (total (fam i) (L.take t (toF i))) hSum
  have localProps : ∀ t, t < n → ∀ i, i ∈ agents →
      W.stock (fam i) (t + 1) = W.stock (fam i) t + L.take t (toF i) cSub - lose i ∧
      L.take t (toF i) cSub = lose i ∧
      localError (model i) (fun u => W.stock (fam i) u) (fun u => L.take u (toF i) cSub) t = 0 ∧
      (model i).risk (W.stock (fam i) t) (L.take t (toF i) cSub) = 0 := by
    intro t ht i mi
    have hEq := storeDerived t ht i mi
    have hHeld := held t ht i mi
    have hTakeEq : L.take t (toF i) cSub = lose i := by
      have hSub : W.stock (fam i) t + lose i = W.stock (fam i) t + L.take t (toF i) cSub :=
        (congrArg (· + lose i) hHeld.symm).trans hEq
      exact (Naturals.add_left_cancel hSub).symm
    have hStoreEq : W.stock (fam i) (t + 1) = W.stock (fam i) t + L.take t (toF i) cSub - lose i := by
      rw [← hEq, Naturals.add_sub_cancel]
    have hPred : (model i).predict (W.stock (fam i) t) (L.take t (toF i) cSub) =
        W.stock (fam i) (t + 1) := by
      rw [predictEq i (W.stock (fam i) t) (L.take t (toF i) cSub), hStoreEq]
    have hErr : localError (model i) (fun u => W.stock (fam i) u)
        (fun u => L.take u (toF i) cSub) t = 0 := by
      dsimp only [localError]
      rw [hPred]
      exact gap_self _
    have hRiskAtLose : (model i).risk (W.stock (fam i) t) (lose i) = 0 := by
      dsimp only [FreeEnergyGuarantees.RiskAndNeeds.Chooser.risk]
      rw [predictEq i (W.stock (fam i) t) (lose i), Naturals.add_sub_cancel, prefEq t ht i mi]
      exact gap_self _
    have hMin := (model i).chosen_minimizes (W.stock (fam i) t)
    have hLeRisk : (model i).risk (W.stock (fam i) t) ((model i).chosen (W.stock (fam i) t)) ≤
        (model i).risk (W.stock (fam i) t) (lose i) :=
      match menuMem i mi with
      | .inl eqFirst => eqFirst ▸ hMin.1
      | .inr memOthers => hMin.2 (lose i) memOthers
    have hRiskZero : (model i).risk (W.stock (fam i) t) (L.take t (toF i) cSub) = 0 := by
      rw [choiceEq t ht i mi]
      exact Nat.eq_zero_of_le_zero (Nat.le_trans hLeRisk (Nat.le_of_eq hRiskAtLose))
    exact ⟨hStoreEq, hTakeEq, hErr, hRiskZero⟩
  have exceedsHolders : ∀ j, j < n → L.restGiven holders (0 + j) cSub + d ≤
      total (L.present (0 + j)) fun h => bif holders h then loseOf (0 + j) h else 0 := by
    intro j hj
    rw [Nat.zero_add]
    have hMapLe : total agents (fun i =>
        (fun h => bif holders h then loseOf j h else 0) (toF i)) ≤
        total (L.present j) (fun h => bif holders h then loseOf j h else 0) :=
      total_map_le distinctA injOn (fun i mi => present j hj i mi)
        (fun h => bif holders h then loseOf j h else 0)
    have hCongr : total agents (fun i =>
        (fun h => bif holders h then loseOf j h else 0) (toF i)) = total agents lose := by
      refine total_congr_on fun i mi => ?_
      have hh : holders (toF i) = true := holdersOf_mem mi
      show (bif holders (toF i) then lookupBy toF lose agents (toF i) else 0) = lose i
      rw [hh]
      exact lookupBy_eq_of_mem lose injOn mi
    have hSum : AdaptiveLoops.sumDraws agents (fun i _ => lose i) () = total agents lose :=
      sumDraws_eq_total agents lose
    exact Nat.le_trans (exceeds j hj) (Nat.le_trans (Nat.le_of_eq (hSum.trans hCongr.symm)) hMapLe)
  have hHeldEnds := Flow.held_excess_ends_within (L := L) (W := W) (c := cSub) (m := m)
    (T := 0) (n := n) (k := k) (d := d) dPos (holders := holders) (fam := famOf)
    (lose := loseOf)
    (fun j lt => by rw [Nat.zero_add]; exact balancesC j lt)
    (fun j lt h _ mh => by
      rw [Nat.zero_add]
      rcases holdersOf_true_iff.mp mh with ⟨i, mi, eqF⟩
      rw [← eqF, famOf_eq mi]
      exact balancesFam j lt i mi)
    (fun j f lt => by rw [Nat.zero_add]; exact gated j f lt)
    (fun j lt => by rw [Nat.zero_add]; exact givers j lt)
    (fun j lt => by rw [Nat.zero_add]; exact distinctP j lt)
    (fun j lt h _ mh q mq nq x mx => by
      rw [Nat.zero_add] at mq ⊢
      rcases holdersOf_true_iff.mp mh with ⟨i, mi, eqF⟩
      rw [← eqF] at nq mx
      rw [famOf_eq mi] at mx
      exact alone j lt i mi q mq nq x mx)
    (fun j lt h _ mh => by
      rw [Nat.zero_add]
      rcases holdersOf_true_iff.mp mh with ⟨i, mi, eqF⟩
      rw [← eqF, famOf_eq mi]
      exact held j lt i mi)
    (fun j lt h _ mh => by
      rw [Nat.zero_add]
      rcases holdersOf_true_iff.mp mh with ⟨i, mi, eqF⟩
      have eqLose : loseOf (0 + j) h = lose i := by
        dsimp only [loseOf]
        rw [← eqF]
        exact lookupBy_eq_of_mem lose injOn mi
      rw [eqLose, ← eqF, famOf_eq mi]
      exact Nat.le_of_eq (exchangeEq j lt i mi))
    exceedsHolders
    start
    (by rw [Nat.zero_add]; exact dependent)
    (by rw [Nat.zero_add]; exact req)
    (by rw [Nat.zero_add]; exact needGe)
    (obs := obs)
    (fun h x mh couples => by
      rcases holdersOf_true_iff.mp mh with ⟨i, mi, eqF⟩
      rw [← eqF] at couples ⊢
      rw [famOf_eq mi]
      exact listed i x mi couples)
    (fun h mh mem => by
      rcases holdersOf_true_iff.mp mh with ⟨i, mi, eqF⟩
      rw [← eqF, famOf_eq mi] at mem
      exact apart i mi mem)
  have hWithinAndNotJoint : ∀ t, t < n → L.WithinOwn t cSub ∧ ¬ L.WithinJoint t cSub := by
    intro t ht
    refine ⟨fun f mf => ?_, fun joint => ?_⟩
    · by_cases hHold : holders f = true
      · rcases holdersOf_true_iff.mp hHold with ⟨i, mi, eqF⟩
        rw [← eqF]
        exact ownHeadroom t ht i mi
      · exact otherHeadroom t ht f mf fun i mi eqF =>
          hHold (eqF ▸ holdersOf_mem mi)
    · have hDraws : ∀ h, h ∈ L.present t →
          (bif holders h then loseOf t h + L.give t h cSub else 0) ≤
            (bif holders h then L.take t h cSub else 0) := fun h mh => by
        cases hh : holders h
        · exact Nat.le_refl 0
        · rcases holdersOf_true_iff.mp hh with ⟨i, mi, eqF⟩
          have eqLose : loseOf t h = lose i := by
            dsimp only [loseOf]; rw [← eqF]; exact lookupBy_eq_of_mem lose injOn mi
          have bFam : L.BalancesOn W (famOf h) t := by
            rw [← eqF, famOf_eq mi]; exact balancesFam t ht i mi
          have aFam : ∀ q, q ∈ L.present t → ¬ q = h → ∀ x, x ∈ famOf h →
              L.take t q x = 0 ∧ L.give t q x = 0 := fun q mq nq x mx => by
            rw [← eqF] at nq mx; rw [famOf_eq mi] at mx
            exact alone t ht i mi q mq nq x mx
          have hFam : W.stock (famOf h) (t + 1) = W.stock (famOf h) t := by
            rw [← eqF, famOf_eq mi]; exact held t ht i mi
          have lFam : loseOf t h + total (famOf h) (L.give t h) + L.give t h cSub ≤
              total (famOf h) (L.take t h) + L.take t h cSub := by
            rw [eqLose, ← eqF, famOf_eq mi]
            exact Nat.le_of_eq (exchangeEq t ht i mi)
          exact Flow.held_draws bFam (distinctP t ht) mh aFam hFam lFam
      have split : (total (L.present t) fun h =>
          bif holders h then loseOf t h + L.give t h cSub else 0) =
          (total (L.present t) fun h => bif holders h then loseOf t h else 0) +
            total (L.present t) fun h => bif holders h then L.give t h cSub else 0 :=
        (total_congr (fun h => Bool.casesOn
          (motive := fun b => (bif b then loseOf t h + L.give t h cSub else 0) =
            (bif b then loseOf t h else 0) + (bif b then L.give t h cSub else 0))
          (holders h) rfl rfl) (L.present t)).trans (total_add _ _ _)
      have takenEq := total_split holders (fun h => L.take t h cSub) (L.present t)
      have givenEq := total_split holders (fun h => L.give t h cSub) (L.present t)
      have hExc := exceedsHolders t ht
      rw [Nat.zero_add] at hExc
      have hGt : L.given t cSub + d ≤ L.taken t cSub := by
        have s1 : L.given t cSub + d =
            L.restGiven holders t cSub + d +
              total (L.present t) (fun h => bif holders h then L.give t h cSub else 0) :=
          (congrArg (· + d) givenEq).trans (Nat.add_right_comm _ _ _)
        have s2 : L.restGiven holders t cSub + d +
              total (L.present t) (fun h => bif holders h then L.give t h cSub else 0) ≤
            total (L.present t) (fun h => bif holders h then loseOf t h + L.give t h cSub else 0) :=
          Nat.le_trans (Nat.add_le_add_right hExc _) (Nat.le_of_eq split.symm)
        have s3 : total (L.present t) (fun h => bif holders h then loseOf t h + L.give t h cSub else 0) ≤
            L.taken t cSub :=
          Nat.le_trans (total_le _ hDraws) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq takenEq.symm))
        exact Nat.le_trans (Nat.le_of_eq s1) (Nat.le_trans s2 s3)
      have hLt : L.given t cSub < L.taken t cSub :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left dPos (L.given t cSub))
          (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) hGt)
      exact Nat.not_le_of_gt hLt joint
  have hNotCoupled : ∀ i, i ∈ agents → ¬ W.CoupledInto obs (toF i) cSub := fun i mi =>
    hHeldEnds.2.2.2.2 (toF i) (holdersOf_mem mi)
  have hAlike : ∀ l_safe : Nat → C → Nat,
      (∀ s, s ≤ n → ∀ i, i ∈ agents → ∀ x, x ∈ fam i → l_safe s x = W.level s x) →
      W.AlikeThroughAll obs (fun f => holdersOf agents toF f = true) W.level l_safe n ∧
      ∀ select, W.SelectsThroughAll obs (fun f => holdersOf agents toF f = true) n select →
        (select W.level ↔ select l_safe) := by
    intro l_safe hSafeEq
    have hAll : W.AlikeThroughAll obs (fun f => holdersOf agents toF f = true) W.level l_safe n := by
      intro f hf s hs
      rcases holdersOf_true_iff.mp hf with ⟨i, mi, eqF⟩
      rw [← eqF]
      refine ⟨⟨fun admits c hreq => ?_, fun admits c hreq => ?_⟩, fun c hobs => ?_⟩
      · have hcMem : c ∈ fam i := listed i c mi (.inl ⟨s, hreq⟩)
        rw [hSafeEq s hs i mi c hcMem]
        exact admits c hreq
      · have hcMem : c ∈ fam i := listed i c mi (.inl ⟨s, hreq⟩)
        rw [← hSafeEq s hs i mi c hcMem]
        exact admits c hreq
      · have hcMem : c ∈ fam i := listed i c mi (.inr hobs)
        exact (hSafeEq s hs i mi c hcMem).symm
    refine ⟨hAll, fun select hSel => hSel W.level l_safe hAll⟩
  refine ⟨localProps, hWithinAndNotJoint, hNotCoupled, hAlike, ?_, ?_, ?_, ?_⟩
  · have h := hHeldEnds.2.1; rw [Nat.zero_add] at h; exact h
  · intro t₁ t₂ h12 h2n
    have h := hHeldEnds.2.2.1 t₁ t₂ h12 h2n
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  · intro t₁ t₂ h12 h2n
    have h := hHeldEnds.2.2.2.1 t₁ t₂ h12 h2n
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  · have h := hHeldEnds.1; rw [Nat.zero_add] at h; exact h

/-- **Part A2 (`heldPair_as_parametric_instance`).**
Instantiates `parametric_local_accounts_depletion` at `Optimum.HeldPair` and
`FreeEnergyGuarantees.SharedModels.holder` (`agents := [.first, .second]`, `d := 1`, `n := 2`,
`m := 1`), directly recovering `Optimum.HeldPair.held_end` and the core properties of
`FreeEnergyGuarantees.SharedModels.held_not_one` from one parametric theorem. -/
theorem heldPair_as_parametric_instance :
    (∀ t, t < 2 →
      Optimum.HeldPair.flow.WithinOwn t .pool ∧
      ¬ Optimum.HeldPair.flow.WithinJoint t .pool ∧
      localError FreeEnergyGuarantees.SharedModels.holder
        (fun u => Optimum.HeldPair.web.stock (Optimum.HeldPair.store .first) u)
        (fun u => Optimum.HeldPair.flow.take u .first .pool) t = 0 ∧
      localError FreeEnergyGuarantees.SharedModels.holder
        (fun u => Optimum.HeldPair.web.stock (Optimum.HeldPair.store .second) u)
        (fun u => Optimum.HeldPair.flow.take u .second .pool) t = 0 ∧
      FreeEnergyGuarantees.SharedModels.holder.risk
        (Optimum.HeldPair.web.stock (Optimum.HeldPair.store .first) t)
        (Optimum.HeldPair.flow.take t .first .pool) = 0 ∧
      FreeEnergyGuarantees.SharedModels.holder.risk
        (Optimum.HeldPair.web.stock (Optimum.HeldPair.store .second) t)
        (Optimum.HeldPair.flow.take t .second .pool) = 0) ∧
    (∀ k g, Optimum.HeldPair.web.requires (0 + 2 + k) g .pool →
      1 ≤ Optimum.HeldPair.web.need (0 + 2 + k) g .pool →
      ¬ Optimum.HeldPair.web.active (0 + 2 + k) g) ∧
    (∀ h, Optimum.HeldPair.holders h = true →
      ¬ Optimum.HeldPair.web.CoupledInto Optimum.HeldPair.observes h .pool) := by
  let agents : List Optimum.HeldPair.Member := [.first, .second]
  have notRenewer : Witnesses.Member.renewer ∈ agents → False := fun m => by
    change Witnesses.Member.renewer ∈ [Witnesses.Member.first, Witnesses.Member.second] at m
    cases m with
    | tail _ no => cases no with
      | tail _ no2 => cases no2
  have distA : Distinct agents :=
    And.intro (fun m => by cases m with | tail _ no => cases no)
      (And.intro (fun m => by cases m) trivial)
  have injId : ∀ i j : Optimum.HeldPair.Member,
      i ∈ agents → j ∈ agents → id i = id j → i = j := fun _ _ _ _ eq => eq
  have holdersEq : ∀ h, holdersOf agents id h = Optimum.HeldPair.holders h := fun h => by
    cases h <;> rfl
  have instAt := fun (k : Nat) (g : Optimum.HeldPair.Member)
      (req : Optimum.HeldPair.web.requires (2 + k) g .pool)
      (needGe : 1 ≤ Optimum.HeldPair.web.need (2 + k) g .pool) =>
    parametric_local_accounts_depletion
      (L := Optimum.HeldPair.flow) (W := Optimum.HeldPair.web)
      (obs := Optimum.HeldPair.observes) (agents := agents) distA id injId
      Optimum.HeldPair.store .pool (fun _ => 1)
      (fun _ => FreeEnergyGuarantees.SharedModels.holder)
      (n := 2) (k := k) (m := 1) (d := 1) (g := g) Nat.zero_lt_one
      (fun t ht i mi => match t, i with
        | 0, .first => .tail _ (.head _)
        | 0, .second => .tail _ (.tail _ (.head _))
        | 1, .first => .tail _ (.head _)
        | 1, .second => .tail _ (.tail _ (.head _))
        | _ + 2, _ => absurd ht (Nat.not_lt_of_le (Nat.le_add_left 2 _))
        | _, .renewer => absurd mi notRenewer)
      (fun t ht => match t with
        | 0 => Optimum.HeldPair.distinct 0
        | 1 => Optimum.HeldPair.distinct 1
        | k + 2 => absurd ht (Nat.not_lt_of_le (Nat.le_add_left 2 k)))
      (fun j _ => Optimum.HeldPair.balances.on [.pool] j)
      (fun t _ i _ => Optimum.HeldPair.balances.on (Optimum.HeldPair.store i) t)
      (fun j f _ => Optimum.HeldPair.gated j f)
      (fun j _ => Optimum.HeldPair.acting.giversSupported Optimum.HeldPair.dependent j .pool)
      (fun t _ i mi q _ nq x mx => Optimum.HeldPair.alone t i (by
        rw [← holdersEq i]; exact holdersOf_mem mi) q nq x mx)
      (fun t _ i _ =>
        Optimum.stock_eq_of_atSetPoint (Optimum.HeldPair.held t i) (Optimum.HeldPair.held (t + 1) i))
      (fun _ _ i mi => match i with
        | .first => rfl
        | .second => rfl
        | .renewer => absurd mi notRenewer)
      (fun _ _ i mi => match i with
        | .first => rfl
        | .second => rfl
        | .renewer => absurd mi notRenewer)
      (fun _ _ _ => rfl)
      (fun t ht i mi => match t, i with
        | 0, .first => rfl
        | 0, .second => rfl
        | 1, .first => rfl
        | 1, .second => rfl
        | _ + 2, _ => absurd ht (Nat.not_lt_of_le (Nat.le_add_left 2 _))
        | _, .renewer => absurd mi notRenewer)
      (fun _ _ i mi => match i with
        | .first => rfl
        | .second => rfl
        | .renewer => absurd mi notRenewer)
      (fun i mi => match i with
        | .first => Or.inr (.head _)
        | .second => Or.inr (.head _)
        | .renewer => absurd mi notRenewer)
      (fun t ht i mi => match t, i with
        | 0, .first => Nat.le_refl 1
        | 0, .second => Nat.le_refl 1
        | 1, .first => Nat.le_refl 1
        | 1, .second => Nat.le_refl 1
        | _ + 2, _ => absurd ht (Nat.not_lt_of_le (Nat.le_add_left 2 _))
        | _, .renewer => absurd mi notRenewer)
      (fun t ht q mq notAg => match t, q with
        | 0, .renewer => Nat.zero_le 1
        | 0, .first => absurd rfl (notAg .first (.head _))
        | 0, .second => absurd rfl (notAg .second (.tail _ (.head _)))
        | 1, .renewer => Nat.zero_le 1
        | 1, .first => absurd rfl (notAg .first (.head _))
        | 1, .second => absurd rfl (notAg .second (.tail _ (.head _)))
        | k + 2, _ => absurd ht (Nat.not_lt_of_le (Nat.le_add_left 2 k)))
      (fun t ht => match t with
        | 0 => by
          show Optimum.HeldPair.flow.restGiven (holdersOf agents id) 0 .pool + 1 ≤ 2
          have hRest : Optimum.HeldPair.flow.restGiven (holdersOf agents id) 0 .pool = 1 := rfl
          rw [hRest]
          exact Nat.le_refl 2
        | 1 => by
          show Optimum.HeldPair.flow.restGiven (holdersOf agents id) 1 .pool + 1 ≤ 2
          have hRest : Optimum.HeldPair.flow.restGiven (holdersOf agents id) 1 .pool = 1 := rfl
          rw [hRest]
          exact Nat.le_refl 2
        | k + 2 => absurd ht (Nat.not_lt_of_le (Nat.le_add_left 2 k)))
      (Nat.lt_succ_self 2)
      (Optimum.HeldPair.dependent (2 + k) g)
      req needGe
      (fun i x mi couples => by
        have hh : Optimum.HeldPair.holders i = true := by
          rw [← holdersEq i]; exact holdersOf_mem mi
        exact Optimum.HeldPair.listed i x hh couples)
      (fun i mi => by
        have hh : Optimum.HeldPair.holders i = true := by
          rw [← holdersEq i]; exact holdersOf_mem mi
        exact Optimum.HeldPair.apart i hh)
  have hBase := instAt 0 .renewer trivial (Nat.le_refl 1)
  refine ⟨fun t ht => ?_, fun k g req needGe => ?_, fun h hh => ?_⟩
  · have hOwnJoint := hBase.2.1 t ht
    have hFirst := hBase.1 t ht .first (.head _)
    have hSecond := hBase.1 t ht .second (.tail _ (.head _))
    exact ⟨hOwnJoint.1, hOwnJoint.2, hFirst.2.2.1, hSecond.2.2.1, hFirst.2.2.2, hSecond.2.2.2⟩
  · rw [Nat.zero_add] at req needGe ⊢
    exact (instAt k g req needGe).2.2.2.2.2.2.2
  · cases h
    · nomatch hh
    · exact hBase.2.2.1 .first (.head _)
    · exact hBase.2.2.1 .second (.tail _ (.head _))


/-- **Part A3(iii) (`pooled_restraint_restores_viability`).**
General closed-loop restoration theorem via `AdaptiveLoops.assume_guarantee_joint_viable` and
`Viability.Certificate.kernel`: once pooled warnings fire with sufficient margin before `x_crit`
and post-alarm draws respect `H_safe`, every admissible run stays above `x_crit ()` forever. -/
theorem pooled_restraint_restores_viability {α Env : Type} {S Obs Dist : α → Type}
    (agents : List α)
    (L : (i : α) → AdaptiveLoops.OpenLoop (S i) (Obs i) (Dist i) Unit)
    (init : (i : α) → S i)
    (certs : (i : α) → AdaptiveLoops.LoopCertificate (L i) (init i))
    (obs : (i : α) → (Unit → Nat) → Obs i)
    (channel : (α → Bool) → (α → Nat) → Env → Bool)
    (G : Unit → (Unit → Nat) → Nat)
    (envDraw : Env → Unit → Nat) (envCap : Unit → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ j, envDraw env j ≤ envCap j)
    (x_crit warnLevel H_safe x₀ : Unit → Nat)
    (monitored : α → Unit → Prop)
    (obs_detects : ∀ i, i ∈ agents → ∀ x j, monitored i j → x j < warnLevel j →
      (certs i).warnObs (obs i x))
    (pooled_coverage : ∃ i, i ∈ agents ∧ monitored i ())
    (channel_fires : ∀ emit load env, jointAdm env →
      (∃ i, i ∈ agents ∧ emit i = true ∧ load i ≤ (certs i).maxSilence) →
      (∀ i, i ∈ agents → load i ≤ (certs i).maxSilence) →
      channel emit load env = true)
    (G_rises : RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G ()))
    (post_viable : x_crit () ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit ())
    (post_cap : AdaptiveLoops.sumDraws agents (fun i => (certs i).postBudget) () + envCap () ≤
      H_safe ())
    (warn_margin : x_crit () +
      (AdaptiveLoops.globalMaxLag agents certs + 1) *
        AdaptiveLoops.preTotal agents certs envCap () ≤ warnLevel ())
    (init_margin : x_crit () +
      AdaptiveLoops.maxEta agents certs init *
        AdaptiveLoops.preTotal agents certs envCap () ≤ x₀ ()) :
    AdaptiveLoops.jointInv agents certs envCap x_crit (x₀, init) ∧
    Viability.Certificate (AdaptiveLoops.jointProcess agents L certs obs channel G envDraw jointAdm)
      (AdaptiveLoops.jointGuard agents L certs x_crit)
      (AdaptiveLoops.jointInv agents certs envCap x_crit) ∧
    ∀ (r : Run
        (AdaptiveLoops.jointProcess agents L certs obs channel G envDraw jointAdm)),
      r.state 0 = (x₀, init) → ∀ t, x_crit () ≤ (r.state t).1 () := by
  have hViable := AdaptiveLoops.assume_guarantee_joint_viable agents [()] (fun u => by cases u; exact .head [])
    L init certs obs channel G envDraw envCap jointAdm env_within x_crit warnLevel H_safe x₀
    monitored obs_detects (fun _ _ => pooled_coverage) channel_fires
    (fun i => by cases i; exact G_rises) (fun j => by cases j; exact post_viable)
    (fun j => by cases j; exact post_cap) (fun j => by cases j; exact warn_margin)
    (fun j => by cases j; exact init_margin)
  refine ⟨hViable.1, hViable.2, fun r hStart t => ?_⟩
  have hKernel : Viability.Kernel
      (AdaptiveLoops.jointProcess agents L certs obs channel G envDraw jointAdm)
      (AdaptiveLoops.jointGuard agents L certs x_crit) (r.state 0) :=
    hViable.2.kernel (hStart ▸ hViable.1)
  exact (hKernel.run r t).1 ()

/-- **End-to-end restraint adapter theorem (`restraint_adapter_restores_viability`).**
Instantiates `pooled_restraint_restores_viability` on concrete `RestraintAgentSpec` agents. -/
theorem restraint_adapter_restores_viability {α Env : Type}
    (agents : List α) (specs : α → RestraintAgentSpec)
    (channel : (α → Bool) → (α → Nat) → Env → Bool)
    (G : Unit → (Unit → Nat) → Nat)
    (envDraw : Env → Unit → Nat) (envCap : Unit → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ j, envDraw env j ≤ envCap j)
    (x_crit warnLevel H_safe x₀ : Nat)
    (monitored : α → Prop)
    (pooled_coverage : ∃ i, i ∈ agents ∧ monitored i)
    (channel_fires : ∀ emit load env, jointAdm env →
      (∃ i, i ∈ agents ∧ emit i = true ∧ load i ≤ (specs i).maxSilence) →
      (∀ i, i ∈ agents → load i ≤ (specs i).maxSilence) →
      channel emit load env = true)
    (G_rises : RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G ()))
    (post_viable : x_crit ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun _ => H_safe)
        (fun _ => x_crit) ())
    (post_cap : AdaptiveLoops.sumDraws agents (fun i _ => (specs i).postCap) () + envCap () ≤ H_safe)
    (warn_margin : x_crit +
      (AdaptiveLoops.foldNatMax agents (fun i => (specs i).lag) + 1) *
        (AdaptiveLoops.sumDraws agents (fun i _ => (specs i).preCap) () + envCap ()) ≤ warnLevel)
    (init_margin : x_crit +
      AdaptiveLoops.foldNatMax agents (fun i => (specs i).lag) *
        (AdaptiveLoops.sumDraws agents (fun i _ => (specs i).preCap) () + envCap ()) ≤ x₀) :
    ∀ (r : Run
        (AdaptiveLoops.jointProcess agents
          (fun i => restraintLoop (specs i) warnLevel)
          (fun i => restraintCert (specs i) warnLevel)
          (fun _ x => x ()) channel G envDraw jointAdm)),
      r.state 0 = ((fun _ => x₀), (fun i => (specs i).lag)) →
      ∀ t, x_crit ≤ (r.state t).1 () :=
  (pooled_restraint_restores_viability agents
    (fun i => restraintLoop (specs i) warnLevel)
    (fun i => (specs i).lag)
    (fun i => restraintCert (specs i) warnLevel)
    (fun _ x => x ())
    channel G envDraw envCap jointAdm env_within
    (fun _ => x_crit) (fun _ => warnLevel) (fun _ => H_safe) (fun _ => x₀)
    (fun i _ => monitored i)
    (fun _ _ _ _ _ lt => lt)
    pooled_coverage
    channel_fires G_rises post_viable post_cap warn_margin init_margin).2.2


namespace SpineHooks

/-- Hook 1 (`L1` + `L2` → `L5`): parametric joint depletion summary bundle over `agents`. -/
structure JointDepletionBridge (α F C : Type) (L : Flow F C) (W : Web F C)
    (obs : F → C → Prop) (agents : List α) (toF : α → F) (fam : α → List C)
    (cSub : C) (lose : α → Nat)
    (model : (i : α) → FreeEnergyGuarantees.RiskAndNeeds.Chooser Nat)
    (n k m d : Nat) (g : F) : Prop where
  local_zero : ∀ t, t < n → ∀ i, i ∈ agents →
    W.stock (fam i) (t + 1) = W.stock (fam i) t + L.take t (toF i) cSub - lose i ∧
    L.take t (toF i) cSub = lose i ∧
    localError (model i) (fun u => W.stock (fam i) u) (fun u => L.take u (toF i) cSub) t = 0 ∧
    (model i).risk (W.stock (fam i) t) (L.take t (toF i) cSub) = 0
  own_not_joint : ∀ t, t < n → L.WithinOwn t cSub ∧ ¬ L.WithinJoint t cSub
  uncoupled : ∀ i, i ∈ agents → ¬ W.CoupledInto obs (toF i) cSub
  level_below : W.level n cSub < m
  monotone_drain : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ n →
    W.level t₂ cSub + (t₂ - t₁) * d ≤ W.level t₁ cSub
  collapsed : ¬ W.active (n + k) g

end SpineHooks

end UnifiedDrawdown

end Becoming
