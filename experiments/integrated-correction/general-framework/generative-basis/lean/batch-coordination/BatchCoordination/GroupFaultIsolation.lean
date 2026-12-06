/-!
# BatchCoordination.GroupFaultIsolation — Monotone Group Testing, Drop-on-Red Bisection, and Pairwise Interaction Wall

AI-written (Row `BO9`, 6 December 2026). Pure `0`-axiom, `Init`-only formalization of group fault
isolation and its fundamental interaction obstruction:

1. **Monotone Group Testing & Drop-on-Red Bisection (`bisectFault`, `bisectProbes`, `dropOnRed`):**
   - Over finite lists `xs : List α` of length `≤ 2^d` with `fails [] = false` and disjunctive
     fault splitting, `bisect_isolates_fault_within_log` isolates an elementary failing unit `[x]`
     in at most `d` probes (`bisectProbes fails d xs ≤ d`).
   - Under additive fault aggregation (`fails (l ++ r) = fails l || fails r`),
     `drop_on_red_lands_all_healthy` drops every failing unit and lands a passing batch containing
     every healthy item, whereas `collective_rollback_lands_zero_witness` proves whole-batch rollback
     lands zero items whenever any single faulty item is present.
2. **Pairwise Interaction Fault Wall (`pairInteractionFails`):**
   - `pairwise_interaction_wall` exhibits a monotone `fails` (`fails [] = false`) where `[.a]` and
     `[.b]` both pass solo (`false`) while `[.a, .b]` fails (`true`).
   - `solo_attribution_blind_to_pairwise_interaction` proves any solo-attribution classifier that
     agrees with `[]` whenever all singletons pass must evaluate `[.a, .b]` as passing (`false`),
     missing the pairwise failure.
   - `pairwise_conflict_minimal_witness` proves `[.a, .b]` is a minimal 2-element conflict where
     every proper sublist passes and singleton bisection returns `none`.

Not proved and outside this module (Rule 2 limitations): empirical independence of agent outputs
in real runs; higher-order `k`-way (`k ≥ 3`) interaction discovery bounds beyond pairwise witnesses.
-/

namespace BatchCoordination

/-! ## 0. `0`-Axiom `Nat` and `List` Helpers -/

/-- Exact integer floor-halving (`n / 2`) defined structurally without `Nat.div` axiom leakage. -/
def halfNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfNat n + 1

theorem halfNat_le : ∀ n : Nat, halfNat n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => Nat.le_trans (Nat.succ_le_succ (halfNat_le n)) (Nat.le_succ (n + 1))

theorem nat_succ_sub_of_le : ∀ (a b : Nat), b ≤ a → (a + 1) - b = (a - b) + 1
  | a, 0, _ => by rw [Nat.sub_zero, Nat.sub_zero]
  | 0, _ + 1, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact nat_succ_sub_of_le a b (Nat.le_of_succ_le_succ h)

theorem halfNat_bounds : ∀ n m : Nat, n ≤ 2 * m → halfNat n ≤ m ∧ n - halfNat n ≤ m
  | 0, m, _ => ⟨Nat.zero_le m, Nat.zero_le m⟩
  | 1, m, h => by
    cases m with
    | zero => cases Nat.not_lt_zero _ h
    | succ m' => exact ⟨Nat.zero_le _, Nat.succ_le_succ (Nat.zero_le m')⟩
  | n + 2, m, h => by
    cases m with
    | zero => cases Nat.not_lt_zero _ h
    | succ m' =>
      have hTwo : 2 * (m' + 1) = 2 * m' + 2 := by
        rw [Nat.mul_succ]
      rw [hTwo] at h
      have hSub : n ≤ 2 * m' := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)
      have ih := halfNat_bounds n m' hSub
      have hHalf : halfNat (n + 2) ≤ m' + 1 := Nat.succ_le_succ ih.1
      have hRemEq : (n + 2) - (halfNat n + 1) = (n - halfNat n) + 1 := by
        rw [Nat.succ_sub_succ]
        exact nat_succ_sub_of_le n (halfNat n) (halfNat_le n)
      have hRem : (n + 2) - halfNat (n + 2) ≤ m' + 1 := by
        change (n + 2) - (halfNat n + 1) ≤ m' + 1
        rw [hRemEq]
        exact Nat.succ_le_succ ih.2
      exact ⟨hHalf, hRem⟩

theorem list_length_take_le {α : Type} : ∀ (n : Nat) (xs : List α), (xs.take n).length ≤ n
  | 0, _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: xs => Nat.succ_le_succ (list_length_take_le n xs)

theorem list_mem_append_iff {α : Type} (x : α) :
    ∀ (xs ys : List α), x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys
  | [], _ =>
    ⟨fun h => Or.inr h, fun h => match h with | .inl h0 => nomatch h0 | .inr h1 => h1⟩
  | a :: xs, ys =>
    ⟨fun h =>
       match h with
       | .head _ => Or.inl (.head _)
       | .tail _ hTail =>
         match (list_mem_append_iff x xs ys).mp hTail with
         | .inl hL => Or.inl (.tail _ hL)
         | .inr hR => Or.inr hR,
     fun h =>
       match h with
       | .inl (.head _) => .head _
       | .inl (.tail _ hL) => .tail _ ((list_mem_append_iff x xs ys).mpr (Or.inl hL))
       | .inr hR => .tail _ ((list_mem_append_iff x xs ys).mpr (Or.inr hR))⟩

/-! ## 1. Monotone Group Testing & Drop-on-Red Bisection -/

/-- Upward monotonicity of a batch failure predicate under concatenation. -/
def MonotoneFails {α : Type} (fails : List α → Bool) : Prop :=
  ∀ l r : List α, (fails l = true → fails (l ++ r) = true) ∧ (fails r = true → fails (l ++ r) = true)

/-- Disjunctive split property: any failing concatenation has at least one failing half. -/
def DisjunctiveSplit {α : Type} (fails : List α → Bool) : Prop :=
  ∀ l r : List α, fails (l ++ r) = true → fails l = true ∨ fails r = true

/-- Additive group-testing predicate: `fails [] = false` and `fails (l ++ r) = fails l || fails r`. -/
def AdditiveFails {α : Type} (fails : List α → Bool) : Prop :=
  fails [] = false ∧ ∀ l r : List α, fails (l ++ r) = (fails l || fails r)

theorem additiveFails_monotone {α : Type} {fails : List α → Bool} (hAdd : AdditiveFails fails) :
    MonotoneFails fails := by
  intro l r
  constructor
  · intro hl
    rw [hAdd.2 l r, hl]
    rfl
  · intro hr
    rw [hAdd.2 l r, hr]
    cases fails l <;> rfl

theorem additiveFails_disjunctive {α : Type} {fails : List α → Bool} (hAdd : AdditiveFails fails) :
    DisjunctiveSplit fails := by
  intro l r hlr
  rw [hAdd.2 l r] at hlr
  cases hl : fails l with
  | true => exact Or.inl rfl
  | false =>
    rw [hl] at hlr
    exact Or.inr hlr

/-- Binary fault bisection with depth bound `d`: isolates an elementary failing singleton `[x]`
when `fails` satisfies `DisjunctiveSplit`. -/
def bisectFault {α : Type} (fails : List α → Bool) : Nat → List α → Option α
  | _, [] => none
  | _, [x] => if fails [x] then some x else none
  | 0, _ :: _ :: _ => none
  | d + 1, xs@(_ :: _ :: _) =>
    let mid := halfNat xs.length
    let left := xs.take mid
    let right := xs.drop mid
    if fails left then bisectFault fails d left else bisectFault fails d right

/-- Exact number of group probes executed by `bisectFault fails d xs`. -/
def bisectProbes {α : Type} (fails : List α → Bool) : Nat → List α → Nat
  | _, [] => 0
  | _, [_] => 0
  | 0, _ :: _ :: _ => 0
  | d + 1, xs@(_ :: _ :: _) =>
    let mid := halfNat xs.length
    let left := xs.take mid
    let right := xs.drop mid
    if fails left then 1 + bisectProbes fails d left else 1 + bisectProbes fails d right

/-- Drop-on-Red bisection: keeps entire green sub-batches intact and bisects red sub-batches down
to individual units, dropping failing units and landing all healthy units. -/
def dropOnRed {α : Type} (fails : List α → Bool) : Nat → List α → List α
  | _, [] => []
  | _, [x] => if fails [x] then [] else [x]
  | 0, xs@(_ :: _ :: _) => if fails xs then [] else xs
  | d + 1, xs@(_ :: _ :: _) =>
    if fails xs then
      let mid := halfNat xs.length
      dropOnRed fails d (xs.take mid) ++ dropOnRed fails d (xs.drop mid)
    else
      xs

/-- Collective whole-batch rollback: drops the entire batch whenever `fails xs = true`. -/
def collectiveRollback {α : Type} (fails : List α → Bool) (xs : List α) : List α :=
  if fails xs then [] else xs

/-- **Logarithmic Bisection Isolation (`bisect_isolates_fault_within_log`):**
On any failing batch `xs` of length `≤ 2^d` under `fails [] = false` and `DisjunctiveSplit`,
`bisectFault` isolates an element `x ∈ xs` with `fails [x] = true` using at most `d` probes. -/
theorem bisect_isolates_fault_within_log {α : Type} {fails : List α → Bool}
    (hEmpty : fails [] = false) (hDisj : DisjunctiveSplit fails) :
    ∀ (d : Nat) (xs : List α), xs.length ≤ 2 ^ d → fails xs = true →
      ∃ x, bisectFault fails d xs = some x ∧ x ∈ xs ∧ fails [x] = true ∧
        bisectProbes fails d xs ≤ d
  | 0, xs, hLen, hFail => by
    cases xs with
    | nil =>
      rw [hEmpty] at hFail
      cases hFail
    | cons a tl =>
      cases tl with
      | nil =>
        refine ⟨a, ?_, .head _, hFail, Nat.le_refl 0⟩
        change (if fails [a] then some a else none) = some a
        rw [if_pos hFail]
      | cons b rest =>
        exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hLen))
  | d + 1, xs, hLen, hFail => by
    cases xs with
    | nil =>
      rw [hEmpty] at hFail
      cases hFail
    | cons a tl =>
      cases tl with
      | nil =>
        refine ⟨a, ?_, .head _, hFail, Nat.zero_le (d + 1)⟩
        change (if fails [a] then some a else none) = some a
        rw [if_pos hFail]
      | cons b rest =>
        have hPow : 2 ^ (d + 1) = 2 * 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hPow] at hLen
        have hBounds := halfNat_bounds (a :: b :: rest).length (2 ^ d) hLen
        let mid := halfNat (a :: b :: rest).length
        let left := (a :: b :: rest).take mid
        let right := (a :: b :: rest).drop mid
        have hLeftLen : left.length ≤ 2 ^ d := Nat.le_trans (list_length_take_le mid _) hBounds.1
        have hRightLen : right.length ≤ 2 ^ d := by
          change ((a :: b :: rest).drop mid).length ≤ 2 ^ d
          rw [List.length_drop]
          exact hBounds.2
        have hJoin : left ++ right = a :: b :: rest := List.take_append_drop mid (a :: b :: rest)
        have hSplitFail : fails left = true ∨ fails right = true := by
          apply hDisj left right
          rw [hJoin]
          exact hFail
        cases hL : fails left with
        | true =>
          have ⟨x, hFind, hMemL, hFx, hPr⟩ :=
            bisect_isolates_fault_within_log hEmpty hDisj d left hLeftLen hL
          have hMem : x ∈ a :: b :: rest := by
            rw [← hJoin]
            exact (list_mem_append_iff x left right).mpr (Or.inl hMemL)
          refine ⟨x, ?_, hMem, hFx, ?_⟩
          · change (if fails left then bisectFault fails d left else bisectFault fails d right) = some x
            rw [if_pos hL]
            exact hFind
          · change (if fails left then 1 + bisectProbes fails d left else 1 + bisectProbes fails d right) ≤ d + 1
            rw [if_pos hL, Nat.add_comm]
            exact Nat.succ_le_succ hPr
        | false =>
          have hR : fails right = true := by
            cases hSplitFail with
            | inl hl => rw [hL] at hl; cases hl
            | inr hr => exact hr
          have ⟨x, hFind, hMemR, hFx, hPr⟩ :=
            bisect_isolates_fault_within_log hEmpty hDisj d right hRightLen hR
          have hMem : x ∈ a :: b :: rest := by
            rw [← hJoin]
            exact (list_mem_append_iff x left right).mpr (Or.inr hMemR)
          have hNotL : fails left ≠ true := fun h => by rw [hL] at h; cases h
          refine ⟨x, ?_, hMem, hFx, ?_⟩
          · change (if fails left then bisectFault fails d left else bisectFault fails d right) = some x
            rw [if_neg hNotL]
            exact hFind
          · change (if fails left then 1 + bisectProbes fails d left else 1 + bisectProbes fails d right) ≤ d + 1
            rw [if_neg hNotL, Nat.add_comm]
            exact Nat.succ_le_succ hPr

theorem additive_all_healthy_of_false {α : Type} {fails : List α → Bool}
    (hAdd : AdditiveFails fails) :
    ∀ (xs : List α), fails xs = false → ∀ x, x ∈ xs → fails [x] = false
  | [], _, _, hMem => nomatch hMem
  | a :: tl, hF, x, hMem => by
    have hJoin : [a] ++ tl = a :: tl := rfl
    have hOr : (fails [a] || fails tl) = false := by
      rw [← hAdd.2 [a] tl, hJoin]
      exact hF
    have ha : fails [a] = false := by
      cases h1 : fails [a] with
      | false => rfl
      | true => rw [h1] at hOr; cases hOr
    have htl : fails tl = false := by
      cases h2 : fails tl with
      | false => rfl
      | true => rw [ha, h2] at hOr; cases hOr
    cases hMem with
    | head _ => exact ha
    | tail _ hIn => exact additive_all_healthy_of_false hAdd tl htl x hIn

/-- **Drop-on-Red Lands All Healthy Items (`drop_on_red_lands_all_healthy`):**
Under `AdditiveFails`, for any batch `xs` of length `≤ 2^d`, `dropOnRed fails d xs` lands a
passing batch (`fails (dropOnRed fails d xs) = false`) containing exactly the healthy items of `xs`. -/
theorem drop_on_red_lands_all_healthy {α : Type} {fails : List α → Bool}
    (hAdd : AdditiveFails fails) :
    ∀ (d : Nat) (xs : List α), xs.length ≤ 2 ^ d →
      fails (dropOnRed fails d xs) = false ∧
      (∀ x, x ∈ dropOnRed fails d xs ↔ x ∈ xs ∧ fails [x] = false)
  | 0, xs, hLen => by
    cases xs with
    | nil =>
      exact ⟨hAdd.1, fun _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h.1)⟩
    | cons a tl =>
      cases tl with
      | nil =>
        cases hFa : fails [a] with
        | true =>
          have hDrop : dropOnRed fails 0 [a] = [] := by
            change (if fails [a] then [] else [a]) = []
            rw [if_pos hFa]
          rw [hDrop]
          refine ⟨hAdd.1, fun x => Iff.intro (fun h => nomatch h) (fun ⟨hm, hf⟩ => ?_)⟩
          cases hm with
          | head =>
            rw [hFa] at hf
            cases hf
          | tail _ h0 => nomatch h0
        | false =>
          have hNot : fails [a] ≠ true := fun h => by rw [hFa] at h; cases h
          have hDrop : dropOnRed fails 0 [a] = [a] := by
            change (if fails [a] then [] else [a]) = [a]
            rw [if_neg hNot]
          rw [hDrop]
          refine ⟨hFa, fun x => Iff.intro (fun hm => ⟨hm, ?_⟩) (fun ⟨hm, _⟩ => hm)⟩
          cases hm with
          | head => exact hFa
          | tail _ h0 => nomatch h0
      | cons b rest =>
        exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hLen))
  | d + 1, xs, hLen => by
    cases xs with
    | nil =>
      exact ⟨hAdd.1, fun _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h.1)⟩
    | cons a tl =>
      cases tl with
      | nil =>
        cases hFa : fails [a] with
        | true =>
          have hDrop : dropOnRed fails (d + 1) [a] = [] := by
            change (if fails [a] then [] else [a]) = []
            rw [if_pos hFa]
          rw [hDrop]
          refine ⟨hAdd.1, fun x => Iff.intro (fun h => nomatch h) (fun ⟨hm, hf⟩ => ?_)⟩
          cases hm with
          | head =>
            rw [hFa] at hf
            cases hf
          | tail _ h0 => nomatch h0
        | false =>
          have hNot : fails [a] ≠ true := fun h => by rw [hFa] at h; cases h
          have hDrop : dropOnRed fails (d + 1) [a] = [a] := by
            change (if fails [a] then [] else [a]) = [a]
            rw [if_neg hNot]
          rw [hDrop]
          refine ⟨hFa, fun x => Iff.intro (fun hm => ⟨hm, ?_⟩) (fun ⟨hm, _⟩ => hm)⟩
          cases hm with
          | head => exact hFa
          | tail _ h0 => nomatch h0
      | cons b rest =>
        cases hFx : fails (a :: b :: rest) with
        | false =>
          have hNot : fails (a :: b :: rest) ≠ true := fun h => by rw [hFx] at h; cases h
          have hDrop : dropOnRed fails (d + 1) (a :: b :: rest) = a :: b :: rest := by
            change (if fails (a :: b :: rest) then _ else a :: b :: rest) = a :: b :: rest
            rw [if_neg hNot]
          rw [hDrop]
          exact ⟨hFx, fun x =>
            ⟨fun hm => ⟨hm, additive_all_healthy_of_false hAdd (a :: b :: rest) hFx x hm⟩,
             fun ⟨hm, _⟩ => hm⟩⟩
        | true =>
          have hPow : 2 ^ (d + 1) = 2 * 2 ^ d := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hPow] at hLen
          have hBounds := halfNat_bounds (a :: b :: rest).length (2 ^ d) hLen
          let mid := halfNat (a :: b :: rest).length
          let left := (a :: b :: rest).take mid
          let right := (a :: b :: rest).drop mid
          have hLeftLen : left.length ≤ 2 ^ d := Nat.le_trans (list_length_take_le mid _) hBounds.1
          have hRightLen : right.length ≤ 2 ^ d := by
            change ((a :: b :: rest).drop mid).length ≤ 2 ^ d
            rw [List.length_drop]
            exact hBounds.2
          have hJoin : left ++ right = a :: b :: rest := List.take_append_drop mid (a :: b :: rest)
          have ihL := drop_on_red_lands_all_healthy hAdd d left hLeftLen
          have ihR := drop_on_red_lands_all_healthy hAdd d right hRightLen
          have hDrop :
              dropOnRed fails (d + 1) (a :: b :: rest) =
                dropOnRed fails d left ++ dropOnRed fails d right := by
            change (if fails (a :: b :: rest) then
              dropOnRed fails d left ++ dropOnRed fails d right else a :: b :: rest) = _
            rw [if_pos hFx]
          rw [hDrop]
          constructor
          · rw [hAdd.2, ihL.1, ihR.1]
            rfl
          · intro x
            constructor
            · intro hMem
              cases (list_mem_append_iff x _ _).mp hMem with
              | inl hL =>
                have ⟨hxL, hOk⟩ := (ihL.2 x).mp hL
                refine ⟨?_, hOk⟩
                rw [← hJoin]
                exact (list_mem_append_iff x left right).mpr (Or.inl hxL)
              | inr hR =>
                have ⟨hxR, hOk⟩ := (ihR.2 x).mp hR
                refine ⟨?_, hOk⟩
                rw [← hJoin]
                exact (list_mem_append_iff x left right).mpr (Or.inr hxR)
            · intro ⟨hMem, hOk⟩
              rw [← hJoin] at hMem
              cases (list_mem_append_iff x left right).mp hMem with
              | inl hL =>
                exact (list_mem_append_iff x _ _).mpr (Or.inl ((ihL.2 x).mpr ⟨hL, hOk⟩))
              | inr hR =>
                exact (list_mem_append_iff x _ _).mpr (Or.inr ((ihR.2 x).mpr ⟨hR, hOk⟩))

/-- **Collective Rollback Lands Zero Witness (`collective_rollback_lands_zero_witness`):**
Mixing even one faulty item `bad` (`fails [bad] = true`) with healthy items causes collective
rollback to land `[]` (`length = 0`), while `dropOnRed` lands every healthy item and passes. -/
theorem collective_rollback_lands_zero_witness {α : Type} {fails : List α → Bool}
    (hAdd : AdditiveFails fails) {healthy : List α} {bad : α} {d : Nat}
    (hHealthy : ∀ x, x ∈ healthy → fails [x] = false)
    (hBad : fails [bad] = true)
    (hLen : (healthy ++ [bad]).length ≤ 2 ^ d) :
    (collectiveRollback fails (healthy ++ [bad])).length = 0 ∧
    fails (dropOnRed fails d (healthy ++ [bad])) = false ∧
    (∀ x, x ∈ healthy → x ∈ dropOnRed fails d (healthy ++ [bad])) := by
  have hMono := (additiveFails_monotone hAdd healthy [bad]).2 hBad
  have hCol : collectiveRollback fails (healthy ++ [bad]) = [] := by
    unfold collectiveRollback
    rw [if_pos hMono]
  have hDrop := drop_on_red_lands_all_healthy hAdd d (healthy ++ [bad]) hLen
  refine ⟨by rw [hCol]; rfl, hDrop.1, ?_⟩
  intro x hx
  apply (hDrop.2 x).mpr
  exact ⟨(list_mem_append_iff x healthy [bad]).mpr (Or.inl hx), hHealthy x hx⟩

/-! ## 2. Pairwise Interaction Fault Wall -/

set_option genInjectivity false in
/-- Two-agent concrete item type witnessing pairwise interaction conflict. -/
inductive PairItem : Type where
  | a
  | b
  deriving DecidableEq

def pairItemEq : PairItem → PairItem → Bool
  | .a, .a => true
  | .a, .b => false
  | .b, .a => false
  | .b, .b => true

/-- Explicit membership check avoiding `BEq`/`LawfulBEq` and wildcard match axiom leakage. -/
def hasPairItem (target : PairItem) : List PairItem → Bool
  | [] => false
  | x :: xs => if pairItemEq target x then true else hasPairItem target xs

theorem hasPairItem_of_mem {target : PairItem} :
    ∀ {xs : List PairItem}, target ∈ xs → hasPairItem target xs = true
  | _ :: xs, .head _ => by
    change (if pairItemEq target target then true else hasPairItem target xs) = true
    cases target <;> rfl
  | x :: xs, .tail _ h => by
    have ih := hasPairItem_of_mem h
    change (if pairItemEq target x then true else hasPairItem target xs) = true
    cases target <;> cases x
    · rfl
    · exact ih
    · exact ih
    · rfl

theorem mem_of_hasPairItem {target : PairItem} :
    ∀ {xs : List PairItem}, hasPairItem target xs = true → target ∈ xs
  | [], h => by cases h
  | x :: xs, h => by
    change (if pairItemEq target x then true else hasPairItem target xs) = true at h
    cases target <;> cases x
    · exact .head _
    · exact .tail _ (mem_of_hasPairItem h)
    · exact .tail _ (mem_of_hasPairItem h)
    · exact .head _

/-- Monotone pairwise interaction failure predicate: passes unless both `.a` and `.b` co-occur. -/
def pairInteractionFails (xs : List PairItem) : Bool :=
  hasPairItem .a xs && hasPairItem .b xs

theorem pairInteractionFails_monotone :
    ∀ (xs ys : List PairItem), (∀ x, x ∈ xs → x ∈ ys) →
      pairInteractionFails xs = true → pairInteractionFails ys = true := by
  intro xs ys hSub hFail
  unfold pairInteractionFails at hFail ⊢
  cases ha : hasPairItem .a xs with
  | false => rw [ha] at hFail; cases hFail
  | true =>
    cases hb : hasPairItem .b xs with
    | false => rw [ha, hb] at hFail; cases hFail
    | true =>
      have haY : hasPairItem .a ys = true := hasPairItem_of_mem (hSub .a (mem_of_hasPairItem ha))
      have hbY : hasPairItem .b ys = true := hasPairItem_of_mem (hSub .b (mem_of_hasPairItem hb))
      rw [haY, hbY]
      rfl

/-- **Pairwise Interaction Wall (`pairwise_interaction_wall`):**
`pairInteractionFails` is empty-passing and monotone under inclusion, passes both singletons `[.a]`
and `[.b]` individually, yet fails on `[.a, .b]`. -/
theorem pairwise_interaction_wall :
    (pairInteractionFails [] = false ∧
     (∀ xs ys : List PairItem, (∀ x, x ∈ xs → x ∈ ys) →
       pairInteractionFails xs = true → pairInteractionFails ys = true)) ∧
    (∀ x, x ∈ ([.a, .b] : List PairItem) → pairInteractionFails [x] = false) ∧
    pairInteractionFails [.a, .b] = true := by
  refine ⟨⟨rfl, pairInteractionFails_monotone⟩, ?_, rfl⟩
  intro x hx
  cases hx with
  | head _ => rfl
  | tail _ hx2 =>
    cases hx2 with
    | head _ => rfl
    | tail _ h0 => nomatch h0

/-- Solo-element attribution score: flags a batch iff at least one individual item fails alone. -/
def soloAttribution {α : Type} (fails : List α → Bool) : List α → Bool
  | [] => false
  | x :: xs => fails [x] || soloAttribution fails xs

/-- **Solo Attribution Blind to Pairwise Interaction (`solo_attribution_blind_to_pairwise_interaction`):**
Both the concrete `soloAttribution` rule and any arbitrary classifier `cert` that agrees with `[]`
whenever all singletons pass must mark `[.a, .b]` green (`false`) while `pairInteractionFails [.a, .b] = true`. -/
theorem solo_attribution_blind_to_pairwise_interaction :
    (soloAttribution pairInteractionFails [.a, .b] = false ∧
     pairInteractionFails [.a, .b] = true) ∧
    (∀ cert : List PairItem → Bool,
      (∀ xs, (∀ x, x ∈ xs → pairInteractionFails [x] = false) → cert xs = cert []) →
      cert [] = false →
      cert [.a, .b] = false ∧ pairInteractionFails [.a, .b] = true) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro cert hFactors hEmpty
  have hAllSoloOk : ∀ x, x ∈ ([.a, .b] : List PairItem) → pairInteractionFails [x] = false := by
    intro x hx
    cases hx with
    | head _ => rfl
    | tail _ hx2 =>
      cases hx2 with
      | head _ => rfl
      | tail _ h0 => nomatch h0
  exact ⟨(hFactors [.a, .b] hAllSoloOk).trans hEmpty, rfl⟩

/-- **Pairwise Conflict Minimal Witness (`pairwise_conflict_minimal_witness`):**
`[.a, .b]` is a minimal 2-element conflict: it fails, every proper sublist (`[]`, `[.a]`, `[.b]`)
passes, and singleton bisection returns `none`. -/
theorem pairwise_conflict_minimal_witness :
    pairInteractionFails [.a, .b] = true ∧
    (pairInteractionFails [] = false ∧
     ∀ x, x ∈ ([.a, .b] : List PairItem) → pairInteractionFails [x] = false) ∧
    bisectFault pairInteractionFails 1 [.a, .b] = none := by
  refine ⟨rfl, ⟨rfl, ?_⟩, rfl⟩
  intro x hx
  cases hx with
  | head _ => rfl
  | tail _ hx2 =>
    cases hx2 with
    | head _ => rfl
    | tail _ h0 => nomatch h0

end BatchCoordination
