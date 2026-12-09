-- Append to the two independently checked models, in either source order.
namespace TaintCorrespondence
open TaintPreservation

private def regular (a : TaintEffect) : Erase.Effect
  | .level2 => 2 ≤ rank a.stratum
  | .level3 => 3 ≤ rank a.stratum
  | .reading => False
  | .offer i => i ∈ a.offers
  | .effectVar i => i ∈ a.effVars

private def reading : Erase.Effect
  | .level2 | .level3 => False
  | .reading => True
  | .offer _ | .effectVar _ => False

def keys (a : TaintEffect) : Erase.Effect :=
  if a.stratum == .U then reading else regular a

private theorem regular_le (a b : TaintEffect) (h : rank a.stratum ≤ rank b.stratum ∧
    (∀ i, i ∈ a.offers → i ∈ b.offers) ∧ (∀ i, i ∈ a.effVars → i ∈ b.effVars)) :
    Erase.le_taint (regular a) (regular b) := by
  refine ⟨fun v => v, ?_⟩
  intro key value
  cases key with
  | level2 | level3 => exact Nat.le_trans value h.1
  | reading => exact value
  | offer i => exact h.2.1 i value
  | effectVar i => exact h.2.2 i value

/-- Rank, the separate finite ID sets and the isolation of U have the same
    order in both representations. U annotations can even carry malformed
    metadata here: the kernel order deliberately ignores that data at U/U. -/
theorem order_iff (a b : TaintEffect) :
    le_taint a b ↔ Erase.le_taint (keys a) (keys b) := by
  cases a with
  | mk s os vs =>
    cases b with
    | mk t ps ws =>
      constructor
      · intro h
        cases s <;> cases t <;> first
          | exact regular_le _ _ h
          | exact False.elim h
          | exact ⟨fun v => v, fun _ v => v⟩
          | exact nomatch h
      · intro h
        cases s <;> cases t <;> first
          | rfl
          | exact False.elim (h.1 True.intro)
          | exact False.elim (h.2 .reading True.intro)
          | refine ⟨?_, fun i => h.2 (.offer i), fun i => h.2 (.effectVar i)⟩
            first
              | exact Nat.le_refl _
              | exact Nat.le_succ _
              | exact Nat.le_succ_of_le (Nat.le_succ _)
              | exact h.2 .level2 (Nat.le_refl 2)
              | exact h.2 .level3 (Nat.le_refl 3)


private theorem found {x : Nat} (xs : List Nat) (h : xs.contains x = true) : x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change (match x == y with | true => true | false => ys.contains x) = true at h
    cases heq : x == y with
    | false => rw [heq] at h; exact .tail _ (ih h)
    | true => cases (of_decide_eq_true (p := x = y) heq); exact .head _

private theorem split_mem {x y : Nat} {ys : List Nat} (h : x ∈ y :: ys) : x = y ∨ x ∈ ys := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

private theorem push_spec (x y : Nat) (xs : List Nat) :
    (x ∈ (if xs.contains y then xs else y :: xs)) ↔ x = y ∨ x ∈ xs := by
  split
  · rename_i h
    exact ⟨Or.inr, fun h' => h'.elim (fun eq => eq ▸ found xs h) id⟩
  · exact ⟨split_mem, fun h => h.elim (fun eq => eq ▸ List.Mem.head _) (.tail _)⟩

private theorem union_spec (x : Nat) (xs ys : List Nat) :
    x ∈ TaintPreservation.unionIds xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction ys generalizing xs with
  | nil => exact ⟨Or.inl, fun h => h.elim id (fun miss => False.elim (List.not_mem_nil miss))⟩
  | cons y ys ih =>
    let zs := if xs.contains y then xs else y :: xs
    change (x ∈ TaintPreservation.unionIds zs ys) ↔ _
    constructor
    · intro h
      cases (ih zs).mp h with
      | inr tail => exact .inr (.tail _ tail)
      | inl head =>
        cases (push_spec x y xs).mp head with
        | inl eq => exact .inr (eq ▸ List.Mem.head _)
        | inr mem => exact .inl mem
    · intro h
      apply (ih zs).mpr
      cases h with
      | inl head => exact .inl ((push_spec x y xs).mpr (.inr head))
      | inr tail =>
        cases split_mem tail with
        | inl eq => exact .inl ((push_spec x y xs).mpr (.inl eq))
        | inr rest => exact .inr rest


def Logical (a : TaintEffect) : Prop :=
  match a.stratum with
  | .S1 => a.offers = []
  | .S2 | .S3 => True
  | .U => False

private theorem orLeft {P Q : Prop} (h : Q → P) : P ↔ P ∨ Q :=
  ⟨Or.inl, fun b => b.elim id h⟩
private theorem orRight {P Q : Prop} (h : P → Q) : Q ↔ P ∨ Q :=
  ⟨Or.inr, fun b => b.elim h id⟩

theorem join_corresponds (a b : TaintEffect) (left : Logical a) (right : Logical b) :
    ∀ k, keys (join a b) k ↔ Erase.join (keys a) (keys b) k := by
  cases a with
  | mk s os vs =>
    cases b with
    | mk t ps ws =>
      cases s <;> cases t <;> first
        | exact False.elim left
        | exact False.elim right
        | skip
      all_goals
        try (change os = [] at left; subst os)
        try (change ps = [] at right; subst ps)
        intro k
        cases k <;> first
          | exact union_spec _ _ _
          | apply orLeft
            intro h
            first | exact h | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.le_trans h (Nat.le_succ _)
          | apply orRight
            intro h
            first | exact h | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.le_trans h (Nat.le_succ _)


def SameEffects (a : TaintEffect) (q : Erase.Effect) : Prop := ∀ k, keys a k ↔ q k

/-- Once a resolved source tree represents the same incoming effect, the two
    checked compilers return results representing the same outgoing effect.
    The caller supplies the correspondence between source effects. -/
theorem lowering_preserves_correspondence (Γ : Scope) (e : Expr) (s : Erase.Scope) (t : Erase.Expr)
    (typed : WellTypedLowerable Γ e) (resolved : Erase.WellTypedLowerable s t)
    (related : SameEffects (expr_eff Γ e) (Erase.expr_eff s t)) :
    ∃ a b, lower_all Γ e = .ok a ∧ Erase.lower_all s t = .ok b ∧
      SameEffects (anf_eff a) (Erase.anf_eff b) := by
  obtain ⟨ty, h⟩ := typed
  obtain ⟨b, hb, _⟩ := Erase.taint_preserved_across_erasure_and_lowering s t resolved
  cases hb
  refine ⟨TaintPreservation.lowerTree .checked Γ e, _, ?_, rfl, ?_⟩
  · unfold lower_all lowerWith
    rw [h]
  · rw [TaintPreservation.effects_agree]
    cases resolved with
    | checked q tree t typed _ =>
      change SameEffects _ (Erase.codeEffect (Erase.lowerTree q tree))
      rw [Erase.typed_effect typed]
      exact related

inductive Fixture where
  | closure | deadLet | erasedArg

def named : Fixture → Scope × Expr
  | .closure => (captureScope, captureExpr)
  | .deadLet => ([], deadExpr)
  | .erasedArg => ([], argumentExpr)

private def q := keys V
private def natSlots : Erase.Scope := fun x =>
  .bind .value (if x == 3 then q else Erase.clean)
private def proofSlots : Erase.Scope := fun _ => .bind .proof Erase.clean

private def captured := Erase.capture_eff natSlots [3]
private def closureTree := Erase.Source.lam 0 Erase.clean q captured [3] (.var 3 .value q)
private def deadTree := Erase.Source.letE 0 .proof Erase.clean q Erase.clean
  (.evidence q) (.lit 0)
private def unusedParam := Erase.Source.lam 0 Erase.clean Erase.clean Erase.clean [] (.lit 0)
private def argTree := Erase.Source.app .proof _ q unusedParam (.evidence q)

def resolved : Fixture → Erase.Scope × Erase.Expr
  | .closure => (natSlots, .resolved _ closureTree)
  | .deadLet => (proofSlots, .resolved _ deadTree)
  | .erasedArg => (proofSlots, .resolved _ argTree)

/-- Both source typing judgments and the correspondence premise are inhabited
    on the concrete inputs used to refute the three lowering mutants. -/
theorem three_sources_correspond (f : Fixture) :
    WellTypedLowerable (named f).1 (named f).2 ∧
    Erase.WellTypedLowerable (resolved f).1 (resolved f).2 ∧
    SameEffects (expr_eff (named f).1 (named f).2) (Erase.expr_eff (resolved f).1 (resolved f).2) := by
  cases f with
  | closure =>
    refine ⟨refute_mutant_closure_capture_drop.1, .checked _ _ (.arrow .value .value) ?_ ?_, ?_⟩
    · exact .lam rfl (.var _ _ _ rfl rfl)
    · intro h
      rcases h with (h | h) | (h | h) <;> exact h
    · intro k
      exact ⟨fun h => .inl (.inl h), fun h =>
        h.elim (fun v => v.elim id False.elim) (fun v => v.elim False.elim id)⟩
  | deadLet =>
    refine ⟨refute_mutant_dead_let_drop.1, .checked _ _ .value ?_ ?_, ?_⟩
    · exact .letE rfl (.evidence _) (.lit _)
    · intro h
      rcases h with h | (h | h) <;> exact h
    · intro k
      exact ⟨fun h => .inr (.inl h), fun h => h.elim False.elim (fun v => v.elim id False.elim)⟩
  | erasedArg =>
    refine ⟨refute_mutant_erased_prop_arg_drop.1, .checked _ _ .value ?_ ?_, ?_⟩
    · exact .app (.lam rfl (.lit _)) (.evidence _)
    · intro h
      rcases h with (h | (h | h)) | h <;> exact h
    · intro k
      exact ⟨fun h => .inr h, fun h => h.elim
        (fun v => v.elim False.elim (fun w => w.elim False.elim False.elim)) id⟩

end TaintCorrespondence

-- Signatures are restated without the SameEffects abbreviation, so replacing
-- the relation with an empty observation would invalidate this check.
example : ∀ a b : TaintPreservation.TaintEffect, TaintPreservation.le_taint a b ↔
    Erase.le_taint (TaintCorrespondence.keys a) (TaintCorrespondence.keys b) :=
  @TaintCorrespondence.order_iff

example : ∀ (Γ : TaintPreservation.Scope) (e : TaintPreservation.Expr)
    (s : Erase.Scope) (t : Erase.Expr),
    TaintPreservation.WellTypedLowerable Γ e → Erase.WellTypedLowerable s t →
    (∀ k, TaintCorrespondence.keys (TaintPreservation.expr_eff Γ e) k ↔ Erase.expr_eff s t k) →
    ∃ a b, TaintPreservation.lower_all Γ e = .ok a ∧ Erase.lower_all s t = .ok b ∧
      (∀ k, TaintCorrespondence.keys (TaintPreservation.anf_eff a) k ↔ Erase.anf_eff b k) :=
  @TaintCorrespondence.lowering_preserves_correspondence

open TaintCorrespondence in
example : ∀ f : Fixture,
    TaintPreservation.WellTypedLowerable (named f).1 (named f).2 ∧
    Erase.WellTypedLowerable (resolved f).1 (resolved f).2 ∧
    ∀ k, keys (TaintPreservation.expr_eff (named f).1 (named f).2) k ↔
      Erase.expr_eff (resolved f).1 (resolved f).2 k :=
  @TaintCorrespondence.three_sources_correspond

open TaintPreservation TaintCorrespondence in
example : ∀ x y : TaintEffect,
    (match x.stratum with | .S1 => x.offers = [] | .S2 | .S3 => True | .U => False) →
    (match y.stratum with | .S1 => y.offers = [] | .S2 | .S3 => True | .U => False) →
    ∀ k, keys (join x y) k ↔ Erase.join (keys x) (keys y) k :=
  @TaintCorrespondence.join_corresponds

#print axioms TaintCorrespondence.order_iff
#print axioms TaintCorrespondence.lowering_preserves_correspondence
#print axioms TaintCorrespondence.three_sources_correspond
#print axioms TaintCorrespondence.join_corresponds
