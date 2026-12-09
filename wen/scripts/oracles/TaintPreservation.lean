open TaintPreservation

example : ∀ (Γ : Scope) (e : Expr), WellTypedLowerable Γ e →
    ∃ (a : AnfExpr), lower_all Γ e = Except.ok a ∧ le_taint (expr_eff Γ e) (anf_eff a) :=
  @taint_preserved_across_erasure_and_lowering

example : ∀ (Γ : Scope) (e : Expr), WellTypedLowerable Γ e →
    ∃ (a : AnfExpr), lower_all Γ e = Except.ok a ∧ le_taint (expr_eff Γ e) (anf_eff a) :=
  @«污点降维不失»

example : ∀ (Γ : Scope) (e : Expr) (a : AnfExpr), WellTypedLowerable Γ e →
    expr_eff Γ e = cleanS1 → lower_all Γ e = Except.ok a → anf_eff a = cleanS1 :=
  @clean_s1_preserved_across_lowering

-- State the counterexample directly, including the source, its S2 offer, the
-- erased target and the failed subset obligation. Unfolding DropsOffer to True
-- or interchanging two bugs must invalidate these signatures.
private def expectedDrop (m : Lowering) (ctx : Scope) (term : Expr) : Prop :=
  (∃ t, infer ctx term = some t) ∧ expr_eff ctx term = ⟨.S2, [7], []⟩ ∧
  ∃ a, lowerWith m ctx term = Except.ok a ∧ anf_eff a = ⟨.S1, [], []⟩ ∧
    ¬ le_taint (expr_eff ctx term) (anf_eff a)

example : expectedDrop .dropCapture [(3, ⟨.nat, ⟨.S2, [7], []⟩⟩)]
    (.lam 0 ⟨.nat, cleanS1⟩ [3] (.var 3)) := @refute_mutant_closure_capture_drop

example : expectedDrop .dropDeadLet []
    (.letE 0 ⟨.proof, cleanS1⟩ (.proof ⟨.S2, [7], []⟩) (.lit 0)) :=
  @refute_mutant_dead_let_drop

example : expectedDrop .dropPropArg []
    (.app .proof (.lam 0 ⟨.proof, cleanS1⟩ [] (.lit 0)) (.proof ⟨.S2, [7], []⟩)) :=
  @refute_mutant_erased_prop_arg_drop

-- Exercise a binder whose type alone carries an offer. Inspect the output of
-- lowering independently of expr_eff, so erasing it from both traversals fails.
example : ∃ a, lower_all [] (.lam 2 ⟨.nat, ⟨.S2, [11], []⟩⟩ [] (.lit 42)) = .ok a ∧
    anf_eff a = ⟨.S2, [11], []⟩ := ⟨_, rfl, rfl⟩

example : lower_all [] (.var 9) = .error .illTyped := rfl
example : lower_all [] (.proof ⟨.U, [], []⟩) = .error .illTyped := rfl
example : ¬ le_taint ⟨.S2, [1], []⟩ ⟨.S3, [2], []⟩ := by
  intro h
  have miss := h.2.1 1 (.head [])
  cases miss with
  | tail _ rest => exact List.not_mem_nil rest
example : ¬ le_taint ⟨.S1, [], [0]⟩ ⟨.S3, [0], []⟩ :=
  fun h => List.not_mem_nil (h.2.2 0 (.head []))
example : ¬ le_taint cleanS1 ⟨.U, [], []⟩ := fun h => h
example : ¬ le_taint ⟨.U, [], []⟩ cleanS1 := fun h => nomatch h

#print axioms TaintPreservation.taint_preserved_across_erasure_and_lowering
#print axioms TaintPreservation.«污点降维不失»
#print axioms TaintPreservation.clean_s1_preserved_across_lowering
#print axioms TaintPreservation.refute_mutant_closure_capture_drop
#print axioms TaintPreservation.refute_mutant_dead_let_drop
#print axioms TaintPreservation.refute_mutant_erased_prop_arg_drop
