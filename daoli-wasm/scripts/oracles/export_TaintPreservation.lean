-- The export re-declares the logical connectives inside DaoliKernelExport.
-- Use those constructors to specify the caller's entire expected root.
open DaoliKernelExport.Erase

example : ∀ (Γ : Scope) (e : Expr), WellTypedLowerable Γ e →
    DaoliKernelExport.Exists AnfExpr (fun a =>
      DaoliKernelExport.And
        (DaoliKernelExport.Eq Result (lower_all Γ e) (Result.ok a))
        (le_taint (expr_eff Γ e) (anf_eff a))) :=
  @DaoliKernelExport.Erase.taint_preserved_across_erasure_and_lowering

#print axioms DaoliKernelExport.Erase.taint_preserved_across_erasure_and_lowering

-- Check the exported computation on symbolic effects. An operand really
-- disappears in each erased form; its effect and the binder's effect survive.
example (b v : Effect) (x : DaoliKernelExport.Nat) :
    lowerTree _ (Source.letE x Ty.proof b v clean (Source.evidence v) (Source.lit x)) =
      Anf.deadLet b v clean (Anf.lit x) := rfl

example (f v : Effect) (callee : Source f) :
    lowerTree _ (Source.app Ty.proof f v callee (Source.evidence v)) =
      Anf.call0 f v (lowerTree f callee) := rfl

example (b c : Effect) (x : DaoliKernelExport.Nat) (xs : DaoliKernelExport.List DaoliKernelExport.Nat) :
    lowerTree _ (Source.lam x b clean c xs (Source.lit x)) =
      Anf.closure x xs c b clean (Anf.lit x) := rfl

example (f a : Effect) (callee : Source f) (arg : Source a) :
    lowerTree _ (Source.app Ty.value f a callee arg) =
      Anf.call1 f a (lowerTree f callee) (lowerTree a arg) := rfl
