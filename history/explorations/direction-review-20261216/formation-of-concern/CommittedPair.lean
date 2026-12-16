import AReasonToWait

/- A single contract. Before signing, one may wait any number of
   periods. Signing requires payment the next period, within the same
   horizon. Afterwards nothing remains to do. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Clock.Contract

def package : Plan Bool → Prop
  | [] => True
  | none::q => package q
  | some false::some true::q => q = List.replicate q.length none
  | _ => False

theorem unchanged (p : Plan Bool) : package (none::p) ↔ package p := Iff.rfl

theorem trailing (p : Plan Bool) (ok : package p) : package (p ++ [none]) := by
  induction p with
  | nil => exact trivial
  | cons a p ih =>
    cases a with
    | none => exact ih ok
    | some z =>
      cases z with
      | true => contradiction
      | false =>
        cases p with
        | nil => contradiction
        | cons y p =>
          rcases y with _ | (_ | _)
          · contradiction
          · contradiction
          rw [package] at ok
          simp only [List.cons_append,package,List.length_append,List.length_cons,List.length_nil]
          exact (congrArg (· ++ [none]) ok).trans (List.replicate_succ' ..).symm

def take := [none,some false,some true]

theorem casesOf {q : Plan Bool} (n : q.length = 3) (ok : package q) :
    q = take ∨ q = [none,none,none] ∨ q = [some false,some true,none] := by
  match q with
  | [a,b,c] =>
    rcases a with _ | (_ | _) <;>
      rcases b with _ | (_ | _) <;>
      rcases c with _ | (_ | _) <;> simp [package,take] at *
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at n

theorem locked :
    package take ∧ ¬ mayStop package take ∧
    through id 3 ∧ 0 < gain id exampleU take ∧
    ∀ q : Plan Bool, q.length = 3 → package q → q ≠ take →
      total id exampleU q < total id exampleU take := by
  refine ⟨rfl,fun stop => ?_,?_,by decide,?_⟩
  · have h := stop [none,some false] [some true] rfl
    contradiction
  · intro k pos le
    have : k = 1 := by omega
    subst k; decide
  · intro q n ok ne
    rcases casesOf n ok with e | rfl | rfl
    · contradiction
    · decide
    · decide

#print axioms locked
end OrbitAudit.Stock.Dates.Clock.Contract
