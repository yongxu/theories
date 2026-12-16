import OnlyOneChance
import OrdersOfUse

/- Keep or remove the information that distinguishes two dates of use,
    without equating hidden states just because the choices coincide. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Receipts
open Inquiry Item Day

/-- Which candidate actually *uses* the date of withdrawal? The two
    third-day internal states still differ when it has no effect. -/
theorem needsTiming (r : Rule) :
    interchangeable (shop r) ↔ r.needsPresent = false := by
  constructor
  · intro same
    have e := same first x [x] [some y]
    have can : legal (shop r) (third true true) [x] [some y] := by
      rw [legal_cons]
      refine ⟨by simp [available,free,shop,issue],trivial⟩
    have can' : legal (shop r) (third false true) [x] [some y] := e.mp can
    have := (legal_cons.mp can').1 y rfl
    simpa [free,shop,issue] using this
  · intro h s z used q
    cases s with
    | first =>
      change legal _ (third true true) _ q ↔ legal _ (third false true) _ q
      cases q with
      | nil => exact Iff.rfl
      | cons a q =>
        rw [legal_cons,legal_cons]
        simp [shop,transition,issue,h]
    | second | third | over => exact Iff.rfl

theorem afterForgetting (r : Rule) (lost : interchangeable (shop r)) :
    (explainable r ↔ r.needsUse = true) ∧
    (∀ u, sole r u → u (some x) < u none) := by
  have h := (needsTiming r).mp lost
  constructor
  · simp [explainable,possible_iff,h]
  · intro u winner
    exact nextIsCostly (d := id) (fun _ => Nat.lt_succ_self _)
      (s := first) (used := []) (x := x) lost 0 [some y]
      ((six r waitThenTake rfl).mpr (.inl rfl)) (List.mem_cons_self ..) winner

/-- Disallow even opening a door by spending something. On a raw stock
    sheet deleting a take preserves every other opportunity. Together
    with timing-insensitivity this also excludes the last explanation. -/
theorem neither (r : Rule) (lost : interchangeable (shop r)) (skip : can r omitX) :
    ¬explainable r := by
  have e := (six r omitX rfl).mp skip
  have no : r.needsUse = false := by
    simpa [omitX,waitThenTake,resting,earlyOnly,lateOnly,moveX] using e
  rw [(afterForgetting r lost).1,no]
  decide

#print axioms needsTiming
#print axioms afterForgetting
#print axioms neither
end OrbitAudit.Stock.Dates.Receipts
