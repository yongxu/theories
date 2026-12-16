import Unasked

/-! Regression tests for two objections to the order of quantifiers.
    No empirical claim. The two earlier files will be distinguished by
    one later question. A private bit can only be passed with permission. -/
namespace Participation.Pooling
open Inquiry

def issuer (allowed : Bool) : Menu Bool Unit Bool Unit where
  probes := [()]
  replies := [false,true]
  step _ _ := []
  safe _ _ _ := false
  read _ _ _ := ()
  accept _ send := !send || allowed

def nextMenu : Menu (Bool × Bool) Unit Bool Unit where
  probes := [()]
  replies := [false,true]
  step _ _ := []
  safe _ _ _ := false
  read _ _ _ := ()
  accept s r := s.1 == r

def visible (s : Bool × Bool) : Option Bool := if s.2 then some s.1 else none

def trial (b : List Bool) (allowed : Bool) :=
  preserve (issuer allowed) b (fun e => [e]) (fun _ : Unit => nextMenu) visible 0 [()] 0

/-- A different decoder for each hidden world would incorrectly pass
    the union. Requiring all *possible*, never sent, redactions to pass
    would incorrectly reject a lawful, distinguishing publication. -/
theorem bothObjections :
    trial [false] false = true ∧ trial [true] false = true ∧
    trial [false,true] false = false ∧ trial [false,true] true = true := by
  decide

end Participation.Pooling
