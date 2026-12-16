import AtAnyRadius

/-! The observer may also remember which product its own event affected. Restricting the admissible encounters and receiving a direct notice are two ways to remove an ambiguity. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {n : ℕ} {allow hears : Call H → Bool}

def silentPart (allow hears : Call H → Bool) (f : Call H) := allow f && !(hears f)

def told (hears : Call H → Bool) (f : Call H) :=
  if hears f then some (child f) else none

def answersWithNotice (allow hears : Call H → Bool)
    (rule : Option H → Reports H n → Bool) (s : Scene H) (e : Call H) (x : H) :=
  (rule none (readings s e n) = true ↔ x ∉ s.here) ∧
  ∀ f, allow f = true → enabled s.here f.1 f.2 → Ready (act s f) e →
    (rule (told hears f) (readings (act s f) e n) = true ↔ x ∉ (act s f).here)

def defaultIfQuiet (x : H) (rule : Reports H n → Bool) : Option H → Reports H n → Bool
  | none => rule
  | some y => fun _ => decide (y = x)

theorem reduceToQuiet (live : x ∈ s.here) :
    (∃ rule : Option H → Reports H n → Bool, answersWithNotice allow hears rule s e x) ↔
    ∃ rule : Reports H n → Bool, withdrawnBy (silentPart allow hears) rule s e x := by
  constructor
  · rintro ⟨rule,g⟩
    refine ⟨rule none,g.1,?_⟩
    intro f p h r
    simp only [silentPart,Bool.and_eq_true,Bool.not_eq_true'] at p
    simpa only [told,p.2,Bool.false_eq_true,if_false] using g.2 f p.1 h r
  rintro ⟨rule,g⟩
  refine ⟨defaultIfQuiet x rule,g.1,?_⟩
  intro f p h r
  rw [told]
  split
  · rw [defaultIfQuiet,decide_eq_true_eq,goneJustNow live h]
  next no =>
    exact g.2 f (by simp [silentPart,p,no]) h r

theorem thoseTheyMiss (a : Sound s) (ready : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) :
    (∃ rule : Option H → Reports H n → Bool, answersWithNotice allow hears rule s e x) ↔
      testBefore (silentPart allow hears) s e n x :=
  (reduceToQuiet live).trans (anyRule a ready live far)

def participating (e f : Call H) := decide (touches e.1 f ∨ touches e.2 f)

theorem firsthand (a : Sound s) (ready : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e 1) :
    (∃ rule : Option H → Reports H 0 → Bool,
       answersWithNotice allow (participating e) rule s e x) ↔
      ∀ f ∈ causes s x, allow f = true → participating e f = true := by
  rw [thoseTheyMiss a ready live far]
  constructor
  · intro g f c h
    by_contra no
    have inRange := (g f c (by simp [silentPart,h,no])).1
    simp only [incidentTo,layer,pair,mem_insert,mem_singleton] at inRange
    apply no
    rw [participating,decide_eq_true_eq]
    unfold touches;tauto
  intro g f c h
  have yes := (Bool.and_eq_true _ _).mp h
  simpa only [g f c yes.1,Bool.not_true,Bool.false_eq_true] using yes.2

end Composite.Ties.Returns
