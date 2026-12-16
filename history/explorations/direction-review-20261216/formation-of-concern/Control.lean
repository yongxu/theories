import Evidence
import Faces

set_option autoImplicit false

namespace Concern.Reaction
universe u v w z
variable {A : Type u} {B : Type v} {Z : Type w}

/-- There is no obstruction at all if the representation may be filled
    in after the observation. This works simultaneously for every
    intervention, even those never tried. -/
theorem unrestricted (X : Type u) :
    ∃ r : Prop → Prop → Prop, OrderLaw r ∧
      ∀ o : Record X, (∀ x, o.picked x → ¬ o.rejected x) →
        ∃ p : X → Prop, Agrees p r o o.offered := by
  refine ⟨fun a b => b → a, ⟨fun _ h => h, fun h k t => h (k t)⟩, ?_⟩
  intro o disjoint
  refine ⟨o.picked, fun _ h _ _ _ => h, ?_⟩
  intro y hy best
  obtain ⟨x,hx⟩ := o.somePick
  exact disjoint y (best x (o.pickOffered hx) hx) hy

/-- A finite experiment may transform the preparation before reading
    it. A transformation may even erase the prior records. -/
structure Apparatus (A : Type u) (B : Type v) (U : Type w) (D : Type z) where
  step : U → Trace A B → Trace A B
  report : Trace A B → Bool → D

variable {U : Type w} {D : Type z}

def answers (m : Apparatus A B U D) (h : Trace A B) (port : Bool) (us : List U) :=
  m.report (us.foldl (fun t u => m.step u t) h) port

/-- An independently checkable local condition on readings and transitions.
    Nothing here refers to the decision or its outcome. -/
structure SeparateTests (m : Apparatus A B U D) : Prop where
  observe : ∀ h k, Same h k → ∀ side, m.report h side = m.report k side
  change : ∀ h k, Same h k → ∀ u, Same (m.step u h) (m.step u k)

theorem trace_control {m : Apparatus A B U D} (law : SeparateTests m)
    {h k : Trace A B} (same : Same h k) (side : Bool) (us : List U) :
    answers m h side us = answers m k side us := by
  induction us generalizing h k with
  | nil => exact law.observe _ _ same side
  | cons u us ih => exact ih (law.change _ _ same u)

/-- The admissible inputs may be inferred in any way, allowing information
    from every finite test. Equal answers only constrain the inputs, not
    what relation the comparison should use. -/
def UsesOnly (m : Apparatus A B U D) (input : Trace A B → Bool → Z) :=
  ∀ h k side, (∀ us, answers m h side us = answers m k side us) →
    input h side = input k side

/-- One explicit sufficient observation convention. This is an interpretation
    of a physical outcome, not a theorem equating survival and preference.
    Both alternatives are verified available. Only a strict result is coded. -/
def strict (winner : Bool) : Record Bool where
  offered _ := True
  picked x := x = winner
  rejected x := x ≠ winner
  somePick := ⟨winner,rfl⟩
  pickOffered := fun _ => trivial
  rejectOffered := fun _ => trivial

/-- The transfer from the earlier general result uses the same two actual
    alternatives before and after, not a new label for each of their runs. -/
theorem separate_refuted {m : Apparatus A B U D} (tests : SeparateTests m)
    {h k : Trace A B} (same : Same h k)
    {input : Trace A B → Bool → Z} (only : UsesOnly m input)
    {r : Z → Z → Prop} (law : OrderLaw r)
    (early : Agrees (input h) r (strict true) (strict true).offered)
    (late : Agrees (input k) r (strict false) (strict false).offered) :
    False :=
  clamp_refutes (early := strict true) (late := strict false) (x := false) (y := true)
    law (only h k false (trace_control tests same false))
    (only h k true (trace_control tests same true)) rfl trivial rfl (by intro h; cases h) early late

/-- More informative than the unrestricted construction: the same fixed
    order on *pre-collision* pulse counts works before and after every
    change, even though winner identities can reverse. -/
def amount (p : Pulses) (side : Bool) := if side then p.l else p.r

theorem fixed_amount (p : Pulses) :
    (Left p → Agrees (amount p) (· ≥ ·) (strict true) (strict true).offered) ∧
    (Right p → Agrees (amount p) (· ≥ ·) (strict false) (strict false).offered) := by
  simp only [left_iff,right_iff,diff,Agrees,strict]
  constructor
  · intro h
    constructor
    · rintro _ rfl y _
      cases y <;> simp [amount] <;> omega
    · intro y hy best
      have h' := best true trivial
      cases y <;> simp [amount] at * <;> omega
  · intro h
    constructor
    · rintro _ rfl y _
      cases y <;> simp [amount] <;> omega
    · intro y hy best
      have h' := best false trivial
      cases y <;> simp [amount] at * <;> omega


/-- A proposed fixed comparison must actually explain the strict physical
    results wherever both sides can run in isolation. -/
def Explains (run : Trace A B → Pulses) (input : Trace A B → Bool → Z)
    (r : Z → Z → Prop) :=
  ∀ t, Both (run t) →
    (Left (run t) → Agrees (input t) r (strict true) (strict true).offered) ∧
    (Right (run t) → Agrees (input t) r (strict false) (strict false).offered)

theorem coupled_explanation (run : Trace A B → Pulses) :
    Explains run (fun h => amount (run h)) (· ≥ ·) := fun h _ => fixed_amount (run h)

variable [DecidableEq A] [DecidableEq B]

/-- A comparison restricted to separately tested facts cannot reproduce
    a physical change produced by re-pairing alone. -/
theorem no_separate_explanation (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d)
    (h : Trace A B) (n : Nat)
    (even : diff (evoke a b d ((a,b)::(c,d)::h)) = 0)
    (reserve : Both (evoke a b d h))
    {m : Apparatus A B U D} (tests : SeparateTests m)
    {input : Trace A B → Bool → Z} (only : UsesOnly m input)
    {r : Z → Z → Prop} (law : OrderLaw r) :
    ¬ Explains (fun t => test (ongoing n) (evoke a b d t)) input r := by
  intro fit
  obtain ⟨same,⟨first,last⟩,⟨won,_⟩,lost,_⟩ := recruit a c b d ac bd h n even reserve
  have openPorts : ∀ p, Both p → Both (test (ongoing n) p) := by
    intro p ok
    simp only [Both, test, mix, ongoing] at *
    omega
  exact separate_refuted tests same only law
    ((fit _ (openPorts _ first)).1 won) ((fit _ (openPorts _ last)).2 lost)

end Concern.Reaction
