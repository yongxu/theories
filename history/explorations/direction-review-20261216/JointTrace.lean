import DistributedReturn
import FocusHandoff

/-!
# What a successor can learn from two draws

After the proved tick-6 return at B, the groups at −8 and −4 each lose
one light. True means the drawer chose the end facing the other group.
The phase is public. The successor has neither an action log nor a prior
reading. No further action takes place before the specified repair.

The four histories first leave two separate traces. The same physical
rule then keeps just the conjunction, twice. Erasing a reading below
means withholding it from the reader, not removing a physical site.
-/

namespace JointTrace

open Dao.Core.LocalRegeneration ReturnSupport PlacementTable OtherWrite DistributedReturn

def left (b : Bool) : Int := if b then -6 else -7
def right (b : Bool) : Int := if b then -5 else -4
def pickL (b x : Bool) := if x then left b else outlet b
def pickR (b y : Bool) := if y then right b else if b then (-2 : Int) else -3

private def base (b : Bool) : State :=
  light (second b B) (if b then [-9,-6] else [-8,-7])

private theorem full (b r s : Bool) : Same (six b r B s) (base b) := by
  apply (optimal b r B s).2.1.trans
  intro i
  unfold goal base light
  rw [secondEq]

/-- Holes are indexed by the *current* phase. Other sites stay on the B orbit. -/
def holes (b l r : Bool) : State := fun i =>
  if i = left b then !l else if i = right b then !r else base b i

def seven (b r s x y : Bool) : State :=
  step (remove [pickL b x, pickR b y] (six b r B s))

def eight (b r s x y : Bool) : State := step (seven b r s x y)

/-- Both cuts are real. At tick 7 each facing end records the opposite choice. -/
theorem cross (b r s x y : Bool) :
    six b r B s (pickL b x) = true ∧ six b r B s (pickR b y) = true ∧
    Same (seven b r s x y) (holes (!b) y x) := by
  have h := full b r s
  refine ⟨(h _).trans ?_, (h _).trans ?_, (h.remove _).step.trans ?_⟩
  · cases b <;> cases x <;> rfl
  · cases b <;> cases y <;> rfl
  · cases b <;> cases x <;> cases y <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | 2 | 3 | _+4 => rfl

/-- The two sites need no message store or additional computation between ticks. -/
theorem collapse (b l r : Bool) :
    Same (step (holes b l r)) (holes (!b) (r && l) (r && l)) := by
  cases b <;> cases l <;> cases r <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | 1 | 2 | 3 | _+4 => rfl

theorem joint (b r s x y : Bool) :
    Same (eight b r s x y) (holes b (x && y) (x && y)) := by
  apply (cross b r s x y).2.2.step.trans
  cases b <;> exact collapse _ _ _

/-- All four histories remain distinguishable at seven. One person's own
choice and the local reading also suffice to recover both choices. -/
theorem firstRead (b r s x y : Bool) :
    (!(seven b r s x y (left (!b)))) = y ∧
    (!(seven b r s x y (right (!b)))) = x := by
  rw [(cross b r s x y).2.2, (cross b r s x y).2.2]
  cases b <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

/-- An arbitrary single site and an arbitrary decoder at seven do not suffice. -/
theorem oneTooEarly (b r s : Bool) (i : Int) (f : Bool → Bool) :
    ¬ ∀ x y, f (seven b r s x y i) = (x && y) := by
  intro ok
  have read (x y) : f (holes (!b) y x i) = (x && y) :=
    (congrArg f ((cross b r s x y).2.2 i).symm).trans (ok x y)
  by_cases h : i = left (!b)
  · have a := read false true
    have c := read true true
    unfold holes at a c
    rw [if_pos h] at a c
    exact Bool.noConfusion (a.symm.trans c)
  · have a := read true false
    have c := read true true
    unfold holes at a c
    rw [if_neg h] at a c
    exact Bool.noConfusion (a.symm.trans c)

/-- Three histories have exactly the same whole line at eight. The last
distinction remains on the line through any number of unforced steps. -/
theorem retained (b r s x y : Bool) (n : Nat) :
    ∃ p, Same (evolve (eight b r s x y) n) (holes p (x && y) (x && y)) := by
  induction n with
  | zero => exact ⟨b, joint b r s x y⟩
  | succ n ih =>
    obtain ⟨p, h⟩ := ih
    refine ⟨!p, h.step.trans ?_⟩
    cases x <;> cases y <;> exact collapse _ _ _

/-- The action is a paid attempt to light the left facing site. In particular
an unconditional write also restores the line, but incurs an avoidable cost. -/
def finish (b : Bool) (t : State) (pay : Bool) : State :=
  step (if pay then light t [left b] else t)

theorem restores (b r s x y pay : Bool) :
    Same (finish b (eight b r s x y) pay) (goal (!b) B) ↔
      ((x && y) = false ∨ pay = true) := by
  have h := joint b r s x y
  have run : Same (finish b (eight b r s x y) pay)
      (finish b (holes b (x && y) (x && y)) pay) := by
    apply Same.step
    cases pay
    · exact h
    · exact fun i => congrArg (fun v => v || [left b].contains i) (h i)
  have ref : Same (goal (!b) B) (base (!b)) := by
    intro i
    unfold goal base light
    rw [secondEq]
  constructor
  · intro ok
    have e := (run.symm.trans (ok.trans ref)) (left (!b))
    cases x <;> cases y <;> cases pay
    all_goals first | exact Or.inl rfl | exact Or.inr rfl |
      (cases b <;> exact Bool.noConfusion e)
  · intro ok
    apply run.trans
    apply Same.trans _ ref.symm
    cases pay
    · rcases ok with no | bad
      · rw [no]
        cases b <;> refine checked rfl ?_ <;> intro n <;>
          match n with | 0 | 1 | 2 | 3 | _+4 => rfl
      · exact Bool.noConfusion bad
    · cases b <;> cases (x && y) <;> refine checked rfl ?_ <;> intro n <;>
        match n with | 0 | 1 | 2 | 3 | _+4 => rfl

theorem leastWrite (b r s x y : Bool) :
    let t := eight b r s x y
    let act := !(t (left b))
    act = (x && y) ∧ Same (finish b t act) (goal (!b) B) ∧
    ∀ pay, Same (finish b t pay) (goal (!b) B) → act.toNat ≤ pay.toNat := by
  intro t act
  have eq : act = (x && y) := by
    unfold act t
    rw [joint b r s x y]
    cases b <;> cases x <;> cases y <;> rfl
  rw [eq]
  refine ⟨rfl, (restores b r s x y _).mpr ?_, ?_⟩
  · cases (x && y)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro pay ok
    rcases (restores b r s x y pay).mp ok with h | h
    · rw [h]; exact Nat.zero_le _
    · rw [h]; cases (x && y) <;> decide

/-! The records in FocusHandoff now come from actual sites, not a supplied code. -/
open FocusHandoff

abbrev Choices := Bool × Bool
def ports (b : Bool) (t : State) (j : Fin 2) : Bool :=
  t (if j.val = 0 then left b else right b)

def early (b r s : Bool) (z : Choices) := ports (!b) (seven b r s z.1 z.2)
def late (b r s : Bool) (z : Choices) := ports b (eight b r s z.1 z.2)
def need (z : Choices) (_ : Unit) := z.1 && z.2
def identityOfChoice (z : Choices) (first : Bool) := if first then z.1 else z.2

private theorem lateValue (b r s : Bool) (z : Choices) (i : Fin 2) :
    late b r s z i = !(need z ()) := by
  unfold late ports
  rw [joint]
  cases h : i.val with
  | zero => cases b <;> rfl
  | succ n => cases b <;> rfl

/-- A reading may be withheld, and the successor knows which one. The answer
needed for least cost becomes more robust while attribution becomes impossible
even with both readings. This concerns information, not physical fault tolerance. -/
theorem tradeoff (b r s : Bool) :
    ¬ Exact (fun _ => ()) (early b r s) need 1 ∧
    Exact (fun _ => ()) (late b r s) need 1 ∧
    ¬ Exact (fun _ => ()) (late b r s) identityOfChoice 0 := by
  have dist (u v : Choices) :
      distance (late b r s u) (late b r s v) =
        if need u () = need v () then 0 else 2 := by
    unfold distance
    rw [weight, weight, weight]
    unfold differences
    rw [lateValue, lateValue, lateValue, lateValue]
    cases need u () <;> cases need v () <;> rfl
  refine ⟨?_, (handoffIff _ _ _ _).mpr ?_, ?_⟩
  · intro ok
    have far := (handoffIff _ _ _ _).mp ok (true,true) (true,false) rfl () Bool.noConfusion
    have short : distance (early b r s (true,true)) (early b r s (true,false)) = 1 := by
      unfold distance
      rw [weight, weight, weight]
      unfold differences early ports
      rw [(cross b r s true true).2.2, (cross b r s true false).2.2,
        (cross b r s true true).2.2, (cross b r s true false).2.2]
      cases b <;> rfl
    rw [short] at far
    exact Nat.not_succ_le_self _ far
  · intro x y _ q diff
    rw [dist, if_neg diff]
    exact Nat.le_refl _
  · intro ok
    have far := (handoffIff _ _ _ _).mp ok (true,false) (false,true) rfl true Bool.noConfusion
    rw [dist, if_pos (show need (true,false) () = need (false,true) () from rfl)] at far
    exact Nat.not_succ_le_zero _ far

#print axioms tradeoff

#print axioms cross
#print axioms collapse
#print axioms joint
#print axioms firstRead
#print axioms oneTooEarly
#print axioms retained
#print axioms restores
#print axioms leastWrite

end JointTrace
