import Deadline
import SecondHearing

/-!
Only the successor has a delivery slot. A person who subsequently
leaves can still be the sole bridge. Reversing two encounters preserves
the static contact memory, the possible votes and their costs, but makes
a correction impossible under this protocol at *any* finite deadline.
-/
set_option autoImplicit false
namespace JointDecision.Relay
open RosterRevoke Hearing SecondHearing Deadline
open OrganizationalRuleInheritance (voters)

def first (i : Nat) := i = 1 ∨ i = 2
def last (i : Nat) := i = 2 ∨ i = 3
def g := gate late 1 (deliveries [3])

theorem fired (C : Team Nat) : g C ↔ C 3 := by
  rw [g, live _ _ (show inbox (deliveries [3]) = some [3] from rfl),
    show voters late.org [3] = [3] from by decide, ← signsIff C 3]
  simp only [List.filter_cons, List.filter_nil]
  cases signs C 3 <;> decide

theorem canSee (ms : List (Nat → Prop)) (t : Nat) :
    (∃ C, Covers (pool seen (ms.take t)) (fun _ : Unit => g) C) ↔
      ∀ e, pool seen (ms.take t) 3 e := by
  constructor
  · rintro ⟨C,win,no⟩ e
    exact Classical.byContradiction fun miss =>
      no e () ((fired _).mpr ⟨(fired _).mp (win ()),miss⟩)
  · exact fun all => ⟨fun _ => True, fun _ => (fired _).mpr trivial, fun e _ can =>
      ((fired _).mp can).2 (all e)⟩

theorem forward (t : Nat) :
    (∀ e, pool seen ([first,last].take t) 3 e) ↔ 2 ≤ t := by
  cases t with
  | zero => exact ⟨fun h => False.elim (by have := h 0; simp [pool,seen] at this), by omega⟩
  | succ t =>
    cases t with
    | zero =>
      refine ⟨fun h => ?_,by omega⟩
      have := h 0
      simp [pool,exchange,first,seen] at this
    | succ =>
      refine ⟨fun _ => by omega, fun _ e => ?_⟩
      have cases' : e = 0 ∨ e = 1 := by omega
      rw [List.take_of_length_le (by simp)]
      change exchange (exchange seen first) last 3 e
      rcases cases' with rfl | rfl
      · exact .inr ⟨.inr rfl, 2, .inl rfl, .inr
          ⟨.inr rfl, 1, .inl rfl, .inl ⟨rfl,rfl⟩⟩⟩
      · exact .inl (.inl (.inr ⟨rfl,rfl⟩))

theorem reverse (t : Nat) : ¬ pool seen ([last,first].take t) 3 0 := by
  have never : ¬ exchange seen last 3 0 := by
    rintro (h | ⟨_,i,m,h⟩)
    · simp [seen] at h
    · rcases m with rfl | rfl <;> simp [seen] at h
  cases t with
  | zero => exact fun h => never (.inl h)
  | succ t =>
    cases t with
    | zero => exact never
    | succ =>
      rw [List.take_of_length_le (by simp)]
      change ¬ exchange (exchange seen last) first 3 0
      exact fun h => h.elim never (fun p => (show ¬ first 3 by simp [first]) p.1)

theorem forwardIff {can : Nat → Prop} {k : Nat} (price : ∀ t, can t ↔ k ≤ t) (due : Nat) :
    inTime seen [first,last] g agenda can due ↔ k + 2 ≤ due := by
  rw [agenda,lastChance (g := g) (anySize 1) _ _ (increases _ _ _)
    price, canSee, forward]
  omega

theorem reverseNever {can : Nat → Prop} {k : Nat} (price : ∀ t, can t ↔ k ≤ t)
    (due : Nat) : ¬ inTime seen [last,first] g agenda can due := by
  rw [agenda,lastChance (g := g) (anySize 1) _ _ (increases _ _ _)
    price, canSee]
  exact fun h => reverse _ (h.2 0)

/-- One rule for all backgrounds, levels of evidence and deadlines.
No local clock or estimate of the repair time occurs in the rule. -/
def clear : Poll Nat (Fin 2) := fun _ m => full m

theorem rule (r : Fin 2 → Prop) (t : Nat) :
    fires seen [first,last] g clear r t ↔ agenda r ∧ 2 ≤ t := by
  rw [fires,fired,actualRead,agendaEq,← forward t]
  exact ⟨fun yes => ⟨fun e => (yes e).2,fun e => (yes e).1⟩,
    fun ⟨on,received⟩ e => ⟨received e,on e⟩⟩

theorem uniform {can : Nat → Prop} {k : Nat} (price : ∀ t, can t ↔ k ≤ t) (due : Nat) :
    works seen [first,last] g agenda can due clear ↔ k + 2 ≤ due := by
  refine ⟨fun ok => (forwardIff price due).mp ⟨_,ok⟩,?_⟩
  intro enough
  exact ⟨fun _ _ _ fire => ((rule ..).mp fire).1,
    fun r yes => ⟨2,by omega,(rule ..).mpr ⟨yes,Nat.le_refl _⟩,(price _).mpr (by omega)⟩⟩

/-- In reverse order the same records arrive at 1. Restoring its slot
restores a timely opportunity without changing the response rule. -/
theorem otherEnd {can : Nat → Prop} {k : Nat} (price : ∀ t, can t ↔ k ≤ t)
    {due : Nat} (enough : k + 2 ≤ due) :
    works seen [last,first] (finalGate late 1 ()) agenda can due clear := by
  constructor
  · intro r t _ fire
    rw [fires,one,actualRead] at fire
    obtain ⟨_,_,all⟩ := fire
    rw [agendaEq]
    exact fun e => (all e).2
  · intro r yes
    rw [agendaEq] at yes
    refine ⟨2,by omega,?_,(price _).mpr (by omega)⟩
    rw [fires,one,actualRead]
    refine ⟨1,.inl rfl,fun e => ⟨?_,yes e⟩⟩
    change exchange (exchange seen last) first 1 e
    have which : e = 0 ∨ e = 1 := by omega
    rcases which with rfl | rfl
    · exact .inl (.inl (.inl ⟨rfl,rfl⟩))
    · exact .inr ⟨.inl rfl,2,.inr rfl,.inr ⟨.inl rfl,3,.inr rfl,.inr ⟨rfl,rfl⟩⟩⟩

open Concern.Reaction
variable (n : Nat) (z : Pulses)

def repair (k : Nat) :=
  ∃ t, Within k (Concern.Reaction.opposed false true false true n) t ∧ turn false false true z t

def addOnly (k : Nat) :=
  ∃ extra : Trace Bool Bool, extra.length ≤ k ∧
    turn false false true z (extra ++ Concern.Reaction.opposed false true false true n)

theorem costs (band : (diff z).natAbs < 2*n) (due : Nat) :
    (inTime seen [first,last] g agenda (repair n z) due ↔
      n + 1 + (diff z).natAbs / 2 + 2 ≤ due) ∧
    (inTime seen [first,last] g agenda (addOnly n z) due ↔
      2*n + (diff z).natAbs + 1 + 2 ≤ due) ∧
    ¬ inTime seen [last,first] g agenda (repair n z) due ∧
    ¬ inTime seen [last,first] g agenda (addOnly n z) due := by
  have ex := fun k => exchange_cost false true false true (by decide) (by decide) n k z band
  have ap := fun k => append_cost false true false true (by decide) (by decide) n k z
  exact ⟨forwardIff ex due,forwardIff ap due,reverseNever ex due,reverseNever ap due⟩

end JointDecision.Relay
