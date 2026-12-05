import Becoming.CommonResponse

/-!
# CommonResponse Witnesses (`Becoming.CommonResponseWitnesses`)

Witness examples (`«共应之例»`) separated from `Becoming.CommonResponse` (`M1.1` L0-kernel slimming).
-/

namespace Becoming

namespace «共应之例»

/-! A reading that is not reflexive, though transitive: on one situation, nothing related, nothing
acceptable. -/
namespace NotReflexive

def E : «际» Unit := fun _ _ => False
def G : Unit → Unit → Prop := fun _ _ => False

/-- The reading is transitive: only reflexivity fails. -/
theorem trans : ∀ x y z, E x y → E y z → E x z := fun _ _ _ related _ => related

/-- Every situation has an act holding at every situation the reading relates to it. -/
theorem held_each : ∀ s, ∃ a, «承» («逆» E) (G a) s :=
  fun _ => ⟨(), fun _ related => False.elim related⟩

/-- No common response exists. -/
theorem none : ¬ ∃ J, «共应» E G J :=
  fun ⟨_, inside, covers, _⟩ => match covers () with
    | ⟨a, holds⟩ => inside a () holds

end NotReflexive

/-! A reading that is not transitive, though reflexive and symmetric: the path of four situations,
each related to itself and its neighbours; the first needs `true`, the last `false`. -/
namespace NotTransitive

inductive Point where
  | p0
  | p1
  | p2
  | p3

def E : «际» Point
  | .p0, .p0 => True
  | .p0, .p1 => True
  | .p0, .p2 => False
  | .p0, .p3 => False
  | .p1, .p0 => True
  | .p1, .p1 => True
  | .p1, .p2 => True
  | .p1, .p3 => False
  | .p2, .p0 => False
  | .p2, .p1 => True
  | .p2, .p2 => True
  | .p2, .p3 => True
  | .p3, .p0 => False
  | .p3, .p1 => False
  | .p3, .p2 => True
  | .p3, .p3 => True

/-- The reading is reflexive: only transitivity fails. -/
theorem refl : ∀ s, E s s
  | .p0 => True.intro
  | .p1 => True.intro
  | .p2 => True.intro
  | .p3 => True.intro

/-- The reading is symmetric. -/
theorem symm : ∀ x y, E x y → E y x
  | .p0, .p0, _ => True.intro
  | .p0, .p1, _ => True.intro
  | .p0, .p2, related => False.elim related
  | .p0, .p3, related => False.elim related
  | .p1, .p0, _ => True.intro
  | .p1, .p1, _ => True.intro
  | .p1, .p2, _ => True.intro
  | .p1, .p3, related => False.elim related
  | .p2, .p0, related => False.elim related
  | .p2, .p1, _ => True.intro
  | .p2, .p2, _ => True.intro
  | .p2, .p3, _ => True.intro
  | .p3, .p0, related => False.elim related
  | .p3, .p1, related => False.elim related
  | .p3, .p2, _ => True.intro
  | .p3, .p3, _ => True.intro

def G (a : Bool) : Point → Prop
  | .p0 => a = true
  | .p1 => True
  | .p2 => True
  | .p3 => a = false

/-- Every situation has an act holding at every situation the reading relates to it. -/
theorem held_each : ∀ s, ∃ a, «承» («逆» E) (G a) s
  | .p0 => ⟨true, fun b related => match b, related with
      | .p0, _ => rfl
      | .p1, _ => True.intro
      | .p2, related => False.elim related
      | .p3, related => False.elim related⟩
  | .p1 => ⟨true, fun b related => match b, related with
      | .p0, _ => rfl
      | .p1, _ => True.intro
      | .p2, _ => True.intro
      | .p3, related => False.elim related⟩
  | .p2 => ⟨false, fun b related => match b, related with
      | .p0, related => False.elim related
      | .p1, _ => True.intro
      | .p2, _ => True.intro
      | .p3, _ => rfl⟩
  | .p3 => ⟨false, fun b related => match b, related with
      | .p0, related => False.elim related
      | .p1, related => False.elim related
      | .p2, _ => True.intro
      | .p3, _ => rfl⟩

/-- No common response exists. -/
theorem none : ¬ ∃ J, «共应» E G J :=
  fun ⟨J, inside, covers, closed⟩ =>
    match covers .p0 with
    | ⟨a, holds⟩ =>
      have at3 : J a .p3 :=
        closed a .p2 .p3 (closed a .p1 .p2 (closed a .p0 .p1 holds True.intro) True.intro)
          True.intro
      have first : a = true := inside a .p0 holds
      have last : a = false := inside a .p3 at3
      Bool.noConfusion (first.symm.trans last)

end NotTransitive

/-! An act at each situation, and no common response: two situations read alike, each needing its
own act (the example of `GuardHorizon.statewise_not_uniform`). -/
namespace EachNotCommon

def G (a s : Bool) : Prop := a = s

theorem each : ∀ s, ∃ a, G a s := fun s => ⟨s, rfl⟩

theorem none : ¬ ∃ J, «共应» «一» G J :=
  fun common => match («一之共应当且仅当一应遍» true G).mp common with
    | ⟨_, all⟩ => Bool.noConfusion ((all true).symm.trans (all false))

end EachNotCommon

/-! Every two situations share an act, and no act serves all three (the example of
`ReadingLoop.PairwiseShared` and `AssurancePlans.Routes`). -/
namespace PairsNotCommon

inductive Point where
  | p
  | q
  | r

/-- An act is acceptable at a situation where it is not the act that situation names. -/
abbrev G (a s : Point) : Prop := a ≠ s

theorem pairs : ∀ s s' : Point, ∃ a, G a s ∧ G a s'
  | .p, .p => ⟨.q, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .p, .q => ⟨.r, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .p, .r => ⟨.q, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .q, .p => ⟨.r, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .q, .q => ⟨.p, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .q, .r => ⟨.p, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .r, .p => ⟨.q, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .r, .q => ⟨.p, (fun h => nomatch h), (fun h => nomatch h)⟩
  | .r, .r => ⟨.p, (fun h => nomatch h), (fun h => nomatch h)⟩

theorem none : ¬ ∃ J, «共应» «一» G J :=
  fun common => match («一之共应当且仅当一应遍» Point.p G).mp common with
    | ⟨a, all⟩ => all a rfl

end PairsNotCommon

/-! With a situation that has no act, the image is determined and no common response exists. -/
namespace NotCovering

def G : Unit → Unit → Prop := fun _ _ => False

theorem fixed : «定后» («像» («读应» (A := Unit) (fun _ : Unit => ())) («应际» G)) :=
  fun _ _ ⟨_, ⟨x, u, _, r, _⟩, _⟩ =>
    match x, u, r with
    | Sum.inl _, Sum.inr _, r => False.elim r
    | Sum.inl _, Sum.inl _, r => False.elim r
    | Sum.inr _, _, r => False.elim r

theorem none : ¬ ∃ J, «共应» (fun s s' : Unit => (fun _ => ()) s = (fun _ => ()) s') G J :=
  fun ⟨_, inside, covers, _⟩ => match covers () with
    | ⟨a, holds⟩ => inside a () holds

end NotCovering

/-! With two acts at one situation, a common response exists while situations read alike have
different acts. -/
namespace NotOne

def G : Bool → Unit → Prop := fun _ _ => True

theorem common : ∃ J, «共应» (fun s s' : Unit => (fun _ => ()) s = (fun _ => ()) s') G J :=
  ⟨G, fun _ _ g => g, fun _ => ⟨true, True.intro⟩, fun _ _ _ g _ => g⟩

theorem differ : ¬ ∀ s s' : Unit, ∀ a a' : Bool, (fun _ => ()) s = (fun _ => ()) s' →
    G a s → G a' s' → a = a' :=
  fun lumped => Bool.noConfusion (lumped () () true false rfl True.intro True.intro)

end NotOne

/-! With situations and acts on one carrier, the image along the reading is determined and no
common response exists: the lumping law needs situations and acts apart. -/
namespace OneCarrier

/-- The requirement as a relation on one carrier: act `a` at `s` exactly where `a = s`. -/
def R : «际» Bool := fun s a => a = s

/-- The image along the constant reading has a fixed successor. -/
theorem fixed : «定后» («像» (fun _ : Bool => ()) R) :=
  fun x y _ => match x, y with | (), () => rfl

/-- No response common over the reading's sameness exists. -/
theorem none :
    ¬ ∃ J, «共应» (fun s s' : Bool => (fun _ => ()) s = (fun _ => ()) s') (fun a s => R s a) J :=
  fun ⟨_, inside, covers, closed⟩ => match covers true with
    | ⟨a, holds⟩ =>
      have first : a = true := inside a true holds
      have other : a = false := inside a false (closed a true false holds rfl)
      Bool.noConfusion (first.symm.trans other)

end OneCarrier

end «共应之例»

end Becoming
