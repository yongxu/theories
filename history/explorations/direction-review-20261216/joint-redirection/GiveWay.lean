import MakingRoom

/-! Local control. An arrival raises its own sign and tries to
give way to each other possible sign, in any order. Hitting one
removes its *own* sign and ends its program. Nothing reads a list
of participants. No advance choice of a winner. -/
set_option autoImplicit false
namespace JointDecision.Arrival
open Finset
universe u
variable {I : Type u} [DecidableEq I]

inductive Stage (I : Type u) where
  | outside
  | looking (left : Finset I)
  | heard (present : Bool)
  | leaving
  | finished
  deriving DecidableEq

inductive Try (I : Type u) where
  | raise
  | yieldTo (j : I)
  | meet
  | act (present : Bool)
  | lower
  deriving DecidableEq

def up : Stage I → Bool
  | .outside | .finished => false
  | _ => true

def due : Stage I → Finset I
  | .looking r => r
  | _ => ∅

def allowed (s : Stage I) : Try I → Prop
  | .raise => s = .outside
  | .yieldTo j => j ∈ due s
  | .meet => s = .looking ∅
  | .act b => s = .heard b
  | .lower => s = .leaving

variable [Fintype I]

def after (s : Stage I) (i : I) (a : Try I) (hit : Bool) : Stage I :=
  match a with
  | .raise => .looking (univ.erase i)
  | .yieldTo j => if hit then .finished else .looking ((due s).erase j)
  | .meet => .heard hit
  | .act _ => .leaving
  | .lower => .finished

/-- These ranks count remaining calls in the absence of a withdrawal. -/
def rank : Stage I → ℕ
  | .outside => Fintype.card I + 3
  | .looking r => r.card + 3
  | .heard _ => 2
  | .leaving => 1
  | .finished => 0

theorem decrease {s : Stage I} (i : I) {a : Try I} (ok : allowed s a) (b : Bool) :
    rank (after s i a b) < rank s := by
  cases a with
  | raise =>
    change s = _ at ok
    rw [ok,after,rank,rank]
    exact Nat.add_lt_add_right (by simpa using card_erase_lt_of_mem (mem_univ i)) _
  | yieldTo j =>
    obtain ⟨r,rfl,m⟩ : ∃ r, s = .looking r ∧ j ∈ r := by
      cases s <;> simp_all [allowed,due]
    have h := card_erase_lt_of_mem m
    cases b <;> simp [after,rank,due]
    omega
  | meet => simp_all [allowed,after,rank]
  | act => simp_all [allowed,after,rank]
  | lower => simp_all [allowed,after,rank]

omit [Fintype I] [DecidableEq I] in
/-- A sequence of calls can end only at a finished participant. -/
theorem next {s : Stage I} (pending : s ≠ .finished) : ∃ a, allowed s a := by
  cases s with
  | outside => exact ⟨.raise,rfl⟩
  | looking r =>
    by_cases e : r = ∅
    · exact ⟨.meet,by subst r;rfl⟩
    obtain ⟨j,m⟩ := nonempty_iff_ne_empty.mpr e
    exact ⟨.yieldTo j,m⟩
  | heard b => exact ⟨.act b,rfl⟩
  | leaving => exact ⟨.lower,rfl⟩
  | finished => contradiction

omit [Fintype I] [DecidableEq I] in
theorem owing {s : Stage I} {i : I} (mem : i ∈ due s) : up s = true := by
  cases s <;> simp_all [due,up]

/-- For reasoning only. The payload may have been completed
already. A participant's 'after' uses only its private stage and
the bit returned by the particular attempt it just made. -/
structure Frame (I : Type u) where
  atSite : I → Stage I
  made : Bool

namespace Frame

def predicts (f : Frame I) : Try I → Bool
  | .yieldTo j => up (f.atSite j)
  | .meet | .act true => f.made
  | _ => true

def move (f : Frame I) (i : I) (a : Try I) : Frame I where
  atSite := Function.update f.atSite i (after (f.atSite i) i a (f.predicts a))
  made := match a with | .act _ => true | _ => f.made

structure Safe (f : Frame I) : Prop where
  distinct : ∀ i, i ∉ due (f.atSite i)
  separate : ∀ i j, i ≠ j → up (f.atSite i) = true → up (f.atSite j) = true →
    j ∈ due (f.atSite i) ∨ i ∈ due (f.atSite j)
  heard : ∀ i b, f.atSite i = .heard b → b = f.made
  leaving : ∀ i, f.atSite i = .leaving → f.made = true
  opportunity : f.made = true ∨ ∃ i, f.atSite i ≠ .finished

variable {f : Frame I} {i j : I} {a : Try I}

@[simp] theorem here (f : Frame I) (i : I) (a : Try I) :
    (move f i a).atSite i = after (f.atSite i) i a (f.predicts a) :=
  Function.update_self ..

theorem there (ne : j ≠ i) :
    (move f i a).atSite j = f.atSite j := Function.update_of_ne ne ..

end Frame
end JointDecision.Arrival
