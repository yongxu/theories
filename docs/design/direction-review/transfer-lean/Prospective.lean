import MenuTest

/-!
# Generate a record from the two proposed choice rules

A report here contains all and only the options confirmed *not* best.
This is a counterfactual reporting protocol, not an inference that an
unselected alternative has been ruled out. Tied live options stay tied.
-/
set_option autoImplicit false
namespace Prospective

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment Unfinished
open Beforehand MenuTest

universe u v
variable {S : Type u} {B : Type v} {D : System S} {a x : S}
  {time : S → Nat} {mark : Nat → B}

def Reports (a : S) (s : Sequence D) (f : (S → Prop) → Prop) :=
  s.atTime 0 = a ∧ ∀ n,
    Best D f (D.step (s.atTime n)) (s.atTime (n+1)) ∧
    ∀ y, s.reject n y ↔ D.step (s.atTime n) y ∧ ¬ Best D f (D.step (s.atTime n)) y

def RecordsStops (a : S) (s : Sequence D) :=
  s.atTime 0 = a ∧ ∀ n y, s.reject n y ↔ D.step (s.atTime n) y ∧ ¬ Live D y

theorem active {s : Sequence D} (start : s.atTime 0 = a) (n : Nat) :
    D.Reach a (s.atTime n) := start ▸ later s (Nat.zero_le n)

theorem goes (s : Sequence D) (n : Nat) : Live D (s.atTime n) := ⟨_,s.step n⟩

theorem rule (f : (S → Prop) → Prop)
    (best : ∀ {x}, D.Reach a x → Live D x → ∀ y,
      Best D f (D.step x) y ↔ D.step x y ∧ Live D y) (s : Sequence D) :
    Reports a s f ↔ RecordsStops a s := by
  constructor
  · rintro ⟨start,h⟩
    refine ⟨start,?_⟩
    intro n y
    rw [(h n).2, best (active start n) (goes s n)]
    exact ⟨fun ⟨e,d⟩ => ⟨e,fun l => d ⟨e,l⟩⟩,fun ⟨e,d⟩ => ⟨e,fun l => d l.2⟩⟩
  · rintro ⟨start,h⟩
    refine ⟨start,?_⟩
    intro n
    have row := best (active start n) (goes s n)
    refine ⟨(row _).mpr ⟨s.step n,goes s _⟩,?_⟩
    intro y
    rw [h, row]
    exact ⟨fun ⟨e,d⟩ => ⟨e,fun l => d l.2⟩,fun ⟨e,d⟩ => ⟨e,fun l => d ⟨e,l⟩⟩⟩

theorem pass (tick : Tick D time) (s : Sequence D) :
    ∀ p, Thresholds time p → ∃ n, p (s.atTime n) := by
  rintro p ⟨n,rfl⟩
  refine ⟨n,?_⟩
  show n ≤ time (s.atTime n)
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tick (s.step n)]
    exact Nat.succ_le_succ ih

variable (env : Supply D a time mark)
include env

theorem rules (s : Sequence D) :
    (Reports a s (Thresholds time) ↔ RecordsStops a s) ∧
    (Reports a s (Stops D time mark) ↔ RecordsStops a s) :=
  ⟨rule _ (fun r l y => (nextBest env r l y).1) s,
    rule _ (fun r l y => (nextBest env r l y).2) s⟩

theorem existsRun (start : Live D a) : ∃ s : Sequence D, RecordsStops a s := by
  let X := {x : S // D.Reach a x ∧ Live D x}
  have next : ∀ x : X, ∃ y : X, D.step x.val y.val := by
    intro x
    obtain ⟨y,e,l⟩ := further env x.property.1 x.property.2
    exact ⟨⟨y,x.property.1.tail e,l⟩,e⟩
  let run := Nat.rec (motive := fun _ => X) ⟨a,.refl _,start⟩
    (fun _ x => Classical.choose (next x))
  let s : Sequence D :=
    ⟨fun n => (run n).val,fun n => Classical.choose_spec (next (run n)),
      fun n y => D.step (run n).val y ∧ ¬ Live D y,fun _ _ h => h.1⟩
  exact ⟨s,rfl,fun _ _ => Iff.rfl⟩

/-- These are explanations in precisely the earlier sense, for every
prefix, not just descriptions of a coincident best-action set. -/
theorem accounts {s : Sequence D} (obs : RecordsStops a s) :
    (ExplainsAll s (Thresholds time) ∧ ∀ p, Thresholds time p → ∃ n, p (s.atTime n)) ∧
    (ExplainsAll s (Stops D time mark) ∧ ∀ p, Stops D time mark p →
      ∀ n, May D (s.atTime n) p ∧ ¬ p (s.atTime n)) := by
  have ready (n : Nat) := env.exit (active obs.1 n) (goes s n)
  refine ⟨⟨?_,pass env.tick s⟩,⟨?_,?_⟩⟩
  · apply reconstruct s (thresholdsStable env.tick)
    · rintro _ ⟨k,rfl⟩ n
      exact unbounded env (active obs.1 n) (goes s n) k
    · intro i y h
      have dead := ((obs.2 i y).mp h).2
      exact ⟨_,⟨time y + 1,rfl⟩,fun m => Nat.not_succ_le_self _ ((atStop dead).mp m)⟩
  · apply reconstruct s (stopsStable D time mark)
    · rintro _ ⟨b,rfl⟩ n
      exact ready n b
    · intro i y h
      have dead := ((obs.2 i y).mp h).2
      obtain ⟨b,diff⟩ := env.other (mark (time y))
      exact ⟨_,⟨b,rfl⟩,fun m => diff ((atStop dead).mp m).2.symm⟩
  · rintro _ ⟨b,rfl⟩ n
    exact ⟨ready n b,fun h => h.1 (goes s n)⟩

theorem late (r : D.Reach a x) (live : Live D x) (b : B) (n : Nat) :
    ∃ y, D.Reach x y ∧ Stop D time mark b y ∧ n ≤ time y := by
  obtain ⟨z,rz,lz,h⟩ := beyond env r live n
  obtain ⟨y,ry,col⟩ := env.exit (r.trans rz) lz b
  exact ⟨y,rz.trans ry,col,thresholdsStable env.tick _ ⟨n,rfl⟩ ry h⟩

/-- An arbitrarily late, same-mark pair gives a strict preference
versus a tie. Only the reachability of each alternative is claimed.
Joint access to that choice must be checked separately. -/
theorem probe (r : D.Reach a x) (live : Live D x) (b : B) (n : Nat) :
    ∃ y z, D.Reach x y ∧ D.Reach x z ∧ n ≤ time y ∧ time y < time z ∧
      Stop D time mark b y ∧ Stop D time mark b z ∧
      let m := fun u => u = y ∨ u = z
      (∀ u, Best D (Thresholds time) m u ↔ u = z) ∧
      (∀ u, Best D (Stops D time mark) m u ↔ m u) := by
  obtain ⟨y,ry,dy,ny⟩ := late env r live b n
  obtain ⟨z,rz,dz,yz⟩ := late env r live b (time y + 1)
  refine ⟨y,z,ry,rz,ny,yz,dy,dz,?_⟩
  let m := fun u => u = y ∨ u = z
  have access : ∀ u, m u → D.Reach a u := by
    rintro _ (rfl|rfl)
    · exact r.trans ry
    · exact r.trans rz
  have ends : ∀ u, m u → Stop D time mark b u := by
    rintro _ (rfl|rfl)
    · exact dy
    · exact dz
  have rows := onlyStops env access (fun u h => (ends u h).1)
  constructor
  · intro u
    rw [(rows u).1]
    constructor
    · rintro ⟨h,le⟩
      rcases h with rfl | eq
      · exact (Nat.not_le_of_lt yz (le z (.inr rfl))).elim
      · exact eq
    · rintro rfl
      refine ⟨.inr rfl,?_⟩
      rintro _ (rfl|rfl)
      · exact Nat.le_of_lt yz
      · exact Nat.le_refl _
  · intro u
    rw [(rows u).2]
    exact ⟨And.left,fun h => ⟨h,fun ⟨v,w,hv,hw,ne⟩ =>
      ne ((ends v hv).2.trans (ends w hw).2.symm)⟩⟩

#print axioms active
#print axioms goes
#print axioms rule
#print axioms pass
#print axioms rules
#print axioms existsRun
#print axioms accounts
#print axioms late
#print axioms probe

end Prospective
