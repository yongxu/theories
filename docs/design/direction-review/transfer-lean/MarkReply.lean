import ThinReply

/-!
# Exactly one bit at either one-round boundary
-/
set_option autoImplicit false
namespace MarkReply

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply AssayMarks SpareFlight

abbrev Leg (R : Round edge x y → Prop) := {q // R q}

variable {d : Device R} {i l c : Leg R}

def center (c : Leg R) : Trial R (j+1) b :=
  .see (c,.invert) fun z => .done (z == .gt,z == .lt)

def soloTest (i : Leg R) : Trial R (j+1) 1 :=
  .count (i,.invert) 0 fun z kept => .done (z != .lt,kept)

def jointTest (c : Leg R) : Trial R (j+1) 1 :=
  .count (c,.invert) 1 fun z few => .done (few && z == .gt,few && z == .lt)

theorem atGate (ok : faithful N lag o life w s.book f d) (a : Leg R) (g : Gate) :
    (d s (a,g)).1 =
      sign (score g (gap x y s.book) (amt f s.book) (diff (supply w o a.val))) :=
  (ok s rfl (a,g)).1.trans (MovingAssay.polarity ..)

theorem firstSign (hi : FirstOnly o life i.val) (ok : faithful N lag o life w s.book f d) :
    (d s (i,.invert)).1 = sign (2 * amt f s.book - gap x y s.book - w) := by
  rw [atGate ok]
  simp [score,supply,diff,hi.1.1,hi.2]

theorem lastSign (lo : SecondOnly o life l.val) (ok : faithful N lag o life w s.book f d) :
    (d s (l,.invert)).1 = sign (2 * amt f s.book - gap x y s.book + w) := by
  rw [atGate ok]
  simp [score,supply,diff,lo.1.1,lo.2]
  congr 1; omega

theorem middle (both : timely o life c.val.first ∧ timely o life c.val.second)
    (ok : faithful N lag o life w s.book f d) :
    (d s (c,.invert)).1 = sign (2 * amt f s.book - gap x y s.book) := by
  rw [atGate ok]
  simp [score,supply,diff,both.1.1,both.2.1]

theorem kept (ok : faithful N lag o life w s.book f d) (a : Action R) :
    bit 0 s (d s a) = true ↔ (real R N lag o life w f s a).2.book = s.book := by
  rw [bit,decide_eq_true_eq,(ok s rfl a).2.1,Nat.add_zero]
  constructor
  · intro h
    simp only [real,shot,receive,post,capture,save] at h ⊢
    split <;> split <;> simp_all <;> omega
  · exact fun h => Nat.le_of_eq (congrArg List.length h)

theorem byCenter (both : timely o life c.val.first ∧ timely o life c.val.second)
    (ok : faithful N lag o life w s.book f d) (n : Narrow w (gap x y s.book)) :
    reads x y w s.book f (run d (center (j := j) (b := b) c) s) := by
  simp only [reads,center,run,middle both ok,(signs _).1,(signs _).2.1,level]
  unfold Narrow at n
  omega

theorem bySolo (hi : FirstOnly o life i.val) (ok : faithful N lag o life w s.book f d)
    (pos : 0 < w)
    (eq : (free N lag s.busy : Int) = cut x y w s.book) :
    reads x y w s.book f (run d (soloTest (j := j) i) s) := by
  simp only [reads,soloTest,run,firstSign hi ok,(signs _).2.2.1,kept ok]
  change (_ ↔ _) ∧ ((receive N lag o life w s i.val
    (pulses f o w s.book i.val .invert)).book = s.book ↔ _)
  rw [solo hi]
  have a := high hi f w s.book
  simp only [cut,level,gap,diff] at a eq ⊢
  omega

theorem byJoint (both : timely o life c.val.first ∧ timely o life c.val.second)
    (ok : faithful N lag o life w s.book f d) (pos : 0 < w)
    (eq : (free N lag s.busy : Int) = cut x y w s.book + w) :
    reads x y w s.book f (run d (jointTest (j := j) c) s) := by
  have lim : bit 1 s (d s (c,.invert)) = true ↔
      demand (pulses f o w s.book c.val .invert) ≤ free N lag s.busy := by
    rw [bit,decide_eq_true_eq,(ok s rfl (c,.invert)).2.1]
    exact together both ..
  have a := joint both f w s.book
  simp only [reads,jointTest,run,middle both ok,Bool.and_eq_true,lim,(signs _).1,(signs _).2.1]
  simp only [cut,level,gap,diff,demand] at a eq ⊢
  omega

#print axioms atGate
#print axioms firstSign
#print axioms lastSign
#print axioms middle
#print axioms kept
#print axioms byCenter
#print axioms bySolo
#print axioms byJoint

end MarkReply
