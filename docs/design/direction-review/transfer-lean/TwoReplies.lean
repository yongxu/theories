import MarkReply

/-!
# Use a second observation only while the old book is still in place
-/
set_option autoImplicit false
namespace TwoReplies

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply AssayMarks MarkReply

variable {d : Device R} {i l m : Leg R}

def highTest (i : Leg R) : Trial R (j+1) b :=
  .see (i,.invert) fun z => .done (z != .lt,false)

def lowTest (l : Leg R) : Trial R (j+1) b :=
  .see (l,.invert) fun z => .done (false,z != .gt)

def across (i l : Leg R) : Trial R (j+2) 1 :=
  .count (i,.invert) 0 fun z safe =>
    if z != .lt then .done (true,false)
    else if safe then lowTest l else .done (false,false)

def postpone (l : Leg R) (next : Trial R j b) : Trial R (j+1) b :=
  .see (l,.off) fun z => if z == .gt then next else .done (false,true)

def skip (i l m : Leg R) (o : S) (w : Nat) : Trial R (j+2) b :=
  .see (m,.invert) fun z =>
    if z == .lt then lowTest l
    else if z == .gt then highTest i
    else .done (decide ((w : Int) ≤ diff (supply w o m.val)),
      decide (diff (supply w o m.val) ≤ -(w : Int)))

theorem sameStart {s' : State S} (same : s'.book = s.book)
    (ok : faithful N lag o life w s.book f d) :
    faithful N lag o life w s'.book f d := by rwa [same]

theorem higher {s' : State S} (same : s'.book = s.book)
    (ok : faithful N lag o life w s.book f d) (hi : FirstOnly o life i.val)
    (notLow : level x y w s.book < amt f s.book) :
    reads x y w s.book f (run d (highTest (j := j) (b := b) i) s') := by
  simp only [reads,highTest,run,firstSign hi (sameStart same ok),same,(signs _).2.2.1,
    Bool.false_eq_true,false_iff,level]
  unfold level at notLow
  omega

theorem lower {s' : State S} (same : s'.book = s.book)
    (ok : faithful N lag o life w s.book f d) (lo : SecondOnly o life l.val)
    (notHigh : amt f s.book < gap x y s.book - level x y w s.book) :
    reads x y w s.book f (run d (lowTest (j := j) (b := b) l) s') := by
  simp only [reads,lowTest,run,lastSign lo (sameStart same ok),same,(signs _).2.2.2,
    Bool.false_eq_true,false_iff,level]
  unfold level at notHigh
  omega

theorem unchanged (ok : faithful N lag o life w s.book f d) {a : Action R}
    (keeps : (real R N lag o life w f s a).2.book = s.book) : (d s a).2.book = s.book := by
  rw [(ok s rfl a).2.2 keeps,keeps]

theorem byAcross (hi : FirstOnly o life i.val) (lo : SecondOnly o life l.val)
    (ok : faithful N lag o life w s.book f d) (pos : 0 < w)
    (room : cut x y w s.book ≤ (free N lag s.busy : Int)) :
    reads x y w s.book f (run d (across (j := j) i l) s) := by
  rw [across,run]
  split
  · rename_i z
    rw [firstSign hi ok,(signs _).2.2.1] at z
    simp only [run,reads,level,Bool.false_eq_true,true_iff,false_iff]
    omega
  · rename_i z
    rw [firstSign hi ok,(signs _).2.2.1] at z
    split
    · rename_i keep
      exact lower (unchanged ok ((kept ok _).mp keep)) ok lo (by unfold level; omega)
    · rename_i grew
      rw [kept ok] at grew
      change ¬ (receive N lag o life w s i.val (pulses f o w s.book i.val .invert)).book =
        s.book at grew
      rw [solo hi] at grew
      have p := high hi f w s.book
      simp only [run,reads,Bool.false_eq_true,false_iff]
      simp only [cut,gap,level,diff] at p room z grew ⊢
      omega

theorem byDelay (lo : SecondOnly o life l.val)
    (ok : faithful N lag o life w s.book f d) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (room : (read x y s.book).r < free N lag s.busy) {next : Trial R j b}
    (good : 0 < amt f s.book → reads x y w s.book f (run d next (Occupied.delay s))) :
    reads x y w s.book f (run d (postpone l next) s) := by
  simp only [postpone,run,atGate ok,score,(signs _).1]
  split
  · rename_i z
    have same : (real R N lag o life w f s (l,.off)).2 = Occupied.delay s :=
      Occupied.prepare lo room z
    rw [(ok s rfl (l,.off)).2.2 (by rw [same]; rfl),same]
    exact good z
  · simp only [run,reads,level,Bool.false_eq_true,true_iff,false_iff]
    omega

theorem bySkip (hi : FirstOnly o life i.val) (lo : SecondOnly o life l.val)
    (ok : faithful N lag o life w s.book f d) (miss : ¬ touch o life m.val) :
    reads x y w s.book f (run d (skip (j := j) (b := b) i l m o w) s) := by
  have same : (d s (m,.invert)).2.book = s.book := by
    apply unchanged ok
    exact (noWrite N lag o life w s m.val _).mpr
      ⟨fun p => (miss (.inl p)).elim,fun p => (miss (.inr p)).elim⟩
  have p : -(w : Int) ≤ diff (supply w o m.val) ∧ diff (supply w o m.val) ≤ w := by
    simp only [diff,supply]
    split <;> split <;> omega
  simp only [skip,run,atGate ok,score,(signs _).1,(signs _).2.1]
  split
  · exact lower same ok lo (by unfold level; omega)
  split
  · exact higher same ok hi (by unfold level; omega)
  simp only [run,reads,level,decide_eq_true_eq]
  omega

#print axioms sameStart
#print axioms higher
#print axioms lower
#print axioms unchanged
#print axioms byAcross
#print axioms byDelay
#print axioms bySkip

end TwoReplies
