import Record

/-! No per-address query is passed to the reader. One cycle uses the
current product and the same two anchors, returning the availability of
the original contact. It undoes the test before advancing. -/
namespace Composite.Two
open Finset
variable {G : Type*} [Group G] [DecidableEq G] (d : Two G)

def test (x : G) : Script G := [(x,d.a),(x,x*d.a)]
def out (s : State G) (x : G) := run s (d.test x)

abbrev Frame (G : Type*) := State G × G

def launch (s : State G) : Frame G :=
  (step (step s d.b d.a) d.r d.b, d.r*d.b)

def sense (p : Frame G) := enabled (d.out p.1 p.2) d.b d.a

def next (p : Frame G) : Frame G :=
  let x := p.2
  let t := run (d.out p.1 x) (d.test x).reverse
  (step t d.r x, d.r*x)

def reading (s : State G) (n : Nat) := d.sense (d.next^[n] (d.launch s))

theorem restore (s : State G) (x : G) : run (d.out s x) (d.test x).reverse = s :=
  rewind s _

theorem position (s : State G) (n : Nat) :
    d.next^[n] (d.launch s) = (run s (d.build (n+1)),d.f (n+2)) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,build,append,build,run,run,run,run,one]
    exact Prod.ext rfl (by simpa using d.forward 1)
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,next]
    simp only [restore,forward]
    rw [show d.build (n+1+1) = d.build (n+1) ++ [(d.r,d.f (n+2))] from rfl,append,run,run]

variable {d} {s : State G} {x : G}

/-- If x is a present involution incompatible with the first anchor,
the echo removes the anchor exactly when its product was missing.
This is independent of the history which supplied x. -/
theorem echo (on : enabled s x d.a) (old : enabled s d.b d.a)
    (sq : x*x = 1) :
    (enabled (d.out s x) d.b d.a ↔ x*d.a ∈ s) := by
  let t := step s x d.a
  have active := stay on
  have ab : enabled t d.b d.a := by
    have ne : d.b ≠ x*d.a := by
      intro e
      have h : x = d.r := by rw [r,e,mul_assoc,d.aa,mul_one]
      have p : d.r*d.r = 1 := h ▸ sq
      have q : d.r*d.b = d.a := by
        rw [r] at p ⊢
        rw [← mul_assoc (d.b*d.a)] at p
        exact mul_right_cancel (p.trans d.aa.symm)
      exact old.2.2 (mul_right_cancel (show (d.b*d.a)*d.b = (d.a*d.b)*d.b by
        rw [mul_assoc d.a,d.bb,mul_one]; exact q))
    refine ⟨?_,active.2.1,old.2.2⟩
    unfold t; rw [step,if_pos on,other _ ne]; exact old.1
  have toggled : x*d.a ∈ t ↔ x*d.a ∉ s := by unfold t; rw [step,if_pos on,target]
  change enabled (step t x (x*d.a)) d.b d.a ↔ _
  by_cases m : x*d.a ∈ s
  · have off : ¬enabled t x (x*d.a) := fun p => toggled.mp p.2.1 m
    rw [step,if_neg off]
    exact iff_of_true ab m
  · have h : enabled t x (x*d.a) := ⟨active.1,toggled.mpr m,(new_partners on.2.2).1⟩
    rw [step,if_pos h,← mul_assoc,sq,one_mul]
    exact iff_of_false (fun e => (target t _).mp e.2.1 ab.2.1) m

variable (fr : d.Free)
include fr

theorem Free.scan (P : Finset Nat) (i : Nat) : d.reading (d.home P) i ↔ i ∈ P := by
  have b := fr.ready P (i+1)
  have mem := b.2.2.1
  have a : d.a ∈ d.stage P (i+1) := d.zero ▸ (mem 0).mpr (by omega)
  have g : d.b ∈ d.stage P (i+1) := d.one ▸ (mem 1).mpr (by omega)
  have act : enabled (d.stage P (i+1)) (d.f (i+2)) d.a :=
    ⟨(mem _).mpr le_rfl,a,fr.odd (by omega)⟩
  rw [reading,position]
  exact (echo act ⟨g,a,fr.wake⟩ (d.self _)).trans
    ((congrArg (· ∈ d.stage P (i+1)) (d.extract _)).to_iff.trans (b.2.2.2 i))

omit fr in
/-- Read all the requested positions with a fixed probe, then remove
the temporary products. No stored marker is lost. -/
theorem cleanup (d : Two G) (s : State G) (n : Nat) :
    run (d.next^[n] (d.launch s)).1 (d.build (n+1)).reverse = s := by
  rw [position]; exact rewind s _

end Composite.Two
