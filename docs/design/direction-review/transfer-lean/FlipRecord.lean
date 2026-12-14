import TestHorizon

/-!
# Exchange the sides without identifying simultaneous writes in the wrong order
-/
set_option autoImplicit false
namespace FlipRecord

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


def rev (R : Round edge x y → Prop) (q : Round edge y x) := R (flipRound q)

def pin (h : Memory S) (f : Split y x) : Split x y where
  outside k := if k = h then swap (f.outside k) else zero
  via k := if k = h then swap (f.via k) else read x y k
  accounts k := by
    split
    · exact (congrArg swap (f.accounts k)).trans (reroute () y x k).symm
    · simp [mix,zero]

def undo (x y : S) (h : Memory S) (e : Reply S) : Reply S :=
  (e.1.swap,⟨if e.2.book.length = h.length+2 then ((),y)::((),x)::h else e.2.book,e.2.busy⟩)

theorem swapped (h : Memory S) (f : Split y x) (o : S) (w : Nat)
    (q : Round edge x y) (a : Gate) :
    pulses f o w h (flipRound q) a = swap (pulses (pin h f) o w h q a) := by
  cases a <;> simp only [pulses,wire,assay,route,if_true,pass,quiet,pin,swap,flipRound,
    supply,mix,zero] <;> rfl

theorem reversed (p : Pulses) : (sign (diff (swap p))).swap = sign (diff p) := by
  have d : diff (swap p) = -diff p := by simp [diff,swap]; omega
  rw [d]
  by_cases a : 0 < diff p
  · simp [sign,a,show ¬ diff p < 0 by omega]
  by_cases b : diff p < 0
  · simp [sign,b,a]
  simp [show diff p = 0 by omega,sign]

theorem changed (s : State S) (q : Round edge x y) (z : Pulses) :
    let a := capture o life q z s.book
    let b := capture o life (flipRound q) (swap z) s.book
    (if b.length = s.book.length+2 then ((),y)::((),x)::s.book else b) = a ∧
      (a.length ≤ s.book.length → a = s.book ∧ b = s.book) := by
  by_cases l : 0 < z.l ∧ timely o life q.first <;>
    by_cases r : 0 < z.r ∧ timely o life q.second <;>
    simp [flipRound,swap,capture,save,l,r] <;> omega

theorem react (s : State S) (q : Round edge x y) (p : Pulses)
    (N lag : Nat) (o : S) (life w : Nat) :
    let e := receive N lag o life w s q p
    let t := receive N lag o life w s (flipRound q) (swap p)
    undo x y s.book (sign (diff (swap p)),t) = (sign (diff p),e) ∧
      (e.book.length ≤ s.book.length → e.book = s.book ∧ e = t) := by
  let u := min (free N lag s.busy) (demand p)
  let z := leftOver p u
  have d : demand (swap p) = demand p := Nat.min_comm _ _
  have b : hold (frame o life w (flipRound q) s.book) u (swap z) =
      hold (frame o life w q s.book) u z := by simp [hold,frame,flipRound,swap,Nat.add_comm]
  have c := changed (o := o) (life := life) s q z
  have v : leftOver (swap p) u = swap z := rfl
  simp only [receive,d,show min (free N lag s.busy) (demand p) = u from rfl,
    v,show leftOver p u = z from rfl,post,b,undo,reversed,c.1,true_and]
  intro e
  obtain ⟨m,n⟩ := c.2 e
  simp [m,n]

theorem response (s : State S) (q : Round edge x y) (m : Gate)
    (N lag : Nat) (o : S) (life w : Nat) (f : Split y x) :
    let a := shot N lag o life w s (pin s.book f) q m
    let b := shot N lag o life w s f (flipRound q) m
    undo x y s.book b = a ∧
      (a.2.book.length ≤ s.book.length → a.2.book = s.book ∧ a.2 = b.2) := by
  simp only [shot,swapped s.book f o w q m]
  exact react ..

def mirror (h : Memory S) : {j : Nat} → Test R j → Test (rev R) j
  | _,.stop => .stop
  | _,.ask a k => .ask ⟨⟨flipRound a.1.val,a.1.property⟩,a.2⟩ fun e =>
      mirror h (k (undo x y h e))

/-- Pinning is legitimate because this test must work for every split.
No persistence across different books has been granted. -/
theorem past {f g : Split y x} {T : Test R j} (gone : h.length < s.book.length) :
    log N lag o life w (pin h f) T s = log N lag o life w (pin h g) T s := by
  induction T generalizing s with
  | stop => rfl
  | ask p k ih =>
    have ne : s.book ≠ h := fun e => Nat.lt_irrefl _ (e ▸ gone)
    have eq : shot N lag o life w s (pin h f) p.1.val p.2 =
        shot N lag o life w s (pin h g) p.1.val p.2 := by
      simp only [shot,pulses,wire,pin,ne,if_false]
    simp only [log,eq,List.cons.injEq,true_and]
    exact ih _ (Nat.lt_of_lt_of_le gone (MovingAssay.length ..))

theorem transfer {f g : Split y x} (T : Test R j)
    (eq : log N lag o life w f (mirror s.book T) s = log N lag o life w g (mirror s.book T) s) :
    log N lag o life w (pin s.book f) T s = log N lag o life w (pin s.book g) T s := by
  induction T generalizing s with
  | stop => rfl
  | ask a k ih =>
    simp only [mirror,log,List.cons.injEq] at eq
    obtain ⟨h,cont⟩ := eq
    rw [← h] at cont
    have p := response s a.1.val a.2 N lag o life w f
    have d := response s a.1.val a.2 N lag o life w g
    have matchOld := p.1.symm.trans ((congrArg (undo x y s.book) h).trans d.1)
    simp only [log,← matchOld,List.cons.injEq,true_and]
    let e := shot N lag o life w s (pin s.book f) a.1.val a.2
    by_cases size : s.book.length < e.2.book.length
    · exact past size
    · obtain ⟨same,step⟩ := p.2 (Nat.le_of_not_gt size)
      have ret := ih e (s := e.2)
      change e.2.book = s.book at same
      rw [same] at ret
      apply ret
      change e.2 = _ at step
      rw [step]
      unfold e
      rw [← p.1]
      exact cont

theorem reverseAgrees (hi : FirstOnly o life r) (lo : SecondOnly o life t) {f g : Split y x}
    (p : AgreesOn edge o w h (pin h f) (pin h g)) :
    AgreesOn edge o w h f g := by
  have a : FirstOnly o life (flipRound t) := lo
  have b : SecondOnly o life (flipRound r) := hi
  have e := (verdict hi lo w h _ _).mp p
  apply (verdict a b w h _ _).mpr
  have swapDiff (v : Pulses) : diff (swap v) = -diff v := by simp [swap,diff]; omega
  simp only [pin,if_true,swapDiff,CanExplain] at e
  rw [flip_read]
  unfold CanExplain
  omega

theorem reverseTest (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (ok : within R N lag o life w s j) : within (rev R) N lag o life w s j := by
  obtain ⟨T,ok⟩ := ok
  exact ⟨mirror s.book T,fun _ _ same => reverseAgrees hi lo (ok _ _ (transfer T same))⟩

theorem symmetry (hi : FirstOnly o life r) (lo : SecondOnly o life t) :
    within R N lag o life w s j ↔ within (rev R) N lag o life w s j := by
  have a : FirstOnly o life (flipRound t) := lo
  have b : SecondOnly o life (flipRound r) := hi
  exact ⟨reverseTest hi lo,reverseTest a b⟩

#print axioms swapped
#print axioms reversed
#print axioms changed
#print axioms react
#print axioms response
#print axioms past
#print axioms transfer
#print axioms reverseAgrees
#print axioms reverseTest
#print axioms symmetry

end FlipRecord
