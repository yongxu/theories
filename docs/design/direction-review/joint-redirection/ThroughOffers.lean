import OneAtATime

/-! Arbitrary offers. The reference rotation and counter belong to
the proof, not the state available to a site. Each trial costs one tick,
including any self proposal, but not counting internal operations. -/
set_option autoImplicit false
namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I]

def Relay.run (r : Relay I K) (s : ℕ → I) : ℕ → Relay I K
  | 0 => r
  | n+1 => (r.run s n).offer (s n)

end Division.Return

namespace Division.Demo
open Division.Return

theorem exhaust (m b a i : I) (bm : b ≠ m) (am : a ≠ m) (ab : a ≠ b) (ib : i ≠ b) :
    i = m ∨ i = a := by
  revert m b a i
  simp [I,Option.forall]

variable {p : Turn I K}

def reference (p : Turn I K) (v : Values I) (n : ℕ) : Relay I K :=
  let z := p.atTurn n
  landed z.stock z.sender z.receiver (p.data v n)

def tick (p : Turn I K) (i : I) (k : ℕ) :=
  if i = (p.atTurn k).third then k+1 else k

def count (p : Turn I K) (s : ℕ → I) : ℕ → ℕ
  | 0 => 0
  | n+1 => tick p (s n) (count p s n)

theorem plusOne (p : Turn I K) (k : ℕ) :
    p.atTurn (k+1) = (p.atTurn k).advance := by
  rw [Turn.atTurn,Function.iterate_succ_apply']; rfl

theorem whenOffered (h : p.valid) (v : Values I) (k : ℕ) (i : I) :
    (reference p v k).offer i = reference p v (tick p i k) := by
  let z := p.atTurn k
  have hz : z.valid := Turn.iterate h k
  have next : reference p v (k+1) =
      landed z.advance.stock z.advance.sender z.advance.receiver
        (pass z.stock (p.data v k) z.sender z.receiver) := by
    rw [reference,Turn.data,plusOne]
  by_cases eq : i = z.receiver
  · have ne : i ≠ (p.atTurn k).third := eq ▸ hz.2.2.2.symm
    rw [tick,if_neg ne,eq]
    simp [Relay.offer,reference,landed,z]
  rcases exhaust _ _ _ i hz.2.1 hz.2.2.1 hz.2.2.2 eq with old|fresh
  · have ne : i ≠ (p.atTurn k).third := old ▸ hz.2.2.1.symm
    rw [tick,if_neg ne,old]
    exact hz.1.idleOffer hz.2.1 _
  · rw [tick,if_pos fresh,next,fresh]
    exact hz.1.liveOffer hz.2.1 hz.2.2.1 hz.2.2.2 _

theorem actual (h : p.valid) (v : Values I) (s : ℕ → I) (t : ℕ) :
    (reference p v 0).run s t = reference p v (count p s t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Relay.run,ih,whenOffered h,count]

theorem used (h : p.valid) (v : Values I) (s : ℕ → I) (n : ℕ) :
    (reference p v 0).run s (n+1) ≠ (reference p v 0).run s n ↔
      count p s (n+1) = count p s n + 1 := by
  rw [actual h,actual h,count,tick]
  split
  · let k := count p s n
    have ne := (Turn.ongoing h (k+1)).2.1
    have stock (t : ℕ) : (reference p v t).stock = (p.atTurn (t+1)).stock := by
      rw [plusOne];rfl
    exact ⟨fun _ => rfl,fun _ e => ne (by rw [← stock (k+1),← stock k];exact congrArg Relay.stock e)⟩
  · simp

/-- An arbitrary difference at the initial sender now travels along
the actual run. The rule consults none of the transferred data. -/
theorem moving (h : p.valid) (v : Values I) (s : ℕ → I) (t : ℕ) (x : ℤ) :
    let r := (reference p v 0).run s t
    ((reference p (adjust v p.sender x) 0).run s t).data = adjust r.data r.holder x := by
  dsimp only
  rw [actual h,actual h]
  have e := Turn.travels h v x (count p s t + 1)
  rw [Turn.data,Turn.data,plusOne] at e
  exact e

end Division.Demo
