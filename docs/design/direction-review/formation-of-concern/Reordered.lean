import TransferTest

set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

/-- A new live-use experiment can use any pair of actually possible
    probe flights, with their actual endpoints and any gate setting. -/
def Persists (edge : S → S → Prop) (o x y : S) (h : Memory S) :=
  ∀ (q : Round edge x y) (g : Gate), Tracks (directRun x y h (delivered o q)) g

theorem bounded_use (q : Round edge x y) (g : Gate) (o : S) :
    -1 ≤ diff (pass g (delivered o q)) := by
  have bounds := gain_limits o q
  cases g with
  | live => exact bounds.1
  | off => change (-1 : Int) ≤ 0; decide
  | invert =>
    simp only [pass,swap,diff] at *
    omega

/-- Sufficiency does not require access to a specific test pair. Necessity
    uses a realizable old advantage that can subsequently be inverted. -/
theorem persists_iff (ne : x ≠ y) (done : History o life rs [] h)
    (available : FirstOnly o life r) :
    Persists edge o x y h ↔ 2 ≤ earned o life rs := by
  have exactCount := earned_eq ne rfl done
  have eq := from_flights ne done
  have bias (g : Gate) : (diff (quiet g)).natAbs = 0 := rfl
  constructor
  · intro all
    have result := (forecast ne done quiet (delivered o r) .invert).1 (all r .invert)
    have loss : diff (pass .invert (delivered o r)) = -1 := by
      simp [delivered,pass,available.1.1,available.2,swap,diff]
    rw [loss,bias] at result
    omega
  · intro count q g
    apply (forecast ne done quiet (delivered o q) g).2
    rw [bias]
    have low := bounded_use q g o
    omega

theorem order_effect (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pair : timely o life t.first ∧ timely o life t.second) :
    net o life [r,s,t] = 2 ∧ net o life [s,r,t] = -2 := by
  have nt : ¬ FirstOnly o life s := fun h => two.2 h.1.1
  have missed : ¬ timely o life s.first := fun h => two.2 h.1
  have other : FirstOnly o life (flipRound s) := two
  have inv : SecondOnly o life (flipRound r) := one
  have nf : ¬ FirstOnly o life (flipRound r) := fun h => one.2 h.1.1
  have nm : ¬ timely o life (flipRound r).first := fun h => one.2 h.1
  have both : timely o life (flipRound t).first := pair.2
  simp [net,earned,returns,one,two,nt,missed,other,inv,nf,nm,both,pair.1]

/-- The complete collection of actual flights (including their pairing
    by round) is the same. In all completions each order makes a different
    initial means prevail under every live-use intervention in the domain. -/
theorem reordered (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pair : timely o life t.first ∧ timely o life t.second)
    (p : History o life [r,s,t] [] h) (q : History o life [s,r,t] [] k) :
    Persists edge o x y h ∧ Persists edge o y x k := by
  have eq := order_effect one two pair
  have a := from_flights ne p
  have b := from_flights ne q
  have c := earned_eq ne rfl p
  have d := earned_eq (Ne.symm ne) rfl (flip_history q)
  rw [flip_read] at d
  have rev : FirstOnly o life (flipRound s) := two
  exact ⟨(persists_iff ne p one).2 (by omega),
    (persists_iff (Ne.symm ne) (flip_history q) rev).2 (by omega)⟩

/-- There is no need to posit the endpoints or the strict trials as
    independent facts. One-step routes in the same graph suffice. -/
def hop {x v : S} (e : edge x v) : Trip edge x :=
  ⟨v,1,.step (.stay _) e,fun i j => edge j i,1,retrace (.step (.stay _) e)⟩

theorem realized {away : S} (ne : x ≠ y) (miss : away ≠ o)
    (xo : edge x o) (yo : edge y o) (xa : edge x away) (ya : edge y away)
    (time : 1 < life) :
    ∃ (p q : List (Round edge x y)) (h k : Memory S),
      p.Perm q ∧ History o life p [] h ∧ History o life q [] k ∧
      Persists edge o x y h ∧ Persists edge o y x k := by
  let a : Round edge x y := ⟨hop xo,hop ya⟩
  let b : Round edge x y := ⟨hop xa,hop yo⟩
  let c : Round edge x y := ⟨hop xo,hop yo⟩
  have one : FirstOnly o life a := ⟨⟨rfl,time⟩,miss⟩
  have two : SecondOnly o life b := ⟨⟨rfl,time⟩,miss⟩
  have pair : timely o life c.first ∧ timely o life c.second :=
    ⟨⟨rfl,time⟩,⟨rfl,time⟩⟩
  obtain ⟨h,p⟩ := feasible o life [a,b,c] []
  obtain ⟨k,q⟩ := feasible o life [b,a,c] []
  exact ⟨_,_,h,k,.swap b a [c],p,q,reordered ne one two pair p q⟩

end Concern.Reaction.OldUse
