import SpareFlight

/-!
# Fixed alternatives which differ at only one reachable book
-/
set_option autoImplicit false
namespace LocalRivals

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale AssayMarks SpareFlight

/-- Each rule is fixed on all books before any tests. Away from the
particular book, both rules put all material through the gate. -/
def patch (x y : S) (h : Memory S) (c : Nat) (a : Int) : Split x y where
  outside k := if k = h then ⟨min (a.toNat+c) (read x y k).l,min c (read x y k).r⟩ else zero
  via k := if k = h then ⟨(read x y k).l - (a.toNat+c),(read x y k).r - c⟩ else read x y k
  accounts k := by
    split
    · cases read x y k; simp [mix]; omega
    · simp [zero,mix]

abbrev rival (x y : S) (h : Memory S) (a : Int) :=
  patch x y h (read x y h).r a

def valid (x y : S) (h : Memory S) (a : Int) := 0 ≤ a ∧ a ≤ gap x y h

theorem allocation {a : Int} (ok : valid x y h a) :
    (rival x y h a).outside h = ⟨a.toNat + (read x y h).r,(read x y h).r⟩ := by
  have left : a.toNat + (read x y h).r ≤ (read x y h).l := by
    unfold valid gap diff at ok
    omega
  simp [rival,patch,Nat.min_eq_left left]

theorem amount {a : Int} (ok : valid x y h a) :
    amt (rival x y h a) h = a := by
  simp only [amt,allocation ok,diff]
  unfold valid at ok
  omega

def border (x y : S) (w : Nat) (h : Memory S) (a b : Int) :=
  valid x y h a ∧ valid x y h b ∧
  ((a = level x y w h ∧ b = a+1) ∨ (a = gap x y h - level x y w h ∧ b = a-1))

theorem room (pos : 0 < w) (lead : (w : Int) ≤ gap x y h)
    (wide : ¬ Narrow w (gap x y h)) :
    0 ≤ level x y w h ∧ 2 * (level x y w h + 1) < gap x y h := by
  unfold Narrow at wide
  unfold level
  omega

theorem bottom (pos : 0 < w) (lead : (w : Int) ≤ gap x y h)
    (wide : ¬ Narrow w (gap x y h)) :
    border x y w h (level x y w h) (level x y w h + 1) := by
  have b := room pos lead wide
  exact ⟨by unfold valid; omega,by unfold valid; omega,.inl ⟨rfl,rfl⟩⟩

theorem top (pos : 0 < w) (lead : (w : Int) ≤ gap x y h)
    (wide : ¬ Narrow w (gap x y h)) :
    border x y w h (gap x y h - level x y w h) (gap x y h - level x y w h - 1) := by
  have b := room pos lead wide
  exact ⟨by unfold valid; omega,by unfold valid; omega,.inr ⟨rfl,rfl⟩⟩

theorem different (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y h) {a b : Int}
    (pair : border x y w h a b) :
    ¬ AgreesOn edge o w h (rival x y h a) (rival x y h b) := by
  rw [AgreesOn,(sides hi lo lead pos _).1,(sides hi lo lead pos _).1,
    (sides hi lo lead pos _).2,(sides hi lo lead pos _).2,
    amount pair.1,amount pair.2.1]
  rcases pair.2.2 with k|k <;> omega

theorem lost {a b : Int} {T : Test R j} (later : h.length < s.book.length) :
    log N lag o life w (rival x y h a) T s = log N lag o life w (rival x y h b) T s := by
  induction T generalizing s with
  | stop => rfl
  | ask p k ih =>
    have ne : s.book ≠ h := fun e => Nat.lt_irrefl _ (e ▸ later)
    have eq : shot N lag o life w s (rival x y h a) p.1.val p.2 =
        shot N lag o life w s (rival x y h b) p.1.val p.2 := by
      simp only [shot,pulses,wire,rival,patch,ne,if_false]
    simp only [log,eq,List.cons.injEq,true_and]
    exact ih _ (Nat.lt_of_lt_of_le later (MovingAssay.length ..))

theorem off {a b : Int} (va : valid x y s.book a) (vb : valid x y s.book b)
    (pa : 0 < a) (pb : 0 < b) (q : Round edge x y) :
    shot N lag o life w s (rival x y s.book a) q .off =
      shot N lag o life w s (rival x y s.book b) q .off := by
  let p := pulses (rival x y s.book a) o w s.book q .off
  let d := pulses (rival x y s.book b) o w s.book q .off
  have e : p.r = d.r ∧ p.r < p.l ∧ d.r < d.l := by
    simp only [p,d,pulses,wire,quiet,assay,route,if_true,pass,mix,zero,allocation va,allocation vb,true_and]
    omega
  have ep : 0 < diff p := by unfold diff; omega
  have ed : 0 < diff d := by unfold diff; omega
  have same := AssayMarks.same (s := s) (p := p) (b := d)
    (N := N) (lag := lag) (o := o) (life := life) (w := w) q
    (by simp [left,ep,ed]) (by unfold right; omega) (.inl (by unfold demand; omega))
  exact Prod.ext (show sign (diff p) = sign (diff d) by simp [sign,ep,ed]) same

#print axioms allocation
#print axioms amount
#print axioms room
#print axioms bottom
#print axioms top
#print axioms different
#print axioms lost
#print axioms off

end LocalRivals
