import EventualTest

/-!
# When the next write preserves the relevant allocation, two shots suffice
-/
set_option autoImplicit false
namespace StableSplit

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale AssayMarks MarkDecision LocalRivals SpareFlight

/-- Only asked on the branch with a positive outside margin. -/
def stable (f : Split x y) (h : Memory S) :=
  0 < amt f h → amt f (((),y)::h) = amt f h

theorem fixed (ne : x ≠ y) (k : Int) (h : Memory S) : stable (divert x y k) h := by
  unfold stable
  simp [amt,diff,divert,OldUse.read,evoke,pool,matchPair,Ne.symm ne,mix] at *
  omega

theorem second (lo : SecondOnly o life t) (N lag w : Nat) (s : State S) (f : Split x y) :
    let last := (shot N lag o life w s f t .invert).2.book
    last = s.book ∨ last = ((),y)::s.book := by
  have miss : ¬ timely o life t.first := fun h => lo.2 h.1
  simp only [shot,receive,post,capture,save,miss,and_false,if_false]
  split <;> simp

def limited (P : Split x y → Prop) (R : Round edge x y → Prop)
    (N lag : Nat) (o : S) (life w : Nat) (s : State S) (j : Nat) :=
  ∃ T : Test R j, ∀ f g, P f → P g →
    log N lag o life w f T s = log N lag o life w g T s → AgreesOn edge o w s.book f g

theorem twoSigns (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (u : stable f s.book) (v : stable g s.book)
    (low : amt f s.book ≤ level x y w s.book ↔ amt g s.book ≤ level x y w s.book)
    (sig : let last := (shot N lag o life w s f t .invert).2.book
           Same (wire f quiet last (supply w o r) .invert)
             (wire g quiet last (supply w o r) .invert)) :
    AgreesOn edge o w s.book f g := by
  rw [AgreesOn,(sides hi lo lead pos f).1,(sides hi lo lead pos g).1,
    (sides hi lo lead pos f).2,(sides hi lo lead pos g).2]
  refine ⟨?_,low⟩
  let last := (shot N lag o life w s f t .invert).2.book
  change Same (wire f quiet last (supply w o r) .invert)
    (wire g quiet last (supply w o r) .invert) at sig
  rcases second lo N lag w s f with old|added
  · change last = s.book at old
    rw [old] at sig
    exact compareHi hi sig
  · have never : level x y w s.book < gap x y s.book - level x y w s.book := by
      unfold level
      omega
    by_cases p : amt f s.book ≤ level x y w s.book
    · have := low.mp p
      omega
    have nonneg : 0 ≤ level x y w s.book := by unfold level; omega
    have n := mt low.mpr p
    have pf := u (by omega)
    have pg := v (by omega)
    change last = ((),y)::s.book at added
    have drop : diff (read x y last) = gap x y s.book - 1 := by
      rw [added]
      simp [gap,OldUse.read,evoke,pool,matchPair,mix,diff,Ne.symm ne]
      omega
    have d : diff (supply w o r) = w := by simp [supply,hi.1.1,hi.2,diff]
    simp only [sameIff,score,Signs,drop,d] at sig
    rw [added] at sig
    unfold amt at pf pg
    rw [pf,pg] at sig
    unfold level amt
    omega

theorem enough (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (a : R r) (b : R t) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book) :
    limited (fun f => stable f s.book) R N lag o life w s (j+2) := by
  refine ⟨.ask ⟨⟨t,b⟩,.invert⟩ (fun _ => MovingAssay.one ⟨⟨r,a⟩,.invert⟩),?_⟩
  intro f g u v eq
  have one := readBack (first eq)
  have two := readBack (first (tail eq))
  have z := compareLo (w := w) (f := f) (g := g) (h := s.book) lo one
  exact twoSigns (N := N) (lag := lag) ne hi lo pos lead u v z two

/-- A fixed pair of capacities works on every book. -/
def cap (x y : S) (p : Pulses) : Split x y where
  outside k := ⟨min p.l (read x y k).l,min p.r (read x y k).r⟩
  via k := ⟨(read x y k).l - p.l,(read x y k).r - p.r⟩
  accounts k := by cases read x y k; simp [mix]; omega

/-- Clipping both sides at the amounts currently diverted reproduces
the complete input to *every* first experiment, including its update. -/
theorem imitate (ne : x ≠ y) (f : Split x y) (h : Memory S) :
    let g := cap x y (f.outside h)
    stable g h ∧ g.outside h = f.outside h ∧ g.via h = f.via h := by
  have u := congrArg Pulses.l (f.accounts h)
  have v := congrArg Pulses.r (f.accounts h)
  simp only [mix] at u v
  intro g
  have same : g.outside h = f.outside h := by
    simp only [g,cap,Nat.min_eq_left (by omega : (f.outside h).l ≤ (read x y h).l),
      Nat.min_eq_left (by omega : (f.outside h).r ≤ (read x y h).r)]
  have via : g.via h = f.via h := by
    simp only [g,cap,show (read x y h).l - (f.outside h).l = (f.via h).l by omega,
      show (read x y h).r - (f.outside h).r = (f.via h).r by omega]
  refine ⟨?_,same,via⟩
  intro _
  have left : (read x y (((),y)::h)).l = (read x y h).l := by
    simp [OldUse.read,evoke,pool,matchPair,mix,Ne.symm ne]
  have right : (read x y (((),y)::h)).r = 1+(read x y h).r := by
    simp [OldUse.read,evoke,pool,matchPair,mix]
  simp only [amt,g,cap,left,right,diff]
  omega

theorem unchanged (ne : x ≠ y) (f : Split x y) (s : State S)
    (N lag : Nat) (o : S) (life w : Nat) (T : Test R 1) :
    log N lag o life w (cap x y (f.outside s.book)) T s = log N lag o life w f T s := by
  cases T with
  | stop => rfl
  | ask p k =>
    obtain ⟨_,l,r⟩ := imitate ne f s.book
    have e : shot N lag o life w s (cap x y (f.outside s.book)) p.1.val p.2 =
        shot N lag o life w s f p.1.val p.2 := by simp only [shot,pulses,wire,l,r]
    simp only [log,e]
    cases k (shot N lag o life w s f p.1.val p.2)
    rfl

theorem stillOne (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t) :
    limited (fun f => stable f s.book) R N lag o life w s 1 ↔ within R N lag o life w s 1 := by
  constructor
  · rintro ⟨T,ok⟩
    refine ⟨T,fun f g e => ?_⟩
    obtain ⟨u,p,_⟩ := imitate ne f s.book
    obtain ⟨v,d,_⟩ := imitate ne g s.book
    have z := ok _ _ u v ((unchanged ne f s N lag o life w T).trans
      (e.trans (unchanged ne g s N lag o life w T).symm))
    have a := (verdict hi lo ..).mp z
    rw [p,d] at a
    exact (verdict hi lo ..).mpr a
  · rintro ⟨T,ok⟩
    exact ⟨T,fun f g _ _ e => ok f g e⟩

theorem minimum (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book) :
    limited (fun f => stable f s.book) R N lag o life w s j ↔
      2 ≤ j ∨ (1 ≤ j ∧ easy x y w s.book (free N lag s.busy)) := by
  cases j with
  | zero =>
    have bad : ¬ limited (fun f => stable f s.book) R N lag o life w s 0 := by
      rintro ⟨T,ok⟩
      cases T
      have f := fixed ne 0 s.book
      let n := gap x y s.book
      have u := fixed ne n s.book
      have e : amt (divert x y 0) s.book = 0 := attained (Or.inl ⟨by omega,by unfold gap at lead; omega⟩)
      have d : amt (divert x y n) s.book = gap x y s.book :=
        attained (Or.inl ⟨by omega,Int.le_refl _⟩)
      have p := (ok _ _ f u rfl).1
      rw [(sides hi lo lead pos _).1,(sides hi lo lead pos _).1,e,d] at p
      unfold level at p
      omega
    simp [bad]
  | succ k =>
    cases k with
    | zero =>
      rw [stillOne ne hi lo,RemainingTests.exact hi lo both a b c pos lead]
      simp [RemainingTests.ready]
    | succ i => exact ⟨fun _ => .inl (by omega),fun _ => enough ne hi lo a b pos lead⟩

#print axioms fixed
#print axioms second
#print axioms twoSigns
#print axioms enough
#print axioms imitate
#print axioms unchanged
#print axioms stillOne
#print axioms minimum

end StableSplit
