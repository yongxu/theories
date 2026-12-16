import BlindTrial

/-!
# Waiting has an observable physical cost
-/
set_option autoImplicit false
namespace Occupied

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale AssayMarks LocalRivals SpareFlight

def delay (s : State S) : State S := ⟨s.book,1 :: s.busy⟩

theorem holdOne (second : timely o life t.second) (miss : ¬ timely o life t.first) {p : Pulses} (short : 0 < p.r)
    (up : 0 < diff p) (k : p.r ≤ free N lag s.busy) :
    receive N lag o life w s t p = delay s := by
  have e : p.r < p.l := by unfold diff at up; omega
  simp [receive,demand,Nat.min_eq_right (Nat.le_of_lt e),Nat.min_eq_right k,post,capture,
    leftOver,save,second,miss,hold,frame,unbound,delay,Nat.min_eq_right short]

theorem waitOrGrow (contact : touch o life q) {p : Pulses} (short : 0 < p.r)
    (up : 0 < diff p) :
    s.book.length < (receive N lag o life w s q p).book.length ∨
      (p.r ≤ free N lag s.busy ∧ receive N lag o life w s q p = delay s) := by
  have e : p.r < p.l := by unfold diff at up; omega
  by_cases spare : p.r ≤ free N lag s.busy
  · by_cases hit : timely o life q.first
    · left
      have size := gain N lag o life w s q p
      have c : 0 < p.l - min (free N lag s.busy) (demand p) := by unfold demand; omega
      dsimp only at size
      rw [size,if_pos ⟨c,hit⟩]
      omega
    · have second := contact.resolve_left hit
      right
      refine ⟨spare,?_⟩
      exact holdOne second hit short up spare
  · exact .inl (longer contact (by omega) (by omega))

theorem prepare (lo : SecondOnly o life t) (room : (read x y s.book).r < free N lag s.busy)
    (pos : 0 < amt f s.book) :
    (shot N lag o life w s f t .off).2 = delay s := by
  have bound := congrArg Pulses.r (f.accounts s.book)
  apply holdOne lo.1 (fun m => lo.2 m.1)
  · simp [pulses,wire,assay,quiet,route,mix]; omega
  · simpa [pulses,wire,assay,quiet,route,pass,mix,zero,diff,amt] using pos
  · simp only [pulses,wire,assay,quiet,route,if_true,pass,mix,zero] at bound ⊢
    omega

theorem extend (hi : FirstOnly o life r) (lo : SecondOnly o life t) (allow : R t)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book) (room : (read x y s.book).r < free N lag s.busy)
    (next : within R N lag o life w (delay s) j) :
    within R N lag o life w s (j+1) := by
  obtain ⟨T,ok⟩ := next
  refine ⟨.ask ⟨⟨t,allow⟩,.off⟩ (fun _ => T),?_⟩
  intro f g e
  have eq := readBack (first e)
  change Same (wire f quiet s.book (supply w o t) .off)
    (wire g quiet s.book (supply w o t) .off) at eq
  simp only [sameIff,score,Signs] at eq
  by_cases p : 0 < amt f s.book
  · have m := tail e
    change log N lag o life w f T (shot N lag o life w s f t .off).2 =
      log N lag o life w g T (shot N lag o life w s f t .off).2 at m
    rw [prepare lo room p] at m
    exact ok _ _ m
  · rw [AgreesOn,(sides hi lo lead pos f).1,(sides hi lo lead pos g).1,
      (sides hi lo lead pos f).2,(sides hi lo lead pos g).2]
    simp only [amt,level] at p ⊢
    omega

theorem smallOff {a : Int} (va : valid x y s.book a) (contact : touch o life q)
    (small : free N lag s.busy ≤ (read x y s.book).r) :
    s.book.length < (shot N lag o life w s (rival x y s.book a) q .off).2.book.length := by
  apply longer contact <;>
    simp only [pulses,wire,assay,quiet,route,if_true,pass,mix,zero,allocation va] <;> omega

theorem smallLive (lead : (w : Int) ≤ gap x y s.book) (contact : touch o life q)
    (small : free N lag s.busy ≤ (read x y s.book).r) :
    s.book.length < (shot N lag o life w s f q .live).2.book.length := by
  apply longer contact <;> simp only [pulses,hidden,assay,quiet,route,if_true,pass,mix,zero] <;>
    unfold gap diff at lead <;> omega

theorem fullInvert (contact : touch o life q)
    (small : (free N lag s.busy : Int) < cut x y w s.book) {a b : Int}
    (pair : border x y w s.book a b) :
    s.book.length < (shot N lag o life w s (rival x y s.book a) q .invert).2.book.length := by
  have p := inverse (rival x y s.book a) o w s.book q
  rw [amount pair.1] at p
  have sep := pair.2.2
  simp only [cut,level,gap,diff] at small sep
  apply longer contact <;> split at p <;> split at p <;> omega

theorem active {a : Int} {gate : Gate} (v : valid x y s.book a) (p : 0 < a)
    (big : 0 < level x y w s.book)
    (contact : touch o life q) (kind : gate = .live ∨ gate = .off) :
    let e := shot N lag o life w s (rival x y s.book a) q gate
    s.book.length < e.2.book.length ∨ ((read x y s.book).r < free N lag s.busy ∧ e.2 = delay s) := by
  let z := pulses (rival x y s.book a) o w s.book q gate
  have f : (read x y s.book).r < z.r ∧ 0 < diff z := by
    rcases kind with g|g
    · have bound := (live_bound w o q).1
      simp only [z,g,pulses,hidden,assay,quiet,route,if_true,pass,mix,zero,diff] at bound ⊢
      unfold level gap diff at big
      omega
    · simp only [z,g,pulses,wire,assay,quiet,route,if_true,pass,mix,zero,diff,allocation v]
      omega
  rcases waitOrGrow (N := N) (lag := lag) (w := w) (s := s) contact (by omega : 0 < z.r) f.2 with e|e
  · exact .inl e
  · exact .inr ⟨Nat.lt_of_lt_of_le f.1 e.1,e.2⟩

#print axioms holdOne
#print axioms waitOrGrow
#print axioms prepare
#print axioms extend
#print axioms smallOff
#print axioms smallLive
#print axioms fullInvert
#print axioms active

end Occupied
