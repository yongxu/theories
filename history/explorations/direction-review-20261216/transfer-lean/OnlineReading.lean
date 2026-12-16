import RouteReadings
import Prospective

/-!
# The cost of updating a reading online

The only new input after each transition is whether the destination
has a successor. The state of the reader must update deterministically.
An update law has to work even on branches that were not chosen.
The evidence itself is still limited to the recorded route.
-/
set_option autoImplicit false
namespace OnlineReading

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin
open Beforehand Prospective ReadingRoute RouteReadings

universe u v
variable {S : Type u} {V : Type v} {D : System S} (s : Sequence D)
  {q : S → V} {a : S} {f : (S → Prop) → Prop} {k : Nat}

def Signal (D : System S) (report : S → Bool) :=
  ∀ x, report x = true ↔ Live D x

/-- The output can be read from the entire machine state. There is
no extra free copy of the input bit at the output. -/
def Updates (D : System S) (report : S → Bool) (q : S → V) :=
  ∃ update : V → Bool → V, ∀ ⦃x y⦄, D.step x y → q y = update (q x) (report y)

def States (report : S → Bool) (k : Nat) :=
  ∃ q : S → Fin k, Updates D report q ∧ Possible s q

/-- Every actual position admits an immediate stop. There can be
several ways to keep moving at each position. -/
def CanEnd := ∀ n, ∃ x, D.step (s.atTime n) x ∧ ¬ Live D x

def Past (q : S → V) (n : Nat) := ∀ j, ∃ i, i ≤ n ∧ q (s.atTime i) = q (s.atTime j)

theorem past (fin : FinitePred (Occurs s q)) : ∃ n, Past s q n := by
  obtain ⟨bs,h⟩ := fin
  obtain ⟨n,all⟩ := collected s q bs
  exact ⟨n,fun j => all _ (h _ ⟨j,rfl⟩) ⟨j,rfl⟩⟩

variable {report : S → Bool}

theorem sameReport (bit : Signal D report) {x y : S} (h : Live D x ↔ Live D y) :
    report x = report y := by
  have b := (bit x).trans (h.trans (bit y).symm)
  cases ex : report x <;> cases ey : report y <;> simp_all

theorem update (bit : Signal D report) (law : Updates D report q)
    {x y z w : S} (e : D.step x y) (d : D.step z w) (same : q x = q z)
    (h : Live D y ↔ Live D w) : q y = q w := by
  obtain ⟨_,rule⟩ := law
  rw [rule e,rule d,same,sameReport bit h]

/-- Even a physical detour through unchosen live states can supply
only a reading on the actual path or one of its rejected stops. -/
theorem simulate (bit : Signal D report) (law : Updates D report q)
    (obs : RecordsStops a s) (offer : CanEnd s)
    {n : Nat} {t : S} (r : D.Reach (s.atTime n) t) :
    (Live D t ∧ ∃ i, n ≤ i ∧ q t = q (s.atTime i)) ∨
      (¬ Live D t ∧ ∃ i x, n ≤ i ∧ s.reject i x ∧ q t = q x) := by
  induction r with
  | refl => exact .inl ⟨goes s _,n,Nat.le_refl _,rfl⟩
  | @tail z w _ e ih =>
    rcases ih with ⟨_,i,le,eq⟩ | ⟨dead,_⟩
    · by_cases l : Live D w
      · exact .inl ⟨l,i+1,Nat.le_succ_of_le le,
          update bit law e (s.step i) eq ⟨fun _ => goes s _,fun _ => l⟩⟩
      · obtain ⟨x,step,d⟩ := offer i
        exact .inr ⟨l,i,x,le,(obs.2 i x).mpr ⟨step,d⟩,
          update bit law e step eq ⟨fun h => (l h).elim,fun h => (d h).elim⟩⟩
    · exact (dead ⟨w,e⟩).elim

/-- Any sufficiently late rejection needs another rejected stop whose
reading never occurs along the continuing sequence. -/
theorem another (bit : Signal D report) (law : Updates D report q)
    (obs : RecordsStops a s) (offer : CanEnd s) (ok : Fits s q f)
    {n k : Nat} (seen : Past s q n) (le : n ≤ k) {x : S} (bad : s.reject k x) :
    ∃ i y, n ≤ i ∧ s.reject i y ∧ q y ≠ q x ∧ ∀ j, q y ≠ q (s.atTime j) := by
  obtain ⟨p,_,v,vis,l,miss⟩ := reason s q ok ((unionIff s _).mpr ⟨k,bad⟩)
  have never (j : Nat) : ¬ p (s.atTime j) := by
    intro h
    obtain ⟨i,before,eq⟩ := seen j
    exact miss ⟨x,.refl _,v ((later s (Nat.le_trans before le)).tail (s.available _ _ bad))
      (vis _ h _ eq.symm)⟩
  obtain ⟨t,r,h⟩ := l n
  rcases simulate s bit law obs offer r with ⟨_,j,_,eq⟩ | ⟨_,i,y,after,b,eq⟩
  · exact (never j (vis _ h _ eq)).elim
  · have py := vis _ h _ eq
    exact ⟨i,y,after,b,fun u => miss ⟨x,.refl _,vis _ py _ u⟩,
      fun j same => never j (vis _ py _ same)⟩

/-- Four *witnessed* distinctions. Both pre-stop states occur on
the chosen sequence. Both stop states are incident to it. -/
theorem four (bit : Signal D report) (law : Updates D report q)
    (obs : RecordsStops a s) (offer : CanEnd s) (ok : Fits s q f)
    (finite : FinitePred (Occurs s q)) :
    ∃ i j y z, s.reject i y ∧ s.reject j z ∧
      q (s.atTime i) ≠ q (s.atTime j) ∧ q y ≠ q z ∧
      ∀ m, q y ≠ q (s.atTime m) ∧ q z ≠ q (s.atTime m) := by
  obtain ⟨n,seen⟩ := past s finite
  obtain ⟨x,e,d⟩ := offer n
  obtain ⟨i,y,l,b,_,u⟩ := another s bit law obs offer ok seen (Nat.le_refl _)
    ((obs.2 n x).mpr ⟨e,d⟩)
  obtain ⟨j,z,_,c,ne,v⟩ := another s bit law obs offer ok seen l b
  obtain ⟨ey,dy⟩ := (obs.2 _ _).mp b
  obtain ⟨ez,dz⟩ := (obs.2 _ _).mp c
  have diff : q (s.atTime i) ≠ q (s.atTime j) := fun eq =>
    ne (update bit law ez ey eq.symm ⟨fun h => (dz h).elim,fun h => (dy h).elim⟩)
  exact ⟨i,j,y,z,b,c,diff,Ne.symm ne,fun m => ⟨u m,v m⟩⟩

theorem lower (bit : Signal D report) (obs : RecordsStops a s) (offer : CanEnd s)
    (online : States s report k) : 4 ≤ k := by
  obtain ⟨q,law,f,ok⟩ := online
  obtain ⟨i,j,y,z,_,_,diff,ne,fresh⟩ := four s bit law obs offer ok
    ⟨List.finRange _,fun _ _ => List.mem_finRange _⟩
  obtain ⟨yi,zi⟩ := fresh i
  obtain ⟨yj,zj⟩ := fresh j
  omega

/-- If the live/stop bit is supplied again for free when computing
the answer, count only the remaining memory states. -/
def WithInput (report : S → Bool) (k : Nat) :=
  ∃ q : S → Fin k, Updates D report q ∧ Possible s (fun x => (q x,report x))

theorem withLower (bit : Signal D report) (obs : RecordsStops a s) (offer : CanEnd s)
    (online : WithInput s report k) : 2 ≤ k := by
  obtain ⟨u,⟨rule,step⟩,f,h⟩ := online
  let q := fun x => (u x,report x)
  have law : Updates D report q := by
    refine ⟨fun p b => (rule p.1 b,b),?_⟩
    intro x y e
    exact Prod.ext (step e) rfl
  have finite : FinitePred (Occurs s q) := by
    refine ⟨(List.finRange k).map (fun i => (i,true)),?_⟩
    rintro _ ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_finRange _,Prod.ext rfl ((bit _).mpr (goes s i)).symm⟩
  obtain ⟨i,j,_,_,_,_,diff,_⟩ := four s bit law obs offer h finite
  have ne : u (s.atTime i) ≠ u (s.atTime j) :=
    fun eq => diff (Prod.ext eq (sameReport bit ⟨fun _ => goes s _,fun _ => goes s _⟩))
  omega

#print axioms past
#print axioms sameReport
#print axioms update
#print axioms simulate
#print axioms another
#print axioms four
#print axioms lower
#print axioms withLower

end OnlineReading
