import OnlineReading

/-!
# When a finite record identifies the recurrent terminal readings

Only observations through N are supplied. After each earlier move,
the record also includes one verified reading of an available stop.
A single repeat of the complete live code is enough under the
deterministic update law. An equal coarse report is not a repeat.
-/
set_option autoImplicit false
namespace CycleEvidence

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin
open Beforehand Prospective ReadingRoute OnlineReading

universe u v
variable {S : Type u} {V : Type v} {D : System S} {s : Sequence D} {a : S}
  {q : S → V} {report : S → Bool} {onStop onLive : Nat → V} {i j N : Nat}

structure Window (s : Sequence D) (q : S → V) (onLive onStop : Nat → V) (N : Nat) : Prop where
  along : ∀ n, n ≤ N → onLive n = q (s.atTime n)
  side : ∀ n, n < N → ∃ x, s.reject n x ∧ q x = onStop n

def Loop (onLive : Nat → V) (N i j : Nat) := i < j ∧ j ≤ N ∧ onLive i = onLive j

/-- This classification refers only to the prefix and one repeat. -/
def Found (onLive onStop : Nat → V) (i j : Nat) (b : V) :=
  (∃ n, i ≤ n ∧ n < j ∧ onStop n = b) ∧ ∀ m, m < j → onLive m ≠ b

/-- Its meaning concerns the whole infinite run. -/
def Returns (s : Sequence D) (q : S → V) (b : V) :=
  (∀ n, ∃ k x, n ≤ k ∧ s.reject k x ∧ q x = b) ∧ ∀ m, q (s.atTime m) ≠ b

variable (bit : Signal D report) (law : Updates D report q)
  (log : Window s q onLive onStop N) (looped : Loop onLive N i j)
include bit law log looped

theorem shift (n : Nat) :
    q (s.atTime (i+n)) = q (s.atTime (j+n)) := by
  induction n with
  | zero =>
    exact (log.along _ (Nat.le_trans (Nat.le_of_lt looped.1) looped.2.1)).symm.trans
      (looped.2.2.trans (log.along _ looped.2.1))
  | succ n ih =>
    exact update bit law (s.step _) (s.step _) ih ⟨fun _ => goes s _,fun _ => goes s _⟩

theorem earlier (n : Nat) : ∃ m, m < j ∧ (i ≤ n → i ≤ m) ∧
    q (s.atTime n) = q (s.atTime m) := by
  have lt := looped.1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n < j
    · exact ⟨n,l,id,rfl⟩
    · obtain ⟨m,mj,mi,eq⟩ := ih (i+(n-j)) (by omega)
      have same := shift bit law log looped (n-j)
      rw [show j+(n-j) = n by omega] at same
      exact ⟨m,mj,fun _ => mi (by omega),same.symm.trans eq⟩

theorem later {m : Nat} (after : i ≤ m) (n : Nat) :
    ∃ k, n ≤ k ∧ q (s.atTime k) = q (s.atTime m) := by
  have lt := looped.1
  induction n with
  | zero => exact ⟨m,Nat.zero_le _,rfl⟩
  | succ n ih =>
    obtain ⟨k,le,eq⟩ := ih
    by_cases l : n < m
    · exact ⟨m,l,rfl⟩
    · have same := shift bit law log looped (k-i)
      rw [show i+(k-i) = k by omega] at same
      exact ⟨j+(k-i),by omega,same.symm.trans eq⟩

theorem past : Past s q j := by
  intro n
  obtain ⟨m,l,_,e⟩ := earlier bit law log looped n
  exact ⟨m,Nat.le_of_lt l,e.symm⟩

variable (obs : RecordsStops a s) (offer : CanEnd s)
include obs offer

theorem foundIff (b : V) :
    Found onLive onStop i j b ↔ Returns s q b := by
  have le := looped.2.1
  constructor
  · rintro ⟨⟨m,l,r,mv⟩,no⟩
    constructor
    · intro n
      obtain ⟨k,nk,e⟩ := later bit law log looped l n
      obtain ⟨x,u,d⟩ := offer k
      obtain ⟨y,mh,eq⟩ := log.side m (Nat.lt_of_lt_of_le r le)
      obtain ⟨t,dead⟩ := (obs.2 _ _).mp mh
      have xy := update bit law u t e ⟨fun w => (d w).elim,fun w => (dead w).elim⟩
      exact ⟨k,x,nk,(obs.2 _ _).mpr ⟨u,d⟩,xy.trans (eq.trans mv)⟩
    · intro n eq
      obtain ⟨k,h,_,e⟩ := earlier bit law log looped n
      exact no k h ((log.along k (by omega)).trans (e.symm.trans eq))
  · rintro ⟨seen,never⟩
    obtain ⟨k,x,l,u,eq⟩ := seen i
    obtain ⟨m,r,h,e⟩ := earlier bit law log looped k
    obtain ⟨y,mh,ev⟩ := log.side m (Nat.lt_of_lt_of_le r le)
    obtain ⟨t,dead⟩ := (obs.2 _ _).mp mh
    obtain ⟨d,w⟩ := (obs.2 _ _).mp u
    have xy := update bit law d t e ⟨fun z => (w z).elim,fun z => (dead z).elim⟩
    exact ⟨⟨m,h l,r,ev.symm.trans (xy.symm.trans eq)⟩,
      fun n small diff => never n ((log.along _ (by omega)).symm.trans diff)⟩

theorem after {k : Nat} {x : S} (le : j ≤ k) (bad : s.reject k x)
    (diff : ∀ m, q x ≠ q (s.atTime m)) : Returns s q (q x) := by
  constructor
  · intro n
    obtain ⟨m,l,e⟩ := later bit law log looped (Nat.le_trans (Nat.le_of_lt looped.1) le) n
    obtain ⟨y,u,d⟩ := offer m
    obtain ⟨w,v⟩ := (obs.2 _ _).mp bad
    exact ⟨m,y,l,(obs.2 _ _).mpr ⟨u,d⟩,update bit law u w e
      ⟨fun h => (d h).elim,fun h => (v h).elim⟩⟩
  · exact fun m => Ne.symm (diff m)

theorem need (ok : Possible s q) : ∃ b c, b ≠ c ∧ Returns s q b ∧ Returns s q c := by
  obtain ⟨f,fit⟩ := ok
  have seen := past bit law log looped
  obtain ⟨x,step,d⟩ := offer j
  obtain ⟨k,y,u,ky,_,no⟩ := another s bit law obs offer fit seen (Nat.le_refl _)
    ((obs.2 _ _).mpr ⟨step,d⟩)
  obtain ⟨m,z,h,mz,diff,never⟩ := another s bit law obs offer fit seen u ky
  exact ⟨_,_,diff,after bit law log looped obs offer h mz never,
    after bit law log looped obs offer u ky no⟩

omit log looped in
theorem stable (rooted : ∀ x, D.Reach (s.atTime 0) x) {b : V}
    (good : Returns s q b) : Persistent D (fun t => q t = b) := by
  intro x y r eq
  have dead : ¬ Live D x := by
    intro live
    obtain ⟨i,_,same⟩ := ((simulate s bit law obs offer (rooted x)).resolve_right
      fun m => m.1 live).2
    exact good.2 i (same.symm.trans eq)
  exact (still dead r).symm ▸ eq

def Class (q : S → V) (b : V) (t : S) := q t = b

omit bit law log looped obs offer in
theorem possible {b : V} (good : Returns s q b) : Ready s (Class q b) := by
  intro n
  obtain ⟨k,x,l,h,eq⟩ := good.1 n
  exact ⟨x,(Ongoing.later s l).tail (s.available k x h),eq⟩

omit log looped in
theorem realize (rooted : ∀ x, D.Reach (s.atTime 0) x)
    {b c : V} (ne : b ≠ c) (left : Returns s q b) (right : Returns s q c) :
    Fits s q (fun p => p = Class q b ∨ p = Class q c) := by
  constructor
  · apply Unfinished.reconstruct
    · rintro _ (rfl|rfl)
      · exact stable bit law obs offer rooted left
      · exact stable bit law obs offer rooted right
    · rintro _ (rfl|rfl)
      · exact possible left
      · exact possible right
    · intro i x h
      have d := ((obs.2 _ _).mp h).2
      by_cases eq : q x = b
      · exact ⟨_,.inr rfl,fun yes => ne (eq.symm.trans ((atStop d).mp yes))⟩
      · exact ⟨_,.inl rfl,fun yes => eq ((atStop d).mp yes)⟩
  · rintro _ (rfl|rfl) x h y e <;> exact e.symm.trans h

theorem test (rooted : ∀ x, D.Reach (s.atTime 0) x) :
    Possible s q ↔ ∃ b c, b ≠ c ∧ Found onLive onStop i j b ∧ Found onLive onStop i j c := by
  constructor
  · intro h
    obtain ⟨b,c,ne,l,r⟩ := need bit law log looped obs offer h
    exact ⟨b,c,ne,(foundIff bit law log looped obs offer b).mpr l,
      (foundIff bit law log looped obs offer c).mpr r⟩
  · rintro ⟨b,c,ne,l,r⟩
    exact ⟨_,realize bit law obs offer rooted ne
      ((foundIff bit law log looped obs offer b).mp l)
      ((foundIff bit law log looped obs offer c).mp r)⟩

#print axioms shift
#print axioms earlier
#print axioms later
#print axioms past
#print axioms foundIff
#print axioms after
#print axioms need
#print axioms stable
#print axioms possible
#print axioms realize
#print axioms test

end CycleEvidence
