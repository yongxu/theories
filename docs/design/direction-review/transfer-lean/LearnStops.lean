import CycleEvidence

/-!
# A finite test and an actual pair of explaining predicates

Only onLive 0..N and onStop 0..N-1 are queried. A missing loop
returns none. A loop without two suitable outcomes returns some none.
A successful result is some (some (b,c)), with the two actual codes.
-/
set_option autoImplicit false
namespace LearnStops

open Intrinsic Intrinsic.System Ongoing ReadingRoute Prospective OnlineReading CycleEvidence

universe u v
variable {V : Type v} [DecidableEq V] {onLive onStop : Nat → V} {N i j : Nat}
  {b c : V}

def repeatAt (v : Nat → V) (N : Nat) :=
  (List.range (N+1)).findSome? fun j =>
    ((List.range j).find? (fun i => decide (v i = v j))).map (fun i => (i,j))

def candidates (live stop : Nat → V) (i j : Nat) :=
  ((List.range j).filter (fun k => decide (i ≤ k) &&
    (List.range j).all (fun n => decide (live n ≠ stop k)))).map stop

def pick (xs : List V) : Option (V × V) :=
  match xs with
  | [] => none
  | a::rest => (rest.find? (fun b => decide (a ≠ b))).map (fun b => (a,b))

def learn (live stop : Nat → V) (N : Nat) : Option (Option (V × V)) :=
  (repeatAt live N).map fun w => pick (candidates live stop w.1 w.2)

theorem repeated (r : repeatAt onLive N = some (i,j)) : Loop onLive N i j := by
  obtain ⟨as,t,bs,e,h,_⟩ := List.findSome?_eq_some_iff.mp r
  obtain ⟨u,k,eq⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have member : t ∈ List.range (N+1) := by rw [e]; simp
  have test := List.find?_some k
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some k),
    Nat.le_of_lt_succ (List.mem_range.mp member),of_decide_eq_true test⟩

theorem pending :
    learn onLive onStop N = none ↔ ∀ i j, ¬ Loop onLive N i j := by
  unfold learn repeatAt
  rw [Option.map_eq_none_iff,List.findSome?_eq_none_iff]
  constructor
  · rintro h i j ⟨lt,le,eq⟩
    have m := h j (List.mem_range.mpr (Nat.lt_succ_of_le le))
    rw [Option.map_eq_none_iff,List.find?_eq_none] at m
    exact m i (List.mem_range.mpr lt) (decide_eq_true eq)
  · intro h j m
    rw [Option.map_eq_none_iff,List.find?_eq_none]
    exact fun i k eq => h i j ⟨List.mem_range.mp k,
      Nat.le_of_lt_succ (List.mem_range.mp m),of_decide_eq_true eq⟩

theorem mem :
    b ∈ candidates onLive onStop i j ↔ Found onLive onStop i j b := by
  constructor
  · intro h
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,k⟩ := List.mem_filter.mp m
    obtain ⟨l,v⟩ := Bool.and_eq_true_iff.mp k
    exact ⟨⟨n,of_decide_eq_true l,List.mem_range.mp r,rfl⟩,
      fun m q => of_decide_eq_true (List.all_eq_true.mp v m (List.mem_range.mpr q))⟩
  · rintro ⟨⟨n,l,r,rfl⟩,v⟩
    exact List.mem_map.mpr ⟨n,List.mem_filter.mpr ⟨List.mem_range.mpr r,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true l,List.all_eq_true.mpr fun m q =>
        decide_eq_true (v m (List.mem_range.mp q))⟩⟩,rfl⟩

theorem picked {xs : List V} (h : pick xs = some (b,c)) : b ≠ c ∧ b ∈ xs ∧ c ∈ xs := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    obtain ⟨v,m,eq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have test := List.find?_some m
    exact ⟨of_decide_eq_true test,.head _,.tail _ (List.mem_of_find?_eq_some m)⟩

theorem noPair {xs : List V} :
    pick xs = none ↔ ¬ ∃ b c, b ≠ c ∧ b ∈ xs ∧ c ∈ xs := by
  constructor
  · intro h
    cases xs with
    | nil => simp
    | cons a xs =>
      unfold pick at h
      rw [Option.map_eq_none_iff,List.find?_eq_none] at h
      have same : ∀ v ∈ a::xs, a = v := by
        intro v m
        cases m with
        | head => rfl
        | tail _ k =>
          exact Decidable.byContradiction fun ne => h v k (decide_eq_true ne)
      exact fun ⟨b,c,ne,m,n⟩ => ne ((same _ m).symm.trans (same _ n))
  · intro h
    cases e : pick xs with
    | none => rfl
    | some bc =>
      obtain ⟨b,c⟩ := bc
      exact (h ⟨b,c,picked e⟩).elim

private theorem count {xs ys : List V} (unique : xs.Nodup) (inside : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have m := inside (.head _)
    obtain ⟨no,rest⟩ := List.nodup_cons.mp unique
    have le : xs.length ≤ (ys.erase x).length := ih rest fun z h =>
      (List.mem_erase_of_ne (fun (eq : z = x) => no (eq ▸ h))).mpr (inside (.tail _ h))
    rw [List.length_erase_of_mem m] at le
    have pos := List.length_pos_of_mem m
    rw [List.length_cons]
    omega

/-- The search has to decide by the time the number of transitions
equals an upper bound on the number of live readings. -/
theorem bound (values : List V) (size : values.length ≤ N)
    (cover : ∀ n, n ≤ N → onLive n ∈ values) :
    learn onLive onStop N ≠ none := by
  intro none
  have unique : ((List.range (N+1)).map onLive).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun {i j} _ hj lt eq =>
      pending.mp none i j ⟨lt,Nat.le_of_lt_succ (List.mem_range.mp hj),eq⟩
  have le : ((List.range (N+1)).map onLive).length ≤ values.length := by
    apply count unique
    intro x h
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp h
    exact cover _ (Nat.le_of_lt_succ (List.mem_range.mp m))
  rw [List.length_map,List.length_range] at le
  exact Nat.not_succ_le_self _ (Nat.le_trans le size)

variable {S : Type u} {D : System S} {s : Sequence D} {a : S}
  {q : S → V} {report : S → Bool}
  (bit : Signal D report) (law : Updates D report q)
  (log : Window s q onLive onStop N)
  (obs : RecordsStops a s) (offer : CanEnd s)
include bit law log obs offer

theorem positive (ok : learn onLive onStop N = some (some (b,c))) :
    b ≠ c ∧ Returns s q b ∧ Returns s q c := by
  obtain ⟨⟨i,j⟩,e,pair⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨ne,m,n⟩ := picked pair
  have check := foundIff bit law log (repeated e) obs offer
  exact ⟨ne,(check b).mp (mem.mp m),(check c).mp (mem.mp n)⟩

theorem explains (rooted : ∀ x, D.Reach (s.atTime 0) x)
    (ok : learn onLive onStop N = some (some (b,c))) :
    Fits s q (fun p => p = Class q b ∨ p = Class q c) := by
  obtain ⟨ne,h,k⟩ := positive bit law log obs offer ok
  exact realize bit law obs offer rooted ne h k

theorem negative (no : learn onLive onStop N = some none) : ¬ Possible s q := by
  obtain ⟨⟨i,j⟩,e,pair⟩ := Option.map_eq_some_iff.mp no
  intro ok
  obtain ⟨b,c,ne,l,r⟩ := need bit law log (repeated e) obs offer ok
  have check := foundIff bit law log (repeated e) obs offer
  exact noPair.mp pair ⟨b,c,ne,mem.mpr ((check b).mpr l),mem.mpr ((check c).mpr r)⟩

theorem decided (rooted : ∀ x, D.Reach (s.atTime 0) x)
    (done : learn onLive onStop N ≠ none) :
    Possible s q ↔ ∃ b c, learn onLive onStop N = some (some (b,c)) := by
  constructor
  · intro ok
    cases e : learn onLive onStop N with
    | none => exact (done e).elim
    | some result =>
      cases result with
      | none => exact (negative bit law log obs offer e ok).elim
      | some pair =>
        obtain ⟨b,c⟩ := pair
        exact ⟨b,c,rfl⟩
  · exact fun ⟨_,_,e⟩ => ⟨_,explains bit law log obs offer rooted e⟩

-- A transient extra stop code does not count. Nor does a code
-- already seen while continuing, even if it was only seen once.
#guard learn (fun n => n % 2) (fun n => n % 2 + 2) 1 == none
#guard learn (fun n => n % 2) (fun n => n % 2 + 2) 2 == some (some (2,3))
#guard learn (fun n => n % 2) (fun _ => 2) 2 == some none
#guard learn (fun n => min n 1) (fun n => if n = 0 then 3 else 2) 2 == some none
#guard learn (fun n => if n = 0 then 3 else n % 2) (fun n => n % 2 + 2) 3 == some none

#print axioms repeated
#print axioms pending
#print axioms mem
#print axioms picked
#print axioms noPair
#print axioms bound
#print axioms positive
#print axioms explains
#print axioms negative
#print axioms decided

end LearnStops
