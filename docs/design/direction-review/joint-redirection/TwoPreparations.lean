import AnInactiveProduct

/-! Can an arbitrarily long preparation be necessary just to
introduce a new partner for z? The test inspects only the given
state and additions of one product commuting with z. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G}
    {x y z a b : G} {n : ℕ} {L : Script G}

/-- Every product in t able to act with z was there in s. -/
def noOutside (s : State G) (z : G) (t : State G) :=
  ∀ x ∈ t, ∀ y ∈ t, x*y ≠ y*x → (x*y)*z ≠ z*(x*y) → x*y ∈ s

def noSecond (s : State G) (z : G) :=
  ∀ a ∈ s, ∀ b ∈ s, a*b ≠ b*a → a*b ≠ z → (a*b)*z = z*(a*b) →
    noOutside s z (insert (a*b) s)

instance (s t : State G) (z : G) : Decidable (noOutside s z t) := by
  unfold noOutside;infer_instance
instance (s : State G) (z : G) : Decidable (noSecond s z) := by
  unfold noSecond;infer_instance

theorem adding.last (grow : adding s L) (on : enabled (run s L) x y)
    (extra : x*y ∉ run s L) : adding s (L ++ [(x,y)]) := by
  induction L generalizing s with
  | nil => exact ⟨on,extra,trivial⟩
  | cons c L ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨yes,fresh,tail⟩ := grow
    rw [run,inserted yes fresh] at on extra
    exact ⟨yes,fresh,ih tail on extra⟩

theorem noProduct (stop : ¬newContact s z n) (grow : adding s L)
    (absent : z ∉ run s L) (time : L.length + 3 ≤ n) : noOutside s z (run s L) := by
  intro x mx y my act live
  by_contra fresh
  have neq : x*y ≠ z := fun e => live (by rw [e])
  have on : enabled (run s L) x y := ⟨mx,my,act⟩
  have extra : x*y ∉ run s L := by
    intro m
    exact stop ⟨L,by omega,by rw [addingSeen grow];exact absent,fun sub =>
      fresh (sub (mem_filter.mpr ⟨by rw [addingSeen grow];exact m,live⟩))⟩
  have inEnd : run s (L ++ [(x,y)]) = insert (x*y) (run s L) := by
    rw [Composite.append,run,run,inserted on extra]
  have along : seen s (L ++ [(x,y)]) = insert (x*y) (run s L) := by
    exact (addingSeen (grow.last on extra)).trans inEnd
  exact stop ⟨L ++ [(x,y)],by simp;omega,by rw [along];simp [absent,Ne.symm neq],
    fun sub => fresh (sub (mem_filter.mpr ⟨by rw [along];exact mem_insert_self ..,live⟩))⟩

theorem noNext (out : z ∉ s) (stop : ¬newContact s z 4) :
    noOutside s z s ∧ noSecond s z := by
  have orig := noProduct (L := []) stop trivial out (by simp)
  refine ⟨orig,?_⟩
  intro x mx y my act ne _
  by_cases old : x*y ∈ s
  · rw [insert_eq_of_mem old];exact orig
  have on : enabled s x y := ⟨mx,my,act⟩
  have h := noProduct (L := [(x,y)]) stop ⟨on,old,trivial⟩
    (by rw [run,run,inserted on old];simp [Ne.symm ne,out]) (by simp)
  rwa [run,run,inserted on old] at h

theorem passiveConfined (inc : s ⊆ t) (m : a ∈ t) (h : a*z = z*a)
    (old : noOutside s z t) : confined (actsWith s z) a := by
  intro x mx act
  obtain ⟨mem,active⟩ := mem_filter.mp mx
  obtain ⟨l,r⟩ := staysSeparate h active
  exact ⟨mem_filter.mpr ⟨old x (inc mem) a m act l,l⟩,
    mem_filter.mpr ⟨old a m x (inc mem) act.symm r,r⟩⟩

/-- No constraints on the supply of newly formed passive items.
They need only preserve confinement. -/
def inside (s : State G) (z x : G) :=
  (x ∈ s ∧ x*z ≠ z*x) ∨ (x*z = z*x ∧ confined (actsWith s z) x)

theorem staysInside (one : noOutside s z s) (two : noSecond s z)
    (a : inside s z x) (b : inside s z y) (live : x*y ≠ y*x) (ne : x*y ≠ z) :
    inside s z (x*y) := by
  rcases a with ⟨mx,ax⟩|⟨px,cx⟩ <;> rcases b with ⟨my,ay⟩|⟨py,cy⟩
  · by_cases h : (x*y)*z = z*(x*y)
    · exact .inr ⟨h,passiveConfined (subset_insert ..) (mem_insert_self ..) h
        (two x mx y my live ne h)⟩
    exact .inl ⟨one x mx y my live h,h⟩
  · exact .inl (mem_filter.mp (cy x (mem_filter.mpr ⟨mx,ax⟩) live).1)
  · exact .inl (mem_filter.mp (cx y (mem_filter.mpr ⟨my,ay⟩) live.symm).2)
  exact .inr ⟨passiveProduct px py,cx.product cy live⟩

theorem noEscape (one : noOutside s z s) (two : noSecond s z)
    (sub : ∀ x ∈ t, inside s z x) (grow : adding t L) (absent : z ∉ run t L) :
    ∀ x ∈ run t L, inside s z x := by
  induction L generalizing t with
  | nil => exact sub
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,fresh,tail⟩ := grow
    rw [run,inserted on fresh] at absent ⊢
    have ne : x*y ≠ z := fun e => absent ((sizeOf tail).2 (mem_insert.mpr (.inl e.symm)))
    apply ih _ tail absent
    intro a m
    rcases mem_insert.mp m with rfl|h
    · exact staysInside one two (sub x on.1) (sub y on.2.1) on.2.2 ne
    exact sub _ h

theorem neverNew (one : noOutside s z s) (two : noSecond s z) :
    ¬newContact s z n := by
  rintro ⟨L,_,no,found⟩
  obtain ⟨A,grow,_,eq⟩ := harvest (Subset.refl s) L
  rw [union_eq_right.mpr (startSub ..)] at eq
  rw [← eq] at found no
  have orig : ∀ x ∈ s, inside s z x := by
    intro x m
    by_cases h : x*z = z*x
    · exact .inr ⟨h,passiveConfined (Subset.refl _) m h one⟩
    exact .inl ⟨m,h⟩
  apply found
  intro x m
  obtain ⟨h,d⟩ := mem_filter.mp m
  exact ((noEscape one two orig grow no x h).resolve_right (fun e => d e.1)).1

/-- No horizon, ambient group order or stock size in this test. -/
theorem twoAreEnough (out : z ∉ s) :
    ¬newContact s z 4 ↔ noOutside s z s ∧ noSecond s z :=
  ⟨noNext out,fun h => neverNew h.1 h.2⟩

theorem onlyTwoPreparations (out : z ∉ s) (ever : newContact s z n) : newContact s z 4 :=
  Classical.byContradiction fun h => neverNew (noNext out h).1 (noNext out h).2 ever

end JointDecision.Attempts.Futures
