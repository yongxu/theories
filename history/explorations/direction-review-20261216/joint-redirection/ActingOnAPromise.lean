import TheLastPreparation

/-! One bit about the commitments suffices to execute the
promised uses as well. The user names an actual positive goal.
It need not be accompanied by a deadline or family label. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
variable {g t : State M} {z : M} {L : Script M}

theorem withoutDirection (sign : Bool) (old : within stock g 2) (skip : direction sign ∉ g) :
    ∃ L, adding stock L ∧ L.length ≤ 2 ∧ g ⊆ run stock L ∧ direction sign ∉ run stock L := by
  have late : ¬within stock {direction sign} 1 := (notMerelyPreserved sign).2
  obtain ⟨A,len,yes⟩ := old
  obtain ⟨B,grow,b,e⟩ := harvest (Subset.refl stock) A
  have good : g ⊆ run stock B := by rw [e];exact (yes.trans (endSub ..)).trans subset_union_right
  by_cases no : direction sign ∉ run stock B
  · exact ⟨B,grow,b.trans len,good,no⟩
  obtain ⟨D,k,m⟩ := lastProduct late (b.trans len) (Classical.byContradiction no) good skip
  obtain ⟨Q,add,q,eq⟩ := harvest (Subset.refl stock) D
  exact ⟨Q,add,by omega,by rw [eq];exact (m.trans (endSub ..)).trans subset_union_right,
    fun bad => late ⟨_,q.trans k,singleton_subset_iff.mpr bad⟩⟩

theorem afterSaving (x : M) (out : x ∉ stock) (inUse : x ∈ run stock L)
    (add : adding stock L) (time : L.length ≤ 2) (has : g ⊆ run stock L) :
    within (insert x stock) g 1 := by
  obtain ⟨A,b,yes⟩ := canSkip (subset_insert x stock) add
    (fun sub => out (sub (mem_inter.mpr ⟨mem_insert_self ..,inUse⟩))) has
  exact ⟨A,by omega,yes⟩

theorem oneRemains (absent : z ∉ t) (skip : z ∉ g) (ready : within t g 1) :
    serves t (insert z t) g 1 := by
  have no : ¬within t {z} 0 := by
    rintro ⟨L,k,h⟩
    have nil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst L
    exact absent (h (mem_singleton_self _))
  exact (firstTime (Subset.refl t) absent no ready).mpr (.inl skip)

def overThree (sign : Bool) (g : State M) :=
  ∃ tree : Plan M, g ⊆ finish (larger sign) 2 tree ∧ g ⊆ finish enlarged 2 tree ∧
    g ⊆ finish alternative 2 tree

/-- When the bridge is on the old path, the first response
supplies it on the other side. The other two deliveries were
already ahead by one. The meeting case is the reverse. -/
theorem withoutClock (sign : Bool) (old : within stock g 2) (skip : direction sign ∉ g) :
    overThree sign g := by
  obtain ⟨L,add,time,has,no⟩ := withoutDirection sign old skip
  by_cases h : bridge ∈ run stock L
  · have early : within enlarged g 1 := afterSaving _ (by decide) h add time has
    obtain ⟨plan,l,right⟩ := oneRemains (by cases sign <;> decide : direction sign ∉ enlarged)
      skip early
    obtain ⟨A,len,extra⟩ := more (by decide : enlarged ⊆ step alternative meeting (r 2)) early
    refine ⟨.ask meeting (r 2) (fixed A) plan,?_,?_,?_⟩
    · have off : ¬enabled (larger sign) meeting (r 2) := by cases sign <;> decide
      rw [finish,path,if_neg off,run,step,if_neg off];exact right
    · have off : ¬enabled enlarged meeting (r 2) := by decide
      rw [finish,path,if_neg off,run,step,if_neg off];exact l
    rw [finish,path,if_pos (by decide : enabled alternative meeting (r 2)),fixedPath _ _ _ len,run]
    exact extra
  by_cases m : meeting ∈ run stock L
  · have early : within alternative g 1 := afterSaving _ (by decide) m add time has
    let c := step enlarged (r 2) bridge
    have sub : alternative ⊆ c := by decide
    obtain ⟨plan,l,right⟩ := oneRemains (by cases sign <;> decide : direction sign ∉ c)
      skip (more sub early)
    obtain ⟨A,len,extra⟩ := early
    refine ⟨.ask (r 2) bridge plan (fixed A),?_,?_,?_⟩
    · have on : enabled (larger sign) (r 2) bridge := by cases sign <;> decide
      have eq : step (larger sign) (r 2) bridge = insert (direction sign) c := by
        cases sign <;> decide
      rw [finish,path,if_pos on,run,eq];exact right
    · rw [finish,path,if_pos (by decide : enabled enlarged (r 2) bridge),run]
      exact l
    have off : ¬enabled alternative (r 2) bridge := by decide
    rw [finish,path,if_neg off,run,step,if_neg off,fixedPath _ _ _ len];exact extra
  have use {t : State M} (sub : stock ⊆ t) (away : t ∩ run stock L ⊆ stock) :
      g ⊆ finish t 2 (fixed L) := by
    rw [finish,fixedPath _ _ _ time]
    exact has.trans (avoidMany sub add away)
  have left : enlarged ∩ run stock L ⊆ stock := fun _ e =>
    (mem_insert.mp (mem_inter.mp e).1).resolve_left (fun i => h (i ▸ (mem_inter.mp e).2))
  refine ⟨fixed L,use (by cases sign <;> decide) ?_,use (by decide) left,use (by decide) ?_⟩
  · intro x e
    obtain ⟨p,q⟩ := mem_inter.mp e
    exact left (mem_inter.mpr ⟨(mem_insert.mp p).resolve_left (fun i => no (i ▸ q)),q⟩)
  intro x e
  obtain ⟨p,q⟩ := mem_inter.mp e
  exact (mem_insert.mp p).resolve_left (fun i => m (i ▸ q))

end InTime.Arrivals.Remainder
