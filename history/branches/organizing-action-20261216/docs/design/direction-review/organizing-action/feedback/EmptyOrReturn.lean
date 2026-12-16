import OneGlance

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Restoring what the receiver held on arrival and leaving
it empty select different distinctions in the very same visit. -/

def EmptyAt (h : H) (xs u : List Bool) := outside (walk h (xs++u)) = 0

theorem to_zero (h : H) : outside (walk h (finishWith (outside h))) = 0 := by
  rw [finishWith,outward]
  unfold orient moveBy
  split <;> split <;> simp_all <;> omega

theorem empty_min {h : H} {xs u : List Bool} (ok : EmptyAt h xs u) :
    size (walk h xs) ≤ u.length := by
  rw [EmptyAt,walk_append] at ok
  have low := (OneLook.range (walk h xs) false u).1
  change size (walk h xs) ≤ size (walk (walk h xs) u) + u.length at low
  rw [show size (walk (walk h xs) u) = 0 by rw [size,ok]; rfl,Nat.zero_add] at low
  exact low

theorem joint_empty (h g : H) (xs ys : List Bool) :
    (∃ u, EmptyAt h xs u ∧ EmptyAt g ys u) ↔ outside (walk h xs) = outside (walk g ys) := by
  constructor
  · rintro ⟨u,left,right⟩
    rw [EmptyAt,walk_append] at left right
    have eq := eq_walk (left.trans right.symm) u.reverse
    rwa [reverse_walk,reverse_walk] at eq
  · intro eq
    refine ⟨finishWith (outside (walk h xs)),?_,?_⟩
    · rw [EmptyAt,walk_append]; exact to_zero _
    · rw [EmptyAt,walk_append,eq]; exact to_zero _

/-- Even probing the receiver with arbitrary sequences of
injections cannot separate these two situations exactly when
a common emptying sequence exists. -/
theorem shared_probes (h g : H) (xs ys : List Bool) :
    (∃ u, EmptyAt h xs u ∧ EmptyAt g ys u) ↔
      Dao.Core.Continuation.Same inject observe (walk h xs) (walk g ys) := by
  rw [joint_empty,outside_old]

/-- At both cuts the signs delivered in the two histories
are equal. At the earlier cut one extra b empties both.
At the later cut the same two movements restore both. -/
theorem changed_options (b : Bool) :
    let g := mark (!b)
    let xs := [b,b,b]
    let ys := [b,b]
    let zs := nearWord b
    voices [] xs = voices g ys ∧
    voices [] zs = voices [] xs ++ [b] ∧ voices g zs = voices g ys ++ [b] ∧
    (EmptyAt [] xs [b] ∧ EmptyAt g ys [b]) ∧
    (¬ ∃ u, BackAt [] xs u ∧ BackAt g ys u) ∧
    (BackAt [] zs [!b,b] ∧ BackAt g zs [!b,b]) ∧
    (¬ ∃ u, EmptyAt [] zs u ∧ EmptyAt g zs u) := by
  obtain ⟨left,right,_,early⟩ := same_now b
  obtain ⟨equal,different,both⟩ := later b
  dsimp only
  rw [joint_empty]
  refine ⟨left.trans right.symm,?_,?_,?_,early,both,different⟩
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> exact ⟨rfl,rfl⟩

/-! If both interrupted visits take the same further movements,
neither common task changes its feasibility. In the example
the visitor is at different positions in one fixed word. -/

theorem movement_reflects (h g : H) (zs : List Bool) :
    outside (walk h zs) = outside (walk g zs) ↔ outside h = outside g := by
  refine ⟨?_,fun eq => eq_walk eq zs⟩
  intro same
  have old := eq_walk same zs.reverse
  rwa [reverse_walk,reverse_walk] at old

theorem unchanged_choices (h g : H) (xs ys zs : List Bool) :
    ((∃ u, BackAt h (xs++zs) u ∧ BackAt g (ys++zs) u) ↔
      ∃ u, BackAt h xs u ∧ BackAt g ys u) ∧
    ((∃ u, EmptyAt h (xs++zs) u ∧ EmptyAt g (ys++zs) u) ↔
      ∃ u, EmptyAt h xs u ∧ EmptyAt g ys u) := by
  simp only [shared_finish,joint_empty,displacement,walk_append,movement_reflects,and_self]

/-- Both cuts lie in the same unbranched script, even if the
sender receives no information at all. -/
theorem different_positions (b : Bool) :
    let h := mark (!b)
    let p := line (nearWord b)
    run [] p = [b,b,b] ++ [!b] ∧ run h p = [b,b] ++ [b,!b] ∧
    voices [] [b,b,b] = voices h [b,b] ∧ voices h [b,b,b] = voices h [b,b] ∧
    voices [] (run [] p) = voices h (run h p) ∧ cost [] p = 0 ∧ cost h p = 0 := by
  dsimp only
  rw [run_line,run_line,cost_line,cost_line]
  cases b <;> decide

/-- A common query rule still cannot recover the starting
balance when the whole receiver interface agrees at takeover. -/
theorem no_recovery_probe (b : Bool) (p : Plan) :
    let xs := [b,b,b]
    let ys := [b,b]
    let g := mark (!b)
    ¬ (BackAt [] xs (run (walk [] xs) p) ∧ BackAt g ys (run (walk g ys) p)) := by
  obtain ⟨_,_,eq,diff⟩ := same_now b
  dsimp only
  rw [(same_plan eq p).1]
  exact fun ⟨left,right⟩ => diff ⟨_,left,right⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
