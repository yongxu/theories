import SharedStock

/- Which part of the sweep witness depends on aligning the scoring with the
order? Keep its scoring fixed and permute the rows arbitrarily. -/
set_option autoImplicit false
namespace OrbitAudit.Stock

variable {S X : Type} {A B : List S} {d : List (S → X)} {xs spent : List X}

variable [DecidableEq X]

omit [DecidableEq X] in
theorem sameOwner (h : across A B d) {m n : S → X} {x : X}
    (atM : m ∈ d) (atN : n ∈ d) (source : only A B m x) :
    (x ∈ A.map n ↔ n = m) ∧ (n ≠ m → only B A n x) := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp atM
  have perm : (p ++ m::q).Perm (m::(p++q)) := List.perm_middle
  have elsewhere : n ≠ m → only B A n x := by
    intro ne
    exact h m _ perm x source n ((List.mem_cons.mp (perm.mem_iff.mp atN)).resolve_left ne)
  exact ⟨⟨fun ha => Classical.byContradiction fun ne => (elsewhere ne).2 ha,
    fun e => e.symm ▸ source.1⟩,elsewhere⟩

theorem location (h : across A B d) {m n : S → X} {x : X}
    (atM : m ∈ d) (atN : n ∈ d) (source : only A B m x) :
    (n = m → entry A B n x = leftWin x) ∧ (n ≠ m → entry A B n x = rightWin x) := by
  constructor
  · rintro rfl
    simp [entry,flag,leftWin,source.1,source.2]
  intro ne
  have other := (sameOwner h atM atN source).2 ne
  simp [entry,flag,rightWin,other.1,other.2]

private theorem orderedRun (w : X → Nat) (unique : xs.Nodup) (size : xs.length = d.length)
    (new : ∀ x ∈ xs, x ∉ spent) (scores : ∀ z, z ∉ spent → w z = priority xs z)
    (seen : ∀ x ∈ xs, ∀ m ∈ d, offered A B m x) :
    play A B w spent d = List.zipWith (entry A B) d xs := by
  induction d generalizing xs spent with
  | nil => simp [play]
  | cons m ms ih =>
    cases xs with
    | nil => simp at size
    | cons x ys =>
      have bare := new x (List.mem_cons_self ..)
      have hi : w x = ys.length + 2 := by rw [scores x bare,priority,if_pos rfl]
      have top := topEvent w m x (by omega) bare
        (seen x (List.mem_cons_self ..) m (List.mem_cons_self ..)) (by
          intro z hz ne
          rw [scores z hz,priority,if_neg ne,hi]
          have := bounds ys z
          omega)
      have clean := List.nodup_cons.mp unique
      have fresh : ∀ y ∈ ys, y ∉ x::spent := by
        intro y hy bad
        rcases List.mem_cons.mp bad with rfl | old
        · exact clean.1 hy
        exact new y (List.mem_cons_of_mem _ hy) old
      have eq : ∀ z, z ∉ x::spent → w z = priority ys z := by
        intro z hz
        rw [scores z (fun bad => hz (List.mem_cons_of_mem _ bad)),priority,
            if_neg (fun he => hz (List.mem_cons.mpr (.inl he)))]
      rw [play]
      simp only [top,List.zipWith_cons_cons]
      exact congrArg (entry A B m x :: ·) (ih clean.2 (Nat.succ.inj size) fresh eq
        fun y hy n hn => seen y (List.mem_cons_of_mem _ hy) n (List.mem_cons_of_mem _ hn))

/-- Each row order takes the same prizes in the same order. At slot i,
location says A wins exactly when the row assigned prize i is back in place. -/
theorem anyOrder (h : across A B d) (plan : listed A B d xs)
    (other : List (S → X)) (perm : other.Perm d) :
    play A B (priority xs) [] other = List.zipWith (entry A B) other xs := by
  apply orderedRun _ (distinctPlan h plan) _ (by simp) (fun _ _ => rfl)
  · intro x hx n hn
    obtain ⟨m,hm,home⟩ := fromList plan x hx
    by_cases eq : n = m
    · exact .inl (eq.symm ▸ home.1)
    exact .inr ((sameOwner h hm (perm.mem_iff.mp hn) home).2 eq).1
  · rw [perm.length_eq]
    exact listSize plan

private theorem orderedWins (plan : listed A B d xs) :
    List.zipWith (entry A B) d xs = xs.map leftWin ∧
    List.zipWith (entry B A) d xs = xs.map rightWin := by
  induction d generalizing xs with
  | nil => cases xs <;> simp_all [listed]
  | cons m ms ih =>
    cases xs with
    | nil => contradiction
    | cons x ys =>
      rw [listed] at plan
      have f := ih plan.2
      have win : entry A B m x = leftWin x := by
        simp [entry,flag,leftWin,plan.1.1,plan.1.2]
      have lose : entry B A m x = rightWin x := by
        simp [entry,flag,rightWin,plan.1.1,plan.1.2]
      simp only [List.zipWith_cons_cons,List.map_cons,win,lose,f.1,f.2,and_self]

/-- The side that statically wins at most once can sweep the table after
depletion. In the cyclic shift the other side sweeps, with identically timed
withdrawals. Each prize in xs was exclusive to A in its original row.
Any other outcomes, including shared ones, get positive scores too. -/
theorem sweep_iff (large : 2 ≤ d.length) (h : across A B d) :
    (∀ m ∈ d, ∃ x, only A B m x) ↔
      ∃ (w : X → Nat) (xs : List X), (∀ z, 0 < w z) ∧ xs.Nodup ∧ xs.length = d.length ∧
        play A B w [] d = xs.map leftWin ∧
        play A B w [] (shift d) = xs.map rightWin := by
  constructor
  · intro possible
    obtain ⟨xs,plan⟩ := getList possible
    have distinct := distinctPlan h plan
    refine ⟨priority xs,xs,fun z => (bounds xs z).1,distinct,listSize plan,?_,?_⟩
    · exact (anyOrder h plan d (.refl _)).trans (orderedWins plan).1
    · exact (anyOrder h plan (shift d) (sameRows d)).trans
        (orderedWins (rotatedPlan large h plan)).2
  · rintro ⟨w,xs,_,_,_,yes,_⟩
    apply needed [] w
    rw [yes]
    intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    rfl

/-- Directly consume the proved finite Boolean test. The change between
the two runs is *only* moving the first row to the end. -/
theorem checkedSweep {k : Nat} (positive : 0 < k) (len : d.length = k+1)
    (pass : Tiers.check A B k d.length d 0 0 = true) :
    (∀ m ∈ d, ∃ x, only A B m x) ↔
      ∃ (w : X → Nat) (xs : List X), (∀ z, 0 < w z) ∧ xs.Nodup ∧ xs.length = d.length ∧
        play A B w [] d = xs.map leftWin ∧
        play A B w [] (shift d) = xs.map rightWin :=
  sweep_iff (by omega) (checkedAcross len pass)

#print axioms sameOwner
#print axioms location
#print axioms anyOrder
#print axioms sweep_iff
#print axioms checkedSweep

end OrbitAudit.Stock
