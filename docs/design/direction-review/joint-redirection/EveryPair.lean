import OneExcluded

/-!
Recurrence of ordered pairs rules out a stalled schedule in a state
with a real opportunity. It need not give any particular place an
opportunity at the right time.
-/
set_option autoImplicit false
namespace Division.Return.OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I]
    {r : State I K} {m : I} {s : ℕ → I × I}

def recurs (s : ℕ → I × I) :=
  ∀ i j, i ≠ j → ∀ n, ∃ t, n ≤ t ∧ s t = (i,j)

theorem reaches (h : Hub r.rows m) (all : recurs s) (can : ∀ n, ¬quiet (run r s n)) :
    keepsMoving r s := by
  intro n
  by_contra no
  have same (k : ℕ) (l : n ≤ k) : run r s k = run r s n := by
    induction k,l using Nat.le_induction with
    | base => rfl
    | succ t l ih =>
      exact (not_ne_iff.mp (show ¬ moved r s t from fun ne => no ⟨t,l,ne⟩)).trans ih
  apply can n
  intro i j on
  obtain ⟨_,prev⟩ := current h s n
  obtain ⟨t,l,e⟩ := all i j ((Amount.admissible prev _ _ _).mp on).2.1 n
  apply no
  refine ⟨t,l,(movement h t).mpr ?_⟩
  rw [e,same t l]
  exact on

theorem exactCondition [Fintype I] (h : Hub r.rows m) (total : JointDecision.Field.balanced r.data)
    (all : recurs s) :
    keepsMoving r s ↔ ∃ a, omitted r s a :=
  (show keepsMoving r s ↔ ∀ n, ¬quiet (run r s n) from
    ⟨neverRest,reaches h all⟩).trans (unrepresented h total)

/-- A single interval in which one sender gets to try all the other
sites without being pre-empted. Retrying or choosing its order
adaptively does not affect the guarantee. -/
def turn (s : ℕ → I × I) (a : I) (n u : ℕ) :=
  (∀ t, n ≤ t → t < u → (s t).1 = a) ∧
  ∀ j, a ≠ j → ∃ t, n ≤ t ∧ t < u ∧ (s t).2 = j

theorem oneTurn (h : Hub r.rows m) {a : I} {n u : ℕ} (block : turn s a n u) :
    ¬pending (run r s u) a := by
  intro p
  have avoid := ((remaining h a u).mp p).2
  have still (k : ℕ) (nk : n ≤ k) (ku : k ≤ u) : run r s k = run r s n := by
    induction k,nk using Nat.le_induction with
    | base => rfl
    | succ t l ih =>
      have d : ¬moved r s t := fun ne => avoid t ku ⟨ne,.inl (block.1 t l ku).symm⟩
      exact (not_ne_iff.mp d).trans (ih (by omega))
  obtain ⟨b,now⟩ := current h s n
  have nu : n ≤ u := by
    -- The initially distinguished row and a leaf are distinct whenever
    -- a is pending. The hub at the end provides a different target.
    obtain ⟨c,final⟩ := current h s u
    have diff : a ≠ c := by rintro rfl;exact final.large.ne p.1.symm
    obtain ⟨_,l,q,_⟩ := block.2 c diff
    omega
  have before := p
  rw [still u nu le_rfl] at before
  have on := (sendTo now a).mp before
  obtain ⟨t,l,k,j⟩ := block.2 b ((Amount.admissible now _ _ _).mp on).2.1
  have i := block.1 t l k
  apply avoid t k
  refine ⟨(movement h t).mpr ?_,.inl i.symm⟩
  rw [still t l k.le,i,j]
  exact on

theorem byDeadline [Fintype I] (h : Hub r.rows m) (u : ℕ)
    (blocks : ∀ a, ∃ n t, t ≤ u ∧ turn s a n t) :
    ∃ b, Hub (run r s u).rows b ∧ (run r s u).data b = ∑ i, r.data i ∧
      ∀ i, i ≠ b → (run r s u).data i = 0 := by
  obtain ⟨b,now⟩ := current h s u
  have all (a : I) : ¬pending (run r s u) a := by
    intro p
    obtain ⟨n,t,le,block⟩ := blocks a
    have p' := (remaining h a u).mp p
    exact oneTurn h block ((remaining h a t).mpr ⟨p'.1,fun j l => p'.2 j (lt_of_lt_of_le l le)⟩)
  obtain ⟨one,rest⟩ := residue now all
  exact ⟨b,now,one.trans (fixedSum h s u),rest⟩

end Division.Return.OpenContact
