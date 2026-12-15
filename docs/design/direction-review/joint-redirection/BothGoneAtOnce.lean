import HowFarItIs

/-! What a surviving partner can infer from two lost birth records, without a label for the departing party. The gap is a single event and only the surviving partner's incident records are compared. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {k p : H}

/-- Before and after are read at k. Both opposite ordered
incidences must have been lost in this observation interval. -/
def breakAt (k p : H) (before now : Scene H) :=
  k ∈ now.here ∧ (p,k) ∈ before.parents ∧ (k,p) ∈ before.parents ∧
  (p,k) ∉ now.parents ∧ (k,p) ∉ now.parents ∧ p*k ≠ k*p

instance (k p : H) (s t : Scene H) : Decidable (breakAt k p s t) := by
  unfold breakAt;infer_instance

theorem onlyOwn (k p : H) (s t : Scene H) :
    breakAt k p (view s {k}) (view t {k}) ↔ breakAt k p s t := by
  simp [breakAt,view]

omit [DecidableEq H] in
theorem twoChildren (ne : p*k ≠ k*p) : p*k ≠ p ∧ k*p ≠ p := by
  have u : k ≠ 1 := by
    intro eq
    subst k
    simp at ne
  constructor
  · intro h
    exact u (mul_left_cancel (h.trans (mul_one p).symm))
  intro h
  exact u (mul_right_cancel (h.trans (one_mul p).symm))

theorem onlyOneLoss (sound : Sound s)
    (seen : breakAt k p (view s {k}) (view (act s e) {k})) :
    child e = p ∧ p ∈ s.here ∧ p ∉ (act s e).here ∧
      p*k ∈ (act s e).here ∧ k*p ∈ (act s e).here := by
  obtain ⟨live,l,r,lg,rg,ne⟩ := (onlyOwn _ _ _ _).mp seen
  rw [act] at live lg rg ⊢
  by_cases enabledNow : enabled s.here e.1 e.2
  · simp only [if_pos enabledNow] at live lg rg ⊢
    by_cases present : child e ∈ s.here
    · rw [if_pos present] at live lg rg
      simp only [cut,remove,mem_filter,mem_erase,touches,child] at live lg rg
      have ep : child e = p := by
        unfold child
        grind
      rw [if_pos present]
      have oldLeft : p*k ∈ s.here := (sound.1 _ l).2
      have oldRight : k*p ∈ s.here := (sound.1 _ r).2
      have earlier : p ∈ s.here := (sound.1 _ l).1.1
      obtain ⟨ln,rn⟩ := twoChildren ne
      simp [cut,remove,ep,earlier,ln,rn,oldLeft,oldRight]
    rw [if_neg present] at lg
    exact (lg (mem_insert_of_mem l)).elim
  rw [if_neg enabledNow] at lg
  exact (lg l).elim


def inferred (k : H) (before now : Scene H) : State H :=
  (before.parents.filter (fun f => f.2 = k ∧ breakAt k f.1 before now)).biUnion
    (fun f => {f.1*k,k*f.1})

def learn (k : H) (s t : Scene H) := inferred k (view s {k}) (view t {k})

theorem soundAtBirth (sound : Sound s) : learn k s (act s e) ⊆ (act s e).here := by
  intro x h
  obtain ⟨f,b,u⟩ := mem_biUnion.mp h
  obtain ⟨_,_,v⟩ := mem_filter.mp b
  obtain ⟨_,_,_,left,right⟩ := onlyOneLoss sound v
  rw [mem_insert,mem_singleton] at u
  exact u.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)

end Composite.Ties.Returns
