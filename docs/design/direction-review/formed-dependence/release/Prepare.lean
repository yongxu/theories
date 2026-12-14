import Detour
import Incidence

/-! Start from the entire two-item layer. The cut is only used to prove
reachability and to count meetings. There is no cut parameter in meet. -/
namespace Release
open Equiv Finset Matrix Return.Pairs
noncomputable section
variable {I V : Type*}

def Ends (e : V × V) (x y : V) := e = (x,y) ∨ e = (y,x)
def AllPairs (s : Net I V) := ∀ x y, x ≠ y → ∃ i, Ends (s i) x y

def Lists [DecidableEq V] (s : Net (Cell V) V) :=
  ∀ i, (s i).1 ≠ (s i).2 ∧ i.val = {(s i).1,(s i).2}

theorem exists_list (V : Type*) [DecidableEq V] : ∃ s : Net (Cell V) V, Lists s := by
  have h (i : Cell V) : ∃ p : V × V, p.1 ≠ p.2 ∧ i.val = {p.1,p.2} := by
    obtain ⟨x,y,n,g⟩ := card_eq_two.mp i.property
    exact ⟨(x,y),n,g⟩
  exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

variable [DecidableEq V]

theorem Lists.valid {s : Net (Cell V) V} (h : Lists s) : Valid s := fun i => (h i).1

theorem Lists.origin {s : Net (Cell V) V} (h : Lists s) : table s = initial V := by
  ext i x
  simp only [table,initial,of_apply,(h i).2,mem_insert,mem_singleton]
  split_ifs <;> simp_all

theorem Lists.complete {s : Net (Cell V) V} (h : Lists s) : AllPairs s := by
  intro x y ne
  let i : Cell V := ⟨{x,y},by simp [ne]⟩
  have p : x ∈ i.val := mem_insert_self _ _
  have q : y ∈ i.val := mem_insert_of_mem (mem_singleton_self _)
  rw [(h i).2] at p q
  simp only [mem_insert,mem_singleton] at p q
  refine ⟨i,?_⟩
  rcases p with p|p <;> rcases q with q|q
  · exact (ne (p.trans q.symm)).elim
  · exact .inl (Prod.ext p.symm q.symm)
  · exact .inr (Prod.ext q.symm p.symm)
  · exact (ne (p.trans q.symm)).elim

structure Signs (w : V → ℝ) : Prop where
  unit : ∀ x, w x = 1 ∨ w x = -1
  both : ∀ x, ∃ y, w x + w y = 0

def Clean (w : V → ℝ) (e : V × V) := w e.1 + w e.2 = 0

variable [DecidableEq I] {s t : Net I V} {w : V → ℝ}

/-- A row not yet balanced can use an already balanced partner,
leaving every other row exactly as it was. -/
theorem repair (v : Valid s) (p : Signs w) {i : I} (bad : ¬Clean w (s i))
    {y : V} (hy : w (s i).1 + w y = 0) {j : I} (g : Ends (s j) (s i).1 y) :
    Clean w (meet s i j i) := by
  have ne : (s i).2 ≠ y := fun e => bad (by unfold Clean; rwa [e])
  have same : w (s i).1 = w (s i).2 := by
    unfold Clean at bad
    rcases p.unit (s i).1 with a|a <;> rcases p.unit (s i).2 with b|b <;> first
      | exact a.trans b.symm
      | exact (bad (by linarith)).elim
  have h : op s j = swap (s i).1 y := by
    rcases g with g|g
    · simp [op,g]
    · simp [op,g,swap_comm y]
  rw [here]
  simp only [Clean,h,swap_apply_left,swap_apply_of_ne_of_ne (v i).symm ne]
  linarith

theorem prepare (v : Valid s) (all : AllPairs s) (p : Signs w) (L : Finset I)
    (bad : ∀ k ∈ L, ¬Clean w (s k)) :
    ∃ t, Run s L.card t ∧ (∀ k ∈ L, Clean w (t k)) ∧ ∀ k ∉ L, t k = s k := by
  induction L using Finset.induction_on with
  | empty => exact ⟨s,.start,by simp,by simp⟩
  | @insert i L ni ih =>
    obtain ⟨t,path,fixed,keep⟩ := ih fun k m => bad k (mem_insert_of_mem m)
    have bi : ¬Clean w (t i) := by rw [keep i ni]; exact bad i (mem_insert_self _ _)
    obtain ⟨y,hy⟩ := p.both (t i).1
    have ne : (t i).1 ≠ y := by
      intro e
      rw [← e] at hy
      rcases p.unit (t i).1 with z|z <;> linarith
    obtain ⟨j,g⟩ := all _ _ ne
    have good : Clean w (s j) := by
      unfold Clean
      rcases g with e|e <;> rw [e] <;> dsimp <;> linarith
    have nj : j ∉ L := fun m => bad j (mem_insert_of_mem m) good
    have r := repair (path.valid v) p bi hy (j := j) (by rwa [keep j nj])
    rw [card_insert_of_notMem ni]
    refine ⟨meet t i j,path.step i j,?_,?_⟩
    · intro k m
      by_cases h : k = i
      · subst k; exact r
      · rw [away _ h]; exact fixed k ((mem_insert.mp m).resolve_left h)
    · intro k m
      rw [away _ (show k ≠ i by rintro rfl; exact m (mem_insert_self _ _))]
      exact keep k (fun h => m (mem_insert_of_mem h))

variable [Fintype I]
open scoped Classical in
def needed (s : Net I V) (w : V → ℝ) := univ.filter (fun k => ¬Clean w (s k))

theorem attainable (v : Valid s) (all : AllPairs s) (p : Signs w) :
    ∃ t, Run s (needed s w).card t ∧ BalancedAt t w ∧
      ∀ k, Clean w (s k) → t k = s k := by
  classical
  obtain ⟨t,r,a,b⟩ := prepare v all p (needed s w) (by simp [needed])
  refine ⟨t,r,?_,?_⟩
  · intro k
    by_cases h : Clean w (s k)
    · rw [b k (by simp [needed,h])]; exact h
    · exact a k (by simp [needed,h])
  · intro k h; exact b k (by simp [needed,h])

theorem minimum {n : Nat} (r : Run s n t) (endp : BalancedAt t w) :
    (needed s w).card ≤ n := by
  classical
  suffices (needed s w).card ≤ n + (needed t w).card by
    have z : needed t w = ∅ := by
      ext k; simp [needed,Clean,endp k]
    simpa [z] using this
  clear endp
  induction r with
  | start => simp
  | @step n t path i j ih =>
    have sub : needed t w ⊆ insert i (needed (meet t i j) w) := by
      intro k m
      by_cases e : k = i
      · exact mem_insert.mpr (.inl e)
      · apply mem_insert_of_mem
        simpa [needed,away _ e] using m
    have q := (card_le_card sub).trans (card_insert_le _ _)
    omega

end
end Release
