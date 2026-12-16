import UnseenChanges

/-! Before a withdrawal already outside an observer’s range, test the initial links. A missing or already recorded cause leaves all reports unchanged even as the observer follows the current links. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {m u : State H} {f : Call H} {i n : ℕ}

theorem nearMono (g : m ⊆ u) (s : Scene H) : near s m ⊆ near s u := by
  intro v hv
  simp only [near,names,view,mem_union,mem_inter,mem_biUnion,mem_filter] at hv ⊢
  have h : ∀ x, x ∈ m → x ∈ u := fun _ h => g h
  rcases hv with (((⟨a,b⟩|⟨j,⟨k,y⟩,r⟩)|⟨j,⟨k,y⟩,r⟩)|⟨j,⟨k,y⟩,r⟩)|⟨j,⟨k,y⟩,r⟩
  · exact .inl (.inl (.inl (.inl ⟨g a,b⟩)))
  · exact .inl (.inl (.inl (.inr ⟨j,⟨k,by grind⟩,r⟩)))
  · exact .inl (.inl (.inr ⟨j,⟨k,y.imp (fun v => g v) (fun v => g v)⟩,r⟩))
  · exact .inl (.inr ⟨j,⟨k,y.imp (fun v => g v) (fun v => g v)⟩,r⟩)
  exact .inr ⟨j,⟨k,y.imp (fun v => g v) (fun v => g v)⟩,r⟩

theorem layerMono (a : Ready s e) (g : i ≤ n) : layer s e i ⊆ layer s e n := by
  have step (m : ℕ) : layer s e m ⊆ layer s e (m+1) := by
    induction m with
    | zero =>
      intro v p
      have h : v ∈ s.here := by
        rcases mem_insert.mp p with rfl|j
        · exact a.2.1
        rw [mem_singleton.mp j]; exact a.2.2.1
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_inter.mpr ⟨p,h⟩))))
    | succ m ih => exact nearMono ih _
  induction g with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (step _)

theorem beforeVisible (live : child f ∈ s.here) (a : Ready s e)
    (far : child f ∉ layer s e (n+1)) (h : enabled s.here f.1 f.2) :
    layer s e n ⊆ layer (cut s f) e n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    have prev : child f ∉ layer s e (n+1) := fun p => far (layerMono a (Nat.le_succ (n+1)) p)
    have k := outsideOf (m := layer s e n) live prev
    have sub : layer s e n ⊆ layer (cut s f) e n := ih prev
    exact (k.oldNames h).trans (nearMono sub (cut s f))

omit [Group H] [DecidableEq H] in
theorem onList {f : Call H} (g : m ⊆ u) (b : incidentTo m f) : incidentTo u f :=
  b.imp (fun v => g v) (fun v => g v)

def listed (s : Scene H) (e : Call H) (n : ℕ) (f : Call H) :=
  incidentTo (layer s e n) f ∧ f ∉ s.cuts

theorem missesChange (live : child f ∈ s.here) (a : Ready s e)
    (far : child f ∉ layer s e (n+1)) (h : enabled s.here f.1 f.2)
    (miss : ¬listed s e n f) (g : i ≤ n) :
    layer (cut s f) e i = layer s e i ∧
      view (cut s f) (layer (cut s f) e i) = view s (layer s e i) := by
  have oneStep (j : ℕ) (v : j ≤ n) :
      view (cut s f) (layer s e j) = view s (layer s e j) := by
    have no : child f ∉ near s (layer s e j) :=
      fun u => far (layerMono a (Nat.succ_le_succ v) u)
    rw [(outsideOf live no).atTheEdge h]
    split
    next seen =>
      have old : f ∈ s.cuts := not_not.mp (fun p => miss ⟨onList (layerMono a v) seen,p⟩)
      have oldHere : f ∈ (view s (layer s e j)).cuts := mem_filter.mpr ⟨old,seen⟩
      rw [insert_eq_of_mem oldHere]
    rfl
  induction i with
  | zero => exact ⟨rfl,oneStep 0 g⟩
  | succ i ih =>
    have same : layer (cut s f) e (i+1) = layer s e (i+1) :=
      congrArg names (ih (Nat.le_of_succ_le g)).2
    exact ⟨same,by rw [same,oneStep _ g]⟩

end Composite.Ties.Returns
