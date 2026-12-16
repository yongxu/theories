import EarlySilence

/-! To exclude an alternating reading beginning with +, every
positive start needs a turn in the fixed word or a queried silence.
A first negative pulse adds zero to the list of starts to cover. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem covered_start {m k : Nat} {p : Plan} (blocked : ¬ Plain m k p)
    (b : Bool) (xs : List Bool)
    (word : (fixedWord p).take k = b::xs) (h : H) (small : size h ≤ m)
    (first : (port h).getD (!b) = true) :
    outside h ∈ targets (b::xs) ++ asks p ∧ Touch h (b::xs) := by
  by_cases same : (run h p).take k = (fixedWord p).take k
  · have marked : outside h ∈ targets (b::xs) := by
      by_cases yes : outside h ∈ targets (b::xs)
      · exact yes
      · apply False.elim; apply blocked
        refine ⟨h,small,?_,?_⟩
        · rw [same,word,first_live,first]
        · rw [same,word]; exact (hears ..).mpr yes
    obtain ⟨u,v,eq,_,z⟩ := reaches _ _ marked
    exact ⟨List.mem_append_left _ marked,u,v,eq,z⟩
  · obtain ⟨yes,inside⟩ := parting h p k same
    rw [word] at inside
    exact ⟨List.mem_append_right _ yes,inside⟩

theorem counted {m k : Nat} {p : Plan} (blocked : ¬ Plain m k p)
    (b : Bool) (xs : List Bool)
    (word : (fixedWord p).take k = b::xs) :
    m+1 ≤ turns (b::xs) + starts true (b::xs) + (asks p).length := by
  let places := targets (b::xs) ++ asks p
  have list (i : Nat) (sm : i ≤ m) (on : 0 < i ∨ b = false) : (i : Int) ∈ places := by
    obtain ⟨h,n,w⟩ := realizable i false
    have eq : outside h = i := by simp [outside,n,w]
    have small : size h ≤ m := by rw [size,eq]; omega
    have first : (port h).getD (!b) = true := by
      rw [read_outside,eq]
      by_cases pos : 0 < i
      · simp [sign,pos]
      · simp [show i = 0 by omega,sign,on.resolve_left pos]
    rw [← eq]
    exact (covered_start blocked b xs word h small first).1
  have len : places.length = turns (b::xs) + (asks p).length := List.length_append
  cases b
  · have t := count_places places 0 (m+1) (fun i _ hi => list i (by omega) (.inr rfl))
    omega
  · have t := count_places places 1 m (fun i lo hi => list i (by omega) (.inl lo))
    rw [show starts true (true::xs) = 1 by simp [starts]]; omega

theorem spend_at {m k : Nat} {p : Plan} (pos : 0 < m)
    (blocked : ¬ Plain m k p) :
    2*m+1 ≤ ((fixedWord p).take k).length+(asks p).length ∧
    ((∀ h, outside (walk h ((fixedWord p).take k)) = outside h) → 3*m ≤ ((fixedWord p).take k).length+(asks p).length) := by
  obtain ⟨h,net,w⟩ := realizable m false
  have start : outside h = m := by simp [outside,net,w]
  have mag : size h = m := by rw [size,start]; omega
  have on : port h = some true := by rw [read_outside,start]; simp [sign,pos]
  cases word : (fixedWord p).take k with
  | nil =>
    by_cases same : (run h p).take k = (fixedWord p).take k
    · rw [word] at same
      apply False.elim; apply blocked
      refine ⟨h,by omega,?_⟩
      rw [same]
      change ([port h].filterMap id).head? = _ ∧ listen none ([port h].filterMap id) = _
      rw [on]; exact ⟨rfl,rfl⟩
    · have touch := (parting h p k same).2
      rw [word] at touch
      have impossible := (allowances _ _ _ on touch).1
      rw [List.length_nil] at impossible; omega
  | cons b xs =>
    have count := counted blocked b xs word
    have touch := (covered_start blocked b xs word h (by omega) (by rw [on]; rfl)).2
    obtain ⟨a,c⟩ := allowances _ _ _ on touch
    exact ⟨by omega,fun ret => by have endAt := c (ret h); omega⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
