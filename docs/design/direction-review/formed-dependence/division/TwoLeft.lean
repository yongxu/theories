import Obstruction

/-! With just two live occurrences, one legal pulse realizes every
attainable offset. No repetition or reversal can evade the divisor. -/
namespace Division
variable {I K : Type} [Fintype K] {s : Stock I K} {a b m : I} {live : I → Prop}

def both (a b : I) (i : I) := i = a ∨ i = b

theorem isolated (s : Stock I K) (ne : a ≠ b) :
    Barrier s (both a b) a b (gain (s a) (s b)) := by
  refine ⟨(· = a),rfl,ne.symm,?_⟩
  rintro i j rfl off h
  have e : j = b := h.2.1.resolve_left off
  rw [e]

variable [DecidableEq I]

theorem one_use (s : Stock I K) (ne : a ≠ b) :
    response s [(a,b)] a b = gain (s a) (s b) := by
  simp [response,run,effect,spike,ne.symm]

theorem two_uses (s : Stock I K) (ne : a ≠ b) (am : a ≠ m) (mb : m ≠ b) :
    response s [(a,m),(m,b)] a b = gain (s a) (s m) * gain (s m) (s b) := by
  simp [response,run,effect,spike,ne.symm,am.symm,mb.symm]

theorem isolated_adjust (s : Stock I K) (ne : a ≠ b) (delta : ℤ) :
    CanAdjust s (both a b) a b delta ↔ gain (s a) (s b) ∣ delta := by
  constructor
  · rintro ⟨_,ok,h⟩
    exact dvd_trans ((isolated s ne).divides ok) h
  intro h
  by_cases z : gain (s a) (s b) = 0
  · rw [z,zero_dvd_iff] at h
    exact ⟨[],by simp [Legal],by rw [h]; exact dvd_zero _⟩
  refine ⟨[(a,b)],?_,by rwa [one_use s ne]⟩
  intro p m
  rw [List.mem_singleton.mp m]
  exact ⟨Or.inl rfl,Or.inr rfl,ne,z⟩

theorem isolated_affect (s : Stock I K) (ne : a ≠ b) :
    CanAffect s (both a b) a b ↔ Meets s a b := by
  constructor
  · rintro ⟨L,ok,h⟩
    refine ⟨ne,fun e => h ?_⟩
    have z := (isolated s ne).divides ok
    rwa [e,zero_dvd_iff] at z
  intro m
  refine ⟨[(a,b)],?_,by rw [one_use s ne]; exact m.2⟩
  intro p h
  rw [List.mem_singleton.mp h]
  exact ⟨Or.inl rfl,Or.inr rfl,m⟩

theorem through (ne : a ≠ b) (left : Use s live a m) (right : Use s live m b) :
    Legal s live [(a,m),(m,b)] ∧ CanAffect s live a b := by
  have ok : Legal s live [(a,m),(m,b)] := by
    intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact left
    · exact right
  refine ⟨ok,_,ok,?_⟩
  rw [two_uses s ne left.2.2.1 right.2.2.1]
  exact mul_ne_zero left.2.2.2 right.2.2.2

end Division
