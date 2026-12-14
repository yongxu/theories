import FullGrowth

/-! The two full state spaces use their natural inclusion, without
arbitrary identification of live states. Only one state is missing.
Its entire row and column vanish in the padded comparison. -/
namespace Pulse.Track
noncomputable section
open Return Matrix Alternatives Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E) [DecidableEq V]

def includeState (x : (G.history kept).State) : (G.history allRows).State :=
  ⟨x.val,by
    rcases x.property with low|⟨i,_,eq⟩
    · exact .inl low
    · exact .inr ⟨i,trivial,eq⟩⟩

theorem inclusion_injective : Function.Injective G.includeState :=
  fun _ _ e => Subtype.ext (congrArg (fun a : (G.history allRows).State => a.val) e)

theorem only_one (a : (G.history allRows).State) :
    a ∈ Set.range G.includeState ↔ a ≠ G.finalRow allRows there := by
  have val : (G.finalRow allRows there).val = G.ends there := by simp [finalRow,allRows]
  constructor
  · rintro ⟨z,rfl⟩ eq
    have bad : z.val = G.ends there := (congrArg Subtype.val eq).trans val
    have q := z.property
    rw [bad,G.allowed] at q
    exact q rfl
  · intro n
    have h : (G.history kept).ok a.val := by
      rcases a.property with low|⟨i,_,eq⟩
      · exact .inl low
      · exact .inr ⟨i,fun d => n (Subtype.ext (eq.trans ((congrArg G.ends d).trans val.symm))),eq⟩
    exact ⟨⟨_,h⟩,rfl⟩

theorem last_iff (live : Row E → Prop) (present : ∀ i, i ≠ there → live i)
    (x : (G.history live).State) : Growth.last (G.history live).system x ↔ x.val.card = 2 := by
  rcases x.property with small|⟨i,p,eq⟩
  · have no : ¬ Growth.last (G.history live).system x := by
      by_cases z : x.val.card = 0
      · let v : Site V := (false,G.start)
        intro h
        apply h (G.predecessor live (some v))
        exact ⟨v,by simp [card_eq_zero.mp z],by simp [predecessor,card_eq_zero.mp z]⟩
      obtain ⟨v,h⟩ := card_eq_one.mp (by omega : x.val.card = 1)
      have same : x = G.predecessor live (some v) := Subtype.ext h
      rw [same]
      exact G.can_extend live present v
    exact iff_of_false no (by omega)
  · have t : x = G.finalRow live i := by
      apply Subtype.ext
      rw [finalRow,dif_pos p]
      exact eq
    exact iff_of_true (t.symm ▸ G.terminal live p) (by rw [eq,ends,card_pair (G.separate i)])

theorem comparison :
    Padding G.includeState G.includeState (G.whole kept)
      (scale (G.whole allRows) (G.finalRow allRows there) 0) := by
  refine ⟨G.inclusion_injective,G.inclusion_injective,fun x y => ?_,fun a off b => ?_,fun a off b => ?_⟩
  · have ne := (G.only_one _).mp (Set.mem_range_self x)
    rw [scale,of_apply,factor,if_neg ne,one_mul]
    simp only [whole,Matrix.smul_apply,Growth.seed,Matrix.of_apply,
      G.last_iff allRows (by simp [allRows]),G.last_iff kept (fun _ k => k)]
    rfl
  · have h := not_ne_iff.mp (mt (G.only_one a).mpr off)
    simp [scale,factor,h]
  · have h := not_ne_iff.mp (mt (G.only_one a).mpr off)
    have z : G.whole allRows b a = 0 := by
      by_contra nz
      obtain ⟨j,v⟩ := (G.support allRows (by simp [allRows]) _ _ nz).2
      have c : (G.predecessor allRows j).val.card ≤ 1 := by
        cases j <;> simp [predecessor,Family.system]
      rw [v,h,finalRow,dif_pos trivial] at c
      simp [ends,card_pair (G.separate _)] at c
    simp [scale,z]

end
end Pulse.Track
