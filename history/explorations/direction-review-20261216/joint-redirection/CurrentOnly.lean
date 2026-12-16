import FromOneField

/-! An exact test for distinguishability in one simultaneous snapshot.
The selected places need not be active. It is deliberately a test on
the information available, not an implementation by the participants. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] {s : Stock I K}

theorem datumAdd (s : Stock I K) (u w : K → ℤ) (i : I) :
    datum s (u+w) i = datum s u i + datum s w i := by
  simp only [datum,gain,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem datumSub (s : Stock I K) (u w : K → ℤ) (i : I) :
    datum s (u-w) i = datum s u i - datum s w i := by
  rw [eq_sub_iff_add_eq,← datumAdd,sub_add_cancel]

def agreesOn (O : I → Prop) (v u : Values I) := ∀ i, O i → v i = u i

def offset (s : Stock I K) (O : I → Prop) (shift : Values I) :=
  ∃ d, agreesOn O shift (datum s d)

/-- A difference is invisible across unknown backgrounds iff it is
itself a background on the available places. Whenever that happens,
one field displacement works uniformly, without changing the plan. -/
theorem offsetIff (s : Stock I K) (O : I → Prop) (d : Values I) :
    (∃ w u, agreesOn O (datum s w + d) (datum s u)) ↔ offset s O d := by
  constructor
  · rintro ⟨w,u,h⟩
    refine ⟨u-w,fun i hi => ?_⟩
    have eq := h i hi
    rw [Pi.add_apply] at eq
    rw [datumSub]
    omega
  · rintro ⟨e,h⟩
    exact ⟨0,e,by rw [show datum s 0 = 0 by funext i;simp [datum,gain],zero_add];exact h⟩

theorem uniform (s : Stock I K) (O : I → Prop) (d : Values I) :
    offset s O d ↔ ∃ e, ∀ w, agreesOn O (datum s w + d) (datum s (w+e)) := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,fun w i hi => by rw [Pi.add_apply,h i hi,datumAdd]⟩
  · rintro ⟨e,h⟩
    exact (offsetIff ..).mp ⟨_,_,h e⟩

variable [DecidableEq I]

/-- No reference history is read. The effect over L is propagated in
the same process as the arbitrary unknown field. -/
def here (s : Stock I K) (a : I) (P L : Plan I) (x : ℤ) (w : K → ℤ) :=
  play (Raw.stock s P) (adjust (play s (datum s w) P) a x) L

theorem value (s : Stock I K) (a : I) (P L : Plan I) (x : ℤ) (w : K → ℤ) :
    here s a P L x w = datum (Raw.stock (Raw.stock s P) L) w +
      fun i => x * influence (Raw.stock s P) L a i := by
  funext i
  rw [here,actual,kept,kept,Pi.add_apply]

theorem snapshot (s : Stock I K) (a : I) (P L : Plan I) (x : ℤ) (O : I → Prop) :
    (∃ w u, agreesOn O (here s a P L x w) (here s a P L 0 u)) ↔
      offset (Raw.stock (Raw.stock s P) L) O (fun i => x * influence (Raw.stock s P) L a i) := by
  have z (u : K → ℤ) : here s a P L 0 u = datum (Raw.stock (Raw.stock s P) L) u := by
    rw [here,Raw.zero,kept,kept]
  rw [← offsetIff]
  simp only [z]
  simp only [value]

end JointDecision.Field
