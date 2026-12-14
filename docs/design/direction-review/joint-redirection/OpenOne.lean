import CrossingAgain

/-! Isolate one inherited component without splitting its value.
An accidental cancellation of the contributions of several components
cannot survive all possible divisions. -/
set_option autoImplicit false
namespace JointDecision.Field.Cut
open Division
variable {I K : Type} [Fintype K] {s : Stock I K} {b : I → Bool}
    {i j : I} {k : K} {d : ℤ}

theorem openOneWith {P : ℤ → Prop} (w : ∀ g, ¬d ∣ g → P g) (off : b i ≠ b j)
    (failure : ¬d ∣ s i k * s j k) (m : Mode) :
    Reach m P s b 1 := by
  classical
  let take := fun r => decide (r = k)
  let t := divide s i take 1
  have diff : j ≠ i := fun eq => off (congrArg b eq.symm)
  have e := division s i take 1
  have exactGain : gain (t none) (t (some j)) = -(s i k * s j k) := by
    simp [gain,t,divide,Fintype.sum_option,diff,take,ite_mul]
  have bad : ¬ d ∣ gain (t none) (t (some j)) := by
    rw [exactGain,dvd_neg];exact failure
  have hit : Meets t none (some j) :=
    ⟨by simp,fun z => bad (by rw [z];exact dvd_zero _)⟩
  exact .divide e.event (fun _ => e) (.hit (i := none) (j := some j) off hit (w _ bad))

/-- No unrestricted sequence can beat the best *single* division
for breaking a given coordinate divisibility barrier. -/
theorem whole (s : Stock I K) (b : I → Bool) (d : ℤ) :
    (∃ n, Reach .whole (fun g => ¬ d ∣ g) s b n) ↔ ¬Divides s b d := by
  constructor
  · rintro ⟨_,h⟩ bar
    obtain ⟨_,_,dv,bad⟩ := h.lower (fun _ => Or.inl rfl) bar
    exact bad dv
  · intro no
    unfold Divides at no
    push Not at no
    obtain ⟨i,j,ne,k,bad⟩ := no
    exact ⟨_,openOneWith (fun _ h => h) ne bad .whole⟩

theorem possible (s : Stock I K) (b : I → Bool) (m : Mode) :
    (∃ n, Reach m (fun _ => True) s b n) ↔ ¬Divides s b 0 := by
  constructor
  · rintro ⟨n,h⟩ z
    exact never z m _ n h
  · intro no
    unfold Divides at no
    push Not at no
    obtain ⟨i,j,ne,k,bad⟩ := no
    exact ⟨_,openOneWith (fun _ _ => trivial) ne bad m⟩

end JointDecision.Field.Cut
