import FromOneField

/-! When does local conservation alone describe the full set of
readings sampled from a common field? The initial state has no degrees
of freedom. Every unit division creates exactly the one it needs. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] {s : Stock I K}
  {t : Stock (Option I) (Option K)} {p : I}

theorem zero (s : Stock I K) : datum s 0 = 0 := by
  funext i; simp [datum,gain]

structure Exact [Fintype I] (s : Stock I K) : Prop where
  injective : Function.Injective (datum s)
  range : ∀ v, (∃ w, datum s w = v) ↔ balanced v

theorem seedExact : Exact seed := by
  constructor
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro v
    constructor
    · rintro ⟨w,rfl⟩
      simp [balanced,datum,gain]
    · intro ok
      refine ⟨0,?_⟩
      rw [zero]
      funext i
      cases i
      simpa using (show ∑ j, v j = 0 from ok).symm

variable [Fintype I] [DecidableEq I]

theorem expand (old : Exact s) (step : Balance s p t) (unit : t none none ∣ 1) :
    Exact t := by
  have nz : t none none ≠ 0 := fun h => by rw [h,zero_dvd_iff] at unit;contradiction
  constructor
  · intro w u same
    have eq := congrArg (collapse p) same
    rw [oldValue step,oldValue step] at eq
    have back := old.injective eq
    funext i
    cases i with
    | some i => exact congrFun back i
    | none =>
      have v := congrFun same none
      rw [separate,separate,back] at v
      apply mul_left_cancel₀ nz
      omega
  · intro v
    rw [fork step,← conservation p v,← old.range]
    exact ⟨fun ⟨u,h,_⟩ => ⟨u,h⟩, fun ⟨u,h⟩ => ⟨u,h,dvd_trans unit (one_dvd _)⟩⟩

theorem sharp (old : Exact s) (step : Balance s p t) : Exact t ↔ t none none ∣ 1 := by
  refine ⟨fun next => ?_,expand old step⟩
  let v : Values (Option I) := fun i => if i = none then -1 else if i = some p then 1 else 0
  have back : collapse p v = 0 := by
    funext i
    by_cases e : i = p <;> simp [collapse,v,e]
  have ok := (next.range v).mpr ((conservation p v).mp (by simp [back,balanced]))
  obtain ⟨u,eq,dvd⟩ := (fork step v).mp ok
  have eu := old.injective (eq.trans (back.trans (zero s).symm))
  subst u
  simpa [v,gain] using dvd

open Division.Demo

theorem first : Exact (Demo.pair 1) := by
  apply expand seedExact (division seed () (fun _ => false) 1).toBalance
  exact dvd_refl 1

theorem lineExact : Exact line :=
  expand first (Demo.divides 0 1 1 (by decide)).toBalance (dvd_refl 1)

end JointDecision.Field
