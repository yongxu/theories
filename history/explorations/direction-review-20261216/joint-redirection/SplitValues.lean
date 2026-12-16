import ConservedReadings

/-! The scalar law examined here is an explicit extra hypothesis.
At each division the two readings sum to the parent's reading and
all other readings stay fixed. No distribution formula is supplied. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division

def inherits {I : Type} (v : Values I) (p : I) (u : Values (Option I)) :=
  u none + u (some p) = v p ∧ ∀ i, i ≠ p → u (some i) = v i

inductive Distributed : {I K : Type} → Stock I K → Values I → Prop
  | start : Distributed seed 0
  | divide {I K : Type} {s : Stock I K} {t : Stock (Option I) (Option K)}
      {v : Values I} {u : Values (Option I)} {p : I} :
      Distributed s v → Event s p t → inherits v p u → Distributed t u

variable {I K : Type} {s : Stock I K} {v : Values I}

theorem iffCollapse [DecidableEq I] (v : Values I) (p : I) (u : Values (Option I)) :
    inherits v p u ↔ collapse p u = v := by
  constructor
  · rintro ⟨both,others⟩
    funext i
    by_cases ip : i = p
    · subst i;rw [collapse,if_pos rfl,add_comm,both]
    · simp [collapse,ip,others i ip]
  · rintro rfl
    exact ⟨by simp [collapse,add_comm],fun i ne => by simp [collapse,ne]⟩

/-- For any permitted decomposition of the coefficients, the current
values determine all earlier allocations by merging siblings. -/
theorem distribute (h : Formed s) : ∀ [Fintype I] {v : Values I},
    balanced v → Distributed s v := by
  classical
  induction h with
  | start =>
    let orig : Fintype Unit := inferInstance
    intro fi v ok
    cases Subsingleton.elim orig fi
    have e : v = 0 := by
      funext i
      cases i
      unfold balanced at ok
      simpa using ok
    rw [e];exact .start
  | @next I K s t p g step ih =>
    intro fi v ok
    letI : Fintype I := Fintype.ofInjective (some : I → Option I) (fun _ _ h => Option.some.inj h)
    have law : @balanced _ fi v = @balanced _ (instFintypeOption (α := I)) v :=
      congrArg (fun x => @balanced _ x v) (Subsingleton.elim _ _)
    have good : balanced (collapse p v) := by
      apply (conservation p v).mpr
      exact law.mp ok
    exact .divide (ih good) step ((iffCollapse _ _ _).mpr rfl)

theorem necessary (h : Distributed s v) : ∀ [Fintype I], Formed s ∧ balanced v := by
  classical
  induction h with
  | start => intro fi;exact ⟨.start,by simp [balanced]⟩
  | @divide I K s t v u p _ step values ih =>
    intro fi
    letI : Fintype I := Fintype.ofInjective (some : I → Option I) (fun _ _ h => Option.some.inj h)
    have law : @balanced _ fi u = @balanced _ (instFintypeOption (α := I)) u :=
      congrArg (fun x => @balanced _ x u) (Subsingleton.elim _ _)
    have old : Formed s ∧ balanced v := ih
    refine ⟨.next old.1 step,?_⟩
    apply law.mpr
    apply (conservation p u).mp
    rw [(iffCollapse ..).mp values]
    exact old.2

theorem origin [Fintype I] : Distributed s v ↔ Formed s ∧ balanced v :=
  ⟨fun h => necessary h,fun ⟨g,ok⟩ => distribute g ok⟩

end JointDecision.Field
