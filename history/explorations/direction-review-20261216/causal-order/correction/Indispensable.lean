import Init

set_option autoImplicit false

/-!
# Indispensable Separations on Raw Observations

Abstract characterization of compressing already-available (possibly delayed) raw
observations `O` into a reading `obs : O → V` that still allows every due state to
select a live option whose emitted raw observations are all accepted and clean.

Scope: `enough` quantifies over mathematical compressions `obs : O → V` of the
given raw readings `O`; it characterizes which raw readings every valid
compression must keep apart, and does not by itself supply causal wiring,
finiteness, or computability.
-/

namespace Intrinsic.Repair

universe u

variable {S E O V : Type u}

structure Choices (S E O : Type u) where
  due : S → Prop
  live : S → E → Prop
  emit : S → E → O → Prop
  clean : O → Prop

namespace Choices

variable (P : Choices S E O)

def serves (b : O → Prop) : Prop :=
  ∀ x, P.due x → ∃ d, P.live x d ∧ ∀ o, P.emit x d o → b o

def valid (b : O → Prop) : Prop := (∀ o, b o → P.clean o) ∧ P.serves b

def occurs (o : O) : Prop := ∃ x d, P.live x d ∧ P.emit x d o

def required (o : O) : Prop :=
  ∃ x, P.due x ∧ ∀ d, P.live x d → (∀ t, P.emit x d t → P.clean t) → P.emit x d o

def enough (obs : O → V) : Prop := ∃ b : V → Prop, P.valid (fun o => b (obs o))

def apart (o p : O) : Prop :=
  ∀ (V : Type u) (obs : O → V), P.enough obs → obs o ≠ obs p

def least (obs : O → V) : Prop := P.enough obs ∧
  ∀ (W : Type u) (read : O → W), P.enough read →
    ∀ o p, P.occurs o → P.occurs p → read o = read p → obs o = obs p

def hasLeast : Prop := ∃ (V : Type u) (obs : O → V), P.least obs

/-- Classical binary indicator lifted to `Type u`, used to build abstract compression witnesses. -/
noncomputable def flag (p : Prop) : ULift.{u} Bool :=
  @ite (ULift.{u} Bool) p (Classical.propDecidable p) (ULift.up true) (ULift.up false)

theorem flag_eq (p q : Prop) : flag.{u} p = flag.{u} q ↔ (p ↔ q) := by
  cases Classical.em p with
  | inl hp =>
    cases Classical.em q with
    | inl hq => simp [flag, hp, hq]
    | inr hq => simp [flag, hp, hq]
  | inr hp =>
    cases Classical.em q with
    | inl hq => simp [flag, hp, hq]
    | inr hq => simp [flag, hp, hq]

theorem valid_clean (hf : P.serves P.clean) : P.valid P.clean :=
  ⟨fun _ ho => ho, hf⟩

theorem valid_enough {b : O → Prop} (h : P.valid b) : P.enough (fun o => flag.{u} (b o)) := by
  have hfun : (fun o => flag.{u} (b o) = flag.{u} True) = b := by
    funext o
    exact propext ((flag_eq.{u} (b o) True).trans
      ⟨fun hb => hb.mpr trivial, fun hb => ⟨fun _ => trivial, fun _ => hb⟩⟩)
  exact ⟨fun r => r = flag.{u} True, hfun.symm ▸ h⟩

theorem enough_serves {obs : O → V} (h : P.enough obs) : P.serves P.clean := by
  rcases h with ⟨b, hclean, hserv⟩
  intro x hdue
  rcases hserv x hdue with ⟨d, hlive, hemit⟩
  exact ⟨d, hlive, fun o ho => hclean o (hemit o ho)⟩

theorem required_iff (hf : P.serves P.clean) (o : O) :
    P.required o ↔ ∀ b, P.valid b → b o := by
  constructor
  · rintro ⟨x, hdue, hall⟩ b ⟨hclean, hserv⟩
    rcases hserv x hdue with ⟨d, hlive, hemit⟩
    exact hemit o (hall d hlive fun t ht => hclean t (hemit t ht))
  · intro hall
    refine Classical.byContradiction fun hnreq => ?_
    let b : O → Prop := fun t => P.clean t ∧ t ≠ o
    have hb : P.valid b := by
      refine ⟨fun _ ht => ht.1, fun x hdue => ?_⟩
      rcases hf x hdue with ⟨d0, hlive0, hclean0⟩
      cases Classical.em (P.emit x d0 o) with
      | inr hne0 =>
        exact ⟨d0, hlive0, fun t ht => ⟨hclean0 t ht, fun hto => by rw [hto] at ht; exact hne0 ht⟩⟩
      | inl _ =>
        exact Classical.byContradiction fun hno =>
          hnreq ⟨x, hdue, fun d hlive hcd =>
            Classical.byContradiction fun hne =>
              hno ⟨d, hlive, fun t ht => ⟨hcd t ht, fun hto => by rw [hto] at ht; exact hne ht⟩⟩⟩
    exact (hall b hb).2 rfl

theorem apart_iff (hf : P.serves P.clean) (o p : O) :
    P.apart o p ↔ (P.required o ∧ ¬P.clean p) ∨ (P.required p ∧ ¬P.clean o) := by
  constructor
  · intro hap
    have hne_clean : flag.{u} (P.clean o) ≠ flag.{u} (P.clean p) :=
      hap (ULift.{u} Bool) (fun t => flag.{u} (P.clean t)) (valid_enough P (valid_clean P hf))
    cases Classical.em (P.clean o) with
    | inl ho =>
      cases Classical.em (P.clean p) with
      | inl hp =>
        exact False.elim (hne_clean ((flag_eq.{u} _ _).mpr ⟨fun _ => hp, fun _ => ho⟩))
      | inr hp =>
        refine Or.inl ⟨(required_iff P hf o).mpr fun b hb => ?_, hp⟩
        have hne_b : flag.{u} (b o) ≠ flag.{u} (b p) :=
          hap (ULift.{u} Bool) (fun t => flag.{u} (b t)) (valid_enough P hb)
        have hnbp : ¬b p := fun hbp => hp (hb.1 p hbp)
        exact Classical.byContradiction fun hnbo =>
          hne_b ((flag_eq.{u} _ _).mpr ⟨fun h => False.elim (hnbo h), fun h => False.elim (hnbp h)⟩)
    | inr ho =>
      cases Classical.em (P.clean p) with
      | inl _ =>
        refine Or.inr ⟨(required_iff P hf p).mpr fun b hb => ?_, ho⟩
        have hne_b : flag.{u} (b o) ≠ flag.{u} (b p) :=
          hap (ULift.{u} Bool) (fun t => flag.{u} (b t)) (valid_enough P hb)
        have hnbo : ¬b o := fun hbo => ho (hb.1 o hbo)
        exact Classical.byContradiction fun hnbp =>
          hne_b ((flag_eq.{u} _ _).mpr ⟨fun h => False.elim (hnbo h), fun h => False.elim (hnbp h)⟩)
      | inr hp =>
        exact False.elim (hne_clean ((flag_eq.{u} _ _).mpr
          ⟨fun h => False.elim (ho h), fun h => False.elim (hp h)⟩))
  · rintro (⟨hreq, hnp⟩ | ⟨hreq, hno⟩) _ obs ⟨b, hval⟩ heq
    · have hbo : b (obs o) := (required_iff P hf o).mp hreq (fun t => b (obs t)) hval
      rw [heq] at hbo
      exact hnp (hval.1 p hbo)
    · have hbp : b (obs p) := (required_iff P hf p).mp hreq (fun t => b (obs t)) hval
      rw [← heq] at hbp
      exact hno (hval.1 o hbp)

end Choices

end Intrinsic.Repair
