import DaoliUCIC.LevelAlgebra
import DaoliUCIC.TaintLattice
import DaoliUCIC.Syntax
import DaoliUCIC.Typing

set_option genInjectivity false

/-! PRC5 Plane 2: derivation and full-source taint bounds, environment transport,
and relevance erasure. Symbolic declaration effects must be compared after
instantiation (or after projecting to their base); see the counterexample below.
No change to the typing relation is made in this module. -/
namespace DaoliUCIC

/-- Annotation validity includes annotations in all types and dead syntax. -/
def AnnotationProperty (P : TaintEffect → Prop) : Term → Prop
  | .sort _ | .var _ => True
  | .const _ _ es => ∀ e, e ∈ es → P e
  | .pi _ de le a b | .lam _ de le a b => P de ∧ P le ∧ AnnotationProperty P a ∧ AnnotationProperty P b
  | .app f a => AnnotationProperty P f ∧ AnnotationProperty P a
  | .letIn a v b => AnnotationProperty P a ∧ AnnotationProperty P v ∧ AnnotationProperty P b

def TermEffectsValid (t : Term) : Prop := AnnotationProperty EffectWF t

/-- A valid context checks the annotations in local types as well as local effects.
This is necessary because application reads the latent effect of a local's type. -/
def CtxValid (ctx : Ctx) : Prop :=
  ∀ entry, entry ∈ ctx → EffectWF entry.eff ∧ TermEffectsValid entry.ty

def TaintBound (e bound : TaintEffect) : Prop :=
  e.leTaint bound = true ∧ e.stratum ≠ .U

/-- Every syntactic child is visited, including proof arguments, binder types,
unused effect arguments, and dead let values. Constants carry instantiated effects. -/
def SyntacticTaintsBounded (env : Env) (bound : TaintEffect) : Term → Prop
  | .sort _ | .var _ => True
  | .const id _ es => ∃ d base, env.lookup id = some d ∧
      d.declaredEff.substEffVars es = some base ∧ TaintBound base bound ∧
      ∀ e, e ∈ es → TaintBound e bound
  | .pi _ de le a b | .lam _ de le a b =>
      TaintBound de bound ∧ TaintBound le bound ∧
      SyntacticTaintsBounded env bound a ∧ SyntacticTaintsBounded env bound b
  | .app f a => SyntacticTaintsBounded env bound f ∧ SyntacticTaintsBounded env bound a
  | .letIn a v b => SyntacticTaintsBounded env bound a ∧
      SyntacticTaintsBounded env bound v ∧ SyntacticTaintsBounded env bound b

/-- A bounded context also bounds local types and optional local definitions.
The one-step theorem is stronger and does not need this assumption. -/
def CtxBounded (env : Env) (L : TaintEffect) (ctx : Ctx) : Prop :=
  ∀ entry, entry ∈ ctx → TaintBound entry.eff L ∧
    SyntacticTaintsBounded env L entry.ty ∧
    ∀ val, entry.val = some val → SyntacticTaintsBounded env L val

theorem taintBound_of_le {a b : TaintEffect} (h : a.leTaint b = true)
    (hb : b.stratum ≠ .U) : TaintBound a b :=
  ⟨h, fun ha => hb ((TaintEffect.leTaint_u_isolated h).mp ha)⟩

theorem syntacticTaintsBounded_mono {env : Env} {a b : TaintEffect} {t : Term}
    (h : SyntacticTaintsBounded env a t) (le : a.leTaint b = true) :
    SyntacticTaintsBounded env b t := by
  have up : ∀ e, TaintBound e a → TaintBound e b :=
    fun _ he => ⟨TaintEffect.leTaint_trans he.1 le, he.2⟩
  induction t with
  | sort | var => trivial
  | const => obtain ⟨d, e, hd, he, hb, hs⟩ := h; exact ⟨d, e, hd, he, up _ hb, fun x hx => up _ (hs x hx)⟩
  | pi _ _ _ _ _ ha hb | lam _ _ _ _ _ ha hb =>
    exact ⟨up _ h.1, up _ h.2.1, ha h.2.2.1, hb h.2.2.2⟩
  | app _ _ hf ha => exact ⟨hf h.1, ha h.2⟩
  | letIn _ _ _ ha hv hb => exact ⟨ha h.1, hv h.2.1, hb h.2.2⟩

theorem joinEffects_le_member {es : List TaintEffect} {eff e : TaintEffect}
    (h : joinEffects es = some eff) (hm : e ∈ es) : e.leTaint eff = true := by
  induction es generalizing eff with
  | nil => cases hm
  | cons a es ih =>
    cases ht : joinEffects es with
    | none => rw [joinEffects, ht] at h; cases h
    | some tail =>
      change (joinEffects es >>= fun tail => a.join tail) = some eff at h
      rw [ht] at h
      change a.join tail = some eff at h
      cases hm with
      | head => exact TaintEffect.join_le_left h
      | tail _ hm => exact TaintEffect.leTaint_trans (ih ht hm) (TaintEffect.join_le_right h)

theorem joinEffects_nonU {es : List TaintEffect} {eff : TaintEffect}
    (h : joinEffects es = some eff) : eff.stratum ≠ .U := by
  induction es generalizing eff with
  | nil => cases Option.some.inj h; intro h; cases h
  | cons a es ih =>
    cases ht : joinEffects es with
    | none => rw [joinEffects, ht] at h; cases h
    | some tail =>
      change (joinEffects es >>= fun tail => a.join tail) = some eff at h
      rw [ht] at h
      exact fun hu => ih ht ((TaintEffect.leTaint_u_isolated (TaintEffect.join_le_right h)).mpr hu)

theorem joinEffects_valid {es : List TaintEffect} {eff : TaintEffect} {n : Nat}
    (h : joinEffects es = some eff) (hv : ∀ e, e ∈ es → e.validate n = true) :
    eff.validate n = true := by
  induction es generalizing eff with
  | nil => cases Option.some.inj h; rfl
  | cons a es ih =>
    cases ht : joinEffects es with
    | none => rw [joinEffects, ht] at h; cases h
    | some tail =>
      change (joinEffects es >>= fun tail => a.join tail) = some eff at h
      rw [ht] at h
      exact TaintEffect.join_preserves_validate (hv a (.head _))
        (ih ht (fun e he => hv e (.tail _ he))) h

theorem checkEffect_eq {n : Nat} {e r : TaintEffect} (h : checkEffect n e = some r) : e = r := by
  unfold checkEffect at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem hasType_nonU {env : Env} {ctx : Ctx} {t T : Term} {eff : TaintEffect}
    (h : HasType env ctx t T eff) : eff.stratum ≠ .U := by
  induction h using HasType.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | sort => intro h; cases h
  | var _ hn _ => exact TaintEffect.forbidReadingU_iff.mp hn
  | const _ _ _ _ _ _ _ _ hj | pi _ _ _ _ hj _ _
    | lam _ _ _ _ _ _ _ hj _ _ | app _ _ _ hj _ _ => exact joinEffects_nonU hj
  | letIn _ _ hp _ hj ih _ _ =>
    exact fun hu => ih ((TaintEffect.leTaint_u_isolated
      (TaintEffect.leTaint_trans (TaintEffect.join_le_left hp)
        (TaintEffect.join_le_left hj))).mpr hu)
  | conv _ _ _ _ _ ih _ _ => exact ih
  | refl | symm | trans | sortEq | piCong | lamCong | appCong | constCong
    | beta | zeta | localDelta | delta | iota | eta | proofIrrel => trivial

theorem hasType_syntactic_bound {env : Env} {ctx : Ctx} {t T : Term} {eff : TaintEffect}
    (h : HasType env ctx t T eff) : SyntacticTaintsBounded env eff t := by
  induction h using HasType.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | sort | var => trivial
  | const hd _ _ _ _ _ _ hb hj =>
    exact ⟨_, _, hd, hb, taintBound_of_le (joinEffects_le_member hj (.head _))
      (joinEffects_nonU hj), fun e he => taintBound_of_le
        (joinEffects_le_member hj (.tail _ he)) (joinEffects_nonU hj)⟩
  | pi _ _ _ _ hj ihd ihc =>
    exact ⟨taintBound_of_le (joinEffects_le_member hj (.tail _ (.tail _ (.head _)))) (joinEffects_nonU hj),
      taintBound_of_le (joinEffects_le_member hj (.tail _ (.tail _ (.tail _ (.head _))))) (joinEffects_nonU hj),
      syntacticTaintsBounded_mono ihd (joinEffects_le_member hj (.head _)),
      syntacticTaintsBounded_mono ihc (joinEffects_le_member hj (.tail _ (.head _)))⟩
  | lam _ _ _ _ _ _ hbc hj ihd ihb =>
    have hc := joinEffects_le_member hj (.tail _ (.tail _ (.head _)))
    exact ⟨taintBound_of_le (joinEffects_le_member hj (.tail _ (.head _))) (joinEffects_nonU hj),
      taintBound_of_le hc (joinEffects_nonU hj),
      syntacticTaintsBounded_mono ihd (joinEffects_le_member hj (.head _)),
      syntacticTaintsBounded_mono ihb (TaintEffect.leTaint_trans hbc hc)⟩
  | app _ _ _ hj ihf iha =>
    exact ⟨syntacticTaintsBounded_mono ihf (joinEffects_le_member hj (.head _)),
      syntacticTaintsBounded_mono iha (joinEffects_le_member hj (.tail _ (.head _)))⟩
  | letIn _ _ hp _ hj ihd ihv ihb =>
    exact ⟨syntacticTaintsBounded_mono ihd (TaintEffect.leTaint_trans
        (TaintEffect.join_le_left hp) (TaintEffect.join_le_left hj)),
      syntacticTaintsBounded_mono ihv (TaintEffect.leTaint_trans
        (TaintEffect.join_le_right hp) (TaintEffect.join_le_left hj)),
      syntacticTaintsBounded_mono ihb (TaintEffect.join_le_right hj)⟩
  | conv _ _ _ _ _ ih _ _ => exact ih
  | refl | symm | trans | sortEq | piCong | lamCong | appCong | constCong
    | beta | zeta | localDelta | delta | iota | eta | proofIrrel => trivial

/-- Stronger than the requested EnvWF/CtxValid version: neither is necessary. -/
theorem hasType_syntactic_taints_bounded {env : Env} {ctx : Ctx} {t T : Term}
    {eff L : TaintEffect} (h : HasType env ctx t T eff) (le : eff.leTaint L = true) :
    SyntacticTaintsBounded env L t :=
  syntacticTaintsBounded_mono (hasType_syntactic_bound h) le


/-- The originally proposed symbolic agreement. It does not suffice for
polymorphic constants; `EnvAgreeBaseBelow` repairs precisely that omission. -/
def EnvAgreeBelow (L : TaintEffect) (env₁ env₂ : Env) : Prop :=
  ∀ id d, env₁.lookup id = some d → d.declaredEff.leTaint L = true → env₂.lookup id = some d

def EnvEquivBelow (L : TaintEffect) (env₁ env₂ : Env) : Prop :=
  EnvAgreeBelow L env₁ env₂ ∧ EnvAgreeBelow L env₂ env₁

/-- The base retains the declared stratum and all concrete offers, but removes
formal effect variables. Instantiation can only increase this base. -/
def EnvAgreeBaseBelow (L : TaintEffect) (env₁ env₂ : Env) : Prop :=
  ∀ id d, env₁.lookup id = some d → d.declaredEff.base.leTaint L = true → env₂.lookup id = some d

theorem bounded_const_lookup {env₁ env₂ : Env} {L : TaintEffect} {id : ConstId}
    {ls : List Level} {es : List TaintEffect} {d : Decl}
    (agree : EnvAgreeBaseBelow L env₁ env₂)
    (h : SyntacticTaintsBounded env₁ L (.const id ls es))
    (hd : env₁.lookup id = some d) : env₂.lookup id = some d := by
  obtain ⟨d', base, hd', hb, hl, _⟩ := h
  cases Option.some.inj (hd'.symm.trans hd)
  exact agree _ _ hd' (TaintEffect.leTaint_trans (TaintEffect.substEffVars_ge_base hb) hl.1)

theorem typed_const_lookup {env₁ env₂ : Env} {ctx : Ctx} {T : Term} {eff L : TaintEffect}
    {id : ConstId} {ls : List Level} {es : List TaintEffect} {d : Decl}
    (agree : EnvAgreeBaseBelow L env₁ env₂)
    (h : HasType env₁ ctx (.const id ls es) T eff) (le : eff.leTaint L = true)
    (hd : env₁.lookup id = some d) : env₂.lookup id = some d :=
  bounded_const_lookup agree (hasType_syntactic_taints_bounded h le) hd

theorem hasType_transport {env₁ env₂ : Env} {ctx : Ctx} {e T : Term} {eff L : TaintEffect}
    (h : HasType env₁ ctx e T eff) (agree : EnvAgreeBaseBelow L env₁ env₂)
    (le : eff.leTaint L = true) : HasType env₂ ctx e T eff := by
  induction h using HasType.rec (motive_2 := fun ctx a b T eff _ => ∀ {env₂ : Env} {L : TaintEffect}, EnvAgreeBaseBelow L env₁ env₂ → eff.leTaint L = true → DefEq env₂ ctx a b T eff) generalizing env₂ L with
  | sort => exact .sort
  | var hi hn hv => exact .var hi hn hv
  | const hd vd hl he hs hv hi hb hj =>
    exact .const (agree _ _ hd (TaintEffect.leTaint_trans (TaintEffect.substEffVars_ge_base hb)
      (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le)))
      vd hl he hs hv hi hb hj
  | pi hd hc vd vl hj ihhd ihhc =>
    exact .pi (ihhd agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le))
      (ihhc agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.head _))) le)) vd vl hj
  | lam hd hb vd vc cap caple bodyLe hj ihhd ihhb =>
    exact .lam (ihhd agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le))
      (ihhb agree (TaintEffect.leTaint_trans bodyLe
        (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.tail _ (.head _)))) le)))
      vd vc cap caple bodyLe hj
  | app hf ha argle hj ihhf ihha =>
    exact .app (ihhf agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le))
      (ihha agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.head _))) le)) argle hj
  | letIn hd hv hp hb hj ihhd ihhv ihhb =>
    have pre := TaintEffect.leTaint_trans (TaintEffect.join_le_left hj) le
    exact .letIn (ihhd agree (TaintEffect.leTaint_trans (TaintEffect.join_le_left hp) pre))
      (ihhv agree (TaintEffect.leTaint_trans (TaintEffect.join_le_right hp) pre)) hp
      (ihhb agree (TaintEffect.leTaint_trans (TaintEffect.join_le_right hj) le)) hj
  | conv he hc ht lc lt ihhe ihhc ihht =>
    exact .conv (ihhe agree le)
      (ihhc agree (TaintEffect.leTaint_trans lc le))
      (ihht agree (TaintEffect.leTaint_trans lt le)) lc lt
  | refl ht ihht =>
    rename_i env₂ L agree le
    exact .refl (ihht agree le)
  | symm he ihhe =>
    rename_i env₂ L agree le
    exact .symm (ihhe agree le)
  | trans ha hb hj ihha ihhb =>
    rename_i env₂ L agree le
    exact .trans
      (ihha agree (TaintEffect.leTaint_trans (TaintEffect.join_le_left hj) le))
      (ihhb agree (TaintEffect.leTaint_trans (TaintEffect.join_le_right hj) le)) hj
  | sortEq hl =>
    rename_i env₂ L agree le
    exact .sortEq hl
  | piCong ha hb ht hu bound ihha ihhb ihht ihhu =>
    rename_i env₂ L agree le
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .piCong (ihha agree (up _ (.head _)))
      (ihhb agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | lamCong ha hb ht hu bound ihha ihhb ihht ihhu =>
    rename_i env₂ L agree le
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .lamCong (ihha agree (up _ (.head _)))
      (ihhb agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | appCong ha hb ht hu bound ihha ihhb ihht ihhu =>
    rename_i env₂ L agree le
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .appCong (ihha agree (up _ (.head _)))
      (ihhb agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | constCong hl ht hu bound ihht ihhu =>
    rename_i env₂ L agree le
    exact .constCong hl (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | beta ht hu bound ihht ihhu =>
    rename_i env₂ L agree le
    exact .beta (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | zeta ht hu bound ihht ihhu =>
    rename_i env₂ L agree le
    exact .zeta (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | localDelta hi hv ht hu bound ihht ihhu =>
    rename_i env₂ L agree le
    exact .localDelta hi hv (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | delta hd hk hi ht hu bound ihht ihhu =>
    rename_i env₂ L agree le
    have lt := TaintEffect.leTaint_trans (bound.2 _ (.head _)) le
    exact .delta (typed_const_lookup agree ht lt hd) hk hi (ihht agree lt)
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | iota hr kr hc kc cls inst ind ctor np ncp nm ni nf minor ihs hrt hct ht hu bound ihhrt ihhct ihht ihhu =>
    rename_i env₂ L agree le
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .iota (typed_const_lookup agree hrt (up _ (.head _)) hr) kr
      (typed_const_lookup agree hct (up _ (.tail _ (.head _))) hc) kc
      cls inst ind ctor np ncp nm ni nf minor ihs
      (ihhrt agree (up _ (.head _)))
      (ihhct agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | eta ht hu bound ihht ihhu =>
    rename_i env₂ L agree le
    exact .eta (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | proofIrrel hp ht hu bound ihhp ihht ihhu =>
    rename_i env₂ L agree le
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .proofIrrel (ihhp agree (up _ (.head _)))
      (ihht agree (up _ (.tail _ (.head _))))
      (ihhu agree (up _ (.tail _ (.tail _ (.head _))))) bound

theorem defEq_transport {env₁ env₂ : Env} {ctx : Ctx} {a b T : Term} {eff L : TaintEffect}
    (h : DefEq env₁ ctx a b T eff) (agree : EnvAgreeBaseBelow L env₁ env₂)
    (le : eff.leTaint L = true) : DefEq env₂ ctx a b T eff := by
  induction h using DefEq.rec (motive_1 := fun ctx e T eff _ => ∀ {env₂ : Env} {L : TaintEffect}, EnvAgreeBaseBelow L env₁ env₂ → eff.leTaint L = true → HasType env₂ ctx e T eff) generalizing env₂ L with
  | sort =>
    rename_i env₂ L agree le
    exact .sort
  | var hi hn hv =>
    rename_i env₂ L agree le
    exact .var hi hn hv
  | const hd vd hl he hs hv hi hb hj =>
    rename_i env₂ L agree le
    exact .const (agree _ _ hd (TaintEffect.leTaint_trans (TaintEffect.substEffVars_ge_base hb)
      (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le)))
      vd hl he hs hv hi hb hj
  | pi hd hc vd vl hj ihhd ihhc =>
    rename_i env₂ L agree le
    exact .pi (ihhd agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le))
      (ihhc agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.head _))) le)) vd vl hj
  | lam hd hb vd vc cap caple bodyLe hj ihhd ihhb =>
    rename_i env₂ L agree le
    exact .lam (ihhd agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le))
      (ihhb agree (TaintEffect.leTaint_trans bodyLe
        (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.tail _ (.head _)))) le)))
      vd vc cap caple bodyLe hj
  | app hf ha argle hj ihhf ihha =>
    rename_i env₂ L agree le
    exact .app (ihhf agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le))
      (ihha agree (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.head _))) le)) argle hj
  | letIn hd hv hp hb hj ihhd ihhv ihhb =>
    rename_i env₂ L agree le
    have pre := TaintEffect.leTaint_trans (TaintEffect.join_le_left hj) le
    exact .letIn (ihhd agree (TaintEffect.leTaint_trans (TaintEffect.join_le_left hp) pre))
      (ihhv agree (TaintEffect.leTaint_trans (TaintEffect.join_le_right hp) pre)) hp
      (ihhb agree (TaintEffect.leTaint_trans (TaintEffect.join_le_right hj) le)) hj
  | conv he hc ht lc lt ihhe ihhc ihht =>
    rename_i env₂ L agree le
    exact .conv (ihhe agree le)
      (ihhc agree (TaintEffect.leTaint_trans lc le))
      (ihht agree (TaintEffect.leTaint_trans lt le)) lc lt
  | refl ht ihht => exact .refl (ihht agree le)
  | symm he ihhe => exact .symm (ihhe agree le)
  | trans ha hb hj ihha ihhb =>
    exact .trans
      (ihha agree (TaintEffect.leTaint_trans (TaintEffect.join_le_left hj) le))
      (ihhb agree (TaintEffect.leTaint_trans (TaintEffect.join_le_right hj) le)) hj
  | sortEq hl => exact .sortEq hl
  | piCong ha hb ht hu bound ihha ihhb ihht ihhu =>
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .piCong (ihha agree (up _ (.head _)))
      (ihhb agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | lamCong ha hb ht hu bound ihha ihhb ihht ihhu =>
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .lamCong (ihha agree (up _ (.head _)))
      (ihhb agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | appCong ha hb ht hu bound ihha ihhb ihht ihhu =>
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .appCong (ihha agree (up _ (.head _)))
      (ihhb agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | constCong hl ht hu bound ihht ihhu =>
    exact .constCong hl (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | beta ht hu bound ihht ihhu =>
    exact .beta (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | zeta ht hu bound ihht ihhu =>
    exact .zeta (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | localDelta hi hv ht hu bound ihht ihhu =>
    exact .localDelta hi hv (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | delta hd hk hi ht hu bound ihht ihhu =>
    have lt := TaintEffect.leTaint_trans (bound.2 _ (.head _)) le
    exact .delta (typed_const_lookup agree ht lt hd) hk hi (ihht agree lt)
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | iota hr kr hc kc cls inst ind ctor np ncp nm ni nf minor ihs hrt hct ht hu bound ihhrt ihhct ihht ihhu =>
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .iota (typed_const_lookup agree hrt (up _ (.head _)) hr) kr
      (typed_const_lookup agree hct (up _ (.tail _ (.head _))) hc) kc
      cls inst ind ctor np ncp nm ni nf minor ihs
      (ihhrt agree (up _ (.head _)))
      (ihhct agree (up _ (.tail _ (.head _))))
      (ihht agree (up _ (.tail _ (.tail _ (.head _)))))
      (ihhu agree (up _ (.tail _ (.tail _ (.tail _ (.head _)))))) bound
  | eta ht hu bound ihht ihhu =>
    exact .eta (ihht agree (TaintEffect.leTaint_trans (bound.2 _ (.head _)) le))
      (ihhu agree (TaintEffect.leTaint_trans (bound.2 _ (.tail _ (.head _))) le)) bound
  | proofIrrel hp ht hu bound ihhp ihht ihhu =>
    have up := fun e hm => TaintEffect.leTaint_trans (bound.2 e hm) le
    exact .proofIrrel (ihhp agree (up _ (.head _)))
      (ihht agree (up _ (.tail _ (.head _))))
      (ihhu agree (up _ (.tail _ (.tail _ (.head _))))) bound

/-- Positive derivation non-interference, including every conversion witness.
The base agreement is essential: raw symbolic `EnvAgreeBelow` is insufficient. -/
theorem nonInterference_typing_and_defEq {env₁ env₂ : Env} {L : TaintEffect}
    (agree : EnvAgreeBaseBelow L env₁ env₂) :
    (∀ ctx e T eff, HasType env₁ ctx e T eff → eff.leTaint L = true → HasType env₂ ctx e T eff) ∧
    (∀ ctx a b T eff, DefEq env₁ ctx a b T eff → eff.leTaint L = true → DefEq env₂ ctx a b T eff) :=
  ⟨fun _ _ _ _ h le => hasType_transport h agree le,
   fun _ _ _ _ _ h le => defEq_transport h agree le⟩


theorem option_bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem scanCore_syntactic_taints_bounded {env : Env} {ctx : Ctx} {nl ne : Nat}
    {t : Term} {s L : TaintEffect} (h : scanCore env ctx nl ne t = some s)
    (le : s.leTaint L = true) (hn : L.stratum ≠ .U) : SyntacticTaintsBounded env L t := by
  induction t generalizing ctx s with
  | sort | var => trivial
  | const id ls es =>
    obtain ⟨d, hd, h⟩ := option_bind_some h
    change (if _ then _ else none) = some s at h
    split at h
    · obtain ⟨base, hb, hj⟩ := option_bind_some h
      exact ⟨d, base, hd, hb,
        taintBound_of_le (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le) hn,
        fun e he => taintBound_of_le (TaintEffect.leTaint_trans
          (joinEffects_le_member hj (.tail _ he)) le) hn⟩
    · cases h
  | pi r de latent a b ha hb | lam r de latent a b ha hb =>
    obtain ⟨_, _, h⟩ := option_bind_some h
    obtain ⟨_, _, h⟩ := option_bind_some h
    obtain ⟨ea, hea, h⟩ := option_bind_some h
    obtain ⟨eb, heb, hj⟩ := option_bind_some h
    have up := fun e hm => TaintEffect.leTaint_trans (joinEffects_le_member hj (e := e) hm) le
    exact ⟨taintBound_of_le (up _ (.tail _ (.tail _ (.head _)))) hn,
      taintBound_of_le (up _ (.tail _ (.tail _ (.tail _ (.head _))))) hn,
      ha hea (up _ (.head _)), hb heb (up _ (.tail _ (.head _)))⟩
  | app f a hf ha =>
    obtain ⟨ef, hef, h⟩ := option_bind_some h
    obtain ⟨ea, hea, hj⟩ := option_bind_some h
    exact ⟨hf hef (TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le),
      ha hea (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.head _))) le)⟩
  | letIn a v b ha hv hb =>
    obtain ⟨ea, hea, h⟩ := option_bind_some h
    obtain ⟨ev, hev, h⟩ := option_bind_some h
    obtain ⟨pre, hp, h⟩ := option_bind_some h
    obtain ⟨eb, heb, hj⟩ := option_bind_some h
    have preLe := TaintEffect.leTaint_trans (joinEffects_le_member hj (.head _)) le
    exact ⟨ha hea (TaintEffect.leTaint_trans (TaintEffect.join_le_left hp) preLe),
      hv hev (TaintEffect.leTaint_trans (TaintEffect.join_le_right hp) preLe),
      hb heb (TaintEffect.leTaint_trans (joinEffects_le_member hj (.tail _ (.head _))) le)⟩

theorem scanTerm_syntactic_taints_bounded {env : Env} {ctx : Ctx} {nl ne : Nat}
    {t : Term} {s L : TaintEffect} (h : scanTerm env ctx nl ne t = some s)
    (le : s.leTaint L = true) : SyntacticTaintsBounded env L t := by
  obtain ⟨r, hr, hc⟩ := option_bind_some h
  cases checkEffect_eq hc
  exact scanCore_syntactic_taints_bounded hr le
    (fun hu => scanTerm_nonU h ((TaintEffect.leTaint_u_isolated le).mpr hu))

theorem syntactic_mkApps {env : Env} {L : TaintEffect} {f : Term} {args : List Term}
    (h : SyntacticTaintsBounded env L (f.mkApps args)) :
    SyntacticTaintsBounded env L f ∧ ∀ a, a ∈ args → SyntacticTaintsBounded env L a := by
  induction args generalizing f with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons a args ih =>
    obtain ⟨hf, rest⟩ := ih h
    refine ⟨hf.1, ?_⟩
    intro t ht
    cases ht with
    | head => exact hf.2
    | tail _ ht => exact rest t ht

theorem mem_append_right_ni {α : Type} (xs : List α) {ys : List α} {a : α}
    (h : a ∈ ys) : a ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .tail _ ih

theorem step_nonInterference {env₁ env₂ : Env} {ctx : Ctx} {e e' : Term} {L : TaintEffect}
    (agree : EnvAgreeBaseBelow L env₁ env₂) (step : Step env₁ ctx e e')
    (bound : SyntacticTaintsBounded env₁ L e) : Step env₂ ctx e e' := by
  induction step with
  | beta => exact .beta
  | zeta => exact .zeta
  | localDelta hi hv => exact .localDelta hi hv
  | delta hd hk hi => exact .delta (bounded_const_lookup agree bound hd) hk hi
  | iota h =>
    cases h with
    | intro hr kr hc kc cls inst ind ctor np ncp nm ni nf minor ihs =>
      have parts := syntactic_mkApps bound
      have major := parts.2 _ (mem_append_right_ni _ (.head _))
      exact .iota (.intro (bounded_const_lookup agree parts.1 hr) kr
        (bounded_const_lookup agree (syntactic_mkApps major).1 hc) kc
        cls inst ind ctor np ncp nm ni nf minor ihs)
  | piDom _ ih => exact .piDom (ih bound.2.2.1)
  | piCod _ ih => exact .piCod (ih bound.2.2.2)
  | lamDom _ ih => exact .lamDom (ih bound.2.2.1)
  | lamBody _ ih => exact .lamBody (ih bound.2.2.2)
  | appFn _ ih => exact .appFn (ih bound.1)
  | appArg _ ih => exact .appArg (ih bound.2)
  | letDom _ ih => exact .letDom (ih bound.1)
  | letVal _ ih => exact .letVal (ih bound.2.1)
  | letBody _ ih => exact .letBody (ih bound.2.2)

/-- A multi-step path transports whenever the low-source invariant holds at
all its prefixes. Source-boundedness alone is not a preservation theorem. -/
theorem reduces_nonInterference {env₁ env₂ : Env} {ctx : Ctx} {e e' : Term} {L : TaintEffect}
    (agree : EnvAgreeBaseBelow L env₁ env₂) (h : Reduces env₁ ctx e e')
    (invariant : ∀ u, Reduces env₁ ctx e u → SyntacticTaintsBounded env₁ L u) :
    Reduces env₂ ctx e e' := by
  induction h with
  | refl => exact .refl
  | tail path hs ih => exact .tail ih (step_nonInterference agree hs (invariant _ path))

/-- Operational transport under full logical lookup preservation requires no typing. -/
theorem step_lookup_transport {env₁ env₂ : Env} {ctx : Ctx} {e e' : Term}
    (agree : ∀ id d, env₁.lookup id = some d → env₂.lookup id = some d)
    (h : Step env₁ ctx e e') : Step env₂ ctx e e' := by
  induction h with
  | beta => exact .beta
  | zeta => exact .zeta
  | localDelta hi hv => exact .localDelta hi hv
  | delta hd hk hi => exact .delta (agree _ _ hd) hk hi
  | iota h =>
    cases h with
    | intro hr kr hc kc cls inst ind ctor np ncp nm ni nf minor ihs =>
      exact .iota (.intro (agree _ _ hr) kr (agree _ _ hc) kc cls inst ind ctor np ncp nm ni nf minor ihs)
  | piDom _ ih => exact .piDom ih
  | piCod _ ih => exact .piCod ih
  | lamDom _ ih => exact .lamDom ih
  | lamBody _ ih => exact .lamBody ih
  | appFn _ ih => exact .appFn ih
  | appArg _ ih => exact .appArg ih
  | letDom _ ih => exact .letDom ih
  | letVal _ ih => exact .letVal ih
  | letBody _ ih => exact .letBody ih

theorem reduces_lookup_transport {env₁ env₂ : Env} {ctx : Ctx} {e e' : Term}
    (agree : ∀ id d, env₁.lookup id = some d → env₂.lookup id = some d)
    (h : Reduces env₁ ctx e e') : Reduces env₂ ctx e e' := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (step_lookup_transport agree hs)

/-- Metadata changes preserve all three judgments in both directions, at every
stratum and without well-formedness assumptions. -/
theorem metadata_change_nonInterference (env : Env) (metadata : MetadataTable) :
    (∀ ctx e T eff, HasType env ctx e T eff ↔ HasType { env with metadata := metadata } ctx e T eff) ∧
    (∀ ctx a b T eff, DefEq env ctx a b T eff ↔ DefEq { env with metadata := metadata } ctx a b T eff) ∧
    (∀ ctx e e', Reduces env ctx e e' ↔ Reduces { env with metadata := metadata } ctx e e') := by
  refine ⟨?_, ?_, ?_⟩
  · intro ctx e T eff
    exact ⟨fun h => hasType_transport h (fun _ _ hd _ => hd) (TaintEffect.leTaint_refl _),
      fun h => hasType_transport h (fun _ _ hd _ => hd) (TaintEffect.leTaint_refl _)⟩
  · intro ctx a b T eff
    exact ⟨fun h => defEq_transport h (fun _ _ hd _ => hd) (TaintEffect.leTaint_refl _),
      fun h => defEq_transport h (fun _ _ hd _ => hd) (TaintEffect.leTaint_refl _)⟩
  · intro ctx e e'
    exact ⟨reduces_lookup_transport (fun _ _ hd => hd), reduces_lookup_transport (fun _ _ hd => hd)⟩

/-- Arbitrary perturbation of S2/S3 entries is allowed: the sole restriction is
preservation of declarations whose concrete base is below cleanS1. -/
theorem s1_indep_of_s2_s3_offers {env₁ env₂ : Env}
    (agree : EnvAgreeBaseBelow .cleanS1 env₁ env₂) :
    (∀ ctx e T, HasType env₁ ctx e T .cleanS1 → HasType env₂ ctx e T .cleanS1) ∧
    (∀ ctx a b T, DefEq env₁ ctx a b T .cleanS1 → DefEq env₂ ctx a b T .cleanS1) :=
  ⟨fun _ _ _ h => hasType_transport h agree rfl, fun _ _ _ _ h => defEq_transport h agree rfl⟩

/-- Literal instantiation of the ParamIndep signature, with dynamics = declarations
and parameter = the arbitrary normative/reading metadata table. -/
def S1Provable (decls : List Decl) (v : MetadataTable) (ctx : Ctx) (e T : Term) : Prop :=
  HasType ⟨decls, v⟩ ctx e T .cleanS1

theorem paramIndep_firewall2_bridge (ctx : Ctx) (e T : Term) :
    ∀ (d : List Decl) (v v' : MetadataTable), S1Provable d v ctx e T → S1Provable d v' ctx e T :=
  fun _ _ _ h => hasType_transport (L := .cleanS1) h (fun _ _ hd _ => hd) rfl



theorem mem_append_left_ni {α : Type} {xs : List α} (ys : List α) {a : α}
    (h : a ∈ xs) : a ∈ xs ++ ys := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem annotationProperty_of_members {P : TaintEffect → Prop} {t : Term}
    (h : ∀ e, e ∈ t.annotations → P e) : AnnotationProperty P t := by
  induction t with
  | sort | var => trivial
  | const => exact h
  | pi r de le a b ha hb | lam r de le a b ha hb =>
    exact ⟨h de (.head _), h le (.tail _ (.head _)),
      ha (fun e he => h e (.tail _ (.tail _ (mem_append_left_ni _ he)))),
      hb (fun e he => h e (.tail _ (.tail _ (mem_append_right_ni _ he))))⟩
  | app f a hf ha =>
    exact ⟨hf (fun e he => h e (mem_append_left_ni _ he)),
      ha (fun e he => h e (mem_append_right_ni _ he))⟩
  | letIn a v b ha hv hb =>
    exact ⟨ha (fun e he => h e (mem_append_left_ni _ (mem_append_left_ni _ he))),
      hv (fun e he => h e (mem_append_left_ni _ (mem_append_right_ni _ he))),
      hb (fun e he => h e (mem_append_right_ni _ he))⟩

theorem annotationProperty_rename {P : TaintEffect → Prop} {t : Term}
    (h : AnnotationProperty P t) (r : Nat → Nat) : AnnotationProperty P (t.rename r) := by
  induction t generalizing r with
  | sort | var => trivial
  | const => exact h
  | pi _ _ _ _ _ ha hb | lam _ _ _ _ _ ha hb => exact ⟨h.1, h.2.1, ha h.2.2.1 _, hb h.2.2.2 _⟩
  | app _ _ hf ha => exact ⟨hf h.1 _, ha h.2 _⟩
  | letIn _ _ _ ha hv hb => exact ⟨ha h.1 _, hv h.2.1 _, hb h.2.2 _⟩

theorem annotationProperty_bind {P : TaintEffect → Prop} {t : Term} {s : Nat → Term}
    (h : AnnotationProperty P t) (hs : ∀ i, AnnotationProperty P (s i)) :
    AnnotationProperty P (t.bind s) := by
  induction t generalizing s with
  | sort => trivial
  | var i => exact hs i
  | const => exact h
  | pi _ _ _ _ _ ha hb | lam _ _ _ _ _ ha hb =>
    refine ⟨h.1, h.2.1, ha h.2.2.1 hs, hb h.2.2.2 ?_⟩
    intro i; cases i with
    | zero => trivial
    | succ i => exact annotationProperty_rename (hs i) _
  | app _ _ hf ha => exact ⟨hf h.1 hs, ha h.2 hs⟩
  | letIn _ _ _ ha hv hb =>
    refine ⟨ha h.1 hs, hv h.2.1 hs, hb h.2.2 ?_⟩
    intro i; cases i with
    | zero => trivial
    | succ i => exact annotationProperty_rename (hs i) _

theorem annotationProperty_subst {P : TaintEffect → Prop} {t a : Term}
    (h : AnnotationProperty P t) (ha : AnnotationProperty P a) : AnnotationProperty P (t.substTop a) := by
  apply annotationProperty_bind h
  intro i; cases i with
  | zero => exact ha
  | succ i => trivial

theorem substEffect_valid_closed {e r : TaintEffect} {es : List TaintEffect}
    (ve : e.forbidReadingU = true ∧ e.validate es.length = true)
    (vs : ∀ a, a ∈ es → EffectWF a) (h : e.substEffVars es = some r) : EffectWF r := by
  obtain ⟨r', hr, vr, nr⟩ := TaintEffect.substEffVars_preserves_validate ve.2
    (TaintEffect.forbidReadingU_iff.mp ve.1)
    (fun a hm => ⟨(vs a hm).2, TaintEffect.forbidReadingU_iff.mp (vs a hm).1⟩)
  cases Option.some.inj (h.symm.trans hr)
  exact ⟨TaintEffect.forbidReadingU_iff.mpr nr, vr⟩

theorem mapOption_subst_valid {es args args' : List TaintEffect}
    (hv : ∀ e, e ∈ args → e.forbidReadingU = true ∧ e.validate es.length = true)
    (vs : ∀ e, e ∈ es → EffectWF e)
    (h : Term.mapOption (fun e => e.substEffVars es) args = some args') :
    ∀ e, e ∈ args' → EffectWF e := by
  induction args generalizing args' with
  | nil => cases Option.some.inj h; intro e hm; cases hm
  | cons a args ih =>
    obtain ⟨a', hea, h⟩ := option_bind_some h
    obtain ⟨tail, ht, h⟩ := option_bind_some h
    cases Option.some.inj h
    intro e hm
    cases hm with
    | head => exact substEffect_valid_closed (hv _ (.head _)) vs hea
    | tail _ hm => exact ih (fun e he => hv e (.tail _ he)) ht e hm

theorem instCore_effects_valid {ls : List Level} {es : List TaintEffect} {t t' : Term}
    (hv : AnnotationProperty (fun e => e.forbidReadingU = true ∧ e.validate es.length = true) t)
    (vs : ∀ e, e ∈ es → EffectWF e) (h : t.instCore ls es = some t') : TermEffectsValid t' := by
  induction t generalizing t' with
  | sort l =>
    change (if _ then _ else none) = _ at h
    split at h
    · cases Option.some.inj h; trivial
    · cases h
  | var i => cases Option.some.inj h; trivial
  | const id levels args =>
    change (if _ then none else _) = _ at h
    split at h
    · cases h
    · obtain ⟨args', ha, h⟩ := option_bind_some h
      cases Option.some.inj h
      exact mapOption_subst_valid hv vs ha
  | pi r de le a b ha hb | lam r de le a b ha hb =>
    obtain ⟨de', hd, h⟩ := option_bind_some h
    obtain ⟨le', hl, h⟩ := option_bind_some h
    obtain ⟨a', hea, h⟩ := option_bind_some h
    obtain ⟨b', heb, h⟩ := option_bind_some h
    cases Option.some.inj h
    exact ⟨substEffect_valid_closed hv.1 vs hd, substEffect_valid_closed hv.2.1 vs hl,
      ha hv.2.2.1 hea, hb hv.2.2.2 heb⟩
  | app f a hf ha =>
    obtain ⟨f', hef, h⟩ := option_bind_some h
    obtain ⟨a', hea, h⟩ := option_bind_some h
    cases Option.some.inj h
    exact ⟨hf hv.1 hef, ha hv.2 hea⟩
  | letIn a v b ha hv' hb =>
    obtain ⟨a', hea, h⟩ := option_bind_some h
    obtain ⟨v', hev, h⟩ := option_bind_some h
    obtain ⟨b', heb, h⟩ := option_bind_some h
    cases Option.some.inj h
    exact ⟨ha hv.1 hea, hv' hv.2.1 hev, hb hv.2.2 heb⟩

theorem instantiated_type_effects_valid {ls : List Level} {es : List TaintEffect} {t t' : Term}
    (vs : ∀ e, e ∈ es → EffectWF e) (h : t.instLevelsAndEffs ls es = some t') : TermEffectsValid t' := by
  unfold Term.instLevelsAndEffs at h
  split at h
  · rename_i checks
    exact instCore_effects_valid
      (annotationProperty_of_members (fun e he => and_true.mp (all_true.mp checks e he))) vs h
  · cases h

theorem ctxValid_cons {ctx : Ctx} {entry : LocalEntry} (h : CtxValid ctx)
    (he : EffectWF entry.eff) (ht : TermEffectsValid entry.ty) : CtxValid (entry :: ctx) := by
  intro e hm
  cases hm with
  | head => exact ⟨he, ht⟩
  | tail _ hm => exact h e hm

theorem ctx_lookup_mem {ctx : Ctx} {i : Nat} {entry : LocalEntry}
    (h : Ctx.lookup ctx i = some entry) : entry ∈ ctx := by
  induction ctx generalizing i with
  | nil => cases h
  | cons e ctx ih =>
    cases i with
    | zero => cases Option.some.inj h; exact .head _
    | succ i => exact .tail _ (ih h)

/-- Simultaneous validity of the result effect, source annotations and type
annotations. It covers the latent effects read by application. -/
theorem hasType_full_validity {env : Env} {ctx : Ctx} {e T : Term} {eff : TaintEffect}
    (h : HasType env ctx e T eff) (hc : CtxValid ctx) :
    EffectWF eff ∧ TermEffectsValid e ∧ TermEffectsValid T := by
  induction h using HasType.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | sort => exact ⟨⟨rfl, rfl⟩, trivial, trivial⟩
  | var hi hn hv => exact ⟨⟨hn, hv⟩, trivial, annotationProperty_rename (hc _ (ctx_lookup_mem hi)).2 _⟩
  | const hd vd hl he hs vs hi hb hj =>
    have ve := vd
    rw [← he] at ve
    have vb := substEffect_valid_closed ⟨TaintEffect.forbidReadingU_iff.mpr (TaintEffect.substEffVars_success hb).1, ve⟩ vs hb
    refine ⟨⟨TaintEffect.forbidReadingU_iff.mpr (joinEffects_nonU hj), joinEffects_valid hj ?_⟩,
      vs, instantiated_type_effects_valid vs hi⟩
    intro e hm
    cases hm with
    | head => exact vb.2
    | tail _ hm => exact (vs e hm).2
  | pi hd hb vd vl hj ihd ihb =>
    have d := ihd hc
    have b := ihb (ctxValid_cons hc vd d.2.1)
    refine ⟨⟨TaintEffect.forbidReadingU_iff.mpr (joinEffects_nonU hj), joinEffects_valid hj ?_⟩,
      ⟨vd, vl, d.2.1, b.2.1⟩, trivial⟩
    intro e hm
    cases hm with
    | head => exact d.1.2
    | tail _ hm => cases hm with
      | head => exact b.1.2
      | tail _ hm => cases hm with
        | head => exact vd.2
        | tail _ hm => cases hm with
          | head => exact vl.2
          | tail _ hm => cases hm
  | lam hd hb vd vc cap caple bodyLe hj ihd ihb =>
    have d := ihd hc
    have b := ihb (ctxValid_cons hc vd d.2.1)
    refine ⟨⟨TaintEffect.forbidReadingU_iff.mpr (joinEffects_nonU hj), joinEffects_valid hj ?_⟩,
      ⟨vd, vc, d.2.1, b.2.1⟩, ⟨vd, vc, d.2.1, b.2.2⟩⟩
    intro e hm
    cases hm with
    | head => exact d.1.2
    | tail _ hm => cases hm with
      | head => exact vd.2
      | tail _ hm => cases hm with
        | head => exact vc.2
        | tail _ hm => cases hm
  | app hf ha argle hj ihf iha =>
    have f := ihf hc
    have a := iha hc
    refine ⟨⟨TaintEffect.forbidReadingU_iff.mpr (joinEffects_nonU hj), joinEffects_valid hj ?_⟩,
      ⟨f.2.1, a.2.1⟩, annotationProperty_subst f.2.2.2.2.2 a.2.1⟩
    intro e hm
    cases hm with
    | head => exact f.1.2
    | tail _ hm => cases hm with
      | head => exact a.1.2
      | tail _ hm => cases hm with
        | head => exact f.2.2.2.1.2
        | tail _ hm => cases hm
  | letIn hd hv hp hb hj ihd ihv ihb =>
    have d := ihd hc
    have v := ihv hc
    have vp := TaintEffect.join_preserves_validate d.1.2 v.1.2 hp
    have np := fun hu => TaintEffect.forbidReadingU_iff.mp d.1.1
      ((TaintEffect.leTaint_u_isolated (TaintEffect.join_le_left hp)).mpr hu)
    have b := ihb (ctxValid_cons hc ⟨TaintEffect.forbidReadingU_iff.mpr np, vp⟩ d.2.1)
    exact ⟨⟨TaintEffect.forbidReadingU_iff.mpr
      (fun hu => np ((TaintEffect.leTaint_u_isolated (TaintEffect.join_le_left hj)).mpr hu)),
      TaintEffect.join_preserves_validate vp b.1.2 hj⟩, ⟨d.2.1, v.2.1, b.2.1⟩,
      annotationProperty_subst b.2.2 v.2.1⟩
  | conv _ _ _ _ _ ihe _ iht => exact ⟨(ihe hc).1, (ihe hc).2.1, (iht hc).2.1⟩
  | refl | symm | trans | sortEq | piCong | lamCong | appCong | constCong
    | beta | zeta | localDelta | delta | iota | eta | proofIrrel => trivial

theorem hasType_valid_eff {env : Env} {ctx : Ctx} {e T : Term} {eff : TaintEffect}
    (_hw : EnvWF env) (hc : CtxValid ctx) (h : HasType env ctx e T eff) : eff.validate 0 = true :=
  (hasType_full_validity h hc).1.2


theorem defEq_nonU {env : Env} {ctx : Ctx} {a b T : Term} {eff : TaintEffect}
    (h : DefEq env ctx a b T eff) : eff.stratum ≠ .U := by
  induction h using DefEq.rec (motive_1 := fun _ _ _ _ _ => True) with
  | refl ht _ => exact hasType_nonU ht
  | symm _ ih => exact ih
  | trans _ _ hj ih _ =>
    exact fun hu => ih ((TaintEffect.leTaint_u_isolated (TaintEffect.join_le_left hj)).mpr hu)
  | sortEq => intro h; cases h
  | piCong _ _ _ _ bound _ _ _ _ | lamCong _ _ _ _ bound _ _ _ _
    | appCong _ _ _ _ bound _ _ _ _ | constCong _ _ _ bound _ _
    | beta _ _ bound _ _ | zeta _ _ bound _ _ | localDelta _ _ _ _ bound _ _
    | delta _ _ _ _ _ bound _ _
    | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bound _ _ _ _
    | eta _ _ bound _ _ | proofIrrel _ _ _ bound _ _ _ =>
    exact TaintEffect.forbidReadingU_iff.mp bound.1.1
  | sort | var | const | pi | lam | app | letIn | conv => trivial

theorem defEq_valid_eff {env : Env} {ctx : Ctx} {a b T : Term} {eff : TaintEffect}
    (h : DefEq env ctx a b T eff) (hc : CtxValid ctx) : eff.validate 0 = true := by
  induction h using DefEq.rec (motive_1 := fun _ _ _ _ _ => True) with
  | refl ht _ => exact (hasType_full_validity ht hc).1.2
  | symm _ ih => exact ih hc
  | trans _ _ hj ih₁ ih₂ => exact TaintEffect.join_preserves_validate (ih₁ hc) (ih₂ hc) hj
  | sortEq => rfl
  | piCong _ _ _ _ bound _ _ _ _ | lamCong _ _ _ _ bound _ _ _ _
    | appCong _ _ _ _ bound _ _ _ _ | constCong _ _ _ bound _ _
    | beta _ _ bound _ _ | zeta _ _ bound _ _ | localDelta _ _ _ _ bound _ _
    | delta _ _ _ _ _ bound _ _
    | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bound _ _ _ _
    | eta _ _ bound _ _ | proofIrrel _ _ _ bound _ _ _ => exact bound.1.2
  | sort | var | const | pi | lam | app | letIn | conv => trivial

/-- Atoms and administrative bindings. Fresh temporary names are supplied at
binders; source variables use a separate namespace. Application operands are
always atoms, never nested computations. -/
inductive AnfAtom where
  | erasedType
  | local (index : Nat)
  | temporary (name : Nat)
  | const (id : ConstId) (levels : List Level) (effects : List TaintEffect)

inductive AnfCode where
  | ret (value : AnfAtom)
  | letApp (fn arg : AnfAtom) (next : Nat → AnfCode)
  | letLam (body : Nat → AnfCode) (next : Nat → AnfCode)

def AnfCode.bind (code : AnfCode) (k : AnfAtom → AnfCode) : AnfCode :=
  match code with
  | .ret a => k a
  | .letApp f a next => .letApp f a (fun n => (next n).bind k)
  | .letLam body next => .letLam body (fun n => (next n).bind k)

structure AnfTerm where
  anfEff : TaintEffect
  code : AnfCode

/-- An internal open compiler result. The source-variable assignment prevents
capture when flattening applications and eliminating lets. -/
structure ErasureResult where
  ty : Term
  eff : TaintEffect
  code : (Nat → AnfAtom) → AnfCode

def extendAnf (ρ : Nat → AnfAtom) (a : AnfAtom) : Nat → AnfAtom
  | 0 => a
  | i + 1 => ρ i

/-- Exhaustive alternatives avoid Lean's sparse wildcard matcher, whose bitwise
implementation otherwise introduces a transitive propositional-extensionality dependency. -/
def erasureSortLevel : Term → Option Level
  | .sort l => some l
  | .var _ => none
  | .const _ _ _ => none
  | .pi _ _ _ _ _ => none
  | .lam _ _ _ _ _ => none
  | .app _ _ => none
  | .letIn _ _ _ => none

/-- Syntax-directed compilation, preserving the type solely for deciding the
application's relevance and latent effect. `RoleSlot.proof` marks erased proof
arguments. Both children are compiled before relevance erasure. Dead lets are
identified by absence of variable zero; their source effects are still joined.
The supported typing fragment below requires no conversion search. -/
def eraseInfer (env : Env) (ctx : Ctx) : Term → Option ErasureResult
  | .sort l => some ⟨.sort (.succ l), .cleanS1, fun _ => .ret .erasedType⟩
  | .var i => do
    let entry ← Ctx.lookup ctx i
    pure ⟨entry.ty.shift (i + 1) 0, entry.eff, fun ρ => .ret (ρ i)⟩
  | .const id ls es => do
    let d ← env.lookup id
    let ty ← d.ty.instLevelsAndEffs ls es
    let base ← d.declaredEff.substEffVars es
    let eff ← joinEffects (base :: es)
    pure ⟨ty, eff, fun _ => .ret (.const id ls es)⟩
  | .pi _ de le a b => do
    let da ← eraseInfer env ctx a
    let db ← eraseInfer env (⟨a, de, none⟩ :: ctx) b
    let eff ← joinEffects [da.eff, db.eff, de, le]
    let u ← erasureSortLevel da.ty
    let v ← erasureSortLevel db.ty
    pure ⟨.sort (.imax u v), eff, fun _ => .ret .erasedType⟩
  | .lam r de ce a b => do
    let da ← eraseInfer env ctx a
    let db ← eraseInfer env (⟨a, de, none⟩ :: ctx) b
    if db.eff.leTaint ce then do
      let eff ← joinEffects [da.eff, de, ce]
      pure ⟨.pi r de ce a db.ty, eff,
        fun ρ => if r.beq .proof then db.code (extendAnf ρ .erasedType) else
          .letLam (fun n => db.code (extendAnf ρ (.temporary n)))
            (fun n => .ret (.temporary n))⟩
    else none
  | .app f a => do
    let df ← eraseInfer env ctx f
    let da ← eraseInfer env ctx a
    match df.ty with
    | .pi r _ le _ cod => do
      let eff ← joinEffects [df.eff, da.eff, le]
      pure ⟨cod.substTop a, eff, fun ρ =>
        if r.beq .proof then df.code ρ else
          (df.code ρ).bind (fun fv => (da.code ρ).bind
            (fun av => .letApp fv av (fun n => .ret (.temporary n))))⟩
    | .sort _ => none
    | .var _ => none
    | .const _ _ _ => none
    | .lam _ _ _ _ _ => none
    | .app _ _ => none
    | .letIn _ _ _ => none
  | .letIn a v b => do
    let da ← eraseInfer env ctx a
    let dv ← eraseInfer env ctx v
    let pre ← da.eff.join dv.eff
    let db ← eraseInfer env (⟨a, pre, some v⟩ :: ctx) b
    let eff ← pre.join db.eff
    pure ⟨db.ty.substTop v, eff, fun ρ =>
      if (b.freeVarsAt 0).elem 0 then
        (dv.code ρ).bind (fun av => db.code (extendAnf ρ av))
      else db.code (extendAnf ρ .erasedType)⟩

/-- Total, checked lowering; failure is an explicit Option, never a partial run. -/
def eraseWithTaint (env : Env) (ctx : Ctx) (t : Term) : Option AnfTerm := do
  let r ← eraseInfer env ctx t
  let eff ← checkEffect 0 r.eff
  pure ⟨eff, r.code AnfAtom.local⟩

/-- The supported fragment has every source constructor and all original typing
premises, but no conversion rule. In particular it is not defined by successful
compilation or by the desired taint inequality. -/
inductive ErasureTyping (env : Env) : Ctx → Term → Term → TaintEffect → Prop where
  | sort : ErasureTyping env ctx (.sort l) (.sort (.succ l)) .cleanS1
  | var : Ctx.lookup ctx i = some entry →
      entry.eff.forbidReadingU = true → entry.eff.validate 0 = true →
      ErasureTyping env ctx (.var i) (entry.ty.shift (i + 1) 0) entry.eff
  | const : env.lookup cid = some decl →
      decl.declaredEff.validate decl.effParams = true →
      ls.length = decl.levelParams → es.length = decl.effParams →
      (∀ l, l ∈ ls → l.inScope 0 = true) →
      (∀ e, e ∈ es → EffectWF e) →
      decl.ty.instLevelsAndEffs ls es = some instTy →
      decl.declaredEff.substEffVars es = some baseEff →
      joinEffects (baseEff :: es) = some totalEff →
      ErasureTyping env ctx (.const cid ls es) instTy totalEff
  | pi : ErasureTyping env ctx dom (.sort u₁) e₁ →
      ErasureTyping env (⟨dom, de, none⟩ :: ctx) cod (.sort u₂) e₂ →
      EffectWF de → EffectWF le → joinEffects [e₁, e₂, de, le] = some eff →
      ErasureTyping env ctx (.pi r de le dom cod) (.sort (.imax u₁ u₂)) eff
  | lam : ErasureTyping env ctx dom (.sort u) e₁ →
      ErasureTyping env (⟨dom, de, none⟩ :: ctx) body cod e₂ →
      EffectWF de → EffectWF ce →
      outerCaptureEff ctx body = some cap → cap.leTaint ce = true → e₂.leTaint ce = true →
      joinEffects [e₁, de, ce] = some eff →
      ErasureTyping env ctx (.lam r de ce dom body) (.pi r de ce dom cod) eff
  | app : ErasureTyping env ctx fn (.pi r de le dom cod) ef →
      ErasureTyping env ctx arg dom ea → ea.leTaint de = true →
      joinEffects [ef, ea, le] = some eff →
      ErasureTyping env ctx (.app fn arg) (cod.substTop arg) eff
  | letIn : ErasureTyping env ctx dom (.sort u) ed →
      ErasureTyping env ctx val dom ev → ed.join ev = some preEff →
      ErasureTyping env (⟨dom, preEff, some val⟩ :: ctx) body cod eb → preEff.join eb = some eff →
      ErasureTyping env ctx (.letIn dom val body) (cod.substTop val) eff

theorem erasureTyping_hasType {env : Env} {ctx : Ctx} {t T : Term} {eff : TaintEffect}
    (h : ErasureTyping env ctx t T eff) : HasType env ctx t T eff := by
  induction h with
  | sort => exact .sort
  | var hi hn hv => exact .var hi hn hv
  | const hd vd hl he hs hv hi hb hj => exact .const hd vd hl he hs hv hi hb hj
  | pi _ _ vd vl hj ihd ihb => exact .pi ihd ihb vd vl hj
  | lam _ _ vd vc cap lc lb hj ihd ihb => exact .lam ihd ihb vd vc cap lc lb hj
  | app _ _ la hj ihf iha => exact .app ihf iha la hj
  | letIn _ _ hp _ hj ihd ihv ihb => exact .letIn ihd ihv hp ihb hj

theorem erasureResult_exists {result : Option ErasureResult} {T : Term} {eff : TaintEffect}
    {code : (Nat → AnfAtom) → AnfCode} (h : result = some ⟨T, eff, code⟩) :
    ∃ r, result = some r ∧ r.ty = T ∧ r.eff = eff := ⟨_, h, rfl, rfl⟩

/-- The compiler computes exactly the derivation's effect, not merely an upper
bound; this supplies the anti-over-tainting half without an extra cleanliness axiom. -/
theorem eraseInfer_complete {env : Env} {ctx : Ctx} {t T : Term} {eff : TaintEffect}
    (h : ErasureTyping env ctx t T eff) :
    ∃ r, eraseInfer env ctx t = some r ∧ r.ty = T ∧ r.eff = eff := by
  induction h with
  | sort => exact ⟨_, rfl, rfl, rfl⟩
  | var hi _ _ => exact ⟨_, by unfold eraseInfer; rw [hi]; rfl, rfl, rfl⟩
  | const hd _ _ _ _ _ hi hb hj =>
    apply erasureResult_exists
    rw [eraseInfer]
    rw [hd]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hi]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hj]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    try rfl
  | pi _ _ _ _ hj ihd ihb =>
    obtain ⟨d, hd, td, ed⟩ := ihd
    obtain ⟨b, hb, tb, eb⟩ := ihb
    apply erasureResult_exists
    rw [eraseInfer]
    rw [hd]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [ed]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [eb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hj]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [td]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [tb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    try rfl
  | lam _ _ _ _ _ _ lb hj ihd ihb =>
    obtain ⟨d, hd, td, ed⟩ := ihd
    obtain ⟨b, hb, tb, eb⟩ := ihb
    apply erasureResult_exists
    rw [eraseInfer]
    rw [hd]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [ed]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [eb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [lb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hj]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [tb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    try rfl
  | app _ _ _ hj ihf iha =>
    obtain ⟨f, hf, tf, ef⟩ := ihf
    obtain ⟨a, ha, ta, ea⟩ := iha
    apply erasureResult_exists
    rw [eraseInfer]
    rw [hf]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [ha]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [tf]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [ef]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [ea]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hj]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    try rfl
  | letIn _ _ hp _ hj ihd ihv ihb =>
    obtain ⟨d, hd, td, ed⟩ := ihd
    obtain ⟨v, hv, tv, ev⟩ := ihv
    obtain ⟨b, hb, tb, eb⟩ := ihb
    apply erasureResult_exists
    rw [eraseInfer]
    rw [hd]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hv]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [ed]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [ev]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hp]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [eb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [hj]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    rw [tb]
    try dsimp only [Bind.bind, Option.bind, pure, erasureSortLevel]
    try rfl

theorem eraseWithTaint_exact {env : Env} {ctx : Ctx} {t T : Term} {eff : TaintEffect}
    (h : ErasureTyping env ctx t T eff) (hc : CtxValid ctx) :
    ∃ a, eraseWithTaint env ctx t = some a ∧ a.anfEff = eff := by
  obtain ⟨r, hr, _, he⟩ := eraseInfer_complete h
  have valid := (hasType_full_validity (erasureTyping_hasType h) hc).1
  have check : checkEffect 0 eff = some eff := by
    unfold checkEffect
    rw [valid.1, valid.2]; rfl
  refine ⟨⟨eff, r.code AnfAtom.local⟩, ?_, rfl⟩
  unfold eraseWithTaint
  rw [hr]
  change (checkEffect 0 r.eff >>= fun e => some (AnfTerm.mk e (r.code AnfAtom.local))) = _
  rw [he, check]; rfl

/-- Every well-typed term in the explicit supported fragment lowers, including
non-clean effects. Specializing ctx to [] gives the closed-fragment theorem. -/
theorem taint_preserved_across_erasure {env : Env} {ctx : Ctx} {e T : Term} {eff : TaintEffect}
    (h : HasType env ctx e T eff) (supported : ErasureTyping env ctx e T eff) (hc : CtxValid ctx) :
    ∃ a, eraseWithTaint env ctx e = some a ∧ eff.leTaint a.anfEff = true ∧ a.anfEff.stratum ≠ .U := by
  obtain ⟨a, ha, he⟩ := eraseWithTaint_exact supported hc
  refine ⟨a, ha, ?_, ?_⟩
  · rw [he]; exact TaintEffect.leTaint_refl _
  · rw [he]; exact hasType_nonU h

/-- Exact effect preservation is stronger than requiring every subterm clean. -/
theorem clean_s1_preserved_across_erasure {env : Env} {ctx : Ctx} {e T : Term} {a : AnfTerm}
    (supported : ErasureTyping env ctx e T .cleanS1) (hc : CtxValid ctx)
    (h : eraseWithTaint env ctx e = some a) : a.anfEff.isCleanS1 = true := by
  obtain ⟨b, hb, he⟩ := eraseWithTaint_exact supported hc
  cases Option.some.inj (h.symm.trans hb)
  rw [he]; rfl

namespace NonInterferenceWitnesses

def emptyEnv : Env := ⟨[], ⟨[], []⟩⟩
def polyDecl : Decl :=
  ⟨0, 0, 1, .effVar .S1 0, .type0, .def_ .prop true⟩
def polyEnv : Env := emptyEnv.addDecl polyDecl

theorem polySchema (l : Level) (hl : l.inScope 0 = true) (fix : ∀ ls, l.subst ls = l) :
    SchemaTyped emptyEnv [] 0 1 (.sort l) (.sort (.succ l)) (.effVar .S1 0) := by
  intro ls es _ he _ hv
  have ve : (TaintEffect.effVar .S1 0).validate es.length = true := by rw [he]; rfl
  obtain ⟨upper, hu, _, hn⟩ := TaintEffect.substEffVars_preserves_validate
    (m := 0) ve (fun h => nomatch h)
    (fun e hm => ⟨(hv e hm).2, TaintEffect.forbidReadingU_iff.mp (hv e hm).1⟩)
  refine ⟨[], .sort l, .sort (.succ l), upper, .cleanS1, rfl, ?_, ?_, hu, .sort,
    TaintEffect.cleanS1_bot hn⟩
  · have scope : l.inScope ls.length = true := by
      have len : ls.length = 0 := by assumption
      rw [len]; exact hl
    change (if l.inScope ls.length then some (Term.sort (l.subst ls)) else none) = _
    rw [scope, fix ls]; rfl
  · have scope : l.inScope ls.length = true := by
      have len : ls.length = 0 := by assumption
      rw [len]; exact hl
    change (if l.inScope ls.length then some (Term.sort (.succ (l.subst ls))) else none) = _
    rw [scope, fix ls]; rfl

theorem polyEnv_wf : EnvWF polyEnv := by
  apply EnvWF.def_ (EnvWF.empty _) (d := polyDecl) (val := .prop) (transparent := true)
  · rfl
  · rfl
  · exact ⟨rfl, rfl, .intro .cleanS1 ⟨rfl, rfl⟩⟩
  · exact ⟨.cleanS1, rfl, rfl⟩
  · exact ⟨.succ (.succ .zero), polySchema (.succ .zero) rfl (fun _ => rfl)⟩
  · exact polySchema .zero rfl (fun _ => rfl)

theorem poly_clean_typed : HasType polyEnv [] (.const 0 [] [.cleanS1]) .type0 .cleanS1 :=
  .const (decl := polyDecl) (baseEff := .cleanS1) rfl rfl rfl rfl
    (fun _ h => nomatch h)
    (fun _ h => by cases h with | head => exact ⟨rfl, rfl⟩ | tail _ h => cases h)
    rfl rfl rfl

theorem raw_agreement_allows_poly_removal : EnvAgreeBelow .cleanS1 polyEnv emptyEnv := by
  intro id d hd le
  change (if id == 0 then some polyDecl else none) = some d at hd
  split at hd
  · cases Option.some.inj hd
    change false = true at le
    cases le
  · cases hd

theorem missing_poly_untypable : ¬ HasType emptyEnv [] (.const 0 [] [.cleanS1]) .type0 .cleanS1 := by
  intro h
  obtain ⟨d, _, hd, _⟩ := hasType_syntactic_bound h
  cases hd

/-- Both environments are well formed and the context is empty. This refutes
the proposed raw-symbolic NI-2 statement, rather than merely an auxiliary lemma. -/
theorem raw_agreement_counterexample :
    EnvWF polyEnv ∧ EnvWF emptyEnv ∧ CtxValid [] ∧ CtxBounded polyEnv .cleanS1 [] ∧
    EnvAgreeBelow .cleanS1 polyEnv emptyEnv ∧
    HasType polyEnv [] (.const 0 [] [.cleanS1]) .type0 .cleanS1 ∧
    ¬ HasType emptyEnv [] (.const 0 [] [.cleanS1]) .type0 .cleanS1 :=
  ⟨polyEnv_wf, .empty _, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm),
    raw_agreement_allows_poly_removal,
    poly_clean_typed, missing_poly_untypable⟩


theorem raw_agreement_master_false :
    ¬ (∀ (env₁ env₂ : Env) (L : TaintEffect), EnvWF env₁ → EnvWF env₂ →
      EnvAgreeBelow L env₁ env₂ → L.stratum ≠ .U → L.validate 0 = true →
      ∀ (ctx : Ctx) (e T : Term) (eff : TaintEffect), CtxValid ctx → CtxBounded env₁ L ctx →
        HasType env₁ ctx e T eff → eff.leTaint L = true → HasType env₂ ctx e T eff) := by
  intro proposed
  exact missing_poly_untypable (proposed polyEnv emptyEnv .cleanS1 polyEnv_wf (.empty _)
    raw_agreement_allows_poly_removal (fun h => nomatch h) rfl [] _ _ .cleanS1
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) poly_clean_typed rfl)

/-- A concrete S2 declaration whose value is an ordinary closed proposition. -/
def taintedDecl : Decl := ⟨7, 0, 0, .s2 [7], .type0, .def_ .prop true⟩
def taintedEnv : Env := emptyEnv.addDecl taintedDecl

theorem taintedEnv_wf : EnvWF taintedEnv := by
  apply EnvWF.def_ (EnvWF.empty _) (d := taintedDecl) (val := .prop) (transparent := true)
  · rfl
  · rfl
  · exact ⟨rfl, rfl, .intro .cleanS1 ⟨rfl, rfl⟩⟩
  · exact ⟨.cleanS1, rfl, rfl⟩
  · refine ⟨.succ (.succ .zero), ?_⟩
    intro ls es _ _ _ _
    exact ⟨[], .type0, .sort (.succ (.succ .zero)), .s2 [7], .cleanS1,
      rfl, rfl, rfl, rfl, .sort, rfl⟩
  · intro ls es _ _ _ _
    exact ⟨[], .prop, .type0, .s2 [7], .cleanS1, rfl, rfl, rfl, rfl, .sort, rfl⟩

theorem tainted_const_supported (ctx : Ctx) :
    ErasureTyping taintedEnv ctx (.const 7 [] []) .type0 (.s2 [7]) :=
  .const (decl := taintedDecl) (baseEff := .s2 [7]) rfl rfl rfl rfl
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) rfl rfl rfl

def deadLet : Term := .letIn .type0 (.const 7 [] []) .prop

theorem deadLet_supported : ErasureTyping taintedEnv [] deadLet .type0 (.s2 [7]) :=
  .letIn (preEff := .s2 [7]) .sort (tainted_const_supported []) rfl .sort rfl

/-- The value and type disappear from executable code; offer 7 does not. -/
theorem dead_let_taint_caught :
    HasType taintedEnv [] deadLet .type0 (.s2 [7]) ∧
    eraseWithTaint taintedEnv [] deadLet = some ⟨.s2 [7], .ret .erasedType⟩ ∧
    (TaintEffect.s2 [7]).isCleanS1 = false :=
  ⟨erasureTyping_hasType deadLet_supported, rfl, rfl⟩

def captureCtx : Ctx := [⟨.prop, .s2 [7], none⟩]
def capturingLambda : Term := .lam .any .cleanS1 (.s2 [7]) .prop (.var 1)

theorem capturingLambda_supported : ErasureTyping emptyEnv captureCtx capturingLambda
    (.pi .any .cleanS1 (.s2 [7]) .prop .prop) (.s2 [7]) :=
  .lam (cap := .s2 [7]) .sort (.var (entry := ⟨.prop, .s2 [7], none⟩) rfl rfl rfl) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    rfl rfl rfl rfl

theorem closure_capture_taint_caught :
    outerCaptureEff captureCtx (.var 1) = some (.s2 [7]) ∧
    HasType emptyEnv captureCtx capturingLambda
      (.pi .any .cleanS1 (.s2 [7]) .prop .prop) (.s2 [7]) ∧
    ∃ a, eraseWithTaint emptyEnv captureCtx capturingLambda = some a ∧ a.anfEff = .s2 [7] := by
  refine ⟨rfl, erasureTyping_hasType capturingLambda_supported,
    eraseWithTaint_exact capturingLambda_supported ?_⟩
  intro e hm
  cases hm with
  | head => exact ⟨⟨rfl, rfl⟩, trivial⟩
  | tail _ hm => cases hm

/-- P : Prop, p : P. The proof argument p carries offer 7. -/
def proofCtx : Ctx := [⟨.var 0, .s2 [7], none⟩, ⟨.prop, .cleanS1, none⟩]
def ignoresProof : Term := .lam .proof (.s2 [7]) .cleanS1 (.var 1) .prop
def proofApplication : Term := .app ignoresProof (.var 0)
def proofApplicationEff : TaintEffect := ⟨.S2, [7, 7], []⟩

theorem ignoresProof_supported : ErasureTyping emptyEnv proofCtx ignoresProof
    (.pi .proof (.s2 [7]) .cleanS1 (.var 1) .type0) (.s2 [7]) :=
  .lam (cap := .cleanS1) (.var (entry := ⟨.prop, .cleanS1, none⟩) rfl rfl rfl) .sort ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    rfl rfl rfl rfl

theorem proofApplication_supported : ErasureTyping emptyEnv proofCtx proofApplication
    .type0 proofApplicationEff :=
  .app ignoresProof_supported (.var (entry := ⟨.var 0, .s2 [7], none⟩) rfl rfl rfl) rfl rfl

/-- The erased argument really has a proposition as its type, not merely a
`proof` role label. Its S2 effect survives while the executable result is an atom. -/
theorem erased_prop_argument_taint_caught :
    HasType emptyEnv proofCtx (.var 1) .prop .cleanS1 ∧
    HasType emptyEnv proofCtx (.var 0) (.var 1) (.s2 [7]) ∧
    HasType emptyEnv proofCtx proofApplication .type0 proofApplicationEff ∧
    eraseWithTaint emptyEnv proofCtx proofApplication =
      some ⟨proofApplicationEff, .ret .erasedType⟩ ∧
    proofApplicationEff.isCleanS1 = false :=
  ⟨.var (entry := ⟨.prop, .cleanS1, none⟩) rfl rfl rfl,
    .var (entry := ⟨.var 0, .s2 [7], none⟩) rfl rfl rfl, erasureTyping_hasType proofApplication_supported, rfl, rfl⟩

def uBinderType : Term :=
  .lam .any .cleanS1 .cleanS1 (.pi .any .readingU .cleanS1 .prop .prop) .prop

theorem u_in_binder_type_untypable (env : Env) (ctx : Ctx) (T : Term) (eff : TaintEffect) :
    ¬ HasType env ctx uBinderType T eff := by
  intro h
  exact (hasType_syntactic_bound h).2.2.1.1.2 rfl

theorem u_in_binder_type_erasure_rejected (env : Env) (ctx : Ctx) :
    eraseWithTaint env ctx uBinderType = none := rfl

theorem u_in_binder_type_scan_rejected (env : Env) (ctx : Ctx) :
    scanTerm env ctx 0 0 uBinderType = none := rfl

def cleanIdentity : Term := .lam .any .cleanS1 .cleanS1 .prop (.var 0)

theorem cleanIdentity_supported : ErasureTyping emptyEnv [] cleanIdentity
    (.pi .any .cleanS1 .cleanS1 .prop .prop) .cleanS1 :=
  .lam (cap := .cleanS1) .sort (.var (entry := ⟨.prop, .cleanS1, none⟩) rfl rfl rfl) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl rfl

theorem clean_identity_not_overtainted :
    ∃ a, eraseWithTaint emptyEnv [] cleanIdentity = some a ∧ a.anfEff.isCleanS1 = true := by
  obtain ⟨a, ha, he⟩ := eraseWithTaint_exact cleanIdentity_supported (fun _ hm => nomatch hm)
  refine ⟨a, ha, ?_⟩
  rw [he]; rfl

end NonInterferenceWitnesses

end DaoliUCIC
