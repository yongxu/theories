import DaoliUCIC.AczelModel
import DaoliUCIC.Soundness

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

/-! PRC5 Worker 6B: integration obligations and counterexamples for the proposed
Aczel graph interpretation.

STATUS: bounded typing/conversion, a proof-producing bounded checker, the exact
bounded universe cast, and a four-sort V³ chain are implemented below. This is
NOT a completed soundness or consistency proof. In particular,
ordinary Kuratowski graphs cannot interpret impredicative products with `propU`
as defined in AczelModel. `inhabited_prop_pi_not_propU` proves the obstruction;
the new `propPiSet` / `splitPiSet` helpers handle the propositional branch separately.
The unrestricted Pi congruence requested in the initial architecture is also
false: `piSet_congr_requires_extensional_family` gives a constructive witness.

`VerifiedEnv.standard_wf` remains the existing syntactic admission certificate;
it is not an environment interpretation. `castTerm_identity_obligation` joins
the exact existing cast typing certificate to the shared-carrier transport law,
but does not claim a denotation of the whole term.

No unconditional bounded consistency theorem, arbitrary universe tower model,
standard recursor model, or mutual HasType/DefEq soundness is claimed here.
-/
namespace DaoliUCIC
namespace AczelModelBoundary

open AczelV
universe u

/-- A proposition's members are all observationally empty. -/
theorem member_of_propU_is_proof_irrelevant {P p : AczelV.{u}}
    (hP : P ∈v propU) (hp : p ∈v P) : p ≈v empty := by
  obtain ⟨Q, hQ⟩ := hP
  exact (mem_propSet_iff.mp ((mem_congr_right hQ).mp hp)).1

theorem pair_not_equiv_empty (x y : AczelV.{u}) : ¬ pair x y ≈v empty := by
  intro h
  exact not_mem_empty (singleton x) ((mem_congr_right h).mp
    (mem_upair_iff.mpr (.inl (equiv_refl _))))

/-- A nonempty ordinary graph is not the canonical proof value. -/
theorem graph_with_application_not_empty {f x y : AczelV.{u}}
    (h : AppRel f x y) : ¬ f ≈v empty :=
  fun he => not_mem_empty (pair x y) ((mem_congr_right he).mp h)

def trueRelation (P : Prop) : GraphRel (propSet P : AczelV.{u}) (fun _ => propSet P) :=
  fun _ _ => True

theorem trueRelation_admissible {P : Prop} (hp : P) :
    Admissible (trueRelation.{u} P) :=
  ⟨fun _ => ⟨⟨⟨hp⟩⟩, trivial⟩, fun _ _ _ _ _ _ _ => equiv_refl _⟩

/-- Already `P → P` for an inhabited proposition defeats the raw graph rule.
This holds at every universe, so increasing the carrier level does not fix it. -/
theorem inhabited_prop_pi_not_propU {P : Prop} (hp : P) :
    ¬ piSet (propSet P : AczelV.{u}) (fun _ => propSet P) ∈v propU := by
  intro hpi
  let f := graphSet (trueRelation.{u} P)
  have hf : f ∈v piSet (propSet P) (fun _ => propSet P) :=
    ⟨⟨trueRelation P, trueRelation_admissible hp⟩, equiv_refl _⟩
  have he : f ≈v empty := member_of_propU_is_proof_irrelevant hpi hf
  have ha : AppRel f empty empty :=
    app_graphSet_iff.mpr ⟨⟨⟨hp⟩⟩, ⟨⟨hp⟩⟩, trivial, equiv_refl _, equiv_refl _⟩
  exact graph_with_application_not_empty ha he

def duplicateEmpty : AczelV.{u} := .mk (ULift Bool) (fun _ => empty)

theorem singleton_equiv_duplicate : (singleton empty : AczelV.{u}) ≈v duplicateEmpty :=
  ⟨fun _ => ⟨⟨true⟩, equiv_refl _⟩, fun _ => ⟨PUnit.unit, equiv_refl _⟩⟩

/-- Equivalent presentations need not have identical indexing types. -/
theorem singleton_ne_duplicate : (singleton empty : AczelV.{u}) ≠ duplicateEmpty := by
  intro h
  have hi := congrArg AczelV.Index h
  have hs : ∀ x y : (singleton empty : AczelV.{u}).Index, x = y := by
    intro x y; cases x; cases y; rfl
  have ht : ∀ x y : (duplicateEmpty : AczelV.{u}).Index, x = y := hi ▸ hs
  exact Bool.noConfusion (congrArg ULift.down (ht ⟨true⟩ ⟨false⟩))

def presentationFamily (x : AczelV.{u}) : AczelV.{u} := propSet (x = singleton empty)

/-- This is a counterexample to Pi congruence without `FamilyExt`, even with
the same family on both sides (hence pointwise reflexive fiber equivalence). -/
theorem piSet_congr_requires_extensional_family :
    ∃ (A A' : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}),
      A ≈v A' ∧ (∀ x, B x ≈v B x) ∧ ¬ piSet A B ≈v piSet A' B := by
  let a : AczelV.{u} := singleton empty
  let a' : AczelV.{u} := duplicateEmpty
  let A := singleton a
  let A' := singleton a'
  let B := presentationFamily.{u}
  refine ⟨A, A', B, singleton_equiv_iff.mpr singleton_equiv_duplicate,
    fun x => equiv_refl _, ?_⟩
  intro h
  let r : GraphRel A B := fun _ _ => True
  have hr : Admissible r :=
    ⟨fun _ => ⟨⟨⟨rfl⟩⟩, trivial⟩, fun _ _ _ _ _ _ _ => equiv_refl _⟩
  have hf : graphSet r ∈v piSet A B := ⟨⟨r, hr⟩, equiv_refl _⟩
  obtain ⟨⟨s, hs⟩, _⟩ := (mem_congr_right h).mp hf
  obtain ⟨j, _⟩ := hs.1 PUnit.unit
  exact singleton_ne_duplicate j.down.down.symm

/-- This concrete closed proposition is already in the existing standard
environment: `(Eq Nat zero zero) → (Eq Nat zero zero)`. -/
def inhabitedPropArrow : Term :=
  .piClean VerifiedEnv.equalityAtNat VerifiedEnv.equalityAtNat

theorem inhabitedPropArrow_checked :
    checkClosedTerm 12 VerifiedEnv.standard inhabitedPropArrow .prop .cleanS1 = true := rfl

theorem inhabitedPropArrow_typed :
    ∃ eff, HasType VerifiedEnv.standard [] inhabitedPropArrow .prop eff := by
  obtain ⟨eff, ht, _⟩ := checkClosedTerm_sound inhabitedPropArrow_checked
  exact ⟨eff, ht⟩

/-- Soundness for this one actual typing derivation is incompatible with the
proposed ordinary-graph meaning of its inhabited propositional product.
`D` is deliberately explicit: it is not assumed to be an implemented evaluator. -/
theorem no_raw_graph_prop_soundness
    (D : Term → AczelV.{u} → Prop)
    (soundProp : ∀ e eff, HasType VerifiedEnv.standard [] e .prop eff →
      ∀ v, D e v → v ∈v propU)
    (graphMeaning : D inhabitedPropArrow
      (piSet (propSet True) (fun _ => propSet True))) : False := by
  obtain ⟨eff, ht⟩ := inhabitedPropArrow_typed
  exact inhabited_prop_pi_not_propU True.intro (soundProp _ eff ht _ graphMeaning)

/-- A semantic obligation of the exact cast term, not a claim that the whole
term has already been interpreted. The output is the input value itself. -/
theorem castTerm_identity_obligation :
    HasType VerifiedEnv.standard [] VerifiedEnv.UniverseTransport.castTerm
      VerifiedEnv.UniverseTransport.castTy .cleanS1 ∧
    (∀ A B x : AczelV.{2}, A ≈v B → x ∈v A →
      ∃ y, y ≈v x ∧ y ∈v B) :=
  ⟨VerifiedEnv.UniverseTransport.castTerm_typed,
    fun _ _ x h hx => ⟨x, equiv_refl x, cast_is_identity h hx⟩⟩

/-- The two lower type universes really can share the level-2 carrier. This
does not provide an internal universe of all level-2 sets (`Sort 3`). -/
def typeU0 : AczelV.{2} := liftV (typeU : AczelV.{1})
def typeU1 : AczelV.{2} := typeU

theorem typeU0_mem_typeU1 : typeU0 ∈v typeU1 := liftV_mem_typeU _

theorem propU_mem_typeU0 : (propU : AczelV.{2}) ∈v typeU0 :=
  (mem_congr_left liftV_propU).mp (liftV_mem_iff.mpr propU_mem_typeU)

/-- No same-level set can supply the suggested universal top container. -/
theorem no_level2_universal_top :
    ¬ ∃ U : AczelV.{2}, ∀ a : AczelV.{2}, a ∈v U := no_universal_set

/-- A conversion detour whose intermediate term contains the arbitrary level
`u`. The conclusion itself stays fixed at `Prop : Type 0`. -/
def sortProofThrough (u : Level) :
    HasType VerifiedEnv.initial [] .prop .type0 .cleanS1 := by
  let high := Term.letIn (.sort (.succ u)) (.sort u) .type0
  have ht : HasType VerifiedEnv.initial [] high (.sort (.succ (.succ .zero))) .cleanS1 :=
    .letIn .sort .sort rfl .sort rfl
  have hz : DefEq VerifiedEnv.initial [] high .type0
      (.sort (.succ (.succ .zero))) .cleanS1 :=
    .zeta ht .sort ⟨⟨rfl, rfl⟩, all_true.mp rfl⟩
  exact .conv .sort (.trans (.symm hz) hz rfl) .sort rfl rfl

/-- Proof irrelevance identifies the direct and detoured typing proofs. A
faithful tree bound therefore needs separate data (or a separate bounded typing
relation); a predicate of this `HasType` proof cannot inspect its chosen tree. -/
theorem proof_indexed_bound_cannot_see_detour
    (Bound : HasType VerifiedEnv.initial [] .prop .type0 .cleanS1 → Prop)
    (direct : Bound HasType.sort) (u : Level) : Bound (sortProofThrough u) := direct

end AczelModelBoundary

/-- Inclusive maximum level in every syntactic position, including constant
instantiations and dead let annotations. Parameters are evaluated at zero; closed
checker inputs additionally pass the existing scope scan. -/
def termLevelsLe (ceiling : Nat) : Term → Bool
  | .sort l => l.eval (fun _ => 0) ≤ ceiling
  | .var _ => true
  | .const _ ls _ => ls.all (fun l => l.eval (fun _ => 0) ≤ ceiling)
  | .pi _ _ _ a b | .lam _ _ _ a b | .app a b =>
      termLevelsLe ceiling a && termLevelsLe ceiling b
  | .letIn a v b => termLevelsLe ceiling a && termLevelsLe ceiling v && termLevelsLe ceiling b

def contextLevelsLe (ceiling : Nat) (ctx : Ctx) : Bool :=
  ctx.all (fun entry => termLevelsLe ceiling entry.ty &&
    match entry.val with | none => true | some v => termLevelsLe ceiling v)

/-- `bound` is the highest permitted *source* of the sort rule. Endpoints and
contexts may mention its successor, the top interpreted sort. Every rule checks
its conclusion, and every recursive premise is itself a bounded judgment. -/
def typingLevelsLe (bound : Nat) (ctx : Ctx) (e T : Term) : Bool :=
  contextLevelsLe (bound + 1) ctx && termLevelsLe (bound + 1) e && termLevelsLe (bound + 1) T

def conversionLevelsLe (bound : Nat) (ctx : Ctx) (a b T : Term) : Bool :=
  typingLevelsLe bound ctx a T && termLevelsLe (bound + 1) b

mutual
inductive HasTypeLe (bound : Nat) (env : Env) : Ctx → Term → Term → TaintEffect → Prop where
  | sort : l.eval (fun _ => 0) ≤ bound → typingLevelsLe bound ctx ((.sort l)) ((.sort (.succ l))) = true →
      HasTypeLe bound env ctx (.sort l) (.sort (.succ l)) .cleanS1
  | var : Ctx.lookup ctx i = some entry →
      entry.eff.forbidReadingU = true → entry.eff.validate 0 = true →
      typingLevelsLe bound ctx ((.var i)) ((entry.ty.shift (i + 1) 0)) = true →
      HasTypeLe bound env ctx (.var i) (entry.ty.shift (i + 1) 0) entry.eff
  | const : env.lookup cid = some decl →
      decl.declaredEff.validate decl.effParams = true →
      ls.length = decl.levelParams → es.length = decl.effParams →
      (∀ l, l ∈ ls → l.inScope 0 = true) →
      (∀ e, e ∈ es → EffectWF e) →
      decl.ty.instLevelsAndEffs ls es = some instTy →
      decl.declaredEff.substEffVars es = some baseEff →
      joinEffects (baseEff :: es) = some totalEff →
      typingLevelsLe bound ctx ((.const cid ls es)) (instTy) = true →
      HasTypeLe bound env ctx (.const cid ls es) instTy totalEff
  | pi : HasTypeLe bound env ctx dom (.sort u₁) e₁ →
      HasTypeLe bound env (⟨dom, de, none⟩ :: ctx) cod (.sort u₂) e₂ →
      EffectWF de → EffectWF le →
      joinEffects [e₁, e₂, de, le] = some eff →
      typingLevelsLe bound ctx ((.pi r de le dom cod)) ((.sort (.imax u₁ u₂))) = true →
      HasTypeLe bound env ctx (.pi r de le dom cod) (.sort (.imax u₁ u₂)) eff
  | lam : HasTypeLe bound env ctx dom (.sort u) e₁ →
      HasTypeLe bound env (⟨dom, de, none⟩ :: ctx) body cod e₂ →
      EffectWF de → EffectWF ce →
      outerCaptureEff ctx body = some cap → cap.leTaint ce = true → e₂.leTaint ce = true →
      joinEffects [e₁, de, ce] = some eff →
      typingLevelsLe bound ctx ((.lam r de ce dom body)) ((.pi r de ce dom cod)) = true →
      HasTypeLe bound env ctx (.lam r de ce dom body) (.pi r de ce dom cod) eff
  | app : HasTypeLe bound env ctx fn (.pi r de le dom cod) ef →
      HasTypeLe bound env ctx arg dom ea → ea.leTaint de = true →
      joinEffects [ef, ea, le] = some eff →
      typingLevelsLe bound ctx ((.app fn arg)) ((cod.substTop arg)) = true →
      HasTypeLe bound env ctx (.app fn arg) (cod.substTop arg) eff
  | letIn : HasTypeLe bound env ctx dom (.sort u) ed →
      HasTypeLe bound env ctx val dom ev → ed.join ev = some preEff →
      HasTypeLe bound env (⟨dom, preEff, some val⟩ :: ctx) body cod eb →
      preEff.join eb = some eff →
      typingLevelsLe bound ctx ((.letIn dom val body)) ((cod.substTop val)) = true →
      HasTypeLe bound env ctx (.letIn dom val body) (cod.substTop val) eff
  | conv : HasTypeLe bound env ctx e T₁ eff →
      DefEqLe bound env ctx T₁ T₂ (.sort u) eConv →
      HasTypeLe bound env ctx T₂ (.sort u) eT₂ →
      eConv.leTaint eff = true → eT₂.leTaint eff = true →
      typingLevelsLe bound ctx (e) (T₂) = true →
      HasTypeLe bound env ctx e T₂ eff

inductive DefEqLe (bound : Nat) (env : Env) : Ctx → Term → Term → Term → TaintEffect → Prop where
  | refl : HasTypeLe bound env ctx t T eff → conversionLevelsLe bound ctx (t) (t) (T) = true →
      DefEqLe bound env ctx t t T eff
  | symm : DefEqLe bound env ctx a b T eff → conversionLevelsLe bound ctx (b) (a) (T) = true →
      DefEqLe bound env ctx b a T eff
  | trans : DefEqLe bound env ctx a b T ea → DefEqLe bound env ctx b c T eb →
      ea.join eb = some eff → conversionLevelsLe bound ctx (a) (c) (T) = true →
      DefEqLe bound env ctx a c T eff
  | sortEq : l₁.eval (fun _ => 0) ≤ bound → levelEq l₁ l₂ = true →
      conversionLevelsLe bound ctx ((.sort l₁)) ((.sort l₂)) ((.sort (.succ l₁))) = true →
      DefEqLe bound env ctx (.sort l₁) (.sort l₂) (.sort (.succ l₁)) .cleanS1
  | piCong :
      DefEqLe bound env ctx a a' (.sort u₁) ed →
      DefEqLe bound env (⟨a, de, none⟩ :: ctx) b b' (.sort u₂) ec →
      HasTypeLe bound env ctx (.pi r de le a b) T e₁ →
      HasTypeLe bound env ctx (.pi r de le a' b') T e₂ →
      EffectsBound eff [ed, ec, e₁, e₂] →
      conversionLevelsLe bound ctx ((.pi r de le a b)) ((.pi r de le a' b')) (T) = true →
      DefEqLe bound env ctx (.pi r de le a b) (.pi r de le a' b') T eff
  | lamCong :
      DefEqLe bound env ctx a a' (.sort u) ed →
      DefEqLe bound env (⟨a, de, none⟩ :: ctx) b b' cod eb →
      HasTypeLe bound env ctx (.lam r de ce a b) T e₁ →
      HasTypeLe bound env ctx (.lam r de ce a' b') T e₂ →
      EffectsBound eff [ed, eb, e₁, e₂] →
      conversionLevelsLe bound ctx ((.lam r de ce a b)) ((.lam r de ce a' b')) (T) = true →
      DefEqLe bound env ctx (.lam r de ce a b) (.lam r de ce a' b') T eff
  | appCong :
      DefEqLe bound env ctx f f' (.pi r de le dom cod) ef →
      DefEqLe bound env ctx a a' dom ea →
      HasTypeLe bound env ctx (.app f a) T e₁ → HasTypeLe bound env ctx (.app f' a') T e₂ →
      EffectsBound eff [ef, ea, e₁, e₂] →
      conversionLevelsLe bound ctx ((.app f a)) ((.app f' a')) (T) = true →
      DefEqLe bound env ctx (.app f a) (.app f' a') T eff
  | constCong : LevelsEq ls ls' →
      HasTypeLe bound env ctx (.const cid ls es) T e₁ →
      HasTypeLe bound env ctx (.const cid ls' es) T e₂ →
      EffectsBound eff [e₁, e₂] →
      conversionLevelsLe bound ctx ((.const cid ls es)) ((.const cid ls' es)) (T) = true →
      DefEqLe bound env ctx (.const cid ls es) (.const cid ls' es) T eff
  | beta :
      HasTypeLe bound env ctx (.app (.lam r de ce dom body) arg) T e₁ →
      HasTypeLe bound env ctx (body.substTop arg) T e₂ →
      EffectsBound eff [e₁, e₂] →
      conversionLevelsLe bound ctx ((.app (.lam r de ce dom body) arg)) ((body.substTop arg)) (T) = true →
      DefEqLe bound env ctx (.app (.lam r de ce dom body) arg) (body.substTop arg) T eff
  | zeta :
      HasTypeLe bound env ctx (.letIn dom val body) T e₁ →
      HasTypeLe bound env ctx (body.substTop val) T e₂ →
      EffectsBound eff [e₁, e₂] →
      conversionLevelsLe bound ctx ((.letIn dom val body)) ((body.substTop val)) (T) = true →
      DefEqLe bound env ctx (.letIn dom val body) (body.substTop val) T eff
  | localDelta :
      Ctx.lookup ctx i = some entry → entry.val = some val →
      HasTypeLe bound env ctx (.var i) T e₁ → HasTypeLe bound env ctx (val.shift (i + 1) 0) T e₂ →
      EffectsBound eff [e₁, e₂] →
      conversionLevelsLe bound ctx ((.var i)) ((val.shift (i + 1) 0)) (T) = true →
      DefEqLe bound env ctx (.var i) (val.shift (i + 1) 0) T eff
  | delta :
      env.lookup cid = some decl → decl.kind = .def_ val true →
      val.instLevelsAndEffs ls es = some result →
      HasTypeLe bound env ctx (.const cid ls es) T e₁ → HasTypeLe bound env ctx result T e₂ →
      EffectsBound eff [e₁, e₂] →
      conversionLevelsLe bound ctx ((.const cid ls es)) (result) (T) = true →
      DefEqLe bound env ctx (.const cid ls es) result T eff
  | iota {rd cd : Decl} {ri : RecInfo} {ci : CtorInfo}
      {ls cls : List Level} {es : List TaintEffect}
      {rfs : List RecFieldInfo}
      {params minors indices fields ihs : List Term} {motive minor : Term} :
      env.lookup rd.id = some rd → rd.kind = .recursor ri →
      env.lookup cd.id = some cd → cd.kind = .ctor ci →
      cls = ls.take cd.levelParams →
      Term.mapOption (instantiateRecField cls es) ci.recFields = some rfs →
      ci.indId = ri.indId → lookupItem ri.ctorIds ci.ctorIdx = some cd.id →
      params.length = ri.numParams → ci.numParams = ri.numParams →
      minors.length = ri.numMinors → indices.length = ri.numIndices →
      fields.length = ci.fields.length → lookupItem minors ci.ctorIdx = some minor →
      Term.mapOption
        (mkRecIH ((Term.const rd.id ls es).mkApps (params ++ [motive] ++ minors)) params fields)
        rfs = some ihs →
      HasTypeLe bound env ctx (.const rd.id ls es) rTy er →
      HasTypeLe bound env ctx (.const cd.id cls es) cTy ec →
      HasTypeLe bound env ctx
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)])) T e₁ →
      HasTypeLe bound env ctx (minor.mkApps (fields ++ ihs)) T e₂ →
      EffectsBound eff [er, ec, e₁, e₂] →
      conversionLevelsLe bound ctx (((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)]))) ((minor.mkApps (fields ++ ihs))) (T) = true →
      DefEqLe bound env ctx
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)]))
        (minor.mkApps (fields ++ ihs)) T eff
  | eta :
      HasTypeLe bound env ctx f (.pi r de le dom cod) ef →
      HasTypeLe bound env ctx (.lam r de le dom (.app (f.shift 1 0) (.var 0)))
        (.pi r de le dom cod) el →
      EffectsBound eff [ef, el] →
      conversionLevelsLe bound ctx (f) ((.lam r de le dom (.app (f.shift 1 0) (.var 0)))) ((.pi r de le dom cod)) = true →
      DefEqLe bound env ctx f (.lam r de le dom (.app (f.shift 1 0) (.var 0)))
        (.pi r de le dom cod) eff
  | proofIrrel :
      HasTypeLe bound env ctx P (.sort .zero) eP →
      HasTypeLe bound env ctx t₁ P e₁ → HasTypeLe bound env ctx t₂ P e₂ →
      EffectsBound eff [eP, e₁, e₂] →
      conversionLevelsLe bound ctx (t₁) (t₂) (P) = true →
      DefEqLe bound env ctx t₁ t₂ P eff
end


theorem hasTypeLe_to_hasType {bound env ctx e T eff}
    (h : HasTypeLe bound env ctx e T eff) : HasType env ctx e T eff := by
  induction h using HasTypeLe.rec
    (motive_2 := fun ctx a b T eff _ => DefEq env ctx a b T eff)
  all_goals first
    | solve | apply HasType.sort <;> assumption
    | solve | apply HasType.var <;> assumption
    | solve | apply HasType.const <;> assumption
    | solve | apply HasType.pi <;> assumption
    | solve | apply HasType.lam <;> assumption
    | solve | apply HasType.app <;> assumption
    | solve | apply HasType.letIn <;> assumption
    | solve | apply HasType.conv <;> assumption
    | solve | apply DefEq.refl <;> assumption
    | solve | apply DefEq.symm <;> assumption
    | solve | apply DefEq.trans <;> assumption
    | solve | apply DefEq.sortEq <;> assumption
    | solve | apply DefEq.piCong <;> assumption
    | solve | apply DefEq.lamCong <;> assumption
    | solve | apply DefEq.appCong <;> assumption
    | solve | apply DefEq.constCong <;> assumption
    | solve | apply DefEq.beta <;> assumption
    | solve | apply DefEq.zeta <;> assumption
    | solve | apply DefEq.localDelta <;> assumption
    | solve | apply DefEq.delta <;> assumption
    | solve | apply DefEq.iota <;> assumption
    | solve | apply DefEq.eta <;> assumption
    | solve | apply DefEq.proofIrrel <;> assumption

theorem defEqLe_to_defEq {bound env ctx a b T eff}
    (h : DefEqLe bound env ctx a b T eff) : DefEq env ctx a b T eff := by
  induction h using DefEqLe.rec
    (motive_1 := fun ctx e T eff _ => HasType env ctx e T eff)
  all_goals first
    | solve | apply HasType.sort <;> assumption
    | solve | apply HasType.var <;> assumption
    | solve | apply HasType.const <;> assumption
    | solve | apply HasType.pi <;> assumption
    | solve | apply HasType.lam <;> assumption
    | solve | apply HasType.app <;> assumption
    | solve | apply HasType.letIn <;> assumption
    | solve | apply HasType.conv <;> assumption
    | solve | apply DefEq.refl <;> assumption
    | solve | apply DefEq.symm <;> assumption
    | solve | apply DefEq.trans <;> assumption
    | solve | apply DefEq.sortEq <;> assumption
    | solve | apply DefEq.piCong <;> assumption
    | solve | apply DefEq.lamCong <;> assumption
    | solve | apply DefEq.appCong <;> assumption
    | solve | apply DefEq.constCong <;> assumption
    | solve | apply DefEq.beta <;> assumption
    | solve | apply DefEq.zeta <;> assumption
    | solve | apply DefEq.localDelta <;> assumption
    | solve | apply DefEq.delta <;> assumption
    | solve | apply DefEq.iota <;> assumption
    | solve | apply DefEq.eta <;> assumption
    | solve | apply DefEq.proofIrrel <;> assumption

theorem HasTypeLe.levels {bound env ctx e T eff}
    (h : HasTypeLe bound env ctx e T eff) : typingLevelsLe bound ctx e T = true := by
  cases h <;> assumption

theorem DefEqLe.levels {bound env ctx a b T eff}
    (h : DefEqLe bound env ctx a b T eff) : conversionLevelsLe bound ctx a b T = true := by
  cases h <;> assumption


namespace BoundedChecker

structure Inferred (bound : Nat) (env : Env) (ctx : Ctx) (e : Term) where
  ty : Term
  eff : TaintEffect
  typed : HasTypeLe bound env ctx e ty eff

private def pack {bound env ctx e ty eff}
    (h : typingLevelsLe bound ctx e ty = true → HasTypeLe bound env ctx e ty eff) :
    Option (Inferred bound env ctx e) :=
  if hb : typingLevelsLe bound ctx e ty then some ⟨ty, eff, h hb⟩ else none

/-- The same incomplete ascription search as SpecChecker, with a certificate
for each newly created bounded conversion and sort judgment. -/
def ascribe {bound env ctx e} (r : Inferred bound env ctx e) (expected : Term) :
    Option (PLift (HasTypeLe bound env ctx e expected r.eff)) :=
  if h : r.ty = expected then some ⟨h ▸ r.typed⟩ else
    match r, expected with
    | ⟨.sort l, eff, ht⟩, .sort k =>
      if eq : levelEq k l then
        if heff : TaintEffect.cleanS1.leTaint eff then
          if hk : k.eval (fun _ => 0) ≤ bound then
            if hs : typingLevelsLe bound ctx (.sort k) (.sort (.succ k)) then
              if hd : conversionLevelsLe bound ctx (.sort k) (.sort l) (.sort (.succ k)) then
                if hr : conversionLevelsLe bound ctx (.sort l) (.sort k) (.sort (.succ k)) then
                  if hout : typingLevelsLe bound ctx e (.sort k) then
                    some ⟨.conv ht (.symm (.sortEq hk eq hd) hr) (.sort hk hs) heff heff hout⟩
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    | _, _ => none

private def checkWF (e : TaintEffect) : Option (PLift (EffectWF e)) :=
  if h : e.forbidReadingU && e.validate 0 then some ⟨and_true.mp h⟩ else none

private def certifyOption {α : Type} (o : Option α) : Option {a // o = some a} :=
  match o with
  | none => none
  | some a => some ⟨a, rfl⟩

/-- Syntax-directed inference. Conversion search is incomplete. Every returned
type and effect is certified by the corresponding declarative rule. -/
def infer (bound fuel : Nat) (env : Env) (ctx : Ctx) (e : Term) : Option (Inferred bound env ctx e) :=
  match fuel with
  | 0 => none
  | n + 1 => match e with
    | .sort l =>
      if hl : l.eval (fun _ => 0) ≤ bound then
        pack (ty := .sort (.succ l)) (eff := .cleanS1) (fun hb => .sort hl hb)
      else none
    | .var i => do
      let ⟨entry, h⟩ ← certifyOption (Ctx.lookup ctx i)
      let wf ← checkWF entry.eff
      pack (fun hb => .var h wf.down.1 wf.down.2 hb)
    | .const cid ls es => do
      let ⟨d, hd⟩ ← certifyOption (env.lookup cid)
      if hv : d.declaredEff.validate d.effParams then
        if hl : ls.length = d.levelParams then
          if he : es.length = d.effParams then
            if hls : ls.all (Level.inScope 0) then
              if hes : es.all (fun a => a.forbidReadingU && a.validate 0) then
                let ⟨ty, ht⟩ ← certifyOption (d.ty.instLevelsAndEffs ls es)
                let ⟨base, hb⟩ ← certifyOption (d.declaredEff.substEffVars es)
                let ⟨total, hj⟩ ← certifyOption (joinEffects (base :: es))
                pack (ty := ty) (eff := total) (fun hbound => .const hd hv hl he (all_true.mp hls)
                  (fun a ha => and_true.mp (all_true.mp hes a ha)) ht hb hj hbound)
              else none
            else none
          else none
        else none
      else none
    | .pi _ de le a b => do
      let ⟨.sort _, ea, ha⟩ ← infer bound n env ctx a | none
      let ⟨.sort _, eb, hb⟩ ← infer bound n env (⟨a, de, none⟩ :: ctx) b | none
      let wd ← checkWF de
      let wl ← checkWF le
      let ⟨eff, hj⟩ ← certifyOption (joinEffects [ea, eb, de, le])
      pack (eff := eff) (fun hbound => .pi ha hb wd.down wl.down hj hbound)
    | .lam _ de ce a b => do
      let ⟨.sort _, ea, ha⟩ ← infer bound n env ctx a | none
      let body ← infer bound n env (⟨a, de, none⟩ :: ctx) b
      let wd ← checkWF de
      let wc ← checkWF ce
      let ⟨cap, hc⟩ ← certifyOption (outerCaptureEff ctx b)
      if hcap : cap.leTaint ce then
        if he : body.eff.leTaint ce then
          let ⟨eff, hj⟩ ← certifyOption (joinEffects [ea, de, ce])
          pack (eff := eff) (fun hbound => .lam ha body.typed wd.down wc.down hc hcap he hj hbound)
        else none
      else none
    | .app f a => do
      let ⟨.pi _ de le dom _, ef, hf⟩ ← infer bound n env ctx f | none
      let arg ← infer bound n env ctx a
      let typedArg ← ascribe arg dom
      if he : arg.eff.leTaint de then
        let ⟨eff, hj⟩ ← certifyOption (joinEffects [ef, arg.eff, le])
        pack (eff := eff) (fun hbound => .app hf typedArg.down he hj hbound)
      else none
    | .letIn a v b => do
      let ⟨.sort _, ea, ha⟩ ← infer bound n env ctx a | none
      let val ← infer bound n env ctx v
      let typedVal ← ascribe val a
      let ⟨pre, hp⟩ ← certifyOption (ea.join val.eff)
      let body ← infer bound n env (⟨a, pre, some v⟩ :: ctx) b
      let ⟨eff, hj⟩ ← certifyOption (pre.join body.eff)
      pack (eff := eff) (fun hbound => .letIn ha typedVal.down hp body.typed hj hbound)

end BoundedChecker

def checkClosedTermBounded (bound fuel : Nat) (env : Env) (e expectedTy : Term)
    (expectedEff : TaintEffect) : Bool :=
  (scanTerm env [] 0 0 e).isSome && (scanTerm env [] 0 0 expectedTy).isSome &&
    expectedEff.forbidReadingU && expectedEff.validate 0 &&
    match BoundedChecker.infer bound fuel env [] e with
    | none => false
    | some r => (BoundedChecker.ascribe r expectedTy).isSome && r.eff.leTaint expectedEff

theorem checkClosedTermBounded_sound {bound fuel env e expectedTy expectedEff}
    (accepted : checkClosedTermBounded bound fuel env e expectedTy expectedEff = true) :
    ∃ eff, HasTypeLe bound env [] e expectedTy eff ∧ eff.leTaint expectedEff = true := by
  unfold checkClosedTermBounded at accepted
  have inferred := (and_true.mp accepted).2
  cases h : BoundedChecker.infer bound fuel env [] e with
  | none => rw [h] at inferred; cases inferred
  | some r =>
    rw [h] at inferred
    have parts := and_true.mp inferred
    exact ⟨r.eff, ((BoundedChecker.ascribe r expectedTy).get parts.1).down, parts.2⟩


theorem checkClosedTermBounded_original_sound {bound fuel env e expectedTy expectedEff}
    (accepted : checkClosedTermBounded bound fuel env e expectedTy expectedEff = true) :
    ∃ eff, HasType env [] e expectedTy eff ∧ eff.leTaint expectedEff = true := by
  obtain ⟨eff, h, he⟩ := checkClosedTermBounded_sound accepted
  exact ⟨eff, hasTypeLe_to_hasType h, he⟩

namespace BoundedExamples

abbrev one := Level.succ .zero
abbrev two := Level.succ one
abbrev three := Level.succ two
abbrev four := Level.succ three

theorem propId_checked : checkClosedTermBounded 2 4 VerifiedEnv.standard
    VerifiedEnv.propId VerifiedEnv.propIdTy .cleanS1 = true := rfl

theorem top_sort_checked : checkClosedTermBounded 2 1 VerifiedEnv.standard
    (.sort two) (.sort three) .cleanS1 = true := rfl

theorem above_top_sort_rejected : checkClosedTermBounded 2 1 VerifiedEnv.standard
    (.sort three) (.sort four) .cleanS1 = false := rfl

/-- The old checker accepts this low-result term whose discarded value visits
an excluded universe; the bounded checker inspects that premise and rejects it. -/
theorem dead_high_let_accepted_unbounded : checkClosedTerm 3 VerifiedEnv.standard
    (.letIn (.sort four) (.sort three) .prop) .type0 .cleanS1 = true := rfl

theorem dead_high_let_rejected_bounded : checkClosedTermBounded 2 3 VerifiedEnv.standard
    (.letIn (.sort four) (.sort three) .prop) .type0 .cleanS1 = false := rfl

end BoundedExamples

namespace BoundedUniverseTransport

open VerifiedEnv VerifiedEnv.UniverseTransport

local macro "certifyAtLe" ctx:term "," e:term : term =>
  `(((BoundedChecker.infer 2 16 standard $ctx $e).get (by rfl)).typed)

local macro "ascribeAtLe" ctx:term "," e:term "," ty:term : term =>
  `(((BoundedChecker.ascribe ((BoundedChecker.infer 2 16 standard $ctx $e).get (by rfl)) $ty).get
    (by rfl)).down)

local macro "cleanBoundsLe" : term => `(⟨⟨rfl,rfl⟩, DaoliUCIC.all_true.mp rfl⟩)
local macro "sortLe" : term => `(HasTypeLe.sort (by decide) (by rfl))

private theorem motiveTyped : HasTypeLe 2 standard [] motive motiveTy .cleanS1 := by
  let c : Ctx := ⟨.type0, .cleanS1, none⟩ :: baseCtx
  let d : Ctx := ⟨eqAt (.var 1) (.var 0), .cleanS1, none⟩ :: c
  have inner : HasTypeLe 2 standard c proofLam
      (.pi .domain .cleanS1 .cleanS1 (eqAt (.var 1) (.var 0)) .type0) .cleanS1 :=
    .lam (certifyAtLe c, (eqAt (.var 1) (.var 0))) (ascribeAtLe d, arrow, Term.type0)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl
  exact .lam sortLe (.lam sortLe inner ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl

private theorem atRefl_beta :
    DefEqLe 2 standard baseCtx atRefl (.piClean a (.var 1)) .type0 .cleanS1 := by
  let first := (Term.lamClean .type0 proofLam).substTop a
  let second := (proofLam.bind (Term.upSub (Term.replace 0 a))).substTop a
  have h₁ := DefEqLe.beta (eff := .cleanS1) (certifyAtLe baseCtx, (.app motive a))
    (certifyAtLe baseCtx, first) cleanBoundsLe (by rfl)
  have c₂ := DefEqLe.appCong (eff := .cleanS1) h₁ (.refl (certifyAtLe baseCtx, a) (by rfl))
    (certifyAtLe baseCtx, (motive.mkApps [a,a]))
    (certifyAtLe baseCtx, (.app first a)) cleanBoundsLe (by rfl)
  have h₂ := DefEqLe.beta (eff := .cleanS1) (certifyAtLe baseCtx, (.app first a))
    (certifyAtLe baseCtx, second) cleanBoundsLe (by rfl)
  have c₃ := DefEqLe.appCong (eff := .cleanS1) (.trans c₂ h₂ (eff := .cleanS1) rfl (by rfl))
    (.refl (certifyAtLe baseCtx, reflA) (by rfl)) (ascribeAtLe baseCtx, atRefl, Term.type0)
    (ascribeAtLe baseCtx, (.app second reflA), Term.type0) cleanBoundsLe (by rfl)
  exact .trans c₃ (.beta (eff := .cleanS1) (ascribeAtLe baseCtx, (.app second reflA), Term.type0)
    (ascribeAtLe baseCtx, (.piClean a (.var 1)), Term.type0) cleanBoundsLe (by rfl)) (by rfl) (by rfl)

/-- The exact standard-environment universe cast fits bound 2, including all
conversion premises. This is a bounded typing certificate, not yet denotation. -/
theorem castTerm_typed_le : HasTypeLe 2 standard [] castTerm castTy .cleanS1 := by
  have minorTyped : HasTypeLe 2 standard [] minor (.piClean .type0 atRefl) .cleanS1 :=
    .lam sortLe (.conv (certifyAtLe baseCtx, idAtA) (.symm atRefl_beta (by rfl))
      (ascribeAtLe baseCtx, atRefl, Term.type0) rfl rfl rfl)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl rfl
  exact .app (.app (certifyAtLe [], recursor) motiveTyped rfl rfl rfl) minorTyped rfl rfl rfl

end BoundedUniverseTransport


namespace AczelBoundedUniverses

open AczelV

/-- All four sort values inhabit the common carrier V³. There is no fallback
interpretation for higher levels and no claim that V³ contains itself. -/
def sort0 : AczelV.{3} := liftV (liftV (liftV (propU : AczelV.{0})))
def sort1 : AczelV.{3} := liftV (liftV (typeU : AczelV.{1}))
def sort2 : AczelV.{3} := liftV (typeU : AczelV.{2})
def sort3 : AczelV.{3} := typeU

theorem sort0_mem_sort1 : sort0 ∈v sort1 :=
  liftV_mem_iff.mpr (liftV_mem_iff.mpr (liftV_mem_typeU _))

theorem sort1_mem_sort2 : sort1 ∈v sort2 :=
  liftV_mem_iff.mpr (liftV_mem_typeU _)

theorem sort2_mem_sort3 : sort2 ∈v sort3 := liftV_mem_typeU _

/-- Exactly the four sorts needed by source bound 2 and its successor. -/
def SortDenotation (n : Nat) (v : AczelV.{3}) : Prop :=
  (n = 0 ∧ v ≈v sort0) ∨ (n = 1 ∧ v ≈v sort1) ∨
  (n = 2 ∧ v ≈v sort2) ∨ (n = 3 ∧ v ≈v sort3)

theorem sort_rule_sound (l : Level) (h : l.eval (fun _ => 0) ≤ 2) :
    ∃ a b, SortDenotation (l.eval (fun _ => 0)) a ∧
      SortDenotation ((Level.succ l).eval (fun _ => 0)) b ∧ a ∈v b := by
  change ∃ a b, SortDenotation (l.eval (fun _ => 0)) a ∧
    SortDenotation (l.eval (fun _ => 0) + 1) b ∧ a ∈v b
  generalize hn : l.eval (fun _ => 0) = n at h ⊢
  cases n with
  | zero => exact ⟨sort0, sort1, .inl ⟨rfl, equiv_refl _⟩,
      .inr (.inl ⟨rfl, equiv_refl _⟩), sort0_mem_sort1⟩
  | succ n =>
    cases n with
    | zero => exact ⟨sort1, sort2, .inr (.inl ⟨rfl, equiv_refl _⟩),
        .inr (.inr (.inl ⟨rfl, equiv_refl _⟩)), sort1_mem_sort2⟩
    | succ n =>
      cases n with
      | zero => exact ⟨sort2, sort3, .inr (.inr (.inl ⟨rfl, equiv_refl _⟩)),
          .inr (.inr (.inr ⟨rfl, equiv_refl _⟩)), sort2_mem_sort3⟩
      | succ n =>
        exact False.elim
          (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

end AczelBoundedUniverses

namespace BoundedExamples

/-- Every declaration in the seven standard blocks is exercised at a concrete
bounded instantiation. This is syntactic coverage, not `standard_env_modeled`. -/
def standardInstances : List Term :=
  [.const 0 [] [], .const 1 [two] [],
   .const 2 [] [], .const 3 [] [], .const 4 [two] [],
   .const 5 [] [], .const 6 [] [], .const 7 [] [], .const 8 [two] [],
   .const 9 [] [], .const 10 [] [], .const 11 [] [], .const 12 [two] [],
   .const 13 [] [], .const 14 [] [], .const 15 [] [], .const 16 [] [],
   .const 17 [two] [], .const 18 [two] [], .const 19 [two, two] [],
   .const 20 [two] [], .const 21 [two] [], .const 22 [two, two] []]

theorem standard_instances_infer :
    ∀ t, t ∈ standardInstances →
      (BoundedChecker.infer 2 1 VerifiedEnv.standard [] t).isSome = true :=
  all_true.mp rfl

end BoundedExamples

end DaoliUCIC
