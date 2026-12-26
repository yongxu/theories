import Dao.Analysis.Logic.XingConsistency.Soundness

/-!
# Stratified Pure-Wall Semantic Model and Typing Consistency

**Main theorem.** `xingPureLiConsistent`: No closed term inhabits `descFalse` in the bounded pure-wall typing judgment `DHasTypeBound 5` over any `PureLiEnvWf 5` and `PureLiSigWf 5`.

Constructs the nested stratified semantic tables (`constTables`, `indTables`, `fullTables`), proves stage-by-stage `SemModelOk`, and derives relative consistency of `DHasTypeBound 5`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Analysis.Logic.XingConsistency.StratifiedModel

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel instLevel levelAt LevelEq LevelListEq
  levelLeq levelIsAlwaysZero levelNeverZero
  instLevelId instLevelComp instLevelEval instLevelZeroPreserved levelAtMap
  levelEqRefl levelEqSymm levelEqTrans levelEqSucc levelEqMax levelEqImax
  levelListEqRefl levelListEqSymm levelListEqTrans levelListEqLen levelListEqAt levelListEqMap
  WallMask wallJoin wallLe wallLeBool wallLeBoolSound
  wallLeRefl wallLeTrans wallLeAntisymm wallLeLi wallLeJoinLeft wallLeJoinRight
  wallJoinLub wallJoinMono wallJoinComm wallJoinAssoc wallJoinLiLeft wallJoinLiRight
  natBle natBlt natEqBool natCmp NatCmp natMax imaxNat
)
open Dao.Core.WenSemantics.XingDesc
open Dao.Core.WenSemantics.XingDescTyping
open Dao.Core.WenSemantics.XingDescCheck
open Dao.Analysis.Logic.AczelUniverse

attribute [local instance] Classical.propDecidable

universe u v w

open Dao.Analysis.Logic.XingConsistency.Semantics
open Dao.Analysis.Logic.XingConsistency.Soundness

/-! ## 6. Stratified Pure-Wall Semantic Model (`PureLiEnvWf`, `PureLiSigWf`, `xingPureLiConsistent`) -/

/-- Restrict an inductive environment to tags strictly below `bound`. -/
def envBelow (bound : Nat) (env : DescIndEnv) : DescIndEnv :=
  fun t => if t < bound then env t else none

/-- Canonical transitive dependency predicate: constant `id` and every constant reachable through
    its `tyOf` or `defOf` mention only inductive tags strictly below `tag`. -/
inductive ConstDepsInTag (sig : DSig) (tag : Nat) : Nat → Prop where
  | mk (id : Nat) :
      (∀ ty, sig.tyOf id = some ty → tmIndsLt tag ty = true) →
      (∀ ty, sig.tyOf id = some ty → ∀ c, tmMentionsConst c ty = true → ConstDepsInTag sig tag c) →
      (∀ body, sig.defOf id = some body → tmIndsLt tag body = true) →
      (∀ body, sig.defOf id = some body → ∀ c, tmMentionsConst c body = true → ConstDepsInTag sig tag c) →
      ConstDepsInTag sig tag id

private theorem tmIndsLtMono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {t : DTm}, tmIndsLt b₁ t = true → tmIndsLt b₂ t = true
  | .var _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .ind _ _, h => natBltOfLt (Nat.lt_of_lt_of_le (natBltTrueLt h) hle)
  | .pi _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmIndsLtMono hle h1) (tmIndsLtMono hle h2)
  | .lam _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmIndsLtMono hle h1) (tmIndsLtMono hle h2)
  | .app _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmIndsLtMono hle h1) (tmIndsLtMono hle h2)
  | .letBind _ _ _, h =>
      let ⟨h12, h3⟩ := boolAndTrue h
      let ⟨h1, h2⟩ := boolAndTrue h12
      boolAndIntro (boolAndIntro (tmIndsLtMono hle h1) (tmIndsLtMono hle h2)) (tmIndsLtMono hle h3)
  | .fix _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmIndsLtMono hle h1) (tmIndsLtMono hle h2)
  | .ctor _ _ _, h => natBltOfLt (Nat.lt_of_lt_of_le (natBltTrueLt h) hle)
  | .recTm _ _, h => natBltOfLt (Nat.lt_of_lt_of_le (natBltTrueLt h) hle)

private theorem constDepsInTagMono {sig : DSig} {t₁ t₂ id : Nat} (hle : t₁ ≤ t₂)
    (h : ConstDepsInTag sig t₁ id) : ConstDepsInTag sig t₂ id := by
  induction h with
  | mk cid htyI htyC hdefI hdefC ihTy ihDef =>
    exact .mk cid
      (fun ty h1 => tmIndsLtMono hle (htyI ty h1))
      (fun ty h1 c hc => ihTy ty h1 c hc)
      (fun body h1 => tmIndsLtMono hle (hdefI body h1))
      (fun body h1 c hc => ihDef body h1 c hc)

/-- Upper bound strictly above every inductive tag occurring syntactically in `t`. -/
def tmTagBound : DTm → Nat
  | .var _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .ind tag _ => tag + 1
  | .pi A B => max (tmTagBound A) (tmTagBound B)
  | .lam A b => max (tmTagBound A) (tmTagBound b)
  | .app f a => max (tmTagBound f) (tmTagBound a)
  | .letBind ty v b => max (max (tmTagBound ty) (tmTagBound v)) (tmTagBound b)
  | .fix ty b => max (tmTagBound ty) (tmTagBound b)
  | .ctor tag _ _ => tag + 1
  | .recTm tag _ => tag + 1

private theorem tmIndsLtSelfBound : ∀ (t : DTm), tmIndsLt (tmTagBound t) t = true
  | .var _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind tag _ => natBltOfLt (Nat.lt_succ_self tag)
  | .pi A B =>
      boolAndIntro
        (tmIndsLtMono (Nat.le_max_left _ _) (tmIndsLtSelfBound A))
        (tmIndsLtMono (Nat.le_max_right _ _) (tmIndsLtSelfBound B))
  | .lam A b =>
      boolAndIntro
        (tmIndsLtMono (Nat.le_max_left _ _) (tmIndsLtSelfBound A))
        (tmIndsLtMono (Nat.le_max_right _ _) (tmIndsLtSelfBound b))
  | .app f a =>
      boolAndIntro
        (tmIndsLtMono (Nat.le_max_left _ _) (tmIndsLtSelfBound f))
        (tmIndsLtMono (Nat.le_max_right _ _) (tmIndsLtSelfBound a))
  | .letBind ty v b =>
      boolAndIntro
        (boolAndIntro
          (tmIndsLtMono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (tmIndsLtSelfBound ty))
          (tmIndsLtMono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (tmIndsLtSelfBound v)))
        (tmIndsLtMono (Nat.le_max_right _ _) (tmIndsLtSelfBound b))
  | .fix ty b =>
      boolAndIntro
        (tmIndsLtMono (Nat.le_max_left _ _) (tmIndsLtSelfBound ty))
        (tmIndsLtMono (Nat.le_max_right _ _) (tmIndsLtSelfBound b))
  | .ctor tag _ _ => natBltOfLt (Nat.lt_succ_self tag)
  | .recTm tag _ => natBltOfLt (Nat.lt_succ_self tag)

/-- Finite list of all constant ids occurring syntactically in `t`. -/
def tmConstList : DTm → List Nat
  | .var _ => []
  | .sort _ => []
  | .const id _ => [id]
  | .ind _ _ => []
  | .pi A B => tmConstList A ++ tmConstList B
  | .lam A b => tmConstList A ++ tmConstList b
  | .app f a => tmConstList f ++ tmConstList a
  | .letBind ty v b => tmConstList ty ++ tmConstList v ++ tmConstList b
  | .fix ty b => tmConstList ty ++ tmConstList b
  | .ctor _ _ _ => []
  | .recTm _ _ => []

private theorem tmMentionsConstInList (cid : Nat) :
    ∀ {t : DTm}, tmMentionsConst cid t = true → cid ∈ tmConstList t
  | .var _, h => Bool.noConfusion h
  | .sort _, h => Bool.noConfusion h
  | .const id _, h => natEqBoolTrue h ▸ List.mem_cons_self
  | .ind _ _, h => Bool.noConfusion h
  | .pi A B, h => by
      cases h1 : tmMentionsConst cid A with
      | true => exact List.mem_append_left _ (tmMentionsConstInList cid h1)
      | false =>
        change (tmMentionsConst cid A || tmMentionsConst cid B) = true at h
        rw [h1] at h
        exact List.mem_append_right _ (tmMentionsConstInList cid h)
  | .lam A b, h => by
      cases h1 : tmMentionsConst cid A with
      | true => exact List.mem_append_left _ (tmMentionsConstInList cid h1)
      | false =>
        change (tmMentionsConst cid A || tmMentionsConst cid b) = true at h
        rw [h1] at h
        exact List.mem_append_right _ (tmMentionsConstInList cid h)
  | .app f a, h => by
      cases h1 : tmMentionsConst cid f with
      | true => exact List.mem_append_left _ (tmMentionsConstInList cid h1)
      | false =>
        change (tmMentionsConst cid f || tmMentionsConst cid a) = true at h
        rw [h1] at h
        exact List.mem_append_right _ (tmMentionsConstInList cid h)
  | .letBind ty v b, h => by
      cases h1 : tmMentionsConst cid ty with
      | true => exact List.mem_append_left _ (List.mem_append_left _ (tmMentionsConstInList cid h1))
      | false =>
        cases h2 : tmMentionsConst cid v with
        | true => exact List.mem_append_left _ (List.mem_append_right _ (tmMentionsConstInList cid h2))
        | false =>
          change ((tmMentionsConst cid ty || tmMentionsConst cid v) || tmMentionsConst cid b) = true at h
          rw [h1, h2] at h
          exact List.mem_append_right _ (tmMentionsConstInList cid h)
  | .fix ty b, h => by
      cases h1 : tmMentionsConst cid ty with
      | true => exact List.mem_append_left _ (tmMentionsConstInList cid h1)
      | false =>
        change (tmMentionsConst cid ty || tmMentionsConst cid b) = true at h
        rw [h1] at h
        exact List.mem_append_right _ (tmMentionsConstInList cid h)
  | .ctor _ _ _, h => Bool.noConfusion h
  | .recTm _ _, h => Bool.noConfusion h

private theorem existsConstDepsInTag {sig : DSig} (rank : Nat → Nat)
    (hr : ∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
      ∀ c, tmMentionsConst c t = true → rank c < rank id) :
    ∀ id, ∃ tag, ConstDepsInTag sig tag id := by
  have hBound : ∀ (n id : Nat), rank id ≤ n → ∃ tag, ConstDepsInTag sig tag id := by
    intro n
    induction n with
    | zero =>
      intro id hle
      let bTy := match sig.tyOf id with | some ty => tmTagBound ty | none => 0
      let bDef := match sig.defOf id with | some b => tmTagBound b | none => 0
      refine ⟨max bTy bDef, .mk id ?_ ?_ ?_ ?_⟩
      · intro ty hty
        have hb : bTy = tmTagBound ty := by simp [bTy, hty]
        exact tmIndsLtMono (hb ▸ Nat.le_max_left bTy bDef) (tmIndsLtSelfBound ty)
      · intro ty hty c hc
        exact (Nat.not_lt_zero (rank c) (Nat.lt_of_lt_of_le (hr id ty (.inl hty) c hc) hle)).elim
      · intro body hdef
        have hb : bDef = tmTagBound body := by simp [bDef, hdef]
        exact tmIndsLtMono (hb ▸ Nat.le_max_right bTy bDef) (tmIndsLtSelfBound body)
      · intro body hdef c hc
        exact (Nat.not_lt_zero (rank c) (Nat.lt_of_lt_of_le (hr id body (.inr hdef) c hc) hle)).elim
    | succ n ih =>
      intro id hle
      have hList : ∀ (cs : List Nat), (∀ c, c ∈ cs → rank c ≤ n) →
          ∃ t, ∀ c, c ∈ cs → ConstDepsInTag sig t c := by
        intro cs; induction cs with
        | nil => intro _; exact ⟨0, fun _ h => nomatch h⟩
        | cons c rest ihc =>
          intro hcs
          obtain ⟨t1, ht1⟩ := ih c (hcs c List.mem_cons_self)
          obtain ⟨t2, ht2⟩ := ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
          refine ⟨max t1 t2, fun x hx => ?_⟩
          cases hx with
          | head => exact constDepsInTagMono (Nat.le_max_left _ _) ht1
          | tail _ hm => exact constDepsInTagMono (Nat.le_max_right _ _) (ht2 x hm)
      have hOpt : ∀ (ot : Option DTm), (∀ t, ot = some t → ∀ c, tmMentionsConst c t = true → rank c < rank id) →
          ∃ b, ∀ t, ot = some t → tmIndsLt b t = true ∧ ∀ c, tmMentionsConst c t = true → ConstDepsInTag sig b c := by
        intro ot hot
        cases ot with
        | none => exact ⟨0, fun _ h => nomatch h⟩
        | some t =>
          let mentioned := (tmConstList t).filter (fun c => tmMentionsConst c t)
          have hMen : ∀ c, c ∈ mentioned → rank c ≤ n := by
            intro c hc
            have hm : tmMentionsConst c t = true := (List.mem_filter.mp hc).2
            exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hot t rfl c hm) hle)
          obtain ⟨tC, htC⟩ := hList mentioned hMen
          refine ⟨max (tmTagBound t) tC, fun t' ht' => ?_⟩
          cases Option.some.inj ht'
          refine ⟨tmIndsLtMono (Nat.le_max_left _ _) (tmIndsLtSelfBound t), fun c hc => ?_⟩
          have hcMem : c ∈ mentioned := List.mem_filter.mpr ⟨tmMentionsConstInList c hc, hc⟩
          exact constDepsInTagMono (Nat.le_max_right _ _) (htC c hcMem)
      obtain ⟨b1, hb1⟩ := hOpt (sig.tyOf id) (fun t ht => hr id t (.inl ht))
      obtain ⟨b2, hb2⟩ := hOpt (sig.defOf id) (fun t ht => hr id t (.inr ht))
      refine ⟨max b1 b2, .mk id ?_ ?_ ?_ ?_⟩
      · intro ty hty
        exact tmIndsLtMono (Nat.le_max_left _ _) (hb1 ty hty).1
      · intro ty hty c hc
        exact constDepsInTagMono (Nat.le_max_left _ _) ((hb1 ty hty).2 c hc)
      · intro body hdef
        exact tmIndsLtMono (Nat.le_max_right _ _) (hb2 body hdef).1
      · intro body hdef c hc
        exact constDepsInTagMono (Nat.le_max_right _ _) ((hb2 body hdef).2 c hc)
  exact fun id => hBound (rank id) id (Nat.le_refl _)

/-- Restrict a signature to constants satisfying `ConstDepsInTag sig tag id`. -/
noncomputable def sigAtTag (sig : DSig) (tag : Nat) : DSig where
  arity := sig.arity
  tyOf := fun id => if ConstDepsInTag sig tag id then sig.tyOf id else none
  defOf := fun id => if ConstDepsInTag sig tag id then sig.defOf id else none
  isHidden := sig.isHidden
  wallOf := sig.wallOf

/-- Restrict a signature to constants with `ConstDepsInTag sig tag id` and `rank id < rBound`. -/
noncomputable def sigBelowTagRank (sig : DSig) (tag : Nat) (rank : Nat → Nat) (rBound : Nat) : DSig where
  arity := sig.arity
  tyOf := fun id => if ConstDepsInTag sig tag id ∧ rank id < rBound then sig.tyOf id else none
  defOf := fun id => if ConstDepsInTag sig tag id ∧ rank id < rBound then sig.defOf id else none
  isHidden := sig.isHidden
  wallOf := sig.wallOf

/-- All declared universe levels of `d : IndDesc` stay `≤ bound` under raw parameter valuation `val`. -/
def IndDescLevelsOk (val : Nat → Nat) (bound : Nat) (d : IndDesc) : Prop :=
  evalLevel val d.resultLvl ≤ bound ∧
  telLevelsLeVal val bound d.params ∧
  telLevelsLeVal val bound d.indices ∧
  ∀ c, c ∈ d.ctors → ∀ f, f ∈ c.fields → descFieldLevelsLeVal val bound f

private theorem indInstLevelsOkToDesc {val : Nat → Nat} {bound : Nat} {d : IndDesc}
    {lvls : List XingLevel} (h : IndInstLevelsOk val bound d lvls) :
    IndDescLevelsOk (fun p => evalLevel val (levelAt lvls p)) bound d :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Telescope well-typedness in `DHasTypeVal` over `(env₀, sig₀)` under `WallMask.li`. -/
def TelTypedVal (val : Nat → Nat) (bound : Nat) (env₀ : DescIndEnv) (sig₀ : DSig) :
    List DCtxEntry → List (DTm × XingLevel) → Prop
  | _, [] => True
  | Γ, (ty, l) :: rest =>
      DHasTypeVal val bound env₀ sig₀ WallMask.li Γ ty (.sort l) ∧
      TelTypedVal val bound env₀ sig₀ (.bind ty :: Γ) rest

/-- Return-index list typing against the inductive's index telescope `idxs` in context `Γ`
    (with `extra` binders above `numParams` parameter variables). -/
def RetIndicesTypedVal (val : Nat → Nat) (bound : Nat) (env₀ : DescIndEnv) (sig₀ : DSig)
    (numParams extra : Nat) (Γ : List DCtxEntry) :
    List (DTm × XingLevel) → List DTm → List DTm → Prop
  | [], [], _ => True
  | (idxTy, _) :: restIdx, r :: restR, prevR =>
      DHasTypeVal val bound env₀ sig₀ WallMask.li Γ r
        (substArgs 0 (paramVars numParams extra ++ prevR) idxTy) ∧
      RetIndicesTypedVal val bound env₀ sig₀ numParams extra Γ restIdx restR (prevR ++ [r])
  | _, _, _ => False

/-- Constructor field well-typedness in `DHasTypeVal` over `(env₀, sig₀)` under `WallMask.li`. -/
def CtorFieldsTypedVal (val : Nat → Nat) (bound : Nat) (env₀ : DescIndEnv) (sig₀ : DSig)
    (numParams : Nat) (indices : List (DTm × XingLevel)) :
    Nat → List DCtxEntry → List DescField → Prop
  | _, _, [] => True
  | extra, Γ, .plain ty l :: rest =>
      DHasTypeVal val bound env₀ sig₀ WallMask.li Γ ty (.sort l) ∧
      CtorFieldsTypedVal val bound env₀ sig₀ numParams indices (extra + 1) (.bind ty :: Γ) rest
  | extra, Γ, .recField binders retIndices :: rest =>
      TelTypedVal val bound env₀ sig₀ Γ binders ∧
      RetIndicesTypedVal val bound env₀ sig₀ numParams (extra + binders.length)
        (telCtx binders Γ) indices retIndices [] ∧
      CtorFieldsTypedVal val bound env₀ sig₀ numParams indices (extra + 1) (.bind (.sort .zero) :: Γ) rest

/-- Semantic-stratified typing of an inductive declaration `d` in `(env₀, sig₀)`. -/
def IndDescTypedVal (bound : Nat) (env₀ : DescIndEnv) (sig₀ : DSig) (d : IndDesc) : Prop :=
  ∀ val, IndDescLevelsOk val bound d →
    TelTypedVal val bound env₀ sig₀ [] d.params ∧
    TelTypedVal val bound env₀ sig₀ (telCtx d.params []) d.indices ∧
    ∀ c, c ∈ d.ctors →
      CtorFieldsTypedVal val bound env₀ sig₀ d.params.length d.indices 0 (telCtx d.params []) c.fields ∧
      RetIndicesTypedVal val bound env₀ sig₀ d.params.length c.fields.length
        (plainFieldsCtx c.fields (telCtx d.params [])) d.indices c.retIndices []

/-- Well-formedness of a pure-wall (`WallMask.li`), universe-bounded (`Sort 0..bound`)
    descriptive inductive environment `env` relative to signature `sig`.
    Note: strictly stronger than `DescEnvWf` via `noRecRef` (forbidding later constructor fields or
    return indices from referencing an earlier `recField`), transitive constant-dependency
    stratification (`indConstDeps`), `envWallLi` (retained as part of the fragment specification),
    and bounded declaration typing (`indTypedVal`) against restricted environments/signatures
    (`envBelow`, `sigAtTag`) at every valuation passing `IndDescLevelsOk`. -/
structure PureLiEnvWf (bound : Nat) (env : DescIndEnv) (sig : DSig) : Prop where
  envWf : DescEnvWf env
  envTypesWf : DescEnvTypesWf env sig
  envWallLi : DescEnvWallLi env sig
  noRecRef : ∀ tag d, env tag = some d → indNoRecRef d = true
  indConstDeps : ∀ tag d, env tag = some d →
    ∀ cid, indDescMentionsConst cid d = true → ConstDepsInTag sig tag cid
  indTypedVal : ∀ tag d, env tag = some d →
    IndDescTypedVal bound (envBelow tag env) (sigAtTag sig tag) d

/-- Well-formedness of a pure-wall (`WallMask.li`), universe-bounded (`Sort 0..bound`)
    global signature `sig` (supporting BOTH transparent `isHidden = false` and checked opaque
    `isHidden = true` definitions). Enforces `DescSigWf` (including `noAxiomLi`, which forbids
    pure-wall axioms), `DescSigDefsWf`, globally pure `wallLi`, declaration-rank ordering, and
    bounded body typing (`declTyped`) against smaller ranks at every valuation passing
    `TmInstOk` (checking all nested inductive, recursor, and constant instantiations so that
    polymorphic constants such as `cast.{u}` are accepted for all `u` whose instantiated body
    stays within `Sort 0..bound`). -/
structure PureLiSigWf (bound : Nat) (env : DescIndEnv) (sig : DSig) : Prop where
  sigWf : DescSigWf env sig
  sigDefsWf : DescSigDefsWf env sig
  wallLi : ∀ id, sig.wallOf id = WallMask.li
  declTyped : ∃ rank : Nat → Nat,
    (∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
      ∀ c, tmMentionsConst c t = true → rank c < rank id) ∧
    (∀ tag id ty body,
      ConstDepsInTag sig tag id →
      sig.tyOf id = some ty → sig.defOf id = some body →
      ∀ val, (∀ p, p < sig.arity id → val p ≤ bound) →
        TmInstOk (envBelow tag env) (sigBelowTagRank sig tag rank (rank id)) val bound ty →
        TmInstOk (envBelow tag env) (sigBelowTagRank sig tag rank (rank id)) val bound body →
        DHasTypeVal val bound (envBelow tag env) (sigBelowTagRank sig tag rank (rank id))
          WallMask.li [] body ty)

/-- Canonical declaration-rank function extracted from `PureLiSigWf`. -/
noncomputable def sigRankOf {bound : Nat} {env : DescIndEnv} {sig : DSig}
    (hSig : PureLiSigWf bound env sig) : Nat → Nat :=
  Classical.choose hSig.declTyped

private theorem sigRankLtOf {bound : Nat} {env : DescIndEnv} {sig : DSig}
    (hSig : PureLiSigWf bound env sig) :
    ∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
      ∀ c, tmMentionsConst c t = true → sigRankOf hSig c < sigRankOf hSig id :=
  (Classical.choose_spec hSig.declTyped).1

private theorem sigConstTypedOf {bound : Nat} {env : DescIndEnv} {sig : DSig}
    (hSig : PureLiSigWf bound env sig) :
    ∀ tag id ty body,
      ConstDepsInTag sig tag id →
      sig.tyOf id = some ty → sig.defOf id = some body →
      ∀ val, (∀ p, p < sig.arity id → val p ≤ bound) →
        TmInstOk (envBelow tag env) (sigBelowTagRank sig tag (sigRankOf hSig) (sigRankOf hSig id)) val bound ty →
        TmInstOk (envBelow tag env) (sigBelowTagRank sig tag (sigRankOf hSig) (sigRankOf hSig id)) val bound body →
        DHasTypeVal val bound (envBelow tag env) (sigBelowTagRank sig tag (sigRankOf hSig) (sigRankOf hSig id))
          WallMask.li [] body ty :=
  (Classical.choose_spec hSig.declTyped).2

/-! ### Agreement, Subsingleton Inversion, and `zBuildRecIhs` Bridge Helpers -/

private theorem tablesAgreeOfIndsConsts {T₁ T₂ : SemTables} {tagBound : Nat} {P : Nat → Prop}
    (hInd : ∀ t, t < tagBound →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid) :
    ∀ {tm : DTm}, tmIndsLt tagBound tm = true →
      (∀ cid, tmMentionsConst cid tm = true → P cid) →
      TablesAgreeOnTm T₁ T₂ tm
  | .var _, _, _ => trivial
  | .sort _, _, _ => trivial
  | .const id _, _, hC => fun ls => congrFun (hConst id (hC id (natEqBoolRefl id))) ls
  | .ind tag _, hI, _ => fun ls => congrFun (hInd tag (natBltTrueLt hI)).2.1 ls
  | .pi A B, hI, hC =>
      let ⟨hI1, hI2⟩ := boolAndTrue hI
      ⟨tablesAgreeOfIndsConsts hInd hConst hI1 (fun cid hc => hC cid (by change (tmMentionsConst cid A || tmMentionsConst cid B) = true; rw [hc]; rfl)),
       tablesAgreeOfIndsConsts hInd hConst hI2 (fun cid hc => hC cid (by change (tmMentionsConst cid A || tmMentionsConst cid B) = true; rw [hc, Bool.or_true]))⟩
  | .lam A b, hI, hC =>
      let ⟨hI1, hI2⟩ := boolAndTrue hI
      ⟨tablesAgreeOfIndsConsts hInd hConst hI1 (fun cid hc => hC cid (by change (tmMentionsConst cid A || tmMentionsConst cid b) = true; rw [hc]; rfl)),
       tablesAgreeOfIndsConsts hInd hConst hI2 (fun cid hc => hC cid (by change (tmMentionsConst cid A || tmMentionsConst cid b) = true; rw [hc, Bool.or_true]))⟩
  | .app f a, hI, hC =>
      let ⟨hI1, hI2⟩ := boolAndTrue hI
      ⟨tablesAgreeOfIndsConsts hInd hConst hI1 (fun cid hc => hC cid (by change (tmMentionsConst cid f || tmMentionsConst cid a) = true; rw [hc]; rfl)),
       tablesAgreeOfIndsConsts hInd hConst hI2 (fun cid hc => hC cid (by change (tmMentionsConst cid f || tmMentionsConst cid a) = true; rw [hc, Bool.or_true]))⟩
  | .letBind ty v b, hI, hC =>
      let ⟨hI12, hI3⟩ := boolAndTrue hI
      let ⟨hI1, hI2⟩ := boolAndTrue hI12
      ⟨tablesAgreeOfIndsConsts hInd hConst hI1 (fun cid hc => hC cid (by change ((tmMentionsConst cid ty || tmMentionsConst cid v) || tmMentionsConst cid b) = true; rw [hc]; rfl)),
       tablesAgreeOfIndsConsts hInd hConst hI2 (fun cid hc => hC cid (by change ((tmMentionsConst cid ty || tmMentionsConst cid v) || tmMentionsConst cid b) = true; rw [hc, Bool.or_true]; rfl)),
       tablesAgreeOfIndsConsts hInd hConst hI3 (fun cid hc => hC cid (by change ((tmMentionsConst cid ty || tmMentionsConst cid v) || tmMentionsConst cid b) = true; rw [hc, Bool.or_true]))⟩
  | .fix ty b, hI, hC =>
      let ⟨hI1, hI2⟩ := boolAndTrue hI
      ⟨tablesAgreeOfIndsConsts hInd hConst hI1 (fun cid hc => hC cid (by change (tmMentionsConst cid ty || tmMentionsConst cid b) = true; rw [hc]; rfl)),
       tablesAgreeOfIndsConsts hInd hConst hI2 (fun cid hc => hC cid (by change (tmMentionsConst cid ty || tmMentionsConst cid b) = true; rw [hc, Bool.or_true]))⟩
  | .ctor tag ci _, hI, _ => fun ls => congrFun (congrFun (hInd tag (natBltTrueLt hI)).2.2.1 ci) ls
  | .recTm tag _, hI, _ => fun ls => congrFun (hInd tag (natBltTrueLt hI)).2.2.2 ls

private theorem telAgreeSem {T₁ T₂ : SemTables} {tagBound univBound : Nat} {P : Nat → Prop}
    (hInd : ∀ t, t < tagBound →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (val : Nat → Nat) :
    ∀ {depth : Nat} {ts : List (DTm × XingLevel)},
      telWfBool tagBound univBound depth ts = true →
      (∀ cid, telMentionsConst cid ts = true → P cid) →
      ∀ (f : List ZFCSet.{5} → List ZFCSet.{5}),
        (ts.map Prod.fst).map (fun ty acc => semTm T₁ val (f acc) ty) =
        (ts.map Prod.fst).map (fun ty acc => semTm T₂ val (f acc) ty)
  | _, [], _, _, _ => rfl
  | depth, (ty, _) :: rest, hwf, hC, f => by
    have ⟨h1, hrest⟩ := boolAndTrue hwf
    have ⟨h12, _⟩ := boolAndTrue h1
    have ⟨h123, _⟩ := boolAndTrue h12
    have ⟨_, hIndLt⟩ := boolAndTrue h123
    refine congr2 List.cons ?_
      (telAgreeSem hInd hConst val hrest
        (fun cid hc => hC cid (by change (tmMentionsConst cid ty || telMentionsConst cid rest) = true; rw [hc, Bool.or_true])) f)
    funext acc
    exact semTmAgree val (f acc) (tablesAgreeOfIndsConsts hInd hConst hIndLt
      (fun cid hc => hC cid (by change (tmMentionsConst cid ty || telMentionsConst cid rest) = true; rw [hc]; rfl)))

private theorem tmListAgreeSem {T₁ T₂ : SemTables} {tagBound : Nat} {P : Nat → Prop}
    (hInd : ∀ t, t < tagBound →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (val : Nat → Nat) (ρ : List ZFCSet.{5}) :
    ∀ {ts : List DTm}, tmListIndsLt tagBound ts = true →
      (∀ cid, tmListMentionsConst cid ts = true → P cid) →
      ts.map (semTm T₁ val ρ) = ts.map (semTm T₂ val ρ)
  | [], _, _ => rfl
  | t :: ts, hI, hC => by
    have ⟨h1, h2⟩ := boolAndTrue hI
    exact congr2 List.cons
      (semTmAgree val ρ (tablesAgreeOfIndsConsts hInd hConst h1
        (fun cid hc => hC cid (by change (tmMentionsConst cid t || tmListMentionsConst cid ts) = true; rw [hc]; rfl))))
      (tmListAgreeSem hInd hConst val ρ h2
        (fun cid hc => hC cid (by change (tmMentionsConst cid t || tmListMentionsConst cid ts) = true; rw [hc, Bool.or_true])))

private theorem descFieldsAgreeShapes {T₁ T₂ : SemTables} {tagBound univBound numIndices : Nat} {P : Nat → Prop}
    (hInd : ∀ t, t < tagBound →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (val₀ : Nat → Nat) (pvals : List ZFCSet.{5}) :
    ∀ {depth : Nat} (pre fs : List DescField),
      descFieldsWfBool tagBound univBound numIndices depth fs = true →
      (∀ cid, descFieldsMentionsConst cid fs = true → P cid) →
      descFieldsToShapes T₁ val₀ pvals pre fs = descFieldsToShapes T₂ val₀ pvals pre fs
  | _, _, [], _, _ => rfl
  | depth, pre, .plain ty lvl :: rest, hwf, hC => by
    have ⟨hf, hrest⟩ := boolAndTrue hwf
    have ⟨h1, _⟩ := boolAndTrue hf
    have ⟨h12, _⟩ := boolAndTrue h1
    have ⟨_, hIndLt⟩ := boolAndTrue h12
    have hHead : descFieldToShape T₁ val₀ pvals pre (.plain ty lvl) =
        descFieldToShape T₂ val₀ pvals pre (.plain ty lvl) := by
      unfold descFieldToShape; dsimp only
      congr 1; funext pv
      exact semTmAgree val₀ _ (tablesAgreeOfIndsConsts hInd hConst hIndLt
        (fun cid hc => hC cid (by change (tmMentionsConst cid ty || descFieldsMentionsConst cid rest) = true; rw [hc]; rfl)))
    exact congr2 List.cons hHead (descFieldsAgreeShapes hInd hConst val₀ pvals (pre ++ [.plain ty lvl]) rest hrest
      (fun cid hc => hC cid (by change (tmMentionsConst cid ty || descFieldsMentionsConst cid rest) = true; rw [hc, Bool.or_true])))
  | depth, pre, .recField binders retIndices :: rest, hwf, hC => by
    have ⟨hf, hrest⟩ := boolAndTrue hwf
    have ⟨h1234, _⟩ := boolAndTrue hf
    have ⟨h123, hRetInd⟩ := boolAndTrue h1234
    have ⟨h12, _⟩ := boolAndTrue h123
    have ⟨hBindWf, _⟩ := boolAndTrue h12
    have hHead : descFieldToShape T₁ val₀ pvals pre (.recField binders retIndices) =
        descFieldToShape T₂ val₀ pvals pre (.recField binders retIndices) := by
      unfold descFieldToShape; dsimp only
      refine congr2 FieldShape.recField ?_ ?_
      · have aux : ∀ (d : Nat) (bs : List (DTm × XingLevel)),
            telWfBool tagBound univBound d bs = true →
            (∀ cid, telMentionsConst cid bs = true → P cid) →
            (bs.map Prod.fst).map (fun bTy (plainVals bvals : List ZFCSet.{5}) =>
              semTm T₁ val₀ (bvals.reverse ++ (padPlainVals pre plainVals).reverse ++ pvals.reverse) bTy) =
            (bs.map Prod.fst).map (fun bTy (plainVals bvals : List ZFCSet.{5}) =>
              semTm T₂ val₀ (bvals.reverse ++ (padPlainVals pre plainVals).reverse ++ pvals.reverse) bTy) := by
          intro d bs; induction bs generalizing d with
          | nil => intro _ _; rfl
          | cons b bs ihb =>
            intro hbw hbc
            have ⟨hb1, hbr⟩ := boolAndTrue hbw
            have ⟨hb12, _⟩ := boolAndTrue hb1
            have ⟨hb123, _⟩ := boolAndTrue hb12
            have ⟨_, hbInd⟩ := boolAndTrue hb123
            refine congr2 List.cons ?_ (ihb (d + 1) hbr
              (fun cid hc => hbc cid (by change (tmMentionsConst cid b.1 || telMentionsConst cid bs) = true; rw [hc, Bool.or_true])))
            funext pv bv
            exact semTmAgree val₀ _ (tablesAgreeOfIndsConsts hInd hConst hbInd
              (fun cid hc => hbc cid (by change (tmMentionsConst cid b.1 || telMentionsConst cid bs) = true; rw [hc]; rfl)))
        exact aux depth binders hBindWf (fun cid hc => hC cid (by
          change ((telMentionsConst cid binders || tmListMentionsConst cid retIndices) || descFieldsMentionsConst cid rest) = true
          rw [hc]; rfl))
      · funext pv bv
        exact congrArg zTuple (tmListAgreeSem hInd hConst val₀ _ hRetInd (fun cid hc => hC cid (by
          change ((telMentionsConst cid binders || tmListMentionsConst cid retIndices) || descFieldsMentionsConst cid rest) = true
          rw [hc, Bool.or_true]; rfl)))
    exact congr2 List.cons hHead (descFieldsAgreeShapes hInd hConst val₀ pvals (pre ++ [.recField binders retIndices]) rest hrest
      (fun cid hc => hC cid (by
        change ((telMentionsConst cid binders || tmListMentionsConst cid retIndices) || descFieldsMentionsConst cid rest) = true
        rw [hc, Bool.or_true])))

private theorem indDescAgreeAll {T₁ T₂ : SemTables} {tag : Nat} {d : IndDesc} {P : Nat → Prop}
    (hwf : IndDescWf tag d)
    (hInd : ∀ t, t < tag →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (hMent : ∀ cid, indDescMentionsConst cid d = true → P cid)
    (lvlVals : List Nat) :
    semParamTel T₁ lvlVals d = semParamTel T₂ lvlVals d ∧
    (∀ pvals, semIdxTel T₁ lvlVals d pvals = semIdxTel T₂ lvlVals d pvals) ∧
    (∀ pvals c, c ∈ d.ctors → ctorDescToShape T₁ lvlVals pvals c = ctorDescToShape T₂ lvlVals pvals c) ∧
    (∀ pvals, indDescToShape T₁ lvlVals pvals d = indDescToShape T₂ lvlVals pvals d) := by
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have hP : semParamTel T₁ lvlVals d = semParamTel T₂ lvlVals d :=
    telAgreeSem hInd hConst val₀ hwf.paramsWf
      (fun cid hc => hMent cid (by unfold indDescMentionsConst; rw [hc]; rfl)) List.reverse
  have hI : ∀ pvals, semIdxTel T₁ lvlVals d pvals = semIdxTel T₂ lvlVals d pvals := fun pvals =>
    telAgreeSem hInd hConst val₀ hwf.indicesWf
      (fun cid hc => hMent cid (by unfold indDescMentionsConst; rw [hc, Bool.or_true]; rfl)) (fun acc => acc.reverse ++ pvals.reverse)
  have hCtors : ∀ (cs : List CtorDesc),
      ctorsDescWfBool tag d.univParams d.params.length d.indices.length cs = true →
      (∀ cid, ctorsDescMentionsConst cid cs = true → P cid) →
      ∀ pvals c, c ∈ cs → ctorDescToShape T₁ lvlVals pvals c = ctorDescToShape T₂ lvlVals pvals c := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ hm; cases hm
    | cons c₀ rest ihc =>
      intro hcwf hcment pvals c hm
      have ⟨hc0wf, hrestwf⟩ := boolAndTrue hcwf
      cases hm with
      | head =>
        have ⟨h1234, _⟩ := boolAndTrue hc0wf
        have ⟨h123, hRetInd⟩ := boolAndTrue h1234
        have ⟨h12, _⟩ := boolAndTrue h123
        have ⟨hFieldsWf, _⟩ := boolAndTrue h12
        unfold ctorDescToShape; dsimp only
        congr 1
        · exact descFieldsAgreeShapes hInd hConst val₀ pvals [] c₀.fields hFieldsWf
            (fun cid hc => hcment cid (by
              change ((descFieldsMentionsConst cid c₀.fields || tmListMentionsConst cid c₀.retIndices) || ctorsDescMentionsConst cid rest) = true
              rw [hc]; rfl))
        · funext pv
          exact congrArg zTuple (tmListAgreeSem hInd hConst val₀ _ hRetInd
            (fun cid hc => hcment cid (by
              change ((descFieldsMentionsConst cid c₀.fields || tmListMentionsConst cid c₀.retIndices) || ctorsDescMentionsConst cid rest) = true
              rw [hc, Bool.or_true]; rfl)))
      | tail _ hmr =>
        exact ihc hrestwf
          (fun cid hc => hcment cid (by change (ctorDescMentionsConst cid c₀ || ctorsDescMentionsConst cid rest) = true; rw [hc, Bool.or_true]))
          pvals c hmr
  have hC : ∀ pvals c, c ∈ d.ctors → ctorDescToShape T₁ lvlVals pvals c = ctorDescToShape T₂ lvlVals pvals c :=
    hCtors d.ctors hwf.ctorsWf (fun cid hc => hMent cid (by unfold indDescMentionsConst; rw [hc, Bool.or_true]))
  have hS : ∀ pvals, indDescToShape T₁ lvlVals pvals d = indDescToShape T₂ lvlVals pvals d := fun pvals => by
    unfold indDescToShape
    congr 1
    have aux : ∀ cs : List CtorDesc, (∀ c, c ∈ cs → ctorDescToShape T₁ lvlVals pvals c = ctorDescToShape T₂ lvlVals pvals c) →
        cs.map (ctorDescToShape T₁ lvlVals pvals) = cs.map (ctorDescToShape T₂ lvlVals pvals) := by
      intro cs h; induction cs with
      | nil => rfl
      | cons c cs ih =>
        exact congr2 List.cons (h c List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    exact aux d.ctors (hC pvals)
  exact ⟨hP, hI, hC, hS⟩

/-- Every element of `zTypeIndFamilyAt` is a tagged tuple, hence never `zStar`. -/
private theorem zStarNotMemTypeIndFamilyAt (l : Nat) (hl : 1 ≤ l ∧ l ≤ 5) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (idx : ZFCSet.{5}) :
    zStar ∉ zTypeIndFamilyAt l hl S hS idx := by
  match l, hl, hS with
  | 1, _, hS =>
    intro hMem
    obtain ⟨w, hw⟩ := zMemTypeIndFamily.mp hMem
    cases w with | mk c _ _ => exact zTag_ne_zStar c.val _ hw.symm
  | 2, _, hS =>
    intro hMem
    obtain ⟨w, hw⟩ := zMemTypeIndFamily.mp hMem
    cases w with | mk c _ _ => exact zTag_ne_zStar c.val _ hw.symm
  | 3, _, hS =>
    intro hMem
    obtain ⟨w, hw⟩ := zMemTypeIndFamily.mp hMem
    cases w with | mk c _ _ => exact zTag_ne_zStar c.val _ hw.symm
  | 4, _, hS =>
    intro hMem
    obtain ⟨w, hw⟩ := zMemTypeIndFamily.mp hMem
    cases w with | mk c _ _ => exact zTag_ne_zStar c.val _ hw.symm
  | 5, _, hS =>
    intro hMem
    obtain ⟨w, hw⟩ := zMemTypeIndFamily.mp hMem
    cases w with | mk c _ _ => exact zTag_ne_zStar c.val _ hw.symm
  | 0, hl, _ => exact (Nat.not_succ_le_zero 0 hl.1).elim
  | k + 6, hl, _ =>
      exact (Nat.not_succ_le_zero k
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl.2)))))).elim

/-- Private inversion lemma for single-constructor all-`Prop`-field inductives: whenever
    `PropIndPred S idx` holds, every `recField` binder telescope along `zStar` plain values is
    non-empty and uninhabited. -/
private theorem propSubsingletonRecEmpty (S : IndShape) (c : CtorShape)
    (hOne : S.ctors = [c]) (hPlainProp : CtorPlainProp c)
    {idx : ZFCSet.{5}} (hPred : PropIndPred S idx) :
    ∀ (k : Nat) (bs : List (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}))
      (tgt : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}),
      uGetOpt c.fields k = some (FieldShape.recField bs tgt) →
      bs ≠ [] ∧ ¬ ∃ bvals, ValidTel
        (bs.map (fun B xs => B (List.replicate (countPlainFields (uTake k c.fields)) zStar) xs)) bvals := by
  let Q : ZFCSet.{5} → Prop := fun _ =>
    ∀ (k : Nat) (bs : List (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}))
      (tgt : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}),
      uGetOpt c.fields k = some (FieldShape.recField bs tgt) →
      bs ≠ [] ∧ ¬ ∃ bvals, ValidTel
        (bs.map (fun B xs => B (List.replicate (countPlainFields (uTake k c.fields)) zStar) xs)) bvals
  suffices hQ : Q idx from hQ
  refine hPred Q ?_
  intro c' hc' pvals hsat
  rw [hOne, List.mem_singleton] at hc'
  subst c'
  have hStep : ∀ (pre fs : List FieldShape) (pvOut : List ZFCSet.{5}),
      pre ++ fs = c.fields →
      FieldsPlainProp fs (List.replicate (countPlainFields pre) zStar) →
      PropFieldsSat Q fs (List.replicate (countPlainFields pre) zStar) pvOut →
      ∀ (j : Nat) (bs : List (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}))
        (tgt : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}),
        uGetOpt fs j = some (FieldShape.recField bs tgt) →
        bs ≠ [] ∧ ¬ ∃ bvals, ValidTel
          (bs.map (fun B xs => B (List.replicate (countPlainFields (uTake (pre.length + j) c.fields)) zStar) xs)) bvals := by
    intro pre fs
    induction fs generalizing pre with
    | nil => intro _ _ _ _ _ _ _ h; cases h
    | cons f rest ih =>
      intro pvOut hEq hPP hS j bs tgt hget
      cases f with
      | plain dom =>
        obtain ⟨a, ha, hrestS⟩ := hS
        have haStar : a = zStar := zMemPropUEqStar hPP.1 ha
        subst haStar
        have hPlain1 : countPlainFields (pre ++ [FieldShape.plain dom]) = countPlainFields pre + 1 := by
          have aux : ∀ xs ys, countPlainFields (xs ++ ys) = countPlainFields xs + countPlainFields ys := by
            intro xs ys; induction xs with
            | nil => simp [countPlainFields]
            | cons x xs ihx => cases x <;> simp [countPlainFields, ihx]; omega
          rw [aux]; rfl
        have hRep : List.replicate (countPlainFields pre) zStar ++ [zStar] =
            List.replicate (countPlainFields (pre ++ [FieldShape.plain dom])) zStar := by
          rw [hPlain1, listReplicateAdd]; rfl
        cases j with
        | zero => cases hget
        | succ j' =>
          have h1 := ih (pre ++ [FieldShape.plain dom]) pvOut (by simpa [List.append_assoc] using hEq)
            (hRep ▸ hPP.2 zStar ha) (hRep ▸ hrestS) j' bs tgt hget
          have hIdx : (pre ++ [FieldShape.plain dom]).length + j' = pre.length + (j' + 1) := by simp; omega
          rw [hIdx] at h1
          exact h1
      | recField binders targetIdx =>
        obtain ⟨hrec, hrestS⟩ := hS
        cases j with
        | zero =>
          cases Option.some.inj hget
          have htake : uTake (pre.length + 0) c.fields = pre := by
            rw [Nat.add_zero, ← hEq]; exact uTakeAppendLeft pre _
          have hgetC : uGetOpt c.fields pre.length = some (FieldShape.recField bs tgt) := by
            rw [← hEq]; exact uGetOptAppendLen pre _
          rw [htake]
          refine ⟨?_, ?_⟩
          · intro hNil
            have hValid0 : ValidTel (bs.map (fun B xs => B (List.replicate (countPlainFields pre) zStar) xs)) [] := by
              rw [hNil]; trivial
            have hQ0 := hrec [] hValid0
            exact (hQ0 pre.length bs tgt hgetC).1 hNil
          · intro ⟨bvals, hbv⟩
            have hQ0 := hrec bvals hbv
            have hNo := (hQ0 pre.length bs tgt hgetC).2
            rw [← hEq, uTakeAppendLeft] at hNo
            exact hNo ⟨bvals, hbv⟩
        | succ j' =>
          have hPlain1 : countPlainFields (pre ++ [FieldShape.recField binders targetIdx]) = countPlainFields pre := by
            have aux : ∀ xs ys, countPlainFields (xs ++ ys) = countPlainFields xs + countPlainFields ys := by
              intro xs ys; induction xs with
              | nil => simp [countPlainFields]
              | cons x xs ihx => cases x <;> simp [countPlainFields, ihx]; omega
            rw [aux]; simp [countPlainFields]
          have h1 := ih (pre ++ [FieldShape.recField binders targetIdx]) pvOut (by simpa [List.append_assoc] using hEq)
            (hPlain1.symm ▸ hPP) (hPlain1.symm ▸ hrestS) j' bs tgt hget
          have hIdx : (pre ++ [FieldShape.recField binders targetIdx]).length + j' = pre.length + (j' + 1) := by simp; omega
          rw [hIdx] at h1
          exact h1
  intro k bs tgt hget
  simpa [countPlainFields] using hStep [] c.fields pvals rfl hPlainProp hsat k bs tgt hget

/-- Helper: relate `zBuildRecIhs` (used by `zTypeIndRecAt_iota`) to `semBuildIhs` (used by `semSoundEq.iota`). -/
private theorem zBuildRecIhsEqSemBuildIhs (T : SemTables) (lvlVals : List Nat)
    (c : CtorDesc) (pvals fieldVals : List ZFCSet.{5})
    (recPrefix : ZFCSet.{5}) (recFn : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (hLen : fieldVals.length = c.fields.length)
    (hNoRec : ctorFieldsNoRecRef [] c.fields = true)
    (hRecApply : ∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
      listGetOpt c.fields j = some (.recField bs ri) →
      ∀ bvals,
        ValidTel ((bs.map Prod.fst).map (fun bTy acc =>
          semTm T (fun p => lvlVals.getD p 0)
            (acc.reverse ++ (padPlainVals (listTake j c.fields)
              (extractPlainDescVals (listTake j c.fields) (uTake j fieldVals))).reverse ++ pvals.reverse) bTy)) bvals →
        let rIdxs := ri.map (semTm T (fun p => lvlVals.getD p 0)
          (bvals.reverse ++ (padPlainVals (listTake j c.fields)
            (extractPlainDescVals (listTake j c.fields) (uTake j fieldVals))).reverse ++ pvals.reverse))
        recFn (zTuple rIdxs) (zAppTel (fieldVals.getD j zEmpty) bvals) =
          zAppTel recPrefix (rIdxs ++ [zAppTel (fieldVals.getD j zEmpty) bvals])) :
    zBuildRecIhs recFn (ctorDescToShape T lvlVals pvals c).fields [] fieldVals =
    semBuildIhs T (fun p => lvlVals.getD p 0) recPrefix pvals fieldVals 0 c.fields := by
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have aux : ∀ (pre fs : List DescField),
      pre ++ fs = c.fields →
      ctorFieldsNoRecRef pre fs = true →
      zBuildRecIhs recFn (descFieldsToShapes T val₀ pvals pre fs)
        (extractPlainDescVals pre (uTake pre.length fieldVals)) (fieldVals.drop pre.length) =
      semBuildIhs T val₀ recPrefix pvals fieldVals pre.length fs := by
    intro pre fs
    induction fs generalizing pre with
    | nil =>
      intro hEq _
      have hpreEq : pre = c.fields := by simpa using hEq
      rw [hpreEq, ← hLen, List.drop_length]; rfl
    | cons f rest ih =>
      intro hEq hNR
      have hpreLt : pre.length < fieldVals.length := by
        rw [hLen, ← hEq, List.length_append, List.length_cons]; omega
      have hdropCons := uDropCons zEmpty fieldVals pre.length hpreLt
      have htakeSucc := uTakeSucc zEmpty fieldVals pre.length hpreLt
      have htakeLen : (uTake pre.length fieldVals).length = pre.length :=
        uTakeLenLe pre.length fieldVals (Nat.le_of_lt hpreLt)
      rw [hdropCons]
      cases f with
      | plain ty lvl =>
        have ⟨_, hNRrest⟩ := boolAndTrue hNR
        unfold descFieldsToShapes descFieldToShape zBuildRecIhs semBuildIhs
        have hPlain1 : extractPlainDescVals (pre ++ [DescField.plain ty lvl]) (uTake (pre.length + 1) fieldVals) =
            extractPlainDescVals pre (uTake pre.length fieldVals) ++ [fieldVals.getD pre.length zEmpty] := by
          rw [htakeSucc, extractPlainDescValsAppend pre [DescField.plain ty lvl] _ _ htakeLen]; rfl
        have hstep := ih (pre ++ [DescField.plain ty lvl]) (by simpa [List.append_assoc] using hEq) hNRrest
        have hlen1 : (pre ++ [DescField.plain ty lvl]).length = pre.length + 1 := by simp
        rw [hlen1, hPlain1] at hstep
        exact hstep
      | recField binders retIndices =>
        have ⟨h12, hNRrest⟩ := boolAndTrue hNR
        have ⟨hBindNR, hRetNR⟩ := boolAndTrue h12
        unfold descFieldsToShapes descFieldToShape zBuildRecIhs semBuildIhs
        have hTail : zBuildRecIhs recFn (descFieldsToShapes T val₀ pvals (pre ++ [DescField.recField binders retIndices]) rest)
            (extractPlainDescVals pre (uTake pre.length fieldVals)) (fieldVals.drop (pre.length + 1)) =
            semBuildIhs T val₀ recPrefix pvals fieldVals (pre.length + 1) rest := by
          have hPlain1 : extractPlainDescVals (pre ++ [DescField.recField binders retIndices]) (uTake (pre.length + 1) fieldVals) =
              extractPlainDescVals pre (uTake pre.length fieldVals) := by
            rw [htakeSucc, extractPlainDescValsAppend pre [DescField.recField binders retIndices] _ _ htakeLen]
            simp only [extractPlainDescVals, List.append_nil]
          have hstep := ih (pre ++ [DescField.recField binders retIndices]) (by simpa [List.append_assoc] using hEq) hNRrest
          have hlen1 : (pre ++ [DescField.recField binders retIndices]).length = pre.length + 1 := by simp
          rw [hlen1, hPlain1] at hstep
          exact hstep
        refine congr2 List.cons ?_ hTail
        simp only [List.map_map]
        refine zLamTelAuxCongr _ _ [] (by simp) ?_ ?_
        · intro i B₁ B₂ hB₁ hB₂ bPre hbPreLen _
          have hiLt : i < binders.length := by have h := uGetOptLtLen hB₁; simpa using h
          obtain ⟨b, hb⟩ := listGetOptOfLt binders i hiLt
          have hbu : uGetOpt binders i = some b := (uGetOptEqListGetOpt binders i).trans hb
          have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ binders i b hbu))
          have hB2Eq := Option.some.inj (hB₂.symm.trans (uGetOptMap _ binders i b hbu))
          rw [hB1Eq, hB2Eq, List.nil_append]
          have hnr := telNoRecFieldRefGet pre 0 binders hBindNR i b hb
          rw [Nat.zero_add, ← hbPreLen] at hnr
          simp only [Function.comp_apply, List.append_assoc]
          have hEq := semTmNoRecRef T val₀ pre (uTake pre.length fieldVals) bPre pvals.reverse b.1 htakeLen hnr
          simpa [List.append_assoc] using hEq
        · intro bvals hbvals
          have hbLen : bvals.length = binders.length := by
            have h := validTelLen hbvals; simpa using h
          have hgetC : listGetOpt c.fields pre.length = some (.recField binders retIndices) := by
            rw [← hEq]; exact listGetOptAppendLen pre (.recField binders retIndices :: rest)
          have htakeC : listTake pre.length c.fields = pre := by
            rw [← hEq]; exact listTakeAppendLeft pre _
          have hApp := hRecApply pre.length binders retIndices hgetC bvals (by
            rw [htakeC]
            simpa [List.map_map] using hbvals)
          rw [htakeC] at hApp
          have hIdxsEq : retIndices.map (semTm T val₀ (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre (uTake pre.length fieldVals))).reverse ++ pvals.reverse)) =
              retIndices.map (semTm T val₀ (bvals.reverse ++ ((uTake pre.length fieldVals).reverse ++ pvals.reverse))) := by
            have hAux : ∀ ts : List DTm,
                (∀ t, t ∈ ts → tmNoRecFieldRef pre binders.length t = true) →
                ts.map (semTm T val₀ (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre (uTake pre.length fieldVals))).reverse ++ pvals.reverse)) =
                ts.map (semTm T val₀ (bvals.reverse ++ ((uTake pre.length fieldVals).reverse ++ pvals.reverse))) := by
              intro ts hts; induction ts with
              | nil => rfl
              | cons t ts ihts =>
                refine congr2 List.cons ?_ (ihts (fun x hx => hts x (List.mem_cons_of_mem _ hx)))
                have hnr := hts t List.mem_cons_self
                rw [← hbLen] at hnr
                rw [← List.append_assoc]
                exact semTmNoRecRef T val₀ pre (uTake pre.length fieldVals) bvals pvals.reverse t htakeLen hnr
            exact hAux retIndices (tmListNoRecFieldRefGet pre binders.length retIndices hRetNR)
          exact hApp.trans (by rw [hIdxsEq])
  simpa [ctorDescToShape, extractPlainDescVals, uTake, List.drop_zero] using aux [] c.fields rfl hNoRec

/-! ### Semantic Context Satisfaction Helpers for `IndDescTypedVal` -/

private theorem semCtxSatRetIndices {env₀ : DescIndEnv} {sig₀ : DSig} {T : SemTables}
    (hM : SemModelOk T env₀ sig₀) {val : Nat → Nat} {tag : Nat} {d : IndDesc} {extra : Nat}
    {Γ : List DCtxEntry} {ρ extraVals pvals : List ZFCSet.{5}}
    (hρ : ρ = extraVals ++ pvals.reverse)
    (hExtra : extraVals.length = extra)
    (hpLen : pvals.length = d.params.length)
    (hsat : SemCtxSat T val Γ ρ) :
    ∀ (preIdx restIdx : List (DTm × XingLevel)) (prevR restR : List DTm),
      preIdx ++ restIdx = d.indices →
      prevR.length = preIdx.length →
      telWfBool tag d.univParams d.params.length d.indices = true →
      RetIndicesTypedVal val 5 env₀ sig₀ d.params.length extra Γ restIdx restR prevR →
      ValidTelAux ((restIdx.map Prod.fst).map (fun ty (acc : List ZFCSet.{5}) =>
        semTm T val (acc.reverse ++ pvals.reverse) ty)) (prevR.map (semTm T val ρ)) (restR.map (semTm T val ρ)) := by
  intro preIdx restIdx
  induction restIdx generalizing preIdx with
  | nil =>
    intro prevR restR _ _ _ hret
    cases restR with
    | nil => trivial
    | cons _ _ => exact hret.elim
  | cons idx restIdx ih =>
    intro prevR restR hEq hprevLen hIdxWf hret
    cases restR with
    | nil => exact hret.elim
    | cons r restR =>
      have hMem := semTypedMem (semSoundTy hM hret.1 ρ hsat)
      have hSub := semTmSubstArgs T val (paramVars d.params.length extra ++ prevR) [] ρ idx.1
      simp only [List.length_nil, List.nil_append] at hSub
      rw [hSub, List.map_append] at hMem
      have hpVars : (paramVars d.params.length extra).map (semTm T val ρ) = pvals := by
        have h := semTmParamVars T val extraVals pvals []
        rw [hExtra, hpLen, List.append_nil, ← hρ] at h
        exact h
      rw [hpVars, List.reverse_append] at hMem
      have hgetI : listGetOpt d.indices preIdx.length = some idx := by
        rw [← hEq]; exact listGetOptAppendLen preIdx (idx :: restIdx)
      have hclIdx : isClosedAt (d.params.length + preIdx.length) idx.1 = true :=
        telWfBoolGet tag d.univParams d.params.length d.indices hIdxWf preIdx.length idx hgetI
      have hlenRev : ((prevR.map (semTm T val ρ)).reverse ++ pvals.reverse).length = d.params.length + preIdx.length := by
        simp [hprevLen, hpLen, Nat.add_comm]
      rw [semTmClosed T val idx.1 _ ρ (hlenRev ▸ hclIdx)] at hMem
      refine ⟨hMem, ?_⟩
      have hstep := ih (preIdx ++ [idx]) (prevR ++ [r]) restR (by simpa [List.append_assoc] using hEq)
        (by simp [hprevLen]) hIdxWf hret.2
      simpa [List.map_append] using hstep

private theorem telSmallOfTyped {env₀ : DescIndEnv} {sig₀ : DSig} {T : SemTables}
    (hM : SemModelOk T env₀ sig₀) {val : Nat → Nat} {resL : Nat} :
    ∀ (ts : List (DTm × XingLevel)) (Γ : List DCtxEntry) (acc base : List ZFCSet.{5}),
      SemCtxSat T val Γ (acc.reverse ++ base) →
      TelTypedVal val 5 env₀ sig₀ Γ ts →
      (∀ entry, entry ∈ ts → evalLevel val entry.2 ≤ resL) →
      TelSmallAux (zU resL) ((ts.map Prod.fst).map (fun ty (a : List ZFCSet.{5}) => semTm T val (a.reverse ++ base) ty)) acc
  | [], _, _, _, _, _, _ => trivial
  | (ty, l) :: rest, Γ, acc, base, hsat, ⟨hty, hrest⟩, hle => by
    have hMem : semTm T val (acc.reverse ++ base) ty ∈ zU resL :=
      zU_cumul (hle (ty, l) List.mem_cons_self) (semTypedMem (semSoundTy hM hty (acc.reverse ++ base) hsat))
    refine ⟨hMem, fun a ha => ?_⟩
    have hsat1 : SemCtxSat T val (.bind ty :: Γ) ((acc ++ [a]).reverse ++ base) := by
      rw [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
      exact ⟨ha, hsat⟩
    exact telSmallOfTyped hM rest (.bind ty :: Γ) (acc ++ [a]) base hsat1 hrest
      (fun e he => hle e (List.mem_cons_of_mem _ he))

private theorem fieldsSmallOfTyped {env₀ : DescIndEnv} {sig₀ : DSig} {T : SemTables}
    (hM : SemModelOk T env₀ sig₀) {val : Nat → Nat} {d : IndDesc}
    {pvals : List ZFCSet.{5}}
    (hresPos : 1 ≤ evalLevel val d.resultLvl) :
    ∀ (pre fs : List DescField) (plainVals : List ZFCSet.{5}),
      plainVals.length = countPlainDescFields pre →
      SemCtxSat T val (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre plainVals).reverse ++ pvals.reverse) →
      CtorFieldsTypedVal val 5 env₀ sig₀ d.params.length d.indices pre.length (plainFieldsCtx pre (telCtx d.params [])) fs →
      (∀ f, f ∈ fs → levelLeq (descFieldLvl d.resultLvl f) d.resultLvl) →
      FieldsSmall (zU (evalLevel val d.resultLvl)) (descFieldsToShapes T val pvals pre fs) plainVals := by
  intro pre fs
  induction fs generalizing pre with
  | nil => intro _ _ _ _ _; trivial
  | cons f rest ih =>
    intro plainVals hpvLen hsat htyped hLeq
    cases f with
    | plain ty lvl =>
      have hTyMem : semTm T val ((padPlainVals pre plainVals).reverse ++ pvals.reverse) ty ∈ zU (evalLevel val lvl) :=
        semTypedMem (semSoundTy hM htyped.1 _ hsat)
      have hLvlLe : evalLevel val lvl ≤ evalLevel val d.resultLvl :=
        hLeq (DescField.plain ty lvl) List.mem_cons_self val
      refine ⟨zU_cumul hLvlLe hTyMem, fun a ha => ?_⟩
      have hsat1 : SemCtxSat T val (plainFieldsCtx (pre ++ [.plain ty lvl]) (telCtx d.params []))
          ((padPlainVals (pre ++ [.plain ty lvl]) (plainVals ++ [a])).reverse ++ pvals.reverse) := by
        have hCtx : plainFieldsCtx (pre ++ [.plain ty lvl]) (telCtx d.params []) =
            .bind ty :: plainFieldsCtx pre (telCtx d.params []) := by
          have aux : ∀ xs Γ, plainFieldsCtx (xs ++ [.plain ty lvl]) Γ = .bind ty :: plainFieldsCtx xs Γ := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons x xs ihx => intro Γ; cases x <;> exact ihx _
          exact aux pre _
        rw [hCtx, padPlainValsAppendPlain pre plainVals hpvLen ty lvl a,
            List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
        exact ⟨ha, hsat⟩
      have hLen1 : (plainVals ++ [a]).length = countPlainDescFields (pre ++ [.plain ty lvl]) := by
        have aux : ∀ xs, countPlainDescFields (xs ++ [.plain ty lvl]) = countPlainDescFields xs + 1 := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ihx => cases x <;> simp [countPlainDescFields, ihx]
        rw [aux]; simp [hpvLen]
      have htyped1 : CtorFieldsTypedVal val 5 env₀ sig₀ d.params.length d.indices
          (pre ++ [DescField.plain ty lvl]).length (plainFieldsCtx (pre ++ [DescField.plain ty lvl]) (telCtx d.params [])) rest := by
        have hCtx : plainFieldsCtx (pre ++ [.plain ty lvl]) (telCtx d.params []) =
            .bind ty :: plainFieldsCtx pre (telCtx d.params []) := by
          have aux : ∀ xs Γ, plainFieldsCtx (xs ++ [.plain ty lvl]) Γ = .bind ty :: plainFieldsCtx xs Γ := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons x xs ihx => intro Γ; cases x <;> exact ihx _
          exact aux pre _
        simpa [hCtx] using htyped.2
      exact ih (pre ++ [.plain ty lvl]) (plainVals ++ [a]) hLen1 hsat1 htyped1
        (fun x hx => hLeq x (List.mem_cons_of_mem _ hx))
    | recField binders retIndices =>
      have hFLe : evalLevel val ((binders.map Prod.snd).foldr .imax d.resultLvl) ≤ evalLevel val d.resultLvl :=
        hLeq (DescField.recField binders retIndices) List.mem_cons_self val
      have hBindLe : ∀ entry, entry ∈ binders → evalLevel val entry.2 ≤ evalLevel val d.resultLvl := by
        intro entry hentry
        have ⟨_, hAll⟩ := evalLevelFoldrImaxPos val d.resultLvl hresPos (binders.map Prod.snd)
        exact Nat.le_trans (hAll entry.2 (List.mem_map_of_mem hentry)) hFLe
      have hTelSmall : TelSmall (zU (evalLevel val d.resultLvl))
          ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
            semTm T val (acc.reverse ++ ((padPlainVals pre plainVals).reverse ++ pvals.reverse)) bTy)) :=
        telSmallOfTyped hM binders (plainFieldsCtx pre (telCtx d.params [])) []
          ((padPlainVals pre plainVals).reverse ++ pvals.reverse) hsat htyped.1 hBindLe
      refine ⟨by simpa [List.map_map, List.append_assoc] using hTelSmall, ?_⟩
      have hCtx : plainFieldsCtx (pre ++ [.recField binders retIndices]) (telCtx d.params []) =
          .bind (.sort .zero) :: plainFieldsCtx pre (telCtx d.params []) := by
        have aux : ∀ xs Γ, plainFieldsCtx (xs ++ [.recField binders retIndices]) Γ = .bind (.sort .zero) :: plainFieldsCtx xs Γ := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons x xs ihx => intro Γ; cases x <;> exact ihx _
        exact aux pre _
      have hsat1 : SemCtxSat T val (plainFieldsCtx (pre ++ [.recField binders retIndices]) (telCtx d.params []))
          ((padPlainVals (pre ++ [.recField binders retIndices]) plainVals).reverse ++ pvals.reverse) := by
        rw [hCtx, padPlainValsAppendRec pre plainVals hpvLen binders retIndices,
            List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
        exact ⟨zEmpty_mem_zPropU, hsat⟩
      have hLen1 : plainVals.length = countPlainDescFields (pre ++ [.recField binders retIndices]) := by
        have aux : ∀ xs, countPlainDescFields (xs ++ [.recField binders retIndices]) = countPlainDescFields xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ihx => cases x <;> simp [countPlainDescFields, ihx]
        rw [aux]; exact hpvLen
      have htyped1 : CtorFieldsTypedVal val 5 env₀ sig₀ d.params.length d.indices
          (pre ++ [DescField.recField binders retIndices]).length
          (plainFieldsCtx (pre ++ [DescField.recField binders retIndices]) (telCtx d.params [])) rest := by
        simpa [hCtx] using htyped.2.2
      exact ih (pre ++ [.recField binders retIndices]) plainVals hLen1 hsat1 htyped1
        (fun x hx => hLeq x (List.mem_cons_of_mem _ hx))

private theorem fieldsPlainPropOfTyped {env₀ : DescIndEnv} {sig₀ : DSig} {T : SemTables}
    (hM : SemModelOk T env₀ sig₀) {val : Nat → Nat} {d : IndDesc}
    {pvals : List ZFCSet.{5}} :
    ∀ (pre fs : List DescField) (plainVals : List ZFCSet.{5}),
      plainVals.length = countPlainDescFields pre →
      SemCtxSat T val (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre plainVals).reverse ++ pvals.reverse) →
      CtorFieldsTypedVal val 5 env₀ sig₀ d.params.length d.indices pre.length (plainFieldsCtx pre (telCtx d.params [])) fs →
      (∀ f, f ∈ fs → levelIsAlwaysZero (descFieldLvl d.resultLvl f)) →
      FieldsPlainProp (descFieldsToShapes T val pvals pre fs) plainVals := by
  intro pre fs
  induction fs generalizing pre with
  | nil => intro _ _ _ _ _; trivial
  | cons f rest ih =>
    intro plainVals hpvLen hsat htyped hZero
    cases f with
    | plain ty lvl =>
      have hTyMem : semTm T val ((padPlainVals pre plainVals).reverse ++ pvals.reverse) ty ∈ zU (evalLevel val lvl) :=
        semTypedMem (semSoundTy hM htyped.1 _ hsat)
      have hl0 : evalLevel val lvl = 0 := hZero (.plain ty lvl) List.mem_cons_self val
      refine ⟨by rw [hl0] at hTyMem; exact hTyMem, fun a ha => ?_⟩
      have hCtx : plainFieldsCtx (pre ++ [.plain ty lvl]) (telCtx d.params []) =
          .bind ty :: plainFieldsCtx pre (telCtx d.params []) := by
        have aux : ∀ xs Γ, plainFieldsCtx (xs ++ [.plain ty lvl]) Γ = .bind ty :: plainFieldsCtx xs Γ := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons x xs ihx => intro Γ; cases x <;> exact ihx _
        exact aux pre _
      have hsat1 : SemCtxSat T val (plainFieldsCtx (pre ++ [.plain ty lvl]) (telCtx d.params []))
          ((padPlainVals (pre ++ [.plain ty lvl]) (plainVals ++ [a])).reverse ++ pvals.reverse) := by
        rw [hCtx, padPlainValsAppendPlain pre plainVals hpvLen ty lvl a,
            List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
        exact ⟨ha, hsat⟩
      have hLen1 : (plainVals ++ [a]).length = countPlainDescFields (pre ++ [.plain ty lvl]) := by
        have aux : ∀ xs, countPlainDescFields (xs ++ [.plain ty lvl]) = countPlainDescFields xs + 1 := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ihx => cases x <;> simp [countPlainDescFields, ihx]
        rw [aux]; simp [hpvLen]
      exact ih (pre ++ [.plain ty lvl]) (plainVals ++ [a]) hLen1 hsat1 (by simpa [hCtx] using htyped.2)
        (fun x hx => hZero x (List.mem_cons_of_mem _ hx))
    | recField binders retIndices =>
      have hCtx : plainFieldsCtx (pre ++ [.recField binders retIndices]) (telCtx d.params []) =
          .bind (.sort .zero) :: plainFieldsCtx pre (telCtx d.params []) := by
        have aux : ∀ xs Γ, plainFieldsCtx (xs ++ [.recField binders retIndices]) Γ = .bind (.sort .zero) :: plainFieldsCtx xs Γ := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons x xs ihx => intro Γ; cases x <;> exact ihx _
        exact aux pre _
      have hsat1 : SemCtxSat T val (plainFieldsCtx (pre ++ [.recField binders retIndices]) (telCtx d.params []))
          ((padPlainVals (pre ++ [.recField binders retIndices]) plainVals).reverse ++ pvals.reverse) := by
        rw [hCtx, padPlainValsAppendRec pre plainVals hpvLen binders retIndices,
            List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
        exact ⟨zEmpty_mem_zPropU, hsat⟩
      have hLen1 : plainVals.length = countPlainDescFields (pre ++ [.recField binders retIndices]) := by
        have aux : ∀ xs, countPlainDescFields (xs ++ [.recField binders retIndices]) = countPlainDescFields xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ihx => cases x <;> simp [countPlainDescFields, ihx]
        rw [aux]; exact hpvLen
      exact ih (pre ++ [.recField binders retIndices]) plainVals hLen1 hsat1 (by simpa [hCtx] using htyped.2.2)
        (fun x hx => hZero x (List.mem_cons_of_mem _ hx))

/-! ### Nested Stratified Model Construction (`constTables`, `indTables`, `fullTables`) -/

/-- Intermediate table for `indStep`: defines `indFam`, `indVal`, and `ctorVal` at `tag` for `d`. -/
noncomputable def indStepMid (prevT : SemTables) (tag : Nat) (d : IndDesc) : SemTables :=
  let famTag : List Nat → List ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5} :=
    fun lvlVals pvals idxTuple =>
      let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
      let resL := evalLevel val₀ d.resultLvl
      let S := indDescToShape prevT lvlVals pvals d
      if resL = 0 then
        zPropIndFamily S idxTuple
      else if h : 1 ≤ resL ∧ resL ≤ 5 then
        if hS : IndShapeSmall (zU resL) S then
          zTypeIndFamilyAt resL h S hS idxTuple
        else zEmpty
      else zEmpty
  let indValTag : List Nat → ZFCSet.{5} :=
    fun lvlVals =>
      zLamTel (semParamTel prevT lvlVals d) (fun pvals =>
        zLamTel (semIdxTel prevT lvlVals d pvals) (fun idxs =>
          famTag lvlVals pvals (zTuple idxs)))
  let ctorValTag : Nat → List Nat → ZFCSet.{5} :=
    fun ci lvlVals =>
      let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
      let resL := evalLevel val₀ d.resultLvl
      if resL = 0 then zStar
      else if h : 1 ≤ resL ∧ resL ≤ 5 then
        zLamTel (semParamTel prevT lvlVals d) (fun pvals =>
          let S := indDescToShape prevT lvlVals pvals d
          if hS : IndShapeSmall (zU resL) S then
            if hci : ci < S.ctors.length then
              zTypeIndCtorAt resL h S hS ⟨ci, hci⟩
            else zEmpty
          else zEmpty)
      else zEmpty
  { indFam := fun t => if t = tag then famTag else prevT.indFam t
    indVal := fun t => if t = tag then indValTag else prevT.indVal t
    ctorVal := fun t => if t = tag then ctorValTag else prevT.ctorVal t
    recVal := prevT.recVal
    constVal := prevT.constVal }

/-- Semantic recursor value for inductive `d` at `tag` built over `prevT` and `midT`. -/
noncomputable def indStepRecVal (prevT midT : SemTables) (tag : Nat) (d : IndDesc) :
    List Nat → ZFCSet.{5} :=
  fun recLvlVals =>
    let indLvlVals := recIndLvlVals d recLvlVals
    let motiveLvlVal := recMotiveLvlVal d recLvlVals
    let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
    let resL := evalLevel val₀ d.resultLvl
    if resL = 0 then
      if motiveLvlVal = 0 then zStar
      else
        match d.ctors with
        | [] =>
          zLamTel (semParamTel prevT indLvlVals d) (fun pvals =>
            zLam (semMotiveDom midT indLvlVals motiveLvlVal tag d pvals) (fun _ =>
              zLamTel (semMinorTels midT indLvlVals tag d pvals zEmpty 0 []) (fun _ =>
                zLamTel (semIdxTel prevT indLvlVals d pvals) (fun idxs =>
                  zLam (midT.indFam tag indLvlVals pvals (zTuple idxs)) (fun _ => zEmpty)))))
        | [c] =>
          zLamTel (semParamTel prevT indLvlVals d) (fun pvals =>
            zLam (semMotiveDom midT indLvlVals motiveLvlVal tag d pvals) (fun motiveVal =>
              zLamTel (semMinorTels midT indLvlVals tag d pvals motiveVal 0 [c]) (fun minorVals =>
                zLamTel (semIdxTel prevT indLvlVals d pvals) (fun idxs =>
                  zLam (midT.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
                    zPropSubsingletonRec (ctorDescToShape prevT indLvlVals pvals c)
                      (minorVals.getD 0 zEmpty) (zTuple idxs) maj)))))
        | _ => zEmpty
    else if h : 1 ≤ resL ∧ resL ≤ 5 then
      zLamTel (semParamTel prevT indLvlVals d) (fun pvals =>
        zLam (semMotiveDom midT indLvlVals motiveLvlVal tag d pvals) (fun motiveVal =>
          zLamTel (semMinorTels midT indLvlVals tag d pvals motiveVal 0 d.ctors) (fun minorVals =>
            zLamTel (semIdxTel prevT indLvlVals d pvals) (fun idxs =>
              zLam (midT.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
                let S := indDescToShape prevT indLvlVals pvals d
                if hS : IndShapeSmall (zU resL) S then
                  zTypeIndRecAt resL h S hS (fun ci => minorVals.getD ci.val zEmpty) (zTuple idxs) maj
                else zEmpty)))))
    else zEmpty

/-- One inductive construction step for `tag` over `prevT` (which already interprets
    `envBelow tag env` and `sigAtTag sig tag`). -/
noncomputable def indStep (env : DescIndEnv) (prevT : SemTables) (tag : Nat) : SemTables :=
  match env tag with
  | none => prevT
  | some d =>
    let midT := indStepMid prevT tag d
    { midT with recVal := fun t => if t = tag then indStepRecVal prevT midT tag d else prevT.recVal t }

/-- Construct semantic constant interpretations up to rank `< r` for constants depending only on
    inductive tags `< tagBound`. -/
noncomputable def constTables (sig : DSig) (rank : Nat → Nat)
    (baseT : SemTables) (tagBound : Nat) : Nat → SemTables
  | 0 => baseT
  | r + 1 =>
    let prev := constTables sig rank baseT tagBound r
    { prev with
      constVal := fun cid lvlVals =>
        if ConstDepsInTag sig tagBound cid ∧ rank cid = r then
          match sig.defOf cid with
          | some body => semTm prev (fun p => lvlVals.getD p 0) [] body
          | none => zEmpty
        else prev.constVal cid lvlVals }

/-- Complete constant table over `baseT` for all constants depending only on tags `< tagBound`. -/
noncomputable def allConstsAt (sig : DSig) (rank : Nat → Nat)
    (baseT : SemTables) (tagBound : Nat) : SemTables :=
  { baseT with
    constVal := fun cid => (constTables sig rank baseT tagBound (rank cid + 1)).constVal cid }

/-- Construct inductive tables up to tag `< t` in declaration-tag order, interleaving all
    pure-wall constants whose dependencies lie strictly below each tag. -/
noncomputable def indTables (env : DescIndEnv) (sig : DSig) (rank : Nat → Nat) : Nat → SemTables
  | 0 => emptySemTables
  | t + 1 => indStep env (allConstsAt sig rank (indTables env sig rank t) t) t

/-- Canonical tag bound strictly above all inductive dependencies of constant `cid`. -/
noncomputable def constTagOf {env : DescIndEnv} {sig : DSig} (hSig : PureLiSigWf 5 env sig)
    (cid : Nat) : Nat :=
  Classical.choose (existsConstDepsInTag (sigRankOf hSig) (sigRankLtOf hSig) cid)

private theorem constTagOfSpec {env : DescIndEnv} {sig : DSig} (hSig : PureLiSigWf 5 env sig)
    (cid : Nat) : ConstDepsInTag sig (constTagOf hSig cid) cid :=
  Classical.choose_spec (existsConstDepsInTag (sigRankOf hSig) (sigRankLtOf hSig) cid)

/-- Global semantic interpretation table for a well-formed pure-`WallMask.li` environment and
    signature over `ZFCSet.{5}`. -/
noncomputable def fullTables (env : DescIndEnv) (sig : DSig) (hSig : PureLiSigWf 5 env sig) :
    SemTables where
  indFam := fun tag => (indTables env sig (sigRankOf hSig) (tag + 1)).indFam tag
  indVal := fun tag => (indTables env sig (sigRankOf hSig) (tag + 1)).indVal tag
  ctorVal := fun tag => (indTables env sig (sigRankOf hSig) (tag + 1)).ctorVal tag
  recVal := fun tag => (indTables env sig (sigRankOf hSig) (tag + 1)).recVal tag
  constVal := fun cid =>
    (allConstsAt sig (sigRankOf hSig)
      (indTables env sig (sigRankOf hSig) (constTagOf hSig cid)) (constTagOf hSig cid)).constVal cid

/-! ### Stability Across Ranks and Inductive Tags -/

private theorem constTablesIndEq (sig : DSig) (rank : Nat → Nat)
    (baseT : SemTables) (tagBound : Nat) :
    ∀ r, (constTables sig rank baseT tagBound r).indFam = baseT.indFam ∧
         (constTables sig rank baseT tagBound r).indVal = baseT.indVal ∧
         (constTables sig rank baseT tagBound r).ctorVal = baseT.ctorVal ∧
         (constTables sig rank baseT tagBound r).recVal = baseT.recVal
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | r + 1 => constTablesIndEq sig rank baseT tagBound r

private theorem constTablesPreservesGe (sig : DSig) (rank : Nat → Nat)
    (baseT : SemTables) (tagBound : Nat) :
    ∀ (r cid : Nat), r ≤ rank cid →
      (constTables sig rank baseT tagBound r).constVal cid = baseT.constVal cid
  | 0, _, _ => rfl
  | r + 1, cid, hle => by
    funext lvlVals
    unfold constTables
    dsimp only
    rw [if_neg (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hle) h.2)]
    exact congrFun (constTablesPreservesGe sig rank baseT tagBound r cid (Nat.le_of_succ_le hle)) lvlVals

private theorem constTablesAgreeRank (sig : DSig) (rank : Nat → Nat)
    (baseT : SemTables) (tagBound cid : Nat) :
    ∀ {r₁ r₂ : Nat}, rank cid < r₁ → r₁ ≤ r₂ →
      (constTables sig rank baseT tagBound r₁).constVal cid =
      (constTables sig rank baseT tagBound r₂).constVal cid := by
  intro r₁ r₂ hlt hle
  induction r₂ with
  | zero => exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle)).elim
  | succ r₂ ih =>
    cases Nat.eq_or_lt_of_le hle with
    | inl heq => rw [heq]
    | inr hlt2 =>
      have hle2 : r₁ ≤ r₂ := Nat.le_of_lt_succ hlt2
      have hne : rank cid ≠ r₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hle2)
      rw [ih hle2]
      funext lvlVals
      change (constTables sig rank baseT tagBound r₂).constVal cid lvlVals =
        if ConstDepsInTag sig tagBound cid ∧ rank cid = r₂ then _
        else (constTables sig rank baseT tagBound r₂).constVal cid lvlVals
      rw [if_neg (fun h => hne h.2)]

private theorem constTablesAtRank (sig : DSig) (rank : Nat → Nat)
    (baseT : SemTables) (tagBound cid : Nat) (hDeps : ConstDepsInTag sig tagBound cid)
    (lvlVals : List Nat) :
    (constTables sig rank baseT tagBound (rank cid + 1)).constVal cid lvlVals =
      match sig.defOf cid with
      | some body => semTm (constTables sig rank baseT tagBound (rank cid)) (fun p => lvlVals.getD p 0) [] body
      | none => zEmpty := by
  change (if ConstDepsInTag sig tagBound cid ∧ rank cid = rank cid then
      match sig.defOf cid with
      | some body => semTm (constTables sig rank baseT tagBound (rank cid)) (fun p => lvlVals.getD p 0) [] body
      | none => zEmpty
    else (constTables sig rank baseT tagBound (rank cid)).constVal cid lvlVals) = _
  rw [if_pos ⟨hDeps, rfl⟩]

private theorem constTablesAgreeTag {sig : DSig} {rank : Nat → Nat}
    (hr : ∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
      ∀ c, tmMentionsConst c t = true → rank c < rank id)
    {baseT₁ baseT₂ : SemTables} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂)
    (hBase : ∀ t, t < t₁ →
      baseT₁.indFam t = baseT₂.indFam t ∧ baseT₁.indVal t = baseT₂.indVal t ∧
      baseT₁.ctorVal t = baseT₂.ctorVal t ∧ baseT₁.recVal t = baseT₂.recVal t) :
    ∀ (r cid : Nat), ConstDepsInTag sig t₁ cid → rank cid < r →
      (constTables sig rank baseT₁ t₁ r).constVal cid =
      (constTables sig rank baseT₂ t₂ r).constVal cid := by
  intro r
  induction r with
  | zero => intro _ _ hlt; exact (Nat.not_lt_zero _ hlt).elim
  | succ r ih =>
    intro cid hDeps hlt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inr hltR =>
      rw [← constTablesAgreeRank sig rank baseT₁ t₁ cid hltR (Nat.le_succ r),
          ← constTablesAgreeRank sig rank baseT₂ t₂ cid hltR (Nat.le_succ r)]
      exact ih cid hDeps hltR
    | inl hEq =>
      funext lvlVals
      have hDeps2 : ConstDepsInTag sig t₂ cid := constDepsInTagMono hle hDeps
      have h1 : (constTables sig rank baseT₁ t₁ (r + 1)).constVal cid lvlVals =
          match sig.defOf cid with
          | some body => semTm (constTables sig rank baseT₁ t₁ r) (fun p => lvlVals.getD p 0) [] body
          | none => zEmpty := by
        rw [← hEq]; exact constTablesAtRank sig rank baseT₁ t₁ cid hDeps lvlVals
      have h2 : (constTables sig rank baseT₂ t₂ (r + 1)).constVal cid lvlVals =
          match sig.defOf cid with
          | some body => semTm (constTables sig rank baseT₂ t₂ r) (fun p => lvlVals.getD p 0) [] body
          | none => zEmpty := by
        rw [← hEq]; exact constTablesAtRank sig rank baseT₂ t₂ cid hDeps2 lvlVals
      rw [h1, h2]
      cases hdef : sig.defOf cid with
      | none => rfl
      | some body =>
        cases hDeps with
        | mk _ _ _ hBodyInd hBodyConst =>
          have hIndLt := hBodyInd body hdef
          have hConstDeps := hBodyConst body hdef
          have hInd1 := constTablesIndEq sig rank baseT₁ t₁ r
          have hInd2 := constTablesIndEq sig rank baseT₂ t₂ r
          refine semTmAgree (fun p => lvlVals.getD p 0) []
            (tablesAgreeOfIndsConsts (tagBound := t₁)
              (P := fun c => ConstDepsInTag sig t₁ c ∧ rank c < r) ?_ ?_ hIndLt ?_)
          · intro t ht
            rw [hInd1.1, hInd1.2.1, hInd1.2.2.1, hInd1.2.2.2,
                hInd2.1, hInd2.2.1, hInd2.2.2.1, hInd2.2.2.2]
            exact hBase t ht
          · intro c ⟨hcD, hcR⟩
            exact ih c hcD hcR
          · intro c hcM
            exact ⟨hConstDeps c hcM, hEq ▸ hr cid body (.inr hdef) c hcM⟩

private theorem indStepPreservesNe (env : DescIndEnv) (prevT : SemTables) (tag t : Nat)
    (hne : t ≠ tag) :
    (indStep env prevT tag).indFam t = prevT.indFam t ∧
    (indStep env prevT tag).indVal t = prevT.indVal t ∧
    (indStep env prevT tag).ctorVal t = prevT.ctorVal t ∧
    (indStep env prevT tag).recVal t = prevT.recVal t := by
  unfold indStep
  cases env tag with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some d => simp [indStepMid, hne]

private theorem indStepConstVal (env : DescIndEnv) (prevT : SemTables) (tag : Nat) :
    (indStep env prevT tag).constVal = prevT.constVal := by
  unfold indStep
  cases env tag with
  | none => rfl
  | some _ => rfl

private theorem indTablesAgreeLt (env : DescIndEnv) (sig : DSig) (rank : Nat → Nat) (tag : Nat) :
    ∀ {t₁ t₂ : Nat}, tag < t₁ → t₁ ≤ t₂ →
      (indTables env sig rank t₁).indFam tag = (indTables env sig rank t₂).indFam tag ∧
      (indTables env sig rank t₁).indVal tag = (indTables env sig rank t₂).indVal tag ∧
      (indTables env sig rank t₁).ctorVal tag = (indTables env sig rank t₂).ctorVal tag ∧
      (indTables env sig rank t₁).recVal tag = (indTables env sig rank t₂).recVal tag := by
  intro t₁ t₂ hlt hle
  induction t₂ with
  | zero => exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle)).elim
  | succ t₂ ih =>
    cases Nat.eq_or_lt_of_le hle with
    | inl heq => rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
    | inr hlt2 =>
      have hle2 : t₁ ≤ t₂ := Nat.le_of_lt_succ hlt2
      have hne : tag ≠ t₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hle2)
      have h1 := ih hle2
      have h2 := indStepPreservesNe env (allConstsAt sig rank (indTables env sig rank t₂) t₂) t₂ tag hne
      exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm,
             h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩

private theorem allConstsAtAgreeTag {env : DescIndEnv} {sig : DSig} {rank : Nat → Nat}
    (hr : ∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
      ∀ c, tmMentionsConst c t = true → rank c < rank id)
    {t₁ t₂ cid : Nat} (hle : t₁ ≤ t₂) (hDeps : ConstDepsInTag sig t₁ cid) :
    (allConstsAt sig rank (indTables env sig rank t₁) t₁).constVal cid =
    (allConstsAt sig rank (indTables env sig rank t₂) t₂).constVal cid :=
  constTablesAgreeTag hr hle (fun t ht => indTablesAgreeLt env sig rank t ht hle)
    (rank cid + 1) cid hDeps (Nat.lt_succ_self _)

private theorem constTablesPreservesPrevTagConsts {env : DescIndEnv} {sig : DSig} {rank : Nat → Nat}
    (hr : ∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
      ∀ c, tmMentionsConst c t = true → rank c < rank id)
    (t r cid : Nat) (hDeps : ConstDepsInTag sig t cid) :
    (constTables sig rank (indTables env sig rank (t + 1)) (t + 1) r).constVal cid =
    (indTables env sig rank (t + 1)).constVal cid := by
  by_cases hlt : rank cid < r
  · have hBase : ∀ tag, tag < t →
        (indTables env sig rank t).indFam tag = (indTables env sig rank (t + 1)).indFam tag ∧
        (indTables env sig rank t).indVal tag = (indTables env sig rank (t + 1)).indVal tag ∧
        (indTables env sig rank t).ctorVal tag = (indTables env sig rank (t + 1)).ctorVal tag ∧
        (indTables env sig rank t).recVal tag = (indTables env sig rank (t + 1)).recVal tag :=
      fun tag htag => indTablesAgreeLt env sig rank tag htag (Nat.le_succ t)
    have h1 := constTablesAgreeTag hr (Nat.le_succ t) hBase r cid hDeps hlt
    have h2 := constTablesAgreeRank sig rank (indTables env sig rank t) t cid (Nat.lt_succ_self _) (Nat.succ_le_of_lt hlt)
    have h3 : (indTables env sig rank (t + 1)).constVal cid =
        (allConstsAt sig rank (indTables env sig rank t) t).constVal cid := by
      change (indStep env (allConstsAt sig rank (indTables env sig rank t) t) t).constVal cid = _
      rw [indStepConstVal]
    rw [h3]
    exact h1.symm.trans h2.symm
  · exact constTablesPreservesGe sig rank (indTables env sig rank (t + 1)) (t + 1) r cid (Nat.le_of_not_lt hlt)

private theorem fullTablesAgreeStage {env : DescIndEnv} {sig : DSig}
    (hSig : PureLiSigWf 5 env sig) (t : Nat) :
    (∀ tag, tag < t →
      (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t).indFam tag = (fullTables env sig hSig).indFam tag ∧
      (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t).indVal tag = (fullTables env sig hSig).indVal tag ∧
      (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t).ctorVal tag = (fullTables env sig hSig).ctorVal tag ∧
      (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t).recVal tag = (fullTables env sig hSig).recVal tag) ∧
    (∀ cid, ConstDepsInTag sig t cid →
      (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t).constVal cid = (fullTables env sig hSig).constVal cid) := by
  refine ⟨fun tag htag => ?_, fun cid hDeps => ?_⟩
  · have h := indTablesAgreeLt env sig (sigRankOf hSig) tag (Nat.lt_succ_self tag) (Nat.succ_le_of_lt htag)
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · let t₀ := constTagOf hSig cid
    let M := max t t₀
    have h1 := allConstsAtAgreeTag (env := env) (sigRankLtOf hSig) (Nat.le_max_left t t₀) hDeps
    have h2 := allConstsAtAgreeTag (env := env) (sigRankLtOf hSig) (Nat.le_max_right t t₀) (constTagOfSpec hSig cid)
    exact h1.trans h2.symm

/-! ### Level-Congruence, Extraction, and Inductive Model Transport Helpers -/

private theorem indDescLevelsOkCongrVal {v₁ v₂ : Nat → Nat} (h : ∀ p, v₁ p = v₂ p)
    {bound : Nat} {d : IndDesc} (hok : IndDescLevelsOk v₁ bound d) :
    IndDescLevelsOk v₂ bound d := by
  have htel : ∀ ts, telLevelsLeVal v₁ bound ts → telLevelsLeVal v₂ bound ts := by
    intro ts; induction ts with
    | nil => intro _; trivial
    | cons tl rest ih => intro ⟨h1, h2⟩; exact ⟨evalLevelCongrVal h tl.2 ▸ h1, ih h2⟩
  have hfld : ∀ f, descFieldLevelsLeVal v₁ bound f → descFieldLevelsLeVal v₂ bound f := by
    intro f; cases f with
    | plain _ l => intro h1; dsimp only [descFieldLevelsLeVal] at h1 ⊢; rw [← evalLevelCongrVal h l]; exact h1
    | recField bs _ => exact htel bs
  exact ⟨evalLevelCongrVal h d.resultLvl ▸ hok.1, htel d.params hok.2.1,
         htel d.indices hok.2.2.1, fun c hc f hf => hfld f (hok.2.2.2 c hc f hf)⟩

private theorem levelsLeValGetD {val : Nat → Nat} {bound : Nat} :
    ∀ (ls : List XingLevel), levelsLeVal val bound ls →
      ∀ p, p < ls.length → (ls.map (evalLevel val)).getD p 0 ≤ bound
  | [], _, _, hp => (Nat.not_lt_zero _ hp).elim
  | l :: _, hle, 0, _ => hle l List.mem_cons_self
  | _ :: ls, hle, p + 1, hp =>
    levelsLeValGetD ls (fun x hx => hle x (List.mem_cons_of_mem _ hx)) p (Nat.lt_of_succ_lt_succ hp)

private theorem ctorFieldsTypedGetRec {val : Nat → Nat} {bound : Nat}
    {env₀ : DescIndEnv} {sig₀ : DSig} {numParams : Nat} {indices : List (DTm × XingLevel)} :
    ∀ (pre fs : List DescField) (Γ : List DCtxEntry) (j : Nat)
      (bs : List (DTm × XingLevel)) (ri : List DTm),
      CtorFieldsTypedVal val bound env₀ sig₀ numParams indices pre.length (plainFieldsCtx pre Γ) fs →
      listGetOpt fs j = some (.recField bs ri) →
      RetIndicesTypedVal val bound env₀ sig₀ numParams ((pre ++ listTake j fs).length + bs.length)
        (telCtx bs (plainFieldsCtx (pre ++ listTake j fs) Γ)) indices ri []
  | _, [], _, _, _, _, _, hopt => by cases hopt
  | pre, .plain ty l :: rest, Γ, 0, _, _, _, hopt => by cases hopt
  | pre, .plain ty l :: rest, Γ, j + 1, bs, ri, ⟨_, hrest⟩, hopt => by
    have hstep := ctorFieldsTypedGetRec (pre ++ [.plain ty l]) rest Γ j bs ri
      (by simpa [plainFieldsCtxAppendPlain] using hrest) hopt
    simpa [listTake, List.append_assoc] using hstep
  | pre, .recField binders retIndices :: _, Γ, 0, bs, ri, ⟨_, hret, _⟩, hopt => by
    cases Option.some.inj hopt
    simpa [listTake] using hret
  | pre, .recField binders retIndices :: rest, Γ, j + 1, bs, ri, ⟨_, _, hrest⟩, hopt => by
    have hstep := ctorFieldsTypedGetRec (pre ++ [.recField binders retIndices]) rest Γ j bs ri
      (by simpa [plainFieldsCtxAppendRec] using hrest) hopt
    simpa [listTake, List.append_assoc] using hstep

private theorem propFieldsSatPlainSat {T : SemTables} {val₀ : Nat → Nat} {d : IndDesc}
    {pvals : List ZFCSet.{5}} {Q : ZFCSet.{5} → Prop} :
    ∀ (pre fs : List DescField) (pv pvOut : List ZFCSet.{5}),
      pv.length = countPlainDescFields pre →
      SemCtxSat T val₀ (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre pv).reverse ++ pvals.reverse) →
      PropFieldsSat Q (descFieldsToShapes T val₀ pvals pre fs) pv pvOut →
      pvOut.length = countPlainDescFields (pre ++ fs) ∧
      SemCtxSat T val₀ (plainFieldsCtx (pre ++ fs) (telCtx d.params []))
        ((padPlainVals (pre ++ fs) pvOut).reverse ++ pvals.reverse)
  | pre, [], pv, pvOut, hpvLen, hsat, hEq => by
    subst hEq
    simpa using ⟨hpvLen, hsat⟩
  | pre, .plain ty l :: rest, pv, pvOut, hpvLen, hsat, ⟨a, ha, hrest⟩ => by
    have hLen1 : (pv ++ [a]).length = countPlainDescFields (pre ++ [.plain ty l]) := by
      have aux : ∀ xs, countPlainDescFields (xs ++ [.plain ty l]) = countPlainDescFields xs + 1 := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ihx => cases x <;> simp [countPlainDescFields, ihx]
      rw [aux]; simp [hpvLen]
    have hsat1 : SemCtxSat T val₀ (plainFieldsCtx (pre ++ [.plain ty l]) (telCtx d.params []))
        ((padPlainVals (pre ++ [.plain ty l]) (pv ++ [a])).reverse ++ pvals.reverse) := by
      rw [plainFieldsCtxAppendPlain, padPlainValsAppendPlain pre pv hpvLen ty l a,
          List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
      exact ⟨ha, hsat⟩
    have hstep := propFieldsSatPlainSat (pre ++ [.plain ty l]) rest (pv ++ [a]) pvOut hLen1 hsat1 hrest
    simpa [List.append_assoc] using hstep
  | pre, .recField bs ri :: rest, pv, pvOut, hpvLen, hsat, ⟨_, hrest⟩ => by
    have hLen1 : pv.length = countPlainDescFields (pre ++ [.recField bs ri]) := by
      have aux : ∀ xs, countPlainDescFields (xs ++ [.recField bs ri]) = countPlainDescFields xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ihx => cases x <;> simp [countPlainDescFields, ihx]
      rw [aux]; exact hpvLen
    have hsat1 : SemCtxSat T val₀ (plainFieldsCtx (pre ++ [.recField bs ri]) (telCtx d.params []))
        ((padPlainVals (pre ++ [.recField bs ri]) pv).reverse ++ pvals.reverse) := by
      rw [plainFieldsCtxAppendRec, padPlainValsAppendRec pre pv hpvLen bs ri,
          List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
      exact ⟨zEmpty_mem_zPropU, hsat⟩
    have hstep := propFieldsSatPlainSat (pre ++ [.recField bs ri]) rest pv pvOut hLen1 hsat1 hrest
    simpa [List.append_assoc] using hstep

private theorem propIndPredValidIdx {T : SemTables} {lvlVals : List Nat} {d : IndDesc}
    {pvals : List ZFCSet.{5}} (hpvals : ValidTel (semParamTel T lvlVals d) pvals)
    (hRetValid : IndRetIndicesSemValid T lvlVals d)
    {idx : ZFCSet.{5}} (hPred : PropIndPred (indDescToShape T lvlVals pvals d) idx) :
    ∃ idxs, ValidTel (semIdxTel T lvlVals d pvals) idxs ∧ idx = zTuple idxs := by
  let Q : ZFCSet.{5} → Prop := fun i => ∃ idxs, ValidTel (semIdxTel T lvlVals d pvals) idxs ∧ i = zTuple idxs
  refine hPred Q ?_
  intro cShape hcShape pvOut hsat
  unfold indDescToShape at hcShape
  obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hcShape
  subst hcEq
  have ⟨hLen, hCtxSat⟩ := propFieldsSatPlainSat (T := T) (val₀ := fun p => lvlVals.getD p 0) (d := d)
    [] c.fields [] pvOut rfl (by simpa [plainFieldsCtx, padPlainVals] using semCtxSatParamTel hpvals) hsat
  simp only [List.nil_append] at hLen hCtxSat
  exact ⟨_, (hRetValid pvals hpvals c hcMem).2 pvOut hLen hCtxSat, rfl⟩

private theorem zMinorTypeCongrCtor (fam : ZFCSet.{5} → ZFCSet.{5})
    (motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5})
    (c : CtorShape) {ctor₁ ctor₂ : List ZFCSet.{5} → ZFCSet.{5}}
    (hCtor : ∀ args, CtorArgsValid fam c args → ctor₁ args = ctor₂ args) :
    zMinorType fam motive ctor₁ c = zMinorType fam motive ctor₂ c := by
  unfold zMinorType
  have aux : ∀ (fs : List FieldShape) (pv allA : List ZFCSet.{5})
      (r₁ r₂ : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}),
      (∀ args, CtorFieldsValid fam fs pv args →
        r₁ (pv ++ extractPlainVals fs args) (allA ++ args) =
        r₂ (pv ++ extractPlainVals fs args) (allA ++ args)) →
      zFieldsPi fam fs pv allA r₁ = zFieldsPi fam fs pv allA r₂ := by
    intro fs; induction fs with
    | nil =>
      intro pv allA r₁ r₂ hr
      have h0 := hr [] trivial
      simpa [extractPlainVals] using h0
    | cons f rest ih =>
      intro pv allA r₁ r₂ hr
      cases f with
      | plain dom =>
        apply zPi_congr; intro a ha
        exact ih (pv ++ [a]) (allA ++ [a]) r₁ r₂ (fun args hargs => by
          have h1 := hr (a :: args) ⟨ha, hargs⟩
          simpa [extractPlainVals, List.append_assoc] using h1)
      | recField bs tgt =>
        apply zPi_congr; intro fn hfn
        exact ih pv (allA ++ [fn]) r₁ r₂ (fun args hargs => by
          have h1 := hr (fn :: args) ⟨hfn, hargs⟩
          simpa [extractPlainVals, List.append_assoc] using h1)
  have auxIhs : ∀ (fs : List FieldShape) (pv args : List ZFCSet.{5}) (cod₁ cod₂ : ZFCSet.{5}),
      cod₁ = cod₂ → zIhsPi motive fs pv args cod₁ = zIhsPi motive fs pv args cod₂ := by
    intro _ _ _ _ _ h; rw [h]
  refine aux c.fields [] [] _ _ (fun args hargs => ?_)
  apply auxIhs
  simp only [List.nil_append]
  rw [hCtor args hargs]

private theorem validTelSemMinorTelsGet (T : SemTables) (indLvlVals : List Nat) (tag : Nat)
    (d : IndDesc) (pvals : List ZFCSet.{5}) (motiveVal : ZFCSet.{5}) :
    ∀ (baseIdx : Nat) (cs : List CtorDesc) (minorVals : List ZFCSet.{5}),
      ValidTel (semMinorTels T indLvlVals tag d pvals motiveVal baseIdx cs) minorVals →
      ∀ (k : Nat) (c : CtorDesc), getCtorDesc cs k = some c →
        minorVals.getD k zEmpty ∈ semMinorDom T indLvlVals tag (baseIdx + k) d c pvals motiveVal := by
  intro baseIdx cs
  induction cs generalizing baseIdx with
  | nil => intro _ _ _ _ h; cases h
  | cons c₀ rest ih =>
    intro minorVals hval k c hget
    cases minorVals with
    | nil => exact hval.elim
    | cons m ms =>
      cases k with
      | zero =>
        cases Option.some.inj hget
        simpa [Nat.add_zero] using hval.1
      | succ k' =>
        have hstep := ih (baseIdx + 1) ms (by
          have aux : ∀ (ts : List (List ZFCSet.{5} → ZFCSet.{5})) (acc₁ acc₂ xs : List ZFCSet.{5}),
              (∀ f, f ∈ ts → ∀ a b, f a = f b) → ValidTelAux ts acc₁ xs → ValidTelAux ts acc₂ xs := by
            intro ts; induction ts with
            | nil => intro _ _ xs _ h; cases xs with | nil => exact trivial | cons _ _ => exact h.elim
            | cons f ts iht =>
              intro acc₁ acc₂ xs hconst h
              cases xs with
              | nil => exact h.elim
              | cons x xs =>
                exact ⟨(hconst f List.mem_cons_self acc₁ acc₂) ▸ h.1,
                       iht (acc₁ ++ [x]) (acc₂ ++ [x]) xs (fun g hg => hconst g (List.mem_cons_of_mem _ hg)) h.2⟩
          have hconst : ∀ (ci : Nat) (l : List CtorDesc) f,
              f ∈ semMinorTels T indLvlVals tag d pvals motiveVal ci l → ∀ a b, f a = f b := by
            intro ci l; induction l generalizing ci with
            | nil => intro _ h; cases h
            | cons _ _ ihl =>
              intro f hf; cases hf with
              | head => intro _ _; rfl
              | tail _ hm => exact ihl (ci + 1) f hm
          exact aux _ [m] [] ms (hconst (baseIdx + 1) rest) hval.2) k' c hget
        have hIdx : baseIdx + 1 + k' = baseIdx + (k' + 1) := by omega
        rw [hIdx] at hstep
        exact hstep

private theorem semCtxSatPlainFieldsAgree {T₁ T₂ : SemTables} {tag : Nat} {d : IndDesc} {P : Nat → Prop}
    (hwf : IndDescWf tag d)
    (hInd : ∀ t, t < tag →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (hMent : ∀ cid, indDescMentionsConst cid d = true → P cid)
    (val₀ : Nat → Nat) :
    ∀ {c : CtorDesc}, c ∈ d.ctors →
    ∀ (pre : List DescField) (j : Nat), pre = listTake j c.fields →
    ∀ ρ, SemCtxSat T₁ val₀ (plainFieldsCtx pre (telCtx d.params [])) ρ ↔
         SemCtxSat T₂ val₀ (plainFieldsCtx pre (telCtx d.params [])) ρ := by
  have hTelIff : ∀ (ts : List (DTm × XingLevel)) (depth : Nat),
      telWfBool tag d.univParams depth ts = true →
      (∀ cid, telMentionsConst cid ts = true → P cid) →
      ∀ Γ, (∀ ρ, SemCtxSat T₁ val₀ Γ ρ ↔ SemCtxSat T₂ val₀ Γ ρ) →
      ∀ ρ, SemCtxSat T₁ val₀ (telCtx ts Γ) ρ ↔ SemCtxSat T₂ val₀ (telCtx ts Γ) ρ := by
    intro ts; induction ts with
    | nil => intro _ _ _ _ hΓ ρ; exact hΓ ρ
    | cons tl rest ih =>
      intro depth htw htc Γ hΓ ρ
      have ⟨h1, hrest⟩ := boolAndTrue htw
      have ⟨h12, _⟩ := boolAndTrue h1
      have ⟨h123, _⟩ := boolAndTrue h12
      have ⟨_, hIndLt⟩ := boolAndTrue h123
      refine ih (depth + 1) hrest
        (fun cid hc => htc cid (by change (tmMentionsConst cid tl.1 || telMentionsConst cid rest) = true; rw [hc, Bool.or_true]))
        (.bind tl.1 :: Γ) (fun ρ' => ?_) ρ
      cases ρ' with
      | nil => exact Iff.rfl
      | cons x xs =>
        have hEq := semTmAgree val₀ xs (tablesAgreeOfIndsConsts hInd hConst hIndLt
          (fun cid hc => htc cid (by change (tmMentionsConst cid tl.1 || telMentionsConst cid rest) = true; rw [hc]; rfl)))
        exact and_congr (by rw [hEq]) (hΓ xs)
  have hParamsIff : ∀ ρ, SemCtxSat T₁ val₀ (telCtx d.params []) ρ ↔ SemCtxSat T₂ val₀ (telCtx d.params []) ρ :=
    hTelIff d.params 0 hwf.paramsWf
      (fun cid hc => hMent cid (by unfold indDescMentionsConst; rw [hc]; rfl)) [] (fun ρ => by cases ρ <;> exact Iff.rfl)
  have hFieldsTake : ∀ (fs : List DescField) (depth j : Nat),
      descFieldsWfBool tag d.univParams d.indices.length depth fs = true →
      (∀ cid, descFieldsMentionsConst cid fs = true → P cid) →
      ∀ Γ, (∀ ρ, SemCtxSat T₁ val₀ Γ ρ ↔ SemCtxSat T₂ val₀ Γ ρ) →
      ∀ ρ, SemCtxSat T₁ val₀ (plainFieldsCtx (listTake j fs) Γ) ρ ↔
           SemCtxSat T₂ val₀ (plainFieldsCtx (listTake j fs) Γ) ρ := by
    intro fs; induction fs with
    | nil => intro _ j _ _ _ hΓ ρ; cases j <;> exact hΓ ρ
    | cons f rest ih =>
      intro depth j hfw hfc Γ hΓ ρ
      cases j with
      | zero => exact hΓ ρ
      | succ j' =>
        have ⟨hf1, hrest⟩ := boolAndTrue hfw
        cases f with
        | plain ty _ =>
          have ⟨h1, _⟩ := boolAndTrue hf1
          have ⟨h12, _⟩ := boolAndTrue h1
          have ⟨_, hIndLt⟩ := boolAndTrue h12
          refine ih (depth + 1) j' hrest
            (fun cid hc => hfc cid (by change (tmMentionsConst cid ty || descFieldsMentionsConst cid rest) = true; rw [hc, Bool.or_true]))
            (.bind ty :: Γ) (fun ρ' => ?_) ρ
          cases ρ' with
          | nil => exact Iff.rfl
          | cons x xs =>
            have hEq := semTmAgree val₀ xs (tablesAgreeOfIndsConsts hInd hConst hIndLt
              (fun cid hc => hfc cid (by change (tmMentionsConst cid ty || descFieldsMentionsConst cid rest) = true; rw [hc]; rfl)))
            exact and_congr (by rw [hEq]) (hΓ xs)
        | recField bs ri =>
          refine ih (depth + 1) j' hrest
            (fun cid hc => hfc cid (by change (descFieldMentionsConst cid (.recField bs ri) || descFieldsMentionsConst cid rest) = true; rw [hc, Bool.or_true]))
            (.bind (.sort .zero) :: Γ) (fun ρ' => ?_) ρ
          cases ρ' with
          | nil => exact Iff.rfl
          | cons x xs => exact and_congr Iff.rfl (hΓ xs)
  intro c hcMem pre j hpre ρ
  subst hpre
  have hCtorsMem : ∀ (cs : List CtorDesc),
      ctorsDescWfBool tag d.univParams d.params.length d.indices.length cs = true →
      (∀ cid, ctorsDescMentionsConst cid cs = true → P cid) →
      c ∈ cs →
      descFieldsWfBool tag d.univParams d.indices.length d.params.length c.fields = true ∧
      (∀ cid, descFieldsMentionsConst cid c.fields = true → P cid) := by
    intro cs; induction cs with
    | nil => intro _ _ hm; cases hm
    | cons c₀ rest ihc =>
      intro hcw hcm hm
      have ⟨hc0w, hrestw⟩ := boolAndTrue hcw
      cases hm with
      | head =>
        have ⟨h1234, _⟩ := boolAndTrue hc0w
        have ⟨h123, _⟩ := boolAndTrue h1234
        have ⟨h12, _⟩ := boolAndTrue h123
        exact ⟨(boolAndTrue h12).1, fun cid hc => hcm cid (by
          change ((descFieldsMentionsConst cid c.fields || tmListMentionsConst cid c.retIndices) || ctorsDescMentionsConst cid rest) = true
          rw [hc]; rfl)⟩
      | tail _ hmr =>
        exact ihc hrestw (fun cid hc => hcm cid (by
          change (ctorDescMentionsConst cid c₀ || ctorsDescMentionsConst cid rest) = true; rw [hc, Bool.or_true])) hmr
  have ⟨hfw, hfc⟩ := hCtorsMem d.ctors hwf.ctorsWf
    (fun cid hc => hMent cid (by unfold indDescMentionsConst; rw [hc, Bool.or_true])) hcMem
  exact hFieldsTake c.fields d.params.length j hfw hfc (telCtx d.params []) hParamsIff ρ

private theorem semBuildIhsAgree {T₁ T₂ : SemTables} {tag univBound numIndices : Nat} {P : Nat → Prop}
    (hInd : ∀ t, t < tag →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (val₀ : Nat → Nat) (recPrefix : ZFCSet.{5}) (pvals allArgs : List ZFCSet.{5}) :
    ∀ {depth : Nat} (j : Nat) (fs : List DescField),
      descFieldsWfBool tag univBound numIndices depth fs = true →
      (∀ cid, descFieldsMentionsConst cid fs = true → P cid) →
      semBuildIhs T₁ val₀ recPrefix pvals allArgs j fs =
      semBuildIhs T₂ val₀ recPrefix pvals allArgs j fs
  | _, _, [], _, _ => rfl
  | depth, j, .plain ty l :: rest, hwf, hC => by
    have ⟨_, hrest⟩ := boolAndTrue hwf
    exact semBuildIhsAgree hInd hConst val₀ recPrefix pvals allArgs (j + 1) rest hrest
      (fun cid hc => hC cid (by change (tmMentionsConst cid ty || descFieldsMentionsConst cid rest) = true; rw [hc, Bool.or_true]))
  | depth, j, .recField binders retIndices :: rest, hwf, hC => by
    have ⟨hf, hrest⟩ := boolAndTrue hwf
    have ⟨h1234, _⟩ := boolAndTrue hf
    have ⟨h123, hRetInd⟩ := boolAndTrue h1234
    have ⟨h12, _⟩ := boolAndTrue h123
    have ⟨hBindWf, _⟩ := boolAndTrue h12
    unfold semBuildIhs
    refine congr2 List.cons ?_ (semBuildIhsAgree hInd hConst val₀ recPrefix pvals allArgs (j + 1) rest hrest
      (fun cid hc => hC cid (by change (descFieldMentionsConst cid (.recField binders retIndices) || descFieldsMentionsConst cid rest) = true; rw [hc, Bool.or_true])))
    have hBs : (binders.map Prod.fst).map (fun ty (acc : List ZFCSet.{5}) =>
          semTm T₁ val₀ (acc.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse)) ty) =
        (binders.map Prod.fst).map (fun ty (acc : List ZFCSet.{5}) =>
          semTm T₂ val₀ (acc.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse)) ty) :=
      telAgreeSem hInd hConst val₀ hBindWf
        (fun cid hc => hC cid (by
          change ((telMentionsConst cid binders || tmListMentionsConst cid retIndices) || descFieldsMentionsConst cid rest) = true
          rw [hc]; rfl)) (fun acc => acc.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse))
    have hRet : ∀ bvals : List ZFCSet.{5},
        retIndices.map (semTm T₁ val₀ (bvals.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse))) =
        retIndices.map (semTm T₂ val₀ (bvals.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse))) := fun bvals =>
      tmListAgreeSem hInd hConst val₀ _ hRetInd
        (fun cid hc => hC cid (by
          change ((telMentionsConst cid binders || tmListMentionsConst cid retIndices) || descFieldsMentionsConst cid rest) = true
          rw [hc, Bool.or_true]; rfl))
    rw [hBs]
    apply zLamTel_congr
    intro bvals _
    rw [hRet bvals]

private theorem semMinorTelsAgree {T₁ T₂ : SemTables} {tag : Nat} {d : IndDesc} {P : Nat → Prop}
    (hwf : IndDescWf tag d)
    (hIndLt : ∀ t, t < tag →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hTagFam : T₁.indFam tag = T₂.indFam tag)
    (hTagCtor : T₁.ctorVal tag = T₂.ctorVal tag)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (hMent : ∀ cid, indDescMentionsConst cid d = true → P cid)
    (indLvlVals : List Nat) (pvals : List ZFCSet.{5}) (motiveVal : ZFCSet.{5}) :
    ∀ (ci : Nat) (cs : List CtorDesc), (∀ c, c ∈ cs → c ∈ d.ctors) →
      semMinorTels T₁ indLvlVals tag d pvals motiveVal ci cs =
      semMinorTels T₂ indLvlVals tag d pvals motiveVal ci cs := by
  have ⟨_, _, hCtorS, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent indLvlVals
  intro ci cs
  induction cs generalizing ci with
  | nil => intro _; rfl
  | cons c rest ih =>
    intro hmem
    unfold semMinorTels semMinorDom
    refine congr2 List.cons ?_ (ih (ci + 1) (fun x hx => hmem x (List.mem_cons_of_mem _ hx)))
    funext _
    rw [hTagFam, hTagCtor, hCtorS pvals c (hmem c List.mem_cons_self)]

/-- Single reusable transport lemma: if `T₁` satisfies `SemModelOk` at inductive tag `tag` (with
    `env₁ tag = some d`) and `T₂` agrees with `T₁` on all tags `≤ tag` and all constants mentioned
    by `d`, then all 9 inductive soundness obligations hold for `T₂` at `tag`. -/
private theorem semModelOkIndTransport {T₁ T₂ : SemTables} {env₁ : DescIndEnv} {sig₁ : DSig}
    {tag : Nat} {d : IndDesc} {P : Nat → Prop}
    (hM₁ : SemModelOk T₁ env₁ sig₁)
    (hd₁ : env₁ tag = some d)
    (hInd : ∀ t, t ≤ tag →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t)
    (hConst : ∀ cid, P cid → T₁.constVal cid = T₂.constVal cid)
    (hMent : ∀ cid, indDescMentionsConst cid d = true → P cid) :
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
      IndRetIndicesSemValid T₂ (lvls.map (evalLevel val)) d) ∧
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
      ∀ pvals, ValidTel (semParamTel T₂ (lvls.map (evalLevel val)) d) pvals →
      ∀ idxs, ValidTel (semIdxTel T₂ (lvls.map (evalLevel val)) d pvals) idxs →
        zAppTel (T₂.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
        T₂.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs)) ∧
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
      T₂.indVal tag (lvls.map (evalLevel val)) ∈ semTm T₂ val [] (indArity d lvls)) ∧
    (∀ val ci lvls c, getCtorDesc d.ctors ci = some c →
      lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
      T₂.ctorVal tag ci (lvls.map (evalLevel val)) ∈ semTm T₂ val [] (ctorType tag d c lvls)) ∧
    (∀ val recLvls, recLvls.length = recLevelArity d → RecInstLevelsOk val 5 d recLvls →
      T₂.recVal tag (recLvls.map (evalLevel val)) ∈ semTm T₂ val [] (recType tag d recLvls)) ∧
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
      1 ≤ evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl →
      ∀ pvals idx, zStar ∉ T₂.indFam tag (lvls.map (evalLevel val)) pvals idx) ∧
    (∀ val ci recLvls c, getCtorDesc d.ctors ci = some c →
      recLvls.length = recLevelArity d → RecInstLevelsOk val 5 d recLvls →
      1 ≤ evalLevel (fun p => ((recIndLvls d recLvls).map (evalLevel val)).getD p 0) d.resultLvl →
      let indLvlVals := (recIndLvls d recLvls).map (evalLevel val)
      let recLvlVals := recLvls.map (evalLevel val)
      let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
      ∀ pvals motiveVal minorVals fieldVals,
        ValidTel (semParamTel T₂ indLvlVals d) pvals →
        motiveVal ∈ semMotiveDom T₂ indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals →
        ValidTel (semMinorTels T₂ indLvlVals tag d pvals motiveVal 0 d.ctors) minorVals →
        CtorArgsValid (T₂.indFam tag indLvlVals pvals) (ctorDescToShape T₂ indLvlVals pvals c) fieldVals →
        let retIdxs := c.retIndices.map (semTm T₂ val₀
          ((padPlainVals c.fields (extractPlainDescVals c.fields fieldVals)).reverse ++ pvals.reverse))
        let ctorApp := zAppTel (T₂.ctorVal tag ci indLvlVals) (pvals ++ fieldVals)
        let recPrefix := zAppTel (T₂.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals)
        zAppTel recPrefix (retIdxs ++ [ctorApp]) =
          zAppTel (minorVals.getD ci zEmpty)
            (fieldVals ++ semBuildIhs T₂ val₀ recPrefix pvals fieldVals 0 c.fields)) ∧
    (∀ val ci recLvls c, getCtorDesc d.ctors ci = some c →
      recLvls.length = recLevelArity d → RecInstLevelsOk val 5 d recLvls →
      evalLevel (fun p => ((recIndLvls d recLvls).map (evalLevel val)).getD p 0) d.resultLvl = 0 →
      1 ≤ evalLevel val (recMotiveLvl d recLvls) →
      let indLvlVals := (recIndLvls d recLvls).map (evalLevel val)
      let recLvlVals := recLvls.map (evalLevel val)
      let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
      ∀ pvals motiveVal minorVals idxs maj,
        ValidTel (semParamTel T₂ indLvlVals d) pvals →
        motiveVal ∈ semMotiveDom T₂ indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals →
        ValidTel (semMinorTels T₂ indLvlVals tag d pvals motiveVal 0 d.ctors) minorVals →
        ValidTel (semIdxTel T₂ indLvlVals d pvals) idxs →
        maj ∈ T₂.indFam tag indLvlVals pvals (zTuple idxs) →
        d.ctors = [c] ∧ ci = 0 ∧
        (∀ idx, T₂.indFam tag indLvlVals pvals idx ∈ zPropU) ∧
        CtorPlainProp (ctorDescToShape T₂ indLvlVals pvals c) ∧
        (∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
          listGetOpt c.fields j = some (.recField bs ri) →
          bs ≠ [] ∧
          ¬ ∃ bvals, ValidTel ((bs.map Prod.fst).map (fun bTy acc =>
            semTm T₂ val₀
              (acc.reverse ++ (padPlainVals (listTake j c.fields)
                (List.replicate (countPlainDescFields (listTake j c.fields)) zStar)).reverse ++
                pvals.reverse) bTy)) bvals) ∧
        let recPrefix := zAppTel (T₂.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals)
        zAppTel recPrefix (idxs ++ [maj]) =
          zAppTel (minorVals.getD 0 zEmpty)
            (List.replicate (c.fields.length + Dao.Core.WenSemantics.XingDesc.countRecFields c.fields) zStar)) := by
  have hwf : IndDescWf tag d := hM₁.indWf tag d hd₁
  have hNoRec : indNoRecRef d = true := hM₁.indNoRec tag d hd₁
  have hIndLt : ∀ t, t < tag →
      T₁.indFam t = T₂.indFam t ∧ T₁.indVal t = T₂.indVal t ∧
      T₁.ctorVal t = T₂.ctorVal t ∧ T₁.recVal t = T₂.recVal t :=
    fun t ht => hInd t (Nat.le_of_lt ht)
  have hTag := hInd tag (Nat.le_refl tag)
  have hCtorWf : ∀ c, c ∈ d.ctors →
      ctorDescWfBool tag d.univParams d.params.length d.indices.length c = true ∧
      (∀ cid, ctorDescMentionsConst cid c = true → P cid) := by
    have aux : ∀ cs, ctorsDescWfBool tag d.univParams d.params.length d.indices.length cs = true →
        (∀ cid, ctorsDescMentionsConst cid cs = true → P cid) →
        ∀ c, c ∈ cs →
          ctorDescWfBool tag d.univParams d.params.length d.indices.length c = true ∧
          (∀ cid, ctorDescMentionsConst cid c = true → P cid) := by
      intro cs; induction cs with
      | nil => intro _ _ _ hm; cases hm
      | cons c₀ rest ihc =>
        intro hcw hcm c hm
        have ⟨hc0, hrest⟩ := boolAndTrue hcw
        cases hm with
        | head => exact ⟨hc0, fun cid hc => hcm cid (by change (ctorDescMentionsConst cid c₀ || ctorsDescMentionsConst cid rest) = true; rw [hc]; rfl)⟩
        | tail _ hmr => exact ihc hrest (fun cid hc => hcm cid (by change (ctorDescMentionsConst cid c₀ || ctorsDescMentionsConst cid rest) = true; rw [hc, Bool.or_true])) c hmr
    exact aux d.ctors hwf.ctorsWf (fun cid hc => hMent cid (by unfold indDescMentionsConst; rw [hc, Bool.or_true]))
  have hRetV : ∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
      IndRetIndicesSemValid T₂ (lvls.map (evalLevel val)) d := by
    intro val lvls hlen hok
    have h1 := hM₁.indRetValid val tag lvls d hd₁ hlen hok
    let lvlVals := lvls.map (evalLevel val)
    let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
    have ⟨hP, hI, _, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent lvlVals
    intro pvals hpvals c hcMem
    have hpvals1 : ValidTel (semParamTel T₁ lvlVals d) pvals := hP ▸ hpvals
    have ⟨hCWf, hCMent⟩ := hCtorWf c hcMem
    have ⟨h1234, _⟩ := boolAndTrue hCWf
    have ⟨h123, hRetInd⟩ := boolAndTrue h1234
    have ⟨h12, _⟩ := boolAndTrue h123
    have ⟨hFieldsWf, _⟩ := boolAndTrue h12
    have hFieldsMent : ∀ cid, descFieldsMentionsConst cid c.fields = true → P cid :=
      fun cid hc => hCMent cid (by unfold ctorDescMentionsConst; rw [hc]; rfl)
    have hRetMent : ∀ cid, tmListMentionsConst cid c.retIndices = true → P cid :=
      fun cid hc => hCMent cid (by unfold ctorDescMentionsConst; rw [hc, Bool.or_true])
    have hGetRecMent : ∀ (fs : List DescField) (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
        (∀ cid, descFieldsMentionsConst cid fs = true → P cid) →
        listGetOpt fs j = some (.recField bs ri) →
        (∀ cid, telMentionsConst cid bs = true → P cid) ∧
        (∀ cid, tmListMentionsConst cid ri = true → P cid) := by
      intro fs; induction fs with
      | nil => intro _ _ _ _ h; cases h
      | cons f rest ihf =>
        intro j bs ri hm hopt; cases j with
        | zero =>
          cases Option.some.inj hopt
          exact ⟨fun cid hc => hm cid (by change ((telMentionsConst cid bs || tmListMentionsConst cid ri) || descFieldsMentionsConst cid rest) = true; rw [hc]; rfl),
                 fun cid hc => hm cid (by change ((telMentionsConst cid bs || tmListMentionsConst cid ri) || descFieldsMentionsConst cid rest) = true; rw [hc, Bool.or_true]; rfl)⟩
        | succ j' =>
          exact ihf j' bs ri (fun cid hc => hm cid (by change (descFieldMentionsConst cid f || descFieldsMentionsConst cid rest) = true; rw [hc, Bool.or_true])) hopt
    refine ⟨?_, ?_⟩
    · intro j bs ri hopt pp bv hppLen hppSat hbv
      have hfw := descFieldsWfBoolGet tag d.univParams d.indices.length d.params.length c.fields hFieldsWf j _ hopt
      have ⟨hf1234, _⟩ := boolAndTrue hfw
      have ⟨hf123, hRiInd⟩ := boolAndTrue hf1234
      have ⟨hf12, _⟩ := boolAndTrue hf123
      have ⟨hBindWf, _⟩ := boolAndTrue hf12
      have ⟨hBindM, hRiM⟩ := hGetRecMent c.fields j bs ri hFieldsMent hopt
      have hSat1 := (semCtxSatPlainFieldsAgree hwf hIndLt hConst hMent val₀ hcMem (listTake j c.fields) j rfl _).mpr hppSat
      have hBsEq := telAgreeSem hIndLt hConst val₀ hBindWf hBindM
        (fun acc => acc.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse ++ pvals.reverse)
      have hbv1 : ValidTel ((bs.map Prod.fst).map (fun bTy acc =>
          semTm T₁ val₀ (acc.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse ++ pvals.reverse) bTy)) bv :=
        hBsEq ▸ hbv
      have hRes := (h1 pvals hpvals1 c hcMem).1 j bs ri hopt pp bv hppLen hSat1 hbv1
      have hRiEq := tmListAgreeSem hIndLt hConst val₀
        (bv.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse ++ pvals.reverse) hRiInd hRiM
      rw [← hI pvals, ← hRiEq]
      exact hRes
    · intro plainAll hpLen hsat
      have hTakeAll : c.fields = listTake c.fields.length c.fields := by
        have aux : ∀ {α : Type} (xs : List α), xs = listTake xs.length xs := by
          intro α xs; induction xs with
          | nil => rfl
          | cons x xs ih => exact congrArg (List.cons x) ih
        exact aux c.fields
      have hSat1 := (semCtxSatPlainFieldsAgree hwf hIndLt hConst hMent val₀ hcMem c.fields c.fields.length hTakeAll _).mpr hsat
      have hRes := (h1 pvals hpvals1 c hcMem).2 plainAll hpLen hSat1
      have hRetEq := tmListAgreeSem hIndLt hConst val₀
        ((padPlainVals c.fields plainAll).reverse ++ pvals.reverse) hRetInd hRetMent
      rw [← hI pvals, ← hRetEq]
      exact hRes
  have hValApp : ∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
      ∀ pvals, ValidTel (semParamTel T₂ (lvls.map (evalLevel val)) d) pvals →
      ∀ idxs, ValidTel (semIdxTel T₂ (lvls.map (evalLevel val)) d pvals) idxs →
        zAppTel (T₂.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
        T₂.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs) := by
    intro val lvls hlen hok pvals hpvals idxs hidxs
    have ⟨hP, hI, _, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent (lvls.map (evalLevel val))
    rw [← hTag.2.1, ← hTag.1]
    exact hM₁.indValApply val tag lvls d hd₁ hlen hok pvals (hP ▸ hpvals) idxs (hI pvals ▸ hidxs)
  refine ⟨hRetV, hValApp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro val lvls hlen hok
    have ⟨hP, hI, _, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent (lvls.map (evalLevel val))
    have hMem1 := hM₁.indMem val tag lvls d hd₁ hlen hok
    rw [semTmIndArityEq] at hMem1 ⊢
    rw [← hTag.2.1, ← hP]
    have hEqI : (fun pvals => zPiTel (semIdxTel T₁ (lvls.map (evalLevel val)) d pvals)
        (fun _ => zU (evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl))) =
      (fun pvals => zPiTel (semIdxTel T₂ (lvls.map (evalLevel val)) d pvals)
        (fun _ => zU (evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl))) := by
      funext pvals; rw [hI pvals]
    rw [← hEqI]
    exact hMem1
  · intro val ci lvls c hc hlen hok
    have ⟨hP, _, hCtorS, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent (lvls.map (evalLevel val))
    have hMem1 := hM₁.ctorMem val tag ci lvls d c hd₁ hc hlen hok
    have hcMem := getCtorDescMem hc
    have hcNoRec := List.all_eq_true.mp hNoRec c hcMem
    rw [semCtorTypeEq T₁ val tag d c lvls hcMem hcNoRec
          (hM₁.indRetValid val tag lvls d hd₁ hlen hok)
          (hM₁.indValApply val tag lvls d hd₁ hlen hok)] at hMem1
    rw [semCtorTypeEq T₂ val tag d c lvls hcMem hcNoRec
          (hRetV val lvls hlen hok) (hValApp val lvls hlen hok)]
    rw [← hTag.2.2.1, ← hP]
    have hEqBody : (fun pvals => zCtorType (T₁.indFam tag (lvls.map (evalLevel val)) pvals)
        (ctorDescToShape T₁ (lvls.map (evalLevel val)) pvals c)) =
      (fun pvals => zCtorType (T₂.indFam tag (lvls.map (evalLevel val)) pvals)
        (ctorDescToShape T₂ (lvls.map (evalLevel val)) pvals c)) := by
      funext pvals; rw [hTag.1, hCtorS pvals c hcMem]
    rw [← hEqBody]
    exact hMem1
  · intro val recLvls hlen hok
    have hIndLen := recIndLvlsLen d recLvls hlen
    have ⟨hP, hI, _, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent ((recIndLvls d recLvls).map (evalLevel val))
    have hMem1 := hM₁.recMem val tag recLvls d hd₁ hlen hok
    rw [semRecTypeEq T₁ val tag d recLvls hwf hNoRec
          (hM₁.indRetValid val tag (recIndLvls d recLvls) d hd₁ hIndLen hok.1)
          (hM₁.indValApply val tag (recIndLvls d recLvls) d hd₁ hIndLen hok.1)] at hMem1
    rw [semRecTypeEq T₂ val tag d recLvls hwf hNoRec
          (hRetV val (recIndLvls d recLvls) hIndLen hok.1)
          (hValApp val (recIndLvls d recLvls) hIndLen hok.1)]
    have hDomEq : semRecDom T₁ (recLvls.map (evalLevel val)) tag d =
        semRecDom T₂ (recLvls.map (evalLevel val)) tag d := by
      unfold semRecDom
      rw [recIndLvlValsMap]; dsimp only
      rw [hP]
      congr 1; funext pvals
      have hMot : semMotiveDom T₁ ((recIndLvls d recLvls).map (evalLevel val))
          (recMotiveLvlVal d (recLvls.map (evalLevel val))) tag d pvals =
        semMotiveDom T₂ ((recIndLvls d recLvls).map (evalLevel val))
          (recMotiveLvlVal d (recLvls.map (evalLevel val))) tag d pvals := by
        unfold semMotiveDom; rw [hI pvals, hTag.1]
      rw [hMot]
      congr 1; funext motiveVal
      rw [semMinorTelsAgree hwf hIndLt hTag.1 hTag.2.2.1 hConst hMent _ pvals motiveVal 0 d.ctors (fun _ h => h)]
      congr 1; funext _
      rw [hI pvals, hTag.1]
    rw [← hTag.2.2.2, ← hDomEq]
    exact hMem1
  · intro val lvls hlen hok hpos pvals idx
    rw [← hTag.1]
    exact hM₁.indStarFree val tag lvls d hd₁ hlen hok hpos pvals idx
  · intro val ci recLvls c hc hlen hok hpos
    dsimp only
    intro pvals motiveVal minorVals fieldVals hpvals hmotive hminors hfields
    let indLvlVals := (recIndLvls d recLvls).map (evalLevel val)
    let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
    have ⟨hP, hI, hCtorS, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent indLvlVals
    have hcMem := getCtorDescMem hc
    have ⟨hCWf, hCMent⟩ := hCtorWf c hcMem
    have ⟨h1234, _⟩ := boolAndTrue hCWf
    have ⟨h123, hRetInd⟩ := boolAndTrue h1234
    have ⟨h12, _⟩ := boolAndTrue h123
    have ⟨hFieldsWf, _⟩ := boolAndTrue h12
    have hMotEq : semMotiveDom T₁ indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals =
        semMotiveDom T₂ indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals := by
      unfold semMotiveDom; rw [hI pvals, hTag.1]
    have hMinEq := semMinorTelsAgree hwf hIndLt hTag.1 hTag.2.2.1 hConst hMent indLvlVals pvals motiveVal 0 d.ctors (fun _ h => h)
    have hIota1 := hM₁.indIotaType val tag ci recLvls d c hd₁ hc hlen hok hpos
      pvals motiveVal minorVals fieldVals (hP ▸ hpvals) (hMotEq ▸ hmotive) (hMinEq ▸ hminors)
      (by rw [hTag.1, hCtorS pvals c hcMem]; exact hfields)
    have hRetEq := tmListAgreeSem hIndLt hConst val₀
      ((padPlainVals c.fields (extractPlainDescVals c.fields fieldVals)).reverse ++ pvals.reverse)
      hRetInd (fun cid hc' => hCMent cid (by unfold ctorDescMentionsConst; rw [hc', Bool.or_true]))
    have hIhsEq := semBuildIhsAgree hIndLt hConst val₀
      (zAppTel (T₁.recVal tag (recLvls.map (evalLevel val))) (pvals ++ [motiveVal] ++ minorVals))
      pvals fieldVals 0 c.fields hFieldsWf
      (fun cid hc' => hCMent cid (by unfold ctorDescMentionsConst; rw [hc']; rfl))
    rw [← hTag.2.2.2, ← hTag.2.2.1, ← hRetEq, ← hIhsEq]
    exact hIota1
  · intro val ci recLvls c hc hlen hok hres0 hmotPos
    dsimp only
    intro pvals motiveVal minorVals idxs maj hpvals hmotive hminors hidxs hmaj
    let indLvlVals := (recIndLvls d recLvls).map (evalLevel val)
    let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
    have ⟨hP, hI, hCtorS, _⟩ := indDescAgreeAll hwf hIndLt hConst hMent indLvlVals
    have hcMem := getCtorDescMem hc
    have ⟨hCWf, hCMent⟩ := hCtorWf c hcMem
    have ⟨h1234, _⟩ := boolAndTrue hCWf
    have ⟨h123, _⟩ := boolAndTrue h1234
    have ⟨h12, _⟩ := boolAndTrue h123
    have ⟨hFieldsWf, _⟩ := boolAndTrue h12
    have hMotEq : semMotiveDom T₁ indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals =
        semMotiveDom T₂ indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals := by
      unfold semMotiveDom; rw [hI pvals, hTag.1]
    have hMinEq := semMinorTelsAgree hwf hIndLt hTag.1 hTag.2.2.1 hConst hMent indLvlVals pvals motiveVal 0 d.ctors (fun _ h => h)
    have ⟨hOne, hCi0, hFamP, hPP, hRecE, hIota⟩ :=
      hM₁.indIotaPropLarge val tag ci recLvls d c hd₁ hc hlen hok hres0 hmotPos
        pvals motiveVal minorVals idxs maj (hP ▸ hpvals) (hMotEq ▸ hmotive) (hMinEq ▸ hminors)
        (hI pvals ▸ hidxs) (hTag.1 ▸ hmaj)
    refine ⟨hOne, hCi0, fun idx => hTag.1 ▸ hFamP idx, hCtorS pvals c hcMem ▸ hPP, ?_, ?_⟩
    · intro j bs ri hopt
      have ⟨hne, hno⟩ := hRecE j bs ri hopt
      refine ⟨hne, fun ⟨bv, hbv⟩ => hno ⟨bv, ?_⟩⟩
      have hfw := descFieldsWfBoolGet tag d.univParams d.indices.length d.params.length c.fields hFieldsWf j _ hopt
      have ⟨hf1234, _⟩ := boolAndTrue hfw
      have ⟨hf123, _⟩ := boolAndTrue hf1234
      have ⟨hf12, _⟩ := boolAndTrue hf123
      have ⟨hBindWf, _⟩ := boolAndTrue hf12
      have hGetRecMent : ∀ (fs : List DescField) (k : Nat),
          (∀ cid, descFieldsMentionsConst cid fs = true → P cid) →
          listGetOpt fs k = some (.recField bs ri) →
          ∀ cid, telMentionsConst cid bs = true → P cid := by
        intro fs; induction fs with
        | nil => intro _ _ h; cases h
        | cons f rest ihf =>
          intro k hm hget; cases k with
          | zero =>
            cases Option.some.inj hget
            exact fun cid hc' => hm cid (by change ((telMentionsConst cid bs || tmListMentionsConst cid ri) || descFieldsMentionsConst cid rest) = true; rw [hc']; rfl)
          | succ k' =>
            exact ihf k' (fun cid hc' => hm cid (by change (descFieldMentionsConst cid f || descFieldsMentionsConst cid rest) = true; rw [hc', Bool.or_true])) hget
      have hBindM := hGetRecMent c.fields j
        (fun cid hc' => hCMent cid (by unfold ctorDescMentionsConst; rw [hc']; rfl)) hopt
      have hBsEq := telAgreeSem hIndLt hConst val₀ hBindWf hBindM
        (fun acc => acc.reverse ++ (padPlainVals (listTake j c.fields)
          (List.replicate (countPlainDescFields (listTake j c.fields)) zStar)).reverse ++ pvals.reverse)
      exact hBsEq ▸ hbv
    · rw [← hTag.2.2.2]
      exact hIota

/-! ### Stage-by-Stage `SemModelOk` Proof (`indStepModelOk`, `constTablesModelOk`, `stageModelOk`, `fullTablesModelOk`) -/

private theorem indStepModelOk {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 5 env sig)
    (t : Nat) {T₀ : SemTables}
    (hM₀ : SemModelOk T₀ (envBelow t env) (sigAtTag sig t)) :
    SemModelOk (indStep env T₀ t) (envBelow (t + 1) env) (sigAtTag sig t) := by
  cases hdt : env t with
  | none =>
    have hT : indStep env T₀ t = T₀ := by unfold indStep; rw [hdt]
    have hE : envBelow (t + 1) env = envBelow t env := by
      funext tag
      unfold envBelow
      by_cases h1 : tag < t
      · rw [if_pos (Nat.lt_succ_of_lt h1), if_pos h1]
      · by_cases h2 : tag = t
        · subst h2; rw [if_pos (Nat.lt_succ_self _), if_neg h1, hdt]
        · have h3 : ¬ tag < t + 1 := by omega
          rw [if_neg h3, if_neg h1]
    rw [hT, hE]
    exact hM₀
  | some d =>
    let midT := indStepMid T₀ t d
    let T₁ := indStep env T₀ t
    have hT1Eq : T₁ = { midT with recVal := fun t' => if t' = t then indStepRecVal T₀ midT t d else T₀.recVal t' } := by
      dsimp only [T₁, indStep, midT]; rw [hdt]
    have hwf : IndDescWf t d := hEnv.envWf t d hdt
    have hNoRec : indNoRecRef d = true := hEnv.noRecRef t d hdt
    have hTyped : IndDescTypedVal 5 (envBelow t env) (sigAtTag sig t) d := hEnv.indTypedVal t d hdt
    have hIndLt : ∀ tag, tag < t →
        T₀.indFam tag = T₁.indFam tag ∧ T₀.indVal tag = T₁.indVal tag ∧
        T₀.ctorVal tag = T₁.ctorVal tag ∧ T₀.recVal tag = T₁.recVal tag := by
      intro tag htag
      have h := indStepPreservesNe env T₀ t tag (Nat.ne_of_lt htag)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    have hMidLt : ∀ tag, tag < t →
        T₀.indFam tag = midT.indFam tag ∧ T₀.indVal tag = midT.indVal tag ∧
        T₀.ctorVal tag = midT.ctorVal tag ∧ T₀.recVal tag = midT.recVal tag := fun tag htag => by
      simp [midT, indStepMid, Nat.ne_of_lt htag]
    have hConstEq : ∀ cid, T₀.constVal cid = T₁.constVal cid :=
      fun cid => (congrFun (indStepConstVal env T₀ t) cid).symm
    have hAgreeD : ∀ lvlVals,
        semParamTel T₀ lvlVals d = semParamTel T₁ lvlVals d ∧
        (∀ pvals, semIdxTel T₀ lvlVals d pvals = semIdxTel T₁ lvlVals d pvals) ∧
        (∀ pvals c, c ∈ d.ctors → ctorDescToShape T₀ lvlVals pvals c = ctorDescToShape T₁ lvlVals pvals c) ∧
        (∀ pvals, indDescToShape T₀ lvlVals pvals d = indDescToShape T₁ lvlVals pvals d) :=
      fun lvlVals => indDescAgreeAll hwf hIndLt (fun cid _ => hConstEq cid) (fun _ _ => trivial) lvlVals
    have hMidMot : ∀ indLvlVals motiveLvlVal pvals,
        semMotiveDom midT indLvlVals motiveLvlVal t d pvals =
        semMotiveDom T₁ indLvlVals motiveLvlVal t d pvals := fun indLvlVals motiveLvlVal pvals => by
      have ⟨_, hIMid, _, _⟩ := indDescAgreeAll hwf hMidLt (fun _ _ => rfl) (fun _ _ => trivial) indLvlVals
      unfold semMotiveDom
      rw [← hIMid pvals, (hAgreeD indLvlVals).2.1 pvals, hT1Eq]
    have hMidMin : ∀ indLvlVals pvals motiveVal cs, (∀ c, c ∈ cs → c ∈ d.ctors) →
        semMinorTels midT indLvlVals t d pvals motiveVal 0 cs =
        semMinorTels T₁ indLvlVals t d pvals motiveVal 0 cs := fun indLvlVals pvals motiveVal cs hcs =>
      semMinorTelsAgree hwf (P := fun _ => True)
        (fun tag htag => ⟨(hMidLt tag htag).1.symm.trans (hIndLt tag htag).1,
                          (hMidLt tag htag).2.1.symm.trans (hIndLt tag htag).2.1,
                          (hMidLt tag htag).2.2.1.symm.trans (hIndLt tag htag).2.2.1,
                          (hMidLt tag htag).2.2.2.symm.trans (hIndLt tag htag).2.2.2⟩)
        (by rw [hT1Eq]) (by rw [hT1Eq])
        (fun cid _ => by rw [hT1Eq]) (fun _ _ => trivial) indLvlVals pvals motiveVal 0 cs hcs
    have hT1Fam : ∀ lvlVals pvals idxTuple,
        T₁.indFam t lvlVals pvals idxTuple =
          let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
          let resL := evalLevel val₀ d.resultLvl
          let S := indDescToShape T₀ lvlVals pvals d
          if resL = 0 then zPropIndFamily S idxTuple
          else if h : 1 ≤ resL ∧ resL ≤ 5 then
            if hS : IndShapeSmall (zU resL) S then zTypeIndFamilyAt resL h S hS idxTuple else zEmpty
          else zEmpty := fun _ _ _ => by
      rw [hT1Eq]; simp [midT, indStepMid]
    have hT1IndVal : ∀ lvlVals,
        T₁.indVal t lvlVals =
          zLamTel (semParamTel T₀ lvlVals d) (fun pvals =>
            zLamTel (semIdxTel T₀ lvlVals d pvals) (fun idxs =>
              T₁.indFam t lvlVals pvals (zTuple idxs))) := fun _ => by
      rw [hT1Eq]; simp [midT, indStepMid]
    have hT1CtorVal : ∀ ci lvlVals,
        T₁.ctorVal t ci lvlVals =
          let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
          let resL := evalLevel val₀ d.resultLvl
          if resL = 0 then zStar
          else if h : 1 ≤ resL ∧ resL ≤ 5 then
            zLamTel (semParamTel T₀ lvlVals d) (fun pvals =>
              let S := indDescToShape T₀ lvlVals pvals d
              if hS : IndShapeSmall (zU resL) S then
                if hci : ci < S.ctors.length then zTypeIndCtorAt resL h S hS ⟨ci, hci⟩ else zEmpty
              else zEmpty)
          else zEmpty := fun _ _ => by
      rw [hT1Eq]; simp [midT, indStepMid]
    have hT1RecVal : ∀ recLvlVals, T₁.recVal t recLvlVals = indStepRecVal T₀ midT t d recLvlVals :=
      fun _ => by rw [hT1Eq]; simp
    -- Local helpers for tag `t`
    have hListTakeLenOfGetOpt : ∀ {α : Type} (xs : List α) (j : Nat) (x : α),
        listGetOpt xs j = some x → (listTake j xs).length = j := by
      intro α xs; induction xs with
      | nil => intro _ _ h; cases h
      | cons _ rest ihx =>
        intro j x h; cases j with
        | zero => rfl
        | succ j' => exact congrArg Nat.succ (ihx j' x h)
    have hGetCtorMap : ∀ {β : Type 6} (f : CtorDesc → β) (xs : List CtorDesc) (k : Nat) (x : CtorDesc),
        getCtorDesc xs k = some x → ∀ (hk : k < (xs.map f).length), (xs.map f)[k] = f x := by
      intro β f xs; induction xs with
      | nil => intro _ _ h; cases h
      | cons x₀ rest ihx =>
        intro k x h hk; cases k with
        | zero => cases Option.some.inj h; rfl
        | succ k' => exact ihx k' x h (Nat.lt_of_succ_lt_succ hk)
    have hGetCtorOfLt : ∀ (xs : List CtorDesc) (k : Nat), k < xs.length → ∃ x, getCtorDesc xs k = some x := by
      intro xs; induction xs with
      | nil => intro _ hk; exact (Nat.not_lt_zero _ hk).elim
      | cons x₀ rest ihx =>
        intro k hk; cases k with
        | zero => exact ⟨x₀, rfl⟩
        | succ k' => exact ihx k' (Nat.lt_of_succ_lt_succ hk)
    have hShapeSmall : ∀ val lvls, IndInstLevelsOk val 5 d lvls →
        let lvlVals := lvls.map (evalLevel val)
        let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
        1 ≤ evalLevel val₀ d.resultLvl →
        ∀ pvals, ValidTel (semParamTel T₀ lvlVals d) pvals →
          IndShapeSmall (zU (evalLevel val₀ d.resultLvl)) (indDescToShape T₀ lvlVals pvals d) := by
      intro val lvls hok lvlVals val₀ hresPos pvals hpvals
      have hDescOk : IndDescLevelsOk val₀ 5 d :=
        indDescLevelsOkCongrVal (levelAtGetD val lvls) (indInstLevelsOkToDesc hok)
      intro cShape hcShape
      unfold indDescToShape at hcShape
      obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hcShape
      subst hcEq
      have hLeq : ∀ f, f ∈ c.fields → levelLeq (descFieldLvl d.resultLvl f) d.resultLvl := by
        cases hwf.ctorUnivOk c hcMem with
        | inl h0 => exact (Nat.not_succ_le_zero 0 (by rw [h0 val₀] at hresPos; exact hresPos)).elim
        | inr hle => exact hle
      exact fieldsSmallOfTyped hM₀ hresPos [] c.fields [] rfl
        (by simpa [plainFieldsCtx, padPlainVals] using semCtxSatParamTel hpvals)
        ((hTyped val₀ hDescOk).2.2 c hcMem).1 hLeq
    have hRetV0 : ∀ val lvls, IndInstLevelsOk val 5 d lvls →
        IndRetIndicesSemValid T₀ (lvls.map (evalLevel val)) d := by
      intro val lvls hok
      let lvlVals := lvls.map (evalLevel val)
      let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
      have hDescOk : IndDescLevelsOk val₀ 5 d :=
        indDescLevelsOkCongrVal (levelAtGetD val lvls) (indInstLevelsOkToDesc hok)
      intro pvals hpvals c hcMem
      have hpLen : pvals.length = d.params.length := by
        have h := validTelLen hpvals; simpa [semParamTel] using h
      refine ⟨?_, ?_⟩
      · intro j bs ri hopt pp bv hppLen hppSat hbv
        have hretTyped := ctorFieldsTypedGetRec [] c.fields (telCtx d.params []) j bs ri
          ((hTyped val₀ hDescOk).2.2 c hcMem).1 hopt
        simp only [List.nil_append] at hretTyped
        have hjLen : (listTake j c.fields).length = j := hListTakeLenOfGetOpt c.fields j _ hopt
        rw [hjLen] at hretTyped
        have hbvLen : bv.length = bs.length := by have h := validTelLen hbv; simpa using h
        have hsatB : SemCtxSat T₀ val₀ (telCtx bs (plainFieldsCtx (listTake j c.fields) (telCtx d.params [])))
            (bv.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse ++ pvals.reverse) := by
          have h := semCtxSatTelCtx bs (plainFieldsCtx (listTake j c.fields) (telCtx d.params [])) [] bv
            ((padPlainVals (listTake j c.fields) pp).reverse ++ pvals.reverse) hppSat
            (by simp only [List.append_assoc] at hbv ⊢; exact hbv)
          simp only [List.reverse_nil, List.append_nil, List.append_assoc] at h ⊢
          exact h
        have hExtraLen : (bv.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse).length = j + bs.length := by
          rw [List.length_append, List.length_reverse, List.length_reverse, hbvLen,
              padPlainValsLen (listTake j c.fields) pp, hjLen, Nat.add_comm]
        have hres := semCtxSatRetIndices hM₀ (tag := t) (d := d) (extra := j + bs.length)
          (extraVals := bv.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse) (pvals := pvals)
          (by simp only [List.append_assoc]) hExtraLen hpLen hsatB [] d.indices [] ri rfl rfl hwf.indicesWf hretTyped
        exact hres
      · intro plainAll _ hsat
        have hExtraLen : (padPlainVals c.fields plainAll).reverse.length = c.fields.length := by
          rw [List.length_reverse, padPlainValsLen c.fields plainAll]
        have hres := semCtxSatRetIndices hM₀ (tag := t) (d := d) (extra := c.fields.length)
          (extraVals := (padPlainVals c.fields plainAll).reverse) (pvals := pvals)
          rfl hExtraLen hpLen hsat [] d.indices [] c.retIndices rfl rfl hwf.indicesWf
          ((hTyped val₀ hDescOk).2.2 c hcMem).2
        exact hres
    have hRetV_t : ∀ val lvls, IndInstLevelsOk val 5 d lvls →
        IndRetIndicesSemValid T₁ (lvls.map (evalLevel val)) d := by
      intro val lvls hok
      have h0 := hRetV0 val lvls hok
      let lvlVals := lvls.map (evalLevel val)
      let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
      have ⟨hP, hI, _, _⟩ := hAgreeD lvlVals
      intro pvals hpvals c hcMem
      have hpvals0 : ValidTel (semParamTel T₀ lvlVals d) pvals := hP.symm ▸ hpvals
      have hCtorWf : ctorDescWfBool t d.univParams d.params.length d.indices.length c = true := by
        have aux : ∀ cs, ctorsDescWfBool t d.univParams d.params.length d.indices.length cs = true →
            c ∈ cs → ctorDescWfBool t d.univParams d.params.length d.indices.length c = true := by
          intro cs; induction cs with
          | nil => intro _ hm; cases hm
          | cons c₀ rest ihc =>
            intro hcw hm; have ⟨hc0, hr⟩ := boolAndTrue hcw
            cases hm with
            | head => exact hc0
            | tail _ hmr => exact ihc hr hmr
        exact aux d.ctors hwf.ctorsWf hcMem
      have ⟨h1234, _⟩ := boolAndTrue hCtorWf
      have ⟨h123, hRetInd⟩ := boolAndTrue h1234
      have ⟨h12, _⟩ := boolAndTrue h123
      have ⟨hFieldsWf, _⟩ := boolAndTrue h12
      refine ⟨?_, ?_⟩
      · intro j bs ri hopt pp bv hppLen hppSat hbv
        have hfw := descFieldsWfBoolGet t d.univParams d.indices.length d.params.length c.fields hFieldsWf j _ hopt
        have ⟨hf1234, _⟩ := boolAndTrue hfw
        have ⟨hf123, hRiInd⟩ := boolAndTrue hf1234
        have ⟨hf12, _⟩ := boolAndTrue hf123
        have ⟨hBindWf, _⟩ := boolAndTrue hf12
        have hSat0 := (semCtxSatPlainFieldsAgree hwf hIndLt (fun cid _ => hConstEq cid)
          (fun _ _ => trivial) val₀ hcMem (listTake j c.fields) j rfl _).mpr hppSat
        have hBsEq := telAgreeSem hIndLt (fun cid _ => hConstEq cid) val₀ hBindWf (fun _ _ => trivial)
          (fun acc => acc.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse ++ pvals.reverse)
        have hres := (h0 pvals hpvals0 c hcMem).1 j bs ri hopt pp bv hppLen hSat0 (hBsEq ▸ hbv)
        have hRiEq := tmListAgreeSem hIndLt (fun cid _ => hConstEq cid) val₀
          (bv.reverse ++ (padPlainVals (listTake j c.fields) pp).reverse ++ pvals.reverse) hRiInd (fun _ _ => trivial)
        rw [← hI pvals, ← hRiEq]
        exact hres
      · intro plainAll hpaLen hsat
        have hTakeAll : c.fields = listTake c.fields.length c.fields := by
          have aux : ∀ {α : Type} (xs : List α), xs = listTake xs.length xs := by
            intro α xs; induction xs with
            | nil => rfl
            | cons x xs ih => exact congrArg (List.cons x) ih
          exact aux c.fields
        have hSat0 := (semCtxSatPlainFieldsAgree hwf hIndLt (fun cid _ => hConstEq cid)
          (fun _ _ => trivial) val₀ hcMem c.fields c.fields.length hTakeAll _).mpr hsat
        have hres := (h0 pvals hpvals0 c hcMem).2 plainAll hpaLen hSat0
        have hRetEq := tmListAgreeSem hIndLt (fun cid _ => hConstEq cid) val₀
          ((padPlainVals c.fields plainAll).reverse ++ pvals.reverse) hRetInd (fun _ _ => trivial)
        rw [← hI pvals, ← hRetEq]
        exact hres
    have hValApp_t : ∀ (val : Nat → Nat) (lvls : List XingLevel),
        ∀ pvals, ValidTel (semParamTel T₁ (lvls.map (evalLevel val)) d) pvals →
        ∀ idxs, ValidTel (semIdxTel T₁ (lvls.map (evalLevel val)) d pvals) idxs →
          zAppTel (T₁.indVal t (lvls.map (evalLevel val))) (pvals ++ idxs) =
          T₁.indFam t (lvls.map (evalLevel val)) pvals (zTuple idxs) := by
      intro val lvls pvals hpvals idxs hidxs
      have ⟨hP, hI, _, _⟩ := hAgreeD (lvls.map (evalLevel val))
      rw [hT1IndVal, zAppTel_append, zAppTel_zLamTel _ (hP.symm ▸ hpvals),
          zAppTel_zLamTel _ (hI pvals ▸ hidxs)]
    have hLargeElimSplit : ∀ val recLvls,
        evalLevel (fun p => ((recIndLvls d recLvls).map (evalLevel val)).getD p 0) d.resultLvl = 0 →
        1 ≤ evalLevel val (recMotiveLvl d recLvls) →
        d.ctors = [] ∨ ∃ c, d.ctors = [c] ∧
          ∀ f, f ∈ c.fields → levelIsAlwaysZero (descFieldLvl d.resultLvl f) := by
      intro val recLvls hres0 hmotPos
      have hLarge : d.largeElim = true := by
        cases hle : d.largeElim with
        | true => rfl
        | false =>
          have h0 : recMotiveLvl d recLvls = .zero := by unfold recMotiveLvl; rw [hle]
          rw [h0] at hmotPos
          exact (Nat.not_succ_le_zero 0 hmotPos).elim
      cases hwf.largeElimOk hLarge with
      | inl hNever => exact (hNever _ hres0).elim
      | inr hrest => exact hrest
    -- Assemble `SemModelOk T₁ (envBelow (t + 1) env) (sigAtTag sig t)`
    refine
      { constClosedTy := hM₀.constClosedTy
        constClosedDef := hM₀.constClosedDef
        constMem := fun val id ls ty hty hlen hwall hok => by
          have hDeps : ConstDepsInTag sig t id := by
            unfold sigAtTag at hty; dsimp only at hty
            by_cases hd : ConstDepsInTag sig t id
            · exact hd
            · rw [if_neg hd] at hty; cases hty
          have hty0 : sig.tyOf id = some ty := by
            unfold sigAtTag at hty; dsimp only at hty; rw [if_pos hDeps] at hty; exact hty
          have hIndTy : tmIndsLt t ty = true := by
            cases hDeps with | mk _ h1 _ _ _ => exact h1 ty hty0
          have hok0 : ConstInstLevelsOk val 5 (envBelow t env) (sigAtTag sig t) id ls :=
            constInstLevelsOkAntimono
              (fun tag' d' hd' => by
                unfold envBelow at hd' ⊢
                by_cases hlt : tag' < t
                · rw [if_pos hlt] at hd'; rw [if_pos (Nat.lt_succ_of_lt hlt)]; exact hd'
                · rw [if_neg hlt] at hd'; cases hd')
              (fun _ _ h => h) (fun _ _ h => h) hok
          have hMem0 := hM₀.constMem val id ls ty hty hlen hwall hok0
          rw [← hConstEq id]
          rw [semTmInstUniv] at hMem0 ⊢
          rw [← semTmAgree (fun p => evalLevel val (levelAt ls p)) []
            (tablesAgreeOfIndsConsts hIndLt (fun cid _ => hConstEq cid) hIndTy (fun _ _ => trivial))]
          exact hMem0
        constDefEq := fun val id ls ty body hty hdef hlen hwall hok => by
          have hDeps : ConstDepsInTag sig t id := by
            unfold sigAtTag at hty; dsimp only at hty
            by_cases hd : ConstDepsInTag sig t id
            · exact hd
            · rw [if_neg hd] at hty; cases hty
          have hdef0 : sig.defOf id = some body := by
            unfold sigAtTag at hdef; dsimp only at hdef; rw [if_pos hDeps] at hdef; exact hdef
          have hIndBody : tmIndsLt t body = true := by
            cases hDeps with | mk _ _ _ h2 _ => exact h2 body hdef0
          have hok0 : ConstInstLevelsOk val 5 (envBelow t env) (sigAtTag sig t) id ls :=
            constInstLevelsOkAntimono
              (fun tag' d' hd' => by
                unfold envBelow at hd' ⊢
                by_cases hlt : tag' < t
                · rw [if_pos hlt] at hd'; rw [if_pos (Nat.lt_succ_of_lt hlt)]; exact hd'
                · rw [if_neg hlt] at hd'; cases hd')
              (fun _ _ h => h) (fun _ _ h => h) hok
          have hEq0 := hM₀.constDefEq val id ls ty body hty hdef hlen hwall hok0
          rw [← hConstEq id]
          rw [semTmInstUniv] at hEq0 ⊢
          rw [← semTmAgree (fun p => evalLevel val (levelAt ls p)) []
            (tablesAgreeOfIndsConsts hIndLt (fun cid _ => hConstEq cid) hIndBody (fun _ _ => trivial))]
          exact hEq0
        indWf := fun tag d' hd' => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'; exact hEnv.envWf tag d' hd'
          · rw [if_neg hlt] at hd'; cases hd'
        indNoRec := fun tag d' hd' => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'; exact hEnv.noRecRef tag d' hd'
          · rw [if_neg hlt] at hd'; cases hd'
        indRetValid := fun val tag lvls d' hd' hlen hok => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              exact hRetV_t val lvls hok
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).1 val lvls hlen hok
          · rw [if_neg hlt] at hd'; cases hd'
        indValApply := fun val tag lvls d' hd' hlen hok pvals hpvals idxs hidxs => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              exact hValApp_t val lvls pvals hpvals idxs hidxs
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).2.1 val lvls hlen hok pvals hpvals idxs hidxs
          · rw [if_neg hlt] at hd'; cases hd'
        indMem := fun val tag lvls d' hd' hlen hok => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              let lvlVals := lvls.map (evalLevel val)
              let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
              have ⟨hP, hI, _, _⟩ := hAgreeD lvlVals
              have hDescOk : IndDescLevelsOk val₀ 5 d :=
                indDescLevelsOkCongrVal (levelAtGetD val lvls) (indInstLevelsOkToDesc hok)
              rw [semTmIndArityEq, hT1IndVal, ← hP]
              refine zLamTel_mem_zPiTel _ (fun pvals hpvals => ?_)
              rw [← hI pvals]
              refine zLamTel_mem_zPiTel _ (fun idxs _ => ?_)
              rw [hT1Fam]
              dsimp only
              by_cases hz : evalLevel val₀ d.resultLvl = 0
              · rw [if_pos hz, hz]; exact zPropIndFamily_mem_zPropU _ _
              · rw [if_neg hz]
                have hpos : 1 ≤ evalLevel val₀ d.resultLvl := Nat.pos_of_ne_zero hz
                have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 5 :=
                  ⟨hpos, hDescOk.1⟩
                rw [dif_pos hbnd, dif_pos (hShapeSmall val lvls hok hpos pvals hpvals)]
                exact zTypeInd_mem_zU _ hbnd _ _ _
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).2.2.1 val lvls hlen hok
          · rw [if_neg hlt] at hd'; cases hd'
        ctorMem := fun val tag ci lvls d' c hd' hc hlen hok => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              let lvlVals := lvls.map (evalLevel val)
              let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
              have ⟨hP, _, hCtorS, _⟩ := hAgreeD lvlVals
              have hcMem := getCtorDescMem hc
              have hcNoRec := List.all_eq_true.mp hNoRec c hcMem
              have hDescOk : IndDescLevelsOk val₀ 5 d :=
                indDescLevelsOkCongrVal (levelAtGetD val lvls) (indInstLevelsOkToDesc hok)
              rw [semCtorTypeEq T₁ val t d c lvls hcMem hcNoRec (hRetV_t val lvls hok) (hValApp_t val lvls)]
              rw [hT1CtorVal, ← hP]
              dsimp only
              by_cases hz : evalLevel val₀ d.resultLvl = 0
              · rw [if_pos hz]
                have hPropAll : ∀ pvals, ValidTel (semParamTel T₀ lvlVals d) pvals →
                    zCtorType (T₁.indFam t lvlVals pvals) (ctorDescToShape T₁ lvlVals pvals c) ∈ zPropU ∧
                    zStar ∈ zCtorType (T₁.indFam t lvlVals pvals) (ctorDescToShape T₁ lvlVals pvals c) := by
                  intro pvals _
                  have hFamEq : T₁.indFam t lvlVals pvals = zPropIndFamily (indDescToShape T₀ lvlVals pvals d) := by
                    funext idx; rw [hT1Fam]; dsimp only; rw [if_pos hz]
                  rw [hFamEq, ← hCtorS pvals c hcMem]
                  have hciLt : ci < (indDescToShape T₀ lvlVals pvals d).ctors.length := by
                    simp only [indDescToShape, List.length_map]; exact getCtorDescLt hc
                  have hGet : (indDescToShape T₀ lvlVals pvals d).ctors[(⟨ci, hciLt⟩ : Fin _)] =
                      ctorDescToShape T₀ lvlVals pvals c :=
                    hGetCtorMap (ctorDescToShape T₀ lvlVals pvals) d.ctors ci c hc hciLt
                  rw [← hGet]
                  exact ⟨zFieldsPi_mem_zPropU _ _ _ (fun _ _ => zPropIndFamily_mem_zPropU _ _),
                         zPropIndCtor_curried_mem (indDescToShape T₀ lvlVals pvals d) ⟨ci, hciLt⟩⟩
                have hPiProp := zPiTel_mem_zPropU (semParamTel T₀ lvlVals d) (fun pv hpv => (hPropAll pv hpv).1)
                have hLamMem := zLamTel_mem_zPiTel (semParamTel T₀ lvlVals d) (fun pv hpv => (hPropAll pv hpv).2)
                exact zStar_mem_of_zPropU_inhabited hPiProp hLamMem
              · rw [if_neg hz]
                have hpos : 1 ≤ evalLevel val₀ d.resultLvl := Nat.pos_of_ne_zero hz
                have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 5 := ⟨hpos, hDescOk.1⟩
                rw [dif_pos hbnd]
                refine zLamTel_mem_zPiTel _ (fun pvals hpvals => ?_)
                have hS := hShapeSmall val lvls hok hpos pvals hpvals
                have hciLt : ci < (indDescToShape T₀ lvlVals pvals d).ctors.length := by
                  simp only [indDescToShape, List.length_map]; exact getCtorDescLt hc
                have hFamEq : T₁.indFam t lvlVals pvals = zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd
                    (indDescToShape T₀ lvlVals pvals d) hS := by
                  funext idx; rw [hT1Fam]; dsimp only; rw [if_neg hz, dif_pos hbnd, dif_pos hS]
                have hGet : (indDescToShape T₀ lvlVals pvals d).ctors[(⟨ci, hciLt⟩ : Fin _)] =
                    ctorDescToShape T₀ lvlVals pvals c :=
                  hGetCtorMap (ctorDescToShape T₀ lvlVals pvals) d.ctors ci c hc hciLt
                rw [dif_pos hS, dif_pos hciLt, hFamEq, ← hCtorS pvals c hcMem, ← hGet]
                exact zTypeIndCtorAt_curried_mem _ hbnd _ hS ⟨ci, hciLt⟩
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).2.2.2.1 val ci lvls c hc hlen hok
          · rw [if_neg hlt] at hd'; cases hd'
        recMem := fun val tag recLvls d' hd' hlen hok => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              let indLvls := recIndLvls d recLvls
              let indLvlVals := indLvls.map (evalLevel val)
              let motiveLvlVal := evalLevel val (recMotiveLvl d recLvls)
              let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
              have hIndLen := recIndLvlsLen d recLvls hlen
              have ⟨hP, hI, hCtorS, _⟩ := hAgreeD indLvlVals
              have hDescOk : IndDescLevelsOk val₀ 5 d :=
                indDescLevelsOkCongrVal (levelAtGetD val indLvls) (indInstLevelsOkToDesc hok.1)
              rw [semRecTypeEq T₁ val t d recLvls hwf hNoRec (hRetV_t val indLvls hok.1) (hValApp_t val indLvls)]
              rw [hT1RecVal]
              unfold indStepRecVal semRecDom
              rw [recIndLvlValsMap, recMotiveLvlValMap]
              dsimp only
              rw [← hP]
              by_cases hz : evalLevel val₀ d.resultLvl = 0
              · rw [if_pos hz]
                by_cases hm0 : motiveLvlVal = 0
                · rw [if_pos hm0]
                  have hBodyProp : ∀ pvals, ValidTel (semParamTel T₀ indLvlVals d) pvals →
                      ∀ motiveVal, motiveVal ∈ semMotiveDom T₁ indLvlVals motiveLvlVal t d pvals →
                      ∀ minorVals, ValidTel (semMinorTels T₁ indLvlVals t d pvals motiveVal 0 d.ctors) minorVals →
                      ∀ idxs, ValidTel (semIdxTel T₁ indLvlVals d pvals) idxs →
                      ∀ maj, maj ∈ T₁.indFam t indLvlVals pvals (zTuple idxs) →
                        semMotiveFn d.indices.length motiveVal (zTuple idxs) maj ∈ zPropU ∧
                        zStar ∈ semMotiveFn d.indices.length motiveVal (zTuple idxs) maj := by
                    intro pvals hpvals motiveVal hmotive minorVals hminors idxs hidxs maj hmaj
                    have hiLen : idxs.length = d.indices.length := by
                      have h := validTelLen hidxs; simpa [semIdxTel] using h
                    have hMotMem : semMotiveFn d.indices.length motiveVal (zTuple idxs) maj ∈ zPropU := by
                      unfold semMotiveFn; rw [zTupleUnpack_zTuple hiLen, zAppTel_append]
                      have h1 := zAppTel_mem (semIdxTel T₁ indLvlVals d pvals) hmotive hidxs
                      have h2 := zApp_mem h1 hmaj
                      rw [hm0] at h2; exact h2
                    refine ⟨hMotMem, ?_⟩
                    let S := indDescToShape T₀ indLvlVals pvals d
                    have hFamEq : T₁.indFam t indLvlVals pvals = zPropIndFamily S := by
                      funext idx; rw [hT1Fam]; dsimp only; rw [if_pos hz]
                    have hmajS : maj ∈ zPropIndFamily S (zTuple idxs) := hFamEq ▸ hmaj
                    have hMotS : ∀ idx p, p ∈ zPropIndFamily S idx →
                        semMotiveFn d.indices.length motiveVal idx p ∈ zPropU := by
                      intro idx p hp
                      have hpred := (zMemPropIndFamily.mp hp).2
                      obtain ⟨idxs', hidxs', hidxEq⟩ := propIndPredValidIdx hpvals (hRetV0 val indLvls hok.1) hpred
                      subst hidxEq
                      have hiLen' : idxs'.length = d.indices.length := by
                        have h := validTelLen hidxs'; simpa [semIdxTel] using h
                      unfold semMotiveFn; rw [zTupleUnpack_zTuple hiLen', zAppTel_append]
                      have h1 := zAppTel_mem (semIdxTel T₁ indLvlVals d pvals) hmotive (hI pvals ▸ hidxs')
                      have h2 := zApp_mem h1 (hFamEq.symm ▸ hp)
                      rw [hm0] at h2; exact h2
                    have hMinS : ∀ ci : Fin S.ctors.length,
                        minorVals.getD ci.val zEmpty ∈
                          zMinorType (zPropIndFamily S) (semMotiveFn d.indices.length motiveVal) (fun _ => zStar) (S.ctors[ci]) := by
                      intro ci
                      have hciLt : ci.val < d.ctors.length := by
                        have h := ci.isLt; simp only [S, indDescToShape, List.length_map] at h; exact h
                      obtain ⟨c, hcGet⟩ := hGetCtorOfLt d.ctors ci.val hciLt
                      have hcMem := getCtorDescMem hcGet
                      have hMem := validTelSemMinorTelsGet T₁ indLvlVals t d pvals motiveVal 0 d.ctors minorVals hminors ci.val c hcGet
                      simp only [Nat.zero_add, semMinorDom] at hMem
                      have hGet : S.ctors[ci] = ctorDescToShape T₀ indLvlVals pvals c :=
                        hGetCtorMap (ctorDescToShape T₀ indLvlVals pvals) d.ctors ci.val c hcGet ci.isLt
                      have hCtorZ : (fun allArgs => zAppTel (T₁.ctorVal t ci.val indLvlVals) (pvals ++ allArgs)) = (fun _ => zStar) := by
                        funext allArgs; rw [hT1CtorVal]; dsimp only; rw [if_pos hz, zAppTel_zStar]
                      rw [hFamEq, hCtorZ, ← hCtorS pvals c hcMem, ← hGet] at hMem
                      exact hMem
                    exact zPropInd_propElim_mem S (semMotiveFn d.indices.length motiveVal) hMotS
                      (fun ci => minorVals.getD ci.val zEmpty) hMinS (zTuple idxs) maj hmajS
                  have hPiProp : zPiTel (semParamTel T₀ indLvlVals d) (fun pvals =>
                      zPi (semMotiveDom T₁ indLvlVals motiveLvlVal t d pvals) (fun motiveVal =>
                        zPiTel (semMinorTels T₁ indLvlVals t d pvals motiveVal 0 d.ctors) (fun _ =>
                          zPiTel (semIdxTel T₁ indLvlVals d pvals) (fun idxs =>
                            zPi (T₁.indFam t indLvlVals pvals (zTuple idxs)) (fun maj =>
                              semMotiveFn d.indices.length motiveVal (zTuple idxs) maj))))) ∈ zPropU :=
                    zPiTel_mem_zPropU _ (fun pv hpv => zPi_mem_zPropU (fun mv hmv =>
                      zPiTel_mem_zPropU _ (fun mnv hmnv => zPiTel_mem_zPropU _ (fun idxs hidxs =>
                        zPi_mem_zPropU (fun maj hmaj => (hBodyProp pv hpv mv hmv mnv hmnv idxs hidxs maj hmaj).1)))))
                  have hLamMem := zLamTel_mem_zPiTel (semParamTel T₀ indLvlVals d) (fun pv hpv =>
                    zLam_mem_zPi (fun mv hmv => zLamTel_mem_zPiTel _ (fun mnv hmnv =>
                      zLamTel_mem_zPiTel _ (fun idxs hidxs => zLam_mem_zPi (fun maj hmaj =>
                        (hBodyProp pv hpv mv hmv mnv hmnv idxs hidxs maj hmaj).2)))))
                  exact zStar_mem_of_zPropU_inhabited hPiProp hLamMem
                · rw [if_neg hm0]
                  have hmotPos : 1 ≤ motiveLvlVal := Nat.pos_of_ne_zero hm0
                  cases hLargeElimSplit val recLvls hz hmotPos with
                  | inl hEmptyCtors =>
                    rw [hEmptyCtors]
                    refine zLamTel_mem_zPiTel _ (fun pvals _ => ?_)
                    rw [hMidMot]
                    refine zLam_mem_zPi (fun motiveVal _ => ?_)
                    have hMinNil : semMinorTels midT indLvlVals t d pvals zEmpty 0 [] =
                        semMinorTels T₁ indLvlVals t d pvals motiveVal 0 [] := rfl
                    rw [hMinNil]
                    refine zLamTel_mem_zPiTel _ (fun _ _ => ?_)
                    rw [← hI pvals]
                    refine zLamTel_mem_zPiTel _ (fun idxs _ => ?_)
                    have hFamMid : midT.indFam t indLvlVals pvals (zTuple idxs) = T₁.indFam t indLvlVals pvals (zTuple idxs) := by
                      rw [hT1Eq]
                    rw [hFamMid]
                    refine zLam_mem_zPi (fun maj hmaj => ?_)
                    have hFamEq : T₁.indFam t indLvlVals pvals (zTuple idxs) =
                        zPropIndFamily (indDescToShape T₀ indLvlVals pvals d) (zTuple idxs) := by
                      rw [hT1Fam]; dsimp only; rw [if_pos hz]
                    exact zPropEmpty_elim (indDescToShape T₀ indLvlVals pvals d)
                      (by simp [indDescToShape, hEmptyCtors]) (semMotiveFn d.indices.length motiveVal)
                      (zTuple idxs) maj (hFamEq ▸ hmaj)
                  | inr hSingle =>
                    obtain ⟨c, hOneCtor, hAllZero⟩ := hSingle
                    rw [hOneCtor]
                    refine zLamTel_mem_zPiTel _ (fun pvals hpvals => ?_)
                    rw [hMidMot]
                    refine zLam_mem_zPi (fun motiveVal _ => ?_)
                    rw [hMidMin indLvlVals pvals motiveVal [c] (by rw [hOneCtor]; intro _ h; exact h)]
                    refine zLamTel_mem_zPiTel _ (fun minorVals hminors => ?_)
                    rw [← hI pvals]
                    refine zLamTel_mem_zPiTel _ (fun idxs _ => ?_)
                    have hFamMid : midT.indFam t indLvlVals pvals (zTuple idxs) = T₁.indFam t indLvlVals pvals (zTuple idxs) := by
                      rw [hT1Eq]
                    rw [hFamMid]
                    refine zLam_mem_zPi (fun maj hmaj => ?_)
                    let S := indDescToShape T₀ indLvlVals pvals d
                    have hFamEq : T₁.indFam t indLvlVals pvals = zPropIndFamily S := by
                      funext idx; rw [hT1Fam]; dsimp only; rw [if_pos hz]
                    have hcMem : c ∈ d.ctors := by rw [hOneCtor]; exact List.mem_cons_self
                    have hPlainProp : CtorPlainProp (ctorDescToShape T₀ indLvlVals pvals c) :=
                      fieldsPlainPropOfTyped hM₀ [] c.fields [] rfl
                        (by simpa [plainFieldsCtx, padPlainVals] using semCtxSatParamTel hpvals)
                        ((hTyped val₀ hDescOk).2.2 c hcMem).1 hAllZero
                    have hMin0 : minorVals.getD 0 zEmpty ∈
                        zMinorType (zPropIndFamily S) (semMotiveFn d.indices.length motiveVal) (fun _ => zStar)
                          (ctorDescToShape T₀ indLvlVals pvals c) := by
                      have hm := validTelSingletonHead hminors
                      simp only [semMinorDom] at hm
                      have hCtorZ : (fun allArgs => zAppTel (T₁.ctorVal t 0 indLvlVals) (pvals ++ allArgs)) = (fun _ => zStar) := by
                        funext allArgs; rw [hT1CtorVal]; dsimp only; rw [if_pos hz, zAppTel_zStar]
                      rw [hFamEq, hCtorZ, ← hCtorS pvals c hcMem] at hm
                      exact hm
                    exact zPropSubsingleton_largeElim_mem S (ctorDescToShape T₀ indLvlVals pvals c)
                      (by simp [S, indDescToShape, hOneCtor]) hPlainProp
                      (semMotiveFn d.indices.length motiveVal) (minorVals.getD 0 zEmpty) hMin0
                      (zTuple idxs) maj (hFamEq ▸ hmaj)
              · rw [if_neg hz]
                have hpos : 1 ≤ evalLevel val₀ d.resultLvl := Nat.pos_of_ne_zero hz
                have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 5 := ⟨hpos, hDescOk.1⟩
                rw [dif_pos hbnd]
                refine zLamTel_mem_zPiTel _ (fun pvals hpvals => ?_)
                rw [hMidMot]
                refine zLam_mem_zPi (fun motiveVal _ => ?_)
                rw [hMidMin indLvlVals pvals motiveVal d.ctors (fun _ h => h)]
                refine zLamTel_mem_zPiTel _ (fun minorVals hminors => ?_)
                rw [← hI pvals]
                refine zLamTel_mem_zPiTel _ (fun idxs _ => ?_)
                have hFamMid : midT.indFam t indLvlVals pvals (zTuple idxs) = T₁.indFam t indLvlVals pvals (zTuple idxs) := by
                  rw [hT1Eq]
                rw [hFamMid]
                refine zLam_mem_zPi (fun maj hmaj => ?_)
                let S := indDescToShape T₀ indLvlVals pvals d
                have hS := hShapeSmall val indLvls hok.1 hpos pvals hpvals
                rw [dif_pos hS]
                have hFamEq : T₁.indFam t indLvlVals pvals = zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS := by
                  funext idx; rw [hT1Fam]; dsimp only; rw [if_neg hz, dif_pos hbnd, dif_pos hS]
                have hMinS : ∀ ci : Fin S.ctors.length,
                    minorVals.getD ci.val zEmpty ∈
                      zMinorType (zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS)
                        (semMotiveFn d.indices.length motiveVal) (fun args => zTag ci.val (zTuple args)) (S.ctors[ci]) := by
                  intro ci
                  have hciLt : ci.val < d.ctors.length := by
                    have h := ci.isLt; simp only [S, indDescToShape, List.length_map] at h; exact h
                  obtain ⟨c, hcGet⟩ := hGetCtorOfLt d.ctors ci.val hciLt
                  have hcMem := getCtorDescMem hcGet
                  have hMem := validTelSemMinorTelsGet T₁ indLvlVals t d pvals motiveVal 0 d.ctors minorVals hminors ci.val c hcGet
                  simp only [Nat.zero_add, semMinorDom] at hMem
                  have hGet : S.ctors[ci] = ctorDescToShape T₀ indLvlVals pvals c :=
                    hGetCtorMap (ctorDescToShape T₀ indLvlVals pvals) d.ctors ci.val c hcGet ci.isLt
                  rw [hFamEq, ← hCtorS pvals c hcMem, ← hGet] at hMem
                  have hCtorCongr := zMinorTypeCongrCtor (zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS)
                    (semMotiveFn d.indices.length motiveVal) (S.ctors[ci])
                    (ctor₁ := fun allArgs => zAppTel (T₁.ctorVal t ci.val indLvlVals) (pvals ++ allArgs))
                    (ctor₂ := fun args => zTag ci.val (zTuple args)) (fun args hArgs => by
                      dsimp only
                      rw [zAppTel_append, hT1CtorVal]; dsimp only
                      rw [if_neg hz, dif_pos hbnd, zAppTel_zLamTel _ hpvals, dif_pos hS, dif_pos ci.isLt]
                      exact zTypeIndCtorAt_apply _ hbnd S hS ci args hArgs)
                  exact hCtorCongr ▸ hMem
                exact zTypeIndRecAt_mem _ hbnd S hS (semMotiveFn d.indices.length motiveVal)
                  (fun ci => minorVals.getD ci.val zEmpty) hMinS (zTuple idxs) maj (hFamEq ▸ hmaj)
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).2.2.2.2.1 val recLvls hlen hok
          · rw [if_neg hlt] at hd'; cases hd'
        indStarFree := fun val tag lvls d' hd' hlen hok hpos pvals idx => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              rw [hT1Fam]; dsimp only
              have hne0 : evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl ≠ 0 :=
                Nat.ne_of_gt hpos
              rw [if_neg hne0]
              have hDescOk : IndDescLevelsOk (fun p => (lvls.map (evalLevel val)).getD p 0) 5 d :=
                indDescLevelsOkCongrVal (levelAtGetD val lvls) (indInstLevelsOkToDesc hok)
              have hbnd : 1 ≤ evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl ∧
                  evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl ≤ 5 := ⟨hpos, hDescOk.1⟩
              rw [dif_pos hbnd]
              by_cases hS : IndShapeSmall (zU (evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl))
                  (indDescToShape T₀ (lvls.map (evalLevel val)) pvals d)
              · rw [dif_pos hS]
                exact zStarNotMemTypeIndFamilyAt _ hbnd _ hS idx
              · rw [dif_neg hS]; exact zNotMemEmpty zStar
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).2.2.2.2.2.1 val lvls hlen hok hpos pvals idx
          · rw [if_neg hlt] at hd'; cases hd'
        indIotaType := fun val tag ci recLvls d' c hd' hc hlen hok hpos => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              dsimp only
              intro pvals motiveVal minorVals fieldVals hpvals hmotive hminors hfields
              let indLvls := recIndLvls d recLvls
              let indLvlVals := indLvls.map (evalLevel val)
              let recLvlVals := recLvls.map (evalLevel val)
              let motiveLvlVal := evalLevel val (recMotiveLvl d recLvls)
              let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
              have ⟨hP, hI, hCtorS, _⟩ := hAgreeD indLvlVals
              have hpvals0 : ValidTel (semParamTel T₀ indLvlVals d) pvals := hP.symm ▸ hpvals
              have hDescOk : IndDescLevelsOk val₀ 5 d :=
                indDescLevelsOkCongrVal (levelAtGetD val indLvls) (indInstLevelsOkToDesc hok.1)
              have hne0 : evalLevel val₀ d.resultLvl ≠ 0 := Nat.ne_of_gt hpos
              have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 5 := ⟨hpos, hDescOk.1⟩
              let S := indDescToShape T₀ indLvlVals pvals d
              have hS := hShapeSmall val indLvls hok.1 hpos pvals hpvals0
              have hcMem := getCtorDescMem hc
              have hciLt : ci < S.ctors.length := by
                simp only [S, indDescToShape, List.length_map]; exact getCtorDescLt hc
              have hGet : S.ctors[(⟨ci, hciLt⟩ : Fin _)] = ctorDescToShape T₀ indLvlVals pvals c :=
                hGetCtorMap (ctorDescToShape T₀ indLvlVals pvals) d.ctors ci c hc hciLt
              have hFamEq : T₁.indFam t indLvlVals pvals = zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS := by
                funext idx; rw [hT1Fam]; dsimp only; rw [if_neg hne0, dif_pos hbnd, dif_pos hS]
              have hfields0 : CtorArgsValid (zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS)
                  (S.ctors[(⟨ci, hciLt⟩ : Fin _)]) fieldVals := by
                rw [hGet, ← hFamEq, hCtorS pvals c hcMem]; exact hfields
              have hfieldsLen : fieldVals.length = c.fields.length := by
                have aux : ∀ (fam : ZFCSet.{5} → ZFCSet.{5}) (fs : List FieldShape) (pv args : List ZFCSet.{5}),
                    CtorFieldsValid fam fs pv args → args.length = fs.length := by
                  intro fam fs; induction fs with
                  | nil => intro _ args h; cases args with | nil => rfl | cons _ _ => exact h.elim
                  | cons f rest ihf =>
                    intro pv args h; cases args with
                    | nil => cases f <;> exact h.elim
                    | cons a args => cases f <;> exact congrArg Nat.succ (ihf _ args h.2)
                have h := aux _ _ [] fieldVals hfields
                simpa [ctorDescToShape, descFieldsToShapesLen] using h
              have hCtorAppEq : zAppTel (T₁.ctorVal t ci indLvlVals) (pvals ++ fieldVals) =
                  zTag ci (zTuple fieldVals) := by
                rw [zAppTel_append, hT1CtorVal]; dsimp only
                rw [if_neg hne0, dif_pos hbnd, zAppTel_zLamTel _ hpvals0, dif_pos hS, dif_pos hciLt]
                exact zTypeIndCtorAt_apply _ hbnd S hS ⟨ci, hciLt⟩ fieldVals hfields0
              have hSatFull : SemCtxSat T₁ val₀ (plainFieldsCtx c.fields (telCtx d.params []))
                  ((padPlainVals c.fields (extractPlainDescVals c.fields fieldVals)).reverse ++ pvals.reverse) := by
                have h := semCtxSatPlainFieldsOfCtorValid (T := T₁) (val₀ := val₀) (d := d)
                  [] c.fields [] fieldVals rfl
                  (by simp only [plainFieldsCtx, padPlainVals, List.reverse_nil, List.nil_append]; exact semCtxSatParamTel hpvals) hfields
                simpa using h
              have hRetValid : ValidTel (semIdxTel T₀ indLvlVals d pvals)
                  (c.retIndices.map (semTm T₁ val₀
                    ((padPlainVals c.fields (extractPlainDescVals c.fields fieldVals)).reverse ++ pvals.reverse))) := by
                rw [hI pvals]
                exact (hRetV_t val indLvls hok.1 pvals hpvals c hcMem).2
                  (extractPlainDescVals c.fields fieldVals) (extractPlainDescValsLen c.fields fieldVals hfieldsLen) hSatFull
              have hRecPrefReduce : ∀ (idxs : List ZFCSet.{5}) (maj : ZFCSet.{5}),
                  ValidTel (semIdxTel T₀ indLvlVals d pvals) idxs →
                  maj ∈ zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS (zTuple idxs) →
                  zAppTel (zAppTel (T₁.recVal t recLvlVals) (pvals ++ [motiveVal] ++ minorVals)) (idxs ++ [maj]) =
                  zTypeIndRecAt (evalLevel val₀ d.resultLvl) hbnd S hS (fun cj => minorVals.getD cj.val zEmpty) (zTuple idxs) maj := by
                intro idxs maj hidxs hmaj
                rw [hT1RecVal]
                unfold indStepRecVal
                rw [recIndLvlValsMap, recMotiveLvlValMap]; dsimp only
                rw [if_neg hne0, dif_pos hbnd]
                rw [zAppTel_append, zAppTel_append, zAppTel_append,
                    zAppTel_zLamTel _ hpvals0]
                have hMotMid : motiveVal ∈ semMotiveDom midT indLvlVals motiveLvlVal t d pvals :=
                  (hMidMot indLvlVals motiveLvlVal pvals).symm ▸ hmotive
                have hMinMid : ValidTel (semMinorTels midT indLvlVals t d pvals motiveVal 0 d.ctors) minorVals :=
                  (hMidMin indLvlVals pvals motiveVal d.ctors (fun _ h => h)).symm ▸ hminors
                change zAppTel (zAppTel (zAppTel (zApp (zLam _ _) motiveVal) minorVals) idxs) [maj] = _
                rw [zBeta hMotMid, zAppTel_zLamTel _ hMinMid, zAppTel_zLamTel _ hidxs]
                change zApp (zLam (midT.indFam t indLvlVals pvals (zTuple idxs)) _) maj = _
                have hFamMid : midT.indFam t indLvlVals pvals (zTuple idxs) =
                    zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS (zTuple idxs) := by
                  have h1 : midT.indFam t indLvlVals pvals (zTuple idxs) = T₁.indFam t indLvlVals pvals (zTuple idxs) := by rw [hT1Eq]
                  rw [h1, hFamEq]
                rw [zBeta (hFamMid.symm ▸ hmaj), dif_pos hS]
              have hRetEqS : (S.ctors[(⟨ci, hciLt⟩ : Fin _)]).retIdx (extractPlainVals (S.ctors[(⟨ci, hciLt⟩ : Fin _)]).fields fieldVals) =
                  zTuple (c.retIndices.map (semTm T₁ val₀
                    ((padPlainVals c.fields (extractPlainDescVals c.fields fieldVals)).reverse ++ pvals.reverse))) := by
                rw [hGet]
                unfold ctorDescToShape
                rw [extractPlainValsDescEq T₀ val₀ pvals [] c.fields fieldVals]
                have hCtorWf : ctorDescWfBool t d.univParams d.params.length d.indices.length c = true := by
                  have aux : ∀ cs, ctorsDescWfBool t d.univParams d.params.length d.indices.length cs = true →
                      c ∈ cs → ctorDescWfBool t d.univParams d.params.length d.indices.length c = true := by
                    intro cs; induction cs with
                    | nil => intro _ hm; cases hm
                    | cons c₀ rest ihc =>
                      intro hcw hm; have ⟨hc0, hr⟩ := boolAndTrue hcw
                      cases hm with | head => exact hc0 | tail _ hmr => exact ihc hr hmr
                  exact aux d.ctors hwf.ctorsWf hcMem
                have ⟨h1234, _⟩ := boolAndTrue hCtorWf
                have ⟨_, hRetInd⟩ := boolAndTrue h1234
                exact congrArg zTuple (tmListAgreeSem hIndLt (fun cid _ => hConstEq cid) val₀ _ hRetInd (fun _ _ => trivial))
              have hCtorMem : zTag ci (zTuple fieldVals) ∈
                  zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS
                    (zTuple (c.retIndices.map (semTm T₁ val₀
                      ((padPlainVals c.fields (extractPlainDescVals c.fields fieldVals)).reverse ++ pvals.reverse)))) := by
                rw [← hRetEqS]
                exact zTypeIndCtorAt_mem _ hbnd S hS ⟨ci, hciLt⟩ fieldVals hfields0
              rw [hCtorAppEq, hRecPrefReduce _ _ hRetValid hCtorMem, ← hRetEqS,
                  zTypeIndRecAt_iota _ hbnd S hS (fun cj => minorVals.getD cj.val zEmpty) ⟨ci, hciLt⟩ fieldVals hfields0]
              congr 1; congr 1
              rw [hGet, hCtorS pvals c hcMem]
              have hcNoRec := List.all_eq_true.mp hNoRec c hcMem
              exact zBuildRecIhsEqSemBuildIhs T₁ indLvlVals c pvals fieldVals
                (zAppTel (T₁.recVal t recLvlVals) (pvals ++ [motiveVal] ++ minorVals))
                (zTypeIndRecAt (evalLevel val₀ d.resultLvl) hbnd S hS (fun cj => minorVals.getD cj.val zEmpty))
                hfieldsLen (boolAndTrue hcNoRec).1 (fun j bs ri hopt bvals hbvals => by
                  have ⟨hSatJ, hFnMem⟩ := ctorFieldsValidGetRec (T := T₁) (val₀ := val₀) (d := d)
                    [] c.fields [] fieldVals j bs ri rfl
                    (by simp only [plainFieldsCtx, padPlainVals, List.reverse_nil, List.nil_append]; exact semCtxSatParamTel hpvals) hfields hopt
                  simp only [List.nil_append] at hSatJ hFnMem
                  have hTakeLen : (uTake j fieldVals).length = (listTake j c.fields).length := by
                    have hjLt : j < c.fields.length := by
                      have h := hListTakeLenOfGetOpt c.fields j _ hopt
                      have aux : ∀ {α : Type} (xs : List α) (k : Nat) (x : α), listGetOpt xs k = some x → k < xs.length := by
                        intro α xs; induction xs with
                        | nil => intro _ _ h; cases h
                        | cons _ rest ihx =>
                          intro k x h; cases k with
                          | zero => exact Nat.zero_lt_succ _
                          | succ k' => exact Nat.succ_lt_succ (ihx k' x h)
                      exact aux c.fields j _ hopt
                    rw [uTakeLenLe j fieldVals (by rw [hfieldsLen]; exact Nat.le_of_lt hjLt),
                        hListTakeLenOfGetOpt c.fields j _ hopt]
                  have hRIdxsValid : ValidTel (semIdxTel T₀ indLvlVals d pvals)
                      (ri.map (semTm T₁ val₀ (bvals.reverse ++ (padPlainVals (listTake j c.fields)
                        (extractPlainDescVals (listTake j c.fields) (uTake j fieldVals))).reverse ++ pvals.reverse))) := by
                    rw [hI pvals]
                    exact (hRetV_t val indLvls hok.1 pvals hpvals c hcMem).1 j bs ri hopt
                      (extractPlainDescVals (listTake j c.fields) (uTake j fieldVals)) bvals
                      (extractPlainDescValsLen (listTake j c.fields) (uTake j fieldVals) hTakeLen) hSatJ hbvals
                  have hAppMem : zAppTel (fieldVals.getD j zEmpty) bvals ∈
                      zTypeIndFamilyAt (evalLevel val₀ d.resultLvl) hbnd S hS
                        (zTuple (ri.map (semTm T₁ val₀ (bvals.reverse ++ (padPlainVals (listTake j c.fields)
                          (extractPlainDescVals (listTake j c.fields) (uTake j fieldVals))).reverse ++ pvals.reverse)))) := by
                    rw [← hFamEq]
                    exact zAppTel_mem _ hFnMem hbvals
                  exact (hRecPrefReduce _ _ hRIdxsValid hAppMem).symm)
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).2.2.2.2.2.2.1 val ci recLvls c hc hlen hok hpos
          · rw [if_neg hlt] at hd'; cases hd'
        indIotaPropLarge := fun val tag ci recLvls d' c hd' hc hlen hok hres0 hmotPos => by
          unfold envBelow at hd'
          by_cases hlt : tag < t + 1
          · rw [if_pos hlt] at hd'
            cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
            | inl heq =>
              subst tag; rw [hdt] at hd'; cases Option.some.inj hd'
              dsimp only
              intro pvals motiveVal minorVals idxs maj hpvals hmotive hminors hidxs hmaj
              let indLvls := recIndLvls d recLvls
              let indLvlVals := indLvls.map (evalLevel val)
              let recLvlVals := recLvls.map (evalLevel val)
              let motiveLvlVal := evalLevel val (recMotiveLvl d recLvls)
              let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
              have ⟨hP, hI, hCtorS, _⟩ := hAgreeD indLvlVals
              have hpvals0 : ValidTel (semParamTel T₀ indLvlVals d) pvals := hP.symm ▸ hpvals
              have hDescOk : IndDescLevelsOk val₀ 5 d :=
                indDescLevelsOkCongrVal (levelAtGetD val indLvls) (indInstLevelsOkToDesc hok.1)
              cases hLargeElimSplit val recLvls hres0 hmotPos with
              | inl hEmptyCtors => rw [hEmptyCtors] at hc; cases hc
              | inr hSingle =>
                obtain ⟨c₀, hOneCtor, hAllZero⟩ := hSingle
                have hci0 : ci = 0 ∧ c = c₀ := by
                  rw [hOneCtor] at hc
                  cases ci with
                  | zero => exact ⟨rfl, (Option.some.inj hc).symm⟩
                  | succ k => cases k <;> cases hc
                obtain ⟨hciEq, hcEq⟩ := hci0
                subst hciEq; subst hcEq
                let S := indDescToShape T₀ indLvlVals pvals d
                have hFamEq : T₁.indFam t indLvlVals pvals = zPropIndFamily S := by
                  funext idx; rw [hT1Fam]; dsimp only; rw [if_pos hres0]
                have hcMem : c ∈ d.ctors := by rw [hOneCtor]; exact List.mem_cons_self
                have hPlainProp0 : CtorPlainProp (ctorDescToShape T₀ indLvlVals pvals c) :=
                  fieldsPlainPropOfTyped hM₀ [] c.fields [] rfl
                    (by simpa [plainFieldsCtx, padPlainVals] using semCtxSatParamTel hpvals0)
                    ((hTyped val₀ hDescOk).2.2 c hcMem).1 hAllZero
                have hPred : PropIndPred S (zTuple idxs) := (zMemPropIndFamily.mp (hFamEq ▸ hmaj)).2
                have hRecEmptyShape := propSubsingletonRecEmpty S (ctorDescToShape T₀ indLvlVals pvals c)
                  (by simp [S, indDescToShape, hOneCtor]) hPlainProp0 hPred
                refine ⟨hOneCtor, rfl, fun idx => hFamEq ▸ zPropIndFamily_mem_zPropU S idx,
                        hCtorS pvals c hcMem ▸ hPlainProp0, ?_, ?_⟩
                · intro j bs ri hopt
                  have hShapeGet : uGetOpt (ctorDescToShape T₀ indLvlVals pvals c).fields j =
                      some (descFieldToShape T₀ val₀ pvals (listTake j c.fields) (.recField bs ri)) := by
                    have aux : ∀ (pre fs : List DescField) (k : Nat),
                        listGetOpt fs k = some (.recField bs ri) →
                        uGetOpt (descFieldsToShapes T₀ val₀ pvals pre fs) k =
                          some (descFieldToShape T₀ val₀ pvals (pre ++ listTake k fs) (.recField bs ri)) := by
                      intro pre fs; induction fs generalizing pre with
                      | nil => intro _ h; cases h
                      | cons f rest ihf =>
                        intro k h; cases k with
                        | zero =>
                          cases Option.some.inj h
                          simp only [listTake, List.append_nil]; rfl
                        | succ k' =>
                          have hstep := ihf (pre ++ [f]) k' h
                          simpa [listTake, List.append_assoc] using hstep
                    simpa [ctorDescToShape] using aux [] c.fields j hopt
                  have hTakePlain : countPlainFields (uTake j (ctorDescToShape T₀ indLvlVals pvals c).fields) =
                      countPlainDescFields (listTake j c.fields) := by
                    have aux : ∀ (pre fs : List DescField) (k : Nat),
                        countPlainFields (uTake k (descFieldsToShapes T₀ val₀ pvals pre fs)) =
                        countPlainDescFields (listTake k fs) := by
                      intro pre fs; induction fs generalizing pre with
                      | nil => intro k; cases k <;> rfl
                      | cons f rest ihf =>
                        intro k; cases k with
                        | zero => rfl
                        | succ k' =>
                          cases f with
                          | plain ty l => exact congrArg Nat.succ (ihf (pre ++ [.plain ty l]) k')
                          | recField bs' ri' => exact ihf (pre ++ [.recField bs' ri']) k'
                    exact aux [] c.fields j
                  have ⟨hneMap, hno⟩ := hRecEmptyShape j _ _ hShapeGet
                  refine ⟨fun hnil => hneMap (by simp [hnil]), fun ⟨bv, hbv⟩ => hno ⟨bv, ?_⟩⟩
                  rw [hTakePlain]
                  have hCtorWf : ctorDescWfBool t d.univParams d.params.length d.indices.length c = true := by
                    have h := hwf.ctorsWf; rw [hOneCtor] at h; exact (boolAndTrue h).1
                  have ⟨h1234, _⟩ := boolAndTrue hCtorWf
                  have ⟨h123, _⟩ := boolAndTrue h1234
                  have ⟨h12, _⟩ := boolAndTrue h123
                  have ⟨hFieldsWf, _⟩ := boolAndTrue h12
                  have hfw := descFieldsWfBoolGet t d.univParams d.indices.length d.params.length c.fields hFieldsWf j _ hopt
                  have ⟨hf1234, _⟩ := boolAndTrue hfw
                  have ⟨hf123, _⟩ := boolAndTrue hf1234
                  have ⟨hf12, _⟩ := boolAndTrue hf123
                  have ⟨hBindWf, _⟩ := boolAndTrue hf12
                  have hBsEq := telAgreeSem hIndLt (fun cid _ => hConstEq cid) val₀ hBindWf (fun _ _ => trivial)
                    (fun acc => acc.reverse ++ (padPlainVals (listTake j c.fields)
                      (List.replicate (countPlainDescFields (listTake j c.fields)) zStar)).reverse ++ pvals.reverse)
                  have hGoalEq : List.map (fun B xs => B (List.replicate (countPlainDescFields (listTake j c.fields)) zStar) xs)
                      ((bs.map Prod.fst).map (fun bTy (plainVals bvals : List ZFCSet.{5}) =>
                        semTm T₀ val₀ (bvals.reverse ++ (padPlainVals (listTake j c.fields) plainVals).reverse ++ pvals.reverse) bTy)) =
                      (bs.map Prod.fst).map (fun ty (acc : List ZFCSet.{5}) =>
                        semTm T₀ val₀ (acc.reverse ++ (padPlainVals (listTake j c.fields)
                          (List.replicate (countPlainDescFields (listTake j c.fields)) zStar)).reverse ++ pvals.reverse) ty) := by
                    simp only [List.map_map]; rfl
                  rw [hGoalEq, hBsEq]
                  exact hbv
                · rw [hT1RecVal]
                  unfold indStepRecVal
                  rw [recIndLvlValsMap, recMotiveLvlValMap]; dsimp only
                  rw [if_pos hres0, if_neg (Nat.ne_of_gt hmotPos), hOneCtor]
                  rw [zAppTel_append, zAppTel_append, zAppTel_append, zAppTel_zLamTel _ hpvals0]
                  have hMotMid : motiveVal ∈ semMotiveDom midT indLvlVals motiveLvlVal t d pvals :=
                    (hMidMot indLvlVals motiveLvlVal pvals).symm ▸ hmotive
                  have hMinMid : ValidTel (semMinorTels midT indLvlVals t d pvals motiveVal 0 [c]) minorVals := by
                    rw [hOneCtor] at hminors
                    exact (hMidMin indLvlVals pvals motiveVal [c] (by rw [hOneCtor]; intro _ h; exact h)).symm ▸ hminors
                  change zAppTel (zAppTel (zAppTel (zApp (zLam _ _) motiveVal) minorVals) idxs) [maj] = _
                  rw [zBeta hMotMid, zAppTel_zLamTel _ hMinMid, zAppTel_zLamTel _ (hI pvals ▸ hidxs)]
                  change zApp (zLam (midT.indFam t indLvlVals pvals (zTuple idxs)) _) maj = _
                  have hFamMid : midT.indFam t indLvlVals pvals (zTuple idxs) = T₁.indFam t indLvlVals pvals (zTuple idxs) := by
                    rw [hT1Eq]
                  rw [zBeta (hFamMid.symm ▸ hmaj)]
                  unfold zPropSubsingletonRec ctorDescToShape
                  rw [descFieldsToShapesLen, countRecFieldsDescEq]
            | inr hlt' =>
              have hd0 : envBelow t env tag = some d' := by unfold envBelow; rw [if_pos hlt']; exact hd'
              exact (semModelOkIndTransport hM₀ hd0 (fun t' ht' => hIndLt t' (Nat.lt_of_le_of_lt ht' hlt'))
                (fun cid _ => hConstEq cid) (fun _ _ => trivial)).2.2.2.2.2.2.2 val ci recLvls c hc hlen hok hres0 hmotPos
          · rw [if_neg hlt] at hd'; cases hd' }

/-- Inner rank induction: `constTables sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t r`
    is a sound semantic model for `(envBelow t env, sigBelowTagRank sig t (sigRankOf hSig) r)`. -/
private theorem constTablesModelOk {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig)
    (t : Nat)
    (hBase : SemModelOk (indTables env sig (sigRankOf hSig) t) (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) 0)) :
    ∀ r, SemModelOk (constTables sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t r)
      (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) r) := by
  intro r
  induction r with
  | zero => exact hBase
  | succ r ih =>
    let baseT := indTables env sig (sigRankOf hSig) t
    let T_r := constTables sig (sigRankOf hSig) baseT t r
    let T_s := constTables sig (sigRankOf hSig) baseT t (r + 1)
    have hIndEq : ∀ tag,
        T_r.indFam tag = T_s.indFam tag ∧ T_r.indVal tag = T_s.indVal tag ∧
        T_r.ctorVal tag = T_s.ctorVal tag ∧ T_r.recVal tag = T_s.recVal tag := fun tag => by
      have h1 := constTablesIndEq sig (sigRankOf hSig) baseT t r
      have h2 := constTablesIndEq sig (sigRankOf hSig) baseT t (r + 1)
      rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hConstNeR : ∀ cid, (sigRankOf hSig) cid ≠ r → T_r.constVal cid = T_s.constVal cid := by
      intro cid hne
      funext lvlVals
      change T_r.constVal cid lvlVals =
        if ConstDepsInTag sig t cid ∧ (sigRankOf hSig) cid = r then _ else T_r.constVal cid lvlVals
      rw [if_neg (fun h => hne h.2)]
    have hConstPrevTag : ∀ tag, tag < t → ∀ cid, ConstDepsInTag sig tag cid →
        T_r.constVal cid = T_s.constVal cid := by
      intro tag htag cid hDeps
      cases t with
      | zero => exact (Nat.not_lt_zero _ htag).elim
      | succ t' =>
        have hDeps' : ConstDepsInTag sig t' cid := constDepsInTagMono (Nat.le_of_lt_succ htag) hDeps
        have h1 := constTablesPreservesPrevTagConsts (env := env) (sigRankLtOf hSig) t' r cid hDeps'
        have h2 := constTablesPreservesPrevTagConsts (env := env) (sigRankLtOf hSig) t' (r + 1) cid hDeps'
        exact h1.trans h2.symm
    have hTransTag : ∀ tag d, envBelow t env tag = some d →
        (∀ t', t' ≤ tag → T_r.indFam t' = T_s.indFam t' ∧ T_r.indVal t' = T_s.indVal t' ∧
          T_r.ctorVal t' = T_s.ctorVal t' ∧ T_r.recVal t' = T_s.recVal t') ∧
        (∀ cid, ConstDepsInTag sig tag cid → T_r.constVal cid = T_s.constVal cid) ∧
        (∀ cid, indDescMentionsConst cid d = true → ConstDepsInTag sig tag cid) := by
      intro tag d hd
      have hlt : tag < t := by
        unfold envBelow at hd
        by_cases h : tag < t
        · exact h
        · rw [if_neg h] at hd; cases hd
      have hd0 : env tag = some d := by unfold envBelow at hd; rw [if_pos hlt] at hd; exact hd
      exact ⟨fun t' _ => hIndEq t', hConstPrevTag tag hlt, hEnv.indConstDeps tag d hd0⟩
    have hConstStep : ∀ val id ls ty,
        (sigBelowTagRank sig t (sigRankOf hSig) (r + 1)).tyOf id = some ty →
        ls.length = sig.arity id → sig.wallOf id = WallMask.li →
        ConstInstLevelsOk val 5 (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) (r + 1)) id ls →
        T_s.constVal id (ls.map (evalLevel val)) ∈ semTm T_s val [] (instUnivTm (levelAt ls) ty) ∧
        (∀ body, (sigBelowTagRank sig t (sigRankOf hSig) (r + 1)).defOf id = some body →
          T_s.constVal id (ls.map (evalLevel val)) = semTm T_s val [] (instUnivTm (levelAt ls) body)) := by
      intro val id ls ty hty hlen hwall hok
      have hCond : ConstDepsInTag sig t id ∧ (sigRankOf hSig) id < r + 1 := by
        unfold sigBelowTagRank at hty; dsimp only at hty
        by_cases hc : ConstDepsInTag sig t id ∧ (sigRankOf hSig) id < r + 1
        · exact hc
        · rw [if_neg hc] at hty; cases hty
      have hty0 : sig.tyOf id = some ty := by
        unfold sigBelowTagRank at hty; dsimp only at hty; rw [if_pos hCond] at hty; exact hty
      have hSubR : (∀ i ty', (sigBelowTagRank sig t (sigRankOf hSig) r).tyOf i = some ty' →
            (sigBelowTagRank sig t (sigRankOf hSig) (r + 1)).tyOf i = some ty') ∧
          (∀ i b', (sigBelowTagRank sig t (sigRankOf hSig) r).defOf i = some b' →
            (sigBelowTagRank sig t (sigRankOf hSig) (r + 1)).defOf i = some b') := by
        refine ⟨fun i ty' h => ?_, fun i b' h => ?_⟩
        · unfold sigBelowTagRank at h ⊢; dsimp only at h ⊢
          by_cases hc : ConstDepsInTag sig t i ∧ (sigRankOf hSig) i < r
          · rw [if_pos hc] at h; rw [if_pos ⟨hc.1, Nat.lt_succ_of_lt hc.2⟩]; exact h
          · rw [if_neg hc] at h; cases h
        · unfold sigBelowTagRank at h ⊢; dsimp only at h ⊢
          by_cases hc : ConstDepsInTag sig t i ∧ (sigRankOf hSig) i < r
          · rw [if_pos hc] at h; rw [if_pos ⟨hc.1, Nat.lt_succ_of_lt hc.2⟩]; exact h
          · rw [if_neg hc] at h; cases h
      have hOkSig : ∀ body, sig.defOf id = some body →
          TmInstOk (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) (r + 1))
            (fun p => evalLevel val (levelAt ls p)) 5 body := fun body hdef0 =>
        hok.2.2 body (by unfold sigBelowTagRank; dsimp only; rw [if_pos hCond]; exact hdef0)
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hCond.2) with
      | inr hltR =>
        have htyR : (sigBelowTagRank sig t (sigRankOf hSig) r).tyOf id = some ty := by
          unfold sigBelowTagRank; dsimp only; rw [if_pos ⟨hCond.1, hltR⟩]; exact hty0
        have hokR : ConstInstLevelsOk val 5 (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) r) id ls :=
          constInstLevelsOkAntimono (fun _ _ h => h) hSubR.1 hSubR.2 hok
        have hEqVal : T_s.constVal id = T_r.constVal id := (hConstNeR id (Nat.ne_of_lt hltR)).symm
        have hTyInd : tmIndsLt t ty = true := by
          cases hCond.1 with | mk _ h1 _ _ _ => exact h1 ty hty0
        have hTyAgree : semTm T_r val [] (instUnivTm (levelAt ls) ty) =
            semTm T_s val [] (instUnivTm (levelAt ls) ty) := by
          rw [semTmInstUniv, semTmInstUniv]
          exact semTmAgree _ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := fun c => (sigRankOf hSig) c ≠ r)
            (fun tag _ => hIndEq tag) hConstNeR hTyInd (fun c hc =>
              Nat.ne_of_lt (Nat.lt_trans ((sigRankLtOf hSig) id ty (.inl hty0) c hc) hltR)))
        refine ⟨by rw [hEqVal, ← hTyAgree]; exact ih.constMem val id ls ty htyR hlen hwall hokR, ?_⟩
        intro body hdef
        have hdef0 : sig.defOf id = some body := by
          unfold sigBelowTagRank at hdef; dsimp only at hdef; rw [if_pos hCond] at hdef; exact hdef
        have hdefR : (sigBelowTagRank sig t (sigRankOf hSig) r).defOf id = some body := by
          unfold sigBelowTagRank; dsimp only; rw [if_pos ⟨hCond.1, hltR⟩]; exact hdef0
        have hBodyInd : tmIndsLt t body = true := by
          cases hCond.1 with | mk _ _ _ h2 _ => exact h2 body hdef0
        have hBodyAgree : semTm T_r val [] (instUnivTm (levelAt ls) body) =
            semTm T_s val [] (instUnivTm (levelAt ls) body) := by
          rw [semTmInstUniv, semTmInstUniv]
          exact semTmAgree _ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := fun c => (sigRankOf hSig) c ≠ r)
            (fun tag _ => hIndEq tag) hConstNeR hBodyInd (fun c hc =>
              Nat.ne_of_lt (Nat.lt_trans ((sigRankLtOf hSig) id body (.inr hdef0) c hc) hltR)))
        rw [hEqVal, ← hBodyAgree]
        exact ih.constDefEq val id ls ty body htyR hdefR hlen hwall hokR
      | inl hEqR =>
        have hexDef : ∃ body, sig.defOf id = some body := by
          cases hdef0 : sig.defOf id with
          | none => exact (hSig.sigWf.noAxiomLi id ty hty0 hdef0 hwall).elim
          | some body => exact ⟨body, rfl⟩
        obtain ⟨body, hdef0⟩ := hexDef
        let lvlVals := ls.map (evalLevel val)
        let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
        have hsub : ∀ p, evalLevel val (levelAt ls p) = val₀ p := levelAtGetD val ls
        have hValAt : T_s.constVal id lvlVals = semTm T_r val₀ [] body := by
          have h := constTablesAtRank sig (sigRankOf hSig) baseT t id hCond.1 lvlVals
          rw [hEqR] at h
          rw [h, hdef0]
        have hBodyInd : tmIndsLt t body = true := by
          cases hCond.1 with | mk _ _ _ h2 _ => exact h2 body hdef0
        have hTyInd : tmIndsLt t ty = true := by
          cases hCond.1 with | mk _ h1 _ _ _ => exact h1 ty hty0
        have hBodyAgree : semTm T_r val₀ [] body = semTm T_s val [] (instUnivTm (levelAt ls) body) := by
          rw [semTmInstUniv, semTmCongrVal T_s hsub]
          exact semTmAgree val₀ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := fun c => (sigRankOf hSig) c ≠ r)
            (fun tag _ => hIndEq tag) hConstNeR hBodyInd (fun c hc =>
              Nat.ne_of_lt (hEqR ▸ (sigRankLtOf hSig) id body (.inr hdef0) c hc)))
        have hTyAgree : semTm T_r val₀ [] ty = semTm T_s val [] (instUnivTm (levelAt ls) ty) := by
          rw [semTmInstUniv, semTmCongrVal T_s hsub]
          exact semTmAgree val₀ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := fun c => (sigRankOf hSig) c ≠ r)
            (fun tag _ => hIndEq tag) hConstNeR hTyInd (fun c hc =>
              Nat.ne_of_lt (hEqR ▸ (sigRankLtOf hSig) id ty (.inl hty0) c hc)))
        have hTypedBody := sigConstTypedOf hSig t id ty body hCond.1 hty0 hdef0 val₀
          (fun p hp => levelsLeValGetD ls hok.1 p (hlen.symm ▸ hp))
          (hEqR.symm ▸ tmInstOkAntimono (fun _ _ h => h) hSubR.1 hSubR.2 (tmInstOkCongrVal (hok.2.1 ty hty) hsub))
          (hEqR.symm ▸ tmInstOkAntimono (fun _ _ h => h) hSubR.1 hSubR.2 (tmInstOkCongrVal (hOkSig body hdef0) hsub))
        rw [hEqR] at hTypedBody
        have hMemR : semTm T_r val₀ [] body ∈ semTm T_r val₀ [] ty :=
          semTypedMem (semSoundTy ih hTypedBody [] trivial)
        refine ⟨by rw [hValAt, ← hTyAgree]; exact hMemR, fun body' hdef' => ?_⟩
        have hdef0' : sig.defOf id = some body' := by
          unfold sigBelowTagRank at hdef'; dsimp only at hdef'; rw [if_pos hCond] at hdef'; exact hdef'
        rw [hdef0] at hdef0'; cases Option.some.inj hdef0'
        exact hValAt.trans hBodyAgree
    refine
      { constClosedTy := fun id ty hty _ => by
          unfold sigBelowTagRank at hty; dsimp only at hty
          by_cases hc : ConstDepsInTag sig t id ∧ (sigRankOf hSig) id < r + 1
          · rw [if_pos hc] at hty; exact hSig.sigWf.closedTy id ty hty
          · rw [if_neg hc] at hty; cases hty
        constClosedDef := fun id body hdef _ => by
          unfold sigBelowTagRank at hdef; dsimp only at hdef
          by_cases hc : ConstDepsInTag sig t id ∧ (sigRankOf hSig) id < r + 1
          · rw [if_pos hc] at hdef; exact hSig.sigWf.closedDef id body hdef
          · rw [if_neg hc] at hdef; cases hdef
        constMem := fun val id ls ty hty hlen hwall hok => (hConstStep val id ls ty hty hlen hwall hok).1
        constDefEq := fun val id ls ty body hty hdef hlen hwall hok => (hConstStep val id ls ty hty hlen hwall hok).2 body hdef
        indWf := ih.indWf
        indNoRec := ih.indNoRec
        indRetValid := fun val tag lvls d hd hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).1 val lvls hlen hok
        indValApply := fun val tag lvls d hd hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).2.1 val lvls hlen hok
        indMem := fun val tag lvls d hd hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).2.2.1 val lvls hlen hok
        ctorMem := fun val tag ci lvls d c hd hc hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).2.2.2.1 val ci lvls c hc hlen hok
        recMem := fun val tag recLvls d hd hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).2.2.2.2.1 val recLvls hlen hok
        indStarFree := fun val tag lvls d hd hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).2.2.2.2.2.1 val lvls hlen hok
        indIotaType := fun val tag ci recLvls d c hd hc hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).2.2.2.2.2.2.1 val ci recLvls c hc hlen hok
        indIotaPropLarge := fun val tag ci recLvls d c hd hc hlen hok =>
          let ⟨hI, hC, hM⟩ := hTransTag tag d hd
          (semModelOkIndTransport ih hd hI hC hM).2.2.2.2.2.2.2 val ci recLvls c hc hlen hok }

/-- Lift `constTablesModelOk` across all ranks `r` to `allConstsAt`. -/
private theorem allConstsAtModelOk {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig)
    (t : Nat)
    (hBase : SemModelOk (indTables env sig (sigRankOf hSig) t) (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) 0)) :
    SemModelOk (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t) (envBelow t env) (sigAtTag sig t) := by
  let baseT := indTables env sig (sigRankOf hSig) t
  let T_all := allConstsAt sig (sigRankOf hSig) baseT t
  have hRankOk := constTablesModelOk hEnv hSig t hBase
  have hAgreeR : ∀ r,
      (∀ tag,
        (constTables sig (sigRankOf hSig) baseT t r).indFam tag = T_all.indFam tag ∧
        (constTables sig (sigRankOf hSig) baseT t r).indVal tag = T_all.indVal tag ∧
        (constTables sig (sigRankOf hSig) baseT t r).ctorVal tag = T_all.ctorVal tag ∧
        (constTables sig (sigRankOf hSig) baseT t r).recVal tag = T_all.recVal tag) ∧
      (∀ cid, (sigRankOf hSig) cid < r →
        (constTables sig (sigRankOf hSig) baseT t r).constVal cid = T_all.constVal cid) := fun r => by
    have hI := constTablesIndEq sig (sigRankOf hSig) baseT t r
    refine ⟨fun tag => by rw [hI.1, hI.2.1, hI.2.2.1, hI.2.2.2]; exact ⟨rfl, rfl, rfl, rfl⟩,
            fun cid hlt => (constTablesAgreeRank sig (sigRankOf hSig) baseT t cid (Nat.lt_succ_self _) (Nat.succ_le_of_lt hlt)).symm⟩
  have hBaseConstTag : ∀ tag, tag < t → ∀ cid, ConstDepsInTag sig tag cid →
      baseT.constVal cid = T_all.constVal cid := by
    intro tag htag cid hDeps
    cases t with
    | zero => exact (Nat.not_lt_zero _ htag).elim
    | succ t' =>
      have hDeps' : ConstDepsInTag sig t' cid := constDepsInTagMono (Nat.le_of_lt_succ htag) hDeps
      exact (constTablesPreservesPrevTagConsts (env := env) (sigRankLtOf hSig) t' ((sigRankOf hSig) cid + 1) cid hDeps').symm
  have hTransTag : ∀ tag d, envBelow t env tag = some d →
      (∀ t', t' ≤ tag → baseT.indFam t' = T_all.indFam t' ∧ baseT.indVal t' = T_all.indVal t' ∧
        baseT.ctorVal t' = T_all.ctorVal t' ∧ baseT.recVal t' = T_all.recVal t') ∧
      (∀ cid, ConstDepsInTag sig tag cid → baseT.constVal cid = T_all.constVal cid) ∧
      (∀ cid, indDescMentionsConst cid d = true → ConstDepsInTag sig tag cid) := by
    intro tag d hd
    have hlt : tag < t := by
      unfold envBelow at hd
      by_cases h : tag < t
      · exact h
      · rw [if_neg h] at hd; cases hd
    have hd0 : env tag = some d := by unfold envBelow at hd; rw [if_pos hlt] at hd; exact hd
    exact ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, hBaseConstTag tag hlt, hEnv.indConstDeps tag d hd0⟩
  refine
    { constClosedTy := fun id ty hty _ => by
        unfold sigAtTag at hty; dsimp only at hty
        by_cases hc : ConstDepsInTag sig t id
        · rw [if_pos hc] at hty; exact hSig.sigWf.closedTy id ty hty
        · rw [if_neg hc] at hty; cases hty
      constClosedDef := fun id body hdef _ => by
        unfold sigAtTag at hdef; dsimp only at hdef
        by_cases hc : ConstDepsInTag sig t id
        · rw [if_pos hc] at hdef; exact hSig.sigWf.closedDef id body hdef
        · rw [if_neg hc] at hdef; cases hdef
      constMem := fun val id ls ty hty hlen hwall hok => by
        have hDeps : ConstDepsInTag sig t id := by
          unfold sigAtTag at hty; dsimp only at hty
          by_cases hc : ConstDepsInTag sig t id
          · exact hc
          · rw [if_neg hc] at hty; cases hty
        have hty0 : sig.tyOf id = some ty := by
          unfold sigAtTag at hty; dsimp only at hty; rw [if_pos hDeps] at hty; exact hty
        let r := (sigRankOf hSig) id + 1
        have htyR : (sigBelowTagRank sig t (sigRankOf hSig) r).tyOf id = some ty := by
          unfold sigBelowTagRank; dsimp only; rw [if_pos ⟨hDeps, Nat.lt_succ_self _⟩]; exact hty0
        have hokR : ConstInstLevelsOk val 5 (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) r) id ls :=
          constInstLevelsOkAntimono (fun _ _ h => h)
            (fun i ty' h => by
              unfold sigBelowTagRank at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i ∧ (sigRankOf hSig) i < r
              · rw [if_pos hc] at h; unfold sigAtTag; dsimp only; rw [if_pos hc.1]; exact h
              · rw [if_neg hc] at h; cases h)
            (fun i b' h => by
              unfold sigBelowTagRank at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i ∧ (sigRankOf hSig) i < r
              · rw [if_pos hc] at h; unfold sigAtTag; dsimp only; rw [if_pos hc.1]; exact h
              · rw [if_neg hc] at h; cases h) hok
        have hMemR := (hRankOk r).constMem val id ls ty htyR hlen hwall hokR
        have hTyInd : tmIndsLt t ty = true := by cases hDeps with | mk _ h1 _ _ _ => exact h1 ty hty0
        have hTyAgree : semTm (constTables sig (sigRankOf hSig) baseT t r) val [] (instUnivTm (levelAt ls) ty) =
            semTm T_all val [] (instUnivTm (levelAt ls) ty) := by
          rw [semTmInstUniv, semTmInstUniv]
          exact semTmAgree _ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := fun c => (sigRankOf hSig) c < r)
            (fun tag _ => (hAgreeR r).1 tag) (hAgreeR r).2 hTyInd
            (fun c hc => Nat.lt_succ_of_lt ((sigRankLtOf hSig) id ty (.inl hty0) c hc)))
        rw [← (hAgreeR r).2 id (Nat.lt_succ_self _), ← hTyAgree]
        exact hMemR
      constDefEq := fun val id ls ty body hty hdef hlen hwall hok => by
        have hDeps : ConstDepsInTag sig t id := by
          unfold sigAtTag at hty; dsimp only at hty
          by_cases hc : ConstDepsInTag sig t id
          · exact hc
          · rw [if_neg hc] at hty; cases hty
        have hty0 : sig.tyOf id = some ty := by
          unfold sigAtTag at hty; dsimp only at hty; rw [if_pos hDeps] at hty; exact hty
        have hdef0 : sig.defOf id = some body := by
          unfold sigAtTag at hdef; dsimp only at hdef; rw [if_pos hDeps] at hdef; exact hdef
        let r := (sigRankOf hSig) id + 1
        have htyR : (sigBelowTagRank sig t (sigRankOf hSig) r).tyOf id = some ty := by
          unfold sigBelowTagRank; dsimp only; rw [if_pos ⟨hDeps, Nat.lt_succ_self _⟩]; exact hty0
        have hdefR : (sigBelowTagRank sig t (sigRankOf hSig) r).defOf id = some body := by
          unfold sigBelowTagRank; dsimp only; rw [if_pos ⟨hDeps, Nat.lt_succ_self _⟩]; exact hdef0
        have hokR : ConstInstLevelsOk val 5 (envBelow t env) (sigBelowTagRank sig t (sigRankOf hSig) r) id ls :=
          constInstLevelsOkAntimono (fun _ _ h => h)
            (fun i ty' h => by
              unfold sigBelowTagRank at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i ∧ (sigRankOf hSig) i < r
              · rw [if_pos hc] at h; unfold sigAtTag; dsimp only; rw [if_pos hc.1]; exact h
              · rw [if_neg hc] at h; cases h)
            (fun i b' h => by
              unfold sigBelowTagRank at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i ∧ (sigRankOf hSig) i < r
              · rw [if_pos hc] at h; unfold sigAtTag; dsimp only; rw [if_pos hc.1]; exact h
              · rw [if_neg hc] at h; cases h) hok
        have hEqR := (hRankOk r).constDefEq val id ls ty body htyR hdefR hlen hwall hokR
        have hBodyInd : tmIndsLt t body = true := by cases hDeps with | mk _ _ _ h2 _ => exact h2 body hdef0
        have hBodyAgree : semTm (constTables sig (sigRankOf hSig) baseT t r) val [] (instUnivTm (levelAt ls) body) =
            semTm T_all val [] (instUnivTm (levelAt ls) body) := by
          rw [semTmInstUniv, semTmInstUniv]
          exact semTmAgree _ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := fun c => (sigRankOf hSig) c < r)
            (fun tag _ => (hAgreeR r).1 tag) (hAgreeR r).2 hBodyInd
            (fun c hc => Nat.lt_succ_of_lt ((sigRankLtOf hSig) id body (.inr hdef0) c hc)))
        rw [← (hAgreeR r).2 id (Nat.lt_succ_self _), ← hBodyAgree]
        exact hEqR
      indWf := hBase.indWf
      indNoRec := hBase.indNoRec
      indRetValid := fun val tag lvls d hd hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).1 val lvls hlen hok
      indValApply := fun val tag lvls d hd hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).2.1 val lvls hlen hok
      indMem := fun val tag lvls d hd hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).2.2.1 val lvls hlen hok
      ctorMem := fun val tag ci lvls d c hd hc hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).2.2.2.1 val ci lvls c hc hlen hok
      recMem := fun val tag recLvls d hd hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).2.2.2.2.1 val recLvls hlen hok
      indStarFree := fun val tag lvls d hd hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).2.2.2.2.2.1 val lvls hlen hok
      indIotaType := fun val tag ci recLvls d c hd hc hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).2.2.2.2.2.2.1 val ci recLvls c hc hlen hok
      indIotaPropLarge := fun val tag ci recLvls d c hd hc hlen hok =>
        let ⟨hI, hC, hM⟩ := hTransTag tag d hd
        (semModelOkIndTransport hBase hd hI hC hM).2.2.2.2.2.2.2 val ci recLvls c hc hlen hok }

/-- Outer tag induction: every stage `t` produces a sound model for `(envBelow t env, sigAtTag sig t)`. -/
private theorem stageModelOk {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig) :
    ∀ t, SemModelOk (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t)
      (envBelow t env) (sigAtTag sig t) := by
  intro t
  induction t with
  | zero =>
    apply allConstsAtModelOk hEnv hSig 0
    refine
      { constClosedTy := fun _ _ h _ => by simp [sigBelowTagRank] at h
        constClosedDef := fun _ _ h _ => by simp [sigBelowTagRank] at h
        constMem := fun _ _ _ _ h => by simp [sigBelowTagRank] at h
        constDefEq := fun _ _ _ _ _ h => by simp [sigBelowTagRank] at h
        indWf := fun _ _ h => by simp [envBelow] at h
        indNoRec := fun _ _ h => by simp [envBelow] at h
        indRetValid := fun _ _ _ _ h => by simp [envBelow] at h
        indValApply := fun _ _ _ _ h => by simp [envBelow] at h
        indMem := fun _ _ _ _ h => by simp [envBelow] at h
        ctorMem := fun _ _ _ _ _ _ h => by simp [envBelow] at h
        recMem := fun _ _ _ _ h => by simp [envBelow] at h
        indStarFree := fun _ _ _ _ h => by simp [envBelow] at h
        indIotaType := fun _ _ _ _ _ _ h => by simp [envBelow] at h
        indIotaPropLarge := fun _ _ _ _ _ _ h => by simp [envBelow] at h }
  | succ t ih =>
    have hStep := indStepModelOk hEnv t ih
    apply allConstsAtModelOk hEnv hSig (t + 1)
    exact
      { constClosedTy := fun _ _ h _ => by simp [sigBelowTagRank] at h
        constClosedDef := fun _ _ h _ => by simp [sigBelowTagRank] at h
        constMem := fun _ _ _ _ h => by simp [sigBelowTagRank] at h
        constDefEq := fun _ _ _ _ _ h => by simp [sigBelowTagRank] at h
        indWf := hStep.indWf
        indNoRec := hStep.indNoRec
        indRetValid := hStep.indRetValid
        indValApply := hStep.indValApply
        indMem := hStep.indMem
        ctorMem := hStep.ctorMem
        recMem := hStep.recMem
        indStarFree := hStep.indStarFree
        indIotaType := hStep.indIotaType
        indIotaPropLarge := hStep.indIotaPropLarge }

/-- Global semantic model theorem: `fullTables env sig hSig` satisfies `SemModelOk` for the
    entire well-formed pure-`WallMask.li` environment `env` and signature `sig`. -/
theorem fullTablesModelOk {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig) :
    SemModelOk (fullTables env sig hSig) env sig := by
  have hStage := stageModelOk hEnv hSig
  have hTransInd : ∀ tag d, env tag = some d →
      SemModelOk (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) (tag + 1)) (tag + 1))
        (envBelow (tag + 1) env) (sigAtTag sig (tag + 1)) ∧
      envBelow (tag + 1) env tag = some d ∧
      (∀ t', t' ≤ tag →
        (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) (tag + 1)) (tag + 1)).indFam t' = (fullTables env sig hSig).indFam t' ∧
        (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) (tag + 1)) (tag + 1)).indVal t' = (fullTables env sig hSig).indVal t' ∧
        (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) (tag + 1)) (tag + 1)).ctorVal t' = (fullTables env sig hSig).ctorVal t' ∧
        (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) (tag + 1)) (tag + 1)).recVal t' = (fullTables env sig hSig).recVal t') ∧
      (∀ cid, ConstDepsInTag sig (tag + 1) cid →
        (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) (tag + 1)) (tag + 1)).constVal cid = (fullTables env sig hSig).constVal cid) ∧
      (∀ cid, indDescMentionsConst cid d = true → ConstDepsInTag sig (tag + 1) cid) := fun tag d hd =>
    ⟨hStage (tag + 1), by unfold envBelow; rw [if_pos (Nat.lt_succ_self tag)]; exact hd,
     fun t' ht' => (fullTablesAgreeStage hSig (tag + 1)).1 t' (Nat.lt_succ_of_le ht'),
     (fullTablesAgreeStage hSig (tag + 1)).2,
     fun cid hc => constDepsInTagMono (Nat.le_succ tag) (hEnv.indConstDeps tag d hd cid hc)⟩
  refine
    { constClosedTy := fun id ty hty _ => hSig.sigWf.closedTy id ty hty
      constClosedDef := fun id body hdef _ => hSig.sigWf.closedDef id body hdef
      constMem := fun val id ls ty hty hlen hwall hok => by
        let t := constTagOf hSig id
        have hDeps : ConstDepsInTag sig t id := constTagOfSpec hSig id
        have htyT : (sigAtTag sig t).tyOf id = some ty := by
          unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hty
        have hokT : ConstInstLevelsOk val 5 (envBelow t env) (sigAtTag sig t) id ls :=
          constInstLevelsOkAntimono
            (fun tag' d' hd' => by
              unfold envBelow at hd'
              by_cases hc : tag' < t
              · rw [if_pos hc] at hd'; exact hd'
              · rw [if_neg hc] at hd'; cases hd')
            (fun i ty' h => by
              unfold sigAtTag at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i
              · rw [if_pos hc] at h; exact h
              · rw [if_neg hc] at h; cases h)
            (fun i b' h => by
              unfold sigAtTag at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i
              · rw [if_pos hc] at h; exact h
              · rw [if_neg hc] at h; cases h) hok
        have hMemT := (hStage t).constMem val id ls ty htyT hlen hwall hokT
        have hTyDeps : tmIndsLt t ty = true ∧ ∀ c, tmMentionsConst c ty = true → ConstDepsInTag sig t c := by
          cases hDeps with | mk _ h1 h2 _ _ => exact ⟨h1 ty hty, h2 ty hty⟩
        have hTyAgree : semTm (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t) val []
              (instUnivTm (levelAt ls) ty) =
            semTm (fullTables env sig hSig) val [] (instUnivTm (levelAt ls) ty) := by
          rw [semTmInstUniv, semTmInstUniv]
          exact semTmAgree _ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := ConstDepsInTag sig t)
            (fullTablesAgreeStage hSig t).1 (fullTablesAgreeStage hSig t).2 hTyDeps.1 hTyDeps.2)
        rw [← (fullTablesAgreeStage hSig t).2 id hDeps, ← hTyAgree]
        exact hMemT
      constDefEq := fun val id ls ty body hty hdef hlen hwall hok => by
        let t := constTagOf hSig id
        have hDeps : ConstDepsInTag sig t id := constTagOfSpec hSig id
        have htyT : (sigAtTag sig t).tyOf id = some ty := by
          unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hty
        have hdefT : (sigAtTag sig t).defOf id = some body := by
          unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hdef
        have hokT : ConstInstLevelsOk val 5 (envBelow t env) (sigAtTag sig t) id ls :=
          constInstLevelsOkAntimono
            (fun tag' d' hd' => by
              unfold envBelow at hd'
              by_cases hc : tag' < t
              · rw [if_pos hc] at hd'; exact hd'
              · rw [if_neg hc] at hd'; cases hd')
            (fun i ty' h => by
              unfold sigAtTag at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i
              · rw [if_pos hc] at h; exact h
              · rw [if_neg hc] at h; cases h)
            (fun i b' h => by
              unfold sigAtTag at h; dsimp only at h
              by_cases hc : ConstDepsInTag sig t i
              · rw [if_pos hc] at h; exact h
              · rw [if_neg hc] at h; cases h) hok
        have hEqT := (hStage t).constDefEq val id ls ty body htyT hdefT hlen hwall hokT
        have hBodyDeps : tmIndsLt t body = true ∧ ∀ c, tmMentionsConst c body = true → ConstDepsInTag sig t c := by
          cases hDeps with | mk _ _ _ h1 h2 => exact ⟨h1 body hdef, h2 body hdef⟩
        have hBodyAgree : semTm (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t) val []
              (instUnivTm (levelAt ls) body) =
            semTm (fullTables env sig hSig) val [] (instUnivTm (levelAt ls) body) := by
          rw [semTmInstUniv, semTmInstUniv]
          exact semTmAgree _ [] (tablesAgreeOfIndsConsts (tagBound := t) (P := ConstDepsInTag sig t)
            (fullTablesAgreeStage hSig t).1 (fullTablesAgreeStage hSig t).2 hBodyDeps.1 hBodyDeps.2)
        rw [← (fullTablesAgreeStage hSig t).2 id hDeps, ← hBodyAgree]
        exact hEqT
      indWf := hEnv.envWf
      indNoRec := hEnv.noRecRef
      indRetValid := fun val tag lvls d hd hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).1 val lvls hlen hok
      indValApply := fun val tag lvls d hd hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).2.1 val lvls hlen hok
      indMem := fun val tag lvls d hd hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).2.2.1 val lvls hlen hok
      ctorMem := fun val tag ci lvls d c hd hc hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).2.2.2.1 val ci lvls c hc hlen hok
      recMem := fun val tag recLvls d hd hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).2.2.2.2.1 val recLvls hlen hok
      indStarFree := fun val tag lvls d hd hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).2.2.2.2.2.1 val lvls hlen hok
      indIotaType := fun val tag ci recLvls d c hd hc hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).2.2.2.2.2.2.1 val ci recLvls c hc hlen hok
      indIotaPropLarge := fun val tag ci recLvls d c hd hc hlen hok =>
        let ⟨hM, hd1, hI, hC, hMent⟩ := hTransInd tag d hd
        (semModelOkIndTransport hM hd1 hI hC hMent).2.2.2.2.2.2.2 val ci recLvls c hc hlen hok }

/-- Semantic emptiness of `descFalse` in `fullTables`: `semTm (fullTables env sig hSig) val [] (.ind emptyTag []) = zEmpty`. -/
theorem semTmDescFalseEmpty {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig)
    {emptyTag : Nat} (hFalse : env emptyTag = some descFalse) (val : Nat → Nat) :
    semTm (fullTables env sig hSig) val [] (.ind emptyTag []) = zEmpty := by
  have hM := fullTablesModelOk hEnv hSig
  have hApp := hM.indValApply val emptyTag [] descFalse hFalse rfl
    (by unfold IndInstLevelsOk; dsimp only; exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 5) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc)))))
    [] trivial [] trivial
  change (fullTables env sig hSig).indVal emptyTag [] =
    (fullTables env sig hSig).indFam emptyTag [] [] (zTuple []) at hApp
  change (fullTables env sig hSig).indVal emptyTag [] = zEmpty
  rw [hApp]
  change (indTables env sig (sigRankOf hSig) (emptyTag + 1)).indFam emptyTag [] [] (zTuple []) = zEmpty
  change (indStep env (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) emptyTag) emptyTag) emptyTag).indFam emptyTag [] [] (zTuple []) = zEmpty
  unfold indStep
  rw [hFalse]
  simp only [indStepMid, ↓reduceIte]
  exact zPropEmpty_eq_empty _ rfl (zTuple [])

/-- **Theorem 1 (`xingPureLiConsistent`)**: Relative consistency of the pure-`WallMask.li`,
    bounded-universe (`Sort 0..5`) fragment (`DHasTypeBound 5`, evaluating free universe parameters
    at `0`) under `PureLiEnvWf 5` and `PureLiSigWf 5`: no closed term inhabits `descFalse`. -/
theorem xingPureLiConsistent {env : DescIndEnv} {sig : DSig} {emptyTag : Nat}
    (hEnv : PureLiEnvWf 5 env sig) (hSig : PureLiSigWf 5 env sig)
    (hFalse : env emptyTag = some descFalse) :
    ¬ ∃ t, DHasTypeBound 5 env sig WallMask.li [] t (.ind emptyTag []) := by
  intro ⟨t, ht⟩
  have hM := fullTablesModelOk hEnv hSig
  have hMem : semTm (fullTables env sig hSig) (fun _ => 0) [] t ∈
      semTm (fullTables env sig hSig) (fun _ => 0) [] (.ind emptyTag []) :=
    semTypedMem (semSoundTy hM ht [] trivial)
  rw [semTmDescFalseEmpty hEnv hSig hFalse] at hMem
  exact zNotMemEmpty _ hMem

/-! ### 6.4 Mixed-Signature `WallMask.li` Zero-Pollution (Declarative) -/

/-- Restrict any mixed-wall signature `sig` to its pure-`WallMask.li` declarations
    (erasing all `xing`/`ming`/`yun` axioms and `fix`-using definitions). -/
def sigFilterLi (sig : DSig) : DSig where
  arity := sig.arity
  tyOf := fun id => if wallLeBool (sig.wallOf id) WallMask.li then sig.tyOf id else none
  defOf := fun id => if wallLeBool (sig.wallOf id) WallMask.li then sig.defOf id else none
  isHidden := sig.isHidden
  wallOf := fun _ => WallMask.li

private theorem sigFilterLiTySub (sig : DSig) :
    ∀ id ty, (sigFilterLi sig).tyOf id = some ty → sig.tyOf id = some ty := by
  intro id ty h; unfold sigFilterLi at h; dsimp only at h
  by_cases hc : wallLeBool (sig.wallOf id) WallMask.li = true
  · rw [if_pos hc] at h; exact h
  · rw [if_neg hc] at h; cases h

private theorem sigFilterLiDefSub (sig : DSig) :
    ∀ id body, (sigFilterLi sig).defOf id = some body → sig.defOf id = some body := by
  intro id body h; unfold sigFilterLi at h; dsimp only at h
  by_cases hc : wallLeBool (sig.wallOf id) WallMask.li = true
  · rw [if_pos hc] at h; exact h
  · rw [if_neg hc] at h; cases h

private theorem wallLeBoolOfWallLeLi {w : WallMask} (hw : wallLe w WallMask.li) :
    wallLeBool w WallMask.li = true := by
  have hEq : w = WallMask.li := wallLeAntisymm hw (wallLeLi w)
  subst hEq; rfl

private theorem sigFilterLiUnfoldOf {sig : DSig} {id : Nat} {body : DTm}
    (hw : wallLe (sig.wallOf id) WallMask.li) (hu : sig.unfoldOf id = some body) :
    (sigFilterLi sig).unfoldOf id = some body := by
  unfold DSig.unfoldOf at hu ⊢
  unfold sigFilterLi; dsimp only
  rw [if_pos (wallLeBoolOfWallLeLi hw)]
  exact hu

mutual
  /-- Declarative mixed-signature zero-pollution: any `WallMask.li` derivation over an arbitrary
      mixed-wall signature `sig` (even one containing `xing`/`ming`/`yun` axioms or `fix`-bodies)
      replays verbatim over the pure-`li` projection `sigFilterLi sig`. -/
  theorem dHasTypeValSigFilterLi {val : Nat → Nat} {bound : Nat} {env : DescIndEnv}
      {sig : DSig} {Γ : List DCtxEntry} {t T : DTm} :
      DHasTypeVal val bound env sig WallMask.li Γ t T →
      DHasTypeVal val bound env (sigFilterLi sig) WallMask.li Γ t T
    | .var hk => .var hk
    | .sort l hl => .sort l hl
    | .const id ls ty hty hlen hw hok =>
      .const id ls ty
        (by unfold sigFilterLi; dsimp only; rw [if_pos (wallLeBoolOfWallLeLi hw)]; exact hty)
        hlen (wallLeRefl WallMask.li)
        (constInstLevelsOkAntimono (fun _ _ h => h) (sigFilterLiTySub sig) (sigFilterLiDefSub sig) hok)
    | .ind tag lvls d hd hlen hok => .ind tag lvls d hd hlen hok
    | .pi hA hB hl1 hl2 => .pi (dHasTypeValSigFilterLi hA) (dHasTypeValSigFilterLi hB) hl1 hl2
    | .lam hA hb => .lam (dHasTypeValSigFilterLi hA) (dHasTypeValSigFilterLi hb)
    | .app hf ha => .app (dHasTypeValSigFilterLi hf) (dHasTypeValSigFilterLi ha)
    | .letBind hty hv hb =>
      .letBind (dHasTypeValSigFilterLi hty) (dHasTypeValSigFilterLi hv) (dHasTypeValSigFilterLi hb)
    | .fix hyun _ _ => Bool.noConfusion hyun
    | .ctor tag ci lvls d c hd hc hlen hok => .ctor tag ci lvls d c hd hc hlen hok
    | .recTm tag recLvls d hd hlen hok => .recTm tag recLvls d hd hlen hok
    | .conv ht hB hEq =>
      .conv (dHasTypeValSigFilterLi ht) (dHasTypeValSigFilterLi hB) (deqTmValSigFilterLi hEq)

  theorem deqTmValSigFilterLi {val : Nat → Nat} {bound : Nat} {env : DescIndEnv}
      {sig : DSig} {Γ : List DCtxEntry} {t u T : DTm} :
      DEqTmVal val bound env sig WallMask.li Γ t u T →
      DEqTmVal val bound env (sigFilterLi sig) WallMask.li Γ t u T
    | .refl ht => .refl (dHasTypeValSigFilterLi ht)
    | .symm h => .symm (deqTmValSigFilterLi h)
    | .trans h1 h2 => .trans (deqTmValSigFilterLi h1) (deqTmValSigFilterLi h2)
    | .conv h hB hEq =>
      .conv (deqTmValSigFilterLi h) (dHasTypeValSigFilterLi hB) (deqTmValSigFilterLi hEq)
    | .beta hA hb ha =>
      .beta (dHasTypeValSigFilterLi hA) (dHasTypeValSigFilterLi hb) (dHasTypeValSigFilterLi ha)
    | .zeta hty hv hb =>
      .zeta (dHasTypeValSigFilterLi hty) (dHasTypeValSigFilterLi hv) (dHasTypeValSigFilterLi hb)
    | .deltaLocal hk hv => .deltaLocal hk hv
    | .deltaConst id ls ty body hty hu hlen hw hok =>
      .deltaConst id ls ty body
        (by unfold sigFilterLi; dsimp only; rw [if_pos (wallLeBoolOfWallLeLi hw)]; exact hty)
        (sigFilterLiUnfoldOf hw hu) hlen (wallLeRefl WallMask.li)
        (constInstLevelsOkAntimono (fun _ _ h => h) (sigFilterLiTySub sig) (sigFilterLiDefSub sig) hok)
    | .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf hok hL hR =>
      .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf hok
        (dHasTypeValSigFilterLi hL) (dHasTypeValSigFilterLi hR)
    | .eta hA hf => .eta (dHasTypeValSigFilterLi hA) (dHasTypeValSigFilterLi hf)
    | .sortLvl hl hbl => .sortLvl hl hbl
    | .constLvl id ty hty hlen hl hw hok =>
      .constLvl id ty
        (by unfold sigFilterLi; dsimp only; rw [if_pos (wallLeBoolOfWallLeLi hw)]; exact hty)
        hlen hl (wallLeRefl WallMask.li)
        (constInstLevelsOkAntimono (fun _ _ h => h) (sigFilterLiTySub sig) (sigFilterLiDefSub sig) hok)
    | .indLvl tag d hd hlen hl hok => .indLvl tag d hd hlen hl hok
    | .ctorLvl tag ci d c hd hc hlen hl hok => .ctorLvl tag ci d c hd hc hlen hl hok
    | .recLvl tag d hd hlen hl hok => .recLvl tag d hd hlen hl hok
    | .piCong h1 h2 hl1 hl2 =>
      .piCong (deqTmValSigFilterLi h1) (deqTmValSigFilterLi h2) hl1 hl2
    | .lamCong hA h1 h2 =>
      .lamCong (dHasTypeValSigFilterLi hA) (deqTmValSigFilterLi h1) (deqTmValSigFilterLi h2)
    | .appCong h1 h2 => .appCong (deqTmValSigFilterLi h1) (deqTmValSigFilterLi h2)
    | .letCong hty h1 h2 h3 =>
      .letCong (dHasTypeValSigFilterLi hty) (deqTmValSigFilterLi h1)
        (deqTmValSigFilterLi h2) (deqTmValSigFilterLi h3)
    | .fixCong hyun _ _ _ => Bool.noConfusion hyun
end

/-- Any semantic model for `(env, sigFilterLi sig)` automatically satisfies `SemModelOk` for the
    full mixed-wall signature `sig` (because `SemModelOk` only interprets `WallMask.li` constants). -/
theorem semModelOkOfSigFilterLi {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (hM : SemModelOk T env (sigFilterLi sig)) : SemModelOk T env sig where
  constClosedTy := fun id ty hty hwl =>
    hM.constClosedTy id ty (by unfold sigFilterLi; dsimp only; rw [hwl]; exact hty) rfl
  constClosedDef := fun id body hdef hwl =>
    hM.constClosedDef id body (by unfold sigFilterLi; dsimp only; rw [hwl]; exact hdef) rfl
  constMem := fun val id ls ty hty hlen hwl hok =>
    hM.constMem val id ls ty (by unfold sigFilterLi; dsimp only; rw [hwl]; exact hty) hlen rfl
      (constInstLevelsOkAntimono (fun _ _ h => h) (sigFilterLiTySub sig) (sigFilterLiDefSub sig) hok)
  constDefEq := fun val id ls ty body hty hdef hlen hwl hok =>
    hM.constDefEq val id ls ty body
      (by unfold sigFilterLi; dsimp only; rw [hwl]; exact hty)
      (by unfold sigFilterLi; dsimp only; rw [hwl]; exact hdef) hlen rfl
      (constInstLevelsOkAntimono (fun _ _ h => h) (sigFilterLiTySub sig) (sigFilterLiDefSub sig) hok)
  indWf := hM.indWf
  indNoRec := hM.indNoRec
  indRetValid := hM.indRetValid
  indValApply := hM.indValApply
  indMem := hM.indMem
  ctorMem := hM.ctorMem
  recMem := hM.recMem
  indStarFree := hM.indStarFree
  indIotaType := hM.indIotaType
  indIotaPropLarge := hM.indIotaPropLarge

/-- **Mixed-Signature Zero-Pollution Theorem 1 (`xingPureLiMixedConsistent`)**:
    Even when a global signature `sig` contains arbitrary `xing`/`ming`/`yun` axioms (including an
    uninhabited `False` axiom or `fix`-body declared above `WallMask.li`), no closed `WallMask.li`
    term can inhabit `descFalse` provided the `WallMask.li` projection `sigFilterLi sig` is
    well-formed. -/
theorem xingPureLiMixedConsistent {env : DescIndEnv} {sig : DSig} {emptyTag : Nat}
    (hEnv : PureLiEnvWf 5 env (sigFilterLi sig)) (hSig : PureLiSigWf 5 env (sigFilterLi sig))
    (hFalse : env emptyTag = some descFalse) :
    ¬ ∃ t, DHasTypeBound 5 env sig WallMask.li [] t (.ind emptyTag []) := by
  intro ⟨t, ht⟩
  exact xingPureLiConsistent hEnv hSig hFalse ⟨t, dHasTypeValSigFilterLi ht⟩

end Dao.Analysis.Logic.XingConsistency.StratifiedModel
