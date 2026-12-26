import Dao.Analysis.Logic.XingConsistency.Semantics

/-!
# Inductive Telescope Translation and Simultaneous Semantic Soundness

**Main theorem.** `semSoundTy`: Simultaneous soundness of bounded pure-wall typing `DHasTypeVal` with respect to any `SemModelOk` semantic model in `ZFCSet.{5}`.

**Main theorem.** `semSoundEq`: Simultaneous soundness of bounded pure-wall conversion `DEqTmVal` with respect to any `SemModelOk` semantic model.

Translates `IndDesc` into `AczelUniverse.IndShape`, proves exact semantic telescope matching lemmas, and establishes simultaneous soundness (`semSoundTy` and `semSoundEq`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Analysis.Logic.XingConsistency.Soundness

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

/-! ## 4. Translating `IndDesc` to `AczelUniverse.IndShape` & Telescope Exact Equality -/

/-- Parameter telescope domains in `ZFCSet.{5}` for inductive `d` at evaluated levels `lvlVals`. -/
noncomputable def semParamTel (T : SemTables) (lvlVals : List Nat) (d : IndDesc) :
    List (List ZFCSet.{5} → ZFCSet.{5}) :=
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  (d.params.map Prod.fst).map (fun ty acc => semTm T val₀ acc.reverse ty)

/-- Index telescope domains in `ZFCSet.{5}` for inductive `d` given parameter values `pvals`. -/
noncomputable def semIdxTel (T : SemTables) (lvlVals : List Nat) (d : IndDesc)
    (pvals : List ZFCSet.{5}) : List (List ZFCSet.{5} → ZFCSet.{5}) :=
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  (d.indices.map Prod.fst).map (fun ty acc => semTm T val₀ (acc.reverse ++ pvals.reverse) ty)

/-- Translate a `DescField` (preceded by `pre`) into an `AczelUniverse.FieldShape`. -/
noncomputable def descFieldToShape (T : SemTables) (val₀ : Nat → Nat)
    (pvals : List ZFCSet.{5}) (pre : List DescField) : DescField → FieldShape
  | .plain ty _ =>
      .plain (fun plainVals => semTm T val₀ ((padPlainVals pre plainVals).reverse ++ pvals.reverse) ty)
  | .recField binders retIndices =>
      .recField
        ((binders.map Prod.fst).map (fun bTy plainVals bvals =>
          semTm T val₀ (bvals.reverse ++ (padPlainVals pre plainVals).reverse ++ pvals.reverse) bTy))
        (fun plainVals bvals =>
          zTuple (retIndices.map (semTm T val₀
            (bvals.reverse ++ (padPlainVals pre plainVals).reverse ++ pvals.reverse))))

/-- Translate a list of `DescField`s (tracking preceding fields `pre`) into `List FieldShape`. -/
noncomputable def descFieldsToShapes (T : SemTables) (val₀ : Nat → Nat)
    (pvals : List ZFCSet.{5}) : List DescField → List DescField → List FieldShape
  | _, [] => []
  | pre, f :: rest =>
      descFieldToShape T val₀ pvals pre f :: descFieldsToShapes T val₀ pvals (pre ++ [f]) rest

/-- Translate a `CtorDesc` into an `AczelUniverse.CtorShape`. -/
noncomputable def ctorDescToShape (T : SemTables) (lvlVals : List Nat)
    (pvals : List ZFCSet.{5}) (c : CtorDesc) : CtorShape :=
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  { fields := descFieldsToShapes T val₀ pvals [] c.fields
    retIdx := fun plainVals =>
      zTuple (c.retIndices.map (semTm T val₀ ((padPlainVals c.fields plainVals).reverse ++ pvals.reverse))) }

/-- Translate an `IndDesc` (at evaluated levels `lvlVals` and parameter values `pvals`) into an
    `AczelUniverse.IndShape`. -/
noncomputable def indDescToShape (T : SemTables) (lvlVals : List Nat)
    (pvals : List ZFCSet.{5}) (d : IndDesc) : IndShape where
  idxSet := zEmpty
  ctors := d.ctors.map (ctorDescToShape T lvlVals pvals)

/-- Semantic motive application helper unpacking an `M`-tuple of indices. -/
noncomputable def semMotiveFn (numIndices : Nat) (motiveVal idxTuple maj : ZFCSet.{5}) : ZFCSet.{5} :=
  zAppTel motiveVal (zTupleUnpack numIndices idxTuple ++ [maj])

theorem descFieldsToShapesLen (T : SemTables) (val₀ : Nat → Nat) (pvals : List ZFCSet.{5}) :
    ∀ (pre fs : List DescField), (descFieldsToShapes T val₀ pvals pre fs).length = fs.length
  | _, [] => rfl
  | pre, f :: fs => congrArg Nat.succ (descFieldsToShapesLen T val₀ pvals (pre ++ [f]) fs)

theorem extractPlainValsDescEq (T : SemTables) (val₀ : Nat → Nat) (pvals : List ZFCSet.{5}) :
    ∀ (pre fs : List DescField) (args : List ZFCSet.{5}),
      extractPlainVals (descFieldsToShapes T val₀ pvals pre fs) args =
      extractPlainDescVals fs args
  | _, [], _ => rfl
  | _, .plain _ _ :: _, [] => rfl
  | _, .recField _ _ :: _, [] => rfl
  | pre, .plain ty lvl :: rest, a :: args =>
      congrArg (List.cons a) (extractPlainValsDescEq T val₀ pvals (pre ++ [.plain ty lvl]) rest args)
  | pre, .recField bs ri :: rest, _ :: args =>
      extractPlainValsDescEq T val₀ pvals (pre ++ [.recField bs ri]) rest args

theorem countRecFieldsDescEq (T : SemTables) (val₀ : Nat → Nat) (pvals : List ZFCSet.{5}) :
    ∀ (pre fs : List DescField),
      AczelUniverse.countRecFields (descFieldsToShapes T val₀ pvals pre fs) =
      Dao.Core.WenSemantics.XingDesc.countRecFields fs
  | _, [] => rfl
  | pre, .plain ty lvl :: rest =>
      countRecFieldsDescEq T val₀ pvals (pre ++ [.plain ty lvl]) rest
  | pre, .recField bs ri :: rest =>
      congrArg Nat.succ (countRecFieldsDescEq T val₀ pvals (pre ++ [.recField bs ri]) rest)

/-- Semantic context satisfaction: every entry in `Γ` is satisfied by the corresponding value in `ρ`. -/
def SemCtxSat (T : SemTables) (val : Nat → Nat) : List DCtxEntry → List ZFCSet.{5} → Prop
  | [], [] => True
  | .bind A :: Γ, x :: ρ => x ∈ semTm T val ρ A ∧ SemCtxSat T val Γ ρ
  | .defn A v :: Γ, x :: ρ => x ∈ semTm T val ρ A ∧ x = semTm T val ρ v ∧ SemCtxSat T val Γ ρ
  | _, _ => False

theorem semCtxSatLookupTy {T : SemTables} {val : Nat → Nat} :
    ∀ {Γ : List DCtxEntry} {ρ : List ZFCSet.{5}} {k : Nat} {A : DTm},
      SemCtxSat T val Γ ρ → lookupTy Γ k = some A →
      ρ.getD k zEmpty ∈ semTm T val ρ A
  | [], _, _, _, _, h => nomatch h
  | .bind _ :: _, _ :: _, 0, _, hsat, hlu => by
    cases Option.some.inj hlu
    rw [semTmShift1]
    exact hsat.1
  | .defn _ _ :: _, _ :: _, 0, _, hsat, hlu => by
    cases Option.some.inj hlu
    rw [semTmShift1]
    exact hsat.1
  | .bind _ :: Γ, _ :: _, n + 1, _, hsat, hlu => by
    unfold lookupTy at hlu
    cases h0 : lookupTy Γ n with
    | none => rw [h0] at hlu; cases hlu
    | some A₀ =>
      rw [h0] at hlu
      cases Option.some.inj hlu
      rw [semTmShift1]
      exact semCtxSatLookupTy hsat.2 h0
  | .defn _ _ :: Γ, _ :: _, n + 1, _, hsat, hlu => by
    unfold lookupTy at hlu
    cases h0 : lookupTy Γ n with
    | none => rw [h0] at hlu; cases hlu
    | some A₀ =>
      rw [h0] at hlu
      cases Option.some.inj hlu
      rw [semTmShift1]
      exact semCtxSatLookupTy hsat.2.2 h0
  | .bind _ :: _, [], _, _, hsat, _ => hsat.elim
  | .defn _ _ :: _, [], _, _, hsat, _ => hsat.elim

theorem semCtxSatLookupVal {T : SemTables} {val : Nat → Nat} :
    ∀ {Γ : List DCtxEntry} {ρ : List ZFCSet.{5}} {k : Nat} {v : DTm},
      SemCtxSat T val Γ ρ → lookupVal Γ k = some v →
      ρ.getD k zEmpty = semTm T val ρ v
  | [], _, _, _, _, h => nomatch h
  | .bind _ :: _, _ :: _, 0, _, _, hlu => nomatch hlu
  | .defn _ _ :: _, _ :: _, 0, _, hsat, hlu => by
    cases Option.some.inj hlu
    rw [semTmShift1]
    exact hsat.2.1
  | .bind _ :: Γ, _ :: _, n + 1, _, hsat, hlu => by
    unfold lookupVal at hlu
    cases h0 : lookupVal Γ n with
    | none => rw [h0] at hlu; cases hlu
    | some v₀ =>
      rw [h0] at hlu
      cases Option.some.inj hlu
      rw [semTmShift1]
      exact semCtxSatLookupVal hsat.2 h0
  | .defn _ _ :: Γ, _ :: _, n + 1, _, hsat, hlu => by
    unfold lookupVal at hlu
    cases h0 : lookupVal Γ n with
    | none => rw [h0] at hlu; cases hlu
    | some v₀ =>
      rw [h0] at hlu
      cases Option.some.inj hlu
      rw [semTmShift1]
      exact semCtxSatLookupVal hsat.2.2 h0
  | .bind _ :: _, [], _, _, hsat, _ => hsat.elim
  | .defn _ _ :: _, [], _, _, hsat, _ => hsat.elim

/-- Push a telescope's domains onto a local context (innermost variable last in `ts`). -/
def telCtx : List (DTm × XingLevel) → List DCtxEntry → List DCtxEntry
  | [], Γ => Γ
  | (ty, _) :: rest, Γ => telCtx rest (.bind ty :: Γ)

/-- Push a constructor field prefix onto a local context, placing `.sort .zero` (`Prop`) at
    `recField` slots so `padPlainVals` (which places `zEmpty ∈ zPropU`) satisfies the context
    without referencing the inductive being defined. -/
def plainFieldsCtx : List DescField → List DCtxEntry → List DCtxEntry
  | [], Γ => Γ
  | .plain ty _ :: rest, Γ => plainFieldsCtx rest (.bind ty :: Γ)
  | .recField _ _ :: rest, Γ => plainFieldsCtx rest (.bind (.sort .zero) :: Γ)

theorem plainFieldsCtxAppendPlain :
    ∀ (xs : List DescField) (ty : DTm) (l : XingLevel) (Γ : List DCtxEntry),
      plainFieldsCtx (xs ++ [.plain ty l]) Γ = .bind ty :: plainFieldsCtx xs Γ
  | [], _, _, _ => rfl
  | .plain _ _ :: rest, ty, l, Γ => plainFieldsCtxAppendPlain rest ty l (.bind _ :: Γ)
  | .recField _ _ :: rest, ty, l, Γ => plainFieldsCtxAppendPlain rest ty l (.bind (.sort .zero) :: Γ)

theorem plainFieldsCtxAppendRec :
    ∀ (xs : List DescField) (bs : List (DTm × XingLevel)) (ri : List DTm) (Γ : List DCtxEntry),
      plainFieldsCtx (xs ++ [.recField bs ri]) Γ = .bind (.sort .zero) :: plainFieldsCtx xs Γ
  | [], _, _, _ => rfl
  | .plain _ _ :: rest, bs, ri, Γ => plainFieldsCtxAppendRec rest bs ri (.bind _ :: Γ)
  | .recField _ _ :: rest, bs, ri, Γ => plainFieldsCtxAppendRec rest bs ri (.bind (.sort .zero) :: Γ)

theorem semCtxSatTelCtx {T : SemTables} {val : Nat → Nat} :
    ∀ (ts : List (DTm × XingLevel)) (Γ : List DCtxEntry) (acc xs base : List ZFCSet.{5}),
      SemCtxSat T val Γ (acc.reverse ++ base) →
      ValidTelAux ((ts.map Prod.fst).map (fun ty (a : List ZFCSet.{5}) => semTm T val (a.reverse ++ base) ty)) acc xs →
      SemCtxSat T val (telCtx ts Γ) (xs.reverse ++ acc.reverse ++ base)
  | [], _, _, [], _, hsat, _ => hsat
  | [], _, _, _ :: _, _, _, hval => hval.elim
  | _ :: _, _, _, [], _, _, hval => hval.elim
  | (ty, _) :: rest, Γ, acc, x :: xs, base, hsat, hval => by
    have hsat1 : SemCtxSat T val (.bind ty :: Γ) ((acc ++ [x]).reverse ++ base) := by
      rw [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
      exact ⟨hval.1, hsat⟩
    have hstep := semCtxSatTelCtx rest (.bind ty :: Γ) (acc ++ [x]) xs base hsat1 hval.2
    simpa [telCtx, List.reverse_cons, List.reverse_append, List.append_assoc] using hstep

theorem semCtxSatParamTel {T : SemTables} {lvlVals : List Nat} {d : IndDesc}
    {pvals : List ZFCSet.{5}} (hpvals : ValidTel (semParamTel T lvlVals d) pvals) :
    SemCtxSat T (fun p => lvlVals.getD p 0) (telCtx d.params []) pvals.reverse := by
  have hEq : semParamTel T lvlVals d =
      (d.params.map Prod.fst).map (fun ty (a : List ZFCSet.{5}) =>
        semTm T (fun p => lvlVals.getD p 0) (a.reverse ++ []) ty) := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        ts.map (fun ty (a : List ZFCSet.{5}) => semTm T (fun p => lvlVals.getD p 0) a.reverse ty) =
        ts.map (fun ty (a : List ZFCSet.{5}) => semTm T (fun p => lvlVals.getD p 0) (a.reverse ++ []) ty) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts iht => exact congr2 List.cons (by funext a; simp only [List.append_nil]) iht
    exact aux (d.params.map Prod.fst)
  have h := semCtxSatTelCtx d.params [] [] pvals [] trivial (hEq ▸ hpvals)
  simpa using h

theorem semCtxSatPlainFieldsOfCtorValid {T : SemTables} {val₀ : Nat → Nat} {d : IndDesc}
    {fam : ZFCSet.{5} → ZFCSet.{5}} {pvals : List ZFCSet.{5}} :
    ∀ (pre fs : List DescField) (pv args : List ZFCSet.{5}),
      pv.length = countPlainDescFields pre →
      SemCtxSat T val₀ (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre pv).reverse ++ pvals.reverse) →
      CtorFieldsValid fam (descFieldsToShapes T val₀ pvals pre fs) pv args →
      SemCtxSat T val₀ (plainFieldsCtx (pre ++ fs) (telCtx d.params []))
        ((padPlainVals (pre ++ fs) (pv ++ extractPlainDescVals fs args)).reverse ++ pvals.reverse)
  | pre, [], pv, [], _, hsat, _ => by simpa [extractPlainDescVals] using hsat
  | _, [], _, _ :: _, _, _, hval => hval.elim
  | _, .plain _ _ :: _, _, [], _, _, hval => hval.elim
  | _, .recField _ _ :: _, _, [], _, _, hval => hval.elim
  | pre, .plain ty l :: rest, pv, a :: args, hpvLen, hsat, ⟨ha, hrest⟩ => by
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
    have hstep := semCtxSatPlainFieldsOfCtorValid (pre ++ [.plain ty l]) rest (pv ++ [a]) args hLen1 hsat1 hrest
    simpa [extractPlainDescVals, List.append_assoc] using hstep
  | pre, .recField bs ri :: rest, pv, _ :: args, hpvLen, hsat, ⟨_, hrest⟩ => by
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
    have hstep := semCtxSatPlainFieldsOfCtorValid (pre ++ [.recField bs ri]) rest pv args hLen1 hsat1 hrest
    simpa [extractPlainDescVals, List.append_assoc] using hstep

theorem ctorFieldsValidGetRec {T : SemTables} {val₀ : Nat → Nat} {d : IndDesc}
    {fam : ZFCSet.{5} → ZFCSet.{5}} {pvals : List ZFCSet.{5}} :
    ∀ (pre fs : List DescField) (pv args : List ZFCSet.{5}) (j : Nat)
      (bs : List (DTm × XingLevel)) (ri : List DTm),
      pv.length = countPlainDescFields pre →
      SemCtxSat T val₀ (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre pv).reverse ++ pvals.reverse) →
      CtorFieldsValid fam (descFieldsToShapes T val₀ pvals pre fs) pv args →
      listGetOpt fs j = some (.recField bs ri) →
      SemCtxSat T val₀ (plainFieldsCtx (pre ++ listTake j fs) (telCtx d.params []))
        ((padPlainVals (pre ++ listTake j fs) (pv ++ extractPlainDescVals (listTake j fs) (uTake j args))).reverse ++ pvals.reverse) ∧
      args.getD j zEmpty ∈
        zPiTel ((bs.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
          semTm T val₀ (acc.reverse ++ (padPlainVals (pre ++ listTake j fs)
            (pv ++ extractPlainDescVals (listTake j fs) (uTake j args))).reverse ++ pvals.reverse) bTy))
          (fun bvals => fam (zTuple (ri.map (semTm T val₀
            (bvals.reverse ++ (padPlainVals (pre ++ listTake j fs)
              (pv ++ extractPlainDescVals (listTake j fs) (uTake j args))).reverse ++ pvals.reverse)))))
  | _, [], _, _, _, _, _, _, _, _, hopt => by cases hopt
  | _, .plain _ _ :: _, _, [], _, _, _, _, _, hval, _ => hval.elim
  | _, .recField _ _ :: _, _, [], _, _, _, _, _, hval, _ => hval.elim
  | pre, .plain ty l :: rest, pv, a :: args, 0, _, _, _, _, _, hopt => by cases hopt
  | pre, .plain ty l :: rest, pv, a :: args, j + 1, bs, ri, hpvLen, hsat, ⟨ha, hrest⟩, hopt => by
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
    have hstep := ctorFieldsValidGetRec (pre ++ [.plain ty l]) rest (pv ++ [a]) args j bs ri hLen1 hsat1 hrest hopt
    simpa [listTake, uTake, extractPlainDescVals, List.append_assoc] using hstep
  | pre, .recField binders retIndices :: _, pv, fn :: _, 0, bs, ri, _, hsat, ⟨hfn, _⟩, hopt => by
    cases Option.some.inj hopt
    simp only [listTake, uTake, extractPlainDescVals, List.append_nil, List.getD_cons_zero, List.map_map] at hfn ⊢
    exact ⟨hsat, hfn⟩
  | pre, .recField binders retIndices :: rest, pv, _ :: args, j + 1, bs, ri, hpvLen, hsat, ⟨_, hrest⟩, hopt => by
    have hLen1 : pv.length = countPlainDescFields (pre ++ [.recField binders retIndices]) := by
      have aux : ∀ xs, countPlainDescFields (xs ++ [.recField binders retIndices]) = countPlainDescFields xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ihx => cases x <;> simp [countPlainDescFields, ihx]
      rw [aux]; exact hpvLen
    have hsat1 : SemCtxSat T val₀ (plainFieldsCtx (pre ++ [.recField binders retIndices]) (telCtx d.params []))
        ((padPlainVals (pre ++ [.recField binders retIndices]) pv).reverse ++ pvals.reverse) := by
      rw [plainFieldsCtxAppendRec, padPlainValsAppendRec pre pv hpvLen binders retIndices,
          List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
      exact ⟨zEmpty_mem_zPropU, hsat⟩
    have hstep := ctorFieldsValidGetRec (pre ++ [.recField binders retIndices]) rest pv args j bs ri hLen1 hsat1 hrest hopt
    simpa [listTake, uTake, extractPlainDescVals, List.append_assoc] using hstep

/-! ### Evaluated Recursor Level Helpers and Semantic Telescope Definitions -/

/-- Extract inductive level values from evaluated recursor level values. -/
def recIndLvlVals (d : IndDesc) (recLvlVals : List Nat) : List Nat :=
  match d.largeElim with
  | true =>
    match recLvlVals with
    | _ :: ls => ls
    | [] => []
  | false => recLvlVals

/-- Extract motive level value from evaluated recursor level values. -/
def recMotiveLvlVal (d : IndDesc) (recLvlVals : List Nat) : Nat :=
  match d.largeElim with
  | true =>
    match recLvlVals with
    | motiveLvlVal :: _ => motiveLvlVal
    | [] => 0
  | false => 0

theorem recIndLvlValsMap (val : Nat → Nat) (d : IndDesc) (recLvls : List XingLevel) :
    recIndLvlVals d (recLvls.map (evalLevel val)) =
    (recIndLvls d recLvls).map (evalLevel val) := by
  unfold recIndLvlVals recIndLvls
  cases d.largeElim with
  | false => rfl
  | true =>
    cases recLvls with
    | nil => rfl
    | cons _ _ => rfl

theorem recMotiveLvlValMap (val : Nat → Nat) (d : IndDesc) (recLvls : List XingLevel) :
    recMotiveLvlVal d (recLvls.map (evalLevel val)) =
    evalLevel val (recMotiveLvl d recLvls) := by
  unfold recMotiveLvlVal recMotiveLvl
  cases d.largeElim with
  | false => rfl
  | true =>
    cases recLvls with
    | nil => rfl
    | cons _ _ => rfl

theorem recIndLvlsLen (d : IndDesc) (recLvls : List XingLevel)
    (h : recLvls.length = recLevelArity d) : (recIndLvls d recLvls).length = d.univParams := by
  unfold recIndLvls
  unfold recLevelArity at h
  cases hle : d.largeElim with
  | false => rw [hle] at h; exact h
  | true =>
    rw [hle] at h
    cases recLvls with
    | nil => exact Nat.noConfusion h
    | cons _ _ => exact Nat.succ.inj h

/-- Semantic motive domain `Π indices, fam (zTuple indices) → zU motiveLvlVal`. -/
noncomputable def semMotiveDom (T : SemTables) (indLvlVals : List Nat) (motiveLvlVal : Nat)
    (tag : Nat) (d : IndDesc) (pvals : List ZFCSet.{5}) : ZFCSet.{5} :=
  zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
    zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun _ => zU motiveLvlVal))

/-- Semantic minor premise domain for constructor `ci` (`c`). -/
noncomputable def semMinorDom (T : SemTables) (indLvlVals : List Nat) (tag ci : Nat)
    (d : IndDesc) (c : CtorDesc) (pvals : List ZFCSet.{5}) (motiveVal : ZFCSet.{5}) : ZFCSet.{5} :=
  zMinorType (T.indFam tag indLvlVals pvals) (semMotiveFn d.indices.length motiveVal)
    (fun allArgs => zAppTel (T.ctorVal tag ci indLvlVals) (pvals ++ allArgs))
    (ctorDescToShape T indLvlVals pvals c)

/-- Telescope of all minor premise domains for `cs` starting at constructor index `ci`. -/
noncomputable def semMinorTels (T : SemTables) (indLvlVals : List Nat) (tag : Nat)
    (d : IndDesc) (pvals : List ZFCSet.{5}) (motiveVal : ZFCSet.{5}) :
    Nat → List CtorDesc → List (List ZFCSet.{5} → ZFCSet.{5})
  | _, [] => []
  | ci, c :: cs =>
      (fun _ => semMinorDom T indLvlVals tag ci d c pvals motiveVal) ::
        semMinorTels T indLvlVals tag d pvals motiveVal (ci + 1) cs

/-- Semantic recursor type matching `recType tag d recLvls`. -/
noncomputable def semRecDom (T : SemTables) (recLvlVals : List Nat) (tag : Nat) (d : IndDesc) :
    ZFCSet.{5} :=
  let indLvlVals := recIndLvlVals d recLvlVals
  let motiveLvlVal := recMotiveLvlVal d recLvlVals
  zPiTel (semParamTel T indLvlVals d) (fun pvals =>
    zPi (semMotiveDom T indLvlVals motiveLvlVal tag d pvals) (fun motiveVal =>
      zPiTel (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) (fun _ =>
        zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
          zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
            semMotiveFn d.indices.length motiveVal (zTuple idxs) maj)))))

/-- Semantic list of induction-hypothesis values matching `buildIhs`. -/
noncomputable def semBuildIhs (T : SemTables) (val₀ : Nat → Nat) (recPrefix : ZFCSet.{5})
    (pvals allArgs : List ZFCSet.{5}) : Nat → List DescField → List ZFCSet.{5}
  | _, [] => []
  | j, .plain _ _ :: fs => semBuildIhs T val₀ recPrefix pvals allArgs (j + 1) fs
  | j, .recField binders retIndices :: fs =>
      let preVals := (uTake j allArgs).reverse ++ pvals.reverse
      let bs := (binders.map Prod.fst).map (fun ty (acc : List ZFCSet.{5}) => semTm T val₀ (acc.reverse ++ preVals) ty)
      let fnVal := allArgs.getD j zEmpty
      let ihVal := zLamTel bs (fun bvals =>
        let rIdxs := retIndices.map (semTm T val₀ (bvals.reverse ++ preVals))
        zAppTel recPrefix (rIdxs ++ [zAppTel fnVal bvals]))
      ihVal :: semBuildIhs T val₀ recPrefix pvals allArgs (j + 1) fs

/-! ### Exact Semantic Telescope Matching Lemmas -/

private theorem mkPisAppend : ∀ (xs ys : List DTm) (ret : DTm),
    mkPis (xs ++ ys) ret = mkPis xs (mkPis ys ret)
  | [], _, _ => rfl
  | x :: xs, ys, ret => congrArg (DTm.pi x) (mkPisAppend xs ys ret)

theorem semTmIndArityEq (T : SemTables) (val : Nat → Nat) (d : IndDesc)
    (lvls : List XingLevel) :
    let lvlVals := lvls.map (evalLevel val)
    let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
    semTm T val [] (indArity d lvls) =
      zPiTel (semParamTel T lvlVals d) (fun pvals =>
        zPiTel (semIdxTel T lvlVals d pvals) (fun _ => zU (evalLevel val₀ d.resultLvl))) := by
  intro lvlVals val₀
  unfold indArity
  rw [mkPisAppend, semTmMkPis]
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  have hpMap : (instUnivList (levelAt lvls) (d.params.map Prod.fst)).map
      (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ []) ty) = semParamTel T lvlVals d := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ []) ty) =
        ts.map (fun ty (acc : List ZFCSet.{5}) => semTm T val₀ acc.reverse ty) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih =>
        refine congr2 List.cons ?_ ih
        funext acc
        dsimp only
        rw [List.append_nil, semTmInstUniv]
        exact semTmCongrVal T hsub acc.reverse t
    exact aux (d.params.map Prod.fst)
  rw [hpMap]
  refine zPiTelAuxCongr _ _ [] rfl (fun _ _ _ h1 h2 _ _ _ => by rw [h1] at h2; cases h2; rfl) ?_
  intro pvals _
  rw [List.append_nil, semTmMkPis]
  have hiMap : (instUnivList (levelAt lvls) (d.indices.map Prod.fst)).map
      (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
      semIdxTel T lvlVals d pvals := by
    unfold semIdxTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
        ts.map (fun ty (acc : List ZFCSet.{5}) => semTm T val₀ (acc.reverse ++ pvals.reverse) ty) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih =>
        refine congr2 List.cons ?_ ih
        funext acc
        dsimp only
        rw [semTmInstUniv]
        exact semTmCongrVal T hsub (acc.reverse ++ pvals.reverse) t
    exact aux (d.indices.map Prod.fst)
  rw [hiMap]
  refine zPiTelAuxCongr _ _ [] rfl (fun _ _ _ h1 h2 _ _ _ => by rw [h1] at h2; cases h2; rfl) ?_
  intro idxs _
  change zU (evalLevel val (instLevel (levelAt lvls) d.resultLvl)) = zU (evalLevel val₀ d.resultLvl)
  rw [instLevelEval]
  exact congrArg zU (evalLevelCongrVal hsub d.resultLvl)

theorem extractPlainDescValsAppend :
    ∀ (fs₁ fs₂ : List DescField) (xs₁ xs₂ : List ZFCSet.{5}),
      xs₁.length = fs₁.length →
      extractPlainDescVals (fs₁ ++ fs₂) (xs₁ ++ xs₂) =
        extractPlainDescVals fs₁ xs₁ ++ extractPlainDescVals fs₂ xs₂
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => Nat.noConfusion h
  | _ :: _, _, [], _, h => Nat.noConfusion h
  | .plain _ _ :: r1, fs₂, x :: xs₁, xs₂, h =>
      congrArg (List.cons x) (extractPlainDescValsAppend r1 fs₂ xs₁ xs₂ (Nat.succ.inj h))
  | .recField _ _ :: r1, fs₂, _ :: xs₁, xs₂, h =>
      extractPlainDescValsAppend r1 fs₂ xs₁ xs₂ (Nat.succ.inj h)

private theorem semTmShiftTelMap (T : SemTables) (val : Nat → Nat)
    (δ : List ZFCSet.{5}) :
    ∀ (ts : List DTm) (ρ₁ ρ₂ : List ZFCSet.{5}) (acc : List ZFCSet.{5}),
      acc.length = ρ₁.length →
      ∀ (i : Nat) (t : DTm), listGetOpt (shiftTel δ.length ρ₁.length ts) i = some t →
      ∀ (pre : List ZFCSet.{5}), pre.length = i →
        semTm T val (pre.reverse ++ ρ₁ ++ δ ++ ρ₂) t =
        semTm T val (pre.reverse ++ ρ₁ ++ ρ₂) (ts.getD i (.sort .zero))
  | [], _, _, _, _, _, _, h, _, _ => nomatch h
  | t₀ :: ts, ρ₁, ρ₂, _, _, 0, t, h, pre, hpre => by
    cases Option.some.inj h
    cases pre with
    | nil =>
      simpa using semTmShift T val δ t₀ ρ₁ ρ₂
    | cons _ _ => cases hpre
  | t₀ :: ts, ρ₁, ρ₂, acc, hacc, i + 1, t, h, pre, hpre => by
    cases pre with
    | nil => cases hpre
    | cons p ps =>
      have hih := semTmShiftTelMap T val δ ts (p :: ρ₁) ρ₂ (p :: acc) (congrArg Nat.succ hacc)
        i t h ps (Nat.succ.inj hpre)
      simpa [List.reverse_cons, List.append_assoc] using hih

theorem telNoRecFieldRefGet (pre : List DescField) :
    ∀ (extra : Nat) (bs : List (DTm × XingLevel)),
      telNoRecFieldRef pre extra bs = true →
      ∀ (i : Nat) (b : DTm × XingLevel), listGetOpt bs i = some b →
        tmNoRecFieldRef pre (extra + i) b.1 = true
  | _, [], _, _, _, h => nomatch h
  | extra, (ty, _) :: rest, htel, 0, _, h => by
    cases Option.some.inj h
    have ⟨h1, _⟩ := boolAndTrue htel
    simpa using h1
  | extra, _ :: rest, htel, i + 1, b, h => by
    have ⟨_, h2⟩ := boolAndTrue htel
    have hstep := telNoRecFieldRefGet pre (extra + 1) rest h2 i b h
    have hIdx : extra + 1 + i = extra + (i + 1) := by omega
    rw [hIdx] at hstep
    exact hstep

theorem tmListNoRecFieldRefGet (pre : List DescField) (extra : Nat) :
    ∀ (ts : List DTm),
      tmListNoRecFieldRef pre extra ts = true →
      ∀ t, t ∈ ts → tmNoRecFieldRef pre extra t = true
  | [], _, _, h => nomatch h
  | x :: xs, hlist, t, ht => by
    have ⟨h1, h2⟩ := boolAndTrue hlist
    cases ht with
    | head => exact h1
    | tail _ hmem => exact tmListNoRecFieldRefGet pre extra xs h2 t hmem

theorem descFieldsWfBoolGet (tag univBound numIndices : Nat) :
    ∀ (depth : Nat) (fs : List DescField),
      descFieldsWfBool tag univBound numIndices depth fs = true →
      ∀ (j : Nat) (f : DescField), listGetOpt fs j = some f →
        descFieldWfBool tag univBound numIndices (depth + j) f = true
  | _, [], _, _, _, h => nomatch h
  | depth, f₀ :: rest, hwf, 0, f, h => by
    cases Option.some.inj h
    have ⟨h1, _⟩ := boolAndTrue hwf
    simpa using h1
  | depth, _ :: rest, hwf, j + 1, f, h => by
    have ⟨_, h2⟩ := boolAndTrue hwf
    have hstep := descFieldsWfBoolGet tag univBound numIndices (depth + 1) rest h2 j f h
    have hIdx : depth + 1 + j = depth + (j + 1) := by omega
    rw [hIdx] at hstep
    exact hstep

theorem telWfBoolGet (tag univBound : Nat) :
    ∀ (depth : Nat) (ts : List (DTm × XingLevel)),
      telWfBool tag univBound depth ts = true →
      ∀ (i : Nat) (entry : DTm × XingLevel), listGetOpt ts i = some entry →
        isClosedAt (depth + i) entry.1 = true
  | _, [], _, _, _, h => nomatch h
  | depth, (ty, _) :: rest, hwf, 0, _, h => by
    cases Option.some.inj h
    have ⟨h1, _⟩ := boolAndTrue hwf
    have ⟨h12, _⟩ := boolAndTrue h1
    have ⟨h123, _⟩ := boolAndTrue h12
    have ⟨hcl, _⟩ := boolAndTrue h123
    simpa using hcl
  | depth, _ :: rest, hwf, i + 1, entry, h => by
    have ⟨_, h2⟩ := boolAndTrue hwf
    have hstep := telWfBoolGet tag univBound (depth + 1) rest h2 i entry h
    have hIdx : depth + 1 + i = depth + (i + 1) := by omega
    rw [hIdx] at hstep
    exact hstep

private theorem ctorsDescWfBoolGet (tag univBound P M : Nat) :
    ∀ (cs : List CtorDesc),
      ctorsDescWfBool tag univBound P M cs = true →
      ∀ (ci : Nat) (c : CtorDesc), getCtorDesc cs ci = some c →
        ctorDescWfBool tag univBound P M c = true
  | [], _, _, _, h => nomatch h
  | c₀ :: rest, hwf, 0, c, h => by
    cases Option.some.inj h
    exact (boolAndTrue hwf).1
  | _ :: rest, hwf, ci + 1, c, h =>
    ctorsDescWfBoolGet tag univBound P M rest (boolAndTrue hwf).2 ci c h

private theorem isClosedAtListMem {bound : Nat} :
    ∀ {ts : List DTm}, isClosedAtList bound ts = true → ∀ t, t ∈ ts → isClosedAt bound t = true
  | [], _, _, h => nomatch h
  | x :: xs, hlist, t, ht => by
    have ⟨h1, h2⟩ := boolAndTrue hlist
    cases ht with
    | head => exact h1
    | tail _ hm => exact isClosedAtListMem h2 t hm

private theorem semMotiveTypeEq (T : SemTables) (val : Nat → Nat)
    (tag : Nat) (d : IndDesc) (lvls : List XingLevel) (motiveLvl : XingLevel)
    (pvals : List ZFCSet.{5}) (hpLen : pvals.length = d.params.length)
    (hIndApply : ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
      zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
      T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs)) :
    semTm T val pvals.reverse (motiveType tag d lvls motiveLvl) =
    semMotiveDom T (lvls.map (evalLevel val)) (evalLevel val motiveLvl) tag d pvals := by
  let lvlVals := lvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  unfold motiveType semMotiveDom
  rw [semTmMkPis]
  have hiMap : (instUnivList (levelAt lvls) (d.indices.map Prod.fst)).map
      (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
      semIdxTel T lvlVals d pvals := by
    unfold semIdxTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
        ts.map (fun ty (acc : List ZFCSet.{5}) => semTm T val₀ (acc.reverse ++ pvals.reverse) ty) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih =>
        refine congr2 List.cons ?_ ih
        funext acc
        dsimp only
        rw [semTmInstUniv]
        exact semTmCongrVal T hsub (acc.reverse ++ pvals.reverse) t
    exact aux (d.indices.map Prod.fst)
  rw [hiMap]
  refine zPiTelAuxCongr _ _ [] rfl (fun _ _ _ h1 h2 _ _ _ => by rw [h1] at h2; cases h2; rfl) ?_
  intro idxs hidxs
  have hiLen : idxs.length = d.indices.length := by
    have h := validTelLen hidxs
    simpa [semIdxTel] using h
  change zPi (semTm T val (idxs.reverse ++ pvals.reverse)
    (appList (.ind tag lvls) (paramVars d.params.length d.indices.length ++ paramVars d.indices.length 0)))
    (fun _ => zU (evalLevel val motiveLvl)) =
    zPi (T.indFam tag lvlVals pvals (zTuple idxs)) (fun _ => zU (evalLevel val motiveLvl))
  rw [semTmAppList, List.map_append]
  have hpVars : (paramVars d.params.length d.indices.length).map
      (semTm T val (idxs.reverse ++ pvals.reverse)) = pvals := by
    have h := semTmParamVars T val idxs.reverse pvals []
    rw [List.length_reverse, hiLen, hpLen, List.append_nil] at h
    exact h
  have hiVars : (paramVars d.indices.length 0).map
      (semTm T val (idxs.reverse ++ pvals.reverse)) = idxs := by
    have h := semTmParamVars T val [] idxs pvals.reverse
    rw [hiLen] at h
    exact h
  rw [hpVars, hiVars]
  change zPi (zAppTel (T.indVal tag lvlVals) (pvals ++ idxs)) _ = _
  rw [hIndApply idxs hidxs]

private theorem semCtorFieldsEq (T : SemTables) (val : Nat → Nat)
    (tag : Nat) (d : IndDesc) (lvls : List XingLevel)
    (pvals : List ZFCSet.{5}) (hpLen : pvals.length = d.params.length)
    (hIndApply : ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
      zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
      T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs))
    (ret : DTm) (retSem : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}) :
    ∀ (pre fs : List DescField) (allArgs : List ZFCSet.{5}),
      allArgs.length = pre.length →
      SemCtxSat T (fun p => (lvls.map (evalLevel val)).getD p 0)
        (plainFieldsCtx pre (telCtx d.params []))
        ((padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) →
      ctorFieldsNoRecRef pre fs = true →
      (∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
        listGetOpt fs j = some (.recField bs ri) →
        ∀ (plainPrefix bvals : List ZFCSet.{5}),
          plainPrefix.length = countPlainDescFields (pre ++ listTake j fs) →
          SemCtxSat T (fun p => (lvls.map (evalLevel val)).getD p 0)
            (plainFieldsCtx (pre ++ listTake j fs) (telCtx d.params []))
            ((padPlainVals (pre ++ listTake j fs) plainPrefix).reverse ++ pvals.reverse) →
          ValidTel ((bs.map Prod.fst).map (fun bTy acc =>
            semTm T (fun p => (lvls.map (evalLevel val)).getD p 0)
              (acc.reverse ++ (padPlainVals (pre ++ listTake j fs) plainPrefix).reverse ++ pvals.reverse) bTy)) bvals →
          ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals)
            (ri.map (semTm T (fun p => (lvls.map (evalLevel val)).getD p 0)
              (bvals.reverse ++ (padPlainVals (pre ++ listTake j fs) plainPrefix).reverse ++ pvals.reverse)))) →
      (∀ fullArgs, fullArgs.length = fs.length →
        SemCtxSat T (fun p => (lvls.map (evalLevel val)).getD p 0)
          (plainFieldsCtx (pre ++ fs) (telCtx d.params []))
          ((padPlainVals (pre ++ fs) (extractPlainDescVals pre allArgs ++ extractPlainDescVals fs fullArgs)).reverse ++ pvals.reverse) →
        semTm T val ((allArgs ++ fullArgs).reverse ++ pvals.reverse) ret =
        retSem (extractPlainDescVals pre allArgs ++ extractPlainDescVals fs fullArgs) (allArgs ++ fullArgs)) →
      semTm T val (allArgs.reverse ++ pvals.reverse)
        (mkPis (ctorFieldTypes tag lvls d.params.length pre.length fs) ret) =
      zFieldsPi (T.indFam tag (lvls.map (evalLevel val)) pvals)
        (descFieldsToShapes T (fun p => (lvls.map (evalLevel val)).getD p 0) pvals pre fs)
        (extractPlainDescVals pre allArgs) allArgs retSem := by
  intro pre fs
  let lvlVals := lvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  induction fs generalizing pre with
  | nil =>
    intro allArgs _ hsat _ _ hRet
    change semTm T val (allArgs.reverse ++ pvals.reverse) ret =
      retSem (extractPlainDescVals pre allArgs) allArgs
    have h0 := hRet [] rfl (by simpa [extractPlainDescVals] using hsat)
    simpa [extractPlainDescVals] using h0
  | cons f rest ih =>
    intro allArgs hallLen hsat hNoRec hRecIdx hRet
    cases f with
    | plain ty lvl =>
      have ⟨hNoRef0, hNoRecRest⟩ := boolAndTrue hNoRec
      have hDom : semTm T val (allArgs.reverse ++ pvals.reverse) (instUnivTm (levelAt lvls) ty) =
          semTm T val₀ ((padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) ty := by
        rw [semTmInstUniv, semTmCongrVal T hsub]
        exact (semTmNoRecRef T val₀ pre allArgs [] pvals.reverse ty hallLen hNoRef0).symm
      change zPi (semTm T val (allArgs.reverse ++ pvals.reverse) (instUnivTm (levelAt lvls) ty))
        (fun a => semTm T val (a :: (allArgs.reverse ++ pvals.reverse))
          (mkPis (ctorFieldTypes tag lvls d.params.length (pre.length + 1) rest) ret)) =
        zPi (semTm T val₀ ((padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) ty)
          (fun a => zFieldsPi (T.indFam tag lvlVals pvals)
            (descFieldsToShapes T val₀ pvals (pre ++ [DescField.plain ty lvl]) rest)
            (extractPlainDescVals pre allArgs ++ [a]) (allArgs ++ [a]) retSem)
      rw [hDom]
      apply zPi_congr
      intro a ha
      have hLen1 : (allArgs ++ [a]).length = (pre ++ [DescField.plain ty lvl]).length := by
        simp [hallLen]
      have hPlain1 : extractPlainDescVals (pre ++ [DescField.plain ty lvl]) (allArgs ++ [a]) =
          extractPlainDescVals pre allArgs ++ [a] :=
        extractPlainDescValsAppend pre [DescField.plain ty lvl] allArgs [a] hallLen
      have hpreLen1 : (pre ++ [DescField.plain ty lvl]).length = pre.length + 1 := by simp
      have hsat1 : SemCtxSat T val₀
          (plainFieldsCtx (pre ++ [DescField.plain ty lvl]) (telCtx d.params []))
          ((padPlainVals (pre ++ [DescField.plain ty lvl])
            (extractPlainDescVals (pre ++ [DescField.plain ty lvl]) (allArgs ++ [a]))).reverse ++ pvals.reverse) := by
        rw [hPlain1, plainFieldsCtxAppendPlain,
            padPlainValsAppendPlain pre (extractPlainDescVals pre allArgs) (extractPlainDescValsLen pre allArgs hallLen) ty lvl a,
            List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
        exact ⟨ha, hsat⟩
      have hstep := ih (pre ++ [DescField.plain ty lvl]) (allArgs ++ [a]) hLen1 hsat1 hNoRecRest
        (fun j bs ri hopt pp bv hppLen hppSat hbv => by
          have h := hRecIdx (j + 1) bs ri hopt pp bv
            (by simpa [List.append_assoc] using hppLen)
            (by simpa [List.append_assoc] using hppSat)
            (by simpa [List.append_assoc] using hbv)
          simpa [List.append_assoc] using h)
        (fun fullArgs hfl hsatFull => by
          have h := hRet (a :: fullArgs) (congrArg Nat.succ hfl)
            (by simpa [hPlain1, extractPlainDescVals, List.append_assoc] using hsatFull)
          simpa [hPlain1, extractPlainDescVals, List.append_assoc] using h)
      rw [hpreLen1, hPlain1, List.reverse_append, List.append_assoc] at hstep
      exact hstep
    | recField binders retIndices =>
      have ⟨h12, hNoRecRest⟩ := boolAndTrue hNoRec
      have ⟨hBindNoRef, hRetNoRef⟩ := boolAndTrue h12
      have hDom : semTm T val (allArgs.reverse ++ pvals.reverse)
          (ctorFieldType tag lvls d.params.length pre.length (DescField.recField binders retIndices)) =
          zPiTel ((binders.map Prod.fst).map (fun bTy (bvals : List ZFCSet.{5}) =>
            semTm T val₀ (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) bTy))
            (fun bvals => T.indFam tag lvlVals pvals
              (zTuple (retIndices.map (semTm T val₀
                (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse))))) := by
        unfold ctorFieldType
        rw [semTmMkPis]
        have hbMap : (instUnivList (levelAt lvls) (binders.map Prod.fst)).map
            (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
            (binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
              semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
          have aux : ∀ ts : List DTm,
              (instUnivList (levelAt lvls) ts).map
                (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
              ts.map (fun bTy (acc : List ZFCSet.{5}) => semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
            intro ts; induction ts with
            | nil => rfl
            | cons t ts ihts =>
              refine congr2 List.cons ?_ ihts
              funext acc
              dsimp only
              rw [semTmInstUniv, semTmCongrVal T hsub, List.append_assoc]
          exact aux (binders.map Prod.fst)
        rw [hbMap]
        refine zPiTelAuxCongr _ _ [] (by simp) ?_ ?_
        · intro i B₁ B₂ hB₁ hB₂ bPre hbPreLen _
          have hiLt : i < binders.length := by
            have h := uGetOptLtLen hB₁
            simpa using h
          obtain ⟨b, hb⟩ := listGetOptOfLt binders i hiLt
          have hbu : uGetOpt binders i = some b := (uGetOptEqListGetOpt binders i).trans hb
          have hB1Eq : B₁ = fun acc => semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) b.1 :=
            Option.some.inj (hB₁.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
          have hB2Eq : B₂ = fun acc => semTm T val₀
              (acc.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) b.1 :=
            Option.some.inj (hB₂.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
          rw [hB1Eq, hB2Eq, List.nil_append]
          have hnr := telNoRecFieldRefGet pre 0 binders hBindNoRef i b hb
          rw [Nat.zero_add, ← hbPreLen] at hnr
          exact (semTmNoRecRef T val₀ pre allArgs bPre pvals.reverse b.1 hallLen hnr).symm
        · intro bvals hbvals
          have hbLen : bvals.length = binders.length := by
            have h := validTelLen hbvals
            simpa using h
          rw [semTmAppList, List.map_append]
          have hpVars : (paramVars d.params.length (pre.length + binders.length)).map
              (semTm T val (bvals.reverse ++ (allArgs.reverse ++ pvals.reverse))) = pvals := by
            have h := semTmParamVars T val (bvals.reverse ++ allArgs.reverse) pvals []
            have hlen : (bvals.reverse ++ allArgs.reverse).length = pre.length + binders.length := by
              simp [hbLen, hallLen, Nat.add_comm]
            rw [hlen, hpLen, List.append_nil, List.append_assoc] at h
            exact h
          have hiMap : (instUnivList (levelAt lvls) retIndices).map
              (semTm T val (bvals.reverse ++ (allArgs.reverse ++ pvals.reverse))) =
              retIndices.map (semTm T val₀
                (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse)) := by
            have aux : ∀ ts : List DTm,
                (∀ t, t ∈ ts → tmNoRecFieldRef pre binders.length t = true) →
                (instUnivList (levelAt lvls) ts).map
                  (semTm T val (bvals.reverse ++ (allArgs.reverse ++ pvals.reverse))) =
                ts.map (semTm T val₀
                  (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse)) := by
              intro ts hts; induction ts with
              | nil => rfl
              | cons t ts ihts =>
                refine congr2 List.cons ?_ (ihts (fun x hx => hts x (List.mem_cons_of_mem _ hx)))
                rw [semTmInstUniv, semTmCongrVal T hsub, ← List.append_assoc]
                have hnr := hts t List.mem_cons_self
                rw [← hbLen] at hnr
                exact (semTmNoRecRef T val₀ pre allArgs bvals pvals.reverse t hallLen hnr).symm
            exact aux retIndices (tmListNoRecFieldRefGet pre binders.length retIndices hRetNoRef)
          rw [hpVars, hiMap]
          have hbvalsPad : ValidTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
              semTm T val₀ (acc.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) bTy)) bvals := by
            refine validTelAuxTransport _ _ [] bvals (by simp) ?_ hbvals
            intro i B₁ B₂ hB₁ hB₂ bPre hbPreLen _
            have hiLt : i < binders.length := by have h := uGetOptLtLen hB₁; simpa using h
            obtain ⟨b, hb⟩ := listGetOptOfLt binders i hiLt
            have hbu : uGetOpt binders i = some b := (uGetOptEqListGetOpt binders i).trans hb
            have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
            have hB2Eq := Option.some.inj (hB₂.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
            rw [hB1Eq, hB2Eq, List.nil_append]
            have hnr := telNoRecFieldRefGet pre 0 binders hBindNoRef i b hb
            rw [Nat.zero_add, ← hbPreLen] at hnr
            exact (semTmNoRecRef T val₀ pre allArgs bPre pvals.reverse b.1 hallLen hnr).symm
          have hIdxValid := hRecIdx 0 binders retIndices rfl (extractPlainDescVals pre allArgs) bvals
            (by simp only [listTake, List.append_nil]; exact extractPlainDescValsLen pre allArgs hallLen)
            (by simp only [listTake, List.append_nil]; exact hsat)
            (by simp only [listTake, List.append_nil]; exact hbvalsPad)
          simp only [listTake, List.append_nil] at hIdxValid
          exact hIndApply _ hIdxValid
      change zPi (semTm T val (allArgs.reverse ++ pvals.reverse)
          (ctorFieldType tag lvls d.params.length pre.length (DescField.recField binders retIndices)))
        (fun fn => semTm T val (fn :: (allArgs.reverse ++ pvals.reverse))
          (mkPis (ctorFieldTypes tag lvls d.params.length (pre.length + 1) rest) ret)) =
        zPi (zPiTel _ _)
          (fun fn => zFieldsPi (T.indFam tag lvlVals pvals)
            (descFieldsToShapes T val₀ pvals (pre ++ [DescField.recField binders retIndices]) rest)
            (extractPlainDescVals pre allArgs) (allArgs ++ [fn]) retSem)
      rw [hDom]
      simp only [List.map_map]
      apply zPi_congr
      intro fn _
      have hLen1 : (allArgs ++ [fn]).length = (pre ++ [DescField.recField binders retIndices]).length := by
        simp [hallLen]
      have hPlain1 : extractPlainDescVals (pre ++ [DescField.recField binders retIndices]) (allArgs ++ [fn]) =
          extractPlainDescVals pre allArgs := by
        rw [extractPlainDescValsAppend pre [DescField.recField binders retIndices] allArgs [fn] hallLen]
        simp [extractPlainDescVals]
      have hpreLen1 : (pre ++ [DescField.recField binders retIndices]).length = pre.length + 1 := by simp
      have hsat1 : SemCtxSat T val₀
          (plainFieldsCtx (pre ++ [DescField.recField binders retIndices]) (telCtx d.params []))
          ((padPlainVals (pre ++ [DescField.recField binders retIndices])
            (extractPlainDescVals (pre ++ [DescField.recField binders retIndices]) (allArgs ++ [fn]))).reverse ++ pvals.reverse) := by
        rw [hPlain1, plainFieldsCtxAppendRec,
            padPlainValsAppendRec pre (extractPlainDescVals pre allArgs) (extractPlainDescValsLen pre allArgs hallLen) binders retIndices,
            List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
        exact ⟨zEmpty_mem_zPropU, hsat⟩
      have hstep := ih (pre ++ [DescField.recField binders retIndices]) (allArgs ++ [fn]) hLen1 hsat1 hNoRecRest
        (fun j bs ri hopt pp bv hppLen hppSat hbv => by
          have h := hRecIdx (j + 1) bs ri hopt pp bv
            (by simpa [List.append_assoc] using hppLen)
            (by simpa [List.append_assoc] using hppSat)
            (by simpa [List.append_assoc] using hbv)
          simpa [List.append_assoc] using h)
        (fun fullArgs hfl hsatFull => by
          have h := hRet (fn :: fullArgs) (congrArg Nat.succ hfl)
            (by simpa [hPlain1, extractPlainDescVals, List.append_assoc] using hsatFull)
          simpa [hPlain1, extractPlainDescVals, List.append_assoc] using h)
      rw [hpreLen1, hPlain1, List.reverse_append, List.append_assoc] at hstep
      exact hstep

/-- Semantic validity of constructor return indices and recursive field target indices for `d`. -/
def IndRetIndicesSemValid (T : SemTables) (lvlVals : List Nat) (d : IndDesc) : Prop :=
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  ∀ pvals, ValidTel (semParamTel T lvlVals d) pvals →
    ∀ c, c ∈ d.ctors →
      (∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
        listGetOpt c.fields j = some (.recField bs ri) →
        ∀ (plainPrefix bvals : List ZFCSet.{5}),
          plainPrefix.length = countPlainDescFields (listTake j c.fields) →
          SemCtxSat T val₀ (plainFieldsCtx (listTake j c.fields) (telCtx d.params []))
            ((padPlainVals (listTake j c.fields) plainPrefix).reverse ++ pvals.reverse) →
          ValidTel ((bs.map Prod.fst).map (fun bTy acc =>
            semTm T val₀ (acc.reverse ++ (padPlainVals (listTake j c.fields) plainPrefix).reverse ++ pvals.reverse) bTy)) bvals →
          ValidTel (semIdxTel T lvlVals d pvals)
            (ri.map (semTm T val₀ (bvals.reverse ++ (padPlainVals (listTake j c.fields) plainPrefix).reverse ++ pvals.reverse)))) ∧
      (∀ plainAll, plainAll.length = countPlainDescFields c.fields →
        SemCtxSat T val₀ (plainFieldsCtx c.fields (telCtx d.params []))
          ((padPlainVals c.fields plainAll).reverse ++ pvals.reverse) →
        ValidTel (semIdxTel T lvlVals d pvals)
          (c.retIndices.map (semTm T val₀ ((padPlainVals c.fields plainAll).reverse ++ pvals.reverse))))

theorem semCtorTypeEq (T : SemTables) (val : Nat → Nat)
    (tag : Nat) (d : IndDesc) (c : CtorDesc) (lvls : List XingLevel)
    (hcMem : c ∈ d.ctors)
    (hNoRec : ctorNoRecRef c = true)
    (hRetValid : IndRetIndicesSemValid T (lvls.map (evalLevel val)) d)
    (hIndApply : ∀ pvals, ValidTel (semParamTel T (lvls.map (evalLevel val)) d) pvals →
      ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
        zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
        T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs)) :
    semTm T val [] (ctorType tag d c lvls) =
    zPiTel (semParamTel T (lvls.map (evalLevel val)) d) (fun pvals =>
      zCtorType (T.indFam tag (lvls.map (evalLevel val)) pvals)
        (ctorDescToShape T (lvls.map (evalLevel val)) pvals c)) := by
  let lvlVals := lvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  have ⟨hFieldsNoRec, hRetNoRec⟩ := boolAndTrue hNoRec
  unfold ctorType
  rw [semTmMkPis]
  have hpMap : (instUnivList (levelAt lvls) (d.params.map Prod.fst)).map
      (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ []) ty) = semParamTel T lvlVals d := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ []) ty) =
        ts.map (fun ty (acc : List ZFCSet.{5}) => semTm T val₀ acc.reverse ty) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih =>
        refine congr2 List.cons ?_ ih
        funext acc
        dsimp only
        rw [List.append_nil, semTmInstUniv]
        exact semTmCongrVal T hsub acc.reverse t
    exact aux (d.params.map Prod.fst)
  rw [hpMap]
  refine zPiTelAuxCongr _ _ [] rfl (fun _ _ _ h1 h2 _ _ _ => by rw [h1] at h2; cases h2; rfl) ?_
  intro pvals hpvals
  have hpLen : pvals.length = d.params.length := by
    have h := validTelLen hpvals; simpa [semParamTel] using h
  rw [List.append_nil]
  have hInner := semCtorFieldsEq T val tag d lvls pvals hpLen (hIndApply pvals hpvals)
    (appList (.ind tag lvls) (paramVars d.params.length c.fields.length ++ instUnivList (levelAt lvls) c.retIndices))
    (fun plainAll _ => T.indFam tag lvlVals pvals ((ctorDescToShape T lvlVals pvals c).retIdx plainAll))
    [] c.fields [] rfl (by simp only [plainFieldsCtx, padPlainVals, List.reverse_nil, List.nil_append]; exact semCtxSatParamTel hpvals) hFieldsNoRec
    (fun j bs ri hopt pp bv hppLen hppSat hbv => (hRetValid pvals hpvals c hcMem).1 j bs ri hopt pp bv hppLen hppSat hbv)
    (fun fullArgs hfl hsatFull => by
      simp only [List.nil_append, extractPlainDescVals] at hsatFull ⊢
      rw [semTmAppList, List.map_append]
      have hpVars : (paramVars d.params.length c.fields.length).map
          (semTm T val (fullArgs.reverse ++ pvals.reverse)) = pvals := by
        have h := semTmParamVars T val fullArgs.reverse pvals []
        rw [List.length_reverse, hfl, hpLen, List.append_nil] at h
        exact h
      have hiMap : (instUnivList (levelAt lvls) c.retIndices).map
          (semTm T val (fullArgs.reverse ++ pvals.reverse)) =
          c.retIndices.map (semTm T val₀
            ((padPlainVals c.fields (extractPlainDescVals c.fields fullArgs)).reverse ++ pvals.reverse)) := by
        have aux : ∀ ts : List DTm,
            (∀ t, t ∈ ts → tmNoRecFieldRef c.fields 0 t = true) →
            (instUnivList (levelAt lvls) ts).map (semTm T val (fullArgs.reverse ++ pvals.reverse)) =
            ts.map (semTm T val₀
              ((padPlainVals c.fields (extractPlainDescVals c.fields fullArgs)).reverse ++ pvals.reverse)) := by
          intro ts hts; induction ts with
          | nil => rfl
          | cons t ts ihts =>
            refine congr2 List.cons ?_ (ihts (fun x hx => hts x (List.mem_cons_of_mem _ hx)))
            rw [semTmInstUniv, semTmCongrVal T hsub]
            exact (semTmNoRecRef T val₀ c.fields fullArgs [] pvals.reverse t hfl
              (hts t List.mem_cons_self)).symm
        exact aux c.retIndices (tmListNoRecFieldRefGet c.fields 0 c.retIndices hRetNoRec)
      rw [hpVars, hiMap]
      have hRetOk := (hRetValid pvals hpvals c hcMem).2 (extractPlainDescVals c.fields fullArgs)
        (extractPlainDescValsLen c.fields fullArgs hfl) hsatFull
      exact hIndApply pvals hpvals _ hRetOk)
  simp only [zCtorType, ctorDescToShape, extractPlainDescVals] at hInner ⊢
  exact hInner

private theorem semMinorIhsEq (T : SemTables) (val : Nat → Nat)
    (d : IndDesc) (c : CtorDesc) (lvls : List XingLevel)
    (pvals allArgs : List ZFCSet.{5}) (motiveVal : ZFCSet.{5})
    (hAllLen : allArgs.length = c.fields.length)
    (hRetLen : ∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
      listGetOpt c.fields j = some (.recField bs ri) → ri.length = d.indices.length)
    (ret : DTm) (retVal : ZFCSet.{5}) :
    ∀ (pre fs : List DescField) (ihAcc : List ZFCSet.{5}),
      pre ++ fs = c.fields →
      ctorFieldsNoRecRef pre fs = true →
      (∀ ihRest, ihRest.length = Dao.Core.WenSemantics.XingDesc.countRecFields fs →
        semTm T val ((ihAcc ++ ihRest).reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse) ret = retVal) →
      semTm T val (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
        (mkPis (minorIhTypes lvls c.fields.length pre.length ihAcc.length fs) ret) =
      zIhsPi (semMotiveFn d.indices.length motiveVal)
        (descFieldsToShapes T (fun p => (lvls.map (evalLevel val)).getD p 0) pvals pre fs)
        (extractPlainDescVals pre (uTake pre.length allArgs))
        (allArgs.drop pre.length) retVal := by
  let lvlVals := lvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  intro pre fs
  induction fs generalizing pre with
  | nil =>
    intro ihAcc hEq _ hRet
    have hpreEq : pre = c.fields := by simpa using hEq
    have hdrop : allArgs.drop pre.length = [] := by
      rw [hpreEq, ← hAllLen, List.drop_length]
    rw [hdrop]
    change semTm T val (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse) ret = retVal
    simpa using hRet [] rfl
  | cons f rest ih =>
    intro ihAcc hEq hNoRec hRet
    have hpreLt : pre.length < allArgs.length := by
      rw [hAllLen, ← hEq, List.length_append, List.length_cons]; omega
    have hdropCons : allArgs.drop pre.length = allArgs.getD pre.length zEmpty :: allArgs.drop (pre.length + 1) :=
      uDropCons zEmpty allArgs pre.length hpreLt
    have htakeSucc : uTake (pre.length + 1) allArgs =
        uTake pre.length allArgs ++ [allArgs.getD pre.length zEmpty] :=
      uTakeSucc zEmpty allArgs pre.length hpreLt
    have htakeLen : (uTake pre.length allArgs).length = pre.length :=
      uTakeLenLe pre.length allArgs (Nat.le_of_lt hpreLt)
    cases f with
    | plain ty lvl =>
      have ⟨_, hNoRecRest⟩ := boolAndTrue hNoRec
      rw [hdropCons]
      change semTm T val (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
          (mkPis (minorIhTypes lvls c.fields.length (pre.length + 1) ihAcc.length rest) ret) =
        zIhsPi (semMotiveFn d.indices.length motiveVal)
          (descFieldsToShapes T val₀ pvals (pre ++ [DescField.plain ty lvl]) rest)
          (extractPlainDescVals pre (uTake pre.length allArgs) ++ [allArgs.getD pre.length zEmpty])
          (allArgs.drop (pre.length + 1)) retVal
      have hPlain1 : extractPlainDescVals (pre ++ [DescField.plain ty lvl]) (uTake (pre.length + 1) allArgs) =
          extractPlainDescVals pre (uTake pre.length allArgs) ++ [allArgs.getD pre.length zEmpty] := by
        rw [htakeSucc, extractPlainDescValsAppend pre [DescField.plain ty lvl] _ _ htakeLen]; rfl
      have hstep := ih (pre ++ [DescField.plain ty lvl]) ihAcc (by simpa [List.append_assoc] using hEq) hNoRecRest hRet
      have hlen1 : (pre ++ [DescField.plain ty lvl]).length = pre.length + 1 := by simp
      rw [hlen1, hPlain1] at hstep
      exact hstep
    | recField binders retIndices =>
      have ⟨h12, hNoRecRest⟩ := boolAndTrue hNoRec
      have ⟨hBindNoRef, hRetNoRef⟩ := boolAndTrue h12
      rw [hdropCons]
      let j := pre.length
      let r := ihAcc.length
      let F := c.fields.length
      let rem := (allArgs.drop j).reverse
      let preArgs := (uTake j allArgs).reverse
      have hremLen : rem.length = F - j := by simp only [rem, F, List.length_reverse, List.length_drop, hAllLen]
      have hpreArgsLen : preArgs.length = j := by simp only [preArgs, j, List.length_reverse, htakeLen]
      have hsplit : allArgs.reverse = rem ++ preArgs := (uTakeDropReverse allArgs j (Nat.le_of_lt hpreLt)).symm
      have hδLen : (ihAcc.reverse ++ rem).length = r + (F - j) := by simp [r, hremLen]
      let bTys := shiftTel (r + (F - j)) 0 (shiftTel 1 j (instUnivList (levelAt lvls) (binders.map Prod.fst)))
      let rIdxs := shiftList (r + (F - j)) binders.length (shiftList 1 (j + binders.length) (instUnivList (levelAt lvls) retIndices))
      let ihTy := mkIhTerm (.var (r + F)) (.var (r + (F - 1 - j))) bTys rIdxs
      have hDom : semTm T val (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse) ihTy =
          zPiTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
            semTm T val₀ (acc.reverse ++ (padPlainVals pre (extractPlainDescVals pre (uTake j allArgs))).reverse ++ pvals.reverse) bTy))
            (fun bvals => semMotiveFn d.indices.length motiveVal
              (zTuple (retIndices.map (semTm T val₀
                (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre (uTake j allArgs))).reverse ++ pvals.reverse))))
              (zAppTel (allArgs.getD j zEmpty) bvals)) := by
        unfold ihTy mkIhTerm
        rw [semTmMkPis]
        have hbTysLen : bTys.length = binders.length := by
          have auxL : ∀ d c (ts : List DTm), (shiftTel d c ts).length = ts.length := by
            intro d c ts; induction ts generalizing c with
            | nil => rfl
            | cons _ _ ihs => exact congrArg Nat.succ (ihs (c + 1))
          simp only [bTys, auxL, instUnivListLen, List.length_map]
        refine zPiTelAuxCongr _ _ [] (by simpa using hbTysLen) ?_ ?_
        · intro i B₁ B₂ hB₁ hB₂ bPre hbPreLen _
          have hiLt : i < binders.length := by
            have h := uGetOptLtLen hB₂; simpa using h
          obtain ⟨b, hb⟩ := listGetOptOfLt binders i hiLt
          have hbu : uGetOpt binders i = some b := (uGetOptEqListGetOpt binders i).trans hb
          have hgetOptShiftTel : ∀ (d c : Nat) (ts : List DTm) (n : Nat) (t : DTm),
              uGetOpt ts n = some t → uGetOpt (shiftTel d c ts) n = some (shift d (c + n) t) := by
            intro d c ts; induction ts generalizing c with
            | nil => intro _ _ h; cases h
            | cons x xs ihx =>
              intro n t h; cases n with
              | zero => cases Option.some.inj h; change some (shift d c x) = some (shift d (c + 0) x); rw [Nat.add_zero]
              | succ n' =>
                have h1 := ihx (c + 1) n' t h
                have hIdx : c + 1 + n' = c + (n' + 1) := by omega
                rw [hIdx] at h1; exact h1
          have hgetOptInst : ∀ (sub : Nat → XingLevel) (ts : List DTm) (n : Nat) (t : DTm),
              uGetOpt ts n = some t → uGetOpt (instUnivList sub ts) n = some (instUnivTm sub t) := by
            intro sub ts; induction ts with
            | nil => intro _ _ h; cases h
            | cons x xs ihx =>
              intro n t h; cases n with
              | zero => cases Option.some.inj h; rfl
              | succ n' => exact ihx n' t h
          have hB1t := hgetOptShiftTel (r + (F - j)) 0 _ i _
            (hgetOptShiftTel 1 j _ i _ (hgetOptInst (levelAt lvls) _ i _ (uGetOptMap Prod.fst binders i b hbu)))
          have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ bTys i _ hB1t))
          have hB2Eq := Option.some.inj (hB₂.symm.trans
            (uGetOptMap _ (binders.map Prod.fst) i b.1 (uGetOptMap Prod.fst binders i b hbu)))
          rw [hB1Eq, hB2Eq, List.nil_append, Nat.zero_add, hsplit]
          dsimp only
          have hsh1 : semTm T val (bPre.reverse ++ (ihAcc.reverse ++ (rem ++ preArgs) ++ motiveVal :: pvals.reverse))
              (shift (r + (F - j)) i (shift 1 (j + i) (instUnivTm (levelAt lvls) b.1))) =
              semTm T val (bPre.reverse ++ (preArgs ++ motiveVal :: pvals.reverse))
              (shift 1 (j + i) (instUnivTm (levelAt lvls) b.1)) := by
            have h := semTmShift T val (ihAcc.reverse ++ rem) (shift 1 (j + i) (instUnivTm (levelAt lvls) b.1))
              bPre.reverse (preArgs ++ motiveVal :: pvals.reverse)
            rw [hδLen, List.length_reverse, hbPreLen] at h
            simpa [List.append_assoc] using h
          have hsh2 : semTm T val (bPre.reverse ++ (preArgs ++ motiveVal :: pvals.reverse))
              (shift 1 (j + i) (instUnivTm (levelAt lvls) b.1)) =
              semTm T val (bPre.reverse ++ preArgs ++ pvals.reverse) (instUnivTm (levelAt lvls) b.1) := by
            have h := semTmShift T val [motiveVal] (instUnivTm (levelAt lvls) b.1)
              (bPre.reverse ++ preArgs) pvals.reverse
            have hlen : (bPre.reverse ++ preArgs).length = j + i := by
              simp [hbPreLen, hpreArgsLen, Nat.add_comm]
            rw [hlen] at h
            simpa [List.append_assoc] using h
          rw [hsh1, hsh2, semTmInstUniv, semTmCongrVal T hsub]
          have hnr := telNoRecFieldRefGet pre 0 binders hBindNoRef i b hb
          rw [Nat.zero_add, ← hbPreLen] at hnr
          exact (semTmNoRecRef T val₀ pre (uTake j allArgs) bPre pvals.reverse b.1 htakeLen hnr).symm
        · intro bvals hbvals
          have hbLen : bvals.length = binders.length := by
            have h := validTelLen hbvals
            simpa [hbTysLen] using h
          rw [semTmAppList, List.map_append]
          have hMotiveVar : semTm T val (bvals.reverse ++ (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse))
              (shift bTys.length 0 (.var (r + F))) = motiveVal := by
            have h := semTmShift0 T val bvals.reverse (.var (r + F))
              (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
            rw [List.length_reverse, hbLen, ← hbTysLen] at h
            rw [h]
            change (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse).getD (r + F) zEmpty = motiveVal
            have hlen : (ihAcc.reverse ++ allArgs.reverse).length = r + F := by simp [r, F, hAllLen]
            rw [listGetDAppendRight zEmpty (ihAcc.reverse ++ allArgs.reverse) (motiveVal :: pvals.reverse) (r + F)
              (by omega), hlen, Nat.sub_self]; rfl
          have hFieldVar : semTm T val (bvals.reverse ++ (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse))
              (appList (shift bTys.length 0 (.var (r + (F - 1 - j)))) (paramVars bTys.length 0)) =
              zAppTel (allArgs.getD j zEmpty) bvals := by
            rw [semTmAppList]
            have hfv : semTm T val (bvals.reverse ++ (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse))
                (shift bTys.length 0 (.var (r + (F - 1 - j)))) = allArgs.getD j zEmpty := by
              have h := semTmShift0 T val bvals.reverse (.var (r + (F - 1 - j)))
                (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
              rw [List.length_reverse, hbLen, ← hbTysLen] at h
              rw [h]
              change (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse).getD (r + (F - 1 - j)) zEmpty = _
              rw [List.append_assoc,
                  listGetDAppendRight zEmpty ihAcc.reverse (allArgs.reverse ++ motiveVal :: pvals.reverse)
                    (r + (F - 1 - j)) (by simp [r])]
              have hsub1 : r + (F - 1 - j) - ihAcc.reverse.length = F - 1 - j := by simp [r]
              rw [hsub1, listGetDAppendLeft zEmpty allArgs.reverse (motiveVal :: pvals.reverse) (F - 1 - j)
                (by rw [List.length_reverse, hAllLen]; omega),
                listGetDReverse zEmpty allArgs (F - 1 - j) (by rw [hAllLen]; omega)]
              have hIdx : allArgs.length - 1 - (F - 1 - j) = j := by rw [hAllLen]; omega
              rw [hIdx]
            have hbv : (paramVars bTys.length 0).map
                (semTm T val (bvals.reverse ++ (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse))) = bvals := by
              have h := semTmParamVars T val [] bvals (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
              rw [hbLen, ← hbTysLen] at h
              exact h
            rw [hfv, hbv]
          have hrIdxsMap : rIdxs.map
              (semTm T val (bvals.reverse ++ (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse))) =
              retIndices.map (semTm T val₀
                (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre (uTake j allArgs))).reverse ++ pvals.reverse)) := by
            have aux : ∀ ts : List DTm,
                (∀ t, t ∈ ts → tmNoRecFieldRef pre binders.length t = true) →
                (shiftList (r + (F - j)) binders.length (shiftList 1 (j + binders.length) (instUnivList (levelAt lvls) ts))).map
                  (semTm T val (bvals.reverse ++ (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse))) =
                ts.map (semTm T val₀
                  (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre (uTake j allArgs))).reverse ++ pvals.reverse)) := by
              intro ts hts; induction ts with
              | nil => rfl
              | cons t ts ihts =>
                refine congr2 List.cons ?_ (ihts (fun x hx => hts x (List.mem_cons_of_mem _ hx)))
                rw [hsplit]
                have hsh1 : semTm T val (bvals.reverse ++ (ihAcc.reverse ++ (rem ++ preArgs) ++ motiveVal :: pvals.reverse))
                    (shift (r + (F - j)) binders.length (shift 1 (j + binders.length) (instUnivTm (levelAt lvls) t))) =
                    semTm T val (bvals.reverse ++ (preArgs ++ motiveVal :: pvals.reverse))
                    (shift 1 (j + binders.length) (instUnivTm (levelAt lvls) t)) := by
                  have h := semTmShift T val (ihAcc.reverse ++ rem)
                    (shift 1 (j + binders.length) (instUnivTm (levelAt lvls) t))
                    bvals.reverse (preArgs ++ motiveVal :: pvals.reverse)
                  rw [hδLen, List.length_reverse, hbLen] at h
                  simpa [List.append_assoc] using h
                have hsh2 : semTm T val (bvals.reverse ++ (preArgs ++ motiveVal :: pvals.reverse))
                    (shift 1 (j + binders.length) (instUnivTm (levelAt lvls) t)) =
                    semTm T val (bvals.reverse ++ preArgs ++ pvals.reverse) (instUnivTm (levelAt lvls) t) := by
                  have h := semTmShift T val [motiveVal] (instUnivTm (levelAt lvls) t)
                    (bvals.reverse ++ preArgs) pvals.reverse
                  have hlen : (bvals.reverse ++ preArgs).length = j + binders.length := by
                    simp [hbLen, hpreArgsLen, Nat.add_comm]
                  rw [hlen] at h
                  simpa [List.append_assoc] using h
                rw [hsh1, hsh2, semTmInstUniv, semTmCongrVal T hsub]
                have hnr := hts t List.mem_cons_self
                rw [← hbLen] at hnr
                exact (semTmNoRecRef T val₀ pre (uTake j allArgs) bvals pvals.reverse t htakeLen hnr).symm
            exact aux retIndices (tmListNoRecFieldRefGet pre binders.length retIndices hRetNoRef)
          have hrLen : (retIndices.map (semTm T val₀
              (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre (uTake j allArgs))).reverse ++ pvals.reverse))).length =
              d.indices.length := by
            rw [List.length_map]
            have hgetC : listGetOpt c.fields j = some (.recField binders retIndices) := by
              rw [← hEq]; exact listGetOptAppendLen pre (.recField binders retIndices :: rest)
            exact hRetLen j binders retIndices hgetC
          rw [hMotiveVar, hrIdxsMap]
          change zAppTel motiveVal (_ ++ [semTm T val _ _]) = _
          rw [hFieldVar]
          unfold semMotiveFn
          rw [zTupleUnpack_zTuple hrLen]
      change zPi (semTm T val (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse) ihTy)
        (fun ihVal => semTm T val (ihVal :: (ihAcc.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse))
          (mkPis (minorIhTypes lvls c.fields.length (pre.length + 1) (ihAcc.length + 1) rest) ret)) =
        zPi (zPiTel _ _)
          (fun _ => zIhsPi (semMotiveFn d.indices.length motiveVal)
            (descFieldsToShapes T val₀ pvals (pre ++ [DescField.recField binders retIndices]) rest)
            (extractPlainDescVals pre (uTake j allArgs)) (allArgs.drop (j + 1)) retVal)
      rw [hDom]
      simp only [List.map_map]
      apply zPi_congr
      intro ihVal _
      have hPlain1 : extractPlainDescVals (pre ++ [DescField.recField binders retIndices]) (uTake (j + 1) allArgs) =
          extractPlainDescVals pre (uTake j allArgs) := by
        rw [htakeSucc, extractPlainDescValsAppend pre [DescField.recField binders retIndices] _ _ htakeLen]
        simp only [extractPlainDescVals, List.append_nil]; rfl
      have hstep := ih (pre ++ [DescField.recField binders retIndices]) (ihAcc ++ [ihVal])
        (by simpa [List.append_assoc] using hEq) hNoRecRest
        (fun ihRest hrl => by
          have h := hRet (ihVal :: ihRest) (congrArg Nat.succ hrl)
          simpa [List.append_assoc] using h)
      have hlen1 : (pre ++ [DescField.recField binders retIndices]).length = j + 1 := by simp [j]
      have hihLen1 : (ihAcc ++ [ihVal]).length = ihAcc.length + 1 := by simp
      rw [hlen1, hihLen1, hPlain1] at hstep
      simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.append_assoc] at hstep ⊢
      exact hstep

private theorem semMinorTypeEq (T : SemTables) (val : Nat → Nat)
    (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (lvls : List XingLevel)
    (hcMem : c ∈ d.ctors)
    (hwf : IndDescWf tag d) (hcGet : getCtorDesc d.ctors ci = some c)
    (hNoRec : ctorNoRecRef c = true)
    (hRetValid : IndRetIndicesSemValid T (lvls.map (evalLevel val)) d)
    (pvals : List ZFCSet.{5}) (hpvals : ValidTel (semParamTel T (lvls.map (evalLevel val)) d) pvals)
    (hIndApply : ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
      zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
      T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs))
    (motiveVal : ZFCSet.{5}) :
    semTm T val (motiveVal :: pvals.reverse) (minorType tag ci d c lvls) =
    semMinorDom T (lvls.map (evalLevel val)) tag ci d c pvals motiveVal := by
  let lvlVals := lvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  have hpLen : pvals.length = d.params.length := by
    have h := validTelLen hpvals; simpa [semParamTel] using h
  have hcWf := ctorsDescWfBoolGet tag d.univParams d.params.length d.indices.length d.ctors hwf.ctorsWf ci c hcGet
  have ⟨h1234, _⟩ := boolAndTrue hcWf
  have ⟨h123, _⟩ := boolAndTrue h1234
  have ⟨h12, _⟩ := boolAndTrue h123
  have ⟨hFieldsWf, hRetLenB⟩ := boolAndTrue h12
  have hRetLenC : c.retIndices.length = d.indices.length := natEqBoolTrue hRetLenB
  have ⟨hFieldsNoRec, hRetNoRec⟩ := boolAndTrue hNoRec
  have hRecRetLen : ∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
      listGetOpt c.fields j = some (.recField bs ri) → ri.length = d.indices.length := by
    intro j bs ri hopt
    have hfw := descFieldsWfBoolGet tag d.univParams d.indices.length d.params.length c.fields hFieldsWf j _ hopt
    have ⟨hf1, _⟩ := boolAndTrue hfw
    have ⟨hf12, _⟩ := boolAndTrue hf1
    have ⟨hf123, _⟩ := boolAndTrue hf12
    exact natEqBoolTrue (boolAndTrue hf123).2
  unfold minorType semMinorDom zMinorType
  -- Shift-strip outer `minorFieldTypes` via an induction mirroring `semCtorFieldsEq`
  have hFieldsEq : ∀ (pre fs : List DescField) (allArgs : List ZFCSet.{5}),
      allArgs.length = pre.length →
      SemCtxSat T val₀ (plainFieldsCtx pre (telCtx d.params []))
        ((padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) →
      pre ++ fs = c.fields →
      ctorFieldsNoRecRef pre fs = true →
      semTm T val (allArgs.reverse ++ motiveVal :: pvals.reverse)
        (mkPis (minorFieldTypes tag lvls d.params.length pre.length fs)
          (mkPis (minorIhTypes lvls c.fields.length 0 0 c.fields)
            (appList (.var (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields + c.fields.length))
              (shiftList (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields) 0 (shiftList 1 c.fields.length (instUnivList (levelAt lvls) c.retIndices)) ++
               [appList (.ctor tag ci lvls)
                 (paramVars d.params.length (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields + c.fields.length + 1) ++
                  paramVars c.fields.length (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields))])))) =
      zFieldsPi (T.indFam tag lvlVals pvals)
        (descFieldsToShapes T val₀ pvals pre fs)
        (extractPlainDescVals pre allArgs) allArgs
        (fun plainAll fullArgs =>
          zIhsPi (semMotiveFn d.indices.length motiveVal)
            (ctorDescToShape T lvlVals pvals c).fields [] fullArgs
            (semMotiveFn d.indices.length motiveVal ((ctorDescToShape T lvlVals pvals c).retIdx plainAll)
              (zAppTel (T.ctorVal tag ci lvlVals) (pvals ++ fullArgs)))) := by
    intro pre fs
    induction fs generalizing pre with
    | nil =>
      intro allArgs hallLen _ hEq _
      have hpreEq : pre = c.fields := by simpa using hEq
      subst hpreEq
      have hIhs := semMinorIhsEq T val d c lvls pvals allArgs motiveVal hallLen hRecRetLen
        (appList (.var (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields + c.fields.length))
          (shiftList (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields) 0 (shiftList 1 c.fields.length (instUnivList (levelAt lvls) c.retIndices)) ++
           [appList (.ctor tag ci lvls)
             (paramVars d.params.length (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields + c.fields.length + 1) ++
              paramVars c.fields.length (Dao.Core.WenSemantics.XingDesc.countRecFields c.fields))]))
        (semMotiveFn d.indices.length motiveVal ((ctorDescToShape T lvlVals pvals c).retIdx (extractPlainDescVals c.fields allArgs))
          (zAppTel (T.ctorVal tag ci lvlVals) (pvals ++ allArgs)))
        [] c.fields [] rfl hFieldsNoRec
        (fun ihRest hrl => by
          rw [List.nil_append, semTmAppList, List.map_append]
          let R := Dao.Core.WenSemantics.XingDesc.countRecFields c.fields
          let F := c.fields.length
          have hMotive : semTm T val (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
              (.var (R + F)) = motiveVal := by
            change (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse).getD (R + F) zEmpty = motiveVal
            have hlen : (ihRest.reverse ++ allArgs.reverse).length = R + F := by simp [R, F, hrl, hallLen]
            rw [listGetDAppendRight zEmpty (ihRest.reverse ++ allArgs.reverse) (motiveVal :: pvals.reverse) (R + F)
              (by omega), hlen, Nat.sub_self]; rfl
          have hRetIdxs : (shiftList R 0 (shiftList 1 F (instUnivList (levelAt lvls) c.retIndices))).map
              (semTm T val (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)) =
              c.retIndices.map (semTm T val₀
                ((padPlainVals c.fields (extractPlainDescVals c.fields allArgs)).reverse ++ pvals.reverse)) := by
            have aux : ∀ ts : List DTm,
                (∀ t, t ∈ ts → tmNoRecFieldRef c.fields 0 t = true) →
                (shiftList R 0 (shiftList 1 F (instUnivList (levelAt lvls) ts))).map
                  (semTm T val (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)) =
                ts.map (semTm T val₀
                  ((padPlainVals c.fields (extractPlainDescVals c.fields allArgs)).reverse ++ pvals.reverse)) := by
              intro ts hts; induction ts with
              | nil => rfl
              | cons t ts ihts =>
                refine congr2 List.cons ?_ (ihts (fun x hx => hts x (List.mem_cons_of_mem _ hx)))
                have hsh1 : semTm T val (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
                    (shift R 0 (shift 1 F (instUnivTm (levelAt lvls) t))) =
                    semTm T val (allArgs.reverse ++ motiveVal :: pvals.reverse)
                    (shift 1 F (instUnivTm (levelAt lvls) t)) := by
                  have h := semTmShift T val ihRest.reverse (shift 1 F (instUnivTm (levelAt lvls) t))
                    [] (allArgs.reverse ++ motiveVal :: pvals.reverse)
                  rw [List.length_reverse, hrl] at h
                  simpa [R, List.append_assoc] using h
                have hsh2 : semTm T val (allArgs.reverse ++ motiveVal :: pvals.reverse)
                    (shift 1 F (instUnivTm (levelAt lvls) t)) =
                    semTm T val (allArgs.reverse ++ pvals.reverse) (instUnivTm (levelAt lvls) t) := by
                  have h := semTmShift T val [motiveVal] (instUnivTm (levelAt lvls) t)
                    allArgs.reverse pvals.reverse
                  rw [List.length_reverse, hallLen] at h
                  simpa [F] using h
                rw [hsh1, hsh2, semTmInstUniv, semTmCongrVal T hsub]
                exact (semTmNoRecRef T val₀ c.fields allArgs [] pvals.reverse t hallLen
                  (hts t List.mem_cons_self)).symm
            exact aux c.retIndices (tmListNoRecFieldRefGet c.fields 0 c.retIndices hRetNoRec)
          have hTarget : semTm T val (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)
              (appList (.ctor tag ci lvls) (paramVars d.params.length (R + F + 1) ++ paramVars F R)) =
              zAppTel (T.ctorVal tag ci lvlVals) (pvals ++ allArgs) := by
            rw [semTmAppList, List.map_append]
            have hpV : (paramVars d.params.length (R + F + 1)).map
                (semTm T val (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)) = pvals := by
              have h := semTmParamVars T val (ihRest.reverse ++ allArgs.reverse ++ [motiveVal]) pvals []
              have hlen : (ihRest.reverse ++ allArgs.reverse ++ [motiveVal]).length = R + F + 1 := by
                simp only [R, F, List.length_append, List.length_reverse, List.length_cons, List.length_nil, hrl, hallLen]
              rw [hlen, hpLen, List.append_nil] at h
              simpa [List.append_assoc] using h
            have hfV : (paramVars F R).map
                (semTm T val (ihRest.reverse ++ allArgs.reverse ++ motiveVal :: pvals.reverse)) = allArgs := by
              have h := semTmParamVars T val ihRest.reverse allArgs (motiveVal :: pvals.reverse)
              rw [List.length_reverse, hrl, hallLen] at h
              simpa [R, F, List.append_assoc] using h
            rw [hpV, hfV]; rfl
          rw [hMotive, hRetIdxs]
          change zAppTel motiveVal (_ ++ [semTm T val _ _]) = _
          rw [hTarget]
          unfold semMotiveFn ctorDescToShape
          rw [zTupleUnpack_zTuple (by rw [List.length_map]; exact hRetLenC)])
      simp only [ctorDescToShape, extractPlainDescVals] at hIhs ⊢
      exact hIhs
    | cons f rest ih =>
      intro allArgs hallLen hsat hEq hNoRec
      have hDomSh : semTm T val (allArgs.reverse ++ motiveVal :: pvals.reverse)
          (shift 1 pre.length (ctorFieldType tag lvls d.params.length pre.length f)) =
          semTm T val (allArgs.reverse ++ pvals.reverse)
          (ctorFieldType tag lvls d.params.length pre.length f) := by
        have h := semTmShift T val [motiveVal] (ctorFieldType tag lvls d.params.length pre.length f)
          allArgs.reverse pvals.reverse
        rw [List.length_reverse, hallLen] at h
        simpa [List.append_assoc] using h
      cases f with
      | plain ty lvl =>
        have ⟨hNoRef0, hNoRecRest⟩ := boolAndTrue hNoRec
        have hDom : semTm T val (allArgs.reverse ++ motiveVal :: pvals.reverse)
            (shift 1 pre.length (ctorFieldType tag lvls d.params.length pre.length (DescField.plain ty lvl))) =
            semTm T val₀ ((padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) ty := by
          rw [hDomSh]
          unfold ctorFieldType
          rw [semTmInstUniv, semTmCongrVal T hsub]
          exact (semTmNoRecRef T val₀ pre allArgs [] pvals.reverse ty hallLen hNoRef0).symm
        change zPi _ (fun a => semTm T val (a :: (allArgs.reverse ++ motiveVal :: pvals.reverse)) _) =
          zPi _ (fun a => zFieldsPi _ _ _ _ _)
        rw [hDom]
        apply zPi_congr
        intro a ha
        have hLen1 : (allArgs ++ [a]).length = (pre ++ [DescField.plain ty lvl]).length := by simp [hallLen]
        have hPlain1 : extractPlainDescVals (pre ++ [DescField.plain ty lvl]) (allArgs ++ [a]) =
            extractPlainDescVals pre allArgs ++ [a] :=
          extractPlainDescValsAppend pre [DescField.plain ty lvl] allArgs [a] hallLen
        have hsat1 : SemCtxSat T val₀
            (plainFieldsCtx (pre ++ [DescField.plain ty lvl]) (telCtx d.params []))
            ((padPlainVals (pre ++ [DescField.plain ty lvl])
              (extractPlainDescVals (pre ++ [DescField.plain ty lvl]) (allArgs ++ [a]))).reverse ++ pvals.reverse) := by
          rw [hPlain1, plainFieldsCtxAppendPlain,
              padPlainValsAppendPlain pre (extractPlainDescVals pre allArgs) (extractPlainDescValsLen pre allArgs hallLen) ty lvl a,
              List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
          exact ⟨ha, hsat⟩
        have hstep := ih (pre ++ [DescField.plain ty lvl]) (allArgs ++ [a]) hLen1 hsat1
          (by simpa [List.append_assoc] using hEq) hNoRecRest
        have hlen1 : (pre ++ [DescField.plain ty lvl]).length = pre.length + 1 := by simp
        rw [hlen1, hPlain1] at hstep
        simpa [List.reverse_append, List.append_assoc] using hstep
      | recField binders retIndices =>
        have ⟨h12, hNoRecRest⟩ := boolAndTrue hNoRec
        have ⟨hBindNoRef, hRetNoRef⟩ := boolAndTrue h12
        have hDom : semTm T val (allArgs.reverse ++ motiveVal :: pvals.reverse)
            (shift 1 pre.length (ctorFieldType tag lvls d.params.length pre.length (DescField.recField binders retIndices))) =
            zPiTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
              semTm T val₀ (acc.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) bTy))
              (fun bvals => T.indFam tag lvlVals pvals
                (zTuple (retIndices.map (semTm T val₀
                  (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse))))) := by
          rw [hDomSh]
          unfold ctorFieldType
          rw [semTmMkPis]
          have hbMap : (instUnivList (levelAt lvls) (binders.map Prod.fst)).map
              (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
              (binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
                semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
            have aux : ∀ ts : List DTm,
                (instUnivList (levelAt lvls) ts).map
                  (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
                ts.map (fun bTy (acc : List ZFCSet.{5}) => semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
              intro ts; induction ts with
              | nil => rfl
              | cons t ts ihts =>
                refine congr2 List.cons ?_ ihts
                funext acc
                dsimp only
                rw [semTmInstUniv, semTmCongrVal T hsub, List.append_assoc]
            exact aux (binders.map Prod.fst)
          rw [hbMap]
          refine zPiTelAuxCongr _ _ [] (by simp) ?_ ?_
          · intro i B₁ B₂ hB₁ hB₂ bPre hbPreLen _
            have hiLt : i < binders.length := by have h := uGetOptLtLen hB₁; simpa using h
            obtain ⟨b, hb⟩ := listGetOptOfLt binders i hiLt
            have hbu : uGetOpt binders i = some b := (uGetOptEqListGetOpt binders i).trans hb
            have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
            have hB2Eq := Option.some.inj (hB₂.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
            rw [hB1Eq, hB2Eq, List.nil_append]
            have hnr := telNoRecFieldRefGet pre 0 binders hBindNoRef i b hb
            rw [Nat.zero_add, ← hbPreLen] at hnr
            exact (semTmNoRecRef T val₀ pre allArgs bPre pvals.reverse b.1 hallLen hnr).symm
          · intro bvals hbvals
            have hbLen : bvals.length = binders.length := by
              have h := validTelLen hbvals; simpa using h
            rw [semTmAppList, List.map_append]
            have hpVars : (paramVars d.params.length (pre.length + binders.length)).map
                (semTm T val (bvals.reverse ++ (allArgs.reverse ++ pvals.reverse))) = pvals := by
              have h := semTmParamVars T val (bvals.reverse ++ allArgs.reverse) pvals []
              have hlen : (bvals.reverse ++ allArgs.reverse).length = pre.length + binders.length := by
                simp [hbLen, hallLen, Nat.add_comm]
              rw [hlen, hpLen, List.append_nil, List.append_assoc] at h
              exact h
            have hiMap : (instUnivList (levelAt lvls) retIndices).map
                (semTm T val (bvals.reverse ++ (allArgs.reverse ++ pvals.reverse))) =
                retIndices.map (semTm T val₀
                  (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse)) := by
              have aux : ∀ ts : List DTm,
                  (∀ t, t ∈ ts → tmNoRecFieldRef pre binders.length t = true) →
                  (instUnivList (levelAt lvls) ts).map
                    (semTm T val (bvals.reverse ++ (allArgs.reverse ++ pvals.reverse))) =
                  ts.map (semTm T val₀
                    (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse)) := by
                intro ts hts; induction ts with
                | nil => rfl
                | cons t ts ihts =>
                  refine congr2 List.cons ?_ (ihts (fun x hx => hts x (List.mem_cons_of_mem _ hx)))
                  rw [semTmInstUniv, semTmCongrVal T hsub, ← List.append_assoc]
                  have hnr := hts t List.mem_cons_self
                  rw [← hbLen] at hnr
                  exact (semTmNoRecRef T val₀ pre allArgs bvals pvals.reverse t hallLen hnr).symm
              exact aux retIndices (tmListNoRecFieldRefGet pre binders.length retIndices hRetNoRef)
            rw [hpVars, hiMap]
            have hgetC : listGetOpt c.fields pre.length = some (.recField binders retIndices) := by
              rw [← hEq]; exact listGetOptAppendLen pre (.recField binders retIndices :: rest)
            have htakePre : listTake pre.length c.fields = pre := by
              rw [← hEq]; exact listTakeAppendLeft pre _
            have hbvalsPad : ValidTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{5}) =>
                semTm T val₀ (acc.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) bTy)) bvals := by
              refine validTelAuxTransport _ _ [] bvals (by simp) ?_ hbvals
              intro i B₁ B₂ hB₁ hB₂ bPre hbPreLen _
              have hiLt : i < binders.length := by have h := uGetOptLtLen hB₁; simpa using h
              obtain ⟨b, hb⟩ := listGetOptOfLt binders i hiLt
              have hbu : uGetOpt binders i = some b := (uGetOptEqListGetOpt binders i).trans hb
              have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
              have hB2Eq := Option.some.inj (hB₂.symm.trans (uGetOptMap _ _ i b.1 (uGetOptMap Prod.fst binders i b hbu)))
              rw [hB1Eq, hB2Eq, List.nil_append]
              have hnr := telNoRecFieldRefGet pre 0 binders hBindNoRef i b hb
              rw [Nat.zero_add, ← hbPreLen] at hnr
              exact (semTmNoRecRef T val₀ pre allArgs bPre pvals.reverse b.1 hallLen hnr).symm
            have hIdxValid := (hRetValid pvals hpvals c hcMem).1 pre.length binders retIndices hgetC
              (extractPlainDescVals pre allArgs) bvals
              (by rw [htakePre]; exact extractPlainDescValsLen pre allArgs hallLen)
              (by rw [htakePre]; exact hsat)
              (by rw [htakePre]; exact hbvalsPad)
            rw [htakePre] at hIdxValid
            exact hIndApply _ hIdxValid
        change zPi _ (fun fn => semTm T val (fn :: (allArgs.reverse ++ motiveVal :: pvals.reverse)) _) =
          zPi _ (fun fn => zFieldsPi _ _ _ _ _)
        rw [hDom]
        simp only [List.map_map]
        apply zPi_congr
        intro fn _
        have hLen1 : (allArgs ++ [fn]).length = (pre ++ [DescField.recField binders retIndices]).length := by simp [hallLen]
        have hPlain1 : extractPlainDescVals (pre ++ [DescField.recField binders retIndices]) (allArgs ++ [fn]) =
            extractPlainDescVals pre allArgs := by
          rw [extractPlainDescValsAppend pre [DescField.recField binders retIndices] allArgs [fn] hallLen]
          simp [extractPlainDescVals]
        have hsat1 : SemCtxSat T val₀
            (plainFieldsCtx (pre ++ [DescField.recField binders retIndices]) (telCtx d.params []))
            ((padPlainVals (pre ++ [DescField.recField binders retIndices])
              (extractPlainDescVals (pre ++ [DescField.recField binders retIndices]) (allArgs ++ [fn]))).reverse ++ pvals.reverse) := by
          rw [hPlain1, plainFieldsCtxAppendRec,
              padPlainValsAppendRec pre (extractPlainDescVals pre allArgs) (extractPlainDescValsLen pre allArgs hallLen) binders retIndices,
              List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
          exact ⟨zEmpty_mem_zPropU, hsat⟩
        have hstep := ih (pre ++ [DescField.recField binders retIndices]) (allArgs ++ [fn]) hLen1 hsat1
          (by simpa [List.append_assoc] using hEq) hNoRecRest
        have hlen1 : (pre ++ [DescField.recField binders retIndices]).length = pre.length + 1 := by simp
        rw [hlen1, hPlain1] at hstep
        simpa [List.reverse_append, List.append_assoc] using hstep
  have h0 := hFieldsEq [] c.fields [] rfl (by simp only [plainFieldsCtx, padPlainVals, List.reverse_nil, List.nil_append]; exact semCtxSatParamTel hpvals) rfl hFieldsNoRec
  simp only [ctorDescToShape, extractPlainDescVals, List.reverse_nil, List.nil_append] at h0 ⊢
  exact h0

theorem semRecTypeEq (T : SemTables) (val : Nat → Nat)
    (tag : Nat) (d : IndDesc) (recLvls : List XingLevel)
    (hwf : IndDescWf tag d) (hNoRec : indNoRecRef d = true)
    (hRetValid : IndRetIndicesSemValid T ((recIndLvls d recLvls).map (evalLevel val)) d)
    (hIndApply : ∀ pvals, ValidTel (semParamTel T ((recIndLvls d recLvls).map (evalLevel val)) d) pvals →
      ∀ idxs, ValidTel (semIdxTel T ((recIndLvls d recLvls).map (evalLevel val)) d pvals) idxs →
        zAppTel (T.indVal tag ((recIndLvls d recLvls).map (evalLevel val))) (pvals ++ idxs) =
        T.indFam tag ((recIndLvls d recLvls).map (evalLevel val)) pvals (zTuple idxs)) :
    semTm T val [] (recType tag d recLvls) =
    semRecDom T (recLvls.map (evalLevel val)) tag d := by
  let lvls := recIndLvls d recLvls
  let motiveLvl := recMotiveLvl d recLvls
  let indLvlVals := lvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  unfold recType semRecDom
  rw [recIndLvlValsMap val d recLvls, recMotiveLvlValMap val d recLvls]
  rw [semTmMkPis]
  have hpMap : (instUnivList (levelAt lvls) (d.params.map Prod.fst)).map
      (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ []) ty) = semParamTel T indLvlVals d := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ []) ty) =
        ts.map (fun ty (acc : List ZFCSet.{5}) => semTm T val₀ acc.reverse ty) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih =>
        refine congr2 List.cons ?_ ih
        funext acc
        dsimp only
        rw [List.append_nil, semTmInstUniv]
        exact semTmCongrVal T hsub acc.reverse t
    exact aux (d.params.map Prod.fst)
  rw [hpMap]
  refine zPiTelAuxCongr _ _ [] rfl (fun _ _ _ h1 h2 _ _ _ => by rw [h1] at h2; cases h2; rfl) ?_
  intro pvals hpvals
  have hpLen : pvals.length = d.params.length := by
    have h := validTelLen hpvals; simpa [semParamTel] using h
  rw [List.append_nil]
  change zPi (semTm T val pvals.reverse (motiveType tag d lvls motiveLvl))
    (fun motiveVal => semTm T val (motiveVal :: pvals.reverse)
      (mkPis (minorTypes tag d lvls 0 d.ctors)
        (mkPis (shiftTel (1 + d.ctors.length) 0 (instUnivList (levelAt lvls) (d.indices.map Prod.fst)))
          (.pi (appList (.ind tag lvls) (paramVars d.params.length (d.indices.length + d.ctors.length + 1) ++ paramVars d.indices.length 0))
               (appList (.var (1 + d.indices.length + d.ctors.length)) (paramVars d.indices.length 1 ++ [.var 0])))))) =
    zPi (semMotiveDom T indLvlVals (evalLevel val motiveLvl) tag d pvals) (fun motiveVal => _)
  rw [semMotiveTypeEq T val tag d lvls motiveLvl pvals hpLen (hIndApply pvals hpvals)]
  apply zPi_congr
  intro motiveVal _
  rw [semTmMkPis]
  have hMinorsLen : (minorTypes tag d lvls 0 d.ctors).length = d.ctors.length := by
    have aux : ∀ ci cs, (minorTypes tag d lvls ci cs).length = cs.length := by
      intro ci cs; induction cs generalizing ci with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ (ih (ci + 1))
    exact aux 0 d.ctors
  have hSemMinLen : (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors).length = d.ctors.length := by
    have aux : ∀ ci cs, (semMinorTels T indLvlVals tag d pvals motiveVal ci cs).length = cs.length := by
      intro ci cs; induction cs generalizing ci with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ (ih (ci + 1))
    exact aux 0 d.ctors
  refine zPiTelAuxCongr _ _ [] (by rw [List.length_map, hMinorsLen]; exact hSemMinLen.symm) ?_ ?_
  · intro i B₁ B₂ hB₁ hB₂ minPre hminPreLen _
    have hiLt : i < d.ctors.length := by
      have h := uGetOptLtLen hB₁; simpa [hMinorsLen] using h
    have hgetC : ∃ c, getCtorDesc d.ctors i = some c := by
      have aux : ∀ cs k, k < cs.length → ∃ c, getCtorDesc cs k = some c := by
        intro cs; induction cs with
        | nil => intro _ hk; exact (Nat.not_lt_zero _ hk).elim
        | cons c cs ihc =>
          intro k hk; cases k with
          | zero => exact ⟨c, rfl⟩
          | succ k' => exact ihc k' (Nat.lt_of_succ_lt_succ hk)
      exact aux d.ctors i hiLt
    obtain ⟨c, hcGet⟩ := hgetC
    have hgetMT : ∀ (ci : Nat) (cs : List CtorDesc) (k : Nat) (ck : CtorDesc),
        getCtorDesc cs k = some ck →
        uGetOpt (minorTypes tag d lvls ci cs) k = some (shift (ci + k) 0 (minorType tag (ci + k) d ck lvls)) := by
      intro ci cs; induction cs generalizing ci with
      | nil => intro _ _ h; cases h
      | cons c₀ cs ihc =>
        intro k ck h; cases k with
        | zero =>
          cases Option.some.inj h
          change some (shift ci 0 (minorType tag ci d c₀ lvls)) = some (shift (ci + 0) 0 (minorType tag (ci + 0) d c₀ lvls))
          rw [Nat.add_zero]
        | succ k' =>
          have h1 := ihc (ci + 1) k' ck h
          have hIdx : ci + 1 + k' = ci + (k' + 1) := by omega
          rw [hIdx] at h1; exact h1
    have hgetSMT : ∀ (ci : Nat) (cs : List CtorDesc) (k : Nat) (ck : CtorDesc),
        getCtorDesc cs k = some ck →
        uGetOpt (semMinorTels T indLvlVals tag d pvals motiveVal ci cs) k =
        some (fun _ => semMinorDom T indLvlVals tag (ci + k) d ck pvals motiveVal) := by
      intro ci cs; induction cs generalizing ci with
      | nil => intro _ _ h; cases h
      | cons c₀ cs ihc =>
        intro k ck h; cases k with
        | zero =>
          cases Option.some.inj h
          change some (fun _ => semMinorDom T indLvlVals tag ci d c₀ pvals motiveVal) =
            some (fun _ => semMinorDom T indLvlVals tag (ci + 0) d c₀ pvals motiveVal)
          rw [Nat.add_zero]
        | succ k' =>
          have h1 := ihc (ci + 1) k' ck h
          have hIdx : ci + 1 + k' = ci + (k' + 1) := by omega
          rw [hIdx] at h1; exact h1
    have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ _ i _ (hgetMT 0 d.ctors i c hcGet)))
    have hB2Eq := Option.some.inj (hB₂.symm.trans (hgetSMT 0 d.ctors i c hcGet))
    rw [hB1Eq, hB2Eq, List.nil_append, Nat.zero_add]
    dsimp only
    have hsh := semTmShift0 T val minPre.reverse (minorType tag i d c lvls) (motiveVal :: pvals.reverse)
    rw [List.length_reverse, hminPreLen] at hsh
    rw [hsh]
    have hcMem := getCtorDescMem hcGet
    have hcNoRec : ctorNoRecRef c = true := List.all_eq_true.mp hNoRec c hcMem
    exact semMinorTypeEq T val tag i d c lvls hcMem hwf hcGet hcNoRec hRetValid pvals hpvals
      (hIndApply pvals hpvals) motiveVal
  · intro minorVals hminors
    have hmLen : minorVals.length = d.ctors.length := by
      have h := validTelLen hminors; simpa [hMinorsLen] using h
    rw [semTmMkPis]
    have hIdxShLen : (shiftTel (1 + d.ctors.length) 0 (instUnivList (levelAt lvls) (d.indices.map Prod.fst))).length =
        d.indices.length := by
      have auxL : ∀ sh c (ts : List DTm), (shiftTel sh c ts).length = ts.length := by
        intro sh c ts; induction ts generalizing c with
        | nil => rfl
        | cons _ _ ihs => exact congrArg Nat.succ (ihs (c + 1))
      rw [auxL, instUnivListLen, List.length_map]
    let idxShTys := (shiftTel (1 + d.ctors.length) 0 (instUnivList (levelAt lvls) (d.indices.map Prod.fst))).map
      (fun ty (acc : List ZFCSet.{5}) => semTm T val (acc.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse)) ty)
    have hIdxDomEq : ∀ (i : Nat) (B₁ B₂ : List ZFCSet.{5} → ZFCSet.{5}),
        uGetOpt idxShTys i = some B₁ →
        uGetOpt (semIdxTel T indLvlVals d pvals) i = some B₂ →
        ∀ idxPre, idxPre.length = i → ValidTelAux (uTake i idxShTys) [] idxPre →
          B₁ ([] ++ idxPre) = B₂ ([] ++ idxPre) := by
      intro i B₁ B₂ hB₁ hB₂ idxPre hidxPreLen _
      have hiLt : i < d.indices.length := by
        have h := uGetOptLtLen hB₂; simpa [semIdxTel] using h
      obtain ⟨e, he⟩ := uGetOptOfLt d.indices i hiLt
      have hgetOptShiftTel : ∀ (sh c : Nat) (ts : List DTm) (n : Nat) (t : DTm),
          uGetOpt ts n = some t → uGetOpt (shiftTel sh c ts) n = some (shift sh (c + n) t) := by
        intro sh c ts; induction ts generalizing c with
        | nil => intro _ _ h; cases h
        | cons x xs ihx =>
          intro n t h; cases n with
          | zero => cases Option.some.inj h; change some (shift sh c x) = some (shift sh (c + 0) x); rw [Nat.add_zero]
          | succ n' =>
            have h1 := ihx (c + 1) n' t h
            have hIdx : c + 1 + n' = c + (n' + 1) := by omega
            rw [hIdx] at h1; exact h1
      have hgetOptInst : ∀ (sub : Nat → XingLevel) (ts : List DTm) (n : Nat) (t : DTm),
          uGetOpt ts n = some t → uGetOpt (instUnivList sub ts) n = some (instUnivTm sub t) := by
        intro sub ts; induction ts with
        | nil => intro _ _ h; cases h
        | cons x xs ihx =>
          intro n t h; cases n with
          | zero => cases Option.some.inj h; rfl
          | succ n' => exact ihx n' t h
      have hB1t := hgetOptShiftTel (1 + d.ctors.length) 0 _ i _
        (hgetOptInst (levelAt lvls) _ i _ (uGetOptMap Prod.fst d.indices i e he))
      have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ _ i _ hB1t))
      have hB2Eq := Option.some.inj (hB₂.symm.trans
        (uGetOptMap _ (d.indices.map Prod.fst) i e.1 (uGetOptMap Prod.fst d.indices i e he)))
      rw [hB1Eq, hB2Eq, List.nil_append, Nat.zero_add]
      have hsh := semTmShift T val (minorVals.reverse ++ [motiveVal]) (instUnivTm (levelAt lvls) e.1)
        idxPre.reverse pvals.reverse
      have hlen1 : (minorVals.reverse ++ [motiveVal]).length = 1 + d.ctors.length := by
        simp [hmLen, Nat.add_comm]
      rw [hlen1, List.length_reverse, hidxPreLen] at hsh
      have hsh' : semTm T val (idxPre.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse))
          (shift (1 + d.ctors.length) i (instUnivTm (levelAt lvls) e.1)) =
          semTm T val (idxPre.reverse ++ pvals.reverse) (instUnivTm (levelAt lvls) e.1) := by
        simpa [List.append_assoc] using hsh
      dsimp only
      rw [hsh', semTmInstUniv, semTmCongrVal T hsub]
    refine zPiTelAuxCongr _ _ [] (by simp only [semIdxTel, List.length_map, hIdxShLen]) hIdxDomEq ?_
    · intro idxs hidxs
      have hiLen : idxs.length = d.indices.length := by
        have h := validTelLen hidxs; simpa [hIdxShLen] using h
      have hidxsSem : ValidTel (semIdxTel T indLvlVals d pvals) idxs :=
        validTelAuxTransport _ _ [] idxs (by simp only [idxShTys, semIdxTel, List.length_map, hIdxShLen]) hIdxDomEq hidxs
      change zPi (semTm T val (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse))
          (appList (.ind tag lvls) (paramVars d.params.length (d.indices.length + d.ctors.length + 1) ++ paramVars d.indices.length 0)))
        (fun maj => semTm T val (maj :: (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse)))
          (appList (.var (1 + d.indices.length + d.ctors.length)) (paramVars d.indices.length 1 ++ [.var 0]))) =
        zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj => semMotiveFn d.indices.length motiveVal (zTuple idxs) maj)
      have hMajDom : semTm T val (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse))
          (appList (.ind tag lvls) (paramVars d.params.length (d.indices.length + d.ctors.length + 1) ++ paramVars d.indices.length 0)) =
          T.indFam tag indLvlVals pvals (zTuple idxs) := by
        rw [semTmAppList, List.map_append]
        have hpV : (paramVars d.params.length (d.indices.length + d.ctors.length + 1)).map
            (semTm T val (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse))) = pvals := by
          have h := semTmParamVars T val (idxs.reverse ++ minorVals.reverse ++ [motiveVal]) pvals []
          have hlen : (idxs.reverse ++ minorVals.reverse ++ [motiveVal]).length = d.indices.length + d.ctors.length + 1 := by
            simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, hiLen, hmLen]
          rw [hlen, hpLen, List.append_nil] at h
          simpa [List.append_assoc] using h
        have hiV : (paramVars d.indices.length 0).map
            (semTm T val (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse))) = idxs := by
          have h := semTmParamVars T val [] idxs (minorVals.reverse ++ motiveVal :: pvals.reverse)
          rw [hiLen] at h
          exact h
        rw [hpV, hiV]
        exact hIndApply pvals hpvals idxs hidxsSem
      rw [hMajDom]
      apply zPi_congr
      intro maj _
      rw [semTmAppList, List.map_append]
      have hMot : semTm T val (maj :: (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse)))
          (.var (1 + d.indices.length + d.ctors.length)) = motiveVal := by
        change (maj :: (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse))).getD
          (1 + d.indices.length + d.ctors.length) zEmpty = motiveVal
        have hlen : (maj :: (idxs.reverse ++ minorVals.reverse)).length = 1 + d.indices.length + d.ctors.length := by
          simp [hiLen, hmLen]; omega
        have heq : maj :: (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse)) =
            (maj :: (idxs.reverse ++ minorVals.reverse)) ++ (motiveVal :: pvals.reverse) := by
          simp [List.append_assoc]
        rw [heq, listGetDAppendRight zEmpty (maj :: (idxs.reverse ++ minorVals.reverse)) (motiveVal :: pvals.reverse)
          (1 + d.indices.length + d.ctors.length) (by omega), hlen, Nat.sub_self]; rfl
      have hiV : (paramVars d.indices.length 1).map
          (semTm T val (maj :: (idxs.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse)))) = idxs := by
        have h := semTmParamVars T val [maj] idxs (minorVals.reverse ++ motiveVal :: pvals.reverse)
        rw [hiLen] at h
        simpa using h
      rw [hMot, hiV]
      unfold semMotiveFn
      rw [zTupleUnpack_zTuple hiLen]
      rfl

theorem zLamTelAuxCongr :
    ∀ (bs₁ bs₂ : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
      {f₁ f₂ : List ZFCSet.{5} → ZFCSet.{5}},
      bs₁.length = bs₂.length →
      (∀ (i : Nat) (B₁ B₂ : List ZFCSet.{5} → ZFCSet.{5}),
        uGetOpt bs₁ i = some B₁ → uGetOpt bs₂ i = some B₂ →
        ∀ pre, pre.length = i → ValidTelAux (uTake i bs₁) acc pre →
          B₁ (acc ++ pre) = B₂ (acc ++ pre)) →
      (∀ xs, ValidTelAux bs₁ acc xs → f₁ xs = f₂ xs) →
      zLamTelAux bs₁ acc f₁ = zLamTelAux bs₂ acc f₂
  | [], [], _, _, _, _, _, hf => hf [] trivial
  | [], _ :: _, _, _, _, hlen, _, _ => Nat.noConfusion hlen
  | _ :: _, [], _, _, _, hlen, _, _ => Nat.noConfusion hlen
  | B₁ :: Bs₁, B₂ :: Bs₂, acc, f₁, f₂, hlen, hBs, hf => by
    have hHead : B₁ acc = B₂ acc := by
      have h0 := hBs 0 B₁ B₂ rfl rfl [] rfl trivial
      simpa using h0
    change zLam (B₁ acc) (fun b => zLamTelAux Bs₁ (acc ++ [b]) (fun xs => f₁ (b :: xs))) =
           zLam (B₂ acc) (fun b => zLamTelAux Bs₂ (acc ++ [b]) (fun xs => f₂ (b :: xs)))
    rw [← hHead]
    apply zLam_congr
    intro b hb
    refine zLamTelAuxCongr Bs₁ Bs₂ (acc ++ [b]) (Nat.succ.inj hlen) ?_ (fun xs hxs => hf (b :: xs) ⟨hb, hxs⟩)
    intro i D₁ D₂ hD₁ hD₂ pre hpreLen hpreVal
    have hi := hBs (i + 1) D₁ D₂ hD₁ hD₂ (b :: pre) (congrArg Nat.succ hpreLen) ⟨hb, hpreVal⟩
    simpa [List.append_assoc] using hi

private theorem semBuildIhsEq (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{5})
    (tag : Nat) (d : IndDesc) (lvls : List XingLevel)
    (recPrefixTm : DTm) (params fields : List DTm)
    (hpLen : params.length = d.params.length) :
    ∀ (j : Nat) (fs : List DescField),
      descFieldsWfBool tag d.univParams d.indices.length (d.params.length + j) fs = true →
      j + fs.length = fields.length →
      (buildIhs lvls recPrefixTm params fields j fs).map (semTm T val ρ) =
      semBuildIhs T (fun p => (lvls.map (evalLevel val)).getD p 0) (semTm T val ρ recPrefixTm)
        (params.map (semTm T val ρ)) (fields.map (semTm T val ρ)) j fs := by
  let lvlVals := lvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  intro j fs
  induction fs generalizing j with
  | nil => intro _ _; unfold buildIhs semBuildIhs; rfl
  | cons f rest ih =>
    intro hwf hlen
    have ⟨hfWf, hrestWf⟩ := boolAndTrue hwf
    have hrestLen : (j + 1) + rest.length = fields.length := by
      simp only [List.length_cons] at hlen; omega
    have hrestWf' : descFieldsWfBool tag d.univParams d.indices.length (d.params.length + (j + 1)) rest = true := by
      have hIdx : d.params.length + j + 1 = d.params.length + (j + 1) := by omega
      rw [← hIdx]; exact hrestWf
    cases f with
    | plain _ _ =>
      unfold buildIhs semBuildIhs
      exact ih (j + 1) hrestWf' hrestLen
    | recField binders retIndices =>
      have ⟨h1234, _⟩ := boolAndTrue hfWf
      have ⟨h123, _⟩ := boolAndTrue h1234
      have ⟨h12, hRetClosed⟩ := boolAndTrue h123
      have ⟨hBindWf, _⟩ := boolAndTrue h12
      unfold buildIhs semBuildIhs
      rw [List.map_cons]
      refine congr2 List.cons ?_ (ih (j + 1) hrestWf' hrestLen)
      let pvals := params.map (semTm T val ρ)
      let allArgs := fields.map (semTm T val ρ)
      let prefixArgs := params ++ listTake j fields
      have hjLt : j < fields.length := by simp only [List.length_cons] at hlen; omega
      have hpreMap : prefixArgs.map (semTm T val ρ) = pvals ++ uTake j allArgs := by
        simp only [prefixArgs, List.map_append, pvals, allArgs, uTakeMap]
      have hpreLen : (pvals ++ uTake j allArgs).length = d.params.length + j := by
        rw [List.length_append, List.length_map, hpLen,
            uTakeLenLe j allArgs (by rw [List.length_map]; exact Nat.le_of_lt hjLt)]
      have hpreRev : (prefixArgs.map (semTm T val ρ)).reverse = (uTake j allArgs).reverse ++ pvals.reverse := by
        rw [hpreMap, List.reverse_append]
      unfold mkIhValue
      rw [semTmMkLams]
      let bTys := substArgsTel 0 prefixArgs (instUnivList (levelAt lvls) (binders.map Prod.fst))
      have hbTysLen : bTys.length = binders.length := by
        have auxL : ∀ c (ts : List DTm), (substArgsTel c prefixArgs ts).length = ts.length := by
          intro c ts; induction ts generalizing c with
          | nil => rfl
          | cons _ _ iht => exact congrArg Nat.succ (iht (c + 1))
        rw [auxL, instUnivListLen, List.length_map]
      refine zLamTelAuxCongr _ _ [] (by rw [List.length_map, List.length_map, List.length_map]; exact hbTysLen) ?_ ?_
      · intro i B₁ B₂ hB₁ hB₂ bPre hbPreLen _
        have hiLt : i < binders.length := by have h := uGetOptLtLen hB₂; simpa using h
        obtain ⟨b, hb⟩ := listGetOptOfLt binders i hiLt
        have hbu : uGetOpt binders i = some b := (uGetOptEqListGetOpt binders i).trans hb
        have hgetOptSubTel : ∀ (c : Nat) (ts : List DTm) (n : Nat) (t : DTm),
            uGetOpt ts n = some t → uGetOpt (substArgsTel c prefixArgs ts) n = some (substArgs (c + n) prefixArgs t) := by
          intro c ts; induction ts generalizing c with
          | nil => intro _ _ h; cases h
          | cons x xs ihx =>
            intro n t h; cases n with
            | zero => cases Option.some.inj h; change some (substArgs c prefixArgs x) = some (substArgs (c + 0) prefixArgs x); rw [Nat.add_zero]
            | succ n' =>
              have h1 := ihx (c + 1) n' t h
              have hIdx : c + 1 + n' = c + (n' + 1) := by omega
              rw [hIdx] at h1; exact h1
        have hgetOptInst : ∀ (sub : Nat → XingLevel) (ts : List DTm) (n : Nat) (t : DTm),
            uGetOpt ts n = some t → uGetOpt (instUnivList sub ts) n = some (instUnivTm sub t) := by
          intro sub ts; induction ts with
          | nil => intro _ _ h; cases h
          | cons x xs ihx =>
            intro n t h; cases n with
            | zero => cases Option.some.inj h; rfl
            | succ n' => exact ihx n' t h
        have hB1t := hgetOptSubTel 0 _ i _
          (hgetOptInst (levelAt lvls) _ i _ (uGetOptMap Prod.fst binders i b hbu))
        have hB1Eq := Option.some.inj (hB₁.symm.trans (uGetOptMap _ bTys i _ hB1t))
        have hB2Eq := Option.some.inj (hB₂.symm.trans
          (uGetOptMap _ (binders.map Prod.fst) i b.1 (uGetOptMap Prod.fst binders i b hbu)))
        rw [hB1Eq, hB2Eq, List.nil_append, Nat.zero_add]
        dsimp only
        have hSubA := semTmSubstArgs T val prefixArgs bPre.reverse ρ (instUnivTm (levelAt lvls) b.1)
        rw [List.length_reverse, hbPreLen] at hSubA
        rw [hSubA, hpreRev, semTmInstUniv, semTmCongrVal T hsub]
        have hcl := telWfBoolGet tag d.univParams (d.params.length + j) binders hBindWf i b hb
        have hlenCl : (bPre.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse)).length =
            d.params.length + j + i := by
          have hrev : ((uTake j allArgs).reverse ++ pvals.reverse).length = d.params.length + j := by
            rw [← hpreRev, List.length_reverse, hpreMap, hpreLen]
          rw [List.length_append, List.length_reverse, hbPreLen, hrev]; omega
        rw [List.append_assoc, ← List.append_assoc bPre.reverse ((uTake j allArgs).reverse ++ pvals.reverse) ρ]
        exact semTmClosed T val₀ b.1 (bPre.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse)) ρ (hlenCl ▸ hcl)
      · intro bvals hbvals
        have hbLen : bvals.length = binders.length := by
          have h := validTelLen hbvals
          rw [List.length_map] at h
          exact h.trans hbTysLen
        rw [semTmAppList, List.map_append]
        have hRecP : semTm T val (bvals.reverse ++ ρ) (shift bTys.length 0 recPrefixTm) =
            semTm T val ρ recPrefixTm := by
          have h := semTmShift0 T val bvals.reverse recPrefixTm ρ
          rw [List.length_reverse, hbLen, ← hbTysLen] at h
          exact h
        have hFieldV : semTm T val (bvals.reverse ++ ρ)
            (appList (shift bTys.length 0 (getTmOrSort0 fields j)) (paramVars bTys.length 0)) =
            zAppTel (allArgs.getD j zEmpty) bvals := by
          rw [semTmAppList]
          have hf0 : semTm T val (bvals.reverse ++ ρ) (shift bTys.length 0 (getTmOrSort0 fields j)) =
              allArgs.getD j zEmpty := by
            have h := semTmShift0 T val bvals.reverse (getTmOrSort0 fields j) ρ
            rw [List.length_reverse, hbLen, ← hbTysLen] at h
            rw [h]
            have hGetTm : ∀ (xs : List DTm) (k : Nat), k < xs.length →
                semTm T val ρ (getTmOrSort0 xs k) = (xs.map (semTm T val ρ)).getD k zEmpty := by
              intro xs; induction xs with
              | nil => intro _ hk; exact (Nat.not_lt_zero _ hk).elim
              | cons x xs ihx =>
                intro k hk; cases k with
                | zero => rfl
                | succ k' => exact ihx k' (Nat.lt_of_succ_lt_succ hk)
            exact hGetTm fields j hjLt
          have hbv : (paramVars bTys.length 0).map (semTm T val (bvals.reverse ++ ρ)) = bvals := by
            have h := semTmParamVars T val [] bvals ρ
            rw [hbLen, ← hbTysLen] at h
            exact h
          rw [hf0, hbv]
        have hrMap : ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length prefixArgs)).map
            (semTm T val (bvals.reverse ++ ρ)) =
            retIndices.map (semTm T val₀ (bvals.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse))) := by
          have aux : ∀ ts : List DTm,
              (∀ t, t ∈ ts → isClosedAt (d.params.length + j + binders.length) t = true) →
              ((instUnivList (levelAt lvls) ts).map (substArgs binders.length prefixArgs)).map
                (semTm T val (bvals.reverse ++ ρ)) =
              ts.map (semTm T val₀ (bvals.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse))) := by
            intro ts hts; induction ts with
            | nil => rfl
            | cons t ts ihts =>
              refine congr2 List.cons ?_ (ihts (fun x hx => hts x (List.mem_cons_of_mem _ hx)))
              have hSubA := semTmSubstArgs T val prefixArgs bvals.reverse ρ (instUnivTm (levelAt lvls) t)
              rw [List.length_reverse, hbLen] at hSubA
              rw [hSubA, hpreRev, semTmInstUniv, semTmCongrVal T hsub]
              have hlenCl : (bvals.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse)).length =
                  d.params.length + j + binders.length := by
                have hrev : ((uTake j allArgs).reverse ++ pvals.reverse).length = d.params.length + j := by
                  rw [← hpreRev, List.length_reverse, hpreMap, hpreLen]
                rw [List.length_append, List.length_reverse, hbLen, hrev]; omega
              rw [List.append_assoc, ← List.append_assoc bvals.reverse ((uTake j allArgs).reverse ++ pvals.reverse) ρ]
              exact semTmClosed T val₀ t _ ρ (hlenCl ▸ hts t List.mem_cons_self)
          exact aux retIndices (isClosedAtListMem hRetClosed)
        rw [hRecP, hrMap]
        change zAppTel (semTm T val ρ recPrefixTm) (_ ++ [semTm T val _ _]) = _
        rw [hFieldV]

private theorem semInstRetIndicesEq (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{5})
    (d : IndDesc) (c : CtorDesc) (lvls : List XingLevel)
    (params fields : List DTm)
    (hpLen : params.length = d.params.length) (hfLen : fields.length = c.fields.length)
    (hRetClosed : isClosedAtList (d.params.length + c.fields.length) c.retIndices = true)
    (hRetNoRec : tmListNoRecFieldRef c.fields 0 c.retIndices = true) :
    let lvlVals := lvls.map (evalLevel val)
    let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
    let pvals := params.map (semTm T val ρ)
    let allArgs := fields.map (semTm T val ρ)
    (instRetIndices lvls c params fields).map (semTm T val ρ) =
      c.retIndices.map (semTm T val₀
        ((padPlainVals c.fields (extractPlainDescVals c.fields allArgs)).reverse ++ pvals.reverse)) := by
  intro lvlVals val₀ pvals allArgs
  have hsub : ∀ p, evalLevel val (levelAt lvls p) = val₀ p := levelAtGetD val lvls
  unfold instRetIndices
  have hlenPf : (params ++ fields).map (semTm T val ρ) = pvals ++ allArgs := List.map_append
  have hrevPf : ((params ++ fields).map (semTm T val ρ)).reverse = allArgs.reverse ++ pvals.reverse := by
    rw [hlenPf, List.reverse_append]
  have hlenRev : (allArgs.reverse ++ pvals.reverse).length = d.params.length + c.fields.length := by
    simp [allArgs, pvals, hpLen, hfLen, Nat.add_comm]
  have aux : ∀ ts : List DTm,
      (∀ t, t ∈ ts → isClosedAt (d.params.length + c.fields.length) t = true) →
      (∀ t, t ∈ ts → tmNoRecFieldRef c.fields 0 t = true) →
      ((instUnivList (levelAt lvls) ts).map (substArgs 0 (params ++ fields))).map (semTm T val ρ) =
      ts.map (semTm T val₀
        ((padPlainVals c.fields (extractPlainDescVals c.fields allArgs)).reverse ++ pvals.reverse)) := by
    intro ts hcl hnr; induction ts with
    | nil => rfl
    | cons t ts ihts =>
      refine congr2 List.cons ?_
        (ihts (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) (fun x hx => hnr x (List.mem_cons_of_mem _ hx)))
      have hSub := semTmSubstArgs T val (params ++ fields) [] ρ (instUnivTm (levelAt lvls) t)
      simp only [List.length_nil, List.nil_append] at hSub
      rw [hSub, hrevPf, semTmInstUniv, semTmCongrVal T hsub]
      rw [semTmClosed T val₀ t (allArgs.reverse ++ pvals.reverse) ρ (hlenRev ▸ hcl t List.mem_cons_self)]
      exact (semTmNoRecRef T val₀ c.fields allArgs [] pvals.reverse t
        (by rw [List.length_map]; exact hfLen) (hnr t List.mem_cons_self)).symm
  exact aux c.retIndices (isClosedAtListMem hRetClosed) (tmListNoRecFieldRefGet c.fields 0 c.retIndices hRetNoRec)

/-! ## 5. Semantic Model Specification (`SemModelOk`) and Simultaneous Soundness (`semSoundTy`, `semSoundEq`) -/

/-- Semantic soundness specification for a `SemTables` `T` interpreting `(env, sig)` in `ZFCSet.{5}`
    over the bounded pure-wall fragment `Sort 0..5`. -/
structure SemModelOk (T : SemTables) (env : DescIndEnv) (sig : DSig) : Prop where
  constClosedTy : ∀ id ty, sig.tyOf id = some ty → sig.wallOf id = WallMask.li → isClosedAt 0 ty = true
  constClosedDef : ∀ id body, sig.defOf id = some body → sig.wallOf id = WallMask.li → isClosedAt 0 body = true
  constMem : ∀ val id ls ty,
    sig.tyOf id = some ty → ls.length = sig.arity id → sig.wallOf id = WallMask.li →
    ConstInstLevelsOk val 5 env sig id ls →
    T.constVal id (ls.map (evalLevel val)) ∈ semTm T val [] (instUnivTm (levelAt ls) ty)
  constDefEq : ∀ val id ls ty body,
    sig.tyOf id = some ty → sig.defOf id = some body →
    ls.length = sig.arity id → sig.wallOf id = WallMask.li →
    ConstInstLevelsOk val 5 env sig id ls →
    T.constVal id (ls.map (evalLevel val)) = semTm T val [] (instUnivTm (levelAt ls) body)
  indWf : DescEnvWf env
  indNoRec : ∀ tag d, env tag = some d → indNoRecRef d = true
  indRetValid : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
    IndRetIndicesSemValid T (lvls.map (evalLevel val)) d
  indValApply : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
    ∀ pvals, ValidTel (semParamTel T (lvls.map (evalLevel val)) d) pvals →
    ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
      zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
      T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs)
  indMem : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
    T.indVal tag (lvls.map (evalLevel val)) ∈ semTm T val [] (indArity d lvls)
  ctorMem : ∀ val tag ci lvls d c,
    env tag = some d → getCtorDesc d.ctors ci = some c →
    lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
    T.ctorVal tag ci (lvls.map (evalLevel val)) ∈ semTm T val [] (ctorType tag d c lvls)
  recMem : ∀ val tag recLvls d,
    env tag = some d → recLvls.length = recLevelArity d → RecInstLevelsOk val 5 d recLvls →
    T.recVal tag (recLvls.map (evalLevel val)) ∈ semTm T val [] (recType tag d recLvls)
  indStarFree : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 5 d lvls →
    1 ≤ evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl →
    ∀ pvals idxTuple, zStar ∉ T.indFam tag (lvls.map (evalLevel val)) pvals idxTuple
  indIotaType : ∀ val tag ci recLvls d c,
    env tag = some d → getCtorDesc d.ctors ci = some c →
    recLvls.length = recLevelArity d → RecInstLevelsOk val 5 d recLvls →
    1 ≤ evalLevel (fun p => ((recIndLvls d recLvls).map (evalLevel val)).getD p 0) d.resultLvl →
    let indLvlVals := (recIndLvls d recLvls).map (evalLevel val)
    let recLvlVals := recLvls.map (evalLevel val)
    let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
    ∀ pvals motiveVal minorVals fieldVals,
      ValidTel (semParamTel T indLvlVals d) pvals →
      motiveVal ∈ semMotiveDom T indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals →
      ValidTel (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) minorVals →
      CtorArgsValid (T.indFam tag indLvlVals pvals) (ctorDescToShape T indLvlVals pvals c) fieldVals →
      let retIdxs := c.retIndices.map (semTm T val₀
        ((padPlainVals c.fields (extractPlainDescVals c.fields fieldVals)).reverse ++ pvals.reverse))
      let ctorApp := zAppTel (T.ctorVal tag ci indLvlVals) (pvals ++ fieldVals)
      let recPrefix := zAppTel (T.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals)
      zAppTel recPrefix (retIdxs ++ [ctorApp]) =
        zAppTel (minorVals.getD ci zEmpty)
          (fieldVals ++ semBuildIhs T val₀ recPrefix pvals fieldVals 0 c.fields)
  indIotaPropLarge : ∀ val tag ci recLvls d c,
    env tag = some d → getCtorDesc d.ctors ci = some c →
    recLvls.length = recLevelArity d → RecInstLevelsOk val 5 d recLvls →
    evalLevel (fun p => ((recIndLvls d recLvls).map (evalLevel val)).getD p 0) d.resultLvl = 0 →
    1 ≤ evalLevel val (recMotiveLvl d recLvls) →
    let indLvlVals := (recIndLvls d recLvls).map (evalLevel val)
    let recLvlVals := recLvls.map (evalLevel val)
    let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
    ∀ pvals motiveVal minorVals idxs maj,
      ValidTel (semParamTel T indLvlVals d) pvals →
      motiveVal ∈ semMotiveDom T indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals →
      ValidTel (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) minorVals →
      ValidTel (semIdxTel T indLvlVals d pvals) idxs →
      maj ∈ T.indFam tag indLvlVals pvals (zTuple idxs) →
      d.ctors = [c] ∧ ci = 0 ∧
      (∀ idx, T.indFam tag indLvlVals pvals idx ∈ zPropU) ∧
      CtorPlainProp (ctorDescToShape T indLvlVals pvals c) ∧
      (∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
        listGetOpt c.fields j = some (.recField bs ri) →
        bs ≠ [] ∧
        ¬ ∃ bvals, ValidTel ((bs.map Prod.fst).map (fun bTy acc =>
          semTm T val₀
            (acc.reverse ++ (padPlainVals (listTake j c.fields)
              (List.replicate (countPlainDescFields (listTake j c.fields)) zStar)).reverse ++
              pvals.reverse) bTy)) bvals) ∧
      let recPrefix := zAppTel (T.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals)
      zAppTel recPrefix (idxs ++ [maj]) =
        zAppTel (minorVals.getD 0 zEmpty)
          (List.replicate (c.fields.length + Dao.Core.WenSemantics.XingDesc.countRecFields c.fields) zStar)

/-- Strengthened semantic typing invariant tracking application spines and `ctor`/`recTm` head
    types so `DEqTmVal.iota` unpacks typed arguments without postulating `DTypeInj`. -/
def SemTyped (env : DescIndEnv) (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{5}) :
    DTm → ZFCSet.{5} → Prop
  | .app fn arg, tyVal =>
    semTm T val ρ (.app fn arg) ∈ tyVal ∧
    ∃ A B, SemTyped env T val ρ fn (zPi A B) ∧
      SemTyped env T val ρ arg A ∧
      B (semTm T val ρ arg) = tyVal
  | .recTm tag recLvls, tyVal =>
    semTm T val ρ (.recTm tag recLvls) ∈ tyVal ∧
    ∀ d, env tag = some d → recLvls.length = recLevelArity d →
      tyVal = semTm T val ρ (recType tag d recLvls)
  | .ctor tag ci lvls, tyVal =>
    semTm T val ρ (.ctor tag ci lvls) ∈ tyVal ∧
    ∀ d c, env tag = some d → getCtorDesc d.ctors ci = some c → lvls.length = d.univParams →
      tyVal = semTm T val ρ (ctorType tag d c lvls)
  | tm, tyVal => semTm T val ρ tm ∈ tyVal

theorem semTypedMem {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{5}} {tm : DTm} {tyVal : ZFCSet.{5}}
    (h : SemTyped env T val ρ tm tyVal) : semTm T val ρ tm ∈ tyVal := by
  cases tm <;> first | exact h | exact h.1

private theorem semTypedAppListHead {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{5}} :
    ∀ (args : List DTm) (hd : DTm) (tyVal : ZFCSet.{5}),
      SemTyped env T val ρ (appList hd args) tyVal →
      tyVal ∉ zPropU →
      ∃ tyH, SemTyped env T val ρ hd tyH ∧ tyH ∉ zPropU
  | [], hd, tyVal, h, hNP => ⟨tyVal, h, hNP⟩
  | a :: rest, hd, tyVal, h, hNP => by
    obtain ⟨ty1, hApp1, hNP1⟩ := semTypedAppListHead rest (.app hd a) tyVal h hNP
    obtain ⟨_, A, B, hHd, hArg, hBeq⟩ := hApp1
    exact ⟨zPi A B, hHd, zPiNotPropUOfFiber (semTypedMem hHd) (semTypedMem hArg) (hBeq ▸ hNP1)⟩

private theorem unpackOnePiStep {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{5}} {fn arg : DTm} {tyVal D : ZFCSet.{5}} {E : ZFCSet.{5} → ZFCSet.{5}}
    (hApp : SemTyped env T val ρ (.app fn arg) tyVal)
    (hNP : tyVal ∉ zPropU)
    (hHead : ∀ tyH, SemTyped env T val ρ fn tyH → tyH ∉ zPropU → tyH = zPi D E) :
    SemTyped env T val ρ arg D ∧ tyVal = E (semTm T val ρ arg) := by
  obtain ⟨_, A, B, hFn, hArg, hBeq⟩ := hApp
  have hPiNP : zPi A B ∉ zPropU :=
    zPiNotPropUOfFiber (semTypedMem hFn) (semTypedMem hArg) (hBeq ▸ hNP)
  have hPiEq : zPi A B = zPi D E := hHead (zPi A B) hFn hPiNP
  obtain ⟨hAD, hBE⟩ := zPiInjOfInhabNotPropU (semTypedMem hFn) hPiEq hPiNP
  have hArgMem := semTypedMem hArg
  have hFibEq : B (semTm T val ρ arg) = E (semTm T val ρ arg) := hBE _ hArgMem
  subst hAD
  exact ⟨hArg, hBeq.symm.trans hFibEq⟩

private theorem unpackPiTelAux {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{5}} :
    ∀ (bs : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
      (cod : List ZFCSet.{5} → ZFCSet.{5}) (hd : DTm) (args : List DTm) (tyVal : ZFCSet.{5}),
      args.length = bs.length →
      SemTyped env T val ρ (appList hd args) tyVal →
      tyVal ∉ zPropU →
      (∀ tyH, SemTyped env T val ρ hd tyH → tyH ∉ zPropU → tyH = zPiTelAux bs acc cod) →
      ValidTelAux bs acc (args.map (semTm T val ρ)) ∧ tyVal = cod (args.map (semTm T val ρ))
  | [], _, cod, _, [], tyVal, _, hSem, hNP, hHead =>
      ⟨trivial, hHead tyVal hSem hNP⟩
  | [], _, _, _, _ :: _, _, hlen, _, _, _ => Nat.noConfusion hlen
  | _ :: _, _, _, _, [], _, hlen, _, _, _ => Nat.noConfusion hlen
  | B :: Bs, acc, cod, hd, a :: rest, tyVal, hlen, hSem, hNP, hHead => by
    obtain ⟨ty1, hSem1, hNP1⟩ := semTypedAppListHead rest (.app hd a) tyVal hSem hNP
    have ⟨hArg, _⟩ := unpackOnePiStep hSem1 hNP1 hHead
    have hHead1 : ∀ tyH, SemTyped env T val ρ (.app hd a) tyH → tyH ∉ zPropU →
        tyH = zPiTelAux Bs (acc ++ [semTm T val ρ a]) (fun xs => cod (semTm T val ρ a :: xs)) :=
      fun tyH hH hHnp => (unpackOnePiStep hH hHnp hHead).2
    have ⟨hRestVal, hCodEq⟩ := unpackPiTelAux Bs (acc ++ [semTm T val ρ a])
      (fun xs => cod (semTm T val ρ a :: xs)) (.app hd a) rest tyVal
      (Nat.succ.inj hlen) hSem hNP hHead1
    exact ⟨⟨semTypedMem hArg, hRestVal⟩, hCodEq⟩

private theorem unpackFieldsPi {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{5}} {fam : ZFCSet.{5} → ZFCSet.{5}} :
    ∀ (fs : List FieldShape) (pv allA : List ZFCSet.{5})
      (cod : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5})
      (hd : DTm) (args : List DTm) (tyVal : ZFCSet.{5}),
      args.length = fs.length →
      SemTyped env T val ρ (appList hd args) tyVal →
      tyVal ∉ zPropU →
      (∀ tyH, SemTyped env T val ρ hd tyH → tyH ∉ zPropU → tyH = zFieldsPi fam fs pv allA cod) →
      CtorFieldsValid fam fs pv (args.map (semTm T val ρ)) ∧
        tyVal = cod (pv ++ extractPlainVals fs (args.map (semTm T val ρ))) (allA ++ args.map (semTm T val ρ))
  | [], pv, allA, cod, _, [], tyVal, _, hSem, hNP, hHead =>
      ⟨trivial, by simpa [extractPlainVals] using hHead tyVal hSem hNP⟩
  | [], _, _, _, _, _ :: _, _, hlen, _, _, _ => Nat.noConfusion hlen
  | _ :: _, _, _, _, _, [], _, hlen, _, _, _ => Nat.noConfusion hlen
  | FieldShape.plain dom :: rest, pv, allA, cod, hd, a :: restA, tyVal, hlen, hSem, hNP, hHead => by
    obtain ⟨ty1, hSem1, hNP1⟩ := semTypedAppListHead restA (.app hd a) tyVal hSem hNP
    have ⟨hArg, _⟩ := unpackOnePiStep hSem1 hNP1 hHead
    have hHead1 : ∀ tyH, SemTyped env T val ρ (.app hd a) tyH → tyH ∉ zPropU →
        tyH = zFieldsPi fam rest (pv ++ [semTm T val ρ a]) (allA ++ [semTm T val ρ a]) cod :=
      fun tyH hH hHnp => (unpackOnePiStep hH hHnp hHead).2
    have ⟨hRestVal, hCodEq⟩ := unpackFieldsPi rest (pv ++ [semTm T val ρ a]) (allA ++ [semTm T val ρ a])
      cod (.app hd a) restA tyVal (Nat.succ.inj hlen) hSem hNP hHead1
    exact ⟨⟨semTypedMem hArg, hRestVal⟩, by simpa [extractPlainVals, List.append_assoc] using hCodEq⟩
  | FieldShape.recField binders targetIdx :: rest, pv, allA, cod, hd, fn :: restA, tyVal, hlen, hSem, hNP, hHead => by
    obtain ⟨ty1, hSem1, hNP1⟩ := semTypedAppListHead restA (.app hd fn) tyVal hSem hNP
    have ⟨hArg, _⟩ := unpackOnePiStep hSem1 hNP1 hHead
    have hHead1 : ∀ tyH, SemTyped env T val ρ (.app hd fn) tyH → tyH ∉ zPropU →
        tyH = zFieldsPi fam rest pv (allA ++ [semTm T val ρ fn]) cod :=
      fun tyH hH hHnp => (unpackOnePiStep hH hHnp hHead).2
    have ⟨hRestVal, hCodEq⟩ := unpackFieldsPi rest pv (allA ++ [semTm T val ρ fn])
      cod (.app hd fn) restA tyVal (Nat.succ.inj hlen) hSem hNP hHead1
    exact ⟨⟨semTypedMem hArg, hRestVal⟩, by simpa [extractPlainVals, List.append_assoc] using hCodEq⟩

/-- Step lemma for all-`zPropU` argument collapsing: if `fn ∈ zPi D E` with `D ∈ zPropU` and
    `SemTyped (.app fnTm arg) ty` with `ty ∉ zPropU`, then either `semTm fnTm = zStar`
    (so `zApp fn x = zStar`) or `semTm arg = zStar ∧ zStar ∈ D`. -/
private theorem zAppOnePropDomEq {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{5}} {fnTm arg : DTm} {D ty : ZFCSet.{5}} {E : ZFCSet.{5} → ZFCSet.{5}}
    (hFnMem : semTm T val ρ fnTm ∈ zPi D E)
    (hDProp : D ∈ zPropU)
    (hApp : SemTyped env T val ρ (.app fnTm arg) ty)
    (hNP : ty ∉ zPropU) :
    semTm T val ρ fnTm = zStar ∨ (semTm T val ρ arg = zStar ∧ zStar ∈ D) := by
  by_cases hs : semTm T val ρ fnTm = zStar
  · exact .inl hs
  · right
    obtain ⟨_, A, B, hFn, hArg, hBeq⟩ := hApp
    have hPiNP1 : zPi A B ∉ zPropU :=
      zPiNotPropUOfFiber (semTypedMem hFn) (semTypedMem hArg) (hBeq ▸ hNP)
    have hNotAll1 : ¬ (∀ a, a ∈ A → B a ∈ zPropU) := fun h => hPiNP1 (zPi_mem_zPropU h)
    have hFg1 : IsFuncGraph A B (semTm T val ρ fnTm) :=
      zMemPiGraph.mp (zMemZPiGraphOfNotStar hNotAll1 (semTypedMem hFn) hs)
    have hNotAll2 : ¬ (∀ d, d ∈ D → E d ∈ zPropU) := fun hall =>
      hs (zMemPropUEqStar (zPi_mem_zPropU hall) hFnMem)
    have hFg2 : IsFuncGraph D E (semTm T val ρ fnTm) :=
      zMemPiGraph.mp (zMemZPiGraphOfNotStar hNotAll2 hFnMem hs)
    obtain ⟨b, hb⟩ := hFg1.total (semTm T val ρ arg) (semTypedMem hArg)
    have hInD : semTm T val ρ arg ∈ D := (hFg2.appTyped hb).1
    have hEqStar : semTm T val ρ arg = zStar := zMemPropUEqStar hDProp hInD
    exact ⟨hEqStar, hEqStar ▸ hInD⟩

theorem listReplicateAdd {α : Type u} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Collapse `zAppTel` over `zFieldsPi` + `zIhsPi` to `replicate (F + R) zStar` when every
    plain field domain is in `zPropU` and every recursive field binder telescope is empty. -/
private theorem zAppTelMinorSubsingletonEq {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{5}} {fam : ZFCSet.{5} → ZFCSet.{5}}
    {motive : ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5}}
    (hFamProp : ∀ idx, fam idx ∈ zPropU)
    (fs : List FieldShape)
    (hPlainProp : FieldsPlainProp fs [])
    (hRecEmpty : ∀ (k : Nat) (bs : List (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}))
      (tgt : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}),
      uGetOpt fs k = some (FieldShape.recField bs tgt) →
      bs ≠ [] ∧ ¬ ∃ bvals, ValidTel (bs.map (fun B xs => B (List.replicate (countPlainFields (uTake k fs)) zStar) xs)) bvals)
    (cod : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5})
    (fnTm : DTm) (fieldArgs ihArgs : List DTm) (tyVal : ZFCSet.{5})
    (hfLen : fieldArgs.length = fs.length)
    (hiLen : ihArgs.length = AczelUniverse.countRecFields fs)
    (hFnMem : semTm T val ρ fnTm ∈ zFieldsPi fam fs [] [] (fun pv all =>
      zIhsPi motive fs [] all (cod pv all)))
    (hApp : SemTyped env T val ρ (appList fnTm (fieldArgs ++ ihArgs)) tyVal)
    (hNP : tyVal ∉ zPropU) :
    zAppTel (semTm T val ρ fnTm) ((fieldArgs ++ ihArgs).map (semTm T val ρ)) =
    zAppTel (semTm T val ρ fnTm) (List.replicate (fs.length + AczelUniverse.countRecFields fs) zStar) := by
  -- Step 1: collapse `fieldArgs` along `zFieldsPi`
  have hFields : ∀ (gs : List FieldShape) (pv allA : List ZFCSet.{5})
      (codF : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5})
      (hd : DTm) (fAs tailAs : List DTm) (tv : ZFCSet.{5}),
      fAs.length = gs.length →
      FieldsPlainProp gs pv →
      semTm T val ρ hd ∈ zFieldsPi fam gs pv allA codF →
      SemTyped env T val ρ (appList hd (fAs ++ tailAs)) tv →
      tv ∉ zPropU →
      semTm T val ρ (appList hd fAs) = zAppTel (semTm T val ρ hd) (List.replicate gs.length zStar) ∧
      (semTm T val ρ (appList hd fAs) = zStar ∨
        (fAs.map (semTm T val ρ) = List.replicate gs.length zStar ∧
         semTm T val ρ (appList hd fAs) ∈
           codF (pv ++ List.replicate (countPlainFields gs) zStar)
                (allA ++ List.replicate gs.length zStar))) := by
    intro gs
    induction gs with
    | nil =>
      intro pv allA codF hd fAs _ _ hfl _ hMem _ _
      cases fAs with
      | nil =>
        refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
        simpa [countPlainFields] using hMem
      | cons _ _ => cases hfl
    | cons g rest ihg =>
      intro pv allA codF hd fAs tailAs tv hfl hPP hMem hSem htvNP
      cases fAs with
      | nil => cases hfl
      | cons a restA =>
        have hRestLen : restA.length = rest.length := Nat.succ.inj hfl
        have hApp1 : SemTyped env T val ρ (appList (.app hd a) (restA ++ tailAs)) tv := by
          simpa [appList] using hSem
        obtain ⟨ty1, hSem1, hNP1⟩ := semTypedAppListHead (restA ++ tailAs) (.app hd a) tv hApp1 htvNP
        cases g with
        | plain dom =>
          have hStep1 := zAppOnePropDomEq hMem hPP.1 hSem1 hNP1
          cases hStep1 with
          | inl hStar =>
            rw [semTmAppList, List.map_cons, hStar]
            exact ⟨by rw [zAppTel_zStar, zAppTel_zStar], .inl (zAppTel_zStar _)⟩
          | inr ha =>
            obtain ⟨haStar, hStarDom⟩ := ha
            have hMemNext : semTm T val ρ (.app hd a) ∈
                zFieldsPi fam rest (pv ++ [zStar]) (allA ++ [zStar]) codF := by
              change zApp (semTm T val ρ hd) (semTm T val ρ a) ∈ _
              rw [haStar]
              exact zApp_mem hMem hStarDom
            have hNext := ihg (pv ++ [zStar]) (allA ++ [zStar]) codF (.app hd a) restA tailAs tv
              hRestLen (hPP.2 zStar hStarDom) hMemNext hApp1 htvNP
            have hEqApp : semTm T val ρ (appList hd (a :: restA)) =
                zAppTel (semTm T val ρ hd) (List.replicate (rest.length + 1) zStar) := by
              change semTm T val ρ (appList (.app hd a) restA) = _
              rw [hNext.1, List.replicate_succ]
              change zAppTel (zApp (semTm T val ρ hd) (semTm T val ρ a)) _ = _
              rw [haStar]; rfl
            refine ⟨hEqApp, ?_⟩
            cases hNext.2 with
            | inl hs => exact .inl hs
            | inr hr =>
              right
              refine ⟨by rw [List.map_cons, haStar, hr.1, List.length_cons, List.replicate_succ], ?_⟩
              have hm := hr.2
              rw [countPlainFields, List.length_cons, List.replicate_succ, List.replicate_succ]
              simpa [List.append_assoc] using hm
        | recField binders targetIdx =>
          have hDomProp : zPiTel (binders.map (fun B bvals => B pv bvals))
              (fun bvals => fam (targetIdx pv bvals)) ∈ zPropU :=
            zPiTel_mem_zPropU _ (fun _ _ => hFamProp _)
          have hStep1 := zAppOnePropDomEq hMem hDomProp hSem1 hNP1
          cases hStep1 with
          | inl hStar =>
            rw [semTmAppList, List.map_cons, hStar]
            exact ⟨by rw [zAppTel_zStar, zAppTel_zStar], .inl (zAppTel_zStar _)⟩
          | inr ha =>
            obtain ⟨haStar, hStarDom⟩ := ha
            have hMemNext : semTm T val ρ (.app hd a) ∈
                zFieldsPi fam rest pv (allA ++ [zStar]) codF := by
              change zApp (semTm T val ρ hd) (semTm T val ρ a) ∈ _
              rw [haStar]
              exact zApp_mem hMem hStarDom
            have hNext := ihg pv (allA ++ [zStar]) codF (.app hd a) restA tailAs tv
              hRestLen hPP hMemNext hApp1 htvNP
            have hEqApp : semTm T val ρ (appList hd (a :: restA)) =
                zAppTel (semTm T val ρ hd) (List.replicate (rest.length + 1) zStar) := by
              change semTm T val ρ (appList (.app hd a) restA) = _
              rw [hNext.1, List.replicate_succ]
              change zAppTel (zApp (semTm T val ρ hd) (semTm T val ρ a)) _ = _
              rw [haStar]; rfl
            refine ⟨hEqApp, ?_⟩
            cases hNext.2 with
            | inl hs => exact .inl hs
            | inr hr =>
              right
              refine ⟨by rw [List.map_cons, haStar, hr.1, List.length_cons, List.replicate_succ], ?_⟩
              have hm := hr.2
              rw [countPlainFields, List.length_cons, List.replicate_succ]
              simpa [List.append_assoc] using hm
  -- Step 2: collapse `ihArgs` along `zIhsPi`
  have hIhs : ∀ (pre gs : List FieldShape) (hd : DTm) (iAs : List DTm) (codI tv : ZFCSet.{5}),
      pre ++ gs = fs →
      iAs.length = AczelUniverse.countRecFields gs →
      semTm T val ρ hd ∈ zIhsPi motive gs (List.replicate (countPlainFields pre) zStar)
        (List.replicate gs.length zStar) codI →
      SemTyped env T val ρ (appList hd iAs) tv →
      tv ∉ zPropU →
      semTm T val ρ (appList hd iAs) =
        zAppTel (semTm T val ρ hd) (List.replicate (AczelUniverse.countRecFields gs) zStar) := by
    intro pre gs
    induction gs generalizing pre with
    | nil =>
      intro hd iAs _ _ _ hi _ _ _
      cases iAs with
      | nil => rfl
      | cons _ _ => cases hi
    | cons g rest ihg =>
      intro hd iAs codI tv hEq hi hMem hSem htvNP
      cases g with
      | plain dom =>
        rw [List.length_cons, List.replicate_succ] at hMem
        have hPlain1 : countPlainFields (pre ++ [FieldShape.plain dom]) = countPlainFields pre + 1 := by
          have aux : ∀ xs ys, countPlainFields (xs ++ ys) = countPlainFields xs + countPlainFields ys := by
            intro xs ys; induction xs with
            | nil => simp [countPlainFields]
            | cons x xs ihx => cases x <;> simp [countPlainFields, ihx]; omega
          rw [aux]; rfl
        have hMem' : semTm T val ρ hd ∈ zIhsPi motive rest
            (List.replicate (countPlainFields (pre ++ [FieldShape.plain dom])) zStar)
            (List.replicate rest.length zStar) codI := by
          rw [hPlain1, listReplicateAdd]
          exact hMem
        exact ihg (pre ++ [FieldShape.plain dom]) hd iAs codI tv (by simpa [List.append_assoc] using hEq) hi hMem' hSem htvNP
      | recField binders targetIdx =>
        cases iAs with
        | nil => cases hi
        | cons ihArg restI =>
          have hRestLen : restI.length = AczelUniverse.countRecFields rest := Nat.succ.inj hi
          rw [List.length_cons, List.replicate_succ] at hMem
          have hApp1 : SemTyped env T val ρ (appList (.app hd ihArg) restI) tv := by
            simpa [appList] using hSem
          obtain ⟨ty1, hSem1, hNP1⟩ := semTypedAppListHead restI (.app hd ihArg) tv hApp1 htvNP
          have hgetF : uGetOpt fs pre.length = some (FieldShape.recField binders targetIdx) := by
            rw [← hEq]; exact uGetOptAppendLen pre (FieldShape.recField binders targetIdx :: rest)
          have htakePre : uTake pre.length fs = pre := by
            rw [← hEq]; exact uTakeAppendLeft pre _
          obtain ⟨hbNe, hNoB⟩ := hRecEmpty pre.length binders targetIdx hgetF
          rw [htakePre] at hNoB
          have hDomEq : zPiTel (binders.map (fun B xs => B (List.replicate (countPlainFields pre) zStar) xs))
              (fun bvals => motive (targetIdx (List.replicate (countPlainFields pre) zStar) bvals) (zAppTel zStar bvals)) =
              zTrue :=
            zPiTel_empty_eq_zTrue _ (by intro h; exact hbNe (List.map_eq_nil_iff.mp h)) hNoB _
          have hDomProp : zPiTel (binders.map (fun B xs => B (List.replicate (countPlainFields pre) zStar) xs))
              (fun bvals => motive (targetIdx (List.replicate (countPlainFields pre) zStar) bvals) (zAppTel zStar bvals)) ∈
              zPropU := hDomEq ▸ zTrue_mem_zPropU
          have hStep1 := zAppOnePropDomEq hMem hDomProp hSem1 hNP1
          cases hStep1 with
          | inl hStar =>
            rw [semTmAppList, List.map_cons, hStar]
            change zAppTel (zApp zStar _) _ = zAppTel (zApp zStar zStar) _
            rw [zApp_zStar, zApp_zStar, zAppTel_zStar, zAppTel_zStar]
          | inr ha =>
            obtain ⟨haStar, hStarDom⟩ := ha
            have hPlain1 : countPlainFields (pre ++ [FieldShape.recField binders targetIdx]) = countPlainFields pre := by
              have aux : ∀ xs ys, countPlainFields (xs ++ ys) = countPlainFields xs + countPlainFields ys := by
                intro xs ys; induction xs with
                | nil => simp [countPlainFields]
                | cons x xs ihx => cases x <;> simp [countPlainFields, ihx]; omega
              rw [aux]; simp [countPlainFields]
            have hMemNext : semTm T val ρ (.app hd ihArg) ∈
                zIhsPi motive rest
                  (List.replicate (countPlainFields (pre ++ [FieldShape.recField binders targetIdx])) zStar)
                  (List.replicate rest.length zStar) codI := by
              rw [hPlain1]
              change zApp (semTm T val ρ hd) (semTm T val ρ ihArg) ∈ _
              rw [haStar]
              exact zApp_mem hMem hStarDom
            have hNext := ihg (pre ++ [FieldShape.recField binders targetIdx]) (.app hd ihArg) restI codI tv
              (by simpa [List.append_assoc] using hEq) hRestLen hMemNext hApp1 htvNP
            change semTm T val ρ (appList (.app hd ihArg) restI) = _
            rw [hNext, AczelUniverse.countRecFields, List.replicate_succ]
            change zAppTel (zApp (semTm T val ρ hd) (semTm T val ρ ihArg)) _ = _
            rw [haStar]; rfl
  have ⟨hF1, hF2⟩ := hFields fs [] [] (fun pv all => zIhsPi motive fs [] all (cod pv all))
    fnTm fieldArgs ihArgs tyVal hfLen hPlainProp hFnMem hApp hNP
  rw [← semTmAppList, appListAppend]
  cases hF2 with
  | inl hStar =>
    rw [semTmAppList, hStar, zAppTel_zStar]
    rw [listReplicateAdd, zAppTel_append, ← hF1, hStar, zAppTel_zStar]
  | inr hr =>
    have hAppIhs : SemTyped env T val ρ (appList (appList fnTm fieldArgs) ihArgs) tyVal := by
      rw [← appListAppend]; exact hApp
    have hMemIhs : semTm T val ρ (appList fnTm fieldArgs) ∈
        zIhsPi motive fs (List.replicate (countPlainFields []) zStar) (List.replicate fs.length zStar)
          (cod (List.replicate (countPlainFields fs) zStar) (List.replicate fs.length zStar)) := by
      simpa [countPlainFields] using hr.2
    have hI := hIhs [] fs (appList fnTm fieldArgs) ihArgs _ tyVal rfl hiLen hMemIhs hAppIhs hNP
    rw [hI, hF1, listReplicateAdd, zAppTel_append]

private theorem descFieldsToShapesGetOpt (T : SemTables) (val₀ : Nat → Nat)
    (pvals : List ZFCSet.{5}) :
    ∀ (pre fs : List DescField) (k : Nat) (s : FieldShape),
      uGetOpt (descFieldsToShapes T val₀ pvals pre fs) k = some s →
      ∃ f, listGetOpt fs k = some f ∧
        s = descFieldToShape T val₀ pvals (pre ++ listTake k fs) f
  | _, [], _, _, h => nomatch h
  | pre, f :: _, 0, s, h => by
    cases Option.some.inj h
    exact ⟨f, rfl, by simp [listTake]⟩
  | pre, f :: rest, k + 1, s, h => by
    obtain ⟨f', hf', hs⟩ := descFieldsToShapesGetOpt T val₀ pvals (pre ++ [f]) rest k s h
    exact ⟨f', hf', by simpa [listTake, List.append_assoc] using hs⟩

private theorem countPlainFieldsTakeDesc (T : SemTables) (val₀ : Nat → Nat)
    (pvals : List ZFCSet.{5}) :
    ∀ (pre fs : List DescField) (k : Nat),
      countPlainFields (uTake k (descFieldsToShapes T val₀ pvals pre fs)) =
      countPlainDescFields (listTake k fs)
  | _, _, 0 => rfl
  | _, [], _ + 1 => rfl
  | pre, .plain ty lvl :: rest, k + 1 =>
      congrArg Nat.succ (countPlainFieldsTakeDesc T val₀ pvals (pre ++ [.plain ty lvl]) rest k)
  | pre, .recField bs ri :: rest, k + 1 => by
      dsimp only [descFieldsToShapes, descFieldToShape, uTake, countPlainFields, listTake, countPlainDescFields]
      exact countPlainFieldsTakeDesc T val₀ pvals (pre ++ [.recField bs ri]) rest k

private theorem buildIhsLen (lvls : List XingLevel) (recPrefix : DTm) (params fields : List DTm) :
    ∀ (j : Nat) (fs : List DescField),
      (buildIhs lvls recPrefix params fields j fs).length =
      Dao.Core.WenSemantics.XingDesc.countRecFields fs
  | _, [] => rfl
  | j, .plain _ _ :: rest => buildIhsLen lvls recPrefix params fields (j + 1) rest
  | j, .recField _ _ :: rest =>
      congrArg Nat.succ (buildIhsLen lvls recPrefix params fields (j + 1) rest)

/-- Standalone semantic `ι`-reduction soundness shared by `DEqTmVal.iota` and direct checker soundness. -/
theorem semIotaEq {env : DescIndEnv} {sig : DSig} {T : SemTables}
    (hM : SemModelOk T env sig) {val : Nat → Nat} {ρ : List ZFCSet.{5}}
    (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (recLvls : List XingLevel)
    (params : List DTm) (motive : DTm) (minors fields : List DTm)
    (hd : env tag = some d) (hc : getCtorDesc d.ctors ci = some c)
    (hrecLen : recLvls.length = recLevelArity d)
    (hpLen : params.length = d.params.length)
    (hmLen : minors.length = d.ctors.length)
    (hfLen : fields.length = c.fields.length)
    (hRecOk : RecInstLevelsOk val 5 d recLvls)
    (ihL : SemTyped env T val ρ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++
          instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
      (semTm T val ρ
        (appList motive
          (instRetIndices (recIndLvls d recLvls) c params fields ++
            [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))))
    (ihR : SemTyped env T val ρ
      (iotaRhs tag ci d c recLvls params motive minors fields)
      (semTm T val ρ
        (appList motive
          (instRetIndices (recIndLvls d recLvls) c params fields ++
            [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])))) :
    semTm T val ρ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++
          instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])) =
    semTm T val ρ (iotaRhs tag ci d c recLvls params motive minors fields) := by
  let indLvls := recIndLvls d recLvls
  let indLvlVals := indLvls.map (evalLevel val)
  let recLvlVals := recLvls.map (evalLevel val)
  let val₀ : Nat → Nat := fun p => indLvlVals.getD p 0
  let canIdxs := instRetIndices indLvls c params fields
  let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
  let retTy := appList motive (canIdxs ++ [canCtor])
  by_cases hRetProp : semTm T val ρ retTy ∈ zPropU
  · exact (zMemPropUEqStar hRetProp (semTypedMem ihL)).trans
      (zMemPropUEqStar hRetProp (semTypedMem ihR)).symm
  · have hwf := hM.indWf tag d hd
    have hNoRec := hM.indNoRec tag d hd
    have hIndLen : indLvls.length = d.univParams := by
      unfold indLvls recIndLvls
      unfold recLevelArity at hrecLen
      cases hle : d.largeElim with
      | false => rw [hle] at hrecLen; exact hrecLen
      | true =>
        rw [hle] at hrecLen
        cases recLvls with
        | nil => cases hrecLen
        | cons _ ls => exact Nat.succ.inj hrecLen
    have hRecTyEq : semTm T val ρ (recType tag d recLvls) = semRecDom T recLvlVals tag d := by
      have hcl := recTypeClosed hwf recLvls
      rw [semTmClosed0 T val (recType tag d recLvls) ρ hcl]
      exact semRecTypeEq T val tag d recLvls hwf hNoRec
        (hM.indRetValid val tag indLvls d hd hIndLen hRecOk.1)
        (hM.indValApply val tag indLvls d hd hIndLen hRecOk.1)
    have hRecDomUnfold : semRecDom T recLvlVals tag d =
        zPiTelAux (semParamTel T indLvlVals d) []
          (fun pvals => zPi (semMotiveDom T indLvlVals (recMotiveLvlVal d recLvlVals) tag d pvals) (fun motiveVal =>
            zPiTel (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) (fun _ =>
              zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
                zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
                  semMotiveFn d.indices.length motiveVal (zTuple idxs) maj))))) := by
      unfold semRecDom
      rw [recIndLvlValsMap val d recLvls]
    have hAppAssoc :
        appList (.recTm tag recLvls) (params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]) =
        .app (appList (appList (.app (appList (.recTm tag recLvls) params) motive) minors) canIdxs) canCtor := by
      simp [appListAppend, appList]
    rw [hAppAssoc] at ihL
    obtain ⟨tyIdxs, hSemIdxs, hNPIdxs⟩ := semTypedAppListHead [canCtor]
      (appList (appList (.app (appList (.recTm tag recLvls) params) motive) minors) canIdxs)
      (semTm T val ρ retTy) (by simpa [appList] using ihL) hRetProp
    obtain ⟨tyMins, hSemMins, hNPMins⟩ := semTypedAppListHead canIdxs
      (appList (.app (appList (.recTm tag recLvls) params) motive) minors)
      tyIdxs hSemIdxs hNPIdxs
    obtain ⟨tyMot, hSemMot, hNPMot⟩ := semTypedAppListHead minors
      (.app (appList (.recTm tag recLvls) params) motive)
      tyMins hSemMins hNPMins
    obtain ⟨tyParams, hSemParams, hNPParams⟩ := semTypedAppListHead [motive]
      (appList (.recTm tag recLvls) params)
      tyMot (by simpa [appList] using hSemMot) hNPMot
    have hHeadRec : ∀ tyH, SemTyped env T val ρ (.recTm tag recLvls) tyH → tyH ∉ zPropU →
        tyH = zPiTelAux (semParamTel T indLvlVals d) []
          (fun pvals => zPi (semMotiveDom T indLvlVals (recMotiveLvlVal d recLvlVals) tag d pvals) (fun motiveVal =>
            zPiTel (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) (fun _ =>
              zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
                zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
                  semMotiveFn d.indices.length motiveVal (zTuple idxs) maj))))) :=
      fun tyH hH _ => (hH.2 d hd hrecLen).trans (hRecTyEq.trans hRecDomUnfold)
    have hParamsLenSem : params.length = (semParamTel T indLvlVals d).length := by
      simpa [semParamTel] using hpLen
    have ⟨hPvalsValid, hTyParamsEq⟩ := unpackPiTelAux (semParamTel T indLvlVals d) []
      (fun pvals => zPi (semMotiveDom T indLvlVals (recMotiveLvlVal d recLvlVals) tag d pvals) (fun motiveVal =>
        zPiTel (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) (fun _ =>
          zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
            zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
              semMotiveFn d.indices.length motiveVal (zTuple idxs) maj)))))
      (.recTm tag recLvls) params tyParams hParamsLenSem hSemParams hNPParams hHeadRec
    let pvals := params.map (semTm T val ρ)
    have hHeadParams : ∀ tyH, SemTyped env T val ρ (appList (.recTm tag recLvls) params) tyH →
        tyH ∉ zPropU → tyH = tyParams := fun tyH hH hHnp =>
      (unpackPiTelAux (semParamTel T indLvlVals d) [] _ (.recTm tag recLvls) params tyH
        hParamsLenSem hH hHnp hHeadRec).2.trans hTyParamsEq.symm
    have ⟨hMotiveSem, hTyMotEq⟩ := unpackOnePiStep hSemMot hNPMot
      (fun tyH hH hHnp => (hHeadParams tyH hH hHnp).trans hTyParamsEq)
    let motiveVal := semTm T val ρ motive
    have hMinorsLenSem : minors.length = (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors).length := by
      have aux : ∀ ci cs, (semMinorTels T indLvlVals tag d pvals motiveVal ci cs).length = cs.length := by
        intro ci cs; induction cs generalizing ci with
        | nil => rfl
        | cons _ _ ih => exact congrArg Nat.succ (ih (ci + 1))
      rw [aux]; exact hmLen
    have hHeadMot : ∀ tyH, SemTyped env T val ρ (.app (appList (.recTm tag recLvls) params) motive) tyH →
        tyH ∉ zPropU → tyH = tyMot := fun tyH hH hHnp =>
      (unpackOnePiStep hH hHnp (fun tyH' hH' hHnp' => (hHeadParams tyH' hH' hHnp').trans hTyParamsEq)).2.trans hTyMotEq.symm
    have ⟨hMinorsValid, hTyMinsEq⟩ := unpackPiTelAux
      (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) []
      (fun _ => zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
        zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
          semMotiveFn d.indices.length motiveVal (zTuple idxs) maj)))
      (.app (appList (.recTm tag recLvls) params) motive) minors tyMins hMinorsLenSem hSemMins hNPMins
      (fun tyH hH hHnp => (hHeadMot tyH hH hHnp).trans hTyMotEq)
    let minorVals := minors.map (semTm T val ρ)
    have hcWf := ctorsDescWfBoolGet tag d.univParams d.params.length d.indices.length d.ctors hwf.ctorsWf ci c hc
    have ⟨hc1234, _⟩ := boolAndTrue hcWf
    have ⟨hc123, _⟩ := boolAndTrue hc1234
    have ⟨hc12, hRetClosed⟩ := boolAndTrue hc123
    have ⟨hFieldsWf, hRetLenB⟩ := boolAndTrue hc12
    have hIdxsLenSem : canIdxs.length = (semIdxTel T indLvlVals d pvals).length := by
      simp [canIdxs, instRetIndicesLen, semIdxTel, natEqBoolTrue hRetLenB]
    have hHeadMins : ∀ tyH, SemTyped env T val ρ (appList (.app (appList (.recTm tag recLvls) params) motive) minors) tyH →
        tyH ∉ zPropU → tyH = tyMins := fun tyH hH hHnp =>
      (unpackPiTelAux _ [] _ _ minors tyH hMinorsLenSem hH hHnp
        (fun tyH' hH' hHnp' => (hHeadMot tyH' hH' hHnp').trans hTyMotEq)).2.trans hTyMinsEq.symm
    have ⟨hIdxsValid, hTyIdxsEq⟩ := unpackPiTelAux (semIdxTel T indLvlVals d pvals) []
      (fun idxs => zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
        semMotiveFn d.indices.length motiveVal (zTuple idxs) maj))
      (appList (.app (appList (.recTm tag recLvls) params) motive) minors) canIdxs tyIdxs
      hIdxsLenSem hSemIdxs hNPIdxs (fun tyH hH hHnp => (hHeadMins tyH hH hHnp).trans hTyMinsEq)
    let idxVals := canIdxs.map (semTm T val ρ)
    have hHeadIdxs : ∀ tyH, SemTyped env T val ρ
        (appList (appList (.app (appList (.recTm tag recLvls) params) motive) minors) canIdxs) tyH →
        tyH ∉ zPropU → tyH = tyIdxs := fun tyH hH hHnp =>
      (unpackPiTelAux _ [] _ _ canIdxs tyH hIdxsLenSem hH hHnp
        (fun tyH' hH' hHnp' => (hHeadMins tyH' hH' hHnp').trans hTyMinsEq)).2.trans hTyIdxsEq.symm
    have ⟨hCtorSem, _⟩ := unpackOnePiStep ihL hRetProp
      (fun tyH hH hHnp => (hHeadIdxs tyH hH hHnp).trans hTyIdxsEq)
    have hMotLvlVal : recMotiveLvlVal d recLvlVals = evalLevel val (recMotiveLvl d recLvls) :=
      recMotiveLvlValMap val d recLvls
    have hMotiveMem : motiveVal ∈ semMotiveDom T indLvlVals (evalLevel val (recMotiveLvl d recLvls)) tag d pvals :=
      hMotLvlVal ▸ semTypedMem hMotiveSem
    have hRetIdxsEq : idxVals = c.retIndices.map (semTm T val₀
        ((padPlainVals c.fields (extractPlainDescVals c.fields (fields.map (semTm T val ρ)))).reverse ++ pvals.reverse)) := by
      have hcNoRec : ctorNoRecRef c = true := List.all_eq_true.mp hNoRec c (getCtorDescMem hc)
      exact semInstRetIndicesEq T val ρ d c indLvls params fields hpLen hfLen hRetClosed
        (boolAndTrue hcNoRec).2
    have hMinorCi : semTm T val ρ (getTmOrSort0 minors ci) = minorVals.getD ci zEmpty := by
      have hciLt : ci < minors.length := hmLen ▸ getCtorDescLt hc
      have aux : ∀ (xs : List DTm) (k : Nat), k < xs.length →
          semTm T val ρ (getTmOrSort0 xs k) = (xs.map (semTm T val ρ)).getD k zEmpty := by
        intro xs; induction xs with
        | nil => intro _ hk; exact (Nat.not_lt_zero _ hk).elim
        | cons x xs ihx =>
          intro k hk; cases k with
          | zero => rfl
          | succ k' => exact ihx k' (Nat.lt_of_succ_lt_succ hk)
      exact aux minors ci hciLt
    cases hResLvl : evalLevel val₀ d.resultLvl with
    | succ k =>
      have hResPos : 1 ≤ evalLevel val₀ d.resultLvl := by rw [hResLvl]; exact Nat.succ_le_succ (Nat.zero_le k)
      have hFamNP : T.indFam tag indLvlVals pvals (zTuple idxVals) ∉ zPropU := by
        intro hProp
        have hEqStar := zMemPropUEqStar hProp (semTypedMem hCtorSem)
        exact hM.indStarFree val tag indLvls d hd hIndLen hRecOk.1 hResPos pvals (zTuple idxVals)
          (hEqStar ▸ semTypedMem hCtorSem)
      have hCtorAssoc : canCtor = appList (appList (.ctor tag ci indLvls) params) fields :=
        appListAppend (.ctor tag ci indLvls) params fields
      rw [hCtorAssoc] at hCtorSem
      have hCtorTyEq : semTm T val ρ (ctorType tag d c indLvls) =
          zPiTel (semParamTel T indLvlVals d) (fun pv =>
            zCtorType (T.indFam tag indLvlVals pv) (ctorDescToShape T indLvlVals pv c)) := by
        have hcl := ctorTypeClosed hwf hc indLvls
        rw [semTmClosed0 T val (ctorType tag d c indLvls) ρ hcl]
        exact semCtorTypeEq T val tag d c indLvls (getCtorDescMem hc)
          (List.all_eq_true.mp hNoRec c (getCtorDescMem hc))
          (hM.indRetValid val tag indLvls d hd hIndLen hRecOk.1)
          (hM.indValApply val tag indLvls d hd hIndLen hRecOk.1)
      have hHeadCtor : ∀ tyH, SemTyped env T val ρ (.ctor tag ci indLvls) tyH → tyH ∉ zPropU →
          tyH = zPiTel (semParamTel T indLvlVals d) (fun pv =>
            zCtorType (T.indFam tag indLvlVals pv) (ctorDescToShape T indLvlVals pv c)) :=
        fun tyH hH _ => (hH.2 d c hd hc hIndLen).trans hCtorTyEq
      have hHeadCtorP : ∀ tyH, SemTyped env T val ρ (appList (.ctor tag ci indLvls) params) tyH →
          tyH ∉ zPropU → tyH = zCtorType (T.indFam tag indLvlVals pvals) (ctorDescToShape T indLvlVals pvals c) :=
        fun tyH hH hHnp =>
          (unpackPiTelAux _ [] _ (.ctor tag ci indLvls) params tyH hParamsLenSem hH hHnp hHeadCtor).2
      have hFLenShape : fields.length = (ctorDescToShape T indLvlVals pvals c).fields.length := by
        rw [ctorDescToShape, descFieldsToShapesLen]; exact hfLen
      have ⟨hFieldsValid, _⟩ := unpackFieldsPi (ctorDescToShape T indLvlVals pvals c).fields [] []
        (fun pv _ => T.indFam tag indLvlVals pvals ((ctorDescToShape T indLvlVals pvals c).retIdx pv))
        (appList (.ctor tag ci indLvls) params) fields _ hFLenShape hCtorSem hFamNP hHeadCtorP
      have hIota := hM.indIotaType val tag ci recLvls d c hd hc hrecLen hRecOk hResPos
        pvals motiveVal minorVals (fields.map (semTm T val ρ))
        hPvalsValid hMotiveMem hMinorsValid hFieldsValid
      have hLhsEq : semTm T val ρ
          (appList (.recTm tag recLvls) (params ++ [motive] ++ minors ++ canIdxs ++ [canCtor])) =
          zAppTel (zAppTel (T.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals))
            (idxVals ++ [zAppTel (T.ctorVal tag ci indLvlVals) (pvals ++ fields.map (semTm T val ρ))]) := by
        simp only [canCtor, semTmAppList, List.map_append, List.map_cons, List.map_nil, zAppTel_append]; rfl
      have hRhsEq : semTm T val ρ (iotaRhs tag ci d c recLvls params motive minors fields) =
          zAppTel (minorVals.getD ci zEmpty)
            (fields.map (semTm T val ρ) ++
             semBuildIhs T val₀
               (zAppTel (T.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals))
               pvals (fields.map (semTm T val ρ)) 0 c.fields) := by
        unfold iotaRhs
        rw [semTmAppList, List.map_append, hMinorCi]
        have hIhsEq := semBuildIhsEq T val ρ tag d indLvls
          (appList (.recTm tag recLvls) (params ++ [motive] ++ minors)) params fields hpLen
          0 c.fields (by simpa using hFieldsWf) (by simpa using hfLen.symm)
        rw [hIhsEq]
        have hPreEq : semTm T val ρ (appList (.recTm tag recLvls) (params ++ [motive] ++ minors)) =
            zAppTel (T.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals) := by
          simp only [semTmAppList, List.map_append, List.map_cons, List.map_nil]; rfl
        rw [hPreEq]
      rw [hLhsEq, hRhsEq, hRetIdxsEq]
      exact hIota
    | zero =>
      have hMotPos : 1 ≤ evalLevel val (recMotiveLvl d recLvls) := by
        cases hml : evalLevel val (recMotiveLvl d recLvls) with
        | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
        | zero =>
          exfalso
          apply hRetProp
          have hM0 : motiveVal ∈ semMotiveDom T indLvlVals 0 tag d pvals := hml ▸ hMotiveMem
          have h1 := zAppTel_mem (semIdxTel T indLvlVals d pvals) hM0 hIdxsValid
          have h2 := zApp_mem h1 (semTypedMem hCtorSem)
          have hEq : semTm T val ρ retTy = zApp (zAppTel motiveVal idxVals) (semTm T val ρ canCtor) := by
            simp only [retTy, semTmAppList, List.map_append, List.map_cons, List.map_nil, zAppTel_append]; rfl
          exact hEq ▸ h2
      have ⟨hOneCtor, hCi0, hFamProp, hPlainProp, hRecEmptyDesc, hIotaProp⟩ :=
        hM.indIotaPropLarge val tag ci recLvls d c hd hc hrecLen hRecOk hResLvl hMotPos
          pvals motiveVal minorVals idxVals (semTm T val ρ canCtor)
          hPvalsValid hMotiveMem hMinorsValid hIdxsValid (semTypedMem hCtorSem)
      have hLhsEq : semTm T val ρ
          (appList (.recTm tag recLvls) (params ++ [motive] ++ minors ++ canIdxs ++ [canCtor])) =
          zAppTel (zAppTel (T.recVal tag recLvlVals) (pvals ++ [motiveVal] ++ minorVals))
            (idxVals ++ [semTm T val ρ canCtor]) := by
        simp only [semTmAppList, List.map_append, List.map_cons, List.map_nil, zAppTel_append]; rfl
      rw [hLhsEq, hIotaProp]
      have hMin0Mem : semTm T val ρ (getTmOrSort0 minors ci) ∈
          zMinorType (T.indFam tag indLvlVals pvals) (semMotiveFn d.indices.length motiveVal)
            (fun allArgs => zAppTel (T.ctorVal tag 0 indLvlVals) (pvals ++ allArgs))
            (ctorDescToShape T indLvlVals pvals c) := by
        rw [hMinorCi, hCi0]
        rw [hOneCtor] at hMinorsValid
        exact validTelSingletonHead hMinorsValid
      have hRecEmptyShape : ∀ (k : Nat) (bs : List (List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}))
          (tgt : List ZFCSet.{5} → List ZFCSet.{5} → ZFCSet.{5}),
          uGetOpt (ctorDescToShape T indLvlVals pvals c).fields k = some (FieldShape.recField bs tgt) →
          bs ≠ [] ∧ ¬ ∃ bvals, ValidTel (bs.map (fun B xs =>
            B (List.replicate (countPlainFields (uTake k (ctorDescToShape T indLvlVals pvals c).fields)) zStar) xs)) bvals := by
        intro k bs tgt hget
        obtain ⟨f, hf, hfeq⟩ := descFieldsToShapesGetOpt T val₀ pvals [] c.fields k (FieldShape.recField bs tgt) hget
        cases f with
        | plain _ _ => cases hfeq
        | recField binders retIndices =>
          cases hfeq
          obtain ⟨hbNe, hNoB⟩ := hRecEmptyDesc k binders retIndices hf
          refine ⟨by intro h; exact hbNe (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h)), ?_⟩
          dsimp only [ctorDescToShape]
          rw [countPlainFieldsTakeDesc T val₀ pvals [] c.fields k, List.nil_append, List.map_map]
          exact hNoB
      let ihTms := buildIhs indLvls (appList (.recTm tag recLvls) (params ++ [motive] ++ minors)) params fields 0 c.fields
      have hCollapse := zAppTelMinorSubsingletonEq hFamProp
        (ctorDescToShape T indLvlVals pvals c).fields hPlainProp hRecEmptyShape
        (fun pv all => semMotiveFn d.indices.length motiveVal
          ((ctorDescToShape T indLvlVals pvals c).retIdx pv)
          (zAppTel (T.ctorVal tag 0 indLvlVals) (pvals ++ all)))
        (getTmOrSort0 minors ci) fields ihTms (semTm T val ρ retTy)
        (by rw [ctorDescToShape, descFieldsToShapesLen]; exact hfLen)
        (by rw [ctorDescToShape, countRecFieldsDescEq]; exact buildIhsLen _ _ _ _ 0 c.fields)
        hMin0Mem ihR hRetProp
      rw [ctorDescToShape, descFieldsToShapesLen, countRecFieldsDescEq, hMinorCi, hCi0] at hCollapse
      rw [← hCollapse]
      unfold iotaRhs
      rw [semTmAppList, hMinorCi, hCi0]

-- Simultaneous typed semantic soundness & typed conversion soundness over any `SemModelOk`.
mutual
  theorem semSoundTy {env : DescIndEnv} {sig : DSig} {T : SemTables}
      (hM : SemModelOk T env sig) {val : Nat → Nat} {Γ : List DCtxEntry} {t ty : DTm} :
      DHasTypeVal val 5 env sig WallMask.li Γ t ty →
      ∀ ρ, SemCtxSat T val Γ ρ → SemTyped env T val ρ t (semTm T val ρ ty)
    | .var hk, ρ, hsat => semCtxSatLookupTy hsat hk
    | .sort l hle, _, _ => zUmemSuccOfSuccLe5 hle
    | .const id ls ty hty hlen hw hok, ρ, _ => by
      have hwl : sig.wallOf id = WallMask.li := wallLeAntisymm hw (wallLeLi _)
      have hmem := hM.constMem val id ls ty hty hlen hwl hok
      have hcl : isClosedAt 0 (instUnivTm (levelAt ls) ty) = true :=
        instUnivClosed (levelAt ls) 0 ty (hM.constClosedTy id ty hty hwl)
      have hEq := semTmClosed0 T val (instUnivTm (levelAt ls) ty) ρ hcl
      simpa [semTm] using hEq.symm ▸ hmem
    | .ind tag lvls d hd hlen hok, ρ, _ => by
      have hmem := hM.indMem val tag lvls d hd hlen hok
      have hcl : isClosedAt 0 (indArity d lvls) = true := indArityClosed (hM.indWf tag d hd) lvls
      have hEq := semTmClosed0 T val (indArity d lvls) ρ hcl
      simpa [semTm] using hEq.symm ▸ hmem
    | @DHasTypeVal.pi _ _ _ _ _ _ A B l₁ l₂ hA hB _ _, ρ, hsat => by
      have ihA := semTypedMem (semSoundTy hM hA ρ hsat)
      have ihB : ∀ a, a ∈ semTm T val ρ A → semTm T val (a :: ρ) B ∈ zU (evalLevel val l₂) :=
        fun a ha => semTypedMem (semSoundTy hM hB (a :: ρ) ⟨ha, hsat⟩)
      exact zPiMemZUMeta ihA ihB
    | @DHasTypeVal.lam _ _ _ _ _ _ A body B _ _ hb, ρ, hsat =>
      zLam_mem_zPi (fun a ha => semTypedMem (semSoundTy hM hb (a :: ρ) ⟨ha, hsat⟩))
    | @DHasTypeVal.app _ _ _ _ _ _ fn arg A B hf ha, ρ, hsat => by
      have ihf := semSoundTy hM hf ρ hsat
      have iha := semSoundTy hM ha ρ hsat
      have hmem : zApp (semTm T val ρ fn) (semTm T val ρ arg) ∈ semTm T val ρ (substTop arg B) := by
        rw [semTmSubstTop]
        exact zApp_mem (semTypedMem ihf) (semTypedMem iha)
      exact ⟨hmem, semTm T val ρ A, fun a => semTm T val (a :: ρ) B, ihf, iha, (semTmSubstTop T val ρ arg B).symm⟩
    | @DHasTypeVal.letBind _ _ _ _ _ _ _ valTm _ _ _ _ hv hb, ρ, hsat => by
      have ihv := semTypedMem (semSoundTy hM hv ρ hsat)
      have ihb := semTypedMem (semSoundTy hM hb (semTm T val ρ valTm :: ρ) ⟨ihv, rfl, hsat⟩)
      rw [semTmSubstTop]
      exact ihb
    | .fix hyun _ _, _, _ => Bool.noConfusion hyun
    | .ctor tag ci lvls d c hd hc hlen hok, ρ, _ => by
      have hmem := hM.ctorMem val tag ci lvls d c hd hc hlen hok
      have hcl : isClosedAt 0 (ctorType tag d c lvls) = true :=
        ctorTypeClosed (hM.indWf tag d hd) hc lvls
      have hEq := semTmClosed0 T val (ctorType tag d c lvls) ρ hcl
      refine ⟨by simpa [semTm] using hEq.symm ▸ hmem, fun d' c' hd' hc' _ => ?_⟩
      rw [hd] at hd'; cases Option.some.inj hd'
      rw [hc] at hc'; cases Option.some.inj hc'
      rfl
    | .recTm tag recLvls d hd hlen hok, ρ, _ => by
      have hmem := hM.recMem val tag recLvls d hd hlen hok
      have hcl : isClosedAt 0 (recType tag d recLvls) = true :=
        recTypeClosed (hM.indWf tag d hd) recLvls
      have hEq := semTmClosed0 T val (recType tag d recLvls) ρ hcl
      refine ⟨by simpa [semTm] using hEq.symm ▸ hmem, fun d' hd' _ => ?_⟩
      rw [hd] at hd'; cases Option.some.inj hd'
      rfl
    | .conv ht _ hEq, ρ, hsat => by
      have iht := semSoundTy hM ht ρ hsat
      have ihEq := (semSoundEq hM hEq ρ hsat).1
      rw [← ihEq]
      exact iht

  theorem semSoundEq {env : DescIndEnv} {sig : DSig} {T : SemTables}
      (hM : SemModelOk T env sig) {val : Nat → Nat} {Γ : List DCtxEntry} {t u ty : DTm} :
      DEqTmVal val 5 env sig WallMask.li Γ t u ty →
      ∀ ρ, SemCtxSat T val Γ ρ →
        semTm T val ρ t = semTm T val ρ u ∧ semTm T val ρ t ∈ semTm T val ρ ty
    | .refl ht, ρ, hsat => ⟨rfl, semTypedMem (semSoundTy hM ht ρ hsat)⟩
    | .symm h, ρ, hsat =>
      let ih := semSoundEq hM h ρ hsat
      ⟨ih.1.symm, ih.1 ▸ ih.2⟩
    | .trans h1 h2, ρ, hsat =>
      let ih1 := semSoundEq hM h1 ρ hsat
      let ih2 := semSoundEq hM h2 ρ hsat
      ⟨ih1.1.trans ih2.1, ih1.2⟩
    | .conv h _ hEq, ρ, hsat =>
      let ih := semSoundEq hM h ρ hsat
      let ihEq := (semSoundEq hM hEq ρ hsat).1
      ⟨ih.1, ihEq ▸ ih.2⟩
    | @DEqTmVal.beta _ _ _ _ _ _ A body arg B _ _ hb ha, ρ, hsat => by
      have iha := semTypedMem (semSoundTy hM ha ρ hsat)
      have ihb := semTypedMem (semSoundTy hM hb (semTm T val ρ arg :: ρ) ⟨iha, hsat⟩)
      have hEq : semTm T val ρ (.app (.lam A body) arg) = semTm T val ρ (substTop arg body) := by
        rw [semTmSubstTop]; exact zBeta iha
      refine ⟨hEq, ?_⟩
      rw [hEq, semTmSubstTop, semTmSubstTop]
      exact ihb
    | @DEqTmVal.zeta _ _ _ _ _ _ _ valTm body B _ _ hv hb, ρ, hsat => by
      have ihv := semTypedMem (semSoundTy hM hv ρ hsat)
      have ihb := semTypedMem (semSoundTy hM hb (semTm T val ρ valTm :: ρ) ⟨ihv, rfl, hsat⟩)
      refine ⟨(semTmSubstTop T val ρ valTm body).symm, ?_⟩
      rw [semTmSubstTop]
      exact ihb
    | .deltaLocal hk hv, ρ, hsat =>
      ⟨semCtxSatLookupVal hsat hv, semCtxSatLookupTy hsat hk⟩
    | .deltaConst id ls ty body hty hu hlen hw hok, ρ, _ => by
      have hwl : sig.wallOf id = WallMask.li := wallLeAntisymm hw (wallLeLi _)
      have hdef : sig.defOf id = some body := by
        unfold DSig.unfoldOf at hu
        cases hh : sig.isHidden id with
        | true => rw [hh] at hu; cases hu
        | false => rw [hh] at hu; exact hu
      have hEq := hM.constDefEq val id ls ty body hty hdef hlen hwl hok
      have hclB : isClosedAt 0 (instUnivTm (levelAt ls) body) = true :=
        instUnivClosed (levelAt ls) 0 body (hM.constClosedDef id body hdef hwl)
      have hclT : isClosedAt 0 (instUnivTm (levelAt ls) ty) = true :=
        instUnivClosed (levelAt ls) 0 ty (hM.constClosedTy id ty hty hwl)
      have hclEqB := semTmClosed0 T val (instUnivTm (levelAt ls) body) ρ hclB
      have hclEqT := semTmClosed0 T val (instUnivTm (levelAt ls) ty) ρ hclT
      have hmem := hM.constMem val id ls ty hty hlen hwl hok
      exact ⟨hEq.trans hclEqB.symm, by simpa [semTm] using hclEqT.symm ▸ hmem⟩
    | .iota tag ci d c recLvls params motive minors fields hd hc hrecLen hpLen hmLen hfLen hRecOk hL hR, ρ, hsat =>
      let ihL := semSoundTy hM hL ρ hsat
      let ihR := semSoundTy hM hR ρ hsat
      ⟨semIotaEq hM tag ci d c recLvls params motive minors fields hd hc hrecLen hpLen hmLen hfLen hRecOk ihL ihR,
       semTypedMem ihL⟩
    | @DEqTmVal.eta _ _ _ _ _ _ f A B _ _ hf, ρ, hsat => by
      have ihf := semTypedMem (semSoundTy hM hf ρ hsat)
      have hEq : semTm T val ρ (.lam A (.app (shift 1 0 f) (.var 0))) = semTm T val ρ f := by
        change zLam (semTm T val ρ A) (fun a => zApp (semTm T val (a :: ρ) (shift 1 0 f)) a) = semTm T val ρ f
        exact (zLam_congr (fun a _ => by rw [semTmShift1])).trans (zEta ihf)
      exact ⟨hEq, hEq.symm ▸ ihf⟩
    | .sortLvl hl hle, _, _ => ⟨congrArg zU (hl val), zUmemSuccOfSuccLe5 hle⟩
    | @DEqTmVal.constLvl _ _ _ _ _ _ id ls₁ ls₂ ty hty hlen hl hw hok, ρ, _ => by
      have hwl : sig.wallOf id = WallMask.li := wallLeAntisymm hw (wallLeLi _)
      have hmem := hM.constMem val id ls₁ ty hty hlen hwl hok
      have hcl := instUnivClosed (levelAt ls₁) 0 ty (hM.constClosedTy id ty hty hwl)
      have hEq := semTmClosed0 T val (instUnivTm (levelAt ls₁) ty) ρ hcl
      exact ⟨congrArg (T.constVal id) (evalLevelListEq hl val), by simpa [semTm] using hEq.symm ▸ hmem⟩
    | @DEqTmVal.indLvl _ _ _ _ _ _ tag lvls₁ lvls₂ d hd hlen hl hok, ρ, _ => by
      have hmem := hM.indMem val tag lvls₁ d hd hlen hok
      have hcl := indArityClosed (hM.indWf tag d hd) lvls₁
      have hEq := semTmClosed0 T val (indArity d lvls₁) ρ hcl
      exact ⟨congrArg (T.indVal tag) (evalLevelListEq hl val), by simpa [semTm] using hEq.symm ▸ hmem⟩
    | @DEqTmVal.ctorLvl _ _ _ _ _ _ tag ci lvls₁ lvls₂ d c hd hc hlen hl hok, ρ, _ => by
      have hmem := hM.ctorMem val tag ci lvls₁ d c hd hc hlen hok
      have hcl := ctorTypeClosed (hM.indWf tag d hd) hc lvls₁
      have hEq := semTmClosed0 T val (ctorType tag d c lvls₁) ρ hcl
      exact ⟨congrArg (T.ctorVal tag ci) (evalLevelListEq hl val), by simpa [semTm] using hEq.symm ▸ hmem⟩
    | @DEqTmVal.recLvl _ _ _ _ _ _ tag recLvls₁ recLvls₂ d hd hlen hl hok, ρ, _ => by
      have hmem := hM.recMem val tag recLvls₁ d hd hlen hok
      have hcl := recTypeClosed (hM.indWf tag d hd) recLvls₁
      have hEq := semTmClosed0 T val (recType tag d recLvls₁) ρ hcl
      exact ⟨congrArg (T.recVal tag) (evalLevelListEq hl val), by simpa [semTm] using hEq.symm ▸ hmem⟩
    | @DEqTmVal.piCong _ _ _ _ _ _ A₁ A₂ B₁ B₂ l₁ l₂ hA hB _ _, ρ, hsat => by
      have ihA := semSoundEq hM hA ρ hsat
      have hEq : semTm T val ρ (.pi A₁ B₁) = semTm T val ρ (.pi A₂ B₂) := by
        change zPi (semTm T val ρ A₁) _ = zPi (semTm T val ρ A₂) _
        rw [← ihA.1]
        exact zPi_congr (fun a ha => (semSoundEq hM hB (a :: ρ) ⟨ha, hsat⟩).1)
      have hMem : semTm T val ρ (.pi A₁ B₁) ∈ semTm T val ρ (.sort (.imax l₁ l₂)) :=
        zPiMemZUMeta ihA.2 (fun a ha => (semSoundEq hM hB (a :: ρ) ⟨ha, hsat⟩).2)
      exact ⟨hEq, hMem⟩
    | @DEqTmVal.lamCong _ _ _ _ _ _ A₁ A₂ b₁ b₂ B _ _ hA hb, ρ, hsat => by
      have ihA := semSoundEq hM hA ρ hsat
      have hEq : semTm T val ρ (.lam A₁ b₁) = semTm T val ρ (.lam A₂ b₂) := by
        change zLam (semTm T val ρ A₁) _ = zLam (semTm T val ρ A₂) _
        rw [← ihA.1]
        exact zLam_congr (fun a ha => (semSoundEq hM hb (a :: ρ) ⟨ha, hsat⟩).1)
      have hMem : semTm T val ρ (.lam A₁ b₁) ∈ semTm T val ρ (.pi A₁ B) :=
        zLam_mem_zPi (fun a ha => (semSoundEq hM hb (a :: ρ) ⟨ha, hsat⟩).2)
      exact ⟨hEq, hMem⟩
    | @DEqTmVal.appCong _ _ _ _ _ _ f₁ f₂ a₁ a₂ A B hf ha, ρ, hsat => by
      have ihf := semSoundEq hM hf ρ hsat
      have iha := semSoundEq hM ha ρ hsat
      have hEq : semTm T val ρ (.app f₁ a₁) = semTm T val ρ (.app f₂ a₂) := by
        change zApp (semTm T val ρ f₁) (semTm T val ρ a₁) = zApp (semTm T val ρ f₂) (semTm T val ρ a₂)
        rw [ihf.1, iha.1]
      have hMem : semTm T val ρ (.app f₁ a₁) ∈ semTm T val ρ (substTop a₁ B) := by
        rw [semTmSubstTop]
        exact zApp_mem ihf.2 iha.2
      exact ⟨hEq, hMem⟩
    | @DEqTmVal.letCong _ _ _ _ _ _ ty₁ ty₂ v₁ v₂ b₁ b₂ B _ _ _ hv hb, ρ, hsat => by
      have ihv := semSoundEq hM hv ρ hsat
      have ihb := semSoundEq hM hb (semTm T val ρ v₁ :: ρ) ⟨ihv.2, rfl, hsat⟩
      have hEq : semTm T val ρ (.letBind ty₁ v₁ b₁) = semTm T val ρ (.letBind ty₂ v₂ b₂) := by
        change semTm T val (semTm T val ρ v₁ :: ρ) b₁ = semTm T val (semTm T val ρ v₂ :: ρ) b₂
        rw [← ihv.1]
        exact ihb.1
      have hMem : semTm T val ρ (.letBind ty₁ v₁ b₁) ∈ semTm T val ρ (substTop v₁ B) := by
        rw [semTmSubstTop]
        exact ihb.2
      exact ⟨hEq, hMem⟩
    | .fixCong hyun _ _ _, _, _ => Bool.noConfusion hyun
end

end Dao.Analysis.Logic.XingConsistency.Soundness
