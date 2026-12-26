import Dao.Analysis.Logic.XingConsistency.CheckerBound

/-!
# Direct Unmodified Fuel Checker Consistency under Small-Level Environments

**Main theorem.** `xingCheckerConsistent`: Unmodified `XingDescCheck.dCheckFuel` rejects every bounded-level closed term (`tmLevelsLe 1 t = true`) at `descFalse` for all fuel budgets under `PureLiEnvWf 3`, `PureLiSigWf 3`, and `SmallEnvSig1`.

Establishes Theorem 2b (`xingCheckerConsistent`) directly on unmodified `XingDescCheck.dCheckFuel` with explicit `SmallEnvSig1` level bounds.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Analysis.Logic.XingConsistency.CheckerDirect

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel instLevel levelAt LevelEq LevelListEq
  levelLeq levelIsAlwaysZero levelNeverZero
  instLevelId instLevelComp instLevelEval instLevelZeroPreserved levelAtMap
  levelEqRefl levelEqSymm levelEqTrans levelEqSucc levelEqMax levelEqImax
  levelListEqRefl levelListEqSymm levelListEqTrans levelListEqLen levelListEqAt levelListEqMap
  WallMask wallJoin wallLe wallLeBool wallLeBoolSound
  wallLeRefl wallLeTrans wallLeAntisymm wallLeLi wallLeJoinLeft wallLeJoinRight
  wallJoinLub wallJoinMono wallJoinComm wallJoinAssoc wallJoinLiLeft wallJoinLiRight
  natBlt natEqBool natCmp NatCmp natMax imaxNat
)
open Dao.Core.WenSemantics.XingDesc
open Dao.Core.WenSemantics.XingDescTyping
open Dao.Core.WenSemantics.XingDescCheck
open Dao.Analysis.Logic.AczelUniverse

attribute [local instance] Classical.propDecidable

universe u v w

open Dao.Analysis.Logic.XingConsistency.Semantics
open Dao.Analysis.Logic.XingConsistency.Soundness
open Dao.Analysis.Logic.XingConsistency.StratifiedModel
open Dao.Analysis.Logic.XingConsistency.CheckerBound

/-! ### 7.2 Direct Unmodified `XingDescCheck.dCheckFuel` Consistency (`SmallEnvSig1`, Theorem 2b) -/

/-- Every explicit `.sort` level and level-list argument occurring syntactically in `t` evaluates
    to `≤ k` at valuation `0`. -/
def tmLevelsLe (k : Nat) : DTm → Bool
  | .var _ => true
  | .sort l => natBle (evalLevelZero l) k
  | .const _ ls => levelsLeZeroBool k ls
  | .ind _ ls => levelsLeZeroBool k ls
  | .pi A B => tmLevelsLe k A && tmLevelsLe k B
  | .lam A b => tmLevelsLe k A && tmLevelsLe k b
  | .app f a => tmLevelsLe k f && tmLevelsLe k a
  | .letBind ty v b => tmLevelsLe k ty && tmLevelsLe k v && tmLevelsLe k b
  | .fix ty b => tmLevelsLe k ty && tmLevelsLe k b
  | .ctor _ _ ls => levelsLeZeroBool k ls
  | .recTm _ ls => levelsLeZeroBool k ls

/-- Bounded-type predicate: a type whose outer `.sort` codomain is `≤ 2` and whose domains and
    embedded terms stay `≤ 1` (so its sort stays `≤ 3`). -/
def tyLvlsLe2 : DTm → Bool
  | .sort l => natBle (evalLevelZero l) 2
  | .pi A B => tmLevelsLe 1 A && tyLvlsLe2 B
  | t => tmLevelsLe 1 t

/-- Context-level invariant for unmodified `XingDescCheck.dCheckFuel`. -/
def CtxLvlsOk : List DCtxEntry → Prop
  | [] => True
  | .bind A :: Γ => tyLvlsLe2 A = true ∧ CtxLvlsOk Γ
  | .defn ty v :: Γ => tyLvlsLe2 ty = true ∧ tmLevelsLe 1 v = true ∧ CtxLvlsOk Γ

/-- Level-1 boundedness of an inductive environment and global signature: every level-`≤ 1`
    instantiation (evaluating free universe params at `0`) stays within `Sort 0..3` and produces
    `tyLvlsLe2` types and `tmLevelsLe 1` unfolded bodies / constructor index terms.
    Used as an *additional* premise alongside `PureLiEnvWf 3` and `PureLiSigWf 3` in
    `xingCheckerConsistent` (it does not replace `DescSigWf.noAxiomLi`). Note that requiring
    `tyLvlsLe2 (indArity d lvls) = true` at level `1` excludes `Type u`-parameterized inductives
    (`List`, `Prod`, `Sum`, `Sigma`, `Trace`, `LTrace`, `OrderedScale` — 7 of the 15 flagship
    `wenCoreDescEnv` inductives), so `SmallEnvSig1 wenCoreDescEnv sig` is false for any `sig`. -/
structure SmallEnvSig1 (env : DescIndEnv) (sig : DSig) : Prop where
  indInst : ∀ tag d lvls, env tag = some d → lvls.length = d.univParams →
    levelsLeZeroBool 1 lvls = true →
    IndInstLevelsOk (fun _ => 0) 3 d lvls ∧
    tyLvlsLe2 (indArity d lvls) = true ∧
    (∀ c, c ∈ d.ctors → tyLvlsLe2 (ctorType tag d c lvls) = true ∧
      (∀ t, t ∈ instUnivList (levelAt lvls) c.retIndices → tmLevelsLe 1 t = true) ∧
      (∀ bs ri, (.recField bs ri) ∈ c.fields →
        (∀ b, b ∈ instUnivList (levelAt lvls) (bs.map Prod.fst) → tmLevelsLe 1 b = true) ∧
        (∀ r, r ∈ instUnivList (levelAt lvls) ri → tmLevelsLe 1 r = true)))
  recInst : ∀ tag d recLvls, env tag = some d → recLvls.length = recLevelArity d →
    levelsLeZeroBool 1 recLvls = true →
    RecInstLevelsOk (fun _ => 0) 3 d recLvls ∧
    tyLvlsLe2 (recType tag d recLvls) = true
  constInst : ∀ id ls, ls.length = sig.arity id → levelsLeZeroBool 1 ls = true →
    ConstInstLevelsOk (fun _ => 0) 3 sig id ls ∧
    (∀ ty, sig.tyOf id = some ty → tyLvlsLe2 (instUnivTm (levelAt ls) ty) = true) ∧
    (∀ body, sig.defOf id = some body → tmLevelsLe 1 (instUnivTm (levelAt ls) body) = true)

private theorem tmLevelsLe1ToTy2 : ∀ {t : DTm}, tmLevelsLe 1 t = true → tyLvlsLe2 t = true
  | .sort _, h => natBleOfLe (Nat.le_trans (natBleTrue h) (by omega))
  | .pi _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro h1 (tmLevelsLe1ToTy2 h2)
  | .var _, h => h
  | .const _ _, h => h
  | .ind _ _, h => h
  | .lam _ _, h => h
  | .app _ _, h => h
  | .letBind _ _ _, h => h
  | .fix _ _, h => h
  | .ctor _ _ _, h => h
  | .recTm _ _, h => h

private theorem tmLevelsLeShift {k : Nat} :
    ∀ {t : DTm} (d c : Nat), tmLevelsLe k t = true → tmLevelsLe k (shift d c t) = true
  | .var _, _, _, _ => by unfold shift; split <;> rfl
  | .sort _, _, _, h => h
  | .const _ _, _, _, h => h
  | .ind _ _, _, _, h => h
  | .pi _ _, d, c, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeShift d c h1) (tmLevelsLeShift d (c + 1) h2)
  | .lam _ _, d, c, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeShift d c h1) (tmLevelsLeShift d (c + 1) h2)
  | .app _ _, d, c, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeShift d c h1) (tmLevelsLeShift d c h2)
  | .letBind _ _ _, d, c, h =>
      let ⟨h12, h3⟩ := boolAndTrue h
      let ⟨h1, h2⟩ := boolAndTrue h12
      boolAndIntro (boolAndIntro (tmLevelsLeShift d c h1) (tmLevelsLeShift d c h2)) (tmLevelsLeShift d (c + 1) h3)
  | .fix _ _, d, c, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeShift d c h1) (tmLevelsLeShift d (c + 1) h2)
  | .ctor _ _ _, _, _, h => h
  | .recTm _ _, _, _, h => h

private theorem tyLvlsLe2Shift :
    ∀ {t : DTm} (d c : Nat), tyLvlsLe2 t = true → tyLvlsLe2 (shift d c t) = true
  | .sort _, _, _, h => h
  | .pi _ _, d, c, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeShift d c h1) (tyLvlsLe2Shift d (c + 1) h2)
  | .var _, _, _, _ => by unfold shift; split <;> rfl
  | .const _ _, _, _, h => h
  | .ind _ _, _, _, h => h
  | .lam _ _, d, c, h => tmLevelsLeShift d c h
  | .app _ _, d, c, h => tmLevelsLeShift d c h
  | .letBind _ _ _, d, c, h => tmLevelsLeShift d c h
  | .fix _ _, d, c, h => tmLevelsLeShift d c h
  | .ctor _ _ _, _, _, h => h
  | .recTm _ _, _, _, h => h

private theorem tmLevelsLeSubst {k : Nat} :
    ∀ {t s : DTm} (j : Nat), tmLevelsLe k s = true → tmLevelsLe k t = true →
      tmLevelsLe k (substAt j s t) = true
  | .var n, s, j, hs, _ => by
      unfold substAt
      cases natCmp n j
      · rfl
      · exact hs
      · rfl
  | .sort _, _, _, _, h => h
  | .const _ _, _, _, _, h => h
  | .ind _ _, _, _, _, h => h
  | .pi _ _, _, j, hs, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeSubst j hs h1) (tmLevelsLeSubst (j + 1) (tmLevelsLeShift 1 0 hs) h2)
  | .lam _ _, _, j, hs, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeSubst j hs h1) (tmLevelsLeSubst (j + 1) (tmLevelsLeShift 1 0 hs) h2)
  | .app _ _, _, j, hs, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeSubst j hs h1) (tmLevelsLeSubst j hs h2)
  | .letBind _ _ _, _, j, hs, h =>
      let ⟨h12, h3⟩ := boolAndTrue h
      let ⟨h1, h2⟩ := boolAndTrue h12
      boolAndIntro (boolAndIntro (tmLevelsLeSubst j hs h1) (tmLevelsLeSubst j hs h2))
        (tmLevelsLeSubst (j + 1) (tmLevelsLeShift 1 0 hs) h3)
  | .fix _ _, _, j, hs, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeSubst j hs h1) (tmLevelsLeSubst (j + 1) (tmLevelsLeShift 1 0 hs) h2)
  | .ctor _ _ _, _, _, _, h => h
  | .recTm _ _, _, _, _, h => h

private theorem tyLvlsLe2Subst :
    ∀ {t s : DTm} (j : Nat), tmLevelsLe 1 s = true → tyLvlsLe2 t = true →
      tyLvlsLe2 (substAt j s t) = true
  | .sort _, _, _, _, h => h
  | .pi _ _, _, j, hs, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      boolAndIntro (tmLevelsLeSubst j hs h1) (tyLvlsLe2Subst (j + 1) (tmLevelsLeShift 1 0 hs) h2)
  | .var _, _, j, hs, h => tmLevelsLe1ToTy2 (tmLevelsLeSubst j hs h)
  | .const _ _, _, _, _, h => h
  | .ind _ _, _, _, _, h => h
  | .lam _ _, _, j, hs, h => tmLevelsLe1ToTy2 (tmLevelsLeSubst j hs h)
  | .app _ _, _, j, hs, h => tmLevelsLe1ToTy2 (tmLevelsLeSubst j hs h)
  | .letBind _ _ _, _, j, hs, h => tmLevelsLe1ToTy2 (tmLevelsLeSubst j hs h)
  | .fix _ _, _, j, hs, h => tmLevelsLe1ToTy2 (tmLevelsLeSubst j hs h)
  | .ctor _ _ _, _, _, _, h => h
  | .recTm _ _, _, _, _, h => h

private theorem tmLevelsLeSubstArgs {k : Nat} :
    ∀ (args : List DTm) (j : Nat) {t : DTm},
      (∀ a, a ∈ args → tmLevelsLe k a = true) → tmLevelsLe k t = true →
      tmLevelsLe k (substArgs j args t) = true
  | [], _, _, _, ht => ht
  | a :: rest, j, _, ha, ht =>
      tmLevelsLeSubstArgs rest j (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (tmLevelsLeSubst (j + rest.length) (tmLevelsLeShift (j + rest.length) 0 (ha a List.mem_cons_self)) ht)

private theorem tmLevelsLeAppList {k : Nat} :
    ∀ {hd : DTm} {args : List DTm},
      tmLevelsLe k (appList hd args) = true ↔
      tmLevelsLe k hd = true ∧ ∀ a, a ∈ args → tmLevelsLe k a = true
  | _, [] => ⟨fun h => ⟨h, fun _ hm => nomatch hm⟩, fun h => h.1⟩
  | hd, a :: rest => by
    constructor
    · intro h
      have ⟨h1, hrest⟩ := (tmLevelsLeAppList (hd := .app hd a) (args := rest)).mp h
      have ⟨hhd, ha⟩ := boolAndTrue h1
      refine ⟨hhd, fun x hx => ?_⟩
      cases hx with
      | head => exact ha
      | tail _ hxr => exact hrest x hxr
    · intro ⟨hhd, hall⟩
      exact (tmLevelsLeAppList (hd := .app hd a) (args := rest)).mpr
        ⟨boolAndIntro hhd (hall a List.mem_cons_self), fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

private theorem tmLevelsLeMkLams {k : Nat} :
    ∀ {ts : List DTm} {b : DTm},
      (∀ t, t ∈ ts → tmLevelsLe k t = true) → tmLevelsLe k b = true →
      tmLevelsLe k (mkLams ts b) = true
  | [], _, _, hb => hb
  | t :: _, _, ht, hb =>
      boolAndIntro (ht t List.mem_cons_self)
        (tmLevelsLeMkLams (fun x hx => ht x (List.mem_cons_of_mem _ hx)) hb)

private theorem tmLevelsLeParamVars {k : Nat} :
    ∀ (n offset : Nat) (t : DTm), t ∈ paramVars n offset → tmLevelsLe k t = true
  | 0, _, _, hm => nomatch hm
  | n + 1, offset, _, hm => by
      cases hm with
      | head => rfl
      | tail _ hmr => exact tmLevelsLeParamVars n offset _ hmr

private theorem ctxLvlsOkLookupTy :
    ∀ {Γ : List DCtxEntry} {k : Nat} {T : DTm},
      CtxLvlsOk Γ → lookupTy Γ k = some T → tyLvlsLe2 T = true
  | [], _, _, _, h => nomatch h
  | .bind A :: _, 0, _, hΓ, h => by cases Option.some.inj h; exact tyLvlsLe2Shift 1 0 hΓ.1
  | .defn ty _ :: _, 0, _, hΓ, h => by cases Option.some.inj h; exact tyLvlsLe2Shift 1 0 hΓ.1
  | .bind _ :: Γ, n + 1, _, hΓ, h => by
      unfold lookupTy at h
      cases h0 : lookupTy Γ n with
      | none => rw [h0] at h; cases h
      | some T₀ => rw [h0] at h; cases Option.some.inj h; exact tyLvlsLe2Shift 1 0 (ctxLvlsOkLookupTy hΓ.2 h0)
  | .defn _ _ :: Γ, n + 1, _, hΓ, h => by
      unfold lookupTy at h
      cases h0 : lookupTy Γ n with
      | none => rw [h0] at h; cases h
      | some T₀ => rw [h0] at h; cases Option.some.inj h; exact tyLvlsLe2Shift 1 0 (ctxLvlsOkLookupTy hΓ.2.2 h0)

private theorem ctxLvlsOkLookupVal :
    ∀ {Γ : List DCtxEntry} {k : Nat} {v : DTm},
      CtxLvlsOk Γ → lookupVal Γ k = some v → tmLevelsLe 1 v = true
  | [], _, _, _, h => nomatch h
  | .bind _ :: _, 0, _, _, h => nomatch h
  | .defn _ v :: _, 0, _, hΓ, h => by cases Option.some.inj h; exact tmLevelsLeShift 1 0 hΓ.2.1
  | .bind _ :: Γ, n + 1, _, hΓ, h => by
      unfold lookupVal at h
      cases h0 : lookupVal Γ n with
      | none => rw [h0] at h; cases h
      | some v₀ => rw [h0] at h; cases Option.some.inj h; exact tmLevelsLeShift 1 0 (ctxLvlsOkLookupVal hΓ.2 h0)
  | .defn _ _ :: Γ, n + 1, _, hΓ, h => by
      unfold lookupVal at h
      cases h0 : lookupVal Γ n with
      | none => rw [h0] at h; cases h
      | some v₀ => rw [h0] at h; cases Option.some.inj h; exact tmLevelsLeShift 1 0 (ctxLvlsOkLookupVal hΓ.2.2 h0)

private theorem levelsLeZeroRecInd {d : IndDesc} {recLvls : List XingLevel}
    (h : levelsLeZeroBool 1 recLvls = true) :
    levelsLeZeroBool 1 (recIndLvls d recLvls) = true := by
  unfold recIndLvls
  cases d.largeElim with
  | false => exact h
  | true =>
    cases recLvls with
    | nil => rfl
    | cons _ _ => exact (boolAndTrue h).2

private theorem getTmOrSort0LevelsLe {k : Nat} :
    ∀ (xs : List DTm) (i : Nat), (∀ x, x ∈ xs → tmLevelsLe k x = true) →
      tmLevelsLe k (getTmOrSort0 xs i) = true
  | [], _, _ => rfl
  | x :: _, 0, hx => hx x List.mem_cons_self
  | _ :: xs, i + 1, hx => getTmOrSort0LevelsLe xs i (fun y hy => hx y (List.mem_cons_of_mem _ hy))

private theorem listTakeLevelsLe {k : Nat} :
    ∀ (n : Nat) (xs : List DTm), (∀ x, x ∈ xs → tmLevelsLe k x = true) →
      ∀ x, x ∈ listTake n xs → tmLevelsLe k x = true
  | 0, _, _, _, hm => nomatch hm
  | _ + 1, [], _, _, hm => nomatch hm
  | n + 1, x :: xs, hx, y, hm => by
      cases hm with
      | head => exact hx x List.mem_cons_self
      | tail _ hmr => exact listTakeLevelsLe n xs (fun z hz => hx z (List.mem_cons_of_mem _ hz)) y hmr

private theorem listDropDTmLevelsLe {k : Nat} :
    ∀ (n : Nat) (xs : List DTm), (∀ x, x ∈ xs → tmLevelsLe k x = true) →
      ∀ x, x ∈ listDropDTm n xs → tmLevelsLe k x = true
  | 0, _, hx, y, hm => hx y hm
  | _ + 1, [], _, _, hm => nomatch hm
  | n + 1, _ :: xs, hx, y, hm => listDropDTmLevelsLe n xs (fun z hz => hx z (List.mem_cons_of_mem _ hz)) y hm

private theorem buildIhsLevelsLe {lvls : List XingLevel} {recPrefixTm : DTm} {params fields : List DTm}
    (hRec : tmLevelsLe 1 recPrefixTm = true)
    (hParams : ∀ p, p ∈ params → tmLevelsLe 1 p = true)
    (hFields : ∀ f, f ∈ fields → tmLevelsLe 1 f = true) :
    ∀ (j : Nat) (fs : List DescField),
      (∀ bs ri, (.recField bs ri) ∈ fs →
        (∀ b, b ∈ instUnivList (levelAt lvls) (bs.map Prod.fst) → tmLevelsLe 1 b = true) ∧
        (∀ r, r ∈ instUnivList (levelAt lvls) ri → tmLevelsLe 1 r = true)) →
      ∀ t, t ∈ buildIhs lvls recPrefixTm params fields j fs → tmLevelsLe 1 t = true
  | _, [], _, _, hm => nomatch hm
  | j, .plain _ _ :: rest, hfs, t, hm =>
      buildIhsLevelsLe hRec hParams hFields (j + 1) rest
        (fun bs ri hmem => hfs bs ri (List.mem_cons_of_mem _ hmem)) t hm
  | j, .recField bs ri :: rest, hfs, t, hm => by
      unfold buildIhs at hm
      cases hm with
      | head =>
        have ⟨hBs, hRi⟩ := hfs bs ri List.mem_cons_self
        have hPref : ∀ a, a ∈ params ++ listTake j fields → tmLevelsLe 1 a = true := by
          intro a ha
          cases List.mem_append.mp ha with
          | inl hp => exact hParams a hp
          | inr hf => exact listTakeLevelsLe j fields hFields a hf
        have hSubTel : ∀ (c : Nat) (ts : List DTm),
            (∀ x, x ∈ ts → tmLevelsLe 1 x = true) →
            ∀ x, x ∈ substArgsTel c (params ++ listTake j fields) ts → tmLevelsLe 1 x = true := by
          intro c ts; induction ts generalizing c with
          | nil => intro _ _ h; cases h
          | cons y ys ihy =>
            intro hys x hx; cases hx with
            | head => exact tmLevelsLeSubstArgs (params ++ listTake j fields) c hPref (hys y List.mem_cons_self)
            | tail _ hxr => exact ihy (c + 1) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) x hxr
        unfold mkIhValue
        refine tmLevelsLeMkLams (hSubTel 0 _ hBs) ?_
        refine (tmLevelsLeAppList (k := 1)).mpr ⟨tmLevelsLeShift _ 0 hRec, fun a ha => ?_⟩
        cases List.mem_append.mp ha with
        | inl hr =>
          obtain ⟨r, hrMem, hrEq⟩ := List.mem_map.mp hr
          subst hrEq
          exact tmLevelsLeSubstArgs (params ++ listTake j fields) bs.length hPref (hRi r hrMem)
        | inr htail =>
          cases htail with
          | head =>
            exact (tmLevelsLeAppList (k := 1)).mpr
              ⟨tmLevelsLeShift _ 0 (getTmOrSort0LevelsLe fields j hFields),
               fun x hx => tmLevelsLeParamVars _ 0 x hx⟩
          | tail _ hm' => cases hm'
      | tail _ hmr =>
        exact buildIhsLevelsLe hRec hParams hFields (j + 1) rest
          (fun bs' ri' hmem => hfs bs' ri' (List.mem_cons_of_mem _ hmem)) t hmr

/-- Semantic soundness invariant directly on unmodified `XingDescCheck.dInferFuel`/`dSortOfFuel`/
    `dCheckFuel`/`dWhnfFuel`/`dConvFuel` for level-`≤ 1` terms over a `SmallEnvSig1` model. -/
private structure SemCheckDirectAt (T : SemTables) (env : DescIndEnv) (sig : DSig) (fuel : Nat) : Prop where
  inferSound : ∀ Γ t ty, DCtxWf env sig WallMask.li Γ → CtxLvlsOk Γ → tyLvlsLe2 t = true →
    dInferFuel env sig WallMask.li Γ fuel t = some ty →
    ((∃ l, ty = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3) ∨ tyLvlsLe2 ty = true) ∧
    (tmLevelsLe 1 t = true → tyLvlsLe2 ty = true) ∧
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → SemTyped env T (fun _ => 0) ρ t (semTm T (fun _ => 0) ρ ty)
  sortSound : ∀ Γ t l, DCtxWf env sig WallMask.li Γ → CtxLvlsOk Γ → tyLvlsLe2 t = true →
    dSortOfFuel env sig WallMask.li Γ fuel t = some l →
    evalLevel (fun _ => 0) l ≤ 3 ∧
    (tmLevelsLe 1 t = true → evalLevel (fun _ => 0) l ≤ 2) ∧
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ zU (evalLevel (fun _ => 0) l)
  checkSound : ∀ Γ t ty, DCtxWf env sig WallMask.li Γ → CtxLvlsOk Γ →
    tmLevelsLe 1 t = true → tyLvlsLe2 ty = true →
    dCheckFuel env sig WallMask.li Γ fuel t ty = true →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → SemTyped env T (fun _ => 0) ρ t (semTm T (fun _ => 0) ρ ty)
  whnfSound : ∀ Γ t ty t', DCtxWf env sig WallMask.li Γ → CtxLvlsOk Γ →
    tyLvlsLe2 t = true →
    ((∃ l, ty = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3) ∨ tyLvlsLe2 ty = true) →
    DHasType env sig WallMask.li Γ t ty →
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty) →
    dWhnfFuel env sig WallMask.li Γ fuel t ty = some t' →
    tyLvlsLe2 t' = true ∧
    (tmLevelsLe 1 t = true → tmLevelsLe 1 t' = true) ∧
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t = semTm T (fun _ => 0) ρ t'
  convSound : ∀ Γ a b ty, DCtxWf env sig WallMask.li Γ → CtxLvlsOk Γ →
    ((∃ l, ty = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3 ∧ tyLvlsLe2 a = true ∧ tyLvlsLe2 b = true) ∨
     (tyLvlsLe2 ty = true ∧ tmLevelsLe 1 a = true ∧ tmLevelsLe 1 b = true)) →
    DHasType env sig WallMask.li Γ a ty →
    DHasType env sig WallMask.li Γ b ty →
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a ∈ semTm T (fun _ => 0) ρ ty) →
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ b ∈ semTm T (fun _ => 0) ρ ty) →
    dConvFuel env sig WallMask.li Γ fuel a b ty = true →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a = semTm T (fun _ => 0) ρ b

private theorem semCheckDirectAtZero {T : SemTables} {env : DescIndEnv} {sig : DSig} :
    SemCheckDirectAt T env sig 0 where
  inferSound := fun _ _ _ _ _ _ h => nomatch h
  sortSound := fun _ _ _ _ _ _ h => nomatch h
  checkSound := fun _ _ _ _ _ _ _ h => Bool.noConfusion h
  whnfSound := fun _ _ _ _ _ _ ht _ _ _ h => by
    cases Option.some.inj h; exact ⟨ht, fun h1 => h1, fun _ _ => rfl⟩
  convSound := fun _ _ _ _ _ _ _ _ _ _ _ h => Bool.noConfusion h

private theorem dConvTypeDirectSound {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {fuel : Nat} (ih : SemCheckDirectAt T env sig fuel)
    {Γ : List DCtxEntry} (hΓ : DCtxWf env sig WallMask.li Γ) (hCtx : CtxLvlsOk Γ)
    {A B : DTm}
    (hA : (∃ l, A = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3) ∨ tyLvlsLe2 A = true)
    (hB : (∃ l, B = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3) ∨ tyLvlsLe2 B = true)
    (h : dConvType (dSortOfFuel env sig WallMask.li Γ fuel) (dConvFuel env sig WallMask.li Γ fuel) A B = true) :
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ A = semTm T (fun _ => 0) ρ B := by
  unfold dConvType at h
  cases heq : dTmEqBool A B with
  | true => rw [dTmEqBoolSound heq]; intro _ _; rfl
  | false =>
    rw [heq] at h; dsimp only at h
    have hFallback :
        ¬ (∃ l₁ l₂, A = .sort l₁ ∧ B = .sort l₂) →
        (match dSortOfFuel env sig WallMask.li Γ fuel A, dSortOfFuel env sig WallMask.li Γ fuel B with
         | some lA, some lB =>
           match levelEqDec lA lB with
           | true => dConvFuel env sig WallMask.li Γ fuel A B (.sort lB)
           | false => false
         | _, _ => false) = true →
        ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ A = semTm T (fun _ => 0) ρ B := by
      intro hNotBoth hf
      cases hsA : dSortOfFuel env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at hf; exact Bool.noConfusion hf
      | some lA =>
        cases hsB : dSortOfFuel env sig WallMask.li Γ fuel B with
        | none => rw [hsA, hsB] at hf; exact Bool.noConfusion hf
        | some lB =>
          rw [hsA, hsB] at hf; dsimp only at hf
          cases hl : levelEqDec lA lB with
          | false => rw [hl] at hf; exact Bool.noConfusion hf
          | true =>
            rw [hl] at hf; dsimp only at hf
            have hLvl := levelEqDecSound hl (fun _ => 0)
            have hSortLe : ∀ {X : DTm} {lX : XingLevel},
                ((∃ l, X = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3) ∨ tyLvlsLe2 X = true) →
                dSortOfFuel env sig WallMask.li Γ fuel X = some lX →
                (evalLevel (fun _ => 0) lX ≤ 3 → tyLvlsLe2 X = true) ∧
                (tyLvlsLe2 X = true → evalLevel (fun _ => 0) lX ≤ 3) := by
              intro X lX hX hsX
              cases hX with
              | inr h2 => exact ⟨fun _ => h2, fun _ => (ih.sortSound Γ X lX hΓ hCtx h2 hsX).1⟩
              | inl hS =>
                obtain ⟨l0, hEqX, _⟩ := hS; subst hEqX
                cases fuel with
                | zero => cases hsX
                | succ _ =>
                  cases Option.some.inj hsX
                  refine ⟨fun hle => natBleOfLe (by
                    have h0 : evalLevel (fun _ => 0) (.succ l0) ≤ 3 := hle
                    rw [evalLevelZeroEq]; exact Nat.le_of_succ_le_succ h0), fun h2 => ?_⟩
                  have h0 : evalLevel (fun _ => 0) l0 ≤ 2 := (evalLevelZeroEq l0) ▸ natBleTrue h2
                  exact Nat.succ_le_succ h0
            have hAtA := hSortLe hA hsA
            have hAtB := hSortLe hB hsB
            have hBothLe3 : evalLevel (fun _ => 0) lB ≤ 3 ∧ tyLvlsLe2 A = true ∧ tyLvlsLe2 B = true := by
              cases hA with
              | inr hA2 =>
                have hlA3 : evalLevel (fun _ => 0) lA ≤ 3 := hAtA.2 hA2
                have hlB3 : evalLevel (fun _ => 0) lB ≤ 3 := hLvl ▸ hlA3
                exact ⟨hlB3, hA2, hAtB.1 hlB3⟩
              | inl hAS =>
                cases hB with
                | inr hB2 =>
                  have hlB3 : evalLevel (fun _ => 0) lB ≤ 3 := hAtB.2 hB2
                  exact ⟨hlB3, hAtA.1 (hLvl.symm ▸ hlB3), hB2⟩
                | inl hBS =>
                  obtain ⟨l1, hEqA, _⟩ := hAS
                  obtain ⟨l2, hEqB, _⟩ := hBS
                  exact (hNotBoth ⟨l1, l2, hEqA, hEqB⟩).elim
            have hATy : DHasType env sig WallMask.li Γ A (.sort lB) :=
              .conv (dSortOfFuelSound he heT hs hsD hΓ hsA) (.sort lB)
                (.symm (.sortLvl (levelEqSymm (levelEqDecSound hl))))
            have hBTy : DHasType env sig WallMask.li Γ B (.sort lB) :=
              dSortOfFuelSound he heT hs hsD hΓ hsB
            exact ih.convSound Γ A B (.sort lB) hΓ hCtx (.inl ⟨lB, rfl, hBothLe3.1, hBothLe3.2.1, hBothLe3.2.2⟩)
              hATy hBTy
              (fun ρ hsat => by
                change semTm T (fun _ => 0) ρ A ∈ zU (evalLevel (fun _ => 0) lB)
                rw [← hLvl]
                exact (ih.sortSound Γ A lA hΓ hCtx hBothLe3.2.1 hsA).2.2 ρ hsat)
              (fun ρ hsat => (ih.sortSound Γ B lB hΓ hCtx hBothLe3.2.2 hsB).2.2 ρ hsat) hf
    cases A with
    | sort l₁ =>
      cases B with
      | sort l₂ => dsimp only at h; intro _ _; exact congrArg zU (levelEqDecSound h (fun _ => 0))
      | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
        exact hFallback (fun ⟨_, _, _, h2⟩ => nomatch h2) h
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
      exact hFallback (fun ⟨_, _, h1, _⟩ => nomatch h1) h

private theorem dWhnfToPiNotSort {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {fuel : Nat} {l : XingLevel} {dom cod : DTm}
    (h : dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) (.sort l) = some (dom, cod)) :
    False := by
  unfold dWhnfToPi at h
  dsimp only at h
  cases fuel with
  | zero => cases h
  | succ _ =>
    unfold dSortOfFuel at h
    dsimp only at h
    unfold dWhnfFuel at h
    cases h

private theorem dWhnfToPiDirectSound {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {fuel : Nat} (ih : SemCheckDirectAt T env sig fuel)
    {Γ : List DCtxEntry} (hΓ : DCtxWf env sig WallMask.li Γ) (hCtx : CtxLvlsOk Γ)
    {U dom cod : DTm} (hU : tyLvlsLe2 U = true)
    (hUTy : ∃ l, DHasType env sig WallMask.li Γ U (.sort l))
    (h : dWhnfToPi (dSortOfFuel env sig WallMask.li Γ fuel) (dWhnfFuel env sig WallMask.li Γ fuel) U = some (dom, cod)) :
    tmLevelsLe 1 dom = true ∧ tyLvlsLe2 cod = true ∧
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
      semTm T (fun _ => 0) ρ U = zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod)) ∧
    DTypeChain env sig WallMask.li Γ U (.pi dom cod) ∧
    (∃ l₁ l₂, DHasType env sig WallMask.li Γ dom (.sort l₁) ∧
      DHasType env sig WallMask.li (.bind dom :: Γ) cod (.sort l₂)) := by
  have hNonPi :
      (match dSortOfFuel env sig WallMask.li Γ fuel U with
       | none => none
       | some lT =>
         match dWhnfFuel env sig WallMask.li Γ fuel U (.sort lT) with
         | some (.pi d c) => some (d, c)
         | _ => none) = some (dom, cod) →
      tmLevelsLe 1 dom = true ∧ tyLvlsLe2 cod = true ∧
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ U = zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod)) ∧
      DTypeChain env sig WallMask.li Γ U (.pi dom cod) ∧
      (∃ l₁ l₂, DHasType env sig WallMask.li Γ dom (.sort l₁) ∧
        DHasType env sig WallMask.li (.bind dom :: Γ) cod (.sort l₂)) := by
    intro hnp
    cases hsU : dSortOfFuel env sig WallMask.li Γ fuel U with
    | none => rw [hsU] at hnp; cases hnp
    | some lT =>
      rw [hsU] at hnp; dsimp only at hnp
      cases hw : dWhnfFuel env sig WallMask.li Γ fuel U (.sort lT) with
      | none => rw [hw] at hnp; cases hnp
      | some wT =>
        rw [hw] at hnp
        cases wT with
        | pi d c =>
          cases Option.some.inj hnp
          have ⟨hlT3, _, hUSem⟩ := ih.sortSound Γ U lT hΓ hCtx hU hsU
          have hUD := dSortOfFuelSound he heT hs hsD hΓ hsU
          have ⟨hPi2, _, hEqSem⟩ := ih.whnfSound Γ U (.sort lT) (.pi dom cod) hΓ hCtx hU (.inl ⟨lT, rfl, hlT3⟩) hUD hUSem hw
          have ⟨hDom1, hCod2⟩ := boolAndTrue hPi2
          have ⟨hEqD, hPiD⟩ := dWhnfFuelSound he heT hs hsD hΓ hUD hw
          have ⟨l₁, l₂, hDomD, hCodD, _⟩ := dPiInv hPiD
          exact ⟨hDom1, hCod2, hEqSem, .step (.refl U) hPiD hEqD, l₁, l₂, hDomD, hCodD⟩
        | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases hnp
  cases U with
  | pi d c =>
    cases Option.some.inj h
    have ⟨hDom1, hCod2⟩ := boolAndTrue hU
    obtain ⟨_, hUD⟩ := hUTy
    have ⟨l₁, l₂, hDomD, hCodD, _⟩ := dPiInv hUD
    exact ⟨hDom1, hCod2, fun _ _ => rfl, .refl _, l₁, l₂, hDomD, hCodD⟩
  | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNonPi h

private theorem dConvTypeSoundLocal {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {convF : DTm → DTm → DTm → Bool}
    (hSort : ∀ X l, sortF X = some l → DHasType env sig w Γ X (.sort l))
    (hConv : ∀ a b U, DHasType env sig w Γ a U → DHasType env sig w Γ b U →
      convF a b U = true → DEqTm env sig w Γ a b U)
    {A B : DTm} (h : dConvType sortF convF A B = true) :
    DTypeChain env sig w Γ A B := by
  unfold dConvType at h
  cases heq : dTmEqBool A B with
  | true => rw [dTmEqBoolSound heq]; exact .refl B
  | false =>
    rw [heq] at h; dsimp only at h
    have hFallback :
        (match sortF A, sortF B with
         | some lA, some lB =>
           match levelEqDec lA lB with
           | true => convF A B (.sort lB)
           | false => false
         | _, _ => false) = true →
        DTypeChain env sig w Γ A B := by
      intro hf
      cases hsA : sortF A with
      | none => rw [hsA] at hf; exact Bool.noConfusion hf
      | some lA =>
        cases hsB : sortF B with
        | none => rw [hsA, hsB] at hf; exact Bool.noConfusion hf
        | some lB =>
          rw [hsA, hsB] at hf; dsimp only at hf
          cases hl : levelEqDec lA lB with
          | false => rw [hl] at hf; exact Bool.noConfusion hf
          | true =>
            rw [hl] at hf; dsimp only at hf
            have hA := hSort A lA hsA
            have hB := hSort B lB hsB
            have hLvl := levelEqDecSound hl
            have hA' : DHasType env sig w Γ A (.sort lB) :=
              .conv hA (.sort lB) (.symm (.sortLvl (levelEqSymm hLvl)))
            exact .step (.refl A) hB (hConv A B (.sort lB) hA' hB hf)
    cases A with
    | sort l₁ =>
      cases B with
      | sort l₂ =>
        dsimp only at h
        have hLvl := levelEqDecSound h
        have hS2 : DHasType env sig w Γ (.sort l₂) (.sort (.succ l₁)) :=
          .conv (.sort l₂) (.sort (.succ l₁)) (.symm (.sortLvl (levelEqSucc hLvl)))
        exact .step (.refl (.sort l₁)) hS2 (.sortLvl hLvl)
      | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h

private theorem dCheckConvSpineDirectSound {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {fuel : Nat} (ih : SemCheckDirectAt T env sig fuel)
    {Γ : List DCtxEntry} (hΓ : DCtxWf env sig WallMask.li Γ) (hCtx : CtxLvlsOk Γ) :
    ∀ {f₁ f₂ fTy : DTm} {sp₁ sp₂ : List DTm} {U : DTm},
      tyLvlsLe2 fTy = true →
      (∀ a, a ∈ sp₁ → tmLevelsLe 1 a = true) →
      (∀ a, a ∈ sp₂ → tmLevelsLe 1 a = true) →
      ((∃ l, U = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3) ∨ tyLvlsLe2 U = true) →
      (∃ l, DHasType env sig WallMask.li Γ fTy (.sort l)) →
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ f₁ = semTm T (fun _ => 0) ρ f₂ ∧
        semTm T (fun _ => 0) ρ f₁ ∈ semTm T (fun _ => 0) ρ fTy) →
      dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
        (dWhnfFuel env sig WallMask.li Γ fuel)
        (dCheckFuel env sig WallMask.li Γ fuel)
        (dConvFuel env sig WallMask.li Γ fuel) f₁ f₂ fTy sp₁ sp₂ U = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ (appList f₁ sp₁) = semTm T (fun _ => 0) ρ (appList f₂ sp₂) := by
  intro f₁ f₂ fTy sp₁ sp₂ U
  induction sp₁ generalizing f₁ f₂ fTy sp₂ with
  | nil =>
    intro _ _ _ _ _ hf h ρ hsat
    cases sp₂ with
    | nil => exact (hf ρ hsat).1
    | cons _ _ => exact Bool.noConfusion h
  | cons a₁ rest₁ ihSp =>
    intro hfTy2 hsp1 hsp2 hU hfTyD hf h
    cases sp₂ with
    | nil => exact Bool.noConfusion h
    | cons a₂ rest₂ =>
      unfold dCheckConvSpine at h
      cases hpi : dWhnfToPi (dSortOfFuel env sig WallMask.li Γ fuel)
          (dWhnfFuel env sig WallMask.li Γ fuel) fTy with
      | none => rw [hpi] at h; exact Bool.noConfusion h
      | some dc =>
        cases dc with
        | mk dom cod =>
          rw [hpi] at h; dsimp only at h
          cases hchk : dCheckFuel env sig WallMask.li Γ fuel a₁ dom &&
              dCheckFuel env sig WallMask.li Γ fuel a₂ dom &&
              dConvFuel env sig WallMask.li Γ fuel a₁ a₂ dom with
          | false => rw [hchk] at h; exact Bool.noConfusion h
          | true =>
            rw [hchk] at h; dsimp only at h
            have ⟨h12, hEqB⟩ := boolAndTrue hchk
            have ⟨hC1, hC2⟩ := boolAndTrue h12
            have ⟨hDom1, hCod2, hPiSem, _, l₁, l₂, hDomD, hCodD⟩ :=
              dWhnfToPiDirectSound he heT hs hsD ih hΓ hCtx hfTy2 hfTyD hpi
            have hDom2 := tmLevelsLe1ToTy2 hDom1
            have ha1L := hsp1 a₁ List.mem_cons_self
            have ha2L := hsp2 a₂ List.mem_cons_self
            have ha1D := dCheckFuelSound he heT hs hsD hΓ ⟨l₁, hDomD⟩ hC1
            have ha2D := dCheckFuelSound he heT hs hsD hΓ ⟨l₁, hDomD⟩ hC2
            have ha1Sem := fun ρ hs' => semTypedMem (ih.checkSound Γ a₁ dom hΓ hCtx ha1L hDom2 hC1 ρ hs')
            have ha2Sem := fun ρ hs' => semTypedMem (ih.checkSound Γ a₂ dom hΓ hCtx ha2L hDom2 hC2 ρ hs')
            have hEqASem := ih.convSound Γ a₁ a₂ dom hΓ hCtx (.inr ⟨hDom2, ha1L, ha2L⟩) ha1D ha2D ha1Sem ha2Sem hEqB
            have hNextTy2 : tyLvlsLe2 (substTop a₁ cod) = true := tyLvlsLe2Subst 0 ha1L hCod2
            have hNextTyD : DHasType env sig WallMask.li Γ (substTop a₁ cod) (.sort l₂) :=
              dSubstTopPreservesTyping he hs hCodD ha1D
            refine ihSp (sp₂ := rest₂) hNextTy2 (fun x hx => hsp1 x (List.mem_cons_of_mem _ hx))
              (fun x hx => hsp2 x (List.mem_cons_of_mem _ hx)) hU ⟨l₂, hNextTyD⟩ ?_ h
            intro ρ hsat
            have ⟨hfEq, hfMem⟩ := hf ρ hsat
            have hfPi : semTm T (fun _ => 0) ρ f₁ ∈
                zPi (semTm T (fun _ => 0) ρ dom) (fun x => semTm T (fun _ => 0) (x :: ρ) cod) :=
              hPiSem ρ hsat ▸ hfMem
            refine ⟨by dsimp only [semTm]; rw [hfEq, hEqASem ρ hsat], ?_⟩
            rw [semTmSubstTop]
            exact zApp_mem hfPi (ha1Sem ρ hsat)

private theorem semCheckDirectAtStep {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    (hSmall : SmallEnvSig1 env sig) (hM : SemModelOk T env sig)
    {fuel : Nat} (ih : SemCheckDirectAt T env sig fuel) :
    SemCheckDirectAt T env sig (fuel + 1) := by
  have he := hEnv.envWf
  have heT := hEnv.envTypesWf
  have hs := hSig.sigWf
  have hsD := hSig.sigDefsWf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. dInferFuel
  · intro Γ t ty hΓ hCtx ht2 h
    cases t with
    | var k =>
      have hTy2 := ctxLvlsOkLookupTy hCtx h
      exact ⟨.inr hTy2, fun _ => hTy2, fun ρ hsat => semCtxSatLookupTy hsat h⟩
    | sort l =>
      cases Option.some.inj h
      have hl2 : evalLevel (fun _ => 0) l ≤ 2 := (evalLevelZeroEq l) ▸ natBleTrue ht2
      have hsl3 : evalLevel (fun _ => 0) (.succ l) ≤ 3 := Nat.succ_le_succ hl2
      refine ⟨.inl ⟨.succ l, rfl, hsl3⟩, fun h1 => ?_, fun _ _ => zUmemSuccOfSuccLe3 hsl3⟩
      have hl1 : evalLevel (fun _ => 0) l ≤ 1 := (evalLevelZeroEq l) ▸ natBleTrue h1
      exact natBleOfLe (by rw [evalLevelZeroEq]; exact Nat.succ_le_succ hl1)
    | const id ls =>
      unfold dInferFuel at h
      cases hty : sig.tyOf id with
      | none => rw [hty] at h; cases h
      | some cty =>
        rw [hty] at h; dsimp only at h
        cases hc : natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) WallMask.li with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨hlen, hwl⟩ := boolAndTrue hc
          have ⟨hok, hTy2, _⟩ := hSmall.constInst id ls (natEqBoolTrue hlen) ht2
          refine ⟨.inr (hTy2 cty hty), fun _ => hTy2 cty hty, fun ρ _ => ?_⟩
          rw [semTmClosed0 T (fun _ => 0) _ ρ (instUnivClosed (levelAt ls) 0 cty (hM.constClosedTy id cty hty))]
          exact hM.constMem (fun _ => 0) id ls cty hty (natEqBoolTrue hlen) (wallLeLiEq hwl) hok
    | ind tag lvls =>
      unfold dInferFuel at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hlen : natEqBool lvls.length d.univParams with
        | false => rw [hlen] at h; cases h
        | true =>
          rw [hlen] at h; cases Option.some.inj h
          have ⟨hok, hAr2, _⟩ := hSmall.indInst tag d lvls hd (natEqBoolTrue hlen) ht2
          refine ⟨.inr hAr2, fun _ => hAr2, fun ρ _ => ?_⟩
          rw [semTmClosed0 T (fun _ => 0) _ ρ (indArityClosed (hM.indWf tag d hd) lvls)]
          exact hM.indMem (fun _ => 0) tag lvls d hd (natEqBoolTrue hlen) hok
    | pi A B =>
      unfold dInferFuel at h
      cases hsA : dSortOfFuel env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some l₁ =>
        rw [hsA] at h; dsimp only at h
        cases hsB : dSortOfFuel env sig WallMask.li (.bind A :: Γ) fuel B with
        | none => rw [hsB] at h; cases h
        | some l₂ =>
          rw [hsB] at h; cases Option.some.inj h
          have ⟨hA1, hB2⟩ := boolAndTrue ht2
          have hAD := dSortOfFuelSound he heT hs hsD hΓ hsA
          have ⟨hl1_3, hl1_2, hASem⟩ := ih.sortSound Γ A l₁ hΓ hCtx (tmLevelsLe1ToTy2 hA1) hsA
          have ⟨hl2_3, hl2_2, hBSem⟩ := ih.sortSound (.bind A :: Γ) B l₂ (.bind hΓ hAD) ⟨tmLevelsLe1ToTy2 hA1, hCtx⟩ hB2 hsB
          have himax3 : evalLevel (fun _ => 0) (.imax l₁ l₂) ≤ 3 := by
            dsimp only [evalLevel]
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            split
            · exact Nat.zero_le 3
            · exact Nat.max_le.mpr ⟨hl1_3, hl2_3⟩
          refine ⟨.inl ⟨.imax l₁ l₂, rfl, himax3⟩, fun hpi1 => ?_, fun ρ hsat =>
            zPiMemZUMeta (hASem ρ hsat) (fun a ha => hBSem (a :: ρ) ⟨ha, hsat⟩)⟩
          have ⟨_, hB1⟩ := boolAndTrue hpi1
          have hl1' := hl1_2 hA1
          have hl2' := hl2_2 hB1
          refine natBleOfLe (by
            rw [evalLevelZeroEq]
            dsimp only [evalLevel]
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            split
            · exact Nat.zero_le 2
            · exact Nat.max_le.mpr ⟨hl1', hl2'⟩)
    | lam A body =>
      unfold dInferFuel at h
      cases hsA : dSortOfFuel env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some _ =>
        rw [hsA] at h; dsimp only at h
        cases hb : dInferFuel env sig WallMask.li (.bind A :: Γ) fuel body with
        | none => rw [hb] at h; cases h
        | some B =>
          rw [hb] at h; cases Option.some.inj h
          have ⟨hA1, hBody1⟩ := boolAndTrue ht2
          have hAD := dSortOfFuelSound he heT hs hsD hΓ hsA
          have ⟨_, hB2Of1, hBodySem⟩ := ih.inferSound (.bind A :: Γ) body B (.bind hΓ hAD)
            ⟨tmLevelsLe1ToTy2 hA1, hCtx⟩ (tmLevelsLe1ToTy2 hBody1) hb
          have hPi2 : tyLvlsLe2 (.pi A B) = true := boolAndIntro hA1 (hB2Of1 hBody1)
          exact ⟨.inr hPi2, fun _ => hPi2, fun ρ hsat =>
            zLam_mem_zPi (fun a ha => semTypedMem (hBodySem (a :: ρ) ⟨ha, hsat⟩))⟩
    | app fn arg =>
      unfold dInferFuel at h
      cases hfn : dInferFuel env sig WallMask.li Γ fuel fn with
      | none => rw [hfn] at h; cases h
      | some fty =>
        rw [hfn] at h; dsimp only at h
        cases hpi : dWhnfToPi (dSortOfFuel env sig WallMask.li Γ fuel)
            (dWhnfFuel env sig WallMask.li Γ fuel) fty with
        | none => rw [hpi] at h; cases h
        | some dc =>
          cases dc with
          | mk A B =>
            rw [hpi] at h; dsimp only at h
            cases harg : dCheckFuel env sig WallMask.li Γ fuel arg A with
            | false => rw [harg] at h; cases h
            | true =>
              rw [harg] at h; cases Option.some.inj h
              have ⟨hfn1, harg1⟩ := boolAndTrue ht2
              have ⟨_, hFty2Of1, hFnSem⟩ := ih.inferSound Γ fn fty hΓ hCtx (tmLevelsLe1ToTy2 hfn1) hfn
              have hFty2 := hFty2Of1 hfn1
              have hFnD := dInferFuelSound he heT hs hsD hΓ hfn
              have ⟨hA1, hB2, hPiEq, _, _, _, _, _⟩ :=
                dWhnfToPiDirectSound he heT hs hsD ih hΓ hCtx hFty2 (dHasTypeValidType he heT hs hsD hΓ hFnD) hpi
              have hArgSem := ih.checkSound Γ arg A hΓ hCtx harg1 (tmLevelsLe1ToTy2 hA1) harg
              have hSub2 : tyLvlsLe2 (substTop arg B) = true := tyLvlsLe2Subst 0 harg1 hB2
              refine ⟨.inr hSub2, fun _ => hSub2, fun ρ hsat => ?_⟩
              have hFnPi : SemTyped env T (fun _ => 0) ρ fn
                  (zPi (semTm T (fun _ => 0) ρ A) (fun a => semTm T (fun _ => 0) (a :: ρ) B)) :=
                hPiEq ρ hsat ▸ hFnSem ρ hsat
              refine ⟨?_, semTm T (fun _ => 0) ρ A, fun a => semTm T (fun _ => 0) (a :: ρ) B,
                      hFnPi, hArgSem ρ hsat, (semTmSubstTop T (fun _ => 0) ρ arg B).symm⟩
              rw [semTmSubstTop]
              exact zApp_mem (semTypedMem hFnPi) (semTypedMem (hArgSem ρ hsat))
    | letBind lTy val body =>
      unfold dInferFuel at h
      cases hsT : dSortOfFuel env sig WallMask.li Γ fuel lTy with
      | none => rw [hsT] at h; cases h
      | some lT =>
        rw [hsT] at h; dsimp only at h
        cases hv : dCheckFuel env sig WallMask.li Γ fuel val lTy with
        | false => rw [hv] at h; cases h
        | true =>
          rw [hv] at h; dsimp only at h
          cases hb : dInferFuel env sig WallMask.li (.defn lTy val :: Γ) fuel body with
          | none => rw [hb] at h; cases h
          | some B =>
            rw [hb] at h; cases Option.some.inj h
            have ⟨h12, hBody1⟩ := boolAndTrue ht2
            have ⟨hTy1, hVal1⟩ := boolAndTrue h12
            have hTyD := dSortOfFuelSound he heT hs hsD hΓ hsT
            have hValD := dCheckFuelSound he heT hs hsD hΓ ⟨lT, hTyD⟩ hv
            have hΓ' : DCtxWf env sig WallMask.li (.defn lTy val :: Γ) :=
              .defn hΓ hTyD hValD (dHasTypeWallBound hValD)
            have hValSem := ih.checkSound Γ val lTy hΓ hCtx hVal1 (tmLevelsLe1ToTy2 hTy1) hv
            have ⟨_, hB2Of1, hBodySem⟩ := ih.inferSound (.defn lTy val :: Γ) body B hΓ'
              ⟨tmLevelsLe1ToTy2 hTy1, hVal1, hCtx⟩ (tmLevelsLe1ToTy2 hBody1) hb
            have hSub2 : tyLvlsLe2 (substTop val B) = true := tyLvlsLe2Subst 0 hVal1 (hB2Of1 hBody1)
            refine ⟨.inr hSub2, fun _ => hSub2, fun ρ hsat => ?_⟩
            have hBodyMem := semTypedMem (hBodySem (semTm T (fun _ => 0) ρ val :: ρ)
              ⟨semTypedMem (hValSem ρ hsat), rfl, hsat⟩)
            rw [semTmSubstTop]; exact hBodyMem
    | fix _ _ =>
      unfold dInferFuel at h; cases h
    | ctor tag ci lvls =>
      unfold dInferFuel at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hgc : getCtorDesc d.ctors ci with
        | none => rw [hgc] at h; cases h
        | some c =>
          rw [hgc] at h; dsimp only at h
          cases hlen : natEqBool lvls.length d.univParams with
          | false => rw [hlen] at h; cases h
          | true =>
            rw [hlen] at h; cases Option.some.inj h
            have ⟨hok, _, hCtors⟩ := hSmall.indInst tag d lvls hd (natEqBoolTrue hlen) ht2
            have hCTy2 := (hCtors c (getCtorDescMem hgc)).1
            refine ⟨.inr hCTy2, fun _ => hCTy2, fun ρ _ => ?_⟩
            refine ⟨?_, fun d' c' hd' hc' _ => by
              rw [hd] at hd'; cases Option.some.inj hd'
              rw [hgc] at hc'; cases Option.some.inj hc'; rfl⟩
            rw [semTmClosed0 T (fun _ => 0) _ ρ (ctorTypeClosed (hM.indWf tag d hd) hgc lvls)]
            exact hM.ctorMem (fun _ => 0) tag ci lvls d c hd hgc (natEqBoolTrue hlen) hok
    | recTm tag recLvls =>
      unfold dInferFuel at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hlen : natEqBool recLvls.length (recLevelArity d) with
        | false => rw [hlen] at h; cases h
        | true =>
          rw [hlen] at h; cases Option.some.inj h
          have ⟨hok, hRTy2⟩ := hSmall.recInst tag d recLvls hd (natEqBoolTrue hlen) ht2
          refine ⟨.inr hRTy2, fun _ => hRTy2, fun ρ _ => ?_⟩
          refine ⟨?_, fun d' hd' _ => by rw [hd] at hd'; cases Option.some.inj hd'; rfl⟩
          rw [semTmClosed0 T (fun _ => 0) _ ρ (recTypeClosed (hM.indWf tag d hd) recLvls)]
          exact hM.recMem (fun _ => 0) tag recLvls d hd (natEqBoolTrue hlen) hok
  -- 2. dSortOfFuel
  · intro Γ t l hΓ hCtx ht2 h
    have hNonSort : ∀ {u : DTm}, tyLvlsLe2 u = true →
        (match dInferFuel env sig WallMask.li Γ fuel u with
         | none => none
         | some ty =>
           match ty with
           | .sort l₀ => some l₀
           | _ =>
             match dSortOfFuel env sig WallMask.li Γ fuel ty with
             | none => none
             | some lTy =>
               match dWhnfFuel env sig WallMask.li Γ fuel ty (.sort lTy) with
               | some (.sort l₀) => some l₀
               | _ => none) = some l →
        evalLevel (fun _ => 0) l ≤ 3 ∧
        (tmLevelsLe 1 u = true → evalLevel (fun _ => 0) l ≤ 2) ∧
        ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ u ∈ zU (evalLevel (fun _ => 0) l) := by
      intro u hu2 hu
      cases hinf : dInferFuel env sig WallMask.li Γ fuel u with
      | none => rw [hinf] at hu; cases hu
      | some ty =>
        rw [hinf] at hu; dsimp only at hu
        have ⟨hTyOk, hTy2Of1, hUSem⟩ := ih.inferSound Γ u ty hΓ hCtx hu2 hinf
        have hOther :
            (∀ l₀, ty ≠ .sort l₀) →
            (match dSortOfFuel env sig WallMask.li Γ fuel ty with
             | none => none
             | some lTy =>
               match dWhnfFuel env sig WallMask.li Γ fuel ty (.sort lTy) with
               | some (.sort l₀) => some l₀
               | _ => none) = some l →
            evalLevel (fun _ => 0) l ≤ 3 ∧
            (tmLevelsLe 1 u = true → evalLevel (fun _ => 0) l ≤ 2) ∧
            ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ u ∈ zU (evalLevel (fun _ => 0) l) := by
          intro hNotSort ho
          have hTy2 : tyLvlsLe2 ty = true := by
            cases hTyOk with
            | inl hS => obtain ⟨l0, hEq, _⟩ := hS; exact (hNotSort l0 hEq).elim
            | inr h2 => exact h2
          cases hsT : dSortOfFuel env sig WallMask.li Γ fuel ty with
          | none => rw [hsT] at ho; cases ho
          | some lTy =>
            rw [hsT] at ho; dsimp only at ho
            cases hw : dWhnfFuel env sig WallMask.li Γ fuel ty (.sort lTy) with
            | none => rw [hw] at ho; cases ho
            | some tyW =>
              rw [hw] at ho
              cases tyW with
              | sort l₀ =>
                cases Option.some.inj ho
                have ⟨hlTy3, _, hTySem⟩ := ih.sortSound Γ ty lTy hΓ hCtx hTy2 hsT
                have hTyD := dSortOfFuelSound he heT hs hsD hΓ hsT
                have ⟨hS2, _, hEqSem⟩ := ih.whnfSound Γ ty (.sort lTy) (.sort l) hΓ hCtx hTy2
                  (.inl ⟨lTy, rfl, hlTy3⟩) hTyD hTySem hw
                have hl0_2 : evalLevel (fun _ => 0) l ≤ 2 := (evalLevelZeroEq l) ▸ natBleTrue hS2
                exact ⟨Nat.le_trans hl0_2 (by omega), fun _ => hl0_2,
                       fun ρ hsat => by
                         have hMem := semTypedMem (hUSem ρ hsat)
                         rw [hEqSem ρ hsat] at hMem
                         exact hMem⟩
              | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases ho
        cases ty with
        | sort l₀ =>
          cases Option.some.inj hu
          have hl0_3 : evalLevel (fun _ => 0) l ≤ 3 := by
            cases hTyOk with
            | inl hS => obtain ⟨l', hEq, hle⟩ := hS; cases dSortLvlInj hEq; exact hle
            | inr h2 => exact Nat.le_trans ((evalLevelZeroEq l) ▸ natBleTrue h2) (by omega)
          exact ⟨hl0_3, fun hu1 => (evalLevelZeroEq l) ▸ natBleTrue (hTy2Of1 hu1),
                 fun ρ hsat => semTypedMem (hUSem ρ hsat)⟩
        | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
          exact hOther (fun _ h => nomatch h) hu
    cases t with
    | sort l₀ =>
      cases Option.some.inj h
      have hl2 : evalLevel (fun _ => 0) l₀ ≤ 2 := (evalLevelZeroEq l₀) ▸ natBleTrue ht2
      have hsl3 : evalLevel (fun _ => 0) (.succ l₀) ≤ 3 := Nat.succ_le_succ hl2
      exact ⟨hsl3, fun h1 => Nat.succ_le_succ ((evalLevelZeroEq l₀) ▸ natBleTrue h1),
             fun _ _ => zUmemSuccOfSuccLe3 hsl3⟩
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNonSort ht2 h
  -- 3. dCheckFuel
  · intro Γ t ty hΓ hCtx ht1 hty2 h ρ hsat
    have hInferCheck : ∀ {u : DTm}, tmLevelsLe 1 u = true →
        (match dInferFuel env sig WallMask.li Γ fuel u with
         | none => false
         | some A =>
           dConvType (dSortOfFuel env sig WallMask.li Γ fuel)
             (dConvFuel env sig WallMask.li Γ fuel) A ty) = true →
        SemTyped env T (fun _ => 0) ρ u (semTm T (fun _ => 0) ρ ty) := by
      intro u hu1 hu
      cases hinf : dInferFuel env sig WallMask.li Γ fuel u with
      | none => rw [hinf] at hu; exact Bool.noConfusion hu
      | some A =>
        rw [hinf] at hu; dsimp only at hu
        have ⟨_, hA2Of1, hUSem⟩ := ih.inferSound Γ u A hΓ hCtx (tmLevelsLe1ToTy2 hu1) hinf
        have hEq := dConvTypeDirectSound he heT hs hsD ih hΓ hCtx (.inr (hA2Of1 hu1)) (.inr hty2) hu ρ hsat
        exact hEq ▸ hUSem ρ hsat
    cases t with
    | lam A body =>
      unfold dCheckFuel at h
      cases hsA : dSortOfFuel env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; exact Bool.noConfusion h
      | some lA =>
        rw [hsA] at h; dsimp only at h
        cases hpi : dWhnfToPi (dSortOfFuel env sig WallMask.li Γ fuel)
            (dWhnfFuel env sig WallMask.li Γ fuel) ty with
        | none => rw [hpi] at h; exact Bool.noConfusion h
        | some dc =>
          cases dc with
          | mk dom cod =>
            rw [hpi] at h; dsimp only at h
            have ⟨hA1, hBody1⟩ := boolAndTrue ht1
            have hA2 := tmLevelsLe1ToTy2 hA1
            have hAD := dSortOfFuelSound he heT hs hsD hΓ hsA
            have ⟨hlA3, _, hASem⟩ := ih.sortSound Γ A lA hΓ hCtx hA2 hsA
            -- Extract `ty` semantic Pi equality directly from `dWhnfToPi` (without needing `hUTy`)
            have hPiAndCod : tyLvlsLe2 dom = true ∧ tyLvlsLe2 cod = true ∧
                (∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                  semTm T (fun _ => 0) ρ' ty = zPi (semTm T (fun _ => 0) ρ' dom) (fun a => semTm T (fun _ => 0) (a :: ρ') cod)) := by
              cases ty with
              | pi d c =>
                cases Option.some.inj hpi
                have ⟨hd1, hc2⟩ := boolAndTrue hty2
                exact ⟨tmLevelsLe1ToTy2 hd1, hc2, fun _ _ => rfl⟩
              | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
                unfold dWhnfToPi at hpi; dsimp only at hpi
                cases hsT : dSortOfFuel env sig WallMask.li Γ fuel _ with
                | none => rw [hsT] at hpi; cases hpi
                | some lT =>
                  rw [hsT] at hpi; dsimp only at hpi
                  cases hw : dWhnfFuel env sig WallMask.li Γ fuel _ (.sort lT) with
                  | none => rw [hw] at hpi; cases hpi
                  | some wT =>
                    rw [hw] at hpi
                    cases wT with
                    | pi d c =>
                      cases Option.some.inj hpi
                      have ⟨hlT3, _, hTySem⟩ := ih.sortSound Γ _ lT hΓ hCtx hty2 hsT
                      have hTyD := dSortOfFuelSound he heT hs hsD hΓ hsT
                      have ⟨hPi2, _, hEqSem⟩ := ih.whnfSound Γ _ (.sort lT) (.pi dom cod) hΓ hCtx hty2
                        (.inl ⟨lT, rfl, hlT3⟩) hTyD hTySem hw
                      have ⟨hd1, hc2⟩ := boolAndTrue hPi2
                      exact ⟨tmLevelsLe1ToTy2 hd1, hc2, hEqSem⟩
                    | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
                    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases hpi
            have ⟨hDom2, hCod2, hPiEq⟩ := hPiAndCod
            cases heq : dTmEqBool A dom with
            | true =>
              rw [heq] at h; dsimp only at h
              have hADeq := dTmEqBoolSound heq; subst hADeq
              rw [hPiEq ρ hsat]
              exact zLam_mem_zPi (fun a ha => semTypedMem
                (ih.checkSound (.bind A :: Γ) body cod (.bind hΓ hAD) ⟨hA2, hCtx⟩ hBody1 hCod2 h (a :: ρ) ⟨ha, hsat⟩))
            | false =>
              rw [heq] at h; dsimp only at h
              cases hsDom : dSortOfFuel env sig WallMask.li Γ fuel dom with
              | none => rw [hsDom] at h; exact Bool.noConfusion h
              | some lD =>
                rw [hsDom] at h; dsimp only at h
                cases hl : levelEqDec lA lD with
                | false => rw [hl] at h; exact Bool.noConfusion h
                | true =>
                  rw [hl] at h; dsimp only at h
                  cases hcv : dConvFuel env sig WallMask.li Γ fuel A dom (.sort lA) with
                  | false => rw [hcv] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hcv] at h; dsimp only at h
                    have hLvl := levelEqDecSound hl (fun _ => 0)
                    have hDomD : DHasType env sig WallMask.li Γ dom (.sort lA) :=
                      .conv (dSortOfFuelSound he heT hs hsD hΓ hsDom) (.sort lA)
                        (.symm (.sortLvl (levelEqDecSound hl)))
                    have ⟨_, _, hDomSem⟩ := ih.sortSound Γ dom lD hΓ hCtx hDom2 hsDom
                    have hADeq := ih.convSound Γ A dom (.sort lA) hΓ hCtx (.inl ⟨lA, rfl, hlA3, hA2, hDom2⟩)
                      hAD hDomD hASem
                      (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' dom ∈ zU (evalLevel (fun _ => 0) lA); rw [hLvl]; exact hDomSem ρ' hs')
                      hcv ρ hsat
                    rw [hPiEq ρ hsat, ← hADeq]
                    exact zLam_mem_zPi (fun a ha => semTypedMem
                      (ih.checkSound (.bind A :: Γ) body cod (.bind hΓ hAD) ⟨hA2, hCtx⟩ hBody1 hCod2 h (a :: ρ) ⟨ha, hsat⟩))
    | letBind lTy val body =>
      unfold dCheckFuel at h
      cases hsT : dSortOfFuel env sig WallMask.li Γ fuel lTy with
      | none => rw [hsT] at h; exact Bool.noConfusion h
      | some lT =>
        rw [hsT] at h; dsimp only at h
        cases hv : dCheckFuel env sig WallMask.li Γ fuel val lTy with
        | false => rw [hv] at h; exact Bool.noConfusion h
        | true =>
          rw [hv] at h; dsimp only at h
          have ⟨h12, hBody1⟩ := boolAndTrue ht1
          have ⟨hTy1, hVal1⟩ := boolAndTrue h12
          have hTyD := dSortOfFuelSound he heT hs hsD hΓ hsT
          have hValD := dCheckFuelSound he heT hs hsD hΓ ⟨lT, hTyD⟩ hv
          have hΓ' : DCtxWf env sig WallMask.li (.defn lTy val :: Γ) :=
            .defn hΓ hTyD hValD (dHasTypeWallBound hValD)
          have hValMem := semTypedMem (ih.checkSound Γ val lTy hΓ hCtx hVal1 (tmLevelsLe1ToTy2 hTy1) hv ρ hsat)
          have hBodyMem := semTypedMem (ih.checkSound (.defn lTy val :: Γ) body (shift 1 0 ty) hΓ'
            ⟨tmLevelsLe1ToTy2 hTy1, hVal1, hCtx⟩ hBody1 (tyLvlsLe2Shift 1 0 hty2) h
            (semTm T (fun _ => 0) ρ val :: ρ) ⟨hValMem, rfl, hsat⟩)
          rw [semTmShift1] at hBodyMem; exact hBodyMem
    | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
    | fix _ _ | ctor _ _ _ | recTm _ _ => exact hInferCheck ht1 h
  -- 4. dWhnfFuel
  · intro Γ t ty t' hΓ hCtx ht2 htyOk htD htSem h
    cases t with
    | var k =>
      unfold dWhnfFuel at h
      cases hlu : lookupVal Γ k with
      | none => rw [hlu] at h; cases Option.some.inj h; exact ⟨ht2, fun h1 => h1, fun _ _ => rfl⟩
      | some v =>
        rw [hlu] at h
        have hv1 : tmLevelsLe 1 v = true := ctxLvlsOkLookupVal hCtx hlu
        have hvD : DHasType env sig WallMask.li Γ v ty :=
          (dWhnfFuelSound he heT hs hsD hΓ htD (show dWhnfFuel env sig WallMask.li Γ 1 (.var k) ty = some v by
            unfold dWhnfFuel; rw [hlu]; rfl)).2
        have hvEq : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ (.var k) = semTm T (fun _ => 0) ρ v :=
          fun ρ hs' => semCtxSatLookupVal hs' hlu
        have ⟨ht'2, ht'1, hEqV⟩ := ih.whnfSound Γ v ty t' hΓ hCtx (tmLevelsLe1ToTy2 hv1) htyOk hvD
          (fun ρ hs' => hvEq ρ hs' ▸ htSem ρ hs') h
        exact ⟨ht'2, fun _ => ht'1 hv1, fun ρ hs' => (hvEq ρ hs').trans (hEqV ρ hs')⟩
    | const id ls =>
      unfold dWhnfFuel at h
      cases hunf : sig.unfoldOf id with
      | none => rw [hunf] at h; cases Option.some.inj h; exact ⟨ht2, fun h1 => h1, fun _ _ => rfl⟩
      | some body =>
        rw [hunf] at h
        obtain ⟨cty, hty, hlen, _, _⟩ := dConstInv htD
        have hwall : sig.wallOf id = WallMask.li := hSig.wallLi id
        have hdef : sig.defOf id = some body := by
          unfold DSig.unfoldOf at hunf
          cases hh : sig.isHidden id with
          | true => rw [hh] at hunf; cases hunf
          | false => rw [hh] at hunf; exact hunf
        have ⟨hok, _, hBody1Of⟩ := hSmall.constInst id ls hlen ht2
        have hBody1 : tmLevelsLe 1 (instUnivTm (levelAt ls) body) = true := hBody1Of body hdef
        have hBodyD : DHasType env sig WallMask.li Γ (instUnivTm (levelAt ls) body) ty :=
          (dWhnfFuelSound he heT hs hsD hΓ htD
            (show dWhnfFuel env sig WallMask.li Γ 1 (.const id ls) ty = some (instUnivTm (levelAt ls) body) by
              unfold dWhnfFuel; rw [hunf]; rfl)).2
        have hcl := instUnivClosed (levelAt ls) 0 body (hM.constClosedDef id body hdef)
        have hConstEq : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
            semTm T (fun _ => 0) ρ (.const id ls) = semTm T (fun _ => 0) ρ (instUnivTm (levelAt ls) body) :=
          fun ρ _ => (hM.constDefEq (fun _ => 0) id ls cty body hty hdef hlen hwall hok).trans
            (semTmClosed0 T (fun _ => 0) _ ρ hcl).symm
        have ⟨ht'2, ht'1, hEqB⟩ := ih.whnfSound Γ (instUnivTm (levelAt ls) body) ty t' hΓ hCtx
          (tmLevelsLe1ToTy2 hBody1) htyOk hBodyD (fun ρ hs' => hConstEq ρ hs' ▸ htSem ρ hs') h
        exact ⟨ht'2, fun _ => ht'1 hBody1, fun ρ hs' => (hConstEq ρ hs').trans (hEqB ρ hs')⟩
    | letBind lTy val body =>
      unfold dWhnfFuel at h
      have ⟨h12, hBody1⟩ := boolAndTrue ht2
      have ⟨_, hVal1⟩ := boolAndTrue h12
      have hSub1 : tmLevelsLe 1 (substTop val body) = true := tmLevelsLeSubst 0 hVal1 hBody1
      have hSubD : DHasType env sig WallMask.li Γ (substTop val body) ty :=
        (dWhnfFuelSound he heT hs hsD hΓ htD (show dWhnfFuel env sig WallMask.li Γ 1 (.letBind lTy val body) ty = some (substTop val body) from rfl)).2
      have hZeta : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
          semTm T (fun _ => 0) ρ (.letBind lTy val body) = semTm T (fun _ => 0) ρ (substTop val body) :=
        fun ρ _ => (semTmSubstTop T (fun _ => 0) ρ val body).symm
      have ⟨ht'2, ht'1, hEqS⟩ := ih.whnfSound Γ (substTop val body) ty t' hΓ hCtx
        (tmLevelsLe1ToTy2 hSub1) htyOk hSubD (fun ρ hs' => hZeta ρ hs' ▸ htSem ρ hs') h
      exact ⟨ht'2, fun _ => ht'1 hSub1, fun ρ hs' => (hZeta ρ hs').trans (hEqS ρ hs')⟩
    | app fn arg =>
      unfold dWhnfFuel at h
      have hApp1 : tmLevelsLe 1 (.app fn arg) = true := ht2
      have ⟨hfn1, harg1⟩ := boolAndTrue hApp1
      have hNonLam :
          (let tryIota : Option DTm :=
            match unappDTm (.app fn arg) with
            | (.recTm tag recLvls, spine) =>
              match env tag with
              | none => some (.app fn arg)
              | some d =>
                let P := d.params.length
                let C := d.ctors.length
                let M := d.indices.length
                match natEqBool recLvls.length (recLevelArity d) &&
                    natEqBool spine.length (P + 1 + C + M + 1) with
                | false => some (.app fn arg)
                | true =>
                  let params := listTake P spine
                  let motive := getTmOrSort0 spine P
                  let minors := listTake C (listDropDTm (P + 1) spine)
                  let major := getTmOrSort0 spine (P + 1 + C + M)
                  match dInferFuel env sig WallMask.li Γ fuel major with
                  | none => some (.app fn arg)
                  | some majTy =>
                    match dWhnfFuel env sig WallMask.li Γ fuel major majTy with
                    | none => some (.app fn arg)
                    | some majW =>
                      match unappDTm majW with
                      | (.ctor tag' ci _, cargs) =>
                        match natEqBool tag tag' with
                        | false => some (.app fn arg)
                        | true =>
                          match getCtorDesc d.ctors ci with
                          | none => some (.app fn arg)
                          | some c =>
                            match natEqBool cargs.length (P + c.fields.length) with
                            | false => some (.app fn arg)
                            | true =>
                              let fields := listDropDTm P cargs
                              let indLvls := recIndLvls d recLvls
                              let canIdxs := instRetIndices indLvls c params fields
                              let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                              let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                              let lhsCan := appList (.recTm tag recLvls) canSpine
                              let retTy := appList motive (canIdxs ++ [canCtor])
                              let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                              match dSortOfFuel env sig WallMask.li Γ fuel retTy with
                              | none => some (.app fn arg)
                              | some _ =>
                                match dCheckFuel env sig WallMask.li Γ fuel lhsCan retTy &&
                                    dCheckFuel env sig WallMask.li Γ fuel rhs retTy &&
                                    dConvType (dSortOfFuel env sig WallMask.li Γ fuel)
                                      (dConvFuel env sig WallMask.li Γ fuel) retTy ty with
                                | false => some (.app fn arg)
                                | true =>
                                  match dTmEqBool (.app fn arg) lhsCan ||
                                      dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                                        (dWhnfFuel env sig WallMask.li Γ fuel)
                                        (dCheckFuel env sig WallMask.li Γ fuel)
                                        (dConvFuel env sig WallMask.li Γ fuel)
                                        (.recTm tag recLvls) (.recTm tag recLvls)
                                        (recType tag d recLvls) spine canSpine ty with
                                  | true => dWhnfFuel env sig WallMask.li Γ fuel rhs ty
                                  | false => some (.app fn arg)
                      | _ => some (.app fn arg)
            | _ => some (.app fn arg)
          match dInferFuel env sig WallMask.li Γ fuel fn with
          | none => tryIota
          | some fty =>
            match dWhnfFuel env sig WallMask.li Γ fuel fn fty with
            | none => tryIota
            | some fn' =>
              match dTmEqBool fn fn' with
              | true => tryIota
              | false =>
                match dWhnfToPi (dSortOfFuel env sig WallMask.li Γ fuel)
                    (dWhnfFuel env sig WallMask.li Γ fuel) fty with
                | none => tryIota
                | some (A, B) =>
                  match dCheckFuel env sig WallMask.li Γ fuel arg A &&
                      dConvType (dSortOfFuel env sig WallMask.li Γ fuel)
                        (dConvFuel env sig WallMask.li Γ fuel) (substTop arg B) ty with
                  | true => dWhnfFuel env sig WallMask.li Γ fuel (.app fn' arg) ty
                  | false => tryIota) = some t' →
          tyLvlsLe2 t' = true ∧ (tmLevelsLe 1 (.app fn arg) = true → tmLevelsLe 1 t' = true) ∧
          ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ t' := by
        intro hnl
        dsimp only at hnl
        have hTryIota :
            (match unappDTm (.app fn arg) with
             | (.recTm tag recLvls, spine) =>
               match env tag with
               | none => some (.app fn arg)
               | some d =>
                 let P := d.params.length
                 let C := d.ctors.length
                 let M := d.indices.length
                 match natEqBool recLvls.length (recLevelArity d) &&
                     natEqBool spine.length (P + 1 + C + M + 1) with
                 | false => some (.app fn arg)
                 | true =>
                   let params := listTake P spine
                   let motive := getTmOrSort0 spine P
                   let minors := listTake C (listDropDTm (P + 1) spine)
                   let major := getTmOrSort0 spine (P + 1 + C + M)
                   match dInferFuel env sig WallMask.li Γ fuel major with
                   | none => some (.app fn arg)
                   | some majTy =>
                     match dWhnfFuel env sig WallMask.li Γ fuel major majTy with
                     | none => some (.app fn arg)
                     | some majW =>
                       match unappDTm majW with
                       | (.ctor tag' ci _, cargs) =>
                         match natEqBool tag tag' with
                         | false => some (.app fn arg)
                         | true =>
                           match getCtorDesc d.ctors ci with
                           | none => some (.app fn arg)
                           | some c =>
                             match natEqBool cargs.length (P + c.fields.length) with
                             | false => some (.app fn arg)
                             | true =>
                               let fields := listDropDTm P cargs
                               let indLvls := recIndLvls d recLvls
                               let canIdxs := instRetIndices indLvls c params fields
                               let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                               let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                               let lhsCan := appList (.recTm tag recLvls) canSpine
                               let retTy := appList motive (canIdxs ++ [canCtor])
                               let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                               match dSortOfFuel env sig WallMask.li Γ fuel retTy with
                               | none => some (.app fn arg)
                               | some _ =>
                                 match dCheckFuel env sig WallMask.li Γ fuel lhsCan retTy &&
                                     dCheckFuel env sig WallMask.li Γ fuel rhs retTy &&
                                     dConvType (dSortOfFuel env sig WallMask.li Γ fuel)
                                       (dConvFuel env sig WallMask.li Γ fuel) retTy ty with
                                 | false => some (.app fn arg)
                                 | true =>
                                   match dTmEqBool (.app fn arg) lhsCan ||
                                       dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                                         (dWhnfFuel env sig WallMask.li Γ fuel)
                                         (dCheckFuel env sig WallMask.li Γ fuel)
                                         (dConvFuel env sig WallMask.li Γ fuel)
                                         (.recTm tag recLvls) (.recTm tag recLvls)
                                         (recType tag d recLvls) spine canSpine ty with
                                   | true => dWhnfFuel env sig WallMask.li Γ fuel rhs ty
                                   | false => some (.app fn arg)
                       | _ => some (.app fn arg)
             | _ => some (.app fn arg)) = some t' →
            tyLvlsLe2 t' = true ∧ (tmLevelsLe 1 (.app fn arg) = true → tmLevelsLe 1 t' = true) ∧
            ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ t' := by
          intro hio
          cases hu : unappDTm (.app fn arg) with
          | mk hd spine =>
            rw [hu] at hio
            have hAppUnapp : appList hd spine = .app fn arg := by
              have h1 := appListUnappDTm (.app fn arg); rw [hu] at h1; exact h1
            have ⟨hHd1, hSp1⟩ := (tmLevelsLeAppList (k := 1)).mp (hAppUnapp ▸ hApp1)
            cases hd with
            | recTm tag recLvls =>
              dsimp only at hio
              cases hdE : env tag with
              | none => rw [hdE] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
              | some d =>
                rw [hdE] at hio; dsimp only at hio
                cases hlenS : natEqBool recLvls.length (recLevelArity d) &&
                    natEqBool spine.length (d.params.length + 1 + d.ctors.length + d.indices.length + 1) with
                | false => rw [hlenS] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                | true =>
                  rw [hlenS] at hio; dsimp only at hio
                  have ⟨hRecLenB, hSpLenB⟩ := boolAndTrue hlenS
                  have hRecLen := natEqBoolTrue hRecLenB
                  have hSpLen := natEqBoolTrue hSpLenB
                  have ⟨hRecOk, hRecTy2⟩ := hSmall.recInst tag d recLvls hdE hRecLen hHd1
                  have hIndLvls1 : levelsLeZeroBool 1 (recIndLvls d recLvls) = true := levelsLeZeroRecInd hHd1
                  have ⟨_, _, hCtorsSmall⟩ := hSmall.indInst tag d (recIndLvls d recLvls) hdE (recIndLvlsLen d recLvls hRecLen) hIndLvls1
                  let major := getTmOrSort0 spine (d.params.length + 1 + d.ctors.length + d.indices.length)
                  have hMaj1 : tmLevelsLe 1 major = true := getTmOrSort0LevelsLe spine _ hSp1
                  cases hMajInf : dInferFuel env sig WallMask.li Γ fuel major with
                  | none => rw [hMajInf] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                  | some majTy =>
                    rw [hMajInf] at hio; dsimp only at hio
                    have ⟨_, hMajTy2Of1, hMajSem⟩ := ih.inferSound Γ major majTy hΓ hCtx (tmLevelsLe1ToTy2 hMaj1) hMajInf
                    have hMajD := dInferFuelSound he heT hs hsD hΓ hMajInf
                    cases hMajW : dWhnfFuel env sig WallMask.li Γ fuel major majTy with
                    | none => rw [hMajW] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                    | some majW =>
                      rw [hMajW] at hio; dsimp only at hio
                      have ⟨_, hMajW1Of, _⟩ := ih.whnfSound Γ major majTy majW hΓ hCtx (tmLevelsLe1ToTy2 hMaj1)
                        (.inr (hMajTy2Of1 hMaj1)) hMajD (fun ρ hs' => semTypedMem (hMajSem ρ hs')) hMajW
                      have hMajW1 := hMajW1Of hMaj1
                      cases hMajU : unappDTm majW with
                      | mk chd cargs =>
                        rw [hMajU] at hio
                        have hMajUnapp : appList chd cargs = majW := by
                          have h1 := appListUnappDTm majW; rw [hMajU] at h1; exact h1
                        have ⟨_, hCargs1⟩ := (tmLevelsLeAppList (k := 1)).mp (hMajUnapp ▸ hMajW1)
                        cases chd with
                        | ctor tag' ci _ =>
                          dsimp only at hio
                          cases htagEq : natEqBool tag tag' with
                          | false => rw [htagEq] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                          | true =>
                            rw [htagEq] at hio; dsimp only at hio
                            cases hgc : getCtorDesc d.ctors ci with
                            | none => rw [hgc] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                            | some c =>
                              rw [hgc] at hio; dsimp only at hio
                              cases hcLenB : natEqBool cargs.length (d.params.length + c.fields.length) with
                              | false => rw [hcLenB] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                              | true =>
                                rw [hcLenB] at hio; dsimp only at hio
                                have hcLen := natEqBoolTrue hcLenB
                                let params := listTake d.params.length spine
                                let motive := getTmOrSort0 spine d.params.length
                                let minors := listTake d.ctors.length (listDropDTm (d.params.length + 1) spine)
                                let fields := listDropDTm d.params.length cargs
                                let indLvls := recIndLvls d recLvls
                                let canIdxs := instRetIndices indLvls c params fields
                                let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                                let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                                let lhsCan := appList (.recTm tag recLvls) canSpine
                                let retTy := appList motive (canIdxs ++ [canCtor])
                                let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                                have hParams1 : ∀ p, p ∈ params → tmLevelsLe 1 p = true := listTakeLevelsLe _ spine hSp1
                                have hMotive1 : tmLevelsLe 1 motive = true := getTmOrSort0LevelsLe spine _ hSp1
                                have hMinors1 : ∀ m, m ∈ minors → tmLevelsLe 1 m = true :=
                                  listTakeLevelsLe _ _ (listDropDTmLevelsLe _ spine hSp1)
                                have hFields1 : ∀ f, f ∈ fields → tmLevelsLe 1 f = true := listDropDTmLevelsLe _ cargs hCargs1
                                have ⟨_, hRetSmall, hRecSmall⟩ := hCtorsSmall c (getCtorDescMem hgc)
                                have hCanIdxs1 : ∀ x, x ∈ canIdxs → tmLevelsLe 1 x = true := by
                                  intro x hx
                                  obtain ⟨r, hrMem, hrEq⟩ := List.mem_map.mp hx
                                  subst hrEq
                                  exact tmLevelsLeSubstArgs (params ++ fields) 0
                                    (fun a ha => match List.mem_append.mp ha with | .inl hp => hParams1 a hp | .inr hf => hFields1 a hf)
                                    (hRetSmall r hrMem)
                                have hCanCtor1 : tmLevelsLe 1 canCtor = true :=
                                  (tmLevelsLeAppList (k := 1)).mpr ⟨hIndLvls1, fun a ha =>
                                    match List.mem_append.mp ha with | .inl hp => hParams1 a hp | .inr hf => hFields1 a hf⟩
                                have hCanSpine1 : ∀ x, x ∈ canSpine → tmLevelsLe 1 x = true := by
                                  intro x hx
                                  simp only [canSpine, List.mem_append, List.mem_singleton] at hx
                                  rcases hx with (((hp | rfl) | hm) | hi) | rfl
                                  · exact hParams1 x hp
                                  · exact hMotive1
                                  · exact hMinors1 x hm
                                  · exact hCanIdxs1 x hi
                                  · exact hCanCtor1
                                have hLhsCan1 : tmLevelsLe 1 lhsCan = true :=
                                  (tmLevelsLeAppList (k := 1)).mpr ⟨hHd1, hCanSpine1⟩
                                have hRetTy1 : tmLevelsLe 1 retTy = true :=
                                  (tmLevelsLeAppList (k := 1)).mpr ⟨hMotive1, fun x hx =>
                                    match List.mem_append.mp hx with
                                    | .inl hi => hCanIdxs1 x hi
                                    | .inr hc => by rw [List.mem_singleton] at hc; subst hc; exact hCanCtor1⟩
                                have hRecPref1 : tmLevelsLe 1 (appList (.recTm tag recLvls) (params ++ [motive] ++ minors)) = true :=
                                  (tmLevelsLeAppList (k := 1)).mpr ⟨hHd1, fun x hx => by
                                    simp only [List.mem_append, List.mem_singleton] at hx
                                    rcases hx with (hp | rfl) | hm
                                    · exact hParams1 x hp
                                    · exact hMotive1
                                    · exact hMinors1 x hm⟩
                                have hRhs1 : tmLevelsLe 1 rhs = true :=
                                  (tmLevelsLeAppList (k := 1)).mpr
                                    ⟨getTmOrSort0LevelsLe minors ci hMinors1, fun x hx =>
                                      match List.mem_append.mp hx with
                                      | .inl hf => hFields1 x hf
                                      | .inr hih => buildIhsLevelsLe hRecPref1 hParams1 hFields1 0 c.fields hRecSmall x hih⟩
                                cases hsRet : dSortOfFuel env sig WallMask.li Γ fuel retTy with
                                | none => rw [hsRet] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                                | some lRet =>
                                  rw [hsRet] at hio; dsimp only at hio
                                  cases hChks : dCheckFuel env sig WallMask.li Γ fuel lhsCan retTy &&
                                      dCheckFuel env sig WallMask.li Γ fuel rhs retTy &&
                                      dConvType (dSortOfFuel env sig WallMask.li Γ fuel)
                                        (dConvFuel env sig WallMask.li Γ fuel) retTy ty with
                                  | false => rw [hChks] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                                  | true =>
                                    rw [hChks] at hio; dsimp only at hio
                                    have ⟨hC12, hConvRet⟩ := boolAndTrue hChks
                                    have ⟨hChkLhs, hChkRhs⟩ := boolAndTrue hC12
                                    cases hMatch : dTmEqBool (.app fn arg) lhsCan ||
                                        dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                                          (dWhnfFuel env sig WallMask.li Γ fuel)
                                          (dCheckFuel env sig WallMask.li Γ fuel)
                                          (dConvFuel env sig WallMask.li Γ fuel)
                                          (.recTm tag recLvls) (.recTm tag recLvls)
                                          (recType tag d recLvls) spine canSpine ty with
                                    | false => rw [hMatch] at hio; cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
                                    | true =>
                                      rw [hMatch] at hio; dsimp only at hio
                                      have hpLen : params.length = d.params.length := by
                                        have aux : ∀ {α : Type} (n : Nat) (xs : List α), n ≤ xs.length → (listTake n xs).length = n := by
                                          intro α n; induction n with
                                          | zero => intro _ _; rfl
                                          | succ n ihn =>
                                            intro xs hle; cases xs with
                                            | nil => exact (Nat.not_succ_le_zero _ hle).elim
                                            | cons _ xs => exact congrArg Nat.succ (ihn xs (Nat.le_of_succ_le_succ hle))
                                        exact aux d.params.length spine (by omega)
                                      have hmLen : minors.length = d.ctors.length := by
                                        have auxD : ∀ (n : Nat) (xs : List DTm), (listDropDTm n xs).length = xs.length - n := by
                                          intro n; induction n with
                                          | zero => intro xs; simp [listDropDTm]
                                          | succ n ihd =>
                                            intro xs; cases xs with
                                            | nil => simp [listDropDTm]
                                            | cons _ xs => simp [listDropDTm, ihd]
                                        have auxT : ∀ {α : Type} (n : Nat) (xs : List α), n ≤ xs.length → (listTake n xs).length = n := by
                                          intro α n; induction n with
                                          | zero => intro _ _; rfl
                                          | succ n ihn =>
                                            intro xs hle; cases xs with
                                            | nil => exact (Nat.not_succ_le_zero _ hle).elim
                                            | cons _ xs => exact congrArg Nat.succ (ihn xs (Nat.le_of_succ_le_succ hle))
                                        exact auxT d.ctors.length (listDropDTm (d.params.length + 1) spine)
                                          (by rw [auxD, hSpLen]; omega)
                                      have hfLen : fields.length = c.fields.length := by
                                        have auxD : ∀ (n : Nat) (xs : List DTm), (listDropDTm n xs).length = xs.length - n := by
                                          intro n; induction n with
                                          | zero => intro xs; simp [listDropDTm]
                                          | succ n ihd =>
                                            intro xs; cases xs with
                                            | nil => simp [listDropDTm]
                                            | cons _ xs => simp [listDropDTm, ihd]
                                        rw [auxD, hcLen]; omega
                                      have hLhsEq : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
                                          semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ lhsCan := by
                                        intro ρ hs'
                                        cases heqL : dTmEqBool (.app fn arg) lhsCan with
                                        | true => rw [dTmEqBoolSound heqL]
                                        | false =>
                                          rw [heqL, Bool.false_or] at hMatch
                                          have hRecD : DHasType env sig WallMask.li Γ (.recTm tag recLvls) (recType tag d recLvls) :=
                                            .recTm tag recLvls d hdE hRecLen
                                          have hSpEq := dCheckConvSpineDirectSound he heT hs hsD ih hΓ hCtx
                                            (f₁ := .recTm tag recLvls) (f₂ := .recTm tag recLvls)
                                            hRecTy2 hSp1 hCanSpine1 htyOk (dHasTypeValidType he heT hs hsD hΓ hRecD)
                                            (fun ρ'' _ => ⟨rfl, by
                                              rw [semTmClosed0 T (fun _ => 0) _ ρ'' (recTypeClosed (hM.indWf tag d hdE) recLvls)]
                                              exact hM.recMem (fun _ => 0) tag recLvls d hdE hRecLen hRecOk⟩)
                                            hMatch ρ hs'
                                          rw [hAppUnapp] at hSpEq
                                          exact hSpEq
                                      have hRetTy2 := tmLevelsLe1ToTy2 hRetTy1
                                      have hIotaEq : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
                                          semTm T (fun _ => 0) ρ lhsCan = semTm T (fun _ => 0) ρ rhs := fun ρ hs' =>
                                        semIotaEq hM tag ci d c recLvls params motive minors fields hdE hgc
                                          hRecLen hpLen hmLen hfLen hRecOk
                                          (ih.checkSound Γ lhsCan retTy hΓ hCtx hLhsCan1 hRetTy2 hChkLhs ρ hs')
                                          (ih.checkSound Γ rhs retTy hΓ hCtx hRhs1 hRetTy2 hChkRhs ρ hs')
                                      have hRhsSem : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
                                          semTm T (fun _ => 0) ρ rhs ∈ semTm T (fun _ => 0) ρ ty := fun ρ hs' =>
                                        dConvTypeDirectSound he heT hs hsD ih hΓ hCtx (.inr hRetTy2) htyOk hConvRet ρ hs' ▸
                                          semTypedMem (ih.checkSound Γ rhs retTy hΓ hCtx hRhs1 hRetTy2 hChkRhs ρ hs')
                                      have hRhsD : DHasType env sig WallMask.li Γ rhs ty := by
                                        have hRetD := dSortOfFuelSound he heT hs hsD hΓ hsRet
                                        have hRhsRetD := dCheckFuelSound he heT hs hsD hΓ ⟨lRet, hRetD⟩ hChkRhs
                                        have hConvD := dConvTypeSoundLocal
                                          (fun X l => dSortOfFuelSound he heT hs hsD hΓ)
                                          (fun a b U ha' hb' => dConvFuelSound he heT hs hsD hΓ ha' hb') hConvRet
                                        exact dTypeChainApply hRhsRetD hConvD
                                      have ⟨ht'2, ht'1, hEqR⟩ := ih.whnfSound Γ rhs ty t' hΓ hCtx
                                        (tmLevelsLe1ToTy2 hRhs1) htyOk hRhsD hRhsSem hio
                                      exact ⟨ht'2, fun _ => ht'1 hRhs1, fun ρ hs' =>
                                        (hLhsEq ρ hs').trans ((hIotaEq ρ hs').trans (hEqR ρ hs'))⟩
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | recTm _ _ => cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
            | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ => cases Option.some.inj hio; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
        cases hfn : dInferFuel env sig WallMask.li Γ fuel fn with
        | none => rw [hfn] at hnl; exact hTryIota hnl
        | some fty =>
          rw [hfn] at hnl; dsimp only at hnl
          cases hwFn : dWhnfFuel env sig WallMask.li Γ fuel fn fty with
          | none => rw [hwFn] at hnl; exact hTryIota hnl
          | some fn' =>
            rw [hwFn] at hnl; dsimp only at hnl
            cases heqFn : dTmEqBool fn fn' with
            | true => rw [heqFn] at hnl; exact hTryIota hnl
            | false =>
              rw [heqFn] at hnl; dsimp only at hnl
              cases hpi : dWhnfToPi (dSortOfFuel env sig WallMask.li Γ fuel)
                  (dWhnfFuel env sig WallMask.li Γ fuel) fty with
              | none => rw [hpi] at hnl; exact hTryIota hnl
              | some dc =>
                cases dc with
                | mk A B =>
                  rw [hpi] at hnl; dsimp only at hnl
                  cases hAC : dCheckFuel env sig WallMask.li Γ fuel arg A &&
                      dConvType (dSortOfFuel env sig WallMask.li Γ fuel)
                        (dConvFuel env sig WallMask.li Γ fuel) (substTop arg B) ty with
                  | false => rw [hAC] at hnl; exact hTryIota hnl
                  | true =>
                    rw [hAC] at hnl; dsimp only at hnl
                    have ⟨hChkArg, hConvSub⟩ := boolAndTrue hAC
                    have ⟨_, hFty2Of1, hFnSem⟩ := ih.inferSound Γ fn fty hΓ hCtx (tmLevelsLe1ToTy2 hfn1) hfn
                    have hFnD := dInferFuelSound he heT hs hsD hΓ hfn
                    have ⟨_, hFn'1Of, hFnEq⟩ := ih.whnfSound Γ fn fty fn' hΓ hCtx (tmLevelsLe1ToTy2 hfn1)
                      (.inr (hFty2Of1 hfn1)) hFnD (fun ρ hs' => semTypedMem (hFnSem ρ hs')) hwFn
                    have hApp'1 : tmLevelsLe 1 (.app fn' arg) = true := boolAndIntro (hFn'1Of hfn1) harg1
                    have ⟨_, _, _, hChF, l₁, _, hDomD, _⟩ :=
                      dWhnfToPiDirectSound he heT hs hsD ih hΓ hCtx (hFty2Of1 hfn1) (dHasTypeValidType he heT hs hsD hΓ hFnD) hpi
                    have hFn'D := (dWhnfFuelSound he heT hs hsD hΓ hFnD hwFn).2
                    have hArgD := dCheckFuelSound he heT hs hsD hΓ ⟨l₁, hDomD⟩ hChkArg
                    have hConvSubD := dConvTypeSoundLocal
                      (fun X l => dSortOfFuelSound he heT hs hsD hΓ)
                      (fun a b U ha' hb' => dConvFuelSound he heT hs hsD hΓ ha' hb') hConvSub
                    have hApp'D : DHasType env sig WallMask.li Γ (.app fn' arg) ty :=
                      dTypeChainApply (.app (dTypeChainApply hFn'D hChF) hArgD) hConvSubD
                    have hAppEq : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
                        semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ (.app fn' arg) :=
                      fun ρ hs' => by change zApp _ _ = zApp _ _; rw [hFnEq ρ hs']
                    have ⟨ht'2, ht'1, hEqRest⟩ := ih.whnfSound Γ (.app fn' arg) ty t' hΓ hCtx
                      (tmLevelsLe1ToTy2 hApp'1) htyOk hApp'D (fun ρ hs' => hAppEq ρ hs' ▸ htSem ρ hs') hnl
                    exact ⟨ht'2, fun _ => ht'1 hApp'1, fun ρ hs' => (hAppEq ρ hs').trans (hEqRest ρ hs')⟩
      cases fn with
      | lam A body =>
        dsimp only at h
        have ⟨hA1, hBody1⟩ := boolAndTrue hfn1
        cases hsA : dSortOfFuel env sig WallMask.li Γ fuel A with
        | none => rw [hsA] at h; cases Option.some.inj h; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
        | some lA =>
          rw [hsA] at h; dsimp only at h
          cases hb : dInferFuel env sig WallMask.li (.bind A :: Γ) fuel body with
          | none => rw [hb] at h; cases Option.some.inj h; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
          | some B =>
            rw [hb] at h; dsimp only at h
            cases harg : dCheckFuel env sig WallMask.li Γ fuel arg A with
            | false => rw [harg] at h; cases Option.some.inj h; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
            | true =>
              rw [harg] at h; dsimp only at h
              cases hct : dConvType (dSortOfFuel env sig WallMask.li Γ fuel)
                  (dConvFuel env sig WallMask.li Γ fuel) (substTop arg B) ty with
              | false => rw [hct] at h; cases Option.some.inj h; exact ⟨ht2, fun _ => hApp1, fun _ _ => rfl⟩
              | true =>
                rw [hct] at h; dsimp only at h
                have hSub1 : tmLevelsLe 1 (substTop arg body) = true := tmLevelsLeSubst 0 harg1 hBody1
                have hAD := dSortOfFuelSound he heT hs hsD hΓ hsA
                have hBodyD := dInferFuelSound he heT hs hsD (.bind hΓ hAD) hb
                have hArgD := dCheckFuelSound he heT hs hsD hΓ ⟨lA, hAD⟩ harg
                have hConvD := dConvTypeSoundLocal
                  (fun X l => dSortOfFuelSound he heT hs hsD hΓ)
                  (fun a b U ha' hb' => dConvFuelSound he heT hs hsD hΓ ha' hb') hct
                have hSubD : DHasType env sig WallMask.li Γ (substTop arg body) ty :=
                  dTypeChainApply (dSubstTopPreservesTyping he hs hBodyD hArgD) hConvD
                have hBeta : ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
                    semTm T (fun _ => 0) ρ (.app (.lam A body) arg) = semTm T (fun _ => 0) ρ (substTop arg body) :=
                  fun ρ hs' => (zBeta (semTypedMem (ih.checkSound Γ arg A hΓ hCtx harg1 (tmLevelsLe1ToTy2 hA1) harg ρ hs'))).trans
                    (semTmSubstTop T (fun _ => 0) ρ arg body).symm
                have ⟨ht'2, ht'1, hEqS⟩ := ih.whnfSound Γ (substTop arg body) ty t' hΓ hCtx
                  (tmLevelsLe1ToTy2 hSub1) htyOk hSubD (fun ρ hs' => hBeta ρ hs' ▸ htSem ρ hs') h
                exact ⟨ht'2, fun _ => ht'1 hSub1, fun ρ hs' => (hBeta ρ hs').trans (hEqS ρ hs')⟩
      | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNonLam h
    | sort _ | pi _ _ | lam _ _ | ind _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
      unfold dWhnfFuel at h; cases Option.some.inj h; exact ⟨ht2, fun h1 => h1, fun _ _ => rfl⟩
  -- 5. dConvFuel
  · intro Γ a b U hΓ hCtx hLvls haD hbD haSem hbSem h ρ hsat
    have ha2 : tyLvlsLe2 a = true := by
      cases hLvls with
      | inl h1 => obtain ⟨_, _, _, ha2', _⟩ := h1; exact ha2'
      | inr h2 => exact tmLevelsLe1ToTy2 h2.2.1
    have hb2 : tyLvlsLe2 b = true := by
      cases hLvls with
      | inl h1 => obtain ⟨_, _, _, _, hb2'⟩ := h1; exact hb2'
      | inr h2 => exact tmLevelsLe1ToTy2 h2.2.2
    have htyOk : (∃ l, U = .sort l ∧ evalLevel (fun _ => 0) l ≤ 3) ∨ tyLvlsLe2 U = true := by
      cases hLvls with
      | inl h1 => obtain ⟨l0, hEqU, hl0, _, _⟩ := h1; exact .inl ⟨l0, hEqU, hl0⟩
      | inr h2 => exact .inr h2.1
    unfold dConvFuel at h
    cases heq : dTmEqBool a b with
    | true => rw [dTmEqBoolSound heq]
    | false =>
      rw [heq] at h; dsimp only at h
      split at h
      · rename_i hlazy
        cases hua : unappDTm a with
        | mk ha0 spa =>
          cases hub : unappDTm b with
          | mk hb0 spb =>
            rw [hua, hub] at hlazy
            have haE := appListUnappDTm a; rw [hua] at haE
            have hbE := appListUnappDTm b; rw [hub] at hbE
            cases ha0 with
            | const id₁ ls₁ =>
              cases hb0 with
              | const id₂ ls₂ =>
                dsimp only at hlazy
                cases hid : natEqBool id₁ id₂ with
                | false => rw [hid] at hlazy; exact Bool.noConfusion hlazy
                | true =>
                  rw [hid] at hlazy; dsimp only at hlazy
                  have hidEq := natEqBoolTrue hid; subst hidEq
                  cases hty : sig.tyOf id₁ with
                  | none => rw [hty] at hlazy; exact Bool.noConfusion hlazy
                  | some cty =>
                    rw [hty] at hlazy; dsimp only at hlazy
                    cases hc : natEqBool ls₁.length (sig.arity id₁) &&
                        wallLeBool (sig.wallOf id₁) WallMask.li &&
                        levelListEqDec ls₁ ls₂ with
                    | false => rw [hc] at hlazy; exact Bool.noConfusion hlazy
                    | true =>
                      rw [hc] at hlazy; dsimp only at hlazy
                      have ⟨h12, hll⟩ := boolAndTrue hc
                      have ⟨hlen, hwl⟩ := boolAndTrue h12
                      have ha1 : tmLevelsLe 1 a = true := by
                        rw [← haE] at ha2 ⊢
                        cases spa with
                        | nil => exact ha2
                        | cons _ _ =>
                          cases hApp : appList (.const id₁ ls₁) (_ :: _) with
                          | app _ _ => rw [hApp] at ha2; exact ha2
                          | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _
                          | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
                            exfalso
                            have aux : ∀ h x xs, ∃ f g, appList h (x :: xs) = .app f g := by
                              intro h x xs; induction xs generalizing h x with
                              | nil => exact ⟨h, x, rfl⟩
                              | cons y ys ihy => exact ihy (.app h x) y
                            obtain ⟨f, g, hfg⟩ := aux (.const id₁ ls₁) _ _
                            rw [hfg] at hApp; cases hApp
                      have hb1 : tmLevelsLe 1 b = true := by
                        rw [← hbE] at hb2 ⊢
                        cases spb with
                        | nil => exact hb2
                        | cons _ _ =>
                          cases hApp : appList (.const id₁ ls₂) (_ :: _) with
                          | app _ _ => rw [hApp] at hb2; exact hb2
                          | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _
                          | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
                            exfalso
                            have aux : ∀ h x xs, ∃ f g, appList h (x :: xs) = .app f g := by
                              intro h x xs; induction xs generalizing h x with
                              | nil => exact ⟨h, x, rfl⟩
                              | cons y ys ihy => exact ihy (.app h x) y
                            obtain ⟨f, g, hfg⟩ := aux (.const id₁ ls₂) _ _
                            rw [hfg] at hApp; cases hApp
                      have ⟨hls1, hspa1⟩ := (tmLevelsLeAppList (k := 1)).mp (haE ▸ ha1)
                      have ⟨_, hspb1⟩ := (tmLevelsLeAppList (k := 1)).mp (hbE ▸ hb1)
                      have ⟨hok, hCTy2, _⟩ := hSmall.constInst id₁ ls₁ (natEqBoolTrue hlen) hls1
                      have hC1D : DHasType env sig WallMask.li Γ (.const id₁ ls₁) (instUnivTm (levelAt ls₁) cty) :=
                        .const id₁ ls₁ cty hty (natEqBoolTrue hlen) (wallLeBoolSound hwl)
                      have hSp := dCheckConvSpineDirectSound he heT hs hsD ih hΓ hCtx
                        (f₁ := .const id₁ ls₁) (f₂ := .const id₁ ls₂)
                        (hCTy2 cty hty) hspa1 hspb1 htyOk (dHasTypeValidType he heT hs hsD hΓ hC1D)
                        (fun ρ' _ => ⟨congrArg (T.constVal id₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                          rw [semTmClosed0 T (fun _ => 0) _ ρ' (instUnivClosed (levelAt ls₁) 0 cty (hM.constClosedTy id₁ cty hty))]
                          exact hM.constMem (fun _ => 0) id₁ ls₁ cty hty (natEqBoolTrue hlen) (wallLeLiEq hwl) hok⟩)
                        hlazy ρ hsat
                      rw [← haE, ← hbE]; exact hSp
              | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
            | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
      · cases hwa : dWhnfFuel env sig WallMask.li Γ fuel a U with
        | none => rw [hwa] at h; exact Bool.noConfusion h
        | some aW =>
          cases hwb : dWhnfFuel env sig WallMask.li Γ fuel b U with
          | none => rw [hwa, hwb] at h; exact Bool.noConfusion h
          | some bW =>
            rw [hwa, hwb] at h; dsimp only at h
            have ⟨haW2, haW1Of, hEqA⟩ := ih.whnfSound Γ a U aW hΓ hCtx ha2 htyOk haD haSem hwa
            have ⟨hbW2, hbW1Of, hEqB⟩ := ih.whnfSound Γ b U bW hΓ hCtx hb2 htyOk hbD hbSem hwb
            have haWD := (dWhnfFuelSound he heT hs hsD hΓ haD hwa).2
            have hbWD := (dWhnfFuelSound he heT hs hsD hΓ hbD hwb).2
            cases heqW : dTmEqBool aW bW with
            | true => rw [hEqA ρ hsat, hEqB ρ hsat, dTmEqBoolSound heqW]
            | false =>
              rw [heqW] at h; dsimp only at h
              split at h
              · cases hpi : dWhnfToPi (dSortOfFuel env sig WallMask.li Γ fuel)
                    (dWhnfFuel env sig WallMask.li Γ fuel) U with
                | none => rw [hpi] at h; exact Bool.noConfusion h
                | some dc =>
                  cases dc with
                  | mk dom cod =>
                    rw [hpi] at h; dsimp only at h
                    have ⟨hty2, ha1, hb1⟩ : tyLvlsLe2 U = true ∧ tmLevelsLe 1 a = true ∧ tmLevelsLe 1 b = true := by
                      cases hLvls with
                      | inr h2 => exact h2
                      | inl h1 =>
                        obtain ⟨l0, hEqTy, _⟩ := h1
                        subst hEqTy
                        exact (dWhnfToPiNotSort hpi).elim
                    have ⟨hDom1, hCod2, hPiEq, hChT, _, _, hDomD, _⟩ :=
                      dWhnfToPiDirectSound he heT hs hsD ih hΓ hCtx hty2 (dHasTypeValidType he heT hs hsD hΓ haD) hpi
                    have haW1 := haW1Of ha1
                    have hbW1 := hbW1Of hb1
                    have haWAppD : DHasType env sig WallMask.li (.bind dom :: Γ) (.app (shift 1 0 aW) (.var 0)) cod := by
                      have hw1 := dWeakeningHead he hs (e := .bind dom) (dTypeChainApply haWD hChT)
                      have h1 : DHasType env sig WallMask.li (.bind dom :: Γ) (.app (shift 1 0 aW) (.var 0))
                          (substTop (.var 0) (shift 1 1 cod)) := .app hw1 (.var rfl)
                      rw [substTopShift11] at h1; exact h1
                    have hbWAppD : DHasType env sig WallMask.li (.bind dom :: Γ) (.app (shift 1 0 bW) (.var 0)) cod := by
                      have hw1 := dWeakeningHead he hs (e := .bind dom) (dTypeChainApply hbWD hChT)
                      have h1 : DHasType env sig WallMask.li (.bind dom :: Γ) (.app (shift 1 0 bW) (.var 0))
                          (substTop (.var 0) (shift 1 1 cod)) := .app hw1 (.var rfl)
                      rw [substTopShift11] at h1; exact h1
                    have haWAppSem : ∀ ρ', SemCtxSat T (fun _ => 0) (.bind dom :: Γ) ρ' →
                        semTm T (fun _ => 0) ρ' (.app (shift 1 0 aW) (.var 0)) ∈ semTm T (fun _ => 0) ρ' cod := by
                      intro ρ' hs'; cases ρ' with
                      | nil => exact hs'.elim
                      | cons x xs =>
                        change zApp (semTm T (fun _ => 0) (x :: xs) (shift 1 0 aW)) x ∈ _
                        rw [semTmShift1]
                        exact zApp_mem (hPiEq xs hs'.2 ▸ hEqA xs hs'.2 ▸ haSem xs hs'.2) hs'.1
                    have hbWAppSem : ∀ ρ', SemCtxSat T (fun _ => 0) (.bind dom :: Γ) ρ' →
                        semTm T (fun _ => 0) ρ' (.app (shift 1 0 bW) (.var 0)) ∈ semTm T (fun _ => 0) ρ' cod := by
                      intro ρ' hs'; cases ρ' with
                      | nil => exact hs'.elim
                      | cons x xs =>
                        change zApp (semTm T (fun _ => 0) (x :: xs) (shift 1 0 bW)) x ∈ _
                        rw [semTmShift1]
                        exact zApp_mem (hPiEq xs hs'.2 ▸ hEqB xs hs'.2 ▸ hbSem xs hs'.2) hs'.1
                    have hBodyEq := ih.convSound (.bind dom :: Γ)
                      (.app (shift 1 0 aW) (.var 0)) (.app (shift 1 0 bW) (.var 0)) cod
                      (.bind hΓ hDomD) ⟨tmLevelsLe1ToTy2 hDom1, hCtx⟩
                      (.inr ⟨hCod2, boolAndIntro (tmLevelsLeShift 1 0 haW1) rfl, boolAndIntro (tmLevelsLeShift 1 0 hbW1) rfl⟩)
                      haWAppD hbWAppD haWAppSem hbWAppSem h
                    have haWPi : semTm T (fun _ => 0) ρ aW ∈
                        zPi (semTm T (fun _ => 0) ρ dom) (fun x => semTm T (fun _ => 0) (x :: ρ) cod) :=
                      hPiEq ρ hsat ▸ hEqA ρ hsat ▸ haSem ρ hsat
                    have hbWPi : semTm T (fun _ => 0) ρ bW ∈
                        zPi (semTm T (fun _ => 0) ρ dom) (fun x => semTm T (fun _ => 0) (x :: ρ) cod) :=
                      hPiEq ρ hsat ▸ hEqB ρ hsat ▸ hbSem ρ hsat
                    rw [hEqA ρ hsat, hEqB ρ hsat, ← zEta haWPi, ← zEta hbWPi]
                    apply zLam_congr
                    intro x hx
                    have h1 := hBodyEq (x :: ρ) ⟨hx, hsat⟩
                    change zApp (semTm T (fun _ => 0) (x :: ρ) (shift 1 0 aW)) x =
                           zApp (semTm T (fun _ => 0) (x :: ρ) (shift 1 0 bW)) x at h1
                    rw [semTmShift1, semTmShift1] at h1; exact h1
              · have hNotSortPi : ∀ (u : DTm) (h0 : DTm) (sp : List DTm),
                    appList h0 sp = u → tyLvlsLe2 u = true →
                    (∀ l, h0 ≠ .sort l) → (∀ A B, h0 ≠ .pi A B) → tmLevelsLe 1 u = true := by
                  intro u h0 sp heq hu2 hns hnp
                  rw [← heq] at hu2 ⊢
                  cases sp with
                  | nil =>
                    cases h0 with
                    | sort l => exact (hns l rfl).elim
                    | pi A B => exact (hnp A B rfl).elim
                    | var _ | const _ _ | ind _ _ | lam _ _ | app _ _
                    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hu2
                  | cons x xs =>
                    have aux : ∀ hd y ys, ∃ f g, appList hd (y :: ys) = .app f g := by
                      intro hd y ys; induction ys generalizing hd y with
                      | nil => exact ⟨hd, y, rfl⟩
                      | cons z zs ihz => exact ihz (.app hd y) z
                    obtain ⟨f, g, hfg⟩ := aux h0 x xs
                    rw [hfg] at hu2 ⊢; exact hu2
                have hNeutral :
                    (match unappDTm aW, unappDTm bW with
                     | (.var k₁, sp₁), (.var k₂, sp₂) =>
                       match natEqBool k₁ k₂ with
                       | false => false
                       | true =>
                         match lookupTy Γ k₁ with
                         | none => false
                         | some hTy =>
                           dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                             (dWhnfFuel env sig WallMask.li Γ fuel)
                             (dCheckFuel env sig WallMask.li Γ fuel)
                             (dConvFuel env sig WallMask.li Γ fuel)
                             (.var k₁) (.var k₁) hTy sp₁ sp₂ U
                     | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
                       match natEqBool id₁ id₂ with
                       | false => false
                       | true =>
                         match sig.tyOf id₁ with
                         | none => false
                         | some ty =>
                           match natEqBool ls₁.length (sig.arity id₁) &&
                               wallLeBool (sig.wallOf id₁) WallMask.li &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                               (dWhnfFuel env sig WallMask.li Γ fuel)
                               (dCheckFuel env sig WallMask.li Γ fuel)
                               (dConvFuel env sig WallMask.li Γ fuel)
                               (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ U
                     | (.ind t₁ ls₁, sp₁), (.ind t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                               (dWhnfFuel env sig WallMask.li Γ fuel)
                               (dCheckFuel env sig WallMask.li Γ fuel)
                               (dConvFuel env sig WallMask.li Γ fuel)
                               (.ind t₁ ls₁) (.ind t₁ ls₂) (indArity d ls₁) sp₁ sp₂ U
                     | (.ctor t₁ c₁ ls₁, sp₁), (.ctor t₂ c₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match getCtorDesc d.ctors c₁ with
                           | none => false
                           | some c =>
                             match natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                             | false => false
                             | true =>
                               dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                                 (dWhnfFuel env sig WallMask.li Γ fuel)
                                 (dCheckFuel env sig WallMask.li Γ fuel)
                                 (dConvFuel env sig WallMask.li Γ fuel)
                                 (.ctor t₁ c₁ ls₁) (.ctor t₁ c₁ ls₂) (ctorType t₁ d c ls₁) sp₁ sp₂ U
                     | (.recTm t₁ ls₁, sp₁), (.recTm t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length (recLevelArity d) && levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuel env sig WallMask.li Γ fuel)
                               (dWhnfFuel env sig WallMask.li Γ fuel)
                               (dCheckFuel env sig WallMask.li Γ fuel)
                               (dConvFuel env sig WallMask.li Γ fuel)
                               (.recTm t₁ ls₁) (.recTm t₁ ls₂) (recType t₁ d ls₁) sp₁ sp₂ U
                     | _, _ => false) = true →
                    semTm T (fun _ => 0) ρ aW = semTm T (fun _ => 0) ρ bW := by
                  intro hneu
                  cases hua : unappDTm aW with
                  | mk ha0 spa =>
                    cases hub : unappDTm bW with
                    | mk hb0 spb =>
                      rw [hua, hub] at hneu
                      have haE := appListUnappDTm aW; rw [hua] at haE
                      have hbE := appListUnappDTm bW; rw [hub] at hbE
                      cases ha0 with
                      | var k₁ =>
                        cases hb0 with
                        | var k₂ =>
                          dsimp only at hneu
                          cases hk : natEqBool k₁ k₂ with
                          | false => rw [hk] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [hk] at hneu; dsimp only at hneu
                            have hkEq := natEqBoolTrue hk; subst hkEq
                            cases hlu : lookupTy Γ k₁ with
                            | none => rw [hlu] at hneu; exact Bool.noConfusion hneu
                            | some hTy =>
                              rw [hlu] at hneu; dsimp only at hneu
                              have ⟨_, hspa1⟩ := (tmLevelsLeAppList (k := 1)).mp (haE ▸ hNotSortPi aW (.var k₁) spa haE haW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                              have ⟨_, hspb1⟩ := (tmLevelsLeAppList (k := 1)).mp (hbE ▸ hNotSortPi bW (.var k₁) spb hbE hbW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                              have hVD : DHasType env sig WallMask.li Γ (.var k₁) hTy := .var hlu
                              have hSp := dCheckConvSpineDirectSound he heT hs hsD ih hΓ hCtx
                                (f₁ := .var k₁) (f₂ := .var k₁)
                                (ctxLvlsOkLookupTy hCtx hlu) hspa1 hspb1 htyOk (dHasTypeValidType he heT hs hsD hΓ hVD)
                                (fun ρ' hs' => ⟨rfl, semCtxSatLookupTy hs' hlu⟩) hneu ρ hsat
                              rw [← haE, ← hbE]; exact hSp
                        | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | const id₁ ls₁ =>
                        cases hb0 with
                        | const id₂ ls₂ =>
                          dsimp only at hneu
                          cases hid : natEqBool id₁ id₂ with
                          | false => rw [hid] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [hid] at hneu; dsimp only at hneu
                            have hidEq := natEqBoolTrue hid; subst hidEq
                            cases hty : sig.tyOf id₁ with
                            | none => rw [hty] at hneu; exact Bool.noConfusion hneu
                            | some cty =>
                              rw [hty] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length (sig.arity id₁) &&
                                  wallLeBool (sig.wallOf id₁) WallMask.li && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h12, hll⟩ := boolAndTrue hc
                                have ⟨hlen, hwl⟩ := boolAndTrue h12
                                have ⟨hls1, hspa1⟩ := (tmLevelsLeAppList (k := 1)).mp (haE ▸ hNotSortPi aW (.const id₁ ls₁) spa haE haW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                have ⟨_, hspb1⟩ := (tmLevelsLeAppList (k := 1)).mp (hbE ▸ hNotSortPi bW (.const id₁ ls₂) spb hbE hbW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                have ⟨hok, hCTy2, _⟩ := hSmall.constInst id₁ ls₁ (natEqBoolTrue hlen) hls1
                                have hC1D : DHasType env sig WallMask.li Γ (.const id₁ ls₁) (instUnivTm (levelAt ls₁) cty) :=
                                  .const id₁ ls₁ cty hty (natEqBoolTrue hlen) (wallLeBoolSound hwl)
                                have hSp := dCheckConvSpineDirectSound he heT hs hsD ih hΓ hCtx
                                  (f₁ := .const id₁ ls₁) (f₂ := .const id₁ ls₂)
                                  (hCTy2 cty hty) hspa1 hspb1 htyOk (dHasTypeValidType he heT hs hsD hΓ hC1D)
                                  (fun ρ' _ => ⟨congrArg (T.constVal id₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (instUnivClosed (levelAt ls₁) 0 cty (hM.constClosedTy id₁ cty hty))]
                                    exact hM.constMem (fun _ => 0) id₁ ls₁ cty hty (natEqBoolTrue hlen) (wallLeLiEq hwl) hok⟩)
                                  hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp
                        | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | ind t₁ ls₁ =>
                        cases hb0 with
                        | ind t₂ ls₂ =>
                          dsimp only at hneu
                          cases ht1 : natEqBool t₁ t₂ with
                          | false => rw [ht1] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [ht1] at hneu; dsimp only at hneu
                            have htEq := natEqBoolTrue ht1; subst htEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨hlen, hll⟩ := boolAndTrue hc
                                have ⟨hls1, hspa1⟩ := (tmLevelsLeAppList (k := 1)).mp (haE ▸ hNotSortPi aW (.ind t₁ ls₁) spa haE haW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                have ⟨_, hspb1⟩ := (tmLevelsLeAppList (k := 1)).mp (hbE ▸ hNotSortPi bW (.ind t₁ ls₂) spb hbE hbW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                have ⟨hok, hAr2, _⟩ := hSmall.indInst t₁ d ls₁ hd (natEqBoolTrue hlen) hls1
                                have hI1D : DHasType env sig WallMask.li Γ (.ind t₁ ls₁) (indArity d ls₁) :=
                                  .ind t₁ ls₁ d hd (natEqBoolTrue hlen)
                                have hSp := dCheckConvSpineDirectSound he heT hs hsD ih hΓ hCtx
                                  (f₁ := .ind t₁ ls₁) (f₂ := .ind t₁ ls₂)
                                  hAr2 hspa1 hspb1 htyOk (dHasTypeValidType he heT hs hsD hΓ hI1D)
                                  (fun ρ' _ => ⟨congrArg (T.indVal t₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (indArityClosed (hM.indWf t₁ d hd) ls₁)]
                                    exact hM.indMem (fun _ => 0) t₁ ls₁ d hd (natEqBoolTrue hlen) hok⟩)
                                  hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp
                        | var _ | sort _ | const _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | ctor t₁ c₁ ls₁ =>
                        cases hb0 with
                        | ctor t₂ c₂ ls₂ =>
                          dsimp only at hneu
                          cases htc : natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                          | false => rw [htc] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [htc] at hneu; dsimp only at hneu
                            have ⟨ht1, hc1⟩ := boolAndTrue htc
                            have htEq := natEqBoolTrue ht1; subst htEq
                            have hcEq := natEqBoolTrue hc1; subst hcEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hgc : getCtorDesc d.ctors c₁ with
                              | none => rw [hgc] at hneu; exact Bool.noConfusion hneu
                              | some c =>
                                rw [hgc] at hneu; dsimp only at hneu
                                cases hc : natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                                | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                                | true =>
                                  rw [hc] at hneu; dsimp only at hneu
                                  have ⟨hlen, hll⟩ := boolAndTrue hc
                                  have ⟨hls1, hspa1⟩ := (tmLevelsLeAppList (k := 1)).mp (haE ▸ hNotSortPi aW (.ctor t₁ c₁ ls₁) spa haE haW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                  have ⟨_, hspb1⟩ := (tmLevelsLeAppList (k := 1)).mp (hbE ▸ hNotSortPi bW (.ctor t₁ c₁ ls₂) spb hbE hbW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                  have ⟨hok, _, hCtors⟩ := hSmall.indInst t₁ d ls₁ hd (natEqBoolTrue hlen) hls1
                                  have hK1D : DHasType env sig WallMask.li Γ (.ctor t₁ c₁ ls₁) (ctorType t₁ d c ls₁) :=
                                    .ctor t₁ c₁ ls₁ d c hd hgc (natEqBoolTrue hlen)
                                  have hSp := dCheckConvSpineDirectSound he heT hs hsD ih hΓ hCtx
                                    (f₁ := .ctor t₁ c₁ ls₁) (f₂ := .ctor t₁ c₁ ls₂)
                                    (hCtors c (getCtorDescMem hgc)).1 hspa1 hspb1 htyOk (dHasTypeValidType he heT hs hsD hΓ hK1D)
                                    (fun ρ' _ => ⟨congrArg (T.ctorVal t₁ c₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                      rw [semTmClosed0 T (fun _ => 0) _ ρ' (ctorTypeClosed (hM.indWf t₁ d hd) hgc ls₁)]
                                      exact hM.ctorMem (fun _ => 0) t₁ c₁ ls₁ d c hd hgc (natEqBoolTrue hlen) hok⟩)
                                    hneu ρ hsat
                                  rw [← haE, ← hbE]; exact hSp
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | recTm t₁ ls₁ =>
                        cases hb0 with
                        | recTm t₂ ls₂ =>
                          dsimp only at hneu
                          cases ht1 : natEqBool t₁ t₂ with
                          | false => rw [ht1] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [ht1] at hneu; dsimp only at hneu
                            have htEq := natEqBoolTrue ht1; subst htEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length (recLevelArity d) && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨hlen, hll⟩ := boolAndTrue hc
                                have ⟨hls1, hspa1⟩ := (tmLevelsLeAppList (k := 1)).mp (haE ▸ hNotSortPi aW (.recTm t₁ ls₁) spa haE haW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                have ⟨_, hspb1⟩ := (tmLevelsLeAppList (k := 1)).mp (hbE ▸ hNotSortPi bW (.recTm t₁ ls₂) spb hbE hbW2 (fun _ h => nomatch h) (fun _ _ h => nomatch h))
                                have ⟨hok, hRTy2⟩ := hSmall.recInst t₁ d ls₁ hd (natEqBoolTrue hlen) hls1
                                have hR1D : DHasType env sig WallMask.li Γ (.recTm t₁ ls₁) (recType t₁ d ls₁) :=
                                  .recTm t₁ ls₁ d hd (natEqBoolTrue hlen)
                                have hSp := dCheckConvSpineDirectSound he heT hs hsD ih hΓ hCtx
                                  (f₁ := .recTm t₁ ls₁) (f₂ := .recTm t₁ ls₂)
                                  hRTy2 hspa1 hspb1 htyOk (dHasTypeValidType he heT hs hsD hΓ hR1D)
                                  (fun ρ' _ => ⟨congrArg (T.recVal t₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (recTypeClosed (hM.indWf t₁ d hd) ls₁)]
                                    exact hM.recMem (fun _ => 0) t₁ ls₁ d hd (natEqBoolTrue hlen) hok⟩)
                                  hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ => exact Bool.noConfusion hneu
                      | sort _ | pi _ _ | lam _ _ | app _ _ | letBind _ _ _ | fix _ _ =>
                        exact Bool.noConfusion hneu
                rw [hEqA ρ hsat, hEqB ρ hsat]
                cases aW with
                | sort l₁ =>
                  cases bW with
                  | sort l₂ =>
                    have ⟨hl, _⟩ := boolAndTrue h
                    exact congrArg zU (levelEqDecSound hl (fun _ => 0))
                  | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h
                | pi A₁ B₁ =>
                  cases bW with
                  | pi A₂ B₂ =>
                    dsimp only at h
                    have ⟨hA1_1, hB1_2⟩ := boolAndTrue haW2
                    have ⟨hA2_1, hB2_2⟩ := boolAndTrue hbW2
                    have hA1_2 := tmLevelsLe1ToTy2 hA1_1
                    have hA2_2 := tmLevelsLe1ToTy2 hA2_1
                    cases hs1 : dSortOfFuel env sig WallMask.li Γ fuel A₁ with
                    | none => rw [hs1] at h; exact Bool.noConfusion h
                    | some l₁ =>
                      cases hs2 : dSortOfFuel env sig WallMask.li Γ fuel A₂ with
                      | none => rw [hs1, hs2] at h; exact Bool.noConfusion h
                      | some l₁' =>
                        rw [hs1, hs2] at h; dsimp only at h
                        cases hAchk : levelEqDec l₁ l₁' && dConvFuel env sig WallMask.li Γ fuel A₁ A₂ (.sort l₁) with
                        | false => rw [hAchk] at h; exact Bool.noConfusion h
                        | true =>
                          rw [hAchk] at h; dsimp only at h
                          have ⟨hlA, hcvA⟩ := boolAndTrue hAchk
                          have hLvlA := levelEqDecSound hlA (fun _ => 0)
                          have ⟨hl1_3, _, hA1Sem⟩ := ih.sortSound Γ A₁ l₁ hΓ hCtx hA1_2 hs1
                          have ⟨_, _, hA2Sem⟩ := ih.sortSound Γ A₂ l₁' hΓ hCtx hA2_2 hs2
                          have hA1D := dSortOfFuelSound he heT hs hsD hΓ hs1
                          have hA2D : DHasType env sig WallMask.li Γ A₂ (.sort l₁) :=
                            .conv (dSortOfFuelSound he heT hs hsD hΓ hs2) (.sort l₁) (.symm (.sortLvl (levelEqDecSound hlA)))
                          have hEqDom := ih.convSound Γ A₁ A₂ (.sort l₁) hΓ hCtx (.inl ⟨l₁, rfl, hl1_3, hA1_2, hA2_2⟩)
                            hA1D hA2D hA1Sem
                            (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' A₂ ∈ zU (evalLevel (fun _ => 0) l₁); rw [hLvlA]; exact hA2Sem ρ' hs')
                            hcvA ρ hsat
                          cases hsB1 : dSortOfFuel env sig WallMask.li (.bind A₁ :: Γ) fuel B₁ with
                          | none => rw [hsB1] at h; exact Bool.noConfusion h
                          | some l₂ =>
                            cases hsB2 : dSortOfFuel env sig WallMask.li (.bind A₁ :: Γ) fuel B₂ with
                            | none => rw [hsB1, hsB2] at h; exact Bool.noConfusion h
                            | some l₂' =>
                              rw [hsB1, hsB2] at h; dsimp only at h
                              have ⟨hB12, _⟩ := boolAndTrue h
                              have ⟨hlB, hcvB⟩ := boolAndTrue hB12
                              have hLvlB := levelEqDecSound hlB (fun _ => 0)
                              have ⟨hl2_3, _, hB1Sem⟩ := ih.sortSound (.bind A₁ :: Γ) B₁ l₂ (.bind hΓ hA1D) ⟨hA1_2, hCtx⟩ hB1_2 hsB1
                              have ⟨_, _, hB2Sem⟩ := ih.sortSound (.bind A₁ :: Γ) B₂ l₂' (.bind hΓ hA1D) ⟨hA1_2, hCtx⟩ hB2_2 hsB2
                              have hB1D := dSortOfFuelSound he heT hs hsD (.bind hΓ hA1D) hsB1
                              have hB2D : DHasType env sig WallMask.li (.bind A₁ :: Γ) B₂ (.sort l₂) :=
                                .conv (dSortOfFuelSound he heT hs hsD (.bind hΓ hA1D) hsB2) (.sort l₂) (.symm (.sortLvl (levelEqDecSound hlB)))
                              have hEqCod := ih.convSound (.bind A₁ :: Γ) B₁ B₂ (.sort l₂) (.bind hΓ hA1D) ⟨hA1_2, hCtx⟩
                                (.inl ⟨l₂, rfl, hl2_3, hB1_2, hB2_2⟩) hB1D hB2D hB1Sem
                                (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' B₂ ∈ zU (evalLevel (fun _ => 0) l₂); rw [hLvlB]; exact hB2Sem ρ' hs')
                                hcvB
                              change zPi (semTm T (fun _ => 0) ρ A₁) (fun x => semTm T (fun _ => 0) (x :: ρ) B₁) =
                                     zPi (semTm T (fun _ => 0) ρ A₂) (fun x => semTm T (fun _ => 0) (x :: ρ) B₂)
                              rw [← hEqDom]
                              exact zPi_congr (fun x hx => hEqCod (x :: ρ) ⟨hx, hsat⟩)
                  | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h
                | fix _ _ =>
                  cases bW with
                  | fix _ _ => exact Bool.noConfusion h
                  | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h
                | var _ | const _ _ | ind _ _ | lam _ _ | app _ _
                | letBind _ _ _ | ctor _ _ _ | recTm _ _ => exact hNeutral h

private theorem semCheckDirectAtAll {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    (hSmall : SmallEnvSig1 env sig) (hM : SemModelOk T env sig) :
    ∀ fuel, SemCheckDirectAt T env sig fuel
  | 0 => semCheckDirectAtZero
  | fuel + 1 => semCheckDirectAtStep hEnv hSig hSmall hM (semCheckDirectAtAll hEnv hSig hSmall hM fuel)

/-- Direct semantic soundness of unmodified `XingDescCheck.dCheckFuel` over `SmallEnvSig1`
    pure-`WallMask.li` environments for level-`≤ 1` terms. -/
theorem dCheckFuelDirectSemSound {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    (hSmall : SmallEnvSig1 env sig)
    {fuel : Nat} {t ty : DTm}
    (ht : tmLevelsLe 1 t = true) (hty : tyLvlsLe2 ty = true)
    (h : dCheckFuel env sig WallMask.li [] fuel t ty = true) :
    SemTyped env (fullTables env sig hSig) (fun _ => 0) [] t
      (semTm (fullTables env sig hSig) (fun _ => 0) [] ty) :=
  (semCheckDirectAtAll hEnv hSig hSmall (fullTablesModelOk hEnv hSig) fuel).checkSound
    [] t ty .nil trivial ht hty h [] trivial

/-- **Theorem 2b (`xingCheckerConsistent`)**: Direct consistency of unmodified
    `XingDescCheck.dCheckFuel` under `PureLiEnvWf 3`, `PureLiSigWf 3`, and the additional
    `SmallEnvSig1` premise: for all `fuel` and all terms `t` with `tmLevelsLe 1 t = true`
    (evaluating explicit level arguments at `0`),
    `dCheckFuel env sig WallMask.li [] fuel t (.ind emptyTag []) = false`. -/
theorem xingCheckerConsistent {env : DescIndEnv} {sig : DSig} {emptyTag : Nat}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    (hSmall : SmallEnvSig1 env sig)
    (hFalse : env emptyTag = some descFalse) :
    ∀ fuel t, tmLevelsLe 1 t = true →
      dCheckFuel env sig WallMask.li [] fuel t (.ind emptyTag []) = false := by
  intro fuel t ht
  cases h : dCheckFuel env sig WallMask.li [] fuel t (.ind emptyTag []) with
  | false => rfl
  | true =>
    exfalso
    have hMem := semTypedMem (dCheckFuelDirectSemSound hEnv hSig hSmall ht rfl h)
    rw [semTmDescFalseEmpty hEnv hSig hFalse] at hMem
    exact zNotMemEmpty _ hMem

end Dao.Analysis.Logic.XingConsistency.CheckerDirect
