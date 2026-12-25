import Dao.Core.WenSemantics.XingDescCheck
import Dao.Analysis.Logic.AczelUniverse

/-!
# Relative Consistency of the Bounded Pure-Wall Descriptive Inductive Calculus

Establishes relative consistency of the pure-wall (`WallMask.li`, excluding `fix`), bounded
universe (`Sort 0..3`) fragment of the descriptive inductive calculus
(`XingDesc`, `XingDescTyping`, and `XingDescCheck`) by constructing a set-theoretic model inside
the quotiented Aczel universe `AczelUniverse.ZFCSet.{3}`.

The modeled fragment supports dependent parameter telescopes (`ParamTel`), dependent index
telescopes (`IdxTel`, e.g. `Eq`, `Trace`, `LTrace`), dependent constructor fields, curried
constructors and recursors, function `η`-equivalence, impredicative `Prop`, empty and
subsingleton large elimination (e.g. `False.rec`, `Eq.rec`, `And.rec`), small indexed
well-founded trees at `Type 0..2` (`Sort 1..3`), universe polymorphism for instantiations
staying within `Sort 0..3`, and both transparent (`isHidden = false`) and checked opaque
(`isHidden = true`) definitions under `WallMask.li`.

**Why the `Sort 0..3` bound is used.** This construction targets the fixed four-level cumulative
tower `zU 0 ∈ zU 1 ∈ zU 2 ∈ zU 3` inside `AczelUniverse.ZFCSet.{3}` (where `zU_mem_succ` holds
for `n ≤ 2`, modeling `Sort l : Sort (l + 1)` for `l ≤ 2`), rather than unbounded
`Sort n : Sort (n + 1)` for arbitrary `n : Nat` (modeling an unbounded universe tower would
require a stronger ambient hierarchy than a single fixed-level `ZFCSet.{3}` universe).
Accordingly, `DHasTypeBound 3` and `DEqTmBound 3` instantiate `DHasTypeVal` / `DEqTmVal` at the
all-zero parameter valuation `fun _ => 0` (evaluating free universe parameters at `0`, while
`semSoundTy` and `semSoundEq` handle arbitrary valuations given `DHasTypeVal` / `DEqTmVal`), with
one-way embeddings `dHasTypeBoundToDHasType` and `deqTmBoundToDEqTm` into unrestricted `DHasType` /
`DEqTm`. Likewise, `dCheckFuelBound 3` conjoins the explicit `≤ 3` core with unmodified
`XingDescCheck.dCheckFuel` (`dCheckFuelBoundCore 3 ... && dCheckFuel ...`, making faithfulness
`dCheckFuelBoundToDCheckFuel` a projection), and `xingCheckerConsistent` directly establishes
consistency of unmodified `XingDescCheck.dCheckFuel` on bounded-level terms (`tmLevelsLe 1 t = true`,
evaluating explicit level arguments at valuation `0`) over small pure-wall environments.

**Fragment premises and scope boundaries.**
- *Shared premises across all three theorems (`PureLiEnvWf 3` & `PureLiSigWf 3`):* All three
  consistency theorems (`xingPureLiConsistent`, `xingCheckerBoundConsistent`,
  `xingCheckerConsistent`) require BOTH `PureLiEnvWf 3 env sig` and `PureLiSigWf 3 env sig`
  (checked definitions, declaration-rank ordering, globally pure `WallMask.li` including
  `DescSigWf.noAxiomLi` forbidding pure-wall axioms—without `noAxiomLi`, even a level-small
  `False` axiom would pass `SmallEnvSig1`—plus `envWallLi` retained as part of the fragment
  specification and bounded body typing against smaller declaration ranks). For Theorem 2b
  (`xingCheckerConsistent`), `SmallEnvSig1 env sig` is an *additional* premise on top of
  `PureLiEnvWf 3` and `PureLiSigWf 3`.
- *Stronger inductive restriction (`PureLiEnvWf.noRecRef`):* `PureLiEnvWf 3` requires
  `indNoRecRef d = true` (no later constructor field or return index references an earlier
  recursive `recField` variable, strictly stronger than `DescEnvWf`), transitive
  constant-dependency stratification (`indConstDeps`), and bounded declaration typing
  (`indTypedVal`) against restricted environments/signatures (`envBelow`, `sigAtTag`).
- *Universe-polymorphism valuation guard:* `PureLiSigWf.declTyped` and `IndDescTypedVal` require
  bounded derivations at *every* valuation passing `tmSortsOkVal`, whose guard for
  `.ind`/`.ctor`/`.recTm`/`.const` checks only level arguments (so e.g.
  `cast.{u} : Π (A B : Sort u), Eq.{u+1} (Sort u) A B → A → B` passes `tmSortsOkVal` at `u = 2`,
  while its body needs `Eq.{3}` with parameter level `4 > 3`, making `PureLiSigWf 3` false for a
  signature declaring `cast` even if only used at `u = 0`).
- *`SmallEnvSig1` exclusion in Theorem 2b:* `SmallEnvSig1` requires `tyLvlsLe2 (indArity d lvls) = true`
  for every inductive at every level argument `≤ 1`, which excludes `Type u`-parameterized
  inductives such as `List`, `Prod`, `Sum`, `Sigma`, `Trace`, `LTrace`, and `OrderedScale`
  (7 of the 15 flagship `wenCoreDescEnv` inductives); thus `SmallEnvSig1 wenCoreDescEnv sig` is
  false for any `sig`.

**Not shown.** Strong normalization, unbounded universe polymorphism beyond `Sort 3`, non-`li` /
`fix` fragments, and refinement to the Rust implementation `daoli-wen-li` are not proved here.

**Main theorem.** `xingPureLiConsistent`: no closed term inhabits `descFalse` in the bounded
pure-wall typing judgment `DHasTypeBound 3` over any `PureLiEnvWf 3` and `PureLiSigWf 3`.
**Main theorem.** `xingCheckerBoundConsistent`: the universe-bounded fuel checker
`dCheckFuelBound 3` rejects every closed term at `descFalse` for all fuel budgets.
**Main theorem.** `xingCheckerConsistent`: unmodified `XingDescCheck.dCheckFuel` rejects every
bounded-level closed term (`tmLevelsLe 1 t = true`) at `descFalse` for all fuel budgets.
**Main theorem.** `concretePureLiConsistent`: unconditional non-vacuity instantiation of
`xingPureLiConsistent` on a concrete pure-wall environment containing `descFalse`, `descEq`,
`descNat`, `descAnd`, `descExists`, and checked `Hidden` definitions.
**Main theorem.** `concreteCheckerBoundConsistent`: unconditional non-vacuity instantiation of
`xingCheckerBoundConsistent` on the same concrete environment and signature.
**Main theorem.** `concreteCheckerConsistent`: unconditional non-vacuity instantiation of
`xingCheckerConsistent` on the same concrete environment and signature.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Analysis.Logic.XingConsistency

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

/-! ## 1. Arithmetic, Level, and `ZFCSet.{3}` Semantic Helpers -/

private theorem congr2 {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

private theorem natMaxEqMax : ∀ (a b : Nat), natMax a b = max a b
  | 0, b => by
    change b = max 0 b
    exact (Nat.max_eq_right (Nat.zero_le b)).symm
  | a + 1, 0 => by
    change a + 1 = max (a + 1) 0
    exact (Nat.max_eq_left (Nat.zero_le (a + 1))).symm
  | a + 1, b + 1 => by
    change natMax a b + 1 = max (a + 1) (b + 1)
    rw [natMaxEqMax a b, Nat.succ_max_succ]

theorem imaxNatBridge (a b : Nat) :
    Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat a b = AczelUniverse.imaxNat a b := by
  cases b with
  | zero => rfl
  | succ k =>
    unfold Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat AczelUniverse.imaxNat
    rw [if_neg (Nat.succ_ne_zero k)]
    exact natMaxEqMax a (k + 1)

theorem zPiMemZUMeta {u v : Nat} {A : ZFCSet.{3}} {B : ZFCSet.{3} → ZFCSet.{3}}
    (hA : A ∈ zU u) (hB : ∀ a, a ∈ A → B a ∈ zU v) :
    zPi A B ∈ zU (Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat u v) := by
  rw [imaxNatBridge]
  exact zPi_mem_zU hA hB

/-- Evaluate a `XingLevel` at the all-zero parameter valuation. -/
def evalLevelZero (l : XingLevel) : Nat :=
  evalLevel (fun _ => 0) l

private theorem levelAtGetD (val : Nat → Nat) :
    ∀ (ls : List XingLevel) (p : Nat),
      evalLevel val (levelAt ls p) = (ls.map (evalLevel val)).getD p 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, p + 1 => levelAtGetD val ls p

private theorem evalLevelCongrVal {v₁ v₂ : Nat → Nat} (h : ∀ p, v₁ p = v₂ p) :
    ∀ (l : XingLevel), evalLevel v₁ l = evalLevel v₂ l
  | .zero => rfl
  | .param p => h p
  | .succ a => congrArg Nat.succ (evalLevelCongrVal h a)
  | .max a b => by
    change natMax (evalLevel v₁ a) (evalLevel v₁ b) = natMax (evalLevel v₂ a) (evalLevel v₂ b)
    rw [evalLevelCongrVal h a, evalLevelCongrVal h b]
  | .imax a b => by
    change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel v₁ a) (evalLevel v₁ b) =
      Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel v₂ a) (evalLevel v₂ b)
    rw [evalLevelCongrVal h a, evalLevelCongrVal h b]

private theorem evalLevelListEq {ls₁ ls₂ : List XingLevel} (h : LevelListEq ls₁ ls₂)
    (val : Nat → Nat) :
    ls₁.map (evalLevel val) = ls₂.map (evalLevel val) := by
  induction h with
  | nil => rfl
  | cons hl _ ih => exact congr2 List.cons (hl val) ih

private theorem evalLevelFoldrImaxPos (val : Nat → Nat) (base : XingLevel)
    (hbase : 1 ≤ evalLevel val base) :
    ∀ (ls : List XingLevel),
      1 ≤ evalLevel val (ls.foldr .imax base) ∧
      (∀ w, w ∈ ls → evalLevel val w ≤ evalLevel val (ls.foldr .imax base))
  | [] => ⟨hbase, fun _ h => nomatch h⟩
  | w :: rest => by
    have ⟨hpos, hrest⟩ := evalLevelFoldrImaxPos val base hbase rest
    have himax : evalLevel val (.imax w (rest.foldr .imax base)) =
        max (evalLevel val w) (evalLevel val (rest.foldr .imax base)) := by
      change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel val w) (evalLevel val (rest.foldr .imax base)) = _
      rw [imaxNatBridge]
      unfold AczelUniverse.imaxNat
      rw [if_neg (Nat.ne_of_gt hpos)]
    refine ⟨?_, ?_⟩
    · rw [List.foldr_cons, himax]
      exact Nat.le_trans hpos (Nat.le_max_right _ _)
    · intro x hx
      rw [List.foldr_cons, himax]
      cases hx with
      | head => exact Nat.le_max_left _ _
      | tail _ hxt => exact Nat.le_trans (hrest x hxt) (Nat.le_max_right _ _)

private theorem zUmemSuccOfSuccLe3 {n : Nat} (hn : n + 1 ≤ 3) : zU n ∈ zU (n + 1) :=
  zU_mem_succ (Nat.le_of_succ_le_succ hn)

private theorem zMemZPiElseIff {A g : ZFCSet.{3}} {B : ZFCSet.{3} → ZFCSet.{3}}
    (hNotProp : ¬ (∀ a, a ∈ A → B a ∈ zPropU)) :
    g ∈ zPi A B ↔
      ∃ h, h ∈ zPiGraph A B ∧ g = (if h = zConstStarGraph A then zStar else h) := by
  unfold zPi
  rw [if_neg hNotProp, zMemReplace]

private theorem zMemZPiGraphOfNotStar {A g : ZFCSet.{3}} {B : ZFCSet.{3} → ZFCSet.{3}}
    (hNotProp : ¬ (∀ a, a ∈ A → B a ∈ zPropU))
    (hg : g ∈ zPi A B) (hne : g ≠ zStar) :
    g ∈ zPiGraph A B := by
  obtain ⟨h, hh, hgh⟩ := (zMemZPiElseIff hNotProp).mp hg
  by_cases hcs : h = zConstStarGraph A
  · rw [if_pos hcs] at hgh
    exact (hne hgh).elim
  · rw [if_neg hcs] at hgh
    exact hgh ▸ hh

private theorem zConstStarGraphMemOfStarMem {A : ZFCSet.{3}} {B : ZFCSet.{3} → ZFCSet.{3}}
    (hNotProp : ¬ (∀ a, a ∈ A → B a ∈ zPropU))
    (hs : zStar ∈ zPi A B) :
    zConstStarGraph A ∈ zPiGraph A B := by
  obtain ⟨h, hh, hsh⟩ := (zMemZPiElseIff hNotProp).mp hs
  by_cases hcs : h = zConstStarGraph A
  · exact hcs ▸ hh
  · rw [if_neg hcs] at hsh
    exact (zStar_not_mem_zPiGraph A B (hsh ▸ hh)).elim

private theorem existsNeStarOfInhabNotPropU {X x : ZFCSet.{3}}
    (hx : x ∈ X) (hnp : X ∉ zPropU) : ∃ y, y ∈ X ∧ y ≠ zStar := by
  by_cases hall : ∀ y, y ∈ X → y = zStar
  · exfalso
    apply hnp
    have hEq : X = zTrue := by
      apply zMemExt
      intro z
      rw [zTrue, zMemSingleton]
      exact ⟨hall z, fun hz => hz ▸ (hall x hx ▸ hx)⟩
    rw [hEq]
    exact zTrue_mem_zPropU
  · by_cases hex : ∃ y, y ∈ X ∧ y ≠ zStar
    · exact hex
    · exfalso
      apply hall
      intro y hy
      by_cases hys : y = zStar
      · exact hys
      · exact (hex ⟨y, hy, hys⟩).elim

/-- For an inhabited `zPi A B`, membership in `zPropU` holds iff every fiber belongs to `zPropU`. -/
theorem zPiMemZPropUIffOfInhab {A f : ZFCSet.{3}} {B : ZFCSet.{3} → ZFCSet.{3}}
    (hf : f ∈ zPi A B) :
    zPi A B ∈ zPropU ↔ ∀ a, a ∈ A → B a ∈ zPropU := by
  constructor
  · intro hPiProp
    by_cases hall : ∀ a, a ∈ A → B a ∈ zPropU
    · exact hall
    · exfalso
      have hPiTrue : zPi A B = zTrue := zMemPropUInhabitedEqTrue hPiProp hf
      have hStarIn : zStar ∈ zPi A B := hPiTrue ▸ zMemSingleton.mpr rfl
      have hConstIn : zConstStarGraph A ∈ zPiGraph A B :=
        zConstStarGraphMemOfStarMem hall hStarIn
      have hConstFg := zMemPiGraph.mp hConstIn
      have hNotAll : ∃ a, a ∈ A ∧ B a ∉ zPropU := by
        by_cases hex : ∃ a, a ∈ A ∧ B a ∉ zPropU
        · exact hex
        · exfalso
          apply hall
          intro a ha
          by_cases hba : B a ∈ zPropU
          · exact hba
          · exact (hex ⟨a, ha, hba⟩).elim
      obtain ⟨a₀, ha₀, hBa₀NotProp⟩ := hNotAll
      have hStarBa₀ : zStar ∈ B a₀ :=
        (hConstFg.appTyped (zMemGraph.mpr ⟨a₀, ha₀, rfl⟩)).2
      obtain ⟨y₀, hy₀, hy₀Ne⟩ := existsNeStarOfInhabNotPropU hStarBa₀ hBa₀NotProp
      let g : ZFCSet.{3} := zGraph A (fun a => if a = a₀ then y₀ else zStar)
      have hgIn : g ∈ zPiGraph A B := by
        refine zMemPiGraph.mpr (zGraph_isFuncGraph (fun a ha => ?_))
        by_cases haEq : a = a₀
        · subst haEq; rw [if_pos rfl]; exact hy₀
        · rw [if_neg haEq]
          exact (hConstFg.appTyped (zMemGraph.mpr ⟨a, ha, rfl⟩)).2
      have hgNeConst : g ≠ zConstStarGraph A := fun heq => by
        have h1 : zGraphApp g a₀ = y₀ := by
          rw [zGraphApp_zGraph ha₀, if_pos rfl]
        have h2 : zGraphApp (zConstStarGraph A) a₀ = zStar :=
          zGraphApp_zGraph ha₀
        rw [heq] at h1
        exact hy₀Ne (h1.symm.trans h2)
      have hgMemPi : g ∈ zPi A B :=
        (zMemZPiElseIff hall).mpr ⟨g, hgIn, (if_neg hgNeConst).symm⟩
      rw [hPiTrue, zTrue, zMemSingleton] at hgMemPi
      exact zGraph_ne_zStar A _ hgMemPi
  · exact zPi_mem_zPropU

/-- Contrapositive: if an inhabited `zPi A B` has a non-`zPropU` fiber, then `zPi A B ∉ zPropU`. -/
theorem zPiNotPropUOfFiber {A f a : ZFCSet.{3}} {B : ZFCSet.{3} → ZFCSet.{3}}
    (hf : f ∈ zPi A B) (ha : a ∈ A) (hBa : B a ∉ zPropU) :
    zPi A B ∉ zPropU := fun h => hBa ((zPiMemZPropUIffOfInhab hf).mp h a ha)

/-- Key semantic injectivity theorem: an inhabited, non-`zPropU` dependent product determines
    both its domain set and every fiber set uniquely. -/
theorem zPiInjOfInhabNotPropU {A₁ A₂ f : ZFCSet.{3}} {B₁ B₂ : ZFCSet.{3} → ZFCSet.{3}}
    (hf : f ∈ zPi A₁ B₁) (hEq : zPi A₁ B₁ = zPi A₂ B₂) (hNotProp : zPi A₁ B₁ ∉ zPropU) :
    A₁ = A₂ ∧ ∀ a, a ∈ A₁ → B₁ a = B₂ a := by
  have hNP1 : ¬ (∀ a, a ∈ A₁ → B₁ a ∈ zPropU) :=
    fun h => hNotProp (zPi_mem_zPropU h)
  have hNP2 : ¬ (∀ a, a ∈ A₂ → B₂ a ∈ zPropU) :=
    fun h => hNotProp (hEq ▸ zPi_mem_zPropU h)
  obtain ⟨g₀, hg₀Mem, _⟩ := (zMemZPiElseIff hNP1).mp hf
  have hg₀Fg : IsFuncGraph A₁ B₁ g₀ := zMemPiGraph.mp hg₀Mem
  have hExA₀ : ∃ a₀, a₀ ∈ A₁ ∧ B₁ a₀ ∉ zPropU := by
    by_cases hex : ∃ a₀, a₀ ∈ A₁ ∧ B₁ a₀ ∉ zPropU
    · exact hex
    · exfalso
      apply hNP1
      intro a ha
      by_cases hba : B₁ a ∈ zPropU
      · exact hba
      · exact (hex ⟨a, ha, hba⟩).elim
  obtain ⟨a₀, ha₀, hBa₀NP⟩ := hExA₀
  have hga₀ : zGraphApp g₀ a₀ ∈ B₁ a₀ := (zGraphApp_mem_of_isFuncGraph hg₀Fg ha₀).2
  obtain ⟨y₀, hy₀Mem, hy₀Ne⟩ := existsNeStarOfInhabNotPropU hga₀ hBa₀NP
  let g₁ : ZFCSet.{3} := zGraph A₁ (fun a => if a = a₀ then y₀ else zGraphApp g₀ a)
  have hg₁Mem1 : g₁ ∈ zPiGraph A₁ B₁ := by
    refine zMemPiGraph.mpr (zGraph_isFuncGraph (fun a ha => ?_))
    by_cases haEq : a = a₀
    · subst haEq; rw [if_pos rfl]; exact hy₀Mem
    · rw [if_neg haEq]; exact (zGraphApp_mem_of_isFuncGraph hg₀Fg ha).2
  have hg₁NeConst1 : g₁ ≠ zConstStarGraph A₁ := fun heq => by
    have h1 : zGraphApp g₁ a₀ = y₀ := by rw [zGraphApp_zGraph ha₀, if_pos rfl]
    have h2 : zGraphApp (zConstStarGraph A₁) a₀ = zStar := zGraphApp_zGraph ha₀
    rw [heq] at h1
    exact hy₀Ne (h1.symm.trans h2)
  have hg₁MemPi2 : g₁ ∈ zPi A₂ B₂ :=
    hEq ▸ (zMemZPiElseIff hNP1).mpr ⟨g₁, hg₁Mem1, (if_neg hg₁NeConst1).symm⟩
  have hg₁Mem2 : g₁ ∈ zPiGraph A₂ B₂ :=
    zMemZPiGraphOfNotStar hNP2 hg₁MemPi2 (zGraph_ne_zStar A₁ _)
  have hg₁Fg1 : IsFuncGraph A₁ B₁ g₁ := zMemPiGraph.mp hg₁Mem1
  have hg₁Fg2 : IsFuncGraph A₂ B₂ g₁ := zMemPiGraph.mp hg₁Mem2
  have hDomEq : A₁ = A₂ := by
    apply zMemExt
    intro a
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := hg₁Fg1.total a ha
      exact (hg₁Fg2.appTyped hb).1
    · intro ha
      obtain ⟨b, hb⟩ := hg₁Fg2.total a ha
      exact (hg₁Fg1.appTyped hb).1
  refine ⟨hDomEq, ?_⟩
  subst hDomEq
  have hOneDir : ∀ (C₁ C₂ : ZFCSet.{3} → ZFCSet.{3}),
      zPi A₁ C₁ = zPi A₁ C₂ →
      ¬ (∀ a, a ∈ A₁ → C₁ a ∈ zPropU) →
      ¬ (∀ a, a ∈ A₁ → C₂ a ∈ zPropU) →
      (∃ a₀', a₀' ∈ A₁ ∧ ∃ y₀', y₀' ∈ C₁ a₀' ∧ y₀' ≠ zStar) →
      (∃ g', IsFuncGraph A₁ C₁ g') →
      ∀ a, a ∈ A₁ → ∀ y, y ∈ C₁ a → y ∈ C₂ a := by
    intro C₁ C₂ hEqC hNPC1 hNPC2 ⟨a₀', ha₀', y₀', hy₀', hy₀'Ne⟩ ⟨g', hg'⟩ a ha y hy
    let gStar : ZFCSet.{3} := zGraph A₁ (fun x => if x = a₀' then y₀' else zGraphApp g' x)
    have hgStarFg : IsFuncGraph A₁ C₁ gStar := zGraph_isFuncGraph (fun x hx => by
      by_cases hxa : x = a₀'
      · subst hxa; rw [if_pos rfl]; exact hy₀'
      · rw [if_neg hxa]; exact (zGraphApp_mem_of_isFuncGraph hg' hx).2)
    by_cases hyNe : y ≠ zStar
    · let h : ZFCSet.{3} := zGraph A₁ (fun x => if x = a then y else zGraphApp gStar x)
      have hhIn1 : h ∈ zPiGraph A₁ C₁ := zMemPiGraph.mpr (zGraph_isFuncGraph (fun x hx => by
        by_cases hxa : x = a
        · subst hxa; rw [if_pos rfl]; exact hy
        · rw [if_neg hxa]; exact (zGraphApp_mem_of_isFuncGraph hgStarFg hx).2))
      have hhNeConst : h ≠ zConstStarGraph A₁ := fun heq => by
        have h1 : zGraphApp h a = y := by rw [zGraphApp_zGraph ha, if_pos rfl]
        have h2 : zGraphApp (zConstStarGraph A₁) a = zStar := zGraphApp_zGraph ha
        rw [heq] at h1
        exact hyNe (h1.symm.trans h2)
      have hhIn2 : h ∈ zPiGraph A₁ C₂ :=
        zMemZPiGraphOfNotStar hNPC2
          (hEqC ▸ (zMemZPiElseIff hNPC1).mpr ⟨h, hhIn1, (if_neg hhNeConst).symm⟩)
          (zGraph_ne_zStar A₁ _)
      have hRes := (zGraphApp_mem_of_isFuncGraph (zMemPiGraph.mp hhIn2) ha).2
      rw [zGraphApp_zGraph ha, if_pos rfl] at hRes
      exact hRes
    · have hyEq : y = zStar := by
        by_cases h : y = zStar
        · exact h
        · exact (hyNe h).elim
      subst hyEq
      by_cases haNe : a ≠ a₀'
      · let h : ZFCSet.{3} := zGraph A₁ (fun x => if x = a then zStar else zGraphApp gStar x)
        have hhIn1 : h ∈ zPiGraph A₁ C₁ := zMemPiGraph.mpr (zGraph_isFuncGraph (fun x hx => by
          by_cases hxa : x = a
          · subst hxa; rw [if_pos rfl]; exact hy
          · rw [if_neg hxa]; exact (zGraphApp_mem_of_isFuncGraph hgStarFg hx).2))
        have hhNeConst : h ≠ zConstStarGraph A₁ := fun heq => by
          have h1 : zGraphApp h a₀' = y₀' := by
            rw [zGraphApp_zGraph ha₀', if_neg haNe.symm, zGraphApp_zGraph ha₀', if_pos rfl]
          have h2 : zGraphApp (zConstStarGraph A₁) a₀' = zStar := zGraphApp_zGraph ha₀'
          rw [heq] at h1
          exact hy₀'Ne (h1.symm.trans h2)
        have hhIn2 : h ∈ zPiGraph A₁ C₂ :=
          zMemZPiGraphOfNotStar hNPC2
            (hEqC ▸ (zMemZPiElseIff hNPC1).mpr ⟨h, hhIn1, (if_neg hhNeConst).symm⟩)
            (zGraph_ne_zStar A₁ _)
        have hRes := (zGraphApp_mem_of_isFuncGraph (zMemPiGraph.mp hhIn2) ha).2
        rw [zGraphApp_zGraph ha, if_pos rfl] at hRes
        exact hRes
      · have haEq : a = a₀' := by
          by_cases h : a = a₀'
          · exact h
          · exact (haNe h).elim
        subst haEq
        by_cases hOther : ∃ a₁, a₁ ∈ A₁ ∧ a₁ ≠ a ∧ ∃ y₁, y₁ ∈ C₁ a₁ ∧ y₁ ≠ zStar
        · obtain ⟨a₁, ha₁, ha₁Ne, y₁, hy₁, hy₁Ne⟩ := hOther
          let h : ZFCSet.{3} :=
            zGraph A₁ (fun x => if x = a then zStar else if x = a₁ then y₁ else zGraphApp gStar x)
          have hhIn1 : h ∈ zPiGraph A₁ C₁ := zMemPiGraph.mpr (zGraph_isFuncGraph (fun x hx => by
            by_cases hxa : x = a
            · subst hxa; rw [if_pos rfl]; exact hy
            · rw [if_neg hxa]
              by_cases hxa1 : x = a₁
              · subst hxa1; rw [if_pos rfl]; exact hy₁
              · rw [if_neg hxa1]; exact (zGraphApp_mem_of_isFuncGraph hgStarFg hx).2))
          have hhNeConst : h ≠ zConstStarGraph A₁ := fun heq => by
            have h1 : zGraphApp h a₁ = y₁ := by
              rw [zGraphApp_zGraph ha₁, if_neg ha₁Ne, if_pos rfl]
            have h2 : zGraphApp (zConstStarGraph A₁) a₁ = zStar := zGraphApp_zGraph ha₁
            rw [heq] at h1
            exact hy₁Ne (h1.symm.trans h2)
          have hhIn2 : h ∈ zPiGraph A₁ C₂ :=
            zMemZPiGraphOfNotStar hNPC2
              (hEqC ▸ (zMemZPiElseIff hNPC1).mpr ⟨h, hhIn1, (if_neg hhNeConst).symm⟩)
              (zGraph_ne_zStar A₁ _)
          have hRes := (zGraphApp_mem_of_isFuncGraph (zMemPiGraph.mp hhIn2) ha).2
          rw [zGraphApp_zGraph ha, if_pos rfl] at hRes
          exact hRes
        · have hConstIn1 : zConstStarGraph A₁ ∈ zPiGraph A₁ C₁ := by
            refine zMemPiGraph.mpr (zGraph_isFuncGraph (fun x hx => ?_))
            by_cases hxa : x = a
            · subst hxa; exact hy
            · have hgx := (zGraphApp_mem_of_isFuncGraph hgStarFg hx).2
              by_cases hgs : zGraphApp gStar x = zStar
              · exact hgs ▸ hgx
              · exact (hOther ⟨x, hx, hxa, zGraphApp gStar x, hgx, hgs⟩).elim
          have hStarIn2 : zStar ∈ zPi A₁ C₂ :=
            hEqC ▸ (zMemZPiElseIff hNPC1).mpr ⟨zConstStarGraph A₁, hConstIn1, (if_pos rfl).symm⟩
          have hConstIn2 : zConstStarGraph A₁ ∈ zPiGraph A₁ C₂ :=
            zConstStarGraphMemOfStarMem hNPC2 hStarIn2
          exact ((zMemPiGraph.mp hConstIn2).appTyped (zMemGraph.mpr ⟨a, ha, rfl⟩)).2
  have hEx2 : ∃ a₀', a₀' ∈ A₁ ∧ ∃ y₀', y₀' ∈ B₂ a₀' ∧ y₀' ≠ zStar := by
    have hExA2 : ∃ a₂, a₂ ∈ A₁ ∧ B₂ a₂ ∉ zPropU := by
      by_cases hex : ∃ a₂, a₂ ∈ A₁ ∧ B₂ a₂ ∉ zPropU
      · exact hex
      · exfalso
        apply hNP2
        intro a ha
        by_cases hba : B₂ a ∈ zPropU
        · exact hba
        · exact (hex ⟨a, ha, hba⟩).elim
    obtain ⟨a₂, ha₂, hBa₂NP⟩ := hExA2
    have hga₂ : zGraphApp g₁ a₂ ∈ B₂ a₂ := (zGraphApp_mem_of_isFuncGraph hg₁Fg2 ha₂).2
    obtain ⟨y₂, hy₂, hy₂Ne⟩ := existsNeStarOfInhabNotPropU hga₂ hBa₂NP
    exact ⟨a₂, ha₂, y₂, hy₂, hy₂Ne⟩
  intro a ha
  apply zMemExt
  intro y
  exact ⟨hOneDir B₁ B₂ hEq hNP1 hNP2 ⟨a₀, ha₀, y₀, hy₀Mem, hy₀Ne⟩ ⟨g₀, hg₀Fg⟩ a ha y,
         hOneDir B₂ B₁ hEq.symm hNP2 hNP1 hEx2 ⟨g₁, hg₁Fg2⟩ a ha y⟩

/-! ### Telescope & Universe-Polymorphic List Helpers -/

/-- Universe-polymorphic `take` for lists living in arbitrary `Type u` (including `ZFCSet.{3}`). -/
def uTake {α : Type u} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: uTake n xs

/-- Universe-polymorphic optional indexing for lists living in arbitrary `Type u`. -/
def uGetOpt {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => uGetOpt xs k

private theorem uTakeEqListTake {α : Type} : ∀ (n : Nat) (xs : List α), uTake n xs = listTake n xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons x) (uTakeEqListTake n xs)

private theorem uGetOptEqListGetOpt {α : Type} :
    ∀ (xs : List α) (n : Nat), uGetOpt xs n = listGetOpt xs n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => uGetOptEqListGetOpt xs n

private theorem uTakeMap {α : Type} {β : Type u} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (listTake n xs).map f = uTake n (xs.map f)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (f x)) (uTakeMap f n xs)

private theorem uTakeLenLe {α : Type u} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (uTake n xs).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => (Nat.not_succ_le_zero _ h).elim
  | n + 1, _ :: xs, h => congrArg Nat.succ (uTakeLenLe n xs (Nat.le_of_succ_le_succ h))

private theorem uTakeEqOfLen {α : Type u} :
    ∀ (xs : List α), uTake xs.length xs = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (uTakeEqOfLen xs)

private theorem uTakeAppendLeft {α : Type u} :
    ∀ (xs ys : List α), uTake xs.length (xs ++ ys) = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons x) (uTakeAppendLeft xs ys)

private theorem uTakeSucc {α : Type u} (d : α) :
    ∀ (xs : List α) (k : Nat), k < xs.length →
      uTake (k + 1) xs = uTake k xs ++ [xs.getD k d]
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => congrArg (List.cons x) (uTakeSucc d xs k (Nat.lt_of_succ_lt_succ hk))

private theorem uDropCons {α : Type u} (d : α) :
    ∀ (xs : List α) (k : Nat), k < xs.length →
      xs.drop k = xs.getD k d :: xs.drop (k + 1)
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => uDropCons d xs k (Nat.lt_of_succ_lt_succ hk)

private theorem uTakeDropReverse {α : Type u} :
    ∀ (xs : List α) (j : Nat), j ≤ xs.length →
      (xs.drop j).reverse ++ (uTake j xs).reverse = xs.reverse
  | xs, 0, _ => by simp [uTake]
  | [], _ + 1, h => (Nat.not_succ_le_zero _ h).elim
  | x :: xs, j + 1, h => by
    have ih := uTakeDropReverse xs j (Nat.le_of_succ_le_succ h)
    change (xs.drop j).reverse ++ (x :: uTake j xs).reverse = (x :: xs).reverse
    rw [List.reverse_cons, List.reverse_cons, ← List.append_assoc, ih]

private theorem uGetOptLtLen {α : Type u} :
    ∀ {xs : List α} {k : Nat} {x : α}, uGetOpt xs k = some x → k < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (uGetOptLtLen h)

private theorem uGetOptOfLt {α : Type u} :
    ∀ (xs : List α) (n : Nat), n < xs.length → ∃ x, uGetOpt xs n = some x
  | [], _, hn => (Nat.not_lt_zero _ hn).elim
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, n + 1, hn => uGetOptOfLt xs n (Nat.lt_of_succ_lt_succ hn)

private theorem uGetOptMap {α : Type u} {β : Type v} (f : α → β) :
    ∀ (xs : List α) (n : Nat) (x : α), uGetOpt xs n = some x → uGetOpt (xs.map f) n = some (f x)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases Option.some.inj h; rfl
  | _ :: xs, n + 1, x, h => uGetOptMap f xs n x h

private theorem uGetOptAppendLen {α : Type u} :
    ∀ (xs ys : List α), uGetOpt (xs ++ ys) xs.length = uGetOpt ys 0
  | [], _ => rfl
  | _ :: xs, ys => uGetOptAppendLen xs ys

private theorem listGetOptOfLt {α : Type} (xs : List α) (n : Nat) (hn : n < xs.length) :
    ∃ x, listGetOpt xs n = some x := by
  obtain ⟨x, hx⟩ := uGetOptOfLt xs n hn
  exact ⟨x, (uGetOptEqListGetOpt xs n).symm.trans hx⟩

private theorem listGetOptAppendLen {α : Type} (xs ys : List α) :
    listGetOpt (xs ++ ys) xs.length = listGetOpt ys 0 := by
  rw [← uGetOptEqListGetOpt, ← uGetOptEqListGetOpt]
  exact uGetOptAppendLen xs ys

private theorem zPiTelAuxCongr :
    ∀ (bs₁ bs₂ : List (List ZFCSet.{3} → ZFCSet.{3})) (acc : List ZFCSet.{3})
      {cod₁ cod₂ : List ZFCSet.{3} → ZFCSet.{3}},
      bs₁.length = bs₂.length →
      (∀ (i : Nat) (B₁ B₂ : List ZFCSet.{3} → ZFCSet.{3}),
        uGetOpt bs₁ i = some B₁ → uGetOpt bs₂ i = some B₂ →
        ∀ pre, pre.length = i → ValidTelAux (uTake i bs₁) acc pre →
          B₁ (acc ++ pre) = B₂ (acc ++ pre)) →
      (∀ xs, ValidTelAux bs₁ acc xs → cod₁ xs = cod₂ xs) →
      zPiTelAux bs₁ acc cod₁ = zPiTelAux bs₂ acc cod₂
  | [], [], _, _, _, _, _, hcod => hcod [] trivial
  | [], _ :: _, _, _, _, hlen, _, _ => Nat.noConfusion hlen
  | _ :: _, [], _, _, _, hlen, _, _ => Nat.noConfusion hlen
  | B₁ :: Bs₁, B₂ :: Bs₂, acc, cod₁, cod₂, hlen, hBs, hcod => by
    have hHead : B₁ acc = B₂ acc := by
      have h0 := hBs 0 B₁ B₂ rfl rfl [] rfl trivial
      simpa using h0
    change zPi (B₁ acc) (fun b => zPiTelAux Bs₁ (acc ++ [b]) (fun xs => cod₁ (b :: xs))) =
           zPi (B₂ acc) (fun b => zPiTelAux Bs₂ (acc ++ [b]) (fun xs => cod₂ (b :: xs)))
    rw [← hHead]
    apply zPi_congr
    intro b hb
    refine zPiTelAuxCongr Bs₁ Bs₂ (acc ++ [b]) (Nat.succ.inj hlen) ?_ (fun xs hxs => hcod (b :: xs) ⟨hb, hxs⟩)
    intro i D₁ D₂ hD₁ hD₂ pre hpreLen hpreVal
    have hi := hBs (i + 1) D₁ D₂ hD₁ hD₂ (b :: pre) (congrArg Nat.succ hpreLen) ⟨hb, hpreVal⟩
    simpa [List.append_assoc] using hi

private theorem validTelAuxTransport :
    ∀ (bs₁ bs₂ : List (List ZFCSet.{3} → ZFCSet.{3})) (acc xs : List ZFCSet.{3}),
      bs₁.length = bs₂.length →
      (∀ (i : Nat) (B₁ B₂ : List ZFCSet.{3} → ZFCSet.{3}),
        uGetOpt bs₁ i = some B₁ → uGetOpt bs₂ i = some B₂ →
        ∀ pre', pre'.length = i → ValidTelAux (uTake i bs₁) acc pre' →
          B₁ (acc ++ pre') = B₂ (acc ++ pre')) →
      ValidTelAux bs₁ acc xs → ValidTelAux bs₂ acc xs
  | [], [], _, xs, _, _, hv => hv
  | [], _ :: _, _, _, hlen, _, _ => Nat.noConfusion hlen
  | _ :: _, [], _, _, hlen, _, _ => Nat.noConfusion hlen
  | B₁ :: Bs₁, B₂ :: Bs₂, acc, [], _, _, hv => hv.elim
  | B₁ :: Bs₁, B₂ :: Bs₂, acc, x :: xs, hlen, hEqB, hv => by
    have h0 := hEqB 0 B₁ B₂ rfl rfl [] rfl trivial
    simp only [List.append_nil] at h0
    refine ⟨h0 ▸ hv.1, validTelAuxTransport Bs₁ Bs₂ (acc ++ [x]) xs (Nat.succ.inj hlen) ?_ hv.2⟩
    intro i D₁ D₂ hD₁ hD₂ pre' hpre' hpre'V
    have hi := hEqB (i + 1) D₁ D₂ hD₁ hD₂ (x :: pre') (congrArg Nat.succ hpre') ⟨hv.1, hpre'V⟩
    simpa [List.append_assoc] using hi

private theorem validTelAuxLen :
    ∀ {bs : List (List ZFCSet.{3} → ZFCSet.{3})} {acc xs : List ZFCSet.{3}},
      ValidTelAux bs acc xs → xs.length = bs.length
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => congrArg Nat.succ (validTelAuxLen h.2)

private theorem validTelLen {bs : List (List ZFCSet.{3} → ZFCSet.{3})} {xs : List ZFCSet.{3}}
    (h : ValidTel bs xs) : xs.length = bs.length :=
  validTelAuxLen h

private theorem validTelSingletonHead {B : List ZFCSet.{3} → ZFCSet.{3}} {xs : List ZFCSet.{3}}
    (h : ValidTel [B] xs) : xs.getD 0 zEmpty ∈ B [] := by
  cases xs with
  | nil => exact h.elim
  | cons _ _ => exact h.1

private theorem listGetDAppendLeft {α : Type u} (d : α) :
    ∀ (xs ys : List α) (k : Nat), k < xs.length → (xs ++ ys).getD k d = xs.getD k d
  | [], _, _, hk => (Nat.not_lt_zero _ hk).elim
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, k + 1, hk => listGetDAppendLeft d xs ys k (Nat.lt_of_succ_lt_succ hk)

private theorem listGetDAppendRight {α : Type u} (d : α) :
    ∀ (xs ys : List α) (k : Nat), xs.length ≤ k → (xs ++ ys).getD k d = ys.getD (k - xs.length) d
  | [], ys, _, _ => by simp
  | _ :: xs, ys, 0, hk => (Nat.not_succ_le_zero _ hk).elim
  | _ :: xs, ys, k + 1, hk => by
    change (xs ++ ys).getD k d = ys.getD ((k + 1) - (xs.length + 1)) d
    rw [Nat.succ_sub_succ]
    exact listGetDAppendRight d xs ys k (Nat.le_of_succ_le_succ hk)

private theorem listGetDReverse {α : Type u} (d : α) :
    ∀ (xs : List α) (k : Nat), k < xs.length → xs.reverse.getD k d = xs.getD (xs.length - 1 - k) d
  | [], _, hk => (Nat.not_lt_zero _ hk).elim
  | x :: xs, k, hk => by
    rw [List.reverse_cons]
    by_cases hlt : k < xs.length
    · rw [listGetDAppendLeft d xs.reverse [x] k (by simpa using hlt)]
      rw [listGetDReverse d xs k hlt]
      have hIdx : (xs.length + 1) - 1 - k = (xs.length - 1 - k) + 1 := by
        rw [Nat.add_sub_cancel]
        omega
      change xs.getD (xs.length - 1 - k) d = (x :: xs).getD ((xs.length + 1) - 1 - k) d
      rw [hIdx]; rfl
    · have hEq : k = xs.length := by
        have hk' : k ≤ xs.length := Nat.le_of_lt_succ hk
        omega
      subst hEq
      rw [listGetDAppendRight d xs.reverse [x] xs.length (by simp)]
      have h0 : xs.length - xs.reverse.length = 0 := by simp
      rw [h0]
      have h1 : (x :: xs).length - 1 - xs.length = 0 := by simp
      rw [h1]; rfl

private theorem listGetDMap {α : Type u} {β : Type v} (f : α → β) (da : α) (db : β) :
    ∀ (xs : List α) (k : Nat), k < xs.length → (xs.map f).getD k db = f (xs.getD k da)
  | [], _, hk => (Nat.not_lt_zero _ hk).elim
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => listGetDMap f da db xs k (Nat.lt_of_succ_lt_succ hk)

private theorem listGetDOfGetOpt {α : Type u} (d : α) :
    ∀ {xs : List α} {k : Nat} {x : α}, uGetOpt xs k = some x → xs.getD k d = x
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => Option.some.inj h
  | _ :: xs, _ + 1, _, h => listGetDOfGetOpt d (xs := xs) h

private theorem getCtorDescMem :
    ∀ {cs : List CtorDesc} {ci : Nat} {c : CtorDesc}, getCtorDesc cs ci = some c → c ∈ cs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => Option.some.inj h ▸ List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (getCtorDescMem h)

private theorem getCtorDescLt :
    ∀ {cs : List CtorDesc} {ci : Nat} {c : CtorDesc}, getCtorDesc cs ci = some c → ci < cs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (getCtorDescLt h)

private theorem getCtorDescOfFin (cs : List CtorDesc) (ci : Fin cs.length) :
    getCtorDesc cs ci.val = some (cs[ci]) := by
  induction cs with
  | nil => exact (Nat.not_lt_zero _ ci.isLt).elim
  | cons c cs ih =>
    cases ci with
    | mk k hk =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ⟨k', Nat.lt_of_succ_lt_succ hk⟩

private theorem listTakeAppendLeft {α : Type} :
    ∀ (xs ys : List α), listTake xs.length (xs ++ ys) = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons x) (listTakeAppendLeft xs ys)

private theorem listDropAppendLeft :
    ∀ (xs ys : List DTm), listDropDTm xs.length (xs ++ ys) = ys
  | [], _ => rfl
  | _ :: xs, ys => listDropAppendLeft xs ys

/-! ## 2. Universe-Bounded Declarative Fragment (`DHasTypeVal`, `DEqTmVal`, `DHasTypeBound`) -/

/-- Every level in a `List XingLevel` evaluates to `≤ bound` under `val`. -/
def levelsLeVal (val : Nat → Nat) (bound : Nat) (ls : List XingLevel) : Prop :=
  ∀ l, l ∈ ls → evalLevel val l ≤ bound

/-- Every level inside a telescope evaluates to `≤ bound` under `val`. -/
def telLevelsLeVal (val : Nat → Nat) (bound : Nat) : List (DTm × XingLevel) → Prop
  | [] => True
  | (_, l) :: rest => evalLevel val l ≤ bound ∧ telLevelsLeVal val bound rest

/-- Every declared field level of a `DescField` evaluates to `≤ bound` under `val`. -/
def descFieldLevelsLeVal (val : Nat → Nat) (bound : Nat) : DescField → Prop
  | .plain _ l => evalLevel val l ≤ bound
  | .recField binders _ => telLevelsLeVal val bound binders

/-- All declared universe levels of `d : IndDesc` instantiated at `lvls` stay `≤ bound` under `val`. -/
def IndInstLevelsOk (val : Nat → Nat) (bound : Nat) (d : IndDesc) (lvls : List XingLevel) : Prop :=
  let subVal : Nat → Nat := fun p => evalLevel val (levelAt lvls p)
  levelsLeVal val bound lvls ∧
  evalLevel subVal d.resultLvl ≤ bound ∧
  telLevelsLeVal subVal bound d.params ∧
  telLevelsLeVal subVal bound d.indices ∧
  ∀ c, c ∈ d.ctors → ∀ f, f ∈ c.fields → descFieldLevelsLeVal subVal bound f

/-- All declared universe levels of a recursor instantiation `recTm tag recLvls` stay `≤ bound`. -/
def RecInstLevelsOk (val : Nat → Nat) (bound : Nat) (d : IndDesc) (recLvls : List XingLevel) : Prop :=
  IndInstLevelsOk val bound d (recIndLvls d recLvls) ∧
  evalLevel val (recMotiveLvl d recLvls) ≤ bound

/-- Every `.sort l` occurring syntactically in `t` has `evalLevel val (.succ l) ≤ bound`, and
    every explicit level argument in `const`/`ind`/`ctor`/`recTm` has `evalLevel val l ≤ bound`. -/
def tmSortsOkVal (val : Nat → Nat) (bound : Nat) : DTm → Prop
  | .var _ => True
  | .sort l => evalLevel val (.succ l) ≤ bound
  | .const _ ls => levelsLeVal val bound ls
  | .ind _ ls => levelsLeVal val bound ls
  | .pi d c => tmSortsOkVal val bound d ∧ tmSortsOkVal val bound c
  | .lam d b => tmSortsOkVal val bound d ∧ tmSortsOkVal val bound b
  | .app f a => tmSortsOkVal val bound f ∧ tmSortsOkVal val bound a
  | .letBind ty v b => tmSortsOkVal val bound ty ∧ tmSortsOkVal val bound v ∧ tmSortsOkVal val bound b
  | .fix ty b => tmSortsOkVal val bound ty ∧ tmSortsOkVal val bound b
  | .ctor _ _ ls => levelsLeVal val bound ls
  | .recTm _ ls => levelsLeVal val bound ls

/-- A constant instantiation `const id ls` stays within `bound` under `val`. -/
def ConstInstLevelsOk (val : Nat → Nat) (bound : Nat) (sig : DSig) (id : Nat)
    (ls : List XingLevel) : Prop :=
  let subVal : Nat → Nat := fun p => evalLevel val (levelAt ls p)
  levelsLeVal val bound ls ∧
  (∀ ty, sig.tyOf id = some ty → tmSortsOkVal subVal bound ty) ∧
  (∀ body, sig.defOf id = some body → tmSortsOkVal subVal bound body)

theorem indInstLevelsOkCongrVal {v₁ v₂ : Nat → Nat} (h : ∀ p, v₁ p = v₂ p)
    {bound : Nat} {d : IndDesc} {lvls : List XingLevel} :
    IndInstLevelsOk v₁ bound d lvls ↔ IndInstLevelsOk v₂ bound d lvls := by
  have hsub : ∀ p, evalLevel v₁ (levelAt lvls p) = evalLevel v₂ (levelAt lvls p) :=
    fun p => evalLevelCongrVal h (levelAt lvls p)
  have htel : ∀ ts, telLevelsLeVal (fun p => evalLevel v₁ (levelAt lvls p)) bound ts ↔
      telLevelsLeVal (fun p => evalLevel v₂ (levelAt lvls p)) bound ts := by
    intro ts; induction ts with
    | nil => exact Iff.rfl
    | cons tl rest ih =>
      exact and_congr (by rw [evalLevelCongrVal hsub tl.2]) ih
  have hfld : ∀ f, descFieldLevelsLeVal (fun p => evalLevel v₁ (levelAt lvls p)) bound f ↔
      descFieldLevelsLeVal (fun p => evalLevel v₂ (levelAt lvls p)) bound f := by
    intro f; cases f with
    | plain _ l => unfold descFieldLevelsLeVal; dsimp only; rw [evalLevelCongrVal hsub l]
    | recField bs _ => exact htel bs
  unfold IndInstLevelsOk
  refine and_congr
    ⟨fun hl l hmem => (evalLevelCongrVal h l) ▸ hl l hmem,
     fun hl l hmem => (evalLevelCongrVal h l).symm ▸ hl l hmem⟩ ?_
  refine and_congr (by rw [evalLevelCongrVal hsub d.resultLvl]) ?_
  refine and_congr (htel d.params) ?_
  refine and_congr (htel d.indices) ?_
  exact forall_congr' (fun c => imp_congr_right (fun _ =>
    forall_congr' (fun f => imp_congr_right (fun _ => hfld f))))

theorem indInstLevelsOkLevelListEq {val : Nat → Nat} {bound : Nat} {d : IndDesc}
    {ls₁ ls₂ : List XingLevel} (hEq : LevelListEq ls₁ ls₂) :
    IndInstLevelsOk val bound d ls₁ ↔ IndInstLevelsOk val bound d ls₂ := by
  have hls : levelsLeVal val bound ls₁ ↔ levelsLeVal val bound ls₂ := by
    induction hEq with
    | nil => exact Iff.rfl
    | cons hl _ ih =>
      constructor
      · intro h l hmem
        cases hmem with
        | head => rw [← hl val]; exact h _ List.mem_cons_self
        | tail _ hm => exact ih.mp (fun x hx => h x (List.mem_cons_of_mem _ hx)) l hm
      · intro h l hmem
        cases hmem with
        | head => rw [hl val]; exact h _ List.mem_cons_self
        | tail _ hm => exact ih.mpr (fun x hx => h x (List.mem_cons_of_mem _ hx)) l hm
  have hsub : ∀ p, evalLevel val (levelAt ls₁ p) = evalLevel val (levelAt ls₂ p) :=
    fun p => levelListEqAt hEq p val
  have htel : ∀ ts, telLevelsLeVal (fun p => evalLevel val (levelAt ls₁ p)) bound ts ↔
      telLevelsLeVal (fun p => evalLevel val (levelAt ls₂ p)) bound ts := by
    intro ts; induction ts with
    | nil => exact Iff.rfl
    | cons tl rest ih => exact and_congr (by rw [evalLevelCongrVal hsub tl.2]) ih
  have hfld : ∀ f, descFieldLevelsLeVal (fun p => evalLevel val (levelAt ls₁ p)) bound f ↔
      descFieldLevelsLeVal (fun p => evalLevel val (levelAt ls₂ p)) bound f := by
    intro f; cases f with
    | plain _ l => unfold descFieldLevelsLeVal; dsimp only; rw [evalLevelCongrVal hsub l]
    | recField bs _ => exact htel bs
  unfold IndInstLevelsOk
  refine and_congr hls (and_congr (by rw [evalLevelCongrVal hsub d.resultLvl])
    (and_congr (htel d.params) (and_congr (htel d.indices)
      (forall_congr' (fun c => imp_congr_right (fun _ =>
        forall_congr' (fun f => imp_congr_right (fun _ => hfld f))))))))

mutual
  /-- Valuation-indexed universe-bounded declarative typing (`Sort 0..bound`): exact restriction
      of `XingDescTyping.DHasType` where every `.sort l : .sort (.succ l)` satisfies
      `evalLevel val (.succ l) ≤ bound` and every `const`/`ind`/`ctor`/`recTm` level instantiation
      stays within `bound`. -/
  inductive DHasTypeVal (val : Nat → Nat) (bound : Nat) (env : DescIndEnv) (sig : DSig)
      (w : WallMask) : List DCtxEntry → DTm → DTm → Prop where
    | var {Γ : List DCtxEntry} {k : Nat} {T : DTm} :
        lookupTy Γ k = some T →
        DHasTypeVal val bound env sig w Γ (.var k) T
    | sort {Γ : List DCtxEntry} (l : XingLevel) :
        evalLevel val (.succ l) ≤ bound →
        DHasTypeVal val bound env sig w Γ (.sort l) (.sort (.succ l))
    | const {Γ : List DCtxEntry} (id : Nat) (ls : List XingLevel) (ty : DTm) :
        sig.tyOf id = some ty →
        ls.length = sig.arity id →
        wallLe (sig.wallOf id) w →
        ConstInstLevelsOk val bound sig id ls →
        DHasTypeVal val bound env sig w Γ (.const id ls) (instUnivTm (levelAt ls) ty)
    | ind {Γ : List DCtxEntry} (tag : Nat) (lvls : List XingLevel) (d : IndDesc) :
        env tag = some d →
        lvls.length = d.univParams →
        IndInstLevelsOk val bound d lvls →
        DHasTypeVal val bound env sig w Γ (.ind tag lvls) (indArity d lvls)
    | pi {Γ : List DCtxEntry} {A B : DTm} {l₁ l₂ : XingLevel} :
        DHasTypeVal val bound env sig w Γ A (.sort l₁) →
        DHasTypeVal val bound env sig w (.bind A :: Γ) B (.sort l₂) →
        evalLevel val l₁ ≤ bound →
        evalLevel val l₂ ≤ bound →
        DHasTypeVal val bound env sig w Γ (.pi A B) (.sort (.imax l₁ l₂))
    | lam {Γ : List DCtxEntry} {A body B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ A (.sort l) →
        DHasTypeVal val bound env sig w (.bind A :: Γ) body B →
        DHasTypeVal val bound env sig w Γ (.lam A body) (.pi A B)
    | app {Γ : List DCtxEntry} {fn arg A B : DTm} :
        DHasTypeVal val bound env sig w Γ fn (.pi A B) →
        DHasTypeVal val bound env sig w Γ arg A →
        DHasTypeVal val bound env sig w Γ (.app fn arg) (substTop arg B)
    | letBind {Γ : List DCtxEntry} {ty valTm body B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ ty (.sort l) →
        DHasTypeVal val bound env sig w Γ valTm ty →
        DHasTypeVal val bound env sig w (.defn ty valTm :: Γ) body B →
        DHasTypeVal val bound env sig w Γ (.letBind ty valTm body) (substTop valTm B)
    | fix {Γ : List DCtxEntry} {ty body : DTm} {l : XingLevel} :
        w.yun = true →
        DHasTypeVal val bound env sig w Γ ty (.sort l) →
        DHasTypeVal val bound env sig w (.bind ty :: Γ) body (shift 1 0 ty) →
        DHasTypeVal val bound env sig w Γ (.fix ty body) ty
    | ctor {Γ : List DCtxEntry} (tag ci : Nat) (lvls : List XingLevel)
        (d : IndDesc) (c : CtorDesc) :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        lvls.length = d.univParams →
        IndInstLevelsOk val bound d lvls →
        DHasTypeVal val bound env sig w Γ (.ctor tag ci lvls) (ctorType tag d c lvls)
    | recTm {Γ : List DCtxEntry} (tag : Nat) (recLvls : List XingLevel) (d : IndDesc) :
        env tag = some d →
        recLvls.length = recLevelArity d →
        RecInstLevelsOk val bound d recLvls →
        DHasTypeVal val bound env sig w Γ (.recTm tag recLvls) (recType tag d recLvls)
    | conv {Γ : List DCtxEntry} {t A B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ t A →
        DHasTypeVal val bound env sig w Γ B (.sort l) →
        DEqTmVal val bound env sig w Γ A B (.sort l) →
        DHasTypeVal val bound env sig w Γ t B

  /-- Valuation-indexed universe-bounded typed conversion (`Sort 0..bound`): exact restriction
      of `XingDescTyping.DEqTm`. -/
  inductive DEqTmVal (val : Nat → Nat) (bound : Nat) (env : DescIndEnv) (sig : DSig)
      (w : WallMask) : List DCtxEntry → DTm → DTm → DTm → Prop where
    | refl {Γ : List DCtxEntry} {t T : DTm} :
        DHasTypeVal val bound env sig w Γ t T →
        DEqTmVal val bound env sig w Γ t t T
    | symm {Γ : List DCtxEntry} {t u T : DTm} :
        DEqTmVal val bound env sig w Γ t u T →
        DEqTmVal val bound env sig w Γ u t T
    | trans {Γ : List DCtxEntry} {t u v T : DTm} :
        DEqTmVal val bound env sig w Γ t u T →
        DEqTmVal val bound env sig w Γ u v T →
        DEqTmVal val bound env sig w Γ t v T
    | conv {Γ : List DCtxEntry} {t u A B : DTm} {l : XingLevel} :
        DEqTmVal val bound env sig w Γ t u A →
        DHasTypeVal val bound env sig w Γ B (.sort l) →
        DEqTmVal val bound env sig w Γ A B (.sort l) →
        DEqTmVal val bound env sig w Γ t u B
    | beta {Γ : List DCtxEntry} {A body arg B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ A (.sort l) →
        DHasTypeVal val bound env sig w (.bind A :: Γ) body B →
        DHasTypeVal val bound env sig w Γ arg A →
        DEqTmVal val bound env sig w Γ (.app (.lam A body) arg) (substTop arg body) (substTop arg B)
    | zeta {Γ : List DCtxEntry} {ty valTm body B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ ty (.sort l) →
        DHasTypeVal val bound env sig w Γ valTm ty →
        DHasTypeVal val bound env sig w (.defn ty valTm :: Γ) body B →
        DEqTmVal val bound env sig w Γ (.letBind ty valTm body) (substTop valTm body) (substTop valTm B)
    | deltaLocal {Γ : List DCtxEntry} {k : Nat} {T v : DTm} :
        lookupTy Γ k = some T →
        lookupVal Γ k = some v →
        DEqTmVal val bound env sig w Γ (.var k) v T
    | deltaConst {Γ : List DCtxEntry} (id : Nat) (ls : List XingLevel) (ty body : DTm) :
        sig.tyOf id = some ty →
        sig.unfoldOf id = some body →
        ls.length = sig.arity id →
        wallLe (sig.wallOf id) w →
        ConstInstLevelsOk val bound sig id ls →
        DEqTmVal val bound env sig w Γ (.const id ls) (instUnivTm (levelAt ls) body)
          (instUnivTm (levelAt ls) ty)
    | iota {Γ : List DCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
        (recLvls : List XingLevel) (params : List DTm) (motive : DTm) (minors fields : List DTm) :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        recLvls.length = recLevelArity d →
        params.length = d.params.length →
        minors.length = d.ctors.length →
        fields.length = c.fields.length →
        RecInstLevelsOk val bound d recLvls →
        DHasTypeVal val bound env sig w Γ
          (appList (.recTm tag recLvls)
            (params ++ [motive] ++ minors ++
              instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
          (appList motive
            (instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])) →
        DHasTypeVal val bound env sig w Γ
          (iotaRhs tag ci d c recLvls params motive minors fields)
          (appList motive
            (instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])) →
        DEqTmVal val bound env sig w Γ
          (appList (.recTm tag recLvls)
            (params ++ [motive] ++ minors ++
              instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
          (iotaRhs tag ci d c recLvls params motive minors fields)
          (appList motive
            (instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
    | eta {Γ : List DCtxEntry} {f A B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ A (.sort l) →
        DHasTypeVal val bound env sig w Γ f (.pi A B) →
        DEqTmVal val bound env sig w Γ (.lam A (.app (shift 1 0 f) (.var 0))) f (.pi A B)
    | sortLvl {Γ : List DCtxEntry} {l₁ l₂ : XingLevel} :
        LevelEq l₁ l₂ →
        evalLevel val (.succ l₁) ≤ bound →
        DEqTmVal val bound env sig w Γ (.sort l₁) (.sort l₂) (.sort (.succ l₁))
    | constLvl {Γ : List DCtxEntry} (id : Nat) {ls₁ ls₂ : List XingLevel} (ty : DTm) :
        sig.tyOf id = some ty →
        ls₁.length = sig.arity id →
        LevelListEq ls₁ ls₂ →
        wallLe (sig.wallOf id) w →
        ConstInstLevelsOk val bound sig id ls₁ →
        DEqTmVal val bound env sig w Γ (.const id ls₁) (.const id ls₂) (instUnivTm (levelAt ls₁) ty)
    | indLvl {Γ : List DCtxEntry} (tag : Nat) {lvls₁ lvls₂ : List XingLevel} (d : IndDesc) :
        env tag = some d →
        lvls₁.length = d.univParams →
        LevelListEq lvls₁ lvls₂ →
        IndInstLevelsOk val bound d lvls₁ →
        DEqTmVal val bound env sig w Γ (.ind tag lvls₁) (.ind tag lvls₂) (indArity d lvls₁)
    | ctorLvl {Γ : List DCtxEntry} (tag ci : Nat) {lvls₁ lvls₂ : List XingLevel}
        (d : IndDesc) (c : CtorDesc) :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        lvls₁.length = d.univParams →
        LevelListEq lvls₁ lvls₂ →
        IndInstLevelsOk val bound d lvls₁ →
        DEqTmVal val bound env sig w Γ (.ctor tag ci lvls₁) (.ctor tag ci lvls₂) (ctorType tag d c lvls₁)
    | recLvl {Γ : List DCtxEntry} (tag : Nat) {recLvls₁ recLvls₂ : List XingLevel} (d : IndDesc) :
        env tag = some d →
        recLvls₁.length = recLevelArity d →
        LevelListEq recLvls₁ recLvls₂ →
        RecInstLevelsOk val bound d recLvls₁ →
        DEqTmVal val bound env sig w Γ (.recTm tag recLvls₁) (.recTm tag recLvls₂) (recType tag d recLvls₁)
    | piCong {Γ : List DCtxEntry} {A₁ A₂ B₁ B₂ : DTm} {l₁ l₂ : XingLevel} :
        DEqTmVal val bound env sig w Γ A₁ A₂ (.sort l₁) →
        DEqTmVal val bound env sig w (.bind A₁ :: Γ) B₁ B₂ (.sort l₂) →
        evalLevel val l₁ ≤ bound →
        evalLevel val l₂ ≤ bound →
        DEqTmVal val bound env sig w Γ (.pi A₁ B₁) (.pi A₂ B₂) (.sort (.imax l₁ l₂))
    | lamCong {Γ : List DCtxEntry} {A₁ A₂ b₁ b₂ B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ A₁ (.sort l) →
        DEqTmVal val bound env sig w Γ A₁ A₂ (.sort l) →
        DEqTmVal val bound env sig w (.bind A₁ :: Γ) b₁ b₂ B →
        DEqTmVal val bound env sig w Γ (.lam A₁ b₁) (.lam A₂ b₂) (.pi A₁ B)
    | appCong {Γ : List DCtxEntry} {f₁ f₂ a₁ a₂ A B : DTm} :
        DEqTmVal val bound env sig w Γ f₁ f₂ (.pi A B) →
        DEqTmVal val bound env sig w Γ a₁ a₂ A →
        DEqTmVal val bound env sig w Γ (.app f₁ a₁) (.app f₂ a₂) (substTop a₁ B)
    | letCong {Γ : List DCtxEntry} {ty₁ ty₂ v₁ v₂ b₁ b₂ B : DTm} {l : XingLevel} :
        DHasTypeVal val bound env sig w Γ ty₁ (.sort l) →
        DEqTmVal val bound env sig w Γ ty₁ ty₂ (.sort l) →
        DEqTmVal val bound env sig w Γ v₁ v₂ ty₁ →
        DEqTmVal val bound env sig w (.defn ty₁ v₁ :: Γ) b₁ b₂ B →
        DEqTmVal val bound env sig w Γ (.letBind ty₁ v₁ b₁) (.letBind ty₂ v₂ b₂) (substTop v₁ B)
    | fixCong {Γ : List DCtxEntry} {ty₁ ty₂ b₁ b₂ : DTm} {l : XingLevel} :
        w.yun = true →
        DHasTypeVal val bound env sig w Γ ty₁ (.sort l) →
        DEqTmVal val bound env sig w Γ ty₁ ty₂ (.sort l) →
        DEqTmVal val bound env sig w (.bind ty₁ :: Γ) b₁ b₂ (shift 1 0 ty₁) →
        DEqTmVal val bound env sig w Γ (.fix ty₁ b₁) (.fix ty₂ b₂) ty₁
end

/-- Ground universe-bounded typing (`Sort 0..bound`, evaluating free universe parameters at `0`). -/
abbrev DHasTypeBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) (t T : DTm) : Prop :=
  DHasTypeVal (fun _ => 0) bound env sig w Γ t T

/-- Ground universe-bounded typed conversion (`Sort 0..bound`, evaluating free universe parameters at `0`). -/
abbrev DEqTmBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) (t u T : DTm) : Prop :=
  DEqTmVal (fun _ => 0) bound env sig w Γ t u T

-- One-way embedding of `DHasTypeVal` and `DEqTmVal` into unrestricted `DHasType` / `DEqTm`.
mutual
  theorem dHasTypeValToDHasType {val : Nat → Nat} {bound : Nat}
      {env : DescIndEnv} {sig : DSig} {w : WallMask} {Γ : List DCtxEntry} {t T : DTm} :
      DHasTypeVal val bound env sig w Γ t T → DHasType env sig w Γ t T
    | .var hk => .var hk
    | .sort l _ => .sort l
    | .const id ls ty hty hlen hw _ => .const id ls ty hty hlen hw
    | .ind tag lvls d hd hlen _ => .ind tag lvls d hd hlen
    | .pi hA hB _ _ => .pi (dHasTypeValToDHasType hA) (dHasTypeValToDHasType hB)
    | .lam hA hb => .lam (dHasTypeValToDHasType hA) (dHasTypeValToDHasType hb)
    | .app hf ha => .app (dHasTypeValToDHasType hf) (dHasTypeValToDHasType ha)
    | .letBind hty hv hb =>
      .letBind (dHasTypeValToDHasType hty) (dHasTypeValToDHasType hv) (dHasTypeValToDHasType hb)
    | .fix hyun hty hb => .fix hyun (dHasTypeValToDHasType hty) (dHasTypeValToDHasType hb)
    | .ctor tag ci lvls d c hd hc hlen _ => .ctor tag ci lvls d c hd hc hlen
    | .recTm tag recLvls d hd hlen _ => .recTm tag recLvls d hd hlen
    | .conv ht hB hEq =>
      .conv (dHasTypeValToDHasType ht) (dHasTypeValToDHasType hB) (deqTmValToDEqTm hEq)

  theorem deqTmValToDEqTm {val : Nat → Nat} {bound : Nat}
      {env : DescIndEnv} {sig : DSig} {w : WallMask} {Γ : List DCtxEntry} {t u T : DTm} :
      DEqTmVal val bound env sig w Γ t u T → DEqTm env sig w Γ t u T
    | .refl ht => .refl (dHasTypeValToDHasType ht)
    | .symm h => .symm (deqTmValToDEqTm h)
    | .trans h1 h2 => .trans (deqTmValToDEqTm h1) (deqTmValToDEqTm h2)
    | .conv h hB hEq => .conv (deqTmValToDEqTm h) (dHasTypeValToDHasType hB) (deqTmValToDEqTm hEq)
    | .beta hA hb ha =>
      .beta (dHasTypeValToDHasType hA) (dHasTypeValToDHasType hb) (dHasTypeValToDHasType ha)
    | .zeta hty hv hb =>
      .zeta (dHasTypeValToDHasType hty) (dHasTypeValToDHasType hv) (dHasTypeValToDHasType hb)
    | .deltaLocal hk hv => .deltaLocal hk hv
    | .deltaConst id ls ty body hty hu hlen hw _ => .deltaConst id ls ty body hty hu hlen hw
    | .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf _ hL hR =>
      .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf
        (dHasTypeValToDHasType hL) (dHasTypeValToDHasType hR)
    | .eta hA hf => .eta (dHasTypeValToDHasType hA) (dHasTypeValToDHasType hf)
    | .sortLvl hl _ => .sortLvl hl
    | .constLvl id ty hty hlen hl hw _ => .constLvl id ty hty hlen hl hw
    | .indLvl tag d hd hlen hl _ => .indLvl tag d hd hlen hl
    | .ctorLvl tag ci d c hd hc hlen hl _ => .ctorLvl tag ci d c hd hc hlen hl
    | .recLvl tag d hd hlen hl _ => .recLvl tag d hd hlen hl
    | .piCong h1 h2 _ _ => .piCong (deqTmValToDEqTm h1) (deqTmValToDEqTm h2)
    | .lamCong hA h1 h2 => .lamCong (dHasTypeValToDHasType hA) (deqTmValToDEqTm h1) (deqTmValToDEqTm h2)
    | .appCong h1 h2 => .appCong (deqTmValToDEqTm h1) (deqTmValToDEqTm h2)
    | .letCong hty h1 h2 h3 =>
      .letCong (dHasTypeValToDHasType hty) (deqTmValToDEqTm h1) (deqTmValToDEqTm h2) (deqTmValToDEqTm h3)
    | .fixCong hyun hty h1 h2 =>
      .fixCong hyun (dHasTypeValToDHasType hty) (deqTmValToDEqTm h1) (deqTmValToDEqTm h2)
end

theorem dHasTypeBoundToDHasType {bound : Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {t T : DTm}
    (h : DHasTypeBound bound env sig w Γ t T) : DHasType env sig w Γ t T :=
  dHasTypeValToDHasType h

theorem deqTmBoundToDEqTm {bound : Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {t u T : DTm}
    (h : DEqTmBound bound env sig w Γ t u T) : DEqTm env sig w Γ t u T :=
  deqTmValToDEqTm h

/-- Reflexive-transitive chain of `DEqTmVal` type conversions. -/
inductive DValTypeChain (val : Nat → Nat) (bound : Nat) (env : DescIndEnv) (sig : DSig)
    (w : WallMask) (Γ : List DCtxEntry) : DTm → DTm → Prop where
  | refl (A : DTm) : DValTypeChain val bound env sig w Γ A A
  | step {A B C : DTm} {l : XingLevel} :
      DValTypeChain val bound env sig w Γ A B →
      DHasTypeVal val bound env sig w Γ C (.sort l) →
      DEqTmVal val bound env sig w Γ B C (.sort l) →
      DValTypeChain val bound env sig w Γ A C

private theorem dValAppInvAux {val : Nat → Nat} {bound : Nat}
    {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasTypeVal val bound env sig w Γ tm T) :
    ∀ {fn arg : DTm}, tm = .app fn arg →
      ∃ A B, DHasTypeVal val bound env sig w Γ fn (.pi A B) ∧
        DHasTypeVal val bound env sig w Γ arg A ∧
        DValTypeChain val bound env sig w Γ (substTop arg B) T :=
  match h with
  | .app hf ha => fun ht => by
    have h1 := dAppFnInj ht; have h2 := dAppArgInj ht
    subst h1; subst h2
    exact ⟨_, _, hf, ha, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨A, B, hf, ha, hch⟩ := dValAppInvAux ht0 ht
    ⟨A, B, hf, ha, .step hch hB hEq⟩
  | .var _ | .sort _ _ | .const _ _ _ _ _ _ _ | .ind _ _ _ _ _ _ | .pi _ _ _ _ | .lam _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ _ =>
    fun ht => nomatch ht

private theorem dValAppInv {val : Nat → Nat} {bound : Nat}
    {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {fn arg T : DTm}
    (h : DHasTypeVal val bound env sig w Γ (.app fn arg) T) :
    ∃ A B, DHasTypeVal val bound env sig w Γ fn (.pi A B) ∧
      DHasTypeVal val bound env sig w Γ arg A ∧
      DValTypeChain val bound env sig w Γ (substTop arg B) T :=
  dValAppInvAux h rfl

private def dGetRecTag : DTm → Nat → Nat | .recTm t _, _ => t | _, d => d
private def dGetRecLvls : DTm → List XingLevel → List XingLevel | .recTm _ ls, _ => ls | _, d => d

private theorem dValRecTmInvAux {val : Nat → Nat} {bound : Nat}
    {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasTypeVal val bound env sig w Γ tm T) :
    ∀ {tag : Nat} {recLvls : List XingLevel}, tm = .recTm tag recLvls →
      ∃ d, env tag = some d ∧ recLvls.length = recLevelArity d ∧
        RecInstLevelsOk val bound d recLvls ∧
        DValTypeChain val bound env sig w Γ (recType tag d recLvls) T :=
  match h with
  | .recTm tag recLvls d hd hlen hok => fun ht => by
    have h1 : tag = _ := congrArg (fun u => dGetRecTag u tag) ht
    have h2 : recLvls = _ := congrArg (fun u => dGetRecLvls u recLvls) ht
    subst h1; subst h2
    exact ⟨d, hd, hlen, hok, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨d, hd, hlen, hok, hch⟩ := dValRecTmInvAux ht0 ht
    ⟨d, hd, hlen, hok, .step hch hB hEq⟩
  | .var _ | .sort _ _ | .const _ _ _ _ _ _ _ | .ind _ _ _ _ _ _ | .pi _ _ _ _ | .lam _ _
  | .app _ _ | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ _ =>
    fun ht => nomatch ht

private theorem dValRecTmInv {val : Nat → Nat} {bound : Nat}
    {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tag : Nat} {recLvls : List XingLevel} {T : DTm}
    (h : DHasTypeVal val bound env sig w Γ (.recTm tag recLvls) T) :
    ∃ d, env tag = some d ∧ recLvls.length = recLevelArity d ∧
      RecInstLevelsOk val bound d recLvls ∧
      DValTypeChain val bound env sig w Γ (recType tag d recLvls) T :=
  dValRecTmInvAux h rfl

/-! ## 3. Semantic Tables (`SemTables`), Raw Interpretation (`semTm`), and Algebra -/

/-- Semantic interpretation table for inductives, constructors, recursors, and constants. -/
structure SemTables where
  indFam : Nat → List Nat → List ZFCSet.{3} → ZFCSet.{3} → ZFCSet.{3}
  indVal : Nat → List Nat → ZFCSet.{3}
  ctorVal : Nat → Nat → List Nat → ZFCSet.{3}
  recVal : Nat → List Nat → ZFCSet.{3}
  constVal : Nat → List Nat → ZFCSet.{3}

/-- Empty semantic table defaulting to `zEmpty`. -/
def emptySemTables : SemTables where
  indFam := fun _ _ _ _ => zEmpty
  indVal := fun _ _ => zEmpty
  ctorVal := fun _ _ _ => zEmpty
  recVal := fun _ _ => zEmpty
  constVal := fun _ _ => zEmpty

/-- Semantic interpretation of raw curried `DTm` terms into `ZFCSet.{3}`. -/
noncomputable def semTm (T : SemTables) (val : Nat → Nat) : List ZFCSet.{3} → DTm → ZFCSet.{3}
  | ρ, .var k => ρ.getD k zEmpty
  | _, .sort l => zU (evalLevel val l)
  | _, .const id ls => T.constVal id (ls.map (evalLevel val))
  | _, .ind tag lvls => T.indVal tag (lvls.map (evalLevel val))
  | ρ, .pi A B => zPi (semTm T val ρ A) (fun a => semTm T val (a :: ρ) B)
  | ρ, .lam A body => zLam (semTm T val ρ A) (fun a => semTm T val (a :: ρ) body)
  | ρ, .app f a => zApp (semTm T val ρ f) (semTm T val ρ a)
  | ρ, .letBind _ v body => semTm T val (semTm T val ρ v :: ρ) body
  | _, .fix _ _ => zEmpty
  | _, .ctor tag ci lvls => T.ctorVal tag ci (lvls.map (evalLevel val))
  | _, .recTm tag recLvls => T.recVal tag (recLvls.map (evalLevel val))

theorem semTmCongrVal (T : SemTables) {v₁ v₂ : Nat → Nat} (h : ∀ p, v₁ p = v₂ p) :
    ∀ (ρ : List ZFCSet.{3}) (t : DTm), semTm T v₁ ρ t = semTm T v₂ ρ t := by
  have hMap : ∀ ls : List XingLevel, ls.map (evalLevel v₁) = ls.map (evalLevel v₂) := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => exact congr2 List.cons (evalLevelCongrVal h l) ih
  intro ρ t
  induction t generalizing ρ with
  | var _ => rfl
  | sort l => exact congrArg zU (evalLevelCongrVal h l)
  | const id ls => exact congrArg (T.constVal id) (hMap ls)
  | ind tag ls => exact congrArg (T.indVal tag) (hMap ls)
  | pi A B ihA ihB =>
    change zPi (semTm T v₁ ρ A) (fun a => semTm T v₁ (a :: ρ) B) =
           zPi (semTm T v₂ ρ A) (fun a => semTm T v₂ (a :: ρ) B)
    rw [ihA ρ]
    exact zPi_congr (fun a _ => ihB (a :: ρ))
  | lam A b ihA ihb =>
    change zLam (semTm T v₁ ρ A) (fun a => semTm T v₁ (a :: ρ) b) =
           zLam (semTm T v₂ ρ A) (fun a => semTm T v₂ (a :: ρ) b)
    rw [ihA ρ]
    exact zLam_congr (fun a _ => ihb (a :: ρ))
  | app f a ihf iha =>
    change zApp (semTm T v₁ ρ f) (semTm T v₁ ρ a) = zApp (semTm T v₂ ρ f) (semTm T v₂ ρ a)
    rw [ihf ρ, iha ρ]
  | letBind _ v b _ ihv ihb =>
    change semTm T v₁ (semTm T v₁ ρ v :: ρ) b = semTm T v₂ (semTm T v₂ ρ v :: ρ) b
    rw [ihv ρ, ihb]
  | fix _ _ => rfl
  | ctor tag ci ls => exact congrArg (T.ctorVal tag ci) (hMap ls)
  | recTm tag ls => exact congrArg (T.recVal tag) (hMap ls)

theorem semTmInstUniv (T : SemTables) (val : Nat → Nat) (sub : Nat → XingLevel) :
    ∀ (ρ : List ZFCSet.{3}) (t : DTm),
      semTm T val ρ (instUnivTm sub t) = semTm T (fun p => evalLevel val (sub p)) ρ t := by
  have hMap : ∀ ls : List XingLevel,
      (ls.map (instLevel sub)).map (evalLevel val) =
      ls.map (evalLevel (fun p => evalLevel val (sub p))) := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => exact congr2 List.cons (instLevelEval val sub l) ih
  intro ρ t
  induction t generalizing ρ with
  | var _ => rfl
  | sort l => exact congrArg zU (instLevelEval val sub l)
  | const id ls => exact congrArg (T.constVal id) (hMap ls)
  | ind tag ls => exact congrArg (T.indVal tag) (hMap ls)
  | pi A B ihA ihB =>
    change zPi (semTm T val ρ (instUnivTm sub A)) (fun a => semTm T val (a :: ρ) (instUnivTm sub B)) = _
    rw [ihA ρ]
    exact zPi_congr (fun a _ => ihB (a :: ρ))
  | lam A b ihA ihb =>
    change zLam (semTm T val ρ (instUnivTm sub A)) (fun a => semTm T val (a :: ρ) (instUnivTm sub b)) = _
    rw [ihA ρ]
    exact zLam_congr (fun a _ => ihb (a :: ρ))
  | app f a ihf iha =>
    change zApp (semTm T val ρ (instUnivTm sub f)) (semTm T val ρ (instUnivTm sub a)) = _
    rw [ihf ρ, iha ρ]; rfl
  | letBind _ v b _ ihv ihb =>
    change semTm T val (semTm T val ρ (instUnivTm sub v) :: ρ) (instUnivTm sub b) = _
    rw [ihv ρ, ihb]; rfl
  | fix _ _ => rfl
  | ctor tag ci ls => exact congrArg (T.ctorVal tag ci) (hMap ls)
  | recTm tag ls => exact congrArg (T.recVal tag) (hMap ls)

theorem semTmShift (T : SemTables) (val : Nat → Nat) (δ : List ZFCSet.{3}) :
    ∀ (t : DTm) (ρ₁ ρ₂ : List ZFCSet.{3}),
      semTm T val (ρ₁ ++ δ ++ ρ₂) (shift δ.length ρ₁.length t) = semTm T val (ρ₁ ++ ρ₂) t := by
  intro t
  induction t with
  | var k =>
    intro ρ₁ ρ₂
    change semTm T val (ρ₁ ++ δ ++ ρ₂)
      (match natBle ρ₁.length k with | true => DTm.var (k + δ.length) | false => DTm.var k) =
      (ρ₁ ++ ρ₂).getD k zEmpty
    cases hb : natBle ρ₁.length k with
    | false =>
      have hk : k < ρ₁.length := natBleFalseLt hb
      change (ρ₁ ++ δ ++ ρ₂).getD k zEmpty = (ρ₁ ++ ρ₂).getD k zEmpty
      rw [List.append_assoc, listGetDAppendLeft zEmpty ρ₁ (δ ++ ρ₂) k hk,
          listGetDAppendLeft zEmpty ρ₁ ρ₂ k hk]
    | true =>
      have hle : ρ₁.length ≤ k := natBleTrueLe hb
      change (ρ₁ ++ δ ++ ρ₂).getD (k + δ.length) zEmpty = (ρ₁ ++ ρ₂).getD k zEmpty
      have hle1 : (ρ₁ ++ δ).length ≤ k + δ.length := by
        rw [List.length_append]; exact Nat.add_le_add_right hle δ.length
      rw [listGetDAppendRight zEmpty (ρ₁ ++ δ) ρ₂ (k + δ.length) hle1,
          listGetDAppendRight zEmpty ρ₁ ρ₂ k hle]
      have hsub : k + δ.length - (ρ₁ ++ δ).length = k - ρ₁.length := by
        rw [List.length_append]; omega
      rw [hsub]
  | sort _ => intro _ _; rfl
  | const _ _ => intro _ _; rfl
  | ind _ _ => intro _ _; rfl
  | pi A B ihA ihB =>
    intro ρ₁ ρ₂
    change zPi (semTm T val (ρ₁ ++ δ ++ ρ₂) (shift δ.length ρ₁.length A))
      (fun a => semTm T val (a :: (ρ₁ ++ δ ++ ρ₂)) (shift δ.length (ρ₁.length + 1) B)) = _
    rw [ihA ρ₁ ρ₂]
    exact zPi_congr (fun a _ => ihB (a :: ρ₁) ρ₂)
  | lam A b ihA ihb =>
    intro ρ₁ ρ₂
    change zLam (semTm T val (ρ₁ ++ δ ++ ρ₂) (shift δ.length ρ₁.length A))
      (fun a => semTm T val (a :: (ρ₁ ++ δ ++ ρ₂)) (shift δ.length (ρ₁.length + 1) b)) = _
    rw [ihA ρ₁ ρ₂]
    exact zLam_congr (fun a _ => ihb (a :: ρ₁) ρ₂)
  | app f a ihf iha =>
    intro ρ₁ ρ₂
    change zApp (semTm T val (ρ₁ ++ δ ++ ρ₂) (shift δ.length ρ₁.length f))
      (semTm T val (ρ₁ ++ δ ++ ρ₂) (shift δ.length ρ₁.length a)) = _
    rw [ihf ρ₁ ρ₂, iha ρ₁ ρ₂]; rfl
  | letBind _ v b _ ihv ihb =>
    intro ρ₁ ρ₂
    change semTm T val (semTm T val (ρ₁ ++ δ ++ ρ₂) (shift δ.length ρ₁.length v) :: (ρ₁ ++ δ ++ ρ₂))
      (shift δ.length (ρ₁.length + 1) b) = _
    rw [ihv ρ₁ ρ₂]
    exact ihb (semTm T val (ρ₁ ++ ρ₂) v :: ρ₁) ρ₂
  | fix _ _ => intro _ _; rfl
  | ctor _ _ _ => intro _ _; rfl
  | recTm _ _ => intro _ _; rfl

theorem semTmShift0 (T : SemTables) (val : Nat → Nat) (δ : List ZFCSet.{3})
    (t : DTm) (ρ : List ZFCSet.{3}) :
    semTm T val (δ ++ ρ) (shift δ.length 0 t) = semTm T val ρ t :=
  semTmShift T val δ t [] ρ

theorem semTmShift1 (T : SemTables) (val : Nat → Nat) (a : ZFCSet.{3})
    (ρ : List ZFCSet.{3}) (t : DTm) :
    semTm T val (a :: ρ) (shift 1 0 t) = semTm T val ρ t :=
  semTmShift T val [a] t [] ρ

theorem semTmSubstAt (T : SemTables) (val : Nat → Nat) :
    ∀ (t s : DTm) (ρ₁ ρ₂ : List ZFCSet.{3}),
      semTm T val (ρ₁ ++ ρ₂) (substAt ρ₁.length s t) =
      semTm T val (ρ₁ ++ semTm T val (ρ₁ ++ ρ₂) s :: ρ₂) t := by
  intro t
  induction t with
  | var k =>
    intro s ρ₁ ρ₂
    change semTm T val (ρ₁ ++ ρ₂)
      (match natCmp k ρ₁.length with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
      (ρ₁ ++ semTm T val (ρ₁ ++ ρ₂) s :: ρ₂).getD k zEmpty
    cases hc : natCmp k ρ₁.length with
    | lt =>
      have hk := natCmpLtSpec hc
      change (ρ₁ ++ ρ₂).getD k zEmpty = _
      rw [listGetDAppendLeft zEmpty ρ₁ ρ₂ k hk,
          listGetDAppendLeft zEmpty ρ₁ (semTm T val (ρ₁ ++ ρ₂) s :: ρ₂) k hk]
    | eq =>
      have hk := natCmpEqSpec hc; subst hk
      change semTm T val (ρ₁ ++ ρ₂) s = _
      rw [listGetDAppendRight zEmpty ρ₁ (semTm T val (ρ₁ ++ ρ₂) s :: ρ₂) ρ₁.length (Nat.le_refl _),
          Nat.sub_self]; rfl
    | gt =>
      have hk := natCmpGtSpec hc
      change (ρ₁ ++ ρ₂).getD (k - 1) zEmpty = _
      have hle1 : ρ₁.length ≤ k - 1 := by omega
      have hle2 : ρ₁.length ≤ k := Nat.le_of_lt hk
      rw [listGetDAppendRight zEmpty ρ₁ ρ₂ (k - 1) hle1,
          listGetDAppendRight zEmpty ρ₁ (semTm T val (ρ₁ ++ ρ₂) s :: ρ₂) k hle2]
      have hIdx : k - ρ₁.length = (k - 1 - ρ₁.length) + 1 := by omega
      rw [hIdx]; rfl
  | sort _ => intro _ _ _; rfl
  | const _ _ => intro _ _ _; rfl
  | ind _ _ => intro _ _ _; rfl
  | pi A B ihA ihB =>
    intro s ρ₁ ρ₂
    change zPi (semTm T val (ρ₁ ++ ρ₂) (substAt ρ₁.length s A))
      (fun a => semTm T val (a :: (ρ₁ ++ ρ₂)) (substAt (ρ₁.length + 1) (shift 1 0 s) B)) = _
    rw [ihA s ρ₁ ρ₂]
    apply zPi_congr
    intro a _
    have hstep := ihB (shift 1 0 s) (a :: ρ₁) ρ₂
    rw [List.cons_append, List.cons_append, semTmShift1 T val a (ρ₁ ++ ρ₂) s] at hstep
    exact hstep
  | lam A b ihA ihb =>
    intro s ρ₁ ρ₂
    change zLam (semTm T val (ρ₁ ++ ρ₂) (substAt ρ₁.length s A))
      (fun a => semTm T val (a :: (ρ₁ ++ ρ₂)) (substAt (ρ₁.length + 1) (shift 1 0 s) b)) = _
    rw [ihA s ρ₁ ρ₂]
    apply zLam_congr
    intro a _
    have hstep := ihb (shift 1 0 s) (a :: ρ₁) ρ₂
    rw [List.cons_append, List.cons_append, semTmShift1 T val a (ρ₁ ++ ρ₂) s] at hstep
    exact hstep
  | app f a ihf iha =>
    intro s ρ₁ ρ₂
    change zApp (semTm T val (ρ₁ ++ ρ₂) (substAt ρ₁.length s f))
      (semTm T val (ρ₁ ++ ρ₂) (substAt ρ₁.length s a)) = _
    rw [ihf s ρ₁ ρ₂, iha s ρ₁ ρ₂]; rfl
  | letBind _ v b _ ihv ihb =>
    intro s ρ₁ ρ₂
    change semTm T val (semTm T val (ρ₁ ++ ρ₂) (substAt ρ₁.length s v) :: (ρ₁ ++ ρ₂))
      (substAt (ρ₁.length + 1) (shift 1 0 s) b) = _
    rw [ihv s ρ₁ ρ₂]
    have hstep := ihb (shift 1 0 s) (semTm T val (ρ₁ ++ semTm T val (ρ₁ ++ ρ₂) s :: ρ₂) v :: ρ₁) ρ₂
    rw [List.cons_append, List.cons_append, semTmShift1 T val _ (ρ₁ ++ ρ₂) s] at hstep
    exact hstep
  | fix _ _ => intro _ _ _; rfl
  | ctor _ _ _ => intro _ _ _; rfl
  | recTm _ _ => intro _ _ _; rfl

theorem semTmSubstTop (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{3}) (s t : DTm) :
    semTm T val ρ (substTop s t) = semTm T val (semTm T val ρ s :: ρ) t :=
  semTmSubstAt T val t s [] ρ

theorem semTmSubstArgs (T : SemTables) (val : Nat → Nat) :
    ∀ (args : List DTm) (ρ₁ ρ₂ : List ZFCSet.{3}) (t : DTm),
      semTm T val (ρ₁ ++ ρ₂) (substArgs ρ₁.length args t) =
      semTm T val (ρ₁ ++ (args.map (semTm T val ρ₂)).reverse ++ ρ₂) t
  | [], ρ₁, ρ₂, t => by simp [substArgs]
  | a :: as, ρ₁, ρ₂, t => by
    change semTm T val (ρ₁ ++ ρ₂)
      (substArgs ρ₁.length as (substAt (ρ₁.length + as.length) (shift (ρ₁.length + as.length) 0 a) t)) = _
    rw [semTmSubstArgs T val as ρ₁ ρ₂]
    let mid := ρ₁ ++ (as.map (semTm T val ρ₂)).reverse
    have hmidLen : mid.length = ρ₁.length + as.length := by
      simp [mid]
    have hstep := semTmSubstAt T val t (shift (ρ₁.length + as.length) 0 a) mid ρ₂
    rw [hmidLen] at hstep
    have hshift : semTm T val (mid ++ ρ₂) (shift (ρ₁.length + as.length) 0 a) = semTm T val ρ₂ a := by
      have h := semTmShift T val mid a [] ρ₂
      rw [hmidLen] at h
      exact h
    rw [hshift] at hstep
    rw [hstep]
    simp [mid, List.reverse_cons, List.append_assoc]

theorem semTmClosed (T : SemTables) (val : Nat → Nat) :
    ∀ (t : DTm) (ρ ρ' : List ZFCSet.{3}),
      isClosedAt ρ.length t = true → semTm T val (ρ ++ ρ') t = semTm T val ρ t := by
  intro t
  induction t with
  | var k =>
    intro ρ ρ' h
    have hk : k < ρ.length := natBltTrueLt h
    exact listGetDAppendLeft zEmpty ρ ρ' k hk
  | sort _ => intro _ _ _; rfl
  | const _ _ => intro _ _ _; rfl
  | ind _ _ => intro _ _ _; rfl
  | pi A B ihA ihB =>
    intro ρ ρ' h
    have ⟨hA, hB⟩ := boolAndTrue h
    change zPi (semTm T val (ρ ++ ρ') A) (fun a => semTm T val (a :: (ρ ++ ρ')) B) = _
    rw [ihA ρ ρ' hA]
    exact zPi_congr (fun a _ => ihB (a :: ρ) ρ' hB)
  | lam A b ihA ihb =>
    intro ρ ρ' h
    have ⟨hA, hb⟩ := boolAndTrue h
    change zLam (semTm T val (ρ ++ ρ') A) (fun a => semTm T val (a :: (ρ ++ ρ')) b) = _
    rw [ihA ρ ρ' hA]
    exact zLam_congr (fun a _ => ihb (a :: ρ) ρ' hb)
  | app f a ihf iha =>
    intro ρ ρ' h
    have ⟨hf, ha⟩ := boolAndTrue h
    change zApp (semTm T val (ρ ++ ρ') f) (semTm T val (ρ ++ ρ') a) = _
    rw [ihf ρ ρ' hf, iha ρ ρ' ha]; rfl
  | letBind _ v b _ ihv ihb =>
    intro ρ ρ' h
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨_, hv⟩ := boolAndTrue h1
    change semTm T val (semTm T val (ρ ++ ρ') v :: (ρ ++ ρ')) b = _
    rw [ihv ρ ρ' hv]
    exact ihb (semTm T val ρ v :: ρ) ρ' hb
  | fix _ _ => intro _ _ _; rfl
  | ctor _ _ _ => intro _ _ _; rfl
  | recTm _ _ => intro _ _ _; rfl

theorem semTmClosed0 (T : SemTables) (val : Nat → Nat) (t : DTm) (ρ : List ZFCSet.{3})
    (h : isClosedAt 0 t = true) :
    semTm T val ρ t = semTm T val [] t :=
  semTmClosed T val t [] ρ h

theorem semTmAppList (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{3}) :
    ∀ (fn : DTm) (xs : List DTm),
      semTm T val ρ (appList fn xs) = zAppTel (semTm T val ρ fn) (xs.map (semTm T val ρ))
  | _, [] => rfl
  | fn, x :: xs => semTmAppList T val ρ (.app fn x) xs

theorem semTmMkPisAux (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{3}) :
    ∀ (ds : List DTm) (acc : List ZFCSet.{3}) (ret : DTm),
      semTm T val (acc.reverse ++ base) (mkPis ds ret) =
      zPiTelAux (ds.map (fun d a => semTm T val (a.reverse ++ base) d)) acc
        (fun xs => semTm T val (xs.reverse ++ acc.reverse ++ base) ret)
  | [], acc, ret => by simp [mkPis, zPiTelAux]
  | d :: ds, acc, ret => by
    change zPi (semTm T val (acc.reverse ++ base) d)
      (fun b => semTm T val (b :: (acc.reverse ++ base)) (mkPis ds ret)) = _
    apply zPi_congr
    intro b _
    have hstep := semTmMkPisAux T val base ds (acc ++ [b]) ret
    simpa [List.reverse_append, List.append_assoc] using hstep

theorem semTmMkPis (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{3})
    (ds : List DTm) (ret : DTm) :
    semTm T val base (mkPis ds ret) =
    zPiTel (ds.map (fun d a => semTm T val (a.reverse ++ base) d))
      (fun xs => semTm T val (xs.reverse ++ base) ret) := by
  simpa using semTmMkPisAux T val base ds [] ret

theorem semTmMkLamsAux (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{3}) :
    ∀ (ds : List DTm) (acc : List ZFCSet.{3}) (body : DTm),
      semTm T val (acc.reverse ++ base) (mkLams ds body) =
      zLamTelAux (ds.map (fun d a => semTm T val (a.reverse ++ base) d)) acc
        (fun xs => semTm T val (xs.reverse ++ acc.reverse ++ base) body)
  | [], acc, body => by simp [mkLams, zLamTelAux]
  | d :: ds, acc, body => by
    change zLam (semTm T val (acc.reverse ++ base) d)
      (fun b => semTm T val (b :: (acc.reverse ++ base)) (mkLams ds body)) = _
    apply zLam_congr
    intro b _
    have hstep := semTmMkLamsAux T val base ds (acc ++ [b]) body
    simpa [List.reverse_append, List.append_assoc] using hstep

theorem semTmMkLams (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{3})
    (ds : List DTm) (body : DTm) :
    semTm T val base (mkLams ds body) =
    zLamTel (ds.map (fun d a => semTm T val (a.reverse ++ base) d))
      (fun xs => semTm T val (xs.reverse ++ base) body) := by
  simpa using semTmMkLamsAux T val base ds [] body

theorem semTmParamVars (T : SemTables) (val : Nat → Nat)
    (ρ₁ pvals ρ₂ : List ZFCSet.{3}) :
    (paramVars pvals.length ρ₁.length).map (semTm T val (ρ₁ ++ pvals.reverse ++ ρ₂)) = pvals := by
  induction pvals generalizing ρ₁ ρ₂ with
  | nil => rfl
  | cons p ps ih =>
    change (ρ₁ ++ (p :: ps).reverse ++ ρ₂).getD (ρ₁.length + ps.length) zEmpty ::
      (paramVars ps.length ρ₁.length).map (semTm T val (ρ₁ ++ (p :: ps).reverse ++ ρ₂)) = p :: ps
    have hHead : (ρ₁ ++ (p :: ps).reverse ++ ρ₂).getD (ρ₁.length + ps.length) zEmpty = p := by
      rw [List.reverse_cons, List.append_assoc,
          listGetDAppendRight zEmpty ρ₁ ((ps.reverse ++ [p]) ++ ρ₂) (ρ₁.length + ps.length)
            (Nat.le_add_right _ _)]
      have hsub : ρ₁.length + ps.length - ρ₁.length = ps.length := natAddSubCancelLeft _ _
      rw [hsub, List.append_assoc,
          listGetDAppendRight zEmpty ps.reverse ([p] ++ ρ₂) ps.length (by simp)]
      have h0 : ps.length - ps.reverse.length = 0 := by simp
      rw [h0]; rfl
    have hTail : (paramVars ps.length ρ₁.length).map (semTm T val (ρ₁ ++ (p :: ps).reverse ++ ρ₂)) = ps := by
      have h := ih ρ₁ (p :: ρ₂)
      simpa [List.reverse_cons, List.append_assoc] using h
    exact congr2 List.cons hHead hTail

/-- Syntactic check that de Bruijn index `target` does not occur free in `t`. -/
def tmVarUnused (target : Nat) : DTm → Bool
  | .var k => !natEqBool k target
  | .sort _ => true
  | .const _ _ => true
  | .ind _ _ => true
  | .pi d c => tmVarUnused target d && tmVarUnused (target + 1) c
  | .lam d b => tmVarUnused target d && tmVarUnused (target + 1) b
  | .app f a => tmVarUnused target f && tmVarUnused target a
  | .letBind ty v b => tmVarUnused target ty && tmVarUnused target v && tmVarUnused (target + 1) b
  | .fix ty b => tmVarUnused target ty && tmVarUnused (target + 1) b
  | .ctor _ _ _ => true
  | .recTm _ _ => true

def tmListVarUnused (target : Nat) : List DTm → Bool
  | [] => true
  | t :: ts => tmVarUnused target t && tmListVarUnused target ts

def telVarUnused : Nat → List (DTm × XingLevel) → Bool
  | _, [] => true
  | target, (ty, _) :: rest => tmVarUnused target ty && telVarUnused (target + 1) rest

/-- Check that `t` does not reference any `recField` position among `prefixFields` (with `extra`
    inner binders above `prefixFields`). -/
def tmNoRecFieldRef (prefixFields : List DescField) (extra : Nat) (t : DTm) : Bool :=
  let rec go : Nat → List DescField → Bool
    | _, [] => true
    | idx, .plain _ _ :: rest => go (idx + 1) rest
    | idx, .recField _ _ :: rest =>
      tmVarUnused (extra + (prefixFields.length - 1 - idx)) t && go (idx + 1) rest
  go 0 prefixFields

def tmListNoRecFieldRef (prefixFields : List DescField) (extra : Nat) : List DTm → Bool
  | [] => true
  | t :: ts => tmNoRecFieldRef prefixFields extra t && tmListNoRecFieldRef prefixFields extra ts

def telNoRecFieldRef (prefixFields : List DescField) : Nat → List (DTm × XingLevel) → Bool
  | _, [] => true
  | extra, (ty, _) :: rest =>
    tmNoRecFieldRef prefixFields extra ty && telNoRecFieldRef prefixFields (extra + 1) rest

def ctorFieldsNoRecRef : List DescField → List DescField → Bool
  | _, [] => true
  | pre, .plain ty lvl :: rest =>
    tmNoRecFieldRef pre 0 ty && ctorFieldsNoRecRef (pre ++ [.plain ty lvl]) rest
  | pre, .recField binders retIndices :: rest =>
    telNoRecFieldRef pre 0 binders &&
    tmListNoRecFieldRef pre binders.length retIndices &&
    ctorFieldsNoRecRef (pre ++ [.recField binders retIndices]) rest

/-- Syntactic check that no constructor field or return index of `c` references an earlier
    `recField` variable (checked by `rfl` on the 5 `concreteEnv` inductives: `descFalse`, `descEq`,
    `descNat`, `descAnd`, `descExists`; strictly stronger than `DescEnvWf`). -/
def ctorNoRecRef (c : CtorDesc) : Bool :=
  ctorFieldsNoRecRef [] c.fields && tmListNoRecFieldRef c.fields 0 c.retIndices

/-- All constructors of `d : IndDesc` satisfy `ctorNoRecRef`. -/
def indNoRecRef (d : IndDesc) : Bool :=
  d.ctors.all ctorNoRecRef

/-- Pad `plainVals` with `zEmpty` in every `recField` slot of `prefixFields`. -/
def padPlainVals : List DescField → List ZFCSet.{3} → List ZFCSet.{3}
  | [], _ => []
  | .plain _ _ :: rest, a :: pvals => a :: padPlainVals rest pvals
  | .plain _ _ :: rest, [] => zEmpty :: padPlainVals rest []
  | .recField _ _ :: rest, pvals => zEmpty :: padPlainVals rest pvals

theorem padPlainValsLen :
    ∀ (fs : List DescField) (pvals : List ZFCSet.{3}), (padPlainVals fs pvals).length = fs.length
  | [], _ => rfl
  | .plain _ _ :: rest, _ :: pvals => congrArg Nat.succ (padPlainValsLen rest pvals)
  | .plain _ _ :: rest, [] => congrArg Nat.succ (padPlainValsLen rest [])
  | .recField _ _ :: rest, pvals => congrArg Nat.succ (padPlainValsLen rest pvals)

/-- Count `plain` fields in a `List DescField`. -/
def countPlainDescFields : List DescField → Nat
  | [] => 0
  | .plain _ _ :: rest => countPlainDescFields rest + 1
  | .recField _ _ :: rest => countPlainDescFields rest

theorem padPlainValsAppendPlain (pre : List DescField) (pvals : List ZFCSet.{3})
    (hLen : pvals.length = countPlainDescFields pre) (ty : DTm) (lvl : XingLevel) (a : ZFCSet.{3}) :
    padPlainVals (pre ++ [.plain ty lvl]) (pvals ++ [a]) = padPlainVals pre pvals ++ [a] := by
  induction pre generalizing pvals with
  | nil =>
    cases pvals with
    | nil => rfl
    | cons _ _ => cases hLen
  | cons f rest ih =>
    cases f with
    | plain _ _ =>
      cases pvals with
      | nil => cases hLen
      | cons p ps =>
        change p :: padPlainVals (rest ++ [.plain ty lvl]) (ps ++ [a]) = p :: (padPlainVals rest ps ++ [a])
        exact congrArg (List.cons p) (ih ps (Nat.succ.inj hLen))
    | recField _ _ =>
      change zEmpty :: padPlainVals (rest ++ [.plain ty lvl]) (pvals ++ [a]) =
        zEmpty :: (padPlainVals rest pvals ++ [a])
      exact congrArg (List.cons zEmpty) (ih pvals hLen)

theorem padPlainValsAppendRec (pre : List DescField) (pvals : List ZFCSet.{3})
    (hLen : pvals.length = countPlainDescFields pre) (bs : List (DTm × XingLevel)) (ri : List DTm) :
    padPlainVals (pre ++ [.recField bs ri]) pvals = padPlainVals pre pvals ++ [zEmpty] := by
  induction pre generalizing pvals with
  | nil =>
    cases pvals with
    | nil => rfl
    | cons _ _ => cases hLen
  | cons f rest ih =>
    cases f with
    | plain _ _ =>
      cases pvals with
      | nil => cases hLen
      | cons p ps =>
        change p :: padPlainVals (rest ++ [.recField bs ri]) ps = p :: (padPlainVals rest ps ++ [zEmpty])
        exact congrArg (List.cons p) (ih ps (Nat.succ.inj hLen))
    | recField _ _ =>
      change zEmpty :: padPlainVals (rest ++ [.recField bs ri]) pvals =
        zEmpty :: (padPlainVals rest pvals ++ [zEmpty])
      exact congrArg (List.cons zEmpty) (ih pvals hLen)

theorem semTmVarUnused (T : SemTables) (val : Nat → Nat) :
    ∀ (t : DTm) (ρ₁ ρ₂ : List ZFCSet.{3}) (x y : ZFCSet.{3}),
      tmVarUnused ρ₁.length t = true →
      semTm T val (ρ₁ ++ x :: ρ₂) t = semTm T val (ρ₁ ++ y :: ρ₂) t := by
  intro t
  induction t with
  | var k =>
    intro ρ₁ ρ₂ x y hu
    change (ρ₁ ++ x :: ρ₂).getD k zEmpty = (ρ₁ ++ y :: ρ₂).getD k zEmpty
    cases Nat.lt_trichotomy k ρ₁.length with
    | inl hlt =>
      rw [listGetDAppendLeft zEmpty ρ₁ (x :: ρ₂) k hlt,
          listGetDAppendLeft zEmpty ρ₁ (y :: ρ₂) k hlt]
    | inr hge =>
      cases hge with
      | inl heq =>
        rw [heq] at hu
        change (!natEqBool ρ₁.length ρ₁.length) = true at hu
        rw [natEqBoolRefl] at hu
        exact Bool.noConfusion hu
      | inr hgt =>
        rw [listGetDAppendRight zEmpty ρ₁ (x :: ρ₂) k (Nat.le_of_lt hgt),
            listGetDAppendRight zEmpty ρ₁ (y :: ρ₂) k (Nat.le_of_lt hgt)]
        have hpos : k - ρ₁.length = (k - ρ₁.length - 1) + 1 := by omega
        rw [hpos]; rfl
  | sort _ => intro _ _ _ _ _; rfl
  | const _ _ => intro _ _ _ _ _; rfl
  | ind _ _ => intro _ _ _ _ _; rfl
  | pi A B ihA ihB =>
    intro ρ₁ ρ₂ x y hu
    have ⟨hA, hB⟩ := boolAndTrue hu
    change zPi (semTm T val (ρ₁ ++ x :: ρ₂) A) (fun a => semTm T val (a :: (ρ₁ ++ x :: ρ₂)) B) = _
    rw [ihA ρ₁ ρ₂ x y hA]
    exact zPi_congr (fun a _ => ihB (a :: ρ₁) ρ₂ x y hB)
  | lam A b ihA ihb =>
    intro ρ₁ ρ₂ x y hu
    have ⟨hA, hb⟩ := boolAndTrue hu
    change zLam (semTm T val (ρ₁ ++ x :: ρ₂) A) (fun a => semTm T val (a :: (ρ₁ ++ x :: ρ₂)) b) = _
    rw [ihA ρ₁ ρ₂ x y hA]
    exact zLam_congr (fun a _ => ihb (a :: ρ₁) ρ₂ x y hb)
  | app f a ihf iha =>
    intro ρ₁ ρ₂ x y hu
    have ⟨hf, ha⟩ := boolAndTrue hu
    change zApp (semTm T val (ρ₁ ++ x :: ρ₂) f) (semTm T val (ρ₁ ++ x :: ρ₂) a) = _
    rw [ihf ρ₁ ρ₂ x y hf, iha ρ₁ ρ₂ x y ha]; rfl
  | letBind _ v b _ ihv ihb =>
    intro ρ₁ ρ₂ x y hu
    have ⟨h1, hb⟩ := boolAndTrue hu
    have ⟨_, hv⟩ := boolAndTrue h1
    change semTm T val (semTm T val (ρ₁ ++ x :: ρ₂) v :: (ρ₁ ++ x :: ρ₂)) b = _
    rw [ihv ρ₁ ρ₂ x y hv]
    exact ihb (semTm T val (ρ₁ ++ y :: ρ₂) v :: ρ₁) ρ₂ x y hb
  | fix _ _ => intro _ _ _ _ _; rfl
  | ctor _ _ _ => intro _ _ _ _ _; rfl
  | recTm _ _ => intro _ _ _ _ _; rfl

/-- Extract plain field values from a full argument list according to `List DescField`. -/
def extractPlainDescVals : List DescField → List ZFCSet.{3} → List ZFCSet.{3}
  | [], _ => []
  | .plain _ _ :: rest, a :: args => a :: extractPlainDescVals rest args
  | .recField _ _ :: rest, _ :: args => extractPlainDescVals rest args
  | _, [] => []

theorem extractPlainDescValsLen :
    ∀ (fs : List DescField) (args : List ZFCSet.{3}),
      args.length = fs.length → (extractPlainDescVals fs args).length = countPlainDescFields fs
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | .plain _ _ :: rest, _ :: args, h =>
    congrArg Nat.succ (extractPlainDescValsLen rest args (Nat.succ.inj h))
  | .recField _ _ :: rest, _ :: args, h =>
    extractPlainDescValsLen rest args (Nat.succ.inj h)

private theorem semTmAgreeEnv (T : SemTables) (val : Nat → Nat) :
    ∀ (t : DTm) (ρ₁ ρ₂ : List ZFCSet.{3}),
      (∀ k, tmVarUnused k t = false → ρ₁.getD k zEmpty = ρ₂.getD k zEmpty) →
      semTm T val ρ₁ t = semTm T val ρ₂ t := by
  intro t
  induction t with
  | var k =>
    intro ρ₁ ρ₂ h
    apply h k
    change (!natEqBool k k) = false
    rw [natEqBoolRefl]; rfl
  | sort _ => intro _ _ _; rfl
  | const _ _ => intro _ _ _; rfl
  | ind _ _ => intro _ _ _; rfl
  | pi A B ihA ihB =>
    intro ρ₁ ρ₂ h
    have hA : semTm T val ρ₁ A = semTm T val ρ₂ A := ihA ρ₁ ρ₂ (fun k hk => h k (by
      change (tmVarUnused k A && tmVarUnused (k + 1) B) = false
      rw [hk]; rfl))
    change zPi (semTm T val ρ₁ A) _ = zPi (semTm T val ρ₂ A) _
    rw [hA]
    apply zPi_congr
    intro a _
    refine ihB (a :: ρ₁) (a :: ρ₂) (fun k hk => ?_)
    cases k with
    | zero => rfl
    | succ k' =>
      exact h k' (by
        change (tmVarUnused k' A && tmVarUnused (k' + 1) B) = false
        rw [hk, Bool.and_false])
  | lam A b ihA ihb =>
    intro ρ₁ ρ₂ h
    have hA : semTm T val ρ₁ A = semTm T val ρ₂ A := ihA ρ₁ ρ₂ (fun k hk => h k (by
      change (tmVarUnused k A && tmVarUnused (k + 1) b) = false
      rw [hk]; rfl))
    change zLam (semTm T val ρ₁ A) _ = zLam (semTm T val ρ₂ A) _
    rw [hA]
    apply zLam_congr
    intro a _
    refine ihb (a :: ρ₁) (a :: ρ₂) (fun k hk => ?_)
    cases k with
    | zero => rfl
    | succ k' =>
      exact h k' (by
        change (tmVarUnused k' A && tmVarUnused (k' + 1) b) = false
        rw [hk, Bool.and_false])
  | app f a ihf iha =>
    intro ρ₁ ρ₂ h
    change zApp (semTm T val ρ₁ f) (semTm T val ρ₁ a) = zApp (semTm T val ρ₂ f) (semTm T val ρ₂ a)
    rw [ihf ρ₁ ρ₂ (fun k hk => h k (by change (tmVarUnused k f && tmVarUnused k a) = false; rw [hk]; rfl)),
        iha ρ₁ ρ₂ (fun k hk => h k (by change (tmVarUnused k f && tmVarUnused k a) = false; rw [hk, Bool.and_false]))]
  | letBind ty v b _ ihv ihb =>
    intro ρ₁ ρ₂ h
    have hv : semTm T val ρ₁ v = semTm T val ρ₂ v := ihv ρ₁ ρ₂ (fun k hk => h k (by
      change ((tmVarUnused k ty && tmVarUnused k v) && tmVarUnused (k + 1) b) = false
      rw [hk, Bool.and_false]; rfl))
    change semTm T val (semTm T val ρ₁ v :: ρ₁) b = semTm T val (semTm T val ρ₂ v :: ρ₂) b
    rw [hv]
    refine ihb (semTm T val ρ₂ v :: ρ₁) (semTm T val ρ₂ v :: ρ₂) (fun k hk => ?_)
    cases k with
    | zero => rfl
    | succ k' =>
      exact h k' (by
        change ((tmVarUnused k' ty && tmVarUnused k' v) && tmVarUnused (k' + 1) b) = false
        rw [hk, Bool.and_false])
  | fix _ _ => intro _ _ _; rfl
  | ctor _ _ _ => intro _ _ _; rfl
  | recTm _ _ => intro _ _ _; rfl

private theorem padPlainValsGetD :
    ∀ (fs : List DescField) (args : List ZFCSet.{3}),
      args.length = fs.length →
      ∀ (i : Nat), i < fs.length →
        (match listGetOpt fs i with
         | some (.plain _ _) => (padPlainVals fs (extractPlainDescVals fs args)).getD i zEmpty = args.getD i zEmpty
         | _ => True)
  | [], [], _, _, hi => (Nat.not_lt_zero _ hi).elim
  | [], _ :: _, h, _, _ => Nat.noConfusion h
  | _ :: _, [], h, _, _ => Nat.noConfusion h
  | .plain _ _ :: _, _ :: _, _, 0, _ => rfl
  | .plain _ _ :: rest, _ :: args, h, i + 1, hi =>
      padPlainValsGetD rest args (Nat.succ.inj h) i (Nat.lt_of_succ_lt_succ hi)
  | .recField _ _ :: _, _ :: _, _, 0, _ => trivial
  | .recField _ _ :: rest, _ :: args, h, i + 1, hi =>
      padPlainValsGetD rest args (Nat.succ.inj h) i (Nat.lt_of_succ_lt_succ hi)

private theorem tmNoRecFieldRefGoSpec (pre : List DescField) (extra : Nat) (t : DTm) :
    ∀ (idx : Nat) (rem : List DescField),
      tmNoRecFieldRef.go pre extra t idx rem = true →
      ∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
        listGetOpt rem j = some (.recField bs ri) →
        tmVarUnused (extra + (pre.length - 1 - (idx + j))) t = true
  | _, [], _, _, _, _, h => nomatch h
  | idx, .plain _ _ :: rest, hgo, 0, _, _, h => nomatch h
  | idx, .plain _ _ :: rest, hgo, j + 1, bs, ri, h => by
    have h1 := tmNoRecFieldRefGoSpec pre extra t (idx + 1) rest hgo j bs ri h
    have hIdx : idx + 1 + j = idx + (j + 1) := by omega
    rw [hIdx] at h1
    exact h1
  | idx, .recField _ _ :: rest, hgo, 0, _, _, _ => by
    have ⟨h1, _⟩ := boolAndTrue hgo
    simpa using h1
  | idx, .recField _ _ :: rest, hgo, j + 1, bs, ri, h => by
    have ⟨_, h2⟩ := boolAndTrue hgo
    have h1 := tmNoRecFieldRefGoSpec pre extra t (idx + 1) rest h2 j bs ri h
    have hIdx : idx + 1 + j = idx + (j + 1) := by omega
    rw [hIdx] at h1
    exact h1

/-- Key irrelevance theorem: when `tmNoRecFieldRef pre bvals.length t = true`, replacing all
    `recField` values in `allArgs` by dummy `zEmpty` via `padPlainVals` does not change `semTm`. -/
theorem semTmNoRecRef (T : SemTables) (val : Nat → Nat)
    (pre : List DescField) (allArgs bvals base : List ZFCSet.{3}) (t : DTm)
    (hLen : allArgs.length = pre.length)
    (hNoRef : tmNoRecFieldRef pre bvals.length t = true) :
    semTm T val (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ base) t =
    semTm T val (bvals.reverse ++ allArgs.reverse ++ base) t := by
  apply semTmAgreeEnv
  intro k hk
  let pad := padPlainVals pre (extractPlainDescVals pre allArgs)
  have hpadLen : pad.length = pre.length := padPlainValsLen pre _
  by_cases h1 : k < bvals.length
  · rw [List.append_assoc, List.append_assoc,
        listGetDAppendLeft zEmpty bvals.reverse _ k (by simpa using h1),
        listGetDAppendLeft zEmpty bvals.reverse _ k (by simpa using h1)]
  · have hge1 : bvals.length ≤ k := Nat.le_of_not_lt h1
    rw [List.append_assoc, List.append_assoc,
        listGetDAppendRight zEmpty bvals.reverse _ k (by simpa using hge1),
        listGetDAppendRight zEmpty bvals.reverse _ k (by simpa using hge1)]
    have hrevLen : bvals.reverse.length = bvals.length := List.length_reverse
    rw [hrevLen]
    let k' := k - bvals.length
    by_cases h2 : k' < pre.length
    · rw [listGetDAppendLeft zEmpty pad.reverse base k' (by simpa [hpadLen] using h2),
          listGetDAppendLeft zEmpty allArgs.reverse base k' (by simpa [hLen] using h2),
          listGetDReverse zEmpty pad k' (by simpa [hpadLen] using h2),
          listGetDReverse zEmpty allArgs k' (by simpa [hLen] using h2)]
      rw [hpadLen, hLen]
      let i := pre.length - 1 - k'
      have hiLt : i < pre.length := by omega
      have hOpt : ∃ f, listGetOpt pre i = some f := by
        have aux : ∀ (xs : List DescField) (n : Nat), n < xs.length → ∃ f, listGetOpt xs n = some f := by
          intro xs; induction xs with
          | nil => intro _ hn; exact (Nat.not_lt_zero _ hn).elim
          | cons x xs ih =>
            intro n hn; cases n with
            | zero => exact ⟨x, rfl⟩
            | succ n' => exact ih n' (Nat.lt_of_succ_lt_succ hn)
        exact aux pre i hiLt
      obtain ⟨f, hf⟩ := hOpt
      cases f with
      | plain ty lvl =>
        have hEq := padPlainValsGetD pre allArgs hLen i hiLt
        rw [hf] at hEq
        exact hEq
      | recField bs ri =>
        have hu := tmNoRecFieldRefGoSpec pre bvals.length t 0 pre hNoRef i bs ri hf
        have hIdx : bvals.length + (pre.length - 1 - (0 + i)) = k := by omega
        rw [hIdx] at hu
        rw [hu] at hk
        exact Bool.noConfusion hk
    · have hge2 : pre.length ≤ k' := Nat.le_of_not_lt h2
      rw [listGetDAppendRight zEmpty pad.reverse base k' (by simpa [hpadLen] using hge2),
          listGetDAppendRight zEmpty allArgs.reverse base k' (by simpa [hLen] using hge2)]
      simp [hpadLen, hLen]

/-! ### Semantic Agreement Under Table Extension (`semTmAgree`) -/

/-- Two semantic tables agree on all inductive tags and constant ids mentioned in `t`. -/
def TablesAgreeOnTm (T₁ T₂ : SemTables) : DTm → Prop
  | .var _ => True
  | .sort _ => True
  | .const id _ => ∀ ls, T₁.constVal id ls = T₂.constVal id ls
  | .ind tag _ => ∀ ls, T₁.indVal tag ls = T₂.indVal tag ls
  | .pi d c => TablesAgreeOnTm T₁ T₂ d ∧ TablesAgreeOnTm T₁ T₂ c
  | .lam d b => TablesAgreeOnTm T₁ T₂ d ∧ TablesAgreeOnTm T₁ T₂ b
  | .app f a => TablesAgreeOnTm T₁ T₂ f ∧ TablesAgreeOnTm T₁ T₂ a
  | .letBind ty v b => TablesAgreeOnTm T₁ T₂ ty ∧ TablesAgreeOnTm T₁ T₂ v ∧ TablesAgreeOnTm T₁ T₂ b
  | .fix ty b => TablesAgreeOnTm T₁ T₂ ty ∧ TablesAgreeOnTm T₁ T₂ b
  | .ctor tag ci _ => ∀ ls, T₁.ctorVal tag ci ls = T₂.ctorVal tag ci ls
  | .recTm tag _ => ∀ ls, T₁.recVal tag ls = T₂.recVal tag ls

theorem semTmAgree {T₁ T₂ : SemTables} (val : Nat → Nat) :
    ∀ {t : DTm} (ρ : List ZFCSet.{3}),
      TablesAgreeOnTm T₁ T₂ t → semTm T₁ val ρ t = semTm T₂ val ρ t := by
  intro t
  induction t with
  | var _ => intro _ _; rfl
  | sort _ => intro _ _; rfl
  | const id ls => intro _ h; exact h _
  | ind tag ls => intro _ h; exact h _
  | pi A B ihA ihB =>
    intro ρ ⟨hA, hB⟩
    change zPi (semTm T₁ val ρ A) (fun a => semTm T₁ val (a :: ρ) B) =
           zPi (semTm T₂ val ρ A) (fun a => semTm T₂ val (a :: ρ) B)
    rw [ihA ρ hA]
    exact zPi_congr (fun a _ => ihB (a :: ρ) hB)
  | lam A b ihA ihb =>
    intro ρ ⟨hA, hb⟩
    change zLam (semTm T₁ val ρ A) (fun a => semTm T₁ val (a :: ρ) b) =
           zLam (semTm T₂ val ρ A) (fun a => semTm T₂ val (a :: ρ) b)
    rw [ihA ρ hA]
    exact zLam_congr (fun a _ => ihb (a :: ρ) hb)
  | app f a ihf iha =>
    intro ρ ⟨hf, ha⟩
    change zApp (semTm T₁ val ρ f) (semTm T₁ val ρ a) = zApp (semTm T₂ val ρ f) (semTm T₂ val ρ a)
    rw [ihf ρ hf, iha ρ ha]
  | letBind _ v b _ ihv ihb =>
    intro ρ ⟨_, hv, hb⟩
    change semTm T₁ val (semTm T₁ val ρ v :: ρ) b = semTm T₂ val (semTm T₂ val ρ v :: ρ) b
    rw [ihv ρ hv, ihb]
    exact hb
  | fix _ _ => intro _ _; rfl
  | ctor tag ci ls => intro _ h; exact h _
  | recTm tag ls => intro _ h; exact h _

/-! ## 4. Translating `IndDesc` to `AczelUniverse.IndShape` & Telescope Exact Equality -/

/-- Parameter telescope domains in `ZFCSet.{3}` for inductive `d` at evaluated levels `lvlVals`. -/
noncomputable def semParamTel (T : SemTables) (lvlVals : List Nat) (d : IndDesc) :
    List (List ZFCSet.{3} → ZFCSet.{3}) :=
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  (d.params.map Prod.fst).map (fun ty acc => semTm T val₀ acc.reverse ty)

/-- Index telescope domains in `ZFCSet.{3}` for inductive `d` given parameter values `pvals`. -/
noncomputable def semIdxTel (T : SemTables) (lvlVals : List Nat) (d : IndDesc)
    (pvals : List ZFCSet.{3}) : List (List ZFCSet.{3} → ZFCSet.{3}) :=
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  (d.indices.map Prod.fst).map (fun ty acc => semTm T val₀ (acc.reverse ++ pvals.reverse) ty)

/-- Translate a `DescField` (preceded by `pre`) into an `AczelUniverse.FieldShape`. -/
noncomputable def descFieldToShape (T : SemTables) (val₀ : Nat → Nat)
    (pvals : List ZFCSet.{3}) (pre : List DescField) : DescField → FieldShape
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
    (pvals : List ZFCSet.{3}) : List DescField → List DescField → List FieldShape
  | _, [] => []
  | pre, f :: rest =>
      descFieldToShape T val₀ pvals pre f :: descFieldsToShapes T val₀ pvals (pre ++ [f]) rest

/-- Translate a `CtorDesc` into an `AczelUniverse.CtorShape`. -/
noncomputable def ctorDescToShape (T : SemTables) (lvlVals : List Nat)
    (pvals : List ZFCSet.{3}) (c : CtorDesc) : CtorShape :=
  let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
  { fields := descFieldsToShapes T val₀ pvals [] c.fields
    retIdx := fun plainVals =>
      zTuple (c.retIndices.map (semTm T val₀ ((padPlainVals c.fields plainVals).reverse ++ pvals.reverse))) }

/-- Translate an `IndDesc` (at evaluated levels `lvlVals` and parameter values `pvals`) into an
    `AczelUniverse.IndShape`. -/
noncomputable def indDescToShape (T : SemTables) (lvlVals : List Nat)
    (pvals : List ZFCSet.{3}) (d : IndDesc) : IndShape where
  idxSet := zEmpty
  ctors := d.ctors.map (ctorDescToShape T lvlVals pvals)

/-- Semantic motive application helper unpacking an `M`-tuple of indices. -/
noncomputable def semMotiveFn (numIndices : Nat) (motiveVal idxTuple maj : ZFCSet.{3}) : ZFCSet.{3} :=
  zAppTel motiveVal (zTupleUnpack numIndices idxTuple ++ [maj])

theorem descFieldsToShapesLen (T : SemTables) (val₀ : Nat → Nat) (pvals : List ZFCSet.{3}) :
    ∀ (pre fs : List DescField), (descFieldsToShapes T val₀ pvals pre fs).length = fs.length
  | _, [] => rfl
  | pre, f :: fs => congrArg Nat.succ (descFieldsToShapesLen T val₀ pvals (pre ++ [f]) fs)

theorem extractPlainValsDescEq (T : SemTables) (val₀ : Nat → Nat) (pvals : List ZFCSet.{3}) :
    ∀ (pre fs : List DescField) (args : List ZFCSet.{3}),
      extractPlainVals (descFieldsToShapes T val₀ pvals pre fs) args =
      extractPlainDescVals fs args
  | _, [], _ => rfl
  | _, .plain _ _ :: _, [] => rfl
  | _, .recField _ _ :: _, [] => rfl
  | pre, .plain ty lvl :: rest, a :: args =>
      congrArg (List.cons a) (extractPlainValsDescEq T val₀ pvals (pre ++ [.plain ty lvl]) rest args)
  | pre, .recField bs ri :: rest, _ :: args =>
      extractPlainValsDescEq T val₀ pvals (pre ++ [.recField bs ri]) rest args

theorem countRecFieldsDescEq (T : SemTables) (val₀ : Nat → Nat) (pvals : List ZFCSet.{3}) :
    ∀ (pre fs : List DescField),
      AczelUniverse.countRecFields (descFieldsToShapes T val₀ pvals pre fs) =
      Dao.Core.WenSemantics.XingDesc.countRecFields fs
  | _, [] => rfl
  | pre, .plain ty lvl :: rest =>
      countRecFieldsDescEq T val₀ pvals (pre ++ [.plain ty lvl]) rest
  | pre, .recField bs ri :: rest =>
      congrArg Nat.succ (countRecFieldsDescEq T val₀ pvals (pre ++ [.recField bs ri]) rest)

/-- Semantic context satisfaction: every entry in `Γ` is satisfied by the corresponding value in `ρ`. -/
def SemCtxSat (T : SemTables) (val : Nat → Nat) : List DCtxEntry → List ZFCSet.{3} → Prop
  | [], [] => True
  | .bind A :: Γ, x :: ρ => x ∈ semTm T val ρ A ∧ SemCtxSat T val Γ ρ
  | .defn A v :: Γ, x :: ρ => x ∈ semTm T val ρ A ∧ x = semTm T val ρ v ∧ SemCtxSat T val Γ ρ
  | _, _ => False

theorem semCtxSatLookupTy {T : SemTables} {val : Nat → Nat} :
    ∀ {Γ : List DCtxEntry} {ρ : List ZFCSet.{3}} {k : Nat} {A : DTm},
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
    ∀ {Γ : List DCtxEntry} {ρ : List ZFCSet.{3}} {k : Nat} {v : DTm},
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

private theorem plainFieldsCtxAppendPlain :
    ∀ (xs : List DescField) (ty : DTm) (l : XingLevel) (Γ : List DCtxEntry),
      plainFieldsCtx (xs ++ [.plain ty l]) Γ = .bind ty :: plainFieldsCtx xs Γ
  | [], _, _, _ => rfl
  | .plain _ _ :: rest, ty, l, Γ => plainFieldsCtxAppendPlain rest ty l (.bind _ :: Γ)
  | .recField _ _ :: rest, ty, l, Γ => plainFieldsCtxAppendPlain rest ty l (.bind (.sort .zero) :: Γ)

private theorem plainFieldsCtxAppendRec :
    ∀ (xs : List DescField) (bs : List (DTm × XingLevel)) (ri : List DTm) (Γ : List DCtxEntry),
      plainFieldsCtx (xs ++ [.recField bs ri]) Γ = .bind (.sort .zero) :: plainFieldsCtx xs Γ
  | [], _, _, _ => rfl
  | .plain _ _ :: rest, bs, ri, Γ => plainFieldsCtxAppendRec rest bs ri (.bind _ :: Γ)
  | .recField _ _ :: rest, bs, ri, Γ => plainFieldsCtxAppendRec rest bs ri (.bind (.sort .zero) :: Γ)

private theorem semCtxSatTelCtx {T : SemTables} {val : Nat → Nat} :
    ∀ (ts : List (DTm × XingLevel)) (Γ : List DCtxEntry) (acc xs base : List ZFCSet.{3}),
      SemCtxSat T val Γ (acc.reverse ++ base) →
      ValidTelAux ((ts.map Prod.fst).map (fun ty (a : List ZFCSet.{3}) => semTm T val (a.reverse ++ base) ty)) acc xs →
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

private theorem semCtxSatParamTel {T : SemTables} {lvlVals : List Nat} {d : IndDesc}
    {pvals : List ZFCSet.{3}} (hpvals : ValidTel (semParamTel T lvlVals d) pvals) :
    SemCtxSat T (fun p => lvlVals.getD p 0) (telCtx d.params []) pvals.reverse := by
  have hEq : semParamTel T lvlVals d =
      (d.params.map Prod.fst).map (fun ty (a : List ZFCSet.{3}) =>
        semTm T (fun p => lvlVals.getD p 0) (a.reverse ++ []) ty) := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        ts.map (fun ty (a : List ZFCSet.{3}) => semTm T (fun p => lvlVals.getD p 0) a.reverse ty) =
        ts.map (fun ty (a : List ZFCSet.{3}) => semTm T (fun p => lvlVals.getD p 0) (a.reverse ++ []) ty) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts iht => exact congr2 List.cons (by funext a; simp only [List.append_nil]) iht
    exact aux (d.params.map Prod.fst)
  have h := semCtxSatTelCtx d.params [] [] pvals [] trivial (hEq ▸ hpvals)
  simpa using h

private theorem semCtxSatPlainFieldsOfCtorValid {T : SemTables} {val₀ : Nat → Nat} {d : IndDesc}
    {fam : ZFCSet.{3} → ZFCSet.{3}} {pvals : List ZFCSet.{3}} :
    ∀ (pre fs : List DescField) (pv args : List ZFCSet.{3}),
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

private theorem ctorFieldsValidGetRec {T : SemTables} {val₀ : Nat → Nat} {d : IndDesc}
    {fam : ZFCSet.{3} → ZFCSet.{3}} {pvals : List ZFCSet.{3}} :
    ∀ (pre fs : List DescField) (pv args : List ZFCSet.{3}) (j : Nat)
      (bs : List (DTm × XingLevel)) (ri : List DTm),
      pv.length = countPlainDescFields pre →
      SemCtxSat T val₀ (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre pv).reverse ++ pvals.reverse) →
      CtorFieldsValid fam (descFieldsToShapes T val₀ pvals pre fs) pv args →
      listGetOpt fs j = some (.recField bs ri) →
      SemCtxSat T val₀ (plainFieldsCtx (pre ++ listTake j fs) (telCtx d.params []))
        ((padPlainVals (pre ++ listTake j fs) (pv ++ extractPlainDescVals (listTake j fs) (uTake j args))).reverse ++ pvals.reverse) ∧
      args.getD j zEmpty ∈
        zPiTel ((bs.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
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

private theorem recIndLvlsLen (d : IndDesc) (recLvls : List XingLevel)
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
    (tag : Nat) (d : IndDesc) (pvals : List ZFCSet.{3}) : ZFCSet.{3} :=
  zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
    zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun _ => zU motiveLvlVal))

/-- Semantic minor premise domain for constructor `ci` (`c`). -/
noncomputable def semMinorDom (T : SemTables) (indLvlVals : List Nat) (tag ci : Nat)
    (d : IndDesc) (c : CtorDesc) (pvals : List ZFCSet.{3}) (motiveVal : ZFCSet.{3}) : ZFCSet.{3} :=
  zMinorType (T.indFam tag indLvlVals pvals) (semMotiveFn d.indices.length motiveVal)
    (fun allArgs => zAppTel (T.ctorVal tag ci indLvlVals) (pvals ++ allArgs))
    (ctorDescToShape T indLvlVals pvals c)

/-- Telescope of all minor premise domains for `cs` starting at constructor index `ci`. -/
noncomputable def semMinorTels (T : SemTables) (indLvlVals : List Nat) (tag : Nat)
    (d : IndDesc) (pvals : List ZFCSet.{3}) (motiveVal : ZFCSet.{3}) :
    Nat → List CtorDesc → List (List ZFCSet.{3} → ZFCSet.{3})
  | _, [] => []
  | ci, c :: cs =>
      (fun _ => semMinorDom T indLvlVals tag ci d c pvals motiveVal) ::
        semMinorTels T indLvlVals tag d pvals motiveVal (ci + 1) cs

/-- Semantic recursor type matching `recType tag d recLvls`. -/
noncomputable def semRecDom (T : SemTables) (recLvlVals : List Nat) (tag : Nat) (d : IndDesc) :
    ZFCSet.{3} :=
  let indLvlVals := recIndLvlVals d recLvlVals
  let motiveLvlVal := recMotiveLvlVal d recLvlVals
  zPiTel (semParamTel T indLvlVals d) (fun pvals =>
    zPi (semMotiveDom T indLvlVals motiveLvlVal tag d pvals) (fun motiveVal =>
      zPiTel (semMinorTels T indLvlVals tag d pvals motiveVal 0 d.ctors) (fun _ =>
        zPiTel (semIdxTel T indLvlVals d pvals) (fun idxs =>
          zPi (T.indFam tag indLvlVals pvals (zTuple idxs)) (fun maj =>
            semMotiveFn d.indices.length motiveVal (zTuple idxs) maj)))))

/-- Semantic list of induction-hypothesis values matching `buildIhs`. -/
noncomputable def semBuildIhs (T : SemTables) (val₀ : Nat → Nat) (recPrefix : ZFCSet.{3})
    (pvals allArgs : List ZFCSet.{3}) : Nat → List DescField → List ZFCSet.{3}
  | _, [] => []
  | j, .plain _ _ :: fs => semBuildIhs T val₀ recPrefix pvals allArgs (j + 1) fs
  | j, .recField binders retIndices :: fs =>
      let preVals := (uTake j allArgs).reverse ++ pvals.reverse
      let bs := (binders.map Prod.fst).map (fun ty (acc : List ZFCSet.{3}) => semTm T val₀ (acc.reverse ++ preVals) ty)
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

private theorem semTmIndArityEq (T : SemTables) (val : Nat → Nat) (d : IndDesc)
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
      (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ []) ty) = semParamTel T lvlVals d := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ []) ty) =
        ts.map (fun ty (acc : List ZFCSet.{3}) => semTm T val₀ acc.reverse ty) := by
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
      (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
      semIdxTel T lvlVals d pvals := by
    unfold semIdxTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
        ts.map (fun ty (acc : List ZFCSet.{3}) => semTm T val₀ (acc.reverse ++ pvals.reverse) ty) := by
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

private theorem extractPlainDescValsAppend :
    ∀ (fs₁ fs₂ : List DescField) (xs₁ xs₂ : List ZFCSet.{3}),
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
    (δ : List ZFCSet.{3}) :
    ∀ (ts : List DTm) (ρ₁ ρ₂ : List ZFCSet.{3}) (acc : List ZFCSet.{3}),
      acc.length = ρ₁.length →
      ∀ (i : Nat) (t : DTm), listGetOpt (shiftTel δ.length ρ₁.length ts) i = some t →
      ∀ (pre : List ZFCSet.{3}), pre.length = i →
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

private theorem telNoRecFieldRefGet (pre : List DescField) :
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

private theorem tmListNoRecFieldRefGet (pre : List DescField) (extra : Nat) :
    ∀ (ts : List DTm),
      tmListNoRecFieldRef pre extra ts = true →
      ∀ t, t ∈ ts → tmNoRecFieldRef pre extra t = true
  | [], _, _, h => nomatch h
  | x :: xs, hlist, t, ht => by
    have ⟨h1, h2⟩ := boolAndTrue hlist
    cases ht with
    | head => exact h1
    | tail _ hmem => exact tmListNoRecFieldRefGet pre extra xs h2 t hmem

private theorem descFieldsWfBoolGet (tag univBound numIndices : Nat) :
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

private theorem telWfBoolGet (tag univBound : Nat) :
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
    (pvals : List ZFCSet.{3}) (hpLen : pvals.length = d.params.length)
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
      (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
      semIdxTel T lvlVals d pvals := by
    unfold semIdxTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ pvals.reverse) ty) =
        ts.map (fun ty (acc : List ZFCSet.{3}) => semTm T val₀ (acc.reverse ++ pvals.reverse) ty) := by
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
    (pvals : List ZFCSet.{3}) (hpLen : pvals.length = d.params.length)
    (hIndApply : ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
      zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
      T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs))
    (ret : DTm) (retSem : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}) :
    ∀ (pre fs : List DescField) (allArgs : List ZFCSet.{3}),
      allArgs.length = pre.length →
      SemCtxSat T (fun p => (lvls.map (evalLevel val)).getD p 0)
        (plainFieldsCtx pre (telCtx d.params []))
        ((padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) →
      ctorFieldsNoRecRef pre fs = true →
      (∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
        listGetOpt fs j = some (.recField bs ri) →
        ∀ (plainPrefix bvals : List ZFCSet.{3}),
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
          zPiTel ((binders.map Prod.fst).map (fun bTy (bvals : List ZFCSet.{3}) =>
            semTm T val₀ (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) bTy))
            (fun bvals => T.indFam tag lvlVals pvals
              (zTuple (retIndices.map (semTm T val₀
                (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse))))) := by
        unfold ctorFieldType
        rw [semTmMkPis]
        have hbMap : (instUnivList (levelAt lvls) (binders.map Prod.fst)).map
            (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
            (binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
              semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
          have aux : ∀ ts : List DTm,
              (instUnivList (levelAt lvls) ts).map
                (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
              ts.map (fun bTy (acc : List ZFCSet.{3}) => semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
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
          have hbvalsPad : ValidTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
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
        ∀ (plainPrefix bvals : List ZFCSet.{3}),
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

private theorem semCtorTypeEq (T : SemTables) (val : Nat → Nat)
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
      (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ []) ty) = semParamTel T lvlVals d := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ []) ty) =
        ts.map (fun ty (acc : List ZFCSet.{3}) => semTm T val₀ acc.reverse ty) := by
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
    (pvals allArgs : List ZFCSet.{3}) (motiveVal : ZFCSet.{3})
    (hAllLen : allArgs.length = c.fields.length)
    (hRetLen : ∀ (j : Nat) (bs : List (DTm × XingLevel)) (ri : List DTm),
      listGetOpt c.fields j = some (.recField bs ri) → ri.length = d.indices.length)
    (ret : DTm) (retVal : ZFCSet.{3}) :
    ∀ (pre fs : List DescField) (ihAcc : List ZFCSet.{3}),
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
          zPiTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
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
    (pvals : List ZFCSet.{3}) (hpvals : ValidTel (semParamTel T (lvls.map (evalLevel val)) d) pvals)
    (hIndApply : ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
      zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
      T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs))
    (motiveVal : ZFCSet.{3}) :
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
  have hFieldsEq : ∀ (pre fs : List DescField) (allArgs : List ZFCSet.{3}),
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
            zPiTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
              semTm T val₀ (acc.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse) bTy))
              (fun bvals => T.indFam tag lvlVals pvals
                (zTuple (retIndices.map (semTm T val₀
                  (bvals.reverse ++ (padPlainVals pre (extractPlainDescVals pre allArgs)).reverse ++ pvals.reverse))))) := by
          rw [hDomSh]
          unfold ctorFieldType
          rw [semTmMkPis]
          have hbMap : (instUnivList (levelAt lvls) (binders.map Prod.fst)).map
              (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
              (binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
                semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
            have aux : ∀ ts : List DTm,
                (instUnivList (levelAt lvls) ts).map
                  (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ (allArgs.reverse ++ pvals.reverse)) ty) =
                ts.map (fun bTy (acc : List ZFCSet.{3}) => semTm T val₀ (acc.reverse ++ allArgs.reverse ++ pvals.reverse) bTy) := by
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
            have hbvalsPad : ValidTel ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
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

private theorem semRecTypeEq (T : SemTables) (val : Nat → Nat)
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
      (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ []) ty) = semParamTel T indLvlVals d := by
    unfold semParamTel
    have aux : ∀ ts : List DTm,
        (instUnivList (levelAt lvls) ts).map (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ []) ty) =
        ts.map (fun ty (acc : List ZFCSet.{3}) => semTm T val₀ acc.reverse ty) := by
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
      (fun ty (acc : List ZFCSet.{3}) => semTm T val (acc.reverse ++ (minorVals.reverse ++ motiveVal :: pvals.reverse)) ty)
    have hIdxDomEq : ∀ (i : Nat) (B₁ B₂ : List ZFCSet.{3} → ZFCSet.{3}),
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

private theorem zLamTelAuxCongr :
    ∀ (bs₁ bs₂ : List (List ZFCSet.{3} → ZFCSet.{3})) (acc : List ZFCSet.{3})
      {f₁ f₂ : List ZFCSet.{3} → ZFCSet.{3}},
      bs₁.length = bs₂.length →
      (∀ (i : Nat) (B₁ B₂ : List ZFCSet.{3} → ZFCSet.{3}),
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

private theorem semBuildIhsEq (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{3})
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

private theorem semInstRetIndicesEq (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{3})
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

/-- Semantic soundness specification for a `SemTables` `T` interpreting `(env, sig)` in `ZFCSet.{3}`
    over the bounded pure-wall fragment `Sort 0..3`. -/
structure SemModelOk (T : SemTables) (env : DescIndEnv) (sig : DSig) : Prop where
  constClosedTy : ∀ id ty, sig.tyOf id = some ty → isClosedAt 0 ty = true
  constClosedDef : ∀ id body, sig.defOf id = some body → isClosedAt 0 body = true
  constMem : ∀ val id ls ty,
    sig.tyOf id = some ty → ls.length = sig.arity id → sig.wallOf id = WallMask.li →
    ConstInstLevelsOk val 3 sig id ls →
    T.constVal id (ls.map (evalLevel val)) ∈ semTm T val [] (instUnivTm (levelAt ls) ty)
  constDefEq : ∀ val id ls ty body,
    sig.tyOf id = some ty → sig.defOf id = some body →
    ls.length = sig.arity id → sig.wallOf id = WallMask.li →
    ConstInstLevelsOk val 3 sig id ls →
    T.constVal id (ls.map (evalLevel val)) = semTm T val [] (instUnivTm (levelAt ls) body)
  indWf : DescEnvWf env
  indNoRec : ∀ tag d, env tag = some d → indNoRecRef d = true
  indRetValid : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
    IndRetIndicesSemValid T (lvls.map (evalLevel val)) d
  indValApply : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
    ∀ pvals, ValidTel (semParamTel T (lvls.map (evalLevel val)) d) pvals →
    ∀ idxs, ValidTel (semIdxTel T (lvls.map (evalLevel val)) d pvals) idxs →
      zAppTel (T.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
      T.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs)
  indMem : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
    T.indVal tag (lvls.map (evalLevel val)) ∈ semTm T val [] (indArity d lvls)
  ctorMem : ∀ val tag ci lvls d c,
    env tag = some d → getCtorDesc d.ctors ci = some c →
    lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
    T.ctorVal tag ci (lvls.map (evalLevel val)) ∈ semTm T val [] (ctorType tag d c lvls)
  recMem : ∀ val tag recLvls d,
    env tag = some d → recLvls.length = recLevelArity d → RecInstLevelsOk val 3 d recLvls →
    T.recVal tag (recLvls.map (evalLevel val)) ∈ semTm T val [] (recType tag d recLvls)
  indStarFree : ∀ val tag lvls d,
    env tag = some d → lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
    1 ≤ evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl →
    ∀ pvals idxTuple, zStar ∉ T.indFam tag (lvls.map (evalLevel val)) pvals idxTuple
  indIotaType : ∀ val tag ci recLvls d c,
    env tag = some d → getCtorDesc d.ctors ci = some c →
    recLvls.length = recLevelArity d → RecInstLevelsOk val 3 d recLvls →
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
    recLvls.length = recLevelArity d → RecInstLevelsOk val 3 d recLvls →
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
def SemTyped (env : DescIndEnv) (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{3}) :
    DTm → ZFCSet.{3} → Prop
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

private theorem semTypedMem {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{3}} {tm : DTm} {tyVal : ZFCSet.{3}}
    (h : SemTyped env T val ρ tm tyVal) : semTm T val ρ tm ∈ tyVal := by
  cases tm <;> first | exact h | exact h.1

private theorem semTypedAppListHead {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{3}} :
    ∀ (args : List DTm) (hd : DTm) (tyVal : ZFCSet.{3}),
      SemTyped env T val ρ (appList hd args) tyVal →
      tyVal ∉ zPropU →
      ∃ tyH, SemTyped env T val ρ hd tyH ∧ tyH ∉ zPropU
  | [], hd, tyVal, h, hNP => ⟨tyVal, h, hNP⟩
  | a :: rest, hd, tyVal, h, hNP => by
    obtain ⟨ty1, hApp1, hNP1⟩ := semTypedAppListHead rest (.app hd a) tyVal h hNP
    obtain ⟨_, A, B, hHd, hArg, hBeq⟩ := hApp1
    exact ⟨zPi A B, hHd, zPiNotPropUOfFiber (semTypedMem hHd) (semTypedMem hArg) (hBeq ▸ hNP1)⟩

private theorem unpackOnePiStep {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{3}} {fn arg : DTm} {tyVal D : ZFCSet.{3}} {E : ZFCSet.{3} → ZFCSet.{3}}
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
    {ρ : List ZFCSet.{3}} :
    ∀ (bs : List (List ZFCSet.{3} → ZFCSet.{3})) (acc : List ZFCSet.{3})
      (cod : List ZFCSet.{3} → ZFCSet.{3}) (hd : DTm) (args : List DTm) (tyVal : ZFCSet.{3}),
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
    {ρ : List ZFCSet.{3}} {fam : ZFCSet.{3} → ZFCSet.{3}} :
    ∀ (fs : List FieldShape) (pv allA : List ZFCSet.{3})
      (cod : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3})
      (hd : DTm) (args : List DTm) (tyVal : ZFCSet.{3}),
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
    {ρ : List ZFCSet.{3}} {fnTm arg : DTm} {D ty : ZFCSet.{3}} {E : ZFCSet.{3} → ZFCSet.{3}}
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

private theorem listReplicateAdd {α : Type u} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Collapse `zAppTel` over `zFieldsPi` + `zIhsPi` to `replicate (F + R) zStar` when every
    plain field domain is in `zPropU` and every recursive field binder telescope is empty. -/
private theorem zAppTelMinorSubsingletonEq {env : DescIndEnv} {T : SemTables} {val : Nat → Nat}
    {ρ : List ZFCSet.{3}} {fam : ZFCSet.{3} → ZFCSet.{3}}
    {motive : ZFCSet.{3} → ZFCSet.{3} → ZFCSet.{3}}
    (hFamProp : ∀ idx, fam idx ∈ zPropU)
    (fs : List FieldShape)
    (hPlainProp : FieldsPlainProp fs [])
    (hRecEmpty : ∀ (k : Nat) (bs : List (List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}))
      (tgt : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}),
      uGetOpt fs k = some (FieldShape.recField bs tgt) →
      bs ≠ [] ∧ ¬ ∃ bvals, ValidTel (bs.map (fun B xs => B (List.replicate (countPlainFields (uTake k fs)) zStar) xs)) bvals)
    (cod : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3})
    (fnTm : DTm) (fieldArgs ihArgs : List DTm) (tyVal : ZFCSet.{3})
    (hfLen : fieldArgs.length = fs.length)
    (hiLen : ihArgs.length = AczelUniverse.countRecFields fs)
    (hFnMem : semTm T val ρ fnTm ∈ zFieldsPi fam fs [] [] (fun pv all =>
      zIhsPi motive fs [] all (cod pv all)))
    (hApp : SemTyped env T val ρ (appList fnTm (fieldArgs ++ ihArgs)) tyVal)
    (hNP : tyVal ∉ zPropU) :
    zAppTel (semTm T val ρ fnTm) ((fieldArgs ++ ihArgs).map (semTm T val ρ)) =
    zAppTel (semTm T val ρ fnTm) (List.replicate (fs.length + AczelUniverse.countRecFields fs) zStar) := by
  -- Step 1: collapse `fieldArgs` along `zFieldsPi`
  have hFields : ∀ (gs : List FieldShape) (pv allA : List ZFCSet.{3})
      (codF : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3})
      (hd : DTm) (fAs tailAs : List DTm) (tv : ZFCSet.{3}),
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
  have hIhs : ∀ (pre gs : List FieldShape) (hd : DTm) (iAs : List DTm) (codI tv : ZFCSet.{3}),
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
    (pvals : List ZFCSet.{3}) :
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
    (pvals : List ZFCSet.{3}) :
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
private theorem semIotaEq {env : DescIndEnv} {sig : DSig} {T : SemTables}
    (hM : SemModelOk T env sig) {val : Nat → Nat} {ρ : List ZFCSet.{3}}
    (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (recLvls : List XingLevel)
    (params : List DTm) (motive : DTm) (minors fields : List DTm)
    (hd : env tag = some d) (hc : getCtorDesc d.ctors ci = some c)
    (hrecLen : recLvls.length = recLevelArity d)
    (hpLen : params.length = d.params.length)
    (hmLen : minors.length = d.ctors.length)
    (hfLen : fields.length = c.fields.length)
    (hRecOk : RecInstLevelsOk val 3 d recLvls)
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
      have hRecEmptyShape : ∀ (k : Nat) (bs : List (List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}))
          (tgt : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}),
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
      DHasTypeVal val 3 env sig WallMask.li Γ t ty →
      ∀ ρ, SemCtxSat T val Γ ρ → SemTyped env T val ρ t (semTm T val ρ ty)
    | .var hk, ρ, hsat => semCtxSatLookupTy hsat hk
    | .sort l hle, _, _ => zUmemSuccOfSuccLe3 hle
    | .const id ls ty hty hlen hw hok, ρ, _ => by
      have hwl : sig.wallOf id = WallMask.li := wallLeAntisymm hw (wallLeLi _)
      have hmem := hM.constMem val id ls ty hty hlen hwl hok
      have hcl : isClosedAt 0 (instUnivTm (levelAt ls) ty) = true :=
        instUnivClosed (levelAt ls) 0 ty (hM.constClosedTy id ty hty)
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
      DEqTmVal val 3 env sig WallMask.li Γ t u ty →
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
        instUnivClosed (levelAt ls) 0 body (hM.constClosedDef id body hdef)
      have hclT : isClosedAt 0 (instUnivTm (levelAt ls) ty) = true :=
        instUnivClosed (levelAt ls) 0 ty (hM.constClosedTy id ty hty)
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
    | .sortLvl hl hle, _, _ => ⟨congrArg zU (hl val), zUmemSuccOfSuccLe3 hle⟩
    | @DEqTmVal.constLvl _ _ _ _ _ _ id ls₁ ls₂ ty hty hlen hl hw hok, ρ, _ => by
      have hwl : sig.wallOf id = WallMask.li := wallLeAntisymm hw (wallLeLi _)
      have hmem := hM.constMem val id ls₁ ty hty hlen hwl hok
      have hcl := instUnivClosed (levelAt ls₁) 0 ty (hM.constClosedTy id ty hty)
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
    (`envBelow`, `sigAtTag`) at every valuation passing `tmSortsOkVal`. -/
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
    `tmSortsOkVal` (whose guard for `.ind`/`.ctor`/`.recTm`/`.const` checks only level arguments,
    excluding e.g. polymorphic `cast.{u}` whose `u = 2` body requires `Eq.{3}` at parameter level 4). -/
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
        tmSortsOkVal val bound ty → tmSortsOkVal val bound body →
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
        tmSortsOkVal val bound ty → tmSortsOkVal val bound body →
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
      ∀ (f : List ZFCSet.{3} → List ZFCSet.{3}),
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
    (val : Nat → Nat) (ρ : List ZFCSet.{3}) :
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
    (val₀ : Nat → Nat) (pvals : List ZFCSet.{3}) :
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
            (bs.map Prod.fst).map (fun bTy (plainVals bvals : List ZFCSet.{3}) =>
              semTm T₁ val₀ (bvals.reverse ++ (padPlainVals pre plainVals).reverse ++ pvals.reverse) bTy) =
            (bs.map Prod.fst).map (fun bTy (plainVals bvals : List ZFCSet.{3}) =>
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
private theorem zStarNotMemTypeIndFamilyAt (l : Nat) (hl : 1 ≤ l ∧ l ≤ 3) (S : IndShape)
    (hS : IndShapeSmall (zU l) S) (idx : ZFCSet.{3}) :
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
  | 0, hl, _ => exact (Nat.not_succ_le_zero 0 hl.1).elim
  | k + 4, hl, _ =>
      exact (Nat.not_succ_le_zero k
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl.2)))).elim

/-- Private inversion lemma for single-constructor all-`Prop`-field inductives: whenever
    `PropIndPred S idx` holds, every `recField` binder telescope along `zStar` plain values is
    non-empty and uninhabited. -/
private theorem propSubsingletonRecEmpty (S : IndShape) (c : CtorShape)
    (hOne : S.ctors = [c]) (hPlainProp : CtorPlainProp c)
    {idx : ZFCSet.{3}} (hPred : PropIndPred S idx) :
    ∀ (k : Nat) (bs : List (List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}))
      (tgt : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}),
      uGetOpt c.fields k = some (FieldShape.recField bs tgt) →
      bs ≠ [] ∧ ¬ ∃ bvals, ValidTel
        (bs.map (fun B xs => B (List.replicate (countPlainFields (uTake k c.fields)) zStar) xs)) bvals := by
  let Q : ZFCSet.{3} → Prop := fun _ =>
    ∀ (k : Nat) (bs : List (List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}))
      (tgt : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}),
      uGetOpt c.fields k = some (FieldShape.recField bs tgt) →
      bs ≠ [] ∧ ¬ ∃ bvals, ValidTel
        (bs.map (fun B xs => B (List.replicate (countPlainFields (uTake k c.fields)) zStar) xs)) bvals
  suffices hQ : Q idx from hQ
  refine hPred Q ?_
  intro c' hc' pvals hsat
  rw [hOne, List.mem_singleton] at hc'
  subst c'
  have hStep : ∀ (pre fs : List FieldShape) (pvOut : List ZFCSet.{3}),
      pre ++ fs = c.fields →
      FieldsPlainProp fs (List.replicate (countPlainFields pre) zStar) →
      PropFieldsSat Q fs (List.replicate (countPlainFields pre) zStar) pvOut →
      ∀ (j : Nat) (bs : List (List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}))
        (tgt : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}),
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
    (c : CtorDesc) (pvals fieldVals : List ZFCSet.{3})
    (recPrefix : ZFCSet.{3}) (recFn : ZFCSet.{3} → ZFCSet.{3} → ZFCSet.{3})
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
    {Γ : List DCtxEntry} {ρ extraVals pvals : List ZFCSet.{3}}
    (hρ : ρ = extraVals ++ pvals.reverse)
    (hExtra : extraVals.length = extra)
    (hpLen : pvals.length = d.params.length)
    (hsat : SemCtxSat T val Γ ρ) :
    ∀ (preIdx restIdx : List (DTm × XingLevel)) (prevR restR : List DTm),
      preIdx ++ restIdx = d.indices →
      prevR.length = preIdx.length →
      telWfBool tag d.univParams d.params.length d.indices = true →
      RetIndicesTypedVal val 3 env₀ sig₀ d.params.length extra Γ restIdx restR prevR →
      ValidTelAux ((restIdx.map Prod.fst).map (fun ty (acc : List ZFCSet.{3}) =>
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
    ∀ (ts : List (DTm × XingLevel)) (Γ : List DCtxEntry) (acc base : List ZFCSet.{3}),
      SemCtxSat T val Γ (acc.reverse ++ base) →
      TelTypedVal val 3 env₀ sig₀ Γ ts →
      (∀ entry, entry ∈ ts → evalLevel val entry.2 ≤ resL) →
      TelSmallAux (zU resL) ((ts.map Prod.fst).map (fun ty (a : List ZFCSet.{3}) => semTm T val (a.reverse ++ base) ty)) acc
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
    {pvals : List ZFCSet.{3}}
    (hresPos : 1 ≤ evalLevel val d.resultLvl) :
    ∀ (pre fs : List DescField) (plainVals : List ZFCSet.{3}),
      plainVals.length = countPlainDescFields pre →
      SemCtxSat T val (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre plainVals).reverse ++ pvals.reverse) →
      CtorFieldsTypedVal val 3 env₀ sig₀ d.params.length d.indices pre.length (plainFieldsCtx pre (telCtx d.params [])) fs →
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
      have htyped1 : CtorFieldsTypedVal val 3 env₀ sig₀ d.params.length d.indices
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
          ((binders.map Prod.fst).map (fun bTy (acc : List ZFCSet.{3}) =>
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
      have htyped1 : CtorFieldsTypedVal val 3 env₀ sig₀ d.params.length d.indices
          (pre ++ [DescField.recField binders retIndices]).length
          (plainFieldsCtx (pre ++ [DescField.recField binders retIndices]) (telCtx d.params [])) rest := by
        simpa [hCtx] using htyped.2.2
      exact ih (pre ++ [.recField binders retIndices]) plainVals hLen1 hsat1 htyped1
        (fun x hx => hLeq x (List.mem_cons_of_mem _ hx))

private theorem fieldsPlainPropOfTyped {env₀ : DescIndEnv} {sig₀ : DSig} {T : SemTables}
    (hM : SemModelOk T env₀ sig₀) {val : Nat → Nat} {d : IndDesc}
    {pvals : List ZFCSet.{3}} :
    ∀ (pre fs : List DescField) (plainVals : List ZFCSet.{3}),
      plainVals.length = countPlainDescFields pre →
      SemCtxSat T val (plainFieldsCtx pre (telCtx d.params [])) ((padPlainVals pre plainVals).reverse ++ pvals.reverse) →
      CtorFieldsTypedVal val 3 env₀ sig₀ d.params.length d.indices pre.length (plainFieldsCtx pre (telCtx d.params [])) fs →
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
  let famTag : List Nat → List ZFCSet.{3} → ZFCSet.{3} → ZFCSet.{3} :=
    fun lvlVals pvals idxTuple =>
      let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
      let resL := evalLevel val₀ d.resultLvl
      let S := indDescToShape prevT lvlVals pvals d
      if resL = 0 then
        zPropIndFamily S idxTuple
      else if h : 1 ≤ resL ∧ resL ≤ 3 then
        if hS : IndShapeSmall (zU resL) S then
          zTypeIndFamilyAt resL h S hS idxTuple
        else zEmpty
      else zEmpty
  let indValTag : List Nat → ZFCSet.{3} :=
    fun lvlVals =>
      zLamTel (semParamTel prevT lvlVals d) (fun pvals =>
        zLamTel (semIdxTel prevT lvlVals d pvals) (fun idxs =>
          famTag lvlVals pvals (zTuple idxs)))
  let ctorValTag : Nat → List Nat → ZFCSet.{3} :=
    fun ci lvlVals =>
      let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
      let resL := evalLevel val₀ d.resultLvl
      if resL = 0 then zStar
      else if h : 1 ≤ resL ∧ resL ≤ 3 then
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
    List Nat → ZFCSet.{3} :=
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
    else if h : 1 ≤ resL ∧ resL ≤ 3 then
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
noncomputable def constTagOf {env : DescIndEnv} {sig : DSig} (hSig : PureLiSigWf 3 env sig)
    (cid : Nat) : Nat :=
  Classical.choose (existsConstDepsInTag (sigRankOf hSig) (sigRankLtOf hSig) cid)

private theorem constTagOfSpec {env : DescIndEnv} {sig : DSig} (hSig : PureLiSigWf 3 env sig)
    (cid : Nat) : ConstDepsInTag sig (constTagOf hSig cid) cid :=
  Classical.choose_spec (existsConstDepsInTag (sigRankOf hSig) (sigRankLtOf hSig) cid)

/-- Global semantic interpretation table for a well-formed pure-`WallMask.li` environment and
    signature over `ZFCSet.{3}`. -/
noncomputable def fullTables (env : DescIndEnv) (sig : DSig) (hSig : PureLiSigWf 3 env sig) :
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
    (hSig : PureLiSigWf 3 env sig) (t : Nat) :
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

private theorem tmSortsOkValCongrVal {v₁ v₂ : Nat → Nat} (h : ∀ p, v₁ p = v₂ p)
    {bound : Nat} : ∀ {t : DTm}, tmSortsOkVal v₁ bound t → tmSortsOkVal v₂ bound t
  | .var _, _ => trivial
  | .sort l, h1 => by dsimp only [tmSortsOkVal] at h1 ⊢; rw [← evalLevelCongrVal h (.succ l)]; exact h1
  | .const _ _, h1 => fun l hl => evalLevelCongrVal h l ▸ h1 l hl
  | .ind _ _, h1 => fun l hl => evalLevelCongrVal h l ▸ h1 l hl
  | .pi _ _, ⟨h1, h2⟩ => ⟨tmSortsOkValCongrVal h h1, tmSortsOkValCongrVal h h2⟩
  | .lam _ _, ⟨h1, h2⟩ => ⟨tmSortsOkValCongrVal h h1, tmSortsOkValCongrVal h h2⟩
  | .app _ _, ⟨h1, h2⟩ => ⟨tmSortsOkValCongrVal h h1, tmSortsOkValCongrVal h h2⟩
  | .letBind _ _ _, ⟨h1, h2, h3⟩ => ⟨tmSortsOkValCongrVal h h1, tmSortsOkValCongrVal h h2, tmSortsOkValCongrVal h h3⟩
  | .fix _ _, ⟨h1, h2⟩ => ⟨tmSortsOkValCongrVal h h1, tmSortsOkValCongrVal h h2⟩
  | .ctor _ _ _, h1 => fun l hl => evalLevelCongrVal h l ▸ h1 l hl
  | .recTm _ _, h1 => fun l hl => evalLevelCongrVal h l ▸ h1 l hl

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
    {pvals : List ZFCSet.{3}} {Q : ZFCSet.{3} → Prop} :
    ∀ (pre fs : List DescField) (pv pvOut : List ZFCSet.{3}),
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
    {pvals : List ZFCSet.{3}} (hpvals : ValidTel (semParamTel T lvlVals d) pvals)
    (hRetValid : IndRetIndicesSemValid T lvlVals d)
    {idx : ZFCSet.{3}} (hPred : PropIndPred (indDescToShape T lvlVals pvals d) idx) :
    ∃ idxs, ValidTel (semIdxTel T lvlVals d pvals) idxs ∧ idx = zTuple idxs := by
  let Q : ZFCSet.{3} → Prop := fun i => ∃ idxs, ValidTel (semIdxTel T lvlVals d pvals) idxs ∧ i = zTuple idxs
  refine hPred Q ?_
  intro cShape hcShape pvOut hsat
  unfold indDescToShape at hcShape
  obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hcShape
  subst hcEq
  have ⟨hLen, hCtxSat⟩ := propFieldsSatPlainSat (T := T) (val₀ := fun p => lvlVals.getD p 0) (d := d)
    [] c.fields [] pvOut rfl (by simpa [plainFieldsCtx, padPlainVals] using semCtxSatParamTel hpvals) hsat
  simp only [List.nil_append] at hLen hCtxSat
  exact ⟨_, (hRetValid pvals hpvals c hcMem).2 pvOut hLen hCtxSat, rfl⟩

private theorem zMinorTypeCongrCtor (fam : ZFCSet.{3} → ZFCSet.{3})
    (motive : ZFCSet.{3} → ZFCSet.{3} → ZFCSet.{3})
    (c : CtorShape) {ctor₁ ctor₂ : List ZFCSet.{3} → ZFCSet.{3}}
    (hCtor : ∀ args, CtorArgsValid fam c args → ctor₁ args = ctor₂ args) :
    zMinorType fam motive ctor₁ c = zMinorType fam motive ctor₂ c := by
  unfold zMinorType
  have aux : ∀ (fs : List FieldShape) (pv allA : List ZFCSet.{3})
      (r₁ r₂ : List ZFCSet.{3} → List ZFCSet.{3} → ZFCSet.{3}),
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
  have auxIhs : ∀ (fs : List FieldShape) (pv args : List ZFCSet.{3}) (cod₁ cod₂ : ZFCSet.{3}),
      cod₁ = cod₂ → zIhsPi motive fs pv args cod₁ = zIhsPi motive fs pv args cod₂ := by
    intro _ _ _ _ _ h; rw [h]
  refine aux c.fields [] [] _ _ (fun args hargs => ?_)
  apply auxIhs
  simp only [List.nil_append]
  rw [hCtor args hargs]

private theorem validTelSemMinorTelsGet (T : SemTables) (indLvlVals : List Nat) (tag : Nat)
    (d : IndDesc) (pvals : List ZFCSet.{3}) (motiveVal : ZFCSet.{3}) :
    ∀ (baseIdx : Nat) (cs : List CtorDesc) (minorVals : List ZFCSet.{3}),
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
          have aux : ∀ (ts : List (List ZFCSet.{3} → ZFCSet.{3})) (acc₁ acc₂ xs : List ZFCSet.{3}),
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
    (val₀ : Nat → Nat) (recPrefix : ZFCSet.{3}) (pvals allArgs : List ZFCSet.{3}) :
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
    have hBs : (binders.map Prod.fst).map (fun ty (acc : List ZFCSet.{3}) =>
          semTm T₁ val₀ (acc.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse)) ty) =
        (binders.map Prod.fst).map (fun ty (acc : List ZFCSet.{3}) =>
          semTm T₂ val₀ (acc.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse)) ty) :=
      telAgreeSem hInd hConst val₀ hBindWf
        (fun cid hc => hC cid (by
          change ((telMentionsConst cid binders || tmListMentionsConst cid retIndices) || descFieldsMentionsConst cid rest) = true
          rw [hc]; rfl)) (fun acc => acc.reverse ++ ((uTake j allArgs).reverse ++ pvals.reverse))
    have hRet : ∀ bvals : List ZFCSet.{3},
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
    (indLvlVals : List Nat) (pvals : List ZFCSet.{3}) (motiveVal : ZFCSet.{3}) :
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
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
      IndRetIndicesSemValid T₂ (lvls.map (evalLevel val)) d) ∧
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
      ∀ pvals, ValidTel (semParamTel T₂ (lvls.map (evalLevel val)) d) pvals →
      ∀ idxs, ValidTel (semIdxTel T₂ (lvls.map (evalLevel val)) d pvals) idxs →
        zAppTel (T₂.indVal tag (lvls.map (evalLevel val))) (pvals ++ idxs) =
        T₂.indFam tag (lvls.map (evalLevel val)) pvals (zTuple idxs)) ∧
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
      T₂.indVal tag (lvls.map (evalLevel val)) ∈ semTm T₂ val [] (indArity d lvls)) ∧
    (∀ val ci lvls c, getCtorDesc d.ctors ci = some c →
      lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
      T₂.ctorVal tag ci (lvls.map (evalLevel val)) ∈ semTm T₂ val [] (ctorType tag d c lvls)) ∧
    (∀ val recLvls, recLvls.length = recLevelArity d → RecInstLevelsOk val 3 d recLvls →
      T₂.recVal tag (recLvls.map (evalLevel val)) ∈ semTm T₂ val [] (recType tag d recLvls)) ∧
    (∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
      1 ≤ evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl →
      ∀ pvals idx, zStar ∉ T₂.indFam tag (lvls.map (evalLevel val)) pvals idx) ∧
    (∀ val ci recLvls c, getCtorDesc d.ctors ci = some c →
      recLvls.length = recLevelArity d → RecInstLevelsOk val 3 d recLvls →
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
      recLvls.length = recLevelArity d → RecInstLevelsOk val 3 d recLvls →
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
  have hRetV : ∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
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
  have hValApp : ∀ val lvls, lvls.length = d.univParams → IndInstLevelsOk val 3 d lvls →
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
    (hEnv : PureLiEnvWf 3 env sig)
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
    have hTyped : IndDescTypedVal 3 (envBelow t env) (sigAtTag sig t) d := hEnv.indTypedVal t d hdt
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
          else if h : 1 ≤ resL ∧ resL ≤ 3 then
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
          else if h : 1 ≤ resL ∧ resL ≤ 3 then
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
    have hGetCtorMap : ∀ {β : Type 4} (f : CtorDesc → β) (xs : List CtorDesc) (k : Nat) (x : CtorDesc),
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
    have hShapeSmall : ∀ val lvls, IndInstLevelsOk val 3 d lvls →
        let lvlVals := lvls.map (evalLevel val)
        let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
        1 ≤ evalLevel val₀ d.resultLvl →
        ∀ pvals, ValidTel (semParamTel T₀ lvlVals d) pvals →
          IndShapeSmall (zU (evalLevel val₀ d.resultLvl)) (indDescToShape T₀ lvlVals pvals d) := by
      intro val lvls hok lvlVals val₀ hresPos pvals hpvals
      have hDescOk : IndDescLevelsOk val₀ 3 d :=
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
    have hRetV0 : ∀ val lvls, IndInstLevelsOk val 3 d lvls →
        IndRetIndicesSemValid T₀ (lvls.map (evalLevel val)) d := by
      intro val lvls hok
      let lvlVals := lvls.map (evalLevel val)
      let val₀ : Nat → Nat := fun p => lvlVals.getD p 0
      have hDescOk : IndDescLevelsOk val₀ 3 d :=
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
    have hRetV_t : ∀ val lvls, IndInstLevelsOk val 3 d lvls →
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
          have hMem0 := hM₀.constMem val id ls ty hty hlen hwall hok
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
          have hEq0 := hM₀.constDefEq val id ls ty body hty hdef hlen hwall hok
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
              have hDescOk : IndDescLevelsOk val₀ 3 d :=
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
                have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 3 :=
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
              have hDescOk : IndDescLevelsOk val₀ 3 d :=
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
                have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 3 := ⟨hpos, hDescOk.1⟩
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
              have hDescOk : IndDescLevelsOk val₀ 3 d :=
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
                have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 3 := ⟨hpos, hDescOk.1⟩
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
              have hDescOk : IndDescLevelsOk (fun p => (lvls.map (evalLevel val)).getD p 0) 3 d :=
                indDescLevelsOkCongrVal (levelAtGetD val lvls) (indInstLevelsOkToDesc hok)
              have hbnd : 1 ≤ evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl ∧
                  evalLevel (fun p => (lvls.map (evalLevel val)).getD p 0) d.resultLvl ≤ 3 := ⟨hpos, hDescOk.1⟩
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
              have hDescOk : IndDescLevelsOk val₀ 3 d :=
                indDescLevelsOkCongrVal (levelAtGetD val indLvls) (indInstLevelsOkToDesc hok.1)
              have hne0 : evalLevel val₀ d.resultLvl ≠ 0 := Nat.ne_of_gt hpos
              have hbnd : 1 ≤ evalLevel val₀ d.resultLvl ∧ evalLevel val₀ d.resultLvl ≤ 3 := ⟨hpos, hDescOk.1⟩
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
                have aux : ∀ (fam : ZFCSet.{3} → ZFCSet.{3}) (fs : List FieldShape) (pv args : List ZFCSet.{3}),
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
              have hRecPrefReduce : ∀ (idxs : List ZFCSet.{3}) (maj : ZFCSet.{3}),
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
              have hDescOk : IndDescLevelsOk val₀ 3 d :=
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
                      ((bs.map Prod.fst).map (fun bTy (plainVals bvals : List ZFCSet.{3}) =>
                        semTm T₀ val₀ (bvals.reverse ++ (padPlainVals (listTake j c.fields) plainVals).reverse ++ pvals.reverse) bTy)) =
                      (bs.map Prod.fst).map (fun ty (acc : List ZFCSet.{3}) =>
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
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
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
        ConstInstLevelsOk val 3 (sigBelowTagRank sig t (sigRankOf hSig) (r + 1)) id ls →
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
      have hOkSig : ∀ body, sig.defOf id = some body →
          tmSortsOkVal (fun p => evalLevel val (levelAt ls p)) 3 body := fun body hdef0 =>
        hok.2.2 body (by unfold sigBelowTagRank; dsimp only; rw [if_pos hCond]; exact hdef0)
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hCond.2) with
      | inr hltR =>
        have htyR : (sigBelowTagRank sig t (sigRankOf hSig) r).tyOf id = some ty := by
          unfold sigBelowTagRank; dsimp only; rw [if_pos ⟨hCond.1, hltR⟩]; exact hty0
        have hokR : ConstInstLevelsOk val 3 (sigBelowTagRank sig t (sigRankOf hSig) r) id ls := by
          refine ⟨hok.1, fun ty' hty' => ?_, fun b' hb' => ?_⟩
          · unfold sigBelowTagRank at hty'; dsimp only at hty'; rw [if_pos ⟨hCond.1, hltR⟩] at hty'
            exact hok.2.1 ty' (by unfold sigBelowTagRank; dsimp only; rw [if_pos hCond]; exact hty')
          · unfold sigBelowTagRank at hb'; dsimp only at hb'; rw [if_pos ⟨hCond.1, hltR⟩] at hb'
            exact hok.2.2 b' (by unfold sigBelowTagRank; dsimp only; rw [if_pos hCond]; exact hb')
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
          (tmSortsOkValCongrVal hsub (hok.2.1 ty hty))
          (tmSortsOkValCongrVal hsub (hOkSig body hdef0))
        rw [hEqR] at hTypedBody
        have hMemR : semTm T_r val₀ [] body ∈ semTm T_r val₀ [] ty :=
          semTypedMem (semSoundTy ih hTypedBody [] trivial)
        refine ⟨by rw [hValAt, ← hTyAgree]; exact hMemR, fun body' hdef' => ?_⟩
        have hdef0' : sig.defOf id = some body' := by
          unfold sigBelowTagRank at hdef'; dsimp only at hdef'; rw [if_pos hCond] at hdef'; exact hdef'
        rw [hdef0] at hdef0'; cases Option.some.inj hdef0'
        exact hValAt.trans hBodyAgree
    refine
      { constClosedTy := fun id ty hty => by
          unfold sigBelowTagRank at hty; dsimp only at hty
          by_cases hc : ConstDepsInTag sig t id ∧ (sigRankOf hSig) id < r + 1
          · rw [if_pos hc] at hty; exact hSig.sigWf.closedTy id ty hty
          · rw [if_neg hc] at hty; cases hty
        constClosedDef := fun id body hdef => by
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
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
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
    { constClosedTy := fun id ty hty => by
        unfold sigAtTag at hty; dsimp only at hty
        by_cases hc : ConstDepsInTag sig t id
        · rw [if_pos hc] at hty; exact hSig.sigWf.closedTy id ty hty
        · rw [if_neg hc] at hty; cases hty
      constClosedDef := fun id body hdef => by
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
        have hokR : ConstInstLevelsOk val 3 (sigBelowTagRank sig t (sigRankOf hSig) r) id ls := by
          refine ⟨hok.1, fun ty' hty' => ?_, fun b' hb' => ?_⟩
          · unfold sigBelowTagRank at hty'; dsimp only at hty'; rw [if_pos ⟨hDeps, Nat.lt_succ_self _⟩] at hty'
            exact hok.2.1 ty' (by unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hty')
          · unfold sigBelowTagRank at hb'; dsimp only at hb'; rw [if_pos ⟨hDeps, Nat.lt_succ_self _⟩] at hb'
            exact hok.2.2 b' (by unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hb')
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
        have hokR : ConstInstLevelsOk val 3 (sigBelowTagRank sig t (sigRankOf hSig) r) id ls := by
          refine ⟨hok.1, fun ty' hty' => ?_, fun b' hb' => ?_⟩
          · unfold sigBelowTagRank at hty'; dsimp only at hty'; rw [if_pos ⟨hDeps, Nat.lt_succ_self _⟩] at hty'
            exact hok.2.1 ty' (by unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hty')
          · unfold sigBelowTagRank at hb'; dsimp only at hb'; rw [if_pos ⟨hDeps, Nat.lt_succ_self _⟩] at hb'
            exact hok.2.2 b' (by unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hb')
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
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig) :
    ∀ t, SemModelOk (allConstsAt sig (sigRankOf hSig) (indTables env sig (sigRankOf hSig) t) t)
      (envBelow t env) (sigAtTag sig t) := by
  intro t
  induction t with
  | zero =>
    apply allConstsAtModelOk hEnv hSig 0
    refine
      { constClosedTy := fun _ _ h => by simp [sigBelowTagRank] at h
        constClosedDef := fun _ _ h => by simp [sigBelowTagRank] at h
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
      { constClosedTy := fun _ _ h => by simp [sigBelowTagRank] at h
        constClosedDef := fun _ _ h => by simp [sigBelowTagRank] at h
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
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig) :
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
    { constClosedTy := hSig.sigWf.closedTy
      constClosedDef := hSig.sigWf.closedDef
      constMem := fun val id ls ty hty hlen hwall hok => by
        let t := constTagOf hSig id
        have hDeps : ConstDepsInTag sig t id := constTagOfSpec hSig id
        have htyT : (sigAtTag sig t).tyOf id = some ty := by
          unfold sigAtTag; dsimp only; rw [if_pos hDeps]; exact hty
        have hokT : ConstInstLevelsOk val 3 (sigAtTag sig t) id ls := by
          refine ⟨hok.1, fun ty' hty' => ?_, fun b' hb' => ?_⟩
          · unfold sigAtTag at hty'; dsimp only at hty'; rw [if_pos hDeps] at hty'; exact hok.2.1 ty' hty'
          · unfold sigAtTag at hb'; dsimp only at hb'; rw [if_pos hDeps] at hb'; exact hok.2.2 b' hb'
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
        have hokT : ConstInstLevelsOk val 3 (sigAtTag sig t) id ls := by
          refine ⟨hok.1, fun ty' hty' => ?_, fun b' hb' => ?_⟩
          · unfold sigAtTag at hty'; dsimp only at hty'; rw [if_pos hDeps] at hty'; exact hok.2.1 ty' hty'
          · unfold sigAtTag at hb'; dsimp only at hb'; rw [if_pos hDeps] at hb'; exact hok.2.2 b' hb'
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
private theorem semTmDescFalseEmpty {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    {emptyTag : Nat} (hFalse : env emptyTag = some descFalse) (val : Nat → Nat) :
    semTm (fullTables env sig hSig) val [] (.ind emptyTag []) = zEmpty := by
  have hM := fullTablesModelOk hEnv hSig
  have hApp := hM.indValApply val emptyTag [] descFalse hFalse rfl
    (by unfold IndInstLevelsOk; dsimp only; exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 3) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc)))))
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
    bounded-universe (`Sort 0..3`) fragment (`DHasTypeBound 3`, evaluating free universe parameters
    at `0`) under `PureLiEnvWf 3` and `PureLiSigWf 3`: no closed term inhabits `descFalse`. -/
theorem xingPureLiConsistent {env : DescIndEnv} {sig : DSig} {emptyTag : Nat}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    (hFalse : env emptyTag = some descFalse) :
    ¬ ∃ t, DHasTypeBound 3 env sig WallMask.li [] t (.ind emptyTag []) := by
  intro ⟨t, ht⟩
  have hM := fullTablesModelOk hEnv hSig
  have hMem : semTm (fullTables env sig hSig) (fun _ => 0) [] t ∈
      semTm (fullTables env sig hSig) (fun _ => 0) [] (.ind emptyTag []) :=
    semTypedMem (semSoundTy hM ht [] trivial)
  rw [semTmDescFalseEmpty hEnv hSig hFalse] at hMem
  exact zNotMemEmpty _ hMem

/-! ## 7. Checker Consistency (`dCheckFuelBound` and Direct Unmodified `XingDescCheck.dCheckFuel`) -/

/-! ### 7.0 Computable Universe-Bound Predicates and Shared Semantic Combinators -/

/-- Structural Boolean `≤` on `Nat`. -/
def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

private theorem evalLevelZeroEq (l : XingLevel) : evalLevelZero l = evalLevel (fun _ => 0) l := rfl

private theorem natBleTrue : ∀ {a b : Nat}, natBle a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (natBleTrue (a := a) (b := b) h)

private theorem natBleOfLe : ∀ {a b : Nat}, a ≤ b → natBle a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => (Nat.not_succ_le_zero _ h).elim
  | a + 1, b + 1, h => natBleOfLe (a := a) (b := b) (Nat.le_of_succ_le_succ h)

/-- Computable check that every level in `ls` evaluates to `≤ bound` at valuation `0`. -/
def levelsLeZeroBool (bound : Nat) : List XingLevel → Bool
  | [] => true
  | l :: ls => natBle (evalLevelZero l) bound && levelsLeZeroBool bound ls

private theorem levelsLeZeroBoolSound {bound : Nat} :
    ∀ {ls : List XingLevel}, levelsLeZeroBool bound ls = true → levelsLeVal (fun _ => 0) bound ls
  | [], _, _, hm => nomatch hm
  | l :: ls, h, x, hm => by
    have ⟨h1, h2⟩ := boolAndTrue h
    cases hm with
    | head => exact (evalLevelZeroEq l) ▸ natBleTrue h1
    | tail _ hmr => exact levelsLeZeroBoolSound h2 x hmr

private theorem levelsLeZeroBoolMono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {ls : List XingLevel}, levelsLeZeroBool b₁ ls = true → levelsLeZeroBool b₂ ls = true
  | [], _ => rfl
  | _ :: _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    boolAndIntro (natBleOfLe (Nat.le_trans (natBleTrue h1) hle)) (levelsLeZeroBoolMono hle h2)

/-- Computable check that every level in a telescope evaluates to `≤ bound` under `val`. -/
def telLevelsLeBool (val : Nat → Nat) (bound : Nat) : List (DTm × XingLevel) → Bool
  | [] => true
  | (_, l) :: rest => natBle (evalLevel val l) bound && telLevelsLeBool val bound rest

private theorem telLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {ts : List (DTm × XingLevel)}, telLevelsLeBool val bound ts = true → telLevelsLeVal val bound ts
  | [], _ => trivial
  | (_, _) :: _, h =>
    let ⟨h1, h2⟩ := boolAndTrue h
    ⟨natBleTrue h1, telLevelsLeBoolSound h2⟩

/-- Computable check that every declared field level evaluates to `≤ bound` under `val`. -/
def descFieldLevelsLeBool (val : Nat → Nat) (bound : Nat) : DescField → Bool
  | .plain _ l => natBle (evalLevel val l) bound
  | .recField binders _ => telLevelsLeBool val bound binders

private theorem descFieldLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {f : DescField}, descFieldLevelsLeBool val bound f = true → descFieldLevelsLeVal val bound f
  | .plain _ _, h => natBleTrue h
  | .recField _ _, h => telLevelsLeBoolSound h

def descFieldsLevelsLeBool (val : Nat → Nat) (bound : Nat) : List DescField → Bool
  | [] => true
  | f :: fs => descFieldLevelsLeBool val bound f && descFieldsLevelsLeBool val bound fs

private theorem descFieldsLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {fs : List DescField}, descFieldsLevelsLeBool val bound fs = true →
      ∀ f, f ∈ fs → descFieldLevelsLeVal val bound f
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    have ⟨h1, h2⟩ := boolAndTrue h
    cases hm with
    | head => exact descFieldLevelsLeBoolSound h1
    | tail _ hmr => exact descFieldsLevelsLeBoolSound h2 _ hmr

def ctorsLevelsLeBool (val : Nat → Nat) (bound : Nat) : List CtorDesc → Bool
  | [] => true
  | c :: cs => descFieldsLevelsLeBool val bound c.fields && ctorsLevelsLeBool val bound cs

private theorem ctorsLevelsLeBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {cs : List CtorDesc}, ctorsLevelsLeBool val bound cs = true →
      ∀ c, c ∈ cs → ∀ f, f ∈ c.fields → descFieldLevelsLeVal val bound f
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    have ⟨h1, h2⟩ := boolAndTrue h
    cases hm with
    | head => exact descFieldsLevelsLeBoolSound h1
    | tail _ hmr => exact ctorsLevelsLeBoolSound h2 _ hmr

/-- Computable check of `IndInstLevelsOk (fun _ => 0) bound d lvls`. -/
def indInstLevelsOkBool (bound : Nat) (d : IndDesc) (lvls : List XingLevel) : Bool :=
  let subVal : Nat → Nat := fun p => evalLevelZero (levelAt lvls p)
  levelsLeZeroBool bound lvls &&
  natBle (evalLevel subVal d.resultLvl) bound &&
  telLevelsLeBool subVal bound d.params &&
  telLevelsLeBool subVal bound d.indices &&
  ctorsLevelsLeBool subVal bound d.ctors

private theorem indInstLevelsOkBoolSound {bound : Nat} {d : IndDesc} {lvls : List XingLevel}
    (h : indInstLevelsOkBool bound d lvls = true) :
    IndInstLevelsOk (fun _ => 0) bound d lvls := by
  unfold indInstLevelsOkBool at h
  have ⟨h1234, h5⟩ := boolAndTrue h
  have ⟨h123, h4⟩ := boolAndTrue h1234
  have ⟨h12, h3⟩ := boolAndTrue h123
  have ⟨h1, h2⟩ := boolAndTrue h12
  have hsubEq : (fun p => evalLevelZero (levelAt lvls p)) = (fun p => evalLevel (fun _ => 0) (levelAt lvls p)) := by
    funext p; exact evalLevelZeroEq (levelAt lvls p)
  unfold IndInstLevelsOk; dsimp only
  rw [← hsubEq]
  exact ⟨levelsLeZeroBoolSound h1, natBleTrue h2, telLevelsLeBoolSound h3,
         telLevelsLeBoolSound h4, ctorsLevelsLeBoolSound h5⟩

/-- Computable check of `RecInstLevelsOk (fun _ => 0) bound d recLvls`. -/
def recInstLevelsOkBool (bound : Nat) (d : IndDesc) (recLvls : List XingLevel) : Bool :=
  indInstLevelsOkBool bound d (recIndLvls d recLvls) &&
  natBle (evalLevelZero (recMotiveLvl d recLvls)) bound

private theorem recInstLevelsOkBoolSound {bound : Nat} {d : IndDesc} {recLvls : List XingLevel}
    (h : recInstLevelsOkBool bound d recLvls = true) :
    RecInstLevelsOk (fun _ => 0) bound d recLvls := by
  have ⟨h1, h2⟩ := boolAndTrue h
  exact ⟨indInstLevelsOkBoolSound h1, (evalLevelZeroEq _) ▸ natBleTrue h2⟩

/-- Computable check of `tmSortsOkVal val bound t`. -/
def tmSortsOkBool (val : Nat → Nat) (bound : Nat) : DTm → Bool
  | .var _ => true
  | .sort l => natBle (evalLevel val (.succ l)) bound
  | .const _ ls => ls.all (fun l => natBle (evalLevel val l) bound)
  | .ind _ ls => ls.all (fun l => natBle (evalLevel val l) bound)
  | .pi d c => tmSortsOkBool val bound d && tmSortsOkBool val bound c
  | .lam d b => tmSortsOkBool val bound d && tmSortsOkBool val bound b
  | .app f a => tmSortsOkBool val bound f && tmSortsOkBool val bound a
  | .letBind ty v b => tmSortsOkBool val bound ty && tmSortsOkBool val bound v && tmSortsOkBool val bound b
  | .fix ty b => tmSortsOkBool val bound ty && tmSortsOkBool val bound b
  | .ctor _ _ ls => ls.all (fun l => natBle (evalLevel val l) bound)
  | .recTm _ ls => ls.all (fun l => natBle (evalLevel val l) bound)

private theorem tmSortsOkBoolSound {val : Nat → Nat} {bound : Nat} :
    ∀ {t : DTm}, tmSortsOkBool val bound t = true → tmSortsOkVal val bound t
  | .var _, _ => trivial
  | .sort _, h => natBleTrue h
  | .const _ _, h => fun l hl => natBleTrue (List.all_eq_true.mp h l hl)
  | .ind _ _, h => fun l hl => natBleTrue (List.all_eq_true.mp h l hl)
  | .pi _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      ⟨tmSortsOkBoolSound h1, tmSortsOkBoolSound h2⟩
  | .lam _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      ⟨tmSortsOkBoolSound h1, tmSortsOkBoolSound h2⟩
  | .app _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      ⟨tmSortsOkBoolSound h1, tmSortsOkBoolSound h2⟩
  | .letBind _ _ _, h =>
      let ⟨h12, h3⟩ := boolAndTrue h
      let ⟨h1, h2⟩ := boolAndTrue h12
      ⟨tmSortsOkBoolSound h1, tmSortsOkBoolSound h2, tmSortsOkBoolSound h3⟩
  | .fix _ _, h =>
      let ⟨h1, h2⟩ := boolAndTrue h
      ⟨tmSortsOkBoolSound h1, tmSortsOkBoolSound h2⟩
  | .ctor _ _ _, h => fun l hl => natBleTrue (List.all_eq_true.mp h l hl)
  | .recTm _ _, h => fun l hl => natBleTrue (List.all_eq_true.mp h l hl)

/-- Computable check of `ConstInstLevelsOk (fun _ => 0) bound sig id ls`. -/
def constInstLevelsOkBool (bound : Nat) (sig : DSig) (id : Nat) (ls : List XingLevel) : Bool :=
  let subVal : Nat → Nat := fun p => evalLevelZero (levelAt ls p)
  levelsLeZeroBool bound ls &&
  (match sig.tyOf id with | none => true | some ty => tmSortsOkBool subVal bound ty) &&
  (match sig.defOf id with | none => true | some body => tmSortsOkBool subVal bound body)

private theorem constInstLevelsOkBoolSound {bound : Nat} {sig : DSig} {id : Nat}
    {ls : List XingLevel} (h : constInstLevelsOkBool bound sig id ls = true) :
    ConstInstLevelsOk (fun _ => 0) bound sig id ls := by
  unfold constInstLevelsOkBool at h
  have ⟨h12, h3⟩ := boolAndTrue h
  have ⟨h1, h2⟩ := boolAndTrue h12
  have hsubEq : (fun p => evalLevelZero (levelAt ls p)) = (fun p => evalLevel (fun _ => 0) (levelAt ls p)) := by
    funext p; exact evalLevelZeroEq (levelAt ls p)
  unfold ConstInstLevelsOk; dsimp only
  rw [← hsubEq]
  refine ⟨levelsLeZeroBoolSound h1, fun ty hty => ?_, fun body hdef => ?_⟩
  · rw [hty] at h2; exact tmSortsOkBoolSound h2
  · rw [hdef] at h3; exact tmSortsOkBoolSound h3

/-- Shared semantic soundness of `dConvType` over any `SemTables` `T` at valuation `0`. -/
private theorem dConvTypeSoundSem {T : SemTables} {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {convF : DTm → DTm → DTm → Bool}
    (hSort : ∀ X l, sortF X = some l →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ X ∈ zU (evalLevel (fun _ => 0) l))
    (hConv : ∀ a b ty,
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a ∈ semTm T (fun _ => 0) ρ ty) →
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ b ∈ semTm T (fun _ => 0) ρ ty) →
      convF a b ty = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a = semTm T (fun _ => 0) ρ b)
    {A B : DTm} (h : dConvType sortF convF A B = true) :
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ A = semTm T (fun _ => 0) ρ B := by
  unfold dConvType at h
  cases heq : dTmEqBool A B with
  | true =>
    rw [dTmEqBoolSound heq]; intro _ _; rfl
  | false =>
    rw [heq] at h; dsimp only at h
    have hFallback :
        (match sortF A, sortF B with
         | some lA, some lB =>
           match levelEqDec lA lB with
           | true => convF A B (.sort lB)
           | false => false
         | _, _ => false) = true →
        ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ A = semTm T (fun _ => 0) ρ B := by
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
            have hLvl : evalLevel (fun _ => 0) lA = evalLevel (fun _ => 0) lB :=
              levelEqDecSound hl (fun _ => 0)
            exact hConv A B (.sort lB)
              (fun ρ hsat => by change semTm T (fun _ => 0) ρ A ∈ zU (evalLevel (fun _ => 0) lB); rw [← hLvl]; exact hSort A lA hsA ρ hsat)
              (fun ρ hsat => hSort B lB hsB ρ hsat) hf
    cases A with
    | sort l₁ =>
      cases B with
      | sort l₂ =>
        dsimp only at h
        intro _ _
        exact congrArg zU (levelEqDecSound h (fun _ => 0))
      | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h

/-- Shared semantic soundness of `dWhnfToPi` over any `SemTables` `T` at valuation `0`. -/
private theorem dWhnfToPiSoundSem {T : SemTables} {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {whnfF : DTm → DTm → Option DTm}
    (hSort : ∀ X l, sortF X = some l →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ X ∈ zU (evalLevel (fun _ => 0) l))
    (hWhnf : ∀ t ty t',
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty) →
      whnfF t ty = some t' →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t = semTm T (fun _ => 0) ρ t')
    {U dom cod : DTm} (h : dWhnfToPi sortF whnfF U = some (dom, cod)) :
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
      semTm T (fun _ => 0) ρ U = zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod) := by
  have hNonPi : ∀ {V : DTm},
      (match sortF V with
       | none => none
       | some lT =>
         match whnfF V (.sort lT) with
         | some (.pi d c) => some (d, c)
         | _ => none) = some (dom, cod) →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ V = zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod) := by
    intro V hV
    cases hs : sortF V with
    | none => rw [hs] at hV; cases hV
    | some lT =>
      rw [hs] at hV; dsimp only at hV
      cases hw : whnfF V (.sort lT) with
      | none => rw [hw] at hV; cases hV
      | some wT =>
        rw [hw] at hV
        cases wT with
        | pi d c =>
          cases Option.some.inj hV
          exact hWhnf V (.sort lT) (.pi dom cod) (fun ρ hsat => hSort V lT hs ρ hsat) hw
        | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases hV
  cases U with
  | pi d c =>
    cases Option.some.inj h
    intro _ _; rfl
  | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
    exact hNonPi h

/-- Shared semantic soundness of `dCheckConvSpine` over any `SemTables` `T` at valuation `0`. -/
private theorem dCheckConvSpineSoundSem {T : SemTables} {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {whnfF : DTm → DTm → Option DTm}
    {checkF : DTm → DTm → Bool} {convF : DTm → DTm → DTm → Bool}
    (hSort : ∀ X l, sortF X = some l →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ X ∈ zU (evalLevel (fun _ => 0) l))
    (hWhnf : ∀ t ty t',
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty) →
      whnfF t ty = some t' →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t = semTm T (fun _ => 0) ρ t')
    (hCheck : ∀ t ty, checkF t ty = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty)
    (hConv : ∀ a b ty,
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a ∈ semTm T (fun _ => 0) ρ ty) →
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ b ∈ semTm T (fun _ => 0) ρ ty) →
      convF a b ty = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a = semTm T (fun _ => 0) ρ b) :
    ∀ {f₁ f₂ fTy : DTm} {sp₁ sp₂ : List DTm} {U : DTm},
      (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ f₁ = semTm T (fun _ => 0) ρ f₂ ∧
        semTm T (fun _ => 0) ρ f₁ ∈ semTm T (fun _ => 0) ρ fTy) →
      dCheckConvSpine sortF whnfF checkF convF f₁ f₂ fTy sp₁ sp₂ U = true →
      ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ →
        semTm T (fun _ => 0) ρ (appList f₁ sp₁) = semTm T (fun _ => 0) ρ (appList f₂ sp₂) ∧
        semTm T (fun _ => 0) ρ (appList f₁ sp₁) ∈ semTm T (fun _ => 0) ρ U := by
  intro f₁ f₂ fTy sp₁ sp₂ U
  induction sp₁ generalizing f₁ f₂ fTy sp₂ with
  | nil =>
    intro hf h ρ hsat
    cases sp₂ with
    | nil =>
      have hTyEq := dConvTypeSoundSem hSort hConv h ρ hsat
      exact ⟨(hf ρ hsat).1, hTyEq ▸ (hf ρ hsat).2⟩
    | cons _ _ => exact Bool.noConfusion h
  | cons a₁ rest₁ ih =>
    intro hf h
    cases sp₂ with
    | nil => exact Bool.noConfusion h
    | cons a₂ rest₂ =>
      unfold dCheckConvSpine at h
      cases hpi : dWhnfToPi sortF whnfF fTy with
      | none => rw [hpi] at h; exact Bool.noConfusion h
      | some dc =>
        cases dc with
        | mk dom cod =>
          rw [hpi] at h; dsimp only at h
          cases hchk : checkF a₁ dom && checkF a₂ dom && convF a₁ a₂ dom with
          | false => rw [hchk] at h; exact Bool.noConfusion h
          | true =>
            rw [hchk] at h; dsimp only at h
            have ⟨h12, hEqB⟩ := boolAndTrue hchk
            have ⟨hC1, hC2⟩ := boolAndTrue h12
            have hPiEq := dWhnfToPiSoundSem hSort hWhnf hpi
            have ha₁ := hCheck a₁ dom hC1
            have ha₂ := hCheck a₂ dom hC2
            have hEqA := hConv a₁ a₂ dom ha₁ ha₂ hEqB
            refine ih (f₁ := .app f₁ a₁) (f₂ := .app f₂ a₂) (fTy := substTop a₁ cod) (sp₂ := rest₂) ?_ h
            intro ρ hsat
            have ⟨hfEq, hfMem⟩ := hf ρ hsat
            have hMemPi : semTm T (fun _ => 0) ρ f₁ ∈
                zPi (semTm T (fun _ => 0) ρ dom) (fun a => semTm T (fun _ => 0) (a :: ρ) cod) :=
              hPiEq ρ hsat ▸ hfMem
            refine ⟨by change zApp _ _ = zApp _ _; rw [hfEq, hEqA ρ hsat], ?_⟩
            rw [semTmSubstTop]
            exact zApp_mem hMemPi (ha₁ ρ hsat)

/-! ### 7.1 Universe-Bounded Fuel Checker (`dCheckFuelBound 3`) and Theorem 2a -/

mutual
  /-- Universe-bounded bidirectional type inference matching `XingDescCheck.dInferFuel` with
      explicit `≤ bound` gates on `sort`, `const`, `ind`, `ctor`, and `recTm`. -/
  def dInferFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → Option DTm
    | 0, _ => none
    | _ + 1, .var k => lookupTy Γ k
    | _ + 1, .sort l =>
      if natBle (evalLevelZero (.succ l)) bound then some (.sort (.succ l)) else none
    | _ + 1, .const id ls =>
      match sig.tyOf id with
      | none => none
      | some ty =>
        match natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w &&
            constInstLevelsOkBool bound sig id ls with
        | true => some (instUnivTm (levelAt ls) ty)
        | false => none
    | _ + 1, .ind tag lvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool lvls.length d.univParams && indInstLevelsOkBool bound d lvls with
        | true => some (indArity d lvls)
        | false => none
    | fuel + 1, .pi A B =>
      match dSortOfFuelBound bound env sig w Γ fuel A with
      | none => none
      | some l₁ =>
        match dSortOfFuelBound bound env sig w (.bind A :: Γ) fuel B with
        | none => none
        | some l₂ => some (.sort (.imax l₁ l₂))
    | fuel + 1, .lam A body =>
      match dSortOfFuelBound bound env sig w Γ fuel A with
      | none => none
      | some _ =>
        match dInferFuelBound bound env sig w (.bind A :: Γ) fuel body with
        | none => none
        | some B => some (.pi A B)
    | fuel + 1, .app fn arg =>
      match dInferFuelBound bound env sig w Γ fuel fn with
      | none => none
      | some fty =>
        match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel) (dWhnfFuelBound bound env sig w Γ fuel) fty with
        | none => none
        | some (A, B) =>
          match dCheckFuelBoundCore bound env sig w Γ fuel arg A with
          | true => some (substTop arg B)
          | false => none
    | fuel + 1, .letBind ty val body =>
      match dSortOfFuelBound bound env sig w Γ fuel ty with
      | none => none
      | some _ =>
        match dCheckFuelBoundCore bound env sig w Γ fuel val ty with
        | false => none
        | true =>
          match dInferFuelBound bound env sig w (.defn ty val :: Γ) fuel body with
          | none => none
          | some B => some (substTop val B)
    | fuel + 1, .fix ty body =>
      match w.yun with
      | false => none
      | true =>
        match dSortOfFuelBound bound env sig w Γ fuel ty with
        | none => none
        | some _ =>
          match dCheckFuelBoundCore bound env sig w (.bind ty :: Γ) fuel body (shift 1 0 ty) with
          | true => some ty
          | false => none
    | _ + 1, .ctor tag ci lvls =>
      match env tag with
      | none => none
      | some d =>
        match getCtorDesc d.ctors ci with
        | none => none
        | some c =>
          match natEqBool lvls.length d.univParams && indInstLevelsOkBool bound d lvls with
          | true => some (ctorType tag d c lvls)
          | false => none
    | _ + 1, .recTm tag recLvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool recLvls.length (recLevelArity d) && recInstLevelsOkBool bound d recLvls with
        | true => some (recType tag d recLvls)
        | false => none

  /-- Universe-bounded sort inference (`Γ ⊢ t : Sort l` with `evalLevelZero l ≤ bound`). -/
  def dSortOfFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → Option XingLevel
    | 0, _ => none
    | _ + 1, .sort l =>
      if natBle (evalLevelZero (.succ l)) bound then some (.succ l) else none
    | fuel + 1, t =>
      match dInferFuelBound bound env sig w Γ fuel t with
      | none => none
      | some ty =>
        match ty with
        | .sort l => if natBle (evalLevelZero l) bound then some l else none
        | _ =>
          match dSortOfFuelBound bound env sig w Γ fuel ty with
          | none => none
          | some lTy =>
            match dWhnfFuelBound bound env sig w Γ fuel ty (.sort lTy) with
            | some (.sort l) => if natBle (evalLevelZero l) bound then some l else none
            | _ => none

  /-- Universe-bounded core checker matching `XingDescCheck.dCheckFuel`. -/
  def dCheckFuelBoundCore (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → Bool
    | 0, _, _ => false
    | fuel + 1, .lam A body, T =>
      match dSortOfFuelBound bound env sig w Γ fuel A with
      | none => false
      | some lA =>
        match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel) (dWhnfFuelBound bound env sig w Γ fuel) T with
        | none => false
        | some (dom, cod) =>
          match dTmEqBool A dom with
          | true => dCheckFuelBoundCore bound env sig w (.bind A :: Γ) fuel body cod
          | false =>
            match dSortOfFuelBound bound env sig w Γ fuel dom with
            | none => false
            | some lD =>
              match levelEqDec lA lD with
              | false => false
              | true =>
                match dConvFuelBound bound env sig w Γ fuel A dom (.sort lA) with
                | false => false
                | true => dCheckFuelBoundCore bound env sig w (.bind A :: Γ) fuel body cod
    | fuel + 1, .letBind ty val body, T =>
      match dSortOfFuelBound bound env sig w Γ fuel ty with
      | none => false
      | some _ =>
        match dCheckFuelBoundCore bound env sig w Γ fuel val ty with
        | false => false
        | true => dCheckFuelBoundCore bound env sig w (.defn ty val :: Γ) fuel body (shift 1 0 T)
    | fuel + 1, t, T =>
      match dInferFuelBound bound env sig w Γ fuel t with
      | none => false
      | some A =>
        dConvType (dSortOfFuelBound bound env sig w Γ fuel) (dConvFuelBound bound env sig w Γ fuel) A T

  /-- Universe-bounded type-directed WHNF matching `XingDescCheck.dWhnfFuel`. -/
  def dWhnfFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → Option DTm
    | 0, t, _ => some t
    | fuel + 1, .var k, T =>
      match lookupVal Γ k with
      | some v => dWhnfFuelBound bound env sig w Γ fuel v T
      | none => some (.var k)
    | fuel + 1, .const id ls, T =>
      match sig.tyOf id, sig.unfoldOf id with
      | some _, some body =>
        if natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w &&
            constInstLevelsOkBool bound sig id ls then
          dWhnfFuelBound bound env sig w Γ fuel (instUnivTm (levelAt ls) body) T
        else some (.const id ls)
      | _, _ => some (.const id ls)
    | fuel + 1, .letBind _ val body, T =>
      dWhnfFuelBound bound env sig w Γ fuel (substTop val body) T
    | fuel + 1, .app fn arg, T =>
      match fn with
      | .lam A body =>
        match dSortOfFuelBound bound env sig w Γ fuel A with
        | none => some (.app (.lam A body) arg)
        | some _ =>
          match dInferFuelBound bound env sig w (.bind A :: Γ) fuel body with
          | none => some (.app (.lam A body) arg)
          | some B =>
            match dCheckFuelBoundCore bound env sig w Γ fuel arg A with
            | false => some (.app (.lam A body) arg)
            | true =>
              match dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                  (dConvFuelBound bound env sig w Γ fuel) (substTop arg B) T with
              | false => some (.app (.lam A body) arg)
              | true => dWhnfFuelBound bound env sig w Γ fuel (substTop arg body) T
      | _ =>
        let tryIota : Option DTm :=
          match unappDTm (.app fn arg) with
          | (.recTm tag recLvls, spine) =>
            match env tag with
            | none => some (.app fn arg)
            | some d =>
              let P := d.params.length
              let C := d.ctors.length
              let M := d.indices.length
              match natEqBool recLvls.length (recLevelArity d) &&
                  recInstLevelsOkBool bound d recLvls &&
                  natEqBool spine.length (P + 1 + C + M + 1) with
              | false => some (.app fn arg)
              | true =>
                let params := listTake P spine
                let motive := getTmOrSort0 spine P
                let minors := listTake C (listDropDTm (P + 1) spine)
                let major := getTmOrSort0 spine (P + 1 + C + M)
                match dInferFuelBound bound env sig w Γ fuel major with
                | none => some (.app fn arg)
                | some majTy =>
                  match dWhnfFuelBound bound env sig w Γ fuel major majTy with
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
                            match dSortOfFuelBound bound env sig w Γ fuel retTy with
                            | none => some (.app fn arg)
                            | some _ =>
                              match dCheckFuelBoundCore bound env sig w Γ fuel lhsCan retTy &&
                                  dCheckFuelBoundCore bound env sig w Γ fuel rhs retTy &&
                                  dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                                    (dConvFuelBound bound env sig w Γ fuel) retTy T with
                              | false => some (.app fn arg)
                              | true =>
                                match dTmEqBool (.app fn arg) lhsCan ||
                                    dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                                      (dWhnfFuelBound bound env sig w Γ fuel)
                                      (dCheckFuelBoundCore bound env sig w Γ fuel)
                                      (dConvFuelBound bound env sig w Γ fuel)
                                      (.recTm tag recLvls) (.recTm tag recLvls)
                                      (recType tag d recLvls) spine canSpine T with
                                | true => dWhnfFuelBound bound env sig w Γ fuel rhs T
                                | false => some (.app fn arg)
                    | _ => some (.app fn arg)
          | _ => some (.app fn arg)
        match dInferFuelBound bound env sig w Γ fuel fn with
        | none => tryIota
        | some fty =>
          match dWhnfFuelBound bound env sig w Γ fuel fn fty with
          | none => tryIota
          | some fn' =>
            match dTmEqBool fn fn' with
            | true => tryIota
            | false =>
              match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel)
                  (dWhnfFuelBound bound env sig w Γ fuel) fty with
              | none => tryIota
              | some (A, B) =>
                match dCheckFuelBoundCore bound env sig w Γ fuel arg A &&
                    dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                      (dConvFuelBound bound env sig w Γ fuel) (substTop arg B) T with
                | true => dWhnfFuelBound bound env sig w Γ fuel (.app fn' arg) T
                | false => tryIota
    | _ + 1, t, _ => some t

  /-- Universe-bounded typed conversion checker matching `XingDescCheck.dConvFuel`. -/
  def dConvFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → DTm → Bool
    | 0, _, _, _ => false
    | fuel + 1, a, b, T =>
      match dTmEqBool a b with
      | true => true
      | false =>
        let lazyDeltaOk : Bool :=
          match unappDTm a, unappDTm b with
          | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
            match natEqBool id₁ id₂ with
            | false => false
            | true =>
              match sig.tyOf id₁ with
              | none => false
              | some ty =>
                match natEqBool ls₁.length (sig.arity id₁) &&
                    wallLeBool (sig.wallOf id₁) w &&
                    constInstLevelsOkBool bound sig id₁ ls₁ &&
                    levelListEqDec ls₁ ls₂ with
                | false => false
                | true =>
                  dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                    (dWhnfFuelBound bound env sig w Γ fuel)
                    (dCheckFuelBoundCore bound env sig w Γ fuel)
                    (dConvFuelBound bound env sig w Γ fuel)
                    (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
          | _, _ => false
        match lazyDeltaOk with
        | true => true
        | false =>
          match dWhnfFuelBound bound env sig w Γ fuel a T, dWhnfFuelBound bound env sig w Γ fuel b T with
          | some aW, some bW =>
            match dTmEqBool aW bW with
            | true => true
            | false =>
              let hasLam : Bool :=
                match aW, bW with
                | .lam _ _, _ => true
                | _, .lam _ _ => true
                | _, _ => false
              match hasLam with
              | true =>
                match dWhnfToPi (dSortOfFuelBound bound env sig w Γ fuel)
                    (dWhnfFuelBound bound env sig w Γ fuel) T with
                | none => false
                | some (dom, cod) =>
                  dConvFuelBound bound env sig w (.bind dom :: Γ) fuel
                    (.app (shift 1 0 aW) (.var 0)) (.app (shift 1 0 bW) (.var 0)) cod
              | false =>
                match aW, bW with
                | .sort l₁, .sort l₂ =>
                  levelEqDec l₁ l₂ &&
                    dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                      (dConvFuelBound bound env sig w Γ fuel) (.sort (.succ l₁)) T
                | .pi A₁ B₁, .pi A₂ B₂ =>
                  match dSortOfFuelBound bound env sig w Γ fuel A₁,
                        dSortOfFuelBound bound env sig w Γ fuel A₂ with
                  | some l₁, some l₁' =>
                    match levelEqDec l₁ l₁' && dConvFuelBound bound env sig w Γ fuel A₁ A₂ (.sort l₁) with
                    | false => false
                    | true =>
                      match dSortOfFuelBound bound env sig w (.bind A₁ :: Γ) fuel B₁,
                            dSortOfFuelBound bound env sig w (.bind A₁ :: Γ) fuel B₂ with
                      | some l₂, some l₂' =>
                        levelEqDec l₂ l₂' &&
                          dConvFuelBound bound env sig w (.bind A₁ :: Γ) fuel B₁ B₂ (.sort l₂) &&
                          dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel) (.sort (.imax l₁ l₂)) T
                      | _, _ => false
                  | _, _ => false
                | .fix ty₁ b₁, .fix ty₂ b₂ =>
                  match w.yun with
                  | false => false
                  | true =>
                    match dSortOfFuelBound bound env sig w Γ fuel ty₁,
                          dSortOfFuelBound bound env sig w Γ fuel ty₂ with
                    | some l₁, some l₂ =>
                      levelEqDec l₁ l₂ &&
                        dConvFuelBound bound env sig w Γ fuel ty₁ ty₂ (.sort l₁) &&
                        dCheckFuelBoundCore bound env sig w (.bind ty₁ :: Γ) fuel b₁ (shift 1 0 ty₁) &&
                        dCheckFuelBoundCore bound env sig w (.bind ty₁ :: Γ) fuel b₂ (shift 1 0 ty₁) &&
                        dConvFuelBound bound env sig w (.bind ty₁ :: Γ) fuel b₁ b₂ (shift 1 0 ty₁) &&
                        dConvType (dSortOfFuelBound bound env sig w Γ fuel)
                          (dConvFuelBound bound env sig w Γ fuel) ty₁ T
                    | _, _ => false
                | _, _ =>
                  match unappDTm aW, unappDTm bW with
                  | (.var k₁, sp₁), (.var k₂, sp₂) =>
                    match natEqBool k₁ k₂ with
                    | false => false
                    | true =>
                      match lookupTy Γ k₁ with
                      | none => false
                      | some hTy =>
                        dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                          (dWhnfFuelBound bound env sig w Γ fuel)
                          (dCheckFuelBoundCore bound env sig w Γ fuel)
                          (dConvFuelBound bound env sig w Γ fuel)
                          (.var k₁) (.var k₁) hTy sp₁ sp₂ T
                  | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
                    match natEqBool id₁ id₂ with
                    | false => false
                    | true =>
                      match sig.tyOf id₁ with
                      | none => false
                      | some ty =>
                        match natEqBool ls₁.length (sig.arity id₁) &&
                            wallLeBool (sig.wallOf id₁) w &&
                            constInstLevelsOkBool bound sig id₁ ls₁ &&
                            levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                            (dWhnfFuelBound bound env sig w Γ fuel)
                            (dCheckFuelBoundCore bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel)
                            (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
                  | (.ind t₁ ls₁, sp₁), (.ind t₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match natEqBool ls₁.length d.univParams &&
                            indInstLevelsOkBool bound d ls₁ &&
                            levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                            (dWhnfFuelBound bound env sig w Γ fuel)
                            (dCheckFuelBoundCore bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel)
                            (.ind t₁ ls₁) (.ind t₁ ls₂) (indArity d ls₁) sp₁ sp₂ T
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
                          match natEqBool ls₁.length d.univParams &&
                              indInstLevelsOkBool bound d ls₁ &&
                              levelListEqDec ls₁ ls₂ with
                          | false => false
                          | true =>
                            dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                              (dWhnfFuelBound bound env sig w Γ fuel)
                              (dCheckFuelBoundCore bound env sig w Γ fuel)
                              (dConvFuelBound bound env sig w Γ fuel)
                              (.ctor t₁ c₁ ls₁) (.ctor t₁ c₁ ls₂) (ctorType t₁ d c ls₁) sp₁ sp₂ T
                  | (.recTm t₁ ls₁, sp₁), (.recTm t₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match natEqBool ls₁.length (recLevelArity d) &&
                            recInstLevelsOkBool bound d ls₁ &&
                            levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuelBound bound env sig w Γ fuel)
                            (dWhnfFuelBound bound env sig w Γ fuel)
                            (dCheckFuelBoundCore bound env sig w Γ fuel)
                            (dConvFuelBound bound env sig w Γ fuel)
                            (.recTm t₁ ls₁) (.recTm t₁ ls₂) (recType t₁ d ls₁) sp₁ sp₂ T
                  | _, _ => false
          | _, _ => false
end

/-- Public universe-bounded fuel checker conjoining the explicit `≤ bound` core with unmodified
    `XingDescCheck.dCheckFuel`, so faithfulness (`dCheckFuelBoundToDCheckFuel`) is a projection. -/
def dCheckFuelBound (bound : Nat) (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) (fuel : Nat) (t T : DTm) : Bool :=
  dCheckFuelBoundCore bound env sig w Γ fuel t T && dCheckFuel env sig w Γ fuel t T

/-- Projection faithfulness of `dCheckFuelBound` to `XingDescCheck.dCheckFuel`. -/
theorem dCheckFuelBoundToDCheckFuel {bound : Nat} {env : DescIndEnv} {sig : DSig}
    {w : WallMask} {Γ : List DCtxEntry} {fuel : Nat} {t T : DTm}
    (h : dCheckFuelBound bound env sig w Γ fuel t T = true) :
    dCheckFuel env sig w Γ fuel t T = true :=
  (boolAndTrue h).2

/-- Syntactic soundness of `dCheckFuelBound` into `XingDescTyping.DHasType` (via `dCheckFuelSound`). -/
theorem dCheckFuelBoundSoundDHasType {bound : Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {fuel : Nat} {t T : DTm}
    (hΓ : DCtxWf env sig w Γ) (hT : ∃ lT, DHasType env sig w Γ T (.sort lT))
    (h : dCheckFuelBound bound env sig w Γ fuel t T = true) :
    DHasType env sig w Γ t T :=
  dCheckFuelSound he heT hs hsD hΓ hT (dCheckFuelBoundToDCheckFuel h)

private structure SemCheckBoundAt (T : SemTables) (env : DescIndEnv) (sig : DSig) (fuel : Nat) : Prop where
  inferSound : ∀ Γ t ty, dInferFuelBound 3 env sig WallMask.li Γ fuel t = some ty →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → SemTyped env T (fun _ => 0) ρ t (semTm T (fun _ => 0) ρ ty)
  sortSound : ∀ Γ t l, dSortOfFuelBound 3 env sig WallMask.li Γ fuel t = some l →
    evalLevel (fun _ => 0) l ≤ 3 ∧
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ zU (evalLevel (fun _ => 0) l)
  checkSound : ∀ Γ t ty, dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel t ty = true →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → SemTyped env T (fun _ => 0) ρ t (semTm T (fun _ => 0) ρ ty)
  whnfSound : ∀ Γ t ty t',
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t ∈ semTm T (fun _ => 0) ρ ty) →
    dWhnfFuelBound 3 env sig WallMask.li Γ fuel t ty = some t' →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ t = semTm T (fun _ => 0) ρ t'
  convSound : ∀ Γ a b ty,
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a ∈ semTm T (fun _ => 0) ρ ty) →
    (∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ b ∈ semTm T (fun _ => 0) ρ ty) →
    dConvFuelBound 3 env sig WallMask.li Γ fuel a b ty = true →
    ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ a = semTm T (fun _ => 0) ρ b

private theorem semCheckBoundAtZero {T : SemTables} {env : DescIndEnv} {sig : DSig} :
    SemCheckBoundAt T env sig 0 where
  inferSound := fun _ _ _ h => nomatch h
  sortSound := fun _ _ _ h => nomatch h
  checkSound := fun _ _ _ h => Bool.noConfusion h
  whnfSound := fun _ _ _ _ _ h _ _ => by cases Option.some.inj h; rfl
  convSound := fun _ _ _ _ _ _ h => Bool.noConfusion h

private theorem wallLeLiEq {w : WallMask} (h : wallLeBool w WallMask.li = true) :
    w = WallMask.li := by
  have hle := wallLeBoolSound h
  cases w with
  | mk yan yuan wen yun =>
    unfold wallLe WallMask.li at hle
    cases yan <;> cases yuan <;> cases wen <;> cases yun <;>
      simp [Dao.Core.WenSemantics.XingUnifiedMeta.boolLe] at hle
    rfl

private theorem listMapLevelListEq {val : Nat → Nat} :
    ∀ {ls₁ ls₂ : List XingLevel}, LevelListEq ls₁ ls₂ →
      ls₁.map (evalLevel val) = ls₂.map (evalLevel val)
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h1 h2 => congr2 List.cons (h1 val) (listMapLevelListEq h2)

private theorem semCheckBoundAtStep {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (hM : SemModelOk T env sig) {fuel : Nat} (ih : SemCheckBoundAt T env sig fuel) :
    SemCheckBoundAt T env sig (fuel + 1) := by
  have hSortI := fun Γ X l h => (ih.sortSound Γ X l h).2
  have hCheckMemI := fun Γ t ty h ρ hsat => semTypedMem (ih.checkSound Γ t ty h ρ hsat)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. dInferFuelBound
  · intro Γ t ty h ρ hsat
    cases t with
    | var k => exact semCtxSatLookupTy hsat h
    | sort l =>
      unfold dInferFuelBound at h
      by_cases hb : natBle (evalLevelZero (.succ l)) 3 = true
      · rw [if_pos hb] at h; cases Option.some.inj h
        exact zUmemSuccOfSuccLe3 (natBleTrue hb)
      · rw [if_neg hb] at h; cases h
    | const id ls =>
      unfold dInferFuelBound at h
      cases hty : sig.tyOf id with
      | none => rw [hty] at h; cases h
      | some cty =>
        rw [hty] at h; dsimp only at h
        cases hc : natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) WallMask.li &&
            constInstLevelsOkBool 3 sig id ls with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨h12, hok⟩ := boolAndTrue hc
          have ⟨hlen, hwl⟩ := boolAndTrue h12
          have hcl := instUnivClosed (levelAt ls) 0 cty (hM.constClosedTy id cty hty)
          rw [semTmClosed0 T (fun _ => 0) _ ρ hcl]
          exact hM.constMem (fun _ => 0) id ls cty hty (natEqBoolTrue hlen)
            (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)
    | ind tag lvls =>
      unfold dInferFuelBound at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hc : natEqBool lvls.length d.univParams && indInstLevelsOkBool 3 d lvls with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨hlen, hok⟩ := boolAndTrue hc
          rw [semTmClosed0 T (fun _ => 0) _ ρ (indArityClosed (hM.indWf tag d hd) lvls)]
          exact hM.indMem (fun _ => 0) tag lvls d hd (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)
    | pi A B =>
      unfold dInferFuelBound at h
      cases hsA : dSortOfFuelBound 3 env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some l₁ =>
        rw [hsA] at h; dsimp only at h
        cases hsB : dSortOfFuelBound 3 env sig WallMask.li (.bind A :: Γ) fuel B with
        | none => rw [hsB] at h; cases h
        | some l₂ =>
          rw [hsB] at h; cases Option.some.inj h
          have hA := (ih.sortSound Γ A l₁ hsA).2 ρ hsat
          have hB : ∀ a, a ∈ semTm T (fun _ => 0) ρ A →
              semTm T (fun _ => 0) (a :: ρ) B ∈ zU (evalLevel (fun _ => 0) l₂) :=
            fun a ha => (ih.sortSound (.bind A :: Γ) B l₂ hsB).2 (a :: ρ) ⟨ha, hsat⟩
          exact zPiMemZUMeta hA hB
    | lam A body =>
      unfold dInferFuelBound at h
      cases hsA : dSortOfFuelBound 3 env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some _ =>
        rw [hsA] at h; dsimp only at h
        cases hb : dInferFuelBound 3 env sig WallMask.li (.bind A :: Γ) fuel body with
        | none => rw [hb] at h; cases h
        | some B =>
          rw [hb] at h; cases Option.some.inj h
          exact zLam_mem_zPi (fun a ha => semTypedMem (ih.inferSound (.bind A :: Γ) body B hb (a :: ρ) ⟨ha, hsat⟩))
    | app fn arg =>
      unfold dInferFuelBound at h
      cases hfn : dInferFuelBound 3 env sig WallMask.li Γ fuel fn with
      | none => rw [hfn] at h; cases h
      | some fty =>
        rw [hfn] at h; dsimp only at h
        cases hpi : dWhnfToPi (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
            (dWhnfFuelBound 3 env sig WallMask.li Γ fuel) fty with
        | none => rw [hpi] at h; cases h
        | some dc =>
          cases dc with
          | mk A B =>
            rw [hpi] at h; dsimp only at h
            cases harg : dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel arg A with
            | false => rw [harg] at h; cases h
            | true =>
              rw [harg] at h; cases Option.some.inj h
              have hFnSem := ih.inferSound Γ fn fty hfn ρ hsat
              have hPiEq := dWhnfToPiSoundSem (hSortI Γ) (ih.whnfSound Γ) hpi ρ hsat
              have hArgSem := ih.checkSound Γ arg A harg ρ hsat
              have hFnPi : SemTyped env T (fun _ => 0) ρ fn
                  (zPi (semTm T (fun _ => 0) ρ A) (fun a => semTm T (fun _ => 0) (a :: ρ) B)) :=
                hPiEq ▸ hFnSem
              refine ⟨?_, semTm T (fun _ => 0) ρ A, fun a => semTm T (fun _ => 0) (a :: ρ) B,
                      hFnPi, hArgSem, (semTmSubstTop T (fun _ => 0) ρ arg B).symm⟩
              rw [semTmSubstTop]
              exact zApp_mem (semTypedMem hFnPi) (semTypedMem hArgSem)
    | letBind lTy val body =>
      unfold dInferFuelBound at h
      cases hsT : dSortOfFuelBound 3 env sig WallMask.li Γ fuel lTy with
      | none => rw [hsT] at h; cases h
      | some _ =>
        rw [hsT] at h; dsimp only at h
        cases hv : dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel val lTy with
        | false => rw [hv] at h; cases h
        | true =>
          rw [hv] at h; dsimp only at h
          cases hb : dInferFuelBound 3 env sig WallMask.li (.defn lTy val :: Γ) fuel body with
          | none => rw [hb] at h; cases h
          | some B =>
            rw [hb] at h; cases Option.some.inj h
            have hValMem := semTypedMem (ih.checkSound Γ val lTy hv ρ hsat)
            have hBodyMem := semTypedMem (ih.inferSound (.defn lTy val :: Γ) body B hb
              (semTm T (fun _ => 0) ρ val :: ρ) ⟨hValMem, rfl, hsat⟩)
            rw [semTmSubstTop]
            exact hBodyMem
    | fix _ _ =>
      unfold dInferFuelBound at h; cases h
    | ctor tag ci lvls =>
      unfold dInferFuelBound at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hgc : getCtorDesc d.ctors ci with
        | none => rw [hgc] at h; cases h
        | some c =>
          rw [hgc] at h; dsimp only at h
          cases hc : natEqBool lvls.length d.univParams && indInstLevelsOkBool 3 d lvls with
          | false => rw [hc] at h; cases h
          | true =>
            rw [hc] at h; cases Option.some.inj h
            have ⟨hlen, hok⟩ := boolAndTrue hc
            refine ⟨?_, fun d' c' hd' hc' _ => by
              rw [hd] at hd'; cases Option.some.inj hd'
              rw [hgc] at hc'; cases Option.some.inj hc'; rfl⟩
            rw [semTmClosed0 T (fun _ => 0) _ ρ (ctorTypeClosed (hM.indWf tag d hd) hgc lvls)]
            exact hM.ctorMem (fun _ => 0) tag ci lvls d c hd hgc (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)
    | recTm tag recLvls =>
      unfold dInferFuelBound at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hc : natEqBool recLvls.length (recLevelArity d) && recInstLevelsOkBool 3 d recLvls with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨hlen, hok⟩ := boolAndTrue hc
          refine ⟨?_, fun d' hd' _ => by rw [hd] at hd'; cases Option.some.inj hd'; rfl⟩
          rw [semTmClosed0 T (fun _ => 0) _ ρ (recTypeClosed (hM.indWf tag d hd) recLvls)]
          exact hM.recMem (fun _ => 0) tag recLvls d hd (natEqBoolTrue hlen) (recInstLevelsOkBoolSound hok)
  -- 2. dSortOfFuelBound
  · intro Γ t l h
    have hNonSort : ∀ {u : DTm},
        (match dInferFuelBound 3 env sig WallMask.li Γ fuel u with
         | none => none
         | some ty =>
           match ty with
           | .sort l₀ => if natBle (evalLevelZero l₀) 3 then some l₀ else none
           | _ =>
             match dSortOfFuelBound 3 env sig WallMask.li Γ fuel ty with
             | none => none
             | some lTy =>
               match dWhnfFuelBound 3 env sig WallMask.li Γ fuel ty (.sort lTy) with
               | some (.sort l₀) => if natBle (evalLevelZero l₀) 3 then some l₀ else none
               | _ => none) = some l →
        evalLevel (fun _ => 0) l ≤ 3 ∧
        ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ u ∈ zU (evalLevel (fun _ => 0) l) := by
      intro u hu
      cases hinf : dInferFuelBound 3 env sig WallMask.li Γ fuel u with
      | none => rw [hinf] at hu; cases hu
      | some ty =>
        rw [hinf] at hu; dsimp only at hu
        have hOther :
            (match dSortOfFuelBound 3 env sig WallMask.li Γ fuel ty with
             | none => none
             | some lTy =>
               match dWhnfFuelBound 3 env sig WallMask.li Γ fuel ty (.sort lTy) with
               | some (.sort l₀) => if natBle (evalLevelZero l₀) 3 then some l₀ else none
               | _ => none) = some l →
            evalLevel (fun _ => 0) l ≤ 3 ∧
            ∀ ρ, SemCtxSat T (fun _ => 0) Γ ρ → semTm T (fun _ => 0) ρ u ∈ zU (evalLevel (fun _ => 0) l) := by
          intro ho
          cases hsT : dSortOfFuelBound 3 env sig WallMask.li Γ fuel ty with
          | none => rw [hsT] at ho; cases ho
          | some lTy =>
            rw [hsT] at ho; dsimp only at ho
            cases hw : dWhnfFuelBound 3 env sig WallMask.li Γ fuel ty (.sort lTy) with
            | none => rw [hw] at ho; cases ho
            | some tyW =>
              rw [hw] at ho
              cases tyW with
              | sort l₀ =>
                dsimp only at ho
                cases hb : natBle (evalLevelZero l₀) 3 with
                | true =>
                  rw [hb] at ho; simp only [↓reduceIte] at ho; cases Option.some.inj ho
                  refine ⟨(evalLevelZeroEq l) ▸ natBleTrue hb, fun ρ hsat => ?_⟩
                  have hEq := ih.whnfSound Γ ty (.sort lTy) (.sort l) (hSortI Γ ty lTy hsT) hw ρ hsat
                  have hMem := semTypedMem (ih.inferSound Γ u ty hinf ρ hsat)
                  rw [hEq] at hMem; exact hMem
                | false => rw [hb] at ho; simp only [Bool.false_eq_true, ↓reduceIte] at ho; cases ho
              | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases ho
        cases ty with
        | sort l₀ =>
          dsimp only at hu
          cases hb : natBle (evalLevelZero l₀) 3 with
          | true =>
            rw [hb] at hu; simp only [↓reduceIte] at hu; cases Option.some.inj hu
            exact ⟨(evalLevelZeroEq l) ▸ natBleTrue hb,
                   fun ρ hsat => semTypedMem (ih.inferSound Γ u (.sort l) hinf ρ hsat)⟩
          | false => rw [hb] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu; cases hu
        | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hOther hu
    cases t with
    | sort l₀ =>
      unfold dSortOfFuelBound at h
      cases hb : natBle (evalLevelZero (.succ l₀)) 3 with
      | true =>
        rw [hb] at h; simp only [↓reduceIte] at h; cases Option.some.inj h
        have hle : evalLevel (fun _ => 0) (.succ l₀) ≤ 3 := (evalLevelZeroEq (.succ l₀)) ▸ natBleTrue hb
        exact ⟨hle, fun _ _ => zUmemSuccOfSuccLe3 hle⟩
      | false => rw [hb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNonSort h
  -- 3. dCheckFuelBoundCore
  · intro Γ t ty h ρ hsat
    have hInferCheck : ∀ {u : DTm},
        (match dInferFuelBound 3 env sig WallMask.li Γ fuel u with
         | none => false
         | some A =>
           dConvType (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
             (dConvFuelBound 3 env sig WallMask.li Γ fuel) A ty) = true →
        SemTyped env T (fun _ => 0) ρ u (semTm T (fun _ => 0) ρ ty) := by
      intro u hu
      cases hinf : dInferFuelBound 3 env sig WallMask.li Γ fuel u with
      | none => rw [hinf] at hu; exact Bool.noConfusion hu
      | some A =>
        rw [hinf] at hu; dsimp only at hu
        have hEq := dConvTypeSoundSem (hSortI Γ) (ih.convSound Γ) hu ρ hsat
        exact hEq ▸ ih.inferSound Γ u A hinf ρ hsat
    cases t with
    | lam A body =>
      unfold dCheckFuelBoundCore at h
      cases hsA : dSortOfFuelBound 3 env sig WallMask.li Γ fuel A with
      | none => rw [hsA] at h; exact Bool.noConfusion h
      | some lA =>
        rw [hsA] at h; dsimp only at h
        cases hpi : dWhnfToPi (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
            (dWhnfFuelBound 3 env sig WallMask.li Γ fuel) ty with
        | none => rw [hpi] at h; exact Bool.noConfusion h
        | some dc =>
          cases dc with
          | mk dom cod =>
            rw [hpi] at h; dsimp only at h
            have hPiEq := dWhnfToPiSoundSem (hSortI Γ) (ih.whnfSound Γ) hpi ρ hsat
            cases heq : dTmEqBool A dom with
            | true =>
              rw [heq] at h; dsimp only at h
              have hAD := dTmEqBoolSound heq; subst hAD
              rw [hPiEq]
              exact zLam_mem_zPi (fun a ha => semTypedMem (ih.checkSound (.bind A :: Γ) body cod h (a :: ρ) ⟨ha, hsat⟩))
            | false =>
              rw [heq] at h; dsimp only at h
              cases hsD : dSortOfFuelBound 3 env sig WallMask.li Γ fuel dom with
              | none => rw [hsD] at h; exact Bool.noConfusion h
              | some lD =>
                rw [hsD] at h; dsimp only at h
                cases hl : levelEqDec lA lD with
                | false => rw [hl] at h; exact Bool.noConfusion h
                | true =>
                  rw [hl] at h; dsimp only at h
                  cases hcv : dConvFuelBound 3 env sig WallMask.li Γ fuel A dom (.sort lA) with
                  | false => rw [hcv] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hcv] at h; dsimp only at h
                    have hLvl := levelEqDecSound hl (fun _ => 0)
                    have hAD := ih.convSound Γ A dom (.sort lA) (hSortI Γ A lA hsA)
                      (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' dom ∈ zU (evalLevel (fun _ => 0) lA); rw [hLvl]; exact hSortI Γ dom lD hsD ρ' hs')
                      hcv ρ hsat
                    rw [hPiEq, ← hAD]
                    exact zLam_mem_zPi (fun a ha => semTypedMem (ih.checkSound (.bind A :: Γ) body cod h (a :: ρ) ⟨ha, hsat⟩))
    | letBind lTy val body =>
      unfold dCheckFuelBoundCore at h
      cases hsT : dSortOfFuelBound 3 env sig WallMask.li Γ fuel lTy with
      | none => rw [hsT] at h; exact Bool.noConfusion h
      | some _ =>
        rw [hsT] at h; dsimp only at h
        cases hv : dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel val lTy with
        | false => rw [hv] at h; exact Bool.noConfusion h
        | true =>
          rw [hv] at h; dsimp only at h
          have hValMem := semTypedMem (ih.checkSound Γ val lTy hv ρ hsat)
          have hBodyMem := semTypedMem (ih.checkSound (.defn lTy val :: Γ) body (shift 1 0 ty) h
            (semTm T (fun _ => 0) ρ val :: ρ) ⟨hValMem, rfl, hsat⟩)
          rw [semTmShift1] at hBodyMem
          exact hBodyMem
    | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
    | fix _ _ | ctor _ _ _ | recTm _ _ => exact hInferCheck h
  -- 4. dWhnfFuelBound
  · intro Γ t ty t' ht h ρ hsat
    cases t with
    | var k =>
      unfold dWhnfFuelBound at h
      cases hlu : lookupVal Γ k with
      | none => rw [hlu] at h; cases Option.some.inj h; rfl
      | some v =>
        rw [hlu] at h
        have hvEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' → semTm T (fun _ => 0) ρ' (.var k) = semTm T (fun _ => 0) ρ' v :=
          fun ρ' hs' => semCtxSatLookupVal hs' hlu
        exact (hvEq ρ hsat).trans (ih.whnfSound Γ v ty t' (fun ρ' hs' => hvEq ρ' hs' ▸ ht ρ' hs') h ρ hsat)
    | const id ls =>
      unfold dWhnfFuelBound at h
      cases hty : sig.tyOf id with
      | none => rw [hty] at h; cases Option.some.inj h; rfl
      | some cty =>
        cases hunf : sig.unfoldOf id with
        | none => rw [hty, hunf] at h; cases Option.some.inj h; rfl
        | some body =>
          rw [hty, hunf] at h; dsimp only at h
          by_cases hc : (natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) WallMask.li &&
              constInstLevelsOkBool 3 sig id ls) = true
          · rw [if_pos hc] at h
            have ⟨h12, hok⟩ := boolAndTrue hc
            have ⟨hlen, hwl⟩ := boolAndTrue h12
            have hdef : sig.defOf id = some body := by
              unfold DSig.unfoldOf at hunf
              cases hh : sig.isHidden id with
              | true => rw [hh] at hunf; cases hunf
              | false => rw [hh] at hunf; exact hunf
            have hcl := instUnivClosed (levelAt ls) 0 body (hM.constClosedDef id body hdef)
            have hConstEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                semTm T (fun _ => 0) ρ' (.const id ls) = semTm T (fun _ => 0) ρ' (instUnivTm (levelAt ls) body) :=
              fun ρ' _ => (hM.constDefEq (fun _ => 0) id ls cty body hty hdef
                (natEqBoolTrue hlen) (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)).trans
                (semTmClosed0 T (fun _ => 0) _ ρ' hcl).symm
            exact (hConstEq ρ hsat).trans
              (ih.whnfSound Γ (instUnivTm (levelAt ls) body) ty t'
                (fun ρ' hs' => hConstEq ρ' hs' ▸ ht ρ' hs') h ρ hsat)
          · rw [if_neg hc] at h; cases Option.some.inj h; rfl
    | letBind lTy val body =>
      unfold dWhnfFuelBound at h
      have hZeta : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
          semTm T (fun _ => 0) ρ' (.letBind lTy val body) = semTm T (fun _ => 0) ρ' (substTop val body) :=
        fun ρ' _ => (semTmSubstTop T (fun _ => 0) ρ' val body).symm
      exact (hZeta ρ hsat).trans
        (ih.whnfSound Γ (substTop val body) ty t' (fun ρ' hs' => hZeta ρ' hs' ▸ ht ρ' hs') h ρ hsat)
    | app fn arg =>
      unfold dWhnfFuelBound at h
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
                    recInstLevelsOkBool 3 d recLvls &&
                    natEqBool spine.length (P + 1 + C + M + 1) with
                | false => some (.app fn arg)
                | true =>
                  let params := listTake P spine
                  let motive := getTmOrSort0 spine P
                  let minors := listTake C (listDropDTm (P + 1) spine)
                  let major := getTmOrSort0 spine (P + 1 + C + M)
                  match dInferFuelBound 3 env sig WallMask.li Γ fuel major with
                  | none => some (.app fn arg)
                  | some majTy =>
                    match dWhnfFuelBound 3 env sig WallMask.li Γ fuel major majTy with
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
                              match dSortOfFuelBound 3 env sig WallMask.li Γ fuel retTy with
                              | none => some (.app fn arg)
                              | some _ =>
                                match dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel lhsCan retTy &&
                                    dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel rhs retTy &&
                                    dConvType (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                                      (dConvFuelBound 3 env sig WallMask.li Γ fuel) retTy ty with
                                | false => some (.app fn arg)
                                | true =>
                                  match dTmEqBool (.app fn arg) lhsCan ||
                                      dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                                        (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                                        (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                                        (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                                        (.recTm tag recLvls) (.recTm tag recLvls)
                                        (recType tag d recLvls) spine canSpine ty with
                                  | true => dWhnfFuelBound 3 env sig WallMask.li Γ fuel rhs ty
                                  | false => some (.app fn arg)
                      | _ => some (.app fn arg)
            | _ => some (.app fn arg)
          match dInferFuelBound 3 env sig WallMask.li Γ fuel fn with
          | none => tryIota
          | some fty =>
            match dWhnfFuelBound 3 env sig WallMask.li Γ fuel fn fty with
            | none => tryIota
            | some fn' =>
              match dTmEqBool fn fn' with
              | true => tryIota
              | false =>
                match dWhnfToPi (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                    (dWhnfFuelBound 3 env sig WallMask.li Γ fuel) fty with
                | none => tryIota
                | some (A, B) =>
                  match dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel arg A &&
                      dConvType (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                        (dConvFuelBound 3 env sig WallMask.li Γ fuel) (substTop arg B) ty with
                  | true => dWhnfFuelBound 3 env sig WallMask.li Γ fuel (.app fn' arg) ty
                  | false => tryIota) = some t' →
          semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ t' := by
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
                     recInstLevelsOkBool 3 d recLvls &&
                     natEqBool spine.length (P + 1 + C + M + 1) with
                 | false => some (.app fn arg)
                 | true =>
                   let params := listTake P spine
                   let motive := getTmOrSort0 spine P
                   let minors := listTake C (listDropDTm (P + 1) spine)
                   let major := getTmOrSort0 spine (P + 1 + C + M)
                   match dInferFuelBound 3 env sig WallMask.li Γ fuel major with
                   | none => some (.app fn arg)
                   | some majTy =>
                     match dWhnfFuelBound 3 env sig WallMask.li Γ fuel major majTy with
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
                               match dSortOfFuelBound 3 env sig WallMask.li Γ fuel retTy with
                               | none => some (.app fn arg)
                               | some _ =>
                                 match dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel lhsCan retTy &&
                                     dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel rhs retTy &&
                                     dConvType (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                                       (dConvFuelBound 3 env sig WallMask.li Γ fuel) retTy ty with
                                 | false => some (.app fn arg)
                                 | true =>
                                   match dTmEqBool (.app fn arg) lhsCan ||
                                       dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                                         (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                                         (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                                         (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                                         (.recTm tag recLvls) (.recTm tag recLvls)
                                         (recType tag d recLvls) spine canSpine ty with
                                   | true => dWhnfFuelBound 3 env sig WallMask.li Γ fuel rhs ty
                                   | false => some (.app fn arg)
                       | _ => some (.app fn arg)
             | _ => some (.app fn arg)) = some t' →
            semTm T (fun _ => 0) ρ (.app fn arg) = semTm T (fun _ => 0) ρ t' := by
          intro hio
          cases hu : unappDTm (.app fn arg) with
          | mk hd spine =>
            rw [hu] at hio
            cases hd with
            | recTm tag recLvls =>
              dsimp only at hio
              cases hdE : env tag with
              | none => rw [hdE] at hio; cases Option.some.inj hio; rfl
              | some d =>
                rw [hdE] at hio; dsimp only at hio
                cases hlenS : natEqBool recLvls.length (recLevelArity d) &&
                    recInstLevelsOkBool 3 d recLvls &&
                    natEqBool spine.length (d.params.length + 1 + d.ctors.length + d.indices.length + 1) with
                | false => rw [hlenS] at hio; cases Option.some.inj hio; rfl
                | true =>
                  rw [hlenS] at hio; dsimp only at hio
                  have ⟨h12, hSpLenB⟩ := boolAndTrue hlenS
                  have ⟨hRecLenB, hRecOkB⟩ := boolAndTrue h12
                  have hRecLen := natEqBoolTrue hRecLenB
                  have hRecOk := recInstLevelsOkBoolSound hRecOkB
                  have hSpLen := natEqBoolTrue hSpLenB
                  cases hMajInf : dInferFuelBound 3 env sig WallMask.li Γ fuel (getTmOrSort0 spine (d.params.length + 1 + d.ctors.length + d.indices.length)) with
                  | none => rw [hMajInf] at hio; cases Option.some.inj hio; rfl
                  | some majTy =>
                    rw [hMajInf] at hio; dsimp only at hio
                    cases hMajW : dWhnfFuelBound 3 env sig WallMask.li Γ fuel (getTmOrSort0 spine (d.params.length + 1 + d.ctors.length + d.indices.length)) majTy with
                    | none => rw [hMajW] at hio; cases Option.some.inj hio; rfl
                    | some majW =>
                      rw [hMajW] at hio; dsimp only at hio
                      cases hMajU : unappDTm majW with
                      | mk chd cargs =>
                        rw [hMajU] at hio
                        cases chd with
                        | ctor tag' ci _ =>
                          dsimp only at hio
                          cases htagEq : natEqBool tag tag' with
                          | false => rw [htagEq] at hio; cases Option.some.inj hio; rfl
                          | true =>
                            rw [htagEq] at hio; dsimp only at hio
                            cases hgc : getCtorDesc d.ctors ci with
                            | none => rw [hgc] at hio; cases Option.some.inj hio; rfl
                            | some c =>
                              rw [hgc] at hio; dsimp only at hio
                              cases hcLenB : natEqBool cargs.length (d.params.length + c.fields.length) with
                              | false => rw [hcLenB] at hio; cases Option.some.inj hio; rfl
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
                                cases hsRet : dSortOfFuelBound 3 env sig WallMask.li Γ fuel retTy with
                                | none => rw [hsRet] at hio; cases Option.some.inj hio; rfl
                                | some _ =>
                                  rw [hsRet] at hio; dsimp only at hio
                                  cases hChks : dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel lhsCan retTy &&
                                      dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel rhs retTy &&
                                      dConvType (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                                        (dConvFuelBound 3 env sig WallMask.li Γ fuel) retTy ty with
                                  | false => rw [hChks] at hio; cases Option.some.inj hio; rfl
                                  | true =>
                                    rw [hChks] at hio; dsimp only at hio
                                    have ⟨hC12, hConvRet⟩ := boolAndTrue hChks
                                    have ⟨hChkLhs, hChkRhs⟩ := boolAndTrue hC12
                                    cases hMatch : dTmEqBool (.app fn arg) lhsCan ||
                                        dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                                          (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                                          (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                                          (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                                          (.recTm tag recLvls) (.recTm tag recLvls)
                                          (recType tag d recLvls) spine canSpine ty with
                                    | false => rw [hMatch] at hio; cases Option.some.inj hio; rfl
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
                                      have hLhsEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                                          semTm T (fun _ => 0) ρ' (.app fn arg) = semTm T (fun _ => 0) ρ' lhsCan := by
                                        intro ρ' hs'
                                        cases heqL : dTmEqBool (.app fn arg) lhsCan with
                                        | true => rw [dTmEqBoolSound heqL]
                                        | false =>
                                          rw [heqL, Bool.false_or] at hMatch
                                          have hSpEq := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ)
                                            (hCheckMemI Γ) (ih.convSound Γ)
                                            (f₁ := .recTm tag recLvls) (f₂ := .recTm tag recLvls)
                                            (fTy := recType tag d recLvls) (sp₁ := spine) (sp₂ := canSpine) (U := ty)
                                            (fun ρ'' _ => ⟨rfl, by
                                              rw [semTmClosed0 T (fun _ => 0) _ ρ'' (recTypeClosed (hM.indWf tag d hdE) recLvls)]
                                              exact hM.recMem (fun _ => 0) tag recLvls d hdE hRecLen hRecOk⟩)
                                            hMatch ρ' hs'
                                          have hAppUnapp : appList (.recTm tag recLvls) spine = .app fn arg := by
                                            have h1 := appListUnappDTm (.app fn arg)
                                            rw [hu] at h1; exact h1
                                          rw [hAppUnapp] at hSpEq
                                          exact hSpEq.1
                                      have hIotaEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                                          semTm T (fun _ => 0) ρ' lhsCan = semTm T (fun _ => 0) ρ' rhs := fun ρ' hs' =>
                                        semIotaEq hM tag ci d c recLvls params motive minors fields hdE hgc
                                          hRecLen hpLen hmLen hfLen hRecOk
                                          (ih.checkSound Γ lhsCan retTy hChkLhs ρ' hs')
                                          (ih.checkSound Γ rhs retTy hChkRhs ρ' hs')
                                      have hRhsTy : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                                          semTm T (fun _ => 0) ρ' rhs ∈ semTm T (fun _ => 0) ρ' ty := fun ρ' hs' =>
                                        dConvTypeSoundSem (hSortI Γ) (ih.convSound Γ) hConvRet ρ' hs' ▸
                                          semTypedMem (ih.checkSound Γ rhs retTy hChkRhs ρ' hs')
                                      exact (hLhsEq ρ hsat).trans
                                        ((hIotaEq ρ hsat).trans (ih.whnfSound Γ rhs ty t' hRhsTy hio ρ hsat))
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | recTm _ _ => cases Option.some.inj hio; rfl
            | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ => cases Option.some.inj hio; rfl
        cases hfn : dInferFuelBound 3 env sig WallMask.li Γ fuel fn with
        | none => rw [hfn] at hnl; exact hTryIota hnl
        | some fty =>
          rw [hfn] at hnl; dsimp only at hnl
          cases hwFn : dWhnfFuelBound 3 env sig WallMask.li Γ fuel fn fty with
          | none => rw [hwFn] at hnl; exact hTryIota hnl
          | some fn' =>
            rw [hwFn] at hnl; dsimp only at hnl
            cases heqFn : dTmEqBool fn fn' with
            | true => rw [heqFn] at hnl; exact hTryIota hnl
            | false =>
              rw [heqFn] at hnl; dsimp only at hnl
              cases hpi : dWhnfToPi (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                  (dWhnfFuelBound 3 env sig WallMask.li Γ fuel) fty with
              | none => rw [hpi] at hnl; exact hTryIota hnl
              | some dc =>
                cases dc with
                | mk A B =>
                  rw [hpi] at hnl; dsimp only at hnl
                  cases hAC : dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel arg A &&
                      dConvType (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                        (dConvFuelBound 3 env sig WallMask.li Γ fuel) (substTop arg B) ty with
                  | false => rw [hAC] at hnl; exact hTryIota hnl
                  | true =>
                    rw [hAC] at hnl; dsimp only at hnl
                    have hFnEq : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                        semTm T (fun _ => 0) ρ' (.app fn arg) = semTm T (fun _ => 0) ρ' (.app fn' arg) :=
                      fun ρ' hs' => by
                        change zApp _ _ = zApp _ _
                        rw [ih.whnfSound Γ fn fty fn' (fun ρ'' hs'' => semTypedMem (ih.inferSound Γ fn fty hfn ρ'' hs'')) hwFn ρ' hs']
                    exact (hFnEq ρ hsat).trans
                      (ih.whnfSound Γ (.app fn' arg) ty t' (fun ρ' hs' => hFnEq ρ' hs' ▸ ht ρ' hs') hnl ρ hsat)
      cases fn with
      | lam A body =>
        dsimp only at h
        cases hsA : dSortOfFuelBound 3 env sig WallMask.li Γ fuel A with
        | none => rw [hsA] at h; cases Option.some.inj h; rfl
        | some _ =>
          rw [hsA] at h; dsimp only at h
          cases hb : dInferFuelBound 3 env sig WallMask.li (.bind A :: Γ) fuel body with
          | none => rw [hb] at h; cases Option.some.inj h; rfl
          | some B =>
            rw [hb] at h; dsimp only at h
            cases harg : dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel arg A with
            | false => rw [harg] at h; cases Option.some.inj h; rfl
            | true =>
              rw [harg] at h; dsimp only at h
              cases hct : dConvType (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                  (dConvFuelBound 3 env sig WallMask.li Γ fuel) (substTop arg B) ty with
              | false => rw [hct] at h; cases Option.some.inj h; rfl
              | true =>
                rw [hct] at h; dsimp only at h
                have hBeta : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' →
                    semTm T (fun _ => 0) ρ' (.app (.lam A body) arg) = semTm T (fun _ => 0) ρ' (substTop arg body) :=
                  fun ρ' hs' => (zBeta (semTypedMem (ih.checkSound Γ arg A harg ρ' hs'))).trans
                    (semTmSubstTop T (fun _ => 0) ρ' arg body).symm
                exact (hBeta ρ hsat).trans
                  (ih.whnfSound Γ (substTop arg body) ty t' (fun ρ' hs' => hBeta ρ' hs' ▸ ht ρ' hs') h ρ hsat)
      | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hNonLam h
    | sort _ | pi _ _ | lam _ _ | ind _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
      unfold dWhnfFuelBound at h; cases Option.some.inj h; rfl
  -- 5. dConvFuelBound
  · intro Γ a b ty ha hb h ρ hsat
    unfold dConvFuelBound at h
    cases heq : dTmEqBool a b with
    | true => rw [dTmEqBoolSound heq]
    | false =>
      rw [heq] at h; dsimp only at h
      cases hlazy :
          (match unappDTm a, unappDTm b with
           | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
             match natEqBool id₁ id₂ with
             | false => false
             | true =>
               match sig.tyOf id₁ with
               | none => false
               | some cty =>
                 match natEqBool ls₁.length (sig.arity id₁) &&
                     wallLeBool (sig.wallOf id₁) WallMask.li &&
                     constInstLevelsOkBool 3 sig id₁ ls₁ &&
                     levelListEqDec ls₁ ls₂ with
                 | false => false
                 | true =>
                   dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                     (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                     (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                     (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                     (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) cty) sp₁ sp₂ ty
           | _, _ => false) with
      | true =>
        cases hua : unappDTm a with
        | mk ha0 spa =>
          cases hub : unappDTm b with
          | mk hb0 spb =>
            rw [hua, hub] at hlazy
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
                        constInstLevelsOkBool 3 sig id₁ ls₁ &&
                        levelListEqDec ls₁ ls₂ with
                    | false => rw [hc] at hlazy; exact Bool.noConfusion hlazy
                    | true =>
                      rw [hc] at hlazy; dsimp only at hlazy
                      have ⟨h123, hll⟩ := boolAndTrue hc
                      have ⟨h12, hok⟩ := boolAndTrue h123
                      have ⟨hlen, hwl⟩ := boolAndTrue h12
                      have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                        (f₁ := .const id₁ ls₁) (f₂ := .const id₁ ls₂) (fTy := instUnivTm (levelAt ls₁) cty)
                        (sp₁ := spa) (sp₂ := spb) (U := ty)
                        (fun ρ' _ => ⟨congrArg (T.constVal id₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                          rw [semTmClosed0 T (fun _ => 0) _ ρ' (instUnivClosed (levelAt ls₁) 0 cty (hM.constClosedTy id₁ cty hty))]
                          exact hM.constMem (fun _ => 0) id₁ ls₁ cty hty (natEqBoolTrue hlen)
                            (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)⟩) hlazy ρ hsat
                      have haE := appListUnappDTm a; rw [hua] at haE
                      have hbE := appListUnappDTm b; rw [hub] at hbE
                      rw [← haE, ← hbE]; exact hSp.1
              | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
            | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
      | false =>
        rw [hlazy] at h; dsimp only at h
        cases hwa : dWhnfFuelBound 3 env sig WallMask.li Γ fuel a ty with
        | none => rw [hwa] at h; exact Bool.noConfusion h
        | some aW =>
          cases hwb : dWhnfFuelBound 3 env sig WallMask.li Γ fuel b ty with
          | none => rw [hwa, hwb] at h; exact Bool.noConfusion h
          | some bW =>
            rw [hwa, hwb] at h; dsimp only at h
            have hEqA : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' → semTm T (fun _ => 0) ρ' a = semTm T (fun _ => 0) ρ' aW :=
              ih.whnfSound Γ a ty aW ha hwa
            have hEqB : ∀ ρ', SemCtxSat T (fun _ => 0) Γ ρ' → semTm T (fun _ => 0) ρ' b = semTm T (fun _ => 0) ρ' bW :=
              ih.whnfSound Γ b ty bW hb hwb
            cases heqW : dTmEqBool aW bW with
            | true =>
              rw [hEqA ρ hsat, hEqB ρ hsat, dTmEqBoolSound heqW]
            | false =>
              rw [heqW] at h; dsimp only at h
              cases hlam : (match aW, bW with | .lam _ _, _ => true | _, .lam _ _ => true | _, _ => false) with
              | true =>
                rw [hlam] at h; dsimp only at h
                cases hpi : dWhnfToPi (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                    (dWhnfFuelBound 3 env sig WallMask.li Γ fuel) ty with
                | none => rw [hpi] at h; exact Bool.noConfusion h
                | some dc =>
                  cases dc with
                  | mk dom cod =>
                    rw [hpi] at h; dsimp only at h
                    have hPiEq := dWhnfToPiSoundSem (hSortI Γ) (ih.whnfSound Γ) hpi
                    have haWApp : ∀ ρ', SemCtxSat T (fun _ => 0) (.bind dom :: Γ) ρ' →
                        semTm T (fun _ => 0) ρ' (.app (shift 1 0 aW) (.var 0)) ∈ semTm T (fun _ => 0) ρ' cod := by
                      intro ρ' hs'
                      cases ρ' with
                      | nil => exact hs'.elim
                      | cons x xs =>
                        change zApp (semTm T (fun _ => 0) (x :: xs) (shift 1 0 aW)) x ∈ _
                        rw [semTmShift1]
                        exact zApp_mem (hPiEq xs hs'.2 ▸ hEqA xs hs'.2 ▸ ha xs hs'.2) hs'.1
                    have hbWApp : ∀ ρ', SemCtxSat T (fun _ => 0) (.bind dom :: Γ) ρ' →
                        semTm T (fun _ => 0) ρ' (.app (shift 1 0 bW) (.var 0)) ∈ semTm T (fun _ => 0) ρ' cod := by
                      intro ρ' hs'
                      cases ρ' with
                      | nil => exact hs'.elim
                      | cons x xs =>
                        change zApp (semTm T (fun _ => 0) (x :: xs) (shift 1 0 bW)) x ∈ _
                        rw [semTmShift1]
                        exact zApp_mem (hPiEq xs hs'.2 ▸ hEqB xs hs'.2 ▸ hb xs hs'.2) hs'.1
                    have hBodyEq := ih.convSound (.bind dom :: Γ)
                      (.app (shift 1 0 aW) (.var 0)) (.app (shift 1 0 bW) (.var 0)) cod haWApp hbWApp h
                    have haWPi : semTm T (fun _ => 0) ρ aW ∈
                        zPi (semTm T (fun _ => 0) ρ dom) (fun x => semTm T (fun _ => 0) (x :: ρ) cod) :=
                      hPiEq ρ hsat ▸ hEqA ρ hsat ▸ ha ρ hsat
                    have hbWPi : semTm T (fun _ => 0) ρ bW ∈
                        zPi (semTm T (fun _ => 0) ρ dom) (fun x => semTm T (fun _ => 0) (x :: ρ) cod) :=
                      hPiEq ρ hsat ▸ hEqB ρ hsat ▸ hb ρ hsat
                    rw [hEqA ρ hsat, hEqB ρ hsat, ← zEta haWPi, ← zEta hbWPi]
                    apply zLam_congr
                    intro x hx
                    have h1 := hBodyEq (x :: ρ) ⟨hx, hsat⟩
                    change zApp (semTm T (fun _ => 0) (x :: ρ) (shift 1 0 aW)) x =
                           zApp (semTm T (fun _ => 0) (x :: ρ) (shift 1 0 bW)) x at h1
                    rw [semTmShift1, semTmShift1] at h1
                    exact h1
              | false =>
                rw [hlam] at h; dsimp only at h
                have hNeutral :
                    (match unappDTm aW, unappDTm bW with
                     | (.var k₁, sp₁), (.var k₂, sp₂) =>
                       match natEqBool k₁ k₂ with
                       | false => false
                       | true =>
                         match lookupTy Γ k₁ with
                         | none => false
                         | some hTy =>
                           dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                             (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                             (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                             (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                             (.var k₁) (.var k₁) hTy sp₁ sp₂ ty
                     | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
                       match natEqBool id₁ id₂ with
                       | false => false
                       | true =>
                         match sig.tyOf id₁ with
                         | none => false
                         | some cty =>
                           match natEqBool ls₁.length (sig.arity id₁) &&
                               wallLeBool (sig.wallOf id₁) WallMask.li &&
                               constInstLevelsOkBool 3 sig id₁ ls₁ &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                               (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                               (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                               (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                               (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) cty) sp₁ sp₂ ty
                     | (.ind t₁ ls₁, sp₁), (.ind t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length d.univParams &&
                               indInstLevelsOkBool 3 d ls₁ &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                               (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                               (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                               (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                               (.ind t₁ ls₁) (.ind t₁ ls₂) (indArity d ls₁) sp₁ sp₂ ty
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
                             match natEqBool ls₁.length d.univParams &&
                                 indInstLevelsOkBool 3 d ls₁ &&
                                 levelListEqDec ls₁ ls₂ with
                             | false => false
                             | true =>
                               dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                                 (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                                 (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                                 (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                                 (.ctor t₁ c₁ ls₁) (.ctor t₁ c₁ ls₂) (ctorType t₁ d c ls₁) sp₁ sp₂ ty
                     | (.recTm t₁ ls₁, sp₁), (.recTm t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length (recLevelArity d) &&
                               recInstLevelsOkBool 3 d ls₁ &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuelBound 3 env sig WallMask.li Γ fuel)
                               (dWhnfFuelBound 3 env sig WallMask.li Γ fuel)
                               (dCheckFuelBoundCore 3 env sig WallMask.li Γ fuel)
                               (dConvFuelBound 3 env sig WallMask.li Γ fuel)
                               (.recTm t₁ ls₁) (.recTm t₁ ls₂) (recType t₁ d ls₁) sp₁ sp₂ ty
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
                              have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                (f₁ := .var k₁) (f₂ := .var k₁) (fTy := hTy) (sp₁ := spa) (sp₂ := spb) (U := ty)
                                (fun ρ' hs' => ⟨rfl, semCtxSatLookupTy hs' hlu⟩) hneu ρ hsat
                              rw [← haE, ← hbE]; exact hSp.1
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
                                  wallLeBool (sig.wallOf id₁) WallMask.li &&
                                  constInstLevelsOkBool 3 sig id₁ ls₁ &&
                                  levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h123, hll⟩ := boolAndTrue hc
                                have ⟨h12, hok⟩ := boolAndTrue h123
                                have ⟨hlen, hwl⟩ := boolAndTrue h12
                                have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                  (f₁ := .const id₁ ls₁) (f₂ := .const id₁ ls₂) (fTy := instUnivTm (levelAt ls₁) cty)
                                  (sp₁ := spa) (sp₂ := spb) (U := ty)
                                  (fun ρ' _ => ⟨congrArg (T.constVal id₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (instUnivClosed (levelAt ls₁) 0 cty (hM.constClosedTy id₁ cty hty))]
                                    exact hM.constMem (fun _ => 0) id₁ ls₁ cty hty (natEqBoolTrue hlen)
                                      (wallLeLiEq hwl) (constInstLevelsOkBoolSound hok)⟩) hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp.1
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
                              cases hc : natEqBool ls₁.length d.univParams &&
                                  indInstLevelsOkBool 3 d ls₁ && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h12, hll⟩ := boolAndTrue hc
                                have ⟨hlen, hok⟩ := boolAndTrue h12
                                have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                  (f₁ := .ind t₁ ls₁) (f₂ := .ind t₁ ls₂) (fTy := indArity d ls₁)
                                  (sp₁ := spa) (sp₂ := spb) (U := ty)
                                  (fun ρ' _ => ⟨congrArg (T.indVal t₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (indArityClosed (hM.indWf t₁ d hd) ls₁)]
                                    exact hM.indMem (fun _ => 0) t₁ ls₁ d hd (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)⟩)
                                  hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp.1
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
                                cases hc : natEqBool ls₁.length d.univParams &&
                                    indInstLevelsOkBool 3 d ls₁ && levelListEqDec ls₁ ls₂ with
                                | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                                | true =>
                                  rw [hc] at hneu; dsimp only at hneu
                                  have ⟨h12, hll⟩ := boolAndTrue hc
                                  have ⟨hlen, hok⟩ := boolAndTrue h12
                                  have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                    (f₁ := .ctor t₁ c₁ ls₁) (f₂ := .ctor t₁ c₁ ls₂) (fTy := ctorType t₁ d c ls₁)
                                    (sp₁ := spa) (sp₂ := spb) (U := ty)
                                    (fun ρ' _ => ⟨congrArg (T.ctorVal t₁ c₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                      rw [semTmClosed0 T (fun _ => 0) _ ρ' (ctorTypeClosed (hM.indWf t₁ d hd) hgc ls₁)]
                                      exact hM.ctorMem (fun _ => 0) t₁ c₁ ls₁ d c hd hgc (natEqBoolTrue hlen) (indInstLevelsOkBoolSound hok)⟩)
                                    hneu ρ hsat
                                  rw [← haE, ← hbE]; exact hSp.1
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
                              cases hc : natEqBool ls₁.length (recLevelArity d) &&
                                  recInstLevelsOkBool 3 d ls₁ && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h12, hll⟩ := boolAndTrue hc
                                have ⟨hlen, hok⟩ := boolAndTrue h12
                                have hSp := dCheckConvSpineSoundSem (hSortI Γ) (ih.whnfSound Γ) (hCheckMemI Γ) (ih.convSound Γ)
                                  (f₁ := .recTm t₁ ls₁) (f₂ := .recTm t₁ ls₂) (fTy := recType t₁ d ls₁)
                                  (sp₁ := spa) (sp₂ := spb) (U := ty)
                                  (fun ρ' _ => ⟨congrArg (T.recVal t₁) (listMapLevelListEq (levelListEqDecSound hll)), by
                                    rw [semTmClosed0 T (fun _ => 0) _ ρ' (recTypeClosed (hM.indWf t₁ d hd) ls₁)]
                                    exact hM.recMem (fun _ => 0) t₁ ls₁ d hd (natEqBoolTrue hlen) (recInstLevelsOkBoolSound hok)⟩)
                                  hneu ρ hsat
                                rw [← haE, ← hbE]; exact hSp.1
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
                    cases hs1 : dSortOfFuelBound 3 env sig WallMask.li Γ fuel A₁ with
                    | none => rw [hs1] at h; exact Bool.noConfusion h
                    | some l₁ =>
                      cases hs2 : dSortOfFuelBound 3 env sig WallMask.li Γ fuel A₂ with
                      | none => rw [hs1, hs2] at h; exact Bool.noConfusion h
                      | some l₁' =>
                        rw [hs1, hs2] at h; dsimp only at h
                        cases hAchk : levelEqDec l₁ l₁' && dConvFuelBound 3 env sig WallMask.li Γ fuel A₁ A₂ (.sort l₁) with
                        | false => rw [hAchk] at h; exact Bool.noConfusion h
                        | true =>
                          rw [hAchk] at h; dsimp only at h
                          have ⟨hlA, hcvA⟩ := boolAndTrue hAchk
                          have hLvlA := levelEqDecSound hlA (fun _ => 0)
                          have hEqDom := ih.convSound Γ A₁ A₂ (.sort l₁) (hSortI Γ A₁ l₁ hs1)
                            (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' A₂ ∈ zU (evalLevel (fun _ => 0) l₁); rw [hLvlA]; exact hSortI Γ A₂ l₁' hs2 ρ' hs')
                            hcvA ρ hsat
                          cases hsB1 : dSortOfFuelBound 3 env sig WallMask.li (.bind A₁ :: Γ) fuel B₁ with
                          | none => rw [hsB1] at h; exact Bool.noConfusion h
                          | some l₂ =>
                            cases hsB2 : dSortOfFuelBound 3 env sig WallMask.li (.bind A₁ :: Γ) fuel B₂ with
                            | none => rw [hsB1, hsB2] at h; exact Bool.noConfusion h
                            | some l₂' =>
                              rw [hsB1, hsB2] at h; dsimp only at h
                              have ⟨hB12, _⟩ := boolAndTrue h
                              have ⟨hlB, hcvB⟩ := boolAndTrue hB12
                              have hLvlB := levelEqDecSound hlB (fun _ => 0)
                              have hEqCod := ih.convSound (.bind A₁ :: Γ) B₁ B₂ (.sort l₂)
                                (hSortI (.bind A₁ :: Γ) B₁ l₂ hsB1)
                                (fun ρ' hs' => by change semTm T (fun _ => 0) ρ' B₂ ∈ zU (evalLevel (fun _ => 0) l₂); rw [hLvlB]; exact hSortI (.bind A₁ :: Γ) B₂ l₂' hsB2 ρ' hs')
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

private theorem semCheckBoundAtAll {T : SemTables} {env : DescIndEnv} {sig : DSig}
    (hM : SemModelOk T env sig) : ∀ fuel, SemCheckBoundAt T env sig fuel
  | 0 => semCheckBoundAtZero
  | fuel + 1 => semCheckBoundAtStep hM (semCheckBoundAtAll hM fuel)

/-- Direct semantic soundness of `dCheckFuelBound 3` into `fullTables`. -/
theorem dCheckFuelBoundSemSound {env : DescIndEnv} {sig : DSig}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    {fuel : Nat} {t ty : DTm}
    (h : dCheckFuelBound 3 env sig WallMask.li [] fuel t ty = true) :
    SemTyped env (fullTables env sig hSig) (fun _ => 0) [] t
      (semTm (fullTables env sig hSig) (fun _ => 0) [] ty) :=
  (semCheckBoundAtAll (fullTablesModelOk hEnv hSig) fuel).checkSound [] t ty (boolAndTrue h).1 [] trivial

/-- **Theorem 2a (`xingCheckerBoundConsistent`)**: Consistency of the universe-bounded fuel checker
    `dCheckFuelBound 3` under `PureLiEnvWf 3` and `PureLiSigWf 3`:
    for all `fuel` and all terms `t`, `dCheckFuelBound 3 env sig WallMask.li [] fuel t (.ind emptyTag []) = false`. -/
theorem xingCheckerBoundConsistent {env : DescIndEnv} {sig : DSig} {emptyTag : Nat}
    (hEnv : PureLiEnvWf 3 env sig) (hSig : PureLiSigWf 3 env sig)
    (hFalse : env emptyTag = some descFalse) :
    ∀ fuel t, dCheckFuelBound 3 env sig WallMask.li [] fuel t (.ind emptyTag []) = false := by
  intro fuel t
  cases h : dCheckFuelBound 3 env sig WallMask.li [] fuel t (.ind emptyTag []) with
  | false => rfl
  | true =>
    exfalso
    have hMem := semTypedMem (dCheckFuelBoundSemSound hEnv hSig h)
    rw [semTmDescFalseEmpty hEnv hSig hFalse] at hMem
    exact zNotMemEmpty _ hMem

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

/-! ## 8. Concrete Non-Vacuity Witnesses (`concreteEnv`, `concreteSig`, `Eq.symm`, `Eq.subst`, `Hidden`) -/

/-- Concrete pure-`WallMask.li` descriptive inductive environment containing `descFalse` (`tagFalse = 0`),
    indexed `descEq` (`tagEq = 2`), recursive `descNat` (`tagNat = 4`), subsingleton `descAnd`
    (`tagAnd = 5`), and impredicative `Prop` `descExists` (`tagExists = 9`, `largeElim = false`). -/
def concreteEnv : DescIndEnv
  | 0 => some descFalse
  | 2 => some descEq
  | 4 => some descNat
  | 5 => some descAnd
  | 9 => some descExists
  | _ => none

/-- Concrete pure-`WallMask.li` global signature containing two checked opaque (`isHidden = true`)
    definitions:
    - `id = 0`: `hiddenId : Prop → Prop := λ (A : Prop), A`
    - `id = 1`: `hiddenEqSymm : Eq.symm` at `Type 0` (`Sort 1`), exercising indexed `descEq`
      and recursor elimination inside a checked hidden pure-wall definition. -/
def concreteSig : DSig where
  arity := fun _ => 0
  tyOf := fun id => match id with
    | 0 => some (.pi (.sort .zero) (.sort .zero))
    | 1 => some (eqSymmTy (.succ .zero))
    | _ => none
  defOf := fun id => match id with
    | 0 => some (.lam (.sort .zero) (.var 0))
    | 1 => some (eqSymmTm (.succ .zero))
    | _ => none
  isHidden := fun _ => true
  wallOf := fun _ => WallMask.li

private theorem indInstLevelsOkEq {val : Nat → Nat} {u : XingLevel}
    (hu : evalLevel val (.succ u) ≤ 3) : IndInstLevelsOk val 3 descEq [u] := by
  have hu0 : evalLevel val u ≤ 3 := Nat.le_trans (Nat.le_succ _) hu
  unfold IndInstLevelsOk
  refine And.intro ?_ (And.intro (Nat.zero_le 3) (And.intro ?_ (And.intro ?_ ?_)))
  · intro l hm; cases hm with | head => exact hu0 | tail _ h => cases h
  · exact ⟨hu, hu0, trivial⟩
  · exact ⟨hu0, trivial⟩
  · intro c hc f hf
    cases hc with
    | head => cases hf
    | tail _ h => cases h

private theorem recInstLevelsOkEq {val : Nat → Nat} {v u : XingLevel}
    (hv : evalLevel val v ≤ 3) (hu : evalLevel val (.succ u) ≤ 3) :
    RecInstLevelsOk val 3 descEq [v, u] :=
  ⟨indInstLevelsOkEq hu, hv⟩

private theorem dValEqAppTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {u : XingLevel} {A a b : DTm}
    (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 3)
    (hA : DHasTypeVal val 3 env sig w Γ A (.sort u))
    (ha : DHasTypeVal val 3 env sig w Γ a A)
    (hb : DHasTypeVal val 3 env sig w Γ b A) :
    DHasTypeVal val 3 env sig w Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
  have h1 := DHasTypeVal.app (.ind tagEq [u] descEq hEq rfl (indInstLevelsOkEq hu)) hA
  change DHasTypeVal val 3 env sig w Γ (.app (.ind tagEq [u]) A)
    (.pi A (.pi (shift 1 0 A) (.sort .zero))) at h1
  have h2 := DHasTypeVal.app h1 ha
  change DHasTypeVal val 3 env sig w Γ (appList (.ind tagEq [u]) [A, a])
    (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
  rw [substShift 0 a A] at h2
  exact .app h2 hb

private theorem dValEqReflTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {u : XingLevel} {A a : DTm}
    (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 3)
    (hA : DHasTypeVal val 3 env sig w Γ A (.sort u))
    (ha : DHasTypeVal val 3 env sig w Γ a A) :
    DHasTypeVal val 3 env sig w Γ
      (appList (.ctor tagEq 0 [u]) [A, a])
      (appList (.ind tagEq [u]) [A, a, a]) := by
  have h1 := DHasTypeVal.app
    (.ctor tagEq 0 [u] descEq { fields := [], retIndices := [.var 0] } hEq rfl rfl (indInstLevelsOkEq hu)) hA
  change DHasTypeVal val 3 env sig w Γ (.app (.ctor tagEq 0 [u]) A)
    (.pi A (appList (.ind tagEq [u]) [shift 1 0 A, .var 0, .var 0])) at h1
  have h2 := DHasTypeVal.app h1 ha
  change DHasTypeVal val 3 env sig w Γ (appList (.ctor tagEq 0 [u]) [A, a])
    (appList (.ind tagEq [u]) [substAt 0 a (shift 1 0 A), a, a]) at h2
  rw [substShift 0 a A] at h2
  exact h2

private theorem dValEqSymmTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig}
    {u : XingLevel} (hEq : env tagEq = some descEq) (hu : evalLevel val (.succ u) ≤ 3) :
    DHasTypeVal val 3 env sig WallMask.li [] (eqSymmTm u) (eqSymmTy u) := by
  unfold eqSymmTm eqSymmTy
  refine .lam (.sort u hu) (.lam (.var rfl) (.lam (.var rfl) (.lam (l := .zero) ?_ ?_)))
  · exact dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
  · let Γ₄ : List DCtxEntry :=
      [.bind (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]),
       .bind (.var 1), .bind (.var 0), .bind (.sort u)]
    let m : DTm := .lam (.var 3)
      (.lam (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0])
        (appList (.ind tagEq [u]) [.var 5, .var 1, .var 4]))
    let refl : DTm := appList (.ctor tagEq 0 [u]) [.var 3, .var 2]
    have hA : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 3) (.sort u) := .var rfl
    have ha : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 2) (.var 3) := .var rfl
    have hb : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 1) (.var 3) := .var rfl
    have hh : DHasTypeVal val 3 env sig WallMask.li Γ₄ (.var 0)
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 1]) := .var rfl
    have hE : DHasTypeVal val 3 env sig WallMask.li (.bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasTypeVal val 3 env sig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) :: .bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 5, .var 1, .var 4]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hm : DHasTypeVal val 3 env sig WallMask.li Γ₄ m
        (.pi (.var 3) (.pi (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero))) :=
      .lam hA (.lam hE hR)
    have hRefl : DHasTypeVal val 3 env sig WallMask.li Γ₄ refl
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) :=
      dValEqReflTyped hEq hu hA ha
    have hBetaRefl : DEqTmVal val 3 env sig WallMask.li Γ₄
        (appList m [.var 2, refl]) (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) (.sort .zero) :=
      .trans (.appCong (.beta hA (.lam hE hR) ha) (.refl hRefl))
        (.beta (dValEqAppTyped hEq hu hA ha ha)
          (dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)) hRefl)
    have hMin0 : DHasTypeVal val 3 env sig WallMask.li Γ₄ refl (appList m [.var 2, refl]) :=
      .conv hRefl (.app (.app hm ha) hRefl) (.symm hBetaRefl)
    have hRec : DHasTypeVal val 3 env sig WallMask.li Γ₄
        (.recTm tagEq [.zero, u]) (recType tagEq descEq [.zero, u]) :=
      .recTm tagEq [.zero, u] descEq hEq rfl (recInstLevelsOkEq (Nat.zero_le 3) hu)
    have hRecApp : DHasTypeVal val 3 env sig WallMask.li Γ₄
        (appList (.recTm tagEq [.zero, u]) [.var 3, .var 2, m, refl, .var 1, .var 0])
        (appList m [.var 1, .var 0]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTmVal val 3 env sig WallMask.li Γ₄
        (appList m [.var 1, .var 0]) (appList (.ind tagEq [u]) [.var 3, .var 1, .var 2]) (.sort .zero) :=
      .trans (.appCong (.beta hA (.lam hE hR) hb) (.refl hh))
        (.beta (dValEqAppTyped hEq hu hA ha hb)
          (dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)) hh)
    exact .conv hRecApp (dValEqAppTyped hEq hu hA hb ha) hBetaRes

private theorem dValEqSubstTyped {val : Nat → Nat} {env : DescIndEnv} {sig : DSig}
    {u v : XingLevel} (hEq : env tagEq = some descEq)
    (hu : evalLevel val (.succ u) ≤ 3) (hv : evalLevel val (.succ v) ≤ 3) :
    DHasTypeVal val 3 env sig WallMask.li [] (eqSubstTm u v) (eqSubstTy u v) := by
  have hu0 : evalLevel val u ≤ 3 := Nat.le_trans (Nat.le_succ _) hu
  have hv0 : evalLevel val v ≤ 3 := Nat.le_trans (Nat.le_succ _) hv
  unfold eqSubstTm eqSubstTy
  refine .lam (.sort u hu) (.lam (.pi (.var rfl) (.sort v hv) hu0 hv) (.lam (.var rfl) (.lam (.var rfl)
    (.lam (l := .zero) ?_ (.lam (l := v) ?_ ?_)))))
  · exact dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
  · exact .app (A := .var 4) (B := .sort v) (.var rfl) (.var rfl)
  · let Γ₆ : List DCtxEntry :=
      [.bind (.app (.var 3) (.var 2)),
       .bind (appList (.ind tagEq [u]) [.var 3, .var 1, .var 0]),
       .bind (.var 2), .bind (.var 1),
       .bind (.pi (.var 0) (.sort v)), .bind (.sort u)]
    let m : DTm := .lam (.var 5)
      (.lam (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.app (.var 6) (.var 1)))
    have hA : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 5) (.sort u) := .var rfl
    have hP : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 4) (.pi (.var 5) (.sort v)) := .var rfl
    have ha : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 3) (.var 5) := .var rfl
    have hb : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 2) (.var 5) := .var rfl
    have hh : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 1)
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 2]) := .var rfl
    have hpa : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 0) (.app (.var 4) (.var 3)) := .var rfl
    have hE : DHasTypeVal val 3 env sig WallMask.li (.bind (.var 5) :: Γ₆)
        (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort .zero) :=
      dValEqAppTyped hEq hu (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasTypeVal val 3 env sig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) :: .bind (.var 5) :: Γ₆)
        (.app (.var 6) (.var 1)) (.sort v) :=
      .app (A := .var 7) (B := .sort v) (.var rfl) (.var rfl)
    have hm : DHasTypeVal val 3 env sig WallMask.li Γ₆ m
        (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort v))) :=
      .lam hA (.lam hE hR)
    have hReflA : DHasTypeVal val 3 env sig WallMask.li Γ₆
        (appList (.ctor tagEq 0 [u]) [.var 5, .var 3])
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 3]) :=
      dValEqReflTyped hEq hu hA ha
    have hBetaMin : DEqTmVal val 3 env sig WallMask.li Γ₆
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]])
        (.app (.var 4) (.var 3)) (.sort v) :=
      .trans (.appCong (.beta hA (.lam hE hR) ha) (.refl hReflA))
        (.beta (dValEqAppTyped hEq hu hA ha ha)
          (.app (A := .var 6) (B := .sort v) (.var rfl) (.var rfl)) hReflA)
    have hMin0 : DHasTypeVal val 3 env sig WallMask.li Γ₆ (.var 0)
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]]) :=
      .conv hpa (.app (.app hm ha) hReflA) (.symm hBetaMin)
    have hRec : DHasTypeVal val 3 env sig WallMask.li Γ₆
        (.recTm tagEq [v, u]) (recType tagEq descEq [v, u]) :=
      .recTm tagEq [v, u] descEq hEq rfl (recInstLevelsOkEq hv0 hu)
    have hRecApp : DHasTypeVal val 3 env sig WallMask.li Γ₆
        (appList (.recTm tagEq [v, u]) [.var 5, .var 3, m, .var 0, .var 2, .var 1])
        (appList m [.var 2, .var 1]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTmVal val 3 env sig WallMask.li Γ₆
        (appList m [.var 2, .var 1]) (.app (.var 4) (.var 2)) (.sort v) :=
      .trans (.appCong (.beta hA (.lam hE hR) hb) (.refl hh))
        (.beta (dValEqAppTyped hEq hu hA ha hb)
          (.app (A := .var 6) (B := .sort v) (.var rfl) (.var rfl)) hh)
    exact .conv hRecApp (.app hP hb) hBetaRes

private theorem concreteEnvWf : DescEnvWf concreteEnv := by
  intro tag d h
  match tag with
  | 0 => cases h; exact descFalseWf
  | 2 => cases h; exact descEqWf
  | 4 => cases h; exact descNatWf
  | 5 => cases h; exact descAndWf
  | 9 => cases h; exact descExistsWf
  | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases h

private theorem concreteEnvWallLi : DescEnvWallLi concreteEnv concreteSig := by
  intro tag d h
  match tag with
  | 0 => cases h; exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
  | 2 =>
    cases h
    exact ⟨⟨rfl, rfl, trivial⟩, ⟨rfl, trivial⟩, fun c hc => by
      cases hc with
      | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
      | tail _ h => cases h⟩
  | 4 =>
    cases h
    exact ⟨trivial, trivial, fun c hc => by
      cases hc with
      | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
      | tail _ hc =>
        cases hc with
        | head =>
          refine ⟨fun f hf => ?_, rfl⟩
          cases hf with | head => exact ⟨trivial, rfl⟩ | tail _ h => cases h
        | tail _ h => cases h⟩
  | 5 =>
    cases h
    exact ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => by
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf with | head => rfl | tail _ h => cases h
      | tail _ h => cases h⟩
  | 9 =>
    cases h
    exact ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => by
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf with | head => rfl | tail _ h => cases h
      | tail _ h => cases h⟩
  | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases h

private theorem concreteEqAppTypedD {Γ : List DCtxEntry} {u : XingLevel} {A a b : DTm}
    (hA : DHasType concreteEnv concreteSig WallMask.li Γ A (.sort u))
    (ha : DHasType concreteEnv concreteSig WallMask.li Γ a A)
    (hb : DHasType concreteEnv concreteSig WallMask.li Γ b A) :
    DHasType concreteEnv concreteSig WallMask.li Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
  have h1 := DHasType.app (.ind tagEq [u] descEq rfl rfl) hA
  change DHasType concreteEnv concreteSig WallMask.li Γ (.app (.ind tagEq [u]) A)
    (.pi A (.pi (shift 1 0 A) (.sort .zero))) at h1
  have h2 := DHasType.app h1 ha
  change DHasType concreteEnv concreteSig WallMask.li Γ (appList (.ind tagEq [u]) [A, a])
    (.pi (substAt 0 a (shift 1 0 A)) (.sort .zero)) at h2
  rw [substShift 0 a A] at h2
  exact .app h2 hb

private theorem concreteEqReflTypedD {Γ : List DCtxEntry} {u : XingLevel} {A a : DTm}
    (hA : DHasType concreteEnv concreteSig WallMask.li Γ A (.sort u))
    (ha : DHasType concreteEnv concreteSig WallMask.li Γ a A) :
    DHasType concreteEnv concreteSig WallMask.li Γ
      (appList (.ctor tagEq 0 [u]) [A, a])
      (appList (.ind tagEq [u]) [A, a, a]) := by
  have h1 := DHasType.app (.ctor tagEq 0 [u] descEq { fields := [], retIndices := [.var 0] } rfl rfl rfl) hA
  change DHasType concreteEnv concreteSig WallMask.li Γ (.app (.ctor tagEq 0 [u]) A)
    (.pi A (appList (.ind tagEq [u]) [shift 1 0 A, .var 0, .var 0])) at h1
  have h2 := DHasType.app h1 ha
  change DHasType concreteEnv concreteSig WallMask.li Γ (appList (.ctor tagEq 0 [u]) [A, a])
    (appList (.ind tagEq [u]) [substAt 0 a (shift 1 0 A), a, a]) at h2
  rw [substShift 0 a A] at h2
  exact h2

private theorem concreteEnvTypesWf : DescEnvTypesWf concreteEnv concreteSig where
  arityTyped := fun tag d lvls hd hlen => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases lvls with | nil => exact ⟨_, .sort .zero⟩ | cons _ _ => cases hlen
    | 2 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil => exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi (.var rfl) (.sort .zero)))⟩
    | 4 =>
      cases Option.some.inj hd
      cases lvls with | nil => exact ⟨_, .sort (.succ .zero)⟩ | cons _ _ => cases hlen
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))⟩
      | cons _ _ => cases hlen
    | 9 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil => exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.sort .zero))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  ctorTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 2 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            exact ⟨_, .pi (.sort u) (.pi (.var rfl) (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)))⟩
    | 4 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        cases ci with
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .ind tagNat [] descNat rfl rfl⟩
        | succ ci' =>
          cases ci' with
          | zero =>
            cases Option.some.inj hgc
            exact ⟨_, .pi (.ind tagNat [] descNat rfl rfl) (.ind tagNat [] descNat rfl rfl)⟩
          | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        cases ci with
        | succ _ => cases hgc
        | zero =>
          cases Option.some.inj hgc
          exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero) (.pi (.var rfl) (.pi (.var rfl)
            (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero)) (.pi (.var rfl)
              (.pi (.app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl))
                (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)))))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  recTyped := fun tag d recLvls hd hlen => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.pi (.ind tagFalse [] descFalse rfl rfl) (.sort v))
            (.pi (.ind tagFalse [] descFalse rfl rfl)
              (.app (A := .ind tagFalse []) (B := .sort v) (.var rfl) (.var rfl)))⟩
    | 2 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r1 =>
        cases r1 with
        | nil => cases hlen
        | cons u r2 =>
          cases r2 with
          | cons _ _ => cases hlen
          | nil =>
            let ΓRet : List DCtxEntry :=
              [.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]),
               .bind (.var 3),
               .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
               .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
               .bind (.var 0),
               .bind (.sort u)]
            have hRet : DHasType concreteEnv concreteSig WallMask.li ΓRet
                (appList (.var 3) [.var 1, .var 0]) (.sort v) := by
              have hm : DHasType concreteEnv concreteSig WallMask.li ΓRet (.var 3)
                  (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 5, .var 0]) (.sort v))) := .var rfl
              exact .app (.app hm (.var rfl)) (.var rfl)
            let ΓMin : List DCtxEntry :=
              [.bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
               .bind (.var 0),
               .bind (.sort u)]
            have hMin : DHasType concreteEnv concreteSig WallMask.li ΓMin
                (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]) (.sort v) := by
              have hm : DHasType concreteEnv concreteSig WallMask.li ΓMin (.var 0)
                  (.pi (.var 2) (.pi (appList (.ind tagEq [u]) [.var 3, .var 2, .var 0]) (.sort v))) := .var rfl
              exact .app (.app hm (.var rfl)) (concreteEqReflTypedD (.var rfl) (.var rfl))
            have hMaj : DHasType concreteEnv concreteSig WallMask.li
                [.bind (.var 3),
                 .bind (appList (.var 0) [.var 1, appList (.ctor tagEq 0 [u]) [.var 2, .var 1]]),
                 .bind (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v))),
                 .bind (.var 0),
                 .bind (.sort u)]
                (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
              concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)
            have hMot : DHasType concreteEnv concreteSig WallMask.li
                [.bind (.var 0), .bind (.sort u)]
                (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort v)))
                (.sort (.imax u (.imax .zero (.succ v)))) :=
              .pi (.var rfl) (.pi (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)) (.sort v))
            exact ⟨_, .pi (.sort u) (.pi (.var rfl) (.pi hMot (.pi hMin (.pi (.var rfl) (.pi hMaj hRet)))))⟩
    | 4 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.pi (.ind tagNat [] descNat rfl rfl) (.sort v))
            (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.ctor tagNat 0 [] descNat _ rfl rfl rfl))
              (.pi (.pi (.ind tagNat [] descNat rfl rfl)
                (.pi (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl))
                  (.app (A := .ind tagNat []) (B := .sort v) (.var rfl)
                    (.app (.ctor tagNat 1 [] descNat _ rfl rfl rfl) (.var rfl)))))
                (.pi (.ind tagNat [] descNat rfl rfl)
                  (.app (A := .ind tagNat []) (B := .sort v) (.var rfl) (.var rfl)))))⟩
    | 5 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.sort .zero) (.pi (.sort .zero)
            (.pi (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl)) (.sort v))
              (.pi (.pi (.var rfl) (.pi (.var rfl)
                (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl)
                  (.app (.app (.app (.app (.ctor tagAnd 0 [] descAnd _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
                (.pi (.app (.app (.ind tagAnd [] descAnd rfl rfl) (.var rfl)) (.var rfl))
                  (.app (A := appList (.ind tagAnd []) [.var 4, .var 3]) (B := .sort v) (.var rfl) (.var rfl))))))⟩
    | 9 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, .pi (.sort u) (.pi (.pi (.var rfl) (.sort .zero))
            (.pi (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl)) (.sort .zero))
              (.pi (.pi (.var rfl) (.pi (.app (A := .var 3) (B := .sort .zero) (.var rfl) (.var rfl))
                (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl)
                  (.app (.app (.app (.app (.ctor tagExists 0 [u] descExists _ rfl rfl rfl) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)))))
                (.pi (.app (.app (.ind tagExists [u] descExists rfl rfl) (.var rfl)) (.var rfl))
                  (.app (A := appList (.ind tagExists [u]) [.var 4, .var 3]) (B := .sort .zero) (.var rfl) (.var rfl))))))⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  fieldsTyped := fun tag ci d c lvls hd hgc hlen => by
    match tag with
    | 0 => cases Option.some.inj hd; cases ci <;> cases hgc
    | 2 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero => cases Option.some.inj hgc; trivial
    | 4 =>
      cases Option.some.inj hd
      cases ci with
      | zero => cases Option.some.inj hgc; trivial
      | succ ci' =>
        cases ci' with
        | zero => cases Option.some.inj hgc; exact ⟨trivial, trivial⟩
        | succ _ => cases hgc
    | 5 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | cons _ _ => cases hlen
        | nil => exact ⟨.var rfl, .var rfl, trivial⟩
    | 9 =>
      cases Option.some.inj hd
      cases ci with
      | succ _ => cases hgc
      | zero =>
        cases Option.some.inj hgc
        cases lvls with
        | nil => cases hlen
        | cons u rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            exact ⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd

/-- Unconditional proof that `concreteEnv` satisfies `PureLiEnvWf 3 concreteEnv concreteSig`. -/
theorem concretePureLiEnvWf : PureLiEnvWf 3 concreteEnv concreteSig where
  envWf := concreteEnvWf
  envTypesWf := concreteEnvTypesWf
  envWallLi := concreteEnvWallLi
  noRecRef := fun tag d hd => by
    match tag with
    | 0 | 2 | 4 | 5 | 9 => cases Option.some.inj hd; rfl
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  indConstDeps := fun tag d hd cid hm => by
    match tag with
    | 0 | 2 | 4 | 5 | 9 => cases Option.some.inj hd; exact Bool.noConfusion hm
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  indTypedVal := fun tag d hd val hok => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
    | 2 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 3 := hok.2.1.1
      refine ⟨⟨.sort (.param 0) h0, .var rfl, trivial⟩, ⟨.var rfl, trivial⟩, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, .var rfl, trivial⟩
      | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      refine ⟨trivial, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨trivial, trivial⟩
      | tail _ hc =>
        cases hc with
        | head => exact ⟨⟨trivial, trivial, trivial⟩, trivial⟩
        | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      have h13 : evalLevel val (.succ .zero) ≤ 3 := show 1 ≤ 3 by omega
      refine ⟨⟨.sort .zero h13, .sort .zero h13, trivial⟩, trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .var rfl, trivial⟩, trivial⟩
      | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      have h0 : evalLevel val (.succ (.param 0)) ≤ 3 := hok.2.1.1
      have h0' : evalLevel val (.param 0) ≤ 3 := Nat.le_trans (Nat.le_succ _) h0
      have h13 : evalLevel val (.succ .zero) ≤ 3 := show 1 ≤ 3 by omega
      refine ⟨⟨.sort (.param 0) h0, .pi (.var rfl) (.sort .zero h13) h0' h13, trivial⟩,
        trivial, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨⟨.var rfl, .app (A := .var 2) (B := .sort .zero) (.var rfl) (.var rfl), trivial⟩, trivial⟩
      | tail _ h => cases h
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd

private theorem concreteSigWf : DescSigWf concreteEnv concreteSig where
  closedTy := fun id ty h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  closedDef := fun id body h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  univTy := fun id ty h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  univDef := fun id body h => by
    cases id with
    | zero => cases Option.some.inj h; rfl
    | succ id' => cases id' with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  wallBound := fun id body h => by
    cases id with
    | zero => cases Option.some.inj h; exact wallLeRefl _
    | succ id' => cases id' with | zero => cases Option.some.inj h; exact wallLeRefl _ | succ _ => cases h
  declOrdered := ⟨fun id => id, fun id t ht c hc => by
    cases ht with
    | inl h =>
      cases id with
      | zero => cases Option.some.inj h; exact Bool.noConfusion hc
      | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h
    | inr h =>
      cases id with
      | zero => cases Option.some.inj h; exact Bool.noConfusion hc
      | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h⟩
  noAxiomLi := fun id ty hty hdef => by
    cases id with
    | zero => cases hdef
    | succ id' => cases id' with | zero => cases hdef | succ _ => cases hty
  fieldsConstSafe := fun _ _ _ _ _ =>
    ⟨(fun _ hu => by cases hu), (fun _ _ _ hu => by cases hu)⟩

private theorem concreteSigDefsWf : DescSigDefsWf concreteEnv concreteSig where
  tyTyped := fun id ty h => by
    cases id with
    | zero => cases Option.some.inj h; exact ⟨_, .pi (.sort .zero) (.sort .zero)⟩
    | succ id' =>
      cases id' with
      | zero =>
        cases Option.some.inj h
        exact ⟨_, .pi (.sort (.succ .zero)) (.pi (.var rfl) (.pi (.var rfl)
          (.pi (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl))
            (concreteEqAppTypedD (.var rfl) (.var rfl) (.var rfl)))))⟩
      | succ _ => cases h
  defTyped := fun id ty body hty hdef => by
    cases id with
    | zero =>
      cases Option.some.inj hty; cases Option.some.inj hdef
      exact .lam (.sort .zero) (.var rfl)
    | succ id' =>
      cases id' with
      | zero =>
        cases Option.some.inj hty; cases Option.some.inj hdef
        exact dHasTypeValToDHasType (dValEqSymmTyped (val := fun _ => 0) (u := .succ .zero) rfl (show 2 ≤ 3 by omega))
      | succ _ => cases hty

/-- Unconditional proof that `concreteSig` satisfies `PureLiSigWf 3 concreteEnv concreteSig`. -/
theorem concretePureLiSigWf : PureLiSigWf 3 concreteEnv concreteSig where
  sigWf := concreteSigWf
  sigDefsWf := concreteSigDefsWf
  wallLi := fun _ => rfl
  declTyped := ⟨fun id => id,
    (fun id t ht c hc => by
      cases ht with
      | inl h =>
        cases id with
        | zero => cases Option.some.inj h; exact Bool.noConfusion hc
        | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h
      | inr h =>
        cases id with
        | zero => cases Option.some.inj h; exact Bool.noConfusion hc
        | succ id' => cases id' with | zero => cases Option.some.inj h; exact Bool.noConfusion hc | succ _ => cases h),
    (fun tag id ty body hDeps hty hdef val _ _ _ => by
      cases id with
      | zero =>
        cases Option.some.inj hty; cases Option.some.inj hdef
        exact .lam (.sort .zero (show 1 ≤ 3 by omega)) (.var rfl)
      | succ id' =>
        cases id' with
        | zero =>
          cases Option.some.inj hty; cases Option.some.inj hdef
          cases hDeps with
          | mk _ htyI _ _ _ =>
            have hLt : tmIndsLt tag (eqSymmTy (.succ .zero)) = true := htyI _ rfl
            simp only [eqSymmTy, appList, tmIndsLt, Bool.true_and, Bool.and_true, Bool.and_self] at hLt
            have h2Lt : 2 < tag := natBltTrueLt hLt
            have hEqBelow : envBelow tag concreteEnv tagEq = some descEq := by
              unfold envBelow tagEq; rw [if_pos h2Lt]; rfl
            exact dValEqSymmTyped hEqBelow (show 2 ≤ 3 by omega)
        | succ _ => cases hty)⟩

private theorem levelsLeValSing13 {val : Nat → Nat} :
    levelsLeVal val 3 [.succ .zero] := fun _ hl => by
  cases hl with | head => exact show 1 ≤ 3 by omega | tail _ h => cases h

private theorem levelsLeValPair013 {val : Nat → Nat} :
    levelsLeVal val 3 [.zero, .succ .zero] := fun _ hl => by
  cases hl with
  | head => exact Nat.zero_le 3
  | tail _ hl => cases hl with | head => exact show 1 ≤ 3 by omega | tail _ h => cases h

/-- Unconditional proof that `(concreteEnv, concreteSig)` satisfies `SmallEnvSig1`. -/
theorem concreteSmallEnvSig1 : SmallEnvSig1 concreteEnv concreteSig where
  indInst := fun tag d lvls hd hlen hlvls => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl, fun _ hc => nomatch hc⟩
        unfold IndInstLevelsOk
        exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 3) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
    | 2 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hlvls).1
          have huLe : evalLevel (fun _ => 0) (.succ u) ≤ 3 :=
            Nat.le_trans (Nat.succ_le_succ (natBleTrue hu1)) (by omega)
          refine ⟨indInstLevelsOkEq huLe, ?_, fun c hc => ?_⟩
          · change (natBle (evalLevelZero u) 1 && true) = true
            rw [hu1]; rfl
          · cases hc with
            | head =>
              refine ⟨?_, (fun t ht => by cases ht with | head => rfl | tail _ h => cases h), (fun _ _ hf => nomatch hf)⟩
              change tyLvlsLe2 (.pi (.sort u) (.pi (.var 0) (appList (.ind 2 [u]) [.var 1, .var 0, .var 0]))) = true
              dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
              rw [hu1]; rfl
            | tail _ h => cases h
    | 4 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl, fun c hc => ?_⟩
        · unfold IndInstLevelsOk
          refine And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 3 by omega) (And.intro trivial (And.intro trivial ?_)))
          intro c hc f hf
          cases hc with
          | head => cases hf
          | tail _ hc =>
            cases hc with
            | head => cases hf with | head => exact trivial | tail _ h => cases h
            | tail _ h => cases h
        · cases hc with
          | head => exact ⟨rfl, (fun _ ht => nomatch ht), (fun _ _ hf => nomatch hf)⟩
          | tail _ hc =>
            cases hc with
            | head =>
              refine ⟨rfl, (fun _ ht => nomatch ht), fun bs ri hf => ?_⟩
              cases hf with
              | head => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
              | tail _ h => cases h
            | tail _ h => cases h
    | 5 =>
      cases Option.some.inj hd
      cases lvls with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨?_, rfl, fun c hc => ?_⟩
        · unfold IndInstLevelsOk
          refine And.intro (fun _ h => nomatch h)
            (And.intro (Nat.zero_le 3) (And.intro ⟨show 1 ≤ 3 by omega, show 1 ≤ 3 by omega, trivial⟩ (And.intro trivial ?_)))
          intro c hc f hf
          cases hc with
          | head => cases hf with | head => exact Nat.zero_le 3 | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
          | tail _ h => cases h
        · cases hc with
          | head =>
            refine ⟨rfl, (fun _ ht => nomatch ht), fun _ _ hf => ?_⟩
            cases hf with | tail _ hf => cases hf with | tail _ h => cases h
          | tail _ h => cases h
    | 9 =>
      cases Option.some.inj hd
      cases lvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hlvls).1
          have huLe1 : evalLevel (fun _ => 0) u ≤ 1 := natBleTrue hu1
          have huSucc : evalLevel (fun _ => 0) (.succ u) ≤ 3 := Nat.le_trans (Nat.succ_le_succ huLe1) (by omega)
          have hImax : evalLevel (fun p => evalLevel (fun _ => 0) (levelAt [u] p)) (.imax (.param 0) (.succ .zero)) ≤ 3 := by
            change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel (fun _ => 0) u) 1 ≤ 3
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            exact Nat.max_le.mpr ⟨Nat.le_trans huLe1 (by omega), by omega⟩
          refine ⟨?_, ?_, fun c hc => ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun l hl => by cases hl with | head => exact Nat.le_trans huLe1 (by omega) | tail _ h => cases h)
              (And.intro (Nat.zero_le 3) (And.intro ⟨huSucc, hImax, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.le_trans huLe1 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
            | tail _ h => cases h
          · change (natBle (evalLevelZero u) 1 && true) = true
            rw [hu1]; rfl
          · cases hc with
            | head =>
              refine ⟨?_, (fun _ ht => nomatch ht), fun _ _ hf => ?_⟩
              · change tyLvlsLe2 (.pi (.sort u) (.pi (.pi (.var 0) (.sort .zero))
                  (.pi (.var 1) (.pi (.app (.var 1) (.var 0)) (appList (.ind 9 [u]) [.var 3, .var 2]))))) = true
                dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
                rw [hu1]; rfl
              · cases hf with | tail _ hf => cases hf with | tail _ h => cases h
            | tail _ h => cases h
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  recInst := fun tag d recLvls hd hlen hlvls => by
    match tag with
    | 0 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hv1 : natBle (evalLevelZero v) 1 = true := (boolAndTrue hlvls).1
          refine ⟨⟨?_, Nat.le_trans (natBleTrue hv1) (by omega)⟩, ?_⟩
          · unfold IndInstLevelsOk
            exact And.intro (fun _ h => nomatch h) (And.intro (Nat.zero_le 3) (And.intro trivial (And.intro trivial (fun _ hc => nomatch hc))))
          · change (natBle (evalLevelZero v) 1 && true) = true
            rw [hv1]; rfl
    | 2 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v r1 =>
        cases r1 with
        | nil => cases hlen
        | cons u r2 =>
          cases r2 with
          | cons _ _ => cases hlen
          | nil =>
            have ⟨hv1, hr⟩ := boolAndTrue hlvls
            have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hr).1
            refine ⟨recInstLevelsOkEq (Nat.le_trans (natBleTrue hv1) (by omega))
                (Nat.le_trans (Nat.succ_le_succ (natBleTrue hu1)) (by omega)), ?_⟩
            change tyLvlsLe2 (.pi (.sort u) (.pi (.var 0)
              (.pi (.pi (.var 1) (.pi (appList (.ind 2 [u]) [.var 2, .var 1, .var 0]) (.sort v)))
                (.pi (appList (.var 0) [.var 1, appList (.ctor 2 0 [u]) [.var 2, .var 1]])
                  (.pi (.var 3) (.pi (appList (.ind 2 [u]) [.var 4, .var 3, .var 0])
                    (appList (.var 3) [.var 1, .var 0]))))))) = true
            dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hu1, hv1]; rfl
    | 4 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hv1 : natBle (evalLevelZero v) 1 = true := (boolAndTrue hlvls).1
          refine ⟨⟨?_, Nat.le_trans (natBleTrue hv1) (by omega)⟩, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun _ h => nomatch h) (And.intro (show 1 ≤ 3 by omega) (And.intro trivial (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf
            | tail _ hc =>
              cases hc with
              | head => cases hf with | head => exact trivial | tail _ h => cases h
              | tail _ h => cases h
          · dsimp only [recType, descNat, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
              mkPis, instUnivList, instUnivTm, shiftTel, shiftList, shift, appList, paramVars,
              levelAt, substArgs, substArgsTel, List.map, List.append, List.length,
              tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hv1]; rfl
    | 5 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hv1 : natBle (evalLevelZero v) 1 = true := (boolAndTrue hlvls).1
          refine ⟨⟨?_, Nat.le_trans (natBleTrue hv1) (by omega)⟩, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun _ h => nomatch h)
              (And.intro (Nat.zero_le 3) (And.intro ⟨show 1 ≤ 3 by omega, show 1 ≤ 3 by omega, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.zero_le 3 | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
            | tail _ h => cases h
          · dsimp only [recType, descAnd, recIndLvls, recMotiveLvl, motiveType, minorTypes, minorType,
              mkPis, instUnivList, instUnivTm, shiftTel, shiftList, shift, appList, paramVars,
              levelAt, substArgs, substArgsTel, List.map, List.append, List.length,
              tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hv1]; rfl
    | 9 =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu1 : natBle (evalLevelZero u) 1 = true := (boolAndTrue hlvls).1
          have huLe1 : evalLevel (fun _ => 0) u ≤ 1 := natBleTrue hu1
          have huSucc : evalLevel (fun _ => 0) (.succ u) ≤ 3 := Nat.le_trans (Nat.succ_le_succ huLe1) (by omega)
          have hImax : evalLevel (fun p => evalLevel (fun _ => 0) (levelAt [u] p)) (.imax (.param 0) (.succ .zero)) ≤ 3 := by
            change Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat (evalLevel (fun _ => 0) u) 1 ≤ 3
            rw [imaxNatBridge]; unfold AczelUniverse.imaxNat
            exact Nat.max_le.mpr ⟨Nat.le_trans huLe1 (by omega), by omega⟩
          refine ⟨⟨?_, Nat.zero_le 3⟩, ?_⟩
          · unfold IndInstLevelsOk
            refine And.intro (fun l hl => by cases hl with | head => exact Nat.le_trans huLe1 (by omega) | tail _ h => cases h)
              (And.intro (Nat.zero_le 3) (And.intro ⟨huSucc, hImax, trivial⟩ (And.intro trivial ?_)))
            intro c hc f hf
            cases hc with
            | head => cases hf with | head => exact Nat.le_trans huLe1 (by omega) | tail _ hf => cases hf with | head => exact Nat.zero_le 3 | tail _ h => cases h
            | tail _ h => cases h
          · change tyLvlsLe2 (.pi (.sort u) (.pi (.pi (.var 0) (.sort .zero))
              (.pi (.pi (appList (.ind 9 [u]) [.var 1, .var 0]) (.sort .zero))
                (.pi (.pi (.var 2) (.pi (.app (.var 2) (.var 0))
                  (.app (.var 2) (appList (.ctor 9 0 [u]) [.var 4, .var 3, .var 1, .var 0]))))
                  (.pi (appList (.ind 9 [u]) [.var 3, .var 2])
                    (.app (.var 2) (.var 0))))))) = true
            dsimp only [appList, tyLvlsLe2, tmLevelsLe, levelsLeZeroBool]
            rw [hu1]; rfl
    | 1 | 3 | 6 | 7 | 8 | _ + 10 => cases hd
  constInst := fun id ls hlen _ => by
    cases ls with
    | cons _ _ => cases hlen
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · unfold ConstInstLevelsOk
        refine And.intro (fun _ h => nomatch h) (And.intro ?_ ?_)
        · intro ty hty
          cases id with
          | zero => cases Option.some.inj hty; exact ⟨show 1 ≤ 3 by omega, show 1 ≤ 3 by omega⟩
          | succ id' =>
            cases id' with
            | zero =>
              cases Option.some.inj hty
              exact ⟨show 2 ≤ 3 by omega, trivial, trivial,
                ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩,
                ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩⟩
            | succ _ => cases hty
        · intro body hdef
          cases id with
          | zero => cases Option.some.inj hdef; exact ⟨show 1 ≤ 3 by omega, trivial⟩
          | succ id' =>
            cases id' with
            | zero =>
              cases Option.some.inj hdef
              exact ⟨show 2 ≤ 3 by omega, trivial, trivial,
                ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩,
                ⟨⟨⟨⟨⟨⟨levelsLeValPair013, trivial⟩, trivial⟩,
                  ⟨trivial, ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩,
                    ⟨⟨⟨levelsLeValSing13, trivial⟩, trivial⟩, trivial⟩⟩⟩,
                  ⟨⟨levelsLeValSing13, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩
            | succ _ => cases hdef
      · intro ty hty
        cases id with
        | zero => cases Option.some.inj hty; rfl
        | succ id' => cases id' with | zero => cases Option.some.inj hty; rfl | succ _ => cases hty
      · intro body hdef
        cases id with
        | zero => cases Option.some.inj hdef; rfl
        | succ id' => cases id' with | zero => cases Option.some.inj hdef; rfl | succ _ => cases hdef

/-- **Concrete Non-Vacuity Theorem 1 (`concretePureLiConsistent`)**: Unconditional instantiation
    of `xingPureLiConsistent` on `concreteEnv` (`descFalse`, indexed `descEq`, recursive `descNat`,
    `descAnd`, `descExists`) and `concreteSig` (checked opaque `hiddenId`, `hiddenEqSymm`). -/
theorem concretePureLiConsistent :
    ¬ ∃ t, DHasTypeBound 3 concreteEnv concreteSig WallMask.li [] t (.ind tagFalse []) :=
  xingPureLiConsistent concretePureLiEnvWf concretePureLiSigWf rfl

/-- **Concrete Non-Vacuity Theorem 2a (`concreteCheckerBoundConsistent`)**: Unconditional
    instantiation of `xingCheckerBoundConsistent` on `concreteEnv` and `concreteSig`. -/
theorem concreteCheckerBoundConsistent :
    ∀ fuel t, dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerBoundConsistent concretePureLiEnvWf concretePureLiSigWf rfl

/-- **Concrete Non-Vacuity Theorem 2b (`concreteCheckerConsistent`)**: Unconditional instantiation
    of `xingCheckerConsistent` on unmodified `XingDescCheck.dCheckFuel` over `concreteEnv` and
    `concreteSig`. -/
theorem concreteCheckerConsistent :
    ∀ fuel t, tmLevelsLe 1 t = true →
      dCheckFuel concreteEnv concreteSig WallMask.li [] fuel t (.ind tagFalse []) = false :=
  xingCheckerConsistent concretePureLiEnvWf concretePureLiSigWf concreteSmallEnvSig1 rfl

/-! ### Positive Acceptance Witnesses on `(concreteEnv, concreteSig)` -/

/-- Positive typing witness: `Eq.symm` at `Type 0` is accepted by `DHasTypeBound 3` in
    `(concreteEnv, concreteSig)`. -/
theorem concreteEqSymmTypedBound :
    DHasTypeBound 3 concreteEnv concreteSig WallMask.li []
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) :=
  dValEqSymmTyped rfl (show 2 ≤ 3 by omega)

/-- Positive large-elimination typing witness: `Eq.subst` at `(Type 0, Type 0)` is accepted by
    `DHasTypeBound 3` in `(concreteEnv, concreteSig)`. -/
theorem concreteEqSubstTypedBound :
    DHasTypeBound 3 concreteEnv concreteSig WallMask.li []
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) :=
  dValEqSubstTyped rfl (show 2 ≤ 3 by omega) (show 2 ≤ 3 by omega)

/-- Positive opaque-definition typing witness: checked `Hidden` constant `const 1 []`
    (`hiddenEqSymm`) is accepted by `DHasTypeBound 3` while refusing `δ`-unfolding. -/
theorem concreteHiddenEqSymmTypedBound :
    DHasTypeBound 3 concreteEnv concreteSig WallMask.li []
      (.const 1 []) (eqSymmTy (.succ .zero)) :=
  .const 1 [] (eqSymmTy (.succ .zero)) rfl rfl (wallLeRefl WallMask.li)
    (concreteSmallEnvSig1.constInst 1 [] rfl rfl).1

theorem concreteHiddenEqSymmOpaque : concreteSig.unfoldOf 1 = none := rfl

/-- Executable bounded-checker acceptance witnesses (`dCheckFuelBound 3`). -/
theorem concreteCheckerBoundAcceptsEqSymm :
    dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] 24
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) = true := rfl

theorem concreteCheckerBoundAcceptsEqSubst :
    dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] 24
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) = true := rfl

theorem concreteCheckerBoundAcceptsHiddenEqSymm :
    dCheckFuelBound 3 concreteEnv concreteSig WallMask.li [] 12
      (.const 1 []) (eqSymmTy (.succ .zero)) = true := rfl

/-- Executable unmodified-checker acceptance witnesses (`XingDescCheck.dCheckFuel`). -/
theorem concreteCheckerAcceptsEqSymm :
    dCheckFuel concreteEnv concreteSig WallMask.li [] 24
      (eqSymmTm (.succ .zero)) (eqSymmTy (.succ .zero)) = true := rfl

theorem concreteCheckerAcceptsEqSubst :
    dCheckFuel concreteEnv concreteSig WallMask.li [] 24
      (eqSubstTm (.succ .zero) (.succ .zero)) (eqSubstTy (.succ .zero) (.succ .zero)) = true := rfl

theorem concreteCheckerAcceptsHiddenEqSymm :
    dCheckFuel concreteEnv concreteSig WallMask.li [] 12
      (.const 1 []) (eqSymmTy (.succ .zero)) = true := rfl

theorem concreteEqSymmLevelsLe1 : tmLevelsLe 1 (eqSymmTm (.succ .zero)) = true := rfl

end Dao.Analysis.Logic.XingConsistency
