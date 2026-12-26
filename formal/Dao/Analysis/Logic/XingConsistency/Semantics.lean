import Dao.Core.WenSemantics.XingDescCheck
import Dao.Analysis.Logic.AczelUniverse

/-!
# Universe-Bounded Declarative Fragment and Semantic Tables for Xing

**Main theorem.** `dHasTypeBoundToDHasType`: Every derivation in the bounded pure-wall fragment `DHasTypeBound` embeds into unrestricted `DHasType`.

**Main definition.** `semTm`: Raw interpretation of `DTm` into `AczelUniverse.ZFCSet.{5}` relative to semantic tables `SemTables`.

Covers arithmetic/level/ZFCSet helpers, the universe-bounded declarative fragment (`DHasTypeVal`, `DEqTmVal`, `DHasTypeBound`), and raw semantic table interpretation (`SemTables`, `semTm`, `semTmAgree`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Analysis.Logic.XingConsistency.Semantics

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

/-! ## 1. Arithmetic, Level, and `ZFCSet.{5}` Semantic Helpers -/

theorem congr2 {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

theorem natMaxEqMax : ∀ (a b : Nat), natMax a b = max a b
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

theorem zPiMemZUMeta {u v : Nat} {A : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
    (hA : A ∈ zU u) (hB : ∀ a, a ∈ A → B a ∈ zU v) :
    zPi A B ∈ zU (Dao.Core.WenSemantics.XingUnifiedMeta.imaxNat u v) := by
  rw [imaxNatBridge]
  exact zPi_mem_zU hA hB

/-- Evaluate a `XingLevel` at the all-zero parameter valuation. -/
def evalLevelZero (l : XingLevel) : Nat :=
  evalLevel (fun _ => 0) l

theorem levelAtGetD (val : Nat → Nat) :
    ∀ (ls : List XingLevel) (p : Nat),
      evalLevel val (levelAt ls p) = (ls.map (evalLevel val)).getD p 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, p + 1 => levelAtGetD val ls p

theorem evalLevelCongrVal {v₁ v₂ : Nat → Nat} (h : ∀ p, v₁ p = v₂ p) :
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

theorem evalLevelListEq {ls₁ ls₂ : List XingLevel} (h : LevelListEq ls₁ ls₂)
    (val : Nat → Nat) :
    ls₁.map (evalLevel val) = ls₂.map (evalLevel val) := by
  induction h with
  | nil => rfl
  | cons hl _ ih => exact congr2 List.cons (hl val) ih

theorem evalLevelFoldrImaxPos (val : Nat → Nat) (base : XingLevel)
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

theorem zUmemSuccOfSuccLe5 {n : Nat} (hn : n + 1 ≤ 5) : zU n ∈ zU (n + 1) :=
  zU_mem_succ (Nat.le_of_succ_le_succ hn)

private theorem zMemZPiElseIff {A g : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
    (hNotProp : ¬ (∀ a, a ∈ A → B a ∈ zPropU)) :
    g ∈ zPi A B ↔
      ∃ h, h ∈ zPiGraph A B ∧ g = (if h = zConstStarGraph A then zStar else h) := by
  unfold zPi
  rw [if_neg hNotProp, zMemReplace]

theorem zMemZPiGraphOfNotStar {A g : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
    (hNotProp : ¬ (∀ a, a ∈ A → B a ∈ zPropU))
    (hg : g ∈ zPi A B) (hne : g ≠ zStar) :
    g ∈ zPiGraph A B := by
  obtain ⟨h, hh, hgh⟩ := (zMemZPiElseIff hNotProp).mp hg
  by_cases hcs : h = zConstStarGraph A
  · rw [if_pos hcs] at hgh
    exact (hne hgh).elim
  · rw [if_neg hcs] at hgh
    exact hgh ▸ hh

private theorem zConstStarGraphMemOfStarMem {A : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
    (hNotProp : ¬ (∀ a, a ∈ A → B a ∈ zPropU))
    (hs : zStar ∈ zPi A B) :
    zConstStarGraph A ∈ zPiGraph A B := by
  obtain ⟨h, hh, hsh⟩ := (zMemZPiElseIff hNotProp).mp hs
  by_cases hcs : h = zConstStarGraph A
  · exact hcs ▸ hh
  · rw [if_neg hcs] at hsh
    exact (zStar_not_mem_zPiGraph A B (hsh ▸ hh)).elim

private theorem existsNeStarOfInhabNotPropU {X x : ZFCSet.{5}}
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
theorem zPiMemZPropUIffOfInhab {A f : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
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
      let g : ZFCSet.{5} := zGraph A (fun a => if a = a₀ then y₀ else zStar)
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
theorem zPiNotPropUOfFiber {A f a : ZFCSet.{5}} {B : ZFCSet.{5} → ZFCSet.{5}}
    (hf : f ∈ zPi A B) (ha : a ∈ A) (hBa : B a ∉ zPropU) :
    zPi A B ∉ zPropU := fun h => hBa ((zPiMemZPropUIffOfInhab hf).mp h a ha)

/-- Key semantic injectivity theorem: an inhabited, non-`zPropU` dependent product determines
    both its domain set and every fiber set uniquely. -/
theorem zPiInjOfInhabNotPropU {A₁ A₂ f : ZFCSet.{5}} {B₁ B₂ : ZFCSet.{5} → ZFCSet.{5}}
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
  let g₁ : ZFCSet.{5} := zGraph A₁ (fun a => if a = a₀ then y₀ else zGraphApp g₀ a)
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
  have hOneDir : ∀ (C₁ C₂ : ZFCSet.{5} → ZFCSet.{5}),
      zPi A₁ C₁ = zPi A₁ C₂ →
      ¬ (∀ a, a ∈ A₁ → C₁ a ∈ zPropU) →
      ¬ (∀ a, a ∈ A₁ → C₂ a ∈ zPropU) →
      (∃ a₀', a₀' ∈ A₁ ∧ ∃ y₀', y₀' ∈ C₁ a₀' ∧ y₀' ≠ zStar) →
      (∃ g', IsFuncGraph A₁ C₁ g') →
      ∀ a, a ∈ A₁ → ∀ y, y ∈ C₁ a → y ∈ C₂ a := by
    intro C₁ C₂ hEqC hNPC1 hNPC2 ⟨a₀', ha₀', y₀', hy₀', hy₀'Ne⟩ ⟨g', hg'⟩ a ha y hy
    let gStar : ZFCSet.{5} := zGraph A₁ (fun x => if x = a₀' then y₀' else zGraphApp g' x)
    have hgStarFg : IsFuncGraph A₁ C₁ gStar := zGraph_isFuncGraph (fun x hx => by
      by_cases hxa : x = a₀'
      · subst hxa; rw [if_pos rfl]; exact hy₀'
      · rw [if_neg hxa]; exact (zGraphApp_mem_of_isFuncGraph hg' hx).2)
    by_cases hyNe : y ≠ zStar
    · let h : ZFCSet.{5} := zGraph A₁ (fun x => if x = a then y else zGraphApp gStar x)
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
      · let h : ZFCSet.{5} := zGraph A₁ (fun x => if x = a then zStar else zGraphApp gStar x)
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
          let h : ZFCSet.{5} :=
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

/-- Universe-polymorphic `take` for lists living in arbitrary `Type u` (including `ZFCSet.{5}`). -/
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

theorem uGetOptEqListGetOpt {α : Type} :
    ∀ (xs : List α) (n : Nat), uGetOpt xs n = listGetOpt xs n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => uGetOptEqListGetOpt xs n

theorem uTakeMap {α : Type} {β : Type u} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (listTake n xs).map f = uTake n (xs.map f)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (f x)) (uTakeMap f n xs)

theorem uTakeLenLe {α : Type u} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (uTake n xs).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => (Nat.not_succ_le_zero _ h).elim
  | n + 1, _ :: xs, h => congrArg Nat.succ (uTakeLenLe n xs (Nat.le_of_succ_le_succ h))

private theorem uTakeEqOfLen {α : Type u} :
    ∀ (xs : List α), uTake xs.length xs = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (uTakeEqOfLen xs)

theorem uTakeAppendLeft {α : Type u} :
    ∀ (xs ys : List α), uTake xs.length (xs ++ ys) = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons x) (uTakeAppendLeft xs ys)

theorem uTakeSucc {α : Type u} (d : α) :
    ∀ (xs : List α) (k : Nat), k < xs.length →
      uTake (k + 1) xs = uTake k xs ++ [xs.getD k d]
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => congrArg (List.cons x) (uTakeSucc d xs k (Nat.lt_of_succ_lt_succ hk))

theorem uDropCons {α : Type u} (d : α) :
    ∀ (xs : List α) (k : Nat), k < xs.length →
      xs.drop k = xs.getD k d :: xs.drop (k + 1)
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => uDropCons d xs k (Nat.lt_of_succ_lt_succ hk)

theorem uTakeDropReverse {α : Type u} :
    ∀ (xs : List α) (j : Nat), j ≤ xs.length →
      (xs.drop j).reverse ++ (uTake j xs).reverse = xs.reverse
  | xs, 0, _ => by simp [uTake]
  | [], _ + 1, h => (Nat.not_succ_le_zero _ h).elim
  | x :: xs, j + 1, h => by
    have ih := uTakeDropReverse xs j (Nat.le_of_succ_le_succ h)
    change (xs.drop j).reverse ++ (x :: uTake j xs).reverse = (x :: xs).reverse
    rw [List.reverse_cons, List.reverse_cons, ← List.append_assoc, ih]

theorem uGetOptLtLen {α : Type u} :
    ∀ {xs : List α} {k : Nat} {x : α}, uGetOpt xs k = some x → k < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (uGetOptLtLen h)

theorem uGetOptOfLt {α : Type u} :
    ∀ (xs : List α) (n : Nat), n < xs.length → ∃ x, uGetOpt xs n = some x
  | [], _, hn => (Nat.not_lt_zero _ hn).elim
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, n + 1, hn => uGetOptOfLt xs n (Nat.lt_of_succ_lt_succ hn)

theorem uGetOptMap {α : Type u} {β : Type v} (f : α → β) :
    ∀ (xs : List α) (n : Nat) (x : α), uGetOpt xs n = some x → uGetOpt (xs.map f) n = some (f x)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases Option.some.inj h; rfl
  | _ :: xs, n + 1, x, h => uGetOptMap f xs n x h

theorem uGetOptAppendLen {α : Type u} :
    ∀ (xs ys : List α), uGetOpt (xs ++ ys) xs.length = uGetOpt ys 0
  | [], _ => rfl
  | _ :: xs, ys => uGetOptAppendLen xs ys

theorem listGetOptOfLt {α : Type} (xs : List α) (n : Nat) (hn : n < xs.length) :
    ∃ x, listGetOpt xs n = some x := by
  obtain ⟨x, hx⟩ := uGetOptOfLt xs n hn
  exact ⟨x, (uGetOptEqListGetOpt xs n).symm.trans hx⟩

theorem listGetOptAppendLen {α : Type} (xs ys : List α) :
    listGetOpt (xs ++ ys) xs.length = listGetOpt ys 0 := by
  rw [← uGetOptEqListGetOpt, ← uGetOptEqListGetOpt]
  exact uGetOptAppendLen xs ys

theorem zPiTelAuxCongr :
    ∀ (bs₁ bs₂ : List (List ZFCSet.{5} → ZFCSet.{5})) (acc : List ZFCSet.{5})
      {cod₁ cod₂ : List ZFCSet.{5} → ZFCSet.{5}},
      bs₁.length = bs₂.length →
      (∀ (i : Nat) (B₁ B₂ : List ZFCSet.{5} → ZFCSet.{5}),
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

theorem validTelAuxTransport :
    ∀ (bs₁ bs₂ : List (List ZFCSet.{5} → ZFCSet.{5})) (acc xs : List ZFCSet.{5}),
      bs₁.length = bs₂.length →
      (∀ (i : Nat) (B₁ B₂ : List ZFCSet.{5} → ZFCSet.{5}),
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
    ∀ {bs : List (List ZFCSet.{5} → ZFCSet.{5})} {acc xs : List ZFCSet.{5}},
      ValidTelAux bs acc xs → xs.length = bs.length
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => congrArg Nat.succ (validTelAuxLen h.2)

theorem validTelLen {bs : List (List ZFCSet.{5} → ZFCSet.{5})} {xs : List ZFCSet.{5}}
    (h : ValidTel bs xs) : xs.length = bs.length :=
  validTelAuxLen h

theorem validTelSingletonHead {B : List ZFCSet.{5} → ZFCSet.{5}} {xs : List ZFCSet.{5}}
    (h : ValidTel [B] xs) : xs.getD 0 zEmpty ∈ B [] := by
  cases xs with
  | nil => exact h.elim
  | cons _ _ => exact h.1

theorem listGetDAppendLeft {α : Type u} (d : α) :
    ∀ (xs ys : List α) (k : Nat), k < xs.length → (xs ++ ys).getD k d = xs.getD k d
  | [], _, _, hk => (Nat.not_lt_zero _ hk).elim
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, k + 1, hk => listGetDAppendLeft d xs ys k (Nat.lt_of_succ_lt_succ hk)

theorem listGetDAppendRight {α : Type u} (d : α) :
    ∀ (xs ys : List α) (k : Nat), xs.length ≤ k → (xs ++ ys).getD k d = ys.getD (k - xs.length) d
  | [], ys, _, _ => by simp
  | _ :: xs, ys, 0, hk => (Nat.not_succ_le_zero _ hk).elim
  | _ :: xs, ys, k + 1, hk => by
    change (xs ++ ys).getD k d = ys.getD ((k + 1) - (xs.length + 1)) d
    rw [Nat.succ_sub_succ]
    exact listGetDAppendRight d xs ys k (Nat.le_of_succ_le_succ hk)

theorem listGetDReverse {α : Type u} (d : α) :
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

theorem getCtorDescMem :
    ∀ {cs : List CtorDesc} {ci : Nat} {c : CtorDesc}, getCtorDesc cs ci = some c → c ∈ cs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => Option.some.inj h ▸ List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (getCtorDescMem h)

theorem getCtorDescLt :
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

theorem listTakeAppendLeft {α : Type} :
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

/-- Every `.sort` stays `≤ bound`, every `.ind`/`.ctor`/`.recTm` satisfies `IndInstLevelsOk`/
    `RecInstLevelsOk` in `env`, and every `.const` recursively satisfies `TmInstOkAux` on its
    declared `ty` and `body` in `sig`. -/
inductive TmInstOkAux (env : DescIndEnv) (sig : DSig) (bound : Nat) : (Nat → Nat) → DTm → Prop where
  | var {val} (k) : TmInstOkAux env sig bound val (.var k)
  | sort {val} (l) : evalLevel val (.succ l) ≤ bound → TmInstOkAux env sig bound val (.sort l)
  | ind {val} (tag ls) : levelsLeVal val bound ls →
      (∀ d, env tag = some d → IndInstLevelsOk val bound d ls) →
      TmInstOkAux env sig bound val (.ind tag ls)
  | ctor {val} (tag ci ls) : levelsLeVal val bound ls →
      (∀ d, env tag = some d → IndInstLevelsOk val bound d ls) →
      TmInstOkAux env sig bound val (.ctor tag ci ls)
  | recTm {val} (tag ls) : levelsLeVal val bound ls →
      (∀ d, env tag = some d → RecInstLevelsOk val bound d ls) →
      TmInstOkAux env sig bound val (.recTm tag ls)
  | const {val} (id ls) : levelsLeVal val bound ls →
      (∀ ty, sig.tyOf id = some ty →
        TmInstOkAux env sig bound (fun p => evalLevel val (levelAt ls p)) ty) →
      (∀ body, sig.defOf id = some body →
        TmInstOkAux env sig bound (fun p => evalLevel val (levelAt ls p)) body) →
      TmInstOkAux env sig bound val (.const id ls)
  | pi {val d c} : TmInstOkAux env sig bound val d → TmInstOkAux env sig bound val c →
      TmInstOkAux env sig bound val (.pi d c)
  | lam {val d b} : TmInstOkAux env sig bound val d → TmInstOkAux env sig bound val b →
      TmInstOkAux env sig bound val (.lam d b)
  | app {val f a} : TmInstOkAux env sig bound val f → TmInstOkAux env sig bound val a →
      TmInstOkAux env sig bound val (.app f a)
  | letBind {val ty v b} : TmInstOkAux env sig bound val ty → TmInstOkAux env sig bound val v →
      TmInstOkAux env sig bound val b → TmInstOkAux env sig bound val (.letBind ty v b)
  | fix {val ty b} : TmInstOkAux env sig bound val ty → TmInstOkAux env sig bound val b →
      TmInstOkAux env sig bound val (.fix ty b)

/-- Public parameter-ordered alias for `TmInstOkAux`. -/
abbrev TmInstOk (env : DescIndEnv) (sig : DSig) (val : Nat → Nat) (bound : Nat) (t : DTm) : Prop :=
  TmInstOkAux env sig bound val t

/-- A constant instantiation `const id ls` stays within `bound` under `val` (checking all nested
    inductive, recursor, and constant instantiations inside its declared type and body). -/
def ConstInstLevelsOk (val : Nat → Nat) (bound : Nat) (env : DescIndEnv) (sig : DSig) (id : Nat)
    (ls : List XingLevel) : Prop :=
  let subVal : Nat → Nat := fun p => evalLevel val (levelAt ls p)
  levelsLeVal val bound ls ∧
  (∀ ty, sig.tyOf id = some ty → TmInstOk env sig subVal bound ty) ∧
  (∀ body, sig.defOf id = some body → TmInstOk env sig subVal bound body)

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

private theorem recInstLevelsOkCongrVal {v₁ v₂ : Nat → Nat} (h : ∀ p, v₁ p = v₂ p)
    {bound : Nat} {d : IndDesc} {recLvls : List XingLevel} :
    RecInstLevelsOk v₁ bound d recLvls ↔ RecInstLevelsOk v₂ bound d recLvls := by
  unfold RecInstLevelsOk
  exact and_congr (indInstLevelsOkCongrVal h) (by rw [evalLevelCongrVal h])

theorem tmInstOkCongrVal {env : DescIndEnv} {sig : DSig} {v₁ v₂ : Nat → Nat}
    {bound : Nat} {t : DTm} (ht : TmInstOk env sig v₁ bound t)
    (h : ∀ p, v₁ p = v₂ p) : TmInstOk env sig v₂ bound t := by
  induction ht generalizing v₂ with
  | var k => exact .var k
  | sort l hl => exact .sort l (evalLevelCongrVal h (.succ l) ▸ hl)
  | ind tag ls hls hI =>
    exact .ind tag ls (fun l hl => evalLevelCongrVal h l ▸ hls l hl)
      (fun d hd => (indInstLevelsOkCongrVal h).mp (hI d hd))
  | ctor tag ci ls hls hI =>
    exact .ctor tag ci ls (fun l hl => evalLevelCongrVal h l ▸ hls l hl)
      (fun d hd => (indInstLevelsOkCongrVal h).mp (hI d hd))
  | recTm tag ls hls hR =>
    exact .recTm tag ls (fun l hl => evalLevelCongrVal h l ▸ hls l hl)
      (fun d hd => (recInstLevelsOkCongrVal h).mp (hR d hd))
  | const id ls hls _ _ ihTy ihDef =>
    exact .const id ls (fun l hl => evalLevelCongrVal h l ▸ hls l hl)
      (fun ty hty => ihTy ty hty (fun p => evalLevelCongrVal h (levelAt ls p)))
      (fun body hdef => ihDef body hdef (fun p => evalLevelCongrVal h (levelAt ls p)))
  | pi _ _ ih1 ih2 => exact .pi (ih1 h) (ih2 h)
  | lam _ _ ih1 ih2 => exact .lam (ih1 h) (ih2 h)
  | app _ _ ih1 ih2 => exact .app (ih1 h) (ih2 h)
  | letBind _ _ _ ih1 ih2 ih3 => exact .letBind (ih1 h) (ih2 h) (ih3 h)
  | fix _ _ ih1 ih2 => exact .fix (ih1 h) (ih2 h)

/-- Antimonotonicity of `TmInstOk`: shrinking `env` or `sig` preserves `TmInstOk`. -/
theorem tmInstOkAntimono {env env' : DescIndEnv} {sig sig' : DSig}
    (hEnvSub : ∀ tag d, env' tag = some d → env tag = some d)
    (hSigTySub : ∀ id ty, sig'.tyOf id = some ty → sig.tyOf id = some ty)
    (hSigDefSub : ∀ id body, sig'.defOf id = some body → sig.defOf id = some body)
    {val : Nat → Nat} {bound : Nat} {t : DTm} (ht : TmInstOk env sig val bound t) :
    TmInstOk env' sig' val bound t := by
  induction ht with
  | var k => exact .var k
  | sort l hl => exact .sort l hl
  | ind tag ls hls hI => exact .ind tag ls hls (fun d hd => hI d (hEnvSub tag d hd))
  | ctor tag ci ls hls hI => exact .ctor tag ci ls hls (fun d hd => hI d (hEnvSub tag d hd))
  | recTm tag ls hls hR => exact .recTm tag ls hls (fun d hd => hR d (hEnvSub tag d hd))
  | const id ls hls _ _ ihTy ihDef =>
    exact .const id ls hls
      (fun ty hty => ihTy ty (hSigTySub id ty hty))
      (fun body hdef => ihDef body (hSigDefSub id body hdef))
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | letBind _ _ _ ih1 ih2 ih3 => exact .letBind ih1 ih2 ih3
  | fix _ _ ih1 ih2 => exact .fix ih1 ih2

theorem constInstLevelsOkAntimono {env env' : DescIndEnv} {sig sig' : DSig}
    (hEnvSub : ∀ tag d, env' tag = some d → env tag = some d)
    (hSigTySub : ∀ id ty, sig'.tyOf id = some ty → sig.tyOf id = some ty)
    (hSigDefSub : ∀ id body, sig'.defOf id = some body → sig.defOf id = some body)
    {val : Nat → Nat} {bound id : Nat} {ls : List XingLevel}
    (hok : ConstInstLevelsOk val bound env sig id ls) :
    ConstInstLevelsOk val bound env' sig' id ls :=
  ⟨hok.1,
   fun ty hty => tmInstOkAntimono hEnvSub hSigTySub hSigDefSub (hok.2.1 ty (hSigTySub id ty hty)),
   fun body hdef => tmInstOkAntimono hEnvSub hSigTySub hSigDefSub (hok.2.2 body (hSigDefSub id body hdef))⟩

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
        ConstInstLevelsOk val bound env sig id ls →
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
        ConstInstLevelsOk val bound env sig id ls →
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
        ConstInstLevelsOk val bound env sig id ls₁ →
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
  indFam : Nat → List Nat → List ZFCSet.{5} → ZFCSet.{5} → ZFCSet.{5}
  indVal : Nat → List Nat → ZFCSet.{5}
  ctorVal : Nat → Nat → List Nat → ZFCSet.{5}
  recVal : Nat → List Nat → ZFCSet.{5}
  constVal : Nat → List Nat → ZFCSet.{5}

/-- Empty semantic table defaulting to `zEmpty`. -/
def emptySemTables : SemTables where
  indFam := fun _ _ _ _ => zEmpty
  indVal := fun _ _ => zEmpty
  ctorVal := fun _ _ _ => zEmpty
  recVal := fun _ _ => zEmpty
  constVal := fun _ _ => zEmpty

/-- Semantic interpretation of raw curried `DTm` terms into `ZFCSet.{5}`. -/
noncomputable def semTm (T : SemTables) (val : Nat → Nat) : List ZFCSet.{5} → DTm → ZFCSet.{5}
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
    ∀ (ρ : List ZFCSet.{5}) (t : DTm), semTm T v₁ ρ t = semTm T v₂ ρ t := by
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
    ∀ (ρ : List ZFCSet.{5}) (t : DTm),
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

theorem semTmShift (T : SemTables) (val : Nat → Nat) (δ : List ZFCSet.{5}) :
    ∀ (t : DTm) (ρ₁ ρ₂ : List ZFCSet.{5}),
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

theorem semTmShift0 (T : SemTables) (val : Nat → Nat) (δ : List ZFCSet.{5})
    (t : DTm) (ρ : List ZFCSet.{5}) :
    semTm T val (δ ++ ρ) (shift δ.length 0 t) = semTm T val ρ t :=
  semTmShift T val δ t [] ρ

theorem semTmShift1 (T : SemTables) (val : Nat → Nat) (a : ZFCSet.{5})
    (ρ : List ZFCSet.{5}) (t : DTm) :
    semTm T val (a :: ρ) (shift 1 0 t) = semTm T val ρ t :=
  semTmShift T val [a] t [] ρ

theorem semTmSubstAt (T : SemTables) (val : Nat → Nat) :
    ∀ (t s : DTm) (ρ₁ ρ₂ : List ZFCSet.{5}),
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

theorem semTmSubstTop (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{5}) (s t : DTm) :
    semTm T val ρ (substTop s t) = semTm T val (semTm T val ρ s :: ρ) t :=
  semTmSubstAt T val t s [] ρ

theorem semTmSubstArgs (T : SemTables) (val : Nat → Nat) :
    ∀ (args : List DTm) (ρ₁ ρ₂ : List ZFCSet.{5}) (t : DTm),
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
    ∀ (t : DTm) (ρ ρ' : List ZFCSet.{5}),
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

theorem semTmClosed0 (T : SemTables) (val : Nat → Nat) (t : DTm) (ρ : List ZFCSet.{5})
    (h : isClosedAt 0 t = true) :
    semTm T val ρ t = semTm T val [] t :=
  semTmClosed T val t [] ρ h

theorem semTmAppList (T : SemTables) (val : Nat → Nat) (ρ : List ZFCSet.{5}) :
    ∀ (fn : DTm) (xs : List DTm),
      semTm T val ρ (appList fn xs) = zAppTel (semTm T val ρ fn) (xs.map (semTm T val ρ))
  | _, [] => rfl
  | fn, x :: xs => semTmAppList T val ρ (.app fn x) xs

theorem semTmMkPisAux (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{5}) :
    ∀ (ds : List DTm) (acc : List ZFCSet.{5}) (ret : DTm),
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

theorem semTmMkPis (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{5})
    (ds : List DTm) (ret : DTm) :
    semTm T val base (mkPis ds ret) =
    zPiTel (ds.map (fun d a => semTm T val (a.reverse ++ base) d))
      (fun xs => semTm T val (xs.reverse ++ base) ret) := by
  simpa using semTmMkPisAux T val base ds [] ret

theorem semTmMkLamsAux (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{5}) :
    ∀ (ds : List DTm) (acc : List ZFCSet.{5}) (body : DTm),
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

theorem semTmMkLams (T : SemTables) (val : Nat → Nat) (base : List ZFCSet.{5})
    (ds : List DTm) (body : DTm) :
    semTm T val base (mkLams ds body) =
    zLamTel (ds.map (fun d a => semTm T val (a.reverse ++ base) d))
      (fun xs => semTm T val (xs.reverse ++ base) body) := by
  simpa using semTmMkLamsAux T val base ds [] body

theorem semTmParamVars (T : SemTables) (val : Nat → Nat)
    (ρ₁ pvals ρ₂ : List ZFCSet.{5}) :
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
def padPlainVals : List DescField → List ZFCSet.{5} → List ZFCSet.{5}
  | [], _ => []
  | .plain _ _ :: rest, a :: pvals => a :: padPlainVals rest pvals
  | .plain _ _ :: rest, [] => zEmpty :: padPlainVals rest []
  | .recField _ _ :: rest, pvals => zEmpty :: padPlainVals rest pvals

theorem padPlainValsLen :
    ∀ (fs : List DescField) (pvals : List ZFCSet.{5}), (padPlainVals fs pvals).length = fs.length
  | [], _ => rfl
  | .plain _ _ :: rest, _ :: pvals => congrArg Nat.succ (padPlainValsLen rest pvals)
  | .plain _ _ :: rest, [] => congrArg Nat.succ (padPlainValsLen rest [])
  | .recField _ _ :: rest, pvals => congrArg Nat.succ (padPlainValsLen rest pvals)

/-- Count `plain` fields in a `List DescField`. -/
def countPlainDescFields : List DescField → Nat
  | [] => 0
  | .plain _ _ :: rest => countPlainDescFields rest + 1
  | .recField _ _ :: rest => countPlainDescFields rest

theorem padPlainValsAppendPlain (pre : List DescField) (pvals : List ZFCSet.{5})
    (hLen : pvals.length = countPlainDescFields pre) (ty : DTm) (lvl : XingLevel) (a : ZFCSet.{5}) :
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

theorem padPlainValsAppendRec (pre : List DescField) (pvals : List ZFCSet.{5})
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
    ∀ (t : DTm) (ρ₁ ρ₂ : List ZFCSet.{5}) (x y : ZFCSet.{5}),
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
def extractPlainDescVals : List DescField → List ZFCSet.{5} → List ZFCSet.{5}
  | [], _ => []
  | .plain _ _ :: rest, a :: args => a :: extractPlainDescVals rest args
  | .recField _ _ :: rest, _ :: args => extractPlainDescVals rest args
  | _, [] => []

theorem extractPlainDescValsLen :
    ∀ (fs : List DescField) (args : List ZFCSet.{5}),
      args.length = fs.length → (extractPlainDescVals fs args).length = countPlainDescFields fs
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | .plain _ _ :: rest, _ :: args, h =>
    congrArg Nat.succ (extractPlainDescValsLen rest args (Nat.succ.inj h))
  | .recField _ _ :: rest, _ :: args, h =>
    extractPlainDescValsLen rest args (Nat.succ.inj h)

private theorem semTmAgreeEnv (T : SemTables) (val : Nat → Nat) :
    ∀ (t : DTm) (ρ₁ ρ₂ : List ZFCSet.{5}),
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
    ∀ (fs : List DescField) (args : List ZFCSet.{5}),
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
    (pre : List DescField) (allArgs bvals base : List ZFCSet.{5}) (t : DTm)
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
    ∀ {t : DTm} (ρ : List ZFCSet.{5}),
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

end Dao.Analysis.Logic.XingConsistency.Semantics
