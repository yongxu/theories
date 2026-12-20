import Dao.Learning.CompressionBridge

/-! # 读数误差与手术商的观测分辨率 -/

namespace Dao.Learning.SurgicalReadout

open Dao.Core.Structure.SurgicalIntervention Dao.Learning.CompressionBridge

variable {S Q Idx Mech : Type*} {Val Label : Idx → Type*}

/-- 记录每个通道的标签，沿用原系统的机制、被动步和手术步。 -/
def recordChannels (M : ModularSystem S Idx Val Mech) (label : (j : Idx) → Val j → Label j) :
    ModularSystem S Idx Label Mech where
  channel j s := label j (M.channel j s)
  mech := M.mech
  stepOf := M.stepOf
  override := M.override
  overrideEq := M.overrideEq
  overrideNe := M.overrideNe

/-- 在受保护的被动读数周围，若改变标签所需的读数变化超过 ε，
则 ε 写误差保证该标签精确隔离。只需在实际的被动通道值处有这个余量。 -/
theorem writeIsolationOfReadoutMargin (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop) (read : (j : Idx) → Val j → ℝ)
    (label : (j : Idx) → Val j → Label j) {ε : ℝ}
    (hWrite : ApproxWriteIsolated M sys scope I read ε)
    (hMargin : ∀ i m j s, I i m → ¬ scope i j → ∀ v,
      label j v ≠ label j (M.channel j (passiveStep M sys s)) →
      ε < |read j v - read j (M.channel j (passiveStep M sys s))|) :
    ModularWriteIsolated (recordChannels M label) sys scope I := by
  refine ⟨hWrite.1, fun i m j s hi hj => ?_⟩
  by_contra hDiff
  exact (not_lt_of_ge (hWrite.2 i m j s hi hj)) (hMargin i m j s hi hj _ hDiff)

/-- 截面与手术纤维闭合给出一个宏观干预。它在可由商读取的受保护通道上
保留 ε 界，同时系统对有余量的标签精确隔离。取常标签即可只用误差界；
取零容差与单射读出，则恒等标签恢复原通道的手术商。 -/
theorem surgicalQuotientOfReadoutMargin (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop) (read : (j : Idx) → Val j → ℝ)
    (label : (j : Idx) → Val j → Label j) {ε : ℝ}
    (q : S → Q) (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k)
    (hClosed : SurgicalFiberClosure q M sys I)
    (hWrite : ApproxWriteIsolated M sys scope I read ε)
    (hMargin : ∀ i m j s, I i m → ¬ scope i j → ∀ v,
      label j v ≠ label j (M.channel j (passiveStep M sys s)) →
      ε < |read j v - read j (M.channel j (passiveStep M sys s))|) :
    ∃ reducedDo : Q → Idx → Mech → Q,
      (∀ i m, I i m → ∀ s, q (doStep M sys i m s) = reducedDo (q s) i m) ∧
      ModularWriteIsolated (recordChannels M label) sys scope I ∧
      ∀ j (measure : Q → ℝ), (∀ s, measure (q s) = read j (M.channel j s)) →
        ∀ i m s, I i m → ¬ scope i j →
          |measure (reducedDo (q s) i m) - measure (q (passiveStep M sys s))| ≤ ε := by
  obtain ⟨⟨reducedDo, commutes⟩, isolated⟩ :=
    (surgicalQuotientExistsIff q sectionMap hBack (recordChannels M label) sys scope I).mpr
      ⟨hClosed, writeIsolationOfReadoutMargin M sys scope I read label hWrite hMargin⟩
  refine ⟨reducedDo, commutes, isolated, fun j measure hMeasure i m s hi hj => ?_⟩
  rw [← commutes i m hi s, hMeasure, hMeasure]
  exact hWrite.2 i m j s hi hj

/-- 零误差下，单射读出可以恢复原通道值，前述宏观干预遂给出原系统的手术商。 -/
theorem surgicalQuotientOfZeroWrite (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop) (read : (j : Idx) → Val j → ℝ)
    (hRead : ∀ j, Function.Injective (read j))
    (q : S → Q) (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k)
    (hClosed : SurgicalFiberClosure q M sys I) (hWrite : ApproxWriteIsolated M sys scope I read 0) :
    ModularSurgicalQuotient q M sys scope I := by
  obtain ⟨reducedDo, commutes, isolated, _⟩ := surgicalQuotientOfReadoutMargin M sys scope I read
    (fun _ v => v) q sectionMap hBack hClosed hWrite
    (fun _ _ j _ _ _ _ hNe => abs_pos.mpr (sub_ne_zero.mpr (fun he => hNe (hRead j he))))
  exact ⟨⟨reducedDo, commutes⟩, isolated⟩

end Dao.Learning.SurgicalReadout
