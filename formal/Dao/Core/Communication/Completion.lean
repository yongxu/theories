import Dao.Core.Communication.Segments
import Dao.Core.Models.LosableUnit

set_option genInjectivity false

/-!
# 水池的一周期

**Main theorem.** `PoolCycle.upperBodyIffPoolBody`: 原窗下整周期单元的身拉回后与原池的身选出同一批状态。

本入口保留水池例。通用分段定理在 `Dao.Core.Communication.Segments`。
-/

namespace Dao.Core.Communication.Completion

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.JointKernel Dao.Core.Kernel.Unit Dao.Core.Communication.Segments

/-! ## 水池的一周期

这是读法的入门例。原窗 `look` 已把高、低水位都读作 `.steady`，因此上层唯一有步的
读数是自环的 `.steady`。身拉回到哪两个相位取决于这扇给定的窗。 -/
namespace PoolCycle

open Dao.Core.Models.LosableUnit

/-- 记忆标出已经走过半周期；第二步到高水位或低水位时读作一周期。 -/
def cycleReader : Reader steady Unit Unit Bool where
  start _ := false
  read half _ _ t := match half with
    | false => .more true
    | true => match t with
      | .high => .done () trivial
      | .low => .done () trivial
      | .ebb => .more true
      | .lull => .more true
      | .dry => .more true

def boundaryUnit : Triple (Subtype steady) Unit Look :=
  ⟨segmentProcess pool cycleReader, fun x => look x.val, fun x => filled x.val⟩

def upperUnit : Triple Look Unit Look :=
  ⟨boundaryUnit.outer, id, fun r => r ≠ .empty⟩

/-- 每个稳定相位都有两步见证回到自身，两种相位都交出同一个标签。 -/
theorem cycleFragment (x : Subtype steady) : Fragment pool cycleReader x [(), ()] () x := by
  obtain ⟨s, hs⟩ := x
  cases s with
  | high =>
    have h : (pendingProcess pool cycleReader).step (.high, false) () (.low, true) :=
      ⟨PoolStep.fall, rfl⟩
    exact .finish (traceSingletonIff.mpr h) PoolStep.rise rfl
  | low =>
    have h : (pendingProcess pool cycleReader).step (.low, false) () (.high, true) :=
      ⟨PoolStep.rise, rfl⟩
    exact .finish (traceSingletonIff.mpr h) PoolStep.fall rfl
  | ebb | lull | dry => exact False.elim hs

/-- 在高水位应用精确判据。交接点按边界定义稳定，未完成前缀沿真实池步保持稳定。 -/
theorem lowerLiveAtHigh : Live pool filled .high := by
  apply (liveIffHandoffInterior (R := cycleReader) (x := ⟨.high, trivial⟩)).mpr
  constructor
  · exact fun y _ => steadyCert.1.within _ y.property
  · rintro y _ t ⟨_, _, _, path⟩
    exact steadyCert.1.within t (steadyCert.1.closed.trace (pendingTrace pool cycleReader path) y.property)

/-- 刚启动时秩为二。已走半周期时，仅 `ebb` 仍可走未交接的一步到 `dry`。 -/
private def cycleRank (p : Pool × Bool) : Nat :=
  match p.2 with
  | false => 2
  | true => match p.1 with
    | .high => 0
    | .low => 0
    | .ebb => 1
    | .lull => 0
    | .dry => 0

private theorem cycleRankDecreases (p : Pool × Bool) (a : Unit) (q : Pool × Bool)
    (h : (pendingProcess pool cycleReader).step p a q) : cycleRank q < cycleRank p := by
  obtain ⟨s, m⟩ := p
  obtain ⟨t, n⟩ := q
  obtain ⟨edge, mark⟩ := h
  change PoolStep s t at edge
  cases edge <;> cases m <;> cases n <;> first | decide | cases mark

/-- 在高水位应用下降秩：守住水量且能持续走，足以使整周期也能持续交接。 -/
theorem upperLiveAtHigh : Live boundaryUnit.proc boundaryUnit.guard ⟨.high, trivial⟩ :=
  upperLiveOfRank (P := pool) (R := cycleReader) (G := filled) cycleRank cycleRankDecreases lowerLiveAtHigh

private theorem readsSteady (x : Subtype steady) : boundaryUnit.window x = .steady := by
  obtain ⟨s, hs⟩ := x
  cases s with
  | high | low => rfl
  | ebb | lull | dry => exact False.elim hs

/-- 每个相位都有一段完整周期可走，已经足够。 -/
example (x : Subtype steady) : boundaryUnit.body x ↔ Live upperUnit.proc upperUnit.guard (look x.val) :=
  (boundaryUnit.outerExactIff upperUnit.guard (fun y => filledReadable y.val)).mpr
    (fun y _ => ⟨(), y, [(), ()], cycleFragment y⟩) x

/-- 按原窗拉回整周期单元的身，在原池上恰选出高低两个稳定相位。 -/
theorem upperBodyIffSteady (s : Pool) : upperUnit.body (look s) ↔ steady s := by
  let seed : Subtype steady := ⟨poolCore.seed, (poolBodyIff _).mp poolCore.alive⟩
  have loop : upperUnit.proc.step .steady () .steady :=
    ⟨seed, seed, rfl, ⟨_, cycleFragment seed⟩, rfl⟩
  have cert : ViabilityCert upperUnit.proc upperUnit.liveGuard (fun r => r = Look.steady) := by
    constructor
    · rintro _ rfl
      exact ⟨fun e => Look.noConfusion e, (), .steady, loop⟩
    · rintro _ _ _ ⟨_, y, _, _, rfl⟩ _
      exact readsSteady y
  constructor
  · intro body
    obtain ⟨_, _, _, x, _, hx, _, _⟩ := upperUnit.bodyCert.1.within _ body
    have e : look s = .steady := hx.symm.trans (readsSteady x)
    cases s with
    | high | low => trivial
    | ebb | lull | dry => exact Look.noConfusion e
  · intro hs
    exact upperUnit.bodyLargest cert (fun _ h _ e => Eq.trans (Eq.symm e : _ = _) h) _ (readsSteady ⟨s, hs⟩)

/-- 原窗下整周期的身拉回，和原池的身选出同一批状态。 -/
theorem upperBodyIffPoolBody (s : Pool) : upperUnit.body (look s) ↔ poolUnit.body s :=
  (upperBodyIffSteady s).trans (poolBodyIff s).symm

end PoolCycle
end Dao.Core.Communication.Completion
