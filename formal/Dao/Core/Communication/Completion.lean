import Dao.Core.Models.LosableUnit
import Dao.Core.Structure.MacroUnit

set_option genInjectivity false

/-!
# 成：以一段已走完的底层迹为一步

边界给出可以交接的状态。读法带记忆，在每个真实底层步之后决定继续或交接；
一段止于第一个交接标记。它可以经过边界而继续走（水池的整周期），也可以在
初次返回边界时就交接。交接后从实际终点重新启动读法，空迹不能交接。

活核取守卫与能走的时间不变核。向下要检查未交接的所有非空前缀，包括从此再也
完不成的前缀。向上只需在可达交接点有一条能完成的路。若未交接的步都有自然数
下降量，则底层活核本身足以给出这样一条路。经窗取身另用已有的单元定理。
-/

namespace Dao.Core.Communication.Completion

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.JointKernel Dao.Core.Kernel.Unit

universe u v w z
variable {S : Type u} {A : Type v} {K : Type w} {M : Type z} {B : S → Prop}

/-- 一个底层步之后，或更新段内记忆，或在有边界见证时交出标签。 -/
inductive Handoff (M : Type z) (K : Type w) (boundary : Prop) where
  | more (memory : M)
  | done (label : K) (atBoundary : boundary)

/-- 记忆可存整段历史；交接只依赖这一次启动后的步。 -/
structure Reader (B : S → Prop) (A : Type v) (K : Type w) (M : Type z) where
  start : Subtype B → M
  read : M → S → A → (t : S) → Handoff M K (B t)

variable (P : Process S A) (R : Reader B A K M)

/-- 只走读作「继续」的步，状态保留底层位置与段内记忆。 -/
def pendingProcess : Process (S × M) A where
  step p a q := P.step p.1 a q.1 ∧ R.read p.2 p.1 a q.1 = .more q.2

/-- 从边界起步，先走任意多步「继续」，再以一个实际步交接。 -/
inductive Fragment (x : Subtype B) : List A → K → Subtype B → Prop where
  | finish {as : List A} {s : S} {m : M} {a : A} {y : Subtype B} {k : K} :
      Trace (pendingProcess P R) (x.val, R.start x) as (s, m) →
      P.step s a y.val → R.read m s a y.val = .done k y.property →
      Fragment x (as ++ [a]) k y

/-- 每一步忘掉段内记忆与底层动作串，保留两端及完成标签。 -/
def segmentProcess : Process (Subtype B) K where
  step x k y := ∃ as, Fragment P R x as k y

/-- 按标签逐段切开底层动作串，邻段共享实际边界态。 -/
inductive Splits : Subtype B → List A → List K → Subtype B → Prop where
  | nil (x) : Splits x [] [] x
  | cons {x y t as bs k ks} : Fragment P R x as k y → Splits y bs ks t →
      Splits x (as ++ bs) (k :: ks) t

private theorem pendingTrace {p q as} (path : Trace (pendingProcess P R) p as q) :
    Trace P p.1 as q.1 :=
  traceMap (f := Prod.fst) (fun _ _ _ (h : (pendingProcess P R).step _ _ _) => h.1) path

private theorem fragmentTrace {x y as k} (h : Fragment P R x as k y) :
    Trace P x.val as y.val := by
  cases h with
  | finish path step _ =>
    exact traceAppendIff.mpr ⟨_, pendingTrace P R path, traceSingletonIff.mpr step⟩

/-- 各段在同一实际状态交接，拼合后就是动作串 `as` 的一条底层迹。 -/
theorem Splits.trace {x y as ks} (split : Splits P R x as ks y) : Trace P x.val as y.val := by
  induction split with
  | nil => exact .nil _
  | cons frag _ ih => exact traceAppendIff.mpr ⟨_, fragmentTrace P R frag, ih⟩

/-- 指定两端和宏标签串，一条宏迹恰能展开为按此顺序分段的底层迹。
右侧的分段见证本身已由 `Splits.trace` 保证底层迹存在。 -/
theorem traceIffSplits {x y ks} :
    Trace (segmentProcess P R) x ks y ↔ ∃ as, Trace P x.val as y.val ∧ Splits P R x as ks y := by
  constructor
  · intro path
    suffices h : ∃ as, Splits P R x as ks y by
      obtain ⟨as, split⟩ := h
      exact ⟨as, split.trace P R, split⟩
    induction path with
    | nil x => exact ⟨[], .nil x⟩
    | cons step _ ih =>
      obtain ⟨_, frag⟩ := step
      obtain ⟨_, split⟩ := ih
      exact ⟨_, .cons frag split⟩
  · rintro ⟨_, raw, split⟩
    clear raw
    induction split with
    | nil x => exact .nil x
    | cons frag _ ih => exact .cons ⟨_, frag⟩ ih

/-- 给段过程另配一扇窗，一步能从每个代表提升，当且仅当任意有限宏迹也能。 -/
example {O : Type _} (q : Subtype B → O) :
    FiberLift (segmentProcess P R) q ↔
      ∀ x ks z, Trace (observedProcess (segmentProcess P R) q) (q x) ks z ↔
        ∃ y, Trace (segmentProcess P R) x ks y ∧ q y = z :=
  (Dao.Core.Structure.MacroUnit.fiberLiftIffObservedExact _ q).trans localExactIffTraceExact

/-- 活核要求每个可达状态都守线且至少有一步。 -/
abbrev Live (P : Process S A) (G : S → Prop) := ViabilityKernel P (fun s => G s ∧ CanStep P s)

/-- 从此次交接点已迈出至少一步、还未交接的前缀；也计入永远无法完成的分支。 -/
def Interior (x : Subtype B) (t : S) : Prop :=
  ∃ a as m, Trace (pendingProcess P R) (x.val, R.start x) (a :: as) (t, m)

private theorem fragmentStarts {x y as k} (h : Fragment P R x as k y) : CanStep P x.val := by
  cases h with
  | finish path step _ =>
    cases path with
    | nil => exact ⟨_, _, step⟩
    | cons first _ => exact ⟨_, _, first.1⟩

variable {P R} {G : S → Prop}

private theorem handoffReach {x y} (reached : Reach (segmentProcess P R) x y) :
    Reach P x.val y.val := by
  obtain ⟨_, path⟩ := reached
  obtain ⟨as, raw, _⟩ := (traceIffSplits P R).mp path
  exact ⟨as, raw⟩

/-- 每个底层可达点都能沿某条宏迹走到最后一次交接，再走零步或一个非空未完成前缀；
每个这样给出的点也确实可达。起点本身算零次交接。 -/
theorem reachIffHandoffOrInterior {x : Subtype B} {t : S} :
    Reach P x.val t ↔ ∃ y, Reach (segmentProcess P R) x y ∧ (y.val = t ∨ Interior P R y t) := by
  let D := segmentProcess P R
  let H := pendingProcess P R
  let C := fun s => ∃ (y : Subtype B) (m : M), Reach D x y ∧ Reach H (y.val, R.start y) (s, m)
  constructor
  · intro reached
    have inv : Invariant P C := by
      rintro s a t step ⟨y, m, toY, as, path⟩
      cases e : R.read m s a t with
      | more n =>
        have next : H.step (s, m) a (t, n) := ⟨step, e⟩
        exact ⟨y, n, toY, Reach.trans ⟨as, path⟩ (Reach.ofStep next)⟩
      | done k bt =>
        let b : Subtype B := ⟨t, bt⟩
        have next : D.step y k b := ⟨_, .finish path step e⟩
        exact ⟨b, R.start b, Reach.trans toY (Reach.ofStep next), Reach.refl H _⟩
    have start : C x.val := ⟨x, R.start x, Reach.refl D x, Reach.refl H _⟩
    obtain ⟨y, m, toY, word, path⟩ := inv.reach reached start
    refine ⟨y, toY, ?_⟩
    cases word with
    | nil => exact .inl (congrArg Prod.fst (traceNilIff.mp path))
    | cons a as => exact .inr ⟨a, as, m, path⟩
  · rintro ⟨y, toY, rfl | inside⟩
    · exact handoffReach toY
    · obtain ⟨a, as, _, path⟩ := inside
      exact Reach.trans (handoffReach toY) ⟨a :: as, pendingTrace P R path⟩

/-- 底层活恰好要求宏可达的交接点及其所有非空未完成前缀的终点都守线且能走。 -/
theorem liveIffHandoffInterior {x : Subtype B} :
    Live P G x.val ↔
      (∀ y, Reach (segmentProcess P R) x y → G y.val ∧ CanStep P y.val) ∧
      (∀ y, Reach (segmentProcess P R) x y → ∀ t, Interior P R y t → G t ∧ CanStep P t) := by
  constructor
  · intro live
    exact ⟨fun y h => live y.val (handoffReach h), fun y h t inside =>
      live t (reachIffHandoffOrInterior.mpr ⟨y, h, .inr inside⟩)⟩
  · rintro ⟨atHandoff, atInterior⟩ t h
    obtain ⟨y, toY, rfl | inside⟩ := (reachIffHandoffOrInterior (R := R)).mp h
    · exact atHandoff y toY
    · exact atInterior y toY t inside

/-- 宏活核只提供交接点的守线与底层进展（每段至少含一步）。段内两项另由
`safe` 与 `progress` 覆盖所有非空未完成前缀。 -/
theorem lowerLiveOfUpper {x : Subtype B}
    (upper : Live (segmentProcess P R) (fun y => G y.val) x)
    (safe : ∀ y, Reach (segmentProcess P R) x y → ∀ t, Interior P R y t → G t)
    (progress : ∀ y, Reach (segmentProcess P R) x y → ∀ t, Interior P R y t → CanStep P t) :
    Live P G x.val := by
  apply (liveIffHandoffInterior (R := R)).mpr
  constructor
  · intro y reached
    obtain ⟨guard, _, _, _, frag⟩ := upper y reached
    exact ⟨guard, fragmentStarts P R frag⟩
  · exact fun y h t inside => ⟨safe y h t inside, progress y h t inside⟩

/-- 展开引理：底层已活时，宏活的剩余条件是每个宏可达交接点都能完成一段。
`upperLiveOfRank` 给出由底层进展推出宏观进展的秩判据。 -/
theorem upperLiveIffReturns {x : Subtype B} (lower : Live P G x.val) :
    Live (segmentProcess P R) (fun y => G y.val) x ↔
      ∀ y, Reach (segmentProcess P R) x y → ∃ as k t, Fragment P R y as k t := by
  constructor
  · intro upper y reached
    obtain ⟨k, t, as, h⟩ := (upper y reached).2
    exact ⟨as, k, t, h⟩
  · intro returns y reached
    obtain ⟨as, k, t, frag⟩ := returns y reached
    exact ⟨(lower y.val (handoffReach reached)).1, k, t, as, frag⟩

/-- 每个「继续」步使秩下降时，底层能持续走就能完成一段。
秩只比较同段内的步，交接后可以重置。 -/
theorem upperLiveOfRank (rank : S × M → Nat)
    (decrease : ∀ p a q, (pendingProcess P R).step p a q → rank q < rank p)
    {x : Subtype B} (lower : Live P G x.val) :
    Live (segmentProcess P R) (fun y => G y.val) x := by
  apply (upperLiveIffReturns lower).mpr
  intro y reached
  have toY := handoffReach reached
  let H := pendingProcess P R
  have finish : ∀ n (p : S × M), rank p = n → Reach H (y.val, R.start y) p →
      ∃ as k t, Fragment P R y as k t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨s, m⟩ rfl ⟨as, path⟩
      have toS := pendingTrace P R path
      obtain ⟨a, t, step⟩ := (lower s (Reach.trans toY ⟨_, toS⟩)).2
      cases e : R.read m s a t with
      | done k bt => exact ⟨_, k, ⟨t, bt⟩, .finish path step e⟩
      | more mem =>
        have next : H.step (s, m) a (t, mem) := ⟨step, e⟩
        exact ih _ (decrease _ _ _ next) _ rfl (Reach.trans ⟨as, path⟩ (Reach.ofStep next))
  exact finish _ _ rfl (Reach.refl H _)

/-! ## 四条边界

前三个小图共用同一读法：到达 `true` 就交接。这样，替换一条底层边或一个
守卫便能检验一个前提。最后一个只改空段能否交接。
-/
namespace Countermodel

abbrev Gate (s : Bool) := s = true
def gate : Subtype Gate := ⟨true, rfl⟩
def firstReturn : Reader Gate Unit Unit Unit where
  start _ := ()
  read _ _ _ t := match t with
    | true => .done () rfl
    | false => .more ()

private theorem eqGate (y : Subtype Gate) : y = gate := by
  obtain ⟨s, hs⟩ := y
  cases hs
  rfl

private theorem gateLive {D : Process (Subtype Gate) Unit} {G : Subtype Gate → Prop}
    (guard : G gate) (step : D.step gate () gate) : Live D G gate := by
  intro y _
  exact eqGate y ▸ And.intro guard ⟨(), gate, step⟩

def alternating : Process Bool Unit := ⟨fun s _ t => t = !s⟩

/-- 两步返回，途中失守；所有前缀都能再走，交接点始终活。 -/
theorem interiorBreach :
    Live (segmentProcess alternating firstReturn) (fun y => Gate y.val) gate ∧
    (∀ y t, Interior alternating firstReturn y t → CanStep alternating t) ∧
    ¬ Live alternating Gate gate.val := by
  have first : (pendingProcess alternating firstReturn).step (true, ()) () (false, ()) := ⟨rfl, rfl⟩
  have frag : Fragment alternating firstReturn gate [(), ()] () gate :=
    .finish (s := false) (m := ()) (a := ()) (traceSingletonIff.mpr first) rfl rfl
  exact ⟨gateLive rfl ⟨_, frag⟩, fun _ t _ => ⟨(), !t, rfl⟩,
    fun live => Bool.noConfusion (live false (Reach.ofStep (a := ()) rfl)).1⟩

def fork : Process Bool Unit := ⟨fun s _ _ => s = true⟩

/-- 交接点可自环，也能岔入死端；处处守线，死端只在未完成前缀中。 -/
theorem unfinishedDeadEnd :
    Live (segmentProcess fork firstReturn) (fun _ => True) gate ∧
    (∀ y t, Interior fork firstReturn y t → True) ∧
    (Interior fork firstReturn gate false ∧ ¬ CanStep fork false) ∧
    ¬ Live fork (fun _ => True) gate.val := by
  have stay : Fragment fork firstReturn gate [()] () gate := .finish (.nil _) rfl rfl
  have branch : (pendingProcess fork firstReturn).step (true, ()) () (false, ()) := ⟨rfl, rfl⟩
  have dead : ¬ CanStep fork false := fun ⟨_, _, h⟩ => Bool.noConfusion h
  exact ⟨gateLive trivial ⟨_, stay⟩, fun _ _ _ => trivial,
    ⟨⟨(), [], (), traceSingletonIff.mpr branch⟩, dead⟩,
    fun live => dead (live false (Reach.ofStep (a := ()) rfl)).2⟩

def trapped : Process Bool Unit := ⟨fun _ _ t => t = false⟩

/-- 进入段内后只能自环；每个底层状态都活，却连第一个完成段也没有。 -/
theorem neverReturns :
    Live trapped (fun _ => True) gate.val ∧
    ¬ CanStep (segmentProcess trapped firstReturn) gate := by
  refine ⟨fun _ _ => ⟨trivial, (), false, rfl⟩, ?_⟩
  rintro ⟨_, y, _, frag⟩
  cases frag with
  | finish _ step _ => exact Bool.noConfusion (y.property.symm.trans step)

def stopped : Process Bool Unit := ⟨fun _ _ _ => False⟩

/-- 给真正的完成段额外加上空段；空段从原状态交回原状态。 -/
def allowingEmpty : Process (Subtype Gate) Unit where
  step x k y := (segmentProcess stopped firstReturn).step x k y ∨ x = y

/-- 改动完成段定义，额外接受空段，就会把底层死端读成永远可动，段内条件仍全数成立。
在 `stopped` 上任何 `Reader` 都生成不了 `allowingEmpty` 的自环，因为交接须有真实一步。 -/
theorem emptyCompletion :
    Live allowingEmpty (fun _ => True) gate ∧
    (∀ y t, Interior stopped firstReturn y t → True ∧ CanStep stopped t) ∧
    ¬ Live stopped (fun _ => True) gate.val := by
  refine ⟨gateLive trivial (.inr rfl), ?_, ?_⟩
  · rintro _ _ ⟨_, _, _, path⟩
    obtain ⟨_, step, _⟩ := traceConsIff.mp path
    exact False.elim step.1
  · intro live
    obtain ⟨_, _, h⟩ := (live _ (Reach.refl _ _)).2
    exact h

end Countermodel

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

private theorem cycleWhole : boundaryUnit.AsWhole := fun x _ _ _ t _ =>
  ⟨x, ⟨_, cycleFragment x⟩, (readsSteady x).trans (readsSteady t).symm⟩

example (x : Subtype steady) : boundaryUnit.body x ↔ Live upperUnit.proc upperUnit.guard (look x.val) :=
  boundaryUnit.bodyIffOuter upperUnit.guard (fun y => filledReadable y.val) cycleWhole x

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
