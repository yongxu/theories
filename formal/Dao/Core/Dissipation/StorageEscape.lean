import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale

/-!
# 有界守卫的有限步储能逃逸

**Main theorem.** `boundedStorageEscape`: 若每步在守卫内推进都会按单调时钟抬高储能下界，而守卫把储能限制在界 `bound` 以下且第 `N` 步时钟超过该界，则轨迹在至多 `N` 步内离开守卫，初态不在存续核内。
-/

namespace Dao.Core.Dissipation.StorageEscape

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint Dao.Core.Dissipation.OrderedScale

universe u v w

private theorem segmentReach {S : Type u} {A : Type v} {P : Process S A}
    {state : Nat → S} {N : Nat}
    (segment : ∀ i, i < N → Reach P (state i) (state (i + 1))) (i : Nat) (hi : i ≤ N) :
    Reach P (state 0) (state i) := by
  induction i with
  | zero => exact Reach.refl _ _
  | succ i ih => exact (ih (Nat.le_of_lt hi)).trans (segment i hi)

section Comparison

variable {S : Type u} {A : Type v} {V : Type w}
    {P : Process S A} (M : OrderedScale V) (guard : S → Prop)
    (storage : S → V) (side : S → Prop) (state : Nat → S)
    (level : Nat → V) (grow : V → V) (bound : V) (N : Nat)
    (segment : ∀ i, i < N → Reach P (state i) (state (i + 1)))
    (start : side (state 0) ∧ M.le (level 0) (storage (state 0)))
    (mono : ∀ {a b}, M.le a b → M.le (grow a) (grow b))
    (clock : ∀ i, level (i + 1) = grow (level i))
    (gain : ∀ i, i < N → guard (state i) → side (state i) →
      M.le (level i) (storage (state i)) →
      side (state (i + 1)) ∧ M.le (grow (storage (state i))) (storage (state (i + 1))))
    (cap : ∀ i, i ≤ N → guard (state i) → M.le (storage (state i)) bound)
    (breach : ¬ M.le (level N) bound)

include start mono clock gain cap breach

private theorem incompatiblePrefix : ¬ ∀ i, i ≤ N → guard (state i) := by
  intro safe
  have progress (i : Nat) (hi : i ≤ N) :
      side (state i) ∧ M.le (level i) (storage (state i)) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have prev := Nat.le_of_lt hi
      obtain ⟨hs, hv⟩ := ih prev
      obtain ⟨hs', inc⟩ := gain i hi (safe i prev) hs hv
      exact ⟨hs', clock i ▸ M.leTrans (mono hv) inc⟩
  have atBound := cap N (Nat.le_refl N) (safe N (Nat.le_refl N))
  exact breach (M.leTrans (progress N (Nat.le_refl N)).2 atBound)

include segment in
/-- 若起点在核内，前缀的每个采样点都守线，与递推下界越过上界矛盾。此结论适用于任意守卫。 -/
theorem boundedStorageNotViable : ¬ ViabilityKernel P guard (state 0) := by
  intro kept
  exact incompatiblePrefix M guard storage side state level grow bound N start mono clock gain cap breach
    (fun i hi => kept _ (segmentReach segment i hi))

end Comparison

/-- 沿一条过程路径采样。守卫内的每段保持辅助条件，储能至少按同一个单调函数推进
（如加上固定增量，或乘以固定增益）。若据此递推的下界在第 `N` 段已超过守卫上界，则某个采样点越界，起点失去存续性。
有限段可以包含多步；守卫的可判定性用于给出具体越界见证。 -/
theorem boundedStorageEscape {S : Type u} {A : Type v} {V : Type w}
    {P : Process S A} (M : OrderedScale V) (guard : S → Prop) [DecidablePred guard]
    (storage : S → V) (side : S → Prop) (state : Nat → S)
    (level : Nat → V) (grow : V → V) (bound : V) (N : Nat)
    (segment : ∀ i, i < N → Reach P (state i) (state (i + 1)))
    (start : side (state 0) ∧ M.le (level 0) (storage (state 0)))
    (mono : ∀ {a b}, M.le a b → M.le (grow a) (grow b))
    (clock : ∀ i, level (i + 1) = grow (level i))
    (gain : ∀ i, i < N → guard (state i) → side (state i) →
      M.le (level i) (storage (state i)) →
      side (state (i + 1)) ∧ M.le (grow (storage (state i))) (storage (state (i + 1))))
    (cap : ∀ i, i ≤ N → guard (state i) → M.le (storage (state i)) bound)
    (breach : ¬ M.le (level N) bound) :
    (∃ i, i ≤ N ∧ Reach P (state 0) (state i) ∧ ¬ guard (state i)) ∧
      ¬ ViabilityKernel P guard (state 0) := by
  have inspect (n : Nat) : (∃ i, i < n ∧ ¬ guard (state i)) ∨ (∀ i, i < n → guard (state i)) := by
    induction n with
    | zero => exact .inr (fun i h => False.elim (Nat.not_lt_zero i h))
    | succ n ih =>
      obtain ⟨i, hi, out⟩ | safe := ih
      · exact .inl ⟨i, Nat.lt_succ_of_lt hi, out⟩
      · by_cases h : guard (state n)
        · exact .inr fun i hi =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (safe i) (fun eq => eq ▸ h)
        · exact .inl ⟨n, Nat.lt_succ_self _, h⟩
  obtain ⟨i, hi, out⟩ | safe := inspect (N + 1)
  · have path := segmentReach segment i (Nat.le_of_lt_succ hi)
    exact ⟨⟨i, Nat.le_of_lt_succ hi, path, out⟩, fun kept => out (kept _ path)⟩
  · exact False.elim (incompatiblePrefix M guard storage side state level grow bound N
      start mono clock gain cap breach (fun i hi => safe i (Nat.lt_succ_of_le hi)))

/-- 从初值起逐次加上固定增量。这里的加法只需满足 `OrderedScale` 的公理。 -/
def incrementLevel {V : Type w} (M : OrderedScale V) (base δ : V) : Nat → V :=
  Nat.rec base (fun _ v => M.add v δ)

/-- 沿选定的可达采样段，储能每次至少增加 `δ`。增量可以只在储能达到初值后成立。
有限次累加能越过上界时，得到这条路径上的越界点。 -/
theorem uniformIncrementEscape {S : Type u} {A : Type v} {V : Type w} {P : Process S A}
    (M : OrderedScale V) (guard : S → Prop) [DecidablePred guard] (storage : S → V)
    (state : Nat → S) (δ bound : V) (nonneg : M.le M.zero δ)
    (segment : ∀ i, Reach P (state i) (state (i + 1)))
    (gain : ∀ i, guard (state i) → M.le (storage (state 0)) (storage (state i)) →
      M.le (M.add (storage (state i)) δ) (storage (state (i + 1))))
    (cap : ∀ s, guard s → M.le (storage s) bound)
    (cross : ∃ n, ¬ M.le (incrementLevel M (storage (state 0)) δ n) bound) :
    (∃ i, Reach P (state 0) (state i) ∧ ¬ guard (state i)) ∧
      ¬ ViabilityKernel P guard (state 0) := by
  obtain ⟨N, hN⟩ := cross
  have addMono : ∀ {x y}, M.le x y → M.le (M.add x δ) (M.add y δ) :=
    fun h => M.addLeAdd h (M.leRefl δ)
  obtain ⟨⟨i, _, path, out⟩, escape⟩ := boundedStorageEscape (P := P) M guard storage
    (fun s => M.le (storage (state 0)) (storage s)) state
    (incrementLevel M (storage (state 0)) δ) (fun v => M.add v δ) bound N
    (fun i _ => segment i) ⟨M.leRefl _, M.leRefl _⟩ addMono (fun _ => rfl)
    (fun i _ safe base _ => by
      have inc := gain i safe base
      have up : M.le (storage (state i)) (M.add (storage (state i)) δ) := by
        have h := M.addLeAdd (M.leRefl (storage (state i))) nonneg
        rwa [M.addZero] at h
      exact ⟨M.leTrans base (M.leTrans up inc), inc⟩)
    (fun i _ => cap (state i)) hN
  exact ⟨⟨i, path, out⟩, escape⟩

/-- 核内所有可达状态都守线。只要每个可达守线状态有一个增量至少为 `δ` 的后继，
就能在核内逐段累加至越界。越界期限显式给出，守卫可以不可判定。 -/
theorem uniformIncrementNotViable {S : Type u} {A : Type v} {V : Type w} {P : Process S A}
    (M : OrderedScale V) (guard : S → Prop) (storage : S → V) (s₀ : S) (δ bound : V)
    (gain : ∀ s, Reach P s₀ s → guard s →
      ∃ a t, P.step s a t ∧ M.le (M.add (storage s) δ) (storage t))
    (cap : ∀ s, guard s → M.le (storage s) bound)
    (cross : ∃ n, ¬ M.le (incrementLevel M (storage s₀) δ n) bound) :
    ¬ ViabilityKernel P guard s₀ := by
  intro kept
  have progress (n : Nat) : ∃ s, Reach P s₀ s ∧
      M.le (incrementLevel M (storage s₀) δ n) (storage s) := by
    induction n with
    | zero => exact ⟨s₀, Reach.refl _ _, M.leRefl _⟩
    | succ n ih =>
      obtain ⟨s, path, lower⟩ := ih
      obtain ⟨_, t, step, inc⟩ := gain s path (kept s path)
      exact ⟨t, path.trans (Reach.ofStep step), M.leTrans (M.addLeAdd lower (M.leRefl δ)) inc⟩
  obtain ⟨n, exceeds⟩ := cross
  obtain ⟨s, path, lower⟩ := progress n
  exact exceeds (M.leTrans lower (cap s (kept s path)))

/-- 确定更新 `f` 在守卫内有统一增量且有限次累加能越界，则初态在存续核外。 -/
theorem detUniformIncrementNotViable {S : Type u} {V : Type w}
    (M : OrderedScale V) (f : S → S) (guard : S → Prop) (storage : S → V)
    (s₀ : S) (δ bound : V)
    (gain : ∀ s, guard s → M.le (M.add (storage s) δ) (storage (f s)))
    (cap : ∀ s, guard s → M.le (storage s) bound)
    (cross : ∃ n, ¬ M.le (incrementLevel M (storage s₀) δ n) bound) :
    ¬ ViabilityKernel (detProcess f) guard s₀ :=
  uniformIncrementNotViable M guard storage s₀ δ bound
    (fun s _ h => ⟨(), f s, rfl, gain s h⟩) cap cross

/-- 分数 `n/(n + 1)` 严格增加并始终小于一。正分母使严格比较等价于交叉相乘。 -/
theorem strictFractionGrowthViable :
    ∃ p d : Nat → Nat, (∀ n, 0 < d n) ∧
      (∀ n, p n * d (n + 1) < p (n + 1) * d n) ∧
      ViabilityKernel (detProcess Nat.succ) (fun n => p n < d n) 0 := by
  refine ⟨id, Nat.succ, Nat.zero_lt_succ, fun n => ?_, fun n _ => Nat.lt_succ_self n⟩
  change n * ((n + 1) + 1) < (n + 1) * (n + 1)
  rw [Nat.mul_succ n (n + 1), Nat.succ_mul n (n + 1)]
  exact Nat.lt_succ_self _

end Dao.Core.Dissipation.StorageEscape
