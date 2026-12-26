import Dao.Core.Dissipation.QuasiMetric

/-!
# 过程的逐时包络

**Main theorem.** `envelopeCert`: 若单调更新控制每个容许步且预算覆盖该更新，则逐时上界构成加钟过程的存续证书。

把时刻写入状态，逐时上界就成为一个守卫。过程、误差读数和单调更新均可随时刻变化。
-/

namespace Dao.Core.Dissipation.TimeEnvelope

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Dissipation.QuasiMetric

universe u v w
variable {S : Type u} {A : Type v} {V : Type w}

/-- 第 `n` 步采用过程 `P n`，同时把时钟推进一格。 -/
def timedProcess (P : Nat → Process S A) : Process (Nat × S) A where
  step x a y := y.1 = x.1 + 1 ∧ (P x.1).step x.2 a y.2

/-- 单调更新控制每个容许步，预算覆盖该更新，则逐时包络本身是存续证书。 -/
theorem envelopeCert (P : Nat → Process S A) (le : V → V → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (e : Nat → S → V) (g : Nat → V → V) (b : Nat → V)
    (mono : ∀ n {x y}, le x y → le (g n x) (g n y))
    (stepBound : ∀ n s a s', (P n).step s a s' → le (e (n + 1) s') (g n (e n s)))
    (budget : ∀ n, le (g n (b n)) (b (n + 1))) :
    let guard := fun x : Nat × S => le (e x.1 x.2) (b x.1)
    ViabilityCert (timedProcess P) guard guard := by
  refine ⟨fun _ h => h, ?_⟩
  rintro ⟨n, s⟩ a ⟨_, s'⟩ ⟨rfl, step⟩ inside
  exact trans (stepBound n s a s' step) (trans (mono n inside) (budget n))

/-- 把运行加上时钟，由证书入核，得到每一时刻的上界。 -/
theorem envelopeRun {P : Nat → Process S A} {guard : Nat × S → Prop}
    (cert : ViabilityCert (timedProcess P) guard guard)
    (state : Nat → S) (act : Nat → A)
    (steps : ∀ n, (P n).step (state n) (act n) (state (n + 1)))
    (initial : guard (0, state 0)) (n : Nat) : guard (n, state n) :=
  let run : Run (timedProcess P) :=
    ⟨fun t => (t, state t), act, fun t => ⟨rfl, steps t⟩⟩
  ViabilityKernel.run run (cert.kernel initial) n

/-- 固定半径且一步预算不超过该半径时，包络就是原来的收缩次水平集。 -/
theorem constantSublevelCert {M : OrderedScale V} (B : ContractiveSublevel M S A) :
    let guard := fun x : Nat × S => B.coneSet x.2
    ViabilityCert (timedProcess fun _ => B.proc) guard guard :=
  ⟨fun _ h => h, fun x a y step inside => B.closed x.2 inside y.2 ⟨a, step.2⟩⟩

end Dao.Core.Dissipation.TimeEnvelope
