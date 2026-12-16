import CountSequence
import EchoMachine
import TrainReadout

/-! A trace is tied to single continuous red and blue
trains, not to independently chosen paths. At every blue return,
the last completed red event is strictly before it and the next
one strictly later. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Memory
open Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X}
  {x y : X} {N : ℕ} {k : ℕ → ℕ}

def Before (R : X → X → Prop) (x y : X) := R x y ∧ ¬R y x

def Trace (R D : X → X → Prop) (Q P B : Set X) (x y : X) (N : ℕ) (k : ℕ → ℕ) :=
  0 < N ∧ ∃ u v,
    Train R D Q P x u (cumulative k N+1) ∧ Train R D Q B x v N ∧ v N = y ∧
    ∀ j ∈ Icc 1 N, Before R (u (cumulative k j)) (v j) ∧
      Before R (v j) (u (cumulative k j + 1))

theorem rising (k : ℕ → ℕ) : Monotone (cumulative k) :=
  monotone_nat_of_le_succ (fun i => by rw [cumulative];omega)

theorem Trace.counts (a : Trace R D Q P B x y N k)
    (chain : ∀ {u v w : X}, R u v → R v w → R u w) {j : ℕ} (h : j ∈ Icc 1 N) :
    CountAt R Q P B x j (cumulative k j) := by
  obtain ⟨l,_,_,g,b,_,w⟩ := a
  have o := w _ h
  have p := (w N ⟨l,le_rfl⟩).2.2
  exact (g.tally (R := R) chain b p h.2).mpr ⟨rising k h.2,o.1.1,fun _ => o.2.2⟩

theorem Trace.unique (a : Trace R D Q P B x y N k)
    (chain : ∀ {u v w : X}, R u v → R v w → R u w)
    {g : ℕ → ℕ} {z : X} (b : Trace R D Q P B x z N g) :
    ∀ i < N, k i = g i := by
  have l (i : ℕ) (t : i ≤ N) : cumulative k i = cumulative g i := by
    cases i with
    | zero => rfl
    | succ i =>
      have h : i+1 ∈ Icc 1 N := ⟨Nat.zero_lt_succ _,t⟩
      exact (a.counts chain h).only (R := R) chain (b.counts chain h)
  intro i h
  have j := l (i+1) h
  rw [cumulative,cumulative,l i h.le] at j
  exact Nat.add_left_cancel j

end Memory
end
end Radar.Radiation.Signal
