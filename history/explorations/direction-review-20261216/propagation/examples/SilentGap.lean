import EchoMarkers

/-! There is room for the second send. But the first
arrival of any reflection word misses it, including words chosen
after seeing the first send or of unbounded finite length. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)

variable [FiniteDimensional ℝ V] {c : ℝ} (hc : 1 < c) {x y : ℝ × V}
local notation "send" => (signalOrder g e d)
local notation "Pth" => (flight p d 1)
local notation "Qth" => (flight p d 0)
local notation "Lab" => (marked p d 0)
local notation "Red" => (marked p d 1)
local notation "Blue" => (guide e c s '' Ioo 0 1)

open Menu

def Gap {X : Type*} (R D : X → X → Prop) (Q P B : Set X) (x : X) (n : ℕ) :=
  ∃ l h k, First R D Q (List.replicate n P) x l ∧
    First R D Q (List.replicate (n+1) P) x h ∧ First R D Q [B] x k ∧
    R h k ∧ ¬ R k h ∧ ∀ y, Tilted R Q P B x y ∨ Reversed R Q P B x y →
      ¬R y l ∧ ¬R h y

theorem Gap.misses {X : Type*} {R D : X → X → Prop} {Q P B : Set X} {x y : X} {n : ℕ}
    (m : Gap R D Q P B x n) (chain : ∀ {u v w : X}, R u v → R v w → R u w)
    (u : Tilted R Q P B x y ∨ Reversed R Q P B x y) : ¬Trigger R Q P B x y := by
  obtain ⟨_,_,_,a,b,c,j,_,k⟩ := m
  exact independent chain (first_seen a) (first_seen b) (first_seen c) (k y u).1 (k y u).2 j

include hc

theorem between {n : ℕ} (l : upTo s (c^2) n) (h : ¬upTo s (c^2) (n+1)) :
    ∀ᶠ t in 𝓝[>] 0, Gap send (Direct p d) Lab Red Blue ((Qth).path t) n := by
  filter_upwards [marker p d hc n,marker p d hc (n+1),early_checkpoint p d hc l,
    late_checkpoint p d hc h,blue_soon p d hc,each_word p d hc [true,false],
    each_word p d hc [false,true,false]] with t i j u v b f g
  have k := linearly p d j.1.1 b.1
  refine ⟨_,_,_,i.1.first,j.1.first,b.first,k.mpr j.2.1.le,fun z =>
    j.2.1.not_ge ((linearly p d b.1 j.1.1).mp z),?_⟩
  intro y test
  exact in_gap (R := send) (Q := Lab) (P := Red) (B := Blue)
    (fun {_ _ _} a b => a.join b) (fun {_ _} => lab_total p d)
    (i.2.2.1.beats f u.1) (i.2.2.2.beats g u.2)
    (f.beats j.2.2.1 v.1) (g.beats j.2.2.2 v.2) test

theorem no_trigger : ∃ z ∈ Lab, ∀ x ∈ Lab, send x z →
    ∀ y, Tilted send Lab Red Blue x y ∨ Reversed send Lab Red Blue x y →
      ¬ Trigger send Lab Red Blue x y := by
  obtain ⟨_,_,l,h⟩ := bracket (one_lt_pow₀ hc (by decide : 2 ≠ 0)) s
  rw [every_early p d]
  filter_upwards [between p d hc l h] with t i
  exact fun _ v => i.misses (fun {_ _ _} a b => a.join b) v

end
end Radar.Radiation.Signal
