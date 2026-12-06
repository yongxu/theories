import ScaleRenormalization.RenormalizationCore
import ScaleRenormalization.BilateralTower
import OpenCarrierEmergence.MultiAgentHistory
import QuantumShallowAdvantage.ClassicalLightCone
import PolyTimeOversight.DelegatedVerification

/-!
# Pillar 3 — One order on windows; frontier walls as split pairs
(`CrossScaleUnification.WindowOrder`)

A *window* is a map `q : S → Q` (or, more generally, an agreement relation) through which an
observer, monitor, policy, circuit output, query tree, or macro scale sees a state. Windows are
ordered by fibre inclusion: `q₂` is coarser than `q₁` when `q₁ s = q₁ t → q₂ s = q₂ t`. One kernel
theorem, `Becoming.Kernel.Modal.agree_refutes_closed_cert`, says that a predicate closed under a
window cannot be exact for a property the window splits. What is proved here:

1. **`fiberSplit_coarsen`, `readable_refine` (qualitative data processing):** a split pair stays
   split under every coarser window; a property readable through a coarser window is readable
   through every finer one (`Becoming.Kernel.Modal.reads_off_iff_fibers` in both directions).
2. **`rg_comp_preserves_fiberSplit`:** blindness persists up a renormalization tower: a fibre
   split at `R₁` is a fibre split of every composite `rg_comp R₂ R₁` (`RG1`).
3. **`lightCone_blind_to_split_target` (`BGK1`, #112):** a classical circuit output cannot be
   exact for any target that two light-cone-agreeing inputs split, by the kernel theorem applied
   to `QuantumShallowAdvantage.eval_closed_under_lightCone`.
4. **`lag_window_closed`, `lag_window_wall_via_kernel` (`WG1`, #110):** a window-`w` history
   policy's choice is closed under agreement on the last `d ≥ w` pairs; `WG1`'s lockstep wall is
   the kernel theorem at that window.
5. **`qtree_path_window_closed`, `qtree_path_window_wall_via_kernel` (`PTO1`, #121):** an adaptive
   query tree `t : QTree X`'s verdict is closed under agreement on `t.path`, so any target
   splitting two oracles that agree on `t.path o` refutes exactness of `t.run` via the kernel
   theorem.
6. **`sampleWindow`, `bilateralTower_window_coarsen`, `bilateralTower_preserves_fiberSplit`,
   `bilateralTower_originAligned_vs_unaligned` (`RG2`, #109):** a `ℤ`-indexed `BilateralTower`
   induces a monotone window chain along `readsDelta_cocycle`, propagating `FiberSplit` across
   arbitrarily coarse scales alongside the `OriginAligned` vs. unaligned IR boundary.

The finite-prefix firewall (`Becoming.FinitePrefixFirewall`) and the parameter firewall
(`Becoming.Kernel.Modal.paramIndep_iff_closed`: closure under the window `Prod.fst`) already route
through the same kernel theorem on `main`; they are not restated here.
-/

namespace CrossScaleUnification

open Becoming.Kernel.Modal
open ScaleRenormalization.RenormalizationCore

universe u v w

/-! ## 1. Qualitative data processing along the window order -/

/-- **A split pair stays split under every coarser window.** -/
theorem fiberSplit_coarsen {S : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {q₁ : S → Q₁} {q₂ : S → Q₂} {P : S → Prop}
    (hFactor : ∀ s t, q₁ s = q₁ t → q₂ s = q₂ t) (hSplit : FiberSplit q₁ P) :
    FiberSplit q₂ P := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hSplit
  exact ⟨x, y, hFactor x y hxy, hx, hy⟩

/-- **Readability passes to every finer window.** A property read off a coarser window `q₂` is
read off every window `q₁` whose fibres lie inside those of `q₂`. -/
theorem readable_refine {S : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {q₁ : S → Q₁} {q₂ : S → Q₂} {P : S → Prop}
    (hFactor : ∀ s t, q₁ s = q₁ t → q₂ s = q₂ t)
    (hRead : ∃ d : Q₂ → Prop, ∀ s, P s ↔ d (q₂ s)) :
    ∃ d : Q₁ → Prop, ∀ s, P s ↔ d (q₁ s) :=
  (reads_off_iff_fibers q₁ P).mpr fun s t h =>
    (reads_off_iff_fibers q₂ P).mp hRead s t (hFactor s t h)

/-- **Blindness persists up a renormalization tower.** A property splitting a fibre of `R₁.proj`
splits a fibre of the composite `rg_comp R₂ R₁`. -/
theorem rg_comp_preserves_fiberSplit {S₁ : Type u} {S₂ : Type v} {S₃ : Type w}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} {U₃ : Unfolding S₃}
    (R₂ : RGMorphism U₂ U₃) (R₁ : RGMorphism U₁ U₂) {P : S₁ → Prop}
    (hSplit : FiberSplit R₁.proj P) :
    FiberSplit (rg_comp R₂ R₁).proj P :=
  fiberSplit_coarsen (fun _ _ h => congrArg R₂.proj h) hSplit

/-! ## 2. `BGK1`: the light cone is a window -/

/-- **Light-cone blindness.** If two inputs agree on the backward light cone of output `j` and a
target `T` holds at one and fails at the other, no depth-`d`, fan-in-`K` classical circuit output
is exact for `T`. -/
theorem lightCone_blind_to_split_target {inBits outBits K d : Nat}
    (C : QuantumShallowAdvantage.ClassicalCircuit (Fin inBits) K (Fin outBits) d)
    (j : Fin outBits) {T : (Fin inBits → Bool) → Prop} {x x' : Fin inBits → Bool}
    (hAgree : ∀ i, i ∈ C.lightCone j → x i = x' i) (hYes : T x) (hNo : ¬ T x') :
    ¬ ∀ z, C.eval z j = true ↔ T z :=
  fun hExact =>
    (agree_refutes_closed_cert
        (Agree := fun z z' : Fin inBits → Bool => ∀ i, i ∈ C.lightCone j → z i = z' i)
        hAgree hYes hNo (fun z => C.eval z j = true)
        (QuantumShallowAdvantage.eval_closed_under_lightCone C j).1).2.2
      ⟨fun z hz => (hExact z).mpr hz, fun z hz => (hExact z).mp hz⟩

/-! ## 3. `WG1`: the bounded history is a window -/

/-- **A bounded-window policy's choice is closed under agreement on the last `d ≥ w` pairs.** -/
theorem lag_window_closed {Obs Act : Type} {w d : Nat}
    (π : OpenCarrierEmergence.HistoryPolicy Obs Act w) (hle : w ≤ d) (a : Act) :
    Closed (fun h₁ h₂ : List (Obs × Act) =>
        OpenCarrierEmergence.takePrefix d h₁ = OpenCarrierEmergence.takePrefix d h₂)
      (fun h => π.choose h = a) :=
  fun _ hx _ hAgree => (OpenCarrierEmergence.historyPolicy_lockstep π hle hAgree).symm.trans hx

/-- **`WG1`'s lockstep wall is the kernel theorem at the lag window.** Two histories agreeing on
their last `d` pairs that require distinct actions defeat every policy of window `w ≤ d`. -/
theorem lag_window_wall_via_kernel {Obs Act : Type} {w d : Nat}
    (π : OpenCarrierEmergence.HistoryPolicy Obs Act w) (hle : w ≤ d)
    {h₁ h₂ : List (Obs × Act)}
    (hAgree : OpenCarrierEmergence.takePrefix d h₁ = OpenCarrierEmergence.takePrefix d h₂)
    {a₁ a₂ : Act} (hne : a₁ ≠ a₂) :
    ¬ (π.choose h₁ = a₁ ∧ π.choose h₂ = a₂) :=
  fun hBoth =>
    (agree_refutes_closed_cert
        (Agree := fun x y : List (Obs × Act) =>
          OpenCarrierEmergence.takePrefix d x = OpenCarrierEmergence.takePrefix d y)
        (PropU := fun h => π.choose h = a₁)
        hAgree hBoth.1 (fun h => hne (h.symm.trans hBoth.2)) (fun h => π.choose h = a₁)
        (lag_window_closed π hle a₁)).2.2
      ⟨fun _ hu => hu, fun _ hu => hu⟩

/-! ## 4. `PTO1`: the adaptive query-tree path is a window -/

/-- **An adaptive `QTree`'s verdict is closed under agreement on its own query path.** -/
theorem qtree_path_window_closed {X : Type} (t : PolyTimeOversight.QTree X) (b : Bool) :
    Closed (fun o o' : X → Bool => ∀ x, x ∈ t.path o → o x = o' x)
      (fun o => t.run o = b) :=
  fun o ho o' hAgree => (PolyTimeOversight.QTree.run_eq_of_agree_on_path t o o' hAgree).symm.trans ho

/-- **`PTO1`'s query-tree blindness is the kernel theorem at the path window.** Any two oracles
agreeing on `t.path o₁` that split a target `T` refute exactness of `t.run`. -/
theorem qtree_path_window_wall_via_kernel {X : Type} (t : PolyTimeOversight.QTree X)
    {T : (X → Bool) → Prop} {o₁ o₂ : X → Bool}
    (hAgree : ∀ x, x ∈ t.path o₁ → o₁ x = o₂ x) (hYes : T o₁) (hNo : ¬ T o₂) :
    ¬ ∀ o, t.run o = true ↔ T o :=
  fun hExact =>
    (agree_refutes_closed_cert
        (Agree := fun o o' : X → Bool => ∀ x, x ∈ t.path o → o x = o' x)
        hAgree hYes hNo (fun o => t.run o = true)
        (qtree_path_window_closed t true)).2.2
      ⟨fun o ho => (hExact o).mpr ho, fun o ho => (hExact o).mp ho⟩

/-! ## 5. `RG2`: bilateral `ℤ`-indexed sampling towers in `WindowOrder` -/

/-- Window formed by sampling a trace `tr : Nat → α` along an increasing step map `f : Nat → Nat`. -/
def sampleWindow {α : Type u} (f : Nat → Nat) (tr : Nat → α) : Nat → α :=
  fun n => tr (f n)

/-- **Bilateral tower coarsening (`bilateralTower_window_coarsen`):** in any `BilateralTower`,
the composite sampling window at coarse scale `m` reading `d₁ + d₂` steps ahead factors through
the intermediate scale `m + d₁` reading `d₂` steps ahead via `readsDelta_cocycle`. -/
theorem bilateralTower_window_coarsen {F C : Type} [DecidableEq F]
    {α : Type u} (T : ScaleRenormalization.BilateralTower.BilateralTower F C)
    (m : Int) (d₁ d₂ : Nat) (tr₁ tr₂ : Nat → α)
    (hEq : sampleWindow (T.readsDelta (m + Int.ofNat d₁) d₂) tr₁ =
      sampleWindow (T.readsDelta (m + Int.ofNat d₁) d₂) tr₂) :
    sampleWindow (T.readsDelta m (d₁ + d₂)) tr₁ =
      sampleWindow (T.readsDelta m (d₁ + d₂)) tr₂ := by
  funext s
  change tr₁ (T.readsDelta m (d₁ + d₂) s) = tr₂ (T.readsDelta m (d₁ + d₂) s)
  rw [T.readsDelta_cocycle m d₁ d₂ s]
  exact congrFun hEq (T.readsDelta m d₁ s)

/-- **Blindness persists down a bilateral `ℤ`-indexed tower (`bilateralTower_preserves_fiberSplit`):**
a trace property splitting a fibre of the intermediate sampling window remains split at every
coarser scale `m`. -/
theorem bilateralTower_preserves_fiberSplit {F C : Type} [DecidableEq F]
    {α : Type u} (T : ScaleRenormalization.BilateralTower.BilateralTower F C)
    (m : Int) (d₁ d₂ : Nat) {P : (Nat → α) → Prop}
    (hSplit : FiberSplit (sampleWindow (T.readsDelta (m + Int.ofNat d₁) d₂)) P) :
    FiberSplit (sampleWindow (T.readsDelta m (d₁ + d₂))) P :=
  fiberSplit_coarsen (bilateralTower_window_coarsen T m d₁ d₂) hSplit

/-- **Bilateral tower boundary joined to `WindowOrder`:** combines `BilateralTower`'s
`OriginAligned` vs. unaligned IR ceiling boundary with downward window coarsening along `ℤ`. -/
theorem bilateralTower_originAligned_vs_unaligned :
    (∀ {F C : Type} [DecidableEq F] (T : ScaleRenormalization.BilateralTower.BilateralTower F C)
      {α : Type} (m : Int) (d₁ d₂ : Nat) {P : (Nat → α) → Prop},
      FiberSplit (sampleWindow (T.readsDelta (m + Int.ofNat d₁) d₂)) P →
      FiberSplit (sampleWindow (T.readsDelta m (d₁ + d₂))) P) ∧
    (∀ {F C : Type} [DecidableEq F] (T : ScaleRenormalization.BilateralTower.BilateralTower F C),
      T.OriginAligned → ∀ m n c, (T.web m).level 0 c = (T.web n).level 0 c) ∧
    (∀ B : Nat,
      B < Becoming.count (Becoming.steps 0 (B + 1))
        (Becoming.fall fun t =>
          (ScaleRenormalization.BilateralTower.shiftBilateralTower.web (Int.ofNat (B + 1))).stock
            (ScaleRenormalization.BilateralTower.shiftStand (B + 1) t) t)) :=
  by refine ⟨?_,
      ScaleRenormalization.BilateralTower.bilateral_tower_complete_boundary.2.1,
      ScaleRenormalization.BilateralTower.bilateral_tower_complete_boundary.2.2⟩
     intro F C _ T α m d₁ d₂ P hSplit
     exact bilateralTower_preserves_fiberSplit T m d₁ d₂ hSplit

end CrossScaleUnification
