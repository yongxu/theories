import ScaleRenormalization.RenormalizationCore
import OpenCarrierEmergence.MultiAgentHistory
import QuantumShallowAdvantage.ClassicalLightCone

/-!
# Pillar 3 — One order on windows; frontier walls as split pairs
(`CrossScaleUnification.WindowOrder`)

A *window* is a map `q : S → Q` (or, more generally, an agreement relation) through which an
observer, monitor, policy, circuit output, or macro scale sees a state. Windows are ordered by
fibre inclusion: `q₂` is coarser than `q₁` when `q₁ s = q₁ t → q₂ s = q₂ t`. One kernel theorem,
`Becoming.Kernel.Modal.agree_refutes_closed_cert`, says that a predicate closed under a window
cannot be exact for a property the window splits. What is proved here:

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

end CrossScaleUnification
