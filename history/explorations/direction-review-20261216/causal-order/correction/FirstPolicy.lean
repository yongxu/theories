import ReplaySimulation

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

/-- Monotonicity of finite replay reachability with respect to inclusion of available messages. -/
private theorem echoes_mono {M V : Type u} {step : M → V → V} {ls₁ ls₂ : List M}
    (hsub : ∀ m, m ∈ ls₁ → m ∈ ls₂) {u v : V} (h : Echoes step ls₁ u v) :
    Echoes step ls₂ u v := by
  induction h with
  | same => exact Echoes.same _
  | add _ hm ih => exact Echoes.add ih (hsub _ hm)

private theorem learn_eq_self {M : Type u} {m : M} {v : List M} (hm : m ∈ v) :
    learn m v = v := by
  rw [learn, if_pos hm]

private theorem mem_learn_self {M : Type u} (m : M) (v : List M) :
    m ∈ learn m v := by
  by_cases hm : m ∈ v
  · rw [learn, if_pos hm]
    exact hm
  · rw [learn, if_neg hm]
    exact List.mem_cons.mpr (Or.inl rfl)

private theorem mem_learn_of_mem {M : Type u} {m x : M} {v : List M} (hx : x ∈ v) :
    x ∈ learn m v := by
  by_cases hm : m ∈ v
  · rw [learn, if_pos hm]
    exact hx
  · rw [learn, if_neg hm]
    exact List.mem_cons.mpr (Or.inr hx)

private theorem learn_absorbs {M : Type u} (ls v : List M) :
    ∃ w, Echoes (@learn M) ls v w ∧ ∀ m, m ∈ ls → m ∈ w := by
  induction ls with
  | nil =>
    exact ⟨v, Echoes.same v, fun _ hm => by cases hm⟩
  | cons a ms ih =>
    rcases ih with ⟨w, hvw, hms⟩
    refine ⟨learn a w, ?_, ?_⟩
    · have hvw' : Echoes (@learn M) (a :: ms) v w :=
        echoes_mono (fun _ hx => List.mem_cons.mpr (Or.inr hx)) hvw
      exact Echoes.add hvw' (List.mem_cons.mpr (Or.inl rfl))
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact mem_learn_self _ w
      · exact mem_learn_of_mem (hms m hm')

private theorem echoes_learn_eq {M : Type u} {ls w u : List M}
    (hmem : ∀ m, m ∈ ls → m ∈ w) (hwu : Echoes (@learn M) ls w u) : u = w := by
  revert hmem
  induction hwu with
  | same =>
    intro _
    rfl
  | add _ hm ih =>
    intro hmem
    rw [ih hmem]
    exact learn_eq_self (hmem _ hm)

/-- First-receipt memory `learn` is recoverable under finite replay: replaying every message in
`ls` once reaches a state containing all of `ls`, on which any further replay from `ls` is
idempotent. -/
theorem learn_recoverable (M : Type u) : Recoverable (@learn M) := by
  intro ls v
  rcases learn_absorbs ls v with ⟨w, hvw, hmem⟩
  refine ⟨w, hvw, fun u hwu => ?_⟩
  rw [echoes_learn_eq hmem hwu]
  exact Echoes.same w

variable {S E V M : Type u} {D : System S} {B : Type}
variable {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

/-- Any recoverable controller that satisfies `Serves` yields—without appealing to a pre-known
gating oracle—a policy depending only on the first-receipt list `learn` that still satisfies
`Serves`. This preserves the `Serves` guarantee only; it need not preserve step-by-step choices
nor reduce the number of memory states. -/
theorem Serves.to_firsts (ok : Serves H K supply route step init pick) (hr : Recoverable step) :
    ∃ f : List M → B, Serves H K supply route learn [] f := by
  rcases hr.representative init with ⟨reprV, hstart, hmore⟩
  have h : Simulates step init pick (pick ∘ reprV) (fun ls v => reprV ls = v) :=
    { start := hstart
      agrees := fun _ _ hv => congrArg pick hv
      more := fun ls v hv _ m => by
        rw [← hv]
        exact ⟨reprV (learn m ls), hmore ls m, rfl⟩ }
  exact ⟨pick ∘ reprV, h.transfer ok⟩

/-- Finite-state controllers are recoverable, so any finite-state serving controller yields a
first-receipt policy preserving `Serves` (though not necessarily step-by-step choices or state
count). Note that when the message alphabet `M` is infinite, `List M` itself is not necessarily
finite; finiteness here is only a sufficient condition via recoverability. -/
theorem Serves.finite_first (ok : Serves H K supply route step init pick)
    (fin : FinitePred (fun _ : V => True)) :
    ∃ f : List M → B, Serves H K supply route learn [] f :=
  ok.to_firsts (finite_returns step fin)

/-- Existence of a recoverable serving controller is equivalent to existence of a first-receipt
serving policy. When `M` is infinite, first-receipt memory need not be finite-state, and moving to
`learn` preserves only `Serves` rather than step-by-step choices or state count; recoverability is
a sufficient condition characterizing the recoverable class, without claiming necessity for
non-recoverable controllers or claiming that the policy learns the mandate. -/
theorem recoverable_iff :
    (∃ (W : Type u) (push : M → W → W) (start : W) (sel : W → B),
      Recoverable push ∧ Serves H K supply route push start sel) ↔
      ∃ f : List M → B, Serves H K supply route learn [] f := by
  constructor
  · rintro ⟨_, _, _, _, hr, ok⟩
    exact ok.to_firsts hr
  · rintro ⟨f, ok⟩
    exact ⟨List M, @learn M, [], f, learn_recoverable M, ok⟩

end Intrinsic.Repair.Receipt
