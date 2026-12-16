import AnonymousMessages

/-!
# PreserveInputs: Invariance of Immediate Anonymous Signals Under Past-Preserving Maps

- `PastMap p H f` embeds a source precedence relation `p` into a causal presentation `H`
  so that strict causal precedence is reflected and every strict predecessor of `f j`
  already lies in the image of `f` (unrelated events and successors may still exist).
- `PastMap.cover` characterizes immediate predecessors of `f j` purely in terms of `p`.
- `PastMap.same` proves by well-founded causal induction that any two presentations
  realizing `p` via `PastMap` produce identical immediate anonymous signals at corresponding
  events, without assigning identities to events.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E T F N M : Type u} {D : System S} {D' : System T}
  {H : Presentation D E} {K : Presentation D' F}

/-- A map `f : N → E` faithfully reflecting `p` into `H.net.prec` with no extra strict
predecessors outside the image of `f`. -/
structure PastMap (p : N → N → Prop) (H : Presentation D E) (f : N → E) : Prop where
  reflects : ∀ i j, H.net.prec (f i) (f j) ↔ p i j
  full : ∀ j e, H.net.prec e (f j) → ∃ i, f i = e

variable {p : N → N → Prop} {f : N → E} {g : N → F}

/-- Immediate (covering) predecessors of `f j` in `H` correspond exactly to `p`-covers of `j`. -/
theorem PastMap.cover (h : PastMap p H f) (j : N) (e : E) :
    (immediate H).input e (f j) ↔ ∃ i, f i = e ∧ p i j ∧ ∀ k, p i k → ¬ p k j := by
  constructor
  · rintro ⟨he, hno⟩
    rcases h.full j e he with ⟨i, rfl⟩
    refine ⟨i, rfl, (h.reflects i j).mp he, fun k hik hkj => ?_⟩
    exact hno (f k) ((h.reflects i k).mpr hik) ((h.reflects k j).mpr hkj)
  · rintro ⟨i, rfl, hij, hno⟩
    refine ⟨(h.reflects i j).mpr hij, fun d hid hdj => ?_⟩
    rcases h.full j d hdj with ⟨k, rfl⟩
    exact hno k ((h.reflects i k).mp hid) ((h.reflects k j).mp hdj)

/-- Two presentations preserving the same strict past graph `p` yield identical immediate
anonymous signals at corresponding nodes `f i` and `g i`. -/
theorem PastMap.same (a : PastMap p H f) (b : PastMap p K g) {up : (M → Prop) → M}
    {v : E → M} {w : F → M}
    (hv : Signals (immediate H) up v) (hw : Signals (immediate K) up w) (i : N) :
    v (f i) = w (g i) := by
  refine (prec_wf H).induction
    (C := fun e => ∀ j, f j = e → v (f j) = w (g j)) (f i) ?_ i rfl
  intro e ih j hje
  subst hje
  rw [hv (f j), hw (g j)]
  apply congrArg up
  funext m
  apply propext
  constructor
  · rintro ⟨d, hdj, rfl⟩
    rcases (a.cover j d).mp hdj with ⟨k, rfl, hkj, hno⟩
    refine ⟨g k, (b.cover j (g k)).mpr ⟨k, rfl, hkj, hno⟩, ?_⟩
    exact (ih (f k) ((a.reflects k j).mpr hkj) k rfl).symm
  · rintro ⟨d, hdj, rfl⟩
    rcases (b.cover j d).mp hdj with ⟨k, rfl, hkj, hno⟩
    refine ⟨f k, (a.cover j (f k)).mpr ⟨k, rfl, hkj, hno⟩, ?_⟩
    exact ih (f k) ((a.reflects k j).mpr hkj) k rfl

end

end Intrinsic.Repair
