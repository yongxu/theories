import ForcedNotice

/-!
# TwoClocks: Separating Global Step Lag from Causal-Chain Lag

Distinguishes global one-step reading lag (`aged I C 1`) from one-step causal-chain lag
(`chainLag I C 1`) at an available action `d` without enumerating states:
- `Duplicate`: two distinct seen events visible to `d` along `C` emit the same report `p`.
- `counted_one`: under global one-step lag `aged I C 1`, a report `p` appears in every admissible
  reading iff it is either `forced` under `chainLag I C 1` or backed by a `Duplicate` pair.
- `counted_sink`: when every event visible along `C` is causally maximal (a sink), mandatory
  visibility under `aged I C 1` coincides with `Duplicate`, whereas `chainLag I C 1` forces no
  report at all.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Two distinct events already seen at `x` and visible to `d` along `C` emit the same report `p`. -/
def Duplicate (I : Feed H) (C : E → E → Prop) (x : S) (d : E) (p : Report.{u}) : Prop :=
  ∃ e f, e ≠ f ∧ C e d ∧ H.seen x e ∧ I.view e = p ∧ C f d ∧ H.seen x f ∧ I.view f = p

/-- At an available action `d`, a report `p` is present in every reading within one global step
(`aged I C 1`) iff it is either `forced` under causal-chain lag `1` or produced by two distinct
visible events (`Duplicate`). -/
theorem counted_one (I : Feed H) (C : E → E → Prop) {x : S} {d : E} (a : Available H d x)
    (p : Report.{u}) :
    (∀ o, aged I C 1 x d o → o.2 p) ↔ forced I C 1 x d p ∨ Duplicate I C x d p := by
  constructor
  · intro hall
    by_cases hf : forced I C 1 x d p
    · exact Or.inl hf
    · have hcur : aged I C 1 x d (observation I C x d) := by
        rw [aged_one]
        exact Or.inl rfl
      rcases hall _ hcur with ⟨e, hed, hxe, hve⟩
      have hnprec : ¬ H.net.prec e d := fun hprec => hf ⟨e, hed, Or.inl hprec, hve⟩
      have hmax : ∀ c, H.net.prec e c → ¬ H.seen x c :=
        fun c hec hxc => hf ⟨e, hed, Or.inr ⟨c, hec, hxc⟩, hve⟩
      have hdown : Down H.net (fun c => H.seen x c ∧ c ≠ e) := by
        intro _ c₂ hc₁₂ hc₂
        exact ⟨H.down x hc₁₂ hc₂.1, fun hEq => hmax c₂ (hEq ▸ hc₁₂) hc₂.1⟩
      rcases H.realize x (fun c => H.seen x c ∧ c ≠ e) (fun _ hc => hc.1) hdown with ⟨z, hz⟩
      have hstep : D.step z x := by
        refine (H.step_iff z x).mpr ⟨e, fun hze => ((hz e).mp hze).2 rfl, fun c => ⟨?_, ?_⟩⟩
        · intro hxc
          by_cases hce : c = e
          · exact Or.inr hce
          · exact Or.inl ((hz c).mpr ⟨hxc, hce⟩)
        · rintro (hzc | rfl)
          · exact ((hz c).mp hzc).1
          · exact hxe
      have hrx : Ready H.net (H.seen x) d :=
        let ⟨_, h⟩ := a
        AddsOne.ready h
      have hrz : Ready H.net (H.seen z) d :=
        ⟨fun hzd => hrx.1 ((hz d).mp hzd).1,
         fun c hcd => (hz c).mpr ⟨hrx.2 c hcd, fun hce => hnprec (hce ▸ hcd)⟩⟩
      rcases (available_iff hrx).mp a with ⟨w, hxw, hdw⟩
      have haz : Available H d z :=
        (available_iff hrz).mpr ⟨w, (Reach.ofStep hstep).trans hxw, hdw⟩
      have hz_aged : aged I C 1 x d (observation I C z d) := by
        rw [aged_one]
        exact Or.inr ⟨z, hstep, haz, rfl⟩
      rcases hall _ hz_aged with ⟨f, hfd, hzf, hvf⟩
      rcases (hz f).mp hzf with ⟨hxf, hfe⟩
      exact Or.inr ⟨e, f, hfe.symm, hed, hxe, hve, hfd, hxf, hvf⟩
  · rintro (hf | ⟨e, f, hne, hed, hxe, hve, hfd, hxf, hvf⟩) o ho
    · exact (forced_iff I C 1 a p).mpr hf o (aged_chain ho)
    · rw [aged_one] at ho
      rcases ho with rfl | ⟨z, hstep, _, rfl⟩
      · exact ⟨e, hed, hxe, hve⟩
      · rcases (H.step_iff z x).mp hstep with ⟨g, _, hg⟩
        rcases (hg e).mp hxe with hze | rfl
        · exact ⟨e, hed, hze, hve⟩
        · rcases (hg f).mp hxf with hzf | hfg
          · exact ⟨f, hfd, hzf, hvf⟩
          · exact False.elim (hne hfg.symm)

/-- When every event visible along `C` is causally maximal (a sink), mandatory visibility under
global one-step lag `aged I C 1` coincides with `Duplicate`, while causal-chain lag `chainLag I C 1`
forces no report. -/
theorem counted_sink (I : Feed H) (C : E → E → Prop)
    (sinks : ∀ e d, C e d → ∀ f, ¬H.net.prec e f)
    {x : S} {d : E} (a : Available H d x) (p : Report.{u}) :
    ((∀ o, aged I C 1 x d o → o.2 p) ↔ Duplicate I C x d p) ∧
    ¬ (∀ o, chainLag I C 1 x d o → o.2 p) := by
  have hbare : chainLag I C 1 x d (bare (I.view d)) := sinks_bare I sinks 0 a
  have hnot : ¬ (∀ o, chainLag I C 1 x d o → o.2 p) := fun hall => hall _ hbare
  have hnf : ¬ forced I C 1 x d p := fun hf => hnot ((forced_iff I C 1 a p).mpr hf)
  refine ⟨?_, hnot⟩
  rw [counted_one I C a p]
  exact ⟨fun h => h.resolve_left hnf, Or.inr⟩

end Intrinsic.Repair
