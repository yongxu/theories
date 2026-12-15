import PanelState
import ServiceWindow

/-!
# PanelDecision: Exact Agreement Between Online Panel Readout and Backup Controller

Shows that for every anchored `Expansion` background `B`, `update5` signal assignment `v`,
and online `Panel V` tracking the pre-repair state via `Fits B P v x m`, the local panel readout
`answer P v d m` agrees with `operate B v x d` on every physically available controllable event
`d` in `watched T` (`first`, `second`, or `fixup T`), without any extra runtime inputs.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T V : Type u}

theorem gated_invariants (B : Background T)
    {gate : Cut B.grow → Node (Plus T) → Prop}
    (run : Backup B (immediate B.grow.model) (outputs B.grow.model) gate)
    {x : Cut B.grow} (hx : (gated B.grow.model gate).Reach B.grow.world.root x) :
    (B.grow.model.seen x (.inr second) → B.grow.model.seen x (.inr report)) ∧
      (B.grow.model.seen x (fixup T) →
        ∃ c, EitherAct (.inr first) (.inr second) c ∧ B.grow.model.seen x c) := by
  induction hx with
  | refl =>
    exact ⟨fun h => by simp [B.grow.model.empty] at h,
      fun h => by simp [B.grow.model.empty] at h⟩
  | @tail y z hy hstep ih =>
    rcases hstep with ⟨e, hadd, hge⟩
    refine ⟨?_, ?_⟩
    · intro hz2
      rcases (hadd.seen (.inr second)).mp hz2 with hy2 | he
      · exact (hadd.seen (.inr report)).mpr (Or.inl (ih.1 hy2))
      · rcases (run.2.safe y hy e z hadd hge).1 (Or.inr he.symm) with ⟨he1, _⟩ | ⟨_, hdisp⟩
        · exact False.elim (B.reserve.distinct (he.trans he1).symm)
        · exact (hadd.seen (.inr report)).mpr (Or.inl hdisp.1)
    · intro hzf
      rcases (hadd.seen (fixup T)).mp hzf with hyf | he
      · rcases ih.2 hyf with ⟨c, hc, hyc⟩
        exact ⟨c, hc, (hadd.seen c).mpr (Or.inl hyc)⟩
      · rcases has_commitment ((run.2.safe y hy e z hadd hge).2 he.symm) with ⟨c, hc, hyc⟩
        exact ⟨c, hc, (hadd.seen c).mpr (Or.inl hyc)⟩

private theorem disputed_iff_marked (B : Background T) (x : Cut B.grow) :
    disputed B.grow.model (.inr report) (.inr review) x ↔
      marked B x report = true ∧ marked B x review ≠ true := by
  constructor
  · rintro ⟨hq, hns⟩
    exact ⟨(marked_iff B x report).mpr hq, fun hs => hns ((marked_iff B x review).mp hs)⟩
  · rintro ⟨hq, hns⟩
    exact ⟨(marked_iff B x report).mp hq, fun hs => hns ((marked_iff B x review).mpr hs)⟩

private theorem marked_eq_false (B : Background T) {x : Cut B.grow} {e : EndPoint}
    (h : ¬B.grow.model.seen x (.inr e)) : marked B x e = false := by
  cases hm : marked B x e
  · rfl
  · exact False.elim (h ((marked_iff B x e).mp hm))

variable (B : Background T) {P : Panel V} {v : Node (Plus T) → Letter.{u}}

/-- On every physically available controllable event `d` (`first`, `second`, or `fixup T`),
the online panel readout `answer P v d m` coincides with `operate B v x d` whenever `m` fits `x`. -/
theorem Background.read_back (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) update5 v)
    {x : Cut B.grow} {m : V} (hf : Fits B P v x m) {d : Node (Plus T)}
    (ctl : watched T d) (av : Available B.grow.model d x) :
    operate B v x d ↔ answer P v d m := by
  have run : Backup B (immediate B.grow.model) (outputs B.grow.model) (operate B v) :=
    B.implements trim hv
  have hinv := gated_invariants B run hf.1
  rcases ctl with hd | rfl
  · have ho : Offer B.grow.model (EitherAct (.inr first) (.inr second)) x d := ⟨hd, av⟩
    have hnoAct : Unspent B.grow.model (EitherAct (.inr first) (.inr second)) x :=
      Offer.empty B.grow.exclusive ho
    have hnfix : ¬B.grow.model.seen x (fixup T) := fun hfx => by
      rcases hinv.2 hfx with ⟨c, hc, hxc⟩
      exact hnoAct c hxc hc
    have hnoFix : Unspent B.grow.model (fun e => e = fixup T) x :=
      fun _ hxe he => hnfix (he ▸ hxe)
    have hm : m = summary B P x := hf.2 hnfix
    have hma : marked B x first = false :=
      marked_eq_false B fun h => hnoAct (.inr first) h (Or.inl rfl)
    have hmb : marked B x second = false :=
      marked_eq_false B fun h => hnoAct (.inr second) h (Or.inr rfl)
    have hrun := run.at_offer B.grow.exclusive (fun _ _ _ => wanted_unique) ho hnoFix
    rcases B.grow.five hv with ⟨hv1, hv2, _, _⟩
    rcases hd with rfl | rfl
    · rw [hrun, answer, hm, summary, hv1, hma, hmb, P.takeA]
      constructor
      · rintro (⟨_, hnd⟩ | ⟨hab, _⟩)
        · exact fun h => hnd ((disputed_iff_marked B x).mpr h)
        · exact False.elim (B.reserve.distinct hab)
      · intro hnd
        exact Or.inl ⟨rfl, fun h => hnd ((disputed_iff_marked B x).mp h)⟩
    · rw [hrun, answer, hm, summary, hv2, hma, hmb, P.takeB]
      constructor
      · rintro (⟨hba, _⟩ | ⟨_, hdisp⟩)
        · exact False.elim (B.reserve.distinct hba.symm)
        · exact (disputed_iff_marked B x).mp hdisp
      · intro h
        exact Or.inr ⟨rfl, (disputed_iff_marked B x).mpr h⟩
  · have hnfix : ¬B.grow.model.seen x (fixup T) := by
      rcases av with ⟨_, _, hn, _⟩
      exact hn
    have hm : m = summary B P x := hf.2 hnfix
    have hgate := (gate_repair_iff run B.grow.exclusive B.reserve.readyR hf.1 hnfix).trans
      (B.reserve.not_settled_iff av)
    have hab : ¬(marked B x first = true ∧ marked B x second = true) := by
      rintro ⟨ha, hb⟩
      exact B.reserve.distinct
        (B.grow.exclusive x (.inr first) (.inr second) (Or.inl rfl) (Or.inr rfl)
          ((marked_iff B x first).mp ha) ((marked_iff B x second).mp hb))
    have hbq : marked B x second = true → marked B x report = true := fun hb =>
      (marked_iff B x report).mpr (hinv.1 ((marked_iff B x second).mp hb))
    rw [hgate, answer, hm, summary, (B.codes hv).1,
      P.pay (marked B x first) (marked B x second) (marked B x report) (marked B x review) hab hbq]
    constructor
    · rintro (⟨ha, hdisp⟩ | ⟨hb, hndisp⟩)
      · exact Or.inl ⟨(marked_iff B x first).mpr ha, (disputed_iff_marked B x).mp hdisp⟩
      · exact Or.inr ⟨(marked_iff B x second).mpr hb,
          fun h => hndisp ((disputed_iff_marked B x).mpr h)⟩
    · rintro (⟨ha, hdisp⟩ | ⟨hb, hndisp⟩)
      · exact Or.inl ⟨(marked_iff B x first).mp ha, (disputed_iff_marked B x).mpr hdisp⟩
      · exact Or.inr ⟨(marked_iff B x second).mp hb,
          fun h => hndisp ((disputed_iff_marked B x).mp h)⟩

end Intrinsic.Repair.Expansion
