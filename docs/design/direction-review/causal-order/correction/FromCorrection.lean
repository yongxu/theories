import JoinedSwitch
import ForcedBounds
import IntrinsicStream
import PublicRelease

/-!
# FromCorrection: End-to-End Downstream Switching from a Gate-Free Upstream Machine

Connects any gate-free upstream controller satisfying `Meets` (local safety and service along
finite prefixes, with independent external duplicate resends) to downstream residual switching
(`Switches`) on `L` onward to `replace`, gated by whether `job T` has actually occurred:
- `Background.installed_iff`: characterizes `Switches` over `publish out` as `out (job T)` being
  distinct from all four receipt outputs (`first`, `second`, `report`, `review`) together with
  `Receipt.Preserves L replace`.
- `Background.no_plain`: rules out any plain set-updated immediate-predecessor readout
  `fun e => send (v e)` over `publish`.
- `Background.with_ports`: shows that the representation-free sink readout `terminal B.grow.model v`
  (combining `convey (v e)` with the local multi-port flag `wireFlag`) reduces `Switches` to
  `Receipt.Preserves L replace` alone.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint Receipt

universe u

variable {T V U : Type u}

/-- Any gate-free upstream controller satisfying `Meets` on an anchored background enables
downstream residual switching of `L` to `replace` for `seen · (job T)` over `publish out` iff
`out (job T)` is distinct from all four receipt outputs and `replace` preserves `L` onward. -/
theorem Background.installed_iff (B : Background T) (trim : Anchored B)
    {dup : Node (Plus T) → Prop} {push : Node (Plus T) → V → V}
    {ask : Node (Plus T) → V → Prop} {start : V}
    (ok : Meets B dup push ask start)
    {L : System U} (prod : Receipt.Productive L L.root) (replace : U → U → Prop)
    {W : Type u} (out : Node (Plus T) → W) :
    Switches B.grow.model (watched T) dup push ask start (publish out) L replace
      (fun x => B.grow.model.seen x (job T)) ↔
      (out (job T) ≠ out (.inr first) ∧ out (job T) ≠ out (.inr second) ∧
        out (job T) ≠ out (.inr report) ∧ out (job T) ≠ out (.inr review)) ∧
      Receipt.Preserves L replace := by
  rcases signals_exist (immediate B.grow.model) update5.{u} with ⟨v, hv⟩
  have run := B.implements trim hv
  rcases (B.meets_iff trim hv dup push ask start).mp ok with ⟨_, h0, read, rep⟩
  rcases B.delivery run with ⟨_, _, _, _, _, _, _, _, l, t⟩
  have happens : ∃ x, (gated B.grow.model (operate B v)).Reach B.grow.world.root x ∧
      B.grow.model.seen x (job T) :=
    ⟨l, t.reached, t.perform.2.2⟩
  rw [switches_iff (route := publish out) (L := L) (replace := replace)
    (want := fun x => B.grow.model.seen x (job T)) read (fun _ _ h => Or.inl h) rep h0,
    resume_criterion (route := publish out) (replace := replace) prod happens,
    (release_iff prod).symm, B.resume_iff prod run out]

/-- No plain set-updated immediate-predecessor readout `fun e => send (v e)` over `publish` can
switch `L` onward to `replace` for `seen · (job T)`, because `v (job T) = v (.inr first)`. -/
theorem Background.no_plain (B : Background T) (trim : Anchored B)
    {dup : Node (Plus T) → Prop} {push : Node (Plus T) → V → V}
    {ask : Node (Plus T) → V → Prop} {start : V}
    (ok : Meets B dup push ask start)
    {L : System U} (prod : Receipt.Productive L L.root) (replace : U → U → Prop)
    {M W : Type u} {v : Node (Plus T) → M} {up : (M → Prop) → M}
    (hv : Signals (immediate B.grow.model) up v) (send : M → W) :
    ¬Switches B.grow.model (watched T) dup push ask start
      (publish (fun e => send (v e))) L replace (fun x => B.grow.model.seen x (job T)) := by
  intro hsw
  have h1 := ((B.installed_iff trim ok prod replace (fun e => send (v e))).mp hsw).1.1
  exact h1 (congrArg send ((at_one hv B.job_short).trans (at_one hv B.endpoint_heights.1).symm))

/-- Over the sink-routed port-flagged readout `terminal B.grow.model v`, downstream residual
switching of `L` to `replace` for `seen · (job T)` holds iff `replace` preserves `L` onward. -/
theorem Background.with_ports (B : Background T) (trim : Anchored B)
    {dup : Node (Plus T) → Prop} {push : Node (Plus T) → V → V}
    {ask : Node (Plus T) → V → Prop} {start : V}
    (ok : Meets B dup push ask start)
    {L : System U} (prod : Receipt.Productive L L.root) (replace : U → U → Prop)
    {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) :
    Switches B.grow.model (watched T) dup push ask start (terminal B.grow.model v) L replace
      (fun x => B.grow.model.seen x (job T)) ↔ Receipt.Preserves L replace := by
  have hroute : terminal B.grow.model v =
      publish (fun e => (convey (v e), wireFlag B.grow.model v e)) := by
    funext d
    unfold terminal publish
    by_cases hs : sent d = true
    · rw [if_pos ((B.sent_iff trim d d).mp hs), if_pos hs]
    · rw [if_neg (fun hout => hs ((B.sent_iff trim d d).mpr hout)), if_neg hs]
  rw [hroute, B.installed_iff trim ok prod replace
    (fun e => (convey (v e), wireFlag B.grow.model v e))]
  rcases B.flag hv with ⟨hfj, hfa, hfb⟩
  rcases B.grow.five hv with ⟨_, _, hq, hr⟩
  rcases B.codes hv with ⟨_, hjob, _⟩
  have h1 : (convey (v (job T)), wireFlag B.grow.model v (job T)) ≠
      (convey (v (.inr first)), wireFlag B.grow.model v (.inr first)) := by
    intro heq
    have h : wireFlag B.grow.model v (job T) = wireFlag B.grow.model v (.inr first) :=
      congrArg Prod.snd heq
    rw [hfj, hfa] at h
    cases h
  have h2 : (convey (v (job T)), wireFlag B.grow.model v (job T)) ≠
      (convey (v (.inr second)), wireFlag B.grow.model v (.inr second)) := by
    intro heq
    have h : wireFlag B.grow.model v (job T) = wireFlag B.grow.model v (.inr second) :=
      congrArg Prod.snd heq
    rw [hfj, hfb] at h
    cases h
  have h3 : (convey (v (job T)), wireFlag B.grow.model v (job T)) ≠
      (convey (v (.inr report)), wireFlag B.grow.model v (.inr report)) := by
    intro heq
    have h : convey (v (job T)) = convey (v (.inr report)) := congrArg Prod.fst heq
    rw [hjob, hq] at h
    cases h
  have h4 : (convey (v (job T)), wireFlag B.grow.model v (job T)) ≠
      (convey (v (.inr review)), wireFlag B.grow.model v (.inr review)) := by
    intro heq
    have h : convey (v (job T)) = convey (v (.inr review)) := congrArg Prod.fst heq
    rw [hjob, hr] at h
    cases h
  exact ⟨fun h => h.2, fun h => ⟨⟨h1, h2, h3, h4⟩, h⟩⟩

end Intrinsic.Repair.Expansion
