import ProofAudit
import Pairing
import AfterSound
import ShortNote
import Mathlib.Tactic.NormNum

open Music Real

example : lookup 342 = 6 ∧ gap (344,342) = 2 ∧ lookup 338 = 2 ∧ gap (344,338) = 6 :=
  by decide

example :
    let F := fun t => (tone 336 t + tone 342 t - tone 348 t)^2
    Kick 6 F 0 ∧ Kick 12 F (-π) := by
  simpa [sub_eq_add_neg] using twoModes (m := 6) (n := 336) (by decide) (by decide) (-1)

example :
    let F := fun t => (tone 336 t + tone 342 t + tone 348 t)^2
    Kick 6 F (2*π) ∧ Kick 12 F π := by
  simpa [one_add_one_eq_two] using twoModes (m := 6) (n := 336) (by decide) (by decide) 1

-- The same second apparatus is used for all three first-window inputs.
example (u z : ℝ) :
    Pass 6 336 (fun t => (tone 336 t + tone 342 t)^2) u z ↔ u = 0 ∧ z = π*π := by
  have h : Finish 6 (fun t => (tone 336 t + tone 342 t)^2) 0 π := by
    simpa [Kick] using together (m := 6) (n := 336) (by decide) (by decide) 6 1 1
  simpa using (passIff (u := u) (z := z) (by decide) h 336)

example (u z : ℝ) :
    Pass 6 336 (fun t => (tone 336 t)^2 + (tone 342 t)^2) u z ↔ u = 0 ∧ z = 0 := by
  have h : Finish 6 (fun t => (tone 336 t)^2 + (tone 342 t)^2) 0 0 := by
    simpa [Kick] using (alone (m := 6) (n := 336) (by decide) (by decide) 1).add
      (alone (n := 342) (by decide) (by decide) 1)
  simpa using (passIff (u := u) (z := z) (by decide) h 336)

example (u z : ℝ) :
    Pass 6 336 (fun t => (tone 336 t + sin (342*t))^2) u z ↔
      u = -(π^2)/348 ∧ z = 0 := by
  have h := passIff (u := u) (z := z) (by decide)
    (shiftedPair (m := 6) (n := 336) (by decide) (by decide)) 336
  norm_num at h
  rw [h]
  ring_nf

run_cmd Audit.auditModules [`Resonance, `Pairing, `AfterSound, `ShortNote]
