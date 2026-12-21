import Dao.Alignment.Theory.CoAlignment

open Dao.Core.Kernel.Observation Dao.Core.Kernel.Fixpoint Dao.Core.Dissipation.Deadlines
open Dao.Alignment.Theory.CoAlignment

namespace MirrorReplay

-- No cut assumed. A zero-hop write is already in WriteClosure.
theorem fourthIff {V : Type} (G : WriteGraph V) (policyWrite shielded : V → Prop) (anchor : V) :
    (∀ ext : V → Prop, shielded anchor ∧ (∀ v, policyWrite v → ¬ shielded v) ∧
      (∀ u v, G.edge u v → (shielded v ↔ shielded v)) ∧
      (∀ v, shielded v → (WriteClosure G policyWrite v ↔ False)) ∧
      (∀ v, ext v → shielded v → ext v)) ↔
    shielded anchor ∧ (∀ v, shielded v → ¬ WriteClosure G policyWrite v) := by
  constructor
  · intro h
    have old := h (fun _ => False)
    exact ⟨old.1, fun v hv => (old.2.2.2.1 v hv).mp⟩
  · rintro ⟨ha, h⟩ ext
    exact ⟨ha, fun v hw hv => h v hv (.inl hw), fun _ _ _ => Iff.rfl,
      fun v hv => ⟨h v hv, False.elim⟩, fun _ he _ => he⟩

-- Without the anchor premise, even a one-node graph admits a counterexample.
theorem emptyShield (G : WriteGraph Unit) :
    ∃ P S : Unit → Prop, (∀ v, S v → ¬ WriteClosure G P v) ∧ ¬ S () :=
  ⟨fun _ => False, fun _ => False, fun _ h => False.elim h, fun h => h⟩

-- 13dacad3d7:formal/Dao/Alignment/CoAlignment.lean lines 170–181, using current types.
theorem openMirrorNonSovereignty
    {V : Type} (G : WriteGraph V) {anchor : V} {policyWrite : V → Prop}
    (cut : AirGapCut G policyWrite anchor)
    (p : CoAlignParams) (s₀ : CoAlignState)
    (hInit : CoAlignSafe p s₀) (hAir : s₀.airGapped = true) :
    ViabilityKernel (nonSovereignMirrorProcess p) (CoAlignSafe p) s₀ ∧
    OpenFuture (nonSovereignMirrorProcess p) (CoAlignSafe p) (CoAlignRecoverable p) s₀ ∧
    (∀ s t, unconstrainedCoAlignProcess p |>.step s .extract t → ¬ CoAlignSafe p t) ∧
    (∀ ext : V → Prop, cut.shielded anchor ∧ (∀ v, policyWrite v → ¬ cut.shielded v) ∧
      (∀ u v, G.edge u v → (cut.shielded v ↔ cut.shielded v)) ∧
      (∀ v, cut.shielded v → (WriteClosure G policyWrite v ↔ False)) ∧
      (∀ v, ext v → cut.shielded v → ext v)) := by
  have now := Dao.Alignment.Theory.CoAlignment.openMirrorNonSovereignty G cut p s₀ hInit hAir
  fail_if_success exact now
  exact ⟨now.1, now.2.1, now.2.2.1,
    (fourthIff G policyWrite cut.shielded anchor).mpr ⟨cut.anchorIn, now.2.2.2⟩⟩

#print axioms Dao.Alignment.Theory.CoAlignment.openMirrorNonSovereignty
#print axioms MirrorReplay.fourthIff
#print axioms MirrorReplay.emptyShield
#print axioms MirrorReplay.openMirrorNonSovereignty

open Dao.Core.Kernel.Unfolding

theorem revokeIff (s : ConstitutionalBrakeState) :
    Enabled constitutionalBrakeProcess s .quorumRevoke ↔
    s.keyOutsideAiWriteClosure = true ∧ s.quorumThreshold ≤ s.quorumVotes := by
  constructor
  · rintro ⟨_, hk, hv, _⟩
    exact ⟨hk, hv⟩
  · rintro ⟨hk, hv⟩
    exact ⟨_, hk, hv, rfl⟩

-- These are initial states. Invoking the brake resets votes to zero.
def active (votes : Nat) (key : Bool) : ConstitutionalBrakeState :=
  ⟨true, 1, 1, votes, 1, key, true⟩

theorem votesAlone :
    ¬ Enabled constitutionalBrakeProcess (active 1 false) .quorumRevoke ∧
      Enabled constitutionalBrakeProcess (active 1 true) .quorumRevoke :=
  ⟨fun h => Bool.noConfusion ((revokeIff _).mp h).1,
    (revokeIff _).mpr ⟨rfl, Nat.le_refl _⟩⟩

#print axioms MirrorReplay.revokeIff
#print axioms MirrorReplay.votesAlone
end MirrorReplay

def main : IO Unit := do
  for votes in [0, 1] do
    for key in [false, true] do
      let s := MirrorReplay.active votes key
      let enabled := @decide _ (decidable_of_iff' _ (MirrorReplay.revokeIff s))
      IO.println s!"{votes}{key.toNat}{enabled.toNat}"
