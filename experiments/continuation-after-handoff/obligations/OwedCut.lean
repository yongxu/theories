import OwedEpoch

/-! AI-written. At any reachable snapshot whose clock has passed an old
job's fixed deadline, the actual receipt ledger records timely service.
The cut is conditional on the path reaching that clock reading. -/
namespace OwedSchedule

/-- Waiting and serial service can only move the completion clock forward. -/
theorem start_le_receipt {Job : Type} {r : Resources Job} {start : Nat}
    {plan : List Job} {receipts : List (Job × Nat)} {j : Job} {time : Nat}
    (run : execute r start plan = some receipts) (recorded : (j, time) ∈ receipts) :
    start ≤ time := by
  induction plan generalizing start receipts with
  | nil => cases run; exact nomatch recorded
  | cons first rest ih =>
    unfold execute at run
    cases enabled : r.permit first with
    | false => rw [enabled] at run; contradiction
    | true =>
      rw [enabled] at run
      dsimp only at run
      cases tailRun : execute r (finishAt r start first) rest with
      | none => rw [tailRun] at run; contradiction
      | some tail =>
        rw [tailRun] at run
        cases run
        have before : start ≤ finishAt r start first :=
          Nat.le_trans (Becoming.CoreHelpers.le_natMax_left _ _) (Nat.le_add_right _ _)
        cases recorded with
        | head => exact before
        | tail _ later => exact Nat.le_trans before (ih tailRun later)

end OwedSchedule

namespace OwedEpoch

open Becoming Generative Becoming.OpenEndedComposition

/-- For a debt present at any reachable intermediate snapshot, every finite
suffix that reaches strictly past the deadline has a timely recorded receipt.
At equality, zero-duration service may still be available. -/
theorem timely_at_past_due {Epoch Site Env Job Reading : Type} {F : EpochFamily Epoch Site Env}
    (L : Layer F Job Reading) (due : Job → Nat) (allow : Epoch → Epoch → Prop)
    (e₀ : Epoch) (p₀ : Σ m, F.S e₀ m) (x₀ : Site → Nat)
    (rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (cert₀ : F.Cert e₀) (inK : (F.c e₀).K p₀) (margin : F.Headroom e₀ p₀ x₀)
    (checks : ServiceChecks L due allow) {s t : F.State} {j : Job}
    (toAdmission : Reach (epochClosedProcess F allow) (x₀, ⟨e₀, p₀⟩) s)
    (owed : (L.actual s).owed j) (suffix : Reach (epochClosedProcess F allow) s t)
    (past : due j < (L.actual t).start) : Timely L due t j := by
  cases owed_or_received_of_reach L due allow checks.account suffix owed with
  | inr recorded => exact recorded
  | inl remaining =>
    have inv := (epochChain_certificate F allow e₀ rises).closed.reach (toAdmission.trans suffix)
      ⟨⟨cert₀, inK, margin⟩, EpochFamily.AnchorStep.refl F e₀⟩
    have valid := OwedResponse.good_of_cover (checks.cover t inv.1) (checks.slots (L.read t))
    obtain ⟨_, receipts, run, covered⟩ := valid
    obtain ⟨time, member, onTime⟩ := covered j remaining
    have stillPossible := Nat.le_trans (OwedSchedule.start_le_receipt run member) onTime
    exact False.elim (Nat.not_lt_of_ge stillPossible past)

end OwedEpoch
