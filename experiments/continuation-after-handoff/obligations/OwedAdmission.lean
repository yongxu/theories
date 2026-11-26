import OwedRealization
import Becoming.HeldPossible

/-! AI-written. An anchored epoch edge is admitted when its two states
also account for the existing named debts and receipts. -/
namespace OwedAdmission

open Becoming Generative Becoming.OpenEndedComposition

variable {Epoch Site Env Job Reading : Type} {F : EpochFamily Epoch Site Env}

/-- A candidate transition passes the core gate and the debt ledger check. -/
def process (L : OwedEpoch.Layer F Job Reading) (due : Job → Nat)
    (allow : Epoch → Epoch → Prop) : Process F.State (EpochAct F) :=
  Reaching.heldMoves (epochClosedProcess F allow) (OwedEpoch.AccountStep L due)

/-- At every reachable endpoint, the original floor and runtime guard hold.
Every named obligation on any admitted suffix to that endpoint is still owed
or has an actual receipt within its original deadline. -/
theorem guard_and_suffix_obligations (L : OwedEpoch.Layer F Job Reading) (due : Job → Nat)
    (allow : Epoch → Epoch → Prop) (e₀ : Epoch) (p₀ : Σ m, F.S e₀ m) (x₀ : Site → Nat)
    (rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (cert₀ : F.Cert e₀) (inK : (F.c e₀).K p₀) (margin : F.Headroom e₀ p₀ x₀)
    {t : F.State} (run : Reach (process L due allow) (x₀, ⟨e₀, p₀⟩) t) :
    epochClosedGuard F e₀ t ∧
      ∀ prior, Reach (process L due allow) prior t → ∀ j, (L.actual prior).owed j →
        (L.actual t).owed j ∨ OwedEpoch.Timely L due t j :=
  ⟨epochChain_viability_kernel_on_K F allow e₀ p₀ x₀ rises cert₀ inK margin t
      (Reach.of_heldMoves run),
    fun _ suffix _ owed => OwedEpoch.owed_or_received_of_process_reach L due (P := process L due allow)
      (fun _ _ _ step => step.2) suffix owed⟩

section Inbox

open OwedRealization (before handed afterReview afterCredit initial command layer family)

local notation "admitted" => process layer OwedUpgrade.due OwedUpgrade.allow

/-- A change of epoch followed by the two named deliveries passes all three
edge checks. The terminal queue is empty, so every ID owed on any admitted
suffix to this state has an actual timely receipt. -/
theorem realized_handoff :
    Trace admitted before [.upgrade true ⟨(), initial true⟩, command true, command true] afterCredit ∧
    epochClosedGuard family false afterCredit ∧
    ∀ prior, Reach admitted prior afterCredit → ∀ j, (layer.actual prior).owed j →
      OwedEpoch.Timely layer OwedUpgrade.due afterCredit j := by
  have path : Trace admitted before
      [.upgrade true ⟨(), initial true⟩, command true, command true] afterCredit :=
    .cons (P := admitted) (m := handed)
      ⟨OwedRealization.handoff, OwedRealization.handoff_accounts⟩
      (.cons (P := admitted) (m := afterReview)
        ⟨OwedRealization.review_step, OwedRealization.review_accounts⟩
        (.cons (P := admitted) (m := afterCredit)
          ⟨OwedRealization.credit_step, OwedRealization.credit_accounts⟩ (.nil _)))
  have checked := guard_and_suffix_obligations layer OwedUpgrade.due OwedUpgrade.allow false
    (family.init false) before.1 OwedRealization.rises (OwedRealization.certified false)
    OwedRealization.initial_inK OwedRealization.initial_margin (t := afterCredit) ⟨_, path⟩
  refine ⟨path, checked.1, fun prior suffix j owed => ?_⟩
  cases checked.2 prior suffix j owed with
  | inl pending => exact nomatch pending
  | inr timely => exact timely

/-- From the same start, the core permits an upgrade that erases the inbox.
That very edge fails admission. -/
theorem erasing_upgrade_rejected :
    ∃ t, OwedRealization.process.step before (.upgrade true ⟨(), ⟨1, [], []⟩⟩) t ∧
      ¬ (admitted).step before (.upgrade true ⟨(), ⟨1, [], []⟩⟩) t := by
  obtain ⟨t, core, rejects⟩ := OwedRealization.core_upgrade_can_drop_debt
  exact ⟨t, core, fun step => rejects step.2⟩

end Inbox
end OwedAdmission
