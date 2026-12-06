import StructuralRecurrence.Core
import StructuralRecurrence.VitalitySpectrum

/-!
# StructuralRecurrence.Witnesses — Sharp Boundary Countermodels (`L1`, `0` axioms)

AI-written (Row `SR1`, 6 December 2026). Pure `0`-axiom, `Init`-only finite `Type 0` witnesses
demonstrating exact sharpness of boundaries B1–B6:
- `W1` (`renewal_without_classUnceasing_witness`, B3): conditions renew infinitely often while the
  target structural class never recurs unceasingly.
- `W2` (`dynamics_not_entails_wanting_witness`, B6 / Firewall 2): dynamics-only recurrence never
  entails evaluative wanting (`stewards` vs. `extracts` under the exact same dynamics).
- `W4` (`memoryless_writeback_diverse_lives_witness`, B1 + B2): two distinct carriers `cA ≠ cB` of
  the same structural class realize distinct contexts (`ctx 0 cA ≠ ctx 2 cB`, zero private memory
  shared); `preservingWeb` achieves `DiverseReinstantiation` while `drainingWeb` blocks `cB`.
- `W5` (`finite_prefix_cannot_certify_witness`, B5 / Firewall 1): two webs agreeing through step `T`
  cannot both be accurately certified by any prefix-closed classifier.

Not proved and outside this module (Rule 2 limitations): finite-type countermodels witness
logical independence only; real-world applicability requires empirical premise recognition.
-/

namespace StructuralRecurrence.Witnesses

/-! ## W1 (B3): Renewal Recurs While Target Structural Class Never Arises -/

/-- Explicit witness where a renewer rises at arbitrarily late steps while no formation of
structural class `()` ever arises (`¬ ClassUnceasing`). -/
theorem renewal_without_classUnceasing_witness :
    Becoming.Tide.still.RenewedBy Becoming.Tide.renews ∧
    (∀ T, ∃ t, T ≤ t ∧ Becoming.Tide.still.Rises t ()) ∧
    ¬ ClassUnceasing Becoming.Tide.still (fun _ => ()) () :=
  ⟨Becoming.Tide.renewal_without_arising.1,
   Becoming.Tide.renewal_without_arising.2.1,
   fun hCls =>
     match hCls 0 with
     | ⟨t, _, f, _, hArise⟩ =>
       Becoming.Tide.renewal_without_arising.2.2.2 t f hArise⟩

/-! ## W2 (B6 / Firewall 2): Dynamics Does Not Entail Wanting / Stewardship -/

/-- Evaluative stance parameter `WantChoice` kept independent of recurrence dynamics. -/
inductive WantChoice where
  | stewards
  | extracts
  deriving DecidableEq

/-- Explicit `ParamIndep` countermodel: a web satisfying `ClassUnceasing` holds identically under
both `stewards` and `extracts`, proving dynamics never entails `WantChoice.stewards`. -/
theorem dynamics_not_entails_wanting_witness
    {F C : Type} {W : Becoming.Web F C} {S : Type} {cls : F → S} {s : S}
    (hRec : ClassUnceasing W cls s) :
    ¬ (∀ (d : Becoming.Web F C) (v : WantChoice),
        (fun w (_ : WantChoice) => ClassUnceasing w cls s) d v → v = WantChoice.stewards) :=
  dynamics_not_entails_stewardship
    (law := fun w (_ : WantChoice) => ClassUnceasing w cls s)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics (fun w => ClassUnceasing w cls s))
    (Target := fun v => v = WantChoice.stewards)
    (d := W) (v := WantChoice.stewards) (v₀ := WantChoice.extracts)
    hRec (fun hEq => WantChoice.noConfusion hEq)

/-! ## W4 (B1 + B2): Distinct Carriers, Distinct Contexts, Memoryless Landscape Writeback -/

/-- Two distinct concrete carriers instantiating the same structural class. -/
inductive PairCarrier where
  | cA
  | cB
  deriving DecidableEq

/-- Parity helper for alternating carrier activity on even/odd steps. -/
def isEvenNat : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => isEvenNat n

/-- Distinct contingent contexts across steps (`false` vs `true`), modeling *live different lives*
with zero private memory carried between `cA` and `cB`. -/
def altContext (t : Nat) (_ : PairCarrier) : Bool :=
  isEvenNat t

theorem isEvenNat_two_mul : ∀ k, isEvenNat (2 * k) = true
  | 0 => rfl
  | k + 1 => isEvenNat_two_mul k

theorem isEvenNat_two_mul_add_one : ∀ k, isEvenNat (2 * k + 1) = false
  | 0 => rfl
  | k + 1 => isEvenNat_two_mul_add_one k

/-- Preserving web: shared condition remains at `1`, `cA` arises on `2k+1` (off `2k`), and `cB`
arises on `2k+2` (off `2k+1`) in a distinct context (`false ≠ true`). -/
def preservingWeb : Becoming.Web PairCarrier Unit where
  level _ _ := 1
  active t c := match c with
    | .cA => isEvenNat t = false
    | .cB => isEvenNat t = true
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := False

/-- Draining web: `cA` draws the shared condition to `0` from step `2` onward, blocking `cB`
from ever arising (`¬ ClassUnceasing`). -/
def drainingWeb : Becoming.Web PairCarrier Unit where
  level t _ := match t with
    | 0 => 1
    | _ + 1 => 0
  active t c := match c with
    | .cA => match t with | 0 => True | _ + 1 => False
    | .cB => False
  requires _ _ _ := True
  need _ _ _ := 1
  draws t c _ := match c with
    | .cA => match t with | 0 => True | _ + 1 => False
    | .cB => False

/-- **W4 Witness:**
1. `preservingWeb` achieves `DiverseReinstantiation` for class `()` across distinct carriers
   `cA ≠ cB` and distinct contexts `altContext` (`true ≠ false`).
2. `drainingWeb` leaves `ClassUnceasing` false once the shared condition is drained after `cA`. -/
theorem memoryless_writeback_diverse_lives_witness :
    DiverseReinstantiation preservingWeb (fun _ => ()) altContext () ∧
    ¬ ClassUnceasing drainingWeb (fun _ => ()) () := by
  refine ⟨?_, ?_⟩
  · intro N
    refine ⟨2 * N, 2 * N + 1, .cA, .cB, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · exact Nat.le_mul_of_pos_left N Nat.zero_lt_two
    · exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left N Nat.zero_lt_two)
    · refine ⟨?_, ?_⟩
      · intro hFalse
        have hT : isEvenNat (2 * N) = true := isEvenNat_two_mul N
        exact Bool.noConfusion (hT.symm.trans hFalse)
      · exact isEvenNat_two_mul_add_one N
    · refine ⟨?_, ?_⟩
      · intro hTrue
        have hF : isEvenNat (2 * N + 1) = false := isEvenNat_two_mul_add_one N
        exact Bool.noConfusion (hF.symm.trans hTrue)
      · exact isEvenNat_two_mul (N + 1)
    · show isEvenNat (2 * N) ≠ isEvenNat (2 * N + 1)
      intro hEq
      have h1 : true = false := (isEvenNat_two_mul N).symm.trans (hEq.trans (isEvenNat_two_mul_add_one N))
      exact Bool.noConfusion h1
  · intro hCls
    match hCls 1 with
    | ⟨t, hLe, f, _, hInactive, hActive⟩ =>
      cases t with
      | zero => exact Nat.not_succ_le_zero 0 hLe
      | succ k =>
        cases f with
        | cA => exact hActive
        | cB => exact hActive

/-! ## W5 (B5 / Firewall 1): Finite-Prefix Agreement Cannot Certify Unceasing Recurrence -/

/-- Prefix-equivalence relation up to horizon `T`: two webs agree on `active` at all steps `t ≤ T`. -/
def ActiveAgreeUpTo {F C : Type} (T : Nat) (w₁ w₂ : Becoming.Web F C) : Prop :=
  ∀ t f, t ≤ T → (w₁.active t f ↔ w₂.active t f)

/-- A web agreeing with `preservingWeb` up to step `T` and halting all activity strictly after `T + 1`. -/
def truncatedAfter (T : Nat) : Becoming.Web PairCarrier Unit where
  level t _ := if t ≤ T + 1 then 1 else 0
  active t c := if t ≤ T + 1 then preservingWeb.active t c else False
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := False

theorem activeAgree_preserving_truncated (T : Nat) :
    ActiveAgreeUpTo T preservingWeb (truncatedAfter T) := by
  intro t f hLe
  dsimp [truncatedAfter]
  have hLe1 : t ≤ T + 1 := Nat.le_succ_of_le hLe
  rw [if_pos hLe1]

theorem truncated_not_classUnceasing (T : Nat) :
    ¬ ClassUnceasing (truncatedAfter T) (fun _ => ()) () := by
  intro hCls
  match hCls (T + 2) with
  | ⟨t, hLe, f, _, _, hActive⟩ =>
    dsimp [truncatedAfter] at hActive
    have hNot : ¬ t + 1 ≤ T + 1 :=
      Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (T + 1)) (Nat.le_trans hLe (Nat.le_succ t)))
    rw [if_neg hNot] at hActive
    exact hActive

/-- **W5 Witness:** Any certificate `cert` closed under `ActiveAgreeUpTo T` cannot be both sound and
complete for `ClassUnceasing` (`preservingWeb` vs. `truncatedAfter T`). -/
theorem finite_prefix_cannot_certify_witness (T : Nat)
    (cert : Becoming.Web PairCarrier Unit → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed (ActiveAgreeUpTo T) cert) :
    ((∀ w, cert w → ClassUnceasing w (fun _ => ()) ()) → ¬ cert preservingWeb) ∧
    ¬ ((∀ w, ClassUnceasing w (fun _ => ()) () → cert w) ∧
       (∀ w, cert w → ClassUnceasing w (fun _ => ()) ())) :=
  have h := finite_prefix_cannot_certify_classUnceasing
    (cls := fun _ : PairCarrier => ()) (s := ())
    (activeAgree_preserving_truncated T)
    (diverseReinstantiation_implies_classUnceasing memoryless_writeback_diverse_lives_witness.1)
    (truncated_not_classUnceasing T)
    cert hClosed
  ⟨h.1, h.2.2⟩

end StructuralRecurrence.Witnesses
