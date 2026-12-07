import Becoming.Kernel.Modal
import Becoming.Lifting
import Becoming.Relevance
import Becoming.Direction
import Becoming.Ranking
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Item 11: Outcome-Lifting Rules `L` Under `Unrestricted` & Mixed-High-Risk Separation

Closes the remaining open formal part of `08-METHOD.md` Item 11 (*"the form of `L` under the
condition"*):

1. **Three outcome-lifting rules & cross-standpoint unanimous lifting:**
   - Reuses `Becoming.LiftBetter` (Unanimous / Conservative `L`), and defines `HoareLift`
     (optimistic: every outcome of `b` is beaten by some outcome of `a`), `SmythLift`
     (pessimistic: every outcome of `a` beats some outcome of `b`), and `CrossStandpointUnanimous`
     (`∀ p : Pos, LiftBetter F (betterP p) s a b`).
2. **Positive exact characterizations:**
   - `all_lifts_agree_on_singletons`: on deterministic / singleton-outcome responses, `LiftBetter`,
     `HoareLift`, and `SmythLift` all reduce identically to `better x y`.
   - `unanimous_implies_hoare_and_smyth`: for live (`Enabled`) responses, `LiftBetter` strictly
     implies both `HoareLift` and `SmythLift`.
   - `cross_standpoint_unanimous_iff_liftExtension`: `a` beats `b` under `CrossStandpointUnanimous`
     for ALL standpoint orders meeting `C` (`Comparison F living`) **if and only if** `LiftExtension F
     living s b a` (every outcome of `a` extends every outcome of `b`).
   - `unrestricted_widening_lift_iff`: on `Direction.frame W outcome` under `Unrestricted sig`,
     `CrossStandpointUnanimous` wrt `W.Retains sig p ∧ W.Adds sig p` holds **if and only if** every
     outcome of `a` widens every outcome of `b`, preserving `LiftedArticulation` across all
     standpoints (`unrestricted_lifted_reason_all_standpoints`) and `LiftCoherence` exclusion
     (`unrestricted_lift_coherent_excludes_narrowed`).
3. **Sharp separation walls, `验 ⊭`, & `独 ⊭`:**
   - **Wall 11A (`mixed_high_three_way_separation`):** Over `Becoming.LiftModel`, separates
     `HoareLift`, `SmythLift`, and `LiftBetter` across `.mixed` (`{0, 4}`) vs `.high` (`{3}`).
   - **Wall 11B (`mixed_risk_incomparable_under_unrestricted`):** Under `Unrestricted sig` on a
     concrete `Web` move frame, `HoareLift` ranks `gamble > safe`, `SmythLift` ranks `safe > gamble`,
     and `CrossStandpointUnanimous` (`LiftBetter`) leaves them incomparable — proving `Unrestricted`
     fixes the universal standpoint quantifier `∀ p`, NOT risk attitude over mixed outcomes.
   - **Wall 11C (`dead_response_vacuity_wall`):** `.dead` satisfies `LiftBetter` and `SmythLift`
     vacuously, showing `Enabled` is indispensable.
   - **Wall 11D (`item11_finite_prefix_cannot_certify_unanimous_lift`, `验 ⊭`)** and
     **Wall 11E (`item11_lifting_choice_cannot_entail_risk_rule`, `独 ⊭`)**.

All declarations are strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`), with zero `sorry`.
-/

namespace RemainingFormalClosures

namespace Item11ConditionedLifting

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open Generative

/-! ## §1. Lifting Rules & Exact Characterization Under `Unrestricted` -/

section LiftingRules

variable {S A C Pos : Type}

/-- **Hoare (optimistic) outcome-lifting:** every outcome `t'` of `b` is beaten by at least one
outcome `t` of `a`. -/
def HoareLift (F : Frame S A C) (better : S → S → Prop) (s : S) (a b : A) : Prop :=
  ∀ t', F.P.step s b t' → ∃ t, F.P.step s a t ∧ better t t'

/-- **Smyth (pessimistic) outcome-lifting:** every outcome `t` of `a` beats at least one
outcome `t'` of `b`. -/
def SmythLift (F : Frame S A C) (better : S → S → Prop) (s : S) (a b : A) : Prop :=
  ∀ t, F.P.step s a t → ∃ t', F.P.step s b t' ∧ better t t'

/-- **Cross-standpoint unanimous lifting:** from every standpoint `p : Pos`, every outcome of `a`
beats every outcome of `b` under `betterP p`. -/
def CrossStandpointUnanimous (F : Frame S A C) (betterP : Pos → S → S → Prop)
    (s : S) (a b : A) : Prop :=
  ∀ p, LiftBetter F (betterP p) s a b

/-- **Singleton collapse (`all_lifts_agree_on_singletons`):**
When `a` has unique outcome `x` and `b` has unique outcome `y`, `LiftBetter`, `HoareLift`, and
`SmythLift` all agree identically with `better x y`. -/
theorem all_lifts_agree_on_singletons (F : Frame S A C) (better : S → S → Prop)
    {s x y : S} {a b : A} (ha : ∀ t, F.P.step s a t ↔ t = x)
    (hb : ∀ t, F.P.step s b t ↔ t = y) :
    (LiftBetter F better s a b ↔ better x y) ∧
    (HoareLift F better s a b ↔ better x y) ∧
    (SmythLift F better s a b ↔ better x y) := by
  have hax : F.P.step s a x := (ha x).mpr rfl
  have hby : F.P.step s b y := (hb y).mpr rfl
  refine ⟨⟨fun h => h x hax y hby, fun h u hu v hv => (ha u).mp hu ▸ (hb v).mp hv ▸ h⟩,
    ⟨fun h => match h y hby with | ⟨u, hu, hub⟩ => (ha u).mp hu ▸ hub,
     fun h v hv => ⟨x, hax, (hb v).mp hv ▸ h⟩⟩,
    ⟨fun h => match h x hax with | ⟨v, hv, hxv⟩ => (hb v).mp hv ▸ hxv,
     fun h u hu => ⟨y, hby, (ha u).mp hu ▸ h⟩⟩⟩

/-- **Strict hierarchy on live responses (`unanimous_implies_hoare_and_smyth`):**
For enabled responses `a, b`, conservative `LiftBetter` implies both `HoareLift` and `SmythLift`. -/
theorem unanimous_implies_hoare_and_smyth (F : Frame S A C) (better : S → S → Prop)
    {s : S} {a b : A} (liveA : Enabled F.P s a) (liveB : Enabled F.P s b)
    (hUnan : LiftBetter F better s a b) :
    HoareLift F better s a b ∧ SmythLift F better s a b :=
  ⟨fun t' ht' => match liveA with | ⟨t, ht⟩ => ⟨t, ht, hUnan t ht t' ht'⟩,
   fun t ht => match liveB with | ⟨t', ht'⟩ => ⟨t', ht', hUnan t ht t' ht'⟩⟩

/-- **Exact characterization of conservative `L` across all `C`-respecting orders (`cross_standpoint_unanimous_iff_liftExtension`):**
Response `b` beats `a` under `CrossStandpointUnanimous` for ALL standpoint types `Pos` and ALL
standpoint orders `betterP` meeting `Comparison F living` **if and only if** `LiftExtension F
living s a b` (every outcome of `b` extends every outcome of `a`). -/
theorem cross_standpoint_unanimous_iff_liftExtension (F : Frame S A C) (living : C → Prop)
    (s : S) (a b : A) :
    (∀ (Pos : Type) (betterP : Pos → S → S → Prop),
      (∀ p, Comparison F living (fun x y => betterP p y x)) →
      CrossStandpointUnanimous F betterP s b a) ↔
    LiftExtension F living s a b := by
  refine ⟨fun hAll t ht t' ht' => ?_, fun hExt Pos betterP hComp p => ?_⟩
  · have hInst := hAll Unit (fun _ x y => Extension F living y x) (fun _ _ _ ext => ext) () t' ht' t ht
    exact hInst
  · exact comparison_lifts (hComp p) hExt

/-- **Conditioned lifting under `Unrestricted` on `Web.paths` (`unrestricted_widening_lift_iff`):**
On a web's move frame (`Direction.frame W outcome`) where `Unrestricted sig` holds and `Pos` is
inhabited (`p₀ : Pos`), `CrossStandpointUnanimous` with respect to `W.Retains sig p ∧ W.Adds sig p`
holds between `b` and `a` **if and only if** every outcome of `b` widens every outcome of `a`. -/
theorem unrestricted_widening_lift_iff {F C : Type} (W : Web F C) (outcome : A → Nat → C → Nat)
    {sig : Pos → Nat → F → Prop} (unr : Unrestricted sig) (p₀ : Pos)
    (s : Nat → C → Nat) (a b : A) :
    CrossStandpointUnanimous (Direction.frame W outcome)
      (fun p l' l => W.Retains sig p l' l ∧ W.Adds sig p l' l) s b a ↔
    (∀ l', (Direction.frame W outcome).P.step s b l' →
      ∀ l, (Direction.frame W outcome).P.step s a l → W.Widens l' l) := by
  refine ⟨fun hCross l' hl' l hl => (Web.widens_iff_retains_adds unr p₀).mpr (hCross p₀ l' hl' l hl),
    fun hWid p l' hl' l hl => (Web.widens_iff_retains_adds unr p).mp (hWid l' hl' l hl)⟩

/-- **P with L across all standpoints under `Unrestricted` (`unrestricted_lifted_reason_all_standpoints`):**
If every outcome of `b` widens every outcome of `a`, then under `Unrestricted sig` and
`LiftedArticulation` for every standpoint order `betterP p` meeting `Comparison` (or `W.Retains ∧
W.Adds`), every standpoint gains a contributory reason to move from `a` to `b`. -/
theorem unrestricted_lifted_reason_all_standpoints {F C : Type} (W : Web F C)
    (outcome : A → Nat → C → Nat) {sig : Pos → Nat → F → Prop} (unr : Unrestricted sig)
    (Reason : Pos → A → A → Prop)
    (practical : ∀ p s, LiftedArticulation (Direction.frame W outcome)
      (fun l l' => W.Retains sig p l' l ∧ W.Adds sig p l' l) s (Reason p))
    {s : Nat → C → Nat} {a b : A}
    (liveA : Enabled (Direction.frame W outcome).P s a)
    (liveB : Enabled (Direction.frame W outcome).P s b)
    (hWid : ∀ l', (Direction.frame W outcome).P.step s b l' →
      ∀ l, (Direction.frame W outcome).P.step s a l → W.Widens l' l) :
    ∀ p, Reason p a b := by
  intro p
  apply practical p s a b liveA liveB
  intro l' hl' l hl
  exact (Web.widens_iff_retains_adds unr p).mp (hWid l' hl' l hl)

/-- **N with L across standpoints (`unrestricted_lift_coherent_excludes_narrowed`):**
Under `LiftCoherence` for a standpoint `p`, any response selected at `s` cannot be liftedly
widened by another live response. -/
theorem unrestricted_lift_coherent_excludes_narrowed {F C : Type} (W : Web F C)
    (outcome : A → Nat → C → Nat) {sig : Pos → Nat → F → Prop} (unr : Unrestricted sig)
    {s : Nat → C → Nat} {p : Pos} {Selected : A → Prop}
    (coh : LiftCoherence (Direction.frame W outcome)
      (fun l l' => W.Retains sig p l' l ∧ W.Adds sig p l' l) s Selected)
    {a : A} (sel : Selected a) :
    Enabled (Direction.frame W outcome).P s a ∧
      ∀ b, Enabled (Direction.frame W outcome).P s b →
        ¬ (∀ l', (Direction.frame W outcome).P.step s b l' →
          ∀ l, (Direction.frame W outcome).P.step s a l → W.Widens l' l) := by
  obtain ⟨liveA, undom⟩ := coh a sel
  refine ⟨liveA, fun b liveB hWid => undom b liveB ?_⟩
  intro l' hl' l hl
  exact (Web.widens_iff_retains_adds unr p).mp (hWid l' hl' l hl)

end LiftingRules

/-! ## §2. Sharp Mixed-High-Risk Separation Walls, `验 ⊭`, & `独 ⊭` -/

section SeparationWalls

set_option genInjectivity false in
/-- Bundled three-way separation witness over `Becoming.LiftModel`:
- `.mixed` (`{0, 4}`) beats `.high` (`{3}`) under `HoareLift` (`4 > 3`),
- `.mixed` does NOT beat `.high` under `LiftBetter` or `SmythLift` (`0 < 3`),
- `.high` (`{3}`) beats `.mixed` (`{0, 4}`) under `SmythLift` (`3 > 0`),
- `.high` does NOT beat `.mixed` under `HoareLift` or `LiftBetter` (`3 < 4`). -/
structure MixedHighSeparationWitness : Prop where
  hoareMixedOverHigh : HoareLift LiftModel.frame LiftModel.larger 0 .mixed .high
  notUnanimousMixedOverHigh : ¬ LiftBetter LiftModel.frame LiftModel.larger 0 .mixed .high
  notSmythMixedOverHigh : ¬ SmythLift LiftModel.frame LiftModel.larger 0 .mixed .high
  smythHighOverMixed : SmythLift LiftModel.frame LiftModel.larger 0 .high .mixed
  notHoareHighOverMixed : ¬ HoareLift LiftModel.frame LiftModel.larger 0 .high .mixed
  notUnanimousHighOverMixed : ¬ LiftBetter LiftModel.frame LiftModel.larger 0 .high .mixed

/-- **Wall 11A (`mixed_high_three_way_separation`):**
Complete three-way separation of `HoareLift`, `SmythLift`, and conservative `LiftBetter` on
`Becoming.LiftModel`. -/
theorem mixed_high_three_way_separation : MixedHighSeparationWitness where
  hoareMixedOverHigh := fun y hy => match y, hy with
    | _, ⟨_, rfl⟩ => ⟨4, ⟨rfl, Or.inr rfl⟩, Nat.lt_succ_self 3⟩
  notUnanimousMixedOverHigh := LiftModel.some_outcome_does_not_lift.2.1
  notSmythMixedOverHigh := fun hSmyth =>
    match hSmyth 0 ⟨rfl, Or.inl rfl⟩ with
    | ⟨y, ⟨_, hy⟩, hGt⟩ => by subst hy; exact Nat.not_lt_zero 3 hGt
  smythHighOverMixed := fun t ht => match t, ht with
    | _, ⟨_, rfl⟩ => ⟨0, ⟨rfl, Or.inl rfl⟩, Nat.zero_lt_succ 2⟩
  notHoareHighOverMixed := fun hHoare =>
    match hHoare 4 ⟨rfl, Or.inr rfl⟩ with
    | ⟨t, ⟨_, ht⟩, hGt⟩ => by subst ht; exact Nat.lt_asymm (Nat.lt_succ_self 3) hGt
  notUnanimousHighOverMixed := LiftModel.some_outcome_does_not_lift.2.2

/- **Wall 11B (`MixedRiskUnderUnrestricted`):**
Even when `Unrestricted sig` holds everywhere, `HoareLift` vs. `SmythLift` vs. `LiftBetter`
disagree on mixed-risk widening choices:
- `safe` deterministically yields level `1` (admitting `{f₁}`),
- `gamble` nondeterministically yields level `2` (admitting `{f₁, f₂}`, widening `safe`) or
  level `0` (admitting `∅`, narrowed by `safe`).
Under `Unrestricted`, `HoareLift` ranks `gamble > safe`, `SmythLift` ranks `safe > gamble`, and
`CrossStandpointUnanimous` leaves them incomparable. -/
namespace MixedRiskUnderUnrestricted

set_option genInjectivity false in
inductive Form | f1 | f2
set_option genInjectivity false in
inductive Cond | pool
set_option genInjectivity false in
inductive RiskAct | safe | gamble

def web : Web Form Cond where
  level _ _ := 1
  active _ _ := True
  requires _ _ _ := True
  need _
    | .f1, .pool => 1
    | .f2, .pool => 2
  draws _ _ _ := False

def stepRel : (Nat → Cond → Nat) → RiskAct → (Nat → Cond → Nat) → Prop
  | _, .safe, l => l = fun _ _ => 1
  | _, .gamble, l => l = (fun _ _ => 2) ∨ l = (fun _ _ => 0)

def riskFrame : Frame (Nat → Cond → Nat) RiskAct (Form × Nat) :=
  ⟨⟨stepRel⟩, fun l e => web.Admits (l e.2) e.2 e.1⟩

def fullSig : Unit → Nat → Form → Prop := fun _ _ _ => True

theorem fullSig_unrestricted : Unrestricted fullSig := fun _ => trivial

def retainsAddsBetter (_ : Unit) (l' l : Nat → Cond → Nat) : Prop :=
  web.Retains fullSig () l' l ∧ web.Adds fullSig () l' l

def l0 : Nat → Cond → Nat := fun _ _ => 0
def l1 : Nat → Cond → Nat := fun _ _ => 1
def l2 : Nat → Cond → Nat := fun _ _ => 2

theorem l2_widens_l1 : web.Widens l2 l1 :=
  ⟨fun _ f adm => match f with
    | .f1 => fun c req => Nat.le_trans (adm c req) (Nat.le_succ 1)
    | .f2 => fun c req => Nat.le_trans (adm c req) (Nat.le_succ 1),
   0, .f2, fun c req => match c, req with | .pool, _ => Nat.le_refl 2,
   fun adm => Nat.not_succ_le_self 1 (adm .pool trivial)⟩

theorem l1_widens_l0 : web.Widens l1 l0 :=
  ⟨fun _ f adm => match f with
    | .f1 => fun c req => Nat.le_trans (adm c req) (Nat.zero_le 1)
    | .f2 => fun c req => Nat.le_trans (adm c req) (Nat.zero_le 1),
   0, .f1, fun c req => match c, req with | .pool, _ => Nat.le_refl 1,
   fun adm => Nat.not_succ_le_zero 0 (adm .pool trivial)⟩

set_option genInjectivity false in
structure MixedUnrestrictedWitness : Prop where
  unrestrictedHolds : Unrestricted fullSig
  hoareGambleOverSafe : HoareLift riskFrame (retainsAddsBetter ()) l1 .gamble .safe
  smythSafeOverGamble : SmythLift riskFrame (retainsAddsBetter ()) l1 .safe .gamble
  notCrossUnanimousGambleOverSafe :
    ¬ CrossStandpointUnanimous riskFrame retainsAddsBetter l1 .gamble .safe
  notCrossUnanimousSafeOverGamble :
    ¬ CrossStandpointUnanimous riskFrame retainsAddsBetter l1 .safe .gamble

theorem mixed_risk_incomparable_under_unrestricted : MixedUnrestrictedWitness := by
  have h21 : retainsAddsBetter () l2 l1 :=
    (Web.widens_iff_retains_adds fullSig_unrestricted ()).mp l2_widens_l1
  have h10 : retainsAddsBetter () l1 l0 :=
    (Web.widens_iff_retains_adds fullSig_unrestricted ()).mp l1_widens_l0
  refine ⟨fullSig_unrestricted, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change y = l1 at hy
    subst hy
    exact ⟨l2, Or.inl rfl, h21⟩
  · intro x hx
    change x = l1 at hx
    subst hx
    exact ⟨l0, Or.inr rfl, h10⟩
  · intro hCross
    have h01 := hCross () l0 (Or.inr rfl) l1 rfl
    have hWid01 : web.Widens l0 l1 :=
      (Web.widens_iff_retains_adds fullSig_unrestricted ()).mpr h01
    exact Nat.not_succ_le_zero 0
      (hWid01.1 0 .f1 (fun c req => match c, req with | .pool, _ => Nat.le_refl 1) .pool trivial)
  · intro hCross
    have h12 := hCross () l1 rfl l2 (Or.inl rfl)
    have hWid12 : web.Widens l1 l2 :=
      (Web.widens_iff_retains_adds fullSig_unrestricted ()).mpr h12
    exact Nat.not_succ_le_self 1
      (hWid12.1 0 .f2 (fun c req => match c, req with | .pool, _ => Nat.le_refl 2) .pool trivial)

end MixedRiskUnderUnrestricted

/-- **Wall 11C (`dead_response_vacuity_wall`):**
`.dead` satisfies both `LiftBetter` and `SmythLift` vacuously over `.high`, proving `Enabled` is
indispensable for non-vacuous lifting. -/
theorem dead_response_vacuity_wall :
    LiftBetter LiftModel.frame LiftModel.larger 0 .dead .high ∧
    SmythLift LiftModel.frame LiftModel.larger 0 .dead .high ∧
    ¬ Enabled LiftModel.frame.P 0 .dead :=
  ⟨fun _ hNever => False.elim hNever,
   fun _ hNever => False.elim hNever,
   fun ⟨_, hNever⟩ => hNever⟩

/-- Prefix extractor for response-outcome observation. -/
def outcomePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: outcomePrefix n (fun k => tr (k + 1))

def delayedCatastropheTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem outcomePrefix_delayed_eq (T : Nat) :
    outcomePrefix T (fun _ => true) = outcomePrefix T (delayedCatastropheTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedCatastropheTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedCatastropheTrace (k + 1) (m + 1)) = delayedCatastropheTrace k := rfl
    show true :: outcomePrefix k (fun _ => true) =
      delayedCatastropheTrace (k + 1) 0 :: outcomePrefix k (fun m => delayedCatastropheTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedCatastropheTrace_at_self (T : Nat) :
    delayedCatastropheTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- **Model-World Boundary (`验 ⊭`) for Item 11:**
Observing `T` favorable outcomes of a response cannot certify unanimous `LiftBetter` against
an unseen catastrophic outcome (`agree_refutes_exact_classifier`). -/
theorem item11_finite_prefix_cannot_certify_unanimous_lift (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => outcomePrefix T a = outcomePrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier (Agree := fun a b => outcomePrefix T a = outcomePrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (outcomePrefix_delayed_eq T)
    (fun _ => rfl)
    (fun hAll => Bool.noConfusion ((delayedCatastropheTrace_at_self T).symm.trans (hAll T)))
    cert hClosed).2.2

/-- **Evaluative Boundary (`独 ⊭`) for Item 11:**
Even under `Unrestricted`, any dynamical/lifting structure independent of a normative risk
selection parameter `V` cannot entail adopting `HoareLift` vs. `SmythLift` vs. `LiftBetter`
(`Independent.cannot_entail`). -/
theorem item11_lifting_choice_cannot_entail_risk_rule {D V : Type}
    (liftLaw : D → V → Prop) (ind : Independent liftLaw)
    {Target : V → Prop} {d : D} {v : V} (holds : liftLaw d v)
    {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', liftLaw d' v' → Target v') :=
  ind.cannot_entail holds fails

end SeparationWalls

end Item11ConditionedLifting

end RemainingFormalClosures
