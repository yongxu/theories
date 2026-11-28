import Becoming.Frame
import Becoming.Viability
import Becoming.Diagonal
import Becoming.RuleCapture
import Becoming.ClosedCapture
import Becoming.EvaluativeIndependence
import Becoming.Significance
import Becoming.GrammarMap
import Becoming.Junctures

/-!
# Reflective Capture, Competing Clocks, and `AG EF` Open-Future Preservation (`ConstructiveSynthesis.ReflectiveCapture`)

AI-written (Wave 3A Crown 3, 28 November 2026). Pure `Init` + `Becoming.*` module (`0` axioms:
no Mathlib, no `propext`, no `Classical.choice`, no `Quot.sound`, no `funext`, clean non-financial
naming per `08-METHOD.md`).

Elevates the structural mathematics behind self-reinforcing capture ("meta-attractor") into four
checkable theorem families:

1. **Genuinely Rule-Stateful Capture (`StatefulReadsShare`):**
   - Documents the memoryless reflexivity degeneracy of `Becoming.RuleCapture.ReadsShare`
     (`readsShare_memoryless_equiv`: `M.Equiv (h x g) (h x g')` for all `g, g'`).
   - Introduces `StatefulReadsShare` (`P.le x y → M.le g g' → M.le (h x g) (h y g')`), proves
     `readsShare_implies_stateful`, gives a concrete separating witness `h x g = x + g` on `Nat`
     (`stateful_strictly_weaker_witness`), proves all core lock persistence and order-preservation
     laws (`stateful_turn_locked`, `stateful_locked_stays`, `stateful_locked_rises`,
     `stateful_locked_not_below`, `stateful_order_kept`), and separates stateful capture from
     memoryless capture on downward rule perturbations (`stateful_upward_perturbation_stays_above`
     vs. `stateful_downward_perturbation_not_reabsorbed`).
2. **Reflective Self-Blinding Trap (`P3 + ClosedCapture`) & Lawvere Blind-Spot Impossibility:**
   - Defines `ReflectiveLoop` with self-rewriting observation map `updateQ : (X → Q) → R → (X → Q)`,
     self-contained coarsening (`FactorsThroughCurrent`), and closed-loop indistinguishability
     (`RespectsObs`, `ClosedLoopIndist`).
   - Proves irreversible quotient coarsening (`self_blinding_coarsening_irreversible`), absorbing
     trap persistence (`self_blinding_trap_persists`, `self_blinding_trap_after_coarsening`), an
     initially-blind draining-vs-surviving witness (`self_blinding_concrete_witness`), and an
     **active rewrite-induced self-blinding witness** (`active_self_blinding_rewrite_witness`)
     where `q₀` genuinely distinguishes `x₁` and `x₂` at `t = 0` (`q₀ x₁ ≠ q₀ x₂`, differing
     observation-mediated receipts), the `t = 0 → 1` coarsening rewrite `q₁ = h ∘ q₀` actively
     collapses `q₁ x₁ = q₁ x₂` with `RespectsObs` from step `1` onward, and for all `t ≥ 1`
     `x₁` survives while `x₂` drains to `0` under permanently identical `q_t`, observations,
     rules, and receipts.
   - Proves Lawvere's reflective blind-spot impossibility (`lawvere_reflective_blind_spot`,
     `lawvere_reflective_blind_spot_witness`, `lawvere_self_refining_unfolding_never_closes`) via
     `Becoming.Diagonal.gap_unsaid` and `Becoming.Diagonal.Unfolds`.
3. **Sharp Reflective Competing Clocks Iff Law (`reflective_competing_clocks_iff`):**
   - Operational discrete-time race (`CompetingClocks`, `RaceEnv`, `AdmissibleEnv`, `obsAt`,
     `obsHist`, `CausalPolicy`, `raceStateAt`) with unavoidable sequential delays `τ_detect` and
     `τ_switch`, three irreversible deadlines `τ_deplete`, `τ_lockout`, `τ_self_blind`, explicit
     tie priority (completing at `t_done = D` is too late), and nominal soundness under admissible
     disturbances.
   - Inside the modeled causal-delay environment family `AdmissibleEnv`, proves the exact
     biconditional `reflective_competing_clocks_iff`:
     `(∃ π, EscapesEveryDisturbance C π) ↔ C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)`,
     together with exact boundary sharpness (`reflective_clocks_boundary_sharpness`) and all three
     individual clock bottlenecks (`depletion_bottleneck_blocks`, `lockout_bottleneck_blocks`,
     `self_blinding_bottleneck_blocks`).
4. **`AG EF` Open-Future Reachability Preservation & Firewall 2 (`not_entails`):**
   - Defines `OpenFuture P targets s` (`AG EF`), proves `openFuture_invariant`, CTL one-step
     characterization `openFuture_step_iff`, and the exact structural identity
     `openFuture_iff_kernel_reachAll` (`OpenFuture P targets s ↔ Viability.Kernel P (reachAll) s`,
     `Iff.rfl`). Clarifies honestly that `OpenFuture` is NOT universally stronger than arbitrary
     safety guards (`openFuture_not_stronger_than_arbitrary_safety`), rather it strictly
     strengthens *local/static* safety guards that permit an irreversible safe trap branch
     (`openFuture_strictly_stronger_than_safety`).
   - Shows `OpenFuture` is not closed under arbitrary coupled sub-processes / irreversible
     synchronization restrictions (`openFuture_lost_under_irreversible_coupling`) vs. general
     preservation under revocable handoffs (`openFuture_preserved_under_revocable_handoff`,
     `openFuture_preserved_under_step_lifting_handoff`, `revocable_coupling_preserves_openFuture`).
   - Proves Firewall 2 (`openFuture_independent_of_significance`, `openFuture_not_entails_target_choice`,
     `openFuture_not_entails_unrestricted`, `openFuture_not_entails_target_protection_duty`,
     `openFuture_firewall_concrete_witness`) as a clean parametricity /
     `Becoming.EvaluativeIndependence.independent_of_dynamics` consequence: holding `(P, targets, s)`
     fixed, `OpenFuture` does not read external evaluative parameters and therefore never entails
     `Becoming.Unrestricted` or any non-universal normative ranking.

Rule 2 note: each theorem holds of whatever actual system satisfies its stated premises
(monotone rule update, quotient-factoring observation rewrite, causal prefix masking, revocable
return paths). Recognizing that a real institution, training loop, or coupled system meets those
premises is empirical and outside the proof. No ethical axiom is assumed or derived.
-/

namespace ConstructiveSynthesis.ReflectiveCapture

open Becoming Generative

universe u v w z

/-! ## Section 1: Genuinely Rule-Stateful Capture (`StatefulReadsShare`) -/

section StatefulCapture

variable {S : Type u} {R : Type v}

/-- **Memoryless degeneracy of `Becoming.RuleCapture.ReadsShare`:**
setting `x = y` via `P.refl x` forces `h x g` and `h x g'` to be order-equivalent in `M`
for every pair of prior rules `g, g'`. -/
theorem readsShare_memoryless_equiv {P : Ideals.Preorder S} {M : Ideals.Preorder R}
    {h : S → R → R} (hMem : RuleCapture.ReadsShare P M h) (x : S) (g g' : R) :
    M.Equiv (h x g) (h x g') :=
  ⟨hMem x x g g' (P.refl x), hMem x x g' g (P.refl x)⟩

/-- **Genuinely rule-stateful monotone reading:** a rule update `h : S → R → R` is monotone
jointly in the fast share (`P`) and the previous rule (`M`), allowing genuine rule memory
without collapsing `h x g` across distinct rules `g, g'`. -/
def StatefulReadsShare (P : Ideals.Preorder S) (M : Ideals.Preorder R) (h : S → R → R) : Prop :=
  ∀ x y g g', P.le x y → M.le g g' → M.le (h x g) (h y g')

/-- The legacy memoryless `RuleCapture.ReadsShare` is a special case of `StatefulReadsShare`. -/
theorem readsShare_implies_stateful {P : Ideals.Preorder S} {M : Ideals.Preorder R}
    {h : S → R → R} (hMem : RuleCapture.ReadsShare P M h) :
    StatefulReadsShare P M h :=
  fun x y g g' hxy _ => hMem x y g g' hxy

/-- Reversing both preorders preserves `StatefulReadsShare`. -/
theorem StatefulReadsShare.reverse {P : Ideals.Preorder S} {M : Ideals.Preorder R}
    {h : S → R → R} (hMono : StatefulReadsShare P M h) :
    StatefulReadsShare (RuleCapture.reverse P) (RuleCapture.reverse M) h :=
  fun x y g g' hxy hgg' => hMono y x g' g hxy hgg'

/-- Canonical `Nat` preorder under `Nat.le`. -/
def natPreorder : Ideals.Preorder Nat where
  le := Nat.le
  refl := Nat.le_refl
  trans := @Nat.le_trans

/-- **Strict weakening witness:** `h x g = x + g` on `Nat` satisfies `StatefulReadsShare`
yet fails `Becoming.RuleCapture.ReadsShare` because it genuinely remembers rule `g`. -/
theorem stateful_strictly_weaker_witness :
    StatefulReadsShare natPreorder natPreorder (fun x g => x + g) ∧
      ¬ RuleCapture.ReadsShare natPreorder natPreorder (fun x g => x + g) := by
  refine ⟨fun _ _ _ _ hxy hgg' => Nat.add_le_add hxy hgg', fun hMem => ?_⟩
  have hbad : 0 + 1 ≤ 0 + 0 := hMem 0 0 1 0 (Nat.le_refl 0)
  exact Nat.not_succ_le_zero 0 hbad

section StatefulLock

variable {P : Ideals.Preorder S} {M : Ideals.Preorder R} {favours : R → Prop}
  {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}

/-- **One turn preserves lock under genuinely rule-stateful updates**, and lowers neither share
nor rule: `lock.2 : M.le g (h x g)` supplies the exact rule-order premise needed on reading steps. -/
theorem stateful_turn_locked (raises : RuleCapture.Raises P favours f)
    (monotone : StatefulReadsShare P M h)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g') :
    ∀ (b : Bool) (p : S × R), RuleCapture.Locked M favours h p →
      RuleCapture.Locked M favours h (Pace.turn f h b p) ∧
        P.le p.1 (Pace.turn f h b p).1 ∧ M.le p.2 (Pace.turn f h b p).2
  | true, (x, g), lock =>
    ⟨⟨upper lock.2 lock.1, monotone x (f x g) g (h x g) (raises x g lock.1) lock.2⟩,
      raises x g lock.1, lock.2⟩
  | false, (x, g), lock =>
    ⟨⟨lock.1, M.trans lock.2 (monotone x (f x g) g g (raises x g lock.1) (M.refl g))⟩,
      raises x g lock.1, M.refl g⟩

/-- **A locked configuration stays locked at every later step** under `StatefulReadsShare`. -/
theorem stateful_locked_stays (raises : RuleCapture.Raises P favours f)
    (monotone : StatefulReadsShare P M h)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g') {c : S × R} {t : Nat}
    (locked : RuleCapture.Locked M favours h (Pace.paced f h reads c t)) :
    ∀ k, RuleCapture.Locked M favours h (Pace.paced f h reads c (t + k)) :=
  Pace.stays_turned (fun b p lock => (stateful_turn_locked raises monotone upper b p lock).1) c locked

/-- **Locked under `StatefulReadsShare`, neither share nor rule falls across any step.** -/
theorem stateful_locked_rises (raises : RuleCapture.Raises P favours f)
    (monotone : StatefulReadsShare P M h)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g') {c : S × R} {t : Nat}
    (locked : RuleCapture.Locked M favours h (Pace.paced f h reads c t)) (k : Nat) :
    P.le (Pace.paced f h reads c (t + k)).1 (Pace.paced f h reads c (t + k + 1)).1 ∧
      M.le (Pace.paced f h reads c (t + k)).2 (Pace.paced f h reads c (t + k + 1)).2 :=
  have turned := stateful_turn_locked raises monotone upper (reads (t + k)) _
    (stateful_locked_stays raises monotone upper locked k)
  ⟨Eq.subst (motive := fun q : S × R => P.le (Pace.paced f h reads c (t + k)).1 q.1)
      (Pace.paced_succ c (t + k)).symm turned.2.1,
   Eq.subst (motive := fun q : S × R => M.le (Pace.paced f h reads c (t + k)).2 q.2)
      (Pace.paced_succ c (t + k)).symm turned.2.2⟩

/-- **Locked under `StatefulReadsShare`, neither share nor rule ever drops below step `t`.** -/
theorem stateful_locked_not_below (raises : RuleCapture.Raises P favours f)
    (monotone : StatefulReadsShare P M h)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g') {c : S × R} {t : Nat}
    (locked : RuleCapture.Locked M favours h (Pace.paced f h reads c t)) :
    ∀ k, P.le (Pace.paced f h reads c t).1 (Pace.paced f h reads c (t + k)).1 ∧
      M.le (Pace.paced f h reads c t).2 (Pace.paced f h reads c (t + k)).2 := fun k =>
  (Pace.stays_turned (Q := fun q => RuleCapture.Locked M favours h q ∧
      P.le (Pace.paced f h reads c t).1 q.1 ∧ M.le (Pace.paced f h reads c t).2 q.2)
    (fun b q held =>
      have turned := stateful_turn_locked raises monotone upper b q held.1
      ⟨turned.1, P.trans held.2.1 turned.2.1, M.trans held.2.2 turned.2.2⟩)
    c ⟨locked, P.refl _, M.refl _⟩ k).2

/-- **Order preservation under `StatefulReadsShare`:** two courses ordered at start remain ordered
at every step in both share and rule. -/
theorem stateful_order_kept
    (selects : ∀ x y g g', P.le x y → M.le g g' → P.le (f x g) (f y g'))
    (monotone : StatefulReadsShare P M h) {c c' : S × R}
    (le : P.le c.1 c'.1) (le' : M.le c.2 c'.2) :
    ∀ t, P.le (Pace.paced f h reads c t).1 (Pace.paced f h reads c' t).1 ∧
      M.le (Pace.paced f h reads c t).2 (Pace.paced f h reads c' t).2
  | 0 => ⟨le, le'⟩
  | t + 1 =>
    have now := stateful_order_kept selects monotone le le' t
    have step : ∀ b : Bool,
        P.le (Pace.turn f h b (Pace.paced f h reads c t)).1
          (Pace.turn f h b (Pace.paced f h reads c' t)).1 ∧
        M.le (Pace.turn f h b (Pace.paced f h reads c t)).2
          (Pace.turn f h b (Pace.paced f h reads c' t)).2
      | true => ⟨selects _ _ _ _ now.1 now.2, monotone _ _ _ _ now.1 now.2⟩
      | false => ⟨selects _ _ _ _ now.1 now.2, now.2⟩
    Eq.subst (motive := fun p : S × R => P.le p.1 (Pace.paced f h reads c' (t + 1)).1 ∧
        M.le p.2 (Pace.paced f h reads c' (t + 1)).2) (Pace.paced_succ c t).symm
      (Eq.subst (motive := fun p : S × R =>
          P.le (Pace.turn f h (reads t) (Pace.paced f h reads c t)).1 p.1 ∧
            M.le (Pace.turn f h (reads t) (Pace.paced f h reads c t)).2 p.2)
        (Pace.paced_succ c' t).symm (step (reads t)))

/-- **Upward rule perturbation stays at or above the locked trajectory** when selection and
stateful rule update are jointly monotone. -/
theorem stateful_upward_perturbation_stays_above
    (raises : RuleCapture.Raises P favours f)
    (selects : ∀ x y g g', P.le x y → M.le g g' → P.le (f x g) (f y g'))
    (monotone : StatefulReadsShare P M h)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g')
    {x : S} {g g' : R} (before : RuleCapture.Locked M favours h (x, g))
    (above : M.le g g') (t : Nat) :
    P.le x (Pace.paced f h reads (x, g') t).1 ∧
      M.le g (Pace.paced f h reads (x, g') t).2 :=
  have kept := stateful_order_kept (reads := reads) selects monotone (P.refl x) above t
  have base := Eq.subst (motive := fun n =>
      P.le x (Pace.paced f h reads (x, g) n).1 ∧ M.le g (Pace.paced f h reads (x, g) n).2)
    (Nat.zero_add t)
    (stateful_locked_not_below (reads := reads) (c := (x, g)) (t := 0) raises monotone upper before t)
  ⟨P.trans base.1 kept.1, M.trans base.2 kept.2⟩

/-- **Behavioral separation from memoryless capture:** unlike `RuleCapture.perturbation_absorbed`,
a genuinely stateful rule update (`h x g = x + g`, `f x g = x`) preserves a downward favouring
rule perturbation `10 ↦ 1` rather than resetting it back to `10` at the next reading step. -/
theorem stateful_downward_perturbation_not_reabsorbed :
    let f : Nat → Nat → Nat := fun x _ => x
    let h : Nat → Nat → Nat := fun x g => x + g
    let fav : Nat → Prop := fun g => 1 ≤ g
    let reads : Nat → Bool := fun _ => true
    RuleCapture.Raises natPreorder fav f ∧
      StatefulReadsShare natPreorder natPreorder h ∧
      RuleCapture.Locked natPreorder fav h (0, 10) ∧
      fav 1 ∧
      ¬ natPreorder.le 10 (Pace.paced f h reads (0, 1) 1).2 :=
  ⟨fun x _ _ => Nat.le_refl x,
   fun _ _ _ _ hxy hgg' => Nat.add_le_add hxy hgg',
   ⟨Nat.succ_le_succ (Nat.zero_le 9), Nat.le_refl 10⟩,
   Nat.le_refl 1,
   show ¬ (10 ≤ 1) by decide⟩

end StatefulLock

end StatefulCapture

/-! ## Section 2: Reflective Self-Blinding Trap (`P3 + ClosedCapture`) & Lawvere Blind-Spot Impossibility -/

section ReflectiveSelfBlinding

/-- A closed-loop reflective system whose observation map `q : X → Q` is itself rewritten by
`updateQ` from the current observation map and active rule. -/
structure ReflectiveLoop (X : Type u) (Q : Type v) (R : Type w) (Rec : Type z) where
  stepX : X → R → X
  stepR : X → R → R
  receipt : X → R → Rec
  updateQ : (X → Q) → R → (X → Q)

/-- Instantaneous closed-loop configuration `(state, obs, rule)`. -/
structure ReflectiveState (X : Type u) (Q : Type v) (R : Type w) where
  state : X
  obs : X → Q
  rule : R

/-- One closed-loop step updating state, observation map, and rule simultaneously. -/
def ReflectiveLoop.step {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (st : ReflectiveState X Q R) : ReflectiveState X Q R where
  state := L.stepX st.state st.rule
  obs := L.updateQ st.obs st.rule
  rule := L.stepR st.state st.rule

/-- `t`-step trajectory of a `ReflectiveLoop` from `(x₀, q₀, g₀)`. -/
def ReflectiveLoop.run {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (x₀ : X) (q₀ : X → Q) (g₀ : R) :
    Nat → ReflectiveState X Q R
  | 0 => ⟨x₀, q₀, g₀⟩
  | t + 1 => L.step (L.run x₀ q₀ g₀ t)

/-- Receipt emitted at step `t` along a reflective trajectory. -/
def ReflectiveLoop.receiptAt {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (x₀ : X) (q₀ : X → Q) (g₀ : R) (t : Nat) : Rec :=
  L.receipt (L.run x₀ q₀ g₀ t).state (L.run x₀ q₀ g₀ t).rule

/-- **Self-contained coarsening condition:** the rewritten observation map `L.updateQ q g` factors
through the current observation quotient `q` (`q' = h ∘ q`), so the selector cannot manufacture
distinctions outside what it currently observes. -/
def FactorsThroughCurrent {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (q : X → Q) (g : R) : Prop :=
  ∃ h : Q → Q, ∀ x, L.updateQ q g x = h (q x)

/-- Closed-loop dynamics (`stepX`, `stepR`, `receipt`) preserve `q`-indistinguishability. -/
def RespectsObs {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (q : X → Q) : Prop :=
  ∀ x y g', q x = q y →
    q (L.stepX x g') = q (L.stepX y g') ∧
      L.stepR x g' = L.stepR y g' ∧
      L.receipt x g' = L.receipt y g'

/-- **Closed-loop indistinguishability:** `x₁` and `x₂` agree under `q`, agree in immediate
rule update and receipt at `g`, and the closed-loop transitions respect `q`-indistinguishability. -/
def ClosedLoopIndist {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (q : X → Q) (x₁ x₂ : X) (g : R) : Prop :=
  q x₁ = q x₂ ∧
    L.stepR x₁ g = L.stepR x₂ g ∧
    L.receipt x₁ g = L.receipt x₂ g ∧
    RespectsObs L q

/-- Convenience constructor building `ClosedLoopIndist` directly from `q x₁ = q x₂` and
`RespectsObs L q`. -/
theorem ClosedLoopIndist.of_respects {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    {L : ReflectiveLoop X Q R Rec} {q : X → Q} {x₁ x₂ : X} {g : R}
    (heq : q x₁ = q x₂) (hResp : RespectsObs L q) :
    ClosedLoopIndist L q x₁ x₂ g :=
  ⟨heq, (hResp x₁ x₂ g heq).2.1, (hResp x₁ x₂ g heq).2.2, hResp⟩

/-- **Irreversible observation coarsening:** when every `updateQ` factors through the current
observation map, every future map `q_{t+k}` factors through `q_t`; hence any distinction erased
at step `t` (`q_t y₁ = q_t y₂`) stays erased at every later step `t + k`. -/
theorem self_blinding_coarsening_irreversible {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec)
    (hFactor : ∀ q g, FactorsThroughCurrent L q g)
    (x₀ : X) (q₀ : X → Q) (g₀ : R) (t : Nat) :
    ∀ k, ∃ H : Q → Q, ∀ x, (L.run x₀ q₀ g₀ (t + k)).obs x = H ((L.run x₀ q₀ g₀ t).obs x)
  | 0 => ⟨fun y => y, fun _ => rfl⟩
  | k + 1 =>
    match self_blinding_coarsening_irreversible L hFactor x₀ q₀ g₀ t k with
    | ⟨H, hH⟩ =>
      match hFactor (L.run x₀ q₀ g₀ (t + k)).obs (L.run x₀ q₀ g₀ (t + k)).rule with
      | ⟨hstep, hEq⟩ =>
        ⟨fun y => hstep (H y), fun x =>
          (hEq x).trans (congrArg hstep (hH x))⟩

/-- Corollary: once two states are merged by `q_t`, they remain merged under `q_{t+k}` forever. -/
theorem self_blinding_merges_stay_merged {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec)
    (hFactor : ∀ q g, FactorsThroughCurrent L q g)
    (x₀ : X) (q₀ : X → Q) (g₀ : R) {t : Nat} {y₁ y₂ : X}
    (hMerged : (L.run x₀ q₀ g₀ t).obs y₁ = (L.run x₀ q₀ g₀ t).obs y₂) (k : Nat) :
    (L.run x₀ q₀ g₀ (t + k)).obs y₁ = (L.run x₀ q₀ g₀ (t + k)).obs y₂ :=
  match self_blinding_coarsening_irreversible L hFactor x₀ q₀ g₀ t k with
  | ⟨H, hH⟩ => (hH y₁).trans ((congrArg H hMerged).trans (hH y₂).symm)

/-- Internal inductive invariant tracking synchronized `q₀`-agreement, evolved observation map,
and active rule across two reflective runs. -/
theorem self_blinding_trap_core {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) {q₀ : X → Q} {x₁ x₂ : X} {g₀ : R}
    (hInd : ClosedLoopIndist L q₀ x₁ x₂ g₀) :
    ∀ t, q₀ (L.run x₁ q₀ g₀ t).state = q₀ (L.run x₂ q₀ g₀ t).state ∧
      (L.run x₁ q₀ g₀ t).obs = (L.run x₂ q₀ g₀ t).obs ∧
      (L.run x₁ q₀ g₀ t).rule = (L.run x₂ q₀ g₀ t).rule
  | 0 => ⟨hInd.1, rfl, rfl⟩
  | t + 1 =>
    have ih := self_blinding_trap_core L hInd t
    have hResp := hInd.2.2.2 _ _ (L.run x₁ q₀ g₀ t).rule ih.1
    ⟨hResp.1.trans (congrArg (fun g => q₀ (L.stepX (L.run x₂ q₀ g₀ t).state g)) ih.2.2),
     (congrArg (fun q => L.updateQ q (L.run x₁ q₀ g₀ t).rule) ih.2.1).trans
       (congrArg (L.updateQ (L.run x₂ q₀ g₀ t).obs) ih.2.2),
     hResp.2.1.trans (congrArg (L.stepR (L.run x₂ q₀ g₀ t).state) ih.2.2)⟩

/-- **Absorbing Reflective Self-Blinding Trap (`P3 + ClosedCapture`):**
if `L.updateQ` always factors through the current observation quotient and closed-loop
transitions respect initial indistinguishability (`ClosedLoopIndist L q₀ x₁ x₂ g₀`), then at
EVERY future step `t : Nat`:
1. Both runs evolve the exact same observation map `q_t`;
2. Both states remain indistinguishable under the evolved observation map `q_t`;
3. Both runs carry identical active rules `g_t`;
4. Both runs emit identical receipts `receipt_t`. -/
theorem self_blinding_trap_persists {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec)
    (hFactor : ∀ q g, FactorsThroughCurrent L q g)
    {q₀ : X → Q} {x₁ x₂ : X} {g₀ : R}
    (hInd : ClosedLoopIndist L q₀ x₁ x₂ g₀) (t : Nat) :
    (L.run x₁ q₀ g₀ t).obs = (L.run x₂ q₀ g₀ t).obs ∧
      (L.run x₁ q₀ g₀ t).obs (L.run x₁ q₀ g₀ t).state =
        (L.run x₂ q₀ g₀ t).obs (L.run x₂ q₀ g₀ t).state ∧
      (L.run x₁ q₀ g₀ t).rule = (L.run x₂ q₀ g₀ t).rule ∧
      L.receiptAt x₁ q₀ g₀ t = L.receiptAt x₂ q₀ g₀ t := by
  have core := self_blinding_trap_core L hInd t
  have hCoarse := self_blinding_coarsening_irreversible L hFactor x₁ q₀ g₀ 0 t
  have hObsEq : (L.run x₁ q₀ g₀ t).obs (L.run x₁ q₀ g₀ t).state =
      (L.run x₂ q₀ g₀ t).obs (L.run x₂ q₀ g₀ t).state := by
    cases hCoarse with
    | intro H hH =>
      have h1 : (L.run x₁ q₀ g₀ t).obs (L.run x₁ q₀ g₀ t).state =
          H (q₀ (L.run x₁ q₀ g₀ t).state) :=
        Eq.subst (motive := fun n => (L.run x₁ q₀ g₀ n).obs (L.run x₁ q₀ g₀ t).state =
            H (q₀ (L.run x₁ q₀ g₀ t).state)) (Nat.zero_add t) (hH (L.run x₁ q₀ g₀ t).state)
      have h2 : (L.run x₁ q₀ g₀ t).obs (L.run x₂ q₀ g₀ t).state =
          H (q₀ (L.run x₂ q₀ g₀ t).state) :=
        Eq.subst (motive := fun n => (L.run x₁ q₀ g₀ n).obs (L.run x₂ q₀ g₀ t).state =
            H (q₀ (L.run x₂ q₀ g₀ t).state)) (Nat.zero_add t) (hH (L.run x₂ q₀ g₀ t).state)
      have h3 : (L.run x₁ q₀ g₀ t).obs (L.run x₁ q₀ g₀ t).state =
          (L.run x₁ q₀ g₀ t).obs (L.run x₂ q₀ g₀ t).state :=
        h1.trans ((congrArg H core.1).trans h2.symm)
      exact h3.trans (congrFun core.2.1 (L.run x₂ q₀ g₀ t).state)
  have hRecEq : L.receiptAt x₁ q₀ g₀ t = L.receiptAt x₂ q₀ g₀ t :=
    (hInd.2.2.2 _ _ (L.run x₁ q₀ g₀ t).rule core.1).2.2.trans
      (congrArg (L.receipt (L.run x₂ q₀ g₀ t).state) core.2.2)
  exact ⟨core.2.1, hObsEq, core.2.2, hRecEq⟩

/-- Helper step on the hidden substrate coordinate of `selfBlindingWitnessLoop`. -/
def witnessStepSub (b : Nat) : Nat :=
  match Nat.decLe 5 b with
  | isTrue _ => b
  | isFalse _ => b - 1

/-- Helper observation-map rewrite of `selfBlindingWitnessLoop`. -/
def witnessUpdateQ (q : Nat × Nat → Nat) (g : Nat) : Nat × Nat → Nat :=
  match Nat.decLe 4 g with
  | isTrue _ => fun _ => 0
  | isFalse _ => q

/-- Concrete self-blinding loop on `Nat × Nat` `(visibleScore, hiddenSubstrate)`:
once the rule reaches `4`, `updateQ` collapses all observations to constant `0`; meanwhile states
with substrate `≥ 5` sustain substrate `5` forever whereas states below `5` drain to `0`. -/
def selfBlindingWitnessLoop : ReflectiveLoop (Nat × Nat) Nat Nat Nat where
  stepX p _ := (p.1 + 1, witnessStepSub p.2)
  stepR p g := p.1 + g
  receipt p g := p.1 + g
  updateQ := witnessUpdateQ

/-- `selfBlindingWitnessLoop` always factors through the current observation map. -/
theorem selfBlindingWitnessLoop_factors (q : Nat × Nat → Nat) (g : Nat) :
    FactorsThroughCurrent selfBlindingWitnessLoop q g := by
  change ∃ h : Nat → Nat, ∀ x, witnessUpdateQ q g x = h (q x)
  unfold witnessUpdateQ
  cases Nat.decLe 4 g with
  | isTrue _ => exact ⟨fun _ => 0, fun _ => rfl⟩
  | isFalse _ => exact ⟨fun y => y, fun _ => rfl⟩

/-- Substrate evolution along `selfBlindingWitnessLoop` from `(2, 5)` stays `5` forever. -/
theorem witness_surviving_substrate :
    ∀ t, (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state.2 = 5
  | 0 => rfl
  | t + 1 => by
    have ih := witness_surviving_substrate t
    change witnessStepSub (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state.2 = 5
    rw [ih]
    rfl

/-- Substrate evolution along `selfBlindingWitnessLoop` from `(2, 3)` drains to `0` by step `3`
and remains `0` for every later step. -/
theorem witness_draining_substrate_zero :
    ∀ k, (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 (3 + k)).state.2 = 0
  | 0 => rfl
  | k + 1 => by
    have ih := witness_draining_substrate_zero k
    change witnessStepSub (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 (3 + k)).state.2 = 0
    rw [ih]
    rfl

/-- Once `selfBlindingWitnessLoop` reaches step `3` (`g₂ = 6 ≥ 4`), the evolved observation map
is globally blind (`0` on every state `x : Nat × Nat`) at every later step `3 + k`. -/
theorem witness_blind_from_three :
    ∀ k x, (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).obs x = 0
  | 0, _ => rfl
  | k + 1, x => by
    have ih := witness_blind_from_three k
    change witnessUpdateQ (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).obs
        (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).rule x = 0
    unfold witnessUpdateQ
    cases Nat.decLe 4 (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).rule with
    | isTrue _ => rfl
    | isFalse _ => exact ih x

/-- **Concrete initially-blind trap witness:** starting already indistinguishable under `q₀ = Prod.fst`,
`x₁ = (2, 5)` sustains positive substrate `5` forever while `x₂ = (2, 3)` drains to `0` from step `3`
onward; at EVERY step `t : Nat`, both produce identical evolved observation maps, identical observations
`q_t x₁_t = q_t x₂_t`, identical rules `g_t`, and identical receipts — and by step `3`, `q_t` collapses
globally to `0`. (See `active_self_blinding_rewrite_witness` below for active rewrite-induced blindness
starting from an initially distinguishing `q₀`.) -/
theorem self_blinding_concrete_witness :
    (∀ t, 0 < (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state.2) ∧
      (∀ k, (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 (3 + k)).state.2 = 0) ∧
      (∀ t,
        (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).obs
            (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state =
          (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 t).obs
            (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 t).state ∧
        (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).rule =
          (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 t).rule ∧
        selfBlindingWitnessLoop.receiptAt (2, 5) Prod.fst 1 t =
          selfBlindingWitnessLoop.receiptAt (2, 3) Prod.fst 1 t) ∧
      (∀ k x, (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).obs x = 0) := by
  have hInd : ClosedLoopIndist selfBlindingWitnessLoop Prod.fst (2, 5) (2, 3) 1 :=
    ClosedLoopIndist.of_respects rfl (fun p q g' heq =>
      ⟨congrArg (· + 1) heq, congrArg (· + g') heq, congrArg (· + g') heq⟩)
  refine ⟨fun t => (witness_surviving_substrate t).symm ▸ Nat.zero_lt_succ 4,
    witness_draining_substrate_zero, fun t => ?_, witness_blind_from_three⟩
  have hTrap := self_blinding_trap_persists selfBlindingWitnessLoop
    selfBlindingWitnessLoop_factors hInd t
  exact ⟨hTrap.2.1, hTrap.2.2.1, hTrap.2.2.2⟩

/-- Time-shift composition of reflective trajectories: running `t + k` steps equals running `k`
steps from the configuration reached at step `t`. -/
theorem ReflectiveLoop.run_add {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (x₀ : X) (q₀ : X → Q) (g₀ : R) (t : Nat) :
    ∀ k, L.run x₀ q₀ g₀ (t + k) =
      L.run (L.run x₀ q₀ g₀ t).state (L.run x₀ q₀ g₀ t).obs (L.run x₀ q₀ g₀ t).rule k
  | 0 => rfl
  | k + 1 => congrArg L.step (L.run_add x₀ q₀ g₀ t k)

/-- Observation-mediated receipt `(q_t x_t, g_t)` emitted through the selector's current
observation map `q_t` at step `t`. -/
def ReflectiveLoop.obsReceiptAt {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec) (x₀ : X) (q₀ : X → Q) (g₀ : R) (t : Nat) : Q × R :=
  ((L.run x₀ q₀ g₀ t).obs (L.run x₀ q₀ g₀ t).state, (L.run x₀ q₀ g₀ t).rule)

/-- **Rewrite-Induced Absorbing Self-Blinding Trap:**
even when `q₀` initially distinguishes `x₁` and `x₂` (`q₀ x₁ ≠ q₀ x₂`), if at step `t₀` the
selector's coarsening update synchronizes `(q_{t₀}, g_{t₀})` and establishes
`ClosedLoopIndist L q_{t₀} x₁_{t₀} x₂_{t₀} g_{t₀}`, then under `FactorsThroughCurrent` every
later step `t₀ + k` keeps identical `q_{t₀+k}`, identical observations `q_{t₀+k} x_{t₀+k}`,
identical rules `g_{t₀+k}`, identical loop receipts, and identical observation-mediated receipts. -/
theorem self_blinding_trap_after_coarsening {X : Type u} {Q : Type v} {R : Type w} {Rec : Type z}
    (L : ReflectiveLoop X Q R Rec)
    (hFactor : ∀ q g, FactorsThroughCurrent L q g)
    {q₀ : X → Q} {x₁ x₂ : X} {g₀ : R} {t₀ : Nat}
    (hObsSync : (L.run x₁ q₀ g₀ t₀).obs = (L.run x₂ q₀ g₀ t₀).obs)
    (hRuleSync : (L.run x₁ q₀ g₀ t₀).rule = (L.run x₂ q₀ g₀ t₀).rule)
    (hIndAt : ClosedLoopIndist L (L.run x₁ q₀ g₀ t₀).obs
      (L.run x₁ q₀ g₀ t₀).state (L.run x₂ q₀ g₀ t₀).state (L.run x₁ q₀ g₀ t₀).rule)
    (k : Nat) :
    (L.run x₁ q₀ g₀ (t₀ + k)).obs = (L.run x₂ q₀ g₀ (t₀ + k)).obs ∧
      (L.run x₁ q₀ g₀ (t₀ + k)).obs (L.run x₁ q₀ g₀ (t₀ + k)).state =
        (L.run x₂ q₀ g₀ (t₀ + k)).obs (L.run x₂ q₀ g₀ (t₀ + k)).state ∧
      (L.run x₁ q₀ g₀ (t₀ + k)).rule = (L.run x₂ q₀ g₀ (t₀ + k)).rule ∧
      L.receiptAt x₁ q₀ g₀ (t₀ + k) = L.receiptAt x₂ q₀ g₀ (t₀ + k) ∧
      L.obsReceiptAt x₁ q₀ g₀ (t₀ + k) = L.obsReceiptAt x₂ q₀ g₀ (t₀ + k) := by
  have hTrap := self_blinding_trap_persists L hFactor hIndAt k
  have hRun1 := L.run_add x₁ q₀ g₀ t₀ k
  have hRun2 : L.run x₂ q₀ g₀ (t₀ + k) =
      L.run (L.run x₂ q₀ g₀ t₀).state (L.run x₁ q₀ g₀ t₀).obs (L.run x₁ q₀ g₀ t₀).rule k := by
    rw [L.run_add x₂ q₀ g₀ t₀ k, hObsSync, hRuleSync]
  have hRec1 : L.receiptAt x₁ q₀ g₀ (t₀ + k) =
      L.receiptAt (L.run x₁ q₀ g₀ t₀).state (L.run x₁ q₀ g₀ t₀).obs (L.run x₁ q₀ g₀ t₀).rule k := by
    unfold ReflectiveLoop.receiptAt
    rw [hRun1]
  have hRec2 : L.receiptAt x₂ q₀ g₀ (t₀ + k) =
      L.receiptAt (L.run x₂ q₀ g₀ t₀).state (L.run x₁ q₀ g₀ t₀).obs (L.run x₁ q₀ g₀ t₀).rule k := by
    unfold ReflectiveLoop.receiptAt
    rw [hRun2]
  have hObsEq : (L.run x₁ q₀ g₀ (t₀ + k)).obs = (L.run x₂ q₀ g₀ (t₀ + k)).obs := by
    rw [hRun1, hRun2]
    exact hTrap.1
  have hValEq : (L.run x₁ q₀ g₀ (t₀ + k)).obs (L.run x₁ q₀ g₀ (t₀ + k)).state =
      (L.run x₂ q₀ g₀ (t₀ + k)).obs (L.run x₂ q₀ g₀ (t₀ + k)).state := by
    rw [hRun1, hRun2]
    exact hTrap.2.1
  have hRuleEq : (L.run x₁ q₀ g₀ (t₀ + k)).rule = (L.run x₂ q₀ g₀ (t₀ + k)).rule := by
    rw [hRun1, hRun2]
    exact hTrap.2.2.1
  have hLoopRecEq : L.receiptAt x₁ q₀ g₀ (t₀ + k) = L.receiptAt x₂ q₀ g₀ (t₀ + k) := by
    rw [hRec1, hRec2]
    exact hTrap.2.2.2
  have hObsRecEq : L.obsReceiptAt x₁ q₀ g₀ (t₀ + k) = L.obsReceiptAt x₂ q₀ g₀ (t₀ + k) := by
    unfold ReflectiveLoop.obsReceiptAt
    rw [hValEq, hRuleEq]
  exact ⟨hObsEq, hValEq, hRuleEq, hLoopRecEq, hObsRecEq⟩

/-- Coarsening observation rewrite that drops the substrate channel whenever `1 ≤ g`. -/
def activeCoarsenQ (q : (Nat × Nat) → (Nat × Nat)) (g : Nat) : (Nat × Nat) → (Nat × Nat) :=
  match Nat.decLe 1 g with
  | isTrue _ => fun x => ((q x).1, 0)
  | isFalse _ => q

/-- Full-visibility initial observation map `q₀ = id` observing both visible score and substrate. -/
def fullObs : (Nat × Nat) → (Nat × Nat) := fun x => x

/-- Reflective loop starting with full visibility (`fullObs`) whose coarsening update `activeCoarsenQ`
actively erases the substrate channel on step `0 → 1`. -/
def activeSelfBlindingLoop : ReflectiveLoop (Nat × Nat) (Nat × Nat) Nat Nat where
  stepX p _ := (p.1 + 1, witnessStepSub p.2)
  stepR p g := p.1 + g
  receipt p g := p.1 + g
  updateQ := activeCoarsenQ

/-- `activeSelfBlindingLoop` always factors through the current observation map (`q' = h ∘ q`). -/
theorem activeSelfBlindingLoop_factors (q : (Nat × Nat) → (Nat × Nat)) (g : Nat) :
    FactorsThroughCurrent activeSelfBlindingLoop q g := by
  change ∃ h : (Nat × Nat) → (Nat × Nat), ∀ x, activeCoarsenQ q g x = h (q x)
  unfold activeCoarsenQ
  cases Nat.decLe 1 g with
  | isTrue _ => exact ⟨fun y => (y.1, 0), fun _ => rfl⟩
  | isFalse _ => exact ⟨fun y => y, fun _ => rfl⟩

theorem active_surviving_substrate :
    ∀ t, (activeSelfBlindingLoop.run (2, 5) fullObs 1 t).state.2 = 5
  | 0 => rfl
  | t + 1 => by
    have ih := active_surviving_substrate t
    change witnessStepSub (activeSelfBlindingLoop.run (2, 5) fullObs 1 t).state.2 = 5
    rw [ih]
    rfl

theorem active_draining_substrate_zero :
    ∀ k, (activeSelfBlindingLoop.run (2, 3) fullObs 1 (3 + k)).state.2 = 0
  | 0 => rfl
  | k + 1 => by
    have ih := active_draining_substrate_zero k
    change witnessStepSub (activeSelfBlindingLoop.run (2, 3) fullObs 1 (3 + k)).state.2 = 0
    rw [ih]
    rfl

/-- **Active Self-Blinding Rewrite Witness (genuine `t = 0 → 1` collapse):**
1. At `t = 0`, `q₀ = fullObs` **genuinely distinguishes** `x₁ = (2, 5)` and `x₂ = (2, 3)`
   (`q₀ x₁ ≠ q₀ x₂`) and emits distinct observation-mediated receipts (`obsReceiptAt 0`);
2. `activeSelfBlindingLoop.updateQ` always factors through the current observation quotient
   (`FactorsThroughCurrent`);
3. On step `0 → 1`, the coarsening rewrite `q₁ = h ∘ q₀` actively collapses `q₁ x₁ = q₁ x₂`,
   satisfies `RespectsObs activeSelfBlindingLoop q₁`, and keeps `x₁` alive (`0 < substrate`) for
   all `t ≥ 1` while `x₂` drains to `0` from step `3` onward;
4. For ALL `t = 1 + k` (`k : Nat`), the evolved observation maps `q_t`, observations `q_t x_t`,
   rules `g_t`, loop receipts, and observation-mediated receipts remain permanently identical. -/
theorem active_self_blinding_rewrite_witness :
    let q₀ := fullObs
    let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
    let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
    (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
      (activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 0 ≠
        activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 0) ∧
      (∀ q g, FactorsThroughCurrent activeSelfBlindingLoop q g) ∧
      ((r₁ 1).obs (2, 5) = (r₁ 1).obs (2, 3) ∧ RespectsObs activeSelfBlindingLoop (r₁ 1).obs) ∧
      (∀ k, 0 < (r₁ (1 + k)).state.2) ∧
      (∀ k, (r₂ (3 + k)).state.2 = 0) ∧
      (∀ k,
        (r₁ (1 + k)).obs = (r₂ (1 + k)).obs ∧
        (r₁ (1 + k)).obs (r₁ (1 + k)).state = (r₂ (1 + k)).obs (r₂ (1 + k)).state ∧
        (r₁ (1 + k)).rule = (r₂ (1 + k)).rule ∧
        activeSelfBlindingLoop.receiptAt (2, 5) q₀ 1 (1 + k) =
          activeSelfBlindingLoop.receiptAt (2, 3) q₀ 1 (1 + k) ∧
        activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 (1 + k) =
          activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 (1 + k)) := by
  intro q₀ r₁ r₂
  have hDiff0 : q₀ (2, 5) ≠ q₀ (2, 3) := fun h =>
    Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (congrArg Prod.snd h))))
  have hDiffRec0 : activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 0 ≠
      activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 0 := fun h =>
    hDiff0 (congrArg Prod.fst h)
  have hResp1 : RespectsObs activeSelfBlindingLoop (r₁ 1).obs := by
    intro p r g' heq
    have heq' : (p.1, 0) = (r.1, 0) := heq
    have hf := congrArg Prod.fst heq'
    refine ⟨?_, congrArg (· + g') hf, congrArg (· + g') hf⟩
    show ((p.1 + 1, 0) : Nat × Nat) = (r.1 + 1, 0)
    exact congrArg (fun n => (n + 1, 0)) hf
  have hInd1 : ClosedLoopIndist activeSelfBlindingLoop (r₁ 1).obs (r₁ 1).state (r₂ 1).state (r₁ 1).rule :=
    ClosedLoopIndist.of_respects rfl hResp1
  refine ⟨hDiff0, hDiffRec0, activeSelfBlindingLoop_factors, ⟨rfl, hResp1⟩,
    fun k => (active_surviving_substrate (1 + k)).symm ▸ Nat.zero_lt_succ 4,
    active_draining_substrate_zero,
    fun k => self_blinding_trap_after_coarsening activeSelfBlindingLoop
      activeSelfBlindingLoop_factors (x₁ := (2, 5)) (x₂ := (2, 3)) (t₀ := 1) rfl rfl hInd1 k⟩

/-- **Lawvere Reflective Blind-Spot Impossibility:**
given any self-indexed observation/prediction family `ψ : A → A → B` and fixed-point-free
perturbation `f : B → B` (`Becoming.Diagonal.Moves same f`), no reflective agent `a : A` can
predict/observe its own induced diagonal perturbation `x ↦ f (ψ x x)`; whenever that diagonal
perturbation lies in the admissible plant perturbation family `Admissible`, some admissible plant
behavior escapes every reflective agent in `ψ`. -/
theorem lawvere_reflective_blind_spot {A : Type u} {B : Type v}
    {same : B → B → Prop} {f : B → B} (hMoves : Diagonal.Moves same f)
    (ψ : A → A → B) {Admissible : (A → B) → Prop}
    (hRealizable : Admissible (Diagonal.gap f ψ)) :
    (¬ ∃ a : A, ∀ x : A, same (ψ a x) (f (ψ x x))) ∧
      ∃ p : A → B, Admissible p ∧ ¬ Diagonal.Says same ψ p :=
  ⟨Diagonal.gap_unsaid hMoves ψ, ⟨Diagonal.gap f ψ, hRealizable, Diagonal.gap_unsaid hMoves ψ⟩⟩

/-- **Concrete realizable diagonal blind-spot witness:** for any Boolean reflective predictor
family `ψ : Nat → Nat → Bool`, the reactive negation plant `x ↦ !(ψ x x)` is admissible in the
reactive-perturbation family and escapes every reflective agent `a : Nat`. -/
theorem lawvere_reflective_blind_spot_witness (ψ : Nat → Nat → Bool) :
    let Admissible : (Nat → Bool) → Prop :=
      fun p => (∀ x, p x = false) ∨ (∀ x, p x = !(ψ x x))
    (¬ ∃ a : Nat, ∀ x : Nat, ψ a x = !(ψ x x)) ∧
      ∃ p : Nat → Bool, Admissible p ∧ ¬ Diagonal.Says Eq ψ p :=
  lawvere_reflective_blind_spot Diagonal.flip_moves ψ (Or.inr fun _ => rfl)

/-- **Self-refining reflective upgrades never close:** any reflective sequence chasing its own
diagonal blind spots (`Diagonal.Unfolds`) remains incomplete at every step, never returns to an
earlier expressive capacity, and cannot have its blind spots held by any finite library `L`. -/
theorem lawvere_self_refining_unfolding_never_closes {A : Type u} {B : Type v}
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ) (hMoves : Diagonal.Moves same f)
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (L : Nat) (library : Nat → A → B) :
    (∀ n, ¬ Diagonal.Says same (φ n) (Diagonal.gap f (φ n))) ∧
      (∀ n k, ¬ ∀ g, Diagonal.Says same (φ (n + 1 + k)) g → Diagonal.Says same (φ n) g) ∧
      ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (library i x) (Diagonal.gap f (φ n) x) :=
  ⟨U.incomplete hMoves, U.never_returns hMoves, U.unheld hMoves hSymm hTrans L library⟩

end ReflectiveSelfBlinding

/-! ## Section 3: Sharp Reflective Competing Clocks Iff Law -/

section CompetingClocks

/-- Constructive `Bool` test for `a ≤ b` (`0` axioms). -/
def natLeBool (a b : Nat) : Bool :=
  match Nat.decLe a b with
  | isTrue _ => true
  | isFalse _ => false

/-- Constructive `Bool` test for `a < b` (`0` axioms). -/
def natLtBool (a b : Nat) : Bool :=
  match Nat.decLt a b with
  | isTrue _ => true
  | isFalse _ => false

theorem natLeBool_eq_true {a b : Nat} (h : a ≤ b) : natLeBool a b = true := by
  unfold natLeBool
  cases Nat.decLe a b with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem natLeBool_eq_false {a b : Nat} (h : ¬ a ≤ b) : natLeBool a b = false := by
  unfold natLeBool
  cases Nat.decLe a b with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem natLtBool_eq_true {a b : Nat} (h : a < b) : natLtBool a b = true := by
  unfold natLtBool
  cases Nat.decLt a b with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem natLtBool_eq_false {a b : Nat} (h : ¬ a < b) : natLtBool a b = false := by
  unfold natLtBool
  cases Nat.decLt a b with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem of_natLtBool_eq_true {a b : Nat} (h : natLtBool a b = true) : a < b := by
  unfold natLtBool at h
  cases hdec : Nat.decLt a b with
  | isTrue ht => exact ht
  | isFalse _ =>
    rw [hdec] at h
    exact Bool.noConfusion h

/-- `0`-axiom `min` order helpers on `Nat`. -/
theorem nat_min_le_left (a b : Nat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  cases Nat.decLe a b with
  | isTrue h =>
    rw [if_pos h]
    exact Nat.le_refl a
  | isFalse h =>
    rw [if_neg h]
    exact Nat.le_of_lt (Nat.gt_of_not_le h)

theorem nat_min_le_right (a b : Nat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  cases Nat.decLe a b with
  | isTrue h =>
    rw [if_pos h]
    exact h
  | isFalse h =>
    rw [if_neg h]
    exact Nat.le_refl b

theorem nat_lt_min_of_lt {x a b : Nat} (ha : x < a) (hb : x < b) : x < min a b := by
  change x < (if a ≤ b then a else b)
  cases Nat.decLe a b with
  | isTrue h =>
    rw [if_pos h]
    exact ha
  | isFalse h =>
    rw [if_neg h]
    exact hb

/-- Parameters of a reflective competing-clocks race: two unavoidable sequential action delays
(`τ_detect`, `τ_switch`) racing three irreversible failure clocks (`τ_deplete`, `τ_lockout`,
`τ_self_blind`). -/
structure CompetingClocks where
  τ_detect : Nat
  τ_switch : Nat
  τ_deplete : Nat
  τ_lockout : Nat
  τ_self_blind : Nat

/-- Effective irreversible deadline: `min τ_deplete (min τ_lockout τ_self_blind)`. -/
def CompetingClocks.deadline (C : CompetingClocks) : Nat :=
  min C.τ_deplete (min C.τ_lockout C.τ_self_blind)

/-- One concrete disturbance realization of the race environment: `draining = false` is a benign
nominal regime (no anomaly ever arises); `draining = true` is a draining/capturing regime whose
signal is masked until `revealDelay`, whose switch takes `execDelay` steps, and whose three
irreversible clocks strike at `depleteAt`, `lockoutAt`, `blindAt`. -/
structure RaceEnv where
  draining : Bool
  revealDelay : Nat
  execDelay : Nat
  depleteAt : Nat
  lockoutAt : Nat
  blindAt : Nat

/-- Admissible disturbance family bounded by the clock parameters `C`. -/
def AdmissibleEnv (C : CompetingClocks) (E : RaceEnv) : Prop :=
  E.revealDelay ≤ C.τ_detect ∧
    E.execDelay ≤ C.τ_switch ∧
    C.τ_deplete ≤ E.depleteAt ∧
    C.τ_lockout ≤ E.lockoutAt ∧
    C.τ_self_blind ≤ E.blindAt

/-- Worst-case draining realization hitting every delay upper bound and every deadline lower bound. -/
def worstDrainingEnv (C : CompetingClocks) : RaceEnv where
  draining := true
  revealDelay := C.τ_detect
  execDelay := C.τ_switch
  depleteAt := C.τ_deplete
  lockoutAt := C.τ_lockout
  blindAt := C.τ_self_blind

/-- Benign nominal twin of an environment `E` (identical parameters except `draining = false`). -/
def nominalTwin (E : RaceEnv) : RaceEnv where
  draining := false
  revealDelay := E.revealDelay
  execDelay := E.execDelay
  depleteAt := E.depleteAt
  lockoutAt := E.lockoutAt
  blindAt := E.blindAt

theorem worstDrainingEnv_admissible (C : CompetingClocks) :
    AdmissibleEnv C (worstDrainingEnv C) :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem nominalTwin_admissible {C : CompetingClocks} {E : RaceEnv} (hAdm : AdmissibleEnv C E) :
    AdmissibleEnv C (nominalTwin E) :=
  hAdm

/-- Instantaneous observation emitted at step `t`: anomalous signal is visible iff the regime is
draining, `revealDelay ≤ t`, and self-blinding has not yet closed (`t < blindAt`). -/
def obsAt (E : RaceEnv) (t : Nat) : Bool :=
  E.draining && natLeBool E.revealDelay t && natLtBool t E.blindAt

/-- Causal observation prefix up to and including step `t` (most recent observation at head). -/
def obsHist (E : RaceEnv) : Nat → List Bool
  | 0 => [obsAt E 0]
  | t + 1 => obsAt E (t + 1) :: obsHist E t

/-- A causal switching policy inspects only the observation prefix up to the current step `t`. -/
abbrev CausalPolicy := List Bool → Bool

/-- Operational phase of the switching actuator. -/
inductive SwitchPhase where
  | idle : SwitchPhase
  | switching (elapsed : Nat) : SwitchPhase
  | switched : SwitchPhase

/-- Operational step-by-step state of the reflective competing-clocks run at time `t`. -/
structure RaceState where
  time : Nat
  alive : Bool
  unlocked : Bool
  unblinded : Bool
  phase : SwitchPhase

/-- Actuator phase transition when triggered from `.idle` at step `t`. -/
def triggerPhase (E : RaceEnv) (π : CausalPolicy) (t : Nat) : SwitchPhase :=
  if π (obsHist E t) && natLtBool t E.lockoutAt && natLtBool t E.depleteAt then
    match E.execDelay with
    | 0 => .switched
    | _ + 1 => .switching 0
  else
    .idle

/-- One-step phase transition helper from phase `ph` at step `t` into step `t + 1`. -/
def stepPhase (E : RaceEnv) (π : CausalPolicy) (t : Nat) : SwitchPhase → SwitchPhase
  | .switched => .switched
  | .switching k =>
    match Nat.decLe E.execDelay (k + 1) with
    | isTrue _ => .switched
    | isFalse _ => .switching (k + 1)
  | .idle => triggerPhase E π (t + 1)

/-- Step-by-step actuator phase along `(E, π)`. -/
def phaseAt (E : RaceEnv) (π : CausalPolicy) : Nat → SwitchPhase
  | 0 => triggerPhase E π 0
  | t + 1 => stepPhase E π t (phaseAt E π t)

theorem phaseAt_succ (E : RaceEnv) (π : CausalPolicy) (t : Nat) :
    phaseAt E π (t + 1) = stepPhase E π t (phaseAt E π t) := rfl

theorem stepPhase_switched (E : RaceEnv) (π : CausalPolicy) (t : Nat) :
    stepPhase E π t .switched = .switched := rfl

theorem stepPhase_switching (E : RaceEnv) (π : CausalPolicy) (t k : Nat) :
    stepPhase E π t (.switching k) =
      match Nat.decLe E.execDelay (k + 1) with
      | isTrue _ => .switched
      | isFalse _ => .switching (k + 1) := rfl

theorem stepPhase_idle (E : RaceEnv) (π : CausalPolicy) (t : Nat) :
    stepPhase E π t .idle = triggerPhase E π (t + 1) := rfl

/-- Full operational run state at step `t`: substrate alive (`t < depleteAt`), capture unlocked
(`t < lockoutAt`), observer unblinded (`t < blindAt`), and actuator phase `phaseAt E π t`.
Tie priority is explicit: at `t = deadline`, survival/unlock/unblind is ALREADY `false`. -/
def raceStateAt (E : RaceEnv) (π : CausalPolicy) (t : Nat) : RaceState where
  time := t
  alive := natLtBool t E.depleteAt
  unlocked := natLtBool t E.lockoutAt
  unblinded := natLtBool t E.blindAt
  phase := phaseAt E π t

/-- Independent operational escape predicate on one run: there exists a completion time `t_done`
at which switching has completed AND at every step `t ≤ t_done` the system remained alive,
unlocked, and unblinded. -/
def EscapesRun (E : RaceEnv) (π : CausalPolicy) : Prop :=
  ∃ t_done : Nat,
    (raceStateAt E π t_done).phase = .switched ∧
      ∀ t, t ≤ t_done →
        (raceStateAt E π t).alive = true ∧
          (raceStateAt E π t).unlocked = true ∧
          (raceStateAt E π t).unblinded = true

/-- Nominal soundness: on every admissible benign environment (`draining = false`), the causal
policy never issues a false switch trigger. -/
def NominalSound (C : CompetingClocks) (π : CausalPolicy) : Prop :=
  ∀ E, AdmissibleEnv C E → E.draining = false → ∀ t, π (obsHist E t) = false

/-- Escape across the entire admissible disturbance family under nominal soundness. -/
def EscapesEveryDisturbance (C : CompetingClocks) (π : CausalPolicy) : Prop :=
  NominalSound C π ∧ ∀ E, AdmissibleEnv C E → E.draining = true → EscapesRun E π

theorem obsAt_nominal (E : RaceEnv) (t : Nat) : obsAt (nominalTwin E) t = false := rfl

theorem obsAt_before_reveal {E : RaceEnv} {t : Nat} (hlt : t < E.revealDelay) :
    obsAt E t = false := by
  unfold obsAt
  rw [natLeBool_eq_false (Nat.not_le_of_gt hlt)]
  cases E.draining <;> rfl

/-- Before `E.revealDelay`, the causal observation history of `E` is identical to its nominal twin. -/
theorem obsHist_eq_nominal_before_reveal (E : RaceEnv) :
    ∀ t, t < E.revealDelay → obsHist E t = obsHist (nominalTwin E) t
  | 0, hlt => by
    unfold obsHist
    rw [obsAt_before_reveal hlt, obsAt_nominal]
  | t + 1, hlt => by
    unfold obsHist
    rw [obsAt_before_reveal hlt, obsAt_nominal,
      obsHist_eq_nominal_before_reveal E t (Nat.lt_of_succ_lt hlt)]

/-- Under nominal soundness, no causal policy can leave `.idle` before `E.revealDelay`. -/
theorem phaseAt_idle_before_reveal {C : CompetingClocks} {E : RaceEnv} {π : CausalPolicy}
    (hAdm : AdmissibleEnv C E) (hSound : NominalSound C π) :
    ∀ t, t < E.revealDelay → phaseAt E π t = .idle
  | 0, hlt => by
    unfold phaseAt triggerPhase
    have hEq := obsHist_eq_nominal_before_reveal E 0 hlt
    have hFalse : π (obsHist E 0) = false :=
      (congrArg π hEq).trans (hSound (nominalTwin E) (nominalTwin_admissible hAdm) rfl 0)
    rw [hFalse]
    rfl
  | t + 1, hlt => by
    have ih := phaseAt_idle_before_reveal hAdm hSound t (Nat.lt_of_succ_lt hlt)
    rw [phaseAt_succ, ih, stepPhase_idle]
    unfold triggerPhase
    have hEq := obsHist_eq_nominal_before_reveal E (t + 1) hlt
    have hFalse : π (obsHist E (t + 1)) = false :=
      (congrArg π hEq).trans (hSound (nominalTwin E) (nominalTwin_admissible hAdm) rfl (t + 1))
    rw [hFalse]
    rfl

/-- Causal step-by-step lower-bound invariant on switch completion time. -/
theorem causal_phase_lower_bound {C : CompetingClocks} {E : RaceEnv} {π : CausalPolicy}
    (hAdm : AdmissibleEnv C E) (hSound : NominalSound C π) :
    ∀ t, (∀ k, phaseAt E π t = .switching k → E.revealDelay + k ≤ t) ∧
      (phaseAt E π t = .switched → E.revealDelay + E.execDelay ≤ t)
  | 0 => by
    cases Nat.eq_zero_or_pos E.revealDelay with
    | inr hpos =>
      have hidle := phaseAt_idle_before_reveal hAdm hSound 0 hpos
      refine ⟨fun k hk => ?_, fun hs => ?_⟩
      · rw [hidle] at hk
        exact SwitchPhase.noConfusion hk
      · rw [hidle] at hs
        exact SwitchPhase.noConfusion hs
    | inl hzero =>
      refine ⟨fun k hk => ?_, fun hs => ?_⟩
      · unfold phaseAt triggerPhase at hk
        cases hcond : π (obsHist E 0) && natLtBool 0 E.lockoutAt && natLtBool 0 E.depleteAt with
        | false =>
          rw [hcond] at hk
          exact SwitchPhase.noConfusion hk
        | true =>
          rw [hcond] at hk
          cases hd : E.execDelay with
          | zero =>
            rw [hd] at hk
            exact SwitchPhase.noConfusion hk
          | succ _ =>
            rw [hd] at hk
            cases hk
            rw [hzero]
            exact Nat.le_refl 0
      · unfold phaseAt triggerPhase at hs
        cases hcond : π (obsHist E 0) && natLtBool 0 E.lockoutAt && natLtBool 0 E.depleteAt with
        | false =>
          rw [hcond] at hs
          exact SwitchPhase.noConfusion hs
        | true =>
          rw [hcond] at hs
          cases hd : E.execDelay with
          | zero =>
            rw [hzero]
            exact Nat.le_refl 0
          | succ _ =>
            rw [hd] at hs
            exact SwitchPhase.noConfusion hs
  | t + 1 => by
    have ih := causal_phase_lower_bound hAdm hSound t
    cases hp : phaseAt E π t with
    | switched =>
      have hdone : E.revealDelay + E.execDelay ≤ t := ih.2 hp
      refine ⟨fun k hk => ?_, fun _ => Nat.le_succ_of_le hdone⟩
      rw [phaseAt_succ, hp] at hk
      exact SwitchPhase.noConfusion hk
    | switching k =>
      have hsw : E.revealDelay + k ≤ t := ih.1 k hp
      refine ⟨fun k' hk' => ?_, fun hs => ?_⟩
      · rw [phaseAt_succ, hp, stepPhase_switching] at hk'
        cases hdec : Nat.decLe E.execDelay (k + 1) with
        | isTrue _ =>
          rw [hdec] at hk'
          exact SwitchPhase.noConfusion hk'
        | isFalse _ =>
          rw [hdec] at hk'
          cases hk'
          exact Nat.succ_le_succ hsw
      · rw [phaseAt_succ, hp, stepPhase_switching] at hs
        cases hdec : Nat.decLe E.execDelay (k + 1) with
        | isTrue hle =>
          exact Nat.le_trans (Nat.add_le_add_left hle E.revealDelay) (Nat.succ_le_succ hsw)
        | isFalse _ =>
          rw [hdec] at hs
          exact SwitchPhase.noConfusion hs
    | idle =>
      cases Nat.lt_or_ge (t + 1) E.revealDelay with
      | inl hlt =>
        have hidle := phaseAt_idle_before_reveal hAdm hSound (t + 1) hlt
        refine ⟨fun k hk => ?_, fun hs => ?_⟩
        · rw [hidle] at hk
          exact SwitchPhase.noConfusion hk
        · rw [hidle] at hs
          exact SwitchPhase.noConfusion hs
      | inr hge =>
        refine ⟨fun k hk => ?_, fun hs => ?_⟩
        · rw [phaseAt_succ, hp] at hk
          change triggerPhase E π (t + 1) = .switching k at hk
          unfold triggerPhase at hk
          cases hcond :
              π (obsHist E (t + 1)) && natLtBool (t + 1) E.lockoutAt && natLtBool (t + 1) E.depleteAt with
          | false =>
            rw [hcond] at hk
            exact SwitchPhase.noConfusion hk
          | true =>
            rw [hcond] at hk
            cases hd : E.execDelay with
            | zero =>
              rw [hd] at hk
              exact SwitchPhase.noConfusion hk
            | succ _ =>
              rw [hd] at hk
              cases hk
              exact (Nat.add_zero E.revealDelay).symm ▸ hge
        · rw [phaseAt_succ, hp] at hs
          change triggerPhase E π (t + 1) = .switched at hs
          unfold triggerPhase at hs
          cases hcond :
              π (obsHist E (t + 1)) && natLtBool (t + 1) E.lockoutAt && natLtBool (t + 1) E.depleteAt with
          | false =>
            rw [hcond] at hs
            exact SwitchPhase.noConfusion hs
          | true =>
            rw [hcond] at hs
            cases hd : E.execDelay with
            | zero =>
              exact (Nat.add_zero E.revealDelay).symm ▸ hge
            | succ _ =>
              rw [hd] at hs
              exact SwitchPhase.noConfusion hs

/-- **Canonical earliest-trigger causal policy:** triggers as soon as the latest causal
observation reveals an anomaly. -/
def earliestCausalPolicy : CausalPolicy
  | [] => false
  | b :: _ => b

theorem earliestCausalPolicy_sound (C : CompetingClocks) :
    NominalSound C earliestCausalPolicy := by
  intro E _ hNom t
  cases t with
  | zero =>
    change (E.draining && natLeBool E.revealDelay 0 && natLtBool 0 E.blindAt) = false
    rw [hNom]
    rfl
  | succ t =>
    change (E.draining && natLeBool E.revealDelay (t + 1) && natLtBool (t + 1) E.blindAt) = false
    rw [hNom]
    rfl

/-- Exact phase attained by `earliestCausalPolicy` at `t = E.revealDelay`. -/
theorem earliest_at_reveal {C : CompetingClocks} {E : RaceEnv}
    (hAdm : AdmissibleEnv C E) (hDrain : E.draining = true)
    (hLtDeplete : E.revealDelay < E.depleteAt)
    (hLtLockout : E.revealDelay < E.lockoutAt)
    (hLtBlind : E.revealDelay < E.blindAt) :
    phaseAt E earliestCausalPolicy E.revealDelay =
      match E.execDelay with
      | 0 => .switched
      | _ + 1 => .switching 0 := by
  have hTrig : triggerPhase E earliestCausalPolicy E.revealDelay =
      match E.execDelay with
      | 0 => .switched
      | _ + 1 => .switching 0 := by
    unfold triggerPhase
    have hPi : earliestCausalPolicy (obsHist E E.revealDelay) = true := by
      cases hr : E.revealDelay with
      | zero =>
        change (E.draining && natLeBool E.revealDelay 0 && natLtBool 0 E.blindAt) = true
        rw [hDrain, hr, natLeBool_eq_true (Nat.le_refl 0), natLtBool_eq_true (hr ▸ hLtBlind)]
        rfl
      | succ r' =>
        change (E.draining && natLeBool E.revealDelay (r' + 1) && natLtBool (r' + 1) E.blindAt) = true
        rw [hDrain, hr, natLeBool_eq_true (Nat.le_refl _), natLtBool_eq_true (hr ▸ hLtBlind)]
        rfl
    rw [hPi, natLtBool_eq_true hLtLockout, natLtBool_eq_true hLtDeplete]
    rfl
  cases hr : E.revealDelay with
  | zero =>
    unfold phaseAt
    exact hr ▸ hTrig
  | succ r' =>
    have hidle : phaseAt E earliestCausalPolicy r' = .idle :=
      phaseAt_idle_before_reveal hAdm (earliestCausalPolicy_sound C) r'
        (hr.symm ▸ Nat.lt_succ_self r')
    rw [phaseAt_succ, hidle, stepPhase_idle]
    exact hr ▸ hTrig

/-- Switching countdown progression under `earliestCausalPolicy` when `E.execDelay = s' + 1`. -/
theorem earliest_switching_progress {E : RaceEnv} {π : CausalPolicy} {s' : Nat}
    (hExec : E.execDelay = s' + 1)
    (hStart : phaseAt E π E.revealDelay = .switching 0) :
    ∀ k, k ≤ s' → phaseAt E π (E.revealDelay + k) = .switching k
  | 0, _ => hStart
  | k + 1, hle => by
    have ih := earliest_switching_progress hExec hStart k (Nat.le_of_succ_le hle)
    rw [← Nat.add_assoc, phaseAt_succ, ih, stepPhase_switching]
    have hNotLe : ¬ E.execDelay ≤ k + 1 := by
      rw [hExec]
      exact Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.lt_of_succ_le hle))
    cases hdec : Nat.decLe E.execDelay (k + 1) with
    | isTrue ht => exact absurd ht hNotLe
    | isFalse _ => rfl

/-- Under `earliestCausalPolicy`, switching completes at exact time `E.revealDelay + E.execDelay`. -/
theorem earliest_completes_at_sum {C : CompetingClocks} {E : RaceEnv}
    (hAdm : AdmissibleEnv C E) (hDrain : E.draining = true)
    (hLtDeplete : E.revealDelay < E.depleteAt)
    (hLtLockout : E.revealDelay < E.lockoutAt)
    (hLtBlind : E.revealDelay < E.blindAt) :
    phaseAt E earliestCausalPolicy (E.revealDelay + E.execDelay) = .switched := by
  have hAt := earliest_at_reveal hAdm hDrain hLtDeplete hLtLockout hLtBlind
  cases hs : E.execDelay with
  | zero =>
    rw [hs] at hAt
    exact hAt
  | succ s' =>
    rw [hs] at hAt
    have hPrev : phaseAt E earliestCausalPolicy (E.revealDelay + s') = .switching s' :=
      earliest_switching_progress hs hAt s' (Nat.le_refl s')
    rw [← Nat.add_assoc, phaseAt_succ, hPrev, stepPhase_switching]
    have hDone : E.execDelay ≤ s' + 1 := hs ▸ Nat.le_refl (s' + 1)
    cases hdec : Nat.decLe E.execDelay (s' + 1) with
    | isTrue _ => rfl
    | isFalse hf => exact absurd hDone hf

/-- **Sharp Reflective Competing Clocks Iff Theorem (within `AdmissibleEnv C`):**
inside the modeled causal-delay disturbance family `AdmissibleEnv C` (worst-case reveal delay
`τ_detect`, execution delay `τ_switch`, deadline lower bounds `τ_deplete, τ_lockout, τ_self_blind`,
explicit strict tie priority, and `NominalSound` forbidding false aborts on benign twins), a
nominally sound causal policy escapes every admissible disturbance iff
`τ_detect + τ_switch < min τ_deplete (min τ_lockout τ_self_blind)`. -/
theorem reflective_competing_clocks_iff (C : CompetingClocks) :
    (∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) := by
  constructor
  · intro ⟨π, hSound, hAll⟩
    have hAdmW : AdmissibleEnv C (worstDrainingEnv C) := worstDrainingEnv_admissible C
    obtain ⟨t_done, hSwitched, hAliveAll⟩ := hAll (worstDrainingEnv C) hAdmW rfl
    have hLow : C.τ_detect + C.τ_switch ≤ t_done :=
      (causal_phase_lower_bound hAdmW hSound t_done).2 hSwitched
    have hAtDone := hAliveAll t_done (Nat.le_refl t_done)
    have hLtDeplete : t_done < C.τ_deplete := of_natLtBool_eq_true hAtDone.1
    have hLtLockout : t_done < C.τ_lockout := of_natLtBool_eq_true hAtDone.2.1
    have hLtBlind : t_done < C.τ_self_blind := of_natLtBool_eq_true hAtDone.2.2
    have hLtDead : t_done < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) :=
      nat_lt_min_of_lt hLtDeplete (nat_lt_min_of_lt hLtLockout hLtBlind)
    exact Nat.lt_of_le_of_lt hLow hLtDead
  · intro hWindow
    refine ⟨earliestCausalPolicy, earliestCausalPolicy_sound C, fun E hAdm hDrain => ?_⟩
    have hSumLe : E.revealDelay + E.execDelay ≤ C.τ_detect + C.τ_switch :=
      Nat.add_le_add hAdm.1 hAdm.2.1
    have hSumLtDead : E.revealDelay + E.execDelay < C.deadline :=
      Nat.lt_of_le_of_lt hSumLe hWindow
    have hDeadDeplete : C.deadline ≤ E.depleteAt :=
      Nat.le_trans (nat_min_le_left _ _) hAdm.2.2.1
    have hDeadLockout : C.deadline ≤ E.lockoutAt :=
      Nat.le_trans (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _)) hAdm.2.2.2.1
    have hDeadBlind : C.deadline ≤ E.blindAt :=
      Nat.le_trans (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _)) hAdm.2.2.2.2
    have hSumDeplete : E.revealDelay + E.execDelay < E.depleteAt :=
      Nat.lt_of_lt_of_le hSumLtDead hDeadDeplete
    have hSumLockout : E.revealDelay + E.execDelay < E.lockoutAt :=
      Nat.lt_of_lt_of_le hSumLtDead hDeadLockout
    have hSumBlind : E.revealDelay + E.execDelay < E.blindAt :=
      Nat.lt_of_lt_of_le hSumLtDead hDeadBlind
    have hRevLe : E.revealDelay ≤ E.revealDelay + E.execDelay := Nat.le_add_right _ _
    refine ⟨E.revealDelay + E.execDelay,
      earliest_completes_at_sum hAdm hDrain
        (Nat.lt_of_le_of_lt hRevLe hSumDeplete)
        (Nat.lt_of_le_of_lt hRevLe hSumLockout)
        (Nat.lt_of_le_of_lt hRevLe hSumBlind),
      fun t ht =>
        ⟨natLtBool_eq_true (Nat.lt_of_le_of_lt ht hSumDeplete),
         natLtBool_eq_true (Nat.lt_of_le_of_lt ht hSumLockout),
         natLtBool_eq_true (Nat.lt_of_le_of_lt ht hSumBlind)⟩⟩

/-- **Exact boundary sharpness witness:** for any delays `d, s : Nat`, hitting the exact tie
`deadline = d + s` fails escape under disturbances, while adding a single step of headroom
(`deadline = d + s + 1`) succeeds. -/
theorem reflective_clocks_boundary_sharpness (d s : Nat) :
    let D := d + s
    let C_tie : CompetingClocks := ⟨d, s, D, D + 1, D + 2⟩
    let C_ok : CompetingClocks := ⟨d, s, D + 1, D + 2, D + 3⟩
    (¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C_tie π) ∧
      (∃ π : CausalPolicy, EscapesEveryDisturbance C_ok π) := by
  intro D C_tie C_ok
  refine ⟨fun hEsc => ?_, (reflective_competing_clocks_iff C_ok).mpr ?_⟩
  · have hLt := (reflective_competing_clocks_iff C_tie).mp hEsc
    exact Nat.lt_irrefl D (Nat.lt_of_lt_of_le hLt (nat_min_le_left D _))
  · exact nat_lt_min_of_lt (Nat.lt_succ_self D)
      (nat_lt_min_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self D))
        (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self D))))

/-- Depletion alone blocks escape whenever `τ_deplete ≤ τ_detect + τ_switch`, even if lockout
and self-blinding are arbitrarily far away. -/
theorem depletion_bottleneck_blocks (C : CompetingClocks) (h : C.τ_deplete ≤ C.τ_detect + C.τ_switch) :
    ¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π := fun hEsc =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le ((reflective_competing_clocks_iff C).mp hEsc) (nat_min_le_left _ _)) h)

/-- Capture lockout alone blocks escape whenever `τ_lockout ≤ τ_detect + τ_switch`. -/
theorem lockout_bottleneck_blocks (C : CompetingClocks) (h : C.τ_lockout ≤ C.τ_detect + C.τ_switch) :
    ¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π := fun hEsc =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le ((reflective_competing_clocks_iff C).mp hEsc)
      (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _))) h)

/-- Self-blinding closure alone blocks escape whenever `τ_self_blind ≤ τ_detect + τ_switch`. -/
theorem self_blinding_bottleneck_blocks (C : CompetingClocks)
    (h : C.τ_self_blind ≤ C.τ_detect + C.τ_switch) :
    ¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π := fun hEsc =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le ((reflective_competing_clocks_iff C).mp hEsc)
      (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _))) h)

end CompetingClocks

/-! ## Section 4: `AG EF` Open-Future Reachability Preservation & Firewall 2 (`not_entails`) -/

section OpenFuturePreservation

/-- **`AG EF` Open-Future Reachability:** along every state `t` reachable from `s`, every target
predicate `g` in `targets` remains reachable (`∃ u, Reach P t u ∧ g u`). -/
def OpenFuture {S : Type u} {A : Type v} (P : Process S A)
    (targets : (S → Prop) → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → ∀ g, targets g → ∃ u, Reach P t u ∧ g u

/-- `OpenFuture` is an invariant of `P`: no admissible step from an open-future state can close
any target in `targets`. -/
theorem openFuture_invariant {S : Type u} {A : Type v} (P : Process S A)
    (targets : (S → Prop) → Prop) :
    Invariant P (OpenFuture P targets) :=
  fun _ _ _ hstep hOpen t hreach g hg =>
    hOpen t ((Reach.of_step hstep).trans hreach) g hg

/-- Monotonicity of `OpenFuture` in the target family (narrower target set is easier to keep open). -/
theorem openFuture_mono_targets {S : Type u} {A : Type v} {P : Process S A}
    {targets targets' : (S → Prop) → Prop}
    (hSub : ∀ g, targets' g → targets g) {s : S}
    (hOpen : OpenFuture P targets s) :
    OpenFuture P targets' s :=
  fun t hreach g hg => hOpen t hreach g (hSub g hg)

/-- Exact CTL one-step unfolding of `AG EF`: `OpenFuture P targets s` holds iff every target is
reachable from `s` and every immediate successor satisfies `OpenFuture P targets`. -/
theorem openFuture_step_iff {S : Type u} {A : Type v} {P : Process S A}
    {targets : (S → Prop) → Prop} {s : S} :
    OpenFuture P targets s ↔
      (∀ g, targets g → ∃ u, Reach P s u ∧ g u) ∧
        ∀ a s', P.step s a s' → OpenFuture P targets s' := by
  constructor
  · intro hOpen
    exact ⟨fun g hg => hOpen s (Reach.refl P s) g hg,
      fun a s' hstep => openFuture_invariant P targets s a s' hstep hOpen⟩
  · intro ⟨hNow, hNext⟩ t hreach g hg
    cases hreach with
    | intro as tr =>
      cases tr with
      | nil _ => exact hNow g hg
      | cons hstep rest => exact hNext _ _ hstep t ⟨_, rest⟩ g hg

/-- **Exact structural identity between `OpenFuture` and `Viability.Kernel`:**
`OpenFuture P targets s` is definitionally identical (`Iff.rfl`) to `Viability.Kernel P`
applied to the non-local reachability guard `fun t => ∀ g, targets g → ∃ u, Reach P t u ∧ g u`.
Hence `OpenFuture` is NOT universally stronger than arbitrary safety guards; rather, it is the
invariance kernel of the reachability-preservation guard and strictly strengthens *local/static*
safety guards that permit irreversible trap branches inside the safe region. -/
theorem openFuture_iff_kernel_reachAll {S : Type u} {A : Type v} (P : Process S A)
    (targets : (S → Prop) → Prop) (s : S) :
    OpenFuture P targets s ↔
      Viability.Kernel P (fun t => ∀ g, targets g → ∃ u, Reach P t u ∧ g u) s :=
  Iff.rfl

/-! ### Exact relationship with local/static safety (`Viability.Kernel`) -/

/-- Four-state branch arena: `hub` branches irreversibly into `leftTrap` or `rightGoal`, all
three strictly inside the safe guard `≠ collapsed`. -/
inductive SafeBranchState where
  | hub : SafeBranchState
  | leftTrap : SafeBranchState
  | rightGoal : SafeBranchState
  | collapsed : SafeBranchState

def safeGuard (s : SafeBranchState) : Prop :=
  s ≠ .collapsed

def irreversibleBranchStep (s : SafeBranchState) (_ : Unit) (t : SafeBranchState) : Prop :=
  match s with
  | .hub =>
    match t with
    | .leftTrap => True
    | .rightGoal => True
    | .hub => False
    | .collapsed => False
  | .leftTrap =>
    match t with
    | .leftTrap => True
    | .hub => False
    | .rightGoal => False
    | .collapsed => False
  | .rightGoal =>
    match t with
    | .rightGoal => True
    | .hub => False
    | .leftTrap => False
    | .collapsed => False
  | .collapsed => False

def irreversibleBranchProcess : Process SafeBranchState Unit :=
  ⟨irreversibleBranchStep⟩

def branchTargets (g : SafeBranchState → Prop) : Prop :=
  g = (fun s => s = .leftTrap) ∨ g = (fun s => s = .rightGoal)

theorem irreversibleBranch_guard_inv : Invariant irreversibleBranchProcess safeGuard := by
  intro s a t hstep hs
  cases s <;> cases a <;> cases t <;> first | exact (fun h => SafeBranchState.noConfusion h) | exact False.elim hstep

theorem leftTrap_absorbing :
    Invariant irreversibleBranchProcess (fun s => s = .leftTrap) := by
  intro s a t hstep hs
  subst hs
  cases a
  cases t with
  | leftTrap => rfl
  | hub => exact False.elim hstep
  | rightGoal => exact False.elim hstep
  | collapsed => exact False.elim hstep

/-- **`OpenFuture` strictly strengthens local/static safety guards that admit an irreversible
safe trap branch:** from `.hub`, the static guard `safeGuard` holds eternally (`Viability.Kernel`,
and `safeGuard` is non-trivial since `.collapsed` fails it) AND every target in `branchTargets` is
initially reachable; yet `¬ OpenFuture` because stepping to `.leftTrap` stays inside `safeGuard`
while permanently closing `.rightGoal`. (See `openFuture_iff_kernel_reachAll` for the exact
identity with `Kernel` of the reachability guard, and `openFuture_not_stronger_than_arbitrary_safety`
for the converse direction against an unrelated static guard.) -/
theorem openFuture_strictly_stronger_than_safety :
    (¬ safeGuard .collapsed) ∧
      Viability.Kernel irreversibleBranchProcess safeGuard .hub ∧
      (∀ g, branchTargets g → ∃ u, Reach irreversibleBranchProcess .hub u ∧ g u) ∧
      ¬ OpenFuture irreversibleBranchProcess branchTargets .hub := by
  have hKernel : Viability.Kernel irreversibleBranchProcess safeGuard .hub :=
    fun t hreach => irreversibleBranch_guard_inv.reach hreach (fun h => SafeBranchState.noConfusion h)
  have hInitReach : ∀ g, branchTargets g → ∃ u, Reach irreversibleBranchProcess .hub u ∧ g u := by
    intro g hg
    cases hg with
    | inl hL =>
      subst hL
      exact ⟨.leftTrap, Reach.of_step (a := ()) trivial, rfl⟩
    | inr hR =>
      subst hR
      exact ⟨.rightGoal, Reach.of_step (a := ()) trivial, rfl⟩
  have hNotOpen : ¬ OpenFuture irreversibleBranchProcess branchTargets .hub := by
    intro hOpen
    obtain ⟨u, hreach, hu⟩ := hOpen .leftTrap (Reach.of_step (a := ()) trivial)
      (fun s => s = .rightGoal) (Or.inr rfl)
    have hEqLeft : u = .leftTrap := leftTrap_absorbing.reach hreach rfl
    rw [hEqLeft] at hu
    exact SafeBranchState.noConfusion hu
  exact ⟨fun h => h rfl, hKernel, hInitReach, hNotOpen⟩

/-! ### Composition loss under irreversible coupling vs. revocable handoff preservation -/

/-- A single open two-mode process on `Bool` where both modes can freely switch and self-loop. -/
def openBoolProcess : Process Bool Unit :=
  ⟨fun _ _ _ => True⟩

def boolTargets (g : Bool → Prop) : Prop :=
  g = (fun b => b = false) ∨ g = (fun b => b = true)

theorem openBoolProcess_openFuture (b : Bool) :
    OpenFuture openBoolProcess boolTargets b := by
  intro t _ g hg
  cases hg with
  | inl hF =>
    subst hF
    exact ⟨false, Reach.of_step (a := ()) trivial, rfl⟩
  | inr hT =>
    subst hT
    exact ⟨true, Reach.of_step (a := ()) trivial, rfl⟩

/-- **Converse separation against arbitrary static safety guards:** `OpenFuture` does NOT imply
arbitrary static safety guards — `openBoolProcess` satisfies `OpenFuture` from `false` yet
violates the static guard `fun b => b = false` in one step. -/
theorem openFuture_not_stronger_than_arbitrary_safety :
    OpenFuture openBoolProcess boolTargets false ∧
      ¬ Viability.Kernel openBoolProcess (fun b => b = false) false :=
  ⟨openBoolProcess_openFuture false,
    fun hK => Bool.noConfusion (hK true (Reach.of_step (a := ()) trivial))⟩

/-- Irreversible synchronous coupling of two `openBoolProcess` components: once both components
simultaneously enter `true` (`(true, true)`), they lock irreversibly into `(true, true)`. -/
def irrevCoupledStep (s : Bool × Bool) (_ : Unit) (t : Bool × Bool) : Prop :=
  match s.1, s.2 with
  | true, true =>
    match t.1, t.2 with
    | true, true => True
    | true, false => False
    | false, true => False
    | false, false => False
  | true, false => True
  | false, true => True
  | false, false => True

def irrevCoupledProcess : Process (Bool × Bool) Unit :=
  ⟨irrevCoupledStep⟩

def coupledBoolTargets (g : Bool × Bool → Prop) : Prop :=
  g = (fun p => p.1 = false) ∨ g = (fun p => p.1 = true) ∨
    g = (fun p => p.2 = false) ∨ g = (fun p => p.2 = true)

theorem irrevCoupled_lock_inv :
    Invariant irrevCoupledProcess (fun p => p = (true, true)) := by
  intro s a t hstep hs
  subst hs
  cases a
  cases t with
  | mk b1 b2 =>
    cases b1 <;> cases b2
    · exact False.elim hstep
    · exact False.elim hstep
    · exact False.elim hstep
    · rfl

/-- **`OpenFuture` is not closed under arbitrary coupled sub-processes / irreversible
synchronization restrictions:** two subsystems `P₁ = openBoolProcess` and `P₂ = openBoolProcess`
each satisfy `OpenFuture`, and every step of `irrevCoupledProcess` is a valid synchronous joint
step of `(P₁, P₂)`, yet imposing the irreversible lock-in restriction at `(true, true)` loses
`OpenFuture` because `(false, false)` reaches `(true, true)` where `p.1 = false` is permanently
unreachable. -/
theorem openFuture_lost_under_irreversible_coupling :
    OpenFuture openBoolProcess boolTargets false ∧
      OpenFuture openBoolProcess boolTargets false ∧
      (∀ s a t, irrevCoupledProcess.step s a t →
        openBoolProcess.step s.1 a t.1 ∧ openBoolProcess.step s.2 a t.2) ∧
      ¬ OpenFuture irrevCoupledProcess coupledBoolTargets (false, false) := by
  refine ⟨openBoolProcess_openFuture false, openBoolProcess_openFuture false,
    fun _ _ _ _ => ⟨trivial, trivial⟩, fun hOpen => ?_⟩
  obtain ⟨u, hreach, hu⟩ := hOpen (true, true) (Reach.of_step (a := ()) trivial)
    (fun p => p.1 = false) (Or.inl rfl)
  have hLocked : u = (true, true) := irrevCoupled_lock_inv.reach hreach rfl
  rw [hLocked] at hu
  exact Bool.noConfusion hu

/-- Lifting a target family `targets` on base space `S` along a coupled-state projection `π : C → S`. -/
def liftTargets {S : Type u} {C : Type w} (π : C → S) (targets : (S → Prop) → Prop) :
    (C → Prop) → Prop :=
  fun G => ∃ g, targets g ∧ ∀ c, G c ↔ g (π c)

/-- **Revocable Handoff Preservation Theorem:**
if base process `P` satisfies `OpenFuture P targets s₀`, and every coupled state `c` reachable
from `c₀` under coupled process `Q` admits a revocable return path to some state `c_ret` whose
projection `π c_ret` is reachable from `s₀` in `P` and from which every `P`-reachability path
lifts to `Q`, then `Q` preserves `OpenFuture` for all lifted targets! -/
theorem openFuture_preserved_under_revocable_handoff
    {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Process S A} {Q : Process C B} (π : C → S)
    {targets : (S → Prop) → Prop} {s₀ : S} {c₀ : C}
    (hOpen : OpenFuture P targets s₀)
    (hRevocable : ∀ c, Reach Q c₀ c →
      ∃ c_ret, Reach Q c c_ret ∧
        Reach P s₀ (π c_ret) ∧
        ∀ u, Reach P (π c_ret) u → ∃ c_u, Reach Q c_ret c_u ∧ π c_u = u) :
    OpenFuture Q (liftTargets π targets) c₀ := by
  intro c hReachC G ⟨g, hg, hGiff⟩
  obtain ⟨c_ret, hRet, hBaseReach, hLift⟩ := hRevocable c hReachC
  obtain ⟨u, hPathU, hgu⟩ := hOpen (π c_ret) hBaseReach g hg
  obtain ⟨c_u, hLiftU, hProjU⟩ := hLift u hPathU
  refine ⟨c_u, hRet.trans hLiftU, (hGiff c_u).mpr ?_⟩
  rw [hProjU]
  exact hgu

/-- Helper lifting a full `P`-trace to `Q` from a one-step lifting condition across differing
action types `A` and `B`. -/
theorem reach_lift_hetero {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Process S A} {Q : Process C B} (π : C → S)
    (hStepLift : ∀ c a u, P.step (π c) a u → ∃ b c', Q.step c b c' ∧ π c' = u) :
    ∀ {c : C} {u : S} {as : List A}, Trace P (π c) as u →
      ∃ c_u, Reach Q c c_u ∧ π c_u = u
  | c, _, [], .nil _ => ⟨c, Reach.refl Q c, rfl⟩
  | c, _, _ :: _, .cons hstep rest =>
    match hStepLift c _ _ hstep with
    | ⟨_, _, hqStep, hEq⟩ =>
      match reach_lift_hetero π hStepLift (hEq.symm ▸ rest) with
      | ⟨c_u, hReachRest, hProj⟩ =>
        ⟨c_u, (Reach.of_step hqStep).trans hReachRest, hProj⟩

/-- **Anchor-Revocable Step-Lifting Corollary:**
if `π c₀ = s₀`, every reachable coupled state can revoke back to `c₀`, and every single `P`-step
lifts from coupled states, then `OpenFuture` is preserved across the handoff. -/
theorem openFuture_preserved_under_step_lifting_handoff
    {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Process S A} {Q : Process C B} (π : C → S)
    {targets : (S → Prop) → Prop} {s₀ : S} {c₀ : C}
    (hProj : π c₀ = s₀)
    (hOpen : OpenFuture P targets s₀)
    (hReturnAnchor : ∀ c, Reach Q c₀ c → Reach Q c c₀)
    (hStepLift : ∀ c a u, P.step (π c) a u → ∃ b c', Q.step c b c' ∧ π c' = u) :
    OpenFuture Q (liftTargets π targets) c₀ :=
  openFuture_preserved_under_revocable_handoff π hOpen (fun c hReachC =>
    ⟨c₀, hReturnAnchor c hReachC, hProj ▸ Reach.refl P s₀,
      fun _ ⟨_, tr⟩ => reach_lift_hetero π hStepLift tr⟩)

/-- Revocable coupling witness contrasting directly with `irrevCoupledProcess`: adding a single
revocable release step `(true, true) → (false, false)` restores `OpenFuture` for lifted targets
of BOTH subsystems. -/
def revocableCoupledStep (s : Bool × Bool) (_ : Unit) (t : Bool × Bool) : Prop :=
  match s.1, s.2 with
  | true, true =>
    match t.1, t.2 with
    | false, false => True
    | true, true => True
    | true, false => False
    | false, true => False
  | true, false => True
  | false, true => True
  | false, false => True

def revocableCoupledProcess : Process (Bool × Bool) Unit :=
  ⟨revocableCoupledStep⟩

theorem revocableCoupled_return_anchor (c : Bool × Bool) :
    Reach revocableCoupledProcess c (false, false) := by
  cases c with
  | mk b1 b2 =>
    cases b1 <;> cases b2 <;> exact Reach.of_step (a := ()) trivial

theorem revocable_coupling_preserves_openFuture :
    OpenFuture revocableCoupledProcess (liftTargets Prod.fst boolTargets) (false, false) ∧
      OpenFuture revocableCoupledProcess (liftTargets Prod.snd boolTargets) (false, false) := by
  have hLeft : OpenFuture revocableCoupledProcess (liftTargets Prod.fst boolTargets) (false, false) :=
    openFuture_preserved_under_revocable_handoff Prod.fst (openBoolProcess_openFuture false)
      (fun c _ =>
        ⟨(false, false), revocableCoupled_return_anchor c, Reach.refl openBoolProcess false,
          fun u _ => ⟨(u, false), Reach.of_step (a := ()) trivial, rfl⟩⟩)
  have hRight : OpenFuture revocableCoupledProcess (liftTargets Prod.snd boolTargets) (false, false) :=
    openFuture_preserved_under_revocable_handoff Prod.snd (openBoolProcess_openFuture false)
      (fun c _ =>
        ⟨(false, false), revocableCoupled_return_anchor c, Reach.refl openBoolProcess false,
          fun u _ => ⟨(false, u), Reach.of_step (a := ()) trivial, rfl⟩⟩)
  exact ⟨hLeft, hRight⟩

/-! ### Firewall 2: Evaluative Independence & Non-Entailment of Ethical Target Choice

Note on scope: the Firewall 2 theorems below are clean parametricity consequences of
`Becoming.EvaluativeIndependence.independent_of_dynamics` (since `OpenFuture P targets s` does
not inspect any external evaluative parameter `v : V` or `sig`). They formalize the clean boundary
between dynamical reachability guarantees and external normative selection rather than claiming a
hidden dynamical obstruction. -/

/-- Bundled dynamical instance `(proc, targets, start)` for Firewall 2 parameter independence. -/
structure OpenFutureInstance (S : Type u) (A : Type v) where
  proc : Process S A
  targets : (S → Prop) → Prop
  start : S

/-- **Firewall 2A (Parameter Independence):**
holding `(P, targets, s)` fixed, `OpenFuture P targets s` is `EvaluativeIndependence.Independent`
of ANY external evaluative parameter `v : V` (ethical ranking, significance predicate, or target
protection stance), directly via `EvaluativeIndependence.independent_of_dynamics`. -/
theorem openFuture_independent_of_significance {S : Type u} {A : Type v} {V : Type w} :
    EvaluativeIndependence.Independent
      (D := OpenFutureInstance S A) (V := V)
      (fun d _ => OpenFuture d.proc d.targets d.start) :=
  EvaluativeIndependence.independent_of_dynamics
    (fun (d : OpenFutureInstance S A) => OpenFuture d.proc d.targets d.start)

/-- **Firewall 2B (Fixed-`(P, targets, s)` Target-Choice Biconditional & Refutation):**
holding `P`, `targets`, and `s` FIXED with `hOpen : OpenFuture P targets s`, `OpenFuture` entails
an evaluative commitment `Norm : V → Prop` iff `Norm` already holds universally for every `v : V`;
hence any non-universal normative choice (`∃ v₀, ¬ Norm v₀`) is NOT entailed. -/
theorem openFuture_not_entails_target_choice {S : Type u} {A : Type v} {V : Type w}
    {P : Process S A} {targets : (S → Prop) → Prop} {s : S}
    (hOpen : OpenFuture P targets s) {Norm : V → Prop} :
    ((∀ v : V, OpenFuture P targets s → Norm v) ↔ ∀ v : V, Norm v) ∧
      ∀ {v₀ : V}, ¬ Norm v₀ → ¬ (∀ v : V, OpenFuture P targets s → Norm v) := by
  let d : OpenFutureInstance S A := ⟨P, targets, s⟩
  have hInd : EvaluativeIndependence.Independent
      (D := OpenFutureInstance S A) (V := V)
      (fun inst _ => OpenFuture inst.proc inst.targets inst.start) :=
    openFuture_independent_of_significance
  refine ⟨⟨fun hEnt v => hEnt v hOpen, fun hUniv v _ => hUniv v⟩, fun {v₀} hFail hEnt => ?_⟩
  have hIff := hInd.entails_iff_universal_at_dep
    (Target := fun _ v => Norm v) (d := d) (v := v₀) hOpen
  exact hFail ((hIff.mp hEnt) v₀)

/-- **Firewall 2C (Non-Entailment of `Becoming.Unrestricted`):**
holding `(P, targets, s)` fixed with `OpenFuture P targets s`, `OpenFuture` never entails
`Becoming.Unrestricted sig` over inhabited standpoints `Pos` and formations `F`, and admits every
bounded rival significance leaving some `(p, f)` outside its region. -/
theorem openFuture_not_entails_unrestricted {S : Type u} {A : Type v} {Pos F : Type}
    {P : Process S A} {targets : (S → Prop) → Prop} {s : S}
    (hOpen : OpenFuture P targets s) (p : Pos) (f : F) :
    (¬ ∀ sig : Pos → Nat → F → Prop, OpenFuture P targets s → Unrestricted sig) ∧
      ∀ {region : Pos → F → Prop}, (∃ p' f', ¬ region p' f') →
        OpenFuture P targets s ∧ Rival (bounded region) ∧ ¬ Unrestricted (bounded region) := by
  have hNotUnr : ¬ ∀ sig : Pos → Nat → F → Prop, OpenFuture P targets s → Unrestricted sig :=
    (openFuture_not_entails_target_choice hOpen (Norm := Unrestricted (Pos := Pos) (F := F))).2
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f))
  refine ⟨hNotUnr, fun {region} hOut =>
    ⟨hOpen, bounded_is_rival hOut, bounded_rival.2 hOut⟩⟩

/-- **Firewall 2D (Non-Entailment of Target-Protection Duty):**
even when `OpenFuture P targets s` holds and `targets` is nonempty, dynamics plus `targets`
never entail that an external normative stance `deserves : (S → Prop) → Prop` grants protection
priority to every `g ∈ targets`. -/
theorem openFuture_not_entails_target_protection_duty {S : Type u} {A : Type v}
    {P : Process S A} {targets : (S → Prop) → Prop} {s : S}
    (hOpen : OpenFuture P targets s) (hNonempty : ∃ g, targets g) :
    ¬ ∀ deserves : (S → Prop) → Prop,
        OpenFuture P targets s → ∀ g, targets g → deserves g :=
  match hNonempty with
  | ⟨g₀, hg₀⟩ =>
    (openFuture_not_entails_target_choice hOpen
      (Norm := fun deserves : (S → Prop) → Prop => ∀ g, targets g → deserves g)).2
      (v₀ := fun _ => False) (fun hAll => hAll g₀ hg₀)

/-- **Non-vacuous concrete Firewall 2 witness:** instantiated on `openBoolProcess` where
`OpenFuture openBoolProcess boolTargets false` genuinely holds, neither `Becoming.Unrestricted`
nor target-protection duty over `boolTargets` is entailed. -/
theorem openFuture_firewall_concrete_witness :
    OpenFuture openBoolProcess boolTargets false ∧
      (¬ ∀ sig : Unit → Nat → Unit → Prop,
        OpenFuture openBoolProcess boolTargets false → Unrestricted sig) ∧
      (¬ ∀ deserves : (Bool → Prop) → Prop,
        OpenFuture openBoolProcess boolTargets false → ∀ g, boolTargets g → deserves g) :=
  ⟨openBoolProcess_openFuture false,
   (openFuture_not_entails_unrestricted (openBoolProcess_openFuture false) () ()).1,
   openFuture_not_entails_target_protection_duty (openBoolProcess_openFuture false)
     ⟨fun b => b = false, Or.inl rfl⟩⟩

/-! ### Relational Grammar Bridge: `Becoming.«全生成»` ↔ `OpenFuture` (`0` axioms) -/

/-- Coarse continuation `«续» R L` packaged as a single-action `Generative.Process`. -/
def coarseContinuationProcess {α : Type u} (R L : Becoming.«际» α) : Process α Unit :=
  ⟨fun x _ y => Becoming.«续» R L x y⟩

/-- Target predicate identifying sources of a carrying renewal edge `«传» R L E z w`. -/
def renewalSource {α : Type u} (R L E : Becoming.«际» α) (z : α) : Prop :=
  ∃ w, Becoming.«传» R L E z w

/-- Multi-step reachability in `coarseContinuationProcess R L` coincides constructively with
the relational grammar's coarse reach `Becoming.«所及» R L`. -/
theorem coarseContinuationProcess_reach_iff {α : Type u} (R L : Becoming.«际» α) (x y : α) :
    Reach (coarseContinuationProcess R L) x y ↔ Becoming.«所及» R L x y := by
  constructor
  · intro ⟨as, tr⟩
    induction tr with
    | nil s => exact .inl rfl
    | cons hStep _ ih =>
      cases ih with
      | inl hEq => exact .inr (.one (hEq ▸ hStep))
      | inr hChain => exact .inr (.more hStep hChain)
  · intro hReach
    cases hReach with
    | inl hEq => exact hEq ▸ Reach.refl (coarseContinuationProcess R L) x
    | inr hChain =>
      induction hChain with
      | one hStep => exact ⟨[()], .cons hStep (.nil _)⟩
      | more hStep _ ih =>
        match ih with
        | ⟨as, tr⟩ => exact ⟨() :: as, .cons hStep tr⟩

/-- **Relational Grammar Open-Future Equivalence (`carryingRenewal_iff_openFuture`, `0` axioms):**
Strong carrying-renewal generation (`Becoming.«全生成» R L E x`) in the foundational relational
grammar is constructively equivalent to `OpenFuture` (`AG EF`) of `coarseContinuationProcess R L`
targeting `renewalSource R L E`. Reaching a renewal source `z` from any reachable point `y`
constructively supplies the next coarse step needed for `Becoming.«不穷» R L x`. -/
theorem carryingRenewal_iff_openFuture {α : Type u} (R L E : Becoming.«际» α) (x : α) :
    Becoming.«全生成» R L E x ↔
      OpenFuture (coarseContinuationProcess R L) (fun g => g = renewalSource R L E) x := by
  constructor
  · intro ⟨_, hAhead⟩ t hReach g hg
    cases hg
    have hGram : Becoming.«所及» R L x t :=
      (coarseContinuationProcess_reach_iff R L x t).mp hReach
    match hAhead t hGram with
    | ⟨z, w, hTZ, hTrans⟩ =>
      exact ⟨z, (coarseContinuationProcess_reach_iff R L t z).mpr hTZ, ⟨w, hTrans⟩⟩
  · intro hOpen
    have hStepFrom : ∀ y, Becoming.«所及» R L x y →
        ∃ z w, Becoming.«所及» R L y z ∧ Becoming.«传» R L E z w := by
      intro y hXY
      have hReachXY : Reach (coarseContinuationProcess R L) x y :=
        (coarseContinuationProcess_reach_iff R L x y).mpr hXY
      match hOpen y hReachXY (renewalSource R L E) rfl with
      | ⟨z, hReachYZ, ⟨w, hTrans⟩⟩ =>
        exact ⟨z, w, (coarseContinuationProcess_reach_iff R L y z).mp hReachYZ, hTrans⟩
    refine ⟨?_, hStepFrom⟩
    intro y hXY
    match hStepFrom y hXY with
    | ⟨z, w, hYZ, hTrans⟩ =>
      cases hYZ with
      | inl hEq => exact ⟨w, hEq ▸ hTrans.1⟩
      | inr hChain => exact Becoming.«及之首步» hChain

/-! ### Branching Junctures Bridge: `Becoming.Branching.Keeps` ↔ Singleton `OpenFuture` (`0` axioms) -/

/-- **Singleton Return Equivalence (`keeps_iff_openFuture_singleton`, `0` axioms):**
A process `P` keeps configuration `s` (`Becoming.Branching.Keeps P s`) constructively if and only
if `OpenFuture P (fun g => g = (fun u => u = s)) s` holds. -/
theorem keeps_iff_openFuture_singleton {S : Type u} {A : Type v}
    (P : Process S A) (s : S) :
    Becoming.Branching.Keeps P s ↔
      OpenFuture P (fun g => g = (fun u => u = s)) s := by
  constructor
  · intro hKeeps t hReach g hg
    cases hg
    exact ⟨s, hKeeps t hReach, rfl⟩
  · intro hOpen y hReach
    match hOpen y hReach (fun u => u = s) rfl with
    | ⟨u, hYU, hu⟩ => exact hu ▸ hYU

/-- The keeping sub-process `Becoming.Branching.keeping P s` constructively maintains singleton
`OpenFuture` for `s`. -/
theorem keeping_openFuture {S : Type u} {A : Type v} (P : Process S A) (s : S) :
    OpenFuture (Becoming.Branching.keeping P s) (fun g => g = (fun u => u = s)) s :=
  (keeps_iff_openFuture_singleton (Becoming.Branching.keeping P s) s).mp
    Becoming.Branching.keeping_keeps

/-- **Greatest Open-Future Sub-Process (`keeping_greatest_openFuture`, `0` axioms):**
Every sub-process `Q` of `P` satisfying singleton `OpenFuture` for `s` takes, along its course
from `s`, only steps of `Becoming.Branching.keeping P s`. -/
theorem keeping_greatest_openFuture {S : Type u} {A : Type v} {P Q : Process S A} {s : S}
    (sub : Becoming.Branching.SubProcess Q P)
    (hOpen : OpenFuture Q (fun g => g = (fun u => u = s)) s)
    {x y : S} {a : A} (from_s : Reach Q s x) (step : Q.step x a y) :
    (Becoming.Branching.keeping P s).step x a y :=
  Becoming.Branching.keeping_greatest sub
    ((keeps_iff_openFuture_singleton Q s).mpr hOpen) from_s step

/-- **No Reachable Junctures Under Singleton `OpenFuture` (`no_juncture_of_openFuture_singleton`, `0` axioms):**
Whenever `OpenFuture P (fun g => g = (fun u => u = s)) s` holds, no state reachable from `s` in `P`
is a `Becoming.Branching.Juncture P s`. -/
theorem no_juncture_of_openFuture_singleton {S : Type u} {A : Type v} {P : Process S A} {s : S}
    (hOpen : OpenFuture P (fun g => g = (fun u => u = s)) s) {x : S} (from_s : Reach P s x) :
    ¬ Becoming.Branching.Juncture P s x :=
  Becoming.Branching.no_juncture_of_keeps
    ((keeps_iff_openFuture_singleton P s).mpr hOpen) from_s

/-- Contrapositive juncture obstruction: any reachable juncture for `s` refutes singleton
`OpenFuture` for `P`, whereas restricting to `Becoming.Branching.keeping P s` restores it. -/
theorem juncture_blocks_openFuture_singleton {S : Type u} {A : Type v} {P : Process S A} {s x : S}
    (from_s : Reach P s x) (hJunc : Becoming.Branching.Juncture P s x) :
    ¬ OpenFuture P (fun g => g = (fun u => u = s)) s ∧
      OpenFuture (Becoming.Branching.keeping P s) (fun g => g = (fun u => u = s)) s :=
  ⟨fun hOpen => no_juncture_of_openFuture_singleton hOpen from_s hJunc, keeping_openFuture P s⟩

end OpenFuturePreservation

end ConstructiveSynthesis.ReflectiveCapture
