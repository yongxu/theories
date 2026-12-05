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

Wave 3A Crown 3, 28 November 2026. Pure `Init` + `Becoming.*` module (`0` axioms:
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
      ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (library i x) (Diagonal.gap f (φ n) x) := by
  have hInc := U.incomplete hMoves
  have hNev := U.never_returns hMoves
  have hUnh := U.unheld hMoves hSymm hTrans L library
  exact ⟨hInc, hNev, hUnh⟩

end ReflectiveSelfBlinding


end ConstructiveSynthesis.ReflectiveCapture
