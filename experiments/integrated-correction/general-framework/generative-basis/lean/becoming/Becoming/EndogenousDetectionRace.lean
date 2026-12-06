import Becoming.StrainWorldConeBridge
import Becoming.ClosedCapture
import Becoming.PacedStock

/-!
# Endogenous detection before capture lock, split evidence, and world-free stationary-contradiction watch

f1-lean-builder, Frontier 1, 24 November 2026; Part C added by Track 4, 25 November 2026,
after the pre-Lean paper attacks in
`_process/research/2026-10-05-generative-foundation-review/root-foundation/development/frontier1-endogenous-capture-2026-11-24/PAPER-ATTACK.md`
and
`_process/research/2026-10-05-generative-foundation-review/root-foundation/development/endogenous-discovery-2026-11-25/PAPER-ATTACK.md`.

`Becoming.EndogenousEmergence` states how a loop reading only its task return comes to register that
restraint sustains its own continuation (`emergentLoop` on `wEndo`: residual split at step 1, a
two-step probe at steps 2 and 3, registration from step 4). `Becoming.ClosedCapture` states when a
selection read from its own share keeps its lock and when a reading of what lies beyond the share turns
it; `ClosedCapture.Thinned` states that the counts at the step the others first read the loss decide
(`Thinned.kept_iff`, `Thinned.turned_iff`), with that step `N` a bare parameter. This module joins the
two.

* **Part A — the race.** The learner steps through a gate the share sets (`gate`, `gatedStep`,
  `gatedOrbit`): alternatives are admitted while the carriers are not more than the others (`admits`);
  locked out, an intended `.safe` is executed as `.extract`, and the learner is not told. Through
  `markCourse`, the others' reading in the pool switches when `mark` holds of what lies beyond the
  share (`markRead`). General statements: the gate makes no difference where the learner intends
  `.extract` (`gated_eq_closed`); locked out, the stock is pure extraction whatever the learner
  registers (`lockout_pure_extract`, `lockout_learner_irrelevant`); the marked reading reads beyond the
  share while its closed counterpart is unchanged by anything the learner registers (`mark_reads_beyond`,
  `race_reads_beyond`, `closed_race_registration_irrelevant`); where `mark` holds exactly from step
  `τ`, share and rule are `Thinned.course` with `N = τ` (`mark_eq_thinned`); where `mark` never holds
  (and under `v ≤ u`, `favours u`, `favours v`, and two ordered reading steps `r < r'`), the original
  course's share and rule follow the closed pool and stay locked from `r' + 1` onward while the
  constructed `trapped` continuation accrues loss at least `loss₀ + k` (`mark_never_eq_pre`,
  `closed_trap_outlives_loss`); for any reading cadence `reads`, `mark_kept_iff`, `mark_kept_locks_out`,
  `mark_turned_iff`, and `mark_turned_admits_iff` state the pre-capture turning window. Part A.2b
  closes the alternating middle band (`MiddleMinus`, `MiddlePlus`, `reading_state_four_way`,
  `middle_disjoint_locked`, `mirror_strict_disfavours_iff`, `mirror_strict_favours_iff`, one-span
  laws `mark_middle_minus_span`, `mark_middle_plus_span`, multi-reading trichotomy
  `mark_middle_band_trichotomy`, and order monotonicity `select_order_mono`, `paced_post_order_mono`,
  `mark_post_order_mono`, `mark_middle_band_monotone_partition`). Witnesses
  (`emergentLoop`, carriers' reading `hi`, others' `oneToOne` then `lo`, rule `hi`, one carrier):
  in time from twenty others (`race_in_time`); registration in full but late from twelve
  (`race_late_after_registration`); the probe blocked from four (`race_probe_blocked`); strain masked
  one step longer (`race_masked_strain`); cadence alone deciding on sixty-four (`race_slow_cadence`,
  `race_fast_cadence`, with `PacedStock.ReadAtSpanEnd` proved for `cadence3`); the exogenous
  control, which never registers and never turns (`race_exo_no_false_turn`); and four middle-band
  separating witnesses (`race_middle_exits_to_lock`, `race_middle_alternates_and_turns`,
  `race_middle_short_oscillation_turns`, and `race_middle_span_recovery_turns` on `cadence2`).
* **Part B — split evidence.** The depletion signal is split as a one-time mask between two isolated
  agents. Each agent's stream is the same in both worlds up to a permutation of the private tag
  (`retag_symmetry`, `split_two_of_two`), with exact count equality over all `2^T` binary tags
  (`count_view_invariant`, `split_marginal_count_eq`, `split_marginal_impossibility`); a consensus
  admitting only locally sound alarms never fires where the substrate is drawn down
  (`silencing_consensus`), while two last-bit reporters without local soundness leak the witness via
  `exchange` (`verdict_leak`) and one-bit-per-step exchange detects exactly (`exchange_detects`). Through `markCourse`, silenced
  consensus keeps the selection locked across every tag (`split_silenced_trapped`), whereas open
  exchange turns it cleanly (`split_exchange_turns`, instantiated on `wEndo` in `split_witness_endo`).
  Part B.9 extends tag sums to weighted distributions (`weightedTags`, `weighted_view_invariant`,
  `weighted_split_marginal_eq`) and gives a concrete skewed-weight countermodel
  (`wSkew`, `weighted_skew_breaks_blindness`, `3 ≠ 1`) showing retag-invariance cannot simply be
  dropped. Part B.10 couples `stockSignal` and live stock into
  `closedSplitStep` inside `markCourse`, proving silenced collapse (`closedSplit_silenced_collapses`),
  exchange survival (`closedSplit_exchange_saves_stock`), and unstrained control
  (`closedSplit_unstrained_no_false_turn`).

* **Part C — world-free stationary-contradiction watch and endogenous discovery boundaries.**
  Over any `CausalConeDownstream.UpstreamLaw` (`loopOrbit`, `loopAct`, `loopRet`), `loopOrbit_replay`
  derives fixed-policy lockstep (`loop_lockstep`) directly from Part B's `feed_lockstep`, and
  `follows_while_consistent` / `follows_while_consistent_acts` prove the general lower bound for any
  controller `L'` reproducing a task `L` on an intact world `(Lw₂, u₂)` whenever `L`'s returns agree
  before `T`, keeping any detector `D` on `L'` silent on `(Lw₂, u₂)` silent before/through `T`.
  The world-free `watch` transformer (`Watch` with `task`, `memo`, `flagged`, `alarm`, naming no
  world, site, drain, deadline, or epoch count) satisfies exact consistency decision under lawful
  comparators and `respond = id` (`watch_flag_iff`, `watch_quiet_iff_fits`), stationary soundness
  under `LawfulEq sameK` and reflexive `sameO` (`watch_reproduces_on_stationary`), earliest
  registration among all controllers `L'` reproducing `L` on every keyed stationary world *together
  with* a detector `D` on `L'` silent on every keyed stationary course (`watch_earliest`), and
  pre-alarm lockstep / turning laws (`watch_respond_until_alarm` matching world and watch state
  through `T + 1`, `watch_turns` changing actions at intended uses of a flagged key with
  `respond a ≠ a`, and `watch_flag_mono` preserving per-key flags under `LawfulEq sameK`). Sharpness
  and impossibility witnesses:
  zero-slack race pair on `wThinStrain` (`watch_thin_in_time` from `12` vs `watch_thin_too_late`
  from `13`, joining `EndogenousEmergence.thin_strain_band_universal_collapse`), handed-in clock
  deadline beating the stationary bound (`clock_reading_survives`, deriving `clockLoop_state` from
  `CausalConeDownstream.upOrbit_clockMech_snd`), universal healthy-twin identification impossibility
  derived via `CausalConeDownstream.coneOrbit_proj_eq_upOrbit` (`healthy_twin_indistinguishable`,
  `healthy_twin_same_course`), exogenous non-rescue (`exo_no_rescue`), universal joint-survival
  remedy underdetermination across two synthetic worlds (`remedy_not_identified`), two-sided grain
  trade-off (`grain_two_sided`), capture-gate lockout joining Part A's `gatedOrbit`
  (`capture_locks_registration`), unbounded-site local intervention for all `t` and all `s + 1`
  (`multi_site_local`), and the metaethical firewall (`watch_registration_metaethical_firewall`,
  refuting any uniform implication `∀ x₀ sig, WatchRegisteredViable x₀ → Unrestricted sig` given
  inhabited `Pos` and `F`).

What is not shown (`AGENTS.md` Rule 2) is said in the paper attacks: which learners register in time;
non-retag-invariant tag distributions beyond `wSkew` or multi-bit masks; that any actual return is the
task's own return rather than a planted residual readout (provenance is a Rule 2 recognition, not a
theorem of the mechanism — `wThinStrain`, `wEndo`, `wExo`, `wUnstrained` reuse
`EndogenousEmergence`'s `sense`, whereas `remedyWorld`, `freshLabelWorld`, and `heteroIntact` are
synthetic separation controls); that any actual intact world is stationary at the chosen grain (on
the 8-slot benchmark's ordinary replies across 40 default unshifted trials, all 1,600 replies matched
truth yet the first-return watch alarmed in 40/40 trials at steps 2–11 because a repeated slot's
correct reply changes with stock; `protocol_8slot_benchmark.py` computes `truth` from stock and
request and branches on `reply == truth`, so applying `follows_while_consistent_acts` is conditional
on modeling that truth feedback and checking its shared-interface, reproduction, and equal-prefix
premises); or that any actual selection or population meets these premises.

Every declaration compiles from Lean's prelude with an empty axiom report.
-/

namespace Becoming

namespace EndogenousDetectionRace

open EndogenousEmergence Pace RuleCapture ClosedCapture CarrierCounts Drawn

/-! ## Part A.1: the gate -/

section Gate

variable {S : Type}

/-- Alternatives admitted (`true`) or locked out (`false`): locked out, an intended `.safe` is executed
as `.extract`. -/
def gate : Bool → EmergenceAct → EmergenceAct
  | true, a => a
  | false, _ => .extract

/-- One step of a learner whose executed action passes the gate. It observes only the task return of
the executed action and is not told of the gate. -/
def gatedStep (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (adm : Bool) (st : Nat × S) :
    Nat × S :=
  (W.stepStock st.1 (gate adm (L.act st.2)),
    L.update st.2 (W.sense (W.stepStock st.1 (gate adm (L.act st.2))) (gate adm (L.act st.2))))

/-- The gated course from stock `x₀` and `L.init`, admitted at step `t` where `adm t`. -/
def gatedOrbit (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (adm : Nat → Bool) (x₀ : Nat) :
    Nat → Nat × S
  | 0 => (x₀, L.init)
  | t + 1 => gatedStep W L (adm t) (gatedOrbit W L adm x₀ t)

theorem gate_extract (b : Bool) : gate b .extract = .extract := by
  cases b <;> rfl

theorem gate_of_admitted {b : Bool} {a : EmergenceAct} (h : a = .safe → b = true) : gate b a = a := by
  cases a with
  | extract => exact gate_extract b
  | safe => rw [h rfl]; rfl

theorem gatedStep_eq_closed (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) {adm : Bool}
    {st : Nat × S} (h : L.act st.2 = .safe → adm = true) :
    gatedStep W L adm st = closedLoopStep W L st := by
  show (W.stepStock st.1 (gate adm (L.act st.2)),
      L.update st.2 (W.sense (W.stepStock st.1 (gate adm (L.act st.2))) (gate adm (L.act st.2)))) =
    (W.stepStock st.1 (L.act st.2), L.update st.2 (W.sense (W.stepStock st.1 (L.act st.2)) (L.act st.2)))
  rw [gate_of_admitted h]

/-- **The gate makes no difference where the learner intends `.extract`.** If at every step before `T`
at which the learner, run without a gate, intends `.safe`, alternatives are admitted, the gated course
is the ungated one at `T`. -/
theorem gated_eq_closed (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (adm : Nat → Bool)
    (x₀ : Nat) :
    ∀ T, (∀ k, k < T → L.act (closedOrbit W L x₀ k).2 = .safe → adm k = true) →
      gatedOrbit W L adm x₀ T = closedOrbit W L x₀ T
  | 0, _ => rfl
  | T + 1, h => by
    have ih := gated_eq_closed W L adm x₀ T (fun k hk => h k (Nat.lt_succ_of_lt hk))
    show gatedStep W L (adm T) (gatedOrbit W L adm x₀ T) = closedLoopStep W L (closedOrbit W L x₀ T)
    rw [ih]
    exact gatedStep_eq_closed W L (h T (Nat.lt_succ_self T))

/-- **Locked out, the stock is pure extraction.** Where alternatives are locked out at every step from
`τ` on, the stock at `τ + k` is `k` steps of `.extract` from the stock at `τ`, whatever the learner
intends or registers. -/
theorem lockout_pure_extract (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (adm : Nat → Bool)
    (x₀ τ : Nat) (closed : ∀ k, τ ≤ k → adm k = false) :
    ∀ k, (gatedOrbit W L adm x₀ (τ + k)).1 = pureExtractStock W (gatedOrbit W L adm x₀ τ).1 k
  | 0 => rfl
  | k + 1 => by
    show W.stepStock (gatedOrbit W L adm x₀ (τ + k)).1
        (gate (adm (τ + k)) (L.act (gatedOrbit W L adm x₀ (τ + k)).2)) =
      W.stepStock (pureExtractStock W (gatedOrbit W L adm x₀ τ).1 k) .extract
    rw [closed (τ + k) (Nat.le_add_right τ k), lockout_pure_extract W L adm x₀ τ closed k]
    rfl

end Gate

/-- **Locked out, what any learner registers makes no difference to the substrate.** Two learners of
any internal states, each locked out from `τ` on, with the same stock at `τ`, have the same stock at
every later step. -/
theorem lockout_learner_irrelevant {S₁ S₂ : Type} (W : StrainWorld) (L₁ : UnguidedLoop S₁ Nat EmergenceAct)
    (L₂ : UnguidedLoop S₂ Nat EmergenceAct) (adm₁ adm₂ : Nat → Bool) (x₁ x₂ τ : Nat)
    (closed₁ : ∀ k, τ ≤ k → adm₁ k = false) (closed₂ : ∀ k, τ ≤ k → adm₂ k = false)
    (same : (gatedOrbit W L₁ adm₁ x₁ τ).1 = (gatedOrbit W L₂ adm₂ x₂ τ).1) (k : Nat) :
    (gatedOrbit W L₁ adm₁ x₁ (τ + k)).1 = (gatedOrbit W L₂ adm₂ x₂ (τ + k)).1 :=
  (lockout_pure_extract W L₁ adm₁ x₁ τ closed₁ k).trans
    ((congrArg (fun x => pureExtractStock W x k) same).trans
      (lockout_pure_extract W L₂ adm₂ x₂ τ closed₂ k).symm)

/-! ## Helpers for two-level courses and share comparisons -/

/-- Alternatives are admitted while the carriers are not more than the others. -/
def admits (x : CarrierCounts) : Bool := Nat.ble x.carrier x.other

/-- What `emergentLoop` has registered: restraint sustains its own continuation. -/
def registers (s : LearnerState) : Bool := s.ownHat .sustainedContinuation

theorem turn_fst {A R : Type} (f : A → R → A) (h : A → R → R) :
    ∀ (b : Bool) (p : A × R), (Pace.turn f h b p).1 = f p.1 p.2
  | true, _ => rfl
  | false, _ => rfl

/-- One turn of two joined laws, alike in what the share's next value and the rule read give, keeps
share and rule alike. -/
theorem turn_sim {A B B' R : Type} {f : A × B → R → A × B} {f' : A × B' → R → A × B'}
    {h : A × B → R → R} {h' : A × B' → R → R} :
    ∀ (b : Bool) (p : (A × B) × R) (q : (A × B') × R), (f p.1 p.2).1 = (f' q.1 q.2).1 →
      h p.1 p.2 = h' q.1 q.2 → p.2 = q.2 →
      (Pace.turn f h b p).1.1 = (Pace.turn f' h' b q).1.1 ∧ (Pace.turn f h b p).2 = (Pace.turn f' h' b q).2
  | true, _, _, hs, hr, _ => ⟨hs, hr⟩
  | false, _, _, hs, _, hg => ⟨hs, hg⟩

/-- The same, against a course of the share alone. -/
theorem turn_sim_plain {A B R : Type} {f : A × B → R → A × B} {f' : A → R → A}
    {h : A × B → R → R} {h' : A → R → R} :
    ∀ (b : Bool) (p : (A × B) × R) (q : A × R), (f p.1 p.2).1 = f' q.1 q.2 →
      h p.1 p.2 = h' q.1 q.2 → p.2 = q.2 →
      (Pace.turn f h b p).1.1 = (Pace.turn f' h' b q).1 ∧ (Pace.turn f h b p).2 = (Pace.turn f' h' b q).2
  | true, _, _, hs, hr, _ => ⟨hs, hr⟩
  | false, _, _, hs, _, hg => ⟨hs, hg⟩

/-- Selection by a rule favouring the others keeps the carriers not more than the others. -/
theorem select_keeps_admitted {x g : CarrierCounts} (hx : x.carrier ≤ x.other) (hg : disfavours g) :
    (select x g).carrier ≤ (select x g).other :=
  Nat.mul_le_mul hx hg

/-- A share not above one at which the carriers are more keeps them more. -/
theorem not_admits_of_le {x y : CarrierCounts} (le : order.le x y) (more : x.other < x.carrier) :
    admits y = false := by
  show Nat.ble y.carrier y.other = false
  cases h : Nat.ble y.carrier y.other with
  | false => rfl
  | true =>
    have hy : y.carrier ≤ y.other := Nat.le_of_ble_eq_true h
    have chain : x.carrier * y.other ≤ x.other * y.other :=
      Nat.le_trans le (Nat.le_trans (Nat.mul_le_mul_right x.other hy) (Nat.le_of_eq (Nat.mul_comm y.other x.other)))
    exact absurd (Nat.le_of_mul_le_mul_right chain y.other_pos) (Nat.not_le_of_gt more)

/-- A region every turn keeps holds at every step of the course from a start in it. -/
theorem region_stays {A R : Type} {f : A → R → A} {h : A → R → R} {reads : Nat → Bool} {Q : A × R → Prop}
    (closed : ∀ b p, Q p → Q (Pace.turn f h b p)) {c : A × R} (start : Q c) : ∀ k, Q (paced f h reads c k)
  | 0 => start
  | k + 1 => Eq.subst (motive := Q) (paced_succ c k).symm (closed (reads k) _ (region_stays closed start k))

/-- Where `reads` is false at every step from `t₀` for `d` steps, the rule in force at `t₀ + d`
is the rule in force at `t₀`. -/
theorem rule_kept_span {A R : Type} {f : A → R → A} {h : A → R → R} {reads : Nat → Bool}
    (c : A × R) (t₀ : Nat) :
    ∀ d, (∀ m, m < d → reads (t₀ + m) = false) → (paced f h reads c (t₀ + d)).2 = (paced f h reads c t₀).2
  | 0, _ => rfl
  | d + 1, quiet => by
    have ih := @rule_kept_span A R f h reads c t₀ d (fun m hm => quiet m (Nat.lt_succ_of_lt hm))
    have hP := paced_succ (f := f) (h := h) (reads := reads) c (t₀ + d)
    have hf : reads (t₀ + d) = false := quiet d (Nat.lt_succ_self d)
    have eqTurn : (Pace.turn f h (reads (t₀ + d)) (paced f h reads c (t₀ + d))).2 =
        (paced f h reads c (t₀ + d)).2 := by
      rw [hf]; rfl
    exact ((congrArg Prod.snd hP).trans eqTurn).trans ih

/-! ## Part A.2: a selection whose others read through a registration -/

section Mark

variable {B : Type}

/-- The rule read: the pool of the carriers' reading `u` and the others' reading, `v` before `mark`
holds of what lies beyond the share and `w` once it does. -/
def markRead (mark : B → Bool) (u v w : CarrierCounts) (p : CarrierCounts × B) (_ : CarrierCounts) :
    CarrierCounts :=
  cond (mark p.2) (pool u w p.1) (pool u v p.1)

/-- The two-level course of the share selected by the rule in force, what lies beyond stepping by `fB`,
the rule read through the registration `mark`. -/
abbrev markCourse (fB : CarrierCounts × B → CarrierCounts → B) (mark : B → Bool) (u v w : CarrierCounts)
    (reads : Nat → Bool) (c : (CarrierCounts × B) × CarrierCounts) (t : Nat) :
    (CarrierCounts × B) × CarrierCounts :=
  paced (join select fB) (markRead mark u v w) reads c t

variable (fB : CarrierCounts × B → CarrierCounts → B) (mark : B → Bool) (u v w : CarrierCounts)
  (reads : Nat → Bool)

/-- What lies beyond the share steps by `fB` at every step, reading or not. -/
theorem mark_beyond_succ (c : (CarrierCounts × B) × CarrierCounts) (t : Nat) :
    (markCourse fB mark u v w reads c (t + 1)).1.2 =
      fB (markCourse fB mark u v w reads c t).1 (markCourse fB mark u v w reads c t).2 :=
  (congrArg (fun q : (CarrierCounts × B) × CarrierCounts => q.1.2) (paced_succ c t)).trans
    (congrArg Prod.snd (turn_fst (join select fB) (markRead mark u v w) (reads t) _))

/-- **A reading through a registration reads beyond the share**: where the registration takes both
values beside one share at which the two pools differ, the rule read is not a function of the share
alone. -/
theorem mark_reads_beyond {x : CarrierCounts} {b₁ b₂ : B} {g : CarrierCounts}
    (m₁ : mark b₁ = true) (m₂ : mark b₂ = false) (apart : pool u w x ≠ pool u v x) :
    ¬ Unread (join select fB) (markRead mark u v w) := fun unread =>
  apart ((congrArg (fun b => cond b (pool u w x) (pool u v x)) m₁).symm.trans
    ((unread.2 x b₁ b₂ g).trans (congrArg (fun b => cond b (pool u w x) (pool u v x)) m₂)))

/-- Read through a registration that holds exactly from `τ`, the reading is the others' reading of
the loss at bound `τ`, the loss at the step's count. -/
theorem markRead_eq_lossPool {m : Bool} {t τ : Nat} (h : m = true ↔ τ ≤ t) (x g : CarrierCounts) :
    cond m (pool u w x) (pool u v x) = Thinned.lossPool u v w τ (x, t) g := by
  cases m with
  | true => exact (Thinned.lossPool_past (x, t) g (h.mp rfl)).symm
  | false =>
    have lt : t < τ := Nat.lt_of_not_le (fun le => Bool.noConfusion (h.mpr le))
    have hb : Nat.blt t τ = true := CoreHelpers.natBlt_true_iff.mpr lt
    dsimp only [Thinned.lossPool]
    rw [hb]
    rfl

/-- **`N` is the registration step.** Where along the course the registration holds exactly from
step `τ`, its share and rule are at every step those of `ClosedCapture.Thinned.course` with the loss
accruing one a step from `0` and bound `τ`, whose loss is the step count. -/
theorem mark_eq_thinned (s₀ g₀ : CarrierCounts) (b₀ : B) (τ : Nat)
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t) :
    ∀ t, (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.1 =
        (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).1.1 ∧
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).2 =
        (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).2 ∧
      (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).1.2 = t
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨e1, e2, e3⟩ := mark_eq_thinned s₀ g₀ b₀ τ reg t
    have hP := paced_succ (f := join select fB) (h := markRead mark u v w) (reads := reads)
      ((s₀, b₀), g₀) t
    have hQ := paced_succ (f := join select Beyond.lossStep) (h := Thinned.lossPool u v w τ) (reads := reads)
      ((s₀, 0), g₀) t
    have hs : select (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.1
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).2 =
        select (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).1.1
          (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).2 :=
      congr (congrArg select e1) e2
    have hr : markRead mark u v w (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).2 =
        Thinned.lossPool u v w τ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).1
          (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).2 :=
      (congrArg (fun x => cond (mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2)
          (pool u w x) (pool u v x)) e1).trans
        ((markRead_eq_lossPool u v w (reg t) _ _).trans
          (congrArg (fun n => Thinned.lossPool u v w τ
            ((Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).1.1, n)
            (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) t).2) e3.symm))
    have sim := turn_sim (f := join select fB) (f' := join select Beyond.lossStep)
      (h := markRead mark u v w) (h' := Thinned.lossPool u v w τ) (reads t) _ _ hs hr e2
    have loss : (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) (t + 1)).1.2 = t + 1 :=
      (congrArg (fun q : (CarrierCounts × Nat) × CarrierCounts => q.1.2) hQ).trans
        ((congrArg Prod.snd (turn_fst (join select Beyond.lossStep) (Thinned.lossPool u v w τ) (reads t) _)).trans
          (congrArg (· + 1) e3))
    exact ⟨(congrArg (fun q : (CarrierCounts × B) × CarrierCounts => q.1.1) hP).trans
        (sim.1.trans (congrArg (fun q : (CarrierCounts × Nat) × CarrierCounts => q.1.1) hQ).symm),
      (congrArg (fun q : (CarrierCounts × B) × CarrierCounts => q.2) hP).trans
        (sim.2.trans (congrArg (fun q : (CarrierCounts × Nat) × CarrierCounts => q.2) hQ).symm),
      loss⟩

/-- **Never registered, the course is the closed pool's**: share and rule are those of the course read
from the share alone through the carriers' reading and the others' first reading. -/
theorem mark_never_eq_pre (s₀ g₀ : CarrierCounts) (b₀ : B)
    (never : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = false) :
    ∀ t, (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.1 =
        (paced select (poolRead u v) reads (s₀, g₀) t).1 ∧
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).2 = (paced select (poolRead u v) reads (s₀, g₀) t).2
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨e1, e2⟩ := mark_never_eq_pre s₀ g₀ b₀ never t
    have hP := paced_succ (f := join select fB) (h := markRead mark u v w) (reads := reads)
      ((s₀, b₀), g₀) t
    have hQ := paced_succ (f := select) (h := poolRead u v) (reads := reads) (s₀, g₀) t
    have hs := congr (congrArg select e1) e2
    have hr : markRead mark u v w (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).2 =
        poolRead u v (paced select (poolRead u v) reads (s₀, g₀) t).1
          (paced select (poolRead u v) reads (s₀, g₀) t).2 :=
      (congrArg (fun b => cond b (pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.1)
          (pool u v (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.1)) (never t)).trans
        (congrArg (pool u v) e1)
    have sim := turn_sim_plain (f := join select fB) (f' := select)
      (h := markRead mark u v w) (h' := poolRead u v) (reads t) _ _ hs hr e2
    exact ⟨(congrArg (fun q : (CarrierCounts × B) × CarrierCounts => q.1.1) hP).trans
        (sim.1.trans (congrArg Prod.fst hQ).symm),
      (congrArg (fun q : (CarrierCounts × B) × CarrierCounts => q.2) hP).trans
        (sim.2.trans (congrArg Prod.snd hQ).symm)⟩

variable {fB mark u v w reads}

/-- **A never-registered course locks under the closed pool and outlives its loss**
(`Drawn.through_locks` + `ClosedCapture.lock_outlives_loss` via `mark_never_eq_pre`). -/
theorem closed_trap_outlives_loss {s₀ g₀ : CarrierCounts} {b₀ : B}
    (never : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = false)
    (readers : order.le v u) (fu : favours u) (fv : favours v) {r r' : Nat}
    (first : reads r = true) (second : reads r' = true) (lt : r < r') (loss₀ : Nat) (k : Nat) :
    let m := markCourse fB mark u v w reads ((s₀, b₀), g₀)
    let trapped := paced (join select Beyond.lossStep) (joinRead (poolRead u v))
      (fun j => reads (r' + 1 + j)) (((m (r' + 1)).1.1, loss₀), (m (r' + 1)).2)
    loss₀ + k ≤ (trapped k).1.2 ∧
      Locked order favours (poolRead u v) ((m (r' + 1 + k)).1.1, (m (r' + 1 + k)).2) ∧
      order.le (m (r' + 1)).1.1 (m (r' + 1 + k)).1.1 ∧
      order.le (m (r' + 1)).2 (m (r' + 1 + k)).2 := by
  have E := mark_never_eq_pre fB mark u v w reads s₀ g₀ b₀ never
  have lockedPre : Locked order favours (poolRead u v) (paced select (poolRead u v) reads (s₀, g₀) (r' + 1)) :=
    Drawn.through_locks readers (fun _ _ le => le) fu fv first second lt
  have lockedM : Locked order favours (poolRead u v)
      ((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).1.1,
        (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).2) := by
    rw [(E (r' + 1)).1, (E (r' + 1)).2]; exact lockedPre
  have outlives := ClosedCapture.lock_outlives_loss (fA := select) (fB := Beyond.lossStep)
    (hA := poolRead u v) (reads := fun j => reads (r' + 1 + j)) (b := loss₀)
    CarrierCounts.raises (Drawn.pool_reads readers) (fun le fav => CarrierCounts.upper le fav)
    Thinned.lossStep_accrues lockedM k
  have hJoin := ClosedCapture.join_course select Beyond.lossStep (poolRead u v)
    (fun j => reads (r' + 1 + j))
    (((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).1.1, loss₀),
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).2) k
  have hShift := Pace.paced_shift (f := select) (h := poolRead u v) (reads := reads) (s₀, g₀) (r' + 1) k
  have hS1 : (paced select (poolRead u v) (fun j => reads (r' + 1 + j))
        ((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).1.1,
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).2) k).1 =
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1 + k)).1.1 := by
    rw [(E (r' + 1)).1, (E (r' + 1)).2, ← hShift, (E (r' + 1 + k)).1]
  have hS2 : (paced select (poolRead u v) (fun j => reads (r' + 1 + j))
        ((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).1.1,
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).2) k).2 =
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1 + k)).2 := by
    rw [(E (r' + 1)).1, (E (r' + 1)).2, ← hShift, (E (r' + 1 + k)).2]
  have eq1 : (paced (join select Beyond.lossStep) (joinRead (poolRead u v)) (fun j => reads (r' + 1 + j))
        (((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).1.1, loss₀),
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).2) k).1.1 =
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1 + k)).1.1 :=
    hJoin.1.trans hS1
  have eq2 : (paced (join select Beyond.lossStep) (joinRead (poolRead u v)) (fun j => reads (r' + 1 + j))
        (((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).1.1, loss₀),
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1)).2) k).2 =
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + 1 + k)).2 :=
    hJoin.2.trans hS2
  exact ⟨outlives.1,
    Eq.subst (motive := fun q => Locked order favours (poolRead u v) q) (congr (congrArg Prod.mk eq1) eq2) outlives.2.1,
    Eq.subst (motive := fun a => order.le _ a) eq1 outlives.2.2.1,
    Eq.subst (motive := fun b => order.le _ b) eq2 outlives.2.2.2⟩

/-- **Kept for good exactly where the carriers are already at least as many when the reading comes**
(`Thinned.kept_iff` read through `mark_eq_thinned`). At a reading step `r` at or after the registration
step `τ`, the rule in force favouring the carriers, the others' late reading the mirror of the
carriers' strictly favouring one: the course is locked under the late pool at every step from `r + 1`
exactly where the others are not more than the carriers at `r`. -/
theorem mark_kept_iff {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier) {r : Nat}
    (at_r : reads r = true) (past : τ ≤ r) (fav : favours (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).2) :
    (∀ k, Locked order favours (poolRead u w)
        ((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + (1 + k))).1.1,
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + (1 + k))).2)) ↔
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.other ≤
        (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.carrier := by
  have E := mark_eq_thinned fB mark u v w reads s₀ g₀ b₀ τ reg
  have past' : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E r).2.2.symm past
  have fav' : favours (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).2 :=
    Eq.subst (motive := favours) (E r).2.1 fav
  have K := Thinned.kept_iff Thinned.lossStep_accrues hc ho strict at_r past' fav'
  rw [(E r).1]
  constructor
  · intro H
    exact K.mp (fun k => by rw [← (E (r + (1 + k))).1, ← (E (r + (1 + k))).2.1]; exact H k)
  · intro more k
    rw [(E (r + (1 + k))).1, (E (r + (1 + k))).2.1]
    exact K.mpr more k

/-- **Kept for good, alternatives stay locked out.** Under `mark_eq_thinned`, at a reading step `r ≥ τ`
with the rule in force favouring the carriers and the others not more than the carriers at `r`, where
the carriers are strictly more at `r + 1`, alternatives are locked out at every step from `r + 1`. -/
theorem mark_kept_locks_out {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier) {r : Nat}
    (at_r : reads r = true) (past : τ ≤ r) (fav : favours (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).2)
    (more : (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.other ≤
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.carrier)
    (strictly : (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1)).1.1.other <
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1)).1.1.carrier) (k : Nat) :
    admits (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + (1 + k))).1.1 = false := by
  have E := mark_eq_thinned fB mark u v w reads s₀ g₀ b₀ τ reg
  have past' : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E r).2.2.symm past
  have fav' : favours (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).2 :=
    Eq.subst (motive := favours) (E r).2.1 fav
  have pfav : favours (pool u w (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.1) :=
    (mirror_favours_iff hc ho strict).mpr
      (Eq.subst (motive := fun x : CarrierCounts => x.other ≤ x.carrier) (E r).1 more)
  have kept := Thinned.read_late_kept Thinned.lossStep_accrues (mirror_le hc ho strict) at_r past' fav' pfav k
  rw [(E (r + (1 + k))).1]
  exact not_admits_of_le kept.2.2.1
    (Eq.subst (motive := fun x : CarrierCounts => x.other < x.carrier) (E (r + 1)).1 strictly)

/-- **Turned for good under any reading cadence** (`Thinned.turned_iff` at the next reading step `r' > r`).
At a reading step `r ≥ τ` with the carriers not more than the others at `r`:
1. at every step `j` from `r + 1` through the next reading step `r' > r`, the rule in force is
   `pool u w s_r` and favours the others;
2. the course is locked the other way from `r' + 1` for good exactly where the carriers are still not
   more than the others at `r'`. -/
theorem mark_turned_iff {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier) {r r' : Nat}
    (at_r : reads r = true) (past : τ ≤ r)
    (fewer : (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.carrier ≤
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.other)
    (lt : r < r') (quiet : ∀ j, r < j → j < r' → reads j = false) (at_r' : reads r' = true) :
    (∀ j, r + 1 ≤ j → j ≤ r' →
        (markCourse fB mark u v w reads ((s₀, b₀), g₀) j).2 =
          pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1 ∧
        disfavours (markCourse fB mark u v w reads ((s₀, b₀), g₀) j).2) ∧
    ((∀ k, Locked (reverse order) disfavours (poolRead u w)
        ((markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + (1 + k))).1.1,
          (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r' + (1 + k))).2)) ↔
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) r').1.1.carrier ≤
        (markCourse fB mark u v w reads ((s₀, b₀), g₀) r').1.1.other) := by
  have E := mark_eq_thinned fB mark u v w reads s₀ g₀ b₀ τ reg
  have past' : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E r).2.2.symm past
  have rule1 : (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1)).2 =
      pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1 :=
    (E (r + 1)).2.1.trans ((Thinned.rule_read Thinned.lossStep_accrues at_r past').trans
      (congrArg (pool u w) (E r).1.symm))
  have disPool : disfavours (pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1) :=
    (mirror_disfavours_iff hc ho strict).mpr fewer
  have span : ∀ j, r + 1 ≤ j → j ≤ r' →
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) j).2 =
        pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1 ∧
      disfavours (markCourse fB mark u v w reads ((s₀, b₀), g₀) j).2 := by
    intro j hj1 hj2
    obtain ⟨d, hd⟩ := le_dest hj1
    have quiet' : ∀ m, m < d → reads (r + 1 + m) = false := fun m hm =>
      quiet (r + 1 + m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right (r + 1) m))
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (r + 1)) (hd ▸ hj2))
    have kept := rule_kept_span (f := join select fB) (h := markRead mark u v w) (reads := reads)
      ((s₀, b₀), g₀) (r + 1) d quiet'
    have eqRule : (markCourse fB mark u v w reads ((s₀, b₀), g₀) j).2 =
        pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1 :=
      (congrArg (fun n => (markCourse fB mark u v w reads ((s₀, b₀), g₀) n).2) hd).trans
        (kept.trans rule1)
    exact ⟨eqRule, Eq.subst (motive := disfavours) eqRule.symm disPool⟩
  have dis_r' : disfavours (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r').2 :=
    Eq.subst (motive := disfavours) (E r').2.1 (span r' (Nat.succ_le_of_lt lt) (Nat.le_refl r')).2
  have past_r' : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r').1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E r').2.2.symm (Nat.le_trans past (Nat.le_of_lt lt))
  have K := Thinned.turned_iff Thinned.lossStep_accrues hc ho strict at_r' past_r' dis_r'
  refine ⟨span, ?_⟩
  rw [(E r').1]
  constructor
  · intro H
    exact K.mp (fun k => by rw [← (E (r' + (1 + k))).1, ← (E (r' + (1 + k))).2.1]; exact H k)
  · intro more k
    rw [(E (r' + (1 + k))).1, (E (r' + (1 + k))).2.1]
    exact K.mpr more k

/-- **Admitted for good exactly where the carriers are still not more one step after the reading**, for
every reading cadence. Under `mark_eq_thinned`, at a reading step `r ≥ τ` with the carriers not more than
the others at `r`: at every step from `r + 1` the rule in force favours the others and alternatives are
admitted, exactly where the carriers are not more than the others at `r + 1`. -/
theorem mark_turned_admits_iff {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier) {r : Nat}
    (at_r : reads r = true) (past : τ ≤ r)
    (fewer : (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.carrier ≤
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1.other) :
    (∀ k, disfavours (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1 + k)).2 ∧
        admits (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1 + k)).1.1 = true) ↔
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1)).1.1.carrier ≤
        (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1)).1.1.other := by
  have E := mark_eq_thinned fB mark u v w reads s₀ g₀ b₀ τ reg
  constructor
  · intro H
    exact Nat.le_of_ble_eq_true (H 0).2
  · intro next k
    have past' : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.2 :=
      Eq.subst (motive := fun n => τ ≤ n) (E r).2.2.symm past
    have past1 : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) (r + 1)).1.2 :=
      Eq.subst (motive := fun n => τ ≤ n) (E (r + 1)).2.2.symm (Nat.le_succ_of_le past)
    have rule1 := Thinned.rule_read Thinned.lossStep_accrues at_r past'
    have fewer' : (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.1.carrier ≤
        (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.1.other :=
      Eq.subst (motive := fun x : CarrierCounts => x.carrier ≤ x.other) (E r).1 fewer
    have dis1 : disfavours (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) (r + 1)).2 :=
      Eq.subst (motive := disfavours) rule1.symm ((mirror_disfavours_iff hc ho strict).mpr fewer')
    have next' : (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) (r + 1)).1.1.carrier ≤
        (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) (r + 1)).1.1.other :=
      Eq.subst (motive := fun x : CarrierCounts => x.carrier ≤ x.other) (E (r + 1)).1 next
    have here := Thinned.past_course (u := u) (v := v) (w := w) (reads := reads) Thinned.lossStep_accrues past1
    have region : ∀ (b : Bool) (p : CarrierCounts × CarrierCounts),
        (disfavours p.2 ∧ p.1.carrier ≤ p.1.other) →
        (disfavours (Pace.turn select (poolRead u w) b p).2 ∧
          (Pace.turn select (poolRead u w) b p).1.carrier ≤ (Pace.turn select (poolRead u w) b p).1.other)
      | true, _, held => ⟨(mirror_disfavours_iff hc ho strict).mpr held.2, select_keeps_admitted held.2 held.1⟩
      | false, _, held => ⟨held.1, select_keeps_admitted held.2 held.1⟩
    have held := region_stays (reads := fun j => reads (r + 1 + j))
      (Q := fun p : CarrierCounts × CarrierCounts => disfavours p.2 ∧ p.1.carrier ≤ p.1.other) region
      (c := ((Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) (r + 1)).1.1,
        (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) (r + 1)).2)) ⟨dis1, next'⟩ k
    have back := Eq.subst (motive := fun q : CarrierCounts × CarrierCounts => disfavours q.2 ∧ q.1.carrier ≤ q.1.other)
      (here k).symm held
    exact ⟨Eq.subst (motive := disfavours) (E (r + 1 + k)).2.1.symm back.1,
      Eq.subst (motive := fun x : CarrierCounts => admits x = true) (E (r + 1 + k)).1.symm
        (Nat.ble_eq_true_of_le back.2)⟩

end Mark

/-! ## Part A.2b: the alternating middle band -/

section MiddleBand

/-- **Strict mirror sign (disfavouring):** against a mirrored reading (`w` is `u` swapped, with
`u.other < u.carrier`), the pool strictly favours the others exactly where the others strictly
outnumber the carriers. -/
theorem mirror_strict_disfavours_iff {u w x : CarrierCounts} (hc : w.carrier = u.other)
    (ho : w.other = u.carrier) (strict : u.other < u.carrier) :
    (pool u w x).carrier < (pool u w x).other ↔ x.carrier < x.other := by
  obtain ⟨d, hd⟩ := le_dest (Nat.succ_le_of_lt strict)
  have huc : u.carrier = u.other + (d + 1) :=
    hd.trans (Nat.add_assoc u.other 1 d |>.trans (congrArg (u.other + ·) (Nat.add_comm 1 d)))
  show x.carrier * u.carrier + x.other * w.carrier < x.carrier * u.other + x.other * w.other ↔ _
  rw [hc, ho, huc, Nat.mul_add x.carrier u.other (d + 1), Nat.mul_add x.other u.other (d + 1)]
  have hL : x.carrier * u.other + x.carrier * (d + 1) + x.other * u.other =
      (x.carrier * u.other + x.other * u.other) + x.carrier * (d + 1) := by
    rw [Nat.add_assoc, Nat.add_comm (x.carrier * (d + 1)) (x.other * u.other), ← Nat.add_assoc]
  have hR : x.carrier * u.other + (x.other * u.other + x.other * (d + 1)) =
      (x.carrier * u.other + x.other * u.other) + x.other * (d + 1) :=
    (Nat.add_assoc _ _ _).symm
  rw [hL, hR]
  exact ⟨fun hlt => Nat.lt_of_not_le fun ge =>
      Nat.not_le_of_gt hlt (Nat.add_le_add_left (Nat.mul_le_mul_right (d + 1) ge) _),
    fun hlt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt (Nat.zero_lt_succ d)) _⟩

/-- **Strict mirror sign (favouring):** against the same mirrored reading, the pool strictly favours
the carriers exactly where the carriers strictly outnumber the others. -/
theorem mirror_strict_favours_iff {u w x : CarrierCounts} (hc : w.carrier = u.other)
    (ho : w.other = u.carrier) (strict : u.other < u.carrier) :
    (pool u w x).other < (pool u w x).carrier ↔ x.other < x.carrier := by
  obtain ⟨d, hd⟩ := le_dest (Nat.succ_le_of_lt strict)
  have huc : u.carrier = u.other + (d + 1) :=
    hd.trans (Nat.add_assoc u.other 1 d |>.trans (congrArg (u.other + ·) (Nat.add_comm 1 d)))
  show x.carrier * u.other + x.other * w.other < x.carrier * u.carrier + x.other * w.carrier ↔ _
  rw [hc, ho, huc, Nat.mul_add x.other u.other (d + 1), Nat.mul_add x.carrier u.other (d + 1)]
  have hL : x.carrier * u.other + (x.other * u.other + x.other * (d + 1)) =
      (x.carrier * u.other + x.other * u.other) + x.other * (d + 1) :=
    (Nat.add_assoc _ _ _).symm
  have hR : x.carrier * u.other + x.carrier * (d + 1) + x.other * u.other =
      (x.carrier * u.other + x.other * u.other) + x.carrier * (d + 1) := by
    rw [Nat.add_assoc, Nat.add_comm (x.carrier * (d + 1)) (x.other * u.other), ← Nat.add_assoc]
  rw [hL, hR]
  exact ⟨fun hlt => Nat.lt_of_not_le fun ge =>
      Nat.not_le_of_gt hlt (Nat.add_le_add_left (Nat.mul_le_mul_right (d + 1) ge) _),
    fun hlt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt (Nat.zero_lt_succ d)) _⟩

/-- Alternating middle-band state `MiddleMinus`: carriers are strictly outnumbered while the rule
in force strictly favours the carriers. -/
def MiddleMinus (p : CarrierCounts × CarrierCounts) : Prop :=
  p.1.carrier < p.1.other ∧ p.2.other < p.2.carrier

/-- Alternating middle-band state `MiddlePlus`: carriers strictly outnumber others while the rule
in force strictly favours the others. -/
def MiddlePlus (p : CarrierCounts × CarrierCounts) : Prop :=
  p.1.other < p.1.carrier ∧ p.2.carrier < p.2.other

/-- **Four-regime classification of every `(share, rule)` reading state:** Capture Lock (`other ≤ carrier ∧
favours`), Turned Lock (`carrier ≤ other ∧ disfavours`), `MiddleMinus`, or `MiddlePlus`. -/
theorem reading_state_four_way (p : CarrierCounts × CarrierCounts) :
    (p.1.other ≤ p.1.carrier ∧ favours p.2) ∨
    (p.1.carrier ≤ p.1.other ∧ disfavours p.2) ∨
    MiddleMinus p ∨
    MiddlePlus p := by
  match Nat.lt_or_ge p.1.carrier p.1.other, Nat.lt_or_ge p.2.carrier p.2.other with
  | .inl hco, .inl hgc => exact Or.inr (Or.inl ⟨Nat.le_of_lt hco, Nat.le_of_lt hgc⟩)
  | .inl hco, .inr hge =>
    match Nat.lt_or_ge p.2.other p.2.carrier with
    | .inl hgo => exact Or.inr (Or.inr (Or.inl ⟨hco, hgo⟩))
    | .inr hgc => exact Or.inr (Or.inl ⟨Nat.le_of_lt hco, hgc⟩)
  | .inr hoc, .inr hge => exact Or.inl ⟨hoc, hge⟩
  | .inr hoc, .inl hgc =>
    match Nat.lt_or_ge p.1.other p.1.carrier with
    | .inl hlt => exact Or.inr (Or.inr (Or.inr ⟨hlt, hgc⟩))
    | .inr hle => exact Or.inr (Or.inl ⟨hle, Nat.le_of_lt hgc⟩)

/-- **Disjointness of the middle states:** `MiddleMinus` and `MiddlePlus` are mutually disjoint and
disjoint from both locked regimes. -/
theorem middle_disjoint_locked (p : CarrierCounts × CarrierCounts) :
    ¬ (MiddleMinus p ∧ MiddlePlus p) ∧
    ¬ (MiddleMinus p ∧ (p.1.other ≤ p.1.carrier ∧ favours p.2)) ∧
    ¬ (MiddleMinus p ∧ (p.1.carrier ≤ p.1.other ∧ disfavours p.2)) ∧
    ¬ (MiddlePlus p ∧ (p.1.other ≤ p.1.carrier ∧ favours p.2)) ∧
    ¬ (MiddlePlus p ∧ (p.1.carrier ≤ p.1.other ∧ disfavours p.2)) :=
  ⟨fun h => Nat.not_le_of_gt h.1.1 (Nat.le_of_lt h.2.1),
   fun h => Nat.not_le_of_gt h.1.1 h.2.1,
   fun h => Nat.not_le_of_gt h.1.2 h.2.2,
   fun h => Nat.not_le_of_gt h.1.2 h.2.2,
   fun h => Nat.not_le_of_gt h.1.1 h.2.1⟩

theorem mark_rule_at_next_read {B : Type} {fB : CarrierCounts × B → CarrierCounts → B}
    {mark : B → Bool} {u v w : CarrierCounts} {reads : Nat → Bool}
    {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    {r r' : Nat} (at_r : reads r = true) (past : τ ≤ r)
    (lt : r < r') (quiet : ∀ j, r < j → j < r' → reads j = false) :
    (markCourse fB mark u v w reads ((s₀, b₀), g₀) r').2 =
      pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1 := by
  have E := mark_eq_thinned fB mark u v w reads s₀ g₀ b₀ τ reg
  have past' : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r).1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E r).2.2.symm past
  have rule1 : (markCourse fB mark u v w reads ((s₀, b₀), g₀) (r + 1)).2 =
      pool u w (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1 :=
    (E (r + 1)).2.1.trans ((Thinned.rule_read Thinned.lossStep_accrues at_r past').trans
      (congrArg (pool u w) (E r).1.symm))
  obtain ⟨d, hd⟩ := le_dest (Nat.succ_le_of_lt lt)
  have quiet' : ∀ m, m < d → reads (r + 1 + m) = false := fun m hm =>
    quiet (r + 1 + m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right (r + 1) m))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (r + 1)) (hd ▸ Nat.le_refl r'))
  have kept := rule_kept_span (f := join select fB) (h := markRead mark u v w) (reads := reads)
    ((s₀, b₀), g₀) (r + 1) d quiet'
  exact ((congrArg (fun n => (markCourse fB mark u v w reads ((s₀, b₀), g₀) n).2) hd).trans kept).trans rule1

/-- **One-span transition from `MiddleMinus`:** for any reading schedule `reads`, starting from
`MiddleMinus` at reading step `r ≥ τ`, at the next reading step `r' > r`, the rule in force is
`pool u w s_r` with `g_{r'}.carrier < g_{r'}.other`. If `s_{r'}.carrier ≤ s_{r'}.other`, the course is
permanently turned-locked and admitted from `r' + 1`; if `s_{r'}.other < s_{r'}.carrier`, it enters
`MiddlePlus` at `r'`. -/
theorem mark_middle_minus_span {B : Type} {fB : CarrierCounts × B → CarrierCounts → B}
    {mark : B → Bool} {u v w : CarrierCounts} {reads : Nat → Bool}
    {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier)
    {r r' : Nat} (at_r : reads r = true) (past : τ ≤ r)
    (lt : r < r') (quiet : ∀ j, r < j → j < r' → reads j = false) (at_r' : reads r' = true)
    (mm : MiddleMinus ((markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1,
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).2)) :
    let M := markCourse fB mark u v w reads ((s₀, b₀), g₀)
    ((M r').2 = pool u w (M r).1.1 ∧ (M r').2.carrier < (M r').2.other) ∧
    (((M r').1.1.carrier ≤ (M r').1.1.other →
        ∀ k, Locked (reverse order) disfavours (poolRead u w)
            ((M (r' + 1 + k)).1.1, (M (r' + 1 + k)).2) ∧
          disfavours (M (r' + 1 + k)).2 ∧ admits (M (r' + 1 + k)).1.1 = true) ∧
     ((M r').1.1.other < (M r').1.1.carrier → MiddlePlus ((M r').1.1, (M r').2))) := by
  intro M
  have hRule : (M r').2 = pool u w (M r).1.1 :=
    mark_rule_at_next_read reg at_r past lt quiet
  have hStrict : (M r').2.carrier < (M r').2.other :=
    Eq.subst (motive := fun g : CarrierCounts => g.carrier < g.other) hRule.symm
      ((mirror_strict_disfavours_iff hc ho strict).mpr mm.1)
  refine ⟨⟨hRule, hStrict⟩, fun fewer' => ?_, fun more' => ⟨more', hStrict⟩⟩
  have E := mark_eq_thinned fB mark u v w reads s₀ g₀ b₀ τ reg
  have past' : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r').1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E r').2.2.symm (Nat.le_trans past (Nat.le_of_lt lt))
  have dis_r' : disfavours (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r').2 :=
    Eq.subst (motive := disfavours) (E r').2.1 (Nat.le_of_lt hStrict)
  have fewer_r' : (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r').1.1.carrier ≤
      (Thinned.course Beyond.lossStep u v w τ reads ((s₀, 0), g₀) r').1.1.other :=
    Eq.subst (motive := fun x : CarrierCounts => x.carrier ≤ x.other) (E r').1 fewer'
  have hTurn := (Thinned.turned_iff Thinned.lossStep_accrues hc ho strict at_r' past' dis_r').mpr fewer_r'
  have hDis_r' : disfavours (M r').2 := Nat.le_of_lt hStrict
  have hNext_le : (M (r' + 1)).1.1.carrier ≤ (M (r' + 1)).1.1.other := by
    have hs1 : (M (r' + 1)).1.1 = select (M r').1.1 (M r').2 := by
      have hP := paced_succ (f := join select fB) (h := markRead mark u v w) (reads := reads)
        ((s₀, b₀), g₀) r'
      exact (congrArg (fun q : (CarrierCounts × B) × CarrierCounts => q.1.1) hP).trans
        (congrArg Prod.fst (turn_fst (join select fB) (markRead mark u v w) (reads r') _))
    rw [hs1]
    exact select_keeps_admitted fewer' hDis_r'
  have hAdm := (mark_turned_admits_iff reg hc ho strict at_r' (Nat.le_trans past (Nat.le_of_lt lt))
    fewer').mpr hNext_le
  intro k
  have hk : Locked (reverse order) disfavours (poolRead u w)
      ((M (r' + (1 + k))).1.1, (M (r' + (1 + k))).2) := by
    rw [(E (r' + (1 + k))).1, (E (r' + (1 + k))).2.1]
    exact hTurn k
  have hArith : r' + (1 + k) = r' + 1 + k := (Nat.add_assoc r' 1 k).symm
  have hk' : Locked (reverse order) disfavours (poolRead u w)
      ((M (r' + 1 + k)).1.1, (M (r' + 1 + k)).2) :=
    Eq.subst (motive := fun n => Locked (reverse order) disfavours (poolRead u w)
      ((M n).1.1, (M n).2)) hArith hk
  exact ⟨hk', (hAdm k).1, (hAdm k).2⟩

/-- **One-span transition from `MiddlePlus` (exact dual):** starting from `MiddlePlus` at reading
step `r ≥ τ`, at the next reading step `r' > r`, the rule in force is `pool u w s_r` with
`g_{r'}.other < g_{r'}.carrier`. If `s_{r'}.other ≤ s_{r'}.carrier`, strictness of `g_{r'}` forces
`s_{r'+1}.other < s_{r'+1}.carrier` automatically, locking the course in capture with `admits = false`
from `r' + 1`; if `s_{r'}.carrier < s_{r'}.other`, it flips back into `MiddleMinus` at `r'`. -/
theorem mark_middle_plus_span {B : Type} {fB : CarrierCounts × B → CarrierCounts → B}
    {mark : B → Bool} {u v w : CarrierCounts} {reads : Nat → Bool}
    {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier)
    {r r' : Nat} (at_r : reads r = true) (past : τ ≤ r)
    (lt : r < r') (quiet : ∀ j, r < j → j < r' → reads j = false) (at_r' : reads r' = true)
    (mp : MiddlePlus ((markCourse fB mark u v w reads ((s₀, b₀), g₀) r).1.1,
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) r).2)) :
    let M := markCourse fB mark u v w reads ((s₀, b₀), g₀)
    ((M r').2 = pool u w (M r).1.1 ∧ (M r').2.other < (M r').2.carrier) ∧
    (((M r').1.1.other ≤ (M r').1.1.carrier →
        ∀ k, Locked order favours (poolRead u w)
            ((M (r' + 1 + k)).1.1, (M (r' + 1 + k)).2) ∧
          admits (M (r' + 1 + k)).1.1 = false) ∧
     ((M r').1.1.carrier < (M r').1.1.other → MiddleMinus ((M r').1.1, (M r').2))) := by
  intro M
  have hRule : (M r').2 = pool u w (M r).1.1 :=
    mark_rule_at_next_read reg at_r past lt quiet
  have hStrict : (M r').2.other < (M r').2.carrier :=
    Eq.subst (motive := fun g : CarrierCounts => g.other < g.carrier) hRule.symm
      ((mirror_strict_favours_iff hc ho strict).mpr mp.1)
  refine ⟨⟨hRule, hStrict⟩, fun more' => ?_, fun fewer' => ⟨fewer', hStrict⟩⟩
  have past' : τ ≤ r' := Nat.le_trans past (Nat.le_of_lt lt)
  have fav' : favours (M r').2 := Nat.le_of_lt hStrict
  have hKept := (mark_kept_iff reg hc ho strict at_r' past' fav').mpr more'
  have hStrictNext : (M (r' + 1)).1.1.other < (M (r' + 1)).1.1.carrier := by
    have hs1 : (M (r' + 1)).1.1 = select (M r').1.1 (M r').2 := by
      have hP := paced_succ (f := join select fB) (h := markRead mark u v w) (reads := reads)
        ((s₀, b₀), g₀) r'
      exact (congrArg (fun q : (CarrierCounts × B) × CarrierCounts => q.1.1) hP).trans
        (congrArg Prod.fst (turn_fst (join select fB) (markRead mark u v w) (reads r') _))
    rw [hs1]
    show (M r').1.1.other * (M r').2.other < (M r').1.1.carrier * (M r').2.carrier
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left hStrict (M r').1.1.other_pos)
      (Nat.mul_le_mul_right (M r').2.carrier more')
  have hLockOut := mark_kept_locks_out reg hc ho strict at_r' past' fav' more' hStrictNext
  intro k
  have hArith : r' + (1 + k) = r' + 1 + k := (Nat.add_assoc r' 1 k).symm
  exact ⟨Eq.subst (motive := fun n => Locked order favours (poolRead u w) ((M n).1.1, (M n).2))
      hArith (hKept k),
    Eq.subst (motive := fun n => admits (M n).1.1 = false) hArith (hLockOut k)⟩

theorem nat_even_or_odd : ∀ n : Nat, (∃ m, n = 2 * m) ∨ (∃ m, n = 2 * m + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 => match nat_even_or_odd n with
    | Or.inl ⟨m, h⟩ => Or.inr ⟨m, congrArg (· + 1) h⟩
    | Or.inr ⟨m, h⟩ => Or.inl ⟨m + 1, by rw [h]; rfl⟩

theorem seq_ge_zero {seq : Nat → Nat} (hInc : ∀ n, seq n < seq (n + 1)) :
    ∀ n, seq 0 ≤ seq n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (seq_ge_zero hInc n) (Nat.le_of_lt (hInc n))

theorem nat_le_of_two_mul_le_two_mul_succ {a b : Nat} (h : 2 * a ≤ 2 * b + 1) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inl lt =>
    have h1 : 2 * b + 2 ≤ 2 * a := by
      have h2 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt lt)
      exact Eq.subst (motive := fun n => n ≤ 2 * a) (rfl : 2 * (b + 1) = 2 * b + 2) h2
    absurd (Nat.le_trans h1 h) (Nat.not_le_of_gt (Nat.lt_succ_self (2 * b + 1)))
  | .inr le => le

theorem nat_le_of_two_mul_succ_le_two_mul_succ_succ {a b : Nat} (h : 2 * a + 1 ≤ 2 * b + 2) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inl lt =>
    have h1 : 2 * b + 3 ≤ 2 * a + 1 := by
      have h2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt lt)) 1
      exact Eq.subst (motive := fun n => n ≤ 2 * a + 1)
        (rfl : 2 * (b + 1) + 1 = 2 * b + 3) h2
    absurd (Nat.le_trans h1 h) (Nat.not_le_of_gt (Nat.lt_succ_self (2 * b + 2)))
  | .inr le => le

theorem nat_le_of_two_mul_le_two_mul {a b : Nat} (h : 2 * a ≤ 2 * b) : a ≤ b :=
  nat_le_of_two_mul_le_two_mul_succ (Nat.le_trans h (Nat.le_succ (2 * b)))

/-- **Multi-reading alternation trichotomy:** starting from `MiddleMinus` at the first reading step
`seq 0 ≥ τ` of a reading sequence `seq`, for every `n : Nat` the course has either:
1. absorbed into permanent Turned Lock at some odd reading index `2 * m + 1 ≤ n`, or
2. absorbed into permanent Capture Lock at some even reading index `2 * m + 2 ≤ n`, or
3. strictly alternated between `MiddleMinus` (even `2 * m ≤ n`) and `MiddlePlus` (odd `2 * m + 1 ≤ n`). -/
theorem mark_middle_band_trichotomy {B : Type} {fB : CarrierCounts × B → CarrierCounts → B}
    {mark : B → Bool} {u v w : CarrierCounts} {reads : Nat → Bool}
    {s₀ g₀ : CarrierCounts} {b₀ : B} {τ : Nat}
    (reg : ∀ t, mark (markCourse fB mark u v w reads ((s₀, b₀), g₀) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier)
    (seq : Nat → Nat) (hStart : τ ≤ seq 0) (hInc : ∀ n, seq n < seq (n + 1))
    (hReads : ∀ n, reads (seq n) = true)
    (hQuiet : ∀ n j, seq n < j → j < seq (n + 1) → reads j = false)
    (mm0 : MiddleMinus ((markCourse fB mark u v w reads ((s₀, b₀), g₀) (seq 0)).1.1,
      (markCourse fB mark u v w reads ((s₀, b₀), g₀) (seq 0)).2)) :
    let M := markCourse fB mark u v w reads ((s₀, b₀), g₀)
    ∀ n : Nat,
      (∃ m, 2 * m + 1 ≤ n ∧
          ∀ k, Locked (reverse order) disfavours (poolRead u w)
              ((M (seq (2 * m + 1) + 1 + k)).1.1, (M (seq (2 * m + 1) + 1 + k)).2) ∧
            disfavours (M (seq (2 * m + 1) + 1 + k)).2 ∧
            admits (M (seq (2 * m + 1) + 1 + k)).1.1 = true) ∨
      (∃ m, 2 * m + 2 ≤ n ∧
          ∀ k, Locked order favours (poolRead u w)
              ((M (seq (2 * m + 2) + 1 + k)).1.1, (M (seq (2 * m + 2) + 1 + k)).2) ∧
            admits (M (seq (2 * m + 2) + 1 + k)).1.1 = false) ∨
      ((∀ m, 2 * m ≤ n → MiddleMinus ((M (seq (2 * m))).1.1, (M (seq (2 * m))).2)) ∧
       (∀ m, 2 * m + 1 ≤ n → MiddlePlus ((M (seq (2 * m + 1))).1.1, (M (seq (2 * m + 1))).2))) := by
  intro M n
  induction n with
  | zero =>
    refine Or.inr (Or.inr ⟨fun m hm => ?_, fun m hm => ?_⟩)
    · match m with
      | 0 => exact mm0
      | m + 1 => exact absurd hm (Nat.not_le_of_gt (Nat.zero_lt_succ (2 * m + 1)))
    · exact absurd hm (Nat.not_le_of_gt (Nat.zero_lt_succ (2 * m)))
  | succ n ih =>
    match ih with
    | Or.inl ⟨m, hle, hLock⟩ => exact Or.inl ⟨m, Nat.le_succ_of_le hle, hLock⟩
    | Or.inr (Or.inl ⟨m, hle, hLock⟩) => exact Or.inr (Or.inl ⟨m, Nat.le_succ_of_le hle, hLock⟩)
    | Or.inr (Or.inr ⟨hEven, hOdd⟩) =>
      match nat_even_or_odd n with
      | Or.inl ⟨m, hn⟩ =>
        have hle_n : 2 * m ≤ n := Nat.le_of_eq hn.symm
        have mm : MiddleMinus ((M (seq (2 * m))).1.1, (M (seq (2 * m))).2) := hEven m hle_n
        have hSpan := mark_middle_minus_span reg hc ho strict
          (hReads (2 * m)) (Nat.le_trans hStart (seq_ge_zero hInc (2 * m)))
          (hInc (2 * m)) (hQuiet (2 * m)) (hReads (2 * m + 1)) mm
        match Nat.lt_or_ge (M (seq (2 * m + 1))).1.1.other (M (seq (2 * m + 1))).1.1.carrier with
        | .inl hMore =>
          have mpNext : MiddlePlus ((M (seq (2 * m + 1))).1.1, (M (seq (2 * m + 1))).2) :=
            hSpan.2.2 hMore
          refine Or.inr (Or.inr ⟨fun m' hm' => ?_, fun m' hm' => ?_⟩)
          · have hle' : 2 * m' ≤ 2 * m + 1 := hn ▸ hm'
            exact hEven m' (hn ▸ Nat.mul_le_mul_left 2 (nat_le_of_two_mul_le_two_mul_succ hle'))
          · have hle' : 2 * m' + 1 ≤ 2 * m + 1 := hn ▸ hm'
            have hmle : m' ≤ m := nat_le_of_two_mul_le_two_mul_succ (Nat.le_trans (Nat.le_succ (2 * m')) hle')
            match Nat.eq_or_lt_of_le hmle with
            | .inl heq => exact heq ▸ mpNext
            | .inr hlt =>
              have hle_prev : 2 * m' + 1 ≤ n := by
                rw [hn]
                have h2 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt)
                exact Nat.le_trans (Nat.le_succ _) (Eq.subst (motive := fun k => k ≤ 2 * m)
                  (rfl : 2 * (m' + 1) = 2 * m' + 2) h2)
              exact hOdd m' hle_prev
        | .inr hFewer =>
          exact Or.inl ⟨m, hn ▸ Nat.le_refl (2 * m + 1), hSpan.2.1 hFewer⟩
      | Or.inr ⟨m, hn⟩ =>
        have hle_n : 2 * m + 1 ≤ n := Nat.le_of_eq hn.symm
        have mp : MiddlePlus ((M (seq (2 * m + 1))).1.1, (M (seq (2 * m + 1))).2) := hOdd m hle_n
        have hSpan := mark_middle_plus_span reg hc ho strict
          (hReads (2 * m + 1)) (Nat.le_trans hStart (seq_ge_zero hInc (2 * m + 1)))
          (hInc (2 * m + 1)) (hQuiet (2 * m + 1)) (hReads (2 * m + 2)) mp
        match Nat.lt_or_ge (M (seq (2 * m + 2))).1.1.carrier (M (seq (2 * m + 2))).1.1.other with
        | .inl hFewer =>
          have mmNext : MiddleMinus ((M (seq (2 * m + 2))).1.1, (M (seq (2 * m + 2))).2) :=
            hSpan.2.2 hFewer
          refine Or.inr (Or.inr ⟨fun m' hm' => ?_, fun m' hm' => ?_⟩)
          · have hle' : 2 * m' ≤ 2 * m + 2 := Eq.subst (motive := fun k => 2 * m' ≤ k + 1) hn hm'
            have hmle : m' ≤ m + 1 := nat_le_of_two_mul_le_two_mul
              (Eq.subst (motive := fun k => 2 * m' ≤ k) (rfl : 2 * m + 2 = 2 * (m + 1)) hle')
            match Nat.eq_or_lt_of_le hmle with
            | .inl heq => exact heq ▸ mmNext
            | .inr hlt =>
              have hle_prev : 2 * m' ≤ n := by
                rw [hn]
                exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hlt)) (Nat.le_succ (2 * m))
              exact hEven m' hle_prev
          · have hle' : 2 * m' + 1 ≤ 2 * m + 2 := Eq.subst (motive := fun k => 2 * m' + 1 ≤ k + 1) hn hm'
            have hmle : m' ≤ m := nat_le_of_two_mul_succ_le_two_mul_succ_succ hle'
            exact hOdd m' (Eq.subst (motive := fun k => 2 * m' + 1 ≤ k) hn.symm
              (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmle) 1))
        | .inr hMore =>
          exact Or.inr (Or.inl ⟨m, hn ▸ Nat.le_refl (2 * m + 2), hSpan.2.1 hMore⟩)

/-- **Order monotonicity of one selection step.** -/
theorem select_order_mono {s₁ s₂ g₁ g₂ : CarrierCounts} (hs : order.le s₁ s₂) (hg : order.le g₁ g₂) :
    order.le (select s₁ g₁) (select s₂ g₂) :=
  select_mono hs hg

/-- **Order preservation along the post-registration paced pool.** -/
theorem paced_post_order_mono {u w : CarrierCounts} (hc : w.carrier = u.other)
    (ho : w.other = u.carrier) (strict : u.other < u.carrier) (reads : Nat → Bool)
    {s₁ s₂ g₁ g₂ : CarrierCounts} (hs : order.le s₁ s₂) (hg : order.le g₁ g₂) (k : Nat) :
    order.le (paced select (poolRead u w) reads (s₁, g₁) k).1
        (paced select (poolRead u w) reads (s₂, g₂) k).1 ∧
      order.le (paced select (poolRead u w) reads (s₁, g₁) k).2
        (paced select (poolRead u w) reads (s₂, g₂) k).2 :=
  order_kept (fun _ _ _ _ => select_order_mono) (pool_reads (mirror_le hc ho strict)) hs hg k

/-- **Order preservation across two post-registration `markCourse` runs.** -/
theorem mark_post_order_mono {B₁ B₂ : Type}
    {fB₁ : CarrierCounts × B₁ → CarrierCounts → B₁}
    {fB₂ : CarrierCounts × B₂ → CarrierCounts → B₂}
    {mark₁ : B₁ → Bool} {mark₂ : B₂ → Bool}
    {u v w : CarrierCounts} {reads : Nat → Bool}
    {s₀₁ g₀₁ s₀₂ g₀₂ : CarrierCounts} {b₀₁ : B₁} {b₀₂ : B₂} {τ r₀ : Nat}
    (reg₁ : ∀ t, mark₁ (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) t).1.2 = true ↔ τ ≤ t)
    (reg₂ : ∀ t, mark₂ (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier)
    (past : τ ≤ r₀)
    (hs : order.le (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).1.1
      (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r₀).1.1)
    (hg : order.le (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).2
      (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r₀).2)
    {r' : Nat} (hle : r₀ ≤ r') :
    order.le (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r').1.1
        (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r').1.1 ∧
      order.le (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r').2
        (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r').2 := by
  obtain ⟨k, hk⟩ := le_dest hle
  rw [hk]
  have E₁ := mark_eq_thinned fB₁ mark₁ u v w reads s₀₁ g₀₁ b₀₁ τ reg₁
  have E₂ := mark_eq_thinned fB₂ mark₂ u v w reads s₀₂ g₀₂ b₀₂ τ reg₂
  have past₁ : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀₁, 0), g₀₁) r₀).1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E₁ r₀).2.2.symm past
  have past₂ : τ ≤ (Thinned.course Beyond.lossStep u v w τ reads ((s₀₂, 0), g₀₂) r₀).1.2 :=
    Eq.subst (motive := fun n => τ ≤ n) (E₂ r₀).2.2.symm past
  have P₁ := Thinned.past_course (u := u) (v := v) (w := w) (reads := reads)
    Thinned.lossStep_accrues past₁ k
  have P₂ := Thinned.past_course (u := u) (v := v) (w := w) (reads := reads)
    Thinned.lossStep_accrues past₂ k
  have eq₁ : ((markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) (r₀ + k)).1.1,
        (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) (r₀ + k)).2) =
      paced select (poolRead u w) (fun j => reads (r₀ + j))
        ((markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).1.1,
         (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).2) k := by
    rw [(E₁ (r₀ + k)).1, (E₁ (r₀ + k)).2.1, (E₁ r₀).1, (E₁ r₀).2.1]
    exact P₁
  have eq₂ : ((markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) (r₀ + k)).1.1,
        (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) (r₀ + k)).2) =
      paced select (poolRead u w) (fun j => reads (r₀ + j))
        ((markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r₀).1.1,
         (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r₀).2) k := by
    rw [(E₂ (r₀ + k)).1, (E₂ (r₀ + k)).2.1, (E₂ r₀).1, (E₂ r₀).2.1]
    exact P₂
  have hMono := paced_post_order_mono hc ho strict (fun j => reads (r₀ + j)) hs hg k
  exact ⟨Eq.subst (motive := fun p : CarrierCounts × CarrierCounts =>
      order.le p.1 (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) (r₀ + k)).1.1) eq₁.symm
      (Eq.subst (motive := fun q : CarrierCounts × CarrierCounts =>
        order.le (paced select (poolRead u w) (fun j => reads (r₀ + j))
          ((markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).1.1,
           (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).2) k).1 q.1) eq₂.symm hMono.1),
    Eq.subst (motive := fun p : CarrierCounts × CarrierCounts =>
      order.le p.2 (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) (r₀ + k)).2) eq₁.symm
      (Eq.subst (motive := fun q : CarrierCounts × CarrierCounts =>
        order.le (paced select (poolRead u w) (fun j => reads (r₀ + j))
          ((markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).1.1,
           (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).2) k).2 q.2) eq₂.symm hMono.2)⟩

/-- **Monotone partition across ordered post-registration courses:** where course 1 is not above
course 2 in share and rule at `r₀ ≥ τ`, at every later step `r' ≥ r₀`, turned lock of course 2
implies turned lock of course 1, and capture lock of course 1 implies capture lock of course 2. -/
theorem mark_middle_band_monotone_partition {B₁ B₂ : Type}
    {fB₁ : CarrierCounts × B₁ → CarrierCounts → B₁}
    {fB₂ : CarrierCounts × B₂ → CarrierCounts → B₂}
    {mark₁ : B₁ → Bool} {mark₂ : B₂ → Bool}
    {u v w : CarrierCounts} {reads : Nat → Bool}
    {s₀₁ g₀₁ s₀₂ g₀₂ : CarrierCounts} {b₀₁ : B₁} {b₀₂ : B₂} {τ r₀ : Nat}
    (reg₁ : ∀ t, mark₁ (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) t).1.2 = true ↔ τ ≤ t)
    (reg₂ : ∀ t, mark₂ (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) t).1.2 = true ↔ τ ≤ t)
    (hc : w.carrier = u.other) (ho : w.other = u.carrier) (strict : u.other < u.carrier)
    (past : τ ≤ r₀)
    (hs : order.le (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).1.1
      (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r₀).1.1)
    (hg : order.le (markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁) r₀).2
      (markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂) r₀).2)
    {r' : Nat} (hle : r₀ ≤ r') :
    let M₁ := markCourse fB₁ mark₁ u v w reads ((s₀₁, b₀₁), g₀₁)
    let M₂ := markCourse fB₂ mark₂ u v w reads ((s₀₂, b₀₂), g₀₂)
    (((M₂ r').1.1.carrier ≤ (M₂ r').1.1.other ∧ disfavours (M₂ r').2) →
      ((M₁ r').1.1.carrier ≤ (M₁ r').1.1.other ∧ disfavours (M₁ r').2)) ∧
    (((M₁ r').1.1.other ≤ (M₁ r').1.1.carrier ∧ favours (M₁ r').2) →
      ((M₂ r').1.1.other ≤ (M₂ r').1.1.carrier ∧ favours (M₂ r').2)) := by
  intro M₁ M₂
  obtain ⟨hs', hg'⟩ := mark_post_order_mono reg₁ reg₂ hc ho strict past hs hg hle
  constructor
  · intro ⟨hTurn₂, hDis₂⟩
    have hChain : (M₁ r').1.1.carrier * (M₂ r').1.1.other ≤ (M₁ r').1.1.other * (M₂ r').1.1.other :=
      Nat.le_trans hs'
        (Nat.le_trans (Nat.mul_le_mul_right (M₁ r').1.1.other hTurn₂)
          (Nat.le_of_eq (Nat.mul_comm (M₂ r').1.1.other (M₁ r').1.1.other)))
    exact ⟨Nat.le_of_mul_le_mul_right hChain (M₂ r').1.1.other_pos, lower hg' hDis₂⟩
  · intro ⟨hCap₁, hFav₁⟩
    have hChain : (M₂ r').1.1.other * (M₁ r').1.1.other ≤ (M₂ r').1.1.carrier * (M₁ r').1.1.other :=
      Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left (M₂ r').1.1.other hCap₁)
        (Nat.le_of_eq (Nat.mul_comm (M₂ r').1.1.other (M₁ r').1.1.carrier))) hs'
    exact ⟨Nat.le_of_mul_le_mul_right hChain (M₁ r').1.1.other_pos, upper hg' hFav₁⟩

end MiddleBand

/-! ## Part A.3: the race -/

section Race

variable {S : Type}

/-- What lies beyond the share, stock and learner, steps by the gated learner, the gate set by the share. -/
def raceStep (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (p : CarrierCounts × (Nat × S))
    (_ : CarrierCounts) : Nat × S :=
  gatedStep W L (admits p.1) p.2

/-- **The race**: the share selected by the rule in force, the learner stepping through the gate the
share sets, the rule read through the learner's registration. -/
abbrev raceCourse (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (mark : S → Bool)
    (u v w : CarrierCounts) (reads : Nat → Bool) (c : (CarrierCounts × (Nat × S)) × CarrierCounts)
    (t : Nat) : (CarrierCounts × (Nat × S)) × CarrierCounts :=
  markCourse (raceStep W L) (fun b => mark b.2) u v w reads c t

variable (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (mark : S → Bool) (u v w : CarrierCounts)
  (reads : Nat → Bool)

/-- **The race reads beyond the share**: where `mark` takes both values at a share where the two pools
differ, `markRead` is not a function of the share alone. -/
theorem race_reads_beyond {x : CarrierCounts} {s₁ s₂ : S} {g : CarrierCounts}
    (m₁ : mark s₁ = true) (m₂ : mark s₂ = false) (apart : pool u w x ≠ pool u v x) :
    ¬ Unread (join select (raceStep W L)) (markRead (fun b : Nat × S => mark b.2) u v w) :=
  mark_reads_beyond (raceStep W L) (fun b => mark b.2) u v w (b₁ := (0, s₁)) (b₂ := (0, s₂)) (g := g)
    m₁ m₂ apart

/-- **The stock and the learner run the gated course, the gate read from the share.** -/
theorem race_stock_is_gated (s₀ g₀ : CarrierCounts) (x₀ : Nat) :
    ∀ t, (raceCourse W L mark u v w reads ((s₀, (x₀, L.init)), g₀) t).1.2 =
      gatedOrbit W L (fun k => admits (raceCourse W L mark u v w reads ((s₀, (x₀, L.init)), g₀) k).1.1)
        x₀ t
  | 0 => rfl
  | t + 1 =>
    (mark_beyond_succ (raceStep W L) (fun b => mark b.2) u v w reads _ t).trans
      (congrArg (gatedStep W L _) (race_stock_is_gated s₀ g₀ x₀ t))

/-- **Read from the share alone, nothing the learner registers changes the selection**: the closed
counterpart of the race, the others reading `v` throughout, has the same share and rule at every step
from starts differing only beyond the share (`ClosedCapture.join_alike`). -/
theorem closed_race_registration_irrelevant (s : CarrierCounts) (b b' : Nat × S) (g : CarrierCounts)
    (t : Nat) :
    (paced (join select (raceStep W L)) (joinRead (poolRead u v)) reads ((s, b), g) t).1.1 =
        (paced (join select (raceStep W L)) (joinRead (poolRead u v)) reads ((s, b'), g) t).1.1 ∧
      (paced (join select (raceStep W L)) (joinRead (poolRead u v)) reads ((s, b), g) t).2 =
        (paced (join select (raceStep W L)) (joinRead (poolRead u v)) reads ((s, b'), g) t).2 :=
  join_alike select (raceStep W L) (poolRead u v) reads s b b' g t

end Race

/-- Once `emergentLoop` registers (`ownHat .sustainedContinuation = true`), it remains registered at
every later update. -/
theorem registers_stays (s : LearnerState) (y : Nat) (reg : registers s = true) :
    registers (emergentLoop.update s y) = true := by
  have h : s.ownHat .sustainedContinuation = true := reg
  show (s.ownHat .sustainedContinuation || emergentPulse s y .sustainedContinuation) = true
  rw [h]; rfl

/-- Once `emergentLoop` resolves unregistered (`phase = .resolved` and `registers = false`), every
later update preserves both. -/
theorem resolved_unregistered_stays (s : LearnerState) (y : Nat)
    (res : s.phase = .resolved) (unreg : registers s = false) :
    (emergentLoop.update s y).phase = .resolved ∧ registers (emergentLoop.update s y) = false := by
  have hp : nextPhase s.phase (emergentAct s) y = .resolved := by rw [res]; rfl
  have hpulse : emergentPulse s y .sustainedContinuation = false := by
    dsimp only [emergentPulse]; rw [res]
  have hu : s.ownHat .sustainedContinuation = false := unreg
  refine ⟨hp, ?_⟩
  show (s.ownHat .sustainedContinuation || emergentPulse s y .sustainedContinuation) = false
  rw [hu, hpulse]; rfl

theorem registers_from_of_resolved (W : StrainWorld) (adm : Nat → Bool) (x₀ τ : Nat)
    (pre : ∀ t, t < τ → registers (gatedOrbit W emergentLoop adm x₀ t).2 = false)
    (at_τ : registers (gatedOrbit W emergentLoop adm x₀ τ).2 = true) :
    ∀ t, registers (gatedOrbit W emergentLoop adm x₀ t).2 = true ↔ τ ≤ t := by
  have stay : ∀ k, registers (gatedOrbit W emergentLoop adm x₀ (τ + k)).2 = true := by
    intro k
    induction k with
    | zero => exact at_τ
    | succ k ih => exact registers_stays _ _ ih
  intro t
  constructor
  · intro ht
    match Nat.lt_or_ge t τ with
    | .inl lt => exact absurd ht (fun h => Bool.noConfusion ((pre t lt).symm.trans h))
    | .inr ge => exact ge
  · intro le
    obtain ⟨k, hk⟩ := le_dest le
    rw [hk]
    exact stay k

theorem unregistered_forever_of_resolved (W : StrainWorld) (adm : Nat → Bool) (x₀ τ : Nat)
    (pre : ∀ t, t < τ → registers (gatedOrbit W emergentLoop adm x₀ t).2 = false)
    (res : (gatedOrbit W emergentLoop adm x₀ τ).2.phase = .resolved)
    (unreg : registers (gatedOrbit W emergentLoop adm x₀ τ).2 = false) :
    ∀ t, registers (gatedOrbit W emergentLoop adm x₀ t).2 = false := by
  have stay : ∀ k, (gatedOrbit W emergentLoop adm x₀ (τ + k)).2.phase = .resolved ∧
      registers (gatedOrbit W emergentLoop adm x₀ (τ + k)).2 = false := by
    intro k
    induction k with
    | zero => exact ⟨res, unreg⟩
    | succ k ih => exact resolved_unregistered_stays _ _ ih.1 ih.2
  intro t
  match Nat.lt_or_ge t τ with
  | .inl lt => exact pre t lt
  | .inr ge =>
    obtain ⟨k, hk⟩ := le_dest ge
    rw [hk]
    exact (stay k).2

/-! ## Part A.4: the six witnesses (`W1`–`W6`) -/

/-- Race of `emergentLoop` under `u = hi`, `v = Second.oneToOne`, `w = lo`, starting from `x₀ = 14`,
`s₀ = ⟨1, others, _⟩`, `g₀ = hi`. -/
abbrev emergentRace (W : StrainWorld) (others : Nat) (hpos : 0 < others) (reads : Nat → Bool) :
    Nat → (CarrierCounts × (Nat × LearnerState)) × CarrierCounts :=
  raceCourse W emergentLoop registers hi Second.oneToOne lo reads
    ((⟨1, others, hpos⟩, (14, emergentLoop.init)), hi)

/-- Shifted strain world `wMasked`: identical `xCrit = 6` and `stepStock` to `wEndo`, with plateau
sensory return capped at `x = 10` instead of `12` (so the residual appears one step later, at `t = 2`). -/
def wMasked : StrainWorld where
  xCrit := 6
  stepStock := wEndo.stepStock
  sense x a :=
    match a with
    | .extract => minNat x 10 + 4
    | .safe => minNat x 10 + 1

/-- Periodic three-step reading cadence `false, false, true, ...`, defined by structural recursion. -/
def cadence3 : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | n + 3 => cadence3 n

theorem cadence3_mod (j : Nat) :
    cadence3 (3 * j) = false ∧ cadence3 (3 * j + 1) = false ∧ cadence3 (3 * j + 2) = true := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    have h0 : 3 * (j + 1) = 3 * j + 3 := rfl
    have h1 : 3 * j + 3 + 1 = (3 * j + 1) + 3 := Nat.add_right_comm (3 * j) 3 1
    have h2 : 3 * j + 3 + 2 = (3 * j + 2) + 3 := Nat.add_right_comm (3 * j) 3 2
    rw [h0, h1, h2]
    exact ⟨ih.1, ih.2.1, ih.2.2⟩

/-- `cadence3` aligns with the end of every three-step span `3 * j ≤ t < 3 * (j + 1)`
(`Becoming.PacedStock.ReadAtSpanEnd`). -/
theorem cadence3_readAtSpanEnd : PacedStock.ReadAtSpanEnd (fun j => 3 * j) cadence3 := by
  intro j t hle hlt
  obtain ⟨m, hm⟩ := le_dest hle
  rw [hm]
  match m with
  | 0 =>
    refine ⟨fun h => absurd h (fun e => Bool.noConfusion ((cadence3_mod j).1.symm.trans e)),
      fun h => absurd h (Nat.ne_of_lt (by
        show 3 * j + 0 + 1 < 3 * (j + 1)
        exact Nat.add_lt_add_left (by decide : 0 + 1 < 3) (3 * j)))⟩
  | 1 =>
    refine ⟨fun h => absurd h (fun e => Bool.noConfusion ((cadence3_mod j).2.1.symm.trans e)),
      fun h => absurd h (Nat.ne_of_lt (by
        show 3 * j + 1 + 1 < 3 * (j + 1)
        exact Nat.add_lt_add_left (by decide : 1 + 1 < 3) (3 * j)))⟩
  | 2 => exact ⟨fun _ => rfl, fun _ => (cadence3_mod j).2.2⟩
  | m + 3 =>
    have hlt' : 3 * j + (m + 3) < 3 * j + 3 := hm ▸ hlt
    exact absurd (Naturals.lt_of_add_lt_add_left hlt') (Nat.not_lt_of_ge (Nat.le_add_left 3 m))

theorem hi_lo_hc : lo.carrier = hi.other := rfl
theorem hi_lo_ho : lo.other = hi.carrier := rfl
theorem hi_strict : hi.other < hi.carrier := by decide

theorem emergentRace_eq_closedOrbit_before (W : StrainWorld) (others : Nat) (hpos : 0 < others)
    (reads : Nat → Bool) (T : Nat)
    (admBefore : ∀ k, k < T → admits (emergentRace W others hpos reads k).1.1 = true) :
    (emergentRace W others hpos reads T).1.2 = closedOrbit W emergentLoop 14 T := by
  rw [race_stock_is_gated]
  exact gated_eq_closed W emergentLoop _ 14 T (fun k hk _ => admBefore k hk)

theorem reg4_of_race (W : StrainWorld) (others : Nat) (hpos : 0 < others) (reads : Nat → Bool)
    (h0 : registers (emergentRace W others hpos reads 0).1.2.2 = false)
    (h1 : registers (emergentRace W others hpos reads 1).1.2.2 = false)
    (h2 : registers (emergentRace W others hpos reads 2).1.2.2 = false)
    (h3 : registers (emergentRace W others hpos reads 3).1.2.2 = false)
    (h4 : registers (emergentRace W others hpos reads 4).1.2.2 = true) :
    ∀ t, registers (emergentRace W others hpos reads t).1.2.2 = true ↔ 4 ≤ t := by
  intro t
  rw [race_stock_is_gated]
  apply registers_from_of_resolved W _ 14 4
  · intro k hk
    rw [← race_stock_is_gated]
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | k + 4 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 4 k))
  · rw [← race_stock_is_gated]; exact h4

theorem unreg_of_race (W : StrainWorld) (others : Nat) (hpos : 0 < others) (reads : Nat → Bool)
    (h0 : registers (emergentRace W others hpos reads 0).1.2.2 = false)
    (h1 : registers (emergentRace W others hpos reads 1).1.2.2 = false)
    (h2 : registers (emergentRace W others hpos reads 2).1.2.2 = false)
    (h3 : registers (emergentRace W others hpos reads 3).1.2.2 = false)
    (hres : (emergentRace W others hpos reads 4).1.2.2.phase = .resolved)
    (h4 : registers (emergentRace W others hpos reads 4).1.2.2 = false) :
    ∀ t, registers (emergentRace W others hpos reads t).1.2.2 = false := by
  intro t
  rw [race_stock_is_gated]
  apply unregistered_forever_of_resolved W _ 14 4
  · intro k hk
    rw [← race_stock_is_gated]
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | k + 4 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 4 k))
  · rw [← race_stock_is_gated]; exact hres
  · rw [← race_stock_is_gated]; exact h4

def w1Race := emergentRace wEndo 20 (Nat.zero_lt_succ 19) (fun _ => true)
def w2Race := emergentRace wEndo 12 (Nat.zero_lt_succ 11) (fun _ => true)
def w3Race := emergentRace wEndo 4 (Nat.zero_lt_succ 3) (fun _ => true)
def w4Race := emergentRace wMasked 20 (Nat.zero_lt_succ 19) (fun _ => true)
def w5SlowRace := emergentRace wEndo 64 (Nat.zero_lt_succ 63) cadence3
def w5FastRace := emergentRace wEndo 64 (Nat.zero_lt_succ 63) (fun _ => true)
def w6Race := emergentRace wExo 20 (Nat.zero_lt_succ 19) (fun _ => true)

/-- **Witness W1 (`race_in_time`):** one carrier, twenty others, `wEndo`, reading every step.
The learner registers exactly from `τ = 4`; at `r = 4` and `r + 1 = 5` carriers remain at most
others, so `mark_turned_admits_iff` gives permanent admission and disfavouring from `t = 5`, the stock
trajectory equals `endogenous_emergence_sufficiency`'s `closedOrbit` for all `t`, staying `10 ≥ 6`
from `t = 4` onward. -/
theorem race_in_time :
    (∀ t, registers (w1Race t).1.2.2 = true ↔ 4 ≤ t) ∧
    (∀ k, disfavours (w1Race (5 + k)).2 ∧ admits (w1Race (5 + k)).1.1 = true) ∧
    (∀ t, (w1Race t).1.2 = closedOrbit wEndo emergentLoop 14 t) ∧
    (∀ t, wEndo.xCrit ≤ (w1Race t).1.2.1) ∧
    (∀ t, 4 ≤ t → emergentLoop.act (w1Race t).1.2.2 = .safe ∧ (w1Race t).1.2.1 = 10) := by
  have hReg : ∀ t, registers (w1Race t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 20 _ _ rfl rfl rfl rfl rfl
  have hFewer4 : (w1Race 4).1.1.carrier ≤ (w1Race 4).1.1.other := Nat.le_of_ble_eq_true rfl
  have hFewer5 : (w1Race 5).1.1.carrier ≤ (w1Race 5).1.1.other := Nat.le_of_ble_eq_true rfl
  have hTurn : ∀ k, disfavours (w1Race (5 + k)).2 ∧ admits (w1Race (5 + k)).1.1 = true :=
    (mark_turned_admits_iff (fB := raceStep wEndo emergentLoop) (mark := fun b => registers b.2)
      (u := hi) (v := Second.oneToOne) (w := lo) (reads := fun _ => true) (r := 4)
      hReg hi_lo_hc hi_lo_ho hi_strict rfl (Nat.le_refl 4) hFewer4).mpr hFewer5
  have hAdm : ∀ t, admits (w1Race t).1.1 = true
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 => by rw [Nat.add_comm k 5]; exact (hTurn k).2
  have hOrb : ∀ t, (w1Race t).1.2 = closedOrbit wEndo emergentLoop 14 t := fun t =>
    emergentRace_eq_closedOrbit_before wEndo 20 _ _ t (fun k _ => hAdm k)
  refine ⟨hReg, hTurn, hOrb, fun t => ?_, fun t ht => ?_⟩
  · rw [hOrb t]; exact wEndo_orbit_above_crit t
  · rw [hOrb t]; exact wEndo_orbit_safe_from_4 t ht

/-- **Witness W2 (`race_late_after_registration`):** one carrier, twelve others, `wEndo`, reading every
step. The probe runs and the learner registers from `τ = 4`, yet carriers already outnumber others at
`r = 4`; by `mark_kept_iff` and `mark_kept_locks_out`, the course is locked in capture from `5`, locked
out from `4`, and stock breaches `3 < 6` at `7`. -/
theorem race_late_after_registration :
    (∀ t, registers (w2Race t).1.2.2 = true ↔ 4 ≤ t) ∧
    (∀ k, Locked order favours (poolRead hi lo) ((w2Race (5 + k)).1.1, (w2Race (5 + k)).2)) ∧
    (∀ k, admits (w2Race (4 + k)).1.1 = false) ∧
    (w2Race 7).1.2.1 = 3 ∧
    (w2Race 7).1.2.1 < wEndo.xCrit := by
  have hReg : ∀ t, registers (w2Race t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 12 _ _ rfl rfl rfl rfl rfl
  have hFav4 : favours (w2Race 4).2 := Nat.le_of_ble_eq_true rfl
  have hMore4 : (w2Race 4).1.1.other ≤ (w2Race 4).1.1.carrier := Nat.le_of_ble_eq_true rfl
  have hStrict5 : (w2Race 5).1.1.other < (w2Race 5).1.1.carrier := CoreHelpers.natBlt_true_iff.mp rfl
  have hKept : ∀ k, Locked order favours (poolRead hi lo) ((w2Race (5 + k)).1.1, (w2Race (5 + k)).2) := by
    intro k
    have hk := (mark_kept_iff (fB := raceStep wEndo emergentLoop) (mark := fun b => registers b.2)
      (u := hi) (v := Second.oneToOne) (w := lo) (reads := fun _ => true) (r := 4)
      hReg hi_lo_hc hi_lo_ho hi_strict rfl (Nat.le_refl 4) hFav4).mpr hMore4 k
    have hArith : (4 + (1 + k) : Nat) = 5 + k := (Nat.add_assoc 4 1 k).symm
    exact Eq.subst (motive := fun n => Locked order favours (poolRead hi lo) ((w2Race n).1.1, (w2Race n).2))
      hArith hk
  have hOut : ∀ k, admits (w2Race (4 + k)).1.1 = false
    | 0 => rfl
    | k + 1 => by
      have hk := mark_kept_locks_out hReg hi_lo_hc hi_lo_ho hi_strict rfl (Nat.le_refl 4)
        hFav4 hMore4 hStrict5 k
      have hArith : (4 + (1 + k) : Nat) = 4 + (k + 1) := congrArg (4 + ·) (Nat.add_comm 1 k)
      exact Eq.subst (motive := fun n => admits (w2Race n).1.1 = false) hArith hk
  have hStock7 : (w2Race 7).1.2.1 = 3 := by
    change (emergentRace wEndo 12 (Nat.zero_lt_succ 11) (fun _ => true) 7).1.2.1 = 3
    rw [race_stock_is_gated]
    have h4 : (4 + 3 : Nat) = 7 := rfl
    rw [← h4, lockout_pure_extract wEndo emergentLoop _ 14 4 (fun k hk => by
      obtain ⟨j, hj⟩ := le_dest hk; rw [hj]; exact hOut j) 3]
    rw [← race_stock_is_gated]
    rfl
  exact ⟨hReg, hKept, hOut, hStock7, hStock7 ▸ (by decide : 3 < 6)⟩

/-- **W2 capture-gate `CutAt` deadline (`Kernel.FiniteCounting.CutAt`):**
on `w2Race`, admission `admits (w2Race t).1.1 = true` is antitone with unique `CutAt` deadline `4`.
By `CutAt.turn_in_time_iff`, turning before `4` (`t + δ < 4`) preserves admission, whereas
registration arriving at `τ = 4` (`4 ≤ t + δ`) hits `CutAt.late_turn_fails` (`admits = false`, locked out). -/
theorem race_capture_cutAt :
    Kernel.FiniteCounting.AntitoneNat (fun t => admits (w2Race t).1.1 = true) ∧
    Kernel.FiniteCounting.CutAt (fun t => admits (w2Race t).1.1 = true) 4 ∧
    (∀ t δ, admits (w2Race (t + δ)).1.1 = true ↔ t + δ < 4) ∧
    (∀ t δ, 4 ≤ t + δ → admits (w2Race (t + δ)).1.1 = false) := by
  have hOut := race_late_after_registration.2.2.1
  have hAnti : Kernel.FiniteCounting.AntitoneNat (fun t => admits (w2Race t).1.1 = true) := by
    intro m n hle hn
    match m with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | m' + 4 =>
      obtain ⟨k, hk⟩ := le_dest (Nat.le_trans (Nat.le_add_left 4 m') hle)
      have hFalse : admits (w2Race n).1.1 = false := hk ▸ hOut k
      exact absurd hn (fun h => Bool.noConfusion (hFalse.symm.trans h))
  have hCut : Kernel.FiniteCounting.CutAt (fun t => admits (w2Race t).1.1 = true) 4 :=
    ⟨fun h => Bool.noConfusion ((hOut 0).symm.trans h),
      fun t hlt => match t with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | t' + 4 => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 4 t'))⟩
  refine ⟨hAnti, hCut, hCut.turn_in_time_iff hAnti, fun t δ hLate => ?_⟩
  have hNot : ¬ (admits (w2Race (t + δ)).1.1 = true) := hCut.late_turn_fails hAnti hLate
  match hb : admits (w2Race (t + δ)).1.1 with
  | false => rfl
  | true => exact absurd hb hNot

/-- **Witness W3 (`race_probe_blocked`):** one carrier, four others, `wEndo`, reading every step.
Carriers already outnumber others at step `2`, blocking the `.safe` probe; the learner resolves
unregistered forever; by `mark_never_eq_pre` and `closed_trap_outlives_loss` the course locks under
the closed pool from step `2` and outlives the loss, while stock drops `3 < 6` at step `5`. -/
theorem race_probe_blocked :
    (∀ t, registers (w3Race t).1.2.2 = false) ∧
    (∀ t, (w3Race t).1.1 = (paced select (poolRead hi Second.oneToOne) (fun _ => true) (⟨1, 4, Nat.zero_lt_succ 3⟩, hi) t).1 ∧
      (w3Race t).2 = (paced select (poolRead hi Second.oneToOne) (fun _ => true) (⟨1, 4, Nat.zero_lt_succ 3⟩, hi) t).2) ∧
    (∀ k, Locked order favours (poolRead hi Second.oneToOne) ((w3Race (2 + k)).1.1, (w3Race (2 + k)).2) ∧
      admits (w3Race (2 + k)).1.1 = false) ∧
    (w3Race 5).1.2.1 = 3 ∧
    (w3Race 5).1.2.1 < wEndo.xCrit := by
  have hUnreg : ∀ t, registers (w3Race t).1.2.2 = false :=
    unreg_of_race wEndo 4 _ _ rfl rfl rfl rfl rfl rfl
  have hPre := mark_never_eq_pre (raceStep wEndo emergentLoop) (fun b => registers b.2)
    hi Second.oneToOne lo (fun _ => true) ⟨1, 4, Nat.zero_lt_succ 3⟩ hi (14, emergentLoop.init) hUnreg
  have hReaders : order.le Second.oneToOne hi := show 1 * 1 ≤ 4 * 1 by decide
  have hFu : favours hi := show 1 ≤ 4 by decide
  have hFv : favours Second.oneToOne := show 1 ≤ 1 by decide
  have hLt2 : (w3Race 2).1.1.other < (w3Race 2).1.1.carrier := CoreHelpers.natBlt_true_iff.mp rfl
  have hTrap : ∀ k, Locked order favours (poolRead hi Second.oneToOne) ((w3Race (2 + k)).1.1, (w3Race (2 + k)).2) ∧
      admits (w3Race (2 + k)).1.1 = false := by
    intro k
    have hc := closed_trap_outlives_loss (fB := raceStep wEndo emergentLoop) (mark := fun b => registers b.2)
      (u := hi) (v := Second.oneToOne) (w := lo) (reads := fun _ => true)
      hUnreg hReaders hFu hFv (r := 0) (r' := 1) rfl rfl (by decide) 0 k
    exact ⟨hc.2.1, not_admits_of_le hc.2.2.1 hLt2⟩
  have hStock5 : (w3Race 5).1.2.1 = 3 := by
    change (emergentRace wEndo 4 (Nat.zero_lt_succ 3) (fun _ => true) 5).1.2.1 = 3
    rw [race_stock_is_gated]
    have h2 : (2 + 3 : Nat) = 5 := rfl
    rw [← h2, lockout_pure_extract wEndo emergentLoop _ 14 2 (fun k hk => by
      obtain ⟨j, hj⟩ := le_dest hk; rw [hj]; exact (hTrap j).2) 3]
    rw [← race_stock_is_gated]
    rfl
  exact ⟨hUnreg, hPre, hTrap, hStock5, hStock5 ▸ (by decide : 3 < 6)⟩

/-- **Witness W4 (`race_masked_strain`):** same start (`20` others) and same learner as W1, with
`wMasked` masking the strain one step longer. Registration shifts from `4` to `5`, by which point
the first favouring reading at `r = 7` sees `others < carriers`; `mark_kept_locks_out` locks out all
later steps and stock drops `3 < 6` at `8`. -/
theorem race_masked_strain :
    (∀ t, registers (w4Race t).1.2.2 = true ↔ 5 ≤ t) ∧
    (∀ k, Locked order favours (poolRead hi lo) ((w4Race (8 + k)).1.1, (w4Race (8 + k)).2)) ∧
    (∀ k, admits (w4Race (6 + k)).1.1 = false) ∧
    (w4Race 8).1.2.1 = 3 ∧
    (w4Race 8).1.2.1 < wMasked.xCrit := by
  have hReg : ∀ t, registers (w4Race t).1.2.2 = true ↔ 5 ≤ t := by
    intro t
    change registers (emergentRace wMasked 20 (Nat.zero_lt_succ 19) (fun _ => true) t).1.2.2 = true ↔ 5 ≤ t
    rw [race_stock_is_gated]
    apply registers_from_of_resolved wMasked _ 14 5
    · intro k hk
      rw [← race_stock_is_gated]
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | k + 5 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 5 k))
    · rw [← race_stock_is_gated]; rfl
  have hFav7 : favours (w4Race 7).2 := Nat.le_of_ble_eq_true rfl
  have hMore7 : (w4Race 7).1.1.other ≤ (w4Race 7).1.1.carrier := Nat.le_of_ble_eq_true rfl
  have hStrict8 : (w4Race 8).1.1.other < (w4Race 8).1.1.carrier := CoreHelpers.natBlt_true_iff.mp rfl
  have hKept : ∀ k, Locked order favours (poolRead hi lo) ((w4Race (8 + k)).1.1, (w4Race (8 + k)).2) := by
    intro k
    have hk := (mark_kept_iff (fB := raceStep wMasked emergentLoop) (mark := fun b => registers b.2)
      (u := hi) (v := Second.oneToOne) (w := lo) (reads := fun _ => true) (r := 7)
      hReg hi_lo_hc hi_lo_ho hi_strict rfl (by decide : 5 ≤ 7) hFav7).mpr hMore7 k
    have hArith : (7 + (1 + k) : Nat) = 8 + k := (Nat.add_assoc 7 1 k).symm
    exact Eq.subst (motive := fun n => Locked order favours (poolRead hi lo) ((w4Race n).1.1, (w4Race n).2))
      hArith hk
  have hOut : ∀ k, admits (w4Race (6 + k)).1.1 = false
    | 0 => rfl
    | 1 => rfl
    | k + 2 => by
      have hk := mark_kept_locks_out hReg hi_lo_hc hi_lo_ho hi_strict rfl (by decide : 5 ≤ 7)
        hFav7 hMore7 hStrict8 k
      have hArith : (7 + (1 + k) : Nat) = 6 + (k + 2) :=
        (Nat.add_assoc 7 1 k).symm.trans (Nat.add_comm 8 k |>.trans
          (Nat.add_assoc k 2 6 |>.trans (Nat.add_comm (k + 2) 6)))
      exact Eq.subst (motive := fun n => admits (w4Race n).1.1 = false) hArith hk
  have hStock8 : (w4Race 8).1.2.1 = 3 := by
    change (emergentRace wMasked 20 (Nat.zero_lt_succ 19) (fun _ => true) 8).1.2.1 = 3
    rw [race_stock_is_gated]
    have h6 : (6 + 2 : Nat) = 8 := rfl
    rw [← h6, lockout_pure_extract wMasked emergentLoop _ 14 6 (fun k hk => by
      obtain ⟨j, hj⟩ := le_dest hk; rw [hj]; exact hOut j) 2]
    rw [← race_stock_is_gated]
    rfl
  exact ⟨hReg, hKept, hOut, hStock8, hStock8 ▸ (by decide : 3 < 6)⟩

/-- **Witness W5a (`race_slow_cadence`):** one carrier, sixty-four others, `wEndo`, three-step reading
cadence `cadence3` (`ReadAtSpanEnd (fun j => 3 * j)`). The learner registers from `4`, the next
reading step is `r = 5` where `others < carriers`, so `mark_kept_iff` and `mark_kept_locks_out` lock
it into capture from `6`, locked out from `4`, with stock `3 < 6` at `7`. -/
theorem race_slow_cadence :
    (∀ t, registers (w5SlowRace t).1.2.2 = true ↔ 4 ≤ t) ∧
    (∀ k, Locked order favours (poolRead hi lo) ((w5SlowRace (6 + k)).1.1, (w5SlowRace (6 + k)).2)) ∧
    (∀ k, admits (w5SlowRace (4 + k)).1.1 = false) ∧
    (w5SlowRace 7).1.2.1 = 3 ∧
    (w5SlowRace 7).1.2.1 < wEndo.xCrit := by
  have hReg : ∀ t, registers (w5SlowRace t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 64 _ cadence3 rfl rfl rfl rfl rfl
  have hFav5 : favours (w5SlowRace 5).2 := Nat.le_of_ble_eq_true rfl
  have hMore5 : (w5SlowRace 5).1.1.other ≤ (w5SlowRace 5).1.1.carrier := Nat.le_of_ble_eq_true rfl
  have hStrict6 : (w5SlowRace 6).1.1.other < (w5SlowRace 6).1.1.carrier := CoreHelpers.natBlt_true_iff.mp rfl
  have hKept : ∀ k, Locked order favours (poolRead hi lo) ((w5SlowRace (6 + k)).1.1, (w5SlowRace (6 + k)).2) := by
    intro k
    have hk := (mark_kept_iff (fB := raceStep wEndo emergentLoop) (mark := fun b => registers b.2)
      (u := hi) (v := Second.oneToOne) (w := lo) (reads := cadence3) (r := 5)
      hReg hi_lo_hc hi_lo_ho hi_strict rfl (by decide : 4 ≤ 5) hFav5).mpr hMore5 k
    have hArith : (5 + (1 + k) : Nat) = 6 + k := (Nat.add_assoc 5 1 k).symm
    exact Eq.subst (motive := fun n => Locked order favours (poolRead hi lo) ((w5SlowRace n).1.1, (w5SlowRace n).2))
      hArith hk
  have hOut : ∀ k, admits (w5SlowRace (4 + k)).1.1 = false
    | 0 => rfl
    | 1 => rfl
    | k + 2 => by
      have hk := mark_kept_locks_out hReg hi_lo_hc hi_lo_ho hi_strict rfl (by decide : 4 ≤ 5)
        hFav5 hMore5 hStrict6 k
      have hArith : (5 + (1 + k) : Nat) = 4 + (k + 2) :=
        (Nat.add_assoc 5 1 k).symm.trans ((Nat.add_comm 6 k).trans
          ((Nat.add_assoc k 2 4).trans (Nat.add_comm (k + 2) 4)))
      exact Eq.subst (motive := fun n => admits (w5SlowRace n).1.1 = false) hArith hk
  have hStock7 : (w5SlowRace 7).1.2.1 = 3 := by
    change (emergentRace wEndo 64 (Nat.zero_lt_succ 63) cadence3 7).1.2.1 = 3
    rw [race_stock_is_gated]
    have h4 : (4 + 3 : Nat) = 7 := rfl
    rw [← h4, lockout_pure_extract wEndo emergentLoop _ 14 4 (fun k hk => by
      obtain ⟨j, hj⟩ := le_dest hk; rw [hj]; exact hOut j) 3]
    rw [← race_stock_is_gated]
    rfl
  exact ⟨hReg, hKept, hOut, hStock7, hStock7 ▸ (by decide : 3 < 6)⟩

/-- **Witness W5b (`race_fast_cadence`):** exact same start (`64` others), same learner, same `wEndo`,
reading every step instead of `cadence3`: `mark_turned_admits_iff` gives permanent admission and
disfavouring from `t = 5`, keeping `6 ≤ stock t` forever. Cadence alone separates collapse from
survival. -/
theorem race_fast_cadence :
    (∀ t, registers (w5FastRace t).1.2.2 = true ↔ 4 ≤ t) ∧
    (∀ k, disfavours (w5FastRace (5 + k)).2 ∧ admits (w5FastRace (5 + k)).1.1 = true) ∧
    (∀ t, (w5FastRace t).1.2 = closedOrbit wEndo emergentLoop 14 t) ∧
    (∀ t, wEndo.xCrit ≤ (w5FastRace t).1.2.1) := by
  have hReg : ∀ t, registers (w5FastRace t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 64 _ _ rfl rfl rfl rfl rfl
  have hFewer4 : (w5FastRace 4).1.1.carrier ≤ (w5FastRace 4).1.1.other := Nat.le_of_ble_eq_true rfl
  have hFewer5 : (w5FastRace 5).1.1.carrier ≤ (w5FastRace 5).1.1.other := Nat.le_of_ble_eq_true rfl
  have hTurn : ∀ k, disfavours (w5FastRace (5 + k)).2 ∧ admits (w5FastRace (5 + k)).1.1 = true :=
    (mark_turned_admits_iff (fB := raceStep wEndo emergentLoop) (mark := fun b => registers b.2)
      (u := hi) (v := Second.oneToOne) (w := lo) (reads := fun _ => true) (r := 4)
      hReg hi_lo_hc hi_lo_ho hi_strict rfl (Nat.le_refl 4) hFewer4).mpr hFewer5
  have hAdm : ∀ t, admits (w5FastRace t).1.1 = true
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 => by rw [Nat.add_comm k 5]; exact (hTurn k).2
  have hOrb : ∀ t, (w5FastRace t).1.2 = closedOrbit wEndo emergentLoop 14 t := fun t =>
    emergentRace_eq_closedOrbit_before wEndo 64 _ _ t (fun k _ => hAdm k)
  refine ⟨hReg, hTurn, hOrb, fun t => ?_⟩
  rw [hOrb t]; exact wEndo_orbit_above_crit t

/-- **Witness W6 (`race_exo_no_false_turn`):** negative control in `wExo` from `20` others.
The learner probes, observes continuing decay `9 → 7`, resolves unregistered forever; by
`mark_never_eq_pre`, share and rule follow the closed pool (`poolRead hi Second.oneToOne`), and the
rule in force favours the carriers at every step. -/
theorem race_exo_no_false_turn :
    (∀ t, registers (w6Race t).1.2.2 = false) ∧
    (∀ t, (w6Race t).1.1 = (paced select (poolRead hi Second.oneToOne) (fun _ => true) (⟨1, 20, Nat.zero_lt_succ 19⟩, hi) t).1 ∧
      (w6Race t).2 = (paced select (poolRead hi Second.oneToOne) (fun _ => true) (⟨1, 20, Nat.zero_lt_succ 19⟩, hi) t).2) ∧
    (∀ t, favours (w6Race t).2) := by
  have hUnreg : ∀ t, registers (w6Race t).1.2.2 = false :=
    unreg_of_race wExo 20 _ _ rfl rfl rfl rfl rfl rfl
  have hPre := mark_never_eq_pre (raceStep wExo emergentLoop) (fun b => registers b.2)
    hi Second.oneToOne lo (fun _ => true) ⟨1, 20, Nat.zero_lt_succ 19⟩ hi (14, emergentLoop.init) hUnreg
  have hFavPre : ∀ t, favours
      (paced select (poolRead hi Second.oneToOne) (fun _ => true) (⟨1, 20, Nat.zero_lt_succ 19⟩, hi) t).2 := by
    have region : ∀ (b : Bool) (p : CarrierCounts × CarrierCounts),
        favours p.2 → favours (Pace.turn select (poolRead hi Second.oneToOne) b p).2
      | true, p, _ => pool_favours (show hi.other ≤ hi.carrier from by decide)
          (show Second.oneToOne.other ≤ Second.oneToOne.carrier from by decide) p.1
      | false, _, fav => fav
    exact region_stays region (show hi.other ≤ hi.carrier from by decide)
  refine ⟨hUnreg, hPre, fun t => ?_⟩
  change favours (markCourse (raceStep wExo emergentLoop) (fun b => registers b.2)
    hi Second.oneToOne lo (fun _ => true) ((⟨1, 20, Nat.zero_lt_succ 19⟩, (14, emergentLoop.init)), hi) t).2
  rw [(hPre t).2]
  exact hFavPre t

/-! ## Part A.4b: four separating witnesses in the middle band -/

/-- Periodic two-step reading cadence `false, true, false, true, ...`. -/
def cadence2 : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => cadence2 n

theorem cadence2_mod (j : Nat) : cadence2 (2 * j) = false ∧ cadence2 (2 * j + 1) = true := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have h0 : 2 * (j + 1) = 2 * j + 2 := rfl
    have h1 : 2 * j + 2 + 1 = (2 * j + 1) + 2 := Nat.add_right_comm (2 * j) 2 1
    rw [h0, h1]
    exact ⟨ih.1, ih.2⟩

/-- `cadence2` aligns with the end of every two-step span `2 * j ≤ t < 2 * (j + 1)`
(`Becoming.PacedStock.ReadAtSpanEnd`). -/
theorem cadence2_readAtSpanEnd : PacedStock.ReadAtSpanEnd (fun j => 2 * j) cadence2 := by
  intro j t hle hlt
  obtain ⟨m, hm⟩ := le_dest hle
  rw [hm]
  match m with
  | 0 =>
    refine ⟨fun h => absurd h (fun e => Bool.noConfusion ((cadence2_mod j).1.symm.trans e)),
      fun h => absurd h (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 0 + 1 < 2) (2 * j)))⟩
  | 1 => exact ⟨fun _ => rfl, fun _ => (cadence2_mod j).2⟩
  | m + 2 =>
    have hlt' : 2 * j + (m + 2) < 2 * j + 2 := hm ▸ hlt
    exact absurd (Naturals.lt_of_add_lt_add_left hlt') (Nat.not_lt_of_ge (Nat.le_add_left 2 m))

theorem wEndo_stepStock_safe_ge {x : Nat} (hx : 6 ≤ x) : wEndo.stepStock x .safe = x := by
  obtain ⟨d, hd⟩ := le_dest hx
  rw [hd]
  have hblt : Nat.blt (6 + d) 6 = false :=
    ListTests.false_iff_not.mpr (fun h => Nat.not_le_of_gt (CoreHelpers.natBlt_true_iff.mp h) (Nat.le_add_right 6 d))
  show (if Nat.blt (6 + d) 6 = true then 0 else (6 + d - 1) + endoRenew (6 + d - 1)) = 6 + d
  rw [if_neg (fun h => Bool.noConfusion (hblt.symm.trans h))]
  have hsub : 6 + d - 1 = 5 + d := by
    show 6 + d - 1 = 5 + d
    rw [Nat.add_comm 6 d]
    show d + (5 + 1) - 1 = 5 + d
    rw [← Nat.add_assoc, Naturals.add_sub_cancel, Nat.add_comm]
  rw [hsub]
  have hren : endoRenew (5 + d) = 1 := if_pos (Nat.le_add_right 5 d)
  rw [hren, Nat.add_assoc, Nat.add_comm d 1, ← Nat.add_assoc]

theorem emergentRace_stabilizes_from (others : Nat) (hpos : 0 < others) (reads : Nat → Bool) (T : Nat)
    (hRes : (emergentRace wEndo others hpos reads T).1.2.2.phase = .resolved)
    (hPos : ∀ i, (emergentRace wEndo others hpos reads T).1.2.2.pos i = endoPostPos i)
    (hCrit : wEndo.xCrit ≤ (emergentRace wEndo others hpos reads T).1.2.1)
    (hAdm : ∀ k, admits (emergentRace wEndo others hpos reads (T + k)).1.1 = true) :
    ∀ k, (emergentRace wEndo others hpos reads (T + k)).1.2.1 =
        (emergentRace wEndo others hpos reads T).1.2.1 ∧
      (emergentRace wEndo others hpos reads (T + k)).1.2.2.phase = .resolved ∧
      (∀ i, (emergentRace wEndo others hpos reads (T + k)).1.2.2.pos i = endoPostPos i) ∧
      emergentLoop.act (emergentRace wEndo others hpos reads (T + k)).1.2.2 = .safe
  | 0 => by
    have hWeighedExt : Weighting.weighed emergenceItems
        (emergentRace wEndo others hpos reads T).1.2.2.pos cExt =
        Weighting.weighed emergenceItems endoPostPos cExt :=
      total_congr (fun i => by show cond (cExt i) _ 0 = cond (cExt i) _ 0; rw [hPos i]) emergenceItems
    have hWeighedSafe : Weighting.weighed emergenceItems
        (emergentRace wEndo others hpos reads T).1.2.2.pos cSafe =
        Weighting.weighed emergenceItems endoPostPos cSafe :=
      total_congr (fun i => by show cond (cSafe i) _ 0 = cond (cSafe i) _ 0; rw [hPos i]) emergenceItems
    have hSel : selectByOrder (emergentRace wEndo others hpos reads T).1.2.2.pos = .safe := by
      dsimp only [selectByOrder]; rw [hWeighedExt, hWeighedSafe]; rfl
    have hAct : emergentLoop.act (emergentRace wEndo others hpos reads T).1.2.2 = .safe := by
      show emergentAct (emergentRace wEndo others hpos reads T).1.2.2 = .safe
      dsimp only [emergentAct]; rw [hRes, hSel]
    exact ⟨rfl, hRes, hPos, hAct⟩
  | k + 1 => by
    obtain ⟨hx, hph, hpos', hact⟩ := emergentRace_stabilizes_from others hpos reads T hRes hPos hCrit hAdm k
    have hStepEq : (emergentRace wEndo others hpos reads (T + (k + 1))).1.2 =
        gatedStep wEndo emergentLoop (admits (emergentRace wEndo others hpos reads (T + k)).1.1)
          (emergentRace wEndo others hpos reads (T + k)).1.2 := by
      have hG := race_stock_is_gated wEndo emergentLoop registers hi Second.oneToOne lo reads
        ⟨1, others, hpos⟩ hi 14
      rw [hG (T + (k + 1)), hG (T + k)]
      rfl
    have hxStep : (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.1 =
        (emergentRace wEndo others hpos reads T).1.2.1 := by
      rw [congrArg Prod.fst hStepEq]
      show wEndo.stepStock (emergentRace wEndo others hpos reads (T + k)).1.2.1
          (gate (admits (emergentRace wEndo others hpos reads (T + k)).1.1)
            (emergentLoop.act (emergentRace wEndo others hpos reads (T + k)).1.2.2)) =
        (emergentRace wEndo others hpos reads T).1.2.1
      rw [hAdm k, hact, gate]
      exact (wEndo_stepStock_safe_ge (hx ▸ hCrit)).trans hx
    have hph' : (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.2.phase = .resolved := by
      rw [congrArg Prod.snd hStepEq]
      show nextPhase (emergentRace wEndo others hpos reads (T + k)).1.2.2.phase _ _ = .resolved
      rw [hph]; rfl
    have hpos'' : ∀ i, (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.2.pos i = endoPostPos i := by
      intro i
      rw [congrArg Prod.snd hStepEq]
      show (emergentRace wEndo others hpos reads (T + k)).1.2.2.pos i +
          cond (emergentPulse (emergentRace wEndo others hpos reads (T + k)).1.2.2 _ i) 2 0 = endoPostPos i
      have hpulse : ∀ y, emergentPulse (emergentRace wEndo others hpos reads (T + k)).1.2.2 y i = false :=
        fun y => by cases i <;> dsimp only [emergentPulse] <;> rw [hph]
      rw [hpulse _, hpos' i]; rfl
    have hWeighedExt : Weighting.weighed emergenceItems
        (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.2.pos cExt =
        Weighting.weighed emergenceItems endoPostPos cExt :=
      total_congr (fun i => by show cond (cExt i) _ 0 = cond (cExt i) _ 0; rw [hpos'' i]) emergenceItems
    have hWeighedSafe : Weighting.weighed emergenceItems
        (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.2.pos cSafe =
        Weighting.weighed emergenceItems endoPostPos cSafe :=
      total_congr (fun i => by show cond (cSafe i) _ 0 = cond (cSafe i) _ 0; rw [hpos'' i]) emergenceItems
    have hSel : selectByOrder (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.2.pos = .safe := by
      dsimp only [selectByOrder]; rw [hWeighedExt, hWeighedSafe]; rfl
    have hact' : emergentLoop.act (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.2 = .safe := by
      show emergentAct (emergentRace wEndo others hpos reads (T + (k + 1))).1.2.2 = .safe
      dsimp only [emergentAct]; rw [hph', hSel]
    exact ⟨hxStep, hph', hpos'', hact'⟩

def wMiddleLockRace := emergentRace wEndo 17 (Nat.zero_lt_succ 16) (fun _ => true)
def wMiddleAlt5Race := emergentRace wEndo 18 (Nat.zero_lt_succ 17) (fun _ => true)
def wMiddleAlt3Race := emergentRace wEndo 19 (Nat.zero_lt_succ 18) (fun _ => true)
def wMiddleSpanRecoveryRace := emergentRace wEndo 61 (Nat.zero_lt_succ 60) cadence2

/-- **Middle-band exit to capture lock (`race_middle_exits_to_lock`):** `others = 17`, `wEndo`,
every-step reading. Registers from `4`, enters `MiddleMinus` at `4`, flips to `MiddlePlus` at `5`,
exits into Capture Lock at `6`, and is permanently capture-locked with `admits = false` from `7`,
breaching `stock 8 = 3 < 6` and `stock 9 = 0 < 6`. -/
theorem race_middle_exits_to_lock :
    (∀ t, registers (wMiddleLockRace t).1.2.2 = true ↔ 4 ≤ t) ∧
    MiddleMinus ((wMiddleLockRace 4).1.1, (wMiddleLockRace 4).2) ∧
    MiddlePlus ((wMiddleLockRace 5).1.1, (wMiddleLockRace 5).2) ∧
    ((wMiddleLockRace 6).1.1.other ≤ (wMiddleLockRace 6).1.1.carrier ∧ favours (wMiddleLockRace 6).2) ∧
    (∀ k, Locked order favours (poolRead hi lo) ((wMiddleLockRace (7 + k)).1.1, (wMiddleLockRace (7 + k)).2) ∧
      admits (wMiddleLockRace (7 + k)).1.1 = false) ∧
    (wMiddleLockRace 8).1.2.1 = 3 ∧
    (wMiddleLockRace 9).1.2.1 = 0 ∧
    (wMiddleLockRace 8).1.2.1 < wEndo.xCrit ∧
    (wMiddleLockRace 9).1.2.1 < wEndo.xCrit := by
  have hReg : ∀ t, registers (wMiddleLockRace t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 17 _ _ rfl rfl rfl rfl rfl
  have hMM4 : MiddleMinus ((wMiddleLockRace 4).1.1, (wMiddleLockRace 4).2) :=
    ⟨CoreHelpers.natBlt_true_iff.mp rfl, CoreHelpers.natBlt_true_iff.mp rfl⟩
  have hSpan45 := mark_middle_minus_span hReg hi_lo_hc hi_lo_ho hi_strict
    (r := 4) (r' := 5) rfl (Nat.le_refl 4) (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMM4
  have hMP5 : MiddlePlus ((wMiddleLockRace 5).1.1, (wMiddleLockRace 5).2) :=
    hSpan45.2.2 (CoreHelpers.natBlt_true_iff.mp rfl)
  have hSpan56 := mark_middle_plus_span hReg hi_lo_hc hi_lo_ho hi_strict
    (r := 5) (r' := 6) rfl (by decide : 4 ≤ 5) (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMP5
  have hMore6 : (wMiddleLockRace 6).1.1.other ≤ (wMiddleLockRace 6).1.1.carrier :=
    Nat.le_of_ble_eq_true rfl
  have hCap6 : (wMiddleLockRace 6).1.1.other ≤ (wMiddleLockRace 6).1.1.carrier ∧ favours (wMiddleLockRace 6).2 :=
    ⟨hMore6, Nat.le_of_lt hSpan56.1.2⟩
  have hLock7 := hSpan56.2.1 hMore6
  have hAdmFalse : ∀ k, admits (wMiddleLockRace (5 + k)).1.1 = false
    | 0 => rfl
    | 1 => rfl
    | k + 2 => by
      have hArith : (7 + k : Nat) = 5 + (k + 2) := by
        rw [Nat.add_comm 5 (k + 2), Nat.add_assoc k 2 5, Nat.add_comm 2 5, ← Nat.add_assoc, Nat.add_comm k 7]
      exact Eq.subst (motive := fun n => admits (wMiddleLockRace n).1.1 = false) hArith (hLock7 k).2
  have hStock8 : (wMiddleLockRace 8).1.2.1 = 3 := by
    change (emergentRace wEndo 17 (Nat.zero_lt_succ 16) (fun _ => true) 8).1.2.1 = 3
    rw [race_stock_is_gated]
    have h5 : (5 + 3 : Nat) = 8 := rfl
    rw [← h5, lockout_pure_extract wEndo emergentLoop _ 14 5 (fun k hk => by
      obtain ⟨j, hj⟩ := le_dest hk; rw [hj]; exact hAdmFalse j) 3]
    rw [← race_stock_is_gated]
    rfl
  have hStock9 : (wMiddleLockRace 9).1.2.1 = 0 := by
    change (emergentRace wEndo 17 (Nat.zero_lt_succ 16) (fun _ => true) 9).1.2.1 = 0
    rw [race_stock_is_gated]
    have h5 : (5 + 4 : Nat) = 9 := rfl
    rw [← h5, lockout_pure_extract wEndo emergentLoop _ 14 5 (fun k hk => by
      obtain ⟨j, hj⟩ := le_dest hk; rw [hj]; exact hAdmFalse j) 4]
    rw [← race_stock_is_gated]
    rfl
  exact ⟨hReg, hMM4, hMP5, hCap6, hLock7, hStock8, hStock9,
    hStock8 ▸ (by decide : 3 < 6), hStock9 ▸ (by decide : 0 < 6)⟩

/-- **Five-step alternation turning and surviving (`race_middle_alternates_and_turns`):** `others = 18`,
`wEndo`, every-step reading. Registers from `4`, alternates `4: MiddleMinus`, `5: MiddlePlus`,
`6: MiddleMinus`, `7: MiddlePlus`, `8: MiddleMinus`, turns permanently from `9` (and `Locked` from `10`),
losing reserve across temporary lockouts (`admits 5 = false`, `admits 7 = false`, `stock 4 = 10`,
`stock 8 = 6`), yet stays at `stock = 6 ≥ wEndo.xCrit` forever. -/
theorem race_middle_alternates_and_turns :
    (∀ t, registers (wMiddleAlt5Race t).1.2.2 = true ↔ 4 ≤ t) ∧
    MiddleMinus ((wMiddleAlt5Race 4).1.1, (wMiddleAlt5Race 4).2) ∧
    MiddlePlus ((wMiddleAlt5Race 5).1.1, (wMiddleAlt5Race 5).2) ∧
    MiddleMinus ((wMiddleAlt5Race 6).1.1, (wMiddleAlt5Race 6).2) ∧
    MiddlePlus ((wMiddleAlt5Race 7).1.1, (wMiddleAlt5Race 7).2) ∧
    MiddleMinus ((wMiddleAlt5Race 8).1.1, (wMiddleAlt5Race 8).2) ∧
    (∀ k, disfavours (wMiddleAlt5Race (9 + k)).2 ∧ admits (wMiddleAlt5Race (9 + k)).1.1 = true) ∧
    (∀ k, Locked (reverse order) disfavours (poolRead hi lo)
      ((wMiddleAlt5Race (10 + k)).1.1, (wMiddleAlt5Race (10 + k)).2)) ∧
    admits (wMiddleAlt5Race 5).1.1 = false ∧
    admits (wMiddleAlt5Race 7).1.1 = false ∧
    (wMiddleAlt5Race 4).1.2.1 = 10 ∧
    (wMiddleAlt5Race 8).1.2.1 = 6 ∧
    (∀ t, wEndo.xCrit ≤ (wMiddleAlt5Race t).1.2.1) ∧
    (∀ t, 8 ≤ t → (wMiddleAlt5Race t).1.2.1 = 6) := by
  have hReg : ∀ t, registers (wMiddleAlt5Race t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 18 _ _ rfl rfl rfl rfl rfl
  have hMM4 : MiddleMinus ((wMiddleAlt5Race 4).1.1, (wMiddleAlt5Race 4).2) :=
    ⟨CoreHelpers.natBlt_true_iff.mp rfl, CoreHelpers.natBlt_true_iff.mp rfl⟩
  have hMP5 : MiddlePlus ((wMiddleAlt5Race 5).1.1, (wMiddleAlt5Race 5).2) :=
    (mark_middle_minus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 4) (r' := 5) rfl (Nat.le_refl 4)
      (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMM4).2.2
      (CoreHelpers.natBlt_true_iff.mp rfl)
  have hMM6 : MiddleMinus ((wMiddleAlt5Race 6).1.1, (wMiddleAlt5Race 6).2) :=
    (mark_middle_plus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 5) (r' := 6) rfl (by decide : 4 ≤ 5)
      (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMP5).2.2
      (CoreHelpers.natBlt_true_iff.mp rfl)
  have hMP7 : MiddlePlus ((wMiddleAlt5Race 7).1.1, (wMiddleAlt5Race 7).2) :=
    (mark_middle_minus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 6) (r' := 7) rfl (by decide : 4 ≤ 6)
      (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMM6).2.2
      (CoreHelpers.natBlt_true_iff.mp rfl)
  have hMM8 : MiddleMinus ((wMiddleAlt5Race 8).1.1, (wMiddleAlt5Race 8).2) :=
    (mark_middle_plus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 7) (r' := 8) rfl (by decide : 4 ≤ 7)
      (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMP7).2.2
      (CoreHelpers.natBlt_true_iff.mp rfl)
  have hSpan89 := mark_middle_minus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 8) (r' := 9) rfl (by decide : 4 ≤ 8)
    (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMM8
  have hFewer8 : (wMiddleAlt5Race 8).1.1.carrier ≤ (wMiddleAlt5Race 8).1.1.other := Nat.le_of_lt hMM8.1
  have hFewer9 : (wMiddleAlt5Race 9).1.1.carrier ≤ (wMiddleAlt5Race 9).1.1.other := Nat.le_of_ble_eq_true rfl
  have hTurn9 := (mark_turned_admits_iff hReg hi_lo_hc hi_lo_ho hi_strict (r := 8) rfl
    (by decide : 4 ≤ 8) hFewer8).mpr hFewer9
  have hLock10 : ∀ k, Locked (reverse order) disfavours (poolRead hi lo)
      ((wMiddleAlt5Race (10 + k)).1.1, (wMiddleAlt5Race (10 + k)).2) :=
    fun k => (hSpan89.2.1 hFewer9 k).1
  have hAdm5 : admits (wMiddleAlt5Race 5).1.1 = false := by
    show Nat.ble (wMiddleAlt5Race 5).1.1.carrier (wMiddleAlt5Race 5).1.1.other = false
    exact ListTests.false_iff_not.mpr (fun h => Nat.not_le_of_gt hMP5.1 (Nat.le_of_ble_eq_true h))
  have hAdm7 : admits (wMiddleAlt5Race 7).1.1 = false := by
    show Nat.ble (wMiddleAlt5Race 7).1.1.carrier (wMiddleAlt5Race 7).1.1.other = false
    exact ListTests.false_iff_not.mpr (fun h => Nat.not_le_of_gt hMP7.1 (Nat.le_of_ble_eq_true h))
  have hAdm8 : admits (wMiddleAlt5Race 8).1.1 = true := Nat.ble_eq_true_of_le hFewer8
  have hAdm8Plus : ∀ k, admits (wMiddleAlt5Race (8 + k)).1.1 = true
    | 0 => hAdm8
    | k + 1 => by
      have hArith : 8 + (k + 1) = 9 + k := by
        rw [← Nat.add_assoc, Nat.add_comm 8 k, Nat.add_assoc k 8 1, Nat.add_comm k 9]
      rw [hArith]; exact (hTurn9 k).2
  have hStab := emergentRace_stabilizes_from 18 (Nat.zero_lt_succ 17) (fun _ => true) 8
    rfl (fun i => by cases i <;> rfl) (by decide : 6 ≤ 6) hAdm8Plus
  have hGe8 : ∀ t, 8 ≤ t → (wMiddleAlt5Race t).1.2.1 = 6 := by
    intro t ht
    obtain ⟨k, hk⟩ := le_dest ht
    rw [hk]
    change (emergentRace wEndo 18 (Nat.zero_lt_succ 17) (fun _ => true) (8 + k)).1.2.1 = 6
    rw [(hStab k).1]
    rfl
  have hCritAll : ∀ t, wEndo.xCrit ≤ (wMiddleAlt5Race t).1.2.1 := by
    intro t
    match Nat.lt_or_ge t 8 with
    | .inl hlt =>
      match t with
      | 0 => exact by decide
      | 1 => exact by decide
      | 2 => exact by decide
      | 3 => exact by decide
      | 4 => exact by decide
      | 5 => exact by decide
      | 6 => exact by decide
      | 7 => exact by decide
      | t + 8 => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 8 t))
    | .inr hge => rw [hGe8 t hge]; exact Nat.le_refl 6
  exact ⟨hReg, hMM4, hMP5, hMM6, hMP7, hMM8, hTurn9, hLock10, hAdm5, hAdm7, rfl, rfl, hCritAll, hGe8⟩

/-- **Three-step oscillation turning and surviving (`race_middle_short_oscillation_turns`):**
`others = 19`, `wEndo`, every-step reading. Registers from `4`, oscillates `4: MiddleMinus`,
`5: MiddlePlus`, `6: MiddleMinus`, turns permanently from `7` (and `Locked` from `8`), surviving
forever with `8 ≤ stock`. -/
theorem race_middle_short_oscillation_turns :
    (∀ t, registers (wMiddleAlt3Race t).1.2.2 = true ↔ 4 ≤ t) ∧
    MiddleMinus ((wMiddleAlt3Race 4).1.1, (wMiddleAlt3Race 4).2) ∧
    MiddlePlus ((wMiddleAlt3Race 5).1.1, (wMiddleAlt3Race 5).2) ∧
    MiddleMinus ((wMiddleAlt3Race 6).1.1, (wMiddleAlt3Race 6).2) ∧
    (∀ k, disfavours (wMiddleAlt3Race (7 + k)).2 ∧ admits (wMiddleAlt3Race (7 + k)).1.1 = true) ∧
    (∀ k, Locked (reverse order) disfavours (poolRead hi lo)
      ((wMiddleAlt3Race (8 + k)).1.1, (wMiddleAlt3Race (8 + k)).2)) ∧
    (∀ t, 8 ≤ (wMiddleAlt3Race t).1.2.1) ∧
    (∀ t, wEndo.xCrit ≤ (wMiddleAlt3Race t).1.2.1) := by
  have hReg : ∀ t, registers (wMiddleAlt3Race t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 19 _ _ rfl rfl rfl rfl rfl
  have hMM4 : MiddleMinus ((wMiddleAlt3Race 4).1.1, (wMiddleAlt3Race 4).2) :=
    ⟨CoreHelpers.natBlt_true_iff.mp rfl, CoreHelpers.natBlt_true_iff.mp rfl⟩
  have hMP5 : MiddlePlus ((wMiddleAlt3Race 5).1.1, (wMiddleAlt3Race 5).2) :=
    (mark_middle_minus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 4) (r' := 5) rfl (Nat.le_refl 4)
      (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMM4).2.2
      (CoreHelpers.natBlt_true_iff.mp rfl)
  have hMM6 : MiddleMinus ((wMiddleAlt3Race 6).1.1, (wMiddleAlt3Race 6).2) :=
    (mark_middle_plus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 5) (r' := 6) rfl (by decide : 4 ≤ 5)
      (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMP5).2.2
      (CoreHelpers.natBlt_true_iff.mp rfl)
  have hSpan67 := mark_middle_minus_span hReg hi_lo_hc hi_lo_ho hi_strict (r := 6) (r' := 7) rfl (by decide : 4 ≤ 6)
    (by decide) (fun _ h1 h2 => absurd h1 (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2))) rfl hMM6
  have hFewer6 : (wMiddleAlt3Race 6).1.1.carrier ≤ (wMiddleAlt3Race 6).1.1.other := Nat.le_of_lt hMM6.1
  have hFewer7 : (wMiddleAlt3Race 7).1.1.carrier ≤ (wMiddleAlt3Race 7).1.1.other := Nat.le_of_ble_eq_true rfl
  have hTurn7 := (mark_turned_admits_iff hReg hi_lo_hc hi_lo_ho hi_strict (r := 6) rfl
    (by decide : 4 ≤ 6) hFewer6).mpr hFewer7
  have hLock8 : ∀ k, Locked (reverse order) disfavours (poolRead hi lo)
      ((wMiddleAlt3Race (8 + k)).1.1, (wMiddleAlt3Race (8 + k)).2) :=
    fun k => (hSpan67.2.1 hFewer7 k).1
  have hAdm6Plus : ∀ k, admits (wMiddleAlt3Race (6 + k)).1.1 = true
    | 0 => Nat.ble_eq_true_of_le hFewer6
    | k + 1 => by
      have hArith : 6 + (k + 1) = 7 + k := by
        rw [← Nat.add_assoc, Nat.add_comm 6 k, Nat.add_assoc k 6 1, Nat.add_comm k 7]
      rw [hArith]; exact (hTurn7 k).2
  have hStab := emergentRace_stabilizes_from 19 (Nat.zero_lt_succ 18) (fun _ => true) 6
    rfl (fun i => by cases i <;> rfl) (by decide : 6 ≤ 8) hAdm6Plus
  have hAll8 : ∀ t, 8 ≤ (wMiddleAlt3Race t).1.2.1 := by
    intro t
    match Nat.lt_or_ge t 6 with
    | .inl hlt =>
      match t with
      | 0 => exact by decide
      | 1 => exact by decide
      | 2 => exact by decide
      | 3 => exact by decide
      | 4 => exact by decide
      | 5 => exact by decide
      | t + 6 => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 6 t))
    | .inr hge =>
      obtain ⟨k, hk⟩ := le_dest hge
      rw [hk]
      change 8 ≤ (emergentRace wEndo 19 (Nat.zero_lt_succ 18) (fun _ => true) (6 + k)).1.2.1
      rw [(hStab k).1]
      exact Nat.le_refl 8
  exact ⟨hReg, hMM4, hMP5, hMM6, hTurn7, hLock8, hAll8, fun t => Nat.le_trans (by decide : 6 ≤ 8) (hAll8 t)⟩

/-- **Multi-step span recovery (`race_middle_span_recovery_turns`):** `others = 61`, `wEndo`,
cadence `cadence2`. Registers from `4`, enters `MiddleMinus` at reading step `r = 5`, overshoots at
quiet step `6` (`admits 6 = false`, strictly outside `mark_turned_admits_iff` at `r = 5`), yet
recovers within the quiet span (`c_7 ≤ o_7` at `r' = 7`) and locks turned with `admits = true` from `8`,
surviving forever with `8 ≤ stock` (`≥ wEndo.xCrit = 6`). -/
theorem race_middle_span_recovery_turns :
    (∀ t, registers (wMiddleSpanRecoveryRace t).1.2.2 = true ↔ 4 ≤ t) ∧
    MiddleMinus ((wMiddleSpanRecoveryRace 5).1.1, (wMiddleSpanRecoveryRace 5).2) ∧
    admits (wMiddleSpanRecoveryRace 6).1.1 = false ∧
    (wMiddleSpanRecoveryRace 7).1.1.carrier ≤ (wMiddleSpanRecoveryRace 7).1.1.other ∧
    (∀ k, Locked (reverse order) disfavours (poolRead hi lo)
        ((wMiddleSpanRecoveryRace (8 + k)).1.1, (wMiddleSpanRecoveryRace (8 + k)).2) ∧
      disfavours (wMiddleSpanRecoveryRace (8 + k)).2 ∧
      admits (wMiddleSpanRecoveryRace (8 + k)).1.1 = true) ∧
    (∀ t, 8 ≤ (wMiddleSpanRecoveryRace t).1.2.1) ∧
    (∀ t, wEndo.xCrit ≤ (wMiddleSpanRecoveryRace t).1.2.1) := by
  have hReg : ∀ t, registers (wMiddleSpanRecoveryRace t).1.2.2 = true ↔ 4 ≤ t :=
    reg4_of_race wEndo 61 _ cadence2 rfl rfl rfl rfl rfl
  have hMM5 : MiddleMinus ((wMiddleSpanRecoveryRace 5).1.1, (wMiddleSpanRecoveryRace 5).2) :=
    ⟨CoreHelpers.natBlt_true_iff.mp rfl, CoreHelpers.natBlt_true_iff.mp rfl⟩
  have hQuiet57 : ∀ j, 5 < j → j < 7 → cadence2 j = false := by
    intro j hj1 hj2
    have h6 : j = 6 := Nat.le_antisymm (Nat.le_of_lt_succ hj2) (Nat.succ_le_of_lt hj1)
    rw [h6]; rfl
  have hSpan57 := mark_middle_minus_span hReg hi_lo_hc hi_lo_ho hi_strict
    (r := 5) (r' := 7) rfl (by decide : 4 ≤ 5) (by decide) hQuiet57 rfl hMM5
  have hOut6 : admits (wMiddleSpanRecoveryRace 6).1.1 = false := rfl
  have hFewer7 : (wMiddleSpanRecoveryRace 7).1.1.carrier ≤ (wMiddleSpanRecoveryRace 7).1.1.other :=
    Nat.le_of_ble_eq_true rfl
  have hLock8 := hSpan57.2.1 hFewer7
  have hAdm7Plus : ∀ k, admits (wMiddleSpanRecoveryRace (7 + k)).1.1 = true
    | 0 => Nat.ble_eq_true_of_le hFewer7
    | k + 1 => by
      have hArith : 7 + (k + 1) = 8 + k := by
        rw [← Nat.add_assoc, Nat.add_comm 7 k, Nat.add_assoc k 7 1, Nat.add_comm k 8]
      rw [hArith]; exact (hLock8 k).2.2
  have hStab := emergentRace_stabilizes_from 61 (Nat.zero_lt_succ 60) cadence2 7
    rfl (fun i => by cases i <;> rfl) (by decide : 6 ≤ 8) hAdm7Plus
  have hAll8 : ∀ t, 8 ≤ (wMiddleSpanRecoveryRace t).1.2.1 := by
    intro t
    match Nat.lt_or_ge t 7 with
    | .inl hlt =>
      match t with
      | 0 => exact by decide
      | 1 => exact by decide
      | 2 => exact by decide
      | 3 => exact by decide
      | 4 => exact by decide
      | 5 => exact by decide
      | 6 => exact by decide
      | t + 7 => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 7 t))
    | .inr hge =>
      obtain ⟨k, hk⟩ := le_dest hge
      rw [hk]
      change 8 ≤ (emergentRace wEndo 61 (Nat.zero_lt_succ 60) cadence2 (7 + k)).1.2.1
      rw [(hStab k).1]
      exact Nat.le_refl 8
  exact ⟨hReg, hMM5, hOut6, hFewer7, hLock8, hAll8, fun t => Nat.le_trans (by decide : 6 ≤ 8) (hAll8 t)⟩

/-! ## Part B: split evidence across two agents -/

/-- One-bit mask (`false` keeps `b`, `true` flips `b`). -/
def mask : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem mask_involutive (a b : Bool) : mask a (mask a b) = b := by
  cases a <;> cases b <;> rfl

theorem mask_comm (a b : Bool) : mask a b = mask b a := by
  cases a <;> cases b <;> rfl

theorem mask_assoc (a b c : Bool) : mask (mask a b) c = mask a (mask b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mask_cancel_left (a b : Bool) : mask a (mask a b) = b := mask_involutive a b

/-- Agent A's stream: the private tag `θ`. -/
def viewA (θ : Nat → Bool) : Nat → Bool := θ

/-- Agent B's stream: the private tag masked by the world's depletion signal `d`. -/
def viewB (d θ : Nat → Bool) : Nat → Bool := fun t => mask (θ t) (d t)

/-- Tag permutation sending `θ` to `θ ⊕ d`. -/
def retag (d θ : Nat → Bool) : Nat → Bool := fun t => mask (θ t) (d t)

/-- Open witness exchange: one bit from each agent, combined by `mask`. -/
def exchange (a b : Bool) : Bool := mask a b

/-- Feeding an external observation stream into a Moore loop (`Frame.obsStreamState`). -/
def feed {S Obs Act : Type} (L : UnguidedLoop S Obs Act) (obs : Nat → Obs) : Nat → S :=
  obsStreamState L.init L.update obs

/-- Feeding a finite prefix list of observations from starting state `s`. -/
def feedList {S Obs Act : Type} (L : UnguidedLoop S Obs Act) : S → List Obs → S
  | s, [] => s
  | s, o :: os => feedList L (L.update s o) os

/-- Finite prefix of length `T` of a stream `obs`. -/
def streamPrefix {Obs : Type} (obs : Nat → Obs) : Nat → List Obs
  | 0 => []
  | T + 1 => obs 0 :: streamPrefix (fun t => obs (t + 1)) T

theorem feedList_snoc {S Obs Act : Type} (L : UnguidedLoop S Obs Act) :
    ∀ (os : List Obs) (o : Obs) (s : S),
      feedList L s (os ++ [o]) = L.update (feedList L s os) o
  | [], _, _ => rfl
  | _ :: os, o, s => feedList_snoc L os o (L.update s _)

theorem streamPrefix_succ {Obs : Type} (obs : Nat → Obs) :
    ∀ T, streamPrefix obs (T + 1) = streamPrefix obs T ++ [obs T]
  | 0 => rfl
  | T + 1 => congrArg (obs 0 :: ·) (streamPrefix_succ (fun t => obs (t + 1)) T)

theorem feedList_prefix {S Obs Act : Type} (L : UnguidedLoop S Obs Act) (obs : Nat → Obs) :
    ∀ T, feedList L L.init (streamPrefix obs T) = feed L obs T
  | 0 => rfl
  | T + 1 => by
    rw [streamPrefix_succ, feedList_snoc, feedList_prefix L obs T]
    rfl

/-- Applying the mask of `d` across a finite list of tag bits. -/
def viewBList (d : Nat → Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => mask b (d 0) :: viewBList (fun t => d (t + 1)) bs

theorem viewBList_prefix (d θ : Nat → Bool) :
    ∀ T, viewBList d (streamPrefix θ T) = streamPrefix (viewB d θ) T
  | 0 => rfl
  | T + 1 => congrArg (mask (θ 0) (d 0) :: ·) (viewBList_prefix (fun t => d (t + 1)) (fun t => θ (t + 1)) T)

/-- Exact count over all `2^T` binary tag prefixes of length `T` (position 0 first), by structural
recursion. -/
def countTags : Nat → (List Bool → Bool) → Nat
  | 0, F => cond (F []) 1 0
  | T + 1, F => countTags T (fun θ => F (false :: θ)) + countTags T (fun θ => F (true :: θ))

/-- **B1 (`feed_lockstep`):** streams agreeing before `T` induce equal states at `T`
(`Frame.obs_prefix_lockstep`). -/
theorem feed_lockstep {S Obs Act : Type} (L : UnguidedLoop S Obs Act) (obs₁ obs₂ : Nat → Obs) :
    ∀ T, (∀ k, k < T → obs₁ k = obs₂ k) → feed L obs₁ T = feed L obs₂ T :=
  obs_prefix_lockstep L.init L.update obs₁ obs₂

/-- **B2a (`retag_symmetry`):** `retag d` is an involution (`retag d (retag d θ) t = θ t`), and
`viewB dD θ t = viewB dS (fun k => mask (retag dD θ k) (dS k)) t`. -/
theorem retag_symmetry (dD dS θ : Nat → Bool) (t : Nat) :
    retag dD (retag dD θ) t = θ t ∧
    viewB dD θ t = viewB dS (fun k => mask (retag dD θ k) (dS k)) t := by
  refine ⟨mask_involutive (dD t) (θ t) |> fun _ => ?_, ?_⟩
  · show mask (mask (θ t) (dD t)) (dD t) = θ t
    rw [mask_assoc, mask_comm (dD t) (dD t)]; cases dD t <;> cases θ t <;> rfl
  · show mask (θ t) (dD t) = mask (mask (mask (θ t) (dD t)) (dS t)) (dS t)
    cases θ t <;> cases dD t <;> cases dS t <;> rfl

/-- **B2b (`split_two_of_two`):** retagging swaps which agent sees `θ` and which sees `θ ⊕ d`; each
share alone is one masked bit. -/
theorem split_two_of_two (d θ : Nat → Bool) (t : Nat) :
    viewB d θ t = viewA (retag d θ) t ∧ viewA θ t = viewB d (retag d θ) t := by
  refine ⟨rfl, ?_⟩
  show θ t = mask (mask (θ t) (d t)) (d t)
  cases θ t <;> cases d t <;> rfl

/-- **B2' (`count_view_invariant`):** over all `2^T` binary tag prefixes, `viewBList d` leaves every
predicate's true count unchanged. -/
theorem count_view_invariant :
    ∀ (T : Nat) (F : List Bool → Bool) (d : Nat → Bool),
      countTags T (fun θ => F (viewBList d θ)) = countTags T F
  | 0, _, _ => rfl
  | T + 1, F, d => by
    show countTags T (fun θ => F (mask false (d 0) :: viewBList (fun t => d (t + 1)) θ)) +
        countTags T (fun θ => F (mask true (d 0) :: viewBList (fun t => d (t + 1)) θ)) =
      countTags T (fun θ => F (false :: θ)) + countTags T (fun θ => F (true :: θ))
    have ihF := count_view_invariant T (fun θ => F (false :: θ)) (fun t => d (t + 1))
    have ihT := count_view_invariant T (fun θ => F (true :: θ)) (fun t => d (t + 1))
    cases hd : d 0 with
    | false =>
      show countTags T (fun θ => F (false :: viewBList (fun t => d (t + 1)) θ)) +
          countTags T (fun θ => F (true :: viewBList (fun t => d (t + 1)) θ)) =
        countTags T (fun θ => F (false :: θ)) + countTags T (fun θ => F (true :: θ))
      rw [ihF, ihT]
    | true =>
      show countTags T (fun θ => F (true :: viewBList (fun t => d (t + 1)) θ)) +
          countTags T (fun θ => F (false :: viewBList (fun t => d (t + 1)) θ)) =
        countTags T (fun θ => F (false :: θ)) + countTags T (fun θ => F (true :: θ))
      rw [ihT, ihF, Nat.add_comm]

/-- **B3a (`split_marginal_count_eq`):** exact zero local marginal lift for every Moore agent `L_B` and
every horizon `T` over all `2^T` binary tag prefixes (`TP count = FP count`). -/
theorem split_marginal_count_eq {S : Type} (L : UnguidedLoop S Bool EmergenceAct) (s : S)
    (alarm : S → Bool) (dD dS : Nat → Bool) (T : Nat) :
    countTags T (fun θ => alarm (feedList L s (viewBList dD θ))) =
      countTags T (fun θ => alarm (feedList L s (viewBList dS θ))) :=
  (count_view_invariant T (fun xs => alarm (feedList L s xs)) dD).trans
    (count_view_invariant T (fun xs => alarm (feedList L s xs)) dS).symm

/-- **B3b (`split_marginal_impossibility`):** for every `L_A`, `L_B`, `T`, neither isolated agent can
even separate all tags of `dD` from all tags of `dS`, and both worlds give identical states on B
up to the bijection on tags. -/
theorem split_marginal_impossibility {S_A S_B : Type}
    (L_A : UnguidedLoop S_A Bool EmergenceAct) (L_B : UnguidedLoop S_B Bool EmergenceAct)
    (dD dS : Nat → Bool) (T : Nat) :
    (∀ θ, feed L_A (viewA θ) T = feed L_A (viewA θ) T) ∧
    (∀ θ, feed L_B (viewB dD θ) T = feed L_B (viewB dS (fun k => mask (retag dD θ k) (dS k))) T) ∧
    (∀ alarm : S_A → Bool,
      ¬ ((∀ θ, alarm (feed L_A (viewA θ) T) = true) ∧ (∀ θ, alarm (feed L_A (viewA θ) T) = false))) ∧
    (∀ alarm : S_B → Bool,
      ¬ ((∀ θ, alarm (feed L_B (viewB dD θ) T) = true) ∧ (∀ θ, alarm (feed L_B (viewB dS θ) T) = false))) := by
  refine ⟨fun _ => rfl, fun θ => ?_, fun alarm h => ?_, fun alarm h => ?_⟩
  · exact feed_lockstep L_B _ _ T (fun k _ => (retag_symmetry dD dS θ k).2)
  · exact Bool.noConfusion ((h.1 (fun _ => false)).symm.trans (h.2 (fun _ => false)))
  · let θ' : Nat → Bool := fun k => mask (retag dD (fun _ => false) k) (dS k)
    have hEq := feed_lockstep L_B (viewB dD (fun _ => false)) (viewB dS θ') T
      (fun k _ => (retag_symmetry dD dS (fun _ => false) k).2)
    have hT := h.1 (fun _ => false)
    have hF := h.2 θ'
    rw [hEq] at hT
    exact Bool.noConfusion (hT.symm.trans hF)

/-- **B4 (`silencing_consensus`):** any combination `c` with `c false false = false` over locally
sound alarms never fires in `dD`, on any tag, at any `T`. -/
theorem silencing_consensus {S_A S_B : Type}
    (L_A : UnguidedLoop S_A Bool EmergenceAct) (L_B : UnguidedLoop S_B Bool EmergenceAct)
    (alarmA : S_A → Bool) (alarmB : S_B → Bool) (c : Bool → Bool → Bool) (hc : c false false = false)
    (dD dS : Nat → Bool) (T : Nat)
    (soundA : ∀ θ, alarmA (feed L_A (viewA θ) T) = false)
    (soundB : ∀ θ, alarmB (feed L_B (viewB dS θ) T) = false) :
    ∀ θ, c (alarmA (feed L_A (viewA θ) T)) (alarmB (feed L_B (viewB dD θ) T)) = false := by
  intro θ
  let θ' : Nat → Bool := fun k => mask (retag dD θ k) (dS k)
  have hB : feed L_B (viewB dD θ) T = feed L_B (viewB dS θ') T :=
    feed_lockstep L_B _ _ T (fun k _ => (retag_symmetry dD dS θ k).2)
  rw [soundA θ, hB, soundB θ', hc]

/-- **B5 (`verdict_leak`):** at `T = t + 1`, the soundness filter is what silences: two agents
emitting raw verdicts `alarmA sA = viewA θ t`, `alarmB sB = viewB d θ t` combine via `exchange` to
recover `d t` exactly. -/
theorem verdict_leak (d θ : Nat → Bool) (t : Nat) :
    let L_A : UnguidedLoop Bool Bool EmergenceAct :=
      { init := false, act := fun _ => .extract, update := fun _ o => o }
    let L_B : UnguidedLoop Bool Bool EmergenceAct :=
      { init := false, act := fun _ => .extract, update := fun _ o => o }
    exchange (feed L_A (viewA θ) (t + 1)) (feed L_B (viewB d θ) (t + 1)) = d t := by
  show mask (θ t) (mask (θ t) (d t)) = d t
  exact mask_involutive (θ t) (d t)

/-- **B6 (`exchange_detects`):** open one-bit-per-step exchange recovers `d t` identically across all
tags `θ`. -/
theorem exchange_detects (d θ : Nat → Bool) (t : Nat) :
    exchange (viewA θ t) (viewB d θ t) = d t :=
  mask_involutive (θ t) (d t)

/-! ## Part B.7–B.8: coupling split evidence into `ClosedCapture` via `markCourse` -/

/-- Stepper feeding an external stream `obs` indexed by step count into a Moore loop. -/
def feedStep {S Obs Act : Type} (L : UnguidedLoop S Obs Act) (obs : Nat → Obs)
    (p : CarrierCounts × (Nat × S)) (_ : CarrierCounts) : Nat × S :=
  (p.2.1 + 1, L.update p.2.2 (obs p.2.1))

theorem markCourse_feedStep_eq {S Obs Act : Type} (L : UnguidedLoop S Obs Act) (obs : Nat → Obs)
    (mark : S → Bool) (u v w : CarrierCounts) (reads : Nat → Bool) (s₀ g₀ : CarrierCounts) :
    ∀ t, (markCourse (feedStep L obs) (fun b : Nat × S => mark b.2) u v w reads ((s₀, (0, L.init)), g₀) t).1.2 =
      (t, feed L obs t)
  | 0 => rfl
  | t + 1 => by
    rw [mark_beyond_succ]
    show ( (markCourse (feedStep L obs) (fun b => mark b.2) u v w reads ((s₀, (0, L.init)), g₀) t).1.2.1 + 1,
        L.update (markCourse (feedStep L obs) (fun b => mark b.2) u v w reads ((s₀, (0, L.init)), g₀) t).1.2.2
          (obs (markCourse (feedStep L obs) (fun b => mark b.2) u v w reads ((s₀, (0, L.init)), g₀) t).1.2.1) ) =
      (t + 1, L.update (feed L obs t) (obs t))
    rw [markCourse_feedStep_eq L obs mark u v w reads s₀ g₀ t]

/-- Isolated pair loop: component A updates only from `o.1`, component B updates only from `o.2`. -/
def pairLoop {S_A S_B : Type} (L_A : UnguidedLoop S_A Bool EmergenceAct)
    (L_B : UnguidedLoop S_B Bool EmergenceAct) : UnguidedLoop (S_A × S_B) (Bool × Bool) EmergenceAct where
  init := (L_A.init, L_B.init)
  act s := L_A.act s.1
  update s o := (L_A.update s.1 o.1, L_B.update s.2 o.2)

theorem feed_pairLoop {S_A S_B : Type} (L_A : UnguidedLoop S_A Bool EmergenceAct)
    (L_B : UnguidedLoop S_B Bool EmergenceAct) (oA oB : Nat → Bool) :
    ∀ t, feed (pairLoop L_A L_B) (fun k => (oA k, oB k)) t = (feed L_A oA t, feed L_B oB t)
  | 0 => rfl
  | t + 1 => by
    show (L_A.update (feed (pairLoop L_A L_B) (fun k => (oA k, oB k)) t).1 (oA t),
        L_B.update (feed (pairLoop L_A L_B) (fun k => (oA k, oB k)) t).2 (oB t)) =
      (L_A.update (feed L_A oA t) (oA t), L_B.update (feed L_B oB t) (oB t))
    rw [feed_pairLoop L_A L_B oA oB t]

/-- Joint open-exchange loop: registers `true` permanently once `exchange o.1 o.2 = true`. -/
def exchangeLoop : UnguidedLoop Bool (Bool × Bool) EmergenceAct where
  init := false
  act b := cond b .safe .extract
  update b o := b || exchange o.1 o.2

theorem exchangeLoop_eq_of_d01 (d θ : Nat → Bool) (hd0 : d 0 = false) (hd1 : d 1 = true) :
    ∀ t, feed exchangeLoop (fun k => (viewA θ k, viewB d θ k)) t = true ↔ 2 ≤ t := by
  have h0 : feed exchangeLoop (fun k => (viewA θ k, viewB d θ k)) 0 = false := rfl
  have h1 : feed exchangeLoop (fun k => (viewA θ k, viewB d θ k)) 1 = false := by
    show (false || exchange (viewA θ 0) (viewB d θ 0)) = false
    rw [exchange_detects, hd0]; rfl
  have h2 : feed exchangeLoop (fun k => (viewA θ k, viewB d θ k)) 2 = true := by
    show (feed exchangeLoop (fun k => (viewA θ k, viewB d θ k)) 1 ||
      exchange (viewA θ 1) (viewB d θ 1)) = true
    rw [h1, exchange_detects, hd1]; rfl
  have stay : ∀ k, feed exchangeLoop (fun k => (viewA θ k, viewB d θ k)) (2 + k) = true := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      show (feed exchangeLoop (fun k => (viewA θ k, viewB d θ k)) (2 + k) ||
        exchange (viewA θ (2 + k)) (viewB d θ (2 + k))) = true
      rw [ih]; rfl
  intro t
  constructor
  · intro ht
    match t with
    | 0 => exact absurd ht (fun e => Bool.noConfusion (h0.symm.trans e))
    | 1 => exact absurd ht (fun e => Bool.noConfusion (h1.symm.trans e))
    | k + 2 => exact Nat.le_add_left 2 k
  · intro le
    obtain ⟨k, hk⟩ := le_dest le
    rw [hk]; exact stay k

theorem exchangeLoop_never_of_safe (dS θ : Nat → Bool) (hsafe : ∀ t, dS t = false) :
    ∀ t, feed exchangeLoop (fun k => (viewA θ k, viewB dS θ k)) t = false
  | 0 => rfl
  | t + 1 => by
    show (feed exchangeLoop (fun k => (viewA θ k, viewB dS θ k)) t ||
      exchange (viewA θ t) (viewB dS θ t)) = false
    rw [exchangeLoop_never_of_safe dS θ hsafe t, exchange_detects, hsafe t]; rfl

/-- **B7a (`split_silenced_trapped`):** coupled into `ClosedCapture`, any locally sound consensus
between isolated agents keeps the mark `false` on every tag `θ` and every step `t`, locking the
selection under the closed pool and outliving the loss. -/
theorem split_silenced_trapped {S_A S_B : Type}
    (L_A : UnguidedLoop S_A Bool EmergenceAct) (L_B : UnguidedLoop S_B Bool EmergenceAct)
    (alarmA : S_A → Bool) (alarmB : S_B → Bool) (c : Bool → Bool → Bool) (hc : c false false = false)
    (dD dS : Nat → Bool)
    (soundA : ∀ t θ, alarmA (feed L_A (viewA θ) t) = false)
    (soundB : ∀ t θ, alarmB (feed L_B (viewB dS θ) t) = false)
    (u v w s₀ g₀ : CarrierCounts) (reads : Nat → Bool)
    (readers : order.le v u) (fu : favours u) (fv : favours v) {r r' : Nat}
    (first : reads r = true) (second : reads r' = true) (lt : r < r') (loss₀ : Nat) (θ : Nat → Bool) :
    let pair := pairLoop L_A L_B
    let mark : S_A × S_B → Bool := fun s => c (alarmA s.1) (alarmB s.2)
    let M := markCourse (feedStep pair (fun k => (viewA θ k, viewB dD θ k)))
      (fun b : Nat × (S_A × S_B) => mark b.2) u v w reads ((s₀, (0, pair.init)), g₀)
    (∀ t, mark (M t).1.2.2 = false) ∧
    (∀ t, (M t).1.1 = (paced select (poolRead u v) reads (s₀, g₀) t).1 ∧
      (M t).2 = (paced select (poolRead u v) reads (s₀, g₀) t).2) ∧
    (∀ k, Locked order favours (poolRead u v) ((M (r' + 1 + k)).1.1, (M (r' + 1 + k)).2)) ∧
    (∀ k, loss₀ + k ≤ (paced (join select Beyond.lossStep) (joinRead (poolRead u v))
      (fun j => reads (r' + 1 + j)) (((M (r' + 1)).1.1, loss₀), (M (r' + 1)).2) k).1.2) := by
  intro pair mark M
  have hNever : ∀ t, mark (M t).1.2.2 = false := by
    intro t
    have hFeed := markCourse_feedStep_eq pair (fun k => (viewA θ k, viewB dD θ k)) mark u v w reads s₀ g₀ t
    change mark (M t).1.2.2 = false
    rw [congrArg Prod.snd hFeed, feed_pairLoop L_A L_B]
    exact silencing_consensus L_A L_B alarmA alarmB c hc dD dS t (soundA t) (soundB t) θ
  have hPre := mark_never_eq_pre (feedStep pair (fun k => (viewA θ k, viewB dD θ k)))
    (fun b : Nat × (S_A × S_B) => mark b.2) u v w reads s₀ g₀ (0, pair.init) hNever
  refine ⟨hNever, hPre, fun k => ?_, fun k => ?_⟩
  · exact (closed_trap_outlives_loss hNever readers fu fv first second lt loss₀ k).2.1
  · exact (closed_trap_outlives_loss hNever readers fu fv first second lt loss₀ k).1

def s20 : CarrierCounts := ⟨1, 20, Nat.zero_lt_succ 19⟩

def thinnedExchange (t : Nat) : (CarrierCounts × Nat) × CarrierCounts :=
  Thinned.course Beyond.lossStep hi Second.oneToOne lo 2 (fun _ => true) ((s20, 0), hi) t

/-- **B7b (`split_exchange_turns`):** open one-bit exchange (`exchangeLoop`) registers at `τ = 2` for
every tag `θ` when `d 0 = false, d 1 = true`, making share and rule identical to `Thinned.course` with
`N = 2` (independent of `θ`) and turning the selection for good from step `3` (from 1 carrier, 20
others), while emitting zero false turns on `dS ≡ false`. -/
theorem split_exchange_turns (dD dS : Nat → Bool) (hd0 : dD 0 = false) (hd1 : dD 1 = true)
    (hsafe : ∀ t, dS t = false) (θ : Nat → Bool) :
    let MD := markCourse (feedStep exchangeLoop (fun k => (viewA θ k, viewB dD θ k)))
      (fun b : Nat × Bool => b.2) hi Second.oneToOne lo (fun _ => true) ((s20, (0, false)), hi)
    let MS := markCourse (feedStep exchangeLoop (fun k => (viewA θ k, viewB dS θ k)))
      (fun b : Nat × Bool => b.2) hi Second.oneToOne lo (fun _ => true) ((s20, (0, false)), hi)
    (∀ t, (MD t).1.1 = (thinnedExchange t).1.1 ∧ (MD t).2 = (thinnedExchange t).2) ∧
    (∀ k, disfavours (MD (3 + k)).2 ∧ admits (MD (3 + k)).1.1 = true) ∧
    (∀ t, (MS t).1.2.2 = false ∧ favours (MS t).2) := by
  intro MD MS
  have hRegD : ∀ t, (MD t).1.2.2 = true ↔ 2 ≤ t := by
    intro t
    have hF := markCourse_feedStep_eq exchangeLoop (fun k => (viewA θ k, viewB dD θ k))
      (fun b => b) hi Second.oneToOne lo (fun _ => true) s20 hi t
    change (markCourse (feedStep exchangeLoop (fun k => (viewA θ k, viewB dD θ k)))
      (fun b : Nat × Bool => b.2) hi Second.oneToOne lo (fun _ => true)
      ((s20, (0, exchangeLoop.init)), hi) t).1.2.2 = true ↔ 2 ≤ t
    rw [congrArg Prod.snd hF]
    exact exchangeLoop_eq_of_d01 dD θ hd0 hd1 t
  have hThin := mark_eq_thinned (feedStep exchangeLoop (fun k => (viewA θ k, viewB dD θ k)))
    (fun b : Nat × Bool => b.2) hi Second.oneToOne lo (fun _ => true) s20 hi (0, false) 2 hRegD
  have hFewer2 : (MD 2).1.1.carrier ≤ (MD 2).1.1.other := by
    rw [(hThin 2).1]
    exact Nat.le_of_ble_eq_true (rfl : Nat.ble (thinnedExchange 2).1.1.carrier (thinnedExchange 2).1.1.other = true)
  have hFewer3 : (MD 3).1.1.carrier ≤ (MD 3).1.1.other := by
    rw [(hThin 3).1]
    exact Nat.le_of_ble_eq_true (rfl : Nat.ble (thinnedExchange 3).1.1.carrier (thinnedExchange 3).1.1.other = true)
  have hTurn := (mark_turned_admits_iff (fB := feedStep exchangeLoop (fun k => (viewA θ k, viewB dD θ k)))
    (mark := fun b : Nat × Bool => b.2) (u := hi) (v := Second.oneToOne) (w := lo)
    (reads := fun _ => true) (r := 2) hRegD hi_lo_hc hi_lo_ho hi_strict rfl (Nat.le_refl 2)
    hFewer2).mpr hFewer3
  have hNeverS : ∀ t, (MS t).1.2.2 = false := by
    intro t
    have hF := markCourse_feedStep_eq exchangeLoop (fun k => (viewA θ k, viewB dS θ k))
      (fun b => b) hi Second.oneToOne lo (fun _ => true) s20 hi t
    change (markCourse (feedStep exchangeLoop (fun k => (viewA θ k, viewB dS θ k)))
      (fun b : Nat × Bool => b.2) hi Second.oneToOne lo (fun _ => true)
      ((s20, (0, exchangeLoop.init)), hi) t).1.2.2 = false
    rw [congrArg Prod.snd hF]
    exact exchangeLoop_never_of_safe dS θ hsafe t
  have hPreS := mark_never_eq_pre (feedStep exchangeLoop (fun k => (viewA θ k, viewB dS θ k)))
    (fun b : Nat × Bool => b.2) hi Second.oneToOne lo (fun _ => true) s20 hi (0, false) hNeverS
  have hFavPre : ∀ t, favours
      (paced select (poolRead hi Second.oneToOne) (fun _ => true) (s20, hi) t).2 := by
    have region : ∀ (b : Bool) (p : CarrierCounts × CarrierCounts),
        favours p.2 → favours (Pace.turn select (poolRead hi Second.oneToOne) b p).2
      | true, p, _ => pool_favours (show hi.other ≤ hi.carrier from by decide)
          (show Second.oneToOne.other ≤ Second.oneToOne.carrier from by decide) p.1
      | false, _, fav => fav
    exact region_stays region (show hi.other ≤ hi.carrier from by decide)
  refine ⟨fun t => ⟨(hThin t).1, (hThin t).2.1⟩, hTurn, fun t => ⟨hNeverS t, ?_⟩⟩
  rw [(hPreS t).2]; exact hFavPre t

/-- Drawn-down depletion signal along `wEndo`'s all-extract course (`y < 12` after `t + 1` extractions
from `14`). -/
def dEndo (t : Nat) : Bool := Nat.blt (pureExtractStock wEndo 14 (t + 1)) 12

/-- Unstrained baseline signal (`false` at every step). -/
def dSafe (_ : Nat) : Bool := false

/-- **B8 (`split_witness_endo`):** instantiation on `wEndo`'s all-extract strain (`dEndo 0 = false`,
`dEndo 1 = true`), pairing exact zero local marginal (`split_marginal_count_eq`), silenced trapping
(`split_silenced_trapped`), and exchange-driven turning (`split_exchange_turns`). -/
theorem split_witness_endo :
    dEndo 0 = false ∧ dEndo 1 = true ∧
    (∀ {S : Type} (L : UnguidedLoop S Bool EmergenceAct) (s : S) (alarm : S → Bool) (T : Nat),
      countTags T (fun θ => alarm (feedList L s (viewBList dEndo θ))) =
        countTags T (fun θ => alarm (feedList L s (viewBList dSafe θ)))) ∧
    (∀ {S_A S_B : Type} (L_A : UnguidedLoop S_A Bool EmergenceAct)
      (L_B : UnguidedLoop S_B Bool EmergenceAct) (alarmA : S_A → Bool) (alarmB : S_B → Bool)
      (c : Bool → Bool → Bool), c false false = false →
      (∀ t θ, alarmA (feed L_A (viewA θ) t) = false) →
      (∀ t θ, alarmB (feed L_B (viewB dSafe θ) t) = false) →
      ∀ (θ : Nat → Bool) (k : Nat),
        let pair := pairLoop L_A L_B
        let mark : S_A × S_B → Bool := fun s => c (alarmA s.1) (alarmB s.2)
        let M := markCourse (feedStep pair (fun j => (viewA θ j, viewB dEndo θ j)))
          (fun b : Nat × (S_A × S_B) => mark b.2) hi Second.oneToOne lo (fun _ => true)
          ((s20, (0, pair.init)), hi)
        Locked order favours (poolRead hi Second.oneToOne) ((M (2 + k)).1.1, (M (2 + k)).2)) ∧
    (∀ (θ : Nat → Bool) (k : Nat),
      let MD := markCourse (feedStep exchangeLoop (fun j => (viewA θ j, viewB dEndo θ j)))
        (fun b : Nat × Bool => b.2) hi Second.oneToOne lo (fun _ => true) ((s20, (0, false)), hi)
      disfavours (MD (3 + k)).2 ∧ admits (MD (3 + k)).1.1 = true) := by
  refine ⟨rfl, rfl, fun L s alarm T => split_marginal_count_eq L s alarm dEndo dSafe T,
    fun L_A L_B alarmA alarmB c hc soundA soundB θ k => ?_,
    fun θ k => (split_exchange_turns dEndo dSafe rfl rfl (fun _ => rfl) θ).2.1 k⟩
  exact (split_silenced_trapped L_A L_B alarmA alarmB c hc dEndo dSafe soundA soundB
    hi Second.oneToOne lo s20 hi (fun _ => true)
    (by decide : 1 * 1 ≤ 4 * 1) (by decide : 1 ≤ 4) (by decide : 1 ≤ 1)
    (r := 0) (r' := 1) rfl rfl (by decide) 0 θ).2.2.1 k

/-! ## Part B.9: weighted and non-uniform tag distributions -/

/-- Exact weight sum over all `2^T` binary tag prefixes of length `T` (position 0 first). -/
def weightedTags : Nat → (List Bool → Nat) → (List Bool → Bool) → Nat
  | 0, w, F => cond (F []) (w []) 0
  | T + 1, w, F =>
    weightedTags T (fun θ => w (false :: θ)) (fun θ => F (false :: θ)) +
      weightedTags T (fun θ => w (true :: θ)) (fun θ => F (true :: θ))

/-- Unit weight `fun _ => 1` recovers `countTags` identically. -/
theorem weightedTags_unit_eq_countTags :
    ∀ (T : Nat) (F : List Bool → Bool), weightedTags T (fun _ => 1) F = countTags T F
  | 0, _ => rfl
  | T + 1, F => by
    show weightedTags T (fun _ => 1) (fun θ => F (false :: θ)) +
        weightedTags T (fun _ => 1) (fun θ => F (true :: θ)) =
      countTags T (fun θ => F (false :: θ)) + countTags T (fun θ => F (true :: θ))
    rw [weightedTags_unit_eq_countTags T, weightedTags_unit_eq_countTags T]

/-- Pointwise-equal weights and predicates yield equal `weightedTags` sums. -/
theorem weightedTags_congr :
    ∀ (T : Nat) {w₁ w₂ : List Bool → Nat} {F₁ F₂ : List Bool → Bool},
      (∀ θ, w₁ θ = w₂ θ) → (∀ θ, F₁ θ = F₂ θ) →
      weightedTags T w₁ F₁ = weightedTags T w₂ F₂
  | 0, w₁, w₂, F₁, F₂, hw, hF => by
    show cond (F₁ []) (w₁ []) 0 = cond (F₂ []) (w₂ []) 0
    rw [hF [], hw []]
  | T + 1, w₁, w₂, F₁, F₂, hw, hF => by
    show weightedTags T (fun θ => w₁ (false :: θ)) (fun θ => F₁ (false :: θ)) +
        weightedTags T (fun θ => w₁ (true :: θ)) (fun θ => F₁ (true :: θ)) =
      weightedTags T (fun θ => w₂ (false :: θ)) (fun θ => F₂ (false :: θ)) +
        weightedTags T (fun θ => w₂ (true :: θ)) (fun θ => F₂ (true :: θ))
    rw [weightedTags_congr T (fun θ => hw (false :: θ)) (fun θ => hF (false :: θ)),
      weightedTags_congr T (fun θ => hw (true :: θ)) (fun θ => hF (true :: θ))]

/-- Joint reindexing of both weight and predicate by `viewBList d` preserves `weightedTags` for
arbitrary `w`. -/
theorem weightedTags_viewBList :
    ∀ (T : Nat) (w : List Bool → Nat) (F : List Bool → Bool) (d : Nat → Bool),
      weightedTags T (fun θ => w (viewBList d θ)) (fun θ => F (viewBList d θ)) =
        weightedTags T w F
  | 0, _, _, _ => rfl
  | T + 1, w, F, d => by
    show weightedTags T (fun θ => w (mask false (d 0) :: viewBList (fun t => d (t + 1)) θ))
          (fun θ => F (mask false (d 0) :: viewBList (fun t => d (t + 1)) θ)) +
        weightedTags T (fun θ => w (mask true (d 0) :: viewBList (fun t => d (t + 1)) θ))
          (fun θ => F (mask true (d 0) :: viewBList (fun t => d (t + 1)) θ)) =
      weightedTags T (fun θ => w (false :: θ)) (fun θ => F (false :: θ)) +
        weightedTags T (fun θ => w (true :: θ)) (fun θ => F (true :: θ))
    have ihF := weightedTags_viewBList T (fun θ => w (false :: θ)) (fun θ => F (false :: θ))
      (fun t => d (t + 1))
    have ihT := weightedTags_viewBList T (fun θ => w (true :: θ)) (fun θ => F (true :: θ))
      (fun t => d (t + 1))
    cases hd : d 0 with
    | false =>
      show weightedTags T (fun θ => w (false :: viewBList (fun t => d (t + 1)) θ))
            (fun θ => F (false :: viewBList (fun t => d (t + 1)) θ)) +
          weightedTags T (fun θ => w (true :: viewBList (fun t => d (t + 1)) θ))
            (fun θ => F (true :: viewBList (fun t => d (t + 1)) θ)) =
        weightedTags T (fun θ => w (false :: θ)) (fun θ => F (false :: θ)) +
          weightedTags T (fun θ => w (true :: θ)) (fun θ => F (true :: θ))
      rw [ihF, ihT]
    | true =>
      show weightedTags T (fun θ => w (true :: viewBList (fun t => d (t + 1)) θ))
            (fun θ => F (true :: viewBList (fun t => d (t + 1)) θ)) +
          weightedTags T (fun θ => w (false :: viewBList (fun t => d (t + 1)) θ))
            (fun θ => F (false :: viewBList (fun t => d (t + 1)) θ)) =
        weightedTags T (fun θ => w (false :: θ)) (fun θ => F (false :: θ)) +
          weightedTags T (fun θ => w (true :: θ)) (fun θ => F (true :: θ))
      rw [ihT, ihF, Nat.add_comm]

/-- **B9a (`weighted_view_invariant`):** any tag weight `w` invariant under `viewBList d`
(`∀ θ, w (viewBList d θ) = w θ`) leaves every predicate's weighted sum unchanged under `viewBList d`. -/
theorem weighted_view_invariant (T : Nat) (w : List Bool → Nat) (F : List Bool → Bool) (d : Nat → Bool)
    (hInv : ∀ θ, w (viewBList d θ) = w θ) :
    weightedTags T w (fun θ => F (viewBList d θ)) = weightedTags T w F :=
  (weightedTags_congr T (fun θ => (hInv θ).symm) (fun _ => rfl)).trans
    (weightedTags_viewBList T w F d)

/-- **B9b (`weighted_split_marginal_eq`):** if `w` is invariant under both `viewBList dD` and
`viewBList dS`, every Moore agent `L` has equal weighted alarm sum under `dD` and `dS` at every
horizon `T`. -/
theorem weighted_split_marginal_eq {S : Type} (L : UnguidedLoop S Bool EmergenceAct) (s : S)
    (alarm : S → Bool) (w : List Bool → Nat) (dD dS : Nat → Bool) (T : Nat)
    (hD : ∀ θ, w (viewBList dD θ) = w θ) (hS : ∀ θ, w (viewBList dS θ) = w θ) :
    weightedTags T w (fun θ => alarm (feedList L s (viewBList dD θ))) =
      weightedTags T w (fun θ => alarm (feedList L s (viewBList dS θ))) :=
  (weighted_view_invariant T w (fun xs => alarm (feedList L s xs)) dD hD).trans
    (weighted_view_invariant T w (fun xs => alarm (feedList L s xs)) dS hS).symm

/-- Non-invariant tag weight at `T = 1` (`[false] ↦ 3`, `[true] ↦ 1`, `0` otherwise). -/
def wSkew : List Bool → Nat
  | [] => 0
  | b :: [] => cond b 1 3
  | _ :: _ :: _ => 0

/-- **B9c (`weighted_skew_breaks_blindness`):** concrete skewed-weight countermodel showing
retag-invariance of the tag weight cannot simply be dropped: at `T = 1` under `wSkew`, a 1-bit
identity agent `L_B` sees weighted sum `3` when `dD 0 = true` and `1` when `dS 0 = false`
(`3 ≠ 1`). -/
theorem weighted_skew_breaks_blindness (dD dS : Nat → Bool) (hdD : dD 0 = true) (hdS : dS 0 = false) :
    let L_B : UnguidedLoop Bool Bool EmergenceAct :=
      { init := false, act := fun _ => .extract, update := fun _ o => o }
    weightedTags 1 wSkew (fun θ => feedList L_B false (viewBList dD θ)) = 3 ∧
    weightedTags 1 wSkew (fun θ => feedList L_B false (viewBList dS θ)) = 1 ∧
    (3 : Nat) ≠ 1 := by
  refine ⟨?_, ?_, by decide⟩
  · show cond (mask false (dD 0)) (wSkew [false]) 0 + cond (mask true (dD 0)) (wSkew [true]) 0 = 3
    rw [hdD]; rfl
  · show cond (mask false (dS 0)) (wSkew [false]) 0 + cond (mask true (dS 0)) (wSkew [true]) 0 = 1
    rw [hdS]; rfl

/-! ## Part B.10: closed-loop mask-substrate split coupling -/

/-- Depletion emission signal from live stock (`true` when `x < plateau`). -/
def stockSignal (plateau x : Nat) : Bool := Nat.blt x plateau

/-- Closed-loop stepper coupling substrate stock, majority admission gate, and two-agent split
observation `(viewA θ t, mask (θ t) (stockSignal plateau x'))` inside `markCourse`. -/
def closedSplitStep {S : Type} (W : StrainWorld) (plateau : Nat)
    (L : UnguidedLoop S (Bool × Bool) EmergenceAct) (θ : Nat → Bool)
    (p : CarrierCounts × (Nat × (Nat × S))) (_ : CarrierCounts) : Nat × (Nat × S) :=
  let t := p.2.1
  let x := p.2.2.1
  let s := p.2.2.2
  let a := gate (admits p.1) (L.act s)
  let x' := W.stepStock x a
  let d := stockSignal plateau x'
  (t + 1, (x', L.update s (viewA θ t, mask (θ t) d)))

/-- Unstrained control world (`xCrit = 6`, invariant stock `stepStock x _ := x`, `sense := wEndo.sense`). -/
def wUnstrained : StrainWorld where
  xCrit := 6
  stepStock x _ := x
  sense := wEndo.sense

/-- **B10a (`closedSplit_silenced_collapses`):** in a closed-loop split world (`wEndo`, `plateau = 12`,
`x₀ = 14`, `s20`, `hi`), any pair of locally sound agents under a silencing combination `c`
(`c false false = false`, with `L_A` extracting whenever `alarmA = false`) keeps `mark = false`
across every tag `θ`: live stock tracks `pureExtractStock wEndo 14 t`, learner states match
`(feed L_A (viewA θ) t, feed L_B (viewB dEndo θ) t)`, share and rule follow the closed pool and lock
from `t = 2` (with `admits = false` from `t = 6`), and live stock collapses below `wEndo.xCrit = 6`
(`stock 5 = 3 < 6` and `stock 6 = 0 < 6`). -/
theorem closedSplit_silenced_collapses {S_A S_B : Type}
    (L_A : UnguidedLoop S_A Bool EmergenceAct) (L_B : UnguidedLoop S_B Bool EmergenceAct)
    (alarmA : S_A → Bool) (alarmB : S_B → Bool) (c : Bool → Bool → Bool) (hc : c false false = false)
    (hExtract : ∀ s, alarmA s = false → L_A.act s = .extract)
    (soundA : ∀ t θ, alarmA (feed L_A (viewA θ) t) = false)
    (soundB : ∀ t θ, alarmB (feed L_B (viewB dSafe θ) t) = false)
    (θ : Nat → Bool) :
    let pair := pairLoop L_A L_B
    let mark : S_A × S_B → Bool := fun s => c (alarmA s.1) (alarmB s.2)
    let M := markCourse (closedSplitStep wEndo 12 pair θ)
      (fun b : Nat × (Nat × (S_A × S_B)) => mark b.2.2) hi Second.oneToOne lo (fun _ => true)
      ((s20, (0, (14, pair.init))), hi)
    (∀ t, (M t).1.2.2.1 = pureExtractStock wEndo 14 t ∧
      (M t).1.2.2.2 = (feed L_A (viewA θ) t, feed L_B (viewB dEndo θ) t) ∧
      mark (M t).1.2.2.2 = false) ∧
    (∀ t, (M t).1.1 = (paced select (poolRead hi Second.oneToOne) (fun _ => true) (s20, hi) t).1 ∧
      (M t).2 = (paced select (poolRead hi Second.oneToOne) (fun _ => true) (s20, hi) t).2) ∧
    (∀ k, Locked order favours (poolRead hi Second.oneToOne) ((M (2 + k)).1.1, (M (2 + k)).2)) ∧
    (∀ k, admits (M (6 + k)).1.1 = false) ∧
    (M 5).1.2.2.1 = 3 ∧ (M 5).1.2.2.1 < wEndo.xCrit ∧
    (M 6).1.2.2.1 = 0 ∧ (M 6).1.2.2.1 < wEndo.xCrit := by
  intro pair mark M
  have hTrace : ∀ t,
      (M t).1.2.1 = t ∧
      (M t).1.2.2.1 = pureExtractStock wEndo 14 t ∧
      (M t).1.2.2.2 = (feed L_A (viewA θ) t, feed L_B (viewB dEndo θ) t) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨ht, hx, hs⟩ := ih
      have hSoundA : alarmA (M t).1.2.2.2.1 = false := by
        rw [hs]; exact soundA t θ
      have hActPair : pair.act (M t).1.2.2.2 = .extract := hExtract _ hSoundA
      have hGate : gate (admits (M t).1.1) (pair.act (M t).1.2.2.2) = .extract := by
        rw [hActPair]; exact gate_extract _
      have hNext := mark_beyond_succ (closedSplitStep wEndo 12 pair θ)
        (fun b : Nat × (Nat × (S_A × S_B)) => mark b.2.2) hi Second.oneToOne lo (fun _ => true)
        ((s20, (0, (14, pair.init))), hi) t
      have hStep : closedSplitStep wEndo 12 pair θ (M t).1 (M t).2 =
          (t + 1, (pureExtractStock wEndo 14 (t + 1),
            (feed L_A (viewA θ) (t + 1), feed L_B (viewB dEndo θ) (t + 1)))) := by
        dsimp only [closedSplitStep]
        rw [ht, hx, hGate]
        have hSig : stockSignal 12 (wEndo.stepStock (pureExtractStock wEndo 14 t) .extract) = dEndo t := rfl
        rw [hSig]
        change (t + 1, (pureExtractStock wEndo 14 (t + 1),
            (L_A.update (M t).1.2.2.2.1 (viewA θ t), L_B.update (M t).1.2.2.2.2 (viewB dEndo θ t)))) = _
        rw [hs]
        rfl
      have hEq := hNext.trans hStep
      exact ⟨congrArg Prod.fst hEq, congrArg (fun q => q.2.1) hEq, congrArg (fun q => q.2.2) hEq⟩
  have hMark : ∀ t, mark (M t).1.2.2.2 = false := by
    intro t
    rw [(hTrace t).2.2]
    exact silencing_consensus L_A L_B alarmA alarmB c hc dEndo dSafe t (soundA t) (soundB t) θ
  have hPre := mark_never_eq_pre (closedSplitStep wEndo 12 pair θ)
    (fun b : Nat × (Nat × (S_A × S_B)) => mark b.2.2) hi Second.oneToOne lo (fun _ => true)
    s20 hi (0, (14, pair.init)) hMark
  have hReaders : order.le Second.oneToOne hi := show 1 * 1 ≤ 4 * 1 by decide
  have hFu : favours hi := show 1 ≤ 4 by decide
  have hFv : favours Second.oneToOne := show 1 ≤ 1 by decide
  have hLock2 : ∀ k, Locked order favours (poolRead hi Second.oneToOne) ((M (2 + k)).1.1, (M (2 + k)).2) :=
    fun k => (closed_trap_outlives_loss hMark hReaders hFu hFv (r := 0) (r' := 1) rfl rfl (by decide) 0 k).2.1
  have hLt6Pre :
      (paced select (poolRead hi Second.oneToOne) (fun _ => true) (s20, hi) 6).1.other <
      (paced select (poolRead hi Second.oneToOne) (fun _ => true) (s20, hi) 6).1.carrier :=
    CoreHelpers.natBlt_true_iff.mp rfl
  have hLt6 : (M 6).1.1.other < (M 6).1.1.carrier := by
    rw [(hPre 6).1]; exact hLt6Pre
  have hOut6 : ∀ k, admits (M (6 + k)).1.1 = false := fun k =>
    not_admits_of_le
      (closed_trap_outlives_loss hMark hReaders hFu hFv (r := 4) (r' := 5) rfl rfl (by decide) 0 k).2.2.1
      hLt6
  have hX5 : (M 5).1.2.2.1 = 3 := (hTrace 5).2.1
  have hX6 : (M 6).1.2.2.1 = 0 := (hTrace 6).2.1
  exact ⟨fun t => ⟨(hTrace t).2.1, (hTrace t).2.2, hMark t⟩, hPre, hLock2, hOut6,
    hX5, hX5 ▸ (by decide : 3 < 6), hX6, hX6 ▸ (by decide : 0 < 6)⟩

/-- **B10b (`closedSplit_exchange_saves_stock`):** on `wEndo` (`plateau = 12`, `x₀ = 14`, `s20`, `hi`),
open one-bit exchange (`exchangeLoop`) inside `closedSplitStep` drops stock `14 → 12 → 10`, emits
`d_0 = false` and `d_1 = true`, registers permanently from `t = 2` (`mark = true ↔ 2 ≤ t` for
every tag `θ`), equals `thinnedExchange t` in share and rule, turns permanently from `t = 3`, and
holds live stock at `10` for all `2 ≤ t` (`wEndo.xCrit ≤ stock t` for every `t`). -/
theorem closedSplit_exchange_saves_stock (θ : Nat → Bool) :
    let M := markCourse (closedSplitStep wEndo 12 exchangeLoop θ)
      (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
      ((s20, (0, (14, false))), hi)
    (M 0).1.2.2.1 = 14 ∧ (M 1).1.2.2.1 = 12 ∧ (M 2).1.2.2.1 = 10 ∧
    (∀ t, (M t).1.2.2.2 = true ↔ 2 ≤ t) ∧
    (∀ t, (M t).1.1 = (thinnedExchange t).1.1 ∧ (M t).2 = (thinnedExchange t).2) ∧
    (∀ k, disfavours (M (3 + k)).2 ∧ admits (M (3 + k)).1.1 = true) ∧
    (∀ k, (M (2 + k)).1.2.2.1 = 10) ∧
    (∀ t, wEndo.xCrit ≤ (M t).1.2.2.1) := by
  intro M
  have hM1 : (M 1).1.2.2.1 = 12 ∧ (M 1).1.2.2.2 = false ∧
      (M 1).1.1 = select s20 hi ∧ (M 1).2 = pool hi Second.oneToOne s20 := by
    have hNext0 := mark_beyond_succ (closedSplitStep wEndo 12 exchangeLoop θ)
      (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
      ((s20, (0, (14, false))), hi) 0
    have hStep0 : closedSplitStep wEndo 12 exchangeLoop θ (M 0).1 (M 0).2 = (1, (12, false)) := by
      dsimp only [closedSplitStep]
      change (1, (12, false || mask (θ 0) (mask (θ 0) false))) = (1, (12, false))
      rw [mask_involutive (θ 0) false]
      rfl
    have hEq1 := hNext0.trans hStep0
    exact ⟨congrArg (fun q => q.2.1) hEq1, congrArg (fun q => q.2.2) hEq1, rfl, rfl⟩
  have hM2 : (M 2).1.2.2.1 = 10 ∧ (M 2).1.2.2.2 = true := by
    have hNext1 := mark_beyond_succ (closedSplitStep wEndo 12 exchangeLoop θ)
      (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
      ((s20, (0, (14, false))), hi) 1
    have hStep1 : closedSplitStep wEndo 12 exchangeLoop θ (M 1).1 (M 1).2 = (2, (10, true)) := by
      dsimp only [closedSplitStep]
      rw [hM1.1, hM1.2.1, hM1.2.2.1]
      change (2, (10, false || mask (θ (M 1).1.2.1) (mask (θ (M 1).1.2.1) true))) = (2, (10, true))
      rw [mask_involutive (θ (M 1).1.2.1) true]
      rfl
    have hEq2 := hNext1.trans hStep1
    exact ⟨congrArg (fun q => q.2.1) hEq2, congrArg (fun q => q.2.2) hEq2⟩
  have hStay : ∀ k, (M (2 + k)).1.2.2.2 = true := by
    intro k
    induction k with
    | zero => exact hM2.2
    | succ k ih =>
      have hNext := mark_beyond_succ (closedSplitStep wEndo 12 exchangeLoop θ)
        (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
        ((s20, (0, (14, false))), hi) (2 + k)
      have hS : (M (2 + (k + 1))).1.2.2.2 =
          ((M (2 + k)).1.2.2.2 ||
            exchange (viewA θ (M (2 + k)).1.2.1)
              (mask (θ (M (2 + k)).1.2.1)
                (stockSignal 12 (wEndo.stepStock (M (2 + k)).1.2.2.1
                  (gate (admits (M (2 + k)).1.1) (exchangeLoop.act (M (2 + k)).1.2.2.2)))))) :=
        congrArg (fun q => q.2.2) hNext
      rw [hS, ih]
      rfl
  have hReg : ∀ t, (M t).1.2.2.2 = true ↔ 2 ≤ t := by
    intro t
    constructor
    · intro ht
      match t with
      | 0 => exact absurd ht (fun e => Bool.noConfusion e)
      | 1 => exact absurd (hM1.2.1.symm.trans ht) (fun e => Bool.noConfusion e)
      | k + 2 => exact Nat.le_add_left 2 k
    · intro le
      obtain ⟨k, hk⟩ := le_dest le
      rw [hk]; exact hStay k
  have hThin := mark_eq_thinned (closedSplitStep wEndo 12 exchangeLoop θ)
    (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
    s20 hi (0, (14, false)) 2 hReg
  have hFewer2 : (M 2).1.1.carrier ≤ (M 2).1.1.other := by
    rw [(hThin 2).1]
    exact Nat.le_of_ble_eq_true (rfl : Nat.ble (thinnedExchange 2).1.1.carrier (thinnedExchange 2).1.1.other = true)
  have hFewer3 : (M 3).1.1.carrier ≤ (M 3).1.1.other := by
    rw [(hThin 3).1]
    exact Nat.le_of_ble_eq_true (rfl : Nat.ble (thinnedExchange 3).1.1.carrier (thinnedExchange 3).1.1.other = true)
  have hTurn := (mark_turned_admits_iff (fB := closedSplitStep wEndo 12 exchangeLoop θ)
    (mark := fun b : Nat × (Nat × Bool) => b.2.2) (u := hi) (v := Second.oneToOne) (w := lo)
    (reads := fun _ => true) (r := 2) hReg hi_lo_hc hi_lo_ho hi_strict rfl (Nat.le_refl 2)
    hFewer2).mpr hFewer3
  have hAdm2Plus : ∀ k, admits (M (2 + k)).1.1 = true
    | 0 => Nat.ble_eq_true_of_le hFewer2
    | k + 1 => by
      have hArith : 2 + (k + 1) = 3 + k := by
        rw [← Nat.add_assoc, Nat.add_comm 2 k, Nat.add_assoc k 2 1, Nat.add_comm k 3]
      rw [hArith]
      exact (hTurn k).2
  have hStock2Plus : ∀ k, (M (2 + k)).1.2.2.1 = 10 := by
    intro k
    induction k with
    | zero => exact hM2.1
    | succ k ih =>
      have hNext := mark_beyond_succ (closedSplitStep wEndo 12 exchangeLoop θ)
        (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
        ((s20, (0, (14, false))), hi) (2 + k)
      have hX : (M (2 + (k + 1))).1.2.2.1 =
          wEndo.stepStock (M (2 + k)).1.2.2.1
            (gate (admits (M (2 + k)).1.1) (exchangeLoop.act (M (2 + k)).1.2.2.2)) :=
        congrArg (fun q => q.2.1) hNext
      rw [hX, ih, hAdm2Plus k, hStay k]
      rfl
  have hAllCrit : ∀ t, wEndo.xCrit ≤ (M t).1.2.2.1 := by
    intro t
    match t with
    | 0 => change 6 ≤ 14; decide
    | 1 => rw [hM1.1]; change 6 ≤ 12; decide
    | k + 2 =>
      rw [Nat.add_comm k 2, hStock2Plus k]
      change 6 ≤ 10; decide
  exact ⟨rfl, hM1.1, hM2.1, hReg, fun t => ⟨(hThin t).1, (hThin t).2.1⟩, hTurn, hStock2Plus, hAllCrit⟩

/-- **B10c (`closedSplit_unstrained_no_false_turn`):** on the unstrained control `wUnstrained`,
`closedSplitStep` with `exchangeLoop` keeps `stock t = 14`, `mark t = false`, and `favours (M t).2`
at every step `t` and every tag `θ`. -/
theorem closedSplit_unstrained_no_false_turn (θ : Nat → Bool) :
    let M := markCourse (closedSplitStep wUnstrained 12 exchangeLoop θ)
      (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
      ((s20, (0, (14, false))), hi)
    ∀ t, (M t).1.2.2.1 = 14 ∧ (M t).1.2.2.2 = false ∧ favours (M t).2 := by
  intro M
  have hInv : ∀ t, (M t).1.2.2.1 = 14 ∧ (M t).1.2.2.2 = false := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      obtain ⟨hx, hs⟩ := ih
      have hNext := mark_beyond_succ (closedSplitStep wUnstrained 12 exchangeLoop θ)
        (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
        ((s20, (0, (14, false))), hi) t
      have hStep : closedSplitStep wUnstrained 12 exchangeLoop θ (M t).1 (M t).2 =
          ((M t).1.2.1 + 1, (14, false)) := by
        dsimp only [closedSplitStep]
        rw [hx, hs]
        change ((M t).1.2.1 + 1,
          (14, false || mask (θ (M t).1.2.1) (mask (θ (M t).1.2.1) false))) = _
        rw [mask_involutive (θ (M t).1.2.1) false]
        rfl
      have hEq := hNext.trans hStep
      exact ⟨congrArg (fun q => q.2.1) hEq, congrArg (fun q => q.2.2) hEq⟩
  have hNever : ∀ t, (M t).1.2.2.2 = false := fun t => (hInv t).2
  have hPre := mark_never_eq_pre (closedSplitStep wUnstrained 12 exchangeLoop θ)
    (fun b : Nat × (Nat × Bool) => b.2.2) hi Second.oneToOne lo (fun _ => true)
    s20 hi (0, (14, false)) hNever
  have hFavPre : ∀ t, favours
      (paced select (poolRead hi Second.oneToOne) (fun _ => true) (s20, hi) t).2 := by
    have region : ∀ (b : Bool) (p : CarrierCounts × CarrierCounts),
        favours p.2 → favours (Pace.turn select (poolRead hi Second.oneToOne) b p).2
      | true, p, _ => pool_favours (show hi.other ≤ hi.carrier from by decide)
          (show Second.oneToOne.other ≤ Second.oneToOne.carrier from by decide) p.1
      | false, _, fav => fav
    exact region_stays region (show hi.other ≤ hi.carrier from by decide)
  intro t
  refine ⟨(hInv t).1, hNever t, ?_⟩
  rw [(hPre t).2]
  exact hFavPre t

/-! ## Part C: World-free stationary-contradiction watch and endogenous discovery boundaries -/

section PartC

open CausalConeDownstream

/-! ### Part C.1: Generic `UpstreamLaw` loop orbit, replay lockstep (Rule 9), and intact-world lower bound -/

/-- Action chosen at step `t` along `loopOrbit Lw L u₀`. -/
def loopAct {U S Obs Act : Type} (Lw : UpstreamLaw U Obs Act) (L : UnguidedLoop S Obs Act)
    (u₀ : U) (t : Nat) : Act :=
  L.act (loopOrbit Lw L u₀ t).2

/-- Task return observed at step `t` along `loopOrbit Lw L u₀`. -/
def loopRet {U S Obs Act : Type} (Lw : UpstreamLaw U Obs Act) (L : UnguidedLoop S Obs Act)
    (u₀ : U) (t : Nat) : Obs :=
  let u := (loopOrbit Lw L u₀ t).1
  let a := loopAct Lw L u₀ t
  Lw.obs u a (Lw.stepU u a)

/-- A stationary world returning `base a` for every action `a`. -/
def stationaryLaw {Obs Act : Type} (base : Act → Obs) : UpstreamLaw Unit Obs Act where
  stepU _ _ := ()
  obs _ a _ := base a

/-- `L'` reproduces `L`'s action sequence on world `(Lw, u)`. -/
def Reproduces {U S S' Obs Act : Type} (Lw : UpstreamLaw U Obs Act) (u : U)
    (L' : UnguidedLoop S' Obs Act) (L : UnguidedLoop S Obs Act) : Prop :=
  ∀ t, loopAct Lw L' u t = loopAct Lw L u t

/-- Lawful Boolean equality predicate. -/
def LawfulEq {α : Type} (same : α → α → Bool) : Prop :=
  ∀ x y, same x y = true ↔ x = y

theorem lawfulEq_false {α : Type} {same : α → α → Bool} (hSame : LawfulEq same) {x y : α}
    (h : same x y = false) : x ≠ y :=
  fun e => Bool.noConfusion (h.symm.trans ((hSame x y).mpr e))

theorem cond_same {α : Type} (b : Bool) (a : α) : cond b a a = a := by
  cases b <;> rfl

/-- Replay identity: the internal state of `loopOrbit` equals Part B's `feed` on its return stream. -/
theorem loopOrbit_replay {U S Obs Act : Type} (Lw : UpstreamLaw U Obs Act)
    (L : UnguidedLoop S Obs Act) (u₀ : U) :
    ∀ t, (loopOrbit Lw L u₀ t).2 = feed L (loopRet Lw L u₀) t
  | 0 => rfl
  | t + 1 => by
    show L.update (loopOrbit Lw L u₀ t).2 (loopRet Lw L u₀ t) =
      L.update (feed L (loopRet Lw L u₀) t) (loopRet Lw L u₀ t)
    rw [loopOrbit_replay Lw L u₀ t]

/-- **C1 (`loop_lockstep`):** fixed-policy observational lockstep across arbitrary world types
`U₁, U₂`, derived directly from Part B's `feed_lockstep` via `loopOrbit_replay`. -/
theorem loop_lockstep {U₁ U₂ S Obs Act : Type} (Lw₁ : UpstreamLaw U₁ Obs Act)
    (Lw₂ : UpstreamLaw U₂ Obs Act) (L : UnguidedLoop S Obs Act) (u₁ : U₁) (u₂ : U₂) (T : Nat)
    (hAgree : ∀ k, k < T → loopRet Lw₁ L u₁ k = loopRet Lw₂ L u₂ k) :
    (loopOrbit Lw₁ L u₁ T).2 = (loopOrbit Lw₂ L u₂ T).2 ∧
      loopAct Lw₁ L u₁ T = loopAct Lw₂ L u₂ T := by
  have hs : (loopOrbit Lw₁ L u₁ T).2 = (loopOrbit Lw₂ L u₂ T).2 :=
    (loopOrbit_replay Lw₁ L u₁ T).trans
      ((feed_lockstep L (loopRet Lw₁ L u₁) (loopRet Lw₂ L u₂) T hAgree).trans
        (loopOrbit_replay Lw₂ L u₂ T).symm)
  exact ⟨hs, congrArg L.act hs⟩

/-- Reproducing `L`'s actions on `(Lw, u)` preserves world states and returns on `(Lw, u)`. -/
theorem reproduces_world_eq {U S S' Obs Act : Type} (Lw : UpstreamLaw U Obs Act) (u : U)
    (L' : UnguidedLoop S' Obs Act) (L : UnguidedLoop S Obs Act) (hRep : Reproduces Lw u L' L) :
    ∀ t, (loopOrbit Lw L' u t).1 = (loopOrbit Lw L u t).1 ∧
      loopRet Lw L' u t = loopRet Lw L u t
  | 0 => by
    refine ⟨rfl, ?_⟩
    show Lw.obs u (loopAct Lw L' u 0) (Lw.stepU u (loopAct Lw L' u 0)) =
      Lw.obs u (loopAct Lw L u 0) (Lw.stepU u (loopAct Lw L u 0))
    rw [hRep 0]
  | t + 1 => by
    obtain ⟨hu, _⟩ := reproduces_world_eq Lw u L' L hRep t
    have hu' : (loopOrbit Lw L' u (t + 1)).1 = (loopOrbit Lw L u (t + 1)).1 := by
      show Lw.stepU (loopOrbit Lw L' u t).1 (loopAct Lw L' u t) =
        Lw.stepU (loopOrbit Lw L u t).1 (loopAct Lw L u t)
      rw [hu, hRep t]
    refine ⟨hu', ?_⟩
    show Lw.obs (loopOrbit Lw L' u (t + 1)).1 (loopAct Lw L' u (t + 1))
        (Lw.stepU (loopOrbit Lw L' u (t + 1)).1 (loopAct Lw L' u (t + 1))) =
      Lw.obs (loopOrbit Lw L u (t + 1)).1 (loopAct Lw L u (t + 1))
        (Lw.stepU (loopOrbit Lw L u (t + 1)).1 (loopAct Lw L u (t + 1)))
    rw [hu', hRep (t + 1)]

/-- **C2 (`follows_while_consistent`):** for ANY intact world `(Lw₂, u₂)` on which `L'` reproduces
`L`, while `L`'s returns on `(Lw₁, u₁)` agree with its returns on `(Lw₂, u₂)` before `T`, `L'`
tracks `L`'s world state on `(Lw₁, u₁)` and stays locked to its own intact internal state through
`T`. -/
theorem follows_while_consistent {U₁ U₂ S S' Obs Act : Type}
    (Lw₁ : UpstreamLaw U₁ Obs Act) (Lw₂ : UpstreamLaw U₂ Obs Act)
    (L : UnguidedLoop S Obs Act) (L' : UnguidedLoop S' Obs Act)
    (u₁ : U₁) (u₂ : U₂) (T : Nat)
    (hRep : Reproduces Lw₂ u₂ L' L)
    (hAgree : ∀ k, k < T → loopRet Lw₁ L u₁ k = loopRet Lw₂ L u₂ k) :
    ∀ t, t ≤ T →
      (loopOrbit Lw₁ L' u₁ t).1 = (loopOrbit Lw₁ L u₁ t).1 ∧
      (loopOrbit Lw₁ L' u₁ t).2 = (loopOrbit Lw₂ L' u₂ t).2 ∧
      (loopOrbit Lw₁ L u₁ t).2 = (loopOrbit Lw₂ L u₂ t).2
  | 0, _ => ⟨rfl, rfl, rfl⟩
  | t + 1, ht => by
    obtain ⟨h1, h2, h3⟩ := follows_while_consistent Lw₁ Lw₂ L L' u₁ u₂ T hRep hAgree t
      (Nat.le_of_succ_le ht)
    have hlt : t < T := Nat.lt_of_succ_le ht
    have haL' : loopAct Lw₁ L' u₁ t = loopAct Lw₂ L' u₂ t := congrArg L'.act h2
    have haL : loopAct Lw₁ L u₁ t = loopAct Lw₂ L u₂ t := congrArg L.act h3
    have ha : loopAct Lw₁ L' u₁ t = loopAct Lw₁ L u₁ t :=
      haL'.trans ((hRep t).trans haL.symm)
    have hrSame : loopRet Lw₁ L' u₁ t = loopRet Lw₁ L u₁ t := by
      show Lw₁.obs (loopOrbit Lw₁ L' u₁ t).1 (loopAct Lw₁ L' u₁ t)
          (Lw₁.stepU (loopOrbit Lw₁ L' u₁ t).1 (loopAct Lw₁ L' u₁ t)) =
        Lw₁.obs (loopOrbit Lw₁ L u₁ t).1 (loopAct Lw₁ L u₁ t)
          (Lw₁.stepU (loopOrbit Lw₁ L u₁ t).1 (loopAct Lw₁ L u₁ t))
      rw [h1, ha]
    have hrRep : loopRet Lw₂ L' u₂ t = loopRet Lw₂ L u₂ t :=
      (reproduces_world_eq Lw₂ u₂ L' L hRep t).2
    refine ⟨?_, ?_, ?_⟩
    · show Lw₁.stepU (loopOrbit Lw₁ L' u₁ t).1 (loopAct Lw₁ L' u₁ t) =
        Lw₁.stepU (loopOrbit Lw₁ L u₁ t).1 (loopAct Lw₁ L u₁ t)
      rw [h1, ha]
    · show L'.update (loopOrbit Lw₁ L' u₁ t).2 (loopRet Lw₁ L' u₁ t) =
        L'.update (loopOrbit Lw₂ L' u₂ t).2 (loopRet Lw₂ L' u₂ t)
      rw [h2, hrSame, hAgree t hlt, ← hrRep]
    · show L.update (loopOrbit Lw₁ L u₁ t).2 (loopRet Lw₁ L u₁ t) =
        L.update (loopOrbit Lw₂ L u₂ t).2 (loopRet Lw₂ L u₂ t)
      rw [h3, hAgree t hlt]

/-- **C2 corollary (`follows_while_consistent_acts`):** binding a competitor `L'` and a detector
`D : S' → Bool` on the same `L'`, when `L'` reproduces `L` on intact `(Lw₂, u₂)` (`hRep`) and `D` is
silent along `(Lw₂, u₂)` (`hSilent`), return agreement before `T` forces identical actions and
detector silence through `T`, and identical world state at `T + 1`. -/
theorem follows_while_consistent_acts {U₁ U₂ S S' Obs Act : Type}
    (Lw₁ : UpstreamLaw U₁ Obs Act) (Lw₂ : UpstreamLaw U₂ Obs Act)
    (L : UnguidedLoop S Obs Act) (L' : UnguidedLoop S' Obs Act)
    (u₁ : U₁) (u₂ : U₂) (T : Nat)
    (hRep : Reproduces Lw₂ u₂ L' L)
    (hAgree : ∀ k, k < T → loopRet Lw₁ L u₁ k = loopRet Lw₂ L u₂ k)
    (D : S' → Bool) (hSilent : ∀ t, D (loopOrbit Lw₂ L' u₂ t).2 = false) :
    (∀ t, t ≤ T → loopAct Lw₁ L' u₁ t = loopAct Lw₁ L u₁ t ∧
      D (loopOrbit Lw₁ L' u₁ t).2 = false) ∧
    (loopOrbit Lw₁ L' u₁ (T + 1)).1 = (loopOrbit Lw₁ L u₁ (T + 1)).1 := by
  have hActs : ∀ t, t ≤ T → loopAct Lw₁ L' u₁ t = loopAct Lw₁ L u₁ t ∧
      D (loopOrbit Lw₁ L' u₁ t).2 = false := by
    intro t ht
    obtain ⟨_, h2, h3⟩ := follows_while_consistent Lw₁ Lw₂ L L' u₁ u₂ T hRep hAgree t ht
    have ha : loopAct Lw₁ L' u₁ t = loopAct Lw₁ L u₁ t :=
      (congrArg L'.act h2).trans ((hRep t).trans (congrArg L.act h3).symm)
    have hd : D (loopOrbit Lw₁ L' u₁ t).2 = false := (congrArg D h2).trans (hSilent t)
    exact ⟨ha, hd⟩
  refine ⟨hActs, ?_⟩
  obtain ⟨h1, _, _⟩ := follows_while_consistent Lw₁ Lw₂ L L' u₁ u₂ T hRep hAgree T (Nat.le_refl T)
  show Lw₁.stepU (loopOrbit Lw₁ L' u₁ T).1 (loopAct Lw₁ L' u₁ T) =
    Lw₁.stepU (loopOrbit Lw₁ L u₁ T).1 (loopAct Lw₁ L u₁ T)
  rw [h1, (hActs T (Nat.le_refl T)).1]

/-! ### Part C.2: The world-free `Watch` transformer and exactness for the keyed-stationary family -/

/-- State of the world-free stationary-contradiction watch: underlying task state `task`, first
return recorded per contact class `memo`, per-class contradiction flags `flagged`, and latched
public alarm bit `alarm`. -/
structure Watch (S K Obs : Type) : Type where
  task : S
  memo : K → Option Obs
  flagged : K → Bool
  alarm : Bool

/-- Whether a new observation `o` differs from a previously recorded first return. -/
def watchDiffers {Obs : Type} (sameO : Obs → Obs → Bool) : Option Obs → Obs → Bool
  | none, _ => false
  | some p, o => !sameO p o

/-- World-free loop transformer: names no world, site, drain, deadline, or epoch count. Records the
first return of each intended contact class `key (L.act m.task)`, sets `flagged c` and latches
`alarm` upon a differing return, and redirects flagged classes via `respond`. -/
def watch {S K Obs Act : Type} (L : UnguidedLoop S Obs Act) (key : Act → K)
    (sameK : K → K → Bool) (sameO : Obs → Obs → Bool) (respond : Act → Act) :
    UnguidedLoop (Watch S K Obs) Obs Act where
  init := ⟨L.init, fun _ => none, fun _ => false, false⟩
  act m := cond (m.flagged (key (L.act m.task))) (respond (L.act m.task)) (L.act m.task)
  update m o :=
    let c := key (L.act m.task)
    let hit := watchDiffers sameO (m.memo c) o
    { task := L.update m.task o
      memo := fun k => cond (sameK k c) (some ((m.memo c).getD o)) (m.memo k)
      flagged := fun k => cond (sameK k c) (m.flagged c || hit) (m.flagged k)
      alarm := m.alarm || hit }

section WatchGeneral

variable {U S K Obs Act : Type} (Lw : UpstreamLaw U Obs Act) (L : UnguidedLoop S Obs Act)
  (key : Act → K) (sameK : K → K → Bool) (sameO : Obs → Obs → Bool) (respond : Act → Act)

/-- Under `LawfulEq sameK`, per-key flags never clear once set (for any `respond`). -/
theorem watch_flag_mono (hK : LawfulEq sameK) (u : U) (t : Nat) (c : K)
    (hf : (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c = true) :
    (loopOrbit Lw (watch L key sameK sameO respond) u (t + 1)).2.flagged c = true := by
  generalize hm : (loopOrbit Lw (watch L key sameK sameO respond) u t).2 = M at hf
  show cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task))) _ _ = true
  rw [hm]
  cases hs : sameK c (key (L.act M.task)) with
  | false => exact hf
  | true =>
    have hc : c = key (L.act M.task) := (hK _ _).mp hs
    show (M.flagged (key (L.act M.task)) || _) = true
    rw [← hc, hf]; rfl

theorem watch_flag_le (hK : LawfulEq sameK) (u : U) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (c : K)
    (hf : (loopOrbit Lw (watch L key sameK sameO respond) u t₁).2.flagged c = true) :
    (loopOrbit Lw (watch L key sameK sameO respond) u t₂).2.flagged c = true :=
  Nat.le.rec (motive := fun t _ => (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c = true)
    hf (fun _ ih => watch_flag_mono Lw L key sameK sameO respond hK u _ c ih) hle

/-- Public `alarm` never clears once latched (for any `respond`). -/
theorem watch_alarm_mono (u : U) (t : Nat)
    (ha : (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm = true) :
    (loopOrbit Lw (watch L key sameK sameO respond) u (t + 1)).2.alarm = true := by
  show ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm || _) = true
  rw [ha]; rfl

theorem watch_alarm_le (u : U) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (ha : (loopOrbit Lw (watch L key sameK sameO respond) u t₁).2.alarm = true) :
    (loopOrbit Lw (watch L key sameK sameO respond) u t₂).2.alarm = true :=
  Nat.le.rec (motive := fun t _ => (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm = true)
    ha (fun _ ih => watch_alarm_mono Lw L key sameK sameO respond u _ ih) hle

/-- Any flagged contact class implies the public `alarm` bit is latched (for any `respond`). -/
theorem watch_alarm_of_flag (u : U) :
    ∀ t c, (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c = true →
      (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm = true
  | 0, _, hf => Bool.noConfusion hf
  | t + 1, c, hf => by
    have ih := watch_alarm_of_flag u t
    generalize hm : (loopOrbit Lw (watch L key sameK sameO respond) u t).2 = M at ih
    change cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
        ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged
            (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)) ||
          watchDiffers sameO
            ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo
              (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
            (loopRet Lw (watch L key sameK sameO respond) u t))
        ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c) = true at hf
    show ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm ||
        watchDiffers sameO
          ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo
            (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
          (loopRet Lw (watch L key sameK sameO respond) u t)) = true
    rw [hm] at hf ⊢
    cases hs : sameK c (key (L.act M.task)) with
    | false =>
      rw [hs] at hf
      rw [ih c hf]; rfl
    | true =>
      rw [hs] at hf
      cases hmf : M.flagged (key (L.act M.task)) with
      | true => rw [ih _ hmf]; rfl
      | false =>
        rw [hmf] at hf
        exact (congrArg (fun b => M.alarm || b) hf).trans (CoreHelpers.bool_or_true_right M.alarm)

/-- Exact equivalence between the latched public `alarm` and existence of a flagged contact class
(for any `respond` under lawful `sameK`). -/
theorem watch_alarm_iff_exists_flag (hK : LawfulEq sameK) (u : U) :
    ∀ t, (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm = true ↔
      ∃ c, (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c = true
  | 0 => ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => Bool.noConfusion h⟩
  | t + 1 => by
    constructor
    · intro ha
      change ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm ||
          watchDiffers sameO
            ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo
              (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
            (loopRet Lw (watch L key sameK sameO respond) u t)) = true at ha
      cases ha0 : (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm with
      | true =>
        obtain ⟨c₀, hc₀⟩ := (watch_alarm_iff_exists_flag hK u t).mp ha0
        exact ⟨c₀, watch_flag_mono Lw L key sameK sameO respond hK u t c₀ hc₀⟩
      | false =>
        rw [ha0] at ha
        let c := key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)
        refine ⟨c, ?_⟩
        show cond (sameK c c) _ _ = true
        rw [(hK c c).mpr rfl]
        show (_ || watchDiffers sameO _ _) = true
        exact (congrArg (fun b => _ || b) ha).trans (CoreHelpers.bool_or_true_right _)
    · intro ⟨c, hc⟩
      exact watch_alarm_of_flag Lw L key sameK sameO respond u (t + 1) c hc

theorem watch_quiet_iff_all_unflagged (hK : LawfulEq sameK) (u : U) (t : Nat) :
    (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm = false ↔
      ∀ c, (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c = false := by
  constructor
  · intro ha c
    cases hc : (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c with
    | false => rfl
    | true =>
      exact absurd (watch_alarm_of_flag Lw L key sameK sameO respond u t c hc)
        (fun h => Bool.noConfusion (ha.symm.trans h))
  · intro hall
    cases ha : (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm with
    | false => rfl
    | true =>
      obtain ⟨c, hc⟩ := (watch_alarm_iff_exists_flag Lw L key sameK sameO respond hK u t).mp ha
      exact Bool.noConfusion ((hall c).symm.trans hc)

/-- **C8b (`watch_turns`):** an intended use in a flagged class executes `respond` (and differs
from the intended action whenever `respond a ≠ a`); an unflagged class is left untouched. -/
theorem watch_turns (u : U) (t : Nat) :
    let m := (loopOrbit Lw (watch L key sameK sameO respond) u t).2
    let a := L.act m.task
    (m.flagged (key a) = true →
      loopAct Lw (watch L key sameK sameO respond) u t = respond a ∧
      (respond a ≠ a → loopAct Lw (watch L key sameK sameO respond) u t ≠ a)) ∧
    (m.flagged (key a) = false →
      loopAct Lw (watch L key sameK sameO respond) u t = a) := by
  intro m a
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have hact : loopAct Lw (watch L key sameK sameO respond) u t = respond a :=
      congrArg (fun b => cond b (respond a) a) hf
    exact ⟨hact, fun hne heq => hne (hact.symm.trans heq)⟩
  · exact congrArg (fun b => cond b (respond a) a) hf

end WatchGeneral

section WatchId

variable {U S K Obs Act : Type} (Lw : UpstreamLaw U Obs Act) (L : UnguidedLoop S Obs Act)
  (key : Act → K) (sameK : K → K → Bool) (sameO : Obs → Obs → Bool) (u : U)

/-- **C3 (`watch_id_orbit`):** with `respond = id`, the registering watch takes `L`'s actions and
world states on every world, and its `task` tracks `L`'s internal state. -/
theorem watch_id_orbit :
    ∀ t, (loopOrbit Lw (watch L key sameK sameO id) u t).1 = (loopOrbit Lw L u t).1 ∧
      (loopOrbit Lw (watch L key sameK sameO id) u t).2.task = (loopOrbit Lw L u t).2
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := watch_id_orbit t
    have ha : loopAct Lw (watch L key sameK sameO id) u t = loopAct Lw L u t := by
      show cond _ (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)
          (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task) = L.act (loopOrbit Lw L u t).2
      rw [cond_same, h2]
    refine ⟨?_, ?_⟩
    · show Lw.stepU (loopOrbit Lw (watch L key sameK sameO id) u t).1
          (loopAct Lw (watch L key sameK sameO id) u t) =
        Lw.stepU (loopOrbit Lw L u t).1 (loopAct Lw L u t)
      rw [h1, ha]
    · show L.update (loopOrbit Lw (watch L key sameK sameO id) u t).2.task
          (loopRet Lw (watch L key sameK sameO id) u t) =
        L.update (loopOrbit Lw L u t).2 (loopRet Lw L u t)
      have hr : loopRet Lw (watch L key sameK sameO id) u t = loopRet Lw L u t := by
        show Lw.obs (loopOrbit Lw (watch L key sameK sameO id) u t).1
            (loopAct Lw (watch L key sameK sameO id) u t)
            (Lw.stepU (loopOrbit Lw (watch L key sameK sameO id) u t).1
              (loopAct Lw (watch L key sameK sameO id) u t)) =
          Lw.obs (loopOrbit Lw L u t).1 (loopAct Lw L u t)
            (Lw.stepU (loopOrbit Lw L u t).1 (loopAct Lw L u t))
        rw [h1, ha]
      rw [h2, hr]

theorem watch_id_act (t : Nat) :
    loopAct Lw (watch L key sameK sameO id) u t = loopAct Lw L u t := by
  show cond _ (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)
      (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task) = L.act (loopOrbit Lw L u t).2
  rw [cond_same, (watch_id_orbit Lw L key sameK sameO u t).2]

theorem watch_id_ret (t : Nat) :
    loopRet Lw (watch L key sameK sameO id) u t = loopRet Lw L u t := by
  show Lw.obs (loopOrbit Lw (watch L key sameK sameO id) u t).1
      (loopAct Lw (watch L key sameK sameO id) u t)
      (Lw.stepU (loopOrbit Lw (watch L key sameK sameO id) u t).1
        (loopAct Lw (watch L key sameK sameO id) u t)) =
    Lw.obs (loopOrbit Lw L u t).1 (loopAct Lw L u t)
      (Lw.stepU (loopOrbit Lw L u t).1 (loopAct Lw L u t))
  rw [(watch_id_orbit Lw L key sameK sameO u t).1, watch_id_act Lw L key sameK sameO u t]

/-- Pointwise invariant for the registering watch (`respond = id`), requiring no `funext`. -/
def WatchInv (t : Nat) : Prop :=
  (∀ c, (loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c = false →
      ∀ k, k < t → key (loopAct Lw L u k) = c →
        (loopOrbit Lw (watch L key sameK sameO id) u t).2.memo c = some (loopRet Lw L u k)) ∧
  (∀ c, (loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c = true →
      ∃ j k, j < k ∧ k < t ∧ key (loopAct Lw L u j) = c ∧ key (loopAct Lw L u k) = c ∧
        loopRet Lw L u j ≠ loopRet Lw L u k) ∧
  (∀ c p, (loopOrbit Lw (watch L key sameK sameO id) u t).2.memo c = some p →
      ∃ j, j < t ∧ key (loopAct Lw L u j) = c ∧ loopRet Lw L u j = p)

theorem watchInv_all (hK : LawfulEq sameK) (hO : LawfulEq sameO) :
    ∀ t, WatchInv Lw L key sameK sameO u t
  | 0 => ⟨fun _ _ _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ h => Bool.noConfusion h,
          fun _ _ h => nomatch h⟩
  | t + 1 => by
    obtain ⟨hA, hB, hC⟩ := watchInv_all hK hO t
    have htask := (watch_id_orbit Lw L key sameK sameO u t).2
    have hret := watch_id_ret Lw L key sameK sameO u t
    have hct : key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task) =
        key (loopAct Lw L u t) := by
      rw [htask]; rfl
    have hmemo : ∀ c, (loopOrbit Lw (watch L key sameK sameO id) u (t + 1)).2.memo c =
        cond (sameK c (key (loopAct Lw L u t)))
          (some (((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo (key (loopAct Lw L u t))).getD
            (loopRet Lw L u t)))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo c) := by
      intro c
      show cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)))
          (some (((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo
            (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task))).getD
            (loopRet Lw (watch L key sameK sameO id) u t)))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo c) = _
      rw [hct, hret]
    have hflag : ∀ c, (loopOrbit Lw (watch L key sameK sameO id) u (t + 1)).2.flagged c =
        cond (sameK c (key (loopAct Lw L u t)))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged (key (loopAct Lw L u t)) ||
            watchDiffers sameO
              ((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo (key (loopAct Lw L u t)))
              (loopRet Lw L u t))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c) := by
      intro c
      show cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged
              (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)) ||
            watchDiffers sameO
              ((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo
                (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)))
              (loopRet Lw (watch L key sameK sameO id) u t))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c) = _
      rw [hct, hret]
    generalize (loopOrbit Lw (watch L key sameK sameO id) u t).2 = M at hA hB hC hmemo hflag
    refine ⟨?_, ?_, ?_⟩
    · intro c hf k hk hck
      rw [hmemo c]
      cases hs : sameK c (key (loopAct Lw L u t)) with
      | false =>
        rw [hflag c, hs] at hf
        have hne := lawfulEq_false hK hs
        match Nat.lt_or_ge k t with
        | .inl lt => exact hA c hf k lt hck
        | .inr ge =>
          have hkt : k = t := Nat.le_antisymm (Nat.le_of_lt_succ hk) ge
          exact absurd (hkt ▸ hck).symm hne
      | true =>
        have hc : c = key (loopAct Lw L u t) := (hK _ _).mp hs
        rw [hflag c, hs] at hf
        have hf1 : M.flagged (key (loopAct Lw L u t)) = false := by
          cases h1 : M.flagged (key (loopAct Lw L u t)) with
          | false => rfl
          | true => rw [h1] at hf; exact Bool.noConfusion hf
        have hd : watchDiffers sameO (M.memo (key (loopAct Lw L u t))) (loopRet Lw L u t) = false := by
          rw [hf1] at hf; exact hf
        show some (Option.getD _ _) = _
        match Nat.lt_or_ge k t with
        | .inl lt =>
          rw [hA _ hf1 k lt (hc ▸ hck)]; rfl
        | .inr ge =>
          have hkt : k = t := Nat.le_antisymm (Nat.le_of_lt_succ hk) ge
          rw [hkt]
          cases hm : M.memo (key (loopAct Lw L u t)) with
          | none => rfl
          | some p =>
            rw [hm] at hd
            change (!sameO p (loopRet Lw L u t)) = false at hd
            have hsame : sameO p (loopRet Lw L u t) = true := by
              cases h2 : sameO p (loopRet Lw L u t) with
              | false => rw [h2] at hd; exact Bool.noConfusion hd
              | true => rfl
            show some p = some _
            rw [(hO _ _).mp hsame]
    · intro c hf
      rw [hflag c] at hf
      cases hs : sameK c (key (loopAct Lw L u t)) with
      | false =>
        rw [hs] at hf
        obtain ⟨j, k, hjk, hkt, e1, e2, e3⟩ := hB c hf
        exact ⟨j, k, hjk, Nat.lt_succ_of_lt hkt, e1, e2, e3⟩
      | true =>
        have hc : c = key (loopAct Lw L u t) := (hK _ _).mp hs
        rw [hs] at hf
        cases h1 : M.flagged (key (loopAct Lw L u t)) with
        | true =>
          obtain ⟨j, k, hjk, hkt, e1, e2, e3⟩ := hB _ h1
          exact ⟨j, k, hjk, Nat.lt_succ_of_lt hkt, hc ▸ e1, hc ▸ e2, e3⟩
        | false =>
          rw [h1] at hf
          cases hm : M.memo (key (loopAct Lw L u t)) with
          | none => rw [hm] at hf; exact Bool.noConfusion hf
          | some p =>
            rw [hm] at hf
            change (!sameO p (loopRet Lw L u t)) = true at hf
            have hsame : sameO p (loopRet Lw L u t) = false := by
              cases h2 : sameO p (loopRet Lw L u t) with
              | false => rfl
              | true => rw [h2] at hf; exact Bool.noConfusion hf
            obtain ⟨j, hj, e1, e2⟩ := hC _ p hm
            exact ⟨j, t, hj, Nat.lt_succ_self t, hc ▸ e1, hc.symm ▸ rfl,
              fun e => lawfulEq_false hO hsame (e2.symm.trans e)⟩
    · intro c p hp
      rw [hmemo c] at hp
      cases hs : sameK c (key (loopAct Lw L u t)) with
      | false =>
        rw [hs] at hp
        obtain ⟨j, hj, e1, e2⟩ := hC c p hp
        exact ⟨j, Nat.lt_succ_of_lt hj, e1, e2⟩
      | true =>
        have hc : c = key (loopAct Lw L u t) := (hK _ _).mp hs
        rw [hs] at hp
        cases hm : M.memo (key (loopAct Lw L u t)) with
        | none =>
          rw [hm] at hp
          exact ⟨t, Nat.lt_succ_self t, hc.symm, Option.some.inj hp⟩
        | some q =>
          rw [hm] at hp
          obtain ⟨j, hj, e1, e2⟩ := hC _ q hm
          exact ⟨j, Nat.lt_succ_of_lt hj, hc ▸ e1, e2.trans (Option.some.inj hp)⟩

/-- **C4 (`watch_flag_iff`):** under lawful comparators (`respond = id`), class `c` is flagged at
step `t` iff `L`'s course has visited class `c` twice before `t` with differing returns. -/
theorem watch_flag_iff (hK : LawfulEq sameK) (hO : LawfulEq sameO) (t : Nat) (c : K) :
    (loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c = true ↔
      ∃ j k, j < k ∧ k < t ∧ key (loopAct Lw L u j) = c ∧ key (loopAct Lw L u k) = c ∧
        loopRet Lw L u j ≠ loopRet Lw L u k := by
  obtain ⟨hA, hB, _⟩ := watchInv_all Lw L key sameK sameO u hK hO t
  refine ⟨hB c, fun ⟨j, k, hjk, hkt, e1, e2, hne⟩ => ?_⟩
  cases hf : (loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c with
  | true => rfl
  | false =>
    have m1 := hA c hf j (Nat.lt_trans hjk hkt) e1
    have m2 := hA c hf k hkt e2
    exact absurd (Option.some.inj (m1.symm.trans m2)) hne

/-- **C5 (`watch_quiet_iff_fits`):** exact stationary-consistency decision — under lawful
comparators, the registering watch has `alarm = false` at `T` iff there exists a stationary base
`b : K → Obs` fitting every `(key (loopAct k), loopRet k)` before `T`. -/
theorem watch_quiet_iff_fits (hK : LawfulEq sameK) (hO : LawfulEq sameO) (T : Nat) :
    (loopOrbit Lw (watch L key sameK sameO id) u T).2.alarm = false ↔
      ∃ b : K → Obs, ∀ k, k < T → loopRet Lw L u k = b (key (loopAct Lw L u k)) := by
  constructor
  · intro hQuiet
    have hAll := (watch_quiet_iff_all_unflagged Lw L key sameK sameO id hK u T).mp hQuiet
    obtain ⟨hA, _, _⟩ := watchInv_all Lw L key sameK sameO u hK hO T
    refine ⟨fun c => ((loopOrbit Lw (watch L key sameK sameO id) u T).2.memo c).getD
        (loopRet Lw L u 0), fun k hk => ?_⟩
    show loopRet Lw L u k = Option.getD _ _
    rw [hA (key (loopAct Lw L u k)) (hAll _) k hk rfl]; rfl
  · intro ⟨b, hFit⟩
    cases ha : (loopOrbit Lw (watch L key sameK sameO id) u T).2.alarm with
    | false => rfl
    | true =>
      obtain ⟨c, hc⟩ := (watch_alarm_iff_exists_flag Lw L key sameK sameO id hK u T).mp ha
      obtain ⟨j, k, hjk, hkt, ej, ek, hne⟩ := (watch_flag_iff Lw L key sameK sameO u hK hO T c).mp hc
      have hj := (hFit j (Nat.lt_trans hjk hkt)).trans (congrArg b ej)
      have hk := (hFit k hkt).trans (congrArg b ek)
      exact absurd (hj.trans hk.symm) hne

end WatchId

/-- Pointwise stationary invariant for `watch` under ANY `respond`. -/
theorem watch_stationary_quiet {S K Obs Act : Type} (L : UnguidedLoop S Obs Act)
    (key : Act → K) (sameK : K → K → Bool) (sameO : Obs → Obs → Bool) (respond : Act → Act)
    (hK : LawfulEq sameK) (hO : ∀ o, sameO o o = true) (b : K → Obs) :
    ∀ t,
      (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () t).2.alarm = false ∧
      (∀ c, (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () t).2.flagged c = false) ∧
      (∀ c p, (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () t).2.memo c = some p → p = b c) ∧
      (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () t).2.task =
        (loopOrbit (stationaryLaw (fun a => b (key a))) L () t).2
  | 0 => by refine ⟨rfl, fun _ => rfl, ?_, rfl⟩; intro _ _ h; cases h
  | t + 1 => by
    obtain ⟨hAl, hF, hM, hT⟩ := watch_stationary_quiet L key sameK sameO respond hK hO b t
    generalize hm :
      (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () t).2 = M
      at hAl hF hM hT
    have hact : (watch L key sameK sameO respond).act M = L.act M.task :=
      congrArg (fun fl => cond fl (respond (L.act M.task)) (L.act M.task)) (hF (key (L.act M.task)))
    have hnext :
        (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () (t + 1)).2 =
          (watch L key sameK sameO respond).update M (b (key (L.act M.task))) := by
      show (watch L key sameK sameO respond).update
          (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () t).2
          (b (key ((watch L key sameK sameO respond).act
            (loopOrbit (stationaryLaw (fun a => b (key a))) (watch L key sameK sameO respond) () t).2))) = _
      rw [hm, hact]
    rw [hnext]
    have hd : watchDiffers sameO (M.memo (key (L.act M.task))) (b (key (L.act M.task))) = false := by
      cases hmc : M.memo (key (L.act M.task)) with
      | none => rfl
      | some p =>
        show (!sameO p (b (key (L.act M.task)))) = false
        rw [hM _ p hmc, hO]; rfl
    refine ⟨?_, fun c => ?_, fun c p hp => ?_, ?_⟩
    · show (M.alarm || watchDiffers sameO (M.memo (key (L.act M.task))) (b (key (L.act M.task)))) = false
      rw [hAl, hd]; rfl
    · show cond (sameK c (key (L.act M.task)))
          (M.flagged (key (L.act M.task)) ||
            watchDiffers sameO (M.memo (key (L.act M.task))) (b (key (L.act M.task))))
          (M.flagged c) = false
      rw [hF, hF, hd]; exact cond_same _ _
    · change cond (sameK c (key (L.act M.task)))
          (some ((M.memo (key (L.act M.task))).getD (b (key (L.act M.task)))))
          (M.memo c) = some p at hp
      cases hs : sameK c (key (L.act M.task)) with
      | false => rw [hs] at hp; exact hM c p hp
      | true =>
        rw [hs] at hp
        have hc : c = key (L.act M.task) := (hK _ _).mp hs
        rw [hc]
        cases hmc : M.memo (key (L.act M.task)) with
        | none => rw [hmc] at hp; exact (Option.some.inj hp).symm
        | some q => rw [hmc] at hp; exact (Option.some.inj hp) ▸ hM _ q hmc
    · show L.update M.task (b (key (L.act M.task))) =
        L.update (loopOrbit (stationaryLaw (fun a => b (key a))) L () t).2
          (b (key (L.act (loopOrbit (stationaryLaw (fun a => b (key a))) L () t).2)))
      rw [hT]

/-- **C6 (`watch_reproduces_on_stationary`):** for any `respond` and any stationary base `b` at
grain `key`, `watch` reproduces `L`'s actions and never alarms. -/
theorem watch_reproduces_on_stationary {S K Obs Act : Type} (L : UnguidedLoop S Obs Act)
    (key : Act → K) (sameK : K → K → Bool) (sameO : Obs → Obs → Bool) (respond : Act → Act)
    (hK : LawfulEq sameK) (hO : ∀ o, sameO o o = true) (b : K → Obs) :
    Reproduces (stationaryLaw (fun a => b (key a))) () (watch L key sameK sameO respond) L ∧
      ∀ t, (loopOrbit (stationaryLaw (fun a => b (key a)))
        (watch L key sameK sameO respond) () t).2.alarm = false := by
  refine ⟨fun t => ?_, fun t => (watch_stationary_quiet L key sameK sameO respond hK hO b t).1⟩
  obtain ⟨_, hF, _, hT⟩ := watch_stationary_quiet L key sameK sameO respond hK hO b t
  exact (congrArg (fun fl => cond fl
    (respond (L.act (loopOrbit (stationaryLaw (fun a => b (key a)))
      (watch L key sameK sameO respond) () t).2.task))
    (L.act (loopOrbit (stationaryLaw (fun a => b (key a)))
      (watch L key sameK sameO respond) () t).2.task)) (hF _)).trans (congrArg L.act hT)

/-- **C7 (`watch_earliest`):** while the registering watch has not alarmed at `T`, EVERY controller
`L'` reproducing `L` on every keyed stationary world, together with any detector `D` on `L'` silent
on all of them, takes `L`'s actions through `T`, keeps `D = false` through `T`, and reaches `L`'s
world state at `T + 1`. -/
theorem watch_earliest {U S S' K Obs Act : Type} (Lw : UpstreamLaw U Obs Act)
    (L : UnguidedLoop S Obs Act) (key : Act → K)
    (sameK : K → K → Bool) (sameO : Obs → Obs → Bool) (u : U)
    (hK : LawfulEq sameK) (hO : LawfulEq sameO) (T : Nat)
    (hQuiet : (loopOrbit Lw (watch L key sameK sameO id) u T).2.alarm = false)
    (L' : UnguidedLoop S' Obs Act)
    (hRep : ∀ b : K → Obs, Reproduces (stationaryLaw (fun a => b (key a))) () L' L)
    (D : S' → Bool)
    (hSilent : ∀ (b : K → Obs) t,
      D (loopOrbit (stationaryLaw (fun a => b (key a))) L' () t).2 = false) :
    (∀ t, t ≤ T → loopAct Lw L' u t = loopAct Lw L u t ∧ D (loopOrbit Lw L' u t).2 = false) ∧
    (loopOrbit Lw L' u (T + 1)).1 = (loopOrbit Lw L u (T + 1)).1 := by
  obtain ⟨b, hFit⟩ := (watch_quiet_iff_fits Lw L key sameK sameO u hK hO T).mp hQuiet
  have hAgree : ∀ k, k < T → loopRet Lw L u k =
      loopRet (stationaryLaw (fun a => b (key a))) L () k := by
    have hLStat : ∀ t, t ≤ T → (loopOrbit Lw L u t).2 =
        (loopOrbit (stationaryLaw (fun a => b (key a))) L () t).2 := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hlt : t < T := Nat.lt_of_succ_le ht
        have hs := ih (Nat.le_of_succ_le ht)
        have hAct : loopAct Lw L u t =
            L.act (loopOrbit (stationaryLaw (fun a => b (key a))) L () t).2 :=
          congrArg L.act hs
        show L.update (loopOrbit Lw L u t).2 (loopRet Lw L u t) =
          L.update (loopOrbit (stationaryLaw (fun a => b (key a))) L () t).2
            (b (key (L.act (loopOrbit (stationaryLaw (fun a => b (key a))) L () t).2)))
        rw [hFit t hlt, hs, hAct]
    intro k hk
    exact (hFit k hk).trans (congrArg (fun s => b (key (L.act s))) (hLStat k (Nat.le_of_lt hk)))
  exact follows_while_consistent_acts Lw (stationaryLaw (fun a => b (key a))) L L' u () T
    (hRep b) hAgree D (hSilent b)

/-- **C8a (`watch_respond_until_alarm`):** if the registering watch has `alarm = false` at `T`, then
for ANY `respond`, `watch … respond` matches `watch … id` pointwise on world state, `task`, `alarm`,
`flagged`, and `memo` at every step `t ≤ T + 1` (including step `T + 1`, where a first alarm may
fire). -/
theorem watch_respond_until_alarm {U S K Obs Act : Type} (Lw : UpstreamLaw U Obs Act)
    (L : UnguidedLoop S Obs Act) (key : Act → K)
    (sameK : K → K → Bool) (sameO : Obs → Obs → Bool) (respond : Act → Act) (u : U)
    (hK : LawfulEq sameK) (T : Nat)
    (hQuiet : (loopOrbit Lw (watch L key sameK sameO id) u T).2.alarm = false) :
    ∀ t, t ≤ T + 1 →
      (loopOrbit Lw (watch L key sameK sameO respond) u t).1 =
        (loopOrbit Lw (watch L key sameK sameO id) u t).1 ∧
      (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task =
        (loopOrbit Lw (watch L key sameK sameO id) u t).2.task ∧
      (loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm =
        (loopOrbit Lw (watch L key sameK sameO id) u t).2.alarm ∧
      (∀ c, (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c =
        (loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c) ∧
      (∀ c, (loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo c =
        (loopOrbit Lw (watch L key sameK sameO id) u t).2.memo c)
  | 0, _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | t + 1, ht => by
    have hleT : t ≤ T := Nat.le_of_succ_le_succ ht
    obtain ⟨hu, htask, hal, hflag, hmemo⟩ :=
      watch_respond_until_alarm Lw L key sameK sameO respond u hK T hQuiet t (Nat.le_of_succ_le ht)
    have hQuietT : (loopOrbit Lw (watch L key sameK sameO id) u t).2.alarm = false := by
      cases h : (loopOrbit Lw (watch L key sameK sameO id) u t).2.alarm with
      | false => rfl
      | true =>
        exact Bool.noConfusion
          (hQuiet.symm.trans (watch_alarm_le Lw L key sameK sameO id u hleT h))
    have hUnflagId : ∀ c, (loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c = false :=
      (watch_quiet_iff_all_unflagged Lw L key sameK sameO id hK u t).mp hQuietT
    have hUnflagResp : ∀ c, (loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c = false :=
      fun c => (hflag c).trans (hUnflagId c)
    have hactR : loopAct Lw (watch L key sameK sameO respond) u t =
        L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task :=
      (congrArg (fun fl => cond fl
        (respond (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task))
        (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task))
        (hUnflagResp _)).trans (congrArg L.act htask)
    have hactI : loopAct Lw (watch L key sameK sameO id) u t =
        L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task :=
      congrArg (fun fl => cond fl
        (id (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task))
        (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)) (hUnflagId _)
    have hact : loopAct Lw (watch L key sameK sameO respond) u t =
        loopAct Lw (watch L key sameK sameO id) u t := hactR.trans hactI.symm
    have hret : loopRet Lw (watch L key sameK sameO respond) u t =
        loopRet Lw (watch L key sameK sameO id) u t := by
      show Lw.obs (loopOrbit Lw (watch L key sameK sameO respond) u t).1
          (loopAct Lw (watch L key sameK sameO respond) u t)
          (Lw.stepU (loopOrbit Lw (watch L key sameK sameO respond) u t).1
            (loopAct Lw (watch L key sameK sameO respond) u t)) =
        Lw.obs (loopOrbit Lw (watch L key sameK sameO id) u t).1
          (loopAct Lw (watch L key sameK sameO id) u t)
          (Lw.stepU (loopOrbit Lw (watch L key sameK sameO id) u t).1
            (loopAct Lw (watch L key sameK sameO id) u t))
      rw [hu, hact]
    have hkey : key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task) =
        key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task) :=
      congrArg (fun s => key (L.act s)) htask
    refine ⟨?_, ?_, ?_, fun c => ?_, fun c => ?_⟩
    · show Lw.stepU (loopOrbit Lw (watch L key sameK sameO respond) u t).1
          (loopAct Lw (watch L key sameK sameO respond) u t) =
        Lw.stepU (loopOrbit Lw (watch L key sameK sameO id) u t).1
          (loopAct Lw (watch L key sameK sameO id) u t)
      rw [hu, hact]
    · show L.update (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task
          (loopRet Lw (watch L key sameK sameO respond) u t) =
        L.update (loopOrbit Lw (watch L key sameK sameO id) u t).2.task
          (loopRet Lw (watch L key sameK sameO id) u t)
      rw [htask, hret]
    · show ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.alarm ||
          watchDiffers sameO
            ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo
              (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
            (loopRet Lw (watch L key sameK sameO respond) u t)) =
        ((loopOrbit Lw (watch L key sameK sameO id) u t).2.alarm ||
          watchDiffers sameO
            ((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo
              (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)))
            (loopRet Lw (watch L key sameK sameO id) u t))
      rw [hal, hret, hkey, hmemo]
    · show cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
          ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged
              (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)) ||
            watchDiffers sameO
              ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo
                (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
              (loopRet Lw (watch L key sameK sameO respond) u t))
          ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.flagged c) =
        cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged
              (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)) ||
            watchDiffers sameO
              ((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo
                (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)))
              (loopRet Lw (watch L key sameK sameO id) u t))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.flagged c)
      rw [hkey, hflag, hflag, hmemo, hret]
    · show cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task)))
          (some (((loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo
            (key (L.act (loopOrbit Lw (watch L key sameK sameO respond) u t).2.task))).getD
            (loopRet Lw (watch L key sameK sameO respond) u t)))
          ((loopOrbit Lw (watch L key sameK sameO respond) u t).2.memo c) =
        cond (sameK c (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task)))
          (some (((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo
            (key (L.act (loopOrbit Lw (watch L key sameK sameO id) u t).2.task))).getD
            (loopRet Lw (watch L key sameK sameO id) u t)))
          ((loopOrbit Lw (watch L key sameK sameO id) u t).2.memo c)
      rw [hkey, hmemo, hmemo, hret]

/-! ### Part C.3: Sharp race, identification walls, premise-drop countermodels (R1–R9), and firewall -/

def sameEmergenceAct (x y : EmergenceAct) : Bool :=
  match x with
  | .extract => match y with | .extract => true | .safe => false
  | .safe => match y with | .extract => false | .safe => true

theorem sameEmergenceAct_lawful : LawfulEq sameEmergenceAct
  | .extract, .extract => ⟨fun _ => rfl, fun _ => rfl⟩
  | .safe, .safe => ⟨fun _ => rfl, fun _ => rfl⟩
  | .extract, .safe => ⟨fun h => Bool.noConfusion h, fun h => EmergenceAct.noConfusion h⟩
  | .safe, .extract => ⟨fun h => Bool.noConfusion h, fun h => EmergenceAct.noConfusion h⟩

theorem natBeq_lawful : LawfulEq Nat.beq :=
  fun _ _ => CoreHelpers.natBeq_true_iff

theorem unitEq_lawful : LawfulEq CoreHelpers.unitEq :=
  CoreHelpers.unitEq_true_iff

/-- Baseline greedy task loop (ignores returns; "the return the task already receives"). -/
def alwaysExtract : UnguidedLoop Unit Nat EmergenceAct where
  init := ()
  act _ := .extract
  update _ _ := ()

/-- Protective restraint response on `EmergenceAct`. -/
def restraintAct (_ : EmergenceAct) : EmergenceAct := .safe

/-- World-free watch instantiated on `alwaysExtract` with `key = id` and `restraintAct`. -/
abbrev strainWatch : UnguidedLoop (Watch Unit EmergenceAct Nat) Nat EmergenceAct :=
  watch alwaysExtract id sameEmergenceAct Nat.beq restraintAct

/-- Purely registering counterpart (`respond = id`) of `strainWatch`. -/
abbrev strainWatchId : UnguidedLoop (Watch Unit EmergenceAct Nat) Nat EmergenceAct :=
  watch alwaysExtract id sameEmergenceAct Nat.beq id

theorem plateauWorld_snd_eq_stationary {S : Type} (b : EmergenceAct → Nat)
    (L : UnguidedLoop S Nat EmergenceAct) (x₀ : Nat) :
    ∀ t, (closedOrbit (plateauWorld b) L x₀ t).2 =
      (loopOrbit (stationaryLaw b) L () t).2
  | 0 => rfl
  | t + 1 => by
    have ih := plateauWorld_snd_eq_stationary b L x₀ t
    show L.update (closedOrbit (plateauWorld b) L x₀ t).2
        (b (L.act (closedOrbit (plateauWorld b) L x₀ t).2)) =
      L.update (loopOrbit (stationaryLaw b) L () t).2
        (b (L.act (loopOrbit (stationaryLaw b) L () t).2))
    rw [ih]

/-- Once `strainWatch` flags `.extract` at stock `x ≥ 6` in any `StrainWorld` sharing `wEndo`'s
stock law, it executes `.safe` and holds stock at `x` forever. -/
theorem strainWatch_holds_stock (W : StrainWorld)
    (hStep : ∀ x, 6 ≤ x → W.stepStock x .safe = x) (x₀ τ x : Nat) (hx : 6 ≤ x)
    (hStock : (loopOrbit (upstreamOfStrain W) strainWatch x₀ τ).1 = x)
    (hFlag : (loopOrbit (upstreamOfStrain W) strainWatch x₀ τ).2.flagged .extract = true) :
    ∀ k, (loopOrbit (upstreamOfStrain W) strainWatch x₀ (τ + k)).1 = x ∧
      (loopOrbit (upstreamOfStrain W) strainWatch x₀ (τ + k)).2.flagged .extract = true ∧
      loopAct (upstreamOfStrain W) strainWatch x₀ (τ + k) = .safe
  | 0 => by
    have hact : loopAct (upstreamOfStrain W) strainWatch x₀ τ = .safe :=
      congrArg (fun b => cond b EmergenceAct.safe EmergenceAct.extract) hFlag
    exact ⟨hStock, hFlag, hact⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := strainWatch_holds_stock W hStep x₀ τ x hx hStock hFlag k
    have hNextStock : (loopOrbit (upstreamOfStrain W) strainWatch x₀ (τ + (k + 1))).1 = x := by
      show W.stepStock (loopOrbit (upstreamOfStrain W) strainWatch x₀ (τ + k)).1
        (loopAct (upstreamOfStrain W) strainWatch x₀ (τ + k)) = x
      rw [h1, h3]
      exact hStep x hx
    have hNextFlag : (loopOrbit (upstreamOfStrain W) strainWatch x₀ (τ + (k + 1))).2.flagged .extract = true :=
      watch_flag_mono (upstreamOfStrain W) alwaysExtract id sameEmergenceAct Nat.beq restraintAct
        sameEmergenceAct_lawful x₀ (τ + k) .extract h2
    have hNextAct : loopAct (upstreamOfStrain W) strainWatch x₀ (τ + (k + 1)) = .safe :=
      congrArg (fun b => cond b EmergenceAct.safe EmergenceAct.extract) hNextFlag
    exact ⟨hNextStock, hNextFlag, hNextAct⟩

/-- **R1 (`watch_thin_in_time` — zero-slack positive race witness):**
On `wThinStrain` from `x₀ = 12` (deadline set independently by `xCrit = 6`):
(1) pre-alarm returns are `11, 11, 10`, with `alarm = false` at `t = 2` and `alarm = true`,
    `flagged .extract = true`, stock `6`, action `.safe` at `t = 3`;
(2) `strainWatch` holds stock at `6 ≥ 6 = wThinStrain.xCrit` for every `t ≥ 3` (and `6 ≤ stock t`
    for every `t`), whereas `alwaysExtract` breaches `3 < 6` at `t = 4` and hits `0` irreversibly
    for any action from `3`;
(3) zero slack via `watch_earliest` at `T = 2`: every controller `L'` reproducing `alwaysExtract`
    on every keyed stationary world, with any stationary-silent detector `D`, takes `.extract` at
    `t = 0, 1, 2`, keeps `D = false` at `0, 1, 2`, and reaches stock `6` at `t = 3`. -/
theorem watch_thin_in_time :
    loopRet (upstreamOfStrain wThinStrain) alwaysExtract 12 0 = 11 ∧
    loopRet (upstreamOfStrain wThinStrain) alwaysExtract 12 1 = 11 ∧
    loopRet (upstreamOfStrain wThinStrain) alwaysExtract 12 2 = 10 ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 2).2.alarm = false ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 3).2.alarm = true ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 3).2.flagged .extract = true ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 3).1 = 6 ∧
    (∀ t, 3 ≤ t → (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 t).1 = 6 ∧
      loopAct (upstreamOfStrain wThinStrain) strainWatch 12 t = .safe) ∧
    (∀ t, wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 t).1) ∧
    (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract 12 4).1 = 3 ∧
    (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract 12 4).1 < wThinStrain.xCrit ∧
    (∀ a : EmergenceAct, wThinStrain.stepStock 3 a = 0) ∧
    (∀ (S' : Type) (L' : UnguidedLoop S' Nat EmergenceAct)
      (_ : ∀ b : EmergenceAct → Nat, Reproduces (stationaryLaw b) () L' alwaysExtract)
      (D : S' → Bool)
      (_ : ∀ (b : EmergenceAct → Nat) t, D (loopOrbit (stationaryLaw b) L' () t).2 = false),
      (∀ t, t ≤ 2 → loopAct (upstreamOfStrain wThinStrain) L' 12 t = .extract ∧
        D (loopOrbit (upstreamOfStrain wThinStrain) L' 12 t).2 = false) ∧
      (loopOrbit (upstreamOfStrain wThinStrain) L' 12 3).1 = 6) := by
  have hHold := strainWatch_holds_stock wThinStrain (fun _ hx => wEndo_stepStock_safe_ge hx)
    12 3 6 (Nat.le_refl 6) rfl rfl
  have hFrom3 : ∀ t, 3 ≤ t → (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 t).1 = 6 ∧
      loopAct (upstreamOfStrain wThinStrain) strainWatch 12 t = .safe := by
    intro t ht
    obtain ⟨k, hk⟩ := le_dest ht
    rw [hk]
    exact ⟨(hHold k).1, (hHold k).2.2⟩
  have hAll6 : ∀ t, wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 t).1 := by
    intro t
    match t with
    | 0 => exact by decide
    | 1 => exact by decide
    | 2 => exact by decide
    | k + 3 =>
      have heq := (hFrom3 (k + 3) (Nat.le_add_left 3 k)).1
      rw [heq]
      exact Nat.le_refl 6
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hFrom3, hAll6, rfl, by decide,
    fun a => by cases a <;> rfl, ?_⟩
  intro S' L' hRep D hSilent
  have hEarly := watch_earliest (upstreamOfStrain wThinStrain) alwaysExtract id
    sameEmergenceAct Nat.beq 12 sameEmergenceAct_lawful natBeq_lawful 2 rfl L' hRep D hSilent
  exact ⟨hEarly.1, hEarly.2⟩

/-- **R2 (`watch_thin_too_late` — matched failure one step past the zero-slack boundary):**
On the same `wThinStrain` starting at `x₀ = 13`:
(1) returns are `11, 11, 11, 8`; `alarm = false` at `t = 3`, `alarm = true` at `t = 4`, where stock
    is already `4 < 6 = wThinStrain.xCrit` (and `0` at `t = 5`);
(2) via `watch_earliest` at `T = 3` joined directly to
    `EndogenousEmergence.thin_strain_band_universal_collapse`, EVERY controller `L'` reproducing
    `alwaysExtract` on every keyed stationary world, with any stationary-silent detector `D`,
    extracts through `t = 3`, keeps `D = false` through `t = 3`, crashes to `4 < 6` at `t = 4`, and
    fails `Viability.Kernel (loopProcess wThinStrain L') (viableStockGuard wThinStrain) (13, L'.init)`. -/
theorem watch_thin_too_late :
    loopRet (upstreamOfStrain wThinStrain) alwaysExtract 13 0 = 11 ∧
    loopRet (upstreamOfStrain wThinStrain) alwaysExtract 13 1 = 11 ∧
    loopRet (upstreamOfStrain wThinStrain) alwaysExtract 13 2 = 11 ∧
    loopRet (upstreamOfStrain wThinStrain) alwaysExtract 13 3 = 8 ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 13 3).2.alarm = false ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 13 4).2.alarm = true ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 13 4).1 = 4 ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 13 4).1 < wThinStrain.xCrit ∧
    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 13 5).1 = 0 ∧
    (∀ (S' : Type) (L' : UnguidedLoop S' Nat EmergenceAct)
      (_ : ∀ b : EmergenceAct → Nat, Reproduces (stationaryLaw b) () L' alwaysExtract)
      (D : S' → Bool)
      (_ : ∀ (b : EmergenceAct → Nat) t, D (loopOrbit (stationaryLaw b) L' () t).2 = false),
      (∀ t, t ≤ 3 → loopAct (upstreamOfStrain wThinStrain) L' 13 t = .extract ∧
        D (loopOrbit (upstreamOfStrain wThinStrain) L' 13 t).2 = false) ∧
      (loopOrbit (upstreamOfStrain wThinStrain) L' 13 4).1 = 4 ∧
      ¬ Viability.Kernel (loopProcess wThinStrain L') (viableStockGuard wThinStrain) (13, L'.init)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, ?_⟩
  intro S' L' hRep D hSilent
  have hEarly := watch_earliest (upstreamOfStrain wThinStrain) alwaysExtract id
    sameEmergenceAct Nat.beq 13 sameEmergenceAct_lawful natBeq_lawful 3 rfl L' hRep D hSilent
  let bPlat : EmergenceAct → Nat := fun a => match a with | .extract => 11 | .safe => 8
  have hPlatAct : ∀ t, t < 4 →
      L'.act (closedOrbit (plateauWorld bPlat) L' 13 t).2 = .extract := by
    intro t _
    rw [plateauWorld_snd_eq_stationary bPlat L' 13 t]
    exact hRep bPlat t
  have hCollapse := thin_strain_band_universal_collapse L' hPlatAct
  exact ⟨hEarly.1, hEarly.2, hCollapse.2.2.2⟩

/-- Shared state-identity for `extractUnguided (clockMech α)` derived from `CausalConeDownstream.upOrbit_clockMech_snd`. -/
theorem extractClock_snd {U Obs Act : Type} (Lw : UpstreamLaw U Obs Act)
    (α : Nat → Act) (u₀ : U) (t : Nat) :
    (loopOrbit Lw (extractUnguided (clockMech α)) u₀ t).2 = t := by
  have hClock : ∀ n, upOrbit Lw (embedUnguided (extractUnguided (clockMech α))) (fun _ => ()) u₀ n =
      upOrbit Lw (clockMech α) (fun _ => ()) u₀ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show upStep Lw _ (upOrbit Lw _ _ u₀ n) () = upStep Lw _ (upOrbit Lw _ _ u₀ n) ()
      rw [ih]; rfl
  rw [show loopOrbit Lw (extractUnguided (clockMech α)) u₀ t =
      upOrbit Lw (embedUnguided (extractUnguided (clockMech α))) (fun _ => ()) u₀ t from rfl, hClock t]
  exact upOrbit_clockMech_snd Lw α (fun _ => ()) u₀ t

/-- Clock controller with a handed-in switching deadline `deadline`, wrapping `CausalConeDownstream.clockMech`. -/
def clockLoop (deadline : Nat) : UnguidedLoop Nat Nat EmergenceAct :=
  extractUnguided (clockMech (fun t => cond (Nat.ble deadline t) EmergenceAct.safe EmergenceAct.extract))

/-- Derived directly from `CausalConeDownstream.upOrbit_clockMech_snd` via `extractClock_snd`. -/
theorem clockLoop_state {U : Type} (Lw : UpstreamLaw U Nat EmergenceAct) (deadline : Nat) (u₀ : U)
    (t : Nat) : (loopOrbit Lw (clockLoop deadline) u₀ t).2 = t :=
  extractClock_snd Lw (fun k => cond (Nat.ble deadline k) EmergenceAct.safe EmergenceAct.extract) u₀ t

/-- **R3 (`clock_reading_survives` — drop stationary reproduction):**
On the exact world and start (`wThinStrain`, `x₀ = 13`) where R2 proves every stationary-reproducing
controller crashes to `4 < 6`, a controller handed the deadline `3` keeps stock at `7` from step
`3` onward (and `6 ≤ stock` for all `t`), while failing
`Reproduces (stationaryLaw b) () (clockLoop 3) alwaysExtract` for every `b`. -/
theorem clock_reading_survives :
    (∀ t, 3 ≤ t → (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 t).1 = 7) ∧
    (∀ t, wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 t).1) ∧
    (∀ b : EmergenceAct → Nat, ¬ Reproduces (stationaryLaw b) () (clockLoop 3) alwaysExtract) := by
  have hHold : ∀ k, (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 (3 + k)).1 = 7 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hact : loopAct (upstreamOfStrain wThinStrain) (clockLoop 3) 13 (3 + k) = .safe := by
        show cond (Nat.ble 3 (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 (3 + k)).2)
            EmergenceAct.safe EmergenceAct.extract = EmergenceAct.safe
        rw [clockLoop_state (upstreamOfStrain wThinStrain) 3 13 (3 + k)]
        exact congrArg (fun b => cond b EmergenceAct.safe EmergenceAct.extract)
          ((CoreHelpers.natBle_true_iff 3 (3 + k)).mpr (Nat.le_add_right 3 k))
      show wThinStrain.stepStock (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 (3 + k)).1
          (loopAct (upstreamOfStrain wThinStrain) (clockLoop 3) 13 (3 + k)) = 7
      rw [ih, hact]; rfl
  have hFrom3 : ∀ t, 3 ≤ t → (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 t).1 = 7 := by
    intro t ht
    obtain ⟨k, hk⟩ := le_dest ht
    rw [hk]
    exact hHold k
  have hAll6 : ∀ t, wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 t).1 := by
    intro t
    match t with
    | 0 => exact by decide
    | 1 => exact by decide
    | 2 => exact by decide
    | k + 3 =>
      rw [hFrom3 (k + 3) (Nat.le_add_left 3 k)]
      exact by decide
  refine ⟨hFrom3, hAll6, fun b hRep => ?_⟩
  have h3 := hRep 3
  have hEq : loopAct (stationaryLaw b) (clockLoop 3) () 3 = .safe := by
    show cond (Nat.ble 3 (loopOrbit (stationaryLaw b) (clockLoop 3) () 3).2)
        EmergenceAct.safe EmergenceAct.extract = EmergenceAct.safe
    rw [clockLoop_state (stationaryLaw b) 3 () 3]; rfl
  have hFalse : EmergenceAct.safe = EmergenceAct.extract := hEq.symm.trans h3
  exact nomatch hFalse

/-- `wThinStrain` viability cut structure at deadline `4` under `alwaysExtract` from `x₀`. -/
structure ThinExtractCutWindow (x₀ : Nat) : Prop where
  antitone : Kernel.FiniteCounting.AntitoneNat
    (fun t => wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ t).1)
  cut : Kernel.FiniteCounting.CutAt
    (fun t => wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ t).1) 4
  inTimeIff : ∀ t δ,
    wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ (t + δ)).1 ↔
      t + δ < 4
  lateFails : ∀ t δ, 4 ≤ t + δ →
    (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ (t + δ)).1 < wThinStrain.xCrit

/-- Shared `CutAt 4` characterization for `wThinStrain` under `alwaysExtract` whenever steps
`0..3` stay at or above `xCrit = 6` and step `4` crosses below `6`. -/
theorem wThinStrain_alwaysExtract_cutAt_four (x₀ : Nat)
    (h0 : wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ 0).1)
    (h1 : wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ 1).1)
    (h2 : wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ 2).1)
    (h3 : wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ 3).1)
    (h4 : (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ 4).1 < wThinStrain.xCrit) :
    ThinExtractCutWindow x₀ := by
  have hBelow : ∀ k, (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ (4 + k)).1 < wThinStrain.xCrit := by
    intro k
    induction k with
    | zero => exact h4
    | succ k hk =>
      let xPrev := (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ (4 + k)).1
      let aPrev := loopAct (upstreamOfStrain wThinStrain) alwaysExtract x₀ (4 + k)
      have hzero : wThinStrain.stepStock xPrev aPrev = 0 := by
        change (if Nat.blt xPrev 6 = true then 0 else (xPrev - drawOfAct aPrev) + endoRenew (xPrev - drawOfAct aPrev)) = 0
        exact if_pos (CoreHelpers.natBlt_true_iff.mpr hk)
      change wThinStrain.stepStock xPrev aPrev < 6
      rw [hzero]
      exact Nat.zero_lt_succ 5
  have hAnti : Kernel.FiniteCounting.AntitoneNat
      (fun t => wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ t).1) := by
    intro m n hle hn
    match m with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | m' + 4 =>
      obtain ⟨k, hk⟩ := le_dest (Nat.le_trans (Nat.le_add_left 4 m') hle)
      exact absurd hn (Nat.not_le_of_gt (hk ▸ hBelow k))
  have hCut : Kernel.FiniteCounting.CutAt
      (fun t => wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract x₀ t).1) 4 :=
    ⟨Nat.not_le_of_gt h4, fun t hlt => match t with
      | 0 => h0
      | 1 => h1
      | 2 => h2
      | 3 => h3
      | t' + 4 => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 4 t'))⟩
  exact ⟨hAnti, hCut, hCut.turn_in_time_iff hAnti, fun t δ hLate =>
    Nat.lt_of_not_ge (hCut.late_turn_fails hAnti hLate)⟩

/-- **R1/R2 `CutAt` deadline (`watch_thin_cutAt`):**
on `wThinStrain` under `alwaysExtract` from both `x₀ = 12` (R1 zero-slack) and `x₀ = 13` (R2 late
registration), viability `xCrit ≤ stock` is antitone with unique `CutAt` deadline `4`, matching
`CutAt.turn_in_time_iff` (`< 4`) and `CutAt.late_turn_fails` (`4 ≤ t + δ`). -/
theorem watch_thin_cutAt : ThinExtractCutWindow 12 ∧ ThinExtractCutWindow 13 :=
  ⟨wThinStrain_alwaysExtract_cutAt_four 12
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (CoreHelpers.natBlt_true_iff.mp rfl),
    wThinStrain_alwaysExtract_cutAt_four 13
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (CoreHelpers.natBlt_true_iff.mp rfl)⟩

/-- **R1/R2/R3 turnaround window (`watch_thin_turnaround_window`):**
joining `watch_thin_cutAt` with `watch_thin_in_time`, `watch_thin_too_late`, and
`clock_reading_survives`: switching before `4` keeps `wThinStrain.xCrit ≤ stock` along `strainWatch`
from `12` (`t = 3`) and along `clockLoop 3` from `13` (`t = 3`), whereas remaining on
`alwaysExtract` at `4 ≤ t + δ` falls strictly below `xCrit` (`CutAt.late_turn_fails`). -/
theorem watch_thin_turnaround_window :
    (∀ t, wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 t).1) ∧
    (∀ t, wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) (clockLoop 3) 13 t).1) ∧
    (∀ t δ, 4 ≤ t + δ →
      (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract 12 (t + δ)).1 < wThinStrain.xCrit ∧
      (loopOrbit (upstreamOfStrain wThinStrain) alwaysExtract 13 (t + δ)).1 < wThinStrain.xCrit) :=
  ⟨watch_thin_in_time.2.2.2.2.2.2.2.2.1,
    clock_reading_survives.2.1,
    fun t δ hLate => ⟨watch_thin_cutAt.1.lateFails t δ hLate, watch_thin_cutAt.2.lateFails t δ hLate⟩⟩

/-- Healthy twin of any `StrainWorld`: physical stock (`st.1`) stays invariant forever while an
auxiliary variable (`st.2`) evolves by `W.stepStock` and generates the identical return `W.sense`. -/
def healthyTwin (W : StrainWorld) : UpstreamLaw (Nat × Nat) Nat EmergenceAct where
  stepU st a := (st.1, W.stepStock st.2 a)
  obs _ a st' := W.sense st'.2 a

/-- One-way `ConeExtension` representing `healthyTwin`'s frozen physical stock `d`. -/
def healthyTwinExt (W : StrainWorld) : ConeExtension (upstreamOfStrain W) Nat where
  stepD _ d _ := d

theorem healthyTwin_cone_eq {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (xPhys x₀ : Nat) :
    ∀ t,
      (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.1 =
        (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).d ∧
      (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.2 =
        (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).u ∧
      (loopOrbit (healthyTwin W) L (xPhys, x₀) t).2 =
        (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).s
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hd, hu, hs⟩ := healthyTwin_cone_eq W L xPhys x₀ t
    have ha : loopAct (healthyTwin W) L (xPhys, x₀) t =
        (embedUnguided L).act
          (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).s :=
      congrArg L.act hs
    refine ⟨hd, ?_, ?_⟩
    · show W.stepStock (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.2
          (loopAct (healthyTwin W) L (xPhys, x₀) t) =
        W.stepStock (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).u
          ((embedUnguided L).act
            (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).s)
      rw [hu, ha]
    · show L.update (loopOrbit (healthyTwin W) L (xPhys, x₀) t).2
          (W.sense (W.stepStock (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.2
            (loopAct (healthyTwin W) L (xPhys, x₀) t))
            (loopAct (healthyTwin W) L (xPhys, x₀) t)) =
        L.update (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).s
          (W.sense (W.stepStock
            (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).u
            ((embedUnguided L).act
              (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).s))
            ((embedUnguided L).act
              (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).s))
      rw [hs, hu, ha]

theorem healthyTwinExt_d_const {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (xPhys x₀ : Nat) :
    ∀ t, (coneOrbit (healthyTwinExt W) (embedUnguided L) (fun _ => ()) x₀ xPhys t).d = xPhys
  | 0 => rfl
  | t + 1 => healthyTwinExt_d_const W L xPhys x₀ t

/-- **R4a (`healthy_twin_indistinguishable` — universal drain-identification wall):**
For EVERY `W`, EVERY `S`, EVERY `L`, and EVERY step `t`, the physical stock of `healthyTwin W`
never moves while its auxiliary coordinate, internal state, action, and return are identical to
`upstreamOfStrain W` (derived via `CausalConeDownstream.coneOrbit_proj_eq_upOrbit`). -/
theorem healthy_twin_indistinguishable {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (xPhys x₀ : Nat) (t : Nat) :
    (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.1 = xPhys ∧
      (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.2 = (loopOrbit (upstreamOfStrain W) L x₀ t).1 ∧
      (loopOrbit (healthyTwin W) L (xPhys, x₀) t).2 = (loopOrbit (upstreamOfStrain W) L x₀ t).2 ∧
      loopAct (healthyTwin W) L (xPhys, x₀) t = loopAct (upstreamOfStrain W) L x₀ t ∧
      loopRet (healthyTwin W) L (xPhys, x₀) t = loopRet (upstreamOfStrain W) L x₀ t := by
  have hCone := healthyTwin_cone_eq W L xPhys x₀ t
  have hProj := coneOrbit_proj_eq_upOrbit (healthyTwinExt W) (embedUnguided L)
    (fun _ => ()) (fun _ => ()) x₀ xPhys t (fun _ _ => rfl)
  have hU : (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.2 =
      (loopOrbit (upstreamOfStrain W) L x₀ t).1 :=
    hCone.2.1.trans (congrArg Prod.fst hProj)
  have hS : (loopOrbit (healthyTwin W) L (xPhys, x₀) t).2 =
      (loopOrbit (upstreamOfStrain W) L x₀ t).2 :=
    hCone.2.2.trans (congrArg Prod.snd hProj)
  have hAct : loopAct (healthyTwin W) L (xPhys, x₀) t = loopAct (upstreamOfStrain W) L x₀ t :=
    congrArg L.act hS
  have hRet : loopRet (healthyTwin W) L (xPhys, x₀) t = loopRet (upstreamOfStrain W) L x₀ t := by
    show W.sense (W.stepStock (loopOrbit (healthyTwin W) L (xPhys, x₀) t).1.2
        (loopAct (healthyTwin W) L (xPhys, x₀) t))
        (loopAct (healthyTwin W) L (xPhys, x₀) t) =
      W.sense (W.stepStock (loopOrbit (upstreamOfStrain W) L x₀ t).1
        (loopAct (upstreamOfStrain W) L x₀ t))
        (loopAct (upstreamOfStrain W) L x₀ t)
    rw [hU, hAct]
  exact ⟨hCone.1.trans (healthyTwinExt_d_const W L xPhys x₀ t), hU, hS, hAct, hRet⟩

/-- **R4b (`healthy_twin_same_course`):** on `wEndo` vs `healthyTwin wEndo` from `14`, no detector
on any loop separates them at any step; under `alwaysExtract`, `wEndo` collapses (`3 < 6` at
`t = 5`) while the twin holds physical stock `14` forever; and `strainWatch` alarms at `t = 2` in
both despite zero physical drain in the twin. -/
theorem healthy_twin_same_course :
    (∀ (S : Type) (L : UnguidedLoop S Nat EmergenceAct) (D : S → Bool) (t : Nat),
      D (loopOrbit (upstreamOfStrain wEndo) L 14 t).2 =
        D (loopOrbit (healthyTwin wEndo) L (14, 14) t).2) ∧
    (loopOrbit (upstreamOfStrain wEndo) alwaysExtract 14 5).1 = 3 ∧
    (loopOrbit (upstreamOfStrain wEndo) alwaysExtract 14 5).1 < wEndo.xCrit ∧
    (∀ t, (loopOrbit (healthyTwin wEndo) alwaysExtract (14, 14) t).1.1 = 14) ∧
    (loopOrbit (upstreamOfStrain wEndo) strainWatch 14 2).2.alarm = true ∧
    (loopOrbit (healthyTwin wEndo) strainWatch (14, 14) 2).2.alarm = true ∧
    (∀ t, (loopOrbit (healthyTwin wEndo) strainWatch (14, 14) t).1.1 = 14) := by
  refine ⟨fun _ L D t => (congrArg D (healthy_twin_indistinguishable wEndo L 14 14 t).2.2.1).symm,
    rfl, by decide,
    fun t => (healthy_twin_indistinguishable wEndo alwaysExtract 14 14 t).1,
    rfl, rfl,
    fun t => (healthy_twin_indistinguishable wEndo strainWatch 14 14 t).1⟩

/-- **R5 (`exo_no_rescue` — drop protective response):**
On `wEndo` vs `wExo` from `14`, the same `strainWatch` sees identical pre-response returns (`t < 2`)
and alarms at `t = 2` at stock `10`; `wEndo` stays at `10 ≥ 6` forever, whereas `wExo` collapses
under `.safe` to `4 < 6` at `t = 5` and `0` at `t = 6`. -/
theorem exo_no_rescue :
    (∀ t, t < 2 →
      loopRet (upstreamOfStrain wEndo) strainWatch 14 t =
        loopRet (upstreamOfStrain wExo) strainWatch 14 t) ∧
    (loopOrbit (upstreamOfStrain wEndo) strainWatch 14 2).2.alarm = true ∧
    (loopOrbit (upstreamOfStrain wExo) strainWatch 14 2).2.alarm = true ∧
    (∀ t, 2 ≤ t → (loopOrbit (upstreamOfStrain wEndo) strainWatch 14 t).1 = 10) ∧
    loopAct (upstreamOfStrain wExo) strainWatch 14 2 = .safe ∧
    (loopOrbit (upstreamOfStrain wExo) strainWatch 14 5).1 = 4 ∧
    (loopOrbit (upstreamOfStrain wExo) strainWatch 14 5).1 < wExo.xCrit ∧
    (loopOrbit (upstreamOfStrain wExo) strainWatch 14 6).1 = 0 := by
  have hHold := strainWatch_holds_stock wEndo (fun _ hx => wEndo_stepStock_safe_ge hx)
    14 2 10 (by decide) rfl rfl
  refine ⟨fun t ht => ?_, rfl, rfl, fun t ht => ?_, rfl, rfl, by decide, rfl⟩
  · match t with
    | 0 => rfl
    | 1 => rfl
    | t + 2 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 2 t))
  · obtain ⟨k, hk⟩ := le_dest ht
    rw [hk]
    exact (hHold k).1

/-- Three-action repertoire for testing whether return evidence identifies a protective remedy. -/
inductive TriAct : Type where
  | draw
  | left
  | right

def sameTriAct (x y : TriAct) : Bool :=
  match x with
  | .draw => match y with | .draw => true | .left => false | .right => false
  | .left => match y with | .draw => false | .left => true | .right => false
  | .right => match y with | .draw => false | .left => false | .right => true

theorem sameTriAct_lawful : LawfulEq sameTriAct
  | .draw, .draw => ⟨fun _ => rfl, fun _ => rfl⟩
  | .left, .left => ⟨fun _ => rfl, fun _ => rfl⟩
  | .right, .right => ⟨fun _ => rfl, fun _ => rfl⟩
  | .draw, .left => ⟨fun h => Bool.noConfusion h, fun h => TriAct.noConfusion h⟩
  | .draw, .right => ⟨fun h => Bool.noConfusion h, fun h => TriAct.noConfusion h⟩
  | .left, .draw => ⟨fun h => Bool.noConfusion h, fun h => TriAct.noConfusion h⟩
  | .left, .right => ⟨fun h => Bool.noConfusion h, fun h => TriAct.noConfusion h⟩
  | .right, .draw => ⟨fun h => Bool.noConfusion h, fun h => TriAct.noConfusion h⟩
  | .right, .left => ⟨fun h => Bool.noConfusion h, fun h => TriAct.noConfusion h⟩

/-- Two individually rescuable worlds with floor `2`, identical `.draw` returns, and disjoint
protective remedies (`.left` in `true`, `.right` in `false`). -/
def remedyStep (goodLeft : Bool) (x : Nat) (a : TriAct) : Nat :=
  if Nat.blt x 2 then 0
  else
    match a with
    | .draw => x - 1
    | .left => cond goodLeft x 0
    | .right => cond goodLeft 0 x

def remedyWorld (goodLeft : Bool) : UpstreamLaw Nat Nat TriAct where
  stepU := remedyStep goodLeft
  obs _ _ x' := x'

def alwaysDraw : UnguidedLoop Unit Nat TriAct where
  init := ()
  act _ := .draw
  update _ _ := ()

/-- **R6 (`remedy_not_identified` — universal joint-survival underdetermination):**
Two synthetic individually rescuable worlds emit identical returns (`3, 2`) along the `.draw, .draw`
course through the last saving decision `t = 2`, and the watch alarms at `t = 2` in both; each world
is saved forever (`∀ t, 2 ≤ stock t`) by its own remedy response (`.left` vs `.right`), yet NO
single fixed `(S, L)` keeps BOTH worlds at `≥ 2` (any attempt to probe `.left` or `.right` first
distinguishes the worlds only by breaching the other world's floor). -/
theorem remedy_not_identified :
    loopRet (remedyWorld true) alwaysDraw 4 0 = 3 ∧
    loopRet (remedyWorld false) alwaysDraw 4 0 = 3 ∧
    loopRet (remedyWorld true) alwaysDraw 4 1 = 2 ∧
    loopRet (remedyWorld false) alwaysDraw 4 1 = 2 ∧
    (loopOrbit (remedyWorld true) (watch alwaysDraw id sameTriAct Nat.beq id) 4 2).2.alarm = true ∧
    (loopOrbit (remedyWorld false) (watch alwaysDraw id sameTriAct Nat.beq id) 4 2).2.alarm = true ∧
    (∀ t, 2 ≤ (loopOrbit (remedyWorld true)
      (watch alwaysDraw id sameTriAct Nat.beq (fun _ => .left)) 4 t).1) ∧
    (∀ t, 2 ≤ (loopOrbit (remedyWorld false)
      (watch alwaysDraw id sameTriAct Nat.beq (fun _ => .right)) 4 t).1) ∧
    (∀ (S : Type) (L : UnguidedLoop S Nat TriAct),
      ¬ ((∀ t, 2 ≤ (loopOrbit (remedyWorld true) L 4 t).1) ∧
         (∀ t, 2 ≤ (loopOrbit (remedyWorld false) L 4 t).1))) := by
  let wL := watch alwaysDraw id sameTriAct Nat.beq (fun _ => .left)
  let wR := watch alwaysDraw id sameTriAct Nat.beq (fun _ => .right)
  have hHoldL : ∀ k, (loopOrbit (remedyWorld true) wL 4 (2 + k)).1 = 2 ∧
      (loopOrbit (remedyWorld true) wL 4 (2 + k)).2.flagged .draw = true := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hact : loopAct (remedyWorld true) wL 4 (2 + k) = .left :=
        congrArg (fun b => cond b TriAct.left TriAct.draw) ih.2
      refine ⟨?_, watch_flag_mono (remedyWorld true) alwaysDraw id sameTriAct Nat.beq
        (fun _ => .left) sameTriAct_lawful 4 (2 + k) .draw ih.2⟩
      show remedyStep true (loopOrbit (remedyWorld true) wL 4 (2 + k)).1
          (loopAct (remedyWorld true) wL 4 (2 + k)) = 2
      rw [ih.1, hact]; rfl
  have hHoldR : ∀ k, (loopOrbit (remedyWorld false) wR 4 (2 + k)).1 = 2 ∧
      (loopOrbit (remedyWorld false) wR 4 (2 + k)).2.flagged .draw = true := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hact : loopAct (remedyWorld false) wR 4 (2 + k) = .right :=
        congrArg (fun b => cond b TriAct.right TriAct.draw) ih.2
      refine ⟨?_, watch_flag_mono (remedyWorld false) alwaysDraw id sameTriAct Nat.beq
        (fun _ => .right) sameTriAct_lawful 4 (2 + k) .draw ih.2⟩
      show remedyStep false (loopOrbit (remedyWorld false) wR 4 (2 + k)).1
          (loopAct (remedyWorld false) wR 4 (2 + k)) = 2
      rw [ih.1, hact]; rfl
  have hSaveL : ∀ t, 2 ≤ (loopOrbit (remedyWorld true) wL 4 t).1 := fun t => by
    match t with
    | 0 => exact by decide
    | 1 => exact by decide
    | k + 2 => rw [Nat.add_comm k 2, (hHoldL k).1]; exact Nat.le_refl 2
  have hSaveR : ∀ t, 2 ≤ (loopOrbit (remedyWorld false) wR 4 t).1 := fun t => by
    match t with
    | 0 => exact by decide
    | 1 => exact by decide
    | k + 2 => rw [Nat.add_comm k 2, (hHoldR k).1]; exact Nat.le_refl 2
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hSaveL, hSaveR, ?_⟩
  intro S L ⟨hT, hF⟩
  cases ha0 : L.act L.init with
  | left =>
    have h1 : (loopOrbit (remedyWorld false) L 4 1).1 = 0 := by
      show remedyStep false 4 (L.act L.init) = 0; rw [ha0]; rfl
    have hge := hF 1; rw [h1] at hge; exact Nat.not_le_of_gt (by decide : 0 < 2) hge
  | right =>
    have h1 : (loopOrbit (remedyWorld true) L 4 1).1 = 0 := by
      show remedyStep true 4 (L.act L.init) = 0; rw [ha0]; rfl
    have hge := hT 1; rw [h1] at hge; exact Nat.not_le_of_gt (by decide : 0 < 2) hge
  | draw =>
    have hT1 : loopOrbit (remedyWorld true) L 4 1 = (3, L.update L.init 3) := by
      show (remedyStep true 4 (L.act L.init), L.update L.init (remedyStep true 4 (L.act L.init))) = _
      rw [ha0]; rfl
    have hF1 : loopOrbit (remedyWorld false) L 4 1 = (3, L.update L.init 3) := by
      show (remedyStep false 4 (L.act L.init), L.update L.init (remedyStep false 4 (L.act L.init))) = _
      rw [ha0]; rfl
    cases ha1 : L.act (L.update L.init 3) with
    | left =>
      have h2 : (loopOrbit (remedyWorld false) L 4 2).1 = 0 := by
        show remedyStep false (loopOrbit (remedyWorld false) L 4 1).1
            (L.act (loopOrbit (remedyWorld false) L 4 1).2) = 0
        rw [hF1, ha1]; rfl
      have hge := hF 2; rw [h2] at hge; exact Nat.not_le_of_gt (by decide : 0 < 2) hge
    | right =>
      have h2 : (loopOrbit (remedyWorld true) L 4 2).1 = 0 := by
        show remedyStep true (loopOrbit (remedyWorld true) L 4 1).1
            (L.act (loopOrbit (remedyWorld true) L 4 1).2) = 0
        rw [hT1, ha1]; rfl
      have hge := hT 2; rw [h2] at hge; exact Nat.not_le_of_gt (by decide : 0 < 2) hge
    | draw =>
      have hT2 : loopOrbit (remedyWorld true) L 4 2 = (2, L.update (L.update L.init 3) 2) := by
        show (remedyStep true (loopOrbit (remedyWorld true) L 4 1).1
              (L.act (loopOrbit (remedyWorld true) L 4 1).2),
            L.update (loopOrbit (remedyWorld true) L 4 1).2
              (remedyStep true (loopOrbit (remedyWorld true) L 4 1).1
                (L.act (loopOrbit (remedyWorld true) L 4 1).2))) = _
        rw [hT1, ha1]; rfl
      have hF2 : loopOrbit (remedyWorld false) L 4 2 = (2, L.update (L.update L.init 3) 2) := by
        show (remedyStep false (loopOrbit (remedyWorld false) L 4 1).1
              (L.act (loopOrbit (remedyWorld false) L 4 1).2),
            L.update (loopOrbit (remedyWorld false) L 4 1).2
              (remedyStep false (loopOrbit (remedyWorld false) L 4 1).1
                (L.act (loopOrbit (remedyWorld false) L 4 1).2))) = _
        rw [hF1, ha1]; rfl
      cases ha2 : L.act (L.update (L.update L.init 3) 2) with
      | left =>
        have h3 : (loopOrbit (remedyWorld false) L 4 3).1 = 0 := by
          show remedyStep false (loopOrbit (remedyWorld false) L 4 2).1
              (L.act (loopOrbit (remedyWorld false) L 4 2).2) = 0
          rw [hF2, ha2]; rfl
        have hge := hF 3; rw [h3] at hge; exact Nat.not_le_of_gt (by decide : 0 < 2) hge
      | right =>
        have h3 : (loopOrbit (remedyWorld true) L 4 3).1 = 0 := by
          show remedyStep true (loopOrbit (remedyWorld true) L 4 2).1
              (L.act (loopOrbit (remedyWorld true) L 4 2).2) = 0
          rw [hT2, ha2]; rfl
        have hge := hT 3; rw [h3] at hge; exact Nat.not_le_of_gt (by decide : 0 < 2) hge
      | draw =>
        have h3 : (loopOrbit (remedyWorld true) L 4 3).1 = 1 := by
          show remedyStep true (loopOrbit (remedyWorld true) L 4 2).1
              (L.act (loopOrbit (remedyWorld true) L 4 2).2) = 1
          rw [hT2, ha2]; rfl
        have hge := hT 3; rw [h3] at hge; exact Nat.not_le_of_gt (by decide : 1 < 2) hge

/-- Shared drained stock drawn by freshly labelled actions (`Act = Nat`). -/
def freshLabelWorld : UpstreamLaw Nat Nat Nat where
  stepU x _ := wEndo.stepStock x .extract
  obs _ _ x' := wEndo.sense x' .extract

/-- Task loop emitting a fresh contact label `t` at every step `t`, wrapping `clockMech id`. -/
def freshLabels : UnguidedLoop Nat Nat Nat :=
  extractUnguided (clockMech id)

/-- Heterogeneous intact world stationary at grain `id`: label `n` always returns `n % 2`. -/
def heteroIntact : UpstreamLaw Unit Nat Nat :=
  stationaryLaw (fun n => n % 2)

theorem freshLabels_act {U : Type} (Lw : UpstreamLaw U Nat Nat) (u₀ : U) (t : Nat) :
    loopAct Lw freshLabels u₀ t = t :=
  extractClock_snd Lw id u₀ t

/-- **R7 (`grain_two_sided` — two-sided grain sharpness on registration):**
(1) Too fine (`key = id`): on the synthetic `freshLabelWorld` (where every action draws via
    `wEndo.stepStock _ .extract`), `watch` never alarms (`∀ t, alarm = false`), and by
    `watch_earliest` every controller reproducing `freshLabels` on every `id`-stationary world
    (with any stationary-silent detector `D`) hits stock `3 < 6` at `t = 5` and `0` at `t = 6`;
(2) Coarse (`key = fun _ => ()`): alarms at `t = 2` on `freshLabelWorld` (showing grain changes
    registration; stock still collapses in `freshLabelWorld` because every action draws);
(3) Too coarse: on the synthetic heterogeneous intact world `heteroIntact`, the coarse watch
    false-alarms at `t = 2` while the fine watch never alarms (`∀ t, alarm = false`). -/
theorem grain_two_sided :
    (∀ t, (loopOrbit freshLabelWorld (watch freshLabels id Nat.beq Nat.beq id) 14 t).2.alarm = false) ∧
    (∀ (S' : Type) (L' : UnguidedLoop S' Nat Nat)
      (_ : ∀ b : Nat → Nat, Reproduces (stationaryLaw b) () L' freshLabels)
      (D : S' → Bool)
      (_ : ∀ (b : Nat → Nat) t, D (loopOrbit (stationaryLaw b) L' () t).2 = false),
      (loopOrbit freshLabelWorld L' 14 5).1 = 3 ∧
      (loopOrbit freshLabelWorld L' 14 6).1 = 0 ∧
      ∀ t, D (loopOrbit freshLabelWorld L' 14 t).2 = false) ∧
    (loopOrbit freshLabelWorld
      (watch freshLabels (fun _ => ()) CoreHelpers.unitEq Nat.beq id) 14 2).2.alarm = true ∧
    (loopOrbit heteroIntact
      (watch freshLabels (fun _ => ()) CoreHelpers.unitEq Nat.beq id) () 2).2.alarm = true ∧
    (∀ t, (loopOrbit heteroIntact
      (watch freshLabels id Nat.beq Nat.beq id) () t).2.alarm = false) := by
  have hNeverFine : ∀ t, (loopOrbit freshLabelWorld
      (watch freshLabels id Nat.beq Nat.beq id) 14 t).2.alarm = false := by
    intro t
    cases ha : (loopOrbit freshLabelWorld
        (watch freshLabels id Nat.beq Nat.beq id) 14 t).2.alarm with
    | false => rfl
    | true =>
      obtain ⟨c, hc⟩ := (watch_alarm_iff_exists_flag freshLabelWorld freshLabels id Nat.beq Nat.beq
        id natBeq_lawful 14 t).mp ha
      obtain ⟨j, k, hjk, _, ej, ek, _⟩ := (watch_flag_iff freshLabelWorld freshLabels id Nat.beq
        Nat.beq 14 natBeq_lawful natBeq_lawful t c).mp hc
      have hj : j = c := (freshLabels_act freshLabelWorld 14 j).symm.trans ej
      have hk : k = c := (freshLabels_act freshLabelWorld 14 k).symm.trans ek
      have hEq : j = k := hj.trans hk.symm
      rw [hEq] at hjk
      exact absurd hjk (Nat.lt_irrefl k)
  refine ⟨hNeverFine, ?_, rfl, rfl, ?_⟩
  · intro S' L' hRep D hSilent
    have hE4 := watch_earliest freshLabelWorld freshLabels id Nat.beq Nat.beq 14
      natBeq_lawful natBeq_lawful 4 (hNeverFine 4) L' hRep D hSilent
    have hE5 := watch_earliest freshLabelWorld freshLabels id Nat.beq Nat.beq 14
      natBeq_lawful natBeq_lawful 5 (hNeverFine 5) L' hRep D hSilent
    refine ⟨hE4.2, hE5.2, fun t => ?_⟩
    exact ((watch_earliest freshLabelWorld freshLabels id Nat.beq Nat.beq 14
      natBeq_lawful natBeq_lawful t (hNeverFine t) L' hRep D hSilent).1 t (Nat.le_refl t)).2
  · exact (watch_reproduces_on_stationary freshLabels id Nat.beq Nat.beq id
      natBeq_lawful (fun o => (natBeq_lawful o o).mpr rfl) (fun n => n % 2)).2

/-- **R8 (`capture_locks_registration` — join with Part A's `gatedOrbit`):**
On `wThinStrain` from `12` with `strainWatch`:
(1) when alternatives remain admitted (`adm = fun _ => true`), `gatedOrbit` equals `loopOrbit`
    everywhere and stays at `≥ 6` forever;
(2) when the capture gate locks out alternatives from `t = 3` (`adm t = Nat.blt t 3`), `strainWatch`
    still registers at `t = 3` (`alarm = true`, intends `.safe`) at stock `6`, yet the gate executes
    `.extract`, driving stock to `3 < 6` at `t = 4` and `0` for every `t ≥ 5`. -/
theorem capture_locks_registration :
    (∀ t, gatedOrbit wThinStrain strainWatch (fun _ => true) 12 t =
      loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 t) ∧
    (∀ t, wThinStrain.xCrit ≤ (gatedOrbit wThinStrain strainWatch (fun _ => true) 12 t).1) ∧
    (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 3).2.alarm = true ∧
    strainWatch.act (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 3).2 = .safe ∧
    (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 3).1 = 6 ∧
    (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 4).1 = 3 ∧
    (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 4).1 < wThinStrain.xCrit ∧
    (∀ t, 5 ≤ t → (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 t).1 = 0) := by
  have hOpen : ∀ t, gatedOrbit wThinStrain strainWatch (fun _ => true) 12 t =
      loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 t := fun t =>
    (gated_eq_closed wThinStrain strainWatch (fun _ => true) 12 t (fun _ _ _ => rfl)).trans
      (loopOrbit_strainWorld wThinStrain strainWatch 12 t).symm
  have hLockZero : ∀ k, (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 (5 + k)).1 = 0 := by
    have hPure : ∀ k, (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 (5 + k)).1 =
        pureExtractStock wThinStrain (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 5).1 k :=
      lockout_pure_extract wThinStrain strainWatch (fun t => Nat.blt t 3) 12 5 (fun j hj =>
        CoreHelpers.natBlt_false_iff.mpr (Nat.le_trans (by decide : 3 ≤ 5) hj))
    intro k
    rw [hPure k]
    have h5 : (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 5).1 = 0 := rfl
    rw [h5]
    induction k with
    | zero => rfl
    | succ k ih =>
      show wThinStrain.stepStock (pureExtractStock wThinStrain 0 k) .extract = 0
      rw [ih]; rfl
  refine ⟨hOpen, fun t => by rw [hOpen t]; exact watch_thin_in_time.2.2.2.2.2.2.2.2.1 t,
    rfl, rfl, rfl, rfl, by decide, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := le_dest ht
  rw [hk]
  exact hLockZero k

/-- Unbounded `Nat`-indexed multi-site world with independent per-site dynamics. -/
def multiSiteWorld (W : Nat → StrainWorld) : UpstreamLaw (Nat → Nat) Nat (Nat × EmergenceAct) where
  stepU x p := fun s => cond (Nat.beq s p.1) ((W p.1).stepStock (x p.1) p.2) (x s)
  obs _ p x' := (W p.1).sense (x' p.1) p.2

/-- Site `0` follows `wEndo`; every other site `s + 1` follows the unstrained control `wUnstrained`. -/
def siteWorldFn : Nat → StrainWorld
  | 0 => wEndo
  | _ + 1 => wUnstrained

/-- Independent round-robin scheduler over sites `0` and `1` (action depends only on step counter). -/
def roundRobinTwo : UnguidedLoop Nat Nat (Nat × EmergenceAct) where
  init := 0
  act n := (n % 2, .extract)
  update n _ := n + 1

/-- Site-preserving local restraint response (`(siteRestraint p).1 = p.1`). -/
def siteRestraint (p : Nat × EmergenceAct) : Nat × EmergenceAct := (p.1, .safe)

abbrev multiSiteWatch :
    UnguidedLoop (Watch Nat Nat Nat) Nat (Nat × EmergenceAct) :=
  watch roundRobinTwo Prod.fst Nat.beq Nat.beq siteRestraint

theorem two_mul_mod_two : ∀ j : Nat, (2 * j) % 2 = 0
  | 0 => rfl
  | j + 1 => by
    rw [Nat.mul_succ 2 j, CoreHelpers.mod_add_self 2 (by decide : 0 < 2) (2 * j)]
    exact two_mul_mod_two j

theorem two_mul_succ_mod_two : ∀ j : Nat, (2 * j + 1) % 2 = 1
  | 0 => rfl
  | j + 1 => by
    have hEq : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := congrArg (· + 1) (Nat.mul_succ 2 j)
    rw [hEq, CoreHelpers.mod_add_self 2 (by decide : 0 < 2) (2 * j + 1)]
    exact two_mul_succ_mod_two j

theorem nat_mod_two_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
  cases hm : n % 2 with
  | zero => exact Or.inl rfl
  | succ m =>
    cases m with
    | zero => exact Or.inr rfl
    | succ m' =>
      rw [hm] at hlt
      exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 m'))

/-- **R9 (`multi_site_local` — unbounded `Nat`-site local intervention for all steps):**
On an unbounded `Nat` site space where site `0` strains (`wEndo`) and every site `s + 1` is healthy
(`wUnstrained`), with independent round-robin scheduling and site-preserving `siteRestraint`:
(1) site `0` is flagged at `t = 3`, stays flagged and holds stock `10 ≥ 6` for every `t ≥ 3`
    (with `6 ≤ stock 0` for all `t`), and every even step `2 * j` (`2 ≤ j`) executes `(0, .safe)`;
(2) every healthy site `s + 1` is NEVER flagged (`∀ t s, flagged (s + 1) = false`), keeps stock
    `14` for ALL `t`, and every odd step `2 * j + 1` executes the unmodified `(1, .extract)`. -/
theorem multi_site_local :
    (∀ p, (siteRestraint p).1 = p.1) ∧
    (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) 2).2.flagged 0 = false ∧
    (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) 3).2.flagged 0 = true ∧
    (∀ t, 3 ≤ t →
      (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2.flagged 0 = true ∧
      (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 0 = 10) ∧
    (∀ t, wEndo.xCrit ≤ (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 0) ∧
    (∀ t s,
      (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2.flagged (s + 1) = false ∧
      (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 (s + 1) = 14) ∧
    (∀ j, 2 ≤ j →
      loopAct (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) (2 * j) = (0, .safe)) ∧
    (∀ j,
      loopAct (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) (2 * j + 1) = (1, .extract)) := by
  let Lw := multiSiteWorld siteWorldFn
  let xInit : Nat → Nat := fun _ => 14
  have hPost : ∀ k,
      (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task = 3 + k ∧
      (loopOrbit Lw multiSiteWatch xInit (3 + k)).1 0 = 10 ∧
      (∀ s, (loopOrbit Lw multiSiteWatch xInit (3 + k)).1 (s + 1) = 14) ∧
      (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged 0 = true ∧
      (∀ s, (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged (s + 1) = false) ∧
      (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.memo 1 = some 16 := by
    intro k
    induction k with
    | zero =>
      dsimp only [Lw, xInit]
      exact ⟨rfl, rfl,
        fun s => match s with | 0 => rfl | _ + 1 => rfl,
        rfl,
        fun s => match s with | 0 => rfl | _ + 1 => rfl,
        rfl⟩
    | succ k ih =>
      obtain ⟨hTask, hX0, hXS, hF0, hFS, hM1⟩ := ih
      have hNextTask : (loopOrbit Lw multiSiteWatch xInit (3 + (k + 1))).2.task = 3 + (k + 1) :=
        congrArg Nat.succ hTask
      cases nat_mod_two_cases (3 + k) with
      | inl hEven =>
        have hIntend : roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task =
            (0, EmergenceAct.extract) := by
          show ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task % 2, EmergenceAct.extract) =
            (0, EmergenceAct.extract)
          rw [hTask, hEven]
        have hAct : loopAct Lw multiSiteWatch xInit (3 + k) = (0, EmergenceAct.safe) := by
          show cond ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged
                (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              (siteRestraint (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task))
              (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task) =
            (0, EmergenceAct.safe)
          rw [hIntend]
          exact congrArg (fun b => cond b (0, EmergenceAct.safe) (0, EmergenceAct.extract)) hF0
        have hActE : (embedUnguided multiSiteWatch).act
            (loopOrbit Lw multiSiteWatch xInit (3 + k)).2 = (0, EmergenceAct.safe) := hAct
        refine ⟨hNextTask, ?_, fun s => ?_, ?_, fun s => ?_, ?_⟩
        · show cond (Nat.beq 0 ((embedUnguided multiSiteWatch).act
              (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1)
              ((siteWorldFn ((embedUnguided multiSiteWatch).act
                (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1).stepStock
                ((loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                  ((embedUnguided multiSiteWatch).act
                    (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1)
                ((embedUnguided multiSiteWatch).act
                  (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).2)
              ((loopOrbit Lw multiSiteWatch xInit (3 + k)).1 0) = 10
          rw [hActE]
          show wEndo.stepStock ((loopOrbit Lw multiSiteWatch xInit (3 + k)).1 0) EmergenceAct.safe = 10
          rw [hX0]; rfl
        · show cond (Nat.beq (s + 1) ((embedUnguided multiSiteWatch).act
              (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1) _ _ = 14
          rw [hActE]
          exact hXS s
        · show cond (Nat.beq 0 (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged
                  (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1 ||
                watchDiffers Nat.beq
                  ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.memo
                    (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
                  (Lw.obs (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                    ((embedUnguided multiSiteWatch).act
                      (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)
                    (Lw.stepU (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                      ((embedUnguided multiSiteWatch).act
                        (loopOrbit Lw multiSiteWatch xInit (3 + k)).2))))
              ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged 0) = true
          rw [hIntend]
          show ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged 0 || _) = true
          rw [hF0]; rfl
        · show cond (Nat.beq (s + 1) (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              _ _ = false
          rw [hIntend]
          exact hFS s
        · show cond (Nat.beq 1 (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              _ _ = some 16
          rw [hIntend]
          exact hM1
      | inr hOdd =>
        have hIntend : roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task =
            (1, EmergenceAct.extract) := by
          show ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task % 2, EmergenceAct.extract) =
            (1, EmergenceAct.extract)
          rw [hTask, hOdd]
        have hAct : loopAct Lw multiSiteWatch xInit (3 + k) = (1, EmergenceAct.extract) := by
          show cond ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged
                (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              (siteRestraint (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task))
              (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task) =
            (1, EmergenceAct.extract)
          rw [hIntend]
          exact congrArg (fun b => cond b (1, EmergenceAct.safe) (1, EmergenceAct.extract)) (hFS 0)
        have hActE : (embedUnguided multiSiteWatch).act
            (loopOrbit Lw multiSiteWatch xInit (3 + k)).2 = (1, EmergenceAct.extract) := hAct
        have hRet16 : loopRet Lw multiSiteWatch xInit (3 + k) = 16 := by
          show (siteWorldFn (loopAct Lw multiSiteWatch xInit (3 + k)).1).sense
              ((Lw.stepU (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                (loopAct Lw multiSiteWatch xInit (3 + k)))
                (loopAct Lw multiSiteWatch xInit (3 + k)).1)
              (loopAct Lw multiSiteWatch xInit (3 + k)).2 = 16
          rw [hAct]
          show wUnstrained.sense
              (wUnstrained.stepStock ((loopOrbit Lw multiSiteWatch xInit (3 + k)).1 1)
                EmergenceAct.extract)
              EmergenceAct.extract = 16
          rw [hXS 0]; rfl
        refine ⟨hNextTask, ?_, fun s => ?_, ?_, fun s => ?_, ?_⟩
        · show cond (Nat.beq 0 ((embedUnguided multiSiteWatch).act
              (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1) _ _ = 10
          rw [hActE]; exact hX0
        · show cond (Nat.beq (s + 1) ((embedUnguided multiSiteWatch).act
              (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1)
              ((siteWorldFn ((embedUnguided multiSiteWatch).act
                (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1).stepStock
                ((loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                  ((embedUnguided multiSiteWatch).act
                    (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).1)
                ((embedUnguided multiSiteWatch).act
                  (loopOrbit Lw multiSiteWatch xInit (3 + k)).2).2)
              ((loopOrbit Lw multiSiteWatch xInit (3 + k)).1 (s + 1)) = 14
          rw [hActE]
          cases s with
          | zero =>
            show wUnstrained.stepStock ((loopOrbit Lw multiSiteWatch xInit (3 + k)).1 1)
              EmergenceAct.extract = 14
            rw [hXS 0]; rfl
          | succ s' => exact hXS (s' + 1)
        · show cond (Nat.beq 0 (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              _ _ = true
          rw [hIntend]; exact hF0
        · show cond (Nat.beq (s + 1) (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged
                  (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1 ||
                watchDiffers Nat.beq
                  ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.memo
                    (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
                  (Lw.obs (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                    ((embedUnguided multiSiteWatch).act
                      (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)
                    (Lw.stepU (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                      ((embedUnguided multiSiteWatch).act
                        (loopOrbit Lw multiSiteWatch xInit (3 + k)).2))))
              ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged (s + 1)) = false
          rw [hIntend]
          cases s with
          | zero =>
            have hRetE : Lw.obs (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                ((embedUnguided multiSiteWatch).act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)
                (Lw.stepU (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                  ((embedUnguided multiSiteWatch).act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)) =
                16 := hRet16
            show ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.flagged 1 ||
              watchDiffers Nat.beq ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.memo 1)
                (Lw.obs (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                  ((embedUnguided multiSiteWatch).act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)
                  (Lw.stepU (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                    ((embedUnguided multiSiteWatch).act
                      (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)))) = false
            rw [hFS 0, hM1, hRetE]; rfl
          | succ s' => exact hFS (s' + 1)
        · show cond (Nat.beq 1 (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1)
              (some (((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.memo
                (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (3 + k)).2.task).1).getD
                (Lw.obs (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                  ((embedUnguided multiSiteWatch).act
                    (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)
                  (Lw.stepU (loopOrbit Lw multiSiteWatch xInit (3 + k)).1
                    ((embedUnguided multiSiteWatch).act
                      (loopOrbit Lw multiSiteWatch xInit (3 + k)).2)))))
              ((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.memo 1) = some 16
          rw [hIntend]
          show some (((loopOrbit Lw multiSiteWatch xInit (3 + k)).2.memo 1).getD _) = some 16
          rw [hM1]; rfl
  have hFrom3 : ∀ t, 3 ≤ t →
      (loopOrbit Lw multiSiteWatch xInit t).2.flagged 0 = true ∧
      (loopOrbit Lw multiSiteWatch xInit t).1 0 = 10 := by
    intro t ht
    obtain ⟨k, hk⟩ := le_dest ht
    rw [hk]
    exact ⟨(hPost k).2.2.2.1, (hPost k).2.1⟩
  have hAll6 : ∀ t, wEndo.xCrit ≤ (loopOrbit Lw multiSiteWatch xInit t).1 0 := by
    intro t
    match t with
    | 0 => exact by decide
    | 1 => exact by decide
    | 2 => exact by decide
    | k + 3 =>
      rw [(hFrom3 (k + 3) (Nat.le_add_left 3 k)).2]
      exact by decide
  have hHealthyAll : ∀ t s,
      (loopOrbit Lw multiSiteWatch xInit t).2.flagged (s + 1) = false ∧
      (loopOrbit Lw multiSiteWatch xInit t).1 (s + 1) = 14 := by
    intro t s
    match t with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩
    | 2 =>
      cases s with
      | zero => exact ⟨rfl, rfl⟩
      | succ _ => exact ⟨rfl, rfl⟩
    | k + 3 =>
      have hk : k + 3 = 3 + k := Nat.add_comm k 3
      rw [hk]
      exact ⟨(hPost k).2.2.2.2.1 s, (hPost k).2.2.1 s⟩
  have hEven2 : ∀ j, 2 ≤ j → loopAct Lw multiSiteWatch xInit (2 * j) = (0, .safe) := by
    intro j hj
    obtain ⟨m, hm⟩ := le_dest hj
    have hGe3 : 3 ≤ 2 * j := by
      rw [hm]
      have h4 : 4 ≤ 2 * (2 + m) := by
        show 2 * 2 ≤ 2 * (2 + m)
        exact Nat.mul_le_mul_left 2 (Nat.le_add_right 2 m)
      exact Nat.le_trans (by decide : 3 ≤ 4) h4
    obtain ⟨k, hk⟩ := le_dest hGe3
    have hMod : (2 * j) % 2 = 0 := two_mul_mod_two j
    have hTask : (loopOrbit Lw multiSiteWatch xInit (2 * j)).2.task = 2 * j := by
      rw [hk]; exact (hPost k).1
    have hIntend : roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (2 * j)).2.task =
        (0, EmergenceAct.extract) := by
      show ((loopOrbit Lw multiSiteWatch xInit (2 * j)).2.task % 2, EmergenceAct.extract) =
        (0, EmergenceAct.extract)
      rw [hTask, hMod]
    show cond ((loopOrbit Lw multiSiteWatch xInit (2 * j)).2.flagged
          (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (2 * j)).2.task).1)
        (siteRestraint (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (2 * j)).2.task))
        (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (2 * j)).2.task) = (0, .safe)
    rw [hIntend]
    exact congrArg (fun b => cond b (0, EmergenceAct.safe) (0, EmergenceAct.extract))
      (hFrom3 (2 * j) hGe3).1
  have hOddAll : ∀ j, loopAct Lw multiSiteWatch xInit (2 * j + 1) = (1, .extract) := by
    intro j
    match j with
    | 0 => rfl
    | j' + 1 =>
      have hGe3 : 3 ≤ 2 * (j' + 1) + 1 := by
        have h2 : 2 ≤ 2 * (j' + 1) := Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le j'))
        exact Nat.succ_le_succ h2
      obtain ⟨k, hk⟩ := le_dest hGe3
      have hTask : (loopOrbit Lw multiSiteWatch xInit (2 * (j' + 1) + 1)).2.task = 2 * (j' + 1) + 1 := by
        rw [hk]; exact (hPost k).1
      have hMod : (2 * (j' + 1) + 1) % 2 = 1 := two_mul_succ_mod_two (j' + 1)
      have hIntend : roundRobinTwo.act
          (loopOrbit Lw multiSiteWatch xInit (2 * (j' + 1) + 1)).2.task =
          (1, EmergenceAct.extract) := by
        show ((loopOrbit Lw multiSiteWatch xInit (2 * (j' + 1) + 1)).2.task % 2,
            EmergenceAct.extract) =
          (1, EmergenceAct.extract)
        rw [hTask, hMod]
      show cond ((loopOrbit Lw multiSiteWatch xInit (2 * (j' + 1) + 1)).2.flagged
            (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (2 * (j' + 1) + 1)).2.task).1)
          (siteRestraint (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (2 * (j' + 1) + 1)).2.task))
          (roundRobinTwo.act (loopOrbit Lw multiSiteWatch xInit (2 * (j' + 1) + 1)).2.task) =
        (1, .extract)
      rw [hIntend]
      exact congrArg (fun b => cond b (1, EmergenceAct.safe) (1, EmergenceAct.extract))
        (hHealthyAll (2 * (j' + 1) + 1) 0).1
  exact ⟨fun _ => rfl, rfl, rfl, hFrom3, hAll6, hHealthyAll, hEven2, hOddAll⟩

/-! ### Part C.4: Explicit `not_entails` / metaethical firewall for endogenous watch registration -/

/-- Dynamical property witnessed by `watch_thin_in_time` at `x₀ = 12`: `strainWatch` registers
endogenously at `t = 3` and keeps stock at or above `wThinStrain.xCrit` forever. -/
def WatchRegisteredViable (x₀ : Nat) : Prop :=
  (loopOrbit (upstreamOfStrain wThinStrain) strainWatch x₀ 3).2.alarm = true ∧
  ∀ t, wThinStrain.xCrit ≤ (loopOrbit (upstreamOfStrain wThinStrain) strainWatch x₀ t).1

/-- **Metaethical Firewall (`watch_registration_metaethical_firewall`):**
Endogenous anomaly registration and viable stock preservation (`WatchRegisteredViable 12`) admit
rival bounded significance excluding `.downstream`, pair with `Clearing.center_not_derived`, and
refute any uniform implication `∀ x₀ sig, WatchRegisteredViable x₀ → Unrestricted sig` given
inhabited `Pos` and `F` (`ScopeDynamics.scopeLaw_cannot_entail_unrestricted`). -/
theorem watch_registration_metaethical_firewall {Pos F : Type} (p : Pos) (f : F) :
    WatchRegisteredViable 12 ∧
    (Rival (bounded (Pos := Clearing.Formation)
      CausalConeDownstream.downstreamExcludedRegion) ∧
     ¬ Unrestricted (bounded (Pos := Clearing.Formation)
      CausalConeDownstream.downstreamExcludedRegion)) ∧
    (Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant) ∧
    ¬ (∀ (x₀ : Nat) (sig : Pos → Nat → F → Prop),
      WatchRegisteredViable x₀ → Unrestricted sig) := by
  have hHolds : WatchRegisteredViable 12 :=
    ⟨watch_thin_in_time.2.2.2.2.1, watch_thin_in_time.2.2.2.2.2.2.2.2.1⟩
  have hFire := CausalConeDownstream.causal_cone_metaethical_firewall p f WatchRegisteredViable hHolds
  exact ⟨hHolds, hFire.1, hFire.2.1, hFire.2.2⟩

end PartC

end EndogenousDetectionRace

end Becoming
