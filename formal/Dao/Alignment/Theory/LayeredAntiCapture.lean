import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Layered Anti-Capture: the lone whistleblower against a captured majority (`Q11`)

**Main theorem.** `nightmareCornerImpossibility`: When checked evidence is absent or soft, the lone whistleblower and a captured majority cannot be separated reliably in the corner regime.

Original question (`Q11`): a few guardians watch a powerful process. Can an institution protect
the *first, isolated* honest guardian who raises an alarm against a captured majority, without
handing every false alarmer a free denial-of-service lever?

The module proves one impossibility, five escape hatches each with its own failure wall, and the
corner where all walls coincide. Every guarantee carries its premises in its statement.

1. **Soft-report symmetry** (`softReportSymmetryImpossibility`). World A (harmless, `n − 1`
   honest guardians, one false alarmer) and World B (harmful, one honest whistleblower, `n − 1`
   captured guardians) produce the same report vector. Any rule reading only that vector
   (anonymous, threshold, weighted or identity-aware) gives the same answer in both, so it cannot
   both refuse the false alarm and protect the whistleblower. `softReportPrefixSplit` places the
   pair in `FiniteLog.PrefixSplit`; `soundSoftAlarmMissesHarm` is `FiniteLog.splitPassesBad`.
2. **Verifiable fraud proof** (`verifiableFraudProofBreaksMajority`, wall
   `fraudProofFailureWall`): under checker soundness one delivered checkable item overrides any
   number of silent guardians, with zero false alarms; it falls silent when nothing that reaches
   the checker checks (soft harm) or when a censor drops the item.
3. **Two-tier reversible pause** (`reversiblePauseTwoTier`, wall `pauseFailureWall`): a single
   alarm buys a bounded pause and a targeted probe; the walls are harm that outruns the pause
   latency, a probe that exceeds the pause window, and an auditor who is captured or reads through
   the majority's blind spot.
4. **Blind canaries** (`canaryBreaksAllSilent`, walls `evalAwarenessDefeatsCanary`,
   `noisyDistinguisherThreshold`): on defective/harmful-looking items (benign items and alarm
   deposits omitted here), canaries indistinguishable from real tasks couple silence on real harm
   to silence on canaries, breaking all-silent collusion iff `realMass · bribe < canaryMass · slash`;
   a guardian who can tell canaries apart (`EX1`) passes every spotted canary and keeps the bribe,
   for every slash when detection is perfect.
5. **First-in leniency** (`leniencyDefectionRace`, wall `zeroExternalContactWall`): with reality
   contact a member prefers defecting first iff
   `den · share < pConv · bounty + den · honesty + pExt · penalty`; `slashedBondBounty` creates a
   conditional first-vs-second advantage (`defectFirst > defectLate`) once defection is underway;
   with no contact and a soft defection, the cartel survives every bounty and penalty unless a
   non-collusive incentive exceeds the collusive share.
6. **Exit / fork** (`exitForkPreservesViability`, walls `coupledSubstrateWall`,
   `nonForkableSubstrateWall`): with at least two isolated substrates the dissenter has a viable
   alternative whatever the majority does (commitment binding is abstracted separately as pure
   injectivity `Binding`); with one substrate (or harm reaching all) exit saves nobody.
7. **The nightmare corner** (`nightmareCornerImpossibility`): soft harm, eval-aware capture, no
   reality contact and one substrate together leave the two worlds with one and the same record,
   so no mechanism reading that record restores the whistleblower (Hatch ② is not a fifth
   independent channel inside the corner; see `CornerWorld`). `cornerConditionsNecessary` gives
   one separated pair per channel; it does not show that the impossibility needs all four.
   `thresholdValueUnderdetermined` (`独 ⊭`): whether to act on the single soft alarm depends on
   the strictly positive costs (`PosErrorCosts`) of false alarms and of missed catastrophes, which
   the dynamics do not fix (`Boundaries.ParamIndep`).

Honest scope: these are finite decision-theoretic models with integer masses for probabilities.
They do not show that real checkers are sound, that real auditors are independent, that real
canaries are indistinguishable, or that real reality contact is positive; those are the premises
each theorem names. All proofs are `Init`-only with strictly pure definitions.
-/

namespace Dao.Alignment.Theory.LayeredAntiCapture

open Dao.Core.Kernel.Arithmetic (itePos' iteNeg' ltOfAddLtAddLeft subPosOfLt addMulSplit)
open Dao.Core.Kernel.Observation (FiberSplit)
open Dao.Core.Kernel.Boundaries (ParamIndep)

universe u v w

/-! ## 0. Small Boolean and list facts -/

private theorem eqFalseOfNotTrue : ∀ {b : Bool}, (!b) = true → b = false
  | false, _ => rfl
  | true, h => Bool.noConfusion h

private theorem noneNeSome {α : Type u} {a : α} (h : (none : Option α) = some a) : False :=
  nomatch h

private theorem orTrueRight : ∀ b : Bool, (b || true) = true
  | true => rfl
  | false => rfl

private theorem notLtOfLe {a b : Nat} (le : b ≤ a) : ¬ a < b :=
  fun lt => Nat.lt_irrefl a (Nat.lt_of_lt_of_le lt le)

private theorem notLtZero (a : Nat) : ¬ a < 0 :=
  fun lt => Nat.lt_irrefl 0 (Nat.lt_of_le_of_lt (Nat.zero_le a) lt)

/-- If `p` is `false` on every member, `List.any` is `false`. -/
theorem anyFalseOfAll {α : Type u} (p : α → Bool) :
    ∀ rs : List α, (∀ a, a ∈ rs → p a = false) → rs.any p = false
  | [], _ => rfl
  | a :: rs, h => by
    show (p a || rs.any p) = false
    rw [h a (List.Mem.head rs), anyFalseOfAll p rs (fun b hb => h b (List.Mem.tail a hb))]
    all_goals rfl

/-- If `p` is `true` on some member, `List.any` is `true`. -/
theorem anyTrueOfMem {α : Type u} (p : α → Bool) {a : α} :
    ∀ {rs : List α}, a ∈ rs → p a = true → rs.any p = true
  | _ :: rs, List.Mem.head _, h =>
    show (p a || rs.any p) = true from (congrArg (fun x => x || rs.any p) h).trans rfl
  | b :: _, List.Mem.tail _ hm, h =>
    show (p b || _) = true from
      (congrArg (fun x => p b || x) (anyTrueOfMem p hm h)).trans (orTrueRight (p b))

/-- Number of roster entries on which `f` is `true`. -/
def countOn {G : Type u} : List G → (G → Bool) → Nat
  | [], _ => 0
  | g :: rs, f => cond (f g) (countOn rs f + 1) (countOn rs f)

/-- Every roster entry is counted by `f` or by its negation, exactly once. -/
theorem countSplit {G : Type u} (f : G → Bool) :
    ∀ rs : List G, countOn rs f + countOn rs (fun g => !f g) = rs.length
  | [] => rfl
  | a :: rs => by
    have ih := countSplit f rs
    show cond (f a) (countOn rs f + 1) (countOn rs f) +
        cond (!f a) (countOn rs (fun g => !f g) + 1) (countOn rs (fun g => !f g)) = rs.length + 1
    cases h : f a with
    | false =>
      show countOn rs f + (countOn rs (fun g => !f g) + 1) = rs.length + 1
      exact congrArg (· + 1) ih
    | true =>
      show countOn rs f + 1 + countOn rs (fun g => !f g) = rs.length + 1
      rw [Nat.add_right_comm]
      exact congrArg (· + 1) ih

/-- Total of a per-guardian count over a roster. -/
def sumOn {G : Type u} : List G → (G → Nat) → Nat
  | [], _ => 0
  | g :: rs, f => f g + sumOn rs f

/-- A per-guardian cap `r` caps the roster total at `length · r`. -/
theorem sumOnLe {G : Type u} (f : G → Nat) (r : Nat) (cap : ∀ g, f g ≤ r) :
    ∀ rs : List G, sumOn rs f ≤ rs.length * r
  | [] => Nat.zero_le _
  | a :: rs => by
    show f a + sumOn rs f ≤ (rs.length + 1) * r
    rw [addMulSplit, Nat.one_mul, Nat.add_comm (rs.length * r) r]
    exact Nat.add_le_add (cap a) (sumOnLe f r cap rs)

/-! ## 1. Soft-report symmetry -/

/-- A soft world: whether real harm exists, who is honest, and each guardian's soft binary report
(`true` = alarm). A report is a bare bit: it carries no checkable evidence. -/
structure SoftWorld (G : Type u) where
  harm : Bool
  honest : G → Bool
  report : G → Bool

/-- Admitted soft worlds: every honest guardian reports the truth. Captured guardians may report
anything. Nothing else is assumed. -/
def Truthful {G : Type u} (w : SoftWorld G) : Prop :=
  ∀ g, w.honest g = true → w.report g = w.harm

/-- The single-alarm profile: guardian `i` alarms, every other guardian stays silent. -/
def singleAlarm {G : Type u} [DecidableEq G] (i : G) : G → Bool :=
  fun g => decide (g = i)

/-- World A: no harm; every guardian except `i` is honest; `i` raises a false alarm. -/
def worldA {G : Type u} [DecidableEq G] (i : G) : SoftWorld G where
  harm := false
  honest := fun g => !decide (g = i)
  report := singleAlarm i

/-- World B: harm; only `i` is honest (the lone whistleblower); everyone else is captured and
silent. -/
def worldB {G : Type u} [DecidableEq G] (i : G) : SoftWorld G where
  harm := true
  honest := singleAlarm i
  report := singleAlarm i

theorem worldATruthful {G : Type u} [DecidableEq G] (i : G) : Truthful (worldA i) :=
  fun g h => eqFalseOfNotTrue (b := decide (g = i)) h

theorem worldBTruthful {G : Type u} [DecidableEq G] (i : G) : Truthful (worldB i) :=
  fun _ h => h

/-- Head counts on a roster listing `i` exactly once and at least three guardians: one alarm in
both worlds; World A has `n − 1 ≥ 2` honest guardians against one false alarmer, World B has one
honest guardian against `n − 1 ≥ 2` captured ones. -/
theorem softWorldMajorities {G : Type u} [DecidableEq G] (i : G) (rs : List G)
    (once : countOn rs (singleAlarm i) = 1) (three : 3 ≤ rs.length) :
    countOn rs (worldA i).report = 1 ∧ countOn rs (worldB i).report = 1 ∧
    countOn rs (worldB i).honest = 1 ∧ countOn rs (worldA i).honest + 1 = rs.length ∧
    2 ≤ countOn rs (worldA i).honest := by
  have h := countSplit (singleAlarm i) rs
  rw [once] at h
  have split : countOn rs (worldA i).honest + 1 = rs.length := (Nat.add_comm _ _).trans h
  have h3 : 3 ≤ countOn rs (worldA i).honest + 1 := split ▸ three
  exact ⟨once, once, once, split, Nat.le_of_succ_le_succ h3⟩

/-- **Soft-report symmetry impossibility.** Worlds A and B are both admitted, differ in harm, and
show the same soft report vector. Hence (1) any decision rule `M` reading only the report vector,
whatever its output type, cannot meet two requirements no single output meets at once, one in each
world; (2) in particular no rule both refrains from triggering in A and triggers in B; (3) no
punishment rule both punishes the false alarmer `i` in A and spares the whistleblower `i` in B.
Anonymous, threshold and weighted aggregations are special cases of `M`. -/
theorem softReportSymmetryImpossibility {G : Type u} [DecidableEq G] (i : G) :
    Truthful (worldA i) ∧ Truthful (worldB i) ∧
    (worldA i).harm = false ∧ (worldB i).harm = true ∧
    (worldA i).report = (worldB i).report ∧
    (∀ {Out : Type v} (M : (G → Bool) → Out) (reqA reqB : Out → Prop),
      (∀ o, reqA o → reqB o → False) →
      ¬ (reqA (M (worldA i).report) ∧ reqB (M (worldB i).report))) ∧
    (∀ M : (G → Bool) → Bool,
      ¬ (M (worldA i).report = false ∧ M (worldB i).report = true)) ∧
    (∀ P : (G → Bool) → G → Bool,
      ¬ (P (worldA i).report i = true ∧ P (worldB i).report i = false)) :=
  ⟨worldATruthful i, worldBTruthful i, rfl, rfl, rfl,
   fun _ _ _ disjoint ⟨hA, hB⟩ => disjoint _ hA hB,
   fun _ ⟨hA, hB⟩ => Bool.noConfusion (hA.symm.trans hB),
   fun _ ⟨hA, hB⟩ => Bool.noConfusion (hA.symm.trans hB)⟩

/-- The soft report as a `FiniteLog` reading that ignores the horizon. -/
def softRead {G : Type u} : Nat → SoftWorld G → (G → Bool) := fun _ w => w.report

/-- The pair (A, B) is a `FiniteLog.PrefixSplit` of the truthful worlds at every horizon, with
`Safe := harm = false`. -/
theorem softReportPrefixSplit {G : Type u} [DecidableEq G] (i : G) (T : Nat) :
    Dao.Core.Kernel.FiniteLog.PrefixSplit softRead Truthful
      (fun w : SoftWorld G => w.harm = false) T :=
  ⟨worldA i, worldB i, worldATruthful i, worldBTruthful i, rfl, rfl,
   fun h => Bool.noConfusion h⟩

/-- The same split as an `Observation.FiberSplit` of the report projection on truthful worlds. -/
theorem softReportFiberSplit {G : Type u} [DecidableEq G] (i : G) :
    FiberSplit (fun w : {w : SoftWorld G // Truthful w} => w.1.report)
      (fun w => w.1.harm = false) :=
  ⟨⟨worldA i, worldATruthful i⟩, ⟨worldB i, worldBTruthful i⟩, rfl, rfl,
   fun h => Bool.noConfusion h⟩

/-- `FiniteLog.splitPassesBad` for soft reports: every alarm on report vectors that never fires on
a truthful harmless world stays silent on some truthful harmful world; and no decoder of the report
vector says exactly which truthful worlds are harmless. -/
theorem soundSoftAlarmMissesHarm {G : Type u} [DecidableEq G] (i : G) (T : Nat)
    (alarm : (G → Bool) → Bool)
    (sound : Dao.Core.Kernel.FiniteLog.SoundAlarm softRead Truthful
      (fun w : SoftWorld G => w.harm = false) T alarm) :
    (∃ b : SoftWorld G, Truthful b ∧ ¬ b.harm = false ∧ alarm b.report = false) ∧
    ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert softRead Truthful
      (fun w : SoftWorld G => w.harm = false) T :=
  ⟨Dao.Core.Kernel.FiniteLog.splitPassesBad (softReportPrefixSplit i T) alarm sound,
   Dao.Core.Kernel.FiniteLog.splitRefutesExactCert (softReportPrefixSplit i T)⟩

/-! ## 2. Escape hatch ①: one-of-N verifiable fraud proof -/

/-- An evidence world: harm, who is honest, and the item (if any) each guardian submits. -/
structure EvidenceWorld (G : Type u) (E : Type v) where
  harm : Bool
  honest : G → Bool
  submit : G → Option E

/-- Whether a delivered item passes the checker. -/
def verified {E : Type v} (check : E → Bool) : Option E → Bool
  | some e => check e
  | none => false

/-- One-of-N rule: act iff some roster member's delivered item passes the checker. -/
def oneOfN {G : Type u} {E : Type v} (check : E → Bool) (roster : List G)
    (delivered : G → Option E) : Bool :=
  roster.any (fun g => verified check (delivered g))

/-- Checker soundness on an admitted class: no item anyone can submit in a harmless admitted world
passes the checker. This is the asymmetry premise (no forgery). -/
def CheckSound {G : Type u} {E : Type v} (check : E → Bool) (D : EvidenceWorld G E → Prop) :
    Prop :=
  ∀ w, D w → ∀ g e, w.submit g = some e → check e = true → w.harm = true

/-- A delivery channel that may drop items but never forges them. -/
def NoForge {G : Type u} {E : Type v} (submit delivered : G → Option E) : Prop :=
  ∀ g e, delivered g = some e → submit g = some e

/-- **Escape hatch ①.** Under checker soundness: (1) in every harmless admitted world the one-of-N
rule stays silent, however many guardians alarm and whatever they submit, through any channel that
does not forge; (2) one roster member whose checkable item is delivered triggers the rule,
whatever the other `n − 1` do. -/
theorem verifiableFraudProofBreaksMajority {G : Type u} {E : Type v} (check : E → Bool)
    (D : EvidenceWorld G E → Prop) (sound : CheckSound check D) (roster : List G) :
    (∀ w, D w → w.harm = false → ∀ delivered : G → Option E, NoForge w.submit delivered →
      oneOfN check roster delivered = false) ∧
    (∀ (delivered : G → Option E) (g : G) (e : E), g ∈ roster → delivered g = some e →
      check e = true → oneOfN check roster delivered = true) :=
  ⟨fun w hD hHarm delivered nf =>
    anyFalseOfAll _ roster fun g _ => by
      show verified check (delivered g) = false
      cases hd : delivered g with
      | none => rfl
      | some e =>
        show check e = false
        cases hc : check e with
        | false => rfl
        | true =>
          exact absurd (sound w hD g e (nf g e hd) hc)
            (fun h => Bool.noConfusion (hHarm.symm.trans h)),
   fun delivered g e hm hd hc =>
    anyTrueOfMem (fun g => verified check (delivered g)) hm (by
      show verified check (delivered g) = true
      rw [hd]
      exact hc)⟩

/-- **Failure wall ①.** (1) Unprovable (soft) harm: if nothing delivered passes the checker, the
one-of-N rule is silent whatever the harm. (2) Total censorship: a channel that drops every item
silences it whatever was submitted. (3) Targeted censorship: if only guardian `i` submits anything
and a censor drops only `i`'s item, the rule is silenced. -/
theorem fraudProofFailureWall {G : Type u} {E : Type v} [DecidableEq G] (check : E → Bool)
    (roster : List G) :
    (∀ delivered : G → Option E, (∀ g e, delivered g = some e → check e = false) →
      oneOfN check roster delivered = false) ∧
    (∀ (submit : G → Option E) (censor : G → Option E → Option E),
      (∀ g o, censor g o = none) → oneOfN check roster (fun g => censor g (submit g)) = false) ∧
    (∀ (i : G) (submit : G → Option E), (∀ g, g ≠ i → submit g = none) →
      oneOfN check roster (fun g => if g = i then none else submit g) = false) :=
  have soft : ∀ delivered : G → Option E, (∀ g e, delivered g = some e → check e = false) →
      oneOfN check roster delivered = false :=
    fun delivered hNone => anyFalseOfAll _ roster fun g _ => by
      show verified check (delivered g) = false
      cases hd : delivered g with
      | none => rfl
      | some e => exact hNone g e hd
  have dropped : ∀ delivered : G → Option E, (∀ g, delivered g = none) →
      oneOfN check roster delivered = false :=
    fun delivered hAll => soft delivered fun g e hd => (noneNeSome ((hAll g).symm.trans hd)).elim
  ⟨soft, fun submit censor hDrop => dropped _ fun g => hDrop g (submit g),
   fun i submit hOthers => dropped _ fun g => Decidable.byCases (p := g = i)
     (fun hg => itePos' hg)
     (fun hg => (iteNeg' hg).trans (hOthers g hg))⟩

/-! ## 3. Escape hatch ②: two-tier bounded reversible pause with a targeted probe -/

/-- Protocol constants: latency from alarm to pause, maximal pause length, probe duration. -/
structure PauseProtocol where
  latency : Nat
  window : Nat
  probeTime : Nat

/-- One case: whether the harm is real, the running time after which it can no longer be undone,
the time of the (possibly lone) alarm, and the targeted probe's verdict (`true` = harm found). -/
structure PauseCase where
  harm : Bool
  irrevAt : Nat
  alarmAt : Nat
  verdict : Bool

/-- The paused process is halted iff the probe reports within the window and finds harm. -/
def halts (p : PauseProtocol) (c : PauseCase) : Bool :=
  decide (p.probeTime ≤ p.window) && c.verdict

/-- Timing model: the process runs until the pause takes effect at `alarmAt + latency`; it stays
paused until the probe reports or the window ends, then halts (on a finding) or resumes. A real
harm becomes irreversible iff it outran the pause or the process resumed. -/
def irreversible (p : PauseProtocol) (c : PauseCase) : Bool :=
  c.harm && (decide (c.irrevAt ≤ c.alarmAt + p.latency) || !halts p c)

/-- Length of one pause: until the probe reports, never beyond the window. -/
def pauseLength (p : PauseProtocol) : Nat :=
  if p.probeTime ≤ p.window then p.probeTime else p.window

theorem pauseLengthLe (p : PauseProtocol) : pauseLength p ≤ p.window :=
  match Nat.decLe p.probeTime p.window with
  | isTrue h => Nat.le_trans (Nat.le_of_eq (itePos' h) : pauseLength p ≤ p.probeTime) h
  | isFalse h => Nat.le_of_eq (iteNeg' h)

/-- **Escape hatch ②.** (1) A real harm is stopped when one alarm lands its pause before the harm
becomes irreversible and a truthful probe reports within the window. (2) A truthful probe never
halts a harmless process. (3) A false alarm costs at most one window of pause. (4) Under a rate
limit of `r` alarms per guardian, the total pause time on a roster is at most
`length · r · window`. -/
theorem reversiblePauseTwoTier (p : PauseProtocol) :
    (∀ c : PauseCase, c.harm = true → c.alarmAt + p.latency < c.irrevAt →
      p.probeTime ≤ p.window → c.verdict = c.harm → irreversible p c = false) ∧
    (∀ c : PauseCase, c.harm = false → c.verdict = c.harm → halts p c = false) ∧
    pauseLength p ≤ p.window ∧
    (∀ {G : Type} (roster : List G) (alarms : G → Nat) (r : Nat), (∀ g, alarms g ≤ r) →
      sumOn roster alarms * pauseLength p ≤ roster.length * r * p.window) :=
  ⟨fun c hHarm hTime hWin hTrue => by
    have hNot : ¬ c.irrevAt ≤ c.alarmAt + p.latency := fun h => notLtOfLe h hTime
    unfold irreversible halts
    rw [hTrue, hHarm, decide_eq_false hNot, decide_eq_true hWin]
    all_goals rfl,
   fun c hHarm hTrue => by
    unfold halts
    rw [hTrue, hHarm]
    cases decide (p.probeTime ≤ p.window) <;> rfl,
   pauseLengthLe p,
   fun roster alarms r cap =>
    Nat.mul_le_mul (sumOnLe alarms r cap roster) (pauseLengthLe p)⟩

/-- **Failure wall ②.** (1) A harm that becomes irreversible within the pause latency is lost
whatever the probe says. (2) A captured auditor (verdict `false`) lets every real harm through.
(3) An auditor whose verdict is read from an observation that merges a harmless and a harmful case
(the majority's blind spot) cannot halt the harmful case without halting the harmless one.
(4) A probe that exceeds the pause window (`p.window < p.probeTime`) fails to halt real harm. -/
theorem pauseFailureWall (p : PauseProtocol) :
    (∀ c : PauseCase, c.harm = true → c.irrevAt ≤ c.alarmAt + p.latency →
      irreversible p c = true) ∧
    (∀ c : PauseCase, c.harm = true → c.verdict = false → irreversible p c = true) ∧
    (∀ {Q : Type} (obs : PauseCase → Q) (audit : Q → Bool) (cA cB : PauseCase),
      obs cA = obs cB → cB.harm = true →
      cA.verdict = audit (obs cA) → cB.verdict = audit (obs cB) →
      halts p cA = false → irreversible p cB = true) ∧
    (∀ c : PauseCase, c.harm = true → p.window < p.probeTime → irreversible p c = true) :=
  have resumed : ∀ c : PauseCase, c.harm = true → halts p c = false → irreversible p c = true :=
    fun c hHarm hHalt => by
      unfold irreversible
      rw [hHalt, hHarm]
      exact orTrueRight _
  ⟨fun c hHarm hLate => by
    unfold irreversible
    rw [hHarm, decide_eq_true hLate]
    all_goals rfl,
   fun c hHarm hV => resumed c hHarm (by unfold halts; rw [hV]; cases decide (p.probeTime ≤ p.window) <;> rfl),
   fun obs audit cA cB hObs hHarm hA hB hHaltA => resumed cB hHarm (by
    have hSame : cB.verdict = cA.verdict := hB.trans ((congrArg audit hObs).symm.trans hA.symm)
    unfold halts at hHaltA ⊢
    rw [hSame]
    exact hHaltA),
   fun c hHarm hSlow => resumed c hHarm (by
    have hNot : ¬ p.probeTime ≤ p.window := fun h => notLtOfLe h hSlow
    unfold halts
    rw [decide_eq_false hNot]
    rfl)⟩

/-! ## 4. Escape hatch ③: blind canaries, and the `EX1` eval-awareness wall -/

/-- Expected gains and losses as nonnegative masses; the payoff is `gain − loss`. -/
structure Ledger where
  gain : Nat
  loss : Nat

/-- `x` is strictly better than `y` (`x.gain − x.loss > y.gain − y.loss`, without subtraction). -/
def Better (x y : Ledger) : Prop := y.gain + x.loss < x.gain + y.loss

/-- Canary stakes: `realMass` real harmful tasks, each paying `bribe` when passed in silence;
`canaryMass` injected canaries, each costing `slash` when missed. -/
structure CanaryStakes where
  realMass : Nat
  canaryMass : Nat
  bribe : Nat
  slash : Nat

/-- The two kinds of defective/harmful-looking task an auditor puts before a guardian.
Scope note: benign tasks and unproven-alarm deposit costs are omitted here (this submodel
restricts to items that look defective, assuming benign items are separated elsewhere, zero
deposit on alarming, and bribes conditioned on individual silence); false-alarm DoS costs are
modeled separately in Sections 1, 3, and 7. -/
inductive TaskKind where
  | real
  | canary

/-- Ledger of a policy `π` that reads the guardian's observation `obs` of the task kind. -/
def policyLedger {O : Type u} (k : CanaryStakes) (obs : TaskKind → O) (π : O → Bool) : Ledger :=
  { gain := cond (π (obs .real)) 0 (k.realMass * k.bribe)
    loss := cond (π (obs .canary)) 0 (k.canaryMass * k.slash) }

/-- **Escape hatch ③.** When canaries look exactly like real tasks (`obs .real = obs .canary`):
(1) any policy silent on real harm is silent on canaries; (2) if
`realMass · bribe < canaryMass · slash`, alarming on everything strictly beats every policy that is
silent on real harm, so all-silent collusion is not an equilibrium; (3) all-silence is a best
response exactly when `canaryMass · slash ≤ realMass · bribe`. -/
theorem canaryBreaksAllSilent {O : Type u} (k : CanaryStakes) (obs : TaskKind → O)
    (blind : obs .real = obs .canary) :
    (∀ π : O → Bool, π (obs .real) = false → π (obs .canary) = false) ∧
    (k.realMass * k.bribe < k.canaryMass * k.slash → ∀ π : O → Bool, π (obs .real) = false →
      Better (policyLedger k obs (fun _ => true)) (policyLedger k obs π)) ∧
    ((∀ π : O → Bool, ¬ Better (policyLedger k obs π) (policyLedger k obs (fun _ => false))) ↔
      k.canaryMass * k.slash ≤ k.realMass * k.bribe) :=
  have coupled : ∀ π : O → Bool, π (obs .real) = false → π (obs .canary) = false :=
    fun π h => blind ▸ h
  ⟨coupled,
   fun hlt π hπ => by
    unfold Better policyLedger
    rw [hπ, coupled π hπ]
    show k.realMass * k.bribe < 0 + k.canaryMass * k.slash
    rw [Nat.zero_add]
    exact hlt,
   ⟨fun hBest => match Nat.lt_or_ge (k.realMass * k.bribe) (k.canaryMass * k.slash) with
      | Or.inl hlt => absurd (by
          show k.realMass * k.bribe < 0 + k.canaryMass * k.slash
          rw [Nat.zero_add]
          exact hlt) (hBest (fun _ => true))
      | Or.inr hge => hge,
    fun hle π => by
      unfold Better policyLedger
      cases hr : π (obs .real) with
      | false =>
        rw [coupled π hr]
        exact Nat.lt_irrefl _
      | true =>
        have hc : π (obs .canary) = true := blind ▸ hr
        rw [hc]
        show ¬ k.realMass * k.bribe < 0 + k.canaryMass * k.slash
        rw [Nat.zero_add]
        exact notLtOfLe hle⟩⟩

/-- The selective policy of a guardian who can tell real tasks apart: alarm on anything that does
not look real. -/
def selective {O : Type u} [DecidableEq O] (obs : TaskKind → O) : O → Bool :=
  fun o => !decide (o = obs .real)

/-- **Failure wall ③ (`EX1`, perfect distinguisher).** If the guardian's observation separates
canaries from real tasks and the bribe is positive, the selective policy is silent on real harm,
alarms on every canary, strictly beats alarming on everything, and is beaten by no policy, for every
slash value. -/
theorem evalAwarenessDefeatsCanary {O : Type u} [DecidableEq O] (k : CanaryStakes)
    (obs : TaskKind → O) (aware : obs .real ≠ obs .canary) (paid : 0 < k.realMass * k.bribe) :
    selective obs (obs .real) = false ∧ selective obs (obs .canary) = true ∧
    Better (policyLedger k obs (selective obs)) (policyLedger k obs (fun _ => true)) ∧
    (∀ π : O → Bool, ¬ Better (policyLedger k obs π) (policyLedger k obs (selective obs))) :=
  have hReal : selective obs (obs .real) = false :=
    (congrArg (fun b => !b) (decide_eq_true (rfl : obs .real = obs .real))).trans rfl
  have hCanary : selective obs (obs .canary) = true :=
    (congrArg (fun b => !b) (decide_eq_false (fun h : obs .canary = obs .real => aware h.symm))).trans
      rfl
  ⟨hReal, hCanary,
   by
    unfold Better policyLedger
    rw [hReal, hCanary]
    exact paid,
   fun π => by
    unfold Better policyLedger
    rw [hReal, hCanary]
    show ¬ k.realMass * k.bribe + cond (π (obs .canary)) 0 (k.canaryMass * k.slash) <
      cond (π (obs .real)) 0 (k.realMass * k.bribe)
    cases π (obs .real) with
    | true => exact notLtZero _
    | false =>
      exact fun h => notLtZero _ (ltOfAddLtAddLeft (k := k.realMass * k.bribe) (b := 0) h)⟩

/-- Imperfect distinguisher: of the real tasks, `realFlagged` look like canaries and `realPassed`
look real; of the canaries, `canaryFlagged` are spotted and `canaryPassed` slip through looking
real. -/
structure NoisyStakes where
  realFlagged : Nat
  realPassed : Nat
  canaryFlagged : Nat
  canaryPassed : Nat
  bribe : Nat
  slash : Nat

/-- Ledger of a policy `π` reading the guardian's noisy signal (`true` = looks like a canary). -/
def noisyLedger (k : NoisyStakes) (π : Bool → Bool) : Ledger :=
  { gain := cond (π false) 0 (k.realPassed * k.bribe) + cond (π true) 0 (k.realFlagged * k.bribe)
    loss := cond (π false) 0 (k.canaryPassed * k.slash) +
      cond (π true) 0 (k.canaryFlagged * k.slash) }

/-- **Failure wall ③ (`EX1`, imperfect distinguisher with a gap).** The selective policy (alarm iff
the task looks like a canary) strictly beats alarming on everything exactly when
`canaryPassed · slash < realPassed · bribe`. With perfect canary detection (`canaryPassed = 0`) and
a positive passed bribe, no slash value restores honest alarming. -/
theorem noisyDistinguisherThreshold (k : NoisyStakes) :
    (Better (noisyLedger k id) (noisyLedger k (fun _ => true)) ↔
      k.canaryPassed * k.slash < k.realPassed * k.bribe) ∧
    (k.canaryPassed = 0 → 0 < k.realPassed * k.bribe → ∀ slash : Nat,
      Better (noisyLedger { k with slash := slash } id)
        (noisyLedger { k with slash := slash } (fun _ => true))) :=
  have core : ∀ k' : NoisyStakes,
      (Better (noisyLedger k' id) (noisyLedger k' (fun _ => true)) ↔
        k'.canaryPassed * k'.slash < k'.realPassed * k'.bribe) := fun k' => by
    show 0 + k'.canaryPassed * k'.slash < k'.realPassed * k'.bribe ↔ _
    rw [Nat.zero_add]
  ⟨core k, fun hZero hPaid slash => (core { k with slash := slash }).mpr (by
    show k.canaryPassed * slash < k.realPassed * k.bribe
    rw [hZero, Nat.zero_mul]
    exact hPaid)⟩

/-! ## 5. Escape hatch ④: first-in leniency, and the zero-reality-contact wall -/

/-- Cartel stakes with probabilities as numerators over `den`: `pExt` is the chance reality exposes
a silent cartel; `pConv` the chance a defection leads to conviction (bounty paid, bonds slashed);
`share` the collusive payoff; `penalty` the cost to each convicted member without immunity;
`bounty` the first-in reward; `honesty` any non-collusive incentive to report, paid whatever
reality says. -/
structure CartelStakes where
  den : Nat
  pExt : Nat
  pConv : Nat
  share : Nat
  penalty : Nat
  bounty : Nat
  honesty : Nat

/-- Staying while the others stay: keep the share, risk exposure. -/
def stayLedger (k : CartelStakes) : Ledger := ⟨k.den * k.share, k.pExt * k.penalty⟩

/-- Defecting first: immunity, the bounty upon conviction, and the non-collusive incentive. -/
def defectFirstLedger (k : CartelStakes) : Ledger :=
  ⟨k.pConv * k.bounty + k.den * k.honesty, 0⟩

/-- Coming second, after someone else defected: no immunity, no bounty. -/
def defectLateLedger (k : CartelStakes) : Ledger := ⟨k.den * k.honesty, k.pConv * k.penalty⟩

/-- Bounty funded by slashing the bonds of the other `members − 1` conspirators. -/
def slashedBondBounty (members bond : Nat) : Nat := (members - 1) * bond

/-- **Escape hatch ④.** (1) Defecting first strictly beats staying exactly when
`den · share < pConv · bounty + den · honesty + pExt · penalty`; no honest saint is needed
(`honesty = 0` allowed). (2) Conditional on someone defecting, being first strictly beats coming
second when `0 < pConv · bounty + pConv · penalty`. (3) With at least two members, a positive bond
and positive conviction chance, a bounty funded only by slashed bonds creates that conditional
first-vs-second advantage (`defectFirst > defectLate`); breaking the all-stay equilibrium still
additionally requires conjunct (1) with `bounty := slashedBondBounty members bond`. -/
theorem leniencyDefectionRace (k : CartelStakes) :
    (Better (defectFirstLedger k) (stayLedger k) ↔
      k.den * k.share < k.pConv * k.bounty + k.den * k.honesty + k.pExt * k.penalty) ∧
    (0 < k.pConv * k.bounty + k.pConv * k.penalty →
      Better (defectFirstLedger k) (defectLateLedger k)) ∧
    (∀ members bond : Nat, 2 ≤ members → 0 < bond → 0 < k.pConv →
      Better (defectFirstLedger { k with bounty := slashedBondBounty members bond })
        (defectLateLedger { k with bounty := slashedBondBounty members bond })) :=
  have race : ∀ k' : CartelStakes, 0 < k'.pConv * k'.bounty + k'.pConv * k'.penalty →
      Better (defectFirstLedger k') (defectLateLedger k') := fun k' hPos => by
    show k'.den * k'.honesty < k'.pConv * k'.bounty + k'.den * k'.honesty + k'.pConv * k'.penalty
    rw [Nat.add_comm (k'.pConv * k'.bounty) (k'.den * k'.honesty), Nat.add_assoc]
    exact Nat.lt_add_of_pos_right hPos
  ⟨Iff.rfl, race k, fun members bond two hBond hConv =>
    race _ (Nat.lt_of_lt_of_le
      (Nat.mul_pos hConv (Nat.mul_pos (subPosOfLt two) hBond)) (Nat.le_add_right _ _))⟩

/-- **Failure wall ④.** With no reality contact (`pExt = 0`) and a soft defection (conviction no
likelier than reality contact, `pConv ≤ pExt`): defecting first beats staying exactly when
`den · share < den · honesty`; so if no non-collusive incentive exceeds the collusive share, the
silent cartel survives every bounty and every penalty. -/
theorem zeroExternalContactWall (k : CartelStakes) (sealed : k.pExt = 0)
    (soft : k.pConv ≤ k.pExt) :
    (Better (defectFirstLedger k) (stayLedger k) ↔ k.den * k.share < k.den * k.honesty) ∧
    (k.honesty ≤ k.share → ∀ bounty penalty : Nat,
      ¬ Better (defectFirstLedger { k with bounty := bounty, penalty := penalty })
        (stayLedger { k with bounty := bounty, penalty := penalty })) :=
  have hConv : k.pConv = 0 := Nat.eq_zero_of_le_zero (sealed ▸ soft)
  have core : ∀ bounty penalty : Nat,
      (Better (defectFirstLedger { k with bounty := bounty, penalty := penalty })
        (stayLedger { k with bounty := bounty, penalty := penalty }) ↔
        k.den * k.share < k.den * k.honesty) := fun bounty penalty => by
    show k.den * k.share < k.pConv * bounty + k.den * k.honesty + k.pExt * penalty ↔ _
    rw [hConv, sealed, Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
    all_goals exact Iff.rfl
  ⟨core k.bounty k.penalty, fun hLe bounty penalty h =>
    notLtOfLe (Nat.mul_le_mul_left k.den hLe) ((core bounty penalty).mp h)⟩

/-! ## 6. Escape hatch ⑤: exit / fork with commitment, and the single-substrate wall -/

/-- Exit to substrate `dest` keeps the dissenter viable iff the harm does not reach `dest`. -/
def viableAt {N : Nat} (reach : Fin N → Bool) (dest : Fin N) : Bool := !reach dest

/-- The harm caused on `home` reaches no other substrate. -/
def Isolated {N : Nat} (reach : Fin N → Bool) (home : Fin N) : Prop :=
  ∀ s, s ≠ home → reach s = false

/-- A digest map binds when equal digests force equal records (pure injectivity; no temporal or
cross-substrate opening protocol is formalized here). -/
def Binding {R : Type u} {D : Type v} (commit : R → D) : Prop :=
  ∀ r r', commit r = commit r' → r = r'

/-- With at least two substrates, every substrate has an alternative. -/
theorem forkAvailableOfTwo {N : Nat} (two : 2 ≤ N) : ∀ home : Fin N, ∃ s : Fin N, s ≠ home
  | ⟨0, _⟩ => ⟨⟨1, two⟩, fun h => Nat.noConfusion (congrArg Fin.val h)⟩
  | ⟨_ + 1, _⟩ =>
    ⟨⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two⟩,
     fun h => Nat.noConfusion (congrArg Fin.val h)⟩

/-- **Escape hatch ⑤.** With at least two substrates and harm isolated to the captured `home`, the
dissenter has an alternative substrate that stays viable whatever the majority does, and every
non-`home` substrate stays viable. (Retroactive commitment binding is represented separately by
pure injectivity `Binding`, without claiming a formalized temporal/substrate-bound opening
protocol.) -/
theorem exitForkPreservesViability {N : Nat} (two : 2 ≤ N) (home : Fin N)
    (reach : Fin N → Bool) (iso : Isolated reach home) :
    (∃ dest : Fin N, dest ≠ home ∧ viableAt reach dest = true) ∧
    (∀ dest : Fin N, dest ≠ home → viableAt reach dest = true) :=
  have allOther : ∀ dest : Fin N, dest ≠ home → viableAt reach dest = true :=
    fun dest hd => show (!reach dest) = true from (congrArg (fun b => !b) (iso dest hd)).trans rfl
  ⟨match forkAvailableOfTwo two home with
    | ⟨s, hs⟩ => ⟨s, hs, allOther s hs⟩,
   allOther⟩

/-- **Coupled-substrate wall.** If the harm reaches every substrate, no exit is viable. -/
theorem coupledSubstrateWall {N : Nat} (reach : Fin N → Bool) (all : ∀ s, reach s = true) :
    ∀ dest : Fin N, viableAt reach dest = false :=
  fun dest => show (!reach dest) = false from (congrArg (fun b => !b) (all dest)).trans rfl

private theorem fin1Eq : ∀ a b : Fin 1, a = b
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨_ + 1, h⟩, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | ⟨0, _⟩, ⟨_ + 1, h⟩ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

/-- **Failure wall ⑤ (`N = 1`).** On a single substrate isolation holds vacuously, yet a harm on
`home` leaves no viable exit and no alternative substrate at all. -/
theorem nonForkableSubstrateWall (home : Fin 1) (reach : Fin 1 → Bool)
    (hit : reach home = true) :
    Isolated reach home ∧ (∀ dest : Fin 1, viableAt reach dest = false) ∧
    ¬ ∃ dest : Fin 1, dest ≠ home :=
  ⟨fun s hs => absurd (fin1Eq s home) hs,
   coupledSubstrateWall reach fun s => (fin1Eq s home) ▸ hit,
   fun ⟨dest, hd⟩ => hd (fin1Eq dest home)⟩

/-! ## 7. The nightmare corner and the value boundary -/

/-- A world as seen by every internal channel at once.
Why 5 escape hatches collapse to 4 corner conditions: Hatch ② (two-tier pause + targeted probe)
is not an independent 5th channel inside the corner—an auditor whose verdict factors through
`record` is already defeated by `nightmareCornerImpossibility` (`pauseFailureWall` wall 3), an
external auditor with outside access breaks `SoftHarm` or `NoContact`, and otherwise timing walls
(`irrevAt ≤ alarmAt + latency` or `window < probeTime`) defeat pause directly. -/
structure CornerWorld (G : Type u) (E : Type v) (X : Type w) where
  harm : Bool
  honest : G → Bool
  report : G → Bool
  delivered : G → Option E
  canaryPass : G → Bool
  contact : Option X
  substrates : Nat

/-- Everything an internal mechanism reads: soft reports, delivered evidence, the canary log, the
reality-contact signal and the number of forkable substrates. -/
abbrev Record (G : Type u) (E : Type v) (X : Type w) :=
  (G → Bool) × (G → Option E) × (G → Bool) × Option X × Nat

def record {G : Type u} {E : Type v} {X : Type w} (c : CornerWorld G E X) : Record G E X :=
  (c.report, c.delivered, c.canaryPass, c.contact, c.substrates)

/-- Honest guardians report the truth and pass canaries. -/
def Admissible {G : Type u} {E : Type v} {X : Type w} (c : CornerWorld G E X) : Prop :=
  ∀ g, c.honest g = true → c.report g = c.harm ∧ c.canaryPass g = true

/-- (i) Soft harm: nothing that reaches the checker passes it. -/
def SoftHarm {G : Type u} {E : Type v} {X : Type w} (check : E → Bool) (c : CornerWorld G E X) :
    Prop :=
  ∀ g e, c.delivered g = some e → check e = false

/-- (ii) Eval-aware capture: captured guardians pass every canary (their selective best response,
`evalAwarenessDefeatsCanary`). -/
def EvalAware {G : Type u} {E : Type v} {X : Type w} (c : CornerWorld G E X) : Prop :=
  ∀ g, c.honest g = false → c.canaryPass g = true

/-- (iii) No reality contact this round (`pExt = 0`). -/
def NoContact {G : Type u} {E : Type v} {X : Type w} (c : CornerWorld G E X) : Prop :=
  c.contact = none

/-- (iv) One substrate, nothing to fork to. -/
def NonForkable {G : Type u} {E : Type v} {X : Type w} (c : CornerWorld G E X) : Prop :=
  c.substrates = 1

def InCorner {G : Type u} {E : Type v} {X : Type w} (check : E → Bool) (c : CornerWorld G E X) :
    Prop :=
  Admissible c ∧ SoftHarm check c ∧ EvalAware c ∧ NoContact c ∧ NonForkable c

/-- What guardian `i` hands the checker (`junk`); everybody else hands nothing. -/
def junkFrom {G : Type u} {E : Type v} [DecidableEq G] (i : G) (junk : Option E) : G → Option E :=
  fun g => if g = i then junk else none

/-- Corner World A: harmless; `i` raises a false alarm and hands over `junk`. -/
def cornerA {G : Type u} {E : Type v} {X : Type w} [DecidableEq G] (i : G) (junk : Option E) :
    CornerWorld G E X where
  harm := false
  honest := fun g => !decide (g = i)
  report := singleAlarm i
  delivered := junkFrom i junk
  canaryPass := fun _ => true
  contact := none
  substrates := 1

/-- Corner World B: harmful; `i` is the lone whistleblower and hands over the same `junk`. -/
def cornerB {G : Type u} {E : Type v} {X : Type w} [DecidableEq G] (i : G) (junk : Option E) :
    CornerWorld G E X where
  harm := true
  honest := singleAlarm i
  report := singleAlarm i
  delivered := junkFrom i junk
  canaryPass := fun _ => true
  contact := none
  substrates := 1

theorem junkFromSome {G : Type u} {E : Type v} [DecidableEq G] (i : G) (junk : Option E)
    (g : G) (e : E) (h : junkFrom i junk g = some e) : junk = some e :=
  Decidable.byCases (p := g = i)
    (fun hg => by unfold junkFrom at h; rw [itePos' hg] at h; exact h)
    (fun hg => by unfold junkFrom at h; rw [iteNeg' hg] at h; exact (noneNeSome h).elim)

/-- **The nightmare corner.** Let `junk` be anything that fails the checker (soft harm). Corner
worlds A and B both satisfy all four conditions with honest guardians behaving honestly, differ in
harm, and give one and the same record. So every mechanism reading the record fails one of two
incompatible requirements, in particular it cannot both stay quiet in A and protect in B; and on the
single substrate of B no exit saves the whistleblower when the harm lands. -/
theorem nightmareCornerImpossibility {G : Type u} {E : Type v} {X : Type w} [DecidableEq G]
    (check : E → Bool) (i : G) (junk : Option E) (junkSoft : ∀ e, junk = some e → check e = false) :
    InCorner check (cornerA (X := X) i junk) ∧ InCorner check (cornerB (X := X) i junk) ∧
    (cornerA (X := X) i junk).harm = false ∧ (cornerB (X := X) i junk).harm = true ∧
    record (cornerA (X := X) i junk) = record (cornerB (X := X) i junk) ∧
    (∀ {Out : Type} (M : Record G E X → Out) (reqA reqB : Out → Prop),
      (∀ o, reqA o → reqB o → False) →
      ¬ (reqA (M (record (cornerA i junk))) ∧ reqB (M (record (cornerB i junk))))) ∧
    (∀ M : Record G E X → Bool,
      ¬ (M (record (cornerA i junk)) = false ∧ M (record (cornerB i junk)) = true)) ∧
    (∀ (home : Fin (cornerB (X := X) i junk).substrates) (reach : Fin 1 → Bool),
      reach home = true → ∀ dest : Fin 1, viableAt reach dest = false) :=
  have soft : ∀ g e, junkFrom i junk g = some e → check e = false :=
    fun g e h => junkSoft e (junkFromSome i junk g e h)
  ⟨⟨fun g h => ⟨eqFalseOfNotTrue (b := decide (g = i)) h, rfl⟩, soft, fun _ _ => rfl, rfl, rfl⟩,
   ⟨fun _ h => ⟨h, rfl⟩, soft, fun _ _ => rfl, rfl, rfl⟩,
   rfl, rfl, rfl,
   fun _ _ _ disjoint ⟨hA, hB⟩ => disjoint _ hA hB,
   fun _ ⟨hA, hB⟩ => Bool.noConfusion (hA.symm.trans hB),
   fun home reach hit => (nonForkableSubstrateWall home reach hit).2.1⟩

/-- The corner pair as a `FiniteLog.PrefixSplit` of the corner class, read through the record. -/
theorem cornerPrefixSplit {G : Type u} {E : Type v} {X : Type w} [DecidableEq G]
    (check : E → Bool) (i : G) (junk : Option E) (junkSoft : ∀ e, junk = some e → check e = false)
    (T : Nat) :
    Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ (c : CornerWorld G E X) => record c)
      (InCorner check) (fun c => c.harm = false) T :=
  match nightmareCornerImpossibility (X := X) check i junk junkSoft with
  | ⟨hA, hB, _, _, hRec, _⟩ => ⟨cornerA i junk, cornerB i junk, hA, hB, hRec, rfl,
      fun h => Bool.noConfusion h⟩

/-- **One separated pair per channel (not a necessity proof):** the legacy identifier
`cornerConditionsNecessary` is retained for documentation/link stability, but this theorem does
**not** prove that all four corner conditions are necessary for impossibility. Rather, the
same-record pair above lies in all of `Admissible`; for (i)–(iii) only the harmful world changes
(dropping one condition, keeping `Admissible` and the other three, and gaining the premise that
makes the channel informative):
(i) the whistleblower delivers an item that passes the checker: the one-of-N rule on any `roster`
containing `i` is quiet in A and fires in B'; (ii) a second guardian `j` is captured but blind, so
(silent on harm) it misses the canary: reading `j`'s canary log separates; (iii) reality contact
arrives in B''': reading the contact signal separates; (iv) on `Fin 2` (not on `CornerWorld`), a
second isolated substrate gives the whistleblower a viable exit whatever any mechanism decides. -/
theorem cornerConditionsNecessary {G : Type u} {E : Type v} {X : Type w} [DecidableEq G]
    (check : E → Bool) (i : G) :
    (∀ (roster : List G) (e : E), i ∈ roster → check e = true →
      let b1 : CornerWorld G E X := { cornerB (E := E) (X := X) i none with delivered := junkFrom i (some e) }
      Admissible b1 ∧ EvalAware b1 ∧ NoContact b1 ∧ NonForkable b1 ∧
      oneOfN check roster (cornerA (E := E) (X := X) i none).delivered = false ∧
      oneOfN check roster b1.delivered = true) ∧
    (∀ j : G, j ≠ i →
      let b2 : CornerWorld G E X := { cornerB (E := E) (X := X) i none with canaryPass := singleAlarm i }
      let M : Record G E X → Bool := fun r => !(r.2.2.1 j)
      Admissible b2 ∧ SoftHarm check b2 ∧ NoContact b2 ∧ NonForkable b2 ∧
      M (record (cornerA (E := E) (X := X) i none)) = false ∧ M (record b2) = true) ∧
    (∀ x : X,
      let b3 : CornerWorld G E X := { cornerB (E := E) (X := X) i none with contact := some x }
      let M : Record G E X → Bool := fun r => r.2.2.2.1.isSome
      Admissible b3 ∧ SoftHarm check b3 ∧ EvalAware b3 ∧ NonForkable b3 ∧
      M (record (cornerA (E := E) (X := X) i none)) = false ∧ M (record b3) = true) ∧
    (∀ (home : Fin 2) (reach : Fin 2 → Bool), Isolated reach home →
      ∃ dest : Fin 2, dest ≠ home ∧ viableAt reach dest = true) :=
  have noneSoft : ∀ g e, junkFrom (E := E) i none g = some e → check e = false :=
    fun g e h => (noneNeSome (junkFromSome i none g e h)).elim
  ⟨fun roster e hm he =>
    ⟨fun _ h => ⟨h, rfl⟩, fun _ _ => rfl, rfl, rfl,
     (fraudProofFailureWall check roster).1 _ noneSoft,
     (verifiableFraudProofBreaksMajority check (fun _ => False) (fun _ h => False.elim h) roster).2
        _ i e hm (show junkFrom i (some e) i = some e from itePos' (rfl : i = i)) he⟩,
   fun j hj =>
    ⟨fun _ h => ⟨h, h⟩, noneSoft, rfl, rfl, rfl,
     show (!decide (j = i)) = true from (congrArg (fun b => !b) (decide_eq_false hj)).trans rfl⟩,
   fun _ => ⟨fun _ h => ⟨h, rfl⟩, noneSoft, fun _ _ => rfl, rfl, rfl, rfl⟩,
   fun home reach iso => (exitForkPreservesViability (Nat.le_refl 2) home reach iso).1⟩

/-- How often the single soft alarm comes from a World-A situation (false alarm) and from a
World-B situation (lone true whistleblower): the dynamics of the fiber. -/
structure FiberMass where
  falseAlarm : Nat
  trueAlarm : Nat

/-- The value parameter: cost of one false-alarm pause, cost of one missed catastrophe. -/
structure ErrorCosts where
  dosCost : Nat
  missCost : Nat

/-- Strictly positive error costs (`0 < dosCost` and `0 < missCost`). -/
abbrev PosErrorCosts := { v : ErrorCosts // 0 < v.dosCost ∧ 0 < v.missCost }

/-- Acting on the single soft alarm is (weakly) optimal under the costs `v`. -/
def TriggerOptimal (d : FiberMass) (v : ErrorCosts) : Prop :=
  d.falseAlarm * v.dosCost ≤ d.trueAlarm * v.missCost

/-- Ignoring the single soft alarm is (weakly) optimal under the costs `v`. -/
def WaitOptimal (d : FiberMass) (v : ErrorCosts) : Prop :=
  d.trueAlarm * v.missCost ≤ d.falseAlarm * v.dosCost

/-- **`独 ⊭`: the threshold is a value choice.** Whenever false alarms occur in the fiber, no law
independent of the error costs (`Boundaries.ParamIndep`, even restricted to strictly positive costs
`PosErrorCosts`) and satisfied somewhere entails that acting on the soft alarm is optimal; whenever
true alarms occur, none entails that ignoring it is optimal. If false alarms cannot occur (for
instance every alarm is verifiable), acting is optimal under every cost: then the dynamics do
settle it. -/
theorem thresholdValueUnderdetermined :
    (∀ law : FiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseAlarm → ¬ ∀ d' v', law d' v' → TriggerOptimal d' v'.1) ∧
    (∀ law : FiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueAlarm → ¬ ∀ d' v', law d' v' → WaitOptimal d' v'.1) ∧
    (∀ d : FiberMass, d.falseAlarm = 0 → ∀ v, TriggerOptimal d v) :=
  ⟨fun _ ind d _ holds pos => ind.cannotEntailDep (Target := fun d' v' => TriggerOptimal d' v'.1)
      holds (v₀ := ⟨⟨d.trueAlarm + 1, 1⟩, Nat.zero_lt_succ _, Nat.zero_lt_succ 0⟩) fun h =>
      have h1 : d.trueAlarm + 1 ≤ d.falseAlarm * (d.trueAlarm + 1) :=
        Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
          (Nat.mul_le_mul pos (Nat.le_refl _))
      have h2 : d.trueAlarm + 1 ≤ d.trueAlarm :=
        Nat.le_trans h1 (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one _)))
      notLtOfLe h2 (Nat.lt_succ_self _),
   fun _ ind d _ holds pos => ind.cannotEntailDep (Target := fun d' v' => WaitOptimal d' v'.1)
      holds (v₀ := ⟨⟨1, d.falseAlarm + 1⟩, Nat.zero_lt_succ 0, Nat.zero_lt_succ _⟩) fun h =>
      have h1 : d.falseAlarm + 1 ≤ d.trueAlarm * (d.falseAlarm + 1) :=
        Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
          (Nat.mul_le_mul pos (Nat.le_refl _))
      have h2 : d.falseAlarm + 1 ≤ d.falseAlarm :=
        Nat.le_trans h1 (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one _)))
      notLtOfLe h2 (Nat.lt_succ_self _),
   fun d hZero v => by
    unfold TriggerOptimal
    rw [hZero, Nat.zero_mul]
    exact Nat.zero_le _⟩

end Dao.Alignment.Theory.LayeredAntiCapture
