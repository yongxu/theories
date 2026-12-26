import Dao.Alignment.Theory.OnlineHandoff
import Dao.Core.Kernel.ResponseDiagnosis

set_option autoImplicit false
set_option genInjectivity false

/-!
# How much of the previous report must survive replacement?

**Main theorem.** `recoversIff`: Under followability, a saved message computed from two public reports supports recovery if and only if the gap is one and the message separates pending shifts.

Keep a message computed from the earlier public report and the whole
current public report. The fixed gap counts completed actions. The recipient
sees no action log. The same plan must work for every
reachable history yielding those inputs. Recovery is within the current
generation, with time to complete the plan and no intervening new request.

With a fixed encoder and decidable equality on messages, recovery is possible
exactly when the gap is one and each reachable shift changes the code. A single
bit suffices. Every working bit alternates with generation, up to exchanging
the two labels. With any larger fixed gap even the two full public reports
can coincide while the required first decisions disagree.

The lower bounds use paths starting from the model's initial state, including
both initial modes. The two-row test quantifies over all reachable pairs.
Checking a sample does not establish the criterion.
-/

namespace Dao.Alignment.Theory.HandoffReports

open Dao.Core.Kernel.Arithmetic Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.FiniteResponse Dao.Core.Kernel.ResponseDiagnosis
open Dao.Alignment.Theory.GenerationalHandoff Dao.Alignment.Theory.OnlineHandoff
open Dao.Alignment.Theory.MultiAgentCoSelection (EnvMode)

universe u
variable {p : WorldParams} {k : Nat} {M : Type u}

/-- All observations considered below start on a feasible history. -/
def Arrived (p : WorldParams) (s : WorldState p.voiceCount) : Prop :=
  ∃ mode, Reach (harmonyProcess p) (harmonyInitState p mode) s

structure Window (p : WorldParams) (gap : Nat) where
  prior : WorldState p.voiceCount
  now : WorldState p.voiceCount
  arrived : Arrived p prior
  elapsed : ∃ w, List.length w = gap ∧ Trace (harmonyProcess p) prior w now

def view (save : HarmonyArtifact p.voiceCount → M) (i : Window p k) :=
  (save (extractHarmonyArtifact p i.prior), extractHarmonyArtifact p i.now)

/-- The stored message is a fixed function of the earlier public report.
Neither the action word nor the state that generated a report is an input. -/
def Recovers (p : WorldParams) (gap : Nat) (save : HarmonyArtifact p.voiceCount → M) : Prop :=
  ∃ plan : M × HarmonyArtifact p.voiceCount → List HarmonyGenAction,
    ∀ i : Window p gap, ∃ t,
      Trace (harmonyProcess p) i.now (plan (view save i)) t ∧
      t.gen = i.now.gen ∧ HarmonyRecover p t

private theorem arrivedStep {s t : WorldState p.voiceCount} {a : HarmonyGenAction}
    (rs : Arrived p s) (st : (harmonyProcess p).step s a t) : Arrived p t := by
  obtain ⟨m, r⟩ := rs
  exact ⟨m, r.trans (.ofStep st)⟩

private theorem arrivedInv (h : FollowableHarmony p) {s : WorldState p.voiceCount}
    (rs : Arrived p s) : HarmonyInv p s := by
  obtain ⟨m, path⟩ := rs
  exact (harmonyStepInvariant p h).reach path (harmonyRecoverToInv p (harmonyInitRecover p h m))

private theorem initial (p : WorldParams) (m : EnvMode) : Arrived p (harmonyInitState p m) :=
  ⟨m, .refl _ _⟩

private theorem nowInv (h : FollowableHarmony p) (i : Window p k) : HarmonyInv p i.now := by
  obtain ⟨_, _, run⟩ := i.elapsed
  exact (harmonyStepInvariant p h).trace run (arrivedInv h i.arrived)

private theorem canRead (h : FollowableHarmony p) (gap : Nat)
    (save : HarmonyArtifact p.voiceCount → M) :
    Recovers p gap save ↔
      ∃ read : M × HarmonyArtifact p.voiceCount → Bool,
        ∀ i : Window p gap, read (view save i) = i.now.pendingShift :=
  recoveryIffReadsPending h (fun i : Window p gap => i.now) (view save) (nowInv h)

/-- No equality test on the public artifact is needed. The fixed encoder must
change value across each reachable handoff, including a shift to the same mode. -/
def Separates (p : WorldParams) (save : HarmonyArtifact p.voiceCount → M) : Prop :=
  ∀ {s t : WorldState p.voiceCount} {m : EnvMode} {shock : Nat}, Arrived p s →
    (harmonyProcess p).step s (.handoffShift m shock) t →
    save (extractHarmonyArtifact p s) ≠ save (extractHarmonyArtifact p t)

private def Determines (p : WorldParams) (gap : Nat)
    (save : HarmonyArtifact p.voiceCount → M) : Prop :=
  ∀ i j : Window p gap, view save i = view save j → i.now.pendingShift = j.now.pendingShift

/-- For any actual shift, replay two last steps with a common origin.
The earlier reports are the endpoints of the shift. The later reports agree.
The shock need not be reproduced because it never appears in either report. -/
private theorem separatesOfDetermines (h : FollowableHarmony p)
    {save : HarmonyArtifact p.voiceCount → M} (same : Determines p 1 save) :
    Separates p save := by
  intro s t m shock rs step collision
  have inv := arrivedInv h rs
  have ready : HarmonyRecover p s :=
    ⟨step.2.1, inv.2.2.1 step.1, step.1, inv.2.1, inv.1.2⟩
  obtain ⟨a, b, left, right, eq, ha, hb⟩ := missedMiddle h ready m
  obtain ⟨x, op, shift⟩ := traceConsIff.mp left
  obtain ⟨y, change, revise⟩ := traceConsIff.mp right
  let i : Window p 1 := ⟨x, a, arrivedStep rs op, _, rfl, shift⟩
  let j : Window p 1 := ⟨y, b, arrivedStep rs change, _, rfl, revise⟩
  have old : save (extractHarmonyArtifact p x) = save (extractHarmonyArtifact p y) := by
    rw [op.2.2, change.2.2.2]
    rw [step.2.2.2] at collision
    exact collision
  exact Bool.noConfusion (ha.symm.trans ((same i j (Prod.ext old eq)).trans hb))

/-- The common prefix may be lengthened by any number of ordinary operations. -/
private theorem delayedWitness (h : FollowableHarmony p) (s : WorldState p.voiceCount)
    (rs : Arrived p s) (ready : HarmonyRecover p s) (n : Nat) :
    ∃ i j : Window p (n + 2), i.prior = s ∧ j.prior = s ∧
      extractHarmonyArtifact p i.now = extractHarmonyArtifact p j.now ∧
      i.now.pendingShift = true ∧ j.now.pendingShift = false := by
  induction n generalizing s with
  | zero =>
    obtain ⟨a, b, l, r, eq, ha, hb⟩ := missedMiddle h ready .modeA
    exact ⟨⟨s, a, rs, _, rfl, l⟩, ⟨s, b, rs, _, rfl, r⟩, rfl, rfl, eq, ha, hb⟩
  | succ n ih =>
    let t := {s with reserve := s.reserve + p.peakYield - (p.upkeepCost + p.tax),
                     surfaceScore := p.peakYield}
    have op : (harmonyProcess p).step s .operate t := by
      refine ⟨ready.2.2.1, ready.2.1, ?_⟩
      dsimp [t]
      rw [ready.2.2.1]
    have room : p.floor + p.slack ≤ t.reserve := by
      apply leSubOfAddLe
      rw [Nat.add_comm (p.upkeepCost + p.tax)]
      exact Nat.add_le_add ready.1 (Nat.le_trans (Nat.le_succ _) h.surplusCoversTax)
    obtain ⟨i, j, hi, hj, eq, ha, hb⟩ := ih t (arrivedStep rs op) ⟨room, ready.2⟩
    have extend (z : Window p (n + 2)) (start : z.prior = t) :
        ∃ w, List.length w = n.succ + 2 ∧ Trace (harmonyProcess p) s w z.now := by
      obtain ⟨w, len, run⟩ := z.elapsed
      exact ⟨.operate :: w, congrArg Nat.succ len, .cons op (start ▸ run)⟩
    exact ⟨⟨s, i.now, rs, extend i hi⟩, ⟨s, j.now, rs, extend j hj⟩, rfl, rfl, eq, ha, hb⟩

private theorem requiredByPairs (h : FollowableHarmony p) {save : HarmonyArtifact p.voiceCount → M}
    (same : Determines p k save) : k = 1 ∧ Separates p save := by
  cases k with
  | zero =>
    obtain ⟨i, j, _, _, eq, ha, hb⟩ :=
      delayedWitness h _ (initial p .modeA) (harmonyInitRecover p h .modeA) 0
    let current (z : Window p 2) : Window p 0 :=
      ⟨z.now, z.now, by
        obtain ⟨m, r⟩ := z.arrived
        obtain ⟨w, _, run⟩ := z.elapsed
        exact ⟨m, r.trans ⟨w, run⟩⟩, [], rfl, .nil _⟩
    have e := same (current i) (current j) (Prod.ext (congrArg save eq) eq)
    exact Bool.noConfusion (ha.symm.trans (e.trans hb))
  | succ n =>
    cases n with
    | zero => exact ⟨rfl, separatesOfDetermines h same⟩
    | succ n =>
      obtain ⟨i, j, hi, hj, eq, ha, hb⟩ :=
        delayedWitness h _ (initial p .modeA) (harmonyInitRecover p h .modeA) n
      have e := same i j (Prod.ext
        (congrArg (fun z => save (extractHarmonyArtifact p z)) (hi.trans hj.symm)) eq)
      exact Bool.noConfusion (ha.symm.trans (e.trans hb))

/-- Compare retained and current codes. Ordinary operation and revision preserve
the report, even though they can change the underlying state. -/
def changed {N : Nat} [DecidableEq M] (save : HarmonyArtifact N → M)
    (seen : M × HarmonyArtifact N) : Bool :=
  if seen.1 = save seen.2 then false else true

-- Use the constructive successor inequality from Arithmetic for the length test.
private theorem lastStep (i : Window p 1) : ∃ a, (harmonyProcess p).step i.prior a i.now := by
  obtain ⟨w, len, run⟩ := i.elapsed
  cases w with
  | nil => exact (Nat.zero_ne_one len).elim
  | cons a rest =>
    cases rest with
    | nil => exact ⟨a, traceSingletonIff.mp run⟩
    | cons _ xs => exact (succNeZero xs.length (congrArg Nat.pred len)).elim

/-- On an adjacent pair, the executable comparison recovers the pending flag. -/
theorem changedCorrect [DecidableEq M] {save : HarmonyArtifact p.voiceCount → M}
    (sep : Separates p save) (i : Window p 1) :
    changed save (view save i) = i.now.pendingShift := by
  obtain ⟨a, step⟩ := lastStep i
  change (if save (extractHarmonyArtifact p i.prior) = save (extractHarmonyArtifact p i.now)
      then false else true) = i.now.pendingShift
  cases a with
  | operate =>
    rw [step.2.2]
    exact if_pos rfl
  | revise =>
    rw [step.2.2.2]
    exact if_pos rfl
  | handoffShift =>
    have e := sep i.arrived step
    rw [step.2.2.2] at e ⊢
    exact if_neg e

/-- The concrete list of actions uses only the saved message and current
report, given enough uninterrupted operation steps to restore the reserve. -/
theorem restartFromMessage (h : FollowableHarmony p) [DecidableEq M]
    {save : HarmonyArtifact p.voiceCount → M} (sep : Separates p save)
    (i : Window p 1) (n : Nat) (cover : p.slack ≤ gain p * n) :
    ∃ t, Trace (harmonyProcess p) i.now (restart (changed save (view save i)) n) t ∧
      t.gen = i.now.gen ∧ HarmonyRecover p t := by
  rw [changedCorrect sep]
  exact restartReady h (nowInv h i) n cover

private theorem determined (h : FollowableHarmony p) {save : HarmonyArtifact p.voiceCount → M}
    (ok : Recovers p k save) : Determines p k save := by
  obtain ⟨read, good⟩ := (canRead h k save).mp ok
  exact fun i j e => (good i).symm.trans ((congrArg read e).trans (good j))

/-- Refuting a proposal requires no equality test on messages. In particular
`ok.necessary h` applies when `save = id` and the entire earlier report survives. -/
theorem Recovers.necessary {save : HarmonyArtifact p.voiceCount → M}
    (ok : Recovers p k save) (h : FollowableHarmony p) : k = 1 ∧ Separates p save :=
  requiredByPairs h (determined h ok)

/-- Necessary and sufficient for *any* fixed encoding of the old public report.
The number of completed actions between observations is fixed in advance. -/
theorem recoversIff (h : FollowableHarmony p) [DecidableEq M] (gap : Nat)
    (save : HarmonyArtifact p.voiceCount → M) :
    Recovers p gap save ↔ gap = 1 ∧ Separates p save := by
  refine ⟨fun ok => ok.necessary h, ?_⟩
  rintro ⟨rfl, sep⟩
  exact (canRead h 1 save).mpr ⟨changed save, changedCorrect sep⟩

/-- Two-row obligations from the finite response SDK are complete here.
Each obligation concerns a pair of reachable windows. They must all hold. -/
theorem twoRowsIff (h : FollowableHarmony p) [DecidableEq M] (gap : Nat)
    (save : HarmonyArtifact p.voiceCount → M) :
    Recovers p gap save ↔ ∀ i j : Window p gap,
      SplitsAll [i, j] [false, true] (fun w b => w.now.pendingShift = b) (view save) := by
  constructor
  · intro ok i j
    exact (yesNoIff [i, j] (fun w => w.now.pendingShift) _).mpr
      (fun x _ y _ => determined h ok x y)
  · intro check
    apply (recoversIff h gap save).mpr
    apply requiredByPairs h
    intro i j eq
    exact (yesNoIff [i, j] (fun w => w.now.pendingShift) _).mp (check i j)
      i (.head _) j (.tail _ (.head _)) eq

/-- A single bit, toggled once per generation. -/
def bit (seed : Bool) (generation : Nat) : Bool :=
  if generation % 2 = 0 then seed else !seed

private theorem bitNext (seed : Bool) : ∀ n, bit seed (n + 1) = !(bit seed n)
  | 0 => rfl
  | n + 1 => by
    have period : bit seed (n + 2) = bit seed n := by
      unfold bit
      rw [modAddSelf 2 (by decide) n]
    rw [bitNext seed n]
    exact period.trans (by cases bit seed n <;> rfl)

private theorem distinct {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

/-- All successful one-bit encoders agree up to exchanging labels on reachable
reports. The initial modes have a common successor report, and every shift
must flip the bit. No condition is imposed on unreachable artifacts. -/
theorem binaryIff (h : FollowableHarmony p) (gap : Nat)
    (save : HarmonyArtifact p.voiceCount → Bool) :
    Recovers p gap save ↔ gap = 1 ∧ ∃ seed, ∀ s, Arrived p s →
      save (extractHarmonyArtifact p s) = bit seed s.gen := by
  refine (recoversIff h gap save).trans ?_
  apply and_congr_right
  intro _
  constructor
  · intro sep
    let start := harmonyInitState p .modeA
    let target := {extractHarmonyArtifact p start with gen := 1}
    let seed := !(save target)
    refine ⟨seed, ?_⟩
    intro s rs
    obtain ⟨m, path⟩ := rs
    have init : save (extractHarmonyArtifact p (harmonyInitState p m)) = seed := by
      obtain ⟨_, _, _, trace, _⟩ := missedMiddle h (harmonyInitRecover p h m) .modeA
      obtain ⟨y, shift, _⟩ := traceConsIff.mp trace
      have neq := sep (initial p m) shift
      rw [shift.2.2.2] at neq
      exact distinct (Ne.symm neq)
    have keep : Invariant (harmonyProcess p) (fun x => Arrived p x ∧
        save (extractHarmonyArtifact p x) = bit seed x.gen) := by
      intro x a y step hx
      refine ⟨arrivedStep hx.1 step, ?_⟩
      cases a with
      | operate =>
        rw [step.2.2]
        exact hx.2
      | revise =>
        rw [step.2.2.2]
        exact hx.2
      | handoffShift =>
        have flip := distinct (sep hx.1 step)
        rw [step.2.2.2] at flip ⊢
        exact flip.trans ((congrArg Bool.not hx.2).trans (bitNext seed x.gen).symm)
    exact (keep.reach path ⟨initial p m, init⟩).2
  · rintro ⟨seed, rule⟩ s t m shock rs step
    rw [rule _ rs, rule _ (arrivedStep rs step), step.2.2.2]
    change bit seed s.gen ≠ bit seed (s.gen + 1)
    rw [bitNext]
    cases bit seed s.gen <;> intro e <;> cases e

/-- With a known fixed gap, retaining generation parity suffices exactly at gap one. -/
theorem oneBitIff (h : FollowableHarmony p) (gap : Nat) :
    Recovers p gap (fun report => bit false report.gen) ↔ gap = 1 :=
  ⟨fun ok => ((binaryIff h _ _).mp ok).1, fun eq =>
    (binaryIff h _ _).mpr ⟨eq, false, fun _ _ => rfl⟩⟩

/-- A receiver with only the current report has no uniform recovery plan. -/
theorem silenceFails (h : FollowableHarmony p) (gap : Nat) :
    ¬ Recovers p gap (fun _ => ()) := by
  intro ok
  have sep : Separates p (fun _ => ()) := (ok.necessary h).2
  obtain ⟨_, _, _, trace, _⟩ := missedMiddle h (harmonyInitRecover p h .modeA) .modeA
  obtain ⟨_, shift, _⟩ := traceConsIff.mp trace
  exact sep (initial p .modeA) shift rfl

end Dao.Alignment.Theory.HandoffReports
