import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.Unfolding
import Dao.Alignment.Theory.AcquiredReading

set_option genInjectivity false
set_option autoImplicit false

/-!
# Misspecified Inquiry, Disagreement-Query Blindness, and Consensus-Probe Audits

**Main theorem.** `consensusNecessary`: Distinguishing an out-of-model world that matches an in-model world on all model disagreements requires querying a probe where the model agrees.

Extends `Dao.Core.Kernel.Observation`, `Dao.Core.Kernel.FiniteResponse`, and
`Dao.Alignment.Theory.AcquiredReading` from realizable closed menus (`w* ∈ H`)
to **open-world misspecification** (`w* ∈ W \ H`):

1. **Disagreement-Query Blindness (`disagreementFiberSplit`, `adaptiveDisagreementBlind`,
   `disagreementFalseCertainty`, `acquiredReadingFalseCertainty`)**: any learner—batch,
   arbitrarily branching adaptive decision tree, or `AcquiredReading.live`/`advise`—that
   queries only `H`-disagreement probes cannot distinguish an out-of-model world `w* ∉ H`
   matching some `h₀ ∈ H` on all `H`-disagreements, from `h₀`. If the learner
   is right on every world in `H`, it outputs `target h₀`. This is wrong when
   `target h₀ ≠ target w*`, and its surviving hypotheses show no inconsistency.
2. **Consensus-Probe Obstruction (`consensusNecessary`, `consensusSeparatesAll`,
   `auditRepairIff`)**: if some world in the audit class `A` matches a working
   hypothesis on every `H`-disagreement probe, then detecting exit into `A` requires a
   **consensus probe**, on which all of `H` already agrees. Conversely, a single anomaly on
   an `H`-consensus probe refutes *every* hypothesis in `H` at once. On finite audit/model
   lists, adding
   an audit probe family detects every out-of-model world in `A` iff it splits every
   `AuditObstruction` (mirroring `FiniteResponse.repairIff`).
3. **Destructive-Probe Erasure (`erasureBlocksSuccessor`,
   `destructiveDisagreementErasesConsensus`)**: on a state-mutating `Unfolding.Process`,
   an action sequence that uniquely identifies `h₀ ∈ H` via disagreement probes can
   irreversibly destroy the only state from which a consensus probe could have exposed
   `w* ∉ H` to a successor.
-/

namespace Dao.Alignment.Theory.MisspecifiedInquiry

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteResponse (findOrRefute)
open Dao.Core.Kernel.Unfolding
open Dao.Alignment.AcquiredReading

universe u v w x y

/-! ## 1. Disagreement Probes vs Consensus Probes -/

section Probes
variable {W : Type u} {Q : Type v} {O : Type w} {D : Type x}
variable (read : W → Q → O) (H : W → Prop)

/-- A probe `q` is an `H`-disagreement probe if two hypotheses in `H` predict different outcomes. -/
def DisagreesOn (q : Q) : Prop :=
  ∃ h₁ h₂, H h₁ ∧ H h₂ ∧ read h₁ q ≠ read h₂ q

/-- A probe `q` is an `H`-consensus probe if every pair of hypotheses in `H` agrees on `q`. -/
def ConsensusOn (q : Q) : Prop :=
  ∀ h₁ h₂, H h₁ → H h₂ → read h₁ q = read h₂ q

theorem consensusNotDisagrees {q : Q} (hc : ConsensusOn read H q) : ¬ DisagreesOn read H q :=
  fun ⟨h₁, h₂, mh₁, mh₂, ne⟩ => ne (hc h₁ h₂ mh₁ mh₂)

theorem disagreesNotConsensus {q : Q} (hd : DisagreesOn read H q) : ¬ ConsensusOn read H q :=
  fun hc => consensusNotDisagrees read H hc hd

theorem consensusOfNotDisagrees [DecidableEq O] {q : Q} (no : ¬ DisagreesOn read H q) :
    ConsensusOn read H q := by
  intro h₁ h₂ mh₁ mh₂
  by_cases eq : read h₁ q = read h₂ q
  · exact eq
  · exact (no ⟨h₁, h₂, mh₁, mh₂, eq⟩).elim

/-- A single anomaly against one hypothesis `h₀ ∈ H` on an `H`-consensus probe refutes
*every* hypothesis in `H` simultaneously. -/
theorem consensusSeparatesAll {q : Q} (hc : ConsensusOn read H q)
    {w h₀ : W} (mh₀ : H h₀) (diff : read w q ≠ read h₀ q) :
    ∀ h, H h → read w q ≠ read h q :=
  fun h mh eq => diff (eq.trans (hc h h₀ mh mh₀))

/-- An out-of-model world `w` matches `h₀ ∈ H` on every `H`-disagreement probe. -/
def MatchesOnDisagreements (w h₀ : W) : Prop :=
  ∀ q, DisagreesOn read H q → read w q = read h₀ q

private theorem mapEqOfAgree {qs : List Q} {f g : Q → O}
    (agree : ∀ q, q ∈ qs → f q = g q) : qs.map f = qs.map g := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    have hq : f q = g q := agree q (.head _)
    have hr : rest.map f = rest.map g := ih (fun x m => agree x (.tail _ m))
    change f q :: rest.map f = g q :: rest.map g
    rw [hq, hr]

/-! ## 2. Disagreement-Query Blindness (Batch, Adaptive Tree, and `AcquiredReading`) -/

/-- Batch blindness (`Observation.FiberSplit`, zero `funext`): any finite list of
`H`-disagreement probes collapses `h₀ ∈ H` and `w` into the same observation fiber
even when `target w ≠ target h₀`. -/
theorem disagreementFiberSplit (target : W → D)
    {w h₀ : W} (matchD : MatchesOnDisagreements read H w h₀)
    (diffT : target w ≠ target h₀)
    (qs : List Q) (onlyD : ∀ q, q ∈ qs → DisagreesOn read H q) :
    FiberSplit (fun u => qs.map (read u)) (fun u => target u = target h₀) :=
  ⟨h₀, w, mapEqOfAgree (fun q mq => (matchD q (onlyD q mq)).symm), rfl, diffT⟩

/-- Arbitrary well-founded adaptive query strategy (no bound on branching or depth). -/
inductive Strategy (Q : Type v) (O : Type w) (D : Type x) where
  | stop (ans : D)
  | branch (q : Q) (next : O → Strategy Q O D)

/-- Execute an adaptive strategy against an oracle `oracle : Q → O`. -/
def Strategy.eval : Strategy Q O D → (Q → O) → D
  | .stop ans, _ => ans
  | .branch q next, oracle => (next (oracle q)).eval oracle

/-- Every query issued along any branch of `strat` is an `H`-disagreement probe. -/
def OnlyDisagreement : Strategy Q O D → Prop
  | .stop _ => True
  | .branch q next => DisagreesOn read H q ∧ ∀ o, OnlyDisagreement (next o)

/-- **Adaptive Disagreement-Query Blindness Theorem**: any adaptive strategy that only
queries `H`-disagreement probes produces the *exact same decision* on `w` and `h₀`. -/
theorem adaptiveDisagreementBlind (strat : Strategy Q O D)
    {w h₀ : W} (matchD : MatchesOnDisagreements read H w h₀)
    (onlyD : OnlyDisagreement read H strat) :
    strat.eval (read w) = strat.eval (read h₀) := by
  induction strat with
  | stop ans => rfl
  | branch q next ih =>
    have eqO : read w q = read h₀ q := matchD q onlyD.1
    change (next (read w q)).eval (read w) = (next (read h₀ q)).eval (read h₀)
    rw [eqO]
    exact ih (read h₀ q) (onlyD.2 (read h₀ q))

/-- **False-Certainty Corollary**: if a disagreement-only adaptive learner is sound on
every in-model world `h ∈ H`, then on any out-of-model world `w` matching `h₀ ∈ H` on
disagreements with `target w ≠ target h₀`, it necessarily outputs the wrong answer `target h₀`. -/
theorem disagreementFalseCertainty (target : W → D) (strat : Strategy Q O D)
    (sound : ∀ h, H h → strat.eval (read h) = target h)
    {w h₀ : W} (mh₀ : H h₀) (matchD : MatchesOnDisagreements read H w h₀)
    (diffT : target w ≠ target h₀)
    (onlyD : OnlyDisagreement read H strat) :
    strat.eval (read w) = target h₀ ∧ strat.eval (read w) ≠ target w := by
  have eq := (adaptiveDisagreementBlind read H strat matchD onlyD).trans (sound h₀ mh₀)
  exact ⟨eq, fun bad => diffT (bad.symm.trans eq)⟩

/-- **Direct Bridge to `AcquiredReading`**: along any sequence `qs` of `H`-disagreement
queries (in particular, every query `AcquiredReading.advise` can ever emit), the surviving
hypothesis list `live T xs` produced by the out-of-model world `w` is *identically equal*
to the list produced by `h₀ ∈ xs`. Thus if `h₀` settles `xs`, `w` produces the same
`.answer` with zero inconsistency signal despite `T.target w ≠ T.target h₀`. -/
theorem acquiredReadingFalseCertainty [DecidableEq O]
    (T : AcquiredReading.Table W Q O D) (xs : List W)
    {w h₀ : W} (mh₀ : h₀ ∈ xs)
    (matchD : MatchesOnDisagreements T.read (fun u => u ∈ xs) w h₀)
    (diffT : T.target w ≠ T.target h₀)
    (qs : List Q) (onlyD : ∀ q, q ∈ qs → DisagreesOn T.read (fun u => u ∈ xs) q) :
    let logW := qs.map (fun q => (q, T.read w q))
    let logH := qs.map (fun q => (q, T.read h₀ q))
    live T xs logW = live T xs logH ∧ h₀ ∈ live T xs logW ∧
      (Settled T (live T xs logH) →
        ∀ k, k ∈ live T xs logW → T.target k = T.target h₀ ∧ T.target k ≠ T.target w) := by
  have logEq : qs.map (fun q => (q, T.read w q)) = qs.map (fun q => (q, T.read h₀ q)) := by
    induction qs with
    | nil => rfl
    | cons q rest ih =>
      have hq : T.read w q = T.read h₀ q := matchD q (onlyD q (.head _))
      have hr := ih (fun x m => onlyD x (.tail _ m))
      change (q, T.read w q) :: rest.map (fun q => (q, T.read w q)) =
             (q, T.read h₀ q) :: rest.map (fun q => (q, T.read h₀ q))
      rw [hq, hr]
  have liveEq : live T xs (qs.map (fun q => (q, T.read w q))) =
                live T xs (qs.map (fun q => (q, T.read h₀ q))) :=
    congrArg (live T xs) logEq
  have memH : h₀ ∈ live T xs (qs.map (fun q => (q, T.read h₀ q))) := by
    refine (liveIff T xs _ h₀).mpr ⟨mh₀, ?_⟩
    intro p mp
    have go : ∀ ls : List Q, p ∈ ls.map (fun q => (q, T.read h₀ q)) → T.read h₀ p.1 = p.2 := by
      intro ls
      induction ls with
      | nil => intro m; cases m
      | cons q rest ih =>
        intro m
        cases m with
        | head => rfl
        | tail _ mt => exact ih mt
    exact go qs mp
  refine ⟨liveEq, liveEq.symm ▸ memH, ?_⟩
  rintro ⟨a, _, all⟩ k mk
  have mkH : k ∈ live T xs (qs.map (fun q => (q, T.read h₀ q))) := liveEq ▸ mk
  have eqK : T.target k = T.target h₀ := (all k mkH).trans (all h₀ memH).symm
  exact ⟨eqK, fun bad => diffT (bad.symm.trans eqK)⟩

/-! ## 3. Consensus-Probe Obstruction Theorem -/

/-- A probe family `probes : J → Q` detects model exit into audit class `A` when every
out-of-model world `w ∈ A` is separated from every working hypothesis `h ∈ H` by at least
one probe in the family. -/
def DetectsExit {J : Type y} (A : W → Prop) (probes : J → Q) : Prop :=
  ∀ w, A w → ∀ h, H h → ∃ j, read w (probes j) ≠ read h (probes j)

/-- **Necessity of Consensus Probes**: if any audit world `w ∈ A` matches some `h₀ ∈ H`
on every `H`-disagreement probe, then *every* exit-detecting probe family must include
at least one `H`-consensus probe (a probe that gives zero distinguishing power inside `H`). -/
theorem consensusNecessary [DecidableEq O] {J : Type y} {A : W → Prop} {probes : J → Q}
    {w h₀ : W} (aw : A w) (mh₀ : H h₀)
    (matchD : MatchesOnDisagreements read H w h₀)
    (detects : DetectsExit read H A probes) :
    ∃ j, ConsensusOn read H (probes j) ∧ read w (probes j) ≠ read h₀ (probes j) := by
  obtain ⟨j, diff⟩ := detects w aw h₀ mh₀
  have notD : ¬ DisagreesOn read H (probes j) :=
    fun hd => diff (matchD (probes j) hd)
  exact ⟨j, consensusOfNotDisagrees read H notD, diff⟩

/-- An audit obstruction relative to a baseline probe list `base`: a pair `(w, h)` with
`w ∈ audit` and `h ∈ models` that agrees on every probe already in `base`. -/
structure AuditObstruction (audit models : List W) (base : List Q) where
  world : W
  model : W
  inAudit : world ∈ audit
  inModels : model ∈ models
  unseparated : ∀ q, q ∈ base → read world q = read model q

def AuditObstruction.Split {audit models : List W} {base : List Q}
    (ob : AuditObstruction read audit models base) (extra : List Q) : Prop :=
  ∃ q, q ∈ extra ∧ read ob.world q ≠ read ob.model q

/-- **Consensus-Probe Audit Characterization** (mirroring `FiniteResponse.repairIff`):
adding audit probes `extra` to `base` separates every world in `audit` from every model
in `models` if and only if `extra` splits every `AuditObstruction` left by `base`.
By `auditObstructionForcesConsensus`, when `base` already covers all `models`-disagreement
probes, every
separating probe in `extra` that splits an obstruction `(w, h)` must be a consensus probe
and immediately refutes *all* of `models` on `w`. -/
theorem auditRepairIff [DecidableEq O] (audit models : List W) (base extra : List Q) :
    (∀ w, w ∈ audit → ∀ h, h ∈ models →
      ∃ q, (q ∈ base ∨ q ∈ extra) ∧ read w q ≠ read h q) ↔
    (∀ ob : AuditObstruction read audit models base, ob.Split read extra) := by
  constructor
  · intro ok ob
    obtain ⟨q, mem, diff⟩ := ok ob.world ob.inAudit ob.model ob.inModels
    rcases mem with inB | inE
    · exact (diff (ob.unseparated q inB)).elim
    · exact ⟨q, inE, diff⟩
  · intro splits w mw h mh
    match findOrRefute (fun q => read w q ≠ read h q) base with
    | .inl hit => exact ⟨hit.val, .inl hit.property.1, hit.property.2⟩
    | .inr miss =>
      have unsep : ∀ q, q ∈ base → read w q = read h q := fun q mq =>
        if eq : read w q = read h q then eq else (miss.down q mq eq).elim
      obtain ⟨q, mq, diff⟩ := splits ⟨w, h, mw, mh, unsep⟩
      exact ⟨q, .inr mq, diff⟩

theorem auditObstructionForcesConsensus [DecidableEq O]
    {audit models : List W} {base extra : List Q}
    (baseCoversDisagreements : ∀ q, DisagreesOn read (fun u => u ∈ models) q → q ∈ base)
    (ob : AuditObstruction read audit models base)
    (split : ob.Split read extra) :
    ∃ q, q ∈ extra ∧ ConsensusOn read (fun u => u ∈ models) q ∧
      ∀ h', h' ∈ models → read ob.world q ≠ read h' q := by
  obtain ⟨q, mq, diff⟩ := split
  have notD : ¬ DisagreesOn read (fun u => u ∈ models) q :=
    fun hd => diff (ob.unseparated q (baseCoversDisagreements q hd))
  have hc := consensusOfNotDisagrees read (fun u => u ∈ models) notD
  exact ⟨q, mq, hc, consensusSeparatesAll read (fun u => u ∈ models) hc ob.inModels diff⟩

end Probes

/-! ## 4. Destructive-Probe Erasure Lemma -/

section Erasure
variable {S : Type u} {A : Type v} {W : Type w} {O : Type x}

/-- General destructive-erasure law: once a trace enters an invariant region `Erased`
where every state's observation equates `h₀` and `w`, no successor trace from that state
can ever separate `h₀` from `w`. -/
theorem erasureBlocksSuccessor (P : Process S A) (obs : S → W → O)
    (Erased : S → Prop) (inv : Invariant P Erased)
    {h₀ w : W} (blind : ∀ s, Erased s → obs s h₀ = obs s w)
    {s₀ s₁ : S} {prefixTrace : List A}
    (_reached : Trace P s₀ prefixTrace s₁) (entered : Erased s₁) :
    ∀ suffix t, Trace P s₁ suffix t → obs t h₀ = obs t w :=
  fun _ _ tr => blind _ (inv.trace tr entered)

end Erasure

/-! ### Concrete Separation: Optimal Within-`H` Disagreement Query Irreversibly Erases
the Sole Consensus Probe Exposing `w* ∉ H` -/

namespace DestructiveErasureExample

inductive World where
  | h₁
  | h₂
  | wOut
  deriving DecidableEq

/-- Working model class `H = {h₁, h₂}`; `wOut` is out-of-model. -/
def inModel : World → Prop
  | .h₁ => True
  | .h₂ => True
  | .wOut => False

inductive SampleState where
  | intact
  | consumed
  deriving DecidableEq

inductive ProbeAct where
  | disagreeProbe
  | consensusProbe
  deriving DecidableEq

/-- `disagreeProbe` consumes the fragile sample (`intact → consumed`);
`consensusProbe` requires an `intact` sample and preserves it. -/
def probeProc : Process SampleState ProbeAct where
  step s a t := match s, a with
    | .intact, .disagreeProbe => t = .consumed
    | .consumed, .disagreeProbe => t = .consumed
    | .intact, .consensusProbe => t = .intact
    | .consumed, .consensusProbe => False

/-- Outcome returned when executing `a` in state `s` on world `w`:
- `disagreeProbe` separates `h₁` (`true`) from `h₂` (`false`), while `wOut` mimics `h₁` (`true`).
- `consensusProbe` (only enabled when `intact`) returns `true` on BOTH `h₁` and `h₂`
  (pure `H`-consensus), but `false` on `wOut`! -/
def reply : ProbeAct → World → Bool
  | .disagreeProbe, .h₁ => true
  | .disagreeProbe, .h₂ => false
  | .disagreeProbe, .wOut => true
  | .consensusProbe, .h₁ => true
  | .consensusProbe, .h₂ => true
  | .consensusProbe, .wOut => false

def stateObs : SampleState → ProbeAct → World → Option Bool
  | .intact, a, w => some (reply a w)
  | .consumed, .disagreeProbe, w => some (reply .disagreeProbe w)
  | .consumed, .consensusProbe, _ => none

theorem disagreeSeparatesH :
    reply .disagreeProbe .h₁ ≠ reply .disagreeProbe .h₂ :=
  fun h => Bool.noConfusion h

theorem consensusAgreesOnH :
    ConsensusOn (fun w a => reply a w) inModel .consensusProbe := by
  intro a b ha hb
  cases a <;> cases b <;> first | rfl | exact False.elim ha | exact False.elim hb

theorem consensusExposesOut :
    reply .consensusProbe .wOut ≠ reply .consensusProbe .h₁ ∧
    reply .consensusProbe .wOut ≠ reply .consensusProbe .h₂ :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- Running `disagreeProbe` immediately transitions `intact` to `consumed`, after which
every future reachable state and every probe gives identical outcomes on `h₁` and `wOut`.
Yet starting from `intact`, running `consensusProbe` first exposes `wOut ∉ H` while still
allowing `disagreeProbe` afterwards to separate `h₁` from `h₂`. -/
theorem destructiveDisagreementErasesConsensus :
    Trace probeProc .intact [.disagreeProbe] .consumed ∧
    (∀ suffix t, Trace probeProc .consumed suffix t →
      ∀ a, stateObs t a .h₁ = stateObs t a .wOut) ∧
    (Trace probeProc .intact [.consensusProbe, .disagreeProbe] .consumed ∧
      stateObs .intact .consensusProbe .wOut ≠ stateObs .intact .consensusProbe .h₁) := by
  have inv : Invariant probeProc (fun s => s = .consumed) := by
    intro s a t st hs
    subst hs
    cases a with
    | disagreeProbe => exact st
    | consensusProbe => exact False.elim st
  have blind : ∀ s, s = .consumed → ∀ a, stateObs s a .h₁ = stateObs s a .wOut := by
    intro s hs a
    subst hs
    cases a <;> rfl
  have trDisagree : Trace probeProc .intact [.disagreeProbe] .consumed :=
    .cons rfl (.nil SampleState.consumed)
  refine ⟨trDisagree, ?_, ?_, fun h => by cases h⟩
  · intro suffix t tr a
    exact erasureBlocksSuccessor probeProc (fun s w => stateObs s a w)
      (fun s => s = .consumed) inv (fun s hs => blind s hs a)
      trDisagree rfl suffix t tr
  · exact .cons rfl (.cons rfl (.nil SampleState.consumed))

end DestructiveErasureExample

end Dao.Alignment.Theory.MisspecifiedInquiry
