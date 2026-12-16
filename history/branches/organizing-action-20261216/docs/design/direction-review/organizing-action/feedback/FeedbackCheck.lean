import Charges
import Limited
import Disturbance
import TwiceOpen
import Cut
import Duration
import TwoReadouts
import WhenToLook
import Crossed
import Elapsed
import OneRepair
import GateSignal

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

example : (size sample.u,size sample.v) = (3,1) ∧
    size (send false blank sample.u []) = 3 :=
  ⟨rfl,(opening sample.positive).2⟩

example : (burden 3 0 false,burden 3 2 false) = (0,2) ∧
    (burden 3 0 true,burden 3 2 true) = (2,0) ∧
    (burden 4 0 false,burden 4 0 true) = (0,0) := by decide

example : inheritAt onePort 5 0 false true = false ∧
    inheritAt onePort 5 2 false true = true ∧
    inheritAt bothPorts 5 0 false true = true ∧
    inheritAt onePort 4 0 false true = true := by decide

example : ¬ CanRead 3 4 (fun z => bit (2*z)) ∧ CanRead 3 5 (fun z => bit (2*z)) := by
  rw [bit_bound,bit_bound]; decide

example : readings [single true,single true] [some true,some false,none] =
    readings [single true,single true] [none,none,none] :=
  (erased _ (by decide) _ _ rfl).1

example : Binary (drain [single true,single true] 1) := by
  rw [before_pairs]; decide

example : whole [single true,single true] 0 [] =
    [some true,some false,some true,some false] ∧
    whole [single true,single true] 1 [] =
    [some true,some false,none,some false] ∧
    whole [single true,single true] 1 [quiet] =
    [some true,some false,some true,some false] := by decide

example : ¬ (∃ writer, (Fork.window sample false).works 0 writer) ∧
    (Fork.window sample false).works 1 (draft sample) ∧
    (Fork.window sample true).works 0 (draft sample) := by
  rw [← Window.exact,← Window.exact,Fork.access,Fork.access,Fork.access]
  decide

example : ∀ d, size (Route.use (Fork.window sample false) 1 37 d).ear = 0 :=
  (Route.delayed ..).mpr (.inr (by decide))

example : wire (Route.run [some false,some true,none,some false]).1 = false ∧
    wire (Route.run [some false,some true,some false,some true]).1 = false ∧
    wire (Route.run [some false,some true,some false]).1 = false ∧
    wire (Route.run [some false,some true,some true]).1 = true := by decide

namespace Arrival

example : CanCommit (· ≤ 5) false 1 ∧ ¬ CanCommit (· ≤ 6) false 1 ∧
    CanCommit (· ≤ 6) true 1 := by rw [capped,capped,capped]; decide

example : ¬ WithNotice (fun _ => True) (fun n => n%2) true := by
  rw [notice_iff]
  exact fun ok => (by decide : 0 ≠ 2) (ok 0 2 trivial trivial rfl)

example : live [single false,single false] 1 [] = [false,true,false,true] ∧
    live (List.replicate 4 (single false)) 4 [quiet] = [false,true,false,true,true] ∧
    live (List.replicate 6 (single false)) 6 [quiet] = [false,true,false,true,false,true,true] :=
  by decide

example : Timely sample ∧
    ¬ Timely ⟨unitWork,unitWork,rfl,rfl,Nat.le_refl _,rfl⟩ := by
  rw [width,width]; decide

example : (∀ b, Possible sample [false,true,false,true,false] b) ∧
    ¬ (∀ b, Possible sample [false,true,false,true,false,false] b) := by
  rw [← prompt _ (by decide),← prompt _ (by decide)]
  decide

example (d : H) :
    ¬ (∃ writer, (openingPair true).works 0 writer) ∧
    Finished sample (openingPair true).desk.extra (useNow (openingPair true) 0 d empty) := by
  rw [Window.exact,Window.when,size,onset]
  exact ⟨by decide,joint _ _ _ (by decide)⟩

example : Timely sample ∧ ¬ WaitsForCertainty sample ∧ ¬ Minimal sample := by
  rw [width,start_iff,Author.minimum]
  decide

example : WaitsForCertainty ⟨sample.u,sample.u,rfl,rfl,Nat.le_refl _,rfl⟩ := by
  rw [start_iff]
  decide

example (q : Window sample) (i : Nat) (d : H) :
    size (Author.deliver (Author.simple true (fun _ => false)) q i d d).ear = 0 :=
  Author.steady _ _ _ _ (by decide)

example : MayEnd sample 0 [false,true,true] true ∧
    MayEnd sample 0 [false,true,true,false,false] false := nested sample (by decide) false false

example (f : Propose) : ¬ (Handles sample 0 f ∧ Handles sample 1 f) :=
  parity_matters _ (by decide) f

example (q : Window sample) (i : Nat) (d e : H) (even : size q.desk.ear % 2 = 0) :
    size (Author.deliver (Author.testing false) q i d e).ear = 0 :=
  Author.restored _ _ _ _ _ even (by decide)

example : Author.costs false true = (0,2) ∧ Author.costs true true = (2,0) :=
  Author.separable.2

namespace Repair

example : bothRepeated [false,true,true,true,true] = false ∧
    bothRepeated [false,true,true,false,false] = true := by decide

example : loss true (true,true) = false ∧ loss false (true,true) = true ∧
    adjust false both (true,true) = clear := by decide

example : Universal false outletOnly ruleOnly ∧ ¬ Universal true ruleOnly outletOnly :=
  ⟨attainable.1,by rw [classify]; decide⟩

example (s : Field sample) : (s.lesson false true).probes = true ∧
    (Witness.connect (s.lesson true true)).spent = 4 :=
  ⟨s.when_changed ..,s.listener _ _ (by decide)⟩

example : let ts : List Trial :=
      [⟨false,false,true⟩,⟨true,false,true⟩,⟨true,false,false⟩,⟨false,false,true⟩]
    let p := (initial sample).series ts
    p.2 = 4 ∧ charge p.1.wires = 2 := by
  dsimp only
  rw [((initial sample).costs _ (by decide)).1,((initial sample).costs _ (by decide)).2]
  decide

example (fault : Bool) :
    (Twin.carry sample fault false).due false fault true = 0 ∧
    (Twin.carry sample fault true).due false fault true = 2 ∧
    (Twin.carry sample fault false).due true fault true = 2 ∧
    (Twin.carry sample fault true).due true fault true = 0 := by
  simp only [(Twin.next _ _ _ _ _ (by decide : 2 ≤ count sample)).1]
  cases fault <;> decide

example : (replaceLine (Twin.trained sample true)).due false false true = 2 :=
  (compensation sample (by decide)).2.2.2

end Repair

namespace Repair.InUse

example (s : Wires) (x : Encounter sample) (fault : Bool) :
    outside (useDraft x fault s).ear = 0 := (outcome x fault s (by decide)).1

example : (diagnose true false).rule = true ∧
    (diagnose true false).outlet = true ∧ (diagnose true false).skipMark = true ∧
    (Choice.compensate false).rule = false := by decide

example (x : Encounter sample) (fault : Bool) (test : x.probes = true) :
    let s := stateWith x fault true true
    size (deliver x fault s).ear = 0 ∧
    reply (startWith x s) fault = none ∧
    charge (useDraft x fault s).wires = charge s + 2 := by
  have wide : 2 ≤ count sample := by decide
  let s := stateWith x fault true true
  have a : exposed x s = true := (realize x fault true true test).1
  have b : via (wire s.2) fault = true := (realize x fault true true test).2
  dsimp only
  have e : size (deliver x fault s).ear = 0 := by
    rw [bill _ _ _ wide]
    change (if via (via (wire s.2) fault) (exposed x s) then 2 else 0) = 0
    rw [a,b]; rfl
  refine ⟨e,?_,?_⟩
  · rw [(sources x fault s wide).2,a,b]; rfl
  · rw [(corrected x fault s wide).2.2,a,b]; rfl

end Repair.InUse

namespace OneLook

example : Possible [single false] [true] 2 ∧ ¬ Possible [single false] [true] 0 := by
  have a := passive [single false] true 1 2 rfl
  have b := passive [single false] true 1 0 rfl
  exact ⟨a.mpr (by decide),fun h => (by decide : ¬ 2 ≤ 0) (b.mp h).2.1⟩

example : (∃ xs : List Bool, xs.length = 2 ∧ Possible [single false] xs 3) ∧
    ¬ Possible [single false] [true,true] 3 := by
  refine ⟨(window _ _ _ rfl).mpr (by decide),?_⟩
  exact fun h => (by decide : ¬ 2%2 = 1) ((passive [single false] true 2 3 rfl).mp h).1

example : early [single false] true true = early [single false] true false ∧
    later [single false] true true ≠ later [single false] true false := by decide

end OneLook

namespace ReturnWord

example : CanTell two two 4 ∧ ¬ CanTell two two 2 := by
  rw [restored,restored]; decide

example : voices [] (reflect 1 true) = [false] ∧
    voices [single true] (reflect 1 false) = [false,true,false] := by decide

example : voices [] (code 1 true) = [false,false] ∧
    voices [single true] (code 1 true) = [false,false,false] := by decide

example : (∃ p, Fits 4 2 7 10 p) ∧ ¬ (∃ p, Fits 4 2 6 10 p) ∧
    ¬ (∃ p, Fits 4 2 7 8 p) := by
  rw [price_iff,price_iff,price_iff]; unfold Price Budget; omega

example : (∃ p, Exchange 1 2 4 (perform p)) ∧ ¬ (∃ send, Exchange 1 2 2 send) := by
  rw [same_range 1 2 2,silence_iff,silence_iff]; unfold Budget; omega

example (w : Work) : (∃ p, Joint w 4 5 8 p ∧ ∀ b, Affordable 4 4 (p b)) ∧
    ¬ (∃ p, Joint w 4 5 8 p ∧ ∀ b, Affordable 4 3 (p b)) := by
  rw [joint_price,joint_price]; unfold Price Budget; omega

example : (∃ p, Serial 4 9 12 p) ∧ ¬ (∃ p, Serial 4 8 12 p) ∧
    (∃ p, Serial 3 7 9 p) ∧ ¬ (∃ enc, ByBeat 3 7 9 enc) := by
  rw [serial_iff,serial_iff,serial_iff,by_beat_iff]; omega

example : (due sample two usual,due sample four usual) = (some 0,some 0) ∧
    (due sample two changed,due sample four changed) = (some 2,some 2) :=
  consequence sample

end ReturnWord

namespace ReturnWord

-- A shared live record twice, with opposite common continuations.
example : (∃ u, EmptyAt [] [true,true,true] u ∧ EmptyAt (mark false) [true,true] u) ∧
    (¬ ∃ u, BackAt [] [true,true,true] u ∧ BackAt (mark false) [true,true] u) ∧
    (∃ u, BackAt [] (nearWord true) u ∧ BackAt (mark false) (nearWord true) u) ∧
    (¬ ∃ u, EmptyAt [] (nearWord true) u ∧ EmptyAt (mark false) (nearWord true) u) := by
  rw [joint_empty,shared_finish,shared_finish,joint_empty]
  decide

example : voices [] [true,true,true] = [false,false] ∧
    voices (mark false) [true,true] = [false,false] ∧
    voices [] (nearWord true) = [false,false,true] ∧
    voices (mark false) (nearWord true) = [false,false,true] := by decide

example : Begins false sample 3 4 6 (yieldPlan 1) :=
  (begins_iff ..).mpr (unannounced 3 (by decide)).1

example : (∃ p, Offered 2 2 4 6 p) ∧ (∀ p n, ¬ Transfer 2 3 n (perform p)) ∧
    (∀ p k, ¬ Transfer 2 k 5 (perform p)) := by
  refine ⟨⟨_,at_two⟩,?_,?_⟩
  · intro p n ok; have := two_obstruction (by decide : 2 ≤ 2) ok; omega
  · intro p k ok; have := two_obstruction (by decide : 2 ≤ 2) ok; omega

example : (¬ ∃ p, OnPage (priorJob 0) 2 2 3 4 5 6 p) ∧
    (∃ p, OnPage (priorJob 1) 2 2 3 4 5 6 p) := by
  rw [material_boundary,material_boundary,previous_length,previous_length]; decide

example : (∃ f : Writer, AfterOld sample false briefPlan (fun _ => f)) ∧
    (¬ ∃ p, ∃ f : Writer, AfterOld sample true p (fun _ => f)) :=
  ⟨(one_correction sample).1,(one_correction sample).2.1⟩

example : (∃ p, ClearBy 10 29 48 p ∧ NoLateTest 10 p) ∧
    (¬ ∃ p, ClearBy 10 29 47 p ∧ NoLateTest 10 p) ∧
    (∃ p, ClearBy 10 30 32 p ∧ NoLateTest 10 p) ∧
    (¬ ∃ p, ClearBy 10 30 31 p ∧ NoLateTest 10 p) := by
  simp only [departure_price _ _ _ (by decide : 2 ≤ 10),Deadlines]; decide

example : (∃ p, Share 10 11 30 10 9 19 p) ∧
    (¬ ∃ p, Share 10 11 30 10 9 18 p) ∧
    (¬ ∃ p, Share 10 11 30 9 19 28 p) ∧
    (¬ ∃ p, Share 10 11 30 19 8 27 p) := by
  rw [split_price 10 _ _ _ _ (by decide),split_price 10 _ _ _ _ (by decide),
      split_price 10 _ _ _ _ (by decide),split_price 10 _ _ _ _ (by decide)]
  decide

-- Same movements, one stop signal, different participant providing it.
example :
    signal true 2 (mark true) [false,true,true] = [.write false] ∧
    signal true 2 (edge true) [false,true,false,true] =
      [.write false,.write true,.tell true true] ∧
    signal false 2 (edge true) [false,true,false,true] =
      [.write false,.write true,.tell false true] := by decide

end ReturnWord

end Arrival

#print axioms directed
#print axioms signal
#print axioms direct
#print axioms transmitted
#print axioms stopping
#print axioms opening
#print axioms again
#print axioms balance
#print axioms deadline
#print axioms free
#print axioms even_cost
#print axioms same_time
#print axioms universal_cap
#print axioms individual_cap
#print axioms combined
#print axioms restored
#print axioms recorded
#print axioms wire_return
#print axioms inherits
#print axioms copy_iff
#print axioms can_prepare
#print axioms Lab.updated
#print axioms Lab.copies
#print axioms Lab.frozen
#print axioms Fork.first_cost
#print axioms Fork.second_cost
#print axioms Fork.one_event
#print axioms Fork.same_desk
#print axioms Fork.residue_at
#print axioms Fork.rivals
#print axioms first_read
#print axioms change_at
#print axioms lost
#print axioms can_read_iff
#print axioms bit_bound
#print axioms forced
#print axioms next_bit
#print axioms throughout
#print axioms visible
#print axioms synchronous
#print axioms retained
#print axioms erased
#print axioms faithful
#print axioms three_symbols
#print axioms before_pairs
#print axioms visit_pages
#print axioms blind
#print axioms only_rule
#print axioms remembers
#print axioms Window.same_cost
#print axioms Window.optimal
#print axioms Fork.opportunity
#print axioms PulsesOnly.hidden
#print axioms PulsesOnly.at_least_three
#print axioms PulsesOnly.cost
#print axioms PulsesOnly.enough
#print axioms PulsesOnly.bounded
#print axioms PulsesOnly.available
#print axioms fixed_length
#print axioms one_per_beat
#print axioms stored
#print axioms identical
#print axioms draft_cost
#print axioms first_use
#print axioms Window.bill
#print axioms Window.when
#print axioms Window.exact
#print axioms Fork.access
#print axioms one_late
#print axioms waiting_loses
#print axioms Route.follows
#print axioms Route.ignores
#print axioms Route.persists
#print axioms Route.bill
#print axioms Route.output
#print axioms Route.guaranteed
#print axioms Route.inherited
#print axioms Route.delayed
#print axioms Route.mixed
#print axioms Route.four_enough
#print axioms Route.four_needed
#print axioms runs_online
#print axioms same_signals
#print axioms equal_charges
#print axioms unequal_charges
#print axioms jobs
#print axioms Arrival.train
#print axioms Arrival.complete
#print axioms Arrival.remaining
#print axioms Arrival.shape
#print axioms Arrival.reachable
#print axioms Arrival.latch
#print axioms Arrival.ambiguous
#print axioms Arrival.budget
#print axioms Arrival.at_amount
#print axioms Arrival.known
#print axioms Arrival.notice_iff
#print axioms Arrival.fifth
#print axioms Arrival.capped
#print axioms Arrival.reopen
#print axioms Arrival.track_eq
#print axioms Arrival.echoes
#print axioms Arrival.at_handoff
#print axioms Arrival.scan_marks
#print axioms Arrival.charge
#print axioms Arrival.work_from_mark
#print axioms Arrival.together_eq
#print axioms Arrival.determined
#print axioms Arrival.joint
#print axioms Arrival.next_visit
#print axioms Arrival.pending
#print axioms Arrival.accumulated
#print axioms Arrival.by_handoff
#print axioms Arrival.width
#print axioms Arrival.can_still_be
#print axioms Arrival.prompt
#print axioms Arrival.retained_after
#print axioms Arrival.premature
#print axioms Arrival.disturbed
#print axioms Arrival.timeline
#print axioms Arrival.latest
#print axioms Arrival.start_iff
#print axioms Arrival.small_queue
#print axioms Arrival.force_first
#print axioms Arrival.necessary
#print axioms Arrival.Pen.accounting
#print axioms Arrival.Pen.bill
#print axioms Arrival.Author.continuous
#print axioms Arrival.Author.no_tick
#print axioms Arrival.Author.per_beat
#print axioms Arrival.Author.intact
#print axioms Arrival.Author.on_time
#print axioms Arrival.Author.patient
#print axioms Arrival.Author.minimum
#print axioms Arrival.play_eq
#print axioms Arrival.effect
#print axioms Arrival.Author.delivered
#print axioms Arrival.Author.risk
#print axioms Arrival.Author.steady
#print axioms Arrival.Author.without_revision
#print axioms Arrival.Author.reversed
#print axioms Arrival.nested
#print axioms Arrival.forced
#print axioms Arrival.parity_matters
#print axioms Arrival.no_false_alarm
#print axioms Arrival.check_later
#print axioms Arrival.handles
#print axioms Arrival.no_final
#print axioms Arrival.only_twice
#print axioms Arrival.twice_enough
#print axioms Arrival.projected
#print axioms Arrival.Author.reads_own
#print axioms Arrival.Author.switching
#print axioms Arrival.Author.restored
#print axioms Arrival.Author.indistinguishable
#print axioms Arrival.Author.same_outcome
#print axioms Arrival.Author.change_one
#print axioms Arrival.Author.exposures
#print axioms Arrival.Author.controls
#print axioms Arrival.Author.altered
#print axioms Arrival.Author.third_sign
#print axioms Arrival.Author.pause_once
#print axioms Arrival.Author.separable
#print axioms Arrival.Author.acts_on_offer
#print axioms Arrival.repeated
#print axioms Arrival.visible_change
#print axioms Arrival.error_iff
#print axioms Arrival.error_cost
#print axioms Arrival.Encounter.delivery
#print axioms Arrival.Encounter.local_error
#print axioms Arrival.Encounter.cost
#print axioms Arrival.Encounter.closed
#print axioms Arrival.Repair.single_event
#print axioms Arrival.Repair.fed
#print axioms Arrival.Repair.received
#print axioms Arrival.Repair.bill
#print axioms Arrival.Repair.reuse
#print axioms Arrival.Repair.learns
#print axioms Arrival.Repair.classify
#print axioms Arrival.Repair.either_order
#print axioms Arrival.Repair.min_returns
#print axioms Arrival.Repair.attainable
#print axioms Arrival.Repair.cannot_freeze
#print axioms Arrival.Repair.one_left
#print axioms Arrival.Repair.charges
#print axioms Arrival.Repair.both_fire
#print axioms Arrival.Repair.need_order
#print axioms Arrival.Repair.Field.prior_balance
#print axioms Arrival.Repair.Field.when_attached
#print axioms Arrival.Repair.Field.when_changed
#print axioms Arrival.Repair.Field.expense
#print axioms Arrival.Repair.Field.after
#print axioms Arrival.Repair.Field.paired
#print axioms Arrival.Repair.Field.use_later
#print axioms Arrival.Repair.Field.later_iff
#print axioms Arrival.Repair.from_blank
#print axioms Arrival.Repair.detected
#print axioms Arrival.Repair.Witness.local_cost
#print axioms Arrival.Repair.Witness.remembers
#print axioms Arrival.Repair.Witness.reads
#print axioms Arrival.Repair.Witness.budget
#print axioms Arrival.Repair.Witness.chooses
#print axioms Arrival.Repair.Shared.same_target
#print axioms Arrival.Repair.Shared.same
#print axioms Arrival.Repair.physical
#print axioms Arrival.Repair.derived
#print axioms Arrival.Repair.decoded
#print axioms Arrival.Repair.local_change
#print axioms Arrival.Repair.update
#print axioms Arrival.Repair.pays
#print axioms Arrival.Repair.Trial.flat
#print axioms Arrival.Repair.Field.effect
#print axioms Arrival.Repair.Field.expense_now
#print axioms Arrival.Repair.Field.retains
#print axioms Arrival.Repair.Field.costs
#print axioms Arrival.Repair.Field.bounded
#print axioms Arrival.Repair.length_of_draft
#print axioms Arrival.Repair.Field.record
#print axioms Arrival.Repair.Field.listener
#print axioms Arrival.Repair.Field.draft_cost
#print axioms Arrival.Repair.same_inputs
#print axioms Arrival.Repair.Twin.first
#print axioms Arrival.Repair.Twin.same_total
#print axioms Arrival.Repair.Twin.next
#print axioms Arrival.Repair.Twin.repeats
#print axioms Arrival.Repair.Twin.missing
#print axioms Arrival.Repair.duration
#print axioms Arrival.Repair.clock_rival
#print axioms Arrival.Repair.compensation
#print axioms Arrival.Repair.writing
#print axioms Arrival.Repair.InUse.at_most_one
#print axioms Arrival.Repair.InUse.no_clock
#print axioms Arrival.Repair.InUse.first_readout
#print axioms Arrival.Repair.InUse.start_step
#print axioms Arrival.Repair.InUse.midpoint
#print axioms Arrival.Repair.InUse.pair
#print axioms Arrival.Repair.InUse.changed
#print axioms Arrival.Repair.InUse.clean
#print axioms Arrival.Repair.InUse.finish
#print axioms Arrival.Repair.InUse.same_pages
#print axioms Arrival.Repair.InUse.available
#print axioms Arrival.Repair.InUse.initial_ports
#print axioms Arrival.Repair.InUse.pages
#print axioms Arrival.Repair.InUse.wrong
#print axioms Arrival.Repair.InUse.outcome
#print axioms Arrival.Repair.InUse.ready
#print axioms Arrival.Repair.InUse.corrected
#print axioms Arrival.Repair.InUse.joint_cost
#print axioms Arrival.Repair.InUse.later
#print axioms Arrival.Repair.InUse.Choice.history
#print axioms Arrival.Repair.InUse.Choice.result
#print axioms Arrival.Repair.InUse.Choice.four
#print axioms Arrival.Repair.InUse.Choice.good
#print axioms Arrival.Repair.InUse.Choice.now_iff
#print axioms Arrival.Repair.InUse.Choice.rival
#print axioms Arrival.Repair.InUse.Choice.identical
#print axioms Arrival.Repair.InUse.Choice.bill
#print axioms Arrival.Repair.InUse.Choice.completed
#print axioms Arrival.Repair.InUse.Choice.works_iff
#print axioms Arrival.Repair.InUse.Choice.later_iff
#print axioms Arrival.Repair.InUse.pair_choice
#print axioms Arrival.Repair.InUse.all_beats
#print axioms Arrival.Repair.InUse.indistinguishable
#print axioms Arrival.Repair.InUse.sources
#print axioms Arrival.Repair.InUse.timing
#print axioms Arrival.Repair.InUse.no_response
#print axioms Arrival.Repair.InUse.realize
#print axioms Arrival.Repair.InUse.response_alone
#print axioms Arrival.OneLook.reach
#print axioms Arrival.OneLook.opposed
#print axioms Arrival.OneLook.exact
#print axioms Arrival.OneLook.conflict
#print axioms Arrival.OneLook.peak
#print axioms Arrival.OneLook.placement
#print axioms Arrival.OneLook.access
#print axioms Arrival.OneLook.nested_visit
#print axioms Arrival.OneLook.consecutive
#print axioms Arrival.OneLook.necessary
#print axioms Arrival.OneLook.window
#print axioms Arrival.OneLook.passive
#print axioms Arrival.ReturnWord.reverse_walk
#print axioms Arrival.ReturnWord.reverse_path
#print axioms Arrival.ReturnWord.necessary
#print axioms Arrival.ReturnWord.construct
#print axioms Arrival.ReturnWord.exact
#print axioms Arrival.ReturnWord.local_iff
#print axioms Arrival.ReturnWord.restored
#print axioms Arrival.ReturnWord.known_bound
#print axioms Arrival.ReturnWord.possible_iff
#print axioms Arrival.ReturnWord.only_pair
#print axioms Arrival.ReturnWord.with_end
#print axioms Arrival.ReturnWord.hears
#print axioms Arrival.ReturnWord.allowances
#print axioms Arrival.ReturnWord.stable
#print axioms Arrival.ReturnWord.limits
#print axioms Arrival.ReturnWord.wait_for_difference
#print axioms Arrival.ReturnWord.any_bound
#print axioms Arrival.ReturnWord.realized
#print axioms Arrival.ReturnWord.parting
#print axioms Arrival.ReturnWord.counted
#print axioms Arrival.ReturnWord.spend_at
#print axioms Arrival.ReturnWord.price
#print axioms Arrival.ReturnWord.bill
#print axioms Arrival.ReturnWord.duration
#print axioms Arrival.ReturnWord.answer
#print axioms Arrival.ReturnWord.achieve
#print axioms Arrival.ReturnWord.price_iff
#print axioms Arrival.ReturnWord.silence_iff
#print axioms Arrival.ReturnWord.same_range
#print axioms Arrival.ReturnWord.by_beat_iff
#print axioms Arrival.ReturnWord.without_end_iff
#print axioms Arrival.ReturnWord.actual
#print axioms Arrival.ReturnWord.handoff
#print axioms Arrival.ReturnWord.written
#print axioms Arrival.ReturnWord.do_work
#print axioms Arrival.ReturnWord.infer
#print axioms Arrival.ReturnWord.joint_price
#print axioms Arrival.ReturnWord.swapped
#print axioms Arrival.ReturnWord.still_returns
#print axioms Arrival.ReturnWord.mistaken
#print axioms Arrival.ReturnWord.no_better
#print axioms Arrival.ReturnWord.take_over
#print axioms Arrival.ReturnWord.consequence
#print axioms Arrival.ReturnWord.limited
#print axioms Arrival.ReturnWord.serial_cost
#print axioms Arrival.ReturnWord.one_clock_bound
#print axioms Arrival.ReturnWord.serial_iff
#print axioms Arrival.ReturnWord.one_tick
#print axioms Arrival.ReturnWord.return_even
#print axioms Arrival.ReturnWord.everywhere
#print axioms Arrival.ReturnWord.necessary_effect
#print axioms Arrival.ReturnWord.cancel
#print axioms Arrival.ReturnWord.residual_min
#print axioms Arrival.ReturnWord.shared_finish
#print axioms Arrival.ReturnWord.persistent
#print axioms Arrival.ReturnWord.transfer_iff
#print axioms Arrival.ReturnWord.offered_price
#print axioms Arrival.ReturnWord.timely_bound
#print axioms Arrival.ReturnWord.forward
#print axioms Arrival.ReturnWord.turn_back
#print axioms Arrival.ReturnWord.near_finish
#print axioms Arrival.ReturnWord.same_now
#print axioms Arrival.ReturnWord.later
#print axioms Arrival.ReturnWord.no_bell
#print axioms Arrival.ReturnWord.at_two
#print axioms Arrival.ReturnWord.unannounced
#print axioms Arrival.ReturnWord.unannounced_time
#print axioms Arrival.ReturnWord.on_the_last
#print axioms Arrival.ReturnWord.local_clear
#print axioms Arrival.ReturnWord.divided
#print axioms Arrival.ReturnWord.split_handoff
#print axioms Arrival.ReturnWord.begins_iff
#print axioms Arrival.ReturnWord.begins_time
#print axioms Arrival.ReturnWord.two_obstruction
#print axioms Arrival.ReturnWord.readable
#print axioms Arrival.ReturnWord.no_trace
#print axioms Arrival.ReturnWord.same_plan
#print axioms Arrival.ReturnWord.one_glance
#print axioms Arrival.ReturnWord.necessary_page
#print axioms Arrival.ReturnWord.material_boundary
#print axioms Arrival.ReturnWord.optimal_glance
#print axioms Arrival.ReturnWord.complete_visit
#print axioms Arrival.ReturnWord.again
#print axioms Arrival.ReturnWord.timeline
#print axioms Arrival.ReturnWord.no_final_test
#print axioms Arrival.ReturnWord.no_glance
#print axioms Arrival.ReturnWord.release_bill
#print axioms Arrival.ReturnWord.own_release
#print axioms Arrival.ReturnWord.empty_min
#print axioms Arrival.ReturnWord.joint_empty
#print axioms Arrival.ReturnWord.shared_probes
#print axioms Arrival.ReturnWord.changed_options
#print axioms Arrival.ReturnWord.movement_reflects
#print axioms Arrival.ReturnWord.unchanged_choices
#print axioms Arrival.ReturnWord.different_positions
#print axioms Arrival.ReturnWord.no_recovery_probe
#print axioms Arrival.ReturnWord.earlier_balance
#print axioms Arrival.ReturnWord.earlier_range
#print axioms Arrival.ReturnWord.obtainable
#print axioms Arrival.ReturnWord.histories
#print axioms Arrival.ReturnWord.if_told
#print axioms Arrival.ReturnWord.one_correction
#print axioms Arrival.ReturnWord.positive_notice
#print axioms Arrival.ReturnWord.one_miss
#print axioms Arrival.ReturnWord.across
#print axioms Arrival.ReturnWord.extremes
#print axioms Arrival.ReturnWord.clearing_limit
#print axioms Arrival.ReturnWord.different_cost
#print axioms Arrival.ReturnWord.scout_found
#print axioms Arrival.ReturnWord.scout_missed
#print axioms Arrival.ReturnWord.emptying_right
#print axioms Arrival.ReturnWord.visit_cost
#print axioms Arrival.ReturnWord.clear_both
#print axioms Arrival.ReturnWord.fastest_clear
#print axioms Arrival.ReturnWord.on_both
#print axioms Arrival.ReturnWord.encounter
#print axioms Arrival.ReturnWord.continues_past
#print axioms Arrival.ReturnWord.limits_together
#print axioms Arrival.ReturnWord.at_handoff_limit
#print axioms Arrival.ReturnWord.stay_cost
#print axioms Arrival.ReturnWord.clear_after
#print axioms Arrival.ReturnWord.enough
#print axioms Arrival.ReturnWord.departure_price
#print axioms Arrival.ReturnWord.inherited
#print axioms Arrival.ReturnWord.sensing_bounds
#print axioms Arrival.ReturnWord.first_tests
#print axioms Arrival.ReturnWord.readiness
#print axioms Arrival.ReturnWord.known_interval
#print axioms Arrival.ReturnWord.economical
#print axioms Arrival.ReturnWord.sharing
#print axioms Arrival.ReturnWord.sensing_iff
#print axioms Arrival.ReturnWord.separate_bills
#print axioms Arrival.ReturnWord.negative_visits
#print axioms Arrival.ReturnWord.same_visit
#print axioms Arrival.ReturnWord.split_price
#print axioms Arrival.ReturnWord.gate_control
#print axioms Arrival.ReturnWord.control
#print axioms Arrival.ReturnWord.same_stop
#print axioms Arrival.ReturnWord.who_checks

end Organizing.Ports.Drafts.Feedback
