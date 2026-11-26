import OwedUpgrade
import OwedDispatch

/-! AI-written. An inbox inside an anchored epoch component. Each occupied
service slot removes the head, records its recipient and completion time, and
draws one unit from the shared substrate. -/
namespace OwedRealization

open Becoming Generative Becoming.OpenEndedComposition Becoming.PolyComposition
open OwedUpgrade (Job)

structure Inbox where
  clock : Nat
  pending : List Job
  receipts : List (Job × Nat)

def serve (s : Inbox) : Inbox :=
  match s.pending with
  | [] => s
  | j :: rest => ⟨s.clock + 1, rest, (j, s.clock + 1) :: s.receipts⟩

def draw : List Job → Nat
  | [] => 0
  | _ :: _ => 1

private theorem tail_bound (s : Inbox) : (serve s).pending.length ≤ s.pending.length := by
  obtain ⟨clock, q, ledger⟩ := s
  cases q with
  | nil => exact Nat.le_refl _
  | cons j rest => exact Nat.le_succ _

def component : PolyComponent Unit (fun _ => Inbox) (fun _ => Unit)
    (fun _ => Unit) (fun _ => Empty) (fun _ => Unit) where
  next p _ _ := ⟨(), serve p.2⟩
  drawInt _ j := Empty.elim j
  drawExt p _ := draw p.2.pending
  emitAlarm _ _ _ := true
  silenceLoad _ := 0
  favours _ := False

def initial (e : Bool) : Inbox := ⟨OwedUpgrade.clock e, OwedUpgrade.plan, []⟩

def contract (e : Bool) : PolyContract component ⟨(), initial e⟩ where
  tol _ _ _ := True
  warnObs _ _ := True
  preCapInt _ j := Empty.elim j
  preCapExt _ _ := 1
  postAllowanceInt _ j := Empty.elim j
  postAllowanceExt _ _ := 0
  maxSilence _ := 0
  maxLag _ := 2
  K p := p.2.pending.length ≤ 2
  eta p := p.2.pending.length
  init_in := Nat.le_refl _
  cert := ⟨by
    rintro ⟨m, c, q, ledger⟩ _
    cases q with
    | nil => exact ⟨fun j => Empty.elim j, fun _ => Nat.zero_le 1, Nat.le_refl 0,
        fun _ => ⟨id, fun j => Empty.elim j, fun _ => Nat.le_refl 0⟩⟩
    | cons j rest => exact ⟨fun k => Empty.elim k, fun _ => Nat.le_refl 1, Nat.le_refl 0,
        fun h => nomatch h⟩,
    by
      intro p a p' hstep hK
      obtain ⟨m', ⟨o, al⟩, d⟩ := a
      obtain ⟨hm, _, heq⟩ := hstep
      cases hm
      subst heq
      exact Nat.le_trans (tail_bound _) hK⟩
  eta_bound _ h := h
  emits_on_warn _ _ _ _ _ := rfl
  eta_alarm_step _ s _ _ _ _ pos := by
    obtain ⟨clock, q, ledger⟩ := s
    cases q with
    | nil => exact False.elim (Nat.lt_irrefl 0 pos)
    | cons j rest => exact Nat.lt_succ_self _
  eta_alarm_zero _ s _ _ _ _ zero := by
    obtain ⟨clock, q, ledger⟩ := s
    cases q with
    | nil => rfl
    | cons j rest => exact nomatch zero

def family : EpochFamily Bool Unit Unit where
  Mode _ := Unit
  S _ _ := Inbox
  Obs _ _ := Unit
  Dist _ _ := Unit
  Int _ _ := Empty
  Ext _ _ := Unit
  C _ := component
  init e := ⟨(), initial e⟩
  c := contract
  route _ _ _ := [()]
  obs _ _ _ := ()
  channel _ em _ _ := em
  G _ _ := 0
  envDraw _ _ := 0
  envCap _ _ := 0
  jointAdm _ _ := True
  scope _ _ := true
  x_crit _ _ := 1
  warnLevel _ _ := 4
  H_safe _ _ := 0
  sitePreCap _ _ := 1
  sitePostCap _ _ := 0
  maxLagEnv _ := 2
  maxSilenceEnv _ := 0

theorem certified (e : Bool) : family.Cert e where
  env_within _ _ _ := Nat.le_refl _
  pre_cap_bound _ _ _ _ _ := Nat.le_refl _
  post_cap_bound _ _ _ _ := Nat.le_refl _
  lag_bound _ _ _ := Nat.le_refl _
  silence_bound _ _ _ := Nat.le_refl _
  obs_detects _ _ _ _ _ _ _ := trivial
  channel_fires _ _ _ _ := rfl
  post_viable _ := Nat.le_refl _
  post_allowance _ := Nat.le_refl _
  warn_margin _ _ := Nat.le_refl _

def state (stock : Nat) (e : Bool) (s : Inbox) : family.State :=
  (fun _ => stock, ⟨e, ⟨(), s⟩⟩)

def before := state 4 false (initial false)
def handed := state 4 true (initial true)
def afterReview := state 3 true (serve (initial true))
def afterCredit := state 2 true (serve (serve (initial true)))

abbrev process := epochClosedProcess family OwedUpgrade.allow

theorem handoff :
    process.step before (.upgrade true ⟨(), initial true⟩) handed :=
  EpochStep.upgrade _ _ _ _ _ ⟨⟨rfl, rfl⟩, fun _ =>
    ⟨fun _ h => ⟨h, Nat.le_refl _⟩, fun _ => Nat.le_refl _, fun _ h => h⟩,
    certified true, ⟨⟨(), trivial⟩, fun _ _ => ⟨(), fun _ => trivial⟩⟩,
    Nat.le_refl _, fun () _ => by decide⟩

abbrev command (e : Bool) : EpochAct family := .intra () e () ()

theorem review_step : process.step handed (command true) afterReview :=
  EpochStep.intra _ _ _ _ _ _ trivial (fun _ => trivial)

theorem credit_step : process.step afterReview (command true) afterCredit :=
  EpochStep.intra _ _ _ _ _ _ trivial (fun _ => trivial)

/-- The command is determined by the observed epoch. Queue and clock are
visible, whereas past receipts and reserve are private to the physical state. -/
structure Reading where
  epoch : Bool
  clock : Nat
  pending : List Job

def profile (clock : Nat) (pending : List Job) : OwedResponse.Profile Job :=
  ⟨fun j => j ∈ pending, OwedUpgrade.service, clock⟩

def layer : OwedEpoch.Layer family Job Reading where
  actual s := profile s.2.2.2.clock s.2.2.2.pending
  receipt s j k := (j, k) ∈ s.2.2.2.receipts
  read s := ⟨s.2.1, s.2.2.2.clock, s.2.2.2.pending⟩
  envelope q := profile q.clock q.pending
  plan q := q.pending
  charge _ := 1
  site := ()

theorem review_received : OwedEpoch.Emits layer OwedUpgrade.due .review handed afterReview :=
  ⟨2, List.Mem.head _, (fun h => nomatch h), by decide, Nat.le_refl _, Nat.le_refl _⟩

theorem credit_received : OwedEpoch.Emits layer OwedUpgrade.due .credit afterReview afterCredit := by
  refine ⟨3, List.Mem.head _, ?_, by decide, Nat.le_refl _, Nat.le_refl _⟩
  intro h
  cases h with
  | tail _ h => cases h

theorem rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (family.G site) :=
  fun _ _ _ _ => Nat.le_refl 0

theorem initial_inK : (family.c false).K (family.init false) := Nat.le_refl 2

theorem initial_margin : family.Headroom false (family.init false) before.1 :=
  fun () _ => by decide

theorem handoff_accounts : OwedEpoch.AccountStep layer OwedUpgrade.due before handed :=
  ⟨Nat.zero_le _, fun _ owed => Or.inl owed, fun _ _ h => nomatch h⟩

theorem review_accounts : OwedEpoch.AccountStep layer OwedUpgrade.due handed afterReview := by
  refine ⟨Nat.le_succ _, ?_, fun _ _ h => nomatch h⟩
  intro j owed
  cases owed with
  | head => exact Or.inr review_received
  | tail _ owed => exact Or.inl owed

theorem credit_accounts : OwedEpoch.AccountStep layer OwedUpgrade.due afterReview afterCredit := by
  refine ⟨Nat.le_succ _, ?_, fun _ _ h => List.Mem.tail _ h⟩
  intro j owed
  cases owed with
  | head => exact Or.inr credit_received
  | tail _ owed => exact Or.inl owed

theorem service_trace :
    OwedEpoch.ServiceTrace layer OwedUpgrade.due OwedUpgrade.allow handed OwedUpgrade.plan afterCredit :=
  .cons review_step review_received (.cons credit_step credit_received (.nil _))

/-- Reserve 4 → 3 → 2 pays for both completions above the original floor of 1.
At the endpoint both original named obligations have an actual timely receipt. -/
theorem delivered_after_handoff :
    Reach process before afterCredit ∧ afterCredit.2.2.2.pending = [] ∧
    handed.1 () = afterReview.1 () + 1 ∧ afterReview.1 () = afterCredit.1 () + 1 ∧
    family.crit false () < afterCredit.1 () ∧
    ∀ j, (layer.actual before).owed j → OwedEpoch.Timely layer OwedUpgrade.due afterCredit j := by
  refine ⟨(Reach.of_step handoff).trans (OwedEpoch.ServiceTrace.reaches _ _ _ service_trace),
    rfl, rfl, rfl, by decide, ?_⟩
  intro j _
  cases j with
  | review => exact ⟨2, List.Mem.tail _ (List.Mem.head _), Nat.le_refl _⟩
  | credit => exact ⟨3, List.Mem.head _, Nat.le_refl _⟩

/-- The sole physical intra action serves the current head, when present.
Both the next inbox and substrate draw are determined by the state. -/
def next (s : family.State) : family.State :=
  (fun site => s.1 site - draw s.2.2.2.pending, ⟨s.2.1, ⟨(), serve s.2.2.2⟩⟩)

theorem command_enabled (s : family.State) : process.step s (command s.2.1) (next s) := by
  obtain ⟨x, e, m, s⟩ := s
  cases m
  exact EpochStep.intra _ _ _ _ _ _ trivial (fun _ => trivial)

theorem command_outcome (s t : family.State) (step : process.step s (command s.2.1) t) :
    t = next s := by
  cases step
  rfl

/-- Previously recorded completion times lie in the component's past. -/
def Current (s : family.State) : Prop :=
  ∀ j k, layer.receipt s j k → k ≤ (layer.actual s).start

def choose (q : Reading) (_ : Job) : Bool := q.epoch

/-- Dispatch names the epoch to serve. All intra labels there are allowed.
This component has a single environment and a single disturbance. -/
def allows (e : Bool) : EpochAct family → Prop
  | .intra _ active _ _ => e = active
  | .upgrade _ _ => False

private theorem service_label {e : Bool} {a : EpochAct family} (ok : allows e a) :
    a = command e := by
  cases a with
  | intra env active m d =>
    change e = active at ok
    cases ok
    cases env
    cases m
    cases d
    rfl
  | upgrade => exact False.elim ok

private theorem finish_unit (clock : Nat) : max clock 0 = clock := by
  cases clock <;> rfl

private theorem pay_one (stock : Nat) (h : 1 ≤ stock) : stock = 1 + (stock - 1) := by
  cases stock with
  | zero => exact nomatch h
  | succ n => exact (Nat.one_add n).symm

/-- A fixed primitive selected from the public epoch serves the visible
queue head. Its guarantees hold for every outcome of that primitive, at
every queue with a consistent receipt history and sufficient reserve. -/
def dispatch (floor : Nat) : OwedDispatch.Dispatch layer OwedUpgrade.due OwedUpgrade.allow floor where
  Command := Bool
  domain := Current
  queue s := s.2.2.2.pending
  choose := choose
  allows := allows
  enabled s _ _ _ _ _ := ⟨command s.2.1, next s, rfl, command_enabled s⟩
  effects := by
    intro s j waiting a t current head ready ok step
    obtain rfl := service_label ok
    obtain rfl := command_outcome s t step
    obtain ⟨x, e, m, clock, q, rs⟩ := s
    change q = j :: waiting at head
    cases head
    have onTime := ready.time
    change max clock 0 + 1 ≤ OwedUpgrade.due j at onTime
    rw [finish_unit] at onTime
    have funded := ready.fund
    have pay : 1 ≤ x () := Nat.le_trans (Nat.le_add_right 1 floor) funded
    refine ⟨?_, ?_, ⟨[], (ListTests.append_nil _).symm⟩, ?_, ?_, pay_one _ pay⟩
    · intro a k seen
      change (a, k) ∈ (j, clock + 1) :: rs at seen
      change k ≤ clock + 1
      cases seen with
      | head => exact Nat.le_refl _
      | tail _ h => exact Nat.le_trans (current _ _ h) (Nat.le_succ _)
    · refine ⟨clock + 1, List.Mem.head _, fun seen => Nat.not_succ_le_self clock (current j _ seen),
        Nat.le_succ _, Nat.le_refl _, onTime⟩
    · change clock + 1 ≤ max clock 0 + 1
      rw [finish_unit]
      exact Nat.le_refl _
    · exact fun _ _ => ⟨id, Nat.le_refl _, Nat.le_refl _⟩

/-- Existence and all-outcome delivery for the two jobs as dispatched
after the handoff, with the original positive floor protected. -/
theorem dispatch_after_handoff :
    (∃ t, OwedDispatch.Follows layer OwedUpgrade.allow choose allows handed OwedUpgrade.plan t) ∧
    ∀ t, OwedDispatch.Follows layer OwedUpgrade.allow choose allows handed OwedUpgrade.plan t →
      OwedEpoch.ServiceTrace layer OwedUpgrade.due OwedUpgrade.allow handed OwedUpgrade.plan t ∧
      family.crit false () ≤ t.1 () := by
  apply OwedDispatch.dispatch_prefix layer OwedUpgrade.due OwedUpgrade.allow _ (dispatch (family.crit false ()))
  · exact fun _ _ h => nomatch h
  · exact ⟨[], rfl⟩
  · exact ⟨rfl, Nat.le_refl 2, rfl, Nat.le_refl 3, trivial⟩
  · decide

/-- The core gate also permits a different target whose empty inbox loses
both jobs. Tracking the recipients across upgrades is an extra obligation. -/
theorem core_upgrade_can_drop_debt :
    ∃ t : family.State, process.step before (.upgrade true ⟨(), ⟨1, [], []⟩⟩) t ∧
      ¬ OwedEpoch.AccountStep layer OwedUpgrade.due before t := by
  let lost := state 4 true ⟨1, [], []⟩
  refine ⟨lost, EpochStep.upgrade _ _ _ _ _ ?_, ?_⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ => ⟨fun _ h => ⟨h, Nat.le_refl _⟩,
      fun _ => Nat.le_refl _, fun _ h => h⟩, certified true,
      ⟨⟨(), trivial⟩, fun _ _ => ⟨(), fun _ => trivial⟩⟩,
      Nat.zero_le _, fun () _ => by decide⟩
  · intro account
    cases account.carry .review (List.Mem.head _) with
    | inl owed => exact nomatch owed
    | inr emitted =>
      obtain ⟨_, recorded, _⟩ := emitted
      exact nomatch recorded

end OwedRealization
