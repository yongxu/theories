import OwedResponse
import Becoming.OpenEndedComposition

/-! AI-written. Named debt on an anchored epoch process.
Deadlines stay attached to stable issue IDs. Scheduled completions and receipts
actually added by epoch steps have separate semantics. -/
namespace OwedEpoch

open Becoming Generative Becoming.OpenEndedComposition

variable {Epoch Site Env Job Reading : Type} {F : EpochFamily Epoch Site Env}

structure Layer (F : EpochFamily Epoch Site Env) (Job Reading : Type) where
  actual : F.State → OwedResponse.Profile Job
  receipt : F.State → Job → Nat → Prop
  read : F.State → Reading
  envelope : Reading → OwedResponse.Profile Job
  plan : Reading → List Job
  charge : Job → Nat
  site : Site

variable (L : Layer F Job Reading) (due : Job → Nat) (allow : Epoch → Epoch → Prop)

def Timely (s : F.State) (j : Job) : Prop :=
  ∃ k, L.receipt s j k ∧ k ≤ due j

/-- A newly recorded, matching receipt within the step's clock interval. -/
def Emits (j : Job) (s t : F.State) : Prop :=
  ∃ k, L.receipt t j k ∧ ¬ L.receipt s j k ∧
    (L.actual s).start ≤ k ∧ k ≤ (L.actual t).start ∧ k ≤ due j

structure AccountStep (s t : F.State) : Prop where
  clock : (L.actual s).start ≤ (L.actual t).start
  carry : ∀ j, (L.actual s).owed j → (L.actual t).owed j ∨ Emits L due j s t
  keep : ∀ j k, L.receipt s j k → L.receipt t j k

def fees (charge : Job → Nat) : List Job → Nat
  | [] => 0
  | j :: tail => charge j + fees charge tail

/-- An explicit debit for every job in one schedule. -/
inductive Debit (charge : Job → Nat) : Nat → List Job → Nat → Prop where
  | nil (balance : Nat) : Debit charge balance [] balance
  | cons {j : Job} {rest : List Job} {next final : Nat} (paid : Debit charge next rest final) :
      Debit charge (charge j + next) (j :: rest) final

theorem debit_exact (charge : Job → Nat) (plan : List Job) (left : Nat) :
    Debit charge (fees charge plan + left) plan left := by
  induction plan with
  | nil =>
    show Debit charge (0 + left) [] left
    rw [Nat.zero_add]
    exact Debit.nil left
  | cons j rest ih =>
    show Debit charge ((charge j + fees charge rest) + left) (j :: rest) left
    rw [Nat.add_assoc]
    exact Debit.cons ih

theorem debit_of_le {charge : Job → Nat} {plan : List Job} {balance : Nat}
    (covered : fees charge plan ≤ balance) :
    Debit charge balance plan (balance - fees charge plan) := by
  have amounts := debit_exact charge plan (balance - fees charge plan)
  rw [Becoming.add_sub_of_le covered] at amounts
  exact amounts

structure ServiceChecks : Prop where
  account : ∀ s a t, (epochClosedProcess F allow).step s a t → AccountStep L due s t
  cover : ∀ s, epochInv F s → OwedResponse.Covers (L.actual s) (L.envelope (L.read s))
  slots : ∀ q, OwedSchedule.Certificate due (L.envelope q).owed
    (L.envelope q).resources (L.envelope q).start (L.plan q)

/-- The protected floor alone bounds the fee model at every decision when
each observed queue also satisfies this extra cost test. -/
structure LocalChecks (e₀ : Epoch) : Prop extends ServiceChecks L due allow where
  cost : ∀ q, fees L.charge (L.plan q) ≤ F.crit e₀ L.site

theorem receipts_persist {s t : F.State} {j : Job} {k : Nat}
    (accounts : ∀ x a y, (epochClosedProcess F allow).step x a y → AccountStep L due x y)
    (run : Reach (epochClosedProcess F allow) s t) (present : L.receipt s j k) :
    L.receipt t j k := by
  have inv : Invariant (epochClosedProcess F allow) (fun x => L.receipt x j k) :=
    fun x a y step h => (accounts x a y step).keep j k h
  exact inv.reach run present

/-- Admission at any intermediate snapshot uses its original ID and deadline.
A finite suffix may retain a job indefinitely; removal requires a real new receipt. -/
theorem owed_or_received_of_process_reach {Act : Type} {P : Process F.State Act}
    {s t : F.State} {j : Job}
    (accounts : ∀ x a y, P.step x a y → AccountStep L due x y)
    (run : Reach P s t) (owed : (L.actual s).owed j) :
    (L.actual t).owed j ∨ Timely L due t j := by
  have inv : Invariant P (fun x => (L.actual x).owed j ∨ Timely L due x j) := by
    intro x a y step prev
    have account := accounts x a y step
    cases prev with
    | inl active =>
      cases account.carry j active with
      | inl carried => exact Or.inl carried
      | inr emitted =>
        obtain ⟨k, recorded, _, _, _, onTime⟩ := emitted
        exact Or.inr ⟨k, recorded, onTime⟩
    | inr settled =>
      obtain ⟨k, recorded, onTime⟩ := settled
      exact Or.inr ⟨k, account.keep j k recorded, onTime⟩
  exact inv.reach run (Or.inl owed)

theorem owed_or_received_of_reach {s t : F.State} {j : Job}
    (accounts : ∀ x a y, (epochClosedProcess F allow).step x a y → AccountStep L due x y)
    (run : Reach (epochClosedProcess F allow) s t) (owed : (L.actual s).owed j) :
    (L.actual t).owed j ∨ Timely L due t j :=
  owed_or_received_of_process_reach L due accounts run owed

/-- At each indistinguishable reachable state the plan chosen by that ONE
reading is executable in the serial model. The gross balance bounds the
charges, but spending the protected floor is not licensed by this bound. -/
theorem reachable_joint_continuation (e₀ : Epoch) (p₀ : Σ m, F.S e₀ m) (x₀ : Site → Nat)
    (rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (cert₀ : F.Cert e₀) (inK : (F.c e₀).K p₀) (margin : F.Headroom e₀ p₀ x₀)
    (checks : LocalChecks L due allow e₀) (q : Reading)
    (s : F.State) (reach : Reach (epochClosedProcess F allow) (x₀, ⟨e₀, p₀⟩) s)
    (same : L.read s = q) :
    OwedSchedule.Good due (L.actual s).owed (L.actual s).resources (L.actual s).start (L.plan q) ∧
    Debit L.charge (s.1 L.site) (L.plan q) (s.1 L.site - fees L.charge (L.plan q)) ∧
    (∀ j, (L.actual (x₀, ⟨e₀, p₀⟩)).owed j → (L.actual s).owed j ∨ Timely L due s j) := by
  cases same
  have inv := (epochChain_certificate F allow e₀ rises).closed.reach reach
    ⟨⟨cert₀, inK, margin⟩, EpochFamily.AnchorStep.refl F e₀⟩
  have guard := epochChain_viability_kernel_on_K F allow e₀ p₀ x₀ rises cert₀ inK margin s reach
  exact ⟨OwedResponse.good_of_cover (checks.cover s inv.1) (checks.slots _),
    debit_of_le (Nat.le_trans (checks.cost _) (guard.1 L.site)),
    fun _ owed => owed_or_received_of_reach L due allow checks.account reach owed⟩

/-- The named jobs are physically served, in this order, by actual steps
of the same anchored epoch process. The associated receipt is new at each step. -/
inductive ServiceTrace (L : Layer F Job Reading) (due : Job → Nat) (allow : Epoch → Epoch → Prop) :
    F.State → List Job → F.State → Prop where
  | nil (s : F.State) : ServiceTrace L due allow s [] s
  | cons {s u t : F.State} {j : Job} {rest : List Job} {a : EpochAct F}
      (step : (epochClosedProcess F allow).step s a u) (emits : Emits L due j s u)
      (tail : ServiceTrace L due allow u rest t) : ServiceTrace L due allow s (j :: rest) t

theorem ServiceTrace.reaches {s t : F.State} {plan : List Job}
    (run : ServiceTrace L due allow s plan t) : Reach (epochClosedProcess F allow) s t := by
  induction run with
  | nil s => exact Reach.refl _ s
  | cons step _ _ ih => exact (Reach.of_step step).trans ih

theorem ServiceTrace.received {s t : F.State} {plan : List Job}
    (accounts : ∀ x a y, (epochClosedProcess F allow).step x a y → AccountStep L due x y)
    (run : ServiceTrace L due allow s plan t) :
    ∀ j, j ∈ plan → Timely L due t j := by
  induction run with
  | nil _ => exact fun _ h => nomatch h
  | cons step emitted tail ih =>
    intro j member
    cases member with
    | head =>
      obtain ⟨k, observed, _, _, _, onTime⟩ := emitted
      exact ⟨k, receipts_persist L due allow accounts (ServiceTrace.reaches L due allow tail) observed, onTime⟩
    | tail _ later => exact ih j later

/-- An earlier service step may consume its own permit. Only the jobs in
its remaining queue need to retain the grants and upper timing bounds. -/
def JobCover (new old : OwedSchedule.Resources Job) (j : Job) : Prop :=
  (old.permit j = true → new.permit j = true) ∧
  new.readyAt j ≤ old.readyAt j ∧ new.duration j ≤ old.duration j

theorem slots_after_service {due : Job → Nat} {new old : OwedSchedule.Resources Job}
    {t u : Nat} {plan : List Job} (before : t ≤ u)
    (remain : ∀ j, j ∈ plan → JobCover new old j)
    (oldSlots : OwedSchedule.Slots due old u plan) : OwedSchedule.Slots due new t plan := by
  induction plan generalizing t u with
  | nil => trivial
  | cons j rest ih =>
    obtain ⟨granted, ready, duration⟩ := remain j (List.Mem.head _)
    obtain ⟨allowed, dueSlot, later⟩ := oldSlots
    have earlier : OwedSchedule.finishAt new t j ≤ OwedSchedule.finishAt old u j :=
      Nat.add_le_add (CoreHelpers.natMax_le
        (Nat.le_trans before (CoreHelpers.le_natMax_left u (old.readyAt j)))
        (Nat.le_trans ready (CoreHelpers.le_natMax_right u (old.readyAt j)))) duration
    exact ⟨granted allowed, Nat.le_trans earlier dueSlot,
      ih earlier (fun k hk => remain k (List.Mem.tail j hk)) later⟩

/-- Funding the entire selected queue while reserving the specified floor.
A transition which admits further jobs or changes the reading must pass the
same numerical test for the newly selected queue. -/
def Enough (floor : Nat) (s : F.State) : Prop :=
  fees L.charge (L.plan (L.read s)) + floor ≤ s.1 L.site

theorem funding_of_reach (floor : Nat) {s t : F.State}
    (closed : Invariant (epochClosedProcess F allow) (Enough L floor))
    (reach : Reach (epochClosedProcess F allow) s t) (initial : Enough L floor s) :
    Enough L floor t := closed.reach reach initial

/-- Once the reading's queue has really been served, the final physical
state both respects the original epoch's guard and holds a timely receipt
for every admission on every finite suffix ending at the decision state.
New jobs arising during execution are covered at their own checkpoints. -/
theorem guarded_receipts_of_service (e₀ : Epoch) (p₀ : Σ m, F.S e₀ m) (x₀ : Site → Nat)
    (rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (cert₀ : F.Cert e₀) (inK : (F.c e₀).K p₀) (margin : F.Headroom e₀ p₀ x₀)
    (checks : ServiceChecks L due allow) {s t : F.State} {q : Reading}
    (reach : Reach (epochClosedProcess F allow) (x₀, ⟨e₀, p₀⟩) s)
    (same : L.read s = q) (served : ServiceTrace L due allow s (L.plan q) t) :
    epochClosedGuard F e₀ t ∧
    ∀ prior, Reach (epochClosedProcess F allow) prior s →
      ∀ j, (L.actual prior).owed j → Timely L due t j := by
  cases same
  have inv := (epochChain_certificate F allow e₀ rises).closed.reach reach
    ⟨⟨cert₀, inK, margin⟩, EpochFamily.AnchorStep.refl F e₀⟩
  have onward := ServiceTrace.reaches L due allow served
  constructor
  · exact epochChain_viability_kernel_on_K F allow e₀ p₀ x₀ rises cert₀ inK margin t (reach.trans onward)
  · intro prior suffix j owed
    cases owed_or_received_of_reach L due allow checks.account suffix owed with
    | inl pending =>
      have listed := (checks.slots (L.read s)).2.1 j ((checks.cover s inv.1).owed j pending)
      exact ServiceTrace.received L due allow checks.account served j listed
    | inr already =>
      obtain ⟨k, present, onTime⟩ := already
      exact ⟨k, receipts_persist L due allow checks.account onward present, onTime⟩

end OwedEpoch
