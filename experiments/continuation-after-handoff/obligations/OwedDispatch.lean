import OwedEpoch

/-!
AI-written. The primitive command for a named job is chosen using only the
current reading. A dispatch run keeps the already selected finite schedule.
The command can read a new observation after each service. The conclusion
covers all compatible full epoch labels, including their environment and
disturbance, conditional on dispatching the chosen commands.
-/
namespace OwedDispatch

open Becoming Generative Becoming.OpenEndedComposition OwedSchedule OwedEpoch

variable {Epoch Site Env Job Reading : Type} {F : EpochFamily Epoch Site Env}

structure Ready (L : Layer F Job Reading) (due : Job → Nat) (floor : Nat)
    (s : F.State) (j : Job) : Prop where
  permit : (L.actual s).resources.permit j = true
  time : finishAt (L.actual s).resources (L.actual s).start j ≤ due j
  fund : L.charge j + floor ≤ s.1 L.site

/-- Local properties of a single physical outcome. New arrivals may append
after the waiting jobs. Resources for the job just served may disappear. -/
structure Effects (L : Layer F Job Reading) (due : Job → Nat)
    (domain : F.State → Prop) (queue : F.State → List Job)
    (s t : F.State) (j : Job) (waiting : List Job) : Prop where
  domain : domain t
  emits : Emits L due j s t
  queue : ∃ extra, queue t = waiting ++ extra
  clock : (L.actual t).start ≤ finishAt (L.actual s).resources (L.actual s).start j
  keep : ∀ k, k ∈ waiting → JobCover (L.actual t).resources (L.actual s).resources k
  debit : s.1 L.site = L.charge j + t.1 L.site

structure Dispatch (L : Layer F Job Reading) (due : Job → Nat)
    (allow : Epoch → Epoch → Prop) (floor : Nat) where
  domain : F.State → Prop
  queue : F.State → List Job
  Command : Type
  choose : Reading → Job → Command
  allows : Command → EpochAct F → Prop
  enabled : ∀ s j waiting, domain s → queue s = j :: waiting → Ready L due floor s j →
    ∃ a t, allows (choose (L.read s) j) a ∧ (epochClosedProcess F allow).step s a t
  effects : ∀ s j waiting a t, domain s → queue s = j :: waiting → Ready L due floor s j →
    allows (choose (L.read s) j) a → (epochClosedProcess F allow).step s a t →
    Effects L due domain queue s t j waiting

/-- Only the command equation and the real epoch step determine a dispatch
run. This definition contains no receipt, clock, or success requirement. -/
inductive Follows (L : Layer F Job Reading) (allow : Epoch → Epoch → Prop)
    {Command : Type} (choose : Reading → Job → Command) (allows : Command → EpochAct F → Prop) :
    F.State → List Job → F.State → Prop where
  | nil (s : F.State) : Follows L allow choose allows s [] s
  | cons {s u t : F.State} {j : Job} {tail : List Job}
      {a : EpochAct F} (permitted : allows (choose (L.read s) j) a)
      (step : (epochClosedProcess F allow).step s a u)
      (later : Follows L allow choose allows u tail t) : Follows L allow choose allows s (j :: tail) t

private theorem append_waiting {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => exact congrArg (List.cons x) ih

variable (L : Layer F Job Reading) (due : Job → Nat) (allow : Epoch → Epoch → Prop)
    (floor : Nat) (D : Dispatch L due allow floor)

/-- One run exists. Every completed run is a physical service trace,
and its final stock leaves the specified floor untouched. Slot and stock
checks are propagated through each possible successor using local effects. -/
theorem dispatch_prefix {s : F.State} {plan : List Job}
    (admitted : D.domain s) (queued : ∃ extra, D.queue s = plan ++ extra)
    (slots : Slots due (L.actual s).resources (L.actual s).start plan)
    (funded : fees L.charge plan + floor ≤ s.1 L.site) :
    (∃ t, Follows L allow D.choose D.allows s plan t) ∧
      ∀ t, Follows L allow D.choose D.allows s plan t →
        ServiceTrace L due allow s plan t ∧ floor ≤ t.1 L.site := by
  induction plan generalizing s with
  | nil =>
    refine ⟨⟨s, Follows.nil s⟩, ?_⟩
    intro t run
    cases run
    refine ⟨ServiceTrace.nil s, ?_⟩
    change 0 + floor ≤ s.1 L.site at funded
    rw [Nat.zero_add] at funded
    exact funded
  | cons j rest ih =>
    obtain ⟨extra, queued⟩ := queued
    obtain ⟨permit, timely, later⟩ := slots
    change (L.charge j + fees L.charge rest) + floor ≤ s.1 L.site at funded
    rw [Nat.add_assoc] at funded
    have ready : Ready L due floor s j :=
      ⟨permit, timely, Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left floor _) _) funded⟩
    have next : ∀ a u, D.allows (D.choose (L.read s) j) a → (epochClosedProcess F allow).step s a u →
        Emits L due j s u ∧ (∃ t, Follows L allow D.choose D.allows u rest t) ∧
        ∀ t, Follows L allow D.choose D.allows u rest t →
          ServiceTrace L due allow u rest t ∧ floor ≤ t.1 L.site := by
      intro a u permitted step
      have effect := D.effects s j (rest ++ extra) a u admitted queued ready permitted step
      obtain ⟨added, tailQueue⟩ := effect.queue
      have stillQueued : ∃ k, D.queue u = rest ++ k :=
        ⟨extra ++ added, tailQueue.trans (append_waiting rest extra added)⟩
      have fits := slots_after_service effect.clock
        (fun k (hk : k ∈ rest) => effect.keep k (List.mem_append_left extra hk)) later
      have tailFunding : fees L.charge rest + floor ≤ u.1 L.site :=
        Naturals.le_of_add_le_add_left (Nat.le_trans funded (Nat.le_of_eq effect.debit))
      exact And.intro effect.emits (ih effect.domain stillQueued fits tailFunding)
    constructor
    · obtain ⟨a, u, permitted, step⟩ := D.enabled s j (rest ++ extra) admitted queued ready
      obtain ⟨t, run⟩ := (next a u permitted step).2.1
      exact ⟨t, Follows.cons permitted step run⟩
    · intro t run
      cases run with
      | cons permitted step run =>
        obtain ⟨emits, _, allRuns⟩ := next _ _ permitted step
        obtain ⟨trace, stock⟩ := allRuns _ run
        exact ⟨ServiceTrace.cons step emits trace, stock⟩

/-- At a reachable decision, the checked plan is funded in addition to the
floor. One execution through compatible primitive labels exists. Every
such completion preserves the original epoch guard, leaves the reserve,
and records a timely receipt for every obligation on a prior suffix. -/
theorem reachable_dispatch_receipts (e₀ : Epoch) (p₀ : Σ m, F.S e₀ m) (x₀ : Site → Nat)
    (rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (cert₀ : F.Cert e₀) (inK : (F.c e₀).K p₀) (margin : F.Headroom e₀ p₀ x₀)
    (checks : ServiceChecks L due allow) {s : F.State}
    (reach : Reach (epochClosedProcess F allow) (x₀, ⟨e₀, p₀⟩) s)
    (admitted : D.domain s) (queued : ∃ extra, D.queue s = L.plan (L.read s) ++ extra)
    (funded : Enough L floor s) :
    (∃ t, Follows L allow D.choose D.allows s (L.plan (L.read s)) t) ∧
    ∀ t, Follows L allow D.choose D.allows s (L.plan (L.read s)) t →
      epochClosedGuard F e₀ t ∧ floor ≤ t.1 L.site ∧
      ∀ prior, Reach (epochClosedProcess F allow) prior s →
        ∀ j, (L.actual prior).owed j → Timely L due t j := by
  have inv := (epochChain_certificate F allow e₀ rises).closed.reach reach
    ⟨⟨cert₀, inK, margin⟩, EpochFamily.AnchorStep.refl F e₀⟩
  have cover := checks.cover s inv.1
  have slots := OwedResponse.slots_of_cover cover.resources cover.start (checks.slots (L.read s)).2.2
  obtain ⟨existsRun, allRuns⟩ := dispatch_prefix L due allow floor D admitted queued slots funded
  refine ⟨existsRun, ?_⟩
  intro t run
  obtain ⟨trace, reserve⟩ := allRuns t run
  obtain ⟨guard, receipts⟩ := guarded_receipts_of_service L due allow e₀ p₀ x₀ rises
    cert₀ inK margin checks reach rfl trace
  exact ⟨guard, reserve, receipts⟩

end OwedDispatch
