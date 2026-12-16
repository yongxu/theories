import RequestWindow

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}

/-- Reactive control mandate over a presented event system.
- `free`: externally driven events that the controller cannot block.
- `optional`: free external events that may be withheld indefinitely; progress cannot rely on them,
  yet once any optional event occurs, the controller must still respond safely and inevitably.
- `need`: states currently requiring service.
- `allow`: safety constraint on permitted single-event transitions.
Safety (`allow`) and service (`need`) belong to the mandate, not to the observation map. -/
structure Mandate (S E : Type u) where
  free : E → Prop
  optional : E → Prop
  external : ∀ e, optional e → free e
  need : S → Prop
  allow : S → E → S → Prop

/-- Transition system obtained by gating single-event steps of `H` with a state-dependent
admission predicate `b`. -/
def gated (H : Presentation D E) (b : S → E → Prop) : System S where
  root := D.root
  step := fun x y => ∃ e, AddsOne H e x y ∧ b x e

/-- Active subsystem excluding `K.optional` events, capturing schedules in which no further
optional external arrivals occur. -/
def active (H : Presentation D E) (K : Mandate S E) (b : S → E → Prop) : System S :=
  gated H (fun x e => b x e ∧ ¬K.optional e)

/-- Admission predicate `b` admits all `free` events and otherwise depends only on `obs x e`. -/
def Reads (obs : S → E → O) (free : E → Prop) (b : S → E → Prop) : Prop :=
  ∃ rule : O → Prop, ∀ x e, b x e ↔ free e ∨ rule (obs x e)

/-- Reactive correctness of `b` for mandate `K`:
- `safe`: no permitted transition from any reachable state violates `K.allow`.
- `progress`: from every reachable prefix (even after `¬K.need` was previously reached),
  every schedule without further `K.optional` arrivals reaches `¬K.need` in finitely many steps. -/
structure Reacts (H : Presentation D E) (K : Mandate S E) (b : S → E → Prop) : Prop where
  safe : ∀ x, (gated H b).Reach D.root x → ∀ e y, AddsOne H e x y → b x e → K.allow x e y
  progress : ∀ x, (gated H b).Reach D.root x →
    Sure (active H K b) (fun z => ¬K.need z) x

/-- Local validity of a single-event step `(x, e, y)` relative to invariant `Z` and ranking `lt`:
it obeys `K.allow`, stays inside `Z`, and strictly descends along `lt` on active steps that remain
in `K.need`. -/
def Valid (K : Mandate S E) (Z : S → Prop) (lt : S → S → Prop) (x : S) (e : E) (y : S) : Prop :=
  K.allow x e y ∧ Z y ∧ (K.need x → ¬K.optional e → K.need y → lt y x)

/-- Every physically possible step from `Z` carrying observation `o` is `Valid`. -/
def Consistent (H : Presentation D E) (K : Mandate S E) (obs : S → E → O)
    (Z : S → Prop) (lt : S → S → Prop) (o : O) : Prop :=
  ∀ x, Z x → ∀ e y, AddsOne H e x y → obs x e = o → Valid K Z lt x e y

/-- Observational viability certificate `(Z, lt)` for mandate `K` under `obs`:
`Z` contains the root, `lt` is well-founded, all free arrivals from `Z` are `Valid`, and every
state in `Z` needing service has an active step that is either free or observationally `Consistent`. -/
structure Viable (H : Presentation D E) (K : Mandate S E) (obs : S → E → O)
    (Z : S → Prop) (lt : S → S → Prop) : Prop where
  start : Z D.root
  desc : WellFounded lt
  given : ∀ x, Z x → ∀ e y, AddsOne H e x y → K.free e → Valid K Z lt x e y
  service : ∀ x, Z x → K.need x → ∃ e y, AddsOne H e x y ∧ ¬K.optional e ∧
      (K.free e ∨ Consistent H K obs Z lt (obs x e))

variable {H : Presentation D E} {K : Mandate S E} {obs : S → E → O}
  {b : S → E → Prop} {Z : S → Prop} {lt : S → S → Prop}

/-- Any reachable state still needing service under a reactive controller admits an active step. -/
theorem Reacts.move (r : Reacts H K b) {x : S} (hx : (gated H b).Reach D.root x) (hn : K.need x) :
    ∃ e y, AddsOne H e x y ∧ ¬K.optional e ∧ b x e := by
  cases r.progress x hx with
  | hit hnot => exact False.elim (hnot hn)
  | more hstep _ =>
    rcases hstep with ⟨y, e, hadd, hb, hno⟩
    exact ⟨e, y, hadd, hno, hb⟩

/-- Canonical descent relation induced by a reactive controller on reachable states needing service. -/
def reactLt (H : Presentation D E) (K : Mandate S E) (b : S → E → Prop) (y x : S) : Prop :=
  (gated H b).Reach D.root x ∧ K.need x ∧ (active H K b).step x y ∧ K.need y

theorem valid_of_reacts (r : Reacts H K b) {x y : S} {e : E}
    (hx : (gated H b).Reach D.root x) (hadd : AddsOne H e x y) (hb : b x e) :
    Valid K ((gated H b).Reach D.root) (reactLt H K b) x e y :=
  ⟨r.safe x hx e y hadd hb,
   Reach.tail hx ⟨e, hadd, hb⟩,
   fun hnx hno hny => ⟨hx, hnx, ⟨e, hadd, hb, hno⟩, hny⟩⟩

private theorem acc_of_sure {x : S} (hs : Sure (active H K b) (fun z => ¬K.need z) x) :
    Acc (reactLt H K b) x := by
  induction hs with
  | hit hnot =>
    apply Acc.intro
    rintro _ ⟨_, hnx, _⟩
    exact False.elim (hnot hnx)
  | more _ _ ih =>
    apply Acc.intro
    rintro y ⟨_, _, hstep, _⟩
    exact ih y hstep

theorem wf_of_reacts (r : Reacts H K b) : WellFounded (reactLt H K b) := by
  refine WellFounded.intro fun x => ?_
  by_cases hx : (gated H b).Reach D.root x
  · exact acc_of_sure (r.progress x hx)
  · apply Acc.intro
    rintro _ ⟨hreach, _⟩
    exact False.elim (hx hreach)

private theorem viable_of_reacts (hr : Reads obs K.free b) (r : Reacts H K b) :
    Viable H K obs ((gated H b).Reach D.root) (reactLt H K b) := by
  rcases hr with ⟨rule, hrule⟩
  refine
    { start := Reach.refl D.root
      desc := wf_of_reacts r
      given := ?_
      service := ?_ }
  · intro x hx e y hadd hfree
    exact valid_of_reacts r hx hadd ((hrule x e).mpr (Or.inl hfree))
  · intro x hx hnx
    rcases r.move hx hnx with ⟨e, y, hadd, hno, hb⟩
    refine ⟨e, y, hadd, hno, ?_⟩
    rcases (hrule x e).mp hb with hfree | hro
    · exact Or.inl hfree
    · refine Or.inr fun x' hx' e' y' hadd' hobs => ?_
      have hro' : rule (obs x' e') := by
        rw [hobs]
        exact hro
      exact valid_of_reacts r hx' hadd' ((hrule x' e').mpr (Or.inr hro'))

/-- Canonical observation-respecting controller synthesized from a viable `(Z, lt)` certificate. -/
private def synthGate (H : Presentation D E) (K : Mandate S E) (obs : S → E → O)
    (Z : S → Prop) (lt : S → S → Prop) (x : S) (e : E) : Prop :=
  K.free e ∨ Consistent H K obs Z lt (obs x e)

private theorem valid_of_viable (hv : Viable H K obs Z lt) {x y : S} {e : E}
    (hx : Z x) (hadd : AddsOne H e x y) (hb : synthGate H K obs Z lt x e) :
    Valid K Z lt x e y := by
  rcases hb with hfree | hcons
  · exact hv.given x hx e y hadd hfree
  · exact hcons x hx e y hadd rfl

/-- Sufficient invariant-and-ranking certificate for an arbitrary controller `b` to be reactive. -/
theorem reacts_of_valid (start : Z D.root) (desc : WellFounded lt)
    (valid : ∀ x, Z x → ∀ e y, AddsOne H e x y → b x e → Valid K Z lt x e y)
    (service : ∀ x, Z x → K.need x → ∃ e y, AddsOne H e x y ∧ ¬K.optional e ∧ b x e) :
    Reacts H K b := by
  have reach_mem : ∀ {x : S}, (gated H b).Reach D.root x → Z x := by
    intro x hx
    induction hx with
    | refl => exact start
    | tail _ hstep ih =>
      rcases hstep with ⟨e, hadd, hb⟩
      exact (valid _ ih e _ hadd hb).2.1
  have sure_of_acc : ∀ {x : S}, Acc lt x → Z x →
      Sure (active H K b) (fun z => ¬K.need z) x := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro hx
      by_cases hn : K.need x
      · rcases service x hx hn with ⟨e, y, hadd, hno, hb⟩
        refine Sure.more ⟨y, e, hadd, hb, hno⟩ fun t ht => ?_
        rcases ht with ⟨e', hadd', hb', hno'⟩
        have hval : Valid K Z lt x e' t := valid x hx e' t hadd' hb'
        by_cases hnt : K.need t
        · exact ih t (hval.2.2 hn hno' hnt) hval.2.1
        · exact Sure.hit hnt
      · exact Sure.hit hn
  rcases desc with ⟨hacc⟩
  exact
    { safe := fun x hx e y hadd hb => (valid x (reach_mem hx) e y hadd hb).1
      progress := fun x hx => sure_of_acc (hacc x) (reach_mem hx) }

private theorem reacts_of_viable (hv : Viable H K obs Z lt) :
    Reacts H K (synthGate H K obs Z lt) :=
  reacts_of_valid hv.start hv.desc
    (fun _ hx _ _ hadd hb => valid_of_viable hv hx hadd hb)
    hv.service

/-- Exact characterization of reactive controllability under observation `obs`:
there exists an observation-respecting reactive controller iff there exists a viable `(Z, lt)` certificate. -/
theorem reactive_iff (H : Presentation D E) (K : Mandate S E) (obs : S → E → O) :
    (∃ b, Reads obs K.free b ∧ Reacts H K b) ↔ ∃ Z lt, Viable H K obs Z lt := by
  constructor
  · rintro ⟨b, hr, r⟩
    exact ⟨(gated H b).Reach D.root, reactLt H K b, viable_of_reacts hr r⟩
  · rintro ⟨Z, lt, hv⟩
    exact ⟨synthGate H K obs Z lt, ⟨Consistent H K obs Z lt, fun _ _ => Iff.rfl⟩, reacts_of_viable hv⟩

end Intrinsic.Repair
