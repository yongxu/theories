import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Fixpoint

set_option genInjectivity false

/-!
# Compatible local decisions and what survives a change of partner

A coordinate can be a pair (actor, local reading). A plan has just one
answer per coordinate, including across different possible worlds. A task
checks those answers and records an effect. Only the declared coordinates
can matter. Effects can be one-off costs, or bills in chronological order.
This concerns one common plan, not arbitrary recombinations of permissions.

**Main theorem.** `joinIff`: projecting a joined task to `K` factors through the offers of the two
parts exposed on `K` together with their `Shared` coordinates.
**Main theorem.** `allPartnersIff`: replacing `T` by `U` preserves affordability with every partner
whose overlap lies inside `K` if and only if no `K`-exposed assignment becomes more expensive or
impossible.
-/
namespace Dao.Core.Structure.JointChoice

universe u v w
variable {X : Type u} {A : Type v} {C : Type w}

def Agree (K : X → Prop) (p q : X → A) : Prop :=
  ∀ x, K x → p x = q x

structure Task (X : Type u) (A : Type v) (C : Type w) where
  uses : X → Bool
  accepts : (X → A) → C → Prop
  respects : ∀ {p q c}, Agree (fun x => uses x = true) p q → accepts p c → accepts q c

variable (L R : Task X A C)

/-- Keep only the assigned values on K, along with the full effect. -/
def Offer (K : X → Prop) (p : X → A) (c : C) : Prop :=
  ∃ q, Agree K p q ∧ L.accepts q c

def join (combine : C → C → C) : Task X A C where
  uses x := L.uses x || R.uses x
  accepts p c := ∃ a b, L.accepts p a ∧ R.accepts p b ∧ combine a b = c
  respects := by
    rintro p q c same ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b, L.respects ?_ ha, R.respects ?_ hb, rfl⟩
    · intro x hx
      apply same
      change (L.uses x || R.uses x) = true
      rw [hx]
      rfl
    · intro x hx
      apply same
      change (L.uses x || R.uses x) = true
      rw [hx]
      cases L.uses x <;> rfl

def Shared (x : X) : Prop := L.uses x = true ∧ R.uses x = true

private def splice (left : Task X A C) (p q : X → A) (x : X) :=
  if left.uses x then p x else q x

private theorem paste {p q : X → A} {a b : C}
    (hp : L.accepts p a) (hq : R.accepts q b) (agree : Agree (Shared L R) p q)
    (combine : C → C → C) :
    (join L R combine).accepts (splice L p q) (combine a b) := by
  refine ⟨a, b, L.respects ?_ hp, R.respects ?_ hq, rfl⟩
  · intro x hx
    exact (if_pos hx).symm
  · intro x hx
    by_cases left : L.uses x = true
    · exact (agree x ⟨left, hx⟩).symm.trans (if_pos left).symm
    · exact (if_neg left).symm

/-- Exact elimination step, also when the two subproblems were built by
earlier joins. Expose the shared coordinates together, before projecting
them away. The remaining coordinates of r convey no information. -/
theorem joinIff (combine : C → C → C) (K : X → Prop) (p : X → A) (c : C) :
    Offer (join L R combine) K p c ↔
      ∃ r a b, Agree K p r ∧
        Offer L (fun x => K x ∨ Shared L R x) r a ∧
        Offer R (fun x => K x ∨ Shared L R x) r b ∧ combine a b = c := by
  constructor
  · rintro ⟨q, h, a, b, ha, hb, eq⟩
    exact ⟨q, a, b, h, ⟨q, fun _ _ => rfl, ha⟩, ⟨q, fun _ _ => rfl, hb⟩, eq⟩
  · rintro ⟨r, a, b, h, ⟨s, hs, left⟩, ⟨t, ht, right⟩, rfl⟩
    refine ⟨splice L s t, ?_, paste L R left right
      (fun x hx => (hs x (.inr hx)).symm.trans (ht x (.inr hx))) combine⟩
    intro x hx
    apply (h x hx).trans
    by_cases onL : L.uses x = true
    · exact (hs x (.inl hx)).trans (if_pos onL).symm
    · exact (ht x (.inl hx)).trans (if_neg onL).symm

section Budget

variable (T U : Task X A Nat) (K : X → Bool)

def Within (p : X → A) (budget : Nat) : Prop :=
  ∃ n, n ≤ budget ∧ Offer T (fun x => K x = true) p n

def Affordable (budget : Nat) : Prop :=
  ∃ p n, T.accepts p n ∧ n ≤ budget

private def pin (p : X → A) : Task X A Nat where
  uses := K
  accepts q n := Agree (fun x => K x = true) p q ∧ n = 0
  respects same h := ⟨fun x hx => (h.1 x hx).trans (same x hx), h.2⟩

private theorem pinIff (p : X → A) (b : Nat) :
    Affordable (join T (pin K p) Nat.add) b ↔ Within T K p b := by
  constructor
  · rintro ⟨q, _, ⟨a, _, hq, ⟨agree, rfl⟩, rfl⟩, bound⟩
    exact ⟨a, bound, q, agree, hq⟩
  · rintro ⟨a, bound, q, agree, hq⟩
    exact ⟨q, a, ⟨a, 0, hq, ⟨agree, rfl⟩, rfl⟩, bound⟩

/-- No affordable collaboration is lost iff no exposed assignment becomes
more expensive or impossible. Costs here add once per actual preparation.
Necessity uses the availability of partners that insist on any particular
assignment at no extra charge. Only the new task must expose its overlap with the partner. -/
theorem allPartnersIff :
    (∀ R : Task X A Nat, (∀ x, Shared U R x → K x = true) → ∀ b,
      Affordable (join T R Nat.add) b → Affordable (join U R Nat.add) b) ↔
    ∀ p b, Within T K p b → Within U K p b := by
  constructor
  · intro keep p b h
    exact (pinIff U K p b).mp (keep (pin K p) (fun _ hx => hx.2)
      b ((pinIff T K p b).mpr h))
  · rintro keep R exposed b ⟨p, _, ⟨a, d, ha, hd, rfl⟩, cap⟩
    obtain ⟨a', cheaper, q, agree, hq⟩ :=
      keep p a ⟨a, Nat.le_refl _, p, fun _ _ => rfl, ha⟩
    exact ⟨_, _, paste U R hq hd (fun x hx => (agree x (exposed x hx)).symm) Nat.add,
      Nat.le_trans (Nat.add_le_add_right cheaper d) cap⟩

end Budget

namespace Renewal
open Dao.Core.Kernel.Arithmetic

/-- Each pair is (payment, receipt). The whole payment must be available
before the receipt arrives. The remainder carries over without a cap. -/
def Run : List (Nat × Nat) → Nat → Nat → Prop
  | [], start, finish => start = finish
  | bill :: rest, start, finish =>
    ∃ spare, start = bill.1 + spare ∧ Run rest (bill.2 + spare) finish

/-- A single sequence of balances at the boundaries of consecutive rounds. -/
def Forever (bills : List (Nat × Nat)) (initial : Nat) : Prop :=
  ∃ q : Nat → Nat, q 0 = initial ∧ ∀ n, Run bills (q n) (q (n + 1))

variable {bills : List (Nat × Nat)} {start finish : Nat}

/-- Extra capital passes unchanged through every payment. -/
theorem Run.add (h : Run bills start finish) (extra : Nat) :
    Run bills (start + extra) (finish + extra) := by
  induction bills generalizing start with
  | nil => exact congrArg (· + extra) h
  | cons bill rest ih =>
    obtain ⟨spare, paid, tail⟩ := h
    refine ⟨spare + extra, (congrArg (· + extra) paid).trans (Nat.add_assoc ..), ?_⟩
    rw [← Nat.add_assoc]
    exact ih tail

theorem Run.balance (h : Run bills start finish) :
    finish + total bills Prod.fst = start + total bills Prod.snd := by
  induction bills generalizing start with
  | nil => exact Eq.symm h
  | cons bill rest ih =>
    obtain ⟨spare, paid, tail⟩ := h
    change finish + (bill.1 + total rest Prod.fst) = start + (bill.2 + total rest Prod.snd)
    rw [Nat.add_left_comm finish, ih tail, paid, Nat.add_comm bill.2 spare,
      Nat.add_assoc spare, Nat.add_assoc bill.1]

/-- The net change has the same sign in every completed round. -/
theorem Run.nondecrease (h : Run bills start finish) :
    start ≤ finish ↔ total bills Prod.fst ≤ total bills Prod.snd := by
  constructor
  · intro le
    apply leOfAddLeAddLeft (k := start)
    rw [← h.balance]
    exact Nat.add_le_add_right le _
  · intro le
    apply leOfAddLeAddRight (total bills Prod.fst)
    rw [h.balance]
    exact Nat.add_le_add_left le _

/-- Ordered payments must clear once, and the round must restore the principal. -/
theorem foreverIff : Forever bills start ↔ ∃ last, Run bills start last ∧ start ≤ last := by
  constructor
  · rintro ⟨q, rfl, runs⟩
    refine ⟨q 1, runs 0, ?_⟩
    by_cases ok : q 0 ≤ q 1
    · exact ok
    have loss (n : Nat) : q (n + 1) < q n :=
      Nat.lt_of_not_le fun le => ok ((runs 0).nondecrease.mpr ((runs n).nondecrease.mp le))
    have bound (n : Nat) : q n + n ≤ q 0 := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        rw [← Nat.add_assoc, ← Nat.add_right_comm (q (n + 1)) 1 n]
        exact Nat.le_trans (Nat.add_le_add_right (loss n) n) ih
    exact absurd (leOfAddLeLeft (bound (q 0 + 1))) (Nat.not_succ_le_self _)
  · rintro ⟨last, first, le⟩
    obtain ⟨gain, rfl⟩ := leDest le
    refine ⟨fun n => start + gain * n, rfl, fun n => ?_⟩
    change Run bills (start + gain * n) (start + (gain * n + gain))
    rw [← Nat.add_assoc, Nat.add_right_comm start (gain * n)]
    exact first.add (gain * n)

/-- An ordered list can be cut at its actual intermediate balance. -/
theorem runAppendIff {first second : List (Nat × Nat)} :
    Run (first ++ second) start finish ↔
      ∃ mid, Run first start mid ∧ Run second mid finish := by
  induction first generalizing start with
  | nil =>
    constructor
    · intro h
      exact ⟨start, rfl, h⟩
    · rintro ⟨mid, h, rest⟩
      change start = mid at h
      exact h.symm ▸ rest
  | cons bill rest ih =>
    constructor
    · rintro ⟨spare, pay, h⟩
      obtain ⟨mid, left, right⟩ := ih.mp h
      exact ⟨mid, ⟨spare, pay, left⟩, right⟩
    · rintro ⟨mid, ⟨spare, pay, left⟩, right⟩
      exact ⟨spare, pay, ih.mpr ⟨mid, left, right⟩⟩

abbrev Bills := List (Nat × Nat)

/-- After the plan is fixed, every allowed bill may recur in any round.
We require a nonempty family. Clearing a bill has a unique final balance
by Run.balance, so the existential below does not pick a favorable outcome. -/
def Sustains (allowed : Bills → Prop) (initial : Nat) : Prop :=
  (∃ b, allowed b) ∧ Dao.Core.Kernel.Fixpoint.Gfp
    (fun good capital => ∀ b, allowed b → ∃ last, Run b capital last ∧ good last) initial

/-- Testing each bill separately suffices even under arbitrary switching.
The extra balance must carry over, and cannot change the possible bills. -/
theorem sustainsIff (allowed : Bills → Prop) (initial : Nat) :
    Sustains allowed initial ↔ (∃ b, allowed b) ∧ ∀ b, allowed b → Forever b initial := by
  constructor
  · rintro ⟨live, good, closed, h⟩
    refine ⟨live, fun b hb => foreverIff.mpr ?_⟩
    obtain ⟨last, first, _⟩ := closed initial h b hb
    refine ⟨last, first, ?_⟩
    by_cases ok : initial ≤ last
    · exact ok
    have impossible (n : Nat) : good n → False := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        obtain ⟨m, step, hm⟩ := closed n hn b hb
        exact ih m (Nat.lt_of_not_le fun le =>
          ok (first.nondecrease.mpr (step.nondecrease.mp le))) hm
    exact (impossible initial h).elim
  · rintro ⟨live, all⟩
    refine ⟨live, (fun n => initial ≤ n), ?_, Nat.le_refl initial⟩
    intro n hn b hb
    obtain ⟨last, run, restore⟩ := foreverIff.mp (all b hb)
    obtain ⟨extra, rfl⟩ := leDest hn
    exact ⟨last + extra, run.add extra, Nat.le_trans restore (Nat.le_add_right ..)⟩

/-- A fixed joint plan. All bill pairs of the two stages are possible and
the nonfinancial situation resets. Local witnesses must agree on shared
decisions. The intermediate balance may depend on the first bill, but
the second plan cannot be chosen after seeing it. -/
theorem repeatJointIff (T U : Task X A Bills) (initial : Nat) :
    (∃ p, Sustains ((join T U List.append).accepts p) initial) ↔
      ∃ p q, Agree (Shared T U) p q ∧ (∃ a, T.accepts p a) ∧ (∃ b, U.accepts q b) ∧
        ∀ a b, T.accepts p a → U.accepts q b →
          ∃ mid last, Run a initial mid ∧ Run b mid last ∧ initial ≤ last := by
  constructor
  · rintro ⟨p, ok⟩
    obtain ⟨⟨_, a, b, ha, hb, _⟩, all⟩ := (sustainsIff _ _).mp ok
    refine ⟨p, p, fun _ _ => rfl, ⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    intro i j hi hj
    obtain ⟨last, run, le⟩ := foreverIff.mp (all _ ⟨i, j, hi, hj, rfl⟩)
    obtain ⟨mid, left, right⟩ := runAppendIff.mp run
    exact ⟨mid, last, left, right, le⟩
  · rintro ⟨p, q, agree, ⟨a, ha⟩, ⟨b, hb⟩, all⟩
    refine ⟨splice T p q, (sustainsIff _ _).mpr
      ⟨⟨_, paste T U ha hb agree List.append⟩, ?_⟩⟩
    rintro _ ⟨i, j, hi, hj, rfl⟩
    have left : T.accepts p i := T.respects (fun _ hx => if_pos hx) hi
    have right : U.accepts q j := by
      refine U.respects ?_ hj
      intro x hx
      by_cases onT : T.uses x = true
      · exact (if_pos onT).trans (agree x ⟨onT, hx⟩)
      · exact if_neg onT
    obtain ⟨mid, last, first, second, le⟩ := all i j left right
    exact foreverIff.mpr ⟨last, runAppendIff.mpr ⟨mid, first, second⟩, le⟩

end Renewal
end Dao.Core.Structure.JointChoice
