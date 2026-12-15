import PublicRelease
import PanelDecision

/-!
# TwoReceipts: Recovering `job T` by Counting `.receipt` Without Duplicate Replay

Under `operate B v` and `publish (fun e => convey (v e))`, when duplicate replay is disabled
(`dup = False`), counting occurrences of `Output.receipt` (`noneYet → one → done`) suffices to
decide `B.grow.model.seen x (job T)`: the first `.receipt` comes from the unique committed action
(`first` or `second`) and the second comes from `job T`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint Receipt

universe u

/-- Three-state counter tracking zero, one, or two observed `.receipt` outputs. -/
inductive Tally : Type u where
  | noneYet | one | done

/-- Advance the receipt counter on `.receipt`; leave all other outputs unchanged. -/
def tally : Output.{u} → Tally.{u} → Tally.{u}
  | .receipt, .noneYet => .one
  | .receipt, .one => .done
  | .receipt, .done => .done
  | .left, v => v
  | .right, v => v

/-- Invariant relating the receipt counter `v` to whether an `act` event and `k` have been seen. -/
def counted {S E : Type u} {D : System S} (H : Presentation D E)
    (act : E → Prop) (k : E) (x : S) (v : Tally.{u}) : Prop :=
  match v with
  | .noneYet => ¬(∃ c, act c ∧ H.seen x c) ∧ ¬H.seen x k
  | .one => (∃ c, act c ∧ H.seen x c) ∧ ¬H.seen x k
  | .done => (∃ c, act c ∧ H.seen x c) ∧ H.seen x k

private theorem pushAt_other {E : Type u} {route : E → Option Output.{u}} {d : E}
    (h : route d ≠ some Output.receipt) (v : Tally.{u}) :
    pushAt route tally d v = v := by
  cases hrd : route d with
  | none => simp only [pushAt, hrd]
  | some m =>
    cases m with
    | receipt => exact False.elim (h hrd)
    | left => simp only [pushAt, hrd, tally]
    | right => simp only [pushAt, hrd, tally]

private theorem pushAt_receipt {E : Type u} {route : E → Option Output.{u}} {d : E}
    (h : route d = some Output.receipt) (v : Tally.{u}) :
    pushAt route tally d v = tally .receipt v := by
  simp only [pushAt, h]

/-- If `act` is exclusive, disjoint from `k`, and must precede `k` along reachable gated runs,
and `route` emits `.receipt` precisely on `act ∪ {k}`, then `tally` is an observer for `counted`. -/
theorem count_once {S E : Type u} {D : System S} {H : Presentation D E}
    {gate : S → E → Prop} {route : E → Option Output.{u}} {act : E → Prop} {k : E}
    (ex : Exclusive H act) (sep : ¬act k)
    (prior : ∀ x, (gated H gate).Reach D.root x → H.seen x k → ∃ c, act c ∧ H.seen x c)
    (link : ∀ d, route d = some Output.receipt ↔ act d ∨ d = k) :
    Observer H gate route tally
      (fun x v => (gated H gate).Reach D.root x ∧ counted H act k x v) := by
  refine ⟨⟨.noneYet, Reach.refl D.root, fun ⟨c, _, hc⟩ => H.empty c hc, H.empty k⟩, ?_⟩
  intro x v ⟨hx, hcnt⟩ d y hadd hgate
  have hy : (gated H gate).Reach D.root y := Reach.tail hx ⟨d, hadd, hgate⟩
  refine ⟨hy, ?_⟩
  have hy_act : (∃ c, act c ∧ H.seen y c) ↔ (∃ c, act c ∧ H.seen x c) ∨ act d := by
    constructor
    · rintro ⟨c, hc, hyc⟩
      rcases (hadd.seen c).mp hyc with hxc | rfl
      · exact Or.inl ⟨c, hc, hxc⟩
      · exact Or.inr hc
    · rintro (⟨c, hc, hxc⟩ | hd)
      · exact ⟨c, hc, (hadd.seen c).mpr (Or.inl hxc)⟩
      · exact ⟨d, hd, hadd.2.2⟩
  by_cases hd : act d
  · have hnx : ¬(∃ c, act c ∧ H.seen x c) := by
      have hnoAct : Unspent H act x := Offer.empty ex ⟨hd, y, hadd⟩
      exact fun ⟨c, hc, hxc⟩ => hnoAct c hxc hc
    rw [pushAt_receipt ((link d).mpr (Or.inl hd))]
    cases v with
    | noneYet =>
      refine ⟨hy_act.mpr (Or.inr hd), fun hyk => ?_⟩
      rcases (hadd.seen k).mp hyk with hxk | hkd
      · exact hcnt.2 hxk
      · subst hkd; exact sep hd
    | one => exact False.elim (hnx hcnt.1)
    | done => exact False.elim (hnx hcnt.1)
  · by_cases hdk : d = k
    · subst hdk
      have hx_act : ∃ c, act c ∧ H.seen x c :=
        (hy_act.mp (prior y hy hadd.2.2)).resolve_right sep
      rw [pushAt_receipt ((link _).mpr (Or.inr rfl))]
      cases v with
      | noneYet => exact False.elim (hcnt.1 hx_act)
      | one => exact ⟨hy_act.mpr (Or.inl hx_act), hadd.2.2⟩
      | done => exact False.elim (hadd.2.1 hcnt.2)
    · have hnr : route d ≠ some Output.receipt :=
        fun h => ((link d).mp h).elim hd hdk
      have hact_iff : (∃ c, act c ∧ H.seen y c) ↔ (∃ c, act c ∧ H.seen x c) :=
        ⟨fun h => (hy_act.mp h).resolve_right hd, fun h => hy_act.mpr (Or.inl h)⟩
      have hk_iff : H.seen y k ↔ H.seen x k :=
        ⟨fun h => ((hadd.seen k).mp h).resolve_right (fun heq => hdk heq.symm),
          fun h => (hadd.seen k).mpr (Or.inl h)⟩
      rw [pushAt_other hnr]
      cases v with
      | noneYet =>
        exact ⟨fun h => hcnt.1 (hact_iff.mp h), fun h => hcnt.2 (hk_iff.mp h)⟩
      | one =>
        exact ⟨hact_iff.mpr hcnt.1, fun h => hcnt.2 (hk_iff.mp h)⟩
      | done =>
        exact ⟨hact_iff.mpr hcnt.1, hk_iff.mpr hcnt.2⟩

/-- Without duplicate replay (`dup = False`), counting `.receipt` outputs on
`publish (fun e => convey (v e))` makes `B.grow.model.seen · (job T)` operable under `operate B v`. -/
theorem Background.counts {T U : Type u} (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}} (hv : Signals (immediate B.grow.model) update5 v)
    {L : System U} (prod : ∃ q, L.step L.root q ∧ L.root ≠ q) :
    Operable B.grow.model (operate B v) (publish (fun e => convey (v e))) False L
      (fun x => B.grow.model.seen x (job T)) := by
  refine (operable_iff B.grow.model (operate B v) (publish (fun e => convey (v e)))
    False L (fun x => B.grow.model.seen x (job T)) prod).mpr
    ⟨Tally.{u}, tally,
      fun x t => (gated B.grow.model (operate B v)).Reach B.grow.world.root x ∧
        counted B.grow.model (EitherAct (.inr first) (.inr second)) (job T) x t,
      fun t => t = Tally.done, ?_, False.elim, ?_⟩
  · refine count_once B.grow.exclusive (by rintro (h | h) <;> cases h)
      (fun x hx hjob => (gated_invariants B (B.implements trim hv) hx).2
        (B.grow.model.down x B.reserve.cost hjob)) ?_
    rcases B.grow.five hv with ⟨h1, h2, hq, hs⟩
    intro d
    cases d with
    | inr t =>
      cases t with
      | first =>
        have hp : publish (fun e => convey (v e)) (.inr first) = some (convey (v (.inr first))) := if_pos rfl
        rw [hp, h1]
        exact ⟨fun _ => Or.inl (Or.inl rfl), fun _ => by simp [convey]⟩
      | second =>
        have hp : publish (fun e => convey (v e)) (.inr second) = some (convey (v (.inr second))) := if_pos rfl
        rw [hp, h2]
        exact ⟨fun _ => Or.inl (Or.inr rfl), fun _ => by simp [convey]⟩
      | report =>
        have hp : publish (fun e => convey (v e)) (.inr report) = some (convey (v (.inr report))) := if_pos rfl
        rw [hp, hq]
        exact ⟨fun h => by simp [convey] at h, by rintro ((h | h) | h) <;> cases h⟩
      | review =>
        have hp : publish (fun e => convey (v e)) (.inr review) = some (convey (v (.inr review))) := if_pos rfl
        rw [hp, hs]
        exact ⟨fun h => by simp [convey] at h, by rintro ((h | h) | h) <;> cases h⟩
    | inl a =>
      cases a with
      | inl b =>
        have hp : publish (fun e => convey (v e)) (.inl (.inl b)) = none := if_neg (by intro h; cases h)
        rw [hp]
        exact ⟨fun h => (by cases h), by rintro ((h | h) | h) <;> cases h⟩
      | inr a =>
        cases a with
        | repair =>
          have hp : publish (fun e => convey (v e)) (.inl (.inr .repair)) = none := if_neg (by intro h; cases h)
          rw [hp]
          exact ⟨fun h => (by cases h), by rintro ((h | h) | h) <;> cases h⟩
        | nextTask =>
          change publish (fun e => convey (v e)) (job T) = some Output.receipt ↔
            EitherAct (.inr first) (.inr second) (job T) ∨ job T = job T
          have hp : publish (fun e => convey (v e)) (job T) = some (convey (v (job T))) :=
            if_pos (rfl : sent (job T) = true)
          rw [hp]
          exact ⟨fun _ => Or.inr rfl, fun _ => by simp [B.codes hv, convey]⟩
  · rintro x t ⟨_, hcnt⟩
    cases t with
    | noneYet => exact ⟨fun h => (by cases h), fun h => False.elim (hcnt.2 h)⟩
    | one => exact ⟨fun h => (by cases h), fun h => False.elim (hcnt.2 h)⟩
    | done => exact ⟨fun _ => hcnt.2, fun _ => rfl⟩

end Intrinsic.Repair.Expansion
