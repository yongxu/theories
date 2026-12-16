import Presentation

set_option autoImplicit false

open Dao.Core.CausalPosetAndFeedback (CausalEventNet)

namespace Intrinsic.System

universe u v

/-- Event `e` can be newly added from state `x` in one step under marking `mark`. -/
def Next {S : Type u} {E : Type v} (D : System S) (mark : S → E → Prop) (x : S) (e : E) : Prop :=
  ∃ y, D.step x y ∧ ¬ mark x e ∧ mark y e

private theorem finitePred_insert {E : Type v} {U : E → Prop}
    (hf : FinitePred U) (e : E) : FinitePred (fun f => U f ∨ f = e) := by
  rcases hf with ⟨xs, hxs⟩
  refine ⟨e :: xs, fun f hf => ?_⟩
  rcases hf with hUf | rfl
  · exact List.Mem.tail e (hxs f hUf)
  · exact List.Mem.head xs

private theorem ready_of_adds {E : Type v} {net : CausalEventNet E} {A B : E → Prop} {e : E}
    (hB : Down net B) (hnA : ¬ A e) (hiff : ∀ f, B f ↔ A f ∨ f = e) :
    Ready net A e := by
  refine ⟨hnA, fun f hfe => ?_⟩
  rcases (hiff f).mp (hB hfe ((hiff e).mpr (Or.inr rfl))) with hf | rfl
  · exact hf
  · exact False.elim (net.precIrrefl _ hfe)

private theorem step_of_next {S : Type u} {E : Type v} {D : System S} {mark : S → E → Prop}
    (grow : ∀ {x y}, D.step x y → Adds (mark x) (mark y))
    {x : S} {e : E} (hnext : D.Next mark x e) :
    ∃ y, D.step x y ∧ ¬ mark x e ∧ ∀ f, mark y f ↔ mark x f ∨ f = e :=
  let ⟨y, hstep, hnxe, hye⟩ := hnext
  ⟨y, hstep, hnxe, (grow hstep).of_fresh hnxe hye⟩

private theorem fill_of_ready {S : Type u} {E : Type v} {D : System S}
    {net : CausalEventNet E} {mark : S → E → Prop}
    (empty : ∀ e, ¬ mark D.root e)
    (grow : ∀ {x y}, D.step x y → Adds (mark x) (mark y))
    (ready_next : ∀ x e, Ready net (mark x) e → D.Next mark x e)
    (U : E → Prop) (hf : FinitePred U) (hd : Down net U) :
    ∃ x, ∀ e, mark x e ↔ U e := by
  rcases fill net mark U hf hd (fun e he => False.elim (empty e he))
      (fun z _ e _ hready => by
        rcases step_of_next grow (ready_next z e hready) with ⟨y, hstep, _, hy⟩
        exact ⟨y, hstep, hy⟩) with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- In any presentation, an event is one-step available iff it is ready and jointly reachable ahead. -/
theorem Presentation.next_iff {S : Type u} {E : Type v} {D : System S}
    (P : Presentation D E) (x : S) (e : E) :
    D.Next P.seen x e ↔ Ready P.net (P.seen x) e ∧ ∃ y, D.Reach x y ∧ P.seen y e := by
  constructor
  · intro hnext
    rcases step_of_next (fun hstep => (P.step_iff _ _).mp hstep) hnext with ⟨y, hstep, hnxe, hy⟩
    exact ⟨ready_of_adds (P.down y) hnxe hy, y, Reach.ofStep hstep, (hy e).mpr (Or.inr rfl)⟩
  · rintro ⟨hready, y, hxy, hye⟩
    rcases P.advance_within ((P.reach_iff x y).mp hxy) hye hready with ⟨z, hxz, hz⟩
    exact ⟨z, hxz, hready.1, (hz e).mpr (Or.inr rfl)⟩

/-- A presentation is full iff one-step event availability coincides with causal readiness. -/
theorem Presentation.full_iff_ready {S : Type u} {E : Type v} {D : System S}
    (P : Presentation D E) :
    P.Full ↔ ∀ x e, D.Next P.seen x e ↔ Ready P.net (P.seen x) e := by
  constructor
  · intro hfull x e
    rcases P.visible e with ⟨w, hwe⟩
    rcases P.full_iff_directed.mp hfull x w with ⟨y, hxy, hwy⟩
    exact (P.next_iff x e).trans
      ⟨fun h => h.1, fun h => ⟨h, y, hxy, (P.reach_iff w y).mp hwy e hwe⟩⟩
  · intro hready U hf hd
    exact fill_of_ready P.empty (fun hstep => (P.step_iff _ _).mp hstep)
      (fun x e hr => (hready x e).mpr hr) U hf hd

/-- Single-event growth plus exact readiness availability yields a full presentation. -/
theorem full_of_ready {S : Type u} {E : Type v} {D : System S}
    (net : CausalEventNet E) (mark : S → E → Prop)
    (rooted : ∀ x, D.Reach D.root x) (empty : ∀ e, ¬ mark D.root e)
    (ext : ∀ {x y}, (∀ e, mark x e ↔ mark y e) → x = y)
    (visible : ∀ e, ∃ x, mark x e)
    (grow : ∀ {x y}, D.step x y → Adds (mark x) (mark y))
    (available : ∀ x e, D.Next mark x e ↔ Ready net (mark x) e) :
    ∃ P : Presentation D E, P.net = net ∧ P.seen = mark ∧ P.Full := by
  have hreach : ∀ x, FinitePred (mark x) ∧ Down net (mark x) := by
    intro x
    induction rooted x with
    | refl =>
      exact ⟨⟨[], fun e he => False.elim (empty e he)⟩,
        fun {_ _} _ hq => False.elim (empty _ hq)⟩
    | @tail a b _ hstep ih =>
      rcases grow hstep with ⟨e, hnae, hb⟩
      have hready : Ready net (mark a) e :=
        (available a e).mp ⟨b, hstep, hnae, (hb e).mpr (Or.inr rfl)⟩
      refine ⟨(finitePred_insert ih.1 e).subset (fun f hf => (hb f).mp hf), ?_⟩
      intro p q hpq hbq
      exact (hb p).mpr (down_insert ih.2 hready hpq ((hb q).mp hbq))
  have hfull : ∀ U : E → Prop, FinitePred U → Down net U → ∃ x, ∀ e, mark x e ↔ U e :=
    fill_of_ready empty grow (fun x e hr => (available x e).mpr hr)
  let P : Presentation D E :=
    { net := net
      seen := mark
      empty := empty
      finite := fun x => (hreach x).1
      ext := ext
      visible := visible
      down := fun x => (hreach x).2
      realize := fun x U hsub hd => hfull U ((hreach x).1.subset hsub) hd
      step_iff := fun x y => ⟨grow, fun ⟨e, hnxe, hy⟩ => by
        have hready : Ready net (mark x) e := ready_of_adds (hreach y).2 hnxe hy
        rcases step_of_next grow ((available x e).mpr hready) with ⟨y', hstep, _, hy'⟩
        have heq : y' = y := ext fun f => (hy' f).trans (hy f).symm
        exact heq ▸ hstep⟩ }
  exact ⟨P, rfl, rfl, hfull⟩

end Intrinsic.System
