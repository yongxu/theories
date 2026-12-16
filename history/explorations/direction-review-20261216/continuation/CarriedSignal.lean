import WhichPreparation

/-!
Identify the sender by the old transport law. That law selects a possible
channel, independently of the controller. Whether the signal on it is the
right one is another, exact condition on the history.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter
open Composite Finset
variable {G : Type} [Group G] [DecidableEq G] {s : Scene G} {x y z : G}

/-- Does this sender make the reverse product at y? What does that buy
for the forward encounter? The last equivalence is the entire calibration
requirement, without naming a particular history or desired product. -/
theorem channel (on : enabled s.stock x y) (here : z ∈ s.stock) (link : z*y = y*x) :
    let k := (z,y)
    let m := touch s k
    let t := touch m k
    z = Contact.carry y x ∧ Live s.stock [k,k] ∧ t.stock = s.stock ∧
    (s.stock ⊆ m.stock ↔ y*x ∉ s.stock) ∧
    (silent s [k,k] = true ↔ ¬ ((s.cell y).last = true ∧ (s.cell z).odd = true)) ∧
    (both 1 s.stock x y (fires t (x,y)) ↔
      (((s.cell z).odd = false ∧ (s.cell x).odd = true) ↔ x*y ∈ s.stock)) := by
  intro k m t
  have diff : x ≠ z := fun e => on.2.2 (by rw [e,link,← e])
  have ne : x ≠ y := fun e => on.2.2 (by rw [e])
  have other : x ≠ z*y := link.symm ▸ (different on.2.2.symm).2
  have first : enabled s.stock z y :=
    ⟨here,on.2.1,fun e => diff (mul_left_cancel (link.symm.trans e))⟩
  have second : enabled m.stock z y := stay first
  have end' : t.stock = s.stock := Composite.undo s.stock z y
  refine ⟨(Contact.carry_iff _ _ _).mpr link,⟨first,second,trivial⟩,end',?_,?_,?_⟩
  · change s.stock ⊆ step s.stock z y ↔ _
    rw [step,if_pos first,link]
    exact ⟨fun sub h => (target _ _).mp (sub h) h,fun absent => by
      rw [Composite.flip,if_neg absent]
      exact subset_insert ..⟩
  · have quiet : fires m (z,y) = false := by
      change fires (touch s (z,y)) (z,y) = false
      rw [fires,input,received first,sent first]
      simp
    change (!fires s (z,y) && (!fires m (z,y) && true)) = true ↔ _
    rw [quiet]
    cases b : (s.cell y).last <;> simp [fires,input,first,b]
  · have heard : (t.cell y).last = !(s.cell z).odd := by
      change ((touch m (z,y)).cell y).last = _
      rw [received second]
      exact congrArg Memory.odd (sent first)
    have sender : t.cell x = s.cell x :=
      (away m _ diff ne other).trans (away s _ diff ne other)
    rw [criterion on,fires,input,end',heard,sender]
    simp [on]

namespace Field
open JointDecision.Attempts.Futures.Handoff
open Four
set_option maxRecDepth 4096

theorem reversed : a*f = f*c := by decide

/-- Among the adaptive two-attempt plans it was the dynamics and
the protection requirement that forced this particular carried sender. -/
theorem routed (p : Call M) (q : Bool → Call M) :
    (∀ L, prepares (arrive L) p q) ↔
      p = (Contact.carry f c,f) ∧ q true = p := by
  have eq := (Contact.carry_iff _ _ _).mpr reversed
  rw [unique,← eq]
  exact ⟨fun h => ⟨h.1,h.2.trans h.1.symm⟩,fun h => ⟨h.1,h.2.trans h.1⟩⟩

theorem brought (L : List Change) :
    let s := arrive L
    a = Contact.carry f c ∧ f*c ∉ s.stock ∧
    ((s.cell a).odd = false ∧ (s.cell c).odd = true ↔ c*f ∈ s.stock) ∧
    both 1 s.stock c f (fires (delivered s) (c,f)) := by
  intro t
  have p : Ready t := (fromStart L).2.2
  have on := possible p.present (show enabled fixed c f by decide)
  obtain ⟨eq,_,_,cost,_,calibration⟩ :=
    channel on (p.present (by decide : a ∈ fixed)) reversed
  have signal : ((t.cell a).odd = false ∧ (t.cell c).odd = true ↔ c*f ∈ t.stock) := by
    rw [products.2.1,p.tracks,and_iff_left p.speaker]
  exact ⟨eq,cost.mp (passage p).2.1,signal,calibration.mpr signal⟩

/-- All actually enabled offers to f can be filtered by this one readout.
The test is for a plan that works uniformly, not a lucky answer just here. -/
def selects {X : Type} (view : List Change → M → X) (π : X → Prop) :=
  ∀ L i, enabled (arrive L).stock i f →
    (π (view L i) ↔ ∀ K, prepares (arrive K) (i,f) (fun _ => (i,f)))

def twoWords (L : List Change) (i : M) :=
  let log := Roles.hear source (fun _ => []) (history L)
  (log i,log f)

theorem indistinguishable :
    twoWords [] a = twoWords [] e ∧
    enabled (arrive []).stock a f ∧ enabled (arrive []).stock e f := by
  have sense : Roles.hear source (fun _ => []) Shared.prior a = [] ∧
      Roles.hear source (fun _ => []) Shared.prior e = [] := by decide
  refine ⟨?_,possible (fromStart []).2.2.present (by decide),
    possible (fromStart []).2.2.present (by decide)⟩
  simp [twoWords,history,sense.1,sense.2]

theorem choosing :
    (¬ ∃ π, selects twoWords π) ∧
      selects (fun _ i => i*f) (fun product => product = f*c) := by
  constructor
  · rintro ⟨π,ok⟩
    obtain ⟨eq,first,second⟩ := indistinguishable
    have yes := (ok [] a first).mpr ((unique _ _).mpr ⟨rfl,rfl⟩)
    rw [eq] at yes
    have bad := ((unique _ _).mp ((ok [] e second).mp yes)).1
    exact (by decide : (e,f) ≠ (a,f)) bad
  · intro L i _
    rw [unique]
    exact ⟨fun h => by rw [mul_right_cancel (h.trans reversed.symm)];exact ⟨rfl,rfl⟩,
      fun h => by rw [Prod.mk.inj h.1 |>.1];exact reversed⟩

end Field
end ContinuationChoice.Encounter
