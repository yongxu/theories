import FaultCases

/-!
# Every timely gate on two raw sites, under one omitted return swing

There are six possible companions of −6 and two choices for the
unused reading on each pair. A single pair of eventual-long histories
rules out all five gates that do not always sustain service.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open FixedContact (small)
open Relay (Stage)
open WorkReserve (Below)

def remnant (b : Bool) := if b then sites [-5,-2,-1] else sites [-4,-3,0]

private theorem change (p : Bool) : Same (step (remnant p)) (remnant (!p)) := by
  cases p <;> exact checked rfl (fun _ => rfl)

private theorem fixed (p : Bool) : Same (swing (remnant p)) (remnant p) := by
  intro i
  unfold swing flipAt
  split
  · subst i; cases p <;> rfl
  split
  · subst i; cases p <;> rfl
  rfl

/-- No later choice of this switch can repopulate the left outlet. -/
theorem gone {s : State} {p : Bool} (h : Below s (remnant p)) (g : Gate) (a b : Bool) :
    s (-7) = false ∧ Below (update g s a b) (remnant (!p)) := by
  constructor
  · cases e : s (-7)
    · rfl
    have q := h _ e
    cases p <;> contradiction
  · have w : Below (if g s then swing s else s) (remnant p) := by
      split
      · intro i e
        exact (fixed p i).symm.trans (h (flipAt i) e)
      · exact h
    have sub : Below (FixedContact.leave (if g s then swing s else s) (a,false) (b,false))
        (remnant p) := by
      intro i e
      apply w
      generalize (if g s then swing s else s) = t at e ⊢
      unfold FixedContact.leave at e
      split at e
      · exact (Bool.and_eq_true _ _ |>.mp e).1
      split at e
      · exact (Bool.and_eq_true _ _ |>.mp e).1
      split at e
      · exact (Bool.and_eq_true _ _ |>.mp e).1
      split at e
      · exact (Bool.and_eq_true _ _ |>.mp e).1
      exact e
    exact fun i v => (change p i).symm.trans (WorkReserve.belowStep sub i v)

def shortA : Stream := fun i => decide (i ≠ 2 ∧ i ≠ 6)
def shortB : Stream := fun i => decide (i ≠ 4)

theorem lengths : Lasting shortA ∧ Lasting shortB :=
  ⟨⟨7,fun _ h => decide_eq_true (by omega)⟩,⟨5,fun _ h => decide_eq_true (by omega)⟩⟩

def secondField := sites [-8,-5,-4,-2,-1]

private theorem casesOff {j : Int} {b : Bool} (h : extra j) (bad : ¬ hardened j b) :
    gate j b broken = false ∧ gate j b secondField = true := by
  have d : b = false := Bool.eq_false_iff.mpr (fun e => bad (.inr e))
  subst b
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (bad (.inl rfl))

def story (g : Gate) := history (missOnce g 0) shortA shortB

theorem paidBeforeLoss {j : Int} {b : Bool} (h : extra j) (bad : ¬ hardened j b) :
    let r := story (gate j b)
    r 4 = entry false true ∧ (r 4).first = true ∧ (r 4).second = false ∧
    r 5 = ⟨secondField,.ready,.miss⟩ ∧ (r 5).first = false ∧ (r 5).second = true ∧
    r 6 = ⟨remnant false,.launch,.ready⟩ := by
  intro r
  have at4 : r 4 = entry false true :=
    enters (x:=shortA) (y:=shortB) (n:=0) (calibrated h b) ⟨rfl,rfl⟩
  obtain ⟨off,on⟩ := casesOff h bad
  have at5 : r 5 = ⟨secondField,.ready,.miss⟩ := by
    change (r 4).go (gate j b) true false = _
    rw [at4]
    have e : Same (update (gate j b) broken true false) secondField := by
      unfold update
      rw [off]
      exact checked rfl (fun _ => rfl)
    exact congrArg (fun s => Row.mk s .ready .miss) (funext e)
  have at6 : r 6 = ⟨remnant false,.launch,.ready⟩ := by
    change (r 5).go (gate j b) true true = _
    rw [at5]
    have e : Same (update (gate j b) secondField false true) (remnant false) := by
      unfold update
      rw [on]
      exact checked rfl (fun _ => rfl)
    exact congrArg (fun s => Row.mk s .launch .ready) (funext e)
  exact ⟨at4,by rw [at4]; rfl,by rw [at4]; rfl,at5,by rw [at5]; rfl,by rw [at5]; rfl,at6⟩

theorem shut {j : Int} {b : Bool} (h : extra j) (bad : ¬ hardened j b) :
    let r := story (gate j b)
    (∀ i, 6 ≤ i → (r i).field (-7) = false) ∧
    (∀ i, 8 ≤ i → (r i).a = .rest) := by
  intro r
  have at6 : r 6 = ⟨remnant false,.launch,.ready⟩ :=
    (paidBeforeLoss h bad).2.2.2.2.2.2
  have off (i : Nat) (hi : 6 ≤ i) : (r i).field (-7) = false := by
    have p : ∃ c, Below (r i).field (remnant c) := by
      induction hi with
      | refl => rw [at6]; exact ⟨false,fun _ u => u⟩
      | @step i _ ih =>
        obtain ⟨c,w⟩ := ih
        exact ⟨!c,(gone w (missOnce (gate j b) 0 i) (r i).first (r i).second).2⟩
    obtain ⟨c,w⟩ := p
    exact (gone w sense false false).1
  refine ⟨off,fun i hi => ?_⟩
  have next (k : Nat) : (r (k+1)).a = (r k).a.next ((r k).field (-7)) true (shortA k) := rfl
  induction hi with
  | refl =>
    have q : (r 7).a = .miss := by rw [next,at6]; rfl
    rw [next,q,off 7 (by decide)]
    rfl
  | @step i hi ih =>
    rw [next,ih,off i (Nat.le_trans (by decide : 6 ≤ 8) hi)]
    rfl

theorem robustIff {j : Int} {b : Bool} (h : extra j) :
    Robust (gate j b) ↔ hardened j b := by
  refine ⟨fun works => ?_,survives h⟩
  apply Classical.byContradiction
  intro bad
  have success := (works _ _ lengths.1 lengths.2 0 ⟨rfl,rfl⟩).1
  obtain ⟨i,hi⟩ := success.2.1
  have t : 0 < (story (gate j b) (max 8 i)).a.frame.r := hi _ (Nat.le_max_right _ _)
  rw [(shut h bad).2 _ (Nat.le_max_left _ _)] at t
  exact Nat.not_lt_zero _ t

theorem allGates {j : Int} {g : Gate} (r : Reads (sees j) g) (t : Timely g) :
    extra j ∧ ∃ b, g = gate j b ∧ (Robust g ↔ j = -9 ∨ b = true) := by
  obtain ⟨e,b,h⟩ := describe r t
  subst g
  exact ⟨e,b,rfl,robustIff e⟩

theorem sameSensors :
    (∀ x y d e i, world (fun _ => gate (-7) false) x y d e i =
      world (fun _ => gate (-7) true) x y d e i) ∧
    ¬ Robust sense ∧ Robust (gate (-7) true) := by
  have e : extra (-7) := .inr (.inl rfl)
  rw [earlierChoice]
  exact ⟨fun _ _ _ _ _ => (noFault _ _ _ _ (calibrated e false) _).trans
    (noFault _ _ _ _ (calibrated e true) _).symm,
    fun h => (by decide : ¬ ((-7 : Int) = -9 ∨ false = true)) ((robustIff e).mp h),
    (robustIff e).mpr (.inr rfl)⟩

#print axioms gone
#print axioms lengths
#print axioms paidBeforeLoss
#print axioms shut
#print axioms robustIff
#print axioms allGates
#print axioms sameSensors

end ReturnFuel.Rebuild.Fault
