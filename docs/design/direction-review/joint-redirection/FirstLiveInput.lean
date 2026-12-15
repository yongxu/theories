import OneUsefulDetail

/-! If the recorder only sees actual contacts, recording the first
slot when live is inadequate. Instead record whether p participated
in the first live contact, wherever it occurred in this delivery. -/
set_option autoImplicit false
namespace InTime.Arrivals.Later
open Composite Finset JointDecision.Hidden JointDecision.Attempts
open JointDecision.Hidden.Delivery Missing Spread
noncomputable section
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

/-- Until a hit, every state is unchanged. The recorder ignores
unsuccessful requests, including the identities of the inputs. -/
def liveReading (z : G) (s : State G) : Script G → Option Bool
  | [] => none
  | (x,y)::L => if enabled s x y then some (decide (z = x ∨ z = y))
    else liveReading z (step s x y) L

def observed (d : Two G) (p q : Past) (w : Route) :=
  liveReading (partner d p) (before d p q w) (program d p q w.first)

def atFirstSlot (d : Two G) (p q : Past) (w : Route) :=
  if (answers d p q w).head? = some true then some (input d p q w) else none

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem firstPresent (h : Past) :
    liveReading (partner d h) (leftWith d powers p) (shortList d p q) =
      some (decide (h = p)) ∧
    liveReading (partner d h) (leftWith d powers q) (shortList d p q) =
      some (decide (h = q)) := by
  have diff : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  have on : enabled (leftWith d powers p) (partner d p) (d.mark q) :=
    ⟨mem_insert_self ..,mem_insert_of_mem (availableMark fr q.property),clashMark fr _ _⟩
  have off : ¬enabled (leftWith d powers q) (partner d p) (d.mark q) :=
    fun e => missingPartner fr powers diff.symm e.1
  have second := (makeOther fr diff.symm (spacedPair ne.symm)).1
  have unequal (k : ℕ) : partner d h ≠ d.mark k := notR fr _ _
  have partnerEq (w : Past) : partner d h = partner d w ↔ h = w :=
    ⟨fun e => Subtype.ext (distinct fr e),fun e => by rw [e]⟩
  let c := across d q p
  constructor
  · simp only [shortList,liveReading,if_pos on,unequal,or_false,partnerEq]
  change liveReading _ _ [(partner d p,d.mark q),(c.1,c.2),_] = _
  rw [liveReading,if_neg off,fromOther fr powers diff,liveReading,if_pos second]
  unfold c across
  split <;> simp [unequal,partnerEq]

theorem earliest (w : Route) : observed d p q w = some w.earlier := by
  unfold observed before
  rw [realStart fr ne]
  have a := firstPresent fr ne p
  have b := firstPresent fr ne.symm p
  obtain ⟨e,x⟩ := w
  cases e <;> cases x
  · simpa [ne] using b.1
  · simpa [ne] using a.2
  · simpa using b.2
  simpa using a.1

theorem firstSlotFails (old : Bool) (n f : ℕ) :
    ¬canChoose d p q old n f (fun w (_ : Unit) => atFirstSlot d p q w) := by
  intro h
  let u : Route := ⟨true,false⟩
  let v : Route := ⟨false,true⟩
  have same : atFirstSlot d p q u = atFirstSlot d p q v := by
    unfold atFirstSlot
    rw [(outcome fr ne u).2.1,(outcome fr ne v).2.1]
    rfl
  have need := ((allRoutes fr ne _ _ _ _).1.mp h).2 u v rfl (by decide)
  simp [changed,same] at need

theorem afterAHit (old : Bool) (n : ℕ) :
    canKeep d p q old n 0 (fun w (_ : Unit) => observed d p q w) ↔ 2 ≤ n := by
  rw [(allRoutes fr ne _ _ _ _).2]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro w v _ diff
  rw [card_pos]
  exact ⟨(),mem_changed.mpr (by simp [earliest fr ne,diff])⟩

end
end InTime.Arrivals.Later
