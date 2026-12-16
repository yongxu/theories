import TwoLeftHere
import SameBackground

/-! Apply the criterion to exactly the previously computed tie.
No new data are supplied between cancellation and the new link. -/
set_option autoImplicit false
namespace Division.Return.GroupOfFour
open OpenContact Replies

def residual : State Sites Axes := ⟨(ended second 0).stock,(ended second 0).data⟩
def gone : State Sites Axes := ⟨(ended first 2).stock,(ended first 2).data⟩

theorem remainingValues :
    Hub residual.rows second ∧ residual.data second = 0 ∧
    residual.data first = 2 ∧ residual.data last = -2 ∧ TwoLeft residual first last := by
  have nz : weights center ≠ 0 := by decide
  have bm : second ≠ center := by decide
  have left (i : Sites) : residual.data i = if i ∈ ({center,second} : Finset Sites) then 0 else weights i :=
    Amount.atTie formed.2.2 bm nz early i
  have hub : Hub residual.rows second := by
    change Hub (Amount.starts initial center second weights).stock second
    rw [Amount.first (formed.2.2.forward bm) nz];exact formed.2.2.moves bm
  have a : residual.data first = 2 := by rw [left];decide
  have b : residual.data last = -2 := by rw [left];decide
  refine ⟨hub,by rw [left];decide,a,b,by decide,by rw [a,b];decide,?_⟩
  intro i ia ib
  rw [left]
  revert ia ib
  rcases i with _|(_|(_|⟨⟨⟩⟩)) <;> decide

theorem sameTwoNumbers (f : ℤ → Bool) :
    (changesLinks f residual ↔ f 2 ≠ f (-2)) ∧ ¬changesLinks f gone := by
  obtain ⟨h,z,a,b,twice⟩ := remainingValues
  refine ⟨by rw [twice.iff h z,a,b],?_⟩
  have off : ∀ i j, ¬agrees f gone i j := fun i j p => who.2 i j p.1.2.1
  rintro ⟨s,t,x,y,d⟩
  rw [(blocked off).mp x] at y
  exact d (congrArg State.rows ((blocked off).mp y))

def positiveOnly (n : ℤ) : Bool := decide (0 < n)
def negativeOnly (n : ℤ) : Bool := decide (n < 0)

/-- Which place can now change a fourth place via a single future
contact? All the old amounts have cancelled in both histories. -/
theorem twoOutcomes :
    ∃ a b c d,
      round positiveOnly residual a ∧ round positiveOnly a b ∧
      round negativeOnly residual c ∧ round negativeOnly c d ∧
      New residual.rows b.rows last first ∧ New residual.rows d.rows first last ∧
      Meets b.rows last center ∧ ¬ Meets d.rows last center ∧
      (∀ i, b.data i = 0) ∧ (∀ i, d.data i = 0) := by
  obtain ⟨h,z,v,w,pair⟩ := remainingValues
  have one := pair.enabled (f := positiveOnly) (by rw [v];decide) (by rw [w];decide)
  have two := pair.swap.enabled (f := negativeOnly) (by rw [w];decide) (by rw [v];decide)
  obtain ⟨a,b,e,_,x⟩ := outcome h z one.1 one.2
  obtain ⟨c,d,g,_,y⟩ := outcome h z two.1 two.2
  refine ⟨_,_,_,_,a,b,c,d,x,y,?_,?_,?_,?_⟩
  · rw [e];exact ((h.moves (by decide : last ≠ second)).forward (by decide : center ≠ last)).on
  · rw [g];exact fun on =>
      on.2 ((h.moves (by decide : first ≠ second)).apart last center (by decide) (by decide) (by decide))
  · exact paidOut h z pair one.1 (by omega)
  · exact paidOut h z pair.swap two.1 (by omega)

end Division.Return.GroupOfFour
