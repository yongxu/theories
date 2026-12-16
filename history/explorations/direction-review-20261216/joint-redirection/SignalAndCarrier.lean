import SameLaw
import SplitValues
import StillActive

/-!
For any interleaving of both contact laws and any fixed injections,
a site still capable of contact is subject to unbounded variation
from one unknown field. A sign or an exact value cannot be guaranteed
there. A residue class can behave differently.
-/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} {s t : Stock I K} {v u : Values I} {i : I} {l : List (Move I)}

theorem common (g : Formed s) : ∀ [Fintype K] (w : K → ℤ), Distributed s (datum s w) := by
  classical
  induction g with
  | start =>
    intro fi w
    have e : w = 0 := Subsingleton.elim _ _
    rw [e,zero];exact .start
  | @next I K s t p _ step ih =>
    intro fi w
    letI : Fintype K := Fintype.ofInjective (some : K → Option K) (fun _ _ h => Option.some.inj h)
    have e : @datum _ _ fi t w = @datum _ _ instFintypeOption t w :=
      congrArg (fun x => @datum _ _ x t w) (Subsingleton.elim _ _)
    rw [e]
    exact .divide (ih (tail w)) step ((iffCollapse ..).mpr (oldValue step.toBalance w))

variable [Fintype K]

theorem bothSigns (alive : active t i) (u : Values I) :
    ∃ w y, (u + datum t w) i < 0 ∧ 0 < (u + datum t y) i := by
  obtain ⟨j,_,hit⟩ := alive
  let d := Raw.size t i
  have pos : 1 ≤ d := Raw.source hit
  let n := (u i).natAbs + 1
  let scale (k : ℤ) := fun r => 0 + k * t i r
  have act (k : ℤ) : datum t (scale k) i = -(k*d) := by
    unfold scale
    rw [datum,swap,add_gain,show d = -gain (t i) (t i) from rfl]
    have z : gain (fun _ => 0) (t i) = 0 := by simp [gain]
    rw [z];ring
  have grow := mul_le_mul_of_nonneg_left pos (Int.natCast_nonneg n)
  have size : (n : ℤ) = (u i).natAbs + (1 : ℤ) := by simp [n]
  refine ⟨scale n,scale (- (n : ℤ)),?_⟩
  rw [Pi.add_apply,Pi.add_apply,act,act,neg_mul]
  omega

variable [DecidableEq I]

/-- Even restricting the backgrounds to readings actually obtainable
from one shared field, and hence from scalar-conserving divisions,
gives opposite terminal signs at every site still able to act. -/
theorem signs (g : Formed s) (run : Runs s 0 l t u) (on : active t i) :
    ∃ w y v z, Distributed s (datum s w) ∧ Distributed s (datum s y) ∧
      Runs s (datum s w) l t v ∧ Runs s (datum s y) l t z ∧ v i < 0 ∧ 0 < z i := by
  obtain ⟨w,y,a,b⟩ := bothSigns on u
  exact ⟨w,y,_,_,common g w,common g y,by simpa only [zero_add] using run.field w,
    by simpa only [zero_add] using run.field y,a,b⟩

/-- Background cancellation at one site is equivalent to losing
its entire vector. This is stronger than mere isolation. -/
theorem pure (run : Runs s 0 l t u) :
    (∀ w z, Runs s (datum s w) l t z → z i = u i) ↔ t i = 0 := by
  constructor
  · intro clean
    funext k
    classical
    let w : K → ℤ := fun r => if r = k then 1 else 0
    have val := clean w _ (by simpa only [zero_add] using run.field w)
    simpa [datum,gain,w] using val
  · intro gone w z actual
    have same := ((show Runs s (datum s w) l t (u+datum t w) by
      simpa only [zero_add] using run.field w).unique actual).2
    rw [← same]
    simp [datum,gone,gain]

theorem cannotSend (run : Runs s 0 l t u)
    (clean : ∀ w z, Runs s (datum s w) l t z → z i = u i) : ¬ active t i := by
  rintro ⟨j,h⟩
  exact no_meeting ((pure run).mp clean) j h

end JointDecision.Field
