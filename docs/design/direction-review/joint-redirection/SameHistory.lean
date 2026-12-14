import OmittedPlaces
import SignalAndCarrier
import BornTogether
import LastContact

/-! Return to the precise ordered encounters used to obtain the
two earlier records. No earlier reading is retained in this analysis. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division Dao.Core.Continuation

namespace Three
open Demo

def pre : Plan I := [(m,b),(a,m)]
def postPlan : Plan I := [(a,b)]
def after := leftOver line pre postPlan

theorem legal :
    Active line (fun _ => True) pre ∧ Active (Raw.stock line pre) (fun _ => True) postPlan :=
  ⟨⟨⟨trivial,trivial,right⟩,Raw.lineFork.2.2.liveBoth.1,trivial⟩,Raw.lineFork.2.2.liveBoth.2⟩

theorem valueAtB (v : Values I) (x : ℤ) :
    remains line pre postPlan a v x b = v b + v m + v a + x := by
  have first := Raw.lineFork.2.2
  have last : gain (Raw.stock line pre a) (Raw.stock line pre b) = 1 := by
    rw [pre,Raw.stock,Raw.stock,Raw.stock,untouched _ first.ab,untouched _ first.bc.symm,
      first.second]
  simp [remains,postPlan,play,effect,last,adjust,spike]
  simp [pre,play,effect,unit_mb,first.ab,first.ac,first.ac.symm,first.bc.symm]
  ring

theorem residual {v : Values I} (orig : Distributed line v) (x : ℤ) :
    remains line pre postPlan a v x b = x := by
  have eq := (necessary orig).2
  simp [balanced,Fintype.sum_option] at eq
  rw [valueAtB]
  change v a + (v m + v b) = 0 at eq
  omega

theorem silent : ∀ i, ¬ active after i := by
  rintro (_|(_|⟨⟩)) ⟨j,ne,nz⟩ <;>
    rcases j with _|(_|⟨⟩) <;>
    first | exact ne rfl | (apply nz; simp [after,leftOver,Raw.stock,pre,postPlan,
      gain,retain,effect,line,Demo.three,Fintype.sum_option,a,b,m])

/-- All readings except the last one can be forgotten. The last
reading suffices to recover x. Nevertheless no contact remains. -/
theorem lost (v w : Values I) (x : ℤ) :
    Same step transfers (after,remains line pre postPlan a v x)
      (after,remains line pre postPlan a w 0) :=
  (later ..).mpr (fun i on => (silent i on).elim)

/-- With expenditure instead, even the same schedule is impossible.
A separate check is needed for a two-step intervention. -/
theorem cannotCopy : ¬ Allowed line (pre ++ postPlan) := by
  rw [show pre ++ postPlan = (m,b)::[(a,m),(a,b)] from rfl,remaining];simp

end Three

namespace Four
open Raw.Four

def pre : Plan J := [(fromA,Raw.Four.first)]
def postPlan : Plan J := [(fromA,last)]
def after := leftOver split pre postPlan

theorem legal :
    Active split (fun _ => True) pre ∧ Active (Raw.stock split pre) (fun _ => True) postPlan :=
  ⟨⟨Raw.Four.fork.liveBoth.1,trivial⟩,Raw.Four.fork.liveBoth.2⟩

theorem lostWeight : weights split total pre fromA = 0 := by
  simp [weights,pre,update,total,adjust,spike,Raw.Four.fork.first]

/-- Here the ambiguity is already present before the post-input
contact. Even consulting the two inert sites later cannot repair it. -/
theorem all (x : ℤ) (L : Plan J) (ok : Active (Raw.stock split pre) (fun _ => True) L) :
    masks split pre L fromA x (fun _ => True) := by
  rw [allSites legal.1 ok,lostWeight,zero_mul]

theorem cannotCopy : ¬ Allowed split (pre ++ postPlan) := by
  intro ok
  have z := spent Raw.Four.fork.first
  exact no_meeting z last ok.2.1

end Four
end JointDecision.Field
