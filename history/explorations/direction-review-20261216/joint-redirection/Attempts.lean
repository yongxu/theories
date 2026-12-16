import CleanExit

/-!
An attempted contact may have no effect. A fixed list of such attempts
can react differently in different histories without reading a report.
We bound all lists, including those introducing arbitrary intermediates.
The candidates below are computed along the unobserved reference run
for the proof only. They are not a sensor in the procedure.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G} {x y z : G}

def candidate (s : State G) (x y : G) :=
  if x ∈ s then if y ∈ s then x*y else y else x

def track (s : State G) : Script G → List G
  | [] => []
  | (x,y)::L => candidate s x y :: track (step s x y) L

theorem skip (missing : z ∉ s) (notThis : z ≠ candidate s x y) :
    z ∉ step s x y ∧ step (Composite.flip z s) x y = Composite.flip z (step s x y) ∧
    (enabled (Composite.flip z s) x y ↔ enabled s x y) := by
  by_cases a : x ∈ s
  · by_cases b : y ∈ s
    · have ne : z ≠ x*y := by simpa [candidate,a,b] using notThis
      have bx : x ≠ z := fun eq => missing (eq ▸ a)
      have by' : y ≠ z := fun eq => missing (eq ▸ b)
      have same : enabled (Composite.flip z s) x y ↔ enabled s x y := by
        rw [enabled,other _ bx,other _ by',enabled]
      refine ⟨?_,disjoint_flip _ bx by',same⟩
      by_cases active : enabled s x y
      · rw [step,if_pos active,other _ ne];exact missing
      · rw [step,if_neg active];exact missing
    · have ne : z ≠ y := by simpa [candidate,a,b] using notThis
      have off : ¬enabled s x y := fun h => b h.2.1
      have otherOff : ¬enabled (Composite.flip z s) x y :=
        fun h => b ((other _ ne.symm).mp h.2.1)
      rw [step,if_neg off,step,if_neg otherOff]
      exact ⟨missing,rfl,iff_of_false otherOff off⟩
  · have ne : z ≠ x := by simpa [candidate,a] using notThis
    have off : ¬enabled s x y := fun h => a h.1
    have otherOff : ¬enabled (Composite.flip z s) x y :=
      fun h => a ((other _ ne.symm).mp h.1)
    rw [step,if_neg off,step,if_neg otherOff]
    exact ⟨missing,rfl,iff_of_false otherOff off⟩

theorem length (s : State G) (L : Script G) : (track s L).length = L.length := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih => obtain ⟨a,b⟩ := p; simp [track,ih]

theorem untouched (L : Script G) (missing : z ∉ s) (miss : z ∉ track s L) :
    run (Composite.flip z s) L = Composite.flip z (run s L) := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    rw [track,List.mem_cons,not_or] at miss
    obtain ⟨absent,eq,_⟩ := skip missing miss.1
    rw [run,run,eq,ih absent miss.2]

theorem trim (s : State G) (L : Script G) : Residue.reaches s (run s L) := by
  induction L generalizing s with
  | nil => exact Residue.same _
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    rw [run]
    by_cases on : enabled s a b
    · exact Residue.reaches.trans ⟨[(a,b)],⟨on,trivial⟩,rfl⟩ (ih _)
    · rw [step,if_neg on];exact ih _

open Hidden
variable {d : Two G} {P : Finset Nat} {i : Nat}

theorem necessary (fr : d.Free) (missing : ¬ Residue.generated ((d.home P).erase d.a) d.a)
    {L : Script G} (ok : run (scene d P i) L = (scene d P i).erase d.a) :
    partner d i ∈ track (d.home P) L := by
  by_contra miss
  have eq := untouched L (outside fr i P) miss
  have ne : partner d i ≠ d.a := by simpa using notF fr i 0
  have a : Composite.flip (partner d i) (d.home P) = scene d P i := if_neg (outside fr i P)
  have b : Composite.flip (partner d i) ((d.home P).erase d.a) = (scene d P i).erase d.a := by
    have free : partner d i ∉ (d.home P).erase d.a :=
      fun m => outside fr i P (mem_erase.mp m).2
    rw [Composite.flip,if_neg free,scene,erase_insert_of_ne ne]
  rw [a,ok,← b] at eq
  have same := congrArg (Composite.flip (partner d i)) eq
  rw [twice,twice] at same
  exact missing ((Residue.alone (atHome d P)).mp (same.symm ▸ trim (d.home P) L))

end JointDecision.Attempts
