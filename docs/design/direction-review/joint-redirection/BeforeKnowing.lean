import ForcedProbe
import ActOnArrival

/-! Test a weaker obligation. The first call alone must be chosen
locally. For the second call grant an oracle the complete history.
No requirement to preserve intermediate states is used below. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review.Late.Online
open Composite LastCrossing Later JointDecision.Hidden JointDecision.Hidden.Delivery
noncomputable section
universe u
variable {X Y Z : Type} {m : Circuit X Y Z}
    {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

def probe (d : Two G) (p q : Past) (v : Bool) : Call G :=
  (d.mark (which p q v),extra d p q)

def feasible (d : Two G) (p q : Past) (w : Route) (x b : Bool) (c : Call G) :=
  close (step (delivered d p q w) c.1 c.2)
    (want d powers p q (retainEarlier issue w (requests x b)))

def timelyStart (m : Circuit X Y Z) (d : Two G) (p q : Past) (start : Z → Option (Call G)) :=
  (∀ w x b L c, start (fromHere m d p q w x b L) = some c → feasible d p q w x b c) ∧
  (∀ w x b L, reached L → ∃ c, start (fromHere m d p q w x b L) = some c)

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

omit [DecidableEq G] in
theorem twoProbes : Function.Injective (probe d p q) := by
  intro a b equal
  have e : d.mark (which p q a) = d.mark (which p q b) := congrArg Prod.fst equal
  have same : which p q a = which p q b :=
    Subtype.ext (Nat.add_right_cancel (fr e))
  cases a <;> cases b <;> first | rfl | exact (ne same).elim | exact (ne same.symm).elim

theorem bothCases (v : Bool) (c : Call G) :
    (∀ k : Bool, close (step (givenStock d powers p q k) c.1 c.2)
      (want d powers p q (if k then v else !v))) ↔ c = probe d p q v := by
  have h := beginIff fr (show (which p q v).val ≠ (which p q (!v)).val from
    fun e => opposite ne v (Subtype.ext e)) (which p q v).property (which p q (!v)).property
    (spacedPair (opposite ne v)) c
  rw [canBegin,goal] at h
  have e : extra d (which p q v) (which p q (!v)) = extra d p q := by
    cases v
    · exact symmetric d q p
    rfl
  rw [e] at h
  rw [probe,← h]
  cases v <;>
    exact ⟨fun z => ⟨z true,z false⟩,fun z k => by cases k;exact z.2;exact z.1⟩

theorem forcedStart {start : Z → Option (Call G)} (ok : timelyStart m d p q start)
    (o x b : Bool) (L : List Meeting) (c : Call G) (called : start (m.here o x b L) = some c) :
    c = probe d p q (answer o x b) := by
  apply (bothCases fr ne _ _).mp
  intro k
  let w := Route.mk (if k then o else !o) o
  have z : orientation d p q w = o := sees fr ne _
  have matchK : carries w = k := by cases o <;> cases k <;> rfl
  have h := ok.1 w x b L c (by rw [fromHere,z];exact called)
  rw [feasible,(outcome fr ne _).1,actual fr ne,z,matchK] at h
  exact h

theorem oracleIff (m : Circuit X Y Z) :
    (∃ start, timelyStart m d p q start) ↔ ∃ emit, timely m emit := by
  classical
  constructor
  · rintro ⟨start,ok⟩
    let read := fun c => decide (c = probe d p q true)
    refine ⟨fun z => (start z).map read,?_,?_⟩
    · intro o x b L t h
      obtain ⟨c,y,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [read,forcedStart fr ne ok o x b L c y,(twoProbes fr ne).eq_iff]
    intro o x b L got
    obtain ⟨c,y⟩ := ok.2 ⟨o,o⟩ x b L got
    rw [fromHere,sees fr ne] at y
    exact ⟨read c,congrArg (Option.map read) y⟩
  rintro ⟨emit,ok⟩
  refine ⟨fun z => (emit z).map (probe d p q),?_,?_⟩
  · intro w x b L c h
    obtain ⟨v,y,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fromHere] at y
    rw [feasible,(outcome fr ne _).1,actual fr ne,← ok.1 _ _ _ _ v y]
    exact (bothCases fr ne v _).mpr rfl (carries w)
  intro w x b L got
  obtain ⟨v,h⟩ := ok.2 (orientation d p q w) x b L got
  exact ⟨probe d p q v,congrArg (Option.map (probe d p q)) h⟩

theorem noEarlier {start : Z → Option (Call G)} (ok : timelyStart m d p q start)
    (o x b : Bool) (L : List Meeting) (notYet : ¬ reached L) :
    start (m.here o x b L) = none := by
  cases h : start (m.here o x b L) with
  | none => rfl
  | some c =>
    have e := forcedStart fr ne ok o x b L c h
    rw [(m.cannotTell o (!o) x b L).2 notYet] at h
    have same := twoProbes fr ne (e.symm.trans (forcedStart fr ne ok (!o) x b L c h))
    cases o <;> cases x <;> cases b <;> contradiction

/-- At two calls the same circuits admit the two kinds of output.
The lower bound on starting time is proved separately in noEarlier. -/
theorem shortDeadline (m : Circuit X Y Z) :
    (∃ start, timelyStart m d p q start) ↔ ∃ act, commits m d p q 2 act := by
  rw [oracleIff fr ne,onlineIff fr ne]
  exact (and_iff_right le_rfl).symm

theorem firstCosts [Fintype X] [Fintype Y] [Fintype Z]
    {start : Z → Option (Call G)} (ok : timelyStart m d p q start) :
    2 ≤ Fintype.card X ∧ 6 ≤ Fintype.card Y ∧ 4 ≤ Fintype.card Z := by
  obtain ⟨_,h⟩ := (oracleIff fr ne m).mp ⟨start,ok⟩
  exact minimum h

/-- Move the right to act to the middle site after a front meeting.
When the middle request is absent, no input of the last site is needed. -/
theorem middleCanStart (o : Bool) (w : Route) (same : orientation d p q w = o) (b : Bool) :
    feasible d p q w false b (probe d p q (!o)) := by
  have e : answer o false b = !o := by cases o <;> rfl
  rw [feasible,(outcome fr ne _).1,actual fr ne,same,e]
  exact (bothCases fr ne (!o) _).mpr rfl (carries w)

end
end InTime.Arrivals.Review.Late.Online
