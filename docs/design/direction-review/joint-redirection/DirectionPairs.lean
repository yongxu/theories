import TheMissingStep
import AtItsFirstAppearance

/-! The remaining two signs are actual deliveries and not merely
solutions to the necessary conditions. Each sign isolates a distinct
lost pair. The pair's members can still be provided separately. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def larger (plus : Bool) := insert (direction plus) enlarged

def send (plus : Bool) : Plan M :=
  .ask (sr 4) (r 2)
    (fixed [(sr (-1),r 6), if plus then (sr 4,bridge) else (bridge,sr 4)])
    (fixed [(r 2,sr 6),(sr (-1),r 6)])

def useSign (plus old : Bool) : Plan M :=
  let z := direction plus
  let touch := if plus == old then (bridge,z) else (z,bridge)
  let clean := if old then
    if plus then (sr 4,bridge) else (bridge,sr 4)
    else if plus then (bridge,sr 6) else (sr 6,bridge)
  let miss := if old then (r 2,sr 6) else (sr 4,r 2)
  .ask touch.1 touch.2 (fixed [clean]) (fixed [miss])

def kept (first : Bool) := if first then enlarged.erase (sr 6) else enlarged.erase (sr 4)

theorem stageSign (plus first : Bool) :
    finish (startWith first) 3 (send plus) = if first then larger plus else enlarged := by
  cases first <;> cases plus <;> decide

theorem resultSign (plus old first : Bool) :
    finish (if first then larger plus else enlarged) 2 (useSign plus old) =
      kept (if old then first else !first) := by
  cases plus <;> cases old <;> cases first <;> decide

theorem oneStepSafe (plus : Bool) : retainsUpTo stock (larger plus) enlarged 1 := by
  have out : direction plus ∉ enlarged := by cases plus <;> decide
  exact ((neverInOne (subset_insert bridge stock) out).mpr (by cases plus <;> decide)).symm

theorem real (plus : Bool) : complete (larger plus) enlarged ∧ short (larger plus) enlarged := by
  refine ⟨⟨⟨send plus,stageSign plus true,stageSign plus false⟩,oneStepSafe plus⟩,?_⟩
  apply comesOff (s := enlarged) (by decide) (by decide) (by decide)
  exact ⟨⟨useSign plus true,resultSign plus true true,resultSign plus true false⟩,
    ⟨useSign plus false,resultSign plus false true,resultSign plus false false⟩⟩

/-- The first shared step is the same both ways. The second uses
the same two reflections, in opposite orders. -/
def meeting : M := sr 3
def wish (plus : Bool) : State M := {meeting,direction plus}
def together (plus : Bool) : Script M :=
  [(sr (-1),r 4), if plus then (meeting,sr 4) else (sr 4,meeting)]

theorem original (plus : Bool) : within stock (wish plus) 2 :=
  ⟨together plus,le_rfl,by cases plus <;> decide⟩

def disrupts (plus : Bool) (goal : State M) :=
  direction plus ∈ goal ∧ ¬goal ⊆ larger plus

theorem allUses (plus : Bool) {goal : State M} (old : within stock goal 2) :
    serves (larger plus) enlarged goal 2 ↔ ¬disrupts plus goal := by
  have absent : direction plus ∉ enlarged := by cases plus <;> decide
  rw [larger,secondTime (t := enlarged) (subset_insert bridge stock) absent
    (by cases plus <;> decide) (by cases plus <;> decide) old]
  unfold disrupts larger
  tauto

theorem jointIssue (plus : Bool) :
    ¬serves (larger plus) enlarged (wish plus) 2 := by
  rw [allUses plus (original plus),not_not]
  unfold disrupts
  cases plus <;> decide

/-- Every single inherited output is preserved, even when
it forms part of an impossible pair. -/
theorem alone (plus : Bool) (x : M) (old : within stock {x} 2) :
    serves (larger plus) enlarged {x} 2 := by
  rw [allUses plus old]
  rintro ⟨present,bad⟩
  rw [mem_singleton] at present
  exact bad (singleton_subset_iff.mpr (present ▸ mem_insert_self _ enlarged))

theorem neverBoth (goal : State M) (old : within stock goal 2)
    (l : disrupts true goal) (r : disrupts false goal) : False := by
  obtain ⟨L,len,h⟩ := old
  obtain ⟨A,add,b,e⟩ := harvest (Subset.refl stock) L
  have ok : goal ⊆ run stock A := by
    rw [e];exact (h.trans (endSub ..)).trans subset_union_right
  rcases lastTwo (a := direction true) (b := direction false)
    (by decide) (by decide) (by decide) (b.trans len) add (ok l.1) (ok r.1) with hl|hr
  · exact (by decide : ¬canMake stock (direction true)) hl.1
  exact (by decide : ¬canMake stock (direction false)) hr.1

theorem otherWay (plus : Bool) :
    serves (larger plus) enlarged (wish (!plus)) 2 := by
  exact ⟨fixed (together (!plus)),by cases plus <;> decide,by cases plus <;> decide⟩

theorem difference (plus ask : Bool) :
    serves (larger plus) enlarged (wish ask) 2 ↔ ask ≠ plus := by
  constructor
  · rintro yes rfl;exact jointIssue _ yes
  intro ne
  have diff : ask = !plus := by cases plus <;> cases ask <;> simp_all
  rw [diff]; exact otherWay _

end InTime.Arrivals.Remainder
