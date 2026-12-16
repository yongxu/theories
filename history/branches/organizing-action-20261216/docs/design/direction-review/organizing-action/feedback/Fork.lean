import Meetings

/-! Same events at the receiver, same time, same packet. Change only
which still connected trace receives that second packet. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Fork

inductive Place where | a | b | c | twin | other
  deriving DecidableEq
open Place

def initial (w : Work) : Lab w Place where
  desk := openDesk w.u
  ready := (opening w.positive).1
  site
    | a | twin => []
    | _ => [quiet]

def start (w : Work) := (initial w).meet onePort (pair a b)

def second (late : Bool) : Meeting Place := ⟨b,c,late,0⟩

def after (w : Work) (late : Bool) := (start w).meet onePort (second late)

theorem first_cost (w : Work) : (initial w).time (pair a b) = 2 := by
  rw [Lab.test]
  exact if_neg (by decide : wire [] ≠ wire [quiet])

theorem second_cost (w : Work) (late : Bool) : (start w).time (second late) = 2 := by
  have r : (start w).route b = false := by
    rw [start,Lab.copies _ one_turns,if_pos rfl]; rfl
  have s : (start w).route c = true := by
    rw [start,Lab.copies _ one_turns,if_neg (by decide : c ≠ b)]; rfl
  rw [Lab.elapsed]
  change burden (size w.u) 0 (via ((start w).route b) ((start w).route c)) = _
  rw [ordinary _ w.odd,r,s]; rfl

theorem one_event (w : Work) (late : Bool) :
    let t := start w
    let j := (second late).dst
    ((after w late).site j).length = (t.site j).length + 1 := by
  have e : size ((start w).finish (second late)).ear = 2 := second_cost w late
  simp only [after,Lab.meet,if_true,returned,e]
  exact recorded onePort 1 _ _ (by omega)

theorem same_desk (w : Work) :
    (after w true).desk = (after w false).desk ∧
      (start w).finish (second true) = (start w).finish (second false) := ⟨rfl,rfl⟩

theorem routes (w : Work) (late : Bool) :
    (after w late).route a = false ∧ (after w late).route c = !late ∧
    (after w late).route b = !late ∧ (after w late).route twin = false ∧
    (after w late).route other = true := by
  cases late <;>
    simp [after,second,Lab.updated,one_turns,inheritAt,w.odd,via,
      Meeting.src,Meeting.dst,Meeting.cost,start,pair] <;>
    repeat' first | constructor | rfl

/-- The new pairing uses neither the middle trace nor a report about it.
We inspect the receiver *before* further correction. -/
def ear (w : Work) (late : Bool) := ((after w late).finish (pair a c)).ear

theorem residue_at (w : Work) (late : Bool) :
    outside (ear w late) = if late then 0 else 2 := by
  unfold ear Lab.finish
  rw [balance (after w late).ready w.positive w.inner w.short,
    show (pair a c).early = a by rfl,show (pair a c).late = c by rfl,
    (routes w late).1,(routes w late).2.1]
  cases late <;> simp [pair,residue,w.odd,swing,orient]

/-- A site with no shared history can perform equally well.
An intervening contact can undo the entire transfer. -/
theorem rivals (w : Work) :
    (after w true).time (pair a twin) = 0 ∧
      ((after w true).meet onePort (pair other c)).time (pair a c) = 2 := by
  have r := routes w true
  rw [Lab.test,Lab.test,Lab.copies _ one_turns,Lab.copies _ one_turns,
      if_neg (by decide : a ≠ c),if_pos rfl,r.1,r.2.2.2.1,r.2.2.2.2]
  decide

end Organizing.Ports.Drafts.Feedback.Fork
