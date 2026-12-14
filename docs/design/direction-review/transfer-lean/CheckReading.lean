import ContactReading
import Correction

/-! Small executable regressions and the boundary of the two-probe criterion. -/

namespace CheckReading

open Seed LearnedReading Seed.Counter

def unary : Alphabet Unit := ⟨[()],fun _ => .head _⟩

private def sample (k : Nat) :=
  let f := pulse k k
  let g := pulse k (k-1)
  let b := record unary k f
  let c := record unary k g
  (checkQuestion unary k b c b).map fun (w,z) =>
    (w.length,z.length,f w,f z,g w,g z)

#guard sample 2 == some (4,2,false,true,true,true)

-- Private answer alphabets can differ. The target is supplied last.
private def flip (w : List Unit) := w.length % 2
private def bits := record unary 1 (fun w => flip w == 0)
private def nums := record unary 1 flip
private def code := publicName unary 1 bits nums
#guard checkQuestion unary 1 bits nums (record unary 1 (fun w => flip w + 3)) == none
#guard code [] != code [()]
#guard [(),(),()].foldl (advance unary 1 bits nums) (code [()]) == code []

namespace Boundary

open Contact ContactReading Dao.Core.Unfolding

inductive Site | lo | hi | mid | tip deriving DecidableEq
open Site

inductive Wire : Site → Site → Prop where
  | a : Wire lo mid
  | b : Wire hi mid
  | c : Wire mid tip

def a : Edge Wire := ⟨lo,mid,.a⟩
def b : Edge Wire := ⟨hi,mid,.b⟩
def c : Edge Wire := ⟨mid,tip,.c⟩

local instance : DecidableEq (Edge Wire) := by
  rintro ⟨i,j,p⟩ ⟨u,v,q⟩
  by_cases e : i = u
  · subst u
    by_cases h : j = v
    · subst v; exact .isTrue rfl
    · exact .isFalse fun eq => h (congrArg Edge.dst eq)
  · exact .isFalse fun eq => e (congrArg Edge.src eq)

def abc : Alphabet (Edge Wire) := ⟨[a,b,c], by
  rintro ⟨i,j,h⟩
  cases h
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))⟩

def x : Site → Int | lo => 1 | hi => 4 | _ => 0
def q : Dial Site := ⟨mid,4,by decide⟩
def fine : Dial Site := ⟨tip,8,by decide⟩
def other : Dial Site := ⟨tip,6,by decide⟩

-- No reset and no clock. The middle changes on a, the tip on c.
-- b later changes the middle again, leaving the tip's last pair intact.
#guard JumpReading.memory 8 x tip [a] == (0,0)
#guard JumpReading.memory 8 x tip [a,c,b] == (0,4)
#guard JumpReading.fromPair 4 8 (JumpReading.memory 8 x tip [a,c]) == 4
#guard JumpReading.fromPair 4 6 (JumpReading.memory 6 x tip [a,c]) == 0

-- The insertion a changes the middle from 0 to 2. The tip responds
-- only after c. The same two tests work for both tip resolutions.
theorem probes :
    ∀ r, r = fine ∨ r = other →
      Detects (read x q) (depth abc q r) [] a ∧ Detects (read x r) (depth abc q r) [] a := by
  rintro _ (rfl | rfl) <;> exact ⟨⟨[],by decide,by decide⟩,⟨[c],by decide,by decide⟩⟩

theorem separated :
    ∃ w z, ContactReading.publicName x abc q fine w ≠ ContactReading.publicName x abc q fine z :=
  (emergenceIff x abc q fine (nestedPowers q fine (a := 2) (b := 3) rfl rfl)).mpr
    ⟨a,probes fine (.inl rfl)⟩

private def field (w : History Wire) := w.foldl hit x

private theorem fixed (w : History Wire) :
    field w lo = 1 ∧ field w hi = 4 ∧ (field w mid % 4 = 0 ∨ field w mid % 4 = 2) := by
  refine snocInduct (fun u => field u lo = 1 ∧ field u hi = 4 ∧
    (field u mid % 4 = 0 ∨ field u mid % 4 = 2)) (by decide) ?_ w
  rintro u ⟨i,j,h⟩ ⟨l,t,m⟩
  unfold field
  rw [fold]
  cases h with
  | c => exact ⟨l,t,m⟩
  | a =>
    refine ⟨l,t,?_⟩
    change (2 * field u lo - field u mid) % 4 = 0 ∨ (2 * field u lo - field u mid) % 4 = 2
    rw [l,Int.sub_emod]
    rcases m with e | e <;> rw [e] <;> decide
  | b =>
    refine ⟨l,t,?_⟩
    change (2 * field u hi - field u mid) % 4 = 0 ∨ (2 * field u hi - field u mid) % 4 = 2
    rw [t,Int.sub_emod]
    rcases m with e | e <;> rw [e] <;> decide

private theorem sameQ (w z : History Wire) (eq : field w mid % 4 = field z mid % 4) :
    silent x q w z := by
  intro i n path
  have e : field w i % 4 = field z i % 4 := by
    cases i with
    | lo => rw [(fixed w).1,(fixed z).1]
    | hi => rw [(fixed w).2.1,(fixed z).2.1]
    | mid => exact eq
    | tip =>
      change Path Wire tip mid n at path
      cases path with
      | cons h _ => cases h
  exact Int.dvd_mul_of_dvd_right
    (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e))

/-- Inserting b gives middle value 8. This agrees with 0 modulo 4
and 2 modulo 6. All histories join one of these two middle classes. -/
theorem collapsed (w : History Wire) :
    ContactReading.publicName x abc q other [] = ContactReading.publicName x abc q other w := by
  apply (publicIff x abc q other [] w).mpr
  have step (u v : History Wire) (h : silent x q u v ∨ silent x other u v) :
      across x q other u v := Reach.ofStep (a := ()) h
  have via : across x q other [] [a] := by
    refine Reach.trans (step [] [b] (.inl (sameQ _ _ (by decide)))) (step [b] [a] (.inr ?_))
    intro i n _
    have e : field [b] i % 6 = field [a] i % 6 := by cases i <;> decide
    exact Int.dvd_mul_of_dvd_right
      (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e))
  rcases (fixed w).2.2 with h | h
  · exact step [] w (.inl (sameQ _ _ h.symm))
  · exact Reach.trans via (step [a] w (.inl (sameQ _ _ h.symm)))

-- Only two later contacts are available. The original source is gone.
-- The first later contact sends the middle from 2 to 6. What corrects
-- that new situation would have failed to correct the initial one.
inductive Later : Site → Site → Prop where
  | h : Later hi mid
  | t : Later tip mid
private def highEdge : Edge Later := ⟨hi,mid,.h⟩
private def next : Edge Later := ⟨tip,mid,.t⟩
private def start : Site → Int | tip => 3 | i => x i
private def event : JumpReading.Event 8 a := ⟨start,[],by decide⟩
private def offered := [highEdge,next]

#guard Correction.required 4 8 a event ([] : List (Edge Later)) == 2
#guard (Correction.run 4 8 a event [] offered).isNone
#guard Correction.required 4 8 a event [highEdge] == 6
#guard (Correction.run 4 8 a event [highEdge] offered).map Edge.src == some tip
#guard hit (Correction.current 8 a event [highEdge]) next mid == 0
#guard hit (Correction.current 8 a event ([] : List (Edge Later))) next mid == 4

-- Same later options, same current and post-contact readings, different
-- prior values. Both histories admit correction but need different acts.
private def lowStart : Site → Int | lo | hi => 1 | mid => 0 | tip => 3
private def highStart : Site → Int | lo | tip => 3 | hi => 1 | mid => 4
private abbrev Story := JumpReading.Event 8 a × List (Edge Later)
private def left : Story := (⟨lowStart,[],by decide⟩,[])
private def right : Story := (⟨highStart,[],by decide⟩,[])
private def active (s : Story) := s = left ∨ s = right
private def saved (s : Story) :=
  ((JumpReading.lastPair (JumpReading.receives 8 a s.1)).2, Correction.current 8 a s.1 s.2 mid % 8)

#guard (Correction.run 4 8 a left.1 [] offered).map Edge.src == some hi
#guard (Correction.run 4 8 a right.1 [] offered).map Edge.src == some tip

theorem lostKey :
    (∀ s : Story, active s → ∃ b ∈ offered, Correction.restores 4 8 a s.1 s.2 b) ∧
    ¬ ∃ b, Dao.Core.Observation.Response.Common active (Correction.record 4 8 a offered saved)
      (fun s b => b ∈ offered ∧ Correction.restores 4 8 a s.1 s.2 b)
      (Correction.record 4 8 a offered saved left) b := by
  constructor
  · rintro s (rfl|rfl)
    · exact ⟨highEdge,.head _,rfl,rfl⟩
    · exact ⟨next,.tail _ (.head _),rfl,rfl⟩
  intro both
  have same := (Correction.commonIff 4 8 a offered saved active left (.inl rfl)).mp both
  have eq := same.2 right (.inr rfl) rfl
  exact (by decide : Correction.required 4 8 a right.1 right.2 ≠
    Correction.required 4 8 a left.1 left.2) eq

#print axioms probes
#print axioms separated
#print axioms collapsed
#print axioms lostKey

end Boundary
end CheckReading
