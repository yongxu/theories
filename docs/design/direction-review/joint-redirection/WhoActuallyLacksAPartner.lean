import UndoingTheGap

/-! Locate the forced gap in the history where only the second
product was present. Removing the request for an exact endpoint
or telling the second recipient everything cannot move this cost. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

def missingFirst (i : Bool) : History := (i,!i)

theorem onTheOther (d : Two s g) (i : Bool) {p : Plan G}
    (l : fulfills (own s g i) (delivered s g (missingFirst i)) (g i) 2 p)
    (r : fulfills (own s g i) (delivered s g (missingFirst (!i))) (g i) 2 p) :
    ∃ a ∈ own s g (!i), a ∉ own s g i ∧
      finish (delivered s g (missingFirst i)) 2 p =
        insert (g i) ((delivered s g (missingFirst i)).erase a) := by
  let t := delivered s g (missingFirst i)
  let u := delivered s g (missingFirst (!i))
  have lower : g i ∉ t := fun h =>
    (by decide : ∀ i, bit (missingFirst i) i ≠ true) i ((atHand d _ _).mp h)
  have upper : g i ∈ u :=
    (atHand d _ _).mpr ((by decide : ∀ i, bit (missingFirst (!i)) i = true) i)
  have absent : g (!i) ∉ u := fun h =>
    (by decide : ∀ i, bit (missingFirst i) i ≠ true) (!i) ((atHand d _ _).mp h)
  have ground (a : History) := inRange s g a
  cases p with
  | stop => exact (lower l.1).elim
  | ask x y yes no =>
    have diff : ¬(enabled t x y ↔ enabled u x y) := fun eq => lower
      ((firstAnswer (independent d.origins (member _ i) (ground _) (ground _))
        l.1 r.1 eq).mpr upper)
    have off : ¬enabled u x y := by
      intro hit
      have miss : ¬enabled t x y := fun h => diff (iff_of_true h hit)
      obtain ⟨w,hw,here,read⟩ := exposes d.origins (ground _) (ground _) hit miss
      have old := (mem_filter.mp here).1
      have pay := (mustPayHere (R := ∅) ⟨r,empty_subset _⟩ hit
        ((ground _).1 old) (fun e => disjoint_left.mp d.origins.apart old (e ▸ member g i))).1
      have actual := (read _ (ground _)).mp hit
      exact absent ((otherBit i hw here pay) ▸ actual)
    have hit : enabled t x y := Classical.byContradiction fun miss =>
      diff (iff_of_false miss off)
    obtain ⟨w,hw,here,_⟩ := exposes d.origins (ground _) (ground _) hit off
    have old := (mem_filter.mp here).1
    have here' : x*y ∈ t := (ground _).1 old
    have ne : g i ≠ x*y := fun e => lower (e.symm ▸ here')
    have pay := (mustPayHere (R := ∅) ⟨l,empty_subset _⟩ hit here' ne).1
    obtain rfl : w = g (!i) := otherBit i hw here pay
    refine ⟨x*y,here,pay,?_⟩
    have eq : step t x y = t.erase (x*y) := by
      rw [step,if_pos hit,Composite.flip,if_pos here']
    change finish t 2 (.ask x y yes no) = insert (g i) (t.erase (x*y))
    have win := (continueHere l).2.1
    rw [if_pos hit,eq] at win
    rw [finish,path,if_pos hit,run,eq]
    exact justAdded (p := yes) (fun m => lower (mem_of_mem_erase m)) win

theorem canRepair (d : Two s g) (i : Bool) (here : R ⊆ s) :
    (∃ D q, repairs s g i D q R) ↔
      ∃ r ∈ own s g (!i), r ∉ own s g i ∧ r ∉ R := by
  constructor
  · rintro ⟨D,q,ok⟩
    have odd (i) : parity (missingFirst i) = true := by cases i <;> rfl
    have l := (ok (missingFirst i)).1
    have h := (ok (missingFirst i)).2.1
    have r := (ok (missingFirst (!i))).1
    rw [odd] at l h r
    obtain ⟨a,m,no,eq⟩ := onTheOther d i l r
    refine ⟨a,m,no,fun hit => ?_⟩
    have atEnd := keptAt h le_rfl hit
    rw [eq] at atEnd
    have e := (mem_insert.mp atEnd).resolve_right (notMem_erase _ _)
    exact disjoint_left.mp d.origins.apart (ownSub s g _ m) (e.symm ▸ member g i)
  rintro ⟨r,m,no,free⟩
  exact allowing d i here m no free

theorem onlyThis (d : Two s g) (i : Bool) (a : G) :
    (∃ D q, repairs s g i D q (s.erase a)) ↔ a ∈ own s g (!i) ∧ a ∉ own s g i := by
  rw [canRepair d i (erase_subset ..)]
  constructor
  · rintro ⟨r,hit,off,free⟩
    have eq : r = a := Classical.byContradiction fun ne =>
      free (mem_erase.mpr ⟨ne,ownSub _ _ _ hit⟩)
    exact eq ▸ And.intro hit off
  exact fun h => ⟨a,h.1,h.2,notMem_erase _ _⟩

theorem noSingleVolunteer (d : Two s g) :
    (∀ i, ∃ a D q, repairs s g i D q (s.erase a)) ∧
    ¬∃ a, ∀ i, ∃ D q, repairs s g i D q (s.erase a) := by
  constructor
  · intro i
    obtain ⟨a,risk,free⟩ := d.spare i
    exact ⟨a,(onlyThis d i a).mpr ⟨risk,free⟩⟩
  rintro ⟨a,any⟩
  exact ((onlyThis d true _).mp (any true)).2 ((onlyThis d false _).mp (any false)).1

end JointDecision.Attempts.Futures.Handoff.Several
