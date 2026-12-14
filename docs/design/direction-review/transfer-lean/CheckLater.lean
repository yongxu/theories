import Later

/-!
# Check the strict gain from combining two readings, and a lost hypothesis
-/

namespace CheckLater

open Contact Remaining Signal Revise Later Dao.Core.Unfolding

private def link (_ _ : Nat) := True
private def send (i : Nat) : Edge link := ⟨i,1,trivial⟩
private def entry := send 0
private def fix := send 2
private def menu := [send 3,send 4]
private def mask (p q : Int) (i : Nat) := if i = 0 then p else if i = 2 then q else 1

/-- A process with the stated menus. The general theorem allows
arbitrary branching behind either action. -/
private def schedule : Process Nat (Edge link) where
  step t b r := r = t+1 ∧ match t with
    | 0 => b = entry
    | 1 => b = fix
    | 2 => b ∈ menu
    | _ => False

private theorem start : Feasible schedule 0 [entry] :=
  ⟨1,traceSingletonIff.mpr ⟨rfl,rfl⟩⟩

private theorem options : Offers schedule 0 entry fix menu := by
  have offer (t : Nat) (b : Edge link) :
      Enabled schedule t b ↔ schedule.step t b (t+1) := by
    refine ⟨?_,fun h => ⟨_,h⟩⟩
    rintro ⟨u,h⟩
    exact ⟨rfl,h.2⟩
  constructor
  · intro t h b
    have endEq : t = 1 := (traceSingletonIff.mp h).1
    rw [endEq,offer,List.mem_singleton]
    exact ⟨fun p => ⟨rfl,p⟩,fun p => p.2⟩
  · intro t h b
    obtain ⟨u,first,tail⟩ := traceConsIff.mp h
    have mid : u = 1 := first.1
    subst u
    have endEq : t = 2 := (traceSingletonIff.mp tail).1
    rw [endEq,offer]
    exact ⟨fun p => ⟨rfl,p⟩,fun p => p.2⟩

private def revisits (p q : Int) :=
  CanUndo schedule 0 6 12 entry fix (Abstain.choose 6 12 entry []) menu (mask p q)

private theorem criterion (p q : Int) :
    revisits p q ↔ (12:Int) ∣ 2 * (Int.lcm p q : Int) := by
  have live : Relevant 6 12 fix menu := ⟨_,.head _,rfl,.inl (by decide)⟩
  rw [revisits,onSiteIff schedule 0 6 12 entry fix (by decide) (by decide) rfl
      (by decide) start _ _ options]
  exact ⟨fun h => h live,fun h _ => h⟩

theorem bothNeeded : revisits 2 3 ∧ ¬ revisits 2 1 ∧ ¬ revisits 1 3 := by
  rw [criterion,criterion,criterion]
  decide

private def x (v : Int) (i : Nat) : Int :=
  if i = 0 ∨ i = 2 then v else if i = 3 then 1 else if i = 4 then 2 else 0

private def answers (v : Int) :=
  let y := hit (x v) entry
  let one := Abstain.choose 6 12 entry [] (readout 6 [fix] (scope 6 entry) y)
  let two := one.bind fun b => chooseAgain 6 12 entry fix menu (mask 2 3)
    (readout 6 menu (mask 2 3) (hit y b))
  (one.map Edge.src,two.map Edge.src)

#guard answers 1 == (some 2,some 3)
#guard answers 2 == (some 2,some 4)
#guard answers 3 == (some 2,none)
#guard answers 4 == (some 2,none)
#guard JointSignal.decode 12 2 3 (-1 % 2) (-7 % 3) == 10
#guard JointSignal.decode 0 0 5 (-7) (-7 % 5) == -14
#guard JointSignal.decode 0 (-5) 0 (-7 % (-5)) (-7) == -14

/-- The same decision target g = 4 and same live sensors. Changing
the resolution at which a jump counts as visible changes the domain
of genuine events, hence the inference one can draw from admission. -/
private def targetOnly (i : Nat) : Int := if i = 1 then 2 else 1

theorem visibilityMatters :
    CanUndo schedule 0 2 4 entry fix (Abstain.choose 2 4 entry []) menu targetOnly ∧
    ¬ CanUndo schedule 0 2 8 entry fix (Abstain.choose 2 8 entry []) menu targetOnly := by
  rw [Later.allResolutions schedule 0 2 4 entry fix (by decide) rfl (by decide) start _ _ options,
    onSiteIff schedule 0 2 8 entry fix (by decide) (by decide) rfl (by decide) start _ _ options]
  refine ⟨fun _ => .inr ⟨by decide,by decide⟩,?_⟩
  intro h
  have live : Relevant 2 8 fix menu := ⟨_,.head _,rfl,.inl (by decide)⟩
  exact (show ¬ (4:Int) ∣ 2 * (Int.lcm 1 1 : Int) by decide) (h live)

#print axioms bothNeeded
#print axioms visibilityMatters

end CheckLater
