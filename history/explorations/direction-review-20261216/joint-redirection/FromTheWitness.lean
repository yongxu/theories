import AtFirstCall

/-! Design the memory and local contact law, not the trail of
opportunities. A later action has to produce a specified change
in the material for all four histories. -/
set_option autoImplicit false
namespace InTime.Arrivals.Later
open Composite Finset JointDecision.Hidden JointDecision.Attempts Missing Spread
noncomputable section
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {I : Type} [Fintype I] [DecidableEq I]

/-- Only the source sites may initialize their memory from the
input of the first attempt. All sites can depend on their location.
No initial reading may depend on the actual earlier partner. -/
def witnessed (d : Two G) (p q : Past) (old strict : Bool) (n f : ℕ)
    (source : I → Prop) (pairs : List (I × I)) :=
  ∃ (V : Type) (start : Fin 3 → I → V) (L : List (Spread.Contact I V)),
    (∀ i, ¬source i → ∀ x y, start x i = start y i) ∧ orderOf L = pairs ∧
    let see := fun w => Spread.run L (start (input d p q w))
    if strict then canKeep d p q old n f see else canChoose d p q old n f see

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

omit [DecidableEq I] in
theorem oneQuestion (old strict : Bool) (n f : ℕ)
    (source : I → Prop) (pairs : List (I × I)) :
    witnessed d p q old strict n f source pairs ↔
    2 ≤ n ∧ achievable (fun i (_ : Unit) => source i) pairs (Spread.upTo f) single := by
  classical
  constructor
  · rintro ⟨V,start,L,localOnly,order,yes⟩
    let read := fun x => Spread.run L (start x)
    have win : canChoose d p q old n f (fun w => read (input d p q w)) := by
      dsimp only at yes
      split at yes
      · obtain ⟨choose,h⟩ := yes
        exact ⟨choose,fun w l v => (h w l v).1⟩
      exact yes
    obtain ⟨time,keep⟩ := mustTell fr ne read old win
    refine ⟨time,V,fun r => start (nameOf d p q r),L,?_,order,keep⟩
    intro r s i equal
    by_cases here : source i
    · have e : r = s := funext fun t => propext (equal t here)
      rw [e]
    exact localOnly i here _ _
  rintro ⟨time,V,init,L,reads,order,win⟩
  have yes := enoughToTell fr ne (fun r => Spread.run L (init r)) time win old
  refine ⟨V,fun x => init (signal q x),L,?_,order,?_⟩
  · intro i away x y
    exact reads _ _ i (fun _ h => (away h).elim)
  split
  · exact yes
  obtain ⟨choose,h⟩ := yes
  exact ⟨choose,fun w l v => (h w l v).1⟩

theorem whenItArrives (old strict : Bool) (n f : ℕ)
    (source : I → Prop) (pairs : List (I × I)) :
    witnessed d p q old strict n f source pairs ↔
    2 ≤ n ∧ survives pairs (fun i (_ : Unit) => source i) (Spread.upTo f) := by
  classical
  rw [oneQuestion fr ne]
  apply and_congr_right
  intro _
  constructor
  · intro ok e
    apply essential ok e
    exact ⟨fun _ => True,fun _ => False,trivial,id,fun d diff => (diff (Subsingleton.elim d e)).elim⟩
  intro live
  let v := fun i (_ : Unit) => source i
  refine ⟨Bool,allHere v,pairs.map compareAt,localBit _,?_,unanimous,?_⟩
  · simp [orderOf,List.map_map,Function.comp_def,compareAt]
  intro q l ok
  dsimp only
  rw [gathered,certified]
  obtain ⟨i,h,k⟩ := live () l ok
  exact ⟨fun g => g i h () k,fun h _ _ e _ => by cases e;exact h⟩

theorem fromOneSite (old strict : Bool) (n f m : ℕ) (hub : I) :
    (∃ pairs : List (I × I), pairs.length ≤ m ∧
      witnessed d p q old strict n f (fun i => i = hub) pairs) ↔
    2 ≤ n ∧ f < Fintype.card I ∧ f ≤ m := by
  rw [← sharp hub single ⟨fun _ => True,fun _ => False,trivial,id⟩ f m]
  simp only [oneQuestion fr ne]
  constructor
  · rintro ⟨pairs,b,h,g⟩
    exact ⟨h,pairs,b,g⟩
  rintro ⟨h,pairs,b,g⟩
  exact ⟨pairs,b,h,g⟩

end
end InTime.Arrivals.Later
