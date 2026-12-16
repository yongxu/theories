import WhoseInformation

/-! For fixed opportunities, initial access and terminal erasures,
classify exactly when a procedure can select a delivery and both
later responses. Visibility can vary with the erasure. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open Spread Missing
variable {I : Type} [DecidableEq I] {v : I → Terms} {pairs : List (I × I)}
    {masks : (I → Prop) → Prop} {B : Type}

def selectable (v : I → Terms) (pairs : List (I × I)) (masks : (I → Prop) → Prop)
    (goal : Terms → B → Prop) :=
  ∃ (V : Type) (input : Terms → I → V) (L : List (Contact I V)),
    respects v input ∧ Spread.orderOf L = pairs ∧
    possible (fun q => run L (input q)) masks goal

def atMostOneHidden (pairs : List (I × I)) (v : I → Terms) (masks : (I → Prop) → Prop) :=
  ∀ l, masks l → ∀ i j, ¬reached (toDate pairs v) l i → ¬reached (toDate pairs v) l j → i = j

open Classical in
noncomputable def fallback (seen : Terms) : Term :=
  if h : ∃ i, ¬seen i then h.choose else none

theorem chooseOne {r seen : Terms} {m : Option Term}
    (accurate : indicates seen r m)
    (only : ∀ i j, ¬seen i → ¬seen j → i = j) :
    validName r (m.getD (fallback seen)) := by
  intro yes
  cases m with
  | some i => exact accurate.2
  | none =>
    obtain ⟨i,miss⟩ := (proper r).mp yes
    have no : ¬seen i := fun h => miss (accurate i h)
    change ¬r (fallback seen)
    unfold fallback
    split
    · next h => rw [only _ _ h.choose_spec no]; exact miss
    next h => exact (h ⟨i,no⟩).elim

theorem checkedReport {r seen : Terms} {m : Option Term}
    (accurate : indicates seen r m) (all : ∀ i, seen i) : reports r m := by
  cases m with
  | some i => exact accurate.2
  | none => exact fun i => accurate i (all i)

theorem twoOfThree : selectable v pairs masks promised ↔ atMostOneHidden pairs v masks := by
  classical
  constructor
  · rintro ⟨V,input,L,locality,rfl,possiblePlan⟩ l lost a b ha hb
    obtain ⟨what,h⟩ := (promisedIff _ _).mp possiblePlan
    have x := oneMissing (h (exceptFor (some a)) l lost)
    have y := oneMissing (h (exceptFor (some b)) l lost)
    refine x.symm.trans (Eq.trans (congrArg what ?_) y)
    refine same.mpr ⟨rfl,fun i live => stillLocal L locality _ _ i ?_⟩
    intro d known
    have na : d ≠ a := fun eq => ha ⟨i,live,eq ▸ known⟩
    have nb : d ≠ b := fun eq => hb ⟨i,live,eq ▸ known⟩
    simp [exceptFor,na,nb]
  intro atMost
  refine ⟨Option Term,localReport v,pairs.map carry,localized v,?_,(promisedIff _ _).mpr ?_⟩
  · simp [Spread.orderOf,List.map_map,Function.comp_def,carry]
  refine ⟨fun z => (collect z).getD
    (fallback (reached (toDate pairs v) (readMask z))),?_⟩
  intro r l allowed
  dsimp only
  rw [correctMask]
  exact chooseOne (got (received pairs (trueHere v r)) l) (atMost l allowed)

theorem everyTerm : selectable v pairs masks checked ↔ survives pairs v masks := by
  classical
  constructor
  · rintro ⟨V,input,L,locality,rfl,possiblePlan⟩ a l lost
    obtain ⟨what,h⟩ := (checkedIff _ _).mp possiblePlan
    by_contra invisible
    have x := unique (h (exceptFor (some a)) l lost)
    have y := unique (h (exceptFor none) l lost)
    have bad : some a = (none : Option Term) := by
      refine x.symm.trans (Eq.trans (congrArg what ?_) y)
      refine same.mpr ⟨rfl,fun i live => stillLocal L locality _ _ i ?_⟩
      intro d known
      have ne : d ≠ a := fun eq => invisible ⟨i,live,eq ▸ known⟩
      simp [exceptFor,ne]
    contradiction
  intro all
  refine ⟨Option Term,localReport v,pairs.map carry,localized v,?_,(checkedIff _ _).mpr ?_⟩
  · simp [Spread.orderOf,List.map_map,Function.comp_def,carry]
  exact ⟨collect,fun r l a => checkedReport (got (received pairs (trueHere v r)) l)
    (fun i => all i l a)⟩

/-- Attain the summary bounds without prescribing a priority
between multiple correct choices. -/
theorem attain :
    (∃ encode : Terms → Term, ∀ r, promised r (offer (encode r))) ∧
    (∃ encode : Terms → Option Term, ∀ r, checked r ((encode r).map offer)) := by
  classical
  have yes (r : Terms) : indicates (fun _ => True) r (pick (fun i => True ∧ ¬r i)) :=
    trueHere (fun _ : Unit => fun _ => True) r ()
  refine ⟨⟨fun r => (pick (fun i => True ∧ ¬r i)).getD (fallback (fun _ => True)),?_⟩,
    ⟨fun r => pick (fun i => True ∧ ¬r i),?_⟩⟩
  · exact fun r h => works (chooseOne (yes r) (by simp) h)
  exact fun r => implementIf (checkedReport (yes r) (fun _ => trivial))

end InTime.Arrivals.Remainder
