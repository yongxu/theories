import StableSyntax
import DirectWitness

/-!
# Pointwise detection need not yield a finitely expressible stable end

A total deterministic countdown with one action. Each natural number
has a direct test. The extra state stays fixed, and each finite test
eventually gives the same answer on the numbers as at the extra state.
Every number will reach zero. Stability therefore reverses what a
pointwise comparison of the two observed outcomes would suggest.
-/
set_option autoImplicit false
namespace Countdown

open StableSyntax RequiredQuestion Dao.Core.Unfolding

abbrev State := Option Nat

def tick : State → State
  | none => none
  | some n => some n.pred

def world : Process State Unit := ⟨fun s _ t => t = tick s⟩
def question (k : Nat) (s : State) := s = some k
abbrev F := DirectWitness.tests world question

theorem stepIff (k : Unit) (p : State → Prop) (s : State) :
    F.pre k p s ↔ p (tick s) :=
  ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem supported : F.Supported := by
  intro k s
  refine ⟨[tick s],?_⟩
  intro p q h
  rw [stepIff,stepIff]
  exact h _ (.head _)

theorem separated {s t : State} (h : F.FinSame s t) : s = t := by
  cases s with
  | some k => exact ((h _ (.atom k)).mp rfl).symm
  | none =>
    cases t with
    | some k => exact (h _ (.atom k)).mpr rfl
    | none => rfl

theorem tail {p : State → Prop} (v : F.Finitary p) :
    ∃ b : Nat, ∀ n, b ≤ n → (p (some n) ↔ p none) := by
  induction v with
  | top => exact ⟨0,fun _ _ => Iff.rfl⟩
  | atom k =>
    refine ⟨k+1,?_⟩
    intro n hn
    change (some n = some k) ↔ (none = some k)
    exact ⟨fun eq => (Nat.ne_of_lt hn (Option.some.inj eq).symm).elim,fun h => nomatch h⟩
  | neg _ ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨b,fun n m => not_congr (h n m)⟩
  | conj _ _ left right =>
    obtain ⟨b,h⟩ := left
    obtain ⟨c,g⟩ := right
    exact ⟨max b c,fun n m => and_congr (h n (Nat.le_trans (Nat.le_max_left ..) m))
      (g n (Nat.le_trans (Nat.le_max_right ..) m))⟩
  | pre k _ ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+1,?_⟩
    intro n m
    rw [stepIff,stepIff]
    exact h n.pred (Nat.le_pred_of_lt m)

theorem toZero (n : Nat) : Reach world (some n) (some 0) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih => exact (Reach.ofStep (P := world) (a := ()) (s := some (n+1)) (t := some n) rfl).trans ih

theorem forced {p : State → Prop} (v : Short world F p) : p none → p (some 0) := by
  obtain ⟨n,h⟩ := tail v.2
  exact fun yes => v.1.reach (toZero n) ((h n (Nat.le_refl n)).mpr yes)

theorem singleton : End world F (fun s => s = none) := by
  refine ⟨?_,(F.generated_iff _).mpr ?_⟩
  · intro s k t e h
    exact (show t = tick s from e).trans (congrArg tick h)
  · intro s t same
    have eq := separated (F.finSame_of_same same)
    rw [eq]

/-- The two options each yield a single absorbing outcome. -/
theorem gap :
    Record (End world F) (pair none (some 0)) ∧
      ¬ Record (Short world F) (pair none (some 0)) := by
  rw [pairIff,pairIff]
  exact ⟨⟨_,singleton,rfl,by decide⟩,fun ⟨_,v,y,n⟩ => n (forced v y)⟩

theorem reverse : Record (Short world F) (pair (some 0) none) := by
  rw [pairIff]
  refine ⟨question 0,⟨?_,.atom 0⟩,rfl,by simp [question]⟩
  intro s k t e h
  exact (show t = tick s from e).trans (congrArg tick h)

/- Stop the countdown, keeping every direct question. There is then
no obstruction on pairs of points. The *same* singleton end exhibits
two independent remaining obstructions: infinitely many outcomes of
one option, or infinitely many comparisons of singleton options. -/
def frozen : Process State Empty := ⟨fun _ a => nomatch a⟩
abbrev Q := DirectWitness.tests frozen question

theorem frozenShort (p : State → Prop) (v : Q.Finitary p) : Short frozen Q p :=
  ⟨(fun _ k => nomatch k),v⟩

theorem finitary (p : State → Prop) (v : Short frozen Q p) : F.Finitary p := by
  have h := v.2
  clear v
  induction h with
  | top => exact .top
  | atom k => exact .atom k
  | neg _ ih => exact .neg ih
  | conj _ _ i j => exact .conj i j
  | pre a => exact nomatch a

theorem frozenSeparates : Separates frozen Q := by
  intro s t no
  have ne : s ≠ t := fun eq => no (eq ▸ Reach.refl _ _)
  cases s with
  | some k => exact ⟨_,frozenShort _ (.atom k),rfl,fun eq => ne eq.symm⟩
  | none =>
    cases t with
    | none => exact (ne rfl).elim
    | some k => exact ⟨_,frozenShort _ (.neg (.atom k)),(fun h => nomatch (show (none : State) = some k from h)),fun h => h rfl⟩

theorem frozenEnd : End frozen Q (fun s => s = none) := by
  refine ⟨(fun _ k => nomatch k),(Q.generated_iff _).mpr ?_⟩
  intro s t same
  constructor
  · intro e
    subst s
    cases t with
    | none => rfl
    | some k => exact (same _ (.atom k)).mpr rfl |>.symm
  · intro e
    subst t
    cases s with
    | none => rfl
    | some k => exact (same _ (.atom k)).mp rfl |>.symm

def menu (b : Bool) (s : State) := if b then s = none else s ≠ none

theorem manyOutcomes :
    Record (End frozen Q) menu ∧ ¬ Record (Short frozen Q) menu := by
  rw [recordIff,recordIff]
  refine ⟨⟨_,frozenEnd,⟨none,rfl,rfl⟩,fun ⟨_,ne,e⟩ => ne e⟩,?_⟩
  rintro ⟨p,v,⟨s,e,h⟩,no⟩
  obtain ⟨b,all⟩ := tail (finitary p v)
  exact no ⟨some b,by simp [menu],(all b (Nat.le_refl b)).mpr ((show s = none from e) ▸ h)⟩

open EvidenceClosure FiniteEvidence

def one (s t : State) := t = s
def edges (x y : State) := x = some 0 ∧ y ≠ none
def denial (x y : State) := x = some 0 ∧ y = none

theorem manyComparisons :
    EveryFragment (Short frozen Q) (Hits one) edges denial ∧
      ¬ Fits (Short frozen Q) (Hits one) edges denial := by
  constructor
  · apply (fragmentsIff frozen Q frozenSeparates (W := one)
      (fun x => ⟨[x],fun _ e => List.mem_singleton.mpr e⟩) _ _).mpr
    apply GoalLanguage.witnesses.mpr
    rintro x y ⟨rfl,rfl⟩
    refine ⟨_,⟨frozenEnd,?_⟩,⟨none,rfl,rfl⟩,?_⟩
    · rintro a b ⟨_,ne⟩ ⟨s,h,e⟩
      exact (ne ((show s = b from h).symm.trans e)).elim
    · rintro ⟨s,h,e⟩
      exact nomatch ((show s = some 0 from h).symm.trans e)
  · intro fit
    obtain ⟨p,⟨v,pos⟩,⟨s,e,h⟩,no⟩ := GoalLanguage.witnesses.mp fit (some 0) none ⟨rfl,rfl⟩
    obtain ⟨b,all⟩ := tail (finitary p v)
    exact no (pos _ (some b) ⟨rfl,by simp⟩
      ⟨_,rfl,(all b (Nat.le_refl b)).mpr ((show s = none from e) ▸ h)⟩)

#print axioms stepIff
#print axioms supported
#print axioms separated
#print axioms tail
#print axioms toZero
#print axioms forced
#print axioms singleton
#print axioms gap
#print axioms reverse
#print axioms frozenShort
#print axioms finitary
#print axioms frozenSeparates
#print axioms frozenEnd
#print axioms manyOutcomes
#print axioms manyComparisons

end Countdown
