import FirstSelection
import MaterialCut
import DisjointContext

/-!
# From partner formation to possible explanations

A schedule is the sequence of depths available for successive partners,
with early stopping. Candidate options may themselves be composite.
-/
set_option autoImplicit false
namespace ScheduleChoice

open Intrinsic.Formation DisjointAssembly DisjointContext ChoiceTests EvidenceClosure
universe v
variable {α : Type} {X : Type v} {s : X → Term α} {ns ms : List Nat}

def can (ns : List Nat) (s : X → Term α) (x : X) (c : List (Step α)) :=
  permits ns c ∧ Possible law (plug c (s x))

theorem atFixed (n m : Nat) (s : X → Term α) :
    can (List.replicate m n) s =
      MaterialCut.tests (Possible law) (Stock (Possible law) n)
        (fun c => c.length ≤ m) s := by
  funext x c
  exact propext (by unfold can MaterialCut.tests; rw [fixed,and_assoc])

/-- Each successful operation on a smaller schedule has a replacement
on the larger one preserving feasibility on *all* inputs, even when
the larger schedule does not include the smaller one as a prefix. -/
theorem replacePath (le : capacity ms ≤ capacity ns)
    {x : X} {c : List (Step α)} (hit : can ms s x c) :
    ∃ d, ∀ z, can ns s z d ↔ can ms s z c := by
  have ok := (List.nodup_append.mp ((works _ _).mp hit.2)).2.1
  obtain ⟨d,pd,eq⟩ := pack (ns := ns) ok (Nat.le_trans (bound hit.1) le)
  refine ⟨d,fun z => ?_⟩
  unfold can
  rw [and_iff_right pd,and_iff_right hit.1,works,works,eq]

theorem mono (le : capacity ms ≤ capacity ns) (H : Concern.History X) :
    Accounts (can ms s) H → Accounts (can ns s) H := by
  refine ChoiceTests.allIff.mpr ?_ H
  intro x c h _
  obtain ⟨d,all⟩ := replacePath le h
  exact ⟨d,(all x).mpr h,fun z => (all z).mp⟩

/-- A choice of at most k constituents, disjoint from the chosen
product, sharing a constituent with every feasible competitor. -/
def Strikes (s : X → Term α) (U : X → Prop) (x : X) (k : Nat) :=
  Possible law (s x) ∧
  ∃ xs : List α, xs.Nodup ∧ xs.length ≤ k ∧
    (∀ a, a ∈ xs → a ∉ leaves (s x)) ∧
    ∀ y, U y → Possible law (s y) → ∃ a, a ∈ xs ∧ a ∈ leaves (s y)

theorem worksIff {xs : List α} (ok : xs.Nodup) (t : Term α) :
    (leaves t ++ xs).Nodup ↔
      Possible law t ∧ ∀ a, a ∈ xs → a ∉ leaves t := by
  rw [possible,List.nodup_append]
  exact ⟨fun ⟨p,_,d⟩ => ⟨p,fun a m l => d a l a m rfl⟩,
    fun ⟨p,d⟩ => ⟨p,ok,fun a l _ m eq => d a (eq.symm ▸ m) l⟩⟩

theorem strikesIff {U : X → Prop} {x : X} :
    ¬ Covers (can ns s) U x ↔ Strikes s U x (capacity ns) := by
  rw [uncovered]
  constructor
  · rintro ⟨c,⟨pc,alive⟩,miss⟩
    have h := (works _ _).mp alive
    have ok := (List.nodup_append.mp h).2.1
    obtain ⟨possibleX,clear⟩ := (worksIff ok _).mp h
    refine ⟨possibleX,sides c,ok,bound pc,clear,?_⟩
    intro y uy py
    exact Classical.byContradiction fun none =>
      miss y uy ⟨pc,(works _ _).mpr ((worksIff ok _).mpr
        ⟨py,fun a m l => none ⟨a,m,l⟩⟩)⟩
  · rintro ⟨px,xs,ok,len,away,meet⟩
    obtain ⟨c,pc,rfl⟩ := pack ok len
    refine ⟨c,⟨pc,(works _ _).mpr ((worksIff ok _).mpr ⟨px,away⟩)⟩,?_⟩
    rintro y uy ⟨_,alive⟩
    obtain ⟨py,d⟩ := (worksIff ok _).mp ((works _ _).mp alive)
    obtain ⟨a,m,l⟩ := meet y uy py
    exact d a m l

theorem replay {U : X → Prop} {y x : X} (hy : U y) :
    Accounts (can ns s) (two U hy x) ↔ Strikes s U x (capacity ns) :=
  (twoIff hy x).trans strikesIff

/-- Eliminate goals and operations from an arbitrary history.
The separating set may differ by denial, the list by outside pick. -/
theorem accountsIff {H : Concern.History X} :
    Accounts (can ns s) H ↔
      ∀ y x, no H y x → ∃ U, U y ∧ ¬ U x ∧ Down H U ∧
        ∀ a, Used H a → ¬ U a → Strikes s U a (capacity ns) := by
  rw [signsIff,fitsIff (direct _)]
  constructor
  · intro all y x n
    obtain ⟨U,m,out,d,b⟩ := (downIff n).mp (all y x n)
    exact ⟨U,m,out,d,fun a p na => strikesIff.mp (b a p na)⟩
  · intro all y x n
    obtain ⟨U,m,out,d,b⟩ := all y x n
    exact (downIff n).mpr ⟨U,m,out,d,fun a p na => strikesIff.mpr (b a p na)⟩

/-- The variable-depth protocol of the onset theorem, on its
original inputs. Equality includes all contexts, successful or not. -/
theorem atGrowing {b m d : Nat} (eq : b + m = d + 1) :
    can (stages b m) (id : Term α → Term α) =
      FirstSelection.available (Possible law) b d := by
  funext x c
  apply propext
  unfold can FirstSelection.available
  rw [growing,and_assoc,← eq,Nat.add_le_add_iff_left]
  rfl

#print axioms atFixed
#print axioms replacePath
#print axioms mono
#print axioms worksIff
#print axioms strikesIff
#print axioms replay
#print axioms accountsIff
#print axioms atGrowing

end ScheduleChoice
