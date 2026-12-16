import PhysicalTable
import StableSyntax

/-!
# Executable regressions and link to finite-syntax goals
-/
set_option autoImplicit false
namespace CheckEnds

open ComparisonTable PhysicalTable DisclosedEnds StableSyntax
open Dao.Core.Unfolding EvidenceClosure FiniteEvidence

universe u v w i j

/-- At a full finite presentation with reading equal to the answer state,
the program also decides existence of an explanation by finitary ends. -/
theorem finiteQuestions {S : Type u} {A : Type v} {X : Type w} {C : Type i} {I : Type j} [DecidableEq S] [DecidableEq X]
    (P : Process S A) (F : Intrinsic.Inquiry S C I) [DecidableEq (Quotient F.setoid)]
    (es : List (S × S)) (states : List S) (seed : X → List S) (pos neg : List (X × X))
    (edges : Exact P es) (all : ∀ s, s ∈ states) :
    complaint es F.state states seed pos neg = none ↔
      Fits (Short P F) (Hits (outcome P seed)) (Listed pos) (Listed neg) := by
  have eq : Stable P F.state = RequiredQuestion.End P F :=
    funext fun p => propext (RequiredQuestion.stableIff P F p)
  rw [complaintIff P es F.state states seed pos neg edges all,eq,finiteState P F states all]

def pieces : Nat → List Nat
  | 0 => [0]
  | 1 => [1]
  | 2 => [0,1]
  | n => [n]

-- The covered option 2 does not occur in the positive record.
#guard conflict pieces [(0,1)] [(0,2)] == some (0,2)
#guard conflict pieces [] [(0,2)] == none
#guard conflict pieces [(2,3),(0,1)] [(3,0),(0,3)] == some (0,3)
#guard conflict pieces [(2,3),(0,1),(1,0),(0,1)] [(0,3)] == some (0,3)
#guard conflict pieces [(2,3)] [] == none
#guard conflict (fun _ : Nat => ([] : List Nat)) [] [(3,1)] == some (3,1)

abbrev Node := Fin 4
def physical : List (Node × Node) := [(0,1),(2,3)]
def states : List Node := [0,1,2,3]
def seed (x : Node) := [x]

def world : Process Node Unit :=
  ⟨fun s _ t => (s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 3)⟩

theorem exhaustive : ∀ s, s ∈ states := by decide

theorem edgesExact : Exact world physical := by
  intro a b
  simp [physical,stepRel,world]

theorem compatible : Fits (Stable world id) (Hits (outcome world seed))
    (Listed [(0,2)]) (Listed [(2,0)]) :=
  (complaintIff world physical id states seed _ _ edgesExact exhaustive).mp (by decide)

theorem collapsed : ¬ Fits (Stable world (fun _ => (0 : Nat))) (Hits (outcome world seed))
    (Listed [(0,2)]) (Listed [(2,0)]) :=
  (contradicted world physical (fun _ => (0 : Nat)) states seed [(0,2)] [(2,0)]
    edgesExact exhaustive (e := (2,0)) (by decide)).2

#guard complaint physical id states seed [(0,2)] [(2,0)] == none
#guard states.map (answer physical id states seed [(0,2)] 2) == [true,true,false,false]
#guard complaint physical (fun _ => 0) states seed [(0,2)] [(2,0)] == some (2,0)
#guard complaint ((2,1) :: physical) id states seed [(0,2)] [(2,0)] == some (2,0)

-- An equal reading never supplies a forward physical path.
#guard !(flood physical [2]).contains 1
#guard (table physical (fun _ => 0) states seed 2).contains 1

#print axioms finiteQuestions
#print axioms exhaustive
#print axioms edgesExact
#print axioms compatible
#print axioms collapsed

end CheckEnds
