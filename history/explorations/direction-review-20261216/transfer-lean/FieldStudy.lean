import FieldLimit
import AdaptiveTest

/-!
# Sharp cost of adaptive one-bit testing in one generated field

An unknown south boundary is fixed. At row j a controller can supply
one west value and learn whether two successive crossings restored
the input of the first crossing. No interior edge label is disclosed.
The result concerns universal return for this fixed pair of columns.
-/

namespace FieldStudy

open FieldReturn FieldLimit AdaptiveTest

universe u
variable {G : Type u} [Group G] [DecidableEq G] (i : Nat)

def bit (s : Nat → G) (x : G) :=
  let w := grid s (fun _ => x)
  decide (w.v (i+2) 0 = w.v i 0)

/-- The previous rows have no hidden effect on this query under
equal ranks. This is derived from the field, not assumed by the learner. -/
theorem answer (s w : Nat → G) (j : Nat) :
    bit i s (w j) = true ↔ returns s i w j := by
  have same (k : Nat) : (grid s (fun _ => w j)).v k 0 = (grid s w).v k j := by
    induction k with
    | zero => rfl
    | succ k ih => rw [crossing,crossing,ih]
  unfold bit returns
  dsimp only
  rw [decide_eq_true_eq,same,same]

def chosen (s : Nat → G) (ask : List Bool → G) (j : Nat) :=
  ask (history (bit i) ask s j)

/-- The complete adaptive experiment is realized in one field.
Only the past bits enter the choice at the next row. -/
theorem actual (s : Nat → G) (ask : List Bool → G) (j : Nat) :
    let w := chosen i s ask
    let v := (grid s w).v
    history (bit i) ask s (j+1) =
      decide (v (i+2) j = v i j) :: history (bit i) ask s j := by
  let w := chosen i s ask
  refine congrArg (fun b => b :: history (bit i) ask s j) ?_
  change bit i s (w j) = decide ((grid s w).v (i+2) j = (grid s w).v i j)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact answer i s w j

theorem enough (w : Nat → G) (n : Nat) :
    Covers (bit i) (fun s => Universal s i) w n ↔ Separates w n := by
  apply Iff.trans _ (testIff i w n)
  exact ⟨fun h s ok => h s (fun j lt => (answer i s w j).mpr (ok j lt)),
    fun h s ok => h s (fun j lt => (answer i s w j).mp (ok j lt))⟩

theorem learnsIff (ask : List Bool → G) (n : Nat) :
    Decides (bit i) (fun s => Universal s i) ask n ↔ Separates (path ask) n := by
  have base : Universal (fun _ => (1 : G)) i := by
    apply (universalIff _ _).mpr
    intro a
    simp only [netOp,one_mul]
    exact Commute.one_left _
  have honest (s : Nat → G) (ok : Universal s i) (x : G) : bit i s x = true :=
    (answer i s (fun _ => x) 0).mpr (ok _ _)
  exact (decidesIff (bit i) (fun s => Universal s i) ask ⟨_,base⟩ honest n).trans (enough i _ n)

theorem budgetIff (n : Nat) :
    (∃ ask : List Bool → G, Decides (bit i) (fun s => Universal s i) ask n) ↔
      ∃ w : Nat → G, Separates w n := by
  constructor
  · rintro ⟨ask,ok⟩
    exact ⟨_,(learnsIff i ask n).mp ok⟩
  · rintro ⟨w,tests⟩
    refine ⟨fixed w,(learnsIff i _ n).mpr ?_⟩
    exact fun d passes => tests d fun j lt => (scheduled w j) ▸ passes j lt

#print axioms answer
#print axioms actual
#print axioms enough
#print axioms learnsIff
#print axioms budgetIff

end FieldStudy
