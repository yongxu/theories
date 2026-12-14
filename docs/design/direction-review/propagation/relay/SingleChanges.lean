import CausalDepth

/-! A change can be traced to one coordinate exactly when every fibre
of every partial reading is connected by admissible single edits. -/
namespace Relay
universe u v w z
variable {W : Type u} {I : Type v} {O : Type w} {A : Type z}

structure Survey (W : Type u) (I : Type v) (O : Type w) where
  read : W → I → O

namespace Survey
variable (S : Survey W I O)

def Edit (i : I) (x y : W) : Prop :=
  S.read x i ≠ S.read y i ∧ ∀ j, j ≠ i → S.read x j = S.read y j

def Pivot (f : W → A) (i : I) : Prop :=
  ∃ x y, S.Edit i x y ∧ f x ≠ f y

inductive Moves (S : Survey W I O) (allowed : I → Prop) : W → W → Prop
  | stay (x) : Moves S allowed x x
  | next {x y z i} : Moves S allowed x y → allowed i → S.Edit i y z → Moves S allowed x z

def Connected := ∀ x y, S.Moves (fun i => S.read x i ≠ S.read y i) x y

variable {S} {x y z' : W} {a : I → Prop} {i : I}

theorem Edit.flip (h : S.Edit i x y) : S.Edit i y x :=
  ⟨Ne.symm h.1,fun j n => (h.2 j n).symm⟩

theorem Moves.trans (h : S.Moves a x y) (p : S.Moves a y z') : S.Moves a x z' := by
  induction p with
  | stay => exact h
  | next _ b c ih => exact .next ih b c

theorem Moves.flip (h : S.Moves a x y) : S.Moves a y x := by
  induction h with
  | stay => exact .stay _
  | next _ b c ih => exact (Moves.next (.stay _) b c.flip).trans ih

theorem Moves.trace (h : S.Moves a x y) {f : W → A} (p : f x ≠ f y) :
    ∃ j, a j ∧ S.Pivot f j := by
  induction h with
  | stay => exact (p rfl).elim
  | @next y z i _ b c ih =>
    by_cases e : f y = f z
    · exact ih (fun q => p (q.trans e))
    · exact ⟨i,b,y,z,c,e⟩

theorem Connected.trace (h : S.Connected) {f : W → A} (p : f x ≠ f y) :
    ∃ j, S.read x j ≠ S.read y j ∧ S.Pivot f j := (h x y).trace p

/-- If the single-edit path is missing, a Boolean test of reachability
is a separating observation with no pivot in any changed coordinate. -/
theorem connected_iff (S : Survey W I O) : S.Connected ↔
    ∀ (f : W → Bool) x y, f x ≠ f y →
      ∃ j, S.read x j ≠ S.read y j ∧ S.Pivot f j := by
  constructor
  · exact fun h _ _ _ => h.trace
  · intro trace x y
    classical
    apply Classical.byContradiction
    intro bad
    let D := fun i => S.read x i ≠ S.read y i
    let f := fun z => decide (S.Moves D x z)
    have zero : S.Moves D x x := .stay _
    have off : ¬ S.Moves D x y := bad
    have diff : f x ≠ f y := by simp [f,zero,off]
    obtain ⟨j,b,u,v,e,n⟩ := trace f x y diff
    have same : S.Moves D x u ↔ S.Moves D x v :=
      ⟨fun h => .next h b e,fun h => .next h b e.flip⟩
    exact n (by simp [f,same])

end Survey
end Relay
