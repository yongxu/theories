import FiniteComparisons

/-! The general criterion is already forced by finite, connected trees.
The two raw port names can recur, with no shared comparison node. -/
set_option autoImplicit false
namespace JointDecision.Field.Currents.FiniteTest
open Intrinsic.Formation

def small (U : ℤ → Prop) :=
  ∀ (M : Type) (D : Diagram (NamedPorts Port Bool) M),
    Covered (fun _ : M => True) → D.Rooted → WellFounded D.Earlier → D.NoSharing →
      (MayFeed rule (recombine (supply U)) D ↔ MayFeed rule (supply U) D)

theorem ports : FinitePorts (NamedPorts Port Bool) := by
  rintro (i|r)
  · exact ⟨[],fun i => nomatch i⟩
  · change ∃ l : List Bool, ∀ i : Bool, i ∈ l
    exact ⟨[true,false],by decide⟩

variable {U : ℤ → Prop}

theorem oneSize (ok : ∃ x, U x) (h : small U) (n : ℕ) (i : Bool) :
    ∃ f c, supply U f ∧ 0 < c ∧ f i - f (!i) = c * n := by
  obtain ⟨M,D,root,wf,tree,values⟩ := tree_diagram (untilTie i n)
  have can (f : Bool → ℤ) : D.Feasible (pins rule f) ↔ Possible (pins rule f) (untilTie i n) := by
    rw [D.feasible_iff_exists_output]
    exact exists_congr (values _ _)
  obtain ⟨f,a⟩ := works n i
  obtain ⟨g,real,ran⟩ := (h M D (D.covered_of_rooted ports root wf) root wf tree).mp
    ⟨f,apart ok _,(can f).mpr a⟩
  obtain ⟨c,pos,e⟩ := needs ((can g).mp ran)
  exact ⟨g,c,real,pos,e⟩

theorem requireMultiples (ok : ∃ x, U x) (h : small U) : multiples U := by
  intro d
  rcases le_total 0 d with a|a
  · obtain ⟨f,c,real,pos,e⟩ := oneSize ok h d.toNat true
    have eq : net f = c*d := by rwa [Int.toNat_of_nonneg a] at e
    exact ⟨c,pos,eq ▸ (source ..).mp real⟩
  · obtain ⟨f,c,real,pos,e⟩ := oneSize ok h (-d).toNat false
    change f false - f true = _ at e
    rw [Int.toNat_of_nonneg (by omega),mul_neg] at e
    have eq : net f = c*d := by unfold net;omega
    exact ⟨c,pos,eq ▸ (source ..).mp real⟩

theorem finiteIff (ok : ∃ x, U x) : small U ↔ Safe U :=
  ⟨fun h => (allComparisons ok).mpr (requireMultiples ok h),fun safe M D _ _ wf _ => safe M D wf⟩

theorem finiteCounts (ok : ∃ x, U x) :
    (∀ (M : Type) (D : Diagram (NamedPorts Port Bool) M),
      Covered (fun _ : M => True) → D.Rooted → WellFounded D.Earlier → D.NoSharing →
      (MayFeed react (recombine (packets (supply U))) D ↔
        MayFeed react (packets (supply U)) D)) ↔ multiples U := by
  simp only [margins,sameDiagram]
  exact (finiteIff ok).trans (allComparisons ok)

end JointDecision.Field.Currents.FiniteTest
