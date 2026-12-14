import Feedback

/-!
The outcome relation is supplied by actual successful contact trees.
Compare the SAME two records under common tests and under goals
which admit a family of tests. No inference about why those two
statements of preference would actually be made is required.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden CommonTest ChoiceTests EvidenceClosure
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {P : Finset Nat}
  {k : Nat} {U : P → Prop} {a y : P}

theorem realizable (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a) :
    (∃ tree, ∀ h, reacts d P k h tree ↔ U h) ↔ SmallCover.Small k U := by
  constructor
  · rintro ⟨tree,hit⟩
    exact SmallCover.restrictTo (adapt fr missing k tree) fun h => (hit h).mpr
  · intro short
    obtain ⟨L,le,ok⟩ := (exactly fr missing U k).mpr short
    refine ⟨fixed L,fun h => ?_⟩
    rw [reacts,fixedPath _ _ _ le,ok]

theorem oneTest (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (pa : U a) (ny : ¬U y) :
    Raw (reacts d P k) (pattern U pa ny) ↔ SmallCover.Small k U :=
  (patternIff pa ny).trans (realizable fr missing)

/-- Any subset of the histories is covered by a union of one-attempt
tests. A single such test does not thereby serve all its members. -/
theorem byCase (fr : d.Free) (pos : 1 ≤ k) (U : P → Prop) :
    ∃ g, ∀ h, Hits (reacts d P k) h g ↔ U h := by
  let g := fun tree => ∀ h, reacts d P k h tree → U h
  refine ⟨g,fun h => ⟨?_,?_⟩⟩
  · rintro ⟨t,m,v⟩
    exact v h m
  · intro want
    let L := trials d [h]
    have len : L.length ≤ k := pos
    have eq (j : P) : reacts d P k j (fixed L) ↔ j = h := by
      rw [reacts,fixedPath _ _ _ len]
      exact (selected fr (List.nodup_singleton h) j).trans List.mem_singleton
    exact ⟨_,(eq h).mpr rfl,fun j hit => (eq j).mp hit ▸ want⟩

theorem twoRecords (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (pos : 1 ≤ k) (pa : U a) (ny : ¬U y) :
    Accounts (reacts d P k) (pattern U pa ny) ∧
    (Raw (reacts d P k) (pattern U pa ny) ↔ SmallCover.Small k U) :=
  ⟨(patternIff (W := Hits (reacts d P k)) pa ny).mpr (byCase fr pos U),oneTest fr missing pa ny⟩

/-- When can every such goal in every choice history be replaced by
raw tests without changing whether the whole history can be explained? -/
theorem allRecords (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (pos : 1 ≤ k) :
    (∀ H, Accounts (reacts d P k) H → Raw (reacts d P k) H) ↔
    (∀ V : P → Prop, (∃ a, V a) → (∃ b, ¬ V b) → SmallCover.Small k V) := by
  constructor
  · rintro replace V ⟨x,vx⟩ ⟨b,nb⟩
    obtain ⟨account,how⟩ := twoRecords fr missing pos vx nb
    exact how.mp (replace _ account)
  · rw [unionIff]
    intro short g yes no
    exact (realizable fr missing).mpr (short _ yes no)

end JointDecision.Attempts
