import AfterObjections
import LocalExecution

/-! Same evidence and consequences, changing only who can execute. -/
set_option autoImplicit false
namespace InTime.WhoActs
open InTime.Missing Division JointDecision.Attempts Composite
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {i j : I}
  {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h : Past}

theorem afterReturn (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 10 ≤ gain (s i) (s j)) (v : Values I) (L : Division.Plan I)
    (inside : internalTo i j L) (both : (i,j) ∈ L ∧ (j,i) ∈ L)
    {a b : JointDecision.Attempts.Plan G}
    (targets : (v i + v j = -1 ∧ restore d h a) ∨ (v i + v j = 1 ∧ restore d h b)) :
    let see := reports s v i j L
    let good := mandate d h
    Allowed s L ∧ possible see oneLeft good ∧ ¬ independent see oneLeft good ∧
      (∀ allowed, independent see allowed good ↔ selection allowed) := by
  intro see good
  have forced : ∃ q, ¬ good q none := ⟨(false,false),by simp [good,mandate]⟩
  have full : oneLeft (fun _ => False) := .inl id
  have single : ∀ r, oneLeft (fun j => j = r) := by intro r; cases r <;> simp [oneLeft]
  exact ⟨(along ne opp ((by decide : (4 : ℤ) ≤ 10).trans big) v L inside).1,
    (roundTripIff ne opp big v L inside targets).mpr both,
    fun run => noBackup full single (Missing.necessary forced run),
    fun _ => independentIff forced ⟨fun _ => actFrom (gain (s i) (s j)) a b,
      fromEither ne opp big v L inside both targets⟩⟩

end InTime.WhoActs
