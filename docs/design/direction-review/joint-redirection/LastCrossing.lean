import NoNameToCall

/-! Give the last sender a chance to write before D's row vanishes.
The sender sees only its own objection and always writes the same
integer when opposed. The sign of its effect is computed by the
actual contact. No recipient is told the direction. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision Composite Division
open JointDecision JointDecision.Raw.Four JointDecision.Field.Four
open JointDecision.Attempts JointDecision.Hidden AtTheReceiver WhoActs

noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

/-- true indicates that the first attempt hit. -/
def which (p q : Past) (early : Bool) := if early then p else q

def baseline (way early : Bool) : ℤ :=
  if early then (if way then -1 else 0) else 1

def arriving (way : Bool) (a : ℤ) : ℤ := if way then -a else a

def changed (d : Two G) (p q : Past) (way early : Bool) (w : H → ℤ) (a : ℤ) : Values J :=
  let h := which p q early
  let x := pulse d p q h
  let y := secondPulse d p q h
  if way then
    send after (adjust (adjust (now x w) middle y) fromA a) fromA middle
  else
    send other (adjust (adjust (otherNow x w) middle y) last a) last middle

theorem signed (fr : d.Free) (ne : p ≠ q) (way early : Bool) (w : H → ℤ) (a : ℤ) :
    changed d p q way early w a middle = baseline way early + arriving way a := by
  have value :
      lastValues d p q (which p q early) way w middle = baseline way early := by
    cases early
    · exact secondTotal fr ne way w
    exact firstTotal fr ne way w
  have reverse : gain (other last) (other middle) = 1 := by decide
  rw [← value]
  cases way
  · simp [changed,arriving,lastValues,effect,adjust,spike,reverse,again.1,Ne.symm again.1];ring
  · simp [changed,arriving,lastValues,effect,adjust,spike,sameAxis,on.1,Ne.symm on.1];ring

/-- Trying to restore the other case does nothing. It is still
an attempted command, unlike an explicit abstention. -/
theorem wrong (fr : d.Free) (ne : p ≠ q) :
    keepExit d p (restoreOne d q) := by
  have absent : partner d q ∉ departed d powers p := by
    intro mem
    have same := (Finset.mem_insert.mp (Finset.mem_erase.mp mem).2).resolve_right
      (outside fr _ _)
    exact ne (Subtype.ext (distinct fr same.symm))
  have off : ¬enabled (departed d powers p) (d.mark q) (partner d q) :=
    fun e => absent e.2.1
  unfold keepExit restoreOne
  dsimp only
  rw [fixedPath _ _ _ (by simp [Attempts.trials])]
  simp [Attempts.trials,Hidden.pair,Composite.run,step,off]

def acceptable (strict : Bool) (d : Two G) (h : Past) (stop : Prop) (cmd : Option (Plan G)) :=
  match cmd with
  | none => stop
  | some a => (¬ stop ∧ restore d h a) ∨ (stop ∧ strict = false ∧ keepExit d h a)

def action (d : Two G) (p q : Past) (e : Bool) := restoreOne d (which p q e)

theorem taken (fr : d.Free) (p q : Past) (e : Bool) (strict : Bool) :
    acceptable strict d (which p q e) False (some (action d p q e)) :=
  Or.inl ⟨not_false,restores fr _⟩

theorem noChange (fr : d.Free) (ne : p ≠ q) (e a : Bool) (diff : e ≠ a) :
    keepExit d (which p q e) (action d p q a) := by
  cases e <;> cases a
  · exact (diff rfl).elim
  · exact wrong fr (Ne.symm ne)
  · exact wrong fr ne
  exact (diff rfl).elim

end
end InTime.LastCrossing
