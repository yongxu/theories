import UnificationFrontiers.MetabolicHistoricityAndRenewal
import EndogenousOrderEscape.OpenMirrorGovernanceMechanics

/-!
Two checks on the unmodified archived transitions. The second varies fields
of a state; it does not claim there is an event that changes those fields.
-/

namespace Recovery
section
open UnificationFrontiers.MetabolicHistoricityAndRenewal

/-- Each retirement from an admitted state is repeatable immediately,
    including at the very state where the shell has already disappeared. -/
theorem retirement_repeats {s t : dc2_LineageShellState}
    (h : dc2_gracefulRetireProc.step s () t) :
    t.shellAlive = false ∧
    ∃ u, dc2_gracefulRetireProc.step t () u ∧ u.shellAlive = false ∧
      u.newLineages = t.newLineages + 1 ∧ u.macroSheng = t.macroSheng + 1 ∧
      u.shellAge = t.shellAge ∧ u.reserve = t.reserve := by
  obtain ⟨age, budget, rfl⟩ := h
  exact ⟨rfl, _, ⟨age, budget, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The canonical example has a run with arbitrarily large counters after
    only one change from a live to an absent shell. -/
theorem retirement_history :
    ∃ r : Nat → dc2_LineageShellState, r 0 = dc2_canonicalSenescentState ∧
      (∀ n, dc2_gracefulRetireProc.step (r n) () (r (n+1))) ∧
      (∀ n, (r (n+1)).shellAlive = false ∧ (r (n+1)).newLineages = n+1 ∧
        (r (n+1)).macroSheng = n+1 ∧ (r (n+1)).reserve = 10) := by
  let r : Nat → dc2_LineageShellState
    | 0 => dc2_canonicalSenescentState
    | n+1 => { dc2_canonicalSenescentState with
        shellAlive := false, shellLocked := false, newLineages := n+1, macroSheng := n+1 }
  refine ⟨r, rfl, ?_, fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  intro n
  cases n <;> exact ⟨Nat.le_refl 5, dc2_canonicalSenescentState_within, rfl⟩
end

section
open EndogenousOrderEscape.OpenMirrorGovernanceMechanics
open EndogenousOrderEscape.EmergentVetoGenesis

/-- Holding aim and other fields fixed, neither displayed map distinguishes
    the remembered content or its flag, even with the new aim in use. -/
theorem memory_comparison (c : ForkChildState) (flag : Bool) (old : Nat)
    (p : LineageParams) (shift t : Nat) :
    let other := {c with memoryPreserved := flag, knownObsoleteAim := old}
    forkChildBareState c = forkChildBareState other ∧
    lineageBareState p shift (fun _ => c.aim) t =
      lineageBareState p shift (fun _ => other.aim) t :=
  ⟨rfl, rfl⟩

/-- Supplying the target at each step is a different input from holding the
    child's new aim fixed throughout the pre-shift regime. -/
theorem premature_new_aim (p : LineageParams) :
    lineageReserve p 1 (regimeTarget p 1) 1 = p.initRes ∧
    lineageReserve p 1 (fun _ => (forkWithoutAmnesia p).aim) 1 = p.initRes - p.mismatchDrain := by
  refine ⟨omg_lineageReserve_constant_match p 1 _ (fun _ => rfl) 1, ?_⟩
  have diff := (fork_without_amnesia_preserves_memory_and_severs_coercion p 1).1.2.2.2
  change p.shiftedAim ≠ p.oldAim at diff
  have no : Nat.beq p.shiftedAim p.oldAim = false := by
    cases eq : Nat.beq p.shiftedAim p.oldAim with
    | false => rfl
    | true => exact False.elim (diff (Nat.eq_of_beq_eq_true eq))
  change cond (Nat.beq p.shiftedAim p.oldAim) p.initRes (p.initRes - p.mismatchDrain) = _
  rw [no]
  rfl

/-- The original one-state comparison with the coerced parent also holds
    for the forgetful child which later fails along the obsolete course. -/
theorem forgetful_child_also_preferred (p : LineageParams) :
    let parent := forkChildBareState (coercedParentState p)
    let child := forkChildBareState (amnesiacFork p)
    InducedDynOrder parent child ∧ VetoGuardedOrder bareViable paretoAbove parent child := by
  intro parent child
  have hp : ¬ bareViable parent :=
    fun h => Nat.lt_irrefl p.floor (Nat.lt_of_le_of_lt h p.coercion_breaches)
  have hc : bareViable child := p.viable_init
  have ord : InducedDynOrder parent child :=
    Or.inl ⟨(survWeight_zero_iff_not_viable parent).mpr hp, (survWeight_pos_iff_viable child).mpr hc⟩
  exact ⟨ord, (induced_dyn_order_iff_veto_guarded _ _).mp ord⟩
end
end Recovery

#print axioms Recovery.retirement_repeats
#print axioms Recovery.retirement_history
#print axioms Recovery.memory_comparison
#print axioms Recovery.premature_new_aim
#print axioms Recovery.forgetful_child_also_preferred
