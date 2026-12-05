import ComplexityBarriers.TimeHierarchyAndBGS
import ComplexityBarriers.PolymorphismAndReductions
import ComplexityBarriers.ProofComplexityPHP
import ComplexityBarriers.ProjectionVsComputation
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

namespace ComplexityBarriers

open ProjectionAudit Becoming.Kernel.Modal Becoming.FinitePrefixFirewall

/-- The readout itself must be polynomial in the length of its observed bit string. -/
def PolyReadout (O : Oracle) (obs : BitString → BitString) (L : Language) : Prop :=
  ∃ D, InP O D ∧ ∀ x, D (obs x) = L x

theorem full_input_readout_iff (O : Oracle) (L : Language) :
    PolyReadout O id L ↔ InP O L :=
  ⟨fun ⟨_, inside, reads⟩ => (funext reads) ▸ inside, fun inside => ⟨L, inside, fun _ => rfl⟩⟩

/-- The identity observation admits an exact predicate even when every polynomial
readout fails. Both statements concern the same language and the same oracle. -/
theorem full_input_outside_P {O : Oracle} {L : Language} (outside : ¬ InP O L) :
    VerbalInvariant id (fun x => L x = true) ∧ ¬ PolyReadout O id L :=
  ⟨(injective_encoding_verbal_invariant id (fun eq => eq) _).1,
   fun reads => outside ((full_input_readout_iff O L).1 reads)⟩

theorem diagonal_full_input_outside_P :
    InEXP emptyOracle diagonalLanguage ∧
    VerbalInvariant id (fun x => diagonalLanguage x = true) ∧
    ¬ PolyReadout emptyOracle id diagonalLanguage :=
  ⟨diagonalLanguage_inEXP, full_input_outside_P diagonalLanguage_not_inP⟩

theorem bgs_full_input_outside_oracle_P :
    ∃ O L, InNP O L ∧ VerbalInvariant id (fun x => L x = true) ∧ ¬ PolyReadout O id L := by
  obtain ⟨O, L, inside, outside⟩ := bgs_oracle_separation
  exact ⟨O, L, inside, full_input_outside_P outside⟩

/-- The one-clause formulas “x implies false” and “true implies false” split
the clause-count fiber. The full-input Horn solver decides this same predicate. -/
theorem horn_clause_count_misses_solver (n : Nat) :
    Situational List.length (@HornSat (n+1)) ∧
    ∀ cs : List (HornClause (n+1)), (hornSolve cs = true ↔ HornSat cs) ∧
      (HornPropagation.run cs (n+2) ∅).2 ≤ (n+1) * cs.length + cs.length := by
  refine ⟨?_, fun cs => ⟨hornSolve_iff_sat cs, hornSolve_clause_inspections cs⟩⟩
  let yes : HornClause (n+1) := ⟨[0], none⟩
  let no : HornClause (n+1) := ⟨[], none⟩
  refine ⟨[yes], [no], rfl, ⟨fun _ => false, ?_⟩, ?_⟩
  · intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact fun body => Bool.noConfusion (body 0 (by simp [yes]))
  · rintro ⟨v, holds⟩
    exact Bool.noConfusion (holds no (by simp) (by simp [no]))

/-- Full clauses decide membership in the PHP axiom set exactly. The same set
has Resolution refutations, each with exponentially many lines. -/
theorem php_full_input_resolution_lower_bound (n : ℕ) (hn : 6 ≤ n) :
    (VerbalInvariant id (phpCNF n) ∧ ¬ Situational id (phpCNF n)) ∧
    (∃ lines, ResRefutation (phpCNF n) lines) ∧
    ∀ lines, ResRefutation (phpCNF n) lines → ((27 : ℝ)/26)^(n/2) ≤ (lines.length : ℝ) :=
  ⟨injective_encoding_verbal_invariant id (fun h => h) (phpCNF n),
   php_resolution_refutation_exists n, php_resolution_exponential_lower_bound n hn⟩

/-- For each polynomial budget the very same fully observed PHP instance
admits refutations and exceeds the budget on every one of them. -/
theorem php_full_input_resolution_superpolynomial (k c : ℕ) :
    ∃ n : ℕ, 6 ≤ n ∧ (VerbalInvariant id (phpCNF n) ∧ ¬ Situational id (phpCNF n)) ∧
      (∃ lines, ResRefutation (phpCNF n) lines) ∧
      ∀ lines, ResRefutation (phpCNF n) lines → ¬ lines.length ≤ c*(n+1)^k := by
  obtain ⟨n, hn, bound⟩ := php_resolution_superpolynomial k c
  obtain ⟨seen, existsProof, _⟩ := php_full_input_resolution_lower_bound n hn
  exact ⟨n, hn, seen, existsProof, bound⟩

/-- Any observed profile has an extension with an exponential tail. Consequently
a sound positive certificate based on bounded-length costs fires on no profile. -/
theorem finite_cost_prefix_cannot_certify_polyBound (T : Nat) (f : Nat → Nat)
    (cert : (Nat → Nat) → Prop) (closed : Closed (fun a b => ∀ n ≤ T, a n = b n) cert) :
    (∀ g, cert g → PolyBound g) → ¬ cert f := by
  let tail := fun n => if n ≤ T then f n else 2^n
  have same (n : Nat) (hn : n ≤ T) : f n = tail n := by simp [tail, hn]
  have bad : ¬ PolyBound tail := by
    rintro ⟨c, k, bound⟩
    obtain ⟨n, later, exceeds⟩ := exists_sparse_length c k T
    exact exceeds.not_ge (by simpa [tail, Nat.not_le.mpr later] using bound n)
  intro sound pass
  exact (agree_refutes_exact_classifier (Agree := fun a b => ∀ n ≤ T, a n = b n)
    same (sound f pass) bad cert closed).1 sound pass

/-- All oracle answers through length T agree. A single longer query can still
refute the universal premise that the oracle agrees everywhere with the reference. -/
theorem finite_oracle_prefix_cannot_certify_agreement (T : Nat) (O : Oracle)
    (cert : Oracle → Prop) (closed : Closed (fun a b => ∀ x : BitString, x.length ≤ T → a x = b x) cert)
    (sound : ∀ A, cert A → ∀ x, A x = O x) : ¬ cert O := by
  let alt : Oracle := fun x => if x.length ≤ T then O x else !(O x)
  have same (x : BitString) (short : x.length ≤ T) : O x = alt x := by simp [alt, short]
  have bad : ¬ ∀ x, alt x = O x := by
    intro h
    have eq := h (List.replicate (T+1) false)
    simp [alt] at eq
  exact (agree_refutes_exact_classifier (Agree := fun a b => ∀ x : BitString, x.length ≤ T → a x = b x)
    same (fun _ => rfl) bad cert closed).1 sound

def BarrierLaw (L : Language) : Prop := InEXP emptyOracle L ∧ ¬ PolyReadout emptyOracle id L

theorem complexity_barrier_param_independent (V : Type*) :
    ParamIndep (fun L (_ : V) => BarrierLaw L) := fun _ _ _ h => h

theorem complexity_barrier_cannot_entail_target {V : Type*} (target : V → Prop)
    (v₀ : V) (fails : ¬ target v₀) : ¬ ∀ L v, BarrierLaw L → target v :=
  (complexity_barrier_param_independent V).cannot_entail (v := v₀)
    (d := diagonalLanguage) ⟨diagonal_full_input_outside_P.1, diagonal_full_input_outside_P.2.2⟩ fails

theorem complexity_barrier_cannot_entail_unrestricted {Pos F : Type} (p : Pos) (f : F) :
    ¬ ∀ L (sig : Pos → Nat → F → Prop), BarrierLaw L → Becoming.Unrestricted sig := by
  let w : OperationalSpace.MetaethicalFirewallWitness Pos F Language :=
    { Law := BarrierLaw, d := diagonalLanguage,
      holds := ⟨diagonal_full_input_outside_P.1, diagonal_full_input_outside_P.2.2⟩,
      p := p, f := f, adverseEval := fun _ t _ => t ≠ 0,
      notUnrestricted := fun hall => hall (p, 0, f) rfl }
  exact (OperationalSpace.metaethical_firewall_universal w).1

end ComplexityBarriers
