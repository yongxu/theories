import OverlapGapGluing.LocalGlobalGluing
import OverlapGapGluing.OverlapGapCore
import OverlapGapGluing.ApproxGluingCore
import OverlapGapGluing.XorSatJumpWall
import OverlapGapGluing.QuantumLocalStabilityAndDepth
import OverlapGapGluing.ApproximateGluingOplaxRG
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

/-!
# Overlap, gap and gluing: one picture across three layers (`OverlapGapGluing`)

**Question.** Local readings that do not glue, influence that spreads only inside a light cone,
and solvers that move a few bits per step across an overlap gap: are these three separate
obstructions, or one picture seen at three layers? And how far does the picture reach: does an
overlap gap make a problem family hard?

**Result.** One structure, `ThreeLayerUnification`, proved by `ogp_three_layer_unification`:

* **Layer 1, gluing.** A parity net either has a global section or a selection of its listed
  contexts contradicts (`parity_glues_or_contradicts`), and a contradicting selection forbids
  every global section (`parity_contradiction_forbids_global_section`).
* **Layer 2, horizons.** On the `L × L` grid with the Manhattan metric, two influence cones of
  depth `T` share a site only if their sources are at most `2 * T` apart
  (`physical_2d_lightcone_linear_time_lower_bound`); a De Morgan formula of depth at most `d`
  computing parity on `n ≥ 1` bits forces `n * n ≤ 2 ^ d`
  (`parity_width_capped_by_depth_horizon`).
* **Layer 3, the overlap-gap trap and the jump that bypasses it.** On the two-island XOR family,
  every solver correct at both ends and moving at most `δ < n` bits per step is wrong somewhere,
  while the Gaussian jump solver is right everywhere by one `n`-bit jump
  (`ogp_and_poly_solver_coexist`). A bounded-cone quantum readout, rounded to a word, is such a
  step-stable solver (`local_quantum_rounded_hits_overlap_gap`); on the same XOR family it is
  trapped (`local_quantum_readout_trapped_on_xorSat_path`), on the very path where elimination
  succeeds. The gap is a wall for local, step-stable dynamics, not for every efficient solver.

Two proved non-entailments sit beside the picture.

* **Model–World Boundary (`验`, Rule 2).** A per-step Boolean observation trace (say: "the island
  structure is still unshattered at step `t`") read only up to a finite horizon `T` cannot be
  certified to hold forever: the constant-true trace and the trace that turns false at `T` agree
  on the prefix (`prefixTrace_agree`), so no prefix-closed certificate is both sound and complete
  (`ogp_finite_prefix_wall`), and every sound prefix refuter passes the late-shattering trace
  (`ogp_sound_monitor_passes_late_shattering`).
* **Is–Ought Boundary (`独`) and the complexity boundary.** The dynamics-only statement
  `OGPLaw` (trap for step-stable solvers, success of the jump solver) holds at every parameter
  (`ogpLaw_holds`), yet entails neither the continuation condition `Becoming.Unrestricted`
  (`ogp_evaluative_non_entails`) nor any target failing at a counter-parameter
  (`ogp_cannot_entail_target`). In particular, a Boolean verdict that `OGPLaw` does not read,
  such as a flag standing for `P ≠ NP`, is not entailed by it
  (`ogp_obstruction_cannot_entail_p_ne_np`). This last theorem is a schema-level parameter wall;
  the substantive reason an overlap gap does not give hardness is the jump solver of Layer 3.

**What is not derived here.** That an actual algorithm, circuit or QAOA run meets the
step-stability or cone premise with a given bound is a recognition, not a theorem. Nothing here
bears on `P` versus `NP` beyond the two statements above, and the approximate gluing / block-spin
RG layer (`ApproxGluingCore`, `ApproximateGluingOplaxRG`) does not prove existence of a 4D
continuum Yang–Mills mass gap as lattice spacing `a → 0`.
-/

namespace OverlapGapGluing

/-! ## 1. The three layers in one structure -/

/-- **One picture at three layers.** Layer 1: parity gluing and its contradiction wall. Layer 2:
the 2D Manhattan light-cone horizon and the compositional parity-depth horizon. Layer 3: the
overlap-gap trap for step-stable solvers with the Gaussian jump bypass on the two-island XOR
family, the bounded-cone quantum rounding trap on any overlap-gapped path, and that trap on the
XOR family itself. -/
structure ThreeLayerUnification : Prop where
  /-- Layer 1: a parity net glues or a selection of its listed contexts contradicts. -/
  gluing : ∀ {K C : Type} [DecidableEq C] (S : Becoming.ParitySystem K C),
    Becoming.Distinct S.claims → ∀ all : List K,
      (parityContextNet S all).HasGlobalSection ∨
        ∃ ks, (∀ k, k ∈ ks → k ∈ all) ∧ S.Contradicts ks
  /-- Layer 1: a contradicting selection of listed contexts forbids a global section. -/
  contradiction : ∀ {K C : Type} (S : Becoming.ParitySystem K C) (all : List K) {ks : List K},
    (∀ k, k ∈ ks → k ∈ all) → S.Contradicts ks → ¬ (parityContextNet S all).HasGlobalSection
  /-- Layer 2: two depth-`T` cones on the grid meet only if their sources are within `2 * T`. -/
  lightcone : ∀ {L : Nat} (T minSep : Nat) (u v : GridSite L),
    minSep ≤ manhattanDist u v → (∃ h : GridSite L, InBall T u h ∧ InBall T v h) →
      minSep ≤ 2 * T
  /-- Layer 2: a depth horizon `d` caps the parity width at `n * n ≤ 2 ^ d`. -/
  depthHorizon : ∀ {n d : Nat}, 1 ≤ n → ∀ φ : CompositionalDepth.DeMorganFormula n,
    (∀ x, φ.eval x = CompositionalDepth.parity n x) → φ.depth ≤ d → n * n ≤ 2 ^ d
  /-- Layer 3: on the two-island XOR family, step-stable solvers are trapped while the jump
  solver is right everywhere by one `n`-bit jump. -/
  stableTrapAndJump : ∀ {n δ : Nat}, δ < n →
    (∀ A : XorSatSystem n → Word n, IsStepStable (twoIslandPath n) A δ →
        XorSatSystem.Sat (twoIslandSystem n 0) (A (twoIslandSystem n 0)) →
        XorSatSystem.Sat (twoIslandSystem n (2 * n)) (A (twoIslandSystem n (2 * n))) →
        ∃ t : Fin (2 * n + 1),
          ¬ XorSatSystem.Sat (twoIslandSystem n t.val) (A (twoIslandSystem n t.val))) ∧
      (∀ t : Nat, XorSatSystem.Sat (twoIslandSystem n t) (gaussianJumpSolver n t)) ∧
      hammingDist (gaussianJumpSolver n n) (gaussianJumpSolver n (n + 1)) = n
  /-- Layer 3: a bounded-cone rounded quantum readout falls into every overlap gap wider than
  its cone. -/
  quantumTrap : ∀ {Inst : Type} {n B T : Nat} {I : InterpolationPath Inst T}
    (sys : OGPSystem Inst n) (ref : Word n) (R : LocalQuantumReadout Inst n B T I) {lo hi : Nat},
    HasOverlapGap sys I ref lo hi → lo + B < hi →
    hi ≤ overlapCount ref (roundWord (R.expVal (I.step ⟨0, Nat.zero_lt_succ T⟩))) →
    overlapCount ref (roundWord (R.expVal (I.step ⟨T, Nat.lt_succ_self T⟩))) ≤ lo →
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (roundWord (R.expVal (I.step t)))
  /-- Layer 3 joined: on the XOR family where the jump solver succeeds, a bounded-cone rounded
  quantum readout with cone `B < n`, right at both ends, is wrong somewhere. -/
  quantumXorTrap : ∀ {n B : Nat} (R : LocalQuantumReadout (XorSatSystem n) n B (2 * n)
      (twoIslandPath n)), B < n →
    XorSatSystem.Sat (twoIslandSystem n 0) (roundWord (R.expVal (twoIslandSystem n 0))) →
    XorSatSystem.Sat (twoIslandSystem n (2 * n))
      (roundWord (R.expVal (twoIslandSystem n (2 * n)))) →
    ∃ t : Fin (2 * n + 1),
      ¬ XorSatSystem.Sat (twoIslandSystem n t.val)
        (roundWord (R.expVal (twoIslandSystem n t.val)))

/-- **The bounded-cone quantum readout is trapped on the two-island XOR path.** Its rounding is
step stable with bound `B` (`local_quantum_rounded_step_stable`), so with `B < n` and correct
ends it is wrong at some step (`twoIslandXorSat_traps_every_stable_algorithm`), on the family
that the Gaussian jump solver solves at every step (`gaussianJumpSolver_valid_everywhere`). -/
theorem local_quantum_readout_trapped_on_xorSat_path {n B : Nat}
    (R : LocalQuantumReadout (XorSatSystem n) n B (2 * n) (twoIslandPath n)) (hB : B < n)
    (h0 : XorSatSystem.Sat (twoIslandSystem n 0) (roundWord (R.expVal (twoIslandSystem n 0))))
    (hEnd : XorSatSystem.Sat (twoIslandSystem n (2 * n))
      (roundWord (R.expVal (twoIslandSystem n (2 * n))))) :
    ∃ t : Fin (2 * n + 1),
      ¬ XorSatSystem.Sat (twoIslandSystem n t.val)
        (roundWord (R.expVal (twoIslandSystem n t.val))) :=
  twoIslandXorSat_traps_every_stable_algorithm (fun s => roundWord (R.expVal s)) hB
    (local_quantum_rounded_step_stable R) h0 hEnd

/-- **The three-layer unification.** Each field is the named theorem of its layer; the last
field joins the quantum cone wall of Layer 3 to the XOR family on which the jump solver of the
same layer succeeds. -/
theorem ogp_three_layer_unification : ThreeLayerUnification where
  gluing := parity_glues_or_contradicts
  contradiction := parity_contradiction_forbids_global_section
  lightcone := physical_2d_lightcone_linear_time_lower_bound
  depthHorizon := parity_width_capped_by_depth_horizon
  stableTrapAndJump := ogp_and_poly_solver_coexist
  quantumTrap := local_quantum_rounded_hits_overlap_gap
  quantumXorTrap := local_quantum_readout_trapped_on_xorSat_path

/-! ## 2. Model–World Boundary: a finite prefix cannot certify an eternal property (Rule 2) -/

/-- The prefix of a Boolean trace up to `T`, padded with `false` from step `T` on. -/
def prefixTrace (T : Nat) (tr : Nat → Bool) : Nat → Bool :=
  fun t => if decide (t < T) then tr t else false

/-- The trace reads `true` at every step (the observed structure stays unshattered forever). -/
def AlwaysUnshattered (tr : Nat → Bool) : Prop := ∀ t : Nat, tr t = true

/-- The trace that never shatters. -/
def unshatteredTrace : Nat → Bool := fun _ => true

/-- The trace that reads `true` before step `T` and shatters from step `T` on. -/
def lateShatterTrace (T : Nat) : Nat → Bool := fun t => decide (t < T)

/-- The two traces agree on every prefix up to `T`. -/
theorem prefixTrace_agree (T : Nat) :
    prefixTrace T unshatteredTrace = prefixTrace T (lateShatterTrace T) :=
  funext fun t => by
    show (if decide (t < T) then true else false) =
      (if decide (t < T) then decide (t < T) else false)
    cases h : decide (t < T) <;> rfl

theorem unshattered_holds : AlwaysUnshattered unshatteredTrace := fun _ => rfl

theorem lateShatter_fails (T : Nat) : ¬ AlwaysUnshattered (lateShatterTrace T) :=
  fun hAll => Nat.lt_irrefl T (of_decide_eq_true (hAll T))

/-- **The finite-prefix wall.** A certificate closed under `T`-prefix equality, if sound for
`AlwaysUnshattered`, refuses even the never-shattering trace; and it is never both sound and
complete (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`). -/
theorem ogp_finite_prefix_wall (T : Nat) (cert : (Nat → Bool) → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b => prefixTrace T a = prefixTrace T b) cert) :
    ((∀ u, cert u → AlwaysUnshattered u) → ¬ cert unshatteredTrace) ∧
      ¬ ((∀ u, AlwaysUnshattered u → cert u) ∧ (∀ u, cert u → AlwaysUnshattered u)) :=
  have wall := Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => prefixTrace T a = prefixTrace T b) (TailProp := AlwaysUnshattered)
    (prefixTrace_agree T) unshattered_holds (lateShatter_fails T) cert hClosed
  ⟨wall.1, wall.2.2⟩

/-- **A sound prefix monitor passes the late-shattering trace.** Every refuter reading the
`T`-prefix that never refutes an always-unshattered trace returns "undecided" on the trace that
shatters at `T`, which is not always unshattered
(`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`). -/
theorem ogp_sound_monitor_passes_late_shattering (T : Nat) (refutes : (Nat → Bool) → Bool)
    (hSound : ∀ tr, AlwaysUnshattered tr → refutes (prefixTrace T tr) = false) :
    refutes (prefixTrace T (lateShatterTrace T)) = false ∧
      ¬ AlwaysUnshattered (lateShatterTrace T) :=
  ⟨Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad prefixTrace T
      (TailProp := AlwaysUnshattered) (prefixTrace_agree T) unshattered_holds refutes hSound,
   lateShatter_fails T⟩

/-! ## 3. Is–Ought Boundary and the complexity boundary -/

/-- A parameter of the two-island family: its width `n` and the step bound `δ` of the solvers. -/
structure OGPSystemParam where
  width : Nat
  stepCap : Nat

/-- **The overlap-gap law of the two-island family.** When the step bound is below the width,
every step-stable solver right at both ends is wrong somewhere, and the Gaussian jump solver is
right at every step. It reads only the dynamics. -/
def OGPLaw (s : OGPSystemParam) : Prop :=
  s.stepCap < s.width →
    (∀ A : XorSatSystem s.width → Word s.width,
        IsStepStable (twoIslandPath s.width) A s.stepCap →
        XorSatSystem.Sat (twoIslandSystem s.width 0) (A (twoIslandSystem s.width 0)) →
        XorSatSystem.Sat (twoIslandSystem s.width (2 * s.width))
          (A (twoIslandSystem s.width (2 * s.width))) →
        ∃ t : Fin (2 * s.width + 1),
          ¬ XorSatSystem.Sat (twoIslandSystem s.width t.val) (A (twoIslandSystem s.width t.val))) ∧
      (∀ t : Nat, XorSatSystem.Sat (twoIslandSystem s.width t) (gaussianJumpSolver s.width t))

/-- `OGPLaw` holds at every parameter (`ogp_and_poly_solver_coexist`). -/
theorem ogpLaw_holds (s : OGPSystemParam) : OGPLaw s := by
  intro hCap
  exact ⟨(ogp_and_poly_solver_coexist hCap).1, (ogp_and_poly_solver_coexist hCap).2.1⟩

/-- Width `4`, step bound `1`. -/
def ogpWitnessParam : OGPSystemParam := ⟨4, 1⟩

theorem ogpWitnessParam_holds : OGPLaw ogpWitnessParam := ogpLaw_holds ogpWitnessParam

/-- The evaluation under which no continuation has significance. -/
def ogpAdverseEval : Unit → Nat → Unit → Prop := fun _ _ _ => False

theorem ogpAdverseEval_not_unrestricted : ¬ Becoming.Unrestricted ogpAdverseEval :=
  fun hAll => hAll ((), 0, ())

/-- The overlap-gap law paired with an evaluation falsifying the continuation condition. -/
def ogpEvaluativeWitness :
    OperationalSpace.MetaethicalFirewallWitness Unit Unit OGPSystemParam where
  Law := OGPLaw
  d := ogpWitnessParam
  holds := ogpWitnessParam_holds
  p := ()
  f := ()
  adverseEval := ogpAdverseEval
  notUnrestricted := ogpAdverseEval_not_unrestricted

/-- **The overlap-gap law does not entail the continuation condition**
(`OperationalSpace.metaethical_firewall_universal`): no reading of significance is fixed by it,
and the constant-`False` evaluation falsifies `Becoming.Unrestricted`. -/
theorem ogp_evaluative_non_entails :
    ¬ (∀ (s : OGPSystemParam) (sig : Unit → Nat → Unit → Prop),
        OGPLaw s → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted ogpAdverseEval :=
  OperationalSpace.metaethical_firewall_universal ogpEvaluativeWitness

/-- **The overlap-gap law entails no target that fails at a counter-parameter**
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`). -/
theorem ogp_cannot_entail_target {V : Type} {Target : OGPSystemParam → V → Prop} {v₀ : V}
    (hFail : ¬ Target ogpWitnessParam v₀) :
    ¬ (∀ (s : OGPSystemParam) (v : V), OGPLaw s → Target s v) :=
  (Becoming.Kernel.Modal.paramIndep_of_dynamics (V := V) OGPLaw).cannot_entail_dep
    (v := v₀) ogpWitnessParam_holds hFail

/-- **`OGP ⊭ P ≠ NP`, at the schema level.** A Boolean verdict that the overlap-gap law does
not read, such as a flag standing for `P ≠ NP`, is not entailed by it
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, counter-parameter `false`). -/
theorem ogp_obstruction_cannot_entail_p_ne_np :
    ¬ (∀ (s : OGPSystemParam) (pNeNP : Bool), OGPLaw s → pNeNP = true) :=
  (Becoming.Kernel.Modal.paramIndep_of_dynamics (V := Bool) OGPLaw).cannot_entail
    (Target := fun b => b = true) (v := true) ogpWitnessParam_holds (v₀ := false)
    Bool.noConfusion

/-- **Combined exact + approximate Oplax RG gluing synthesis (`ogp_three_layer_and_oplax_rg_unification`):**
Pairs the exact three-layer OGP unification (`ThreeLayerUnification`) with the contracting
multi-step Oplax RG approximate gluing law (`ApproximateGluingOplaxRG.OplaxRGGluingLaw`). -/
theorem ogp_three_layer_and_oplax_rg_unification :
    ThreeLayerUnification ∧
      ApproximateGluingOplaxRG.OplaxRGGluingLaw ApproximateGluingOplaxRG.oplaxRGParamsWitness :=
  ⟨ogp_three_layer_unification, ApproximateGluingOplaxRG.oplaxRGParamsWitness_holds⟩

end OverlapGapGluing
