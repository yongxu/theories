import Becoming.Kernel.Modal
import Becoming.Horizon

/-!
# One reading whichever model holds (`Becoming.RobustReading`)

AI-written (row MP, lane robustness, 30 November 2026). A leaf of the core: `Init` and the core's
own modules only, with no axiom in any declaration.

**The question.** Robustness analysis (Levins 1966; Wimsatt 1981) trusts a conclusion that several
models with different premises share. Here a model `i : I` fixes how a world `w : W` yields an
observation `obs i w : O`, and the conclusion is a target `R : W → Prop`. The target is read robustly
(`RobustExact obs R`) where one decoder of observations, the same for every model, reads `R` exactly
whichever model holds.

**What is proved.**
* `robustExact_iff_cross_fibers`: a robust reading exists exactly where `R` agrees at any two worlds
  that any two models send to one observation. It is Kernel I's `Kernel.Modal.exactSummary_iff_fibers`
  on models × worlds, the lumping law the core states for every reduction
  (`Readout.decodes_iff_of_section`, `Readout.judges_iff_lumpedOn`, `PartialReadout.exact_exists_iff`);
  the results below call it. By it, a family reads robustly exactly where each two of its models do
  (a few lines; not stated).
* Certificates of observations. A certificate is sound for `R` under every model exactly where it lies
  below the fiber box `o ↦ ∀ j w', obs j w' = o → R w'` (`sound_iff_below_fiberBox`). So the fiber box is
  the greatest sound certificate, and every sound one withholds `o` exactly where the box fails at `o`
  (`sound_withholds_iff`). Dually, every complete certificate grants `o` exactly where some world a model
  sends to `o` is inside `R` (`complete_grants_iff`).
* `two_sided_erases`: an observation reached from inside `R` under one model and from outside it under
  another is withheld by every sound certificate, granted by every complete one, and certified by no
  exact one. It is Kernel I's bus `Kernel.Modal.agree_refutes_closed_cert` at "same observation".
* `each_model_exact_pool_erases`: under two models of one bit (the observation is the world, or its
  negation) each model reads exactly, yet no sound certificate of the target or of its failure grants any
  observation. It is `PartialReadout`'s channel model (`direct_exact_unreversed`, `signal_no_exact`,
  `signal_sound_silent`) with certificates as propositions, and the core's XOR wall with the model as one
  channel (`Parity.neither_alone`, `Learnable.Pair.not_lumped`).
* Rule 2's face. The family `coded s` discloses one model per step: the model `some n` negates the world
  where `s n` is `true`. It reads robustly exactly where `s` is `false` throughout
  (`robustExact_coded_iff`). On runs of Boolean sequences robust reading is then, pointwise, Horizon's
  reading of tests `Passes (fun n r => r.act n)`, that is `¬ Sequences.Eventually`, and its strength is
  Horizon's at this one process:
  - it is refutable at finite stages exactly under Markov's principle (`refutable_coded_iff_markov`,
    Horizon's `Sequences.refutable_passes_iff_markov` transported);
  - every run is approached by runs that do not read robustly (`adheres_not_coded_robust`), so no finite
    stage verifies it (`coded_not_verifiable`, `Sequences.never_not_verifiable` transported).

  `Sequences.refutable_passes_iff_markov` is Horizon's Markov calibration at one fixed process (LOGIC.md
  L-17 Q47); Horizon's `refutable_passes_iff_markov` and `verifiable_compl_refutable_markov` (in
  `Becoming.Verification`) call it too.
  `SelectionHorizon.threshold_locating_band_failure_iff_markov` is a fixed-rule Markov iff of another
  kind (locating a band failure for every schedule).

**In the stock, pointed to.** The derivational form: `Kernel.Modal.ParamIndep.entails_iff_universal_at_dep`
and `ParamIndep.cannot_entail_dep` (Orzack and Sober's point). Pooling a witness only removes confusions
(`PartialReadout.LumpedWithin.finer`, `Kernel.Modal.widening_refines_separates`); a robust decoder stays
robust on every subfamily, by restriction (not stated; `SoundWithin.mono` in `PartialReadout`'s cast).
Reading the target need not identify the model (`PooledEnvelopes.diagnosis_not_identifying`). For a
decided target over listed models and worlds, a judge exists exactly on the lumped condition, with no
choice and no decision of it (`Readout.judges_iff_lumpedOn`, `firstJudge_judges`, `no_judge_of_merged`).
Triangulation by independent means: `WitnessRefinement.complete_diagnosability_iff_cross_separation` and
`Reconfiguration.same_cause_not_redundant`.

Robust reading is a condition on pairs, but its failure does not by itself exhibit a confused pair: at
the coded family, exhibiting one is finding a negating model, which from `¬ ∀ n, s n = false` is what
Markov's principle gives (a few lines; not stated). A robust act, by contrast, is not settled pair by pair
(`ReadingLoop.PairwiseShared.two_share`, `none_for_all`). Reading `coded` as models disclosed one per step
is a reading; whether an actual family of models meets these premises, or holds the true model, no proof
gives.
-/

namespace Becoming.RobustReading

universe u v w

/-! ## Robust reading as an instance of the fiber law -/

/-- The target `R` is read robustly through the observations `obs i w` of the models `i`: one decoder
of observations, the same for every model, reads `R` exactly. This is Kernel I's `ExactSummary` on
models × worlds with one context. -/
abbrev RobustExact {I : Type u} {W : Type v} {O : Type w} (obs : I → W → O) (R : W → Prop) : Prop :=
  Kernel.Modal.ExactSummary (fun (_ : Unit) (p : I × W) => R p.2) (fun p => obs p.1 p.2)

/-- **A robust reading exists exactly where the target agrees across every confusion**, within one
model or between two: any two worlds that any two models send to one observation are both inside `R`
or both outside it. The case of `Kernel.Modal.exactSummary_iff_fibers` on models × worlds. -/
theorem robustExact_iff_cross_fibers {I : Type u} {W : Type v} {O : Type w}
    (obs : I → W → O) (R : W → Prop) :
    RobustExact obs R ↔ ∀ i j w w', obs i w = obs j w' → (R w ↔ R w') :=
  (Kernel.Modal.exactSummary_iff_fibers _ _).trans
    ⟨fun fibers i j w w' same => fibers (i, w) (j, w') same (),
     fun cross p q same _ => cross p.1 q.1 p.2 q.2 same⟩

/-! ## What certificates of observations can do -/

/-- **A certificate is sound exactly where it lies below the fiber box.** A certificate `c` of
observations is sound for `R` under every model (`c (obs i w) → R w`) exactly where, whenever it grants
`o`, every world some model sends to `o` is inside `R`. At `c` the fiber box
`o ↦ ∀ j w', obs j w' = o → R w'` itself, the right side holds outright, so the fiber box is the greatest
sound certificate. -/
theorem sound_iff_below_fiberBox {I : Type u} {W : Type v} {O : Type w} (obs : I → W → O)
    (R : W → Prop) (c : O → Prop) :
    (∀ i w, c (obs i w) → R w) ↔ ∀ o, c o → ∀ j w', obs j w' = o → R w' :=
  ⟨fun sound _ granted j w' same => sound j w' (Eq.subst (motive := c) same.symm granted),
   fun below i w granted => below (obs i w) granted i w rfl⟩

/-- **A sound certificate withholds an observation exactly where the fiber box fails there.** Every
certificate `c` of observations that is sound for `R` under every model fails to grant `o` exactly where
it is not the case that every world some model sends to `o` is inside `R`. Both directions go through
`sound_iff_below_fiberBox`: (→) at the fiber box, which is sound; (←) because every sound certificate lies
below it. -/
theorem sound_withholds_iff {I : Type u} {W : Type v} {O : Type w} (obs : I → W → O)
    (R : W → Prop) (o : O) :
    (∀ c : O → Prop, (∀ i w, c (obs i w) → R w) → ¬ c o) ↔ ¬ ∀ j w', obs j w' = o → R w' :=
  ⟨fun withholds => withholds (fun o' => ∀ j w', obs j w' = o' → R w')
     ((sound_iff_below_fiberBox obs R _).mpr fun _ box => box),
   fun leaves c sound granted => leaves ((sound_iff_below_fiberBox obs R c).mp sound o granted)⟩

/-- **A complete certificate grants an observation exactly where its fiber meets the target.** Every
certificate `c` of observations that is complete for `R` under every model (`R w → c (obs i w)`)
grants `o` exactly where some world some model sends to `o` is inside `R`. The fiber diamond
`o ↦ ∃ j w', obs j w' = o ∧ R w'` is complete, and every complete certificate lies above it. -/
theorem complete_grants_iff {I : Type u} {W : Type v} {O : Type w} (obs : I → W → O)
    (R : W → Prop) (o : O) :
    (∀ c : O → Prop, (∀ i w, R w → c (obs i w)) → c o) ↔ ∃ j w', obs j w' = o ∧ R w' :=
  ⟨fun grants => grants (fun o' => ∃ j w', obs j w' = o' ∧ R w') fun i w inside => ⟨i, w, rfl, inside⟩,
   fun ⟨j, w', same, inside⟩ c complete => Eq.subst (motive := c) same (complete j w' inside)⟩

/-- **One observation from both sides erases it.** Let the observation `o` arise from a world `w`
inside `R` under the model `i` and from a world `w'` outside `R` under the model `j`. Then for every
certificate `c` of observations: if it is sound for `R` under every model, it does not grant `o`; if it
is complete for `R` under every model, it grants `o`; and it is not both. The case of
`Kernel.Modal.agree_refutes_closed_cert` on models × worlds, agreement being the same observation. By
`sound_withholds_iff` the first clause needs only `w'`, and by `complete_grants_iff` the second needs
only `w`; the third needs both. -/
theorem two_sided_erases {I : Type u} {W : Type v} {O : Type w} (obs : I → W → O) (R : W → Prop)
    {o : O} {i j : I} {w w' : W} (hi : obs i w = o) (hj : obs j w' = o) (yes : R w) (no : ¬ R w')
    (c : O → Prop) :
    ((∀ i w, c (obs i w) → R w) → ¬ c o) ∧ ((∀ i w, R w → c (obs i w)) → c o) ∧
    ¬ ((∀ i w, R w → c (obs i w)) ∧ (∀ i w, c (obs i w) → R w)) :=
  have bus := Kernel.Modal.agree_refutes_closed_cert (U := I × W)
    (Agree := fun p q => obs p.1 p.2 = obs q.1 q.2) (PropU := fun p => R p.2)
    (u₁ := (i, w)) (u₂ := (j, w')) (hi.trans hj.symm) yes no
    (fun p => c (obs p.1 p.2)) (fun _ held _ same => Eq.subst (motive := c) same held)
  ⟨fun sound granted => bus.1 (fun p => sound p.1 p.2) (Eq.subst (motive := c) hi.symm granted),
   fun complete => Eq.subst (motive := c) hj (bus.2.1 fun p => complete p.1 p.2),
   fun ⟨complete, sound⟩ => bus.2.2 ⟨fun p => complete p.1 p.2, fun p => sound p.1 p.2⟩⟩

/-- Two models of one bit: under `false` the observation is the world, under `true` its negation. -/
def flipObs : Bool → Bool → Bool
  | false, w => w
  | true, w => !w

/-- The target: the world is `true`. -/
def IsTrue (w : Bool) : Prop := w = true

/-- **Each model reads the target exactly; under uncertainty between them nothing is read.**
(1) Under each model alone the target has an exact reading (under `false` read the observation, under
`true` its negation). (2) No reading is exact whichever model holds. (3) A certificate of observations
sound for the target under both models grants no observation. (4) A certificate sound for the target's
failure under both models grants no observation. Clause (2) goes through
`robustExact_iff_cross_fibers`, clauses (3) and (4) through `two_sided_erases`: every observation
arises from both worlds. The same witness, for answers with values in `Option`, is
`PartialReadout.signal_no_exact` and `PartialReadout.signal_sound_silent`. -/
theorem each_model_exact_pool_erases :
    (∀ i, RobustExact (fun (_ : Unit) => flipObs i) IsTrue) ∧ ¬ RobustExact flipObs IsTrue ∧
    (∀ c : Bool → Prop, (∀ i w, c (flipObs i w) → IsTrue w) → ∀ o, ¬ c o) ∧
    (∀ c : Bool → Prop, (∀ i w, c (flipObs i w) → ¬ IsTrue w) → ∀ o, ¬ c o) :=
  ⟨fun i => match i with
    | false => ⟨fun _ o => o = true, fun _ _ => Iff.rfl⟩
    | true => ⟨fun _ o => o = false, fun _ p => match p with
      | (_, false) => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
      | (_, true) => ⟨fun _ => rfl, fun _ => rfl⟩⟩,
   fun robust =>
    (nomatch ((robustExact_iff_cross_fibers flipObs IsTrue).mp robust false true true false rfl).mp rfl),
   fun c sound o => match o with
    | true => (two_sided_erases flipObs IsTrue (i := false) (j := true) (w := true) (w' := false)
        rfl rfl rfl (fun h => (nomatch h)) c).1 sound
    | false => (two_sided_erases flipObs IsTrue (i := true) (j := false) (w := true) (w' := false)
        rfl rfl rfl (fun h => (nomatch h)) c).1 sound,
   fun c sound o => match o with
    | true => (two_sided_erases flipObs (fun w => ¬ IsTrue w) (i := true) (j := false) (w := false)
        (w' := true) rfl rfl (fun h => (nomatch h)) (fun h => h rfl) c).1 sound
    | false => (two_sided_erases flipObs (fun w => ¬ IsTrue w) (i := false) (j := true) (w := false)
        (w' := true) rfl rfl (fun h => (nomatch h)) (fun h => h rfl) c).1 sound⟩

/-! ## Rule 2's face: a family of models disclosed step by step -/

/-- The family of models disclosed by a sequence `s`: the model `none` reads the world as it is, and the
model `some n` negates it where `s n` is `true`. -/
def coded (s : Nat → Bool) : Option Nat → Bool → Bool
  | none, w => w
  | some n, w => cond (s n) (!w) w

/-- **The disclosed family reads the target robustly exactly where no model of it negates.** Through
`robustExact_iff_cross_fibers`: a negating model `some n` and the model `none` send the worlds `true` and
`false` to one observation. At a run `r`, the right side for `s := r.act` is Horizon's
`Passes (fun n r => r.act n) r`. -/
theorem robustExact_coded_iff (s : Nat → Bool) :
    RobustExact (coded s) IsTrue ↔ ∀ n, s n = false :=
  ⟨fun robust n => match e : s n with
    | false => rfl
    | true => (nomatch ((robustExact_iff_cross_fibers (coded s) IsTrue).mp robust (some n) none true
        false (congrArg (fun b => cond b (!true) true) e)).mp rfl),
   fun none_ => (robustExact_iff_cross_fibers (coded s) IsTrue).mpr fun i j w w' same =>
    have reads : ∀ i w, coded s i w = w := fun i w => match i with
      | none => rfl
      | some n => congrArg (fun b => cond b (!w) w) (none_ n)
    Eq.subst (motive := fun x => IsTrue w ↔ IsTrue x)
      ((reads i w).symm.trans (same.trans (reads j w'))) Iff.rfl⟩

/-- **At the coded family over Boolean sequences, refuting a robust reading at finite stages is
Markov's principle.** Horizon's `Sequences.refutable_passes_iff_markov` transported along
`robustExact_coded_iff`, through `Ideals.RefutableBy.congr`: the strength is Horizon's, and the robust
cast adds the coding. -/
theorem refutable_coded_iff_markov :
    Refutable (fun r : Run (Sequences.process Bool) => RobustExact (coded r.act) IsTrue) ↔ Markov :=
  (refutable_iff_refutableBy.trans
    ((Ideals.RefutableBy.congr fun r => robustExact_coded_iff r.act).trans
      refutable_iff_refutableBy.symm)).trans Sequences.refutable_passes_iff_markov

/-- **At the coded family, every run is approached by runs over which it does not read robustly.** For
each horizon `h`, the run that follows `r` before `h` and takes `true` from `h` on agrees with `r` up
to `h`, and its model `some h` negates. This is the splice Horizon's `Sequences.eventually_not_refutable`
uses at the run of `false` throughout, taken at every run. -/
theorem adheres_not_coded_robust (r : Run (Sequences.process Bool)) :
    Adheres (fun r' => ¬ RobustExact (coded r'.act) IsTrue) r :=
  fun h => ⟨Sequences.splice r.act h true,
    fun robust => (nomatch ((robustExact_coded_iff _).mp robust h).symm.trans
      (Sequences.splice_after r.act true (Nat.le_refl h))),
    Sequences.agree_iff.mpr fun _ before => (if_pos before).symm⟩

/-- **At the coded family, no finite stage verifies a robust reading.** It is not the case that every
run over which `coded r.act` reads robustly has a horizon up to which every agreeing run reads robustly.
`Sequences.never_not_verifiable` transported along `robustExact_coded_iff`. By `adheres_not_coded_robust`
at the run of `false` throughout, which reads robustly, it follows through `not_verifiable_of_adheres`
too. -/
theorem coded_not_verifiable :
    ¬ Verifiable (fun r : Run (Sequences.process Bool) => RobustExact (coded r.act) IsTrue) :=
  fun verifiable => Sequences.never_not_verifiable fun r never =>
    match verifiable r ((robustExact_coded_iff r.act).mpr fun n => match e : r.act n with
        | false => rfl
        | true => absurd ⟨n, e⟩ never) with
    | ⟨h, all⟩ => ⟨h, fun r' agree ⟨m, atTrue⟩ =>
        (nomatch ((robustExact_coded_iff r'.act).mp (all r' agree) m).symm.trans atTrue)⟩

end Becoming.RobustReading
