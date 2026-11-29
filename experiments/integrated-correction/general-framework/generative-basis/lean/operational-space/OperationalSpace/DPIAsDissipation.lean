import OperationalSpace.Base
import OperationalSpace.WillemsDissipative

/-!
# A data-processing inequality is a dissipation inequality (`OperationalSpace.DPIAsDissipation`)

AI-written (Round A, lane A4a, 29 November 2026). Joins two parts of Core Kernel II that did not
import one another: the base-norm data-processing inequality of `OperationalSpace.Base` and
Willems' sublevel invariance of `OperationalSpace.WillemsDissipative`.

A family of self-maps acting on a *pair* of states is a Willems system whose storage is the
distance between the two and whose supply is zero. Its dissipation inequality is, word for word,
the non-expansiveness of every map in the family (`pair_dissipative_iff_nonExpansive`). So
"distinguishability never increases" and "every distance sublevel lies in the viability kernel"
are Willems' theorems `storage_trace_le_of_nonpos_supply` and `sublevel_certifies_kernel`
applied to that system, not separate facts.

1. Abstract setting (`Distinguishability`, `IsNonExpansiveDPI`): `pairSystem`.
2. Base-norm vectors (`OperationalChannel`, `baseDist_vec_dpi`): `channelPairSystem`, an instance
   of 1, and the headlines `dpi_is_zero_supply_dissipativity`,
   `indistinguishable_stays_indistinguishable`.
3. Converse: zero-supply dissipativity of the pair system is exactly non-expansiveness.
4. Strict contraction by `c` gives supply `-(1 - c) * storage`; Willems' telescope then bounds the
   total distance summed along any run by the initial distance. A geometric bound `c ^ n` is not
   derived here: the Willems file has no theorem turning a supply proportional to storage into
   geometric decay (Base's `contractive_iter` proves it directly, outside Willems).
-/

namespace OperationalSpace.DPIAsDissipation

open OperationalSpace OperationalSpace.Willems

universe u v

/-! ## 1. The abstract pair system -/

/-- One step of a self-map applied to both components of a pair. -/
def pairStep {S : Type u} {U : Type v} (f : U → AdmissibleMap S S) (p : S × S) (u : U) : S × S :=
  ((f u).apply p.1, (f u).apply p.2)

/-- Every input is allowed. -/
def allInputs {X : Type u} {U : Type v} : X → U → Prop := fun _ _ => True

/-- The pair system of a non-expansive family: state `S × S`, input `U`, storage the
distinguishability of the pair, supply `0`. The dissipation field is the DPI hypothesis. -/
noncomputable def pairSystem {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) (hf : ∀ u, IsNonExpansiveDPI dS dS (f u)) :
    RelDissipative (S × S) U Unit :=
  RelDissipative.ofDet (pairStep f) (fun _ _ => ()) (fun p => dS.dist p.1 p.2) (fun _ _ => 0)
    (fun p u => sub_nonpos.mpr (hf u p.1 p.2))

theorem pairSystem_supply_nonpos {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) (hf : ∀ u, IsNonExpansiveDPI dS dS (f u)) :
    ∀ x u, allInputs x u →
      (pairSystem dS f hf).supplyRate u ((pairSystem dS f hf).out x u) ≤ 0 :=
  fun _ _ _ => le_rfl

/-- Distinguishability never increases along any finite trace of the pair process
(Willems' `storage_trace_le_of_nonpos_supply`). -/
theorem pair_dist_trace_le {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) (hf : ∀ u, IsNonExpansiveDPI dS dS (f u))
    {p p' : S × S} {us : List U}
    (htr : Generative.Trace ((pairSystem dS f hf).toProcess allInputs) p us p') :
    dS.dist p'.1 p'.2 ≤ dS.dist p.1 p.2 :=
  (pairSystem dS f hf).storage_trace_le_of_nonpos_supply
    (pairSystem_supply_nonpos dS f hf) htr

/-- The pairs within `ε` form a viability certificate for the guard "within `ε`"
(Willems' `sublevel_to_viability_certificate`). -/
theorem within_certificate {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) (hf : ∀ u, IsNonExpansiveDPI dS dS (f u)) (ε : ℝ) :
    Becoming.Viability.Certificate ((pairSystem dS f hf).toProcess allInputs)
      (fun q : S × S => dS.dist q.1 q.2 ≤ ε) (fun q : S × S => dS.dist q.1 q.2 ≤ ε) :=
  (pairSystem dS f hf).sublevel_to_viability_certificate ε
    (pairSystem_supply_nonpos dS f hf) (fun _ h => h)

/-- A pair within `ε` lies in the viability kernel of the guard "within `ε`"
(Willems' `sublevel_certifies_kernel`). -/
theorem within_stays_within {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) (hf : ∀ u, IsNonExpansiveDPI dS dS (f u)) (ε : ℝ)
    {p : S × S} (hp : dS.dist p.1 p.2 ≤ ε) :
    Becoming.Viability.Kernel ((pairSystem dS f hf).toProcess allInputs)
      (fun q : S × S => dS.dist q.1 q.2 ≤ ε) p :=
  (pairSystem dS f hf).sublevel_certifies_kernel ε
    (pairSystem_supply_nonpos dS f hf) (fun _ h => h) hp

/-! ## 2. Base-norm channels: the data-processing inequality as zero-supply dissipativity -/

section BaseNorm

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V} {U : Type v}

/-- A channel's linear map as a self-map of vectors. -/
def channelMap (Φ : U → OperationalChannel B B) (u : U) : AdmissibleMap V V := ⟨(Φ u).map⟩

/-- The pair system of a family of channels on vectors; its dissipation field is
`OperationalChannel.baseDist_vec_dpi`. -/
noncomputable def channelPairSystem (Φ : U → OperationalChannel B B) :
    RelDissipative (V × V) U Unit :=
  pairSystem B.toDistinguishability (channelMap Φ) (fun u x y => (Φ u).baseDist_vec_dpi x y)

/-- **A data-processing inequality is a zero-supply dissipation inequality.** For every family of
endo-channels there is a Willems system on pairs whose step applies the channel to both
components, whose storage is the base-norm distance and whose supply is zero. -/
theorem dpi_is_zero_supply_dissipativity (Φ : U → OperationalChannel B B) :
    ∃ C : RelDissipative (V × V) U Unit,
      (∀ p u p', C.step p u p' ↔ p' = ((Φ u).map p.1, (Φ u).map p.2)) ∧
      (∀ p, C.storage p = B.baseDist p.1 p.2) ∧
      (∀ u y, C.supplyRate u y = 0) :=
  ⟨channelPairSystem Φ, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Base-norm distance never increases along any trace of the channel pair process. -/
theorem channel_dist_trace_le (Φ : U → OperationalChannel B B)
    {p p' : V × V} {us : List U}
    (htr : Generative.Trace ((channelPairSystem Φ).toProcess allInputs) p us p') :
    B.baseDist p'.1 p'.2 ≤ B.baseDist p.1 p.2 :=
  pair_dist_trace_le _ _ _ htr

/-- **Indistinguishable stays indistinguishable.** A pair within `ε` in base-norm distance lies in
the viability kernel of the channel pair process for the guard "within `ε`". -/
theorem indistinguishable_stays_indistinguishable (Φ : U → OperationalChannel B B) (ε : ℝ)
    {p : V × V} (hp : B.baseDist p.1 p.2 ≤ ε) :
    Becoming.Viability.Kernel ((channelPairSystem Φ).toProcess allInputs)
      (fun q : V × V => B.baseDist q.1 q.2 ≤ ε) p :=
  within_stays_within _ _ _ ε hp

/-- The same on normalized states, by `OperationalChannel.isNonExpansiveDPI`. -/
noncomputable def statePairSystem (Φ : U → OperationalChannel B B) :
    RelDissipative (State B × State B) U Unit :=
  pairSystem B.stateDistinguishability (fun u => (Φ u).toAdmissibleMap)
    (fun u => (Φ u).isNonExpansiveDPI)

theorem state_indistinguishable_stays_indistinguishable (Φ : U → OperationalChannel B B) (ε : ℝ)
    {p : State B × State B} (hp : B.baseDist p.1.val p.2.val ≤ ε) :
    Becoming.Viability.Kernel ((statePairSystem Φ).toProcess allInputs)
      (fun q : State B × State B => B.baseDist q.1.val q.2.val ≤ ε) p :=
  within_stays_within _ _ _ ε hp

end BaseNorm

/-! ## 3. Converse: the join is exact

The forward direction is `pairSystem`; the backward direction reads the dissipation field of any
Willems system with this step, storage and zero supply. Both are short because the zero-supply
dissipation inequality of the pair system *is* the non-expansiveness inequality, rearranged. -/

theorem pair_dissipative_iff_nonExpansive {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) :
    (∃ C : RelDissipative (S × S) U Unit,
      (∀ p u p', C.step p u p' ↔ p' = pairStep f p u) ∧
      (∀ p, C.storage p = dS.dist p.1 p.2) ∧
      (∀ u y, C.supplyRate u y = 0)) ↔
    ∀ u, IsNonExpansiveDPI dS dS (f u) := by
  constructor
  · rintro ⟨C, hstep, hstor, hsup⟩ u x y
    have h := C.dissipative (x, y) u (pairStep f (x, y) u) ((hstep _ _ _).mpr rfl)
    rw [hstor, hstor, hsup] at h
    exact sub_nonpos.mp h
  · intro hf
    exact ⟨pairSystem dS f hf, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩

/-! ## 4. Strict contraction: supply proportional to storage -/

/-- A `c`-contracting family gives a pair system whose output is the current distance and whose
supply is `-(1 - c)` times it. -/
noncomputable def contractingPairSystem {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) (c : ℝ) (hf : ∀ u, IsContractiveMap dS dS c (f u)) :
    RelDissipative (S × S) U ℝ :=
  RelDissipative.ofDet (pairStep f) (fun p _ => dS.dist p.1 p.2) (fun p => dS.dist p.1 p.2)
    (fun _ y => -(1 - c) * y)
    (fun p u => by
      have h := hf u p.1 p.2
      show dS.dist ((f u).apply p.1) ((f u).apply p.2) - dS.dist p.1 p.2 ≤
        -(1 - c) * dS.dist p.1 p.2
      linarith)

/-- Along any run of the contracting pair process, `(1 - c)` times the distance summed over the
first `n` steps is at most the initial distance (Willems' `run_dissipation_telescope`). -/
theorem contracting_summed_dist_le {S : Type u} {U : Type v} (dS : Distinguishability S)
    (f : U → AdmissibleMap S S) (c : ℝ) (hf : ∀ u, IsContractiveMap dS dS c (f u))
    (r : Becoming.Run ((contractingPairSystem dS f c hf).toProcess allInputs)) (n : Nat) :
    (1 - c) * ∑ k ∈ Finset.range n, dS.dist (r.state k).1 (r.state k).2 ≤
      dS.dist (r.state 0).1 (r.state 0).2 := by
  have h := (contractingPairSystem dS f c hf).run_dissipation_telescope r n
  have hn := dS.dist_nonneg (r.state n).1 (r.state n).2
  change dS.dist (r.state n).1 (r.state n).2 - dS.dist (r.state 0).1 (r.state 0).2 ≤
    ∑ k ∈ Finset.range n, -(1 - c) * dS.dist (r.state k).1 (r.state k).2 at h
  rw [← Finset.mul_sum] at h
  linarith

end OperationalSpace.DPIAsDissipation

#print axioms OperationalSpace.DPIAsDissipation.dpi_is_zero_supply_dissipativity
#print axioms OperationalSpace.DPIAsDissipation.indistinguishable_stays_indistinguishable
#print axioms OperationalSpace.DPIAsDissipation.channel_dist_trace_le
#print axioms OperationalSpace.DPIAsDissipation.state_indistinguishable_stays_indistinguishable
#print axioms OperationalSpace.DPIAsDissipation.pair_dissipative_iff_nonExpansive
#print axioms OperationalSpace.DPIAsDissipation.within_certificate
#print axioms OperationalSpace.DPIAsDissipation.contracting_summed_dist_le
