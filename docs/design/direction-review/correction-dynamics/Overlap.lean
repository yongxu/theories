import PaidExperiment

/-!
Exact error cost for moving menus, including histories which identify
a world. No information budget or common-support assumption is needed.
A removed world is one in which we allow an error on this record.
-/
namespace Correction
open Dao.Analysis.Probability Filter Topology
noncomputable section
open Classical

variable {I H R : Type}

def Hits (ok : I → R → Prop) (d : Finset I) :=
  ∀ u, Minimal ok u → ∃ i ∈ u, i ∈ d

variable [Fintype I]

theorem hitsIff (ok : I → R → Prop) (d : Finset I) :
    Hits ok d ↔ ∃ a, ∀ i, i ∉ d → ok i a := by
  constructor
  · intro touch
    let left := Finset.univ.filter fun i => i ∉ d
    have valid : ¬ Conflict ok left := by
      intro h
      obtain ⟨u,sub,bad⟩ := (containsMinimal ..).mp h
      obtain ⟨i,hi,mem⟩ := touch u bad
      exact (Finset.mem_filter.mp (sub hi)).2 mem
    obtain ⟨a,all⟩ := not_not.mp valid
    exact ⟨a,fun i h => all i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  · rintro ⟨a,all⟩ u bad
    by_contra! no
    exact bad.1 ⟨a,fun i hi => all i (no i hi)⟩

def failures (ok : I → H → R → Prop) (d : H → R) (z : H) :=
  Finset.univ.filter fun i => Wrong ok d i z

theorem hits (ok : I → H → R → Prop) (d : H → R) (z : H) :
    Hits (fun i => ok i z) (failures ok d z) := by
  apply (hitsIff ..).mpr
  exact ⟨d z,fun i h => by simpa [failures, Wrong] using h⟩

variable [Fintype H]

def weight (p : I → FinDist (Option H)) (cut : H → Finset I) :=
  ∑ z, ∑ i ∈ cut z, (p i).w (some z)

theorem exactWeight (p : I → FinDist (Option H)) (ok : I → H → R → Prop) (d : H → R) :
    (∑ i, mass (p i) (Wrong ok d i)) = weight p (failures ok d) := by
  unfold weight mass failures
  simp only [Fintype.sum_option,mark,mul_zero,zero_add,Finset.sum_filter,
    mul_ite,mul_one]
  exact Finset.sum_comm

theorem implement (p : I → FinDist (Option H)) (ok : I → H → R → Prop)
    (cut : H → Finset I) (touch : ∀ z, Hits (fun i => ok i z) (cut z)) :
    ∃ d : H → R, (∑ i, mass (p i) (Wrong ok d i)) ≤ weight p cut := by
  choose d chosen using fun z => (hitsIff _ _).mp (touch z)
  refine ⟨d,?_⟩
  rw [exactWeight]
  apply Finset.sum_le_sum
  intro z _
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (p i).nonneg _)
  intro i bad
  by_contra no
  exact (Finset.mem_filter.mp bad).2 (chosen z i no)

/-- The exact finite cost, with a record-dependent incidence relation.
A world outside the support of z can be removed there at zero price. -/
theorem costIff (p : I → FinDist (Option H)) (ok : I → H → R → Prop) (r : ℝ) :
    (∃ d, (∑ i, mass (p i) (Wrong ok d i)) ≤ r) ↔
    ∃ cut, (∀ z, Hits (fun i => ok i z) (cut z)) ∧ weight p cut ≤ r := by
  constructor
  · rintro ⟨d,h⟩
    rw [exactWeight] at h
    exact ⟨_,hits ok d,h⟩
  · rintro ⟨cut,touch,h⟩
    obtain ⟨d,e⟩ := implement p ok cut touch
    exact ⟨d,e.trans h⟩

namespace Experiment
variable {A : Type} {Z D : ℕ → Type} [∀ n, Fintype (Z n)] (e : Experiment I A Z)

/-- Full-support and risk assumptions can be dropped if one measures
the weight needed to hit the actual conflicts instead of their presence. -/
theorem overlapIff (live : ∀ i, e.Persists i) (ok : ∀ n, I → Z n → D n → Prop) :
    (∃ d : ∀ n, Z n → D n, ∀ i, Tendsto (fun n =>
        e.givenLive i n (Wrong (ok n) (d n) i)) atTop (𝓝 0)) ↔
    ∃ cut : ∀ n, Z n → Finset I,
      (∀ n z, Hits (fun i => ok n i z) (cut n z)) ∧
        Tendsto (fun n => weight (fun i => e.records i n) (cut n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨d,win⟩
    refine ⟨fun n => failures (ok n) (d n),fun n => hits _ _,?_⟩
    have small (i) := (e.conditional (live i)
      (fun n => Wrong (ok n) (d n) i)).mp (win i)
    simpa only [exactWeight,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => small i)
  · rintro ⟨cut,touch,lim⟩
    choose d le using fun n =>
      implement (fun i => e.records i n) (ok n) (cut n) (touch n)
    refine ⟨d,fun i => (e.conditional (live i)
      (fun n => Wrong (ok n) (d n) i)).mpr ?_⟩
    refine squeeze_zero (fun _ => massNonneg ..) (fun n => ?_) lim
    exact le_trans (Finset.single_le_sum (fun j _ => massNonneg (e.records j n) (Wrong (ok n) (d n) j))
      (Finset.mem_univ i)) (le n)

end Experiment
end

#print axioms hitsIff
#print axioms hits
#print axioms exactWeight
#print axioms implement
#print axioms costIff
#print axioms Experiment.overlapIff
end Correction
