import Dao.Analysis.Synthesis
import Dao.Alignment.Mechanistic
import Dao.Core.ScaleUnit

namespace SpineRoundThree
open Dao.Analysis.Probability Dao.Analysis.Synthesis
open scoped BigOperators

def Mixed {Ω : Type*} [Fintype Ω] (w : ℝ) (B Q P : FinDist Ω) : Prop :=
  ∀ o, P.w o = (1 - w) * B.w o + w * Q.w o

theorem mixedKl {Ω : Type*} [Fintype Ω] {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {B Q₁ Q₀ P₁ P₀ : FinDist Ω} (h₁ : Mixed w B Q₁ P₁) (h₀ : Mixed w B Q₀ P₀)
    (hQ : AbsCont Q₁ Q₀) : klDiv P₁ P₀ ≤ w * klDiv Q₁ Q₀ := by
  unfold klDiv klDivFinset
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  let b := (1 - w) * B.w o
  let u : Bool → ℝ := fun i => if i then w * Q₁.w o else b
  let v : Bool → ℝ := fun i => if i then w * Q₀.w o else b
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hw1) (B.nonneg o)
  have hu : ∀ i ∈ Finset.univ, 0 ≤ u i := by
    intro i _
    cases i
    · exact hb
    · exact mul_nonneg hw.le (Q₁.nonneg o)
  have hv : ∀ i ∈ Finset.univ, 0 ≤ v i := by
    intro i _
    cases i
    · exact hb
    · exact mul_nonneg hw.le (Q₀.nonneg o)
  have hs : ∀ i ∈ Finset.univ, v i = 0 → u i = 0 := by
    intro i _ hi
    cases i
    · exact hi
    · exact mul_eq_zero.mpr (Or.inr (hQ o ((mul_eq_zero.mp hi).resolve_left hw.ne')))
  have h := logSumIneq Finset.univ u v hu hv hs
  simp [u, v, add_comm] at h
  rw [h₁ o, h₀ o]
  change (b + w * Q₁.w o) * _ ≤ _
  calc
    _ ≤ (w * Q₁.w o) * (Real.log (w * Q₁.w o) - Real.log (w * Q₀.w o)) := by
      simpa only [add_comm] using h
    _ = _ := by
      by_cases hz : Q₁.w o = 0
      · simp [hz]
      · have hz₀ : Q₀.w o ≠ 0 := fun e => hz (hQ o e)
        rw [Real.log_mul hw.ne' hz, Real.log_mul hw.ne' hz₀]
        ring

theorem mixedAc {Ω : Type*} [Fintype Ω] {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {B Q₁ Q₀ P₁ P₀ : FinDist Ω} (h₁ : Mixed w B Q₁ P₁) (h₀ : Mixed w B Q₀ P₀)
    (hQ : AbsCont Q₁ Q₀) : AbsCont P₁ P₀ := by
  intro o ho
  rw [h₀ o] at ho
  have hb := mul_nonneg (sub_nonneg.mpr hw1) (B.nonneg o)
  have hq := mul_nonneg hw.le (Q₀.nonneg o)
  have z : w * Q₀.w o = 0 := by linarith
  rw [h₁ o, hQ o ((mul_eq_zero.mp z).resolve_left hw.ne'), mul_zero, add_zero]
  linarith

theorem stopNonneg {Act Obs : Type} [Fintype Obs] (P : Act → FinDist Obs)
    (test : SeqTest Act Obs) (n : ℕ) (h : List Obs) : 0 ≤ expectedStop P test h n := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    rw [expectedStopSucc]
    split
    · exact le_rfl
    · exact add_nonneg zero_le_one (Finset.sum_nonneg (fun o _ =>
        mul_nonneg ((P (test.act h)).nonneg o) (ih (o :: h))))

theorem mixedWald {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (B Q₁ Q₀ P₁ P₀ : Act → FinDist Obs)
    (h₁ : ∀ a, Mixed w (B a) (Q₁ a) (P₁ a))
    (h₀ : ∀ a, Mixed w (B a) (Q₀ a) (P₀ a)) (hQ : ActionAbsCont Q₁ Q₀)
    (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar) (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hD : 0 < maxActionKl Q₁ Q₀) :
    binaryKl (1 - βBar) αBar / (w * maxActionKl Q₁ Q₀) ≤ expectedStop P₁ test [] T := by
  have hP : ActionAbsCont P₁ P₀ := fun a =>
    mixedAc hw hw1 (h₁ a) (h₀ a) (hQ a)
  have hDP : 0 < maxActionKl P₁ P₀ := by
    apply lt_of_le_of_ne (maxActionKlNonneg P₁ P₀ hP)
    intro he
    have eq := (maxActionKlEqZeroIff P₁ P₀ hP).mp he.symm
    apply hD.ne'
    apply (maxActionKlEqZeroIff Q₁ Q₀ hQ).mpr
    intro a
    apply FinDist.ext
    intro o
    have ho := congrArg (fun p : FinDist Obs => p.w o) (eq a)
    change (P₁ a).w o = (P₀ a).w o at ho
    rw [h₁ a o, h₀ a o] at ho
    exact mul_left_cancel₀ hw.ne' (add_left_cancel ho)
  have bound : maxActionKl P₁ P₀ ≤ w * maxActionKl Q₁ Q₀ := by
    exact Finset.sup'_le Finset.univ_nonempty (actionKl P₁ P₀) fun a _ =>
      (mixedKl hw hw1 (h₁ a) (h₀ a) (hQ a)).trans
        (mul_le_mul_of_nonneg_left (actionKlLeMaxActionKl Q₁ Q₀ a) hw.le)
  have old := waldChernoffLowerBound P₁ P₀ hP test T hα hβ hsum hDP
  exact (div_le_iff₀ (mul_pos hw hD)).mpr (((div_le_iff₀ hDP).mp old).trans
    (mul_le_mul_of_nonneg_left bound (stopNonneg P₁ test T [])))

#print axioms mixedKl
#print axioms mixedWald
end SpineRoundThree

namespace SpineRoundThree
open Dao.Analysis.Probability Dao.Analysis.Synthesis
open Dao.Alignment.Mechanistic Dao.Learning.AttentionAndICL

theorem commonsWeightFactor (N : ℕ) (sH sB : ℝ) :
    softmaxWeight (attentionCommonsScores N sH sB) 0 *
      (1 + (N : ℝ) * Real.exp (sB - sH)) = 1 := by
  have hsum : ∑ i : Fin (N+1), Real.exp (attentionCommonsScores N sH sB i) =
      Real.exp sH + (N : ℝ) * Real.exp sB := by
    rw [Fin.sum_univ_succ]
    simp [attentionCommonsScores, nsmul_eq_mul]
  have hden : 0 < Real.exp sH + (N : ℝ) * Real.exp sB := by positivity
  rw [softmaxWeight, hsum, Real.exp_sub]
  have hh : attentionCommonsScores N sH sB 0 = sH := if_pos rfl
  rw [hh]
  field_simp [hden.ne', (Real.exp_pos sH).ne']

theorem attentionMixtureWald
    (N : ℕ) (sH sB : ℝ)
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (B Q₁ Q₀ P₁ P₀ : Act → FinDist Obs)
    (h₁ : ∀ a, Mixed (softmaxWeight (attentionCommonsScores N sH sB) 0) (B a) (Q₁ a) (P₁ a))
    (h₀ : ∀ a, Mixed (softmaxWeight (attentionCommonsScores N sH sB) 0) (B a) (Q₀ a) (P₀ a))
    (hQ : ActionAbsCont Q₁ Q₀) (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar) (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hD : 0 < maxActionKl Q₁ Q₀) :
    (1 + (N : ℝ) * Real.exp (sB - sH)) * (binaryKl (1 - βBar) αBar / maxActionKl Q₁ Q₀)
      ≤ expectedStop P₁ test [] T := by
  let w := softmaxWeight (attentionCommonsScores N sH sB) 0
  let factor := 1 + (N : ℝ) * Real.exp (sB - sH)
  have hw : 0 < w := softmaxWeightPos (Nat.succ_le_succ (Nat.zero_le N)) _ _
  have hw1 : w ≤ 1 := softmaxWeightLeOne (Nat.succ_le_succ (Nat.zero_le N)) _ _
  have inv : w * factor = 1 := commonsWeightFactor N sH sB
  have factorEq : factor = 1 / w := (eq_div_iff hw.ne').mpr ((mul_comm factor w).trans inv)
  change factor * _ ≤ _
  calc
    _ = binaryKl (1 - βBar) αBar / (w * maxActionKl Q₁ Q₀) := by
      rw [factorEq]
      ring
    _ ≤ _ := mixedWald hw hw1 B Q₁ Q₀ P₁ P₀ h₁ h₀ hQ test T hα hβ hsum hD

#print axioms attentionMixtureWald
end SpineRoundThree


-- Verbatim positive pipeline from the reviewed scratch, for application below.
namespace PillarsScratch

open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.ScaleUnit

universe u v w

section Pipeline

variable {S : Type u} {A : Type v} {Q : Type w}

/-- Three premises, three jobs.
`hInv` (P2): the readable floor is kept by every step (what a pooled budget gives).
`hLive` (P3): at every floor state some joint step exists (what gluing gives).
`hExact` (P1): the window is an exact projection.
Conclusion: continued operation inside the floor, both below and above the window. -/
theorem persistencePipeline {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)
    (floor : Q → Prop)
    (hInv : ∀ s a t, P.step s a t → floor (q s) → floor (q t))
    (hLive : ∀ s, floor (q s) → ∃ a t, P.step s a t)
    (s : S) (h0 : floor (q s)) :
    ViabilityKernel P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) s ∧
    ViabilityKernel Qp (fun z => floor z ∧ ∃ a r, Qp.step z a r) (q s) :=
  have hMicro : ViabilityKernel P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) s :=
    ViabilityCert.kernel (K := fun x => floor (q x))
      ⟨fun x hx => ⟨hx, hLive x hx⟩, fun x a y hStep hx => hInv x a y hStep hx⟩ h0
  have hTr := (localExactIffTraceExact (P := P) (Q := Qp) (q := q)).mp hExact
  ⟨hMicro,
   fun r ⟨w, tr⟩ =>
     match (hTr s w r).mp tr with
     | ⟨t, trP, hq⟩ =>
       match hMicro t ⟨w, trP⟩ with
       | ⟨hFloor, a, t', hStep⟩ =>
         Eq.subst (motive := fun z => floor z ∧ ∃ a r, Qp.step z a r) hq
           ⟨hFloor, a, q t', (hExact t a (q t')).mpr ⟨t', hStep, rfl⟩⟩⟩

end Pipeline
end PillarsScratch

namespace SpineRoundThree
open Dao.Core.Unfolding Dao.Core.Persistence Dao.Core.Observation Dao.Core.ScaleUnit
universe u v w

def CanStep {S : Type u} {A : Type v} (P : Process S A) (s : S) := ∃ a t, P.step s a t

theorem readableLiveKernelsIff {S : Type u} {A : Type v} {Z : Type w}
    (P : Process S A) (q : S → Z) :
    (∀ g : Z → Prop, Closed (fun s t => q s = q t)
      (ViabilityKernel P (fun x => g (q x) ∧ CanStep P x))) ↔
    (∀ s t, q s = q t → ViabilityKernel P (CanStep P) s →
      ∀ v, Reach P t v → CanStep P v ∧ ∃ u, Reach P s u ∧ q u = q v) := by
  constructor
  · intro h s t eq live v tr
    let g := fun z => ∃ u, Reach P s u ∧ q u = z
    have ks : ViabilityKernel P (fun x => g (q x) ∧ CanStep P x) s :=
      fun x path => ⟨⟨x, path, rfl⟩, live x path⟩
    have kv := h g s ks t eq v tr
    exact ⟨kv.2, kv.1⟩
  · intro h g s ks t eq v tr
    obtain ⟨can, u, path, eu⟩ := h s t eq (fun x p => (ks x p).2) v tr
    exact ⟨Eq.subst (motive := g) eu (ks u path).1, can⟩

-- A direction is agreed globally. False donates at the left site, true at the right.
def locMove : Bool → Nat → Nat → Prop
  | false, n, m => n = m + 1
  | true,  n, m => m = n + 1

def flux : Process (Nat × Nat) Unit where
  step s _ t := ∃ d : Bool, locMove d s.1 t.1 ∧ locMove (!d) s.2 t.2

def total (s : Nat × Nat) := s.1 + s.2

def fluxAtlas (s : Nat × Nat) : HorizonAtlas Bool Unit (Bool × (Nat × Nat)) where
  covers _ _ := True
  admissible k g := match k with
    | false => locMove (g ()).1 s.1 (g ()).2.1
    | true  => locMove (!(g ()).1) s.2 (g ()).2.2

theorem commonMove (s : Nat × Nat) : GlobalSection (fluxAtlas s) ↔ ∃ t, flux.step s () t := by
  constructor
  · intro ⟨g, h⟩
    exact ⟨(g ()).2, (g ()).1, h false, h true⟩
  · intro ⟨t, d, hl, hr⟩
    exact ⟨fun _ => (d, t), fun k => by cases k <;> assumption⟩

theorem fluxSection {s : Nat × Nat} (room : 0 < total s) : GlobalSection (fluxAtlas s) := by
  apply (commonMove s).mpr
  obtain ⟨l,r⟩ := s
  cases l with
  | zero =>
    cases r with
    | zero => exact (Nat.lt_irrefl 0 room).elim
    | succ r => exact ⟨(1,r), true, rfl, rfl⟩
  | succ l => exact ⟨(l,r+1), false, rfl, rfl⟩

theorem fluxBalance {s t : Nat × Nat} (h : flux.step s () t) :
    0 < total s ∧ total t = total s := by
  obtain ⟨d, hl, hr⟩ := h
  cases d with
  | false =>
    change s.1 = t.1 + 1 at hl
    change t.2 = s.2 + 1 at hr
    unfold total
    rw [hl, hr, Nat.succ_add]
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  | true =>
    change t.1 = s.1 + 1 at hl
    change s.2 = t.2 + 1 at hr
    unfold total
    rw [hl, hr, Nat.succ_add]
    exact ⟨Nat.zero_lt_succ _, rfl⟩

-- Keep an observable clock computed from the balances, so that a macro step is never a stutter.
def phase : Nat → Bool
  | 0 => false
  | n+1 => !(phase n)

def visible (s : Nat × Nat) := (total s, phase s.1)

theorem fluxParity {s t : Nat × Nat} (h : flux.step s () t) :
    phase t.1 = !(phase s.1) := by
  obtain ⟨d, hl, _⟩ := h
  cases d with
  | false =>
    change s.1 = t.1 + 1 at hl
    rw [hl]
    change phase t.1 = !(!(phase t.1))
    cases phase t.1 <;> rfl
  | true =>
    change t.1 = s.1 + 1 at hl
    exact congrArg phase hl

def pool : Process (Nat × Bool) Unit where
  step n _ m := 0 < n.1 ∧ m = (n.1, !n.2)

theorem fluxExact (s : Nat × Nat) (a : Unit) (m : Nat × Bool) :
    pool.step (visible s) a m ↔ ∃ t, flux.step s a t ∧ visible t = m := by
  constructor
  · intro ⟨hp, hm⟩
    obtain ⟨t, e⟩ := (commonMove s).mp (fluxSection hp)
    have val : visible t = (total s, !(phase s.1)) := Prod.ext (fluxBalance e).2 (fluxParity e)
    exact ⟨t, e, val.trans hm.symm⟩
  · intro ⟨t, e, hm⟩
    have val : visible t = (total s, !(phase s.1)) := Prod.ext (fluxBalance e).2 (fluxParity e)
    exact ⟨(fluxBalance e).1, hm.symm.trans val⟩

theorem fluxPipeline (s : Nat × Nat) (h0 : 0 < total s) :
    ViabilityKernel flux (fun x => 0 < total x ∧ CanStep flux x) s ∧
    ViabilityKernel pool (fun n => 0 < n.1 ∧ CanStep pool n) (visible s) :=
  PillarsScratch.persistencePipeline fluxExact (fun n => 0 < n.1)
    (fun _ _ _ e hs => Eq.subst (motive := fun n => 0 < n) (fluxBalance e).2.symm hs)
    (fun x hx => match (commonMove x).mp (fluxSection hx) with | ⟨t, e⟩ => ⟨(), t, e⟩)
    s h0

#print axioms readableLiveKernelsIff
#print axioms fluxPipeline
end SpineRoundThree

namespace SpineRoundThree
open Dao.Core.Unfolding Dao.Core.Persistence Dao.Core.Composition Dao.Core.Arithmetic

def tick : Process Nat Unit where
  step n _ m := m = n+1

theorem allTicks : ∀ n, Reach tick 0 n
  | 0 => Reach.refl tick 0
  | n+1 => Reach.trans (allTicks n) (Reach.ofStep (a := ()) rfl)

theorem failureExtractionImpliesMarkov
    (extract : ∀ f : Nat → Bool,
      (¬ ViabilityKernel tick (fun n => f n = false ∧ CanStep tick n) 0) →
      ∃ n, Reach tick 0 n ∧ (f n ≠ false ∨ ¬ CanStep tick n)) :
    ∀ f : Nat → Bool, (¬¬ ∃ n, f n = true) → ∃ n, f n = true := by
  intro f hn
  have hk : ¬ ViabilityKernel tick (fun n => f n = false ∧ CanStep tick n) 0 :=
    fun k => hn (fun ⟨i, hi⟩ => Bool.noConfusion ((k i (allTicks i)).1.symm.trans hi))
  obtain ⟨n, _, h | h⟩ := extract f hk
  · cases e : f n with
    | false => exact (h e).elim
    | true => exact ⟨n, e⟩
  · exact (h ⟨(), n+1, rfl⟩).elim

theorem shortConcurrentFloor (pool : ReservePool) (d₁ d₂ : Nat)
    (hFloorPos : 0 < pool.floor)
    (hSingle₁ : pool.floor + d₁ ≤ pool.storage + pool.supply)
    (hSingle₂ : pool.floor + d₂ ≤ pool.storage + pool.supply)
    (hConcExceeds : pool.storage + pool.supply < pool.floor + (d₁ + d₂)) :
    pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage ∧
    pool.floor ≤ ReservePool.step pool.supply d₂ pool.storage ∧
    pool.concurrentStep d₁ d₂ < pool.floor :=
  ⟨ReservePool.singleStepPreservesFloor hSingle₁, ReservePool.singleStepPreservesFloor hSingle₂,
   Nat.lt_of_not_ge (fun safe => (Nat.not_le_of_lt hConcExceeds) ((positiveFloor hFloorPos).mp safe))⟩

#print axioms failureExtractionImpliesMarkov
#print axioms shortConcurrentFloor
end SpineRoundThree
