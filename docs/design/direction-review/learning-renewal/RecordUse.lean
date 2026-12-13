import LaterChoice
import OtherUse

/-!
Generic characterization of withdrawal-adaptation (`LaterChoice.CanAdapt`) and
feasibility-reporting (`LaterChoice.CanReport`) for any family of stripped records
(`OtherUse.Record`) behind an arbitrary reading `read : I → M`, transported to
families of learned records via a single function equality.
-/

namespace RecordUse

open LaterChoice OtherUse
open Support (Mask)

/-- A mask `x` is acceptable for `recipes i` above `c` iff `c ⊆ x` and the record responds. -/
abbrev acceptable {I : Type} (recipes : I → Record) (c : Support.Mask)
    (i : I) (x : Support.Mask) : Prop :=
  c ⊆ x ∧ responds (recipes i) x = true

private theorem coversIffSub (c : Support.Mask) (r s : Record) :
    covers c r s = true ↔
      ∀ x, (c ⊆ x ∧ responds r x = true) → (c ⊆ x ∧ responds s x = true) :=
  (coversIff c r s).trans
    ⟨fun h x ⟨hc, hr⟩ => ⟨hc, h x hc hr⟩, fun h x hc hr => (h x ⟨hc, hr⟩).2⟩

/-- Over finite `I`, adapting to arbitrary mask withdrawals holds iff every pair sharing a
reading has one record covering the other above `c`. -/
theorem adaptIff {I M : Type} [Finite I] (read : I → M) (recipes : I → Record) (c : Support.Mask) :
    CanAdapt read (acceptable recipes c) ↔
      ∀ i j, read i = read j →
        covers c (recipes i) (recipes j) = true ∨ covers c (recipes j) (recipes i) = true := by
  rw [adaptIffNested]
  simp only [acceptable, coversIffSub]

/-- Reporting a permitted acceptable mask or certifying none exists holds iff every pair
sharing a reading mutually covers each other above `c` (no finiteness needed). -/
theorem reportIff {I M : Type} (read : I → M) (recipes : I → Record) (c : Support.Mask) :
    CanReport read (acceptable recipes c) ↔
      ∀ i j, read i = read j →
        covers c (recipes i) (recipes j) = true ∧ covers c (recipes j) (recipes i) = true := by
  rw [reportIffEqual]
  simp only [acceptable, coversIffSub, iff_iff_implies_and_implies, forall_and]

/-- For any family of additive response functions with per-index supports `ts i` and bounds
`u i`, acceptability of the learned stripped records equals actual positivity above `c`. -/
theorem acceptableLearnedEq {I : Type}
    (f : I → Support.Mask → Nat) (ts : I → List Support.Term) (u : I → Support.Mask)
    (c : Support.Mask)
    (hf : ∀ i x, f i x = Support.read (ts i) x) (hu : ∀ i, ∀ t ∈ ts i, t.support ⊆ u i) :
    acceptable (fun i => keep (Support.learn (f i) (u i))) c =
      fun i x => c ⊆ x ∧ 0 < f i x := by
  funext i x
  exact propext (and_congr_right fun _ => by
    rw [recorded, (Support.recover (ts i) (f i) (u i) (hf i) (hu i)).values, ← hf i])

/-- Adaptation for actual positive responses above `c` reduces to pairwise coverage of the
learned stripped records on each fibre of `read`. -/
theorem learnedAdaptIff {I M : Type} [Finite I] (read : I → M) (f : I → Support.Mask → Nat)
    (ts : I → List Support.Term) (u : I → Support.Mask) (c : Support.Mask)
    (hf : ∀ i x, f i x = Support.read (ts i) x) (hu : ∀ i, ∀ t ∈ ts i, t.support ⊆ u i) :
    CanAdapt read (fun i x => c ⊆ x ∧ 0 < f i x) ↔
      ∀ i j, read i = read j →
        covers c (keep (Support.learn (f i) (u i))) (keep (Support.learn (f j) (u j))) = true ∨
        covers c (keep (Support.learn (f j) (u j))) (keep (Support.learn (f i) (u i))) = true := by
  rw [← acceptableLearnedEq f ts u c hf hu, adaptIff]

/-- Reporting for actual positive responses above `c` reduces to mutual coverage of the
learned stripped records on each fibre of `read`. -/
theorem learnedReportIff {I M : Type} (read : I → M) (f : I → Support.Mask → Nat)
    (ts : I → List Support.Term) (u : I → Support.Mask) (c : Support.Mask)
    (hf : ∀ i x, f i x = Support.read (ts i) x) (hu : ∀ i, ∀ t ∈ ts i, t.support ⊆ u i) :
    CanReport read (fun i x => c ⊆ x ∧ 0 < f i x) ↔
      ∀ i j, read i = read j →
        covers c (keep (Support.learn (f i) (u i))) (keep (Support.learn (f j) (u j))) = true ∧
        covers c (keep (Support.learn (f j) (u j))) (keep (Support.learn (f i) (u i))) = true := by
  rw [← acceptableLearnedEq f ts u c hf hu, reportIff]

/-- Two-history specialization (`read : Bool → Unit`) for arbitrary records `r, s`. -/
theorem twoHistory (r s : Record) (c : Support.Mask) :
    let read : Bool → Unit := fun _ => ()
    let recipes : Bool → Record := fun b => if b then s else r
    (CanAdapt read (acceptable recipes c) ↔ covers c r s = true ∨ covers c s r = true) ∧
    (CanReport read (acceptable recipes c) ↔ covers c r s = true ∧ covers c s r = true) := by
  have hRefl (t : Record) : covers c t t = true := (coversIff c t t).mpr fun _ _ h => h
  dsimp only
  rw [adaptIff, reportIff]
  refine ⟨⟨fun h => h false true rfl, fun h i j _ => ?_⟩,
          ⟨fun h => h false true rfl, fun h i j _ => ?_⟩⟩
  · cases i <;> cases j <;> simp [hRefl, h, or_comm]
  · cases i <;> cases j <;> simp [hRefl, h]

/-- Name one recorded term, up to order and repetition of its coordinates.
The whole mask may work for unrelated reasons in different histories. -/
def term (r : Record) (t : Mask) := ∃ s ∈ r, s ⊆ t ∧ t ⊆ s

def named {I : Type} (r : I → Record) (c : Mask) (i : I) (p : Mask × Mask) :=
  c ⊆ p.1 ∧ p.2 ⊆ p.1 ∧ term (r i) p.2

/-- For each possible message, challenge just the supports in one member
of each subfamily, extended by the guaranteed coordinates. Both the mask
and the disclosed term must be chosen without seeing the hidden history. -/
theorem nameIff {I M : Type} (read : I → M) (r : I → Record) (c : Mask) :
    CanCarry read (acceptable r c) Prod.fst (named r c) ↔
      ∀ m (U : I → Prop), (∃ i, U i) → (∀ i, U i → read i = m) →
        ∃ i, U i ∧ ∀ b ∈ r i, ∃ t : Mask, t ⊆ b ++ c ∧ ∀ j, U j → term (r j) t := by
  rw [carryIff]
  constructor
  · intro h m U ne same
    obtain ⟨i, hi, all⟩ := h m U ne same
    refine ⟨i, hi, fun b hb => ?_⟩
    have ok : acceptable r c i (b ++ c) :=
      ⟨fun _ e => List.mem_append.mpr (.inr e),
        (respondsIff _ _).mpr ⟨b, hb, fun _ e => List.mem_append.mpr (.inl e)⟩⟩
    obtain ⟨⟨x,t⟩, (hx : x = b ++ c), works⟩ := all _ ok
    subst x
    exact ⟨t, (works i hi).2.1, fun j hj => (works j hj).2.2⟩
  · intro h m U ne same
    obtain ⟨i, hi, all⟩ := h m U ne same
    refine ⟨i, hi, fun x ⟨hc, hit⟩ => ?_⟩
    obtain ⟨b, hb, sub⟩ := (respondsIff _ _).mp hit
    obtain ⟨t, ht, works⟩ := all b hb
    exact ⟨(x,t), rfl, fun j hj =>
      ⟨hc, fun _ e => (List.mem_append.mp (ht e)).elim (sub ·) (hc ·), works j hj⟩⟩

#print axioms adaptIff
#print axioms reportIff
#print axioms acceptableLearnedEq
#print axioms learnedAdaptIff
#print axioms learnedReportIff
#print axioms twoHistory
#print axioms nameIff

end RecordUse
