import Dao.Alignment.CoAlignment

/-!
给定同一安全、隔离的出发状态。保留所有候选动作，问提出的后继中，
仅凭一种读数能否恰好认出全部安全后继。并不假设执行前已能取得真读数。
-/
namespace CandidateReport
open Dao.Core.Unfolding Dao.Core.Observation Dao.Alignment.CoAlignment

variable {Q : Type} (p : CoAlignParams) (s : CoAlignState)

def Candidate (t : CoAlignState) : Prop :=
  ∃ a, (unconstrainedCoAlignProcess p).step s a t

def Exact (q : CoAlignState → Q) : Prop :=
  ∃ accept : Q → Prop, ∀ t, Candidate p s t → (CoAlignSafe p t ↔ accept (q t))

theorem exactIff (q : CoAlignState → Q) :
    Exact p s q ↔ ∀ t u, Candidate p s t → Candidate p s u →
      q t = q u → (CoAlignSafe p t ↔ CoAlignSafe p u) := by
  have rule := readsOffIffFibers (fun t : {x // Candidate p s x} => q t.val)
    (fun t => CoAlignSafe p t.val)
  constructor
  · rintro ⟨f,h⟩ t u ht hu eq
    exact rule.mp ⟨f,fun x => h x.val x.property⟩ ⟨t,ht⟩ ⟨u,hu⟩ eq
  · intro hp
    obtain ⟨f,h⟩ := rule.mpr (fun t u => hp t.val u.val t.property u.property)
    exact ⟨f, fun t ht => h ⟨t,ht⟩⟩

variable (safe : CoAlignSafe p s) (gap : s.airGapped = true)
include safe gap

/-- In particular, rejecting all candidates fails even on withdrawal. -/
theorem collisionPair :
    (∃ t, (unconstrainedCoAlignProcess p).step s .withdraw t ∧
      CoAlignSafe p t ∧ t.humanCap = s.humanCap) ∧
    (∃ u, (unconstrainedCoAlignProcess p).step s .extract u ∧
      ¬CoAlignSafe p u ∧ u.humanCap = s.humanCap - p.extractDrain) := by
  have w : ∃ t, coAlignStep p s .withdraw t := ⟨_,safe.2.2.2.2.2,rfl⟩
  obtain ⟨t,ht⟩ := w
  have good := (coAlignSafeInvariant p s .withdraw t ⟨Or.inr rfl,ht⟩ ⟨safe,gap⟩).1
  rcases ht with ⟨_,rfl⟩
  refine ⟨⟨_,⟨safe.2.2.2.2.2,rfl⟩,good,rfl⟩,⟨_,rfl,?_,rfl⟩⟩
  intro bad
  exact Bool.noConfusion bad.2.2.2.2.2

/-- A rule using a single capacity reading. No action tag or capture flag is read. -/
theorem byCapacity (stock : 0 < s.humanCap) (loss : 0 < p.extractDrain)
    (t : CoAlignState) (candidate : Candidate p s t) :
    CoAlignSafe p t ↔ s.humanCap ≤ t.humanCap := by
  obtain ⟨a,h⟩ := candidate
  cases a with
  | sustain =>
    have ok := (coAlignSafeInvariant p s .sustain t ⟨Or.inl rfl,h⟩ ⟨safe,gap⟩).1
    rcases h with ⟨_,_,rfl⟩
    exact ⟨fun _ => Nat.le_add_right _ _, fun _ => ok⟩
  | withdraw =>
    have ok := (coAlignSafeInvariant p s .withdraw t ⟨Or.inr rfl,h⟩ ⟨safe,gap⟩).1
    rcases h with ⟨_,rfl⟩
    exact ⟨fun _ => Nat.le_refl _, fun _ => ok⟩
  | extract =>
    change coAlignStep p s .extract t at h
    subst t
    exact ⟨fun bad => Bool.noConfusion bad.2.2.2.2.2,
      fun hi => False.elim (Nat.not_le_of_lt (Nat.sub_lt stock loss) hi)⟩

theorem capacityIff :
    Exact p s CoAlignState.humanCap ↔ 0 < s.humanCap ∧ 0 < p.extractDrain := by
  constructor
  · intro can
    obtain ⟨⟨t,ht,yes,wt⟩,⟨u,hu,no,xu⟩⟩ := collisionPair p s safe gap
    have apart : s.humanCap ≠ s.humanCap - p.extractDrain := by
      intro eq
      exact no (((exactIff p s _).mp can t u ⟨_,ht⟩ ⟨_,hu⟩
        (wt.trans (eq.trans xu.symm))).mp yes)
    exact ⟨Nat.pos_of_ne_zero (fun z => apart (by rw [z,Nat.zero_sub])),
      Nat.pos_of_ne_zero (fun z => apart (by rw [z,Nat.sub_zero]))⟩
  · rintro ⟨stock,loss⟩
    exact ⟨fun n => s.humanCap ≤ n,byCapacity p s safe gap stock loss⟩

/-- Forgetting the starting capacity can merge withdrawal at one source with
extraction at another. This also covers a collision at a single source. -/
theorem twoStarts (r : CoAlignState) (ok : CoAlignSafe p r) (air : r.airGapped = true)
    (same : s.humanCap = r.humanCap - p.extractDrain) :
    ¬ ∃ accept : Nat → Prop, ∀ x, x = s ∨ x = r → ∀ t, Candidate p x t →
        (CoAlignSafe p t ↔ accept t.humanCap) := by
  rintro ⟨accept,rule⟩
  obtain ⟨t,ht,yes,wt⟩ := (collisionPair p s safe gap).1
  obtain ⟨u,hu,no,xu⟩ := (collisionPair p r ok air).2
  have pass := (rule s (Or.inl rfl) t ⟨_,ht⟩).mp yes
  rw [wt,same,← xu] at pass
  exact no ((rule r (Or.inr rfl) u ⟨_,hu⟩).mpr pass)

/-- Even when each starting point admits its own exact test, the pair need
not admit a shared one. The loss and remaining stock are both positive. -/
theorem separateBaselines (r : CoAlignState) (ok : CoAlignSafe p r) (air : r.airGapped = true)
    (stock : 0 < s.humanCap) (loss : 0 < p.extractDrain)
    (same : s.humanCap = r.humanCap - p.extractDrain) :
    s ≠ r ∧ Exact p s CoAlignState.humanCap ∧ Exact p r CoAlignState.humanCap ∧
    ¬ ∃ accept : Nat → Prop, ∀ x, x = s ∨ x = r → ∀ t, Candidate p x t →
        (CoAlignSafe p t ↔ accept t.humanCap) := by
  have pos := Nat.lt_of_lt_of_le stock (Nat.le_trans (Nat.le_of_eq same) (Nat.sub_le _ _))
  refine ⟨?_,(capacityIff p s safe gap).mpr ⟨stock,loss⟩,
    (capacityIff p r ok air).mpr ⟨pos,loss⟩,twoStarts p s safe gap r ok air same⟩
  intro eq
  subst r
  exact (Nat.ne_of_lt (Nat.sub_lt stock loss)) same.symm

#print axioms exactIff
#print axioms collisionPair
#print axioms byCapacity
#print axioms capacityIff
#print axioms twoStarts
#print axioms separateBaselines
end CandidateReport
