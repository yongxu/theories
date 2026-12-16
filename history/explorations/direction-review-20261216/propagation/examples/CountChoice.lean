import CountAt

/-! At the 2j-th neutral return check the first two
blocks of length j. Commit to the first successful j. Collect
one more block without restarting any pulse. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X : Type*} {R : X → X → Prop} {Q P B : Set X} {x : X}
  {M s : ℝ} {N j p q r : ℕ}

def Accept (R : X → X → Prop) (Q P B : Set X) (x : X) (j : ℕ) :=
  0 < j ∧ ∃ p q, CountAt R Q P B x j p ∧ CountAt R Q P B x (2*j) (p+q) ∧ 64*q < p

def Finish (R : X → X → Prop) (Q P B : Set X) (x : X) (j p q r : ℕ) :=
  Accept R Q P B x j ∧ (∀ i < j, ¬Accept R Q P B x i) ∧ Record R Q P B x j p q r

def Survey (R : X → X → Prop) (Q P B : Set X) (x : X) (s : ℝ) (N : ℕ) :=
  0 < N ∧ ∀ j ∈ Icc 1 N, ∃ p q r, Record R Q P B x j p q r ∧
    (j = N → 64*q < p) ∧ (64*q < p → Good s p q r)

def Answer (R : X → X → Prop) (Q P B : Set X) (x : X) (s : ℝ) :=
  (∃ j p q r, Finish R Q P B x j p q r) ∧
  (∀ j p q r, Finish R Q P B x j p q r → Good s p q r)

theorem Survey.succeeds (g : Survey R Q P B x s N) : Accept R Q P B x N := by
  obtain ⟨_,_,_,b,h,_⟩ := g.2 N ⟨g.1,le_rfl⟩
  exact ⟨g.1,_,_,b.1,b.2.1,h rfl⟩

theorem Survey.ends (g : Survey R Q P B x s N) :
    ∃ j p q r, Finish R Q P B x j p q r := by
  classical
  have u : ∃ j, Accept R Q P B x j := ⟨_,g.succeeds⟩
  have v := Nat.find_spec u
  obtain ⟨p,q,r,a,_,_⟩ := g.2 _ ⟨v.1,Nat.find_min' u g.succeeds⟩
  exact ⟨_,p,q,r,v,fun _ t => Nat.find_min u t,a⟩

variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem Finish.margin (v : Finish R Q P B x j p q r) : 64*q < p := by
  obtain ⟨a,b,m,n,z⟩ := v.1.2
  have k := v.2.2.1.only (R := R) chain m
  have t := v.2.2.2.1.only (R := R) chain n
  omega

theorem Survey.answer (g : Survey R Q P B x s N) : Answer R Q P B x s := by
  refine ⟨g.ends,?_⟩
  intro j a b c v
  have o : j ≤ N := le_of_not_gt (fun h => v.2.1 N h g.succeeds)
  obtain ⟨p,q,r,m,_,w⟩ := g.2 _ ⟨v.1.1,o⟩
  obtain ⟨rfl,rfl,rfl⟩ := m.only (R := R) chain v.2.2
  exact w (v.margin (R := R) chain)

end Counting
end
end Radar.Radiation.Signal
