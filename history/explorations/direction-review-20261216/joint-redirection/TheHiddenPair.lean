import CommonPrecursor
import RoomToChoose
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! The actual four delivery histories. None of the requests below
asks for K, or for anything to disappear. The sole difference
between the two goals is whether they must be met together. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite JointDecision.Hidden JointDecision.Hidden.Delivery
open JointDecision.Attempts JointDecision.Attempts.Futures Later
abbrev M := DihedralGroup 0

def d : Two M := ⟨sr 0,sr (-1),sr_mul_self _,sr_mul_self _⟩

theorem free : d.Free := by
  intro i j eq
  have h : (r 1 : M)^i = r 1 ^ j := eq
  rw [r_one_pow,r_one_pow] at h
  have e : (i : ℤ) = (j : ℤ) := DihedralGroup.r.inj h
  omega

def p : Past := ⟨2,by decide⟩
def q : Past := ⟨4,by decide⟩
theorem ne : p ≠ q := by decide

def stock : State M := {sr (-1),r 2,r 4,r 6,sr 4,sr 6}
def k : M := sr 10
def a : M := sr 16
def b : M := r 11

theorem material : both d powers p q = stock ∧ extra d p q = k := by decide

theorem histories (w : Route) :
    delivered d p q w = if carries w then insert k stock else stock := by
  rw [(outcome free ne w).1,givenStock,material.1,material.2]

theorem different : a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ a ∉ stock ∧ b ∉ stock ∧ k ∉ stock :=
  by decide

theorem missing : ¬canMake stock a ∧ ¬canMake stock b := by decide

set_option maxHeartbeats 800000 in
theorem needK : requiresFirst stock a b k := by decide

def forA : Script M := [(sr 6,r 6),(sr 12,r 4)]
def forB : Script M := [(r 4,sr (-1)),(sr (-5),sr 6)]
def forBoth : Script M := [(sr 4,r 6),(sr 10,r 6),(sr (-1),sr 10)]

theorem noTraceNeeded :
    avoids stock k {a} 2 ∧ avoids stock k {b} 2 :=
  ⟨⟨forA,by decide,by decide,by decide⟩,⟨forB,by decide,by decide,by decide⟩⟩

theorem before : within stock {a,b} 3 := ⟨forBoth,by decide,by decide⟩

theorem joint :
    common stock k {a} 2 ∧ common stock k {b} 2 ∧
    ¬common stock k {a,b} 3 ∧ common stock k {a,b} 4 := by
  obtain ⟨ab,_,_,a0,b0,k0⟩ := different
  exact ⟨(commonIff k0).mpr (.inl noTraceNeeded.1),
    (commonIff k0).mpr (.inl noTraceNeeded.2),
    conflict ab a0 b0 k0 missing.1 missing.2 needK,atMostOneMore k0 before⟩

end InTime.Arrivals.Remainder
