import LiveAnswer
import TrainPair

/-! Find the last red completion no later than each
blue reception, including ties. The relation is used to verify
the event list. The recorder never queries the remote tracks. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Memory
open Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X}
  {x y : X} {s : ℝ} {N n j p q r : ℕ} {k : ℕ → ℕ}

variable {u v : ℕ → X} {m : ℕ}
variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

def Logged (R : X → X → Prop) (u v : ℕ → X) (m n : ℕ) (k : ℕ → ℕ) :=
  ∀ i ∈ Icc 1 n, Tally R u v m i (cumulative k i)

def Covered (R : X → X → Prop) (Q P : Set X) (x : X) (u v : ℕ → X) (m n : ℕ) :=
  R (u m) (v n) ∧ ¬Route R Q (List.replicate (m+1) P) x (v n)

theorem truncate (g : Train R D Q P x u (m+1)) (h : Train R D Q B x v n)
    (r : R (u m) (v n)) (l : ¬R (u (m+1)) (v n)) :
    Train R D Q P x u m ∧ Covered R Q P x u v m n :=
  ⟨⟨g.1,fun i b => g.2.1 i (Nat.lt_succ_of_lt b),
    fun i b => g.2.2 i (Nat.le_succ_of_le b)⟩,r,
    fun o => l ((g.seen (R := R) chain h le_rfl le_rfl).mp o)⟩

theorem in_hand (g : Train R D Q P x u m) (h : Train R D Q B x v n)
    (w : Covered R Q P x u v m n) :
    ∀ i ≤ n, ∀ a, Tally R u v m i a → CountAt R Q P B x i a := by
  rintro i l a ⟨b,c,d⟩
  refine ⟨_,first_seen (h.2.2 i l),(g.seen (R := R) chain h b l).mpr c,?_⟩
  rcases b.eq_or_lt with rfl|t
  · exact fun v => w.2 (deadline (R := R) chain v (h.ordered (R := R) chain l le_rfl))
  exact fun v => d t ((g.seen (R := R) chain h t l).mp v)

theorem totals_exist (g : Train R D Q P x u m) (h : Train R D Q B x v n)
    (p : ∀ i ≤ n, ∀ a, Tally R u v m i a → CountAt R Q P B x i a) :
    ∃ k, Logged R u v m n k := by
  classical
  let a (i : ℕ) := Nat.findGreatest (fun j => R (u j) (v i)) m
  have o (i : ℕ) (l : i ≤ n) : Tally R u v m i (a i) := by
    have b : R (u 0) (v i) := by
      rw [g.1,← h.1]
      exact h.ordered (R := R) chain (Nat.zero_le i) l
    exact ⟨Nat.findGreatest_le m,Nat.findGreatest_spec (P := fun j => R (u j) (v i)) (Nat.zero_le m) b,fun k =>
      Nat.findGreatest_is_greatest (P := fun j => R (u j) (v i)) (Nat.lt_succ_self _) k⟩
  let f (i : ℕ) := if i = 0 then 0 else a i
  have j (i : ℕ) (l : i < n) : f i ≤ f (i+1) := by
    unfold f
    rw [if_neg (Nat.succ_ne_zero _)]
    split_ifs
    · exact Nat.zero_le _
    exact record_order (R := R) chain ((p i l.le _) (o i l.le))
      ((p (i+1) l _) (o (i+1) l)) (Nat.le_succ _)
  let k (i : ℕ) := f (i+1) - f i
  have z (i : ℕ) (l : i ≤ n) : cumulative k i = f i := by
    induction i with
    | zero => simp [cumulative,f]
    | succ i ih =>
      rw [cumulative,ih (Nat.le_of_succ_le l)]
      exact Nat.add_sub_of_le (j i l)
  refine ⟨k,fun i l => ?_⟩
  rw [z i l.2,show f i = a i from if_neg (show i ≠ 0 from Nat.ne_of_gt l.1)]
  exact o i l.2

omit chain in
theorem totals_agree (p : ∀ i ≤ n, ∀ a, Tally R u v m i a → CountAt R Q P B x i a)
    (h : Logged R u v m n k) (b : j ≤ n) :
    Captured R Q P B x j (readThrough recorder k j).totals := by
  obtain ⟨_,i,q⟩ := stored k j
  refine ⟨i,fun a l => ?_⟩
  rw [totalAt,q a l.2]
  exact (p _ (l.2.trans b) _) (h _ ⟨l.1,l.2.trans b⟩)

end Memory
end
end Radar.Radiation.Signal
