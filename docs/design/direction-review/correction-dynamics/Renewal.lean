import PaidExperiment
import Dao.Core.Persistence

/-!
After handoff, a single rule must actually operate on the entire tree
of possible reports. Its input is the current set of compatible points.
That set is updated using only the previous set, the action taken, and
the new public record. The guard can include recurring deadlines.
-/
namespace Correction.Paid.Study
open Dao.Core.Persistence GeneralInquiry Generative Filter Topology
noncomputable section

abbrev Belief (X J : Type) (H : ℕ → Type) := Point X J H → Prop

variable {I X J O A : Type} {H : ℕ → Type} [∀ n, Fintype (H n)] [Fintype J]
  (s : Study I X J O A H) (guard : Point X J H → Prop)

def update (B : Belief X J H) (a : A) (m : Sigma H) :=
  after s.move notice B a m

def allowed (x : Point X J H) (a : A) :=
  guard x ∧ ∃ c, s.law x.actual a = some c ∧ paidFor x.actual c ∧
    (s.send x.time x.record a c.receipt).w none = 0

theorem allowedIff (x : Point X J H) (a : A) :
    s.allowed guard x a ↔ guard x ∧ Enabled s.move x a ∧
      ∀ y, s.move.step x a y → s.certain x a y := by
  rw [allowed, admissible]

def one (W : Belief X J H → Prop) (B : Belief X J H) (a : A) :=
  (∀ x, B x → s.allowed guard x a) ∧ ∀ m, W (s.update B a m)

def renew (W : Belief X J H → Prop) (B : Belief X J H) :=
  ∃ a, s.one guard W B a

def viable := Gfp (s.renew guard)

theorem monotone : MonotoneOp (s.renew guard) := by
  rintro P Q le B ⟨a, can, more⟩
  exact ⟨a, can, fun m => le _ (more m)⟩

theorem renewIff (B : Belief X J H) :
    s.viable guard B ↔ s.renew guard (s.viable guard) B :=
  gfpFixed (s.monotone guard) B

/-- n actual operations. The guard is tested before every operation. -/
def lasts : ℕ → Belief X J H → Prop
  | 0 => fun _ => True
  | n+1 => s.renew guard (lasts n)

private theorem shorter (n : ℕ) (B : Belief X J H) :
    s.lasts guard (n+1) B → s.lasts guard n B := by
  induction n generalizing B with
  | zero => exact fun _ => trivial
  | succ n ih => exact s.monotone guard _ _ ih B

theorem compact [Fintype A] (B : Belief X J H) :
    s.viable guard B ↔ ∀ n, s.lasts guard n B := by
  constructor
  · intro v n
    induction n generalizing B with
    | zero => trivial
    | succ n ih => exact s.monotone guard _ _ ih B ((s.renewIff guard B).mp v)
  · refine gfpGreatest (K := fun C => ∀ n, s.lasts guard n C) ?_ B
    intro C h
    have choose : ∃ a, ∀ n, s.one guard (s.lasts guard n) C a := by
      by_contra! stop
      choose k bad using stop
      let N := Finset.univ.sup k
      obtain ⟨a,pass,more⟩ := h (N+1)
      apply bad a
      refine ⟨pass,fun m => ?_⟩
      have antitone : Antitone (fun t => s.lasts guard t (s.update C a m)) :=
        antitone_nat_of_succ_le (fun t => s.shorter guard t _)
      exact antitone (show k a ≤ N from Finset.le_sup (f := k) (Finset.mem_univ a)) (more m)
    obtain ⟨a,ha⟩ := choose
    exact ⟨a,(ha 0).1,fun m n => (ha n).2 m⟩

/-- Evaluate an actual state using the *common* belief, even when
checking success in just one world. -/
def prefixOK (π : Belief X J H → A) : ℕ → Belief X J H → Point X J H → Prop
  | 0, _, _ => True
  | n+1, B, x =>
    s.allowed guard x (π B) ∧
      ∀ y, s.move.step x (π B) y →
        prefixOK π n (s.update B (π B) (notice x (π B) y)) y

def runs (π : Belief X J H → A) (B : Belief X J H) (x : Point X J H) :=
  ∀ n, s.prefixOK guard π n B x

/-- Synthesis on all viable starting beliefs at once. No finite
action assumption is needed for this direction. -/
theorem controller [Nonempty A] :
    ∃ π, ∀ B, s.viable guard B → ∀ x, B x → s.runs guard π B x := by
  classical
  have select (B) : ∃ a, s.viable guard B → s.one guard (s.viable guard) B a := by
    by_cases h : s.viable guard B
    · obtain ⟨a,ha⟩ := (s.renewIff guard B).mp h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨Classical.arbitrary A,fun v => absurd v h⟩
  choose π chosen using select
  refine ⟨π,?_⟩
  intro B h x hx n
  induction n generalizing B x with
  | zero => trivial
  | succ n ih =>
    have can := chosen B h
    exact ⟨can.1 x hx,fun y step => ih _ (can.2 _) y ⟨x,hx,step,rfl⟩⟩

theorem necessary (π : Belief X J H → A) (B : Belief X J H)
    (good : ∀ x, B x → s.runs guard π B x) : s.viable guard B := by
  refine gfpGreatest (K := fun C => ∀ x, C x → s.runs guard π C x) ?_ B good
  intro C h
  refine ⟨π C,fun x hx => (h x hx 1).1,?_⟩
  rintro m y ⟨x,hx,step,eq⟩ n
  subst m
  exact (h x hx (n+1)).2 y step

/-- Test the very same controller from any given handoff date.
It receives no hidden world identifier at initialization or later. -/
def sustains (n : ℕ) (i : I) (z : H n) (π : Belief X J H → A) :=
  s.runs guard π (s.belief n z) ⟨n,z,s.now i n z⟩

variable {c : I → I → ℝ} [Nonempty A]

theorem blocked (cost : ∀ i j, s.experiment.Budget i j (c i j))
    (i : I) (n : ℕ) (z : H n) (live : (s.experiment.records i n).w (some z) ≠ 0) :
    (¬ s.viable guard (s.belief n z)) ↔ Blocked (s.sustains guard n) z := by
  have all := s.sameRecord cost i n z live
  unfold Blocked
  apply not_congr
  constructor
  · intro h
    obtain ⟨π,good⟩ := s.controller guard
    exact ⟨π, fun j => good _ h _ ⟨j,all j,rfl⟩⟩
  · rintro ⟨π,good⟩
    apply s.necessary guard π
    rintro _ ⟨j,_,rfl⟩
    exact good j

/-- Exact criterion for *one* continuing controller. Failure here means
inability to guarantee all required future operations on all supported
reports. It is measured at handoff, not by sampling a lucky future. -/
theorem sustainedIff [Fintype I] (cost : ∀ i j, s.experiment.Budget i j (c i j))
    (live : ∀ i, s.experiment.Persists i) :
    (∃ π, ∀ i, Tendsto (fun n => s.experiment.givenLive i n
        (fun z => ¬ s.sustains guard n i z π)) atTop (𝓝 0)) ↔
    ∀ i, Tendsto (fun n => s.experiment.givenLive i n
      (fun z => ¬ s.viable guard (s.belief n z))) atTop (𝓝 0) := by
  constructor
  · rintro ⟨π,good⟩
    exact (s.atDecision cost live (s.sustains guard) _ (s.blocked guard cost)).mp
      ⟨fun _ _ => π,good⟩
  · intro rare
    obtain ⟨π,good⟩ := s.controller guard
    refine ⟨π,fun i => (s.experiment.conditional (live i)
      (fun n z => ¬ s.sustains guard n i z π)).mpr ?_⟩
    have lim := (s.experiment.conditional (live i)
      (fun n z => ¬ s.viable guard (s.belief n z))).mp (rare i)
    refine squeeze_zero (fun _ => massNonneg ..) (fun n => ?_) lim
    apply Finset.sum_le_sum
    rintro (_ | z) _
    · exact le_rfl
    by_cases hz : (s.experiment.records i n).w (some z) = 0
    · rw [hz,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ ((s.experiment.records i n).nonneg _)
    by_cases h : s.viable guard (s.belief n z)
    · have win : s.sustains guard n i z π :=
        good _ h _ ⟨i,(s.arrivedIff i n z).mp hz,rfl⟩
      simp [mark, h, win]
    · by_cases win : s.sustains guard n i z π <;> simp [mark,h,win]

end

#print axioms allowedIff
#print axioms renewIff
#print axioms compact
#print axioms controller
#print axioms necessary
#print axioms blocked
#print axioms sustainedIff
end Correction.Paid.Study
