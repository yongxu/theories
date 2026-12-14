import Credits
import Mathlib.Data.Finset.Powerset

/-! A finite catalog of relay services. A handoff actually decodes
at its endpoint before forwarding. A service may internally run an
arbitrarily complicated reliable protocol of its stated duration. -/
namespace Relay
noncomputable section
variable {G W I O T : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S}

structure Service (G T : Type*) where
  source : T
  target : T
  delta : G
  time : ℕ

def Service.runs (s : Service G T) (L : Lab W) (P : G → T → Port S) :=
  Delivers L s.time (P 0 s.source) (P s.delta s.target)

namespace Medium
variable (M : Medium L P) (E : Finset (Service G T))

inductive Chain (M : Medium L P) (E : Finset (Service G T)) : G → T → ℕ → Prop
  | start : Chain M E 0 M.ref 0
  | send {x n} {s : Service G T} : Chain M E x s.source n →
      s ∈ E → s.runs L P → Chain M E (x+s.delta) s.target (n+s.time)

theorem chain_delivers {x : G} {k : ℕ} {i : T} (p : M.Chain E x i k) :
    Delivers L k (P 0 M.ref) (P x i) := by
  induction p with
  | start => exact .stay _ _
  | @send x _ _ _ _ h ih =>
    have q := M.translate h x
    rw [add_zero] at q
    exact ih.serial q

def loss (φ : G →+ ℝ) (s : Service G T) :=
  (s.time : ℝ) - (φ s.delta + M.credit φ s.target - M.credit φ s.source)

def tight (φ : G →+ ℝ) : Set (Service G T) :=
  {s | s ∈ E ∧ s.runs L P ∧ M.loss φ s = 0}

theorem nonnegative {φ : G →+ ℝ} (clock : ∀ x, φ x ≤ M.clock.rate x)
    (s : Service G T) (p : s.runs L P) : 0 ≤ M.loss φ s :=
  sub_nonneg.mpr (M.balance φ clock p)

/-- If every service tight at φ is tight at ψ, the ψ deficits
are bounded by a single multiple of the φ deficits. -/
theorem compare {φ ψ : G →+ ℝ}
    (clock : ∀ x, φ x ≤ M.clock.rate x) (inc : M.tight E φ ⊆ M.tight E ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ E, s.runs L P → M.loss ψ s ≤ C*M.loss φ s := by
  let ratios := (↑E : Set (Service G T)).image (fun s => M.loss ψ s / M.loss φ s)
  obtain ⟨r,up⟩ := (show ratios.Finite from E.finite_toSet.image _).bddAbove
  refine ⟨max 1 r,lt_of_lt_of_le one_pos (le_max_left _ _),fun s m h => ?_⟩
  rcases (M.nonnegative clock s h).eq_or_lt with z|p
  · have q := (inc (show s ∈ M.tight E φ from ⟨m,h,z.symm⟩)).2.2
    simp [q,← z]
  · exact (div_le_iff₀ p).mp ((up (show M.loss ψ s / M.loss φ s ∈ ratios from
      ⟨s,m,rfl⟩)).trans (le_max_right _ _))

theorem add_losses {φ ψ : G →+ ℝ} {C : ℝ}
    (le : ∀ s ∈ E, s.runs L P → M.loss ψ s ≤ C*M.loss φ s)
    {x : G} {i : T} {k : ℕ} (p : M.Chain E x i k) :
    (k:ℝ) - (ψ x + M.credit ψ i - M.credit ψ M.ref) ≤
      C*((k:ℝ) - (φ x + M.credit φ i - M.credit φ M.ref)) := by
  induction p with
  | start => simp
  | @send x n s _ m t ih =>
    have q := le s m t
    unfold loss at q
    rw [Nat.cast_add,map_add,map_add]
    linarith

def Sharp := ∀ x : G, ∀ ε : ℝ, 0 < ε → ∃ n k : ℕ, 0 < n ∧
  M.Chain E (n • x) M.ref k ∧ (k:ℝ) ≤ n*(M.clock.rate x + ε)

theorem limit_comparison {φ ψ : G →+ ℝ} (sharp : M.Sharp E)
    (clock : ∀ x, φ x ≤ M.clock.rate x) (inc : M.tight E φ ⊆ M.tight E ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, M.clock.rate x - ψ x ≤ C*(M.clock.rate x - φ x) := by
  obtain ⟨C,h,le⟩ := M.compare E clock inc
  refine ⟨C,h,fun x => ?_⟩
  by_contra! bad
  let gap := M.clock.rate x - ψ x - C*(M.clock.rate x - φ x)
  have pos : 0 < gap := sub_pos.mpr bad
  obtain ⟨n,k,p,t,b⟩ := sharp x (gap/(2*C)) (div_pos pos (by positivity))
  have np : (0:ℝ) < n := Nat.cast_pos.mpr p
  have q := M.add_losses E le t
  simp only [add_sub_cancel_right,map_nsmul,nsmul_eq_mul] at q
  have low := (le_div_iff₀' np).mp (M.clock.no_larger x p)
  have atLeast : (n:ℝ)*M.clock.rate x ≤ k :=
    low.trans (Nat.cast_le.mpr ((duration_le _).mpr (M.chain_delivers E t)))
  have e : gap/(2*C)*C = gap/2 := by field_simp
  have q' := mul_le_mul_of_nonneg_left b h.le
  have e' := congrArg (fun r => (n:ℝ)*r) e
  have positive := mul_pos np pos
  dsimp only [gap] at q' e' positive
  linarith

end Medium
end
end Relay
