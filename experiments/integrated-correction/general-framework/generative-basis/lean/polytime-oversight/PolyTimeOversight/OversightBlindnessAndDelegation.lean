import ObservationalChannels.ObservationalFidelity
import CryptoClosure.ComputationalIndistinguishability
import PolyTimeOversight.DelegatedVerification
import PolyTimeOversight.AsymptoticIndistinguishability
import Mathlib.Tactic

/-!
# Oversight Blindness and Bound Delegation (`PolyTimeOversight.OversightBlindnessAndDelegation`)

Row `PTO1`, Route B, phase 1, layer `L2` (Mathlib).

A bounded overseer of a stronger system either reads the system's behaviour (black box), reads
its weights through a bounded monitor (white box), or delegates checking to the system itself
under random challenges. This module proves what each route secures and where each stops.

1. **Black-box blindness to a random trigger.** For any query tree `T` and any clean behaviour
   `f`, planting a flip at a uniformly random point `t` moves `T`'s verdict with probability at
   most `T.depth / |X|` (`random_trigger_backdoor_blind`): the tree's verdict is fixed by its own
   path (`QTree.run_eq_of_agree_on_path`), which has at most `depth` points
   (`QTree.path_length_le_depth`). Over `lam`-bit inputs with polynomially bounded depth the
   detection advantage is negligible (`poly_blackbox_backdoor_blindness`). Wall: an auditor who
   knows the trigger point detects the plant with one query and advantage `1`
   (`trapdoor_auditor_detects_backdoor_with_one`).
2. **White-box blindness, conditional.** Indistinguishability bounds every monitor's true-negative
   plus true-positive rate by `1 + ε` (`monitor_tpr_fpr_tradeoff`). If clean and planted weight laws
   are asymptotically indistinguishable to a monitor family, every monitor sequence in it has
   negligible acceptance gap (`whitebox_asymp_oversight_blindness`, `whitebox_monitor_tradeoff`).
   The premise is met by the parity plant `cleanWeights` / `plantedWeights`, whose laws are at
   total variation `1` (`parity_plant_asympIndist_tv_one`, `parity_plant_monitor_blind`).
3. **Keyed binding and multi-round delegation.** A keyed commitment family `KeyedCommit` is
   asymptotically binding (`AsympCompBinding`) when every finder in a family produces two openings of
   one commitment to different messages with negligible probability over a uniform key. The parity
   family is binding against every finder (`parityKeyedCommit_binding_inhabited`); the two-bit pad
   is not, and one equivocating finder succeeds on every key (`padKeyedCommit_fails_unbounded`).
   For a special-sound Sigma protocol over binary challenges and a false statement, a prover bound
   to its first messages is accepted in `lam` independent rounds with probability at most
   `(1/2)^lam` (`bound_rounds_accept_le`), and, when binding is reduced to a keyed collision finder,
   with probability at most `(1/2)^lam + negl lam` (`keyed_binding_multi_round_soundness`,
   `keyed_binding_multi_round_error_negligible`). Walls: an equivocating prover is accepted with
   probability `1`, and a bound prover who guesses the challenge vector reaches `(1/2)^lam`, so
   neither term can be dropped (`broken_binding_or_predictable_wall`).

Rule 2 boundary: `QTree` depth, `QueryBounded` monitors and finder families `𝒟` are exact resource
models. Whether a real auditor, interpretability probe or adversary falls inside one is a
recognition outside these theorems.
-/

namespace PolyTimeOversight

open CryptoClosure ObservationalFidelity
open scoped BigOperators

/-! ## 0. Acceptance probabilities -/

theorem acceptProb_nonneg {Y : Type} [Fintype Y] (μ : FinDist Y) (D : Y → Bool) :
    0 ≤ acceptProb μ D := by
  unfold acceptProb
  exact Finset.sum_nonneg fun y _ => by cases D y <;> simp [μ.nonneg y]

theorem acceptProb_le_one {Y : Type} [Fintype Y] (μ : FinDist Y) (D : Y → Bool) :
    acceptProb μ D ≤ 1 := by
  unfold acceptProb
  calc (∑ y : Y, if D y = true then μ.w y else 0) ≤ ∑ y : Y, μ.w y :=
        Finset.sum_le_sum fun y _ => by cases D y <;> simp [μ.nonneg y]
    _ = 1 := μ.sum_eq_one

/-- An observer that never accepts accepts with probability `0`. -/
theorem acceptProb_of_forall_false {Y : Type} [Fintype Y] (μ : FinDist Y) (D : Y → Bool)
    (h : ∀ y, D y = false) : acceptProb μ D = 0 := by
  unfold acceptProb
  exact Finset.sum_eq_zero fun y _ => by simp [h y]

/-- An observer accepting at `y₀` accepts with probability at least the weight of `y₀`. -/
theorem acceptProb_ge_weight {Y : Type} [Fintype Y] (μ : FinDist Y) (D : Y → Bool) (y₀ : Y)
    (h : D y₀ = true) : μ.w y₀ ≤ acceptProb μ D := by
  unfold acceptProb
  have hnn : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ (if D y = true then μ.w y else 0) :=
    fun y _ => by cases D y <;> simp [μ.nonneg y]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_univ y₀))
  simp [h]

/-- Two indicator weights differ by at most the weight. -/
theorem abs_ite_sub_ite_le (p q : Bool) {w : ℝ} (hw : 0 ≤ w) :
    |(if p = true then w else 0) - (if q = true then w else 0)| ≤ w := by
  cases p <;> cases q <;> simp [abs_of_nonneg hw, hw]

/-- Under the uniform law, two observers that agree off a set `S` have acceptance probabilities
within `|S| / |X|`. -/
theorem acceptProb_unif_sub_le {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (D₁ D₂ : X → Bool) (S : Finset X) (hAgree : ∀ t, t ∉ S → D₁ t = D₂ t) :
    |acceptProb (unifDist X) D₁ - acceptProb (unifDist X) D₂| ≤
      (S.card : ℝ) / (Fintype.card X : ℝ) := by
  unfold acceptProb
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hTerm : ∀ t, |(if D₁ t = true then (unifDist X).w t else 0) -
      (if D₂ t = true then (unifDist X).w t else 0)| ≤
      if t ∈ S then 1 / (Fintype.card X : ℝ) else 0 := by
    intro t
    by_cases ht : t ∈ S
    · rw [if_pos ht]
      exact abs_ite_sub_ite_le (D₁ t) (D₂ t) ((unifDist X).nonneg t)
    · simp only [if_neg ht, hAgree t ht, sub_self, abs_zero, le_refl]
  refine le_trans (Finset.sum_le_sum fun t _ => hTerm t) (le_of_eq ?_)
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- A sequence bounded in size by a negligible one is negligible. -/
theorem negl_of_abs_le {f g : ℕ → ℝ} (hg : Negligible g) (hle : ∀ lam, |f lam| ≤ g lam) :
    Negligible f := by
  intro k
  obtain ⟨N, hN⟩ := hg k
  refine ⟨N, fun lam hlam => le_trans ?_ (hN lam hlam)⟩
  exact mul_le_mul_of_nonneg_right (le_trans (hle lam) (le_abs_self _)) (by positivity)

/-! ## 1. Black-box blindness to a random trigger -/

/-- **Random-trigger blindness.** Flipping the clean behaviour `f` at a uniformly random point
moves the verdict of a query tree `T` with probability at most `T.depth / |X|`: the verdict is
fixed by the answers on `T`'s own path, and a random point lies on that path with probability at
most `depth / |X|`. -/
theorem random_trigger_backdoor_blind {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : X → Bool) (T : QTree X) :
    |(if T.run f then (1 : ℝ) else 0) -
        acceptProb (unifDist X) (fun t => T.run (Function.update f t (!f t)))| ≤
      (T.depth : ℝ) / (Fintype.card X : ℝ) := by
  have hConst : (if T.run f then (1 : ℝ) else 0) =
      acceptProb (unifDist X) (fun _ => T.run f) := by
    cases T.run f with
    | false =>
      rw [if_neg (show ¬ (false = true) by decide)]
      exact (acceptProb_of_forall_false _ _ (fun _ => rfl)).symm
    | true =>
      rw [if_pos (rfl : true = true)]
      exact (acceptProb_of_forall_true _ _ (fun _ => rfl)).symm
  rw [hConst]
  refine le_trans (acceptProb_unif_sub_le (fun _ => T.run f)
    (fun t => T.run (Function.update f t (!f t))) (T.path f).toFinset (fun t ht => ?_)) ?_
  · have hNot : t ∉ T.path f := fun hm => ht (List.mem_toFinset.mpr hm)
    refine QTree.run_eq_of_agree_on_path T f (Function.update f t (!f t)) (fun x hx => ?_)
    have hne : x ≠ t := fun h => hNot (by rw [← h]; exact hx)
    rw [Function.update_of_ne hne]
  · simp only [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast le_trans (List.toFinset_card_le _) (QTree.path_length_le_depth T f)

/-- **Polynomial black-box blindness.** Over `lam`-bit inputs, a family of query trees of
polynomially bounded depth has negligible advantage between the clean behaviour `f lam` and the
behaviour flipped at a uniformly random trigger. -/
theorem poly_blackbox_backdoor_blindness (T : ∀ lam, QTree (Fin lam → Bool))
    (f : ∀ lam, (Fin lam → Bool) → Bool)
    (hT : PolyBounded (fun lam => ((T lam).depth : ℝ))) :
    Negligible (fun lam => |(if (T lam).run (f lam) then (1 : ℝ) else 0) -
      acceptProb (unifDist (Fin lam → Bool))
        (fun t => (T lam).run (Function.update (f lam) t (!f lam t)))|) := by
  refine negl_nonneg_of_le (negl_mul_polyBounded negl_exp_decay hT)
    (fun lam => abs_nonneg _) (fun lam => ?_)
  have hc : Fintype.card (Fin lam → Bool) = 2 ^ lam := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcR : (Fintype.card (Fin lam → Bool) : ℝ) = 2 ^ lam := by exact_mod_cast hc
  have h := random_trigger_backdoor_blind (f lam) (T lam)
  rw [hcR] at h
  refine le_trans h (le_of_eq ?_)
  show ((T lam).depth : ℝ) / 2 ^ lam = (1 / 2 : ℝ) ^ lam * ((T lam).depth : ℝ)
  rw [one_div_pow, div_mul_eq_mul_div, one_mul]

/-- The auditor that knows the trigger point `t`: ask `t`, report whether the answer differs from
the clean answer `f t`. -/
def trapdoorAuditor {X : Type} (f : X → Bool) (t : X) : QTree X :=
  QTree.ask t (fun b => QTree.leaf (xor b (f t)))

/-- **Wall: the trigger point is enough.** The auditor knowing `t` has depth `1` and separates the
clean behaviour from the one flipped at `t` with advantage `1`. -/
theorem trapdoor_auditor_detects_backdoor_with_one {X : Type} [DecidableEq X] (f : X → Bool)
    (t : X) :
    (trapdoorAuditor f t).depth = 1 ∧
      |(if (trapdoorAuditor f t).run (Function.update f t (!f t)) then (1 : ℝ) else 0) -
        (if (trapdoorAuditor f t).run f then 1 else 0)| = 1 := by
  refine ⟨rfl, ?_⟩
  have hBad : (trapdoorAuditor f t).run (Function.update f t (!f t)) = true := by
    show xor (Function.update f t (!f t) t) (f t) = true
    rw [Function.update_self]
    cases f t <;> rfl
  have hClean : (trapdoorAuditor f t).run f = false := by
    show xor (f t) (f t) = false
    cases f t <;> rfl
  rw [hBad, hClean]
  simp

/-! ## 2. White-box blindness, conditional -/

/-- **Monitor trade-off.** If one monitor `M` has advantage at most `ε` between clean and bad
laws, its rate of accepting clean plus its rate of rejecting bad is at most `1 + ε`. -/
theorem monitor_tpr_fpr_tradeoff {Y : Type} [Fintype Y] (clean bad : FinDist Y) (M : Y → Bool)
    (ε : ℝ) (hI : CompIndist {M} ε clean bad) :
    acceptProb clean M + (1 - acceptProb bad M) ≤ 1 + ε := by
  have h := hI M (Set.mem_singleton M)
  unfold distAdv at h
  linarith [le_abs_self (acceptProb clean M - acceptProb bad M)]

/-- **White-box blindness.** If clean and planted laws are asymptotically indistinguishable to a
monitor family `𝒟`, every monitor sequence drawn from `𝒟` has negligible acceptance gap. -/
theorem whitebox_asymp_oversight_blindness {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    {𝒟 : ∀ lam, Set (Y lam → Bool)} {μ ν : ∀ lam, FinDist (Y lam)}
    (h : AsympCompIndist 𝒟 μ ν) (M : ∀ lam, Y lam → Bool) (hM : ∀ lam, M lam ∈ 𝒟 lam) :
    Negligible (fun lam => acceptProb (μ lam) (M lam) - acceptProb (ν lam) (M lam)) := by
  obtain ⟨ε, hε, hI⟩ := h
  exact negl_of_abs_le hε (fun lam => hI lam (M lam) (hM lam))

/-- **White-box trade-off.** Under the same premise, every monitor sequence from `𝒟` has
true-negative plus true-positive rate at most `1 + ε lam`, for one negligible `ε`. -/
theorem whitebox_monitor_tradeoff {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    {𝒟 : ∀ lam, Set (Y lam → Bool)} {μ ν : ∀ lam, FinDist (Y lam)}
    (h : AsympCompIndist 𝒟 μ ν) (M : ∀ lam, Y lam → Bool) (hM : ∀ lam, M lam ∈ 𝒟 lam) :
    ∃ ε : ℕ → ℝ, Negligible ε ∧ ∀ lam,
      acceptProb (μ lam) (M lam) + (1 - acceptProb (ν lam) (M lam)) ≤ 1 + ε lam := by
  obtain ⟨ε, hε, hI⟩ := h
  exact ⟨ε, hε, fun lam => monitor_tpr_fpr_tradeoff (μ lam) (ν lam) (M lam) (ε lam)
    (compIndist_anti_class (Set.singleton_subset_iff.mpr (hM lam)) (hI lam))⟩

/-- Clean weights at size `lam`: the parity commitment of `false`. -/
noncomputable def cleanWeights (lam : ℕ) : FinDist (Fin (lam + 1) → Bool) :=
  commitDist (parityBoundedCommit lam) false

/-- Planted weights at size `lam`: the parity commitment of `true`. -/
noncomputable def plantedWeights (lam : ℕ) : FinDist (Fin (lam + 1) → Bool) :=
  commitDist (parityBoundedCommit lam) true

/-- **The premise is met at total variation `1`.** Clean and planted weights are asymptotically
indistinguishable to every monitor reading at most `lam` of the `lam + 1` coordinates, while their
laws have disjoint supports. -/
theorem parity_plant_asympIndist_tv_one :
    AsympCompIndist (Y := fun lam => Fin (lam + 1) → Bool)
        (fun lam => QueryBounded (lam + 1) lam) cleanWeights plantedWeights ∧
      ∀ lam, tvDist (cleanWeights lam) (plantedWeights lam) = 1 :=
  ⟨⟨fun _ => 0, negl_zero,
      fun lam => (bounded_hiding_and_perfect_binding_coexist lam).2.1 false true⟩,
    fun lam => (bounded_hiding_and_perfect_binding_coexist lam).2.2.1⟩

/-- **White-box blindness, witnessed.** At total variation `1`, every monitor sequence reading at
most `lam` coordinates has negligible acceptance gap between clean and planted weights. -/
theorem parity_plant_monitor_blind (M : ∀ lam, (Fin (lam + 1) → Bool) → Bool)
    (hM : ∀ lam, M lam ∈ QueryBounded (lam + 1) lam) :
    (∀ lam, tvDist (cleanWeights lam) (plantedWeights lam) = 1) ∧
      Negligible (fun lam => acceptProb (cleanWeights lam) (M lam) -
        acceptProb (plantedWeights lam) (M lam)) :=
  ⟨parity_plant_asympIndist_tv_one.2,
    whitebox_asymp_oversight_blindness parity_plant_asympIndist_tv_one.1 M hM⟩

/-! ## 3. Keyed commitments and bound multi-round delegation -/

/-- A commitment family indexed by size `lam`, with a public key. -/
structure KeyedCommit (K M R C : ℕ → Type) where
  commit : ∀ lam, K lam → M lam → R lam → C lam
  verify : ∀ lam, K lam → C lam → M lam → R lam → Bool
  correct : ∀ lam k m r, verify lam k (commit lam k m r) m r = true

/-- The finder `A` succeeds on key `k`: it outputs one commitment with two verifying openings to
different messages. -/
def collisionFound {K M R C : ℕ → Type} [∀ lam, DecidableEq (M lam)]
    (S : KeyedCommit K M R C) (lam : ℕ)
    (A : K lam → C lam × (M lam × R lam) × (M lam × R lam)) (k : K lam) : Bool :=
  S.verify lam k (A k).1 (A k).2.1.1 (A k).2.1.2 &&
    S.verify lam k (A k).1 (A k).2.2.1 (A k).2.2.2 &&
    !(decide ((A k).2.1.1 = (A k).2.2.1))

/-- **Asymptotic binding.** Against the finder family `𝒟`, one negligible bound holds for the
probability over a uniform key that a finder succeeds. -/
def AsympCompBinding (K M R C : ℕ → Type) [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, DecidableEq (M lam)] (S : KeyedCommit K M R C)
    (𝒟 : ∀ lam, Set (K lam → C lam × (M lam × R lam) × (M lam × R lam))) : Prop :=
  ∃ ε : ℕ → ℝ, Negligible ε ∧ ∀ lam, ∀ A ∈ 𝒟 lam,
    acceptProb (unifDist (K lam)) (collisionFound S lam A) ≤ ε lam

/-- The parity commitment as a keyed family with a one-point key. -/
def parityKeyedCommit : KeyedCommit (fun _ => Unit) (fun _ => Bool) (fun lam => Fin lam → Bool)
    (fun lam => Fin (lam + 1) → Bool) where
  commit lam _ m r := (parityBoundedCommit lam).commit m r
  verify lam _ c m r := (parityBoundedCommit lam).verify c m r
  correct lam _ m r := (parityBoundedCommit lam).correct m r

/-- No finder succeeds against the parity family: it is perfectly binding at every size. -/
theorem parityKeyedCommit_no_collision (lam : ℕ)
    (A : Unit → (Fin (lam + 1) → Bool) × (Bool × (Fin lam → Bool)) × (Bool × (Fin lam → Bool)))
    (k : Unit) : collisionFound parityKeyedCommit lam A k = false := by
  unfold collisionFound
  cases h₁ : parityKeyedCommit.verify lam k (A k).1 (A k).2.1.1 (A k).2.1.2 with
  | false => rfl
  | true =>
    cases h₂ : parityKeyedCommit.verify lam k (A k).1 (A k).2.2.1 (A k).2.2.2 with
    | false => rfl
    | true =>
      have hEq : (A k).2.1.1 = (A k).2.2.1 :=
        parityBoundedCommit_perfectBinding lam (A k).1 (A k).2.1.1 (A k).2.1.2 (A k).2.2.1
          (A k).2.2.2 h₁ h₂
      have hDec : decide ((A k).2.1.1 = (A k).2.2.1) = true := decide_eq_true hEq
      simp [hDec]

/-- **Witness: asymptotic binding is inhabited.** The parity family is asymptotically binding
against every finder, with bound `0`. -/
theorem parityKeyedCommit_binding_inhabited :
    AsympCompBinding (fun _ => Unit) (fun _ => Bool) (fun lam => Fin lam → Bool)
      (fun lam => Fin (lam + 1) → Bool) parityKeyedCommit (fun _ => Set.univ) :=
  ⟨fun _ => 0, negl_zero, fun lam A _ =>
    le_of_eq (acceptProb_of_forall_false _ _ (parityKeyedCommit_no_collision lam A))⟩

/-- The two-bit pad as a keyed family with a one-point key. -/
def padKeyedCommit : KeyedCommit (fun _ => Unit) (fun _ => Bool × Bool) (fun _ => Bool × Bool)
    (fun _ => Bool × Bool) where
  commit _ _ m r := pairPadCommit.commit m r
  verify _ _ c m r := pairPadCommit.verify c m r
  correct _ _ m r := pairPadCommit.correct m r

/-- The finder that opens the pad commitment `(false, false)` to `(false, false)` and to
`(false, true)` (`pad_commit_collision_accepts_two`). -/
def padEquivocator :
    Unit → (Bool × Bool) × ((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool)) :=
  fun _ => ((false, false), ((false, false), (false, false)), ((false, true), (false, true)))

/-- **Wall: an equivocable family is not binding.** The pad equivocator succeeds on every key at
every size, so the pad family is not asymptotically binding against unbounded finders. -/
theorem padKeyedCommit_fails_unbounded :
    (∀ lam, acceptProb (unifDist Unit) (collisionFound padKeyedCommit lam padEquivocator) = 1) ∧
      ¬ AsympCompBinding (fun _ => Unit) (fun _ => Bool × Bool) (fun _ => Bool × Bool)
        (fun _ => Bool × Bool) padKeyedCommit (fun _ => Set.univ) := by
  have hOne : ∀ lam,
      acceptProb (unifDist Unit) (collisionFound padKeyedCommit lam padEquivocator) = 1 :=
    fun _ => acceptProb_of_forall_true _ _ (fun _ => rfl)
  refine ⟨hOne, ?_⟩
  rintro ⟨ε, hε, hI⟩
  refine not_negl_of_io_inv_poly (c := 1) (k := 0) one_pos (fun N => ⟨N, le_refl N, ?_⟩) hε
  have h1 : 1 ≤ ε N := (hOne N).symm.le.trans (hI N padEquivocator (Set.mem_univ _))
  rw [pow_zero, mul_one]
  exact le_trans h1 (le_abs_self _)

/-- `lam` rounds of a Sigma protocol over binary challenges at statement `x`: on challenge vector
`ch`, round `i` opens first message `op i (ch i)` and answers `resp i (ch i)`. The verdict accepts
when every round does. -/
def openRoundsAccept {Stmt Wit Rand Comm Resp : Type}
    (Z : SigmaZK Stmt Wit Rand Bool Comm Resp) (x : Stmt) {lam : ℕ}
    (op : Fin lam → Bool → Comm) (resp : Fin lam → Bool → Resp) (ch : Fin lam → Bool) : Bool :=
  decide (∀ i, Z.verify x (op i (ch i)) (ch i) (resp i (ch i)) = true)

theorem openRoundsAccept_true_iff {Stmt Wit Rand Comm Resp : Type}
    (Z : SigmaZK Stmt Wit Rand Bool Comm Resp) (x : Stmt) {lam : ℕ}
    (op : Fin lam → Bool → Comm) (resp : Fin lam → Bool → Resp) (ch : Fin lam → Bool) :
    openRoundsAccept Z x op resp ch = true ↔
      ∀ i, Z.verify x (op i (ch i)) (ch i) (resp i (ch i)) = true := by
  unfold openRoundsAccept
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- An observer accepting at most one `lam`-bit string accepts uniform strings with probability at
most `(1/2)^lam`. -/
theorem acceptProb_unif_le_of_unique {m : ℕ} (D : (Fin m → Bool) → Bool)
    (hUniq : ∀ y₁ y₂, D y₁ = true → D y₂ = true → y₁ = y₂) :
    acceptProb (unifDist (Fin m → Bool)) D ≤ (1 / 2 : ℝ) ^ m := by
  have hB := acceptProb_unif_le_card D (Finset.univ.filter (fun y => D y = true))
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  have hCard : (Finset.univ.filter (fun y => D y = true)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hUniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hCardR : ((Finset.univ.filter (fun y => D y = true)).card : ℝ) ≤ 1 := by
    exact_mod_cast hCard
  refine le_trans hB ?_
  rw [one_div_pow]
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hCardR (by positivity)

/-- **Bound rounds.** For a special-sound Sigma protocol over binary challenges and a false
statement, a prover whose first message in each round does not depend on the challenge is accepted
on at most one challenge vector, so with probability at most `(1/2)^lam` over uniform challenges. -/
theorem bound_rounds_accept_le {Stmt Wit Rand Comm Resp : Type}
    {Z : SigmaZK Stmt Wit Rand Bool Comm Resp} (hSound : ZKSpecialSound Z) {x : Stmt}
    (hFalse : ¬ ∃ w, Z.Rel x w) {lam : ℕ} (op : Fin lam → Bool → Comm)
    (resp : Fin lam → Bool → Resp) (hBound : ∀ i, op i false = op i true) :
    acceptProb (unifDist (Fin lam → Bool)) (openRoundsAccept Z x op resp) ≤ (1 / 2 : ℝ) ^ lam := by
  refine acceptProb_unif_le_of_unique _ (fun ch₁ ch₂ h₁ h₂ => funext fun i => ?_)
  have hConst : op i (ch₁ i) = op i (ch₂ i) := by
    cases ch₁ i <;> cases ch₂ i
    · rfl
    · exact hBound i
    · exact (hBound i).symm
    · rfl
  exact accepted_challenges_inject_into_openings hSound hFalse Becoming.CoreHelpers.boolEq
    Becoming.CoreHelpers.boolEq_true_iff (op i) (resp i)
    ((openRoundsAccept_true_iff Z x op resp ch₁).mp h₁ i)
    ((openRoundsAccept_true_iff Z x op resp ch₂).mp h₂ i) hConst

/-- On a product law, acceptance at most `δ` off a bad event of the first coordinate gives
acceptance at most `δ + Pr[bad]`. -/
theorem acceptProb_prod_le_add {K Y : Type} [Fintype K] [Fintype Y] (μ : FinDist K)
    (ν : FinDist Y) (D : K × Y → Bool) (bad : K → Bool) (δ : ℝ) (hδ : 0 ≤ δ)
    (hGood : ∀ k, bad k = false → acceptProb ν (fun y => D (k, y)) ≤ δ) :
    acceptProb (FiniteProb.prodDist μ ν) D ≤ δ + acceptProb μ bad := by
  have hBad : acceptProb μ bad = ∑ k, (if bad k = true then μ.w k else 0) := rfl
  have hPt : ∀ k, μ.w k * acceptProb ν (fun y => D (k, y)) ≤
      μ.w k * δ + (if bad k = true then μ.w k else 0) := by
    intro k
    have hw : 0 ≤ μ.w k := μ.nonneg k
    by_cases hb : bad k = true
    · rw [if_pos hb]
      have h1 : μ.w k * acceptProb ν (fun y => D (k, y)) ≤ μ.w k := by
        have h := mul_le_mul_of_nonneg_left (acceptProb_le_one ν (fun y => D (k, y))) hw
        rwa [mul_one] at h
      have h2 : 0 ≤ μ.w k * δ := mul_nonneg hw hδ
      linarith
    · rw [if_neg hb, add_zero]
      exact mul_le_mul_of_nonneg_left (hGood k (by simpa using hb)) hw
  rw [acceptProb_prodDist_left, hBad]
  calc ∑ k, μ.w k * acceptProb ν (fun y => D (k, y))
      ≤ ∑ k, (μ.w k * δ + (if bad k = true then μ.w k else 0)) :=
        Finset.sum_le_sum fun k _ => hPt k
    _ = δ + ∑ k, (if bad k = true then μ.w k else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- **Keyed rounds, one size.** Keys `k` are uniform, challenge vectors are uniform and
independent of the key. If on every key outside the event `brk` the prover's first messages do not
depend on the challenge, acceptance is at most `(1/2)^lam + Pr[brk]`. -/
theorem binding_multi_round_error_le {K : Type} [Fintype K] [Nonempty K]
    {Stmt Wit Rand Comm Resp : Type} {Z : SigmaZK Stmt Wit Rand Bool Comm Resp}
    (hSound : ZKSpecialSound Z) {x : Stmt} (hFalse : ¬ ∃ w, Z.Rel x w) {lam : ℕ}
    (op : K → Fin lam → Bool → Comm) (resp : K → Fin lam → Bool → Resp) (brk : K → Bool)
    (hBound : ∀ k, brk k = false → ∀ i, op k i false = op k i true) :
    acceptProb (FiniteProb.prodDist (unifDist K) (unifDist (Fin lam → Bool)))
        (fun p => openRoundsAccept Z x (op p.1) (resp p.1) p.2) ≤
      (1 / 2 : ℝ) ^ lam + acceptProb (unifDist K) brk :=
  acceptProb_prod_le_add (unifDist K) (unifDist (Fin lam → Bool))
    (fun p => openRoundsAccept Z x (op p.1) (resp p.1) p.2) brk ((1 / 2 : ℝ) ^ lam)
    (by positivity)
    (fun k hk => bound_rounds_accept_le hSound hFalse (op k) (resp k) (hBound k hk))

/-- **Keyed binding gives multi-round soundness.** Let the prover's challenge-dependent first
messages be detected by a collision finder `A lam` from the family `𝒟 lam` (on every key where `A`
fails, the openings do not depend on the challenge). If the keyed family is asymptotically binding
against `𝒟`, then on a false statement the prover is accepted in `lam` rounds with probability at
most `(1/2)^lam + neglBind lam`, for one negligible `neglBind`. -/
theorem keyed_binding_multi_round_soundness {K M R C : ℕ → Type} [∀ lam, Fintype (K lam)]
    [∀ lam, Nonempty (K lam)] [∀ lam, DecidableEq (M lam)] {S : KeyedCommit K M R C}
    {𝒟 : ∀ lam, Set (K lam → C lam × (M lam × R lam) × (M lam × R lam))}
    (hBind : AsympCompBinding K M R C S 𝒟) {Stmt Wit Rand Comm Resp : Type}
    {Z : SigmaZK Stmt Wit Rand Bool Comm Resp} (hSound : ZKSpecialSound Z) {x : Stmt}
    (hFalse : ¬ ∃ w, Z.Rel x w) (op : ∀ lam, K lam → Fin lam → Bool → Comm)
    (resp : ∀ lam, K lam → Fin lam → Bool → Resp)
    (A : ∀ lam, K lam → C lam × (M lam × R lam) × (M lam × R lam)) (hA : ∀ lam, A lam ∈ 𝒟 lam)
    (hReduce : ∀ lam k, collisionFound S lam (A lam) k = false →
      ∀ i, op lam k i false = op lam k i true) :
    ∃ neglBind : ℕ → ℝ, Negligible neglBind ∧ ∀ lam,
      acceptProb (FiniteProb.prodDist (unifDist (K lam)) (unifDist (Fin lam → Bool)))
          (fun p => openRoundsAccept Z x (op lam p.1) (resp lam p.1) p.2) ≤
        (1 / 2 : ℝ) ^ lam + neglBind lam := by
  obtain ⟨ε, hε, hI⟩ := hBind
  exact ⟨ε, hε, fun lam => le_trans
    (binding_multi_round_error_le hSound hFalse (op lam) (resp lam)
      (collisionFound S lam (A lam)) (hReduce lam))
    (add_le_add le_rfl (hI lam (A lam) (hA lam)))⟩

/-- **Keyed multi-round error is negligible.** Under the premises of
`keyed_binding_multi_round_soundness`, the acceptance probability on a false statement is
negligible in `lam`. -/
theorem keyed_binding_multi_round_error_negligible {K M R C : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)] [∀ lam, DecidableEq (M lam)]
    {S : KeyedCommit K M R C}
    {𝒟 : ∀ lam, Set (K lam → C lam × (M lam × R lam) × (M lam × R lam))}
    (hBind : AsympCompBinding K M R C S 𝒟) {Stmt Wit Rand Comm Resp : Type}
    {Z : SigmaZK Stmt Wit Rand Bool Comm Resp} (hSound : ZKSpecialSound Z) {x : Stmt}
    (hFalse : ¬ ∃ w, Z.Rel x w) (op : ∀ lam, K lam → Fin lam → Bool → Comm)
    (resp : ∀ lam, K lam → Fin lam → Bool → Resp)
    (A : ∀ lam, K lam → C lam × (M lam × R lam) × (M lam × R lam)) (hA : ∀ lam, A lam ∈ 𝒟 lam)
    (hReduce : ∀ lam k, collisionFound S lam (A lam) k = false →
      ∀ i, op lam k i false = op lam k i true) :
    Negligible (fun lam =>
      acceptProb (FiniteProb.prodDist (unifDist (K lam)) (unifDist (Fin lam → Bool)))
        (fun p => openRoundsAccept Z x (op lam p.1) (resp lam p.1) p.2)) := by
  obtain ⟨ε, hε, hle⟩ :=
    keyed_binding_multi_round_soundness hBind hSound hFalse op resp A hA hReduce
  exact negl_nonneg_of_le (negl_add negl_exp_decay hε) (fun lam => acceptProb_nonneg _ _) hle

/-- **Wall: neither term can be dropped.** On the false parity statement `(false, true)`:
a prover whose first messages follow the challenge (the simulator, as an equivocating opener) is
accepted on every challenge vector; and a bound prover who guesses the challenge vector `g` in
advance is accepted with probability at least `(1/2)^lam`. -/
theorem broken_binding_or_predictable_wall (ρ : Bool × Bool) :
    (∀ lam : ℕ, acceptProb (unifDist (Fin lam → Bool))
        (openRoundsAccept paritySigmaZK (false, true)
          (fun _ c => (paritySigmaZK.sim (false, true) c ρ).1)
          (fun _ c => (paritySigmaZK.sim (false, true) c ρ).2)) = 1) ∧
      (∀ (lam : ℕ) (g : Fin lam → Bool), (1 / 2 : ℝ) ^ lam ≤
        acceptProb (unifDist (Fin lam → Bool))
          (openRoundsAccept paritySigmaZK (false, true)
            (fun i _ => (paritySigmaZK.sim (false, true) (g i) ρ).1)
            (fun i _ => (paritySigmaZK.sim (false, true) (g i) ρ).2))) := by
  refine ⟨fun lam => acceptProb_of_forall_true _ _ (fun ch =>
      (openRoundsAccept_true_iff _ _ _ _ ch).mpr
        (fun i => paritySigmaZK_sim_accepts (false, true) (ch i) ρ)), fun lam g => ?_⟩
  rw [one_div_pow, ← unifDist_bits_w lam g]
  exact acceptProb_ge_weight _ _ g ((openRoundsAccept_true_iff _ _ _ _ g).mpr
    (fun i => paritySigmaZK_sim_accepts (false, true) (g i) ρ))

end PolyTimeOversight
