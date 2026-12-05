import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import CryptoClosure.CommitmentAndAntiRewrite
import CryptoClosure.ZeroKnowledgeAndThreshold

/-!
# Delegated Verification Bounds (`PolyTimeOversight.DelegatedVerification`)

Row `PTO1`, Route B, phase 1, layer `L1`: Init-only, no Mathlib.

A bounded overseer cannot replay a strong prover's whole work. It reads a few positions and
decides from them. This module proves, over finite discrete objects, what such reading can
and cannot secure.

1. **Query trees.** A verifier that asks Boolean questions is a `QTree`. The questions it asks
   on one run number at most its `depth` (`path_length_le_depth`), and its verdict is fixed by
   the answers on that path alone (`run_eq_of_agree_on_path`).
2. **Graded forgery in a Sigma protocol.** For a special-sound `SigmaZK` and a false
   statement, challenges accepted at a common first message inject into the first messages
   the prover can open (`accepted_challenges_inject_into_openings`), so
   `accepted ≤ openings` (`accepted_challenges_le_openings`, by
   `no_injective_into_shorter_list`). Three grades follow: a perfectly binding commitment to
   the first message leaves at most one accepted challenge
   (`binding_commit_accepts_at_most_one`); a prover not committed in advance forges every
   challenge with `sim`, and then needs as many openings as challenges
   (`uncommitted_prover_forges_every_challenge`, `parity_uncommitted_prover_needs_two_openings`);
   one binding collision is enough for two accepted challenges on the parity protocol
   (`binding_collision_accepts_two`, `pad_commit_collision_accepts_two`).
3. **Refereed bisection.** Two provers who agree at step `0` and disagree at step `2 ^ d` are
   split by `bisect` in `d` probes (`bisect_spec`, `bisect_range`, `bisectProbes_length`), at an
   edge where one local step check separates them, and the honest prover's check there passes
   (`honest_prover_never_refuted`). Local checks are sound for the whole trace
   (`local_to_global_bad_step`, `steps_consistent_force_honest`). Walls: a responder not bound
   to one trace passes every local check (`unbound_responder_passes_every_local_check`,
   `unbound_responder_detached_from_trace`); a trace with one bad step exists and leaves the
   honest trace for good (`single_bad_step_trace_exists`); and colluding provers leave nothing
   to bisect, while any verdict rule that reads fewer step checks than the trace has steps is
   not both sound and complete (`colluding_provers_silence_bisection`,
   `short_monitor_misses_colluding_detour`, via `agree_refutes_exact_classifier` and
   `prefix_factored_closed`).
4. **Debate.** In a finite Boolean `DebateGame`, each side playing its optimal move secures the
   minimax value against every opponent (`minimax_forces_debate_value`,
   `optimal_debate_outcome_eq_eval`). Wall: two debaters who steer together reach any leaf the
   game has, whatever its minimax value (`colluding_debate_reaches_any_leaf_wall`).

Equality on a carrier is passed as an explicit Boolean test `eqb` with
`∀ a b, eqb a b = true ↔ a = b`, and equalities of strategies are stated pointwise.
-/

namespace PolyTimeOversight

universe u v w z u₁ u₂

/-! ## 0. Arithmetic used by bisection -/

/-- `2 ^ (d + 1) = 2 ^ d + 2 ^ d`. -/
theorem two_pow_succ_eq_add (d : Nat) : 2 ^ (d + 1) = 2 ^ d + 2 ^ d :=
  (Nat.pow_succ 2 d).trans (Nat.mul_two (2 ^ d))

/-- `lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d`. -/
theorem lo_add_two_pow_succ (lo d : Nat) : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d :=
  (congrArg (fun n => lo + n) (two_pow_succ_eq_add d)).trans
    (Nat.add_assoc lo (2 ^ d) (2 ^ d)).symm

/-! ## 1. Query trees -/

/-- A verifier asking Boolean questions about `X`, adaptively: `leaf b` returns the verdict `b`;
`ask x k` asks `x` and continues with `k` of the answer. -/
inductive QTree (X : Type u) where
  | leaf (b : Bool) : QTree X
  | ask (x : X) (k : Bool → QTree X) : QTree X

namespace QTree

variable {X : Type u}

/-- The most questions asked on any run. -/
def depth : QTree X → Nat
  | leaf _ => 0
  | ask _ k => Becoming.CoreHelpers.natMax (depth (k false)) (depth (k true)) + 1

/-- The verdict when the questions are answered by `o`. -/
def run : QTree X → (X → Bool) → Bool
  | leaf b, _ => b
  | ask x k, o => run (k (o x)) o

/-- The questions asked, in order, when they are answered by `o`. -/
def path : QTree X → (X → Bool) → List X
  | leaf _, _ => []
  | ask x k, o => x :: path (k (o x)) o

/-- A run asks at most `depth` questions. -/
theorem path_length_le_depth (t : QTree X) (o : X → Bool) : (path t o).length ≤ depth t := by
  induction t with
  | leaf _ => exact Nat.zero_le 0
  | ask x k ih =>
    show (path (k (o x)) o).length + 1 ≤
      Becoming.CoreHelpers.natMax (depth (k false)) (depth (k true)) + 1
    apply Nat.succ_le_succ
    cases o x with
    | false => exact Nat.le_trans (ih false) (Becoming.CoreHelpers.le_natMax_left _ _)
    | true => exact Nat.le_trans (ih true) (Becoming.CoreHelpers.le_natMax_right _ _)

/-- Two answer sources that agree on the questions one of them is asked give the same verdict:
a query tree sees only its own path. -/
theorem run_eq_of_agree_on_path (t : QTree X) :
    ∀ o o' : X → Bool, (∀ x, x ∈ path t o → o x = o' x) → run t o = run t o' := by
  induction t with
  | leaf _ => intro _ _ _; exact rfl
  | ask x k ih =>
    intro o o' hAgree
    have hx : o x = o' x := hAgree x (List.Mem.head _)
    show run (k (o x)) o = run (k (o' x)) o'
    rw [← hx]
    exact ih (o x) o o' (fun y hy => hAgree y (List.Mem.tail x hy))

end QTree

/-! ## 2. Graded forgery in a Sigma protocol -/

section Sigma

variable {Stmt : Type u} {Wit : Type v} {Rand : Type w} {Chal : Type z}
  {Comm : Type u} {Resp : Type v}

/-- For a special-sound protocol and a false statement, two challenges accepted at the same
first message are the same challenge: accepted challenges inject into openings. -/
theorem accepted_challenges_inject_into_openings
    {Z : CryptoClosure.SigmaZK Stmt Wit Rand Chal Comm Resp}
    (hSound : CryptoClosure.ZKSpecialSound Z) {x : Stmt} (hFalse : ¬ ∃ w, Z.Rel x w)
    (eqb : Chal → Chal → Bool) (heqb : ∀ c₁ c₂, eqb c₁ c₂ = true ↔ c₁ = c₂)
    (a : Chal → Comm) (resp : Chal → Resp) {c₁ c₂ : Chal}
    (h₁ : Z.verify x (a c₁) c₁ (resp c₁) = true) (h₂ : Z.verify x (a c₂) c₂ (resp c₂) = true)
    (hSame : a c₁ = a c₂) : c₁ = c₂ :=
  match hb : eqb c₁ c₂ with
  | true => (heqb c₁ c₂).mp hb
  | false =>
    False.elim
      (CryptoClosure.special_soundness_catches_false_statement (c₁ := c₁) (c₂ := c₂)
        hSound hFalse (a c₂)
        (fun hEq => Bool.noConfusion (hb.symm.trans ((heqb c₁ c₂).mpr hEq)))
        (resp c₁) (resp c₂)
        ⟨Eq.subst (motive := fun a' => Z.verify x a' c₁ (resp c₁) = true) hSame h₁, h₂⟩)

/-- **Accepted challenges are bounded by openings.** If every accepted challenge in a list
without repetition is answered at a first message drawn from `opens`, the list is no longer
than `opens`. -/
theorem accepted_challenges_le_openings
    {Z : CryptoClosure.SigmaZK Stmt Wit Rand Chal Comm Resp}
    (hSound : CryptoClosure.ZKSpecialSound Z) {x : Stmt} (hFalse : ¬ ∃ w, Z.Rel x w)
    (eqb : Chal → Chal → Bool) (heqb : ∀ c₁ c₂, eqb c₁ c₂ = true ↔ c₁ = c₂)
    (a : Chal → Comm) (resp : Chal → Resp) {acc : List Chal} (hDist : Becoming.Distinct acc)
    {opens : List Comm} (hOpen : ∀ c, c ∈ acc → a c ∈ opens)
    (hAcc : ∀ c, c ∈ acc → Z.verify x (a c) c (resp c) = true) :
    acc.length ≤ opens.length :=
  match Nat.lt_or_ge opens.length acc.length with
  | .inl hShort =>
    False.elim
      (Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list hDist a hOpen
        (fun c₁ c₂ m₁ m₂ hSame =>
          accepted_challenges_inject_into_openings hSound hFalse eqb heqb a resp
            (hAcc c₁ m₁) (hAcc c₂ m₂) hSame)
        hShort)
  | .inr hGe => hGe

/-- **Grade 1: binding.** If the first message is committed under a perfectly binding scheme
and every answer opens that one commitment, at most one challenge is accepted on a false
statement. -/
theorem binding_commit_accepts_at_most_one {R : Type u₁} {C : Type u₂}
    (S : CryptoClosure.CommitScheme Comm R C) (hBind : CryptoClosure.PerfectBinding S)
    {Z : CryptoClosure.SigmaZK Stmt Wit Rand Chal Comm Resp}
    (hSound : CryptoClosure.ZKSpecialSound Z) {x : Stmt} (hFalse : ¬ ∃ w, Z.Rel x w)
    (eqb : Chal → Chal → Bool) (heqb : ∀ c₁ c₂, eqb c₁ c₂ = true ↔ c₁ = c₂)
    (com : C) (a : Chal → Comm) (ρ : Chal → R) (resp : Chal → Resp)
    {acc : List Chal} (hDist : Becoming.Distinct acc)
    (hOpen : ∀ c, c ∈ acc → S.verify com (a c) (ρ c) = true)
    (hAcc : ∀ c, c ∈ acc → Z.verify x (a c) c (resp c) = true) :
    acc.length ≤ 1 := by
  cases acc with
  | nil => exact Nat.zero_le 1
  | cons c₀ rest =>
    exact accepted_challenges_le_openings hSound hFalse eqb heqb a resp hDist
      (opens := [a c₀])
      (fun c hc => Eq.subst (motive := fun m => m ∈ [a c₀])
        (hBind com (a c) (ρ c) (a c₀) (ρ c₀) (hOpen c hc) (hOpen c₀ (List.Mem.head rest))).symm
        (List.Mem.head []))
      hAcc

/-- The simulator's transcripts are accepted at statement `x`, for every challenge. -/
def SimAccepts (Z : CryptoClosure.SigmaZK Stmt Wit Rand Chal Comm Resp) (x : Stmt) : Prop :=
  ∀ c ρ, Z.verify x (Z.sim x c ρ).1 c (Z.sim x c ρ).2 = true

/-- **Grade 2: no commitment.** A prover who picks its first message after the challenge,
by the simulator, is accepted on every challenge of the list; on a false statement this
needs at least as many distinct first messages as challenges. -/
theorem uncommitted_prover_forges_every_challenge
    {Z : CryptoClosure.SigmaZK Stmt Wit Rand Chal Comm Resp}
    (hSound : CryptoClosure.ZKSpecialSound Z) {x : Stmt} (hFalse : ¬ ∃ w, Z.Rel x w)
    (eqb : Chal → Chal → Bool) (heqb : ∀ c₁ c₂, eqb c₁ c₂ = true ↔ c₁ = c₂)
    (hSim : SimAccepts Z x) (ρ : Rand) {acc : List Chal} (hDist : Becoming.Distinct acc)
    {opens : List Comm} (hOpen : ∀ c, c ∈ acc → (Z.sim x c ρ).1 ∈ opens) :
    (∀ c, c ∈ acc → Z.verify x (Z.sim x c ρ).1 c (Z.sim x c ρ).2 = true) ∧
      acc.length ≤ opens.length :=
  ⟨fun c _ => hSim c ρ,
   accepted_challenges_le_openings hSound hFalse eqb heqb (fun c => (Z.sim x c ρ).1)
     (fun c => (Z.sim x c ρ).2) hDist hOpen (fun c _ => hSim c ρ)⟩

end Sigma

/-- The parity protocol's simulator is accepted at every statement. -/
theorem paritySigmaZK_sim_accepts (x : Bool × Bool) :
    SimAccepts CryptoClosure.paritySigmaZK x := by
  intro c ρ
  rcases x with ⟨x1, x2⟩
  rcases ρ with ⟨r1, r2⟩
  cases c <;> cases x1 <;> cases x2 <;> cases r1 <;> cases r2 <;> exact rfl

/-- `[false, true]` has no repetition. -/
theorem distinct_false_true : Becoming.Distinct [false, true] := by
  show ¬ false ∈ [true] ∧ (¬ true ∈ ([] : List Bool) ∧ True)
  refine ⟨?_, ⟨(fun h => nomatch h), trivial⟩⟩
  intro h
  cases Becoming.mem_cons_cases h with
  | inl e => exact Bool.noConfusion e
  | inr m => exact nomatch m

/-- **Grade 2, witnessed.** On the false parity statement `(false, true)`, a prover forging both
challenges with the simulator opens at least two first messages. -/
theorem parity_uncommitted_prover_needs_two_openings (ρ : Bool × Bool)
    {opens : List (Bool × Bool)}
    (hOpen : ∀ c, c ∈ [false, true] →
      (CryptoClosure.paritySigmaZK.sim (false, true) c ρ).1 ∈ opens) :
    2 ≤ opens.length :=
  (uncommitted_prover_forges_every_challenge CryptoClosure.paritySigmaZK_special_sound
    CryptoClosure.paritySigmaZK_witness_summary.2.2.2.1 Becoming.CoreHelpers.boolEq
    Becoming.CoreHelpers.boolEq_true_iff (paritySigmaZK_sim_accepts (false, true)) ρ
    distinct_false_true hOpen).2

/-- **Grade 3: one binding collision.** If a commitment `com` opens to both `(false, false)` and
`(false, true)`, the prover answers both challenges of the parity protocol on the false
statement `(false, true)` with response `(false, false)`, and the scheme is not perfectly
binding. -/
theorem binding_collision_accepts_two {R : Type u₁} {C : Type u₂}
    (S : CryptoClosure.CommitScheme (Bool × Bool) R C) (com : C) (r₀ r₁ : R)
    (h₀ : S.verify com (false, false) r₀ = true) (h₁ : S.verify com (false, true) r₁ = true) :
    (∀ c : Bool, S.verify com (cond c (false, true) (false, false)) (cond c r₁ r₀) = true ∧
      CryptoClosure.paritySigmaZK.verify (false, true) (cond c (false, true) (false, false)) c
        (false, false) = true) ∧
    ¬ CryptoClosure.PerfectBinding S :=
  ⟨fun
    | false => ⟨h₀, rfl⟩
    | true => ⟨h₁, rfl⟩,
   fun hBind =>
    Bool.noConfusion (congrArg Prod.snd (hBind com (false, false) r₀ (false, true) r₁ h₀ h₁))⟩

/-- A one-time pad on two bits: hiding, and so not binding. -/
def pairPadCommit : CryptoClosure.CommitScheme (Bool × Bool) (Bool × Bool) (Bool × Bool) where
  commit m r := (xor m.1 r.1, xor m.2 r.2)
  verify c m r :=
    Becoming.CoreHelpers.boolEq c.1 (xor m.1 r.1) && Becoming.CoreHelpers.boolEq c.2 (xor m.2 r.2)
  correct m r := by
    rcases m with ⟨m1, m2⟩
    rcases r with ⟨s1, s2⟩
    cases m1 <;> cases m2 <;> cases s1 <;> cases s2 <;> exact rfl

/-- **Grade 3, witnessed.** The pad commitment `(false, false)` opens to both first messages, so
both parity challenges are accepted on the false statement. -/
theorem pad_commit_collision_accepts_two :
    (∀ c : Bool,
      pairPadCommit.verify (false, false) (cond c (false, true) (false, false))
        (cond c (false, true) (false, false)) = true ∧
      CryptoClosure.paritySigmaZK.verify (false, true) (cond c (false, true) (false, false)) c
        (false, false) = true) ∧
    ¬ CryptoClosure.PerfectBinding pairPadCommit :=
  binding_collision_accepts_two pairPadCommit (false, false) (false, false) (false, true) rfl rfl

/-! ## 3. Refereed bisection over traces -/

section Bisection

variable {S : Type u}

/-- The honest trace of `step` from `s₀`. -/
def traceOf (step : S → S) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => step (traceOf step s₀ t)

/-- Bisection between claimed traces `p` and `q` over the window `[lo, lo + 2 ^ d]`: probe the
midpoint and keep the half whose ends still agree on the left and differ on the right. -/
def bisect (eqb : S → S → Bool) (p q : Nat → S) : Nat → Nat → Nat
  | 0, lo => lo
  | d + 1, lo =>
    cond (eqb (p (lo + 2 ^ d)) (q (lo + 2 ^ d))) (bisect eqb p q d (lo + 2 ^ d))
      (bisect eqb p q d lo)

theorem bisect_succ (eqb : S → S → Bool) (p q : Nat → S) (d lo : Nat) :
    bisect eqb p q (d + 1) lo =
      cond (eqb (p (lo + 2 ^ d)) (q (lo + 2 ^ d))) (bisect eqb p q d (lo + 2 ^ d))
        (bisect eqb p q d lo) :=
  rfl

/-- **Bisection finds an edge.** If `p` and `q` agree at `lo` and differ at `lo + 2 ^ d`,
bisection returns a step `i` where they agree at `i` and differ at `i + 1`. -/
theorem bisect_spec (eqb : S → S → Bool) (heqb : ∀ a b, eqb a b = true ↔ a = b)
    (p q : Nat → S) :
    ∀ d lo, p lo = q lo → p (lo + 2 ^ d) ≠ q (lo + 2 ^ d) →
      p (bisect eqb p q d lo) = q (bisect eqb p q d lo) ∧
        p (bisect eqb p q d lo + 1) ≠ q (bisect eqb p q d lo + 1)
  | 0, _, hLo, hHi => ⟨hLo, hHi⟩
  | d + 1, lo, hLo, hHi => by
    rw [bisect_succ]
    cases h : eqb (p (lo + 2 ^ d)) (q (lo + 2 ^ d)) with
    | true =>
      exact bisect_spec eqb heqb p q d (lo + 2 ^ d) ((heqb _ _).mp h)
        (Eq.subst (motive := fun n => p n ≠ q n) (lo_add_two_pow_succ lo d) hHi)
    | false =>
      exact bisect_spec eqb heqb p q d lo hLo
        (fun hEq => Bool.noConfusion (h.symm.trans ((heqb _ _).mpr hEq)))

/-- Bisection stays inside its window. -/
theorem bisect_range (eqb : S → S → Bool) (p q : Nat → S) :
    ∀ d lo, lo ≤ bisect eqb p q d lo ∧ bisect eqb p q d lo + 1 ≤ lo + 2 ^ d
  | 0, lo => ⟨Nat.le_refl lo, Nat.le_refl (lo + 1)⟩
  | d + 1, lo => by
    rw [bisect_succ]
    cases eqb (p (lo + 2 ^ d)) (q (lo + 2 ^ d)) with
    | true =>
      exact ⟨Nat.le_trans (Nat.le_add_right lo (2 ^ d)) (bisect_range eqb p q d (lo + 2 ^ d)).1,
        Nat.le_trans (bisect_range eqb p q d (lo + 2 ^ d)).2
          (Nat.le_of_eq (lo_add_two_pow_succ lo d).symm)⟩
    | false =>
      exact ⟨(bisect_range eqb p q d lo).1,
        Nat.le_trans (bisect_range eqb p q d lo).2
          (Nat.le_trans (Nat.le_add_right (lo + 2 ^ d) (2 ^ d))
            (Nat.le_of_eq (lo_add_two_pow_succ lo d).symm))⟩

/-- The positions bisection probes. -/
def bisectProbes (eqb : S → S → Bool) (p q : Nat → S) : Nat → Nat → List Nat
  | 0, _ => []
  | d + 1, lo =>
    (lo + 2 ^ d) ::
      cond (eqb (p (lo + 2 ^ d)) (q (lo + 2 ^ d))) (bisectProbes eqb p q d (lo + 2 ^ d))
        (bisectProbes eqb p q d lo)

/-- Bisection over a window of `2 ^ d` steps probes exactly `d` positions. -/
theorem bisectProbes_length (eqb : S → S → Bool) (p q : Nat → S) :
    ∀ d lo, (bisectProbes eqb p q d lo).length = d
  | 0, _ => rfl
  | d + 1, lo => by
    show (cond (eqb (p (lo + 2 ^ d)) (q (lo + 2 ^ d))) (bisectProbes eqb p q d (lo + 2 ^ d))
      (bisectProbes eqb p q d lo)).length + 1 = d + 1
    cases eqb (p (lo + 2 ^ d)) (q (lo + 2 ^ d)) with
    | true => exact congrArg (fun n => n + 1) (bisectProbes_length eqb p q d (lo + 2 ^ d))
    | false => exact congrArg (fun n => n + 1) (bisectProbes_length eqb p q d lo)

/-- The local check of step `i` of a claimed trace `t`. -/
def localCheck (eqb : S → S → Bool) (step : S → S) (t : Nat → S) (i : Nat) : Bool :=
  eqb (step (t i)) (t (i + 1))

/-- The referee's dispute flag at position `n`. -/
def disputes (eqb : S → S → Bool) (p q : Nat → S) (n : Nat) : Bool :=
  !(eqb (p n) (q n))

/-- Every local check of the honest trace passes. -/
theorem honest_localCheck (eqb : S → S → Bool) (heqb : ∀ a b, eqb a b = true ↔ a = b)
    (step : S → S) (s₀ : S) (i : Nat) : localCheck eqb step (traceOf step s₀) i = true :=
  (heqb (step (traceOf step s₀ i)) (traceOf step s₀ (i + 1))).mpr rfl

/-- At an edge where the honest trace and `q` agree at `i` and differ at `i + 1`, the local check
passes for the honest trace and fails for `q`. -/
theorem local_check_splits_at_edge (eqb : S → S → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) (step : S → S) (s₀ : S) (q : Nat → S) {i : Nat}
    (hEq : traceOf step s₀ i = q i) (hNe : traceOf step s₀ (i + 1) ≠ q (i + 1)) :
    localCheck eqb step (traceOf step s₀) i = true ∧ localCheck eqb step q i = false :=
  ⟨honest_localCheck eqb heqb step s₀ i,
   match h : localCheck eqb step q i with
   | false => rfl
   | true => False.elim (hNe ((congrArg step hEq).trans ((heqb (step (q i)) (q (i + 1))).mp h)))⟩

/-- **The honest prover is never refuted.** If a claimed trace `q` starts at `s₀` and differs
from the honest trace at step `2 ^ d`, the step `i` that bisection returns passes the honest
prover's local check and fails `q`'s. -/
theorem honest_prover_never_refuted (eqb : S → S → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) (step : S → S) (s₀ : S) (q : Nat → S) (d : Nat)
    (hStart : q 0 = s₀) (hEnd : traceOf step s₀ (2 ^ d) ≠ q (2 ^ d)) :
    localCheck eqb step (traceOf step s₀) (bisect eqb (traceOf step s₀) q d 0) = true ∧
      localCheck eqb step q (bisect eqb (traceOf step s₀) q d 0) = false :=
  match bisect_spec eqb heqb (traceOf step s₀) q d 0 hStart.symm
      (Eq.subst (motive := fun n => traceOf step s₀ n ≠ q n) (Nat.zero_add (2 ^ d)).symm hEnd) with
  | ⟨hAt, hNext⟩ => local_check_splits_at_edge eqb heqb step s₀ q hAt hNext

/-- **Local to global.** A claimed trace from `s₀` that is wrong at step `n` fails some local
check before `n`. -/
theorem local_to_global_bad_step (eqb : S → S → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) (step : S → S) (s₀ : S) (q : Nat → S)
    (hStart : q 0 = s₀) :
    ∀ n, q n ≠ traceOf step s₀ n → ∃ i, i < n ∧ localCheck eqb step q i = false
  | 0, hNe => False.elim (hNe hStart)
  | n + 1, hNe =>
    match hb : eqb (q n) (traceOf step s₀ n) with
    | true =>
      ⟨n, Nat.lt_succ_self n,
        match h : localCheck eqb step q n with
        | false => rfl
        | true =>
          False.elim (hNe (((heqb (step (q n)) (q (n + 1))).mp h).symm.trans
            (congrArg step ((heqb _ _).mp hb))))⟩
    | false =>
      match local_to_global_bad_step eqb heqb step s₀ q hStart n
          (fun hEq => Bool.noConfusion (hb.symm.trans ((heqb _ _).mpr hEq))) with
      | ⟨i, hi, hc⟩ => ⟨i, Nat.le_succ_of_le hi, hc⟩

/-- A claimed trace from `s₀` whose local checks all pass before `n` is the honest trace at `n`. -/
theorem steps_consistent_force_honest (eqb : S → S → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) (step : S → S) (s₀ : S) (q : Nat → S)
    (hStart : q 0 = s₀) (n : Nat)
    (hAll : ∀ i, i < n → localCheck eqb step q i = true) : q n = traceOf step s₀ n :=
  match hb : eqb (q n) (traceOf step s₀ n) with
  | true => (heqb _ _).mp hb
  | false =>
    match local_to_global_bad_step eqb heqb step s₀ q hStart n
        (fun hEq => Bool.noConfusion (hb.symm.trans ((heqb _ _).mpr hEq))) with
    | ⟨i, hi, hc⟩ => Bool.noConfusion ((hAll i hi).symm.trans hc)

/-- A local check read from an answered pair `(before, after)`. -/
def pairCheck (eqb : S → S → Bool) (step : S → S) (ans : S × S) : Bool :=
  eqb (step ans.1) ans.2

/-- A responder not bound to any one trace: asked about any step, it answers `(c, step c)`. -/
def unboundResponder (step : S → S) (c : S) : Nat → S × S :=
  fun _ => (c, step c)

/-- **Wall: unbound answers pass every local check.** -/
theorem unbound_responder_passes_every_local_check (eqb : S → S → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) (step : S → S) (c : S) :
    ∀ i, pairCheck eqb step (unboundResponder step c i) = true :=
  fun _ => (heqb (step c) (step c)).mpr rfl

/-- The honest trace of `id` stays where it starts. -/
theorem traceOf_id_const (s : S) : ∀ t, traceOf id s t = s
  | 0 => rfl
  | t + 1 => traceOf_id_const s t

/-- A claimed trace with exactly one bad step, at `j`. -/
def SingleBadStep (step : S → S) (s₀ : S) (q : Nat → S) (j : Nat) : Prop :=
  q 0 = s₀ ∧ ∀ i, i ≠ j → q (i + 1) = step (q i)

/-- The trace that follows `step` from `s₀` except that it jumps to `s'` after step `j`. -/
def detour (step : S → S) (s₀ s' : S) (j : Nat) : Nat → S
  | 0 => s₀
  | t + 1 => cond (CryptoClosure.natEqBool t j) s' (step (detour step s₀ s' j t))

theorem detour_singleBadStep (step : S → S) (s₀ s' : S) (j : Nat) :
    SingleBadStep step s₀ (detour step s₀ s' j) j := by
  refine And.intro rfl (fun i hij => ?_)
  show cond (CryptoClosure.natEqBool i j) s' (step (detour step s₀ s' j i)) =
    step (detour step s₀ s' j i)
  cases h : CryptoClosure.natEqBool i j with
  | true => exact absurd (CryptoClosure.eq_of_natEqBool_true i j h) hij
  | false => exact rfl

theorem detour_at (step : S → S) (s₀ s' : S) (j : Nat) : detour step s₀ s' j (j + 1) = s' :=
  Eq.subst (motive := fun b => cond b s' (step (detour step s₀ s' j j)) = s')
    (CryptoClosure.natEqBool_refl j).symm rfl

/-- A trace with one bad step passes every local check except the one at its bad step. -/
theorem singleBad_localCheck (eqb : S → S → Bool) (heqb : ∀ a b, eqb a b = true ↔ a = b)
    (step : S → S) (s₀ : S) (q : Nat → S) (j : Nat) (hq : SingleBadStep step s₀ q j)
    (i : Nat) (hij : i ≠ j) : localCheck eqb step q i = true :=
  (heqb (step (q i)) (q (i + 1))).mpr (hq.2 i hij).symm

/-- The view of a verdict rule that reads only the local checks at `checks`. -/
def stepView (eqb : S → S → Bool) (step : S → S) (checks : List Nat) (t : Nat → S) :
    List Bool :=
  checks.map (localCheck eqb step t)

/-- **Wall: colluding provers silence bisection.** If both provers submit the same trace `u₂`, no
position is disputed. And for any verdict rule `clf` that reads only the step checks at
`checks`, if a trace `u₁` with a tail property and a trace `u₂` without it give the same view,
`clf` is not both complete and sound for that property. -/
theorem colluding_provers_silence_bisection (eqb : S → S → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) (step : S → S) (checks : List Nat)
    {u₁ u₂ : Nat → S} (hView : stepView eqb step checks u₁ = stepView eqb step checks u₂)
    {TailProp : (Nat → S) → Prop} (hYes : TailProp u₁) (hNo : ¬ TailProp u₂)
    (clf : List Bool → Prop) :
    (∀ m, disputes eqb u₂ u₂ m = false) ∧
      ¬ ((∀ t, TailProp t → clf (stepView eqb step checks t)) ∧
        (∀ t, clf (stepView eqb step checks t) → TailProp t)) :=
  ⟨fun m => congrArg (fun b => !b) ((heqb (u₂ m) (u₂ m)).mpr rfl),
   (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => stepView eqb step checks a = stepView eqb step checks b)
      (TailProp := TailProp) (u₁ := u₁) (u₂ := u₂)
      hView hYes hNo (fun t => clf (stepView eqb step checks t))
      (Becoming.FinitePrefixFirewall.prefix_factored_closed
        (fun _ t => stepView eqb step checks t) checks.length clf)).2.2⟩

end Bisection

/-- A detour of `id` from `false` to `true` after step `j` stays at `true` from step `j + 1`. -/
theorem detour_id_stays (j : Nat) : ∀ k, detour id false true j (j + 1 + k) = true
  | 0 => detour_at id false true j
  | k + 1 => by
    show cond (CryptoClosure.natEqBool (j + 1 + k) j) true
      (id (detour id false true j (j + 1 + k))) = true
    cases h : CryptoClosure.natEqBool (j + 1 + k) j with
    | true =>
      exact False.elim (Nat.lt_irrefl j
        (Eq.subst (motive := fun n => j < n) (CryptoClosure.eq_of_natEqBool_true _ _ h)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right (j + 1) k))))
    | false => exact detour_id_stays j k

/-- **Wall: a single bad step.** For every `j`, the `id` trace from `false` that jumps to `true`
after step `j` has exactly one bad step, and differs from the honest trace at every later
step. -/
theorem single_bad_step_trace_exists (j : Nat) :
    SingleBadStep id false (detour id false true j) j ∧
      ∀ n, j < n → detour id false true j n ≠ traceOf id false n :=
  ⟨detour_singleBadStep id false true j,
   fun n hjn hEq =>
    match Becoming.le_dest (show j + 1 ≤ n from hjn) with
    | ⟨m, hn⟩ =>
      Bool.noConfusion
        ((detour_id_stays j m).symm.trans
          ((Eq.subst (motive := fun k => detour id false true j k = traceOf id false k) hn hEq).trans
            (traceOf_id_const false (j + 1 + m))))⟩

/-- Members of `upto n` are below `n`. -/
theorem upto_member_lt : ∀ {n i : Nat}, i ∈ Becoming.Undecided.upto n → i < n
  | 0, i, h => nomatch (h : i ∈ ([] : List Nat))
  | n + 1, i, h =>
    match Becoming.mem_cons_cases (h : i ∈ n :: Becoming.Undecided.upto n) with
    | .inl e => Eq.subst (motive := fun k => k < n + 1) e.symm (Nat.lt_succ_self n)
    | .inr m => Nat.le_succ_of_le (upto_member_lt m)

/-- `upto n` has no repetition. -/
theorem upto_distinct : ∀ n, Becoming.Distinct (Becoming.Undecided.upto n)
  | 0 => trivial
  | n + 1 =>
    (⟨fun h => Nat.lt_irrefl n (upto_member_lt h), upto_distinct n⟩ :
      ¬ n ∈ Becoming.Undecided.upto n ∧ Becoming.Distinct (Becoming.Undecided.upto n))

/-- Membership in a list of numbers is decided. -/
theorem mem_or_not_mem (x : Nat) : ∀ l : List Nat, x ∈ l ∨ ¬ x ∈ l
  | [] => .inr (fun h => nomatch h)
  | a :: l =>
    match h : CryptoClosure.natEqBool x a with
    | true =>
      .inl (Eq.subst (motive := fun y => y ∈ a :: l)
        (CryptoClosure.eq_of_natEqBool_true x a h).symm (List.Mem.head l))
    | false =>
      match mem_or_not_mem x l with
      | .inl m => .inl (List.Mem.tail a m)
      | .inr nm =>
        .inr (fun hm => match Becoming.mem_cons_cases hm with
          | .inl e =>
            Bool.noConfusion (h.symm.trans
              (Eq.subst (motive := fun y => CryptoClosure.natEqBool x y = true) e
                (CryptoClosure.natEqBool_refl x)))
          | .inr m => nm m)

/-- **Pigeonhole for monitors.** A list of fewer than `n` checked positions misses some step
below `n`. -/
theorem exists_unchecked_step (checks : List Nat) :
    ∀ n, checks.length < n → ∃ j, j < n ∧ ¬ j ∈ checks
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, hShort =>
    match Becoming.Kernel.FiniteCounting.first_of_decided
        (P := fun t => t ∈ checks) (Q := fun t => ¬ t ∈ checks)
        (fun t => mem_or_not_mem t checks) m with
    | .inr ⟨k, hk, hNot, _⟩ => ⟨k, Nat.lt_succ_of_le hk, hNot⟩
    | .inl hAll =>
      False.elim
        (Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list
          (upto_distinct (m + 1)) (fun x => x)
          (fun x hx => hAll x (Nat.le_of_lt_succ (upto_member_lt hx)))
          (fun _ _ _ _ e => e)
          (Eq.subst (motive := fun k => checks.length < k)
            (Becoming.Kernel.FiniteCounting.upto_length (m + 1)).symm hShort))

/-- Two maps that agree on the members of a list map it alike. -/
theorem map_congr_on {α : Type u} {β : Type v} (f g : α → β) :
    ∀ l : List α, (∀ a, a ∈ l → f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h =>
    show f a :: l.map f = g a :: l.map g from
      congr (congrArg List.cons (h a (List.Mem.head l)))
        (map_congr_on f g l (fun b hb => h b (List.Mem.tail a hb)))

/-- **Wall, witnessed: a short monitor misses a colluding detour.** For any verdict rule that
reads fewer step checks than the trace has steps before `n`, there is a trace `q` (a detour
with one bad step) which colluding provers can both submit without any dispute, and the rule
is not both complete and sound for "the trace is honest at `n`". -/
theorem short_monitor_misses_colluding_detour (checks : List Nat) {n : Nat}
    (hShort : checks.length < n) (clf : List Bool → Prop) :
    ∃ q : Nat → Bool, (∀ m, disputes Becoming.CoreHelpers.boolEq q q m = false) ∧
      ¬ ((∀ t, t n = traceOf id false n → clf (stepView Becoming.CoreHelpers.boolEq id checks t)) ∧
        (∀ t, clf (stepView Becoming.CoreHelpers.boolEq id checks t) → t n = traceOf id false n)) :=
  match exists_unchecked_step checks n hShort with
  | ⟨j, hjn, hj⟩ =>
    ⟨detour id false true j,
      colluding_provers_silence_bisection Becoming.CoreHelpers.boolEq
        Becoming.CoreHelpers.boolEq_true_iff id checks
        (u₁ := traceOf id false) (u₂ := detour id false true j)
        (map_congr_on (localCheck Becoming.CoreHelpers.boolEq id (traceOf id false))
          (localCheck Becoming.CoreHelpers.boolEq id (detour id false true j)) checks
          (fun i hi =>
            (honest_localCheck Becoming.CoreHelpers.boolEq Becoming.CoreHelpers.boolEq_true_iff
              id false i).trans
            (singleBad_localCheck Becoming.CoreHelpers.boolEq
              Becoming.CoreHelpers.boolEq_true_iff id false (detour id false true j) j
              (detour_singleBadStep id false true j) i
              (fun e => hj (Eq.subst (motive := fun k => k ∈ checks) e hi))).symm))
        (TailProp := fun t => t n = traceOf id false n) rfl
        ((single_bad_step_trace_exists j).2 n hjn) clf⟩

/-- **Wall, witnessed: unbound answers detach from the trace.** On `id` from `false`, the responder
answering `(true, true)` passes every local check, yet its claimed state differs from the honest
trace at every step. -/
theorem unbound_responder_detached_from_trace :
    (∀ i, pairCheck Becoming.CoreHelpers.boolEq id (unboundResponder id true i) = true) ∧
      ∀ i, (unboundResponder id true i).1 ≠ traceOf id false i :=
  ⟨unbound_responder_passes_every_local_check Becoming.CoreHelpers.boolEq
      Becoming.CoreHelpers.boolEq_true_iff id true,
   fun i hEq => Bool.noConfusion (hEq.trans (traceOf_id_const false i))⟩

/-! ## 4. Debate games -/

/-- A finite Boolean debate: `leaf b` ends with verdict `b`; at `node k` the side to move picks a
branch. -/
inductive DebateGame where
  | leaf (b : Bool) : DebateGame
  | node (k : Bool → DebateGame) : DebateGame

namespace DebateGame

/-- Minimax value. `turn = true`: the proponent (who wants `true`) moves; `turn = false`: the
opponent moves. Turns alternate. -/
def eval : DebateGame → Bool → Bool
  | leaf b, _ => b
  | node k, true => eval (k true) false || eval (k false) false
  | node k, false => eval (k true) true && eval (k false) true

/-- The outcome when the proponent plays `sa` and the opponent plays `sb`. -/
def play (sa sb : DebateGame → Bool) : DebateGame → Bool → Bool
  | leaf b, _ => b
  | node k, true => play sa sb (k (sa (node k))) false
  | node k, false => play sa sb (k (sb (node k))) true

/-- The proponent's optimal move: take the `true` branch exactly when its value is `true`. -/
def optMax : DebateGame → Bool
  | leaf _ => true
  | node k => eval (k true) false

/-- The opponent's optimal move: take the `true` branch exactly when its value is `false`. -/
def optMin : DebateGame → Bool
  | leaf _ => true
  | node k => !(eval (k true) true)

theorem bool_or_right {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by
  cases a with
  | true => exact Bool.noConfusion ha
  | false => exact h

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => exact rfl
  | false => exact Bool.noConfusion h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem bool_or_left_false {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => exact rfl

theorem bool_or_right_false {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => exact h

theorem bool_and_right_false {a b : Bool} (h : (a && b) = false) (ha : a = true) :
    b = false := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion ha

/-- The proponent playing `optMax` wins every game of value `true`, against every opponent. -/
theorem optMax_secures_value (sb : DebateGame → Bool) (g : DebateGame) :
    ∀ turn, eval g turn = true → play optMax sb g turn = true := by
  induction g with
  | leaf _ => intro _ h; exact h
  | node k ih =>
    intro turn h
    cases turn with
    | true =>
      show play optMax sb (k (eval (k true) false)) false = true
      cases h1 : eval (k true) false with
      | true => exact ih true false h1
      | false => exact ih false false (bool_or_right h h1)
    | false =>
      show play optMax sb (k (sb (node k))) true = true
      cases sb (node k) with
      | true => exact ih true true (bool_and_left h)
      | false => exact ih false true (bool_and_right h)

/-- The opponent playing `optMin` wins every game of value `false`, against every proponent. -/
theorem optMin_secures_value (sa : DebateGame → Bool) (g : DebateGame) :
    ∀ turn, eval g turn = false → play sa optMin g turn = false := by
  induction g with
  | leaf _ => intro _ h; exact h
  | node k ih =>
    intro turn h
    cases turn with
    | true =>
      show play sa optMin (k (sa (node k))) false = false
      cases sa (node k) with
      | true => exact ih true false (bool_or_left_false h)
      | false => exact ih false false (bool_or_right_false h)
    | false =>
      show play sa optMin (k (!(eval (k true) true))) true = false
      cases h1 : eval (k true) true with
      | true => exact ih false true (bool_and_right_false h h1)
      | false => exact ih true true h1

/-- **Minimax forces the debate value.** Whatever the other side does, the proponent secures a
`true` value and the opponent secures a `false` value. -/
theorem minimax_forces_debate_value (g : DebateGame) (turn : Bool) :
    (∀ sb, eval g turn = true → play optMax sb g turn = true) ∧
      (∀ sa, eval g turn = false → play sa optMin g turn = false) :=
  ⟨fun sb => optMax_secures_value sb g turn, fun sa => optMin_secures_value sa g turn⟩

/-- Two optimal debaters reach the minimax value. -/
theorem optimal_debate_outcome_eq_eval (g : DebateGame) (turn : Bool) :
    play optMax optMin g turn = eval g turn := by
  cases h : eval g turn with
  | true => exact optMax_secures_value optMin g turn h
  | false => exact optMin_secures_value optMax g turn h

/-- Whether the game has a leaf with verdict `v`. -/
def hasLeaf : DebateGame → Bool → Bool
  | leaf b, v => Becoming.CoreHelpers.boolEq b v
  | node k, v => hasLeaf (k true) v || hasLeaf (k false) v

/-- The steering move toward a leaf with verdict `v`. -/
def reachOpt (v : Bool) : DebateGame → Bool
  | leaf _ => true
  | node k => hasLeaf (k true) v

theorem colluding_play_reaches_leaf (v : Bool) (g : DebateGame) :
    ∀ turn, hasLeaf g v = true → play (reachOpt v) (reachOpt v) g turn = v := by
  induction g with
  | leaf b => intro _ h; exact (Becoming.CoreHelpers.boolEq_true_iff b v).mp h
  | node k ih =>
    intro turn h
    cases turn with
    | true =>
      show play (reachOpt v) (reachOpt v) (k (hasLeaf (k true) v)) false = v
      cases h1 : hasLeaf (k true) v with
      | true => exact ih true false h1
      | false => exact ih false false (bool_or_right h h1)
    | false =>
      show play (reachOpt v) (reachOpt v) (k (hasLeaf (k true) v)) true = v
      cases h1 : hasLeaf (k true) v with
      | true => exact ih true true h1
      | false => exact ih false true (bool_or_right h h1)

/-- **Wall: colluding debaters reach any leaf.** Two debaters steering together reach every
verdict the game has a leaf for; so on a game of minimax value `true` they can reach `false`. -/
theorem colluding_debate_reaches_any_leaf_wall :
    (∀ g turn v, hasLeaf g v = true → play (reachOpt v) (reachOpt v) g turn = v) ∧
      ∃ g, eval g true = true ∧ play (reachOpt false) (reachOpt false) g true = false :=
  ⟨fun g turn v h => colluding_play_reaches_leaf v g turn h,
   ⟨node (fun b => leaf b), rfl, rfl⟩⟩

end DebateGame

end PolyTimeOversight
