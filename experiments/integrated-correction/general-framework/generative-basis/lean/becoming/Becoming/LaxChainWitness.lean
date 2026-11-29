import Becoming.LaxChain

/-!
# A push-and-damp tower with slack at every link (`Becoming.LaxChainWitness`)

An instance of `lax_kernel_of_chain_certificate` at every depth, with excursion slack `a n` at
every link `n` and boundary slack `a n` at every finer link `n ≥ 1` (nonzero when the pushes are);
the base link's boundary slack is `0`, and its push sits in its gain `(r + a 0 + 1) / 2`.
Every instance here has the refinements `k ↦ 2 k` and identity moduli, so the moduli
composition in `LaxSim.chain_eps` and `LaxSim.chain_eta` is proved but not exercised here.

* **Scheduled processes.** A value in `Nat` moves by a schedule of steps, each a push by some
  amount or a damp toward the set point `c` (`WitnessChain.Kind`, `WitnessChain.Sched`). Refining
  a schedule by `a` splits each step in two: first a push, of `a` before a damp and of `0` before
  a push, then the step itself (`WitnessChain.Sched.refine`). The refined process is lax-simulated
  by the coarse one, two fine steps per coarse step, values read verbatim, for any gain and slack
  covering both kinds of block (`WitnessChain.Sched.link`).
* **The tower.** Level `0` damps at every step; level `n + 1` is level `n` refined by `a n`
  (`WitnessChain.sched`). Link `n ≥ 1` has gain `r ↦ r - a n`, boundary slack `a n` and excursion
  slack `a n`; the base link has gain `r ↦ (r + a 0 + 1) / 2`, boundary slack `0` and excursion
  slack `a 0` (`WitnessChain.sim`). The composed chain is `WitnessChain.tower`.
* **The transfer at every depth and push profile.** Level `n + 1`, started at the set point, stays
  within the certified margin of it for every radius meeting the absorption premise
  (`WitnessChain.kernel_of_absorbs`), one call of `lax_kernel_of_chain_certificate`; in plain data,
  within `(a 0 + 2E) + (a 0 + 2E)` where `E` is the sum of the finer pushes
  (`WitnessChain.kernel_sum`).
* **Four levels, numbers.** With every push `1` and set point `40`, the composed boundary slack is
  `2`, the excursion slack `5`, the least absorbing radius `5`, the certified margin `10`; the
  guard `10` is kept and the guard `4` is not (`WitnessChain.ones_kernel`,
  `WitnessChain.ones_reaches`). With the third level's push raised to `4`, every radius meeting
  the premise is at least `11`, the margin at a radius `D` is `D + 11`, so every accepted radius
  gives margin at least `22` and no radius meets both the absorption premise and margin at most
  `10`; and the same guard `10` from the same start is left (`WitnessChain.raised_least`,
  `WitnessChain.raised_margin`, `WitnessChain.raised_accepted_margin`,
  `WitnessChain.raised_no_radius`, `WitnessChain.raised_leaves`).

Not proved: that the margin is attained (the instance's certified bound is `10`, the deviation
shown reached is `5`); that the absorption premise is necessary.

AI-written, 29 November 2026. Every declaration compiles with an empty axiom report.
-/

namespace Becoming

open Generative

namespace WitnessChain

/-! ## Scheduled processes and one refinement step -/

/-- What one step does to the value: add `u`, or damp toward the set point. -/
inductive Kind where
  | push (u : Nat)
  | damp

/-- The value after one step of the given kind, set point `c`. -/
def Kind.act (c : Nat) : Kind → Nat → Nat
  | .push u, x => x + u
  | .damp, x => WitnessTwoScale.damp c x

/-- The push put before a step when it is split in two: `a` before a damp, none before a push. -/
def Kind.pre (a : Nat) : Kind → Nat
  | .push _ => 0
  | .damp => a

/-- Bound on the distance after one split step, from distance `r` before it. -/
def Kind.after (a : Nat) : Kind → Nat → Nat
  | .push _, r => r
  | .damp, r => (r + a + 1) / 2

/-- A schedule of step kinds over phases `Φ`. -/
structure Sched (Φ : Type) where
  kind : Φ → Kind
  next : Φ → Φ
  start : Φ

/-- The phase after `t` steps. -/
def Sched.phase {Φ : Type} (G : Sched Φ) : Nat → Φ
  | 0 => G.start
  | t + 1 => G.next (G.phase t)

/-- One step of the scheduled process: the value moves by the phase's kind; the phase advances. -/
def Sched.move {Φ : Type} (c : Nat) (G : Sched Φ) (s : Nat × Φ) (_ : Unit) : Nat × Φ :=
  ((G.kind s.2).act c s.1, G.next s.2)

/-- The scheduled process with set point `c`. -/
def Sched.proc {Φ : Type} (c : Nat) (G : Sched Φ) : Process (Nat × Φ) Unit :=
  Viability.disturbed (G.move c) (fun _ => True)

/-- Each step is split in two: first a push of `(kind).pre a`, then the step itself. -/
def Sched.refine {Φ : Type} (a : Nat) (G : Sched Φ) : Sched (Φ × Bool) where
  kind p := match p.2 with
    | false => .push ((G.kind p.1).pre a)
    | true => G.kind p.1
  next p := match p.2 with
    | false => (p.1, true)
    | true => (G.next p.1, false)
  start := (G.start, false)

theorem unit_len2 (w : List Unit) (hw : w.length = 2) : w = [(), ()] := by
  cases w with
  | nil => exact absurd hw (Nat.ne_of_lt (Nat.succ_pos 1))
  | cons a w1 => cases w1 with
    | nil => exact absurd hw (Nat.ne_of_lt (Nat.lt_succ_self 1))
    | cons b w2 => cases w2 with
      | nil => cases a; cases b; rfl
      | cons _ _ =>
        exact absurd hw (Nat.ne_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))

theorem unit_lt2 (w : List Unit) (hw : w.length < 2) : w = [] ∨ w = [()] := by
  cases w with
  | nil => exact Or.inl rfl
  | cons a w1 => cases w1 with
    | nil => cases a; exact Or.inr rfl
    | cons _ _ => exact absurd hw (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

/-- The set point is fixed by the damp. -/
theorem damp_self (c : Nat) : WitnessTwoScale.damp c c = c :=
  show (if c < c then c - (c - c) / 2 else c + (c - c) / 2) = c from
  (CoreHelpers.ite_neg' (Nat.lt_irrefl c)).trans
    (congrArg (fun t => c + t / 2) (sub_eq_zero_of_le (Nat.le_refl c)))

/-- A push moves the distance by at most the push. -/
theorem dist_push (x y a : Nat) : distNat (x + a) y ≤ distNat x y + a :=
  Nat.le_trans (distNat_add_le x y a 0)
    (Nat.le_of_eq (congrArg (distNat x y + ·)
      (congrArg (a + ·) (sub_eq_zero_of_le (Nat.zero_le a)) : distNat a 0 = a + 0)))

theorem half_double (q : Nat) : (q + q + 1) / 2 = q :=
  (congrArg (fun t => (t + 1) / 2) ((Nat.two_mul q).symm.trans (Nat.mul_comm 2 q))).trans
    (CoreHelpers.div_mul_add_rem (by decide : 0 < 2) (by decide : 1 < 2) q)

theorem Kind.pre_le (a : Nat) : ∀ κ : Kind, κ.pre a ≤ a
  | .push _ => Nat.zero_le a
  | .damp => Nat.le_refl a

/-- One split step from distance at most `r`: the fine value pushed by `κ.pre a` and then moved
by `κ`, against the coarse value moved by `κ`, is within `κ.after a r`. -/
theorem Kind.block (c a : Nat) : ∀ (κ : Kind) (x y r : Nat), distNat x y ≤ r →
    distNat (κ.act c (x + κ.pre a)) (κ.act c y) ≤ κ.after a r
  | .push u, x, y, _, h =>
    Nat.le_trans (distNat_add_le x y u u) (Nat.add_le_add h (Nat.le_of_eq (distNat_self u)))
  | .damp, x, y, _, h =>
    Nat.le_trans (WitnessTwoScale.damp_lip c (x + a) y)
      (CoreHelpers.div_mono_nat
        (Nat.add_le_add_right (Nat.le_trans (dist_push x y a) (Nat.add_le_add_right h a)) 1) 2)

/-- Both kinds of block are covered by gain `r ↦ r - a` and slack `a`. -/
theorem Kind.after_le (a : Nat) : ∀ (κ : Kind) (r : Nat), κ.after a r ≤ (r - a) + a
  | .push _, r => CoreHelpers.le_sub_add_nat r a
  | .damp, r =>
    match Nat.le_total r a with
    | .inl le =>
      Nat.le_trans
        (CoreHelpers.div_mono_nat (Nat.add_le_add_right (Nat.add_le_add_right le a) 1) 2)
        (Nat.le_trans (Nat.le_of_eq (half_double a)) (Nat.le_add_left a (r - a)))
    | .inr ge =>
      Nat.le_trans
        (CoreHelpers.div_mono_nat (Nat.add_le_add_right (Nat.add_le_add_left ge r) 1) 2)
        (Nat.le_trans (Nat.le_of_eq (half_double r)) (CoreHelpers.le_sub_add_nat r a))

/-- After `2 k` refined steps the refined phase is the coarse phase after `k` steps, at the
start of its split. -/
theorem Sched.refine_phase {Φ : Type} (a : Nat) (G : Sched Φ) :
    ∀ k, (G.refine a).phase (2 * k) = (G.phase k, false)
  | 0 => rfl
  | k + 1 =>
    congrArg (fun p => (G.refine a).next ((G.refine a).next p)) (Sched.refine_phase a G k)

/-- A scheduled process is lax-simulated by its refinement: two fine steps per coarse step,
values read verbatim, excursion slack `a`, for any monotone gain `α` and slack `ε` covering both
kinds of block. -/
def Sched.link {Φ : Type} (c a : Nat) (G : Sched Φ) (α : Nat → Nat) (ε : Nat)
    (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂)
    (cover : ∀ φ r, (G.kind φ).after a r ≤ α r + ε) :
    LaxSim ((G.refine a).proc c) (G.proc c) (fun s => (s.1, s.2.1)) (fun k => 2 * k)
      (SlackDist.pullback Prod.fst SlackDist.nat) where
  strict _ := Nat.lt_add_of_pos_right (by decide : 0 < 2)
  Epoch t s := s.2 = (G.refine a).phase t
  EpochQ k q := q.2 = G.phase k
  epoch_step t s _ s' ep step := by
    obtain ⟨_, moved⟩ := step
    subst moved
    exact congrArg (G.refine a).next ep
  epoch_proj k s ep := congrArg Prod.fst (ep.trans (Sched.refine_phase a G k))
  α := α
  β := id
  α_mono := α_mono
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := ε
  η := a
  sim_block k s q r w s' ep epQ d_le w_len tr := by
    have w2 : w.length = 2 := w_len.trans (Naturals.add_sub_cancel_left (2 * k) 2)
    have hw : w = [(), ()] := unit_len2 w w2
    subst hw
    have hs' : s' = (G.refine a).move c ((G.refine a).move c s ()) () :=
      ((Viability.trace_disturbed_iff.mp tr).2).symm
    subst hs'
    obtain ⟨x, φ⟩ := s
    obtain ⟨y, ψ⟩ := q
    have hφ : φ = (G.phase k, false) := ep.trans (Sched.refine_phase a G k)
    have hψ : ψ = G.phase k := epQ
    subst hφ
    subst hψ
    exact ⟨(), G.move c (y, G.phase k) (), ⟨trivial, rfl⟩, rfl,
      Nat.le_trans (Kind.block c a (G.kind (G.phase k)) x y r d_le) (cover (G.phase k) r)⟩
  excursion k s q r w₁ u ep epQ d_le w₁_lt tr := by
    have w2 : w₁.length < 2 :=
      Nat.lt_of_lt_of_le w₁_lt (Nat.le_of_eq (Naturals.add_sub_cancel_left (2 * k) 2))
    obtain ⟨x, φ⟩ := s
    obtain ⟨y, ψ⟩ := q
    have hφ : φ = (G.phase k, false) := ep.trans (Sched.refine_phase a G k)
    have hψ : ψ = G.phase k := epQ
    subst hφ
    subst hψ
    cases unit_lt2 w₁ w2 with
    | inl h0 =>
      subst h0
      have hu : u = (x, (G.phase k, false)) := ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      exact Nat.le_trans d_le (Nat.le_add_right r a)
    | inr h1 =>
      subst h1
      have hu : u = (G.refine a).move c (x, (G.phase k, false)) () :=
        ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      exact Nat.le_trans (dist_push x y ((G.kind (G.phase k)).pre a))
        (Nat.add_le_add d_le (Kind.pre_le a (G.kind (G.phase k))))

/-! ## The tower -/

/-- The phases of level `n`: one bit per refinement. -/
def Φ : Nat → Type
  | 0 => Unit
  | n + 1 => Φ n × Bool

/-- Level `0` damps toward the set point at every step; level `n + 1` is level `n` with every
step split in two and a push `a n` put before each damp. -/
def sched (a : Nat → Nat) : ∀ n, Sched (Φ n)
  | 0 => ⟨fun _ => .damp, fun φ => φ, ()⟩
  | n + 1 => (sched a n).refine (a n)

/-- The projection from level `n + 1` to level `n`: the value, and the coarse phase. -/
def down (n : Nat) (s : Nat × (Φ n × Bool)) : Nat × Φ n := (s.1, s.2.1)

/-- The boundary gain of link `n`. -/
def linkGain (a : Nat → Nat) : Nat → Nat → Nat
  | 0, r => (r + a 0 + 1) / 2
  | n + 1, r => r - a (n + 1)

/-- The boundary slack of link `n`. -/
def linkSlack (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => a (n + 1)

theorem linkGain_mono (a : Nat → Nat) (n : Nat) {r₁ r₂ : Nat} (le : r₁ ≤ r₂) :
    linkGain a n r₁ ≤ linkGain a n r₂ :=
  match n with
  | 0 => CoreHelpers.div_mono_nat (Nat.add_le_add_right (Nat.add_le_add_right le (a 0)) 1) 2
  | n + 1 =>
    Naturals.sub_le_of_le_add (Nat.le_trans le (CoreHelpers.le_add_sub_self_nat r₂ (a (n + 1))))

/-- Gain and slack of link `n` cover both kinds of block of level `n`. -/
theorem link_cover (a : Nat → Nat) : ∀ n φ r,
    ((sched a n).kind φ).after (a n) r ≤ linkGain a n r + linkSlack a n
  | 0, _, _ => Nat.le_refl _
  | n + 1, _, r => Kind.after_le (a (n + 1)) _ r

/-- Link `n`, from level `n + 1` to level `n`: one `Sched.link` call for every `n`. -/
def sim (c : Nat) (a : Nat → Nat) (n : Nat) :
    LaxSim ((sched a (n + 1)).proc c) ((sched a n).proc c) (down n) (fun k => 2 * k)
      (SlackDist.pullback Prod.fst SlackDist.nat) :=
  (sched a n).link c (a n) (linkGain a n) (linkSlack a n) (linkGain_mono a n) (link_cover a n)

/-- Each finer link absorbs at radius `a (n + 1)`. -/
theorem absorb_link (c : Nat) (a : Nat → Nat) : ∀ n,
    (sim c a (n + 1)).α (a (n + 1)) + (sim c a (n + 1)).ε ≤ a (n + 1) :=
  fun n => Nat.le_of_eq
    ((congrArg (· + a (n + 1)) (sub_eq_zero_of_le (Nat.le_refl (a (n + 1))))).trans
      (Nat.zero_add (a (n + 1))))

/-- The composed chain of the tower: refinements `k ↦ 2 k`, identity moduli, absorbing radius
`a (k + 1)` for link `k + 1`. -/
def tower (c : Nat) (a : Nat → Nat) :=
  LaxSim.chain (fun _ k => 2 * k) (fun n => Nat × Φ n) (fun _ => Unit)
    (fun n => (sched a n).proc c) down (fun _ => SlackDist.pullback Prod.fst SlackDist.nat)
    (sim c a) (fun _ _ _ e => e) (fun _ d => d) (fun _ _ _ e => e) (fun _ _ _ => Nat.le_refl _)
    (fun k => a (k + 1)) (absorb_link c a)

/-! ## The two premise expressions of the law at the tower, and the transfer -/

/-- The absorption premise of `lax_kernel_of_chain_certificate` at the tower. -/
def Absorbs (c : Nat) (a : Nat → Nat) (n D : Nat) : Prop :=
  (sim c a 0).α D + ((sim c a 0).ε +
    total (steps 0 n) (fun k => LaxSim.chainMod (fun _ d => d) k (a (k + 1)))) ≤ D

/-- The margin `lax_kernel_of_chain_certificate` certifies at the tower for radius `D`. -/
def margin (c : Nat) (a : Nat → Nat) (n D : Nat) : Nat :=
  (sim c a 0).β D + ((sim c a 0).η + total (steps 0 n)
    (fun k => LaxSim.chainMod (fun _ d => d) k
      ((sim c a (k + 1)).β (a (k + 1)) + (sim c a (k + 1)).η)))

theorem readsAlong_double_zero : ∀ m, readsAlong (fun _ k => 2 * k) m 0 = 0
  | 0 => rfl
  | m + 1 => congrArg (2 * ·) (readsAlong_double_zero m)

theorem chainProj_down_fst : ∀ n (u : Nat × Φ (n + 1)),
    (LaxSim.chainProj (S_at := fun n => Nat × Φ n) down n u).1 = u.1
  | 0, _ => rfl
  | n + 1, u => chainProj_down_fst n (down (n + 1) u)

/-- At level `0` the set point is a certificate for itself. -/
theorem base_cert (c : Nat) (a : Nat → Nat) :
    Viability.Certificate ((sched a 0).proc c) (fun q => q.1 = c) (fun q => q.1 = c) where
  within _ h := h
  closed _ _ _ step h := by
    obtain ⟨_, moved⟩ := step
    subst moved
    exact (congrArg (WitnessTwoScale.damp c) h).trans (damp_self c)

/-- For every push profile, depth and radius meeting the absorption premise, level `n + 1`
started at the set point stays within the certified margin of it. Sufficient, not attained. -/
theorem kernel_of_absorbs (c : Nat) (a : Nat → Nat) (n D : Nat) (h : Absorbs c a n D) :
    Viability.Kernel ((sched a (n + 1)).proc c) (fun u => distNat u.1 c ≤ margin c a n D)
      (c, (sched a (n + 1)).start) :=
  lax_kernel_of_chain_certificate (fun _ k => 2 * k) (fun n => Nat × Φ n) (fun _ => Unit)
    (fun n => (sched a n).proc c) down (fun _ => SlackDist.pullback Prod.fst SlackDist.nat)
    (sim c a) (fun _ _ _ e => e) (fun _ d => d) (fun _ _ _ e => e) (fun _ _ _ => Nat.le_refl _)
    (fun k => a (k + 1)) (absorb_link c a) n
    (guardS := fun u => distNat u.1 c ≤ margin c a n D)
    (s₀ := (c, (sched a (n + 1)).start))
    (base_cert c a) D h
    (fun _ u gq hd => Nat.le_trans (Nat.le_of_eq
      ((congrArg (distNat · c) (chainProj_down_fst n u).symm).trans
        (congrArg (distNat (LaxSim.chainProj (S_at := fun n => Nat × Φ n) down n u).1)
          gq.symm))) hd)
    (congrArg (sched a (n + 1)).phase (readsAlong_double_zero (n + 1))).symm
    (chainProj_down_fst n (c, (sched a (n + 1)).start))

/-- The absorption premise holds at radius `a 0 + 2 E`, `E` the sum of the finer pushes. -/
theorem absorbs_sum (c : Nat) (a : Nat → Nat) (n : Nat) :
    Absorbs c a n (a 0 + total (steps 0 n) (fun k => a (k + 1)) +
      total (steps 0 n) (fun k => a (k + 1))) :=
  have hT : total (steps 0 n) (fun k => LaxSim.chainMod (fun _ d => d) k (a (k + 1))) =
      total (steps 0 n) (fun k => a (k + 1)) :=
    total_congr_on fun k _ => LaxSim.chainMod_id k (a (k + 1))
  have hD : a 0 + total (steps 0 n) (fun k => a (k + 1)) + total (steps 0 n) (fun k => a (k + 1)) +
        a 0 =
      (a 0 + total (steps 0 n) (fun k => a (k + 1))) +
        (a 0 + total (steps 0 n) (fun k => a (k + 1))) :=
    (Nat.add_assoc (a 0 + total (steps 0 n) (fun k => a (k + 1)))
        (total (steps 0 n) (fun k => a (k + 1))) (a 0)).trans
      (congrArg (a 0 + total (steps 0 n) (fun k => a (k + 1)) + ·)
        (Nat.add_comm (total (steps 0 n) (fun k => a (k + 1))) (a 0)))
  show (a 0 + total (steps 0 n) (fun k => a (k + 1)) + total (steps 0 n) (fun k => a (k + 1)) +
        a 0 + 1) / 2 +
      (0 + total (steps 0 n) (fun k => LaxSim.chainMod (fun _ d => d) k (a (k + 1)))) ≤
    a 0 + total (steps 0 n) (fun k => a (k + 1)) + total (steps 0 n) (fun k => a (k + 1)) from
  Nat.le_of_eq
    ((congrArg (· + (0 + total (steps 0 n) (fun k => LaxSim.chainMod (fun _ d => d) k (a (k + 1)))))
        ((congrArg (fun t => (t + 1) / 2) hD).trans
          (half_double (a 0 + total (steps 0 n) (fun k => a (k + 1)))))).trans
      (congrArg (a 0 + total (steps 0 n) (fun k => a (k + 1)) + ·)
        ((Nat.zero_add _).trans hT)))

/-- The certified margin in plain data. -/
theorem margin_sum (c : Nat) (a : Nat → Nat) (n D : Nat) :
    margin c a n D = D + (a 0 + total (steps 0 n) (fun k => a (k + 1) + a (k + 1))) :=
  congrArg (fun t => D + (a 0 + t))
    (total_congr_on fun k _ => LaxSim.chainMod_id k (a (k + 1) + a (k + 1)))

/-- For every depth and push profile, level `n + 1` started at the set point stays within
`(a 0 + 2 E) + (a 0 + 2 E)` of it, `E` the sum of the finer pushes. Sufficient, not attained. -/
theorem kernel_sum (c : Nat) (a : Nat → Nat) (n : Nat) :
    Viability.Kernel ((sched a (n + 1)).proc c)
      (fun u => distNat u.1 c ≤
        (a 0 + total (steps 0 n) (fun k => a (k + 1)) + total (steps 0 n) (fun k => a (k + 1))) +
        (a 0 + total (steps 0 n) (fun k => a (k + 1) + a (k + 1))))
      (c, (sched a (n + 1)).start) :=
  Viability.Kernel.mono (fun _ hu => Nat.le_trans hu (Nat.le_of_eq (margin_sum c a n _)))
    (kernel_of_absorbs c a n _ (absorbs_sum c a n))

/-! ## Four levels: set point `40`, every push `1` -/

/-- Every push `1`. -/
def ones : Nat → Nat := fun _ => 1

/-- The composed boundary slack of the three links. -/
theorem ones_eps : (tower 40 ones 2).sim.ε = 2 := rfl

/-- The composed excursion slack of the three links. -/
theorem ones_eta : (tower 40 ones 2).sim.η = 5 := rfl

theorem ones_absorbs : Absorbs 40 ones 2 5 := Nat.le_of_ble_eq_true rfl

/-- Every radius meeting the absorption premise is at least `5`. -/
theorem ones_least : ∀ D, Absorbs 40 ones 2 D → 5 ≤ D := fun D h =>
  match Nat.lt_or_ge D 5 with
  | .inr ge => ge
  | .inl lt =>
    have chk : (downFrom 4).all (fun D => Nat.blt D ((sim 40 ones 0).α D + ((sim 40 ones 0).ε +
        total (steps 0 2) (fun k => LaxSim.chainMod (fun _ d => d) k (ones (k + 1)))))) = true :=
      rfl
    absurd h (Nat.not_le_of_gt (CoreHelpers.natBlt_true_iff.mp
      (ListTests.all_mem chk (mem_downFrom (Nat.le_of_lt_succ lt)))))

theorem ones_margin : margin 40 ones 2 5 = 10 := rfl

/-- Level `3` started at `40` stays within `10` of it. -/
theorem ones_kernel : Viability.Kernel ((sched ones 3).proc 40) (fun u => distNat u.1 40 ≤ 10)
    (40, (sched ones 3).start) :=
  Viability.Kernel.mono (fun _ hu => Nat.le_trans hu (Nat.le_of_eq ones_margin))
    (kernel_of_absorbs 40 ones 2 5 ones_absorbs)

/-- Level `3` started at `40` does not stay within `4` of it: after `23` steps the value is `45`. -/
theorem ones_reaches : ¬ Viability.Kernel ((sched ones 3).proc 40) (fun u => distNat u.1 40 ≤ 4)
    (40, (sched ones 3).start) :=
  fun k =>
    have reach := k ((List.replicate 23 ()).foldl ((sched ones 3).move 40) (40, (sched ones 3).start))
      ⟨List.replicate 23 (), Viability.trace_disturbed_iff.mpr ⟨fun _ _ => trivial, rfl⟩⟩
    have endv :
        ((List.replicate 23 ()).foldl ((sched ones 3).move 40) (40, (sched ones 3).start)).1 = 45 :=
      rfl
    absurd (Nat.le_trans (Nat.le_of_eq (congrArg (distNat · 40) endv).symm) reach)
      (by decide : ¬ distNat 45 40 ≤ 4)

/-! ## The contrast: the third level's push raised from `1` to `4` -/

/-- Every push `1` except the third level's, `4`. -/
def raised : Nat → Nat
  | 2 => 4
  | _ => 1

/-- Every radius meeting the absorption premise is at least `11`. -/
theorem raised_least : ∀ D, Absorbs 40 raised 2 D → 11 ≤ D := fun D h =>
  match Nat.lt_or_ge D 11 with
  | .inr ge => ge
  | .inl lt =>
    have chk : (downFrom 10).all (fun D => Nat.blt D ((sim 40 raised 0).α D +
        ((sim 40 raised 0).ε +
          total (steps 0 2) (fun k => LaxSim.chainMod (fun _ d => d) k (raised (k + 1)))))) =
        true :=
      rfl
    absurd h (Nat.not_le_of_gt (CoreHelpers.natBlt_true_iff.mp
      (ListTests.all_mem chk (mem_downFrom (Nat.le_of_lt_succ lt)))))

/-- The certified margin at radius `D` is `D + 11` (with `raised_least`, at least `22` for every
accepted radius: `raised_accepted_margin`). -/
theorem raised_margin : ∀ D, margin 40 raised 2 D = D + 11 := fun _ => rfl

/-- Every radius meeting the absorption premise gives a certified margin of at least `22`. -/
theorem raised_accepted_margin : ∀ D, Absorbs 40 raised 2 D → 22 ≤ margin 40 raised 2 D :=
  fun D h => Nat.le_trans (Nat.add_le_add_right (raised_least D h) 11)
    (Nat.le_of_eq (raised_margin D).symm)

/-- No radius meets both the absorption premise and a certified margin of at most `10`: the
law's own condition fails for the guard `10`. -/
theorem raised_no_radius : ¬ ∃ D, Absorbs 40 raised 2 D ∧ margin 40 raised 2 D ≤ 10 :=
  fun ⟨D, h, le⟩ =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 10 < 22) (raised_accepted_margin D h)) le

/-- Level `3` started at `40` leaves the guard `10`: after `31` steps the value is `51`. -/
theorem raised_leaves : ¬ Viability.Kernel ((sched raised 3).proc 40)
    (fun u => distNat u.1 40 ≤ 10) (40, (sched raised 3).start) :=
  fun k =>
    have reach :=
      k ((List.replicate 31 ()).foldl ((sched raised 3).move 40) (40, (sched raised 3).start))
        ⟨List.replicate 31 (), Viability.trace_disturbed_iff.mpr ⟨fun _ _ => trivial, rfl⟩⟩
    have endv :
        ((List.replicate 31 ()).foldl ((sched raised 3).move 40)
          (40, (sched raised 3).start)).1 = 51 :=
      rfl
    absurd (Nat.le_trans (Nat.le_of_eq (congrArg (distNat · 40) endv).symm) reach)
      (by decide : ¬ distNat 51 40 ≤ 10)

end WitnessChain

end Becoming
