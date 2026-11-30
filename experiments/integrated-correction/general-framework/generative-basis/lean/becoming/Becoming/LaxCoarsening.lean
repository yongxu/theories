import Becoming.MultiScaleViability

/-!
# Lax coarsening: a unit-stride lax simulation read in blocks of `n + 1` steps

A lax simulation at unit stride (`LaxSim P R π id M`) whose macro is a deterministic step
`stepQ` (`det`) can be read in blocks of `n + 1` fine steps: a path simulation
(`PathLaxSim`) at block stride `n + 1` onto `stepQ` iterated `n + 1` times, with the path inside
a block the macro step iterated (`LaxSim.coarsen`). This module proves that this reading keeps
the radius: the coarsening closes at `Δ` exactly when its source closes at `Δ` in the sense of
`LaxSim.UnitCertifiesAt` (`LaxSim.coarsen_certifiesAt_iff`, under liveness of `stepQ` in `R`).

* **Threshold law** (`iterMap_absorb_iff`): for a monotone `g : Nat → Nat`, the `n + 1`-th
  iterate keeps `Δ` at or below `Δ` exactly when one step does. With a slack `c ≤ 1` the same
  holds one way (`iterMap_absorb_slack`) and the converse holds for every `c`
  (`iterMap_absorb_slack_of_step`); at `c = 2` the first fails (`slack_two_contrast`, for the
  step `dropStep`).
* **Peak of the first `n + 1` iterates** (`peakIter`): above every iterate up to `n`
  (`iterMap_le_peakIter`), monotone in its start, and at most `Δ` from a start at most `Δ` when
  one step keeps `Δ` (`peakIter_le_of_absorb`).
* **Closing predicates:** `LaxSim.UnitCertifiesAt` (a unit-stride closing at `Δ`: macro
  certificate, absorption, a margin at `Δ` itself, the start in the epoch) and
  `PathLaxSim.CertifiesAt` (the premises of `path_lax_kernel_of_certificate` at `Δ`). Each gives a
  fine `Viability.Kernel` (`LaxSim.UnitCertifiesAt.kernel`, through the tight reading
  `LaxSim.unitTight` with `β := id`, `η := 0`; `PathLaxSim.CertifiesAt.kernel`), and the usual
  closing premises of `lax_kernel_of_certificate` give `UnitCertifiesAt`
  (`LaxSim.unitCertifiesAt_of_closing`).
* **The chain and the coarsening:** along any fine trace, the fine state stays within the
  iterated slack of the iterated macro step (`LaxSim.unit_chain`, the deterministic, trace-by-trace
  form of `LaxSim.advance_blocks`); `LaxSim.coarsen` packages it as a path simulation with
  boundary gain `α (iterMap (α · + ε) n r)` and in-block gain `peakIter (α · + ε) n`.
* **The coarsening closes at `Δ` exactly when its source does:**
  `LaxSim.coarsen_certifiesAt_unit` (a closing of the coarsening at `Δ` gives a unit-stride closing
  at the same `Δ`, with the block orbit of its certificate as the unit certificate; premise `det`
  only), `LaxSim.coarsen_closes` (a unit-stride closing at `Δ` on whose certificate set `stepQ q` is a
  step of `R` (`liveK`) gives a closing of every coarsening at `Δ`), and `LaxSim.coarsen_certifiesAt_iff`.

This is a statement about this coarsening of a unit-stride simulation at a fixed radius: it says
nothing about simulations given directly at a coarser stride, whose excursion and epochs need not
come from a unit-stride source.

All declarations have empty axiom reports.
-/

namespace Becoming

open Generative

universe u v w z

/-! ## Threshold law for iterated monotone steps -/

/-- **One step keeps `Δ` with slack `c ≤ 1` if the `n + 1`-th iterate does**
(`iterMap_absorb_slack`): for a monotone `g : Nat → Nat` and `c ≤ 1`,
`iterMap g (n + 1) Δ + c ≤ Δ` gives `g Δ + c ≤ Δ`. If `Δ ≤ g Δ`, the iterates rise from `g Δ`,
so `g Δ ≤ iterMap g (n + 1) Δ`; otherwise `g Δ + 1 ≤ Δ`. -/
theorem iterMap_absorb_slack {g : Nat → Nat} (mono : ∀ {a b : Nat}, a ≤ b → g a ≤ g b)
    (n Δ c : Nat) (hc : c ≤ 1) :
    Viability.iterMap g (n + 1) Δ + c ≤ Δ → g Δ + c ≤ Δ := by
  intro h
  have up : ∀ (k : Nat) (x : Nat), x ≤ g x → x ≤ Viability.iterMap g k x := by
    intro k
    induction k with
    | zero => intro x _; exact Nat.le_refl x
    | succ k ih => intro x hx; exact Nat.le_trans hx (ih (g x) (mono hx))
  exact match Nat.decLe Δ (g Δ) with
  | isTrue rise =>
    Nat.le_trans (Nat.add_le_add_right (up n (g Δ) (mono rise)) c) h
  | isFalse notRise =>
    Nat.le_trans (Nat.add_le_add_left hc (g Δ)) (Nat.gt_of_not_le notRise)

/-- **The threshold law** (`iterMap_absorb_iff`): for a monotone `g : Nat → Nat`, the
`n + 1`-th iterate keeps `Δ` at or below `Δ` exactly when one step does. `mp` is
`iterMap_absorb_slack` at `c = 0`; `mpr` is `Viability.natOrderedScale.iterMap_le_of_absorb`. -/
theorem iterMap_absorb_iff {g : Nat → Nat} (mono : ∀ {a b : Nat}, a ≤ b → g a ≤ g b) (n Δ : Nat) :
    Viability.iterMap g (n + 1) Δ ≤ Δ ↔ g Δ ≤ Δ :=
  ⟨fun h => iterMap_absorb_slack mono n Δ 0 (Nat.zero_le 1) h,
   fun h => Viability.natOrderedScale.iterMap_le_of_absorb
     (fun le => Nat.le_trans (mono le) h) (n + 1) (Nat.le_refl Δ)⟩

/-- **One step with slack `c` gives every iterate with slack `c`**
(`iterMap_absorb_slack_of_step`): for a monotone `g : Nat → Nat` and every `c`,
`g Δ + c ≤ Δ` gives `iterMap g (n + 1) Δ + c ≤ Δ`: since `g Δ ≤ Δ`, monotonicity gives
`g (g Δ) ≤ g Δ`, so the iterates from `g Δ` stay at or below `g Δ`. -/
theorem iterMap_absorb_slack_of_step {g : Nat → Nat} (mono : ∀ {a b : Nat}, a ≤ b → g a ≤ g b)
    (n Δ c : Nat) :
    g Δ + c ≤ Δ → Viability.iterMap g (n + 1) Δ + c ≤ Δ := fun h =>
  have hg : g Δ ≤ Δ := Nat.le_trans (Nat.le_add_right (g Δ) c) h
  Nat.le_trans
    (Nat.add_le_add_right
      (Viability.natOrderedScale.iterMap_le_of_absorb (Δ := g Δ)
        (fun le => Nat.le_trans (mono le) (mono hg)) n (Nat.le_refl (g Δ))) c)
    h

/-- A monotone step that drops `10` and above to `9` and everything else to `0`. -/
def dropStep (r : Nat) : Nat := cond (Nat.ble 10 r) 9 0

/-- `dropStep` is monotone. -/
theorem dropStep_mono : ∀ {a b : Nat}, a ≤ b → dropStep a ≤ dropStep b := by
  intro a b h
  show cond (Nat.ble 10 a) 9 0 ≤ cond (Nat.ble 10 b) 9 0
  cases ha : Nat.ble 10 a with
  | false => exact Nat.zero_le _
  | true =>
    have hb : Nat.ble 10 b = true :=
      Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true ha) h)
    exact Eq.subst (motive := fun x => cond true 9 0 ≤ cond x 9 0) hb.symm (Nat.le_refl 9)

/-- **The slack bound `c ≤ 1` of `iterMap_absorb_slack` cannot be raised to `2`**
(`slack_two_contrast`): for `dropStep` at `Δ = 10`, the second iterate keeps `10` with slack `2`
(`0 + 2 ≤ 10`) and one step does not (`9 + 2 > 10`). By `decide`. -/
theorem slack_two_contrast :
    Viability.iterMap dropStep 2 10 + 2 ≤ 10 ∧ ¬ (dropStep 10 + 2 ≤ 10) := by decide

/-! ## Peak of the first `n + 1` iterates -/

/-- The largest of the first `n + 1` iterates `r, f r, …, f^[n] r`. -/
def peakIter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => CoreHelpers.natMax r (peakIter f n (f r))

/-- The start is at most the peak (`le_peakIter`). -/
theorem le_peakIter (f : Nat → Nat) : ∀ n r, r ≤ peakIter f n r
  | 0, r => Nat.le_refl r
  | _ + 1, _ => CoreHelpers.le_natMax_left _ _

/-- For a monotone `f`, the peak is monotone in the start (`peakIter_mono`). -/
theorem peakIter_mono {f : Nat → Nat} (mono : ∀ {a b}, a ≤ b → f a ≤ f b) :
    ∀ n {r₁ r₂}, r₁ ≤ r₂ → peakIter f n r₁ ≤ peakIter f n r₂
  | 0, _, _, h => h
  | n + 1, _, _, h =>
    CoreHelpers.natMax_le (Nat.le_trans h (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (peakIter_mono mono n (mono h)) (CoreHelpers.le_natMax_right _ _))

/-- Every iterate `f^[i] r` with `i ≤ n` is at most `peakIter f n r` (`iterMap_le_peakIter`). -/
theorem iterMap_le_peakIter (f : Nat → Nat) :
    ∀ n i r, i ≤ n → Viability.iterMap f i r ≤ peakIter f n r
  | _, 0, r, _ => le_peakIter f _ r
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, i + 1, r, h =>
    Nat.le_trans (iterMap_le_peakIter f n i (f r) (Nat.le_of_succ_le_succ h))
      (CoreHelpers.le_natMax_right _ _)

/-- **Under absorption the peak stays at most `Δ`** (`peakIter_le_of_absorb`): for a monotone `f`
with `f Δ ≤ Δ`, a start at most `Δ` has its peak of the first `n + 1` iterates at most `Δ`. -/
theorem peakIter_le_of_absorb {f : Nat → Nat} (mono : ∀ {a b}, a ≤ b → f a ≤ f b) {Δ : Nat}
    (absorb : f Δ ≤ Δ) : ∀ n {r}, r ≤ Δ → peakIter f n r ≤ Δ
  | 0, _, h => h
  | n + 1, _, h =>
    CoreHelpers.natMax_le h (peakIter_le_of_absorb mono absorb n (Nat.le_trans (mono h) absorb))

/-! ## Closing predicates -/

section Closing

variable {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
  {P : Process S A} {R : Process Q B} {π : S → Q} {M : SlackDist Q}

/-- **The tight reading of a unit-stride lax simulation** (`LaxSim.unitTight`): the fields of
`sim` with `β := id` and `η := 0`. At unit stride the excursion is asked only of traces shorter
than one step, which are empty, so the excursion bound is the start's own distance. -/
def LaxSim.unitTight (sim : LaxSim P R π id M) : LaxSim P R π id M where
  strict := sim.strict
  Epoch := sim.Epoch
  EpochQ := sim.EpochQ
  epoch_step := sim.epoch_step
  epoch_proj := sim.epoch_proj
  α := sim.α
  β := id
  α_mono := sim.α_mono
  β_mono h := h
  β_ge_id r := Nat.le_refl r
  ε := sim.ε
  η := 0
  sim_block := sim.sim_block
  excursion k s q r w₁ u _ _ d lt tr := by
    cases w₁ with
    | nil =>
      cases tr with
      | nil _ => exact d
    | cons a rest =>
      exact absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (succ_sub_self k)))
        (fun h => Nat.not_succ_le_zero rest.length (Nat.le_of_succ_le_succ h))

/-- **A unit-stride closing at `Δ`** (`LaxSim.UnitCertifiesAt`): a macro certificate
`Viability.Certificate R guardQ K` containing the start's macro value, absorption
`sim.α Δ + sim.ε ≤ Δ`, a margin giving `G u` whenever `π u` is within `Δ` of a guarded macro
state, and the start in the fine epoch at `0`. -/
def LaxSim.UnitCertifiesAt (sim : LaxSim P R π id M) (G : S → Prop) (s₀ : S) (Δ : Nat) : Prop :=
  ∃ guardQ K : Q → Prop, Viability.Certificate R guardQ K ∧ K (π s₀) ∧ sim.α Δ + sim.ε ≤ Δ ∧
    (∀ q u, guardQ q → M.d (π u) q ≤ Δ → G u) ∧ sim.Epoch 0 s₀

/-- **A unit-stride closing gives the fine kernel** (`LaxSim.UnitCertifiesAt.kernel`): one call of
`lax_kernel_of_certificate` at `sim.unitTight`, whose margin radius `id Δ + 0` is `Δ`. -/
theorem LaxSim.UnitCertifiesAt.kernel {sim : LaxSim P R π id M} {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : sim.UnitCertifiesAt G s₀ Δ) : Viability.Kernel P G s₀ :=
  match h with
  | ⟨_, _, cert, init, absorb, margin, epoch₀⟩ =>
    lax_kernel_of_certificate sim.unitTight cert Δ absorb margin epoch₀ init

/-- **The premises of `lax_kernel_of_certificate` at unit stride give a unit-stride closing at the
same `Δ`** (`LaxSim.unitCertifiesAt_of_closing`): the margin at `sim.β Δ + sim.η` is asked at
`Δ`, which is at most that radius by `β_ge_id`. -/
theorem LaxSim.unitCertifiesAt_of_closing (sim : LaxSim P R π id M) {guardQ K : Q → Prop}
    {G : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → G u) {s₀ : S}
    (epoch₀ : sim.Epoch 0 s₀) (init : K (π s₀)) : sim.UnitCertifiesAt G s₀ Δ :=
  ⟨guardQ, K, cert, init, absorb,
   fun q u hq hd =>
     margin q u hq (Nat.le_trans hd (Nat.le_trans (sim.β_ge_id Δ) (Nat.le_add_right _ sim.η))),
   epoch₀⟩

/-- **A path closing at `Δ`** (`PathLaxSim.CertifiesAt`): the premises of
`path_lax_kernel_of_certificate` at `Δ`, the certificate sets existentially quantified. -/
def PathLaxSim.CertifiesAt {σ : Nat → Nat} (sim : PathLaxSim P R π σ M) (G : S → Prop) (s₀ : S)
    (Δ : Nat) : Prop :=
  ∃ guardQ K : Q → Prop, Viability.Certificate R guardQ K ∧ K (π s₀) ∧ sim.α Δ + sim.ε ≤ Δ ∧
    (∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) →
      M.d (π u) (sim.mid q i) ≤ sim.β Δ + sim.η → G u) ∧
    sim.Epoch (σ 0) s₀ ∧ sim.EpochQ 0 (π s₀)

/-- **A path closing gives the fine kernel** (`PathLaxSim.CertifiesAt.kernel`): one call of
`path_lax_kernel_of_certificate`. -/
theorem PathLaxSim.CertifiesAt.kernel {σ : Nat → Nat} {sim : PathLaxSim P R π σ M} {G : S → Prop}
    {s₀ : S} {Δ : Nat} (h : sim.CertifiesAt G s₀ Δ) : Viability.Kernel P G s₀ :=
  match h with
  | ⟨_, _, cert, init, absorb, margin, epoch₀, epochQ₀⟩ =>
    path_lax_kernel_of_certificate sim cert Δ absorb margin epoch₀ epochQ₀ init

/-! ## The chain and the coarsening -/

/-- **Fine steps chained onto the iterated macro step** (`LaxSim.unit_chain`): for a lax simulation
at unit stride whose macro is the deterministic step `stepQ` (`det`), along any fine trace `w` from
a state within `r` of a macro state `q` (both in their epochs at `t`), the end is within
`iterMap (α · + ε) w.length r` of `iterMap stepQ w.length q`, which is in the macro epoch at
`t + w.length`. One call of `sim_block` per step; the relational form over `σ` is
`LaxSim.advance_blocks`. -/
theorem LaxSim.unit_chain (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) :
    ∀ {t : Nat} {s s' : S} {q : Q} {r : Nat} {w : List A},
      sim.Epoch t s → sim.EpochQ t q → M.d (π s) q ≤ r → Trace P s w s' →
      sim.EpochQ (t + w.length) (Viability.iterMap stepQ w.length q) ∧
        M.d (π s') (Viability.iterMap stepQ w.length q) ≤
          Viability.iterMap (fun x => sim.α x + sim.ε) w.length r := by
  intro t s s' q r w ep epQ d tr
  induction tr generalizing t q r with
  | nil _ => exact ⟨epQ, d⟩
  | @cons s₀ s₁ _ a rest hstep _ ih =>
    obtain ⟨b, q₁, st₁, epQ₁, d₁⟩ :=
      sim.sim_block t s₀ q r [a] s₁ ep epQ d (succ_sub_self t).symm (.cons hstep (.nil s₁))
    have e₁ : q₁ = stepQ q := det q b q₁ st₁
    subst e₁
    have c := ih (t := t + 1) (sim.epoch_step t s₀ a s₁ ep hstep) epQ₁ d₁
    exact ⟨Eq.subst
        (motive := fun x => sim.EpochQ x (Viability.iterMap stepQ rest.length (stepQ q)))
        (Nat.succ_add t rest.length) c.1,
      c.2⟩

/-- A block of the stride `σ k = (n + 1) k` has length `n + 1`. -/
theorem coarsen_block_length (n k : Nat) : (n + 1) * (k + 1) - (n + 1) * k = n + 1 :=
  (congrArg (· - (n + 1) * k) (Nat.mul_succ (n + 1) k)).trans
    (Naturals.add_sub_cancel_left ((n + 1) * k) (n + 1))

/-- **A unit-stride lax simulation read in blocks of `n + 1` steps** (`LaxSim.coarsen`): from a
lax simulation at unit stride whose macro is the deterministic step `stepQ` (`det`), a path
simulation at block stride `σ k = (n + 1) k` onto `stepQ` iterated `n + 1` times
(`detProcess`). Fine epochs are those of `sim`; the macro epoch at block `k` is `sim`'s at
`(n + 1) k`; the path is `stepQ` iterated; the boundary gain is `α (iterMap (α · + ε) n r)` with
slack `ε`, so a block is the `n + 1`-th iterate of `r ↦ α r + ε`; the in-block gain is the peak
`peakIter (α · + ε) n` with `η = 0` (`LaxSim.unit_chain` and `iterMap_le_peakIter`). -/
def LaxSim.coarsen (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) (n : Nat) :
    PathLaxSim P (detProcess (Viability.iterMap stepQ (n + 1))) π (fun k => (n + 1) * k) M where
  strict k :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right ((n + 1) * k) n))
      (Nat.le_of_eq (Nat.mul_succ (n + 1) k).symm)
  Epoch := sim.Epoch
  EpochQ k q := sim.EpochQ ((n + 1) * k) q
  epoch_step := sim.epoch_step
  α r := sim.α (Viability.iterMap (fun x => sim.α x + sim.ε) n r)
  β := peakIter (fun x => sim.α x + sim.ε) n
  α_mono h :=
    sim.α_mono (Viability.natOrderedScale.iterMap_mono
      (fun le => Nat.add_le_add_right (sim.α_mono le) sim.ε) n h)
  β_mono h := peakIter_mono (fun le => Nat.add_le_add_right (sim.α_mono le) sim.ε) n h
  ε := sim.ε
  η := 0
  mid q i := Viability.iterMap stepQ i q
  sim_block k s q r w s' ep epQ d hlen tr := by
    have hL : w.length = n + 1 := hlen.trans (coarsen_block_length n k)
    have c := sim.unit_chain stepQ det (t := (n + 1) * k) ep epQ d tr
    rw [hL] at c
    exact ⟨(), Viability.iterMap stepQ (n + 1) q, rfl, c.1,
      Nat.le_trans c.2
        (Nat.le_of_eq (Viability.iterMap_succ_apply (fun x => sim.α x + sim.ε) n r))⟩
  excursion k s q r w₁ u ep epQ d hlt tr :=
    Nat.le_trans (sim.unit_chain stepQ det (t := (n + 1) * k) ep epQ d tr).2
      (iterMap_le_peakIter (fun x => sim.α x + sim.ε) n w₁.length r
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq (coarsen_block_length n k)))))

/-! ## The coarsening closes at `Δ` exactly when its source does -/

/-- **A closing of the coarsening at `Δ` gives a unit-stride closing at the same `Δ`**
(`LaxSim.coarsen_certifiesAt_unit`), with `det` the only premise beyond the closing. The unit
certificate is the block orbit `{iterMap stepQ i q | K q, i ≤ n}` of the coarse certificate `K`
(guard and set alike): a step of `R` from offset `i < n` moves to offset `i + 1`, and from offset
`n` to the coarse step of `q`, which `K` keeps. Absorption at `Δ` is the threshold law
(`iterMap_absorb_iff`) on the coarse absorption; the margin at `Δ` is the coarse margin along the
path, since `Δ ≤ peakIter (α · + ε) n Δ`. -/
theorem LaxSim.coarsen_certifiesAt_unit (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) (n : Nat) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : (sim.coarsen stepQ det n).CertifiesAt G s₀ Δ) : sim.UnitCertifiesAt G s₀ Δ :=
  match h with
  | ⟨guardQ, K, cert, init, absorb, margin, epoch₀, _⟩ =>
    have mono : ∀ {a b : Nat}, a ≤ b → sim.α a + sim.ε ≤ sim.α b + sim.ε :=
      fun le => Nat.add_le_add_right (sim.α_mono le) sim.ε
    let orbit : Q → Prop := fun q' => ∃ q i, K q ∧ i ≤ n ∧ q' = Viability.iterMap stepQ i q
    have closed : Invariant R orbit := by
      intro q' b q'' st ⟨q, i, hK, hi, e⟩
      have e' : q'' = Viability.iterMap stepQ (i + 1) q :=
        (det q' b q'' st).trans
          ((congrArg stepQ e).trans (Viability.iterMap_succ_apply stepQ i q).symm)
      exact match Nat.decLe (i + 1) n with
      | isTrue lt => ⟨q, i + 1, hK, lt, e'⟩
      | isFalse notLt =>
        have hn : i = n := Nat.le_antisymm hi (Nat.le_of_lt_succ (Nat.gt_of_not_le notLt))
        ⟨Viability.iterMap stepQ (n + 1) q, 0,
          cert.closed q () (Viability.iterMap stepQ (n + 1) q) rfl hK, Nat.zero_le n,
          e'.trans (Eq.subst (motive := fun j =>
            Viability.iterMap stepQ (j + 1) q = Viability.iterMap stepQ (n + 1) q) hn.symm rfl)⟩
    ⟨orbit, orbit, ⟨fun _ held => held, closed⟩, ⟨π s₀, 0, init, Nat.zero_le n, rfl⟩,
      (iterMap_absorb_iff mono n Δ).mp
        (Nat.le_trans
          (Nat.le_of_eq (Viability.iterMap_succ_apply (fun x => sim.α x + sim.ε) n Δ)) absorb),
      fun q' u ⟨q, i, hK, hi, e⟩ hd =>
        margin q i u (cert.within q hK)
          ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hi)
            (Nat.le_of_eq (coarsen_block_length n 0).symm)⟩
          (Nat.le_trans
            (Eq.subst (motive := fun x => M.d (π u) x ≤ Δ) e hd)
            (le_peakIter (fun x => sim.α x + sim.ε) n Δ)),
      epoch₀⟩

/-- **A unit-stride closing at `Δ` on whose certificate set `stepQ q` is a step of `R` gives a
closing of the coarsening at the same `Δ`** (`LaxSim.coarsen_closes`): the coarse certificate is `K` itself
(guard and set), closed under `stepQ` iterated since each state of `K` has a step of `R` to
`stepQ q` (`liveK`) and `K` is closed under `R`. Coarse absorption at `Δ` is the threshold law
(`iterMap_absorb_iff`); the path margin at `peakIter (α · + ε) n Δ` is the unit margin at `Δ`,
since that peak is at most `Δ` under absorption (`peakIter_le_of_absorb`). -/
theorem LaxSim.coarsen_closes (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) (n : Nat) {guardQ K : Q → Prop}
    {G : S → Prop}
    (cert : Viability.Certificate R guardQ K) (liveK : ∀ q, K q → ∃ b, R.step q b (stepQ q))
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) (margin : ∀ q u, guardQ q → M.d (π u) q ≤ Δ → G u)
    {s₀ : S} (epoch₀ : sim.Epoch 0 s₀) (init : K (π s₀)) :
    (sim.coarsen stepQ det n).CertifiesAt G s₀ Δ :=
  have mono : ∀ {a b : Nat}, a ≤ b → sim.α a + sim.ε ≤ sim.α b + sim.ε :=
    fun le => Nat.add_le_add_right (sim.α_mono le) sim.ε
  have orbit : ∀ (j : Nat) (q : Q), K q → K (Viability.iterMap stepQ j q) := by
    intro j
    induction j with
    | zero => intro q hK; exact hK
    | succ j ih =>
      intro q hK
      exact match liveK q hK with
      | ⟨b, st⟩ => ih (stepQ q) (cert.closed q b (stepQ q) st hK)
  ⟨K, K, ⟨fun _ held => held, fun q _ q' st hK => Eq.subst (motive := K) st.symm (orbit (n + 1) q hK)⟩,
    init,
    Nat.le_trans
      (Nat.le_of_eq (Viability.iterMap_succ_apply (fun x => sim.α x + sim.ε) n Δ).symm)
      ((iterMap_absorb_iff mono n Δ).mpr absorb),
    fun q i u hK _ hd =>
      margin (Viability.iterMap stepQ i q) u (cert.within _ (orbit i q hK))
        (Nat.le_trans hd (peakIter_le_of_absorb mono absorb n (Nat.le_refl Δ))),
    epoch₀, sim.epoch_proj 0 s₀ epoch₀⟩

/-- **The coarsening closes at `Δ` exactly when its source does** (`LaxSim.coarsen_certifiesAt_iff`):
for a unit-stride lax simulation whose macro is the deterministic step `stepQ` (`det`) and in
which `stepQ` is live everywhere (`live`), the coarsening in blocks of `n + 1` closes at `Δ`
exactly when the unit-stride simulation closes at `Δ` in the sense of `LaxSim.UnitCertifiesAt`
(a margin at `Δ` itself; the source's own `β` and `η` are not used). `mp` is `LaxSim.coarsen_certifiesAt_unit`,
`mpr` is `LaxSim.coarsen_closes`. -/
theorem LaxSim.coarsen_certifiesAt_iff (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) (live : ∀ q, ∃ b, R.step q b (stepQ q)) (n : Nat)
    {G : S → Prop} {s₀ : S} {Δ : Nat} :
    (sim.coarsen stepQ det n).CertifiesAt G s₀ Δ ↔ sim.UnitCertifiesAt G s₀ Δ :=
  ⟨sim.coarsen_certifiesAt_unit stepQ det n,
   fun ⟨_, _, cert, init, absorb, margin, epoch₀⟩ =>
     sim.coarsen_closes stepQ det n cert (fun q _ => live q) Δ absorb margin epoch₀ init⟩

end Closing

end Becoming
