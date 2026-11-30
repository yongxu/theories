import Becoming.MultiScaleViability
import Becoming.ContextArrivalTraces
import Becoming.CausalAbstraction

/-!
# A lax certificate needed for a family of members

`lax_kernel_of_certificate` keeps a guard for one fine process from one macro certificate. Here
the fine process is one member `P p` of a family, and the macro data are shared: one macro
process `R`, reading `π`, sampling `σ`, metric `M`, certificate `K`, radius `Δ`, and (by
`LaxSim.CommonEpochs`) one fine and one macro epoch for every member. A fine set serves the
whole family when it lies in the guard and every member's step keeps it, that is, when it is a
certificate of the pooled law `pooledLaw P` (`Viability.certificate_pooled_iff`), the law in which
the member may change at every step.

* **Needed for a family** (`LaxSim.FamilyNeeded`, `LaxSim.LaxNeededForFamily`): the shared data
  certify every member (`LaxSim.UniformlyCertifies`, with `CommonEpochs`) and no fine set of a
  given shape containing the start is a certificate of the pooled law. Against every set this is
  `¬ Kernel (pooledLaw P) guardS s₀` (`LaxSim.familyNeeded_iff`, a call of
  `Viability.kernel_iff_certificate`); every shape then follows (`FamilyNeeded.of_every_set`).
* **Where single-member courses compose, nothing is needed**: for a `JoinClosed` family with a
  member, members kept give the pooled kernel (`JoinClosed.pooled_kernel`, one call of
  `JoinClosed.inOne`).
* **At unit stride, with a member, the family is never needed** (`LaxSim.unit_stride_not_needed`):
  with `σ (k + 1) = σ k + 1` and common epochs, the union over members of `certifiedSet K Δ` is a
  certificate of the pooled law (`LaxSim.family_unit_stride_certificate`, which calls
  `LaxSim.unit_stride_certificate` for `within` and `LaxSim.certifiedSet_invariant` of the
  stepping member for `closed`), and with a member it contains the start
  (`LaxSim.unit_stride_pooled_kernel`).
* **Switching only at block starts keeps what one certificate with common bounds keeps**
  (`PathLaxSim.dwell_lax_kernel`, `LaxSim.dwell_lax_kernel`): the dwell law `dwellLaw P σ` carries a
  clock and the active member, which may change only on arriving at a block start `σ k`. A dwell
  trace with no block start strictly inside is one member's trace (`dwell_held_trace`;
  `no_start_inside` under `Strict σ`), so the members' path simulations with common epochs, common
  bounds and one common macro path `mid` give one of the dwell law (`PathLaxSim.dwellSim`), and one
  macro certificate keeps the guard under every choice of members at the block starts. The lax
  version is its case at constant paths: the step, block and excursion fields of `LaxSim.dwellSim`
  are those of `PathLaxSim.dwellSim` at `LaxSim.toPath`. A step of the dwell law is always the
  current member's; with a coarser `σ` the member is held through each block.
* **Each member is a case** (`dwell_of_member_trace`, `kernel_of_dwell`): a member's course is a
  dwell course with that member held, so a dwell kernel at `(s, n, m)` is a kernel of `P m` at `s`.
* **A coarser prescribed schedule** (`dwell_kernel_of_starts`): if every block start of `σ'` is one
  of `σ`, every step of `dwellLaw P σ'` is one of `dwellLaw P σ` (`dwellLaw_step_of_starts`), so a
  kernel for `σ` at a state is one for `σ'` at the same state, by the pullback of a kernel along a
  step map (`Viability.kernel_of_stepMap`). The kernel moves; no simulation or certificate is moved.
* **Block-aligned controllers are sub-laws of the dwell law** (`LaxCausalAbs.aligned_kernel`): for
  a lax causal abstraction `lc` at `σ` and a menu `ν` of interventions, one certificate of the
  pooled menu macro `pooledLaw (fun j => C₂.proc (ω (ν j)))`, with a radius `lc.α Δ + lc.ε ≤ Δ`
  and the margin, the start `s₀` in `lc`'s fine epoch at `σ 0` with `K (π s₀)`, keeps `guardS` for every controller whose steps map to steps of the menu's dwell
  law at a schedule `σ'` whose block starts are all starts of `σ`, from a state mapped to
  `(s₀, σ 0, m)`. One call each of `LaxSim.dwell_lax_kernel` (the members `lc.toLaxSim (ν j)`
  widened into the pooled macro, `LaxSim.widen`), `dwell_kernel_of_starts` and
  `Viability.kernel_of_stepMap`. The sample-and-hold controller (any reading `π'`, policy `κ'` and
  first intervention `i₀`) and the open-loop schedule under `Strict σ'` map so (`sampledFeedbackProcess_dwell_step`;
  `scheduledProcess_dwell_step`, via `coarsenIndex_succ`), giving `LaxCausalAbs.sampled_kernel` and
  `LaxCausalAbs.scheduled_kernel`. The certificate tolerates every intervention in the menu;
  feedback that relies on the policy stays with `laxCausal_sampledFeedback_kernel_transfer` and its
  `ball_closed` premise, and `laxCausal_openLoop_kernel_transfer` stays separate too: both have
  weaker premises specific to the policy (`ball_closed`) or to the schedule (a kernel of the
  scheduled macro) and are not cases of these. What is new is the reach where `σ'`
  is a proper sub-grid of `σ` without a second abstraction (`LaxCausalAbs.comp` reaches `σ₁ ∘ σ₂`
  but needs one), or `π' ≠ π`, or `i₀ ≠ κ (π s₀)`, or the controller carries its own state; on the
  slice `σ' = σ`, `π' = π`, `i₀ = κ (π s₀)`, `sampled_kernel` follows from the older transfer, since
  a pooled certificate gives `ball_closed` (argued, not stated in Lean).
* **A lax causal abstraction restricted to a menu** (`LaxCausalAbs.restrict`): `lc` and a menu
  `ν : ι → I` give a lax causal abstraction from the interventions `C₁.proc (ν j)` to the macros
  `C₂.proc (ω (ν j))`, aligned by `id`, with `lc`'s epochs, bounds and slacks, so every theorem
  stated for a lax causal abstraction applies on the menu; with the other premises of
  `sampled_kernel` (radius `α Δ + ε ≤ Δ`, margin, a start in the epoch at `σ 0` whose reading is in
  the certificate, a schedule `σ'` whose block starts are starts of `σ` with `σ' 0 = σ 0`), a
  sample-and-hold controller confined to the menu is kept by `sampled_kernel` of the restriction and
  one certificate of the menu's pooled macro; `scheduled_kernel` applies to the restriction the same
  way.
* **At stride two it is needed** (`SwitchedDrainWitness`): two members on a reserve `x` with a
  clock; member `false` goes up at even clocks and down at odd ones, member `true` the reverse.
  One identity macro, the drop metric, `σ k = 2 k`, `K = {40}`, `Δ = 0` certify `39 ≤ x` from
  `(40, 0)` for both members (`uniform`, `member_kernel`); the floor 39 is reached by member
  `true` (`member_floor_attained`). Pooled, the course `(40, 0) → (39, 1) → (38, 2)` leaves the
  guard (`pooled_leaves`) and `(40 - n, n)` is reached for every `n` (`drain`), so the family is
  needed against every set (`needed`, `lax_needed`), the family is not `JoinClosed`
  (`not_joinClosed`), and no unit-stride family of lax simulations of these members with common
  epochs satisfies `Certifies` (`stride_needed`).
* **Contrasts.** Under the dwell law at `σ k = 2 k`, where the member is chosen at even clocks
  and held through the odd one, the same macro data keep `39 ≤ x` (`dwell_kernel`, one call of
  `LaxSim.dwell_lax_kernel`), while pooled the reserve can drain. **Alignment, not duration**: a
  minimum dwell `τ` whose switches are not tied to the block starts
  (`minDwellLaw P τ`) does not keep the guard from first member `true`, for every `τ` (`min_dwell_leaves`, `aligned_not_duration`; shown on this family, not
  in general), and the dwell law at unit stride does not either (`dwell_unit_leaves`). The law with
  the member held for ever is `retainedLaw P` (`ContextArrivalTraces`); this module names it and
  does not use it. At unit stride with epochs specific to each member, the weaker predicate
  `Certifies` holds together with `FamilyNeeded` (`orbit_weak_needed`), and those epochs are not
  common (`orbit_not_common`): this is why `CommonEpochs` is in `UniformlyCertifies`.
* **On the grid kept, off it the guard can be left (on this family)** (`SwitchedDrainWitness.on_grid_not_off_grid`):
  with the members as one interventional system (`Csys`, `Cmacro`, `lcW`) and `K = {40}` certifying
  the pooled macro (`pooled_kcert`), every sample-and-hold controller whose block starts are starts
  of `σ₂` with first sample `0`, whatever its reading, policy and first member, keeps `39 ≤ x` from
  `(40, 0)` (a call of `LaxCausalAbs.sampled_kernel`); a schedule `σ₃` (`0, 3, 5, 7, …`) whose
  blocks are no shorter than `σ₂`'s (`σ₃_long`) but whose starts are off its grid can drain: with
  policy `κ₃` the reserve reaches `38` (`off_grid_leaves`; in the dwell law,
  `dwell_off_grid_leaves`). Not every off-grid schedule is claimed to drain.
* **Macros that depend on the intervention: a common certificate, and certificates of each**
  (`ModeMenuWitness`): three modes `drop`, `recover`, `leak` on a reserve with a clock, one lax
  causal abstraction `lcM` at `σ₂` whose macro maps differ by mode (`α r = 2 r`, `η = 1`). The menu
  `{drop, recover}` has the common certificate `{39, 40}` (`menu_cert`), and every sample-and-hold
  controller choosing from it, on a schedule whose block starts are starts of `σ₂` with first sample
  `0`, with any reading, policy and first choice, keeps `38 ≤ x` from `(40, 0)`
  (`menu_on_grid_kept`, one call of `sampled_kernel` on `lcM.restrict menu false`). Each mode alone
  has a macro certificate containing `40` and keeps the guard, yet no certificate inside `39 ≤ q` of the
  pooled macro of all three contains `40`, and the sample-and-hold controller on the grid `σ₂` with reading `π₀`
  and policy `κL` leaves the guard (`members_not_menu`): certificates of each intervention here give
  neither the premise of `aligned_kernel` nor its conclusion. The failure is in the macro closed loop
  (`40 →drop 39 →leak 38`), not in the stride or the slack (argued).
* **The stride is needed relative to the epoch domain.** For member `true` alone, with the identity
  macro, reading and drop metric held, a unit-stride lax simulation whose epochs are wide (the fine
  epoch at `0` holds `(1, 0)`, the macro epoch at `0` every value) absorbs no radius
  (`unit_wide_epochs_never_absorb`, from `unit_absorb_forced`), while epochs narrowed to its orbit
  certify the same guard at `Δ = 1` (`narrowSim`, `narrow_unit_certifies`), while at stride two the
  same wide epochs certify (`sim`, `uniform`).

Read together: one certificate with common absorbing bounds and a common margin is kept by
switching at block starts (`dwell_lax_kernel`); at unit stride, uniform certification with common
epochs is kept by the pooled law too (`unit_stride_not_needed`); switching inside a block can lose
it (`SwitchedDrainWitness.needed`), and so can switching after a minimum dwell not aligned with the
block starts (`SwitchedDrainWitness.aligned_not_duration`). One certificate of the pooled menu
macro keeps every controller that switches only on a sub-grid of the block starts
(`LaxCausalAbs.aligned_kernel`), and on this family off-grid sampling can leave the guard
(`SwitchedDrainWitness.on_grid_not_off_grid`). Where the macros depend on the intervention, a
certificate common to a menu keeps the sample-and-hold controllers on the grid that are confined to
it, while certificates of each intervention alone need not keep an on-grid controller over all of
them (on `ModeMenuWitness`: `menu_on_grid_kept`, `members_not_menu`). Not covered: a coupled
family at stride at least two (no coupled family is exhibited here that meets the common-path premise of
`PathLaxSim.dwell_lax_kernel`; that the path dwell law applies to one is a recognition); moving a
simulation or certificate, rather than a kernel, to a coarser schedule. Applying either law to a
system is a recognition: that the member is fixed within a block, or that epochs are common, is
checked of the system, not proved here.

1 December 2026. Every declaration has an empty axiom report.
-/

namespace Becoming

open Generative

universe u v w z x y

/-! ## Certificates of the pooled law -/

namespace Viability

/-- **A certificate of the pooled law is a set inside the guard that every member keeps.** -/
theorem certificate_pooled_iff {ι : Type x} {S : Type u} {A : Type v} {P : ι → Process S A}
    {guard C : S → Prop} :
    Certificate (pooledLaw P) guard C ↔ (∀ s, C s → guard s) ∧ ∀ p, Invariant (P p) C :=
  ⟨fun cert => ⟨cert.within, fun p s a t step held => cert.closed s a t ⟨p, step⟩ held⟩,
   fun ⟨within, closed⟩ => ⟨within, fun s a t ⟨p, step⟩ held => closed p s a t step held⟩⟩

/-- **A kernel pulls back along a step map** (`kernel_of_stepMap`): if every step of `L` maps by
`f` to a step of `P` with the same action, a kernel of `guard` for `P` at `f x` is a kernel of
`guard ∘ f` for `L` at `x`. Each course of `L` maps to a course of `P` (`Generative.trace_map`; on
reachability in one universe this is `Reach.map`, `Frame.lean`); here `T` and `S` may lie in
different universes. -/
theorem kernel_of_stepMap {T : Type y} {S : Type u} {A : Type v} {L : Process T A}
    {P : Process S A} (f : T → S) (map : ∀ x a x', L.step x a x' → P.step (f x) a (f x'))
    {guard : S → Prop} {x : T}
    (kept : Viability.Kernel P guard (f x)) : Viability.Kernel L (fun y => guard (f y)) x :=
  fun t ⟨w, tr⟩ => kept (f t) ⟨w, trace_map map tr⟩

end Viability

/-- **Where courses of single members compose, members kept give the pooled kernel**: with a
member `seed`, a `JoinClosed` family whose every member keeps `guard` from `s` keeps it from `s`
under the pooled law. One call of `JoinClosed.inOne`. -/
theorem JoinClosed.pooled_kernel {ι : Type x} {S : Type u} {A : Type v} {P : ι → Process S A}
    {guard : S → Prop} {s : S} (joins : JoinClosed P) (seed : ι)
    (kept : ∀ p, Viability.Kernel (P p) guard s) : Viability.Kernel (pooledLaw P) guard s :=
  fun t ⟨_, path⟩ => match joins.inOne seed path with
    | ⟨p, own⟩ => kept p t ⟨_, own⟩

/-! ## Uniform lax certification and the family test -/

namespace LaxSim

section Family

variable {ι : Type x} {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
  {P : ι → Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}

/-- The members' fine epochs agree, and so do their macro epochs. -/
def CommonEpochs (sim : ∀ p, LaxSim (P p) R π σ M) : Prop :=
  (∀ p p' t s, (sim p).Epoch t s → (sim p').Epoch t s) ∧
    (∀ p p' k q, (sim p).EpochQ k q → (sim p').EpochQ k q)

/-- One macro certificate `K` inside one `guardQ`, containing the start's reading, and one radius
`Δ` serve every member: each member absorbs `Δ`, has the margin of `lax_kernel_of_certificate`
into `guardS`, and has the start in its epoch at `σ 0`. -/
def Certifies (sim : ∀ p, LaxSim (P p) R π σ M) (guardS : S → Prop) (s₀ : S) : Prop :=
  ∃ (guardQ K : Q → Prop) (Δ : Nat),
    Viability.Certificate R guardQ K ∧ K (π s₀) ∧
    ∀ p, (sim p).α Δ + (sim p).ε ≤ Δ ∧
      (∀ q u, guardQ q → M.d (π u) q ≤ (sim p).β Δ + (sim p).η → guardS u) ∧
      (sim p).Epoch (σ 0) s₀

/-- The shared data certify every member, with common epochs. -/
def UniformlyCertifies (sim : ∀ p, LaxSim (P p) R π σ M) (guardS : S → Prop) (s₀ : S) : Prop :=
  CommonEpochs sim ∧ Certifies sim guardS s₀

/-- Needed for a family against a shape: no fine set of that shape contains the start, lies in
the guard and is kept by every member's step (is a certificate of the pooled law). -/
def FamilyNeeded (P : ι → Process S A) (guardS : S → Prop) (s₀ : S)
    (Shape : (S → Prop) → Prop) : Prop :=
  ¬ ∃ C : S → Prop, Shape C ∧ C s₀ ∧ Viability.Certificate (pooledLaw P) guardS C

/-- The test that can fail: the shared data certify every member with common epochs, and no fine
set of the shape serves every member. -/
def LaxNeededForFamily (sim : ∀ p, LaxSim (P p) R π σ M) (guardS : S → Prop) (s₀ : S)
    (Shape : (S → Prop) → Prop) : Prop :=
  UniformlyCertifies sim guardS s₀ ∧ FamilyNeeded P guardS s₀ Shape

/-- **Needed against every set is the pooled kernel failing**, by `Viability.kernel_iff_certificate`. -/
theorem familyNeeded_iff {guardS : S → Prop} {s₀ : S} :
    FamilyNeeded P guardS s₀ (fun _ => True) ↔ ¬ Viability.Kernel (pooledLaw P) guardS s₀ :=
  ⟨fun needed kept => match Viability.kernel_iff_certificate.mp kept with
     | ⟨C, held, cert⟩ => needed ⟨C, trivial, held, cert⟩,
   fun notKept ⟨C, _, held, cert⟩ => notKept (Viability.kernel_iff_certificate.mpr ⟨C, held, cert⟩)⟩

/-- Needed against every set, needed against every shape. -/
theorem FamilyNeeded.of_every_set {guardS : S → Prop} {s₀ : S}
    (needed : FamilyNeeded P guardS s₀ (fun _ => True)) (Shape : (S → Prop) → Prop) :
    FamilyNeeded P guardS s₀ Shape :=
  fun ⟨C, _, held, cert⟩ => needed ⟨C, trivial, held, cert⟩

/-- **Shared data that certify every member keep every member**: one call of
`lax_kernel_of_certificate` per member. -/
theorem uniform_kernel (sim : ∀ p, LaxSim (P p) R π σ M) {guardS : S → Prop} {s₀ : S}
    (certifies : Certifies sim guardS s₀) : ∀ p, Viability.Kernel (P p) guardS s₀ :=
  fun p => match certifies with
    | ⟨_, _, Δ, cert, init, each⟩ =>
      lax_kernel_of_certificate (sim p) cert Δ (each p).1 (each p).2.1 (each p).2.2 init

/-- **At unit stride with common epochs, the union of the members' certified sets is a
certificate of the pooled law.** With `σ (k + 1) = σ k + 1`, one macro certificate, each member
absorbing `Δ` and each member's margin, the set of fine states certified by some member is inside
`guardS` (`within` of `unit_stride_certificate` for that member) and kept by every member's step
(the witness moves to the stepping member by `CommonEpochs`; then `certifiedSet_invariant` of the
stepping member). Calls `unit_stride_certificate`; needs no member. -/
theorem family_unit_stride_certificate (sim : ∀ p, LaxSim (P p) R π σ M)
    (unit : ∀ k, σ (k + 1) = σ k + 1) (common : CommonEpochs sim)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat)
    (absorb : ∀ p, (sim p).α Δ + (sim p).ε ≤ Δ)
    (margin : ∀ p q u, guardQ q → M.d (π u) q ≤ (sim p).β Δ + (sim p).η → guardS u) :
    Viability.Certificate (pooledLaw P) guardS (fun s => ∃ p, (sim p).certifiedSet K Δ s) :=
  match common with
  | ⟨epochs, epochsQ⟩ =>
    Viability.certificate_pooled_iff.mpr
      ⟨fun s ⟨p, held⟩ =>
         (unit_stride_certificate (sim p) unit cert Δ (absorb p) (margin p)).within s held,
       fun p' s a t step ⟨p, k, q, ep, epQ, hK, hd⟩ =>
         ⟨p', certifiedSet_invariant (sim p') unit cert.closed Δ (absorb p') s a t step
           ⟨k, q, epochs p p' (σ k) s ep, epochsQ p p' k q epQ, hK, hd⟩⟩⟩

/-- **At unit stride, a family certified uniformly is kept under the pooled law**, given a member:
the start is certified for it (`certifiedSet_start`), and `family_unit_stride_certificate`. -/
theorem unit_stride_pooled_kernel (sim : ∀ p, LaxSim (P p) R π σ M)
    (unit : ∀ k, σ (k + 1) = σ k + 1) (member : Nonempty ι) {guardS : S → Prop} {s₀ : S}
    (uniform : UniformlyCertifies sim guardS s₀) : Viability.Kernel (pooledLaw P) guardS s₀ :=
  match uniform, member with
  | ⟨common, _, _, Δ, cert, init, each⟩, ⟨p⟩ =>
    (family_unit_stride_certificate sim unit common cert Δ (fun p => (each p).1)
      (fun p => (each p).2.1)).kernel ⟨p, certifiedSet_start (sim p) Δ (each p).2.2 init⟩

/-- **At unit stride, with a member, a lax certificate is never needed for a family**: the test
`LaxNeededForFamily` against every set fails.

Read for coupled closings at unit stride (a reading, not proved in this module): there the common
epochs already include one contract set `c.K` that every member keeps. -/
theorem unit_stride_not_needed (sim : ∀ p, LaxSim (P p) R π σ M)
    (unit : ∀ k, σ (k + 1) = σ k + 1) (member : Nonempty ι) {guardS : S → Prop} {s₀ : S} :
    ¬ LaxNeededForFamily sim guardS s₀ (fun _ => True) :=
  fun ⟨uniform, needed⟩ =>
    familyNeeded_iff.mp needed (unit_stride_pooled_kernel sim unit member uniform)

end Family

end LaxSim

/-! ## At stride two a family is needed -/

/-! ## Switching only at block starts: the dwell law -/

section Dwell

variable {ι : Type x} {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
  {P : ι → Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}

/-- **The law that switches members only at block starts** (`dwellLaw P σ`): a state is a fine
state, a clock and the active member; a step is a step of the active member and advances the clock,
and the member may change only on arriving at a block start `σ k`: the step taken is always the
current member's, and the next state may carry a new member. With a coarser `σ` the member is held
through each block. It is not the pooled law at `σ k = k`, since a step there is the current
member's, not any member's; this module proves no correspondence between the two. -/
def dwellLaw (P : ι → Process S A) (σ : Nat → Nat) : Process (S × Nat × ι) A :=
  ⟨fun x a x' => x'.2.1 = x.2.1 + 1 ∧ (P x.2.2).step x.1 a x'.1 ∧
    (x'.2.2 = x.2.2 ∨ ∃ k, σ k = x.2.1 + 1)⟩

/-- **A dwell trace with no block start strictly inside is one member's trace**
(`dwell_held_trace`): the member can change only at the trace's last state. -/
theorem dwell_held_trace (P : ι → Process S A) (σ : Nat → Nat) :
    ∀ {x x' : S × Nat × ι} {w : List A},
      Trace (dwellLaw P σ) x w x' →
      (∀ j, x.2.1 < σ j → σ j < x.2.1 + w.length → False) →
      Trace (P x.2.2) x.1 w x'.1 := by
  intro x x' w tr
  induction tr with
  | nil _ => intro _; exact .nil _
  | @cons x₀ x₁ _ a rest step htr ih =>
    intro inside
    obtain ⟨clk, st, sw⟩ := step
    have shift : x₁.2.1 + rest.length = x₀.2.1 + (a :: rest).length :=
      (congrArg (· + rest.length) clk).trans
        ((Nat.add_assoc x₀.2.1 1 rest.length).trans
          (congrArg (x₀.2.1 + ·) (Nat.add_comm 1 rest.length)))
    have inside' : ∀ j, x₁.2.1 < σ j → σ j < x₁.2.1 + rest.length → False := fun j h1 h2 =>
      inside j (Nat.lt_trans (Nat.lt_succ_self x₀.2.1) (Eq.subst (motive := fun n => n < σ j) clk h1))
        (Eq.subst (motive := fun n => σ j < n) shift h2)
    cases sw with
    | inl same =>
      have tr' := ih inside'
      rw [same] at tr'
      exact .cons st tr'
    | inr start =>
      obtain ⟨j, hj⟩ := start
      clear ih inside'
      cases htr with
      | nil _ => exact .cons st (.nil _)
      | @cons _ _ _ b rest' _ _ =>
        exact False.elim (inside j (hj ▸ Nat.lt_succ_self x₀.2.1)
          (hj ▸ Nat.add_lt_add_left
            (Nat.succ_lt_succ (Nat.succ_pos rest'.length) : 1 < rest'.length + 1 + 1) x₀.2.1))

/-- No block start lies strictly inside a block: under `Strict σ`, from `σ k` a trace of length at
most `σ (k + 1) - σ k` meets no `σ j` strictly inside. -/
theorem no_start_inside (strict : Strict σ) (k j n : Nat) (hn : n ≤ σ (k + 1) - σ k)
    (h1 : σ k < σ j) (h2 : σ j < σ k + n) : False :=
  have hk : k < j := strict_lt_of_lt strict h1
  have h3 : σ j < σ (k + 1) :=
    Nat.lt_of_lt_of_le h2
      (Nat.le_trans (Nat.add_le_add_left hn (σ k))
        (Nat.le_of_eq (Naturals.add_sub_of_le (Nat.le_of_lt (strict k)))))
  Nat.lt_irrefl k (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ (strict_lt_of_lt strict h3)))

/-- The members' fine epochs agree, and so do their macro epochs (for path simulations). -/
def PathLaxSim.CommonEpochs (sim : ∀ p, PathLaxSim (P p) R π σ M) : Prop :=
  (∀ p p' t s, (sim p).Epoch t s → (sim p').Epoch t s) ∧
    (∀ p p' k q, (sim p).EpochQ k q → (sim p').EpochQ k q)

/-- **The members' path simulations give one of the dwell law** (`PathLaxSim.dwellSim`): with
common epochs, common bounds `α`, `β`, `ε`, `η` on the members' moduli, one macro path `mid` that
every member's path equals (`hmid`), and a member `m₀` to read the macro epoch from, the dwell law,
read through the fine state, path-simulates `R` at `σ`. A block of the dwell law is a block of the
member active at its start (`dwell_held_trace`, `no_start_inside`), so the block and excursion
bounds are that member's, within the common bounds; the excursion is measured against `mid`
(transported along `hmid`). The clock, the common bounds and the representative macro epoch of
`m₀` are supplied by the construction. -/
def PathLaxSim.dwellSim (sim : ∀ p, PathLaxSim (P p) R π σ M)
    (common : PathLaxSim.CommonEpochs sim) (m₀ : ι)
    (α β : Nat → Nat) (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂)
    (β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂) (ε η : Nat)
    (hα : ∀ p r, (sim p).α r ≤ α r) (hβ : ∀ p r, (sim p).β r ≤ β r)
    (hε : ∀ p, (sim p).ε ≤ ε) (hη : ∀ p, (sim p).η ≤ η)
    (mid : Q → Nat → Q) (hmid : ∀ p q i, (sim p).mid q i = mid q i) :
    PathLaxSim (dwellLaw P σ) R (fun x => π x.1) σ M where
  strict := (sim m₀).strict
  Epoch t x := x.2.1 = t ∧ (sim x.2.2).Epoch t x.1
  EpochQ k q := (sim m₀).EpochQ k q
  epoch_step t x a x' ep st :=
    ⟨st.1.trans (congrArg (· + 1) ep.1),
     common.1 x.2.2 x'.2.2 (t + 1) x'.1 ((sim x.2.2).epoch_step t x.1 a x'.1 ep.2 st.2.1)⟩
  α := α
  β := β
  α_mono := α_mono
  β_mono := β_mono
  ε := ε
  η := η
  mid := mid
  sim_block k x q r w x' ep epQ d hlen tr :=
    have held := dwell_held_trace P σ tr (fun j h1 h2 =>
      no_start_inside (sim m₀).strict k j w.length (Nat.le_of_eq hlen) (ep.1 ▸ h1) (ep.1 ▸ h2))
    match (sim x.2.2).sim_block k x.1 q r w x'.1 ep.2 (common.2 m₀ x.2.2 k q epQ) d hlen held with
    | ⟨b, q', st, epQ', d'⟩ =>
      ⟨b, q', st, common.2 x.2.2 m₀ (k + 1) q' epQ',
        Nat.le_trans d' (Nat.add_le_add (hα x.2.2 r) (hε x.2.2))⟩
  excursion k x q r w₁ u ep epQ d hlt tr :=
    have held := dwell_held_trace P σ tr (fun j h1 h2 =>
      no_start_inside (sim m₀).strict k j w₁.length (Nat.le_of_lt hlt) (ep.1 ▸ h1) (ep.1 ▸ h2))
    Eq.subst (motive := fun c => M.d (π u.1) c ≤ β r + η) (hmid x.2.2 q w₁.length)
      (Nat.le_trans
        ((sim x.2.2).excursion k x.1 q r w₁ u.1 ep.2 (common.2 m₀ x.2.2 k q epQ) d hlt held)
        (Nat.add_le_add (hβ x.2.2 r) (hη x.2.2)))

/-- **The members' lax simulations give one of the dwell law** (`LaxSim.dwellSim`): with common
epochs, common bounds `α`, `β`, `ε`, `η` on the members' moduli and a member `m₀` to read the macro
epoch from, the dwell law, read through the fine state, simulates `R` at `σ`. Its step, block and
excursion fields are those of `PathLaxSim.dwellSim` at the members' constant paths
(`LaxSim.toPath`, `mid q _ := q`); the fields a `PathLaxSim` does not carry, `epoch_proj` (from the
active member's, moved to `m₀` by the common macro epochs) and `β_ge_id`, are supplied here. -/
def LaxSim.dwellSim (sim : ∀ p, LaxSim (P p) R π σ M) (common : LaxSim.CommonEpochs sim) (m₀ : ι)
    (α β : Nat → Nat) (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂)
    (β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂) (β_ge_id : ∀ r, r ≤ β r) (ε η : Nat)
    (hα : ∀ p r, (sim p).α r ≤ α r) (hβ : ∀ p r, (sim p).β r ≤ β r)
    (hε : ∀ p, (sim p).ε ≤ ε) (hη : ∀ p, (sim p).η ≤ η) :
    LaxSim (dwellLaw P σ) R (fun x => π x.1) σ M where
  strict := (sim m₀).strict
  Epoch t x := x.2.1 = t ∧ (sim x.2.2).Epoch t x.1
  EpochQ k q := (sim m₀).EpochQ k q
  epoch_step := (PathLaxSim.dwellSim (fun p => (sim p).toPath) common m₀ α β α_mono β_mono ε η
    hα hβ hε hη (fun q _ => q) (fun _ _ _ => rfl)).epoch_step
  epoch_proj k x ep := common.2 x.2.2 m₀ k _ ((sim x.2.2).epoch_proj k x.1 ep.2)
  α := α
  β := β
  α_mono := α_mono
  β_mono := β_mono
  β_ge_id := β_ge_id
  ε := ε
  η := η
  sim_block := (PathLaxSim.dwellSim (fun p => (sim p).toPath) common m₀ α β α_mono β_mono ε η
    hα hβ hε hη (fun q _ => q) (fun _ _ _ => rfl)).sim_block
  excursion := (PathLaxSim.dwellSim (fun p => (sim p).toPath) common m₀ α β α_mono β_mono ε η
    hα hβ hε hη (fun q _ => q) (fun _ _ _ => rfl)).excursion

/-- **Switching only at block starts keeps what one certificate with common bounds keeps**
(`LaxSim.dwell_lax_kernel`): for a family whose members' lax simulations share their epochs and
are bounded by common `α`, `β`, `ε`, `η`, one macro certificate `K` inside `guardQ`, one radius `Δ`
with `α Δ + ε ≤ Δ` and the margin into `guardS` give a kernel of the dwell law: from `(s₀, σ 0, m)`
every reachable state keeps `guardS`, whatever members are chosen at the block starts. One call of
`lax_kernel_of_certificate` with `LaxSim.dwellSim`. The pooled law, where a member may change at
every step, need not keep it (`SwitchedDrainWitness.needed`). -/
theorem LaxSim.dwell_lax_kernel (sim : ∀ p, LaxSim (P p) R π σ M)
    (common : LaxSim.CommonEpochs sim) (m₀ : ι)
    (α β : Nat → Nat) (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂)
    (β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂) (β_ge_id : ∀ r, r ≤ β r) (ε η : Nat)
    (hα : ∀ p r, (sim p).α r ≤ α r) (hβ : ∀ p r, (sim p).β r ≤ β r)
    (hε : ∀ p, (sim p).ε ≤ ε) (hη : ∀ p, (sim p).η ≤ η)
    {guardQ K : Q → Prop} {guardS : S → Prop} (cert : Viability.Certificate R guardQ K)
    (Δ : Nat) (absorb : α Δ + ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ β Δ + η → guardS u)
    {s₀ : S} (m : ι) (epoch₀ : (sim m).Epoch (σ 0) s₀) (init : K (π s₀)) :
    Viability.Kernel (dwellLaw P σ) (fun x => guardS x.1) (s₀, σ 0, m) :=
  lax_kernel_of_certificate
    (LaxSim.dwellSim sim common m₀ α β α_mono β_mono β_ge_id ε η hα hβ hε hη)
    cert Δ absorb (fun q u hq hd => margin q u.1 hq hd) ⟨rfl, epoch₀⟩ init

/-- **The dwell law for path simulations** (`PathLaxSim.dwell_lax_kernel`): for a family whose
members' path simulations share their epochs, are bounded by common `α`, `β`, `ε`, `η` and share one
macro path `mid`, one macro certificate `K` inside `guardQ`, one radius `Δ` with `α Δ + ε ≤ Δ`, the
margin into `guardS` around `mid q i` at the offsets `i` inside a block, and the start in member
`m`'s fine epoch at `σ 0` and macro epoch at `0` give a kernel of the dwell law from
`(s₀, σ 0, m)`, whatever members are chosen at the block starts. One call of
`path_lax_kernel_of_certificate` with `PathLaxSim.dwellSim`. Every family of lax simulations meets
`hmid` at constant paths (`LaxSim.toPath`, as in `LaxSim.dwellSim`); no family with non-constant
paths that meets it, coupled or not, is exhibited here. -/
theorem PathLaxSim.dwell_lax_kernel (sim : ∀ p, PathLaxSim (P p) R π σ M)
    (common : PathLaxSim.CommonEpochs sim) (m₀ : ι)
    (α β : Nat → Nat) (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂)
    (β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂) (ε η : Nat)
    (hα : ∀ p r, (sim p).α r ≤ α r) (hβ : ∀ p r, (sim p).β r ≤ β r)
    (hε : ∀ p, (sim p).ε ≤ ε) (hη : ∀ p, (sim p).η ≤ η)
    (mid : Q → Nat → Q) (hmid : ∀ p q i, (sim p).mid q i = mid q i)
    {guardQ K : Q → Prop} {guardS : S → Prop} (cert : Viability.Certificate R guardQ K)
    (Δ : Nat) (absorb : α Δ + ε ≤ Δ)
    (margin : ∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) →
      M.d (π u) (mid q i) ≤ β Δ + η → guardS u)
    {s₀ : S} (m : ι) (epoch₀ : (sim m).Epoch (σ 0) s₀) (epochQ₀ : (sim m).EpochQ 0 (π s₀))
    (init : K (π s₀)) :
    Viability.Kernel (dwellLaw P σ) (fun x => guardS x.1) (s₀, σ 0, m) :=
  path_lax_kernel_of_certificate
    (PathLaxSim.dwellSim sim common m₀ α β α_mono β_mono ε η hα hβ hε hη mid hmid)
    cert Δ absorb (fun q i u hq hi hd => margin q i u.1 hq hi hd) ⟨rfl, epoch₀⟩
    (common.2 m m₀ 0 (π s₀) epochQ₀) init

/-! ### A member held in the dwell law -/

/-- **A member's course is a dwell course with that member held**: a trace of `P m` from `s` is a
trace of `dwellLaw P σ` from `(s, n, m)`, the clock advancing by the trace's length. -/
theorem dwell_of_member_trace (P : ι → Process S A) (σ : Nat → Nat) (m : ι) :
    ∀ {s t : S} {w : List A} (n : Nat),
      Trace (P m) s w t → Trace (dwellLaw P σ) (s, n, m) w (t, n + w.length, m) := by
  intro s t w n tr
  induction tr generalizing n with
  | nil _ => exact .nil _
  | @cons s₁ s₂ t₁ a rest step _ ih =>
    have shift : n + 1 + rest.length = n + (rest.length + 1) :=
      (Nat.add_assoc n 1 rest.length).trans (congrArg (n + ·) (Nat.add_comm 1 rest.length))
    exact .cons (m := (s₂, n + 1, m)) ⟨rfl, step, .inl rfl⟩
      (Eq.subst (motive := fun c => Trace (dwellLaw P σ) (s₂, n + 1, m) rest (t₁, c, m)) shift
        (ih (n + 1)))

/-- **A dwell kernel keeps the held member's kernel**: a kernel of `g` (read on the fine state)
for the dwell law at `(s, n, m)` is a kernel of `g` for `P m` at `s`, by
`dwell_of_member_trace`. So each member's kernel is a case of the dwell law's. -/
theorem kernel_of_dwell (P : ι → Process S A) (σ : Nat → Nat) {g : S → Prop} {s : S} {n : Nat}
    {m : ι} (kept : Viability.Kernel (dwellLaw P σ) (fun x => g x.1) (s, n, m)) :
    Viability.Kernel (P m) g s :=
  fun t ⟨w, tr⟩ => kept (t, n + w.length, m) ⟨w, dwell_of_member_trace P σ m n tr⟩

/-! ### A coarser prescribed schedule -/

/-- **Fewer block starts, fewer switches**: if every block start of `σ'` is one of `σ`, every step
of `dwellLaw P σ'` is a step of `dwellLaw P σ`. -/
theorem dwellLaw_step_of_starts {σ σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k) :
    ∀ x a x', (dwellLaw P σ').step x a x' → (dwellLaw P σ).step x a x' :=
  fun _ _ _ ⟨clk, st, sw⟩ =>
    ⟨clk, st, sw.imp (fun same => same) (fun ⟨j, hj⟩ => match starts j with
      | ⟨k, hk⟩ => ⟨k, hk.symm.trans hj⟩)⟩

/-- **A kernel under a schedule is a kernel under a coarser one**: if every block start of `σ'` is
one of `σ`, a kernel of `guard` for `dwellLaw P σ` at `x` is one for `dwellLaw P σ'` at the same
state `x`. A call of `Viability.kernel_of_stepMap` at the identity. What moves is the kernel at a
given state; no simulation or certificate is moved to `σ'` here. -/
theorem dwell_kernel_of_starts {σ σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k)
    {guard : S × Nat × ι → Prop} {x : S × Nat × ι}
    (kept : Viability.Kernel (dwellLaw P σ) guard x) : Viability.Kernel (dwellLaw P σ') guard x :=
  Viability.kernel_of_stepMap (guard := guard) id (dwellLaw_step_of_starts starts) kept

/-! ### A minimum dwell without alignment -/

/-- **The law with a minimum dwell `τ` not aligned with a schedule** (`minDwellLaw P τ`): a state is
a fine state, a count of steps since the last switch and the active member; a step is a step of
the active member, and either the count advances with the member held, or, once the count after
the step reaches `τ`, the count is reset to `0` and the next state may carry a new member. -/
def minDwellLaw (P : ι → Process S A) (τ : Nat) : Process (S × Nat × ι) A :=
  ⟨fun x a x' => (P x.2.2).step x.1 a x'.1 ∧
    ((x'.2.1 = x.2.1 + 1 ∧ x'.2.2 = x.2.2) ∨ (τ ≤ x.2.1 + 1 ∧ x'.2.1 = 0))⟩

end Dwell

namespace SwitchedDrainWitness

/-! Two members on a reserve `x` with a clock `n` (state `(x, n)`). Member `false` goes up one at
even clocks and down one (truncated at 0) at odd clocks; member `true` the reverse. Each member's
two-step block from an even clock ends at or above its start. One identity macro on `Nat` with
the drop metric (`M.d (π₀ u) q = q - u.1`), `σ₂ k = 2 k`, `α = β = id`, `ε = 0`, `η = 1`, epochs
`s.2 = t` common to both members, `K = {40}` inside `guardQ = 40 ≤ c` and `Δ = 0` certify
`guardS = 39 ≤ x` from `(40, 0)` for both. Switching members at every step drains the reserve.
Per member, a set with two values of `x` serves (`member_certificate`: `40` at even clocks, `41`
for member `false` or `39` for member `true` at odd ones); what is needed is one set for both
members. -/

/-- Parity of a clock, by recursion. -/
def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n

theorem odd_two_mul : ∀ k, odd (2 * k) = false
  | 0 => rfl
  | k + 1 => (congrArg (fun b => !!b) (odd_two_mul k) : odd (2 * (k + 1)) = false)

theorem odd_succ_of_even {n : Nat} (even : odd n = false) : odd (n + 1) = true :=
  congrArg not even

/-- Member `p` goes up at clock `n`. -/
def push (p : Bool) (n : Nat) : Bool := odd n == p

/-- Member `p`'s step: up one where it goes up, down one (truncated at 0) otherwise; the clock
advances. -/
def next (p : Bool) (s : Nat × Nat) (_ : Unit) : Nat × Nat :=
  (cond (push p s.2) (s.1 + 1) (s.1 - 1), s.2 + 1)

def P (p : Bool) : Process (Nat × Nat) Unit := Viability.disturbed (next p) (fun _ => True)
def R : Process Nat Unit := Viability.disturbed (fun c _ => c) (fun _ => True)
def π₀ (s : Nat × Nat) : Nat := s.1
def σ₂ (k : Nat) : Nat := 2 * k
def M : SlackDist Nat := SlackDist.drop
def guardS (s : Nat × Nat) : Prop := 39 ≤ s.1
def guardQ (c : Nat) : Prop := 40 ≤ c
def K (c : Nat) : Prop := c = 40
def s₀ : Nat × Nat := (40, 0)

theorem push_even : ∀ (p : Bool) (x : Nat), cond (false == p) (x + 1) (x - 1) = cond p (x - 1) (x + 1)
  | true, _ => rfl
  | false, _ => rfl

theorem push_odd : ∀ (p : Bool) (x : Nat), cond (true == p) (x + 1) (x - 1) = cond p (x + 1) (x - 1)
  | true, _ => rfl
  | false, _ => rfl

theorem next_even (p : Bool) (x : Nat) {n : Nat} (even : odd n = false) :
    next p (x, n) () = (cond p (x - 1) (x + 1), n + 1) :=
  (congrArg (fun b => (cond (b == p) (x + 1) (x - 1), n + 1)) even).trans
    (congrArg (fun y => (y, n + 1)) (push_even p x))

theorem next_odd (p : Bool) (x : Nat) {n : Nat} (odd_n : odd n = true) :
    next p (x, n) () = (cond p (x + 1) (x - 1), n + 1) :=
  (congrArg (fun b => (cond (b == p) (x + 1) (x - 1), n + 1)) odd_n).trans
    (congrArg (fun y => (y, n + 1)) (push_odd p x))

theorem cond_twice : ∀ (p : Bool) (x : Nat),
    cond p (cond p (x - 1) (x + 1) + 1) (cond p (x - 1) (x + 1) - 1) = cond p (x - 1 + 1) (x + 1 - 1)
  | true, _ => rfl
  | false, _ => rfl

/-- A member's block from an even clock: `x - 1 + 1` for member `true`, `x + 1 - 1` for `false`. -/
theorem block_eq (p : Bool) (x : Nat) {n : Nat} (even : odd n = false) :
    next p (next p (x, n) ()) () = (cond p (x - 1 + 1) (x + 1 - 1), n + 1 + 1) :=
  (congrArg (fun s => next p s ()) (next_even p x even)).trans
    ((next_odd p (cond p (x - 1) (x + 1)) (odd_succ_of_even even)).trans
      (congrArg (fun y => (y, n + 1 + 1)) (cond_twice p x)))

/-- Over a block the drop below `q` does not grow. -/
theorem block_drop : ∀ (p : Bool) (q x : Nat), q - cond p (x - 1 + 1) (x + 1 - 1) ≤ q - x
  | true, q, 0 => Nat.pred_le q
  | true, _, _ + 1 => Nat.le_refl _
  | false, _, _ => Nat.le_refl _

theorem sub_pred_le : ∀ x : Nat, x - (x - 1) ≤ 1
  | 0 => Nat.zero_le 1
  | x + 1 => Nat.le_of_eq (succ_sub_self x)

/-- Within a block one step adds at most one to the drop below `q`. -/
theorem step_drop : ∀ (p : Bool) (q x : Nat), q - cond p (x - 1) (x + 1) ≤ q - x + 1
  | true, q, x => Nat.le_trans (CoreHelpers.sub_le_add_sub_nat q x (x - 1))
      (Nat.add_le_add_left (sub_pred_le x) (q - x))
  | false, q, x => Nat.le_trans (Nat.pred_le (q - x)) (Nat.le_add_right (q - x) 1)

theorem stride_two (k : Nat) : σ₂ (k + 1) - σ₂ k = 2 :=
  Naturals.add_sub_cancel_left (2 * k) 2

private theorem pair_of_length {α : Type u} : ∀ w : List α, w.length = 2 → ∃ a b, w = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], len => absurd len (Nat.ne_of_lt (Nat.succ_pos 1))
  | [_], len => absurd len (Nat.ne_of_lt (Nat.lt_succ_self 1))
  | _ :: _ :: _ :: _, len =>
    absurd len (Nat.ne_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))

private theorem lt_two {α : Type u} : ∀ w : List α, w.length < 2 → w = [] ∨ ∃ a, w = [a]
  | [], _ => .inl rfl
  | [a], _ => .inr ⟨a, rfl⟩
  | _ :: _ :: _, len =>
    absurd len (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

private theorem single_of_length {α : Type u} : ∀ w : List α, w.length = 1 → ∃ a, w = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], len => absurd len (Nat.ne_of_lt Nat.zero_lt_one)
  | _ :: _ :: _, len =>
    absurd len (Nat.ne_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

private theorem nil_of_lt_one {α : Type u} : ∀ w : List α, w.length < 1 → w = []
  | [], _ => rfl
  | _ :: _, len => absurd len (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))

/-- Where a course of a disturbed law with every disturbance admitted ends. -/
private theorem trace_end {S : Type u} {A : Type v} {f : S → A → S} {s t : S} {w word : List A}
    (tr : Trace (Viability.disturbed f (fun _ => True)) s w t) (same : w = word) :
    word.foldl f s = t :=
  (congrArg (fun l => l.foldl f s) same).symm.trans (Viability.trace_disturbed_iff.mp tr).2

/-- Each member's lax simulation of the identity macro at stride two. -/
def sim (p : Bool) : LaxSim (P p) R π₀ σ₂ M where
  strict _ := Nat.lt_add_of_pos_right (by decide : 0 < 2)
  Epoch t s := s.2 = t
  EpochQ _ _ := True
  epoch_step _ _ _ _ ep step := (congrArg Prod.snd (And.right step)).trans (congrArg (· + 1) ep)
  epoch_proj _ _ _ := trivial
  α := id
  β := id
  α_mono le := le
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 0
  η := 1
  sim_block k s q _ w _ epS _ d_le w_len tr :=
    match pair_of_length w (w_len.trans (stride_two k)) with
    | ⟨_, _, same⟩ =>
      ⟨(), q, ⟨trivial, rfl⟩, trivial,
        Nat.le_trans
          (Nat.le_of_eq (congrArg (fun t : Nat × Nat => q - t.1)
            ((trace_end tr same).symm.trans
              (block_eq p s.1 ((congrArg odd epS).trans (odd_two_mul k))))))
          (Nat.le_trans (block_drop p q s.1) d_le)⟩
  excursion k s q r w₁ _ epS _ d_le w₁_lt tr :=
    match lt_two w₁ (Nat.lt_of_lt_of_le w₁_lt (Nat.le_of_eq (stride_two k))) with
    | .inl same =>
      Nat.le_trans
        (Nat.le_of_eq (congrArg (fun t : Nat × Nat => q - t.1) (trace_end tr same).symm))
        (Nat.le_trans d_le (Nat.le_add_right r 1))
    | .inr ⟨_, same⟩ =>
      Nat.le_trans
        (Nat.le_of_eq (congrArg (fun t : Nat × Nat => q - t.1)
          ((trace_end tr same).symm.trans
            (next_even p s.1 ((congrArg odd epS).trans (odd_two_mul k))))))
        (Nat.le_trans (step_drop p q s.1) (Nat.add_le_add_right d_le 1))

theorem kcert : Viability.Certificate R guardQ K :=
  ⟨fun _ held => Nat.le_of_eq (Eq.symm held), fun _ _ _ step held => Eq.trans (And.right step) held⟩

/-- The margin: from `40 ≤ q` and a drop of at most one, `39 ≤ x`. -/
theorem floor (q x : Nat) (gq : guardQ q) (hd : q - x ≤ 1) : 39 ≤ x :=
  Nat.le_of_succ_le_succ
    (Nat.le_trans gq (Nat.le_trans (CoreHelpers.le_sub_add_nat q x)
      (Nat.le_trans (Nat.add_le_add_right hd x) (Nat.le_of_eq (Nat.add_comm 1 x)))))

theorem common : LaxSim.CommonEpochs sim :=
  ⟨fun _ _ _ _ ep => ep, fun _ _ _ _ ep => ep⟩

/-- **The shared data certify both members**: `K = {40}`, `Δ = 0`, common epochs. -/
theorem uniform : LaxSim.UniformlyCertifies sim guardS s₀ :=
  ⟨common, guardQ, K, 0, kcert, rfl,
    fun _ => ⟨Nat.le_refl 0, fun q u gq hd => floor q u.1 gq hd, rfl⟩⟩

theorem member_kernel : ∀ p, Viability.Kernel (P p) guardS s₀ :=
  LaxSim.uniform_kernel sim (And.right uniform)

/-- The floor 39 is reached: member `true` goes from `(40, 0)` to `(39, 1)`, so `40 ≤ x` is not
kept. -/
theorem member_floor_attained :
    Reach (P true) s₀ (39, 1) ∧ ¬ Viability.Kernel (P true) (fun s => 40 ≤ s.1) s₀ :=
  ⟨Reach.of_step (a := ()) ⟨trivial, rfl⟩,
   fun kept => Nat.lt_irrefl 39 (kept (39, 1) (Reach.of_step (a := ()) ⟨trivial, rfl⟩))⟩

/-- **Pooled, the reserve leaves the guard in two steps**: member `true` then member `false`. -/
theorem pooled_leaves : Reach (pooledLaw P) s₀ (38, 2) ∧ ¬ guardS (38, 2) :=
  ⟨⟨[(), ()], .cons (m := (39, 1)) ⟨true, trivial, rfl⟩ (.cons ⟨false, trivial, rfl⟩ (.nil (38, 2)))⟩,
   Nat.lt_irrefl 38⟩

theorem beq_not_self : ∀ b : Bool, (b == !b) = false
  | true => rfl
  | false => rfl

/-- **Pooled, the reserve can drain**: `(40 - n, n)` is reached for every `n`, member `!odd n` going
down at clock `n`. -/
theorem drain : ∀ n, Reach (pooledLaw P) s₀ (40 - n, n)
  | 0 => Reach.refl _ s₀
  | n + 1 => (drain n).trans (Reach.of_step (a := ())
      ⟨!odd n, trivial,
       ((congrArg (fun b => (cond b (40 - n + 1) (40 - n - 1), n + 1)) (beq_not_self (odd n))).symm :
         (40 - (n + 1), n + 1) = next (!odd n) (40 - n, n) ())⟩)

/-- **Needed against every set.** -/
theorem needed : LaxSim.FamilyNeeded P guardS s₀ (fun _ => True) :=
  LaxSim.familyNeeded_iff.mpr (fun kept => pooled_leaves.2 (kept (38, 2) pooled_leaves.1))

theorem lax_needed : LaxSim.LaxNeededForFamily sim guardS s₀ (fun _ => True) :=
  ⟨uniform, needed⟩

/-- **Single-member courses do not compose**: by `needed`, `member_kernel` and
`JoinClosed.pooled_kernel`. -/
theorem not_joinClosed : ¬ JoinClosed P :=
  fun joins => LaxSim.familyNeeded_iff.mp needed (joins.pooled_kernel true member_kernel)

/-- **The stride is needed, relative to the epoch domain**: no family of unit-stride lax
simulations of these members with common epochs satisfies `Certifies`, whatever its macro process,
reading and metric. What it excludes is unit-stride certification with epochs common to both
members. For member `true` alone, with the identity macro, `π₀` and the drop metric held,
unit-stride epochs narrowed to its orbit certify the guard (`narrow_unit_certifies`), while epochs
holding `(1, 0)` and every macro value at `0` absorb no radius (`unit_wide_epochs_never_absorb`). -/
theorem stride_needed {Q' : Type w} {B' : Type z} {R' : Process Q' B'} {π' : Nat × Nat → Q'}
    {σ' : Nat → Nat} {M' : SlackDist Q'}
    (sim' : ∀ p, LaxSim (P p) R' π' σ' M') (unit : ∀ k, σ' (k + 1) = σ' k + 1)
    (common' : LaxSim.CommonEpochs sim') : ¬ LaxSim.Certifies sim' guardS s₀ :=
  fun certifies => LaxSim.unit_stride_not_needed sim' unit ⟨true⟩ ⟨⟨common', certifies⟩, needed⟩

/-! ### Contrast: the member held for a block -/

/-- **Held for a block, the same macro data keep `39 ≤ x`** (`dwell_kernel`): under the dwell law,
where a member is chosen only at even clocks and held through the odd one, every reachable state
from `(40, 0)` with any first member `m` keeps `39 ≤ x`, though the member may change between
blocks. One call of `LaxSim.dwell_lax_kernel` with the members' own `sim`, `K = {40}`, `Δ = 0` and
the margin of `uniform`. Pooled, where the member may change at every clock, the reserve can drain
(`drain`, `needed`). The law with the member held for ever is `retainedLaw P`
(`ContextArrivalTraces`); it is not used here. -/
theorem dwell_kernel (m : Bool) :
    Viability.Kernel (dwellLaw P σ₂) (fun x => guardS x.1) (s₀, σ₂ 0, m) :=
  LaxSim.dwell_lax_kernel sim common true id id (fun le => le) (fun le => le) (fun _ => Nat.le_refl _)
    0 1 (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
    (fun _ => Nat.le_refl _) kcert 0 (Nat.le_refl 0) (fun q u gq hd => floor q u.1 gq hd) m rfl rfl

/-! ### Contrast: a minimum dwell not aligned with block starts -/

/-- Member `true` held from `(40, 0)` for `2 j` steps under a minimum dwell `τ`: the reserve is back
at `40` at clock `2 j`, with count `2 j`. -/
theorem hold_true (τ : Nat) :
    ∀ j, Reach (minDwellLaw P τ) (s₀, 0, true) ((40, 2 * j), 2 * j, true)
  | 0 => Reach.refl _ _
  | j + 1 => (hold_true τ j).trans
      ((Reach.of_step (P := minDwellLaw P τ) (a := ()) (s := ((40, 2 * j), 2 * j, true))
          (t := ((39, 2 * j + 1), 2 * j + 1, true))
        ⟨⟨trivial, (next_even true 40 (odd_two_mul j)).symm⟩, .inl ⟨rfl, rfl⟩⟩).trans
       (Reach.of_step (P := minDwellLaw P τ) (a := ()) (s := ((39, 2 * j + 1), 2 * j + 1, true))
          (t := ((40, 2 * (j + 1)), 2 * (j + 1), true))
        ⟨⟨trivial, (next_odd true 39 (odd_succ_of_even (odd_two_mul j))).symm⟩, .inl ⟨rfl, rfl⟩⟩))

theorem le_two_mul : ∀ τ : Nat, τ ≤ 2 * τ
  | 0 => Nat.le_refl 0
  | τ + 1 => Nat.succ_le_succ (Nat.le_succ_of_le (le_two_mul τ))

/-- **A minimum dwell `τ` does not keep the guard, for every `τ`**: member `true` held for `2 τ`
steps (`hold_true`), then its step down to `39` from count `2 τ`, admitted as a switch since
`τ ≤ 2 τ + 1`, carrying member `false` with count `0`; member `false` goes down at the odd clock
`2 τ + 1`: the reserve reaches `38`. -/
theorem min_dwell_leaves (τ : Nat) :
    Reach (minDwellLaw P τ) (s₀, 0, true) ((38, 2 * τ + 1 + 1), 1, false) ∧
      ¬ guardS (38, 2 * τ + 1 + 1) :=
  ⟨(hold_true τ τ).trans
     ((Reach.of_step (P := minDwellLaw P τ) (a := ()) (s := ((40, 2 * τ), 2 * τ, true))
          (t := ((39, 2 * τ + 1), 0, false))
        ⟨⟨trivial, (next_even true 40 (odd_two_mul τ)).symm⟩,
         .inr ⟨Nat.le_succ_of_le (le_two_mul τ), rfl⟩⟩).trans
      (Reach.of_step (P := minDwellLaw P τ) (a := ()) (s := ((39, 2 * τ + 1), 0, false))
          (t := ((38, 2 * τ + 1 + 1), 1, false))
        ⟨⟨trivial, (next_odd false 39 (odd_succ_of_even (odd_two_mul τ))).symm⟩, .inl ⟨rfl, rfl⟩⟩)),
   Nat.lt_irrefl 38⟩

/-- **Alignment, not duration** (on this family): switching only at the block starts `σ₂ k = 2 k`
keeps `39 ≤ x` from `(40, 0)` whatever the first member (`dwell_kernel`), while under a minimum
dwell `τ` whose switches are not tied to those starts (`minDwellLaw P τ`) the guard is not kept
from `(40, 0)` with first member `true` and count `0`, for every `τ` (`min_dwell_leaves`). Shown for this
family and every `τ`, not in general. -/
theorem aligned_not_duration :
    (∀ m, Viability.Kernel (dwellLaw P σ₂) (fun x => guardS x.1) (s₀, σ₂ 0, m)) ∧
      ∀ τ, ¬ Viability.Kernel (minDwellLaw P τ) (fun x => guardS x.1) (s₀, 0, true) :=
  ⟨dwell_kernel, fun τ kept => (min_dwell_leaves τ).2 (kept _ (min_dwell_leaves τ).1)⟩

/-- At unit stride every clock is a block start, so the dwell law may change the member after every
step: member `true` from `(40, 0)`, then member `false` at clock `1`, which goes down at the odd
clock: the reserve reaches `38`. -/
theorem dwell_unit_leaves :
    Reach (dwellLaw P id) (s₀, 0, true) ((38, 2), 2, false) ∧ ¬ guardS (38, 2) :=
  ⟨⟨[(), ()], .cons (m := ((39, 1), 1, false)) ⟨rfl, ⟨trivial, rfl⟩, .inr ⟨1, rfl⟩⟩
     (.cons (m := ((38, 2), 2, false)) ⟨rfl, ⟨trivial, rfl⟩, .inl rfl⟩ (.nil _))⟩,
   Nat.lt_irrefl 38⟩

/-! ### Contrast: epochs specific to each member, at unit stride -/

/-- Member `p`'s own orbit of `x` from `(40, 0)`: `40` at even clocks, `39` (member `true`) or
`41` (member `false`) at odd ones. -/
def orbit (p : Bool) (k : Nat) : Nat := cond (odd k) (cond p 39 41) 40

/-- A macro that from `40` goes to `39` or `41` as chosen, and from elsewhere to `40`. -/
def Rorb : Process Nat Bool := ⟨fun c b c' => c' = cond (c == 40) (cond b 39 41) 40⟩

theorem orbit_values : ∀ p e : Bool,
    cond (e == p) (cond e (cond p 39 41) 40 + 1) (cond e (cond p 39 41) 40 - 1) =
      cond (!e) (cond p 39 41) 40
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem orbit_next (p : Bool) (t : Nat) : next p (orbit p t, t) () = (orbit p (t + 1), t + 1) :=
  congrArg (fun y => (y, t + 1)) (orbit_values p (odd t))

theorem orbit_macro_values : ∀ p e : Bool,
    cond (!e) (cond p 39 41) 40 = cond (cond e (cond p 39 41) 40 == 40) (cond p 39 41) 40
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem orbit_macro (p : Bool) (k : Nat) : Rorb.step (orbit p k) p (orbit p (k + 1)) :=
  orbit_macro_values p (odd k)

theorem orbit_bounds : ∀ e b : Bool,
    39 ≤ cond e (cond b 39 41) 40 ∧ cond e (cond b 39 41) 40 ≤ 41
  | true, true => ⟨by decide, by decide⟩
  | true, false => ⟨by decide, by decide⟩
  | false, true => ⟨by decide, by decide⟩
  | false, false => ⟨by decide, by decide⟩

/-- **Per member, a set with two values of `x` serves**: the states on member `p`'s orbit
(`x = orbit p n`) lie in `39 ≤ x`, contain `(40, 0)` and are kept by member `p`'s step. -/
theorem member_certificate (p : Bool) :
    s₀.1 = orbit p s₀.2 ∧ Viability.Certificate (P p) guardS (fun s => s.1 = orbit p s.2) :=
  ⟨rfl,
   ⟨fun s held => Nat.le_trans (orbit_bounds (odd s.2) p).1 (Nat.le_of_eq (Eq.symm held)),
    fun s _ _ step held =>
      Eq.subst (motive := fun v : Nat × Nat => v.1 = orbit p v.2)
        (Eq.symm ((And.right step).trans
          ((congrArg (fun y => next p (y, s.2) ()) held).trans (orbit_next p s.2))))
        rfl⟩⟩

/-- Member `p`'s lax simulation at unit stride whose fine epoch is its own orbit
(`Epoch t s := s = (orbit p t, t)`) and macro epoch the orbit's value. -/
def orbitSim (p : Bool) : LaxSim (P p) Rorb π₀ id M where
  strict k := Nat.lt_succ_self k
  Epoch t s := s = (orbit p t, t)
  EpochQ k q := q = orbit p k
  epoch_step t _ _ _ ep step :=
    (And.right step).trans ((congrArg (fun v => next p v ()) ep).trans (orbit_next p t))
  epoch_proj _ _ ep := congrArg Prod.fst ep
  α := id
  β := id
  α_mono le := le
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 0
  η := 0
  sim_block k _ _ r w _ epS epQ _ w_len tr :=
    match single_of_length w (w_len.trans (succ_sub_self k)) with
    | ⟨_, same⟩ =>
      ⟨p, orbit p (k + 1),
        Eq.subst (motive := fun c => Rorb.step c p (orbit p (k + 1))) (Eq.symm epQ) (orbit_macro p k),
        rfl,
        Nat.le_trans
          (Nat.le_of_eq ((congrArg (fun t : Nat × Nat => orbit p (k + 1) - t.1)
            ((trace_end tr same).symm.trans
              ((congrArg (fun v => next p v ()) epS).trans (orbit_next p k)))).trans
            (sub_eq_zero_of_le (Nat.le_refl _))))
          (Nat.zero_le r)⟩
  excursion k _ q _ w₁ _ _ _ d_le w₁_lt tr :=
    Nat.le_trans
      (Nat.le_of_eq (congrArg (fun t : Nat × Nat => q - t.1)
        (trace_end tr (nil_of_lt_one w₁
          (Nat.lt_of_lt_of_le w₁_lt (Nat.le_of_eq (succ_sub_self k))))).symm))
      d_le

def guardQorb (c : Nat) : Prop := 39 ≤ c
def Korb (c : Nat) : Prop := 39 ≤ c ∧ c ≤ 41

theorem orbit_cert : Viability.Certificate Rorb guardQorb Korb :=
  ⟨fun _ held => And.left held,
   fun c b _ step _ =>
     Eq.subst (motive := fun v => 39 ≤ v ∧ v ≤ 41) (Eq.symm step) (orbit_bounds (c == 40) b)⟩

theorem orbit_floor (q x : Nat) (gq : guardQorb q) (hd : q - x ≤ 0) : 39 ≤ x :=
  Nat.le_trans gq (Nat.le_trans (CoreHelpers.le_sub_add_nat q x)
    (Nat.le_trans (Nat.add_le_add_right hd x) (Nat.le_of_eq (Nat.zero_add x))))

/-- **Without common epochs the weaker predicate holds at unit stride while the family is still
needed**: `K = {39, 40, 41}` inside `39 ≤ c`, `Δ = 0` and the members' own orbits as epochs
certify both members (`Certifies orbitSim`), at `σ = id`, and `needed` holds. -/
theorem orbit_weak_needed :
    LaxSim.Certifies orbitSim guardS s₀ ∧ LaxSim.FamilyNeeded P guardS s₀ (fun _ => True) :=
  ⟨⟨guardQorb, Korb, 0, orbit_cert, ⟨Nat.le_succ 39, Nat.le_succ 40⟩,
    fun _ => ⟨Nat.le_refl 0, fun q u gq hd => orbit_floor q u.1 gq hd, rfl⟩⟩,
   needed⟩

/-- The orbit epochs are not common: at clock 1 member `false`'s epoch holds `(41, 1)` and
member `true`'s does not. -/
theorem orbit_not_common : ¬ LaxSim.CommonEpochs orbitSim :=
  fun ⟨epochs, _⟩ =>
    absurd (congrArg Prod.fst (epochs false true 1 (41, 1) rfl) : (41 : Nat) = 39) (by decide)

/-! ### One member at unit stride: neededness is relative to the epoch domain -/

/-- **At unit stride a block from a drop of `r` forces `r + 1 ≤ α r + ε`**: for any unit-stride lax
simulation of member `true` with the identity macro, reading `π₀` and the drop metric, if
`(x + 1, k)` at an even clock `k` is in the fine epoch at `k` and `x + 1 + r` in the macro epoch,
then member `true`'s step down to `(x, k + 1)` is a block, the macro stays at `x + 1 + r`, and the
drop `r + 1` must be within `α r + ε`. -/
theorem unit_absorb_forced (sim' : LaxSim (P true) R π₀ id M) {k x r : Nat} (even : odd k = false)
    (ep : sim'.Epoch k (x + 1, k)) (epQ : sim'.EpochQ k (x + 1 + r)) :
    r + 1 ≤ sim'.α r + sim'.ε :=
  match sim'.sim_block k (x + 1, k) (x + 1 + r) r [()] (x, k + 1) ep epQ
      (Nat.le_of_eq (Naturals.add_sub_cancel_left (x + 1) r)) (succ_sub_self k).symm
      (.cons ⟨trivial, (next_even true (x + 1) even).symm⟩ (.nil _)) with
  | ⟨_, _, st, _, d'⟩ =>
    have drop : x + 1 + r - x = r + 1 :=
      (congrArg (· - x) (Nat.add_assoc x 1 r)).trans
        ((Naturals.add_sub_cancel_left x (1 + r)).trans (Nat.add_comm 1 r))
    Nat.le_trans (Nat.le_of_eq (drop.symm.trans (congrArg (· - x) st.2.symm))) d'

/-- **Wide epochs never absorb at unit stride**: a unit-stride lax simulation of member `true`
(identity macro, `π₀`, drop metric) whose fine epoch at `0` holds `(1, 0)` and whose macro epoch
at `0` holds every value has `α Δ + ε > Δ` for every `Δ` (`unit_absorb_forced` at `k = 0`,
`x = 0`, `r = Δ`). -/
theorem unit_wide_epochs_never_absorb (sim₁ : LaxSim (P true) R π₀ id M)
    (epoch : sim₁.Epoch 0 (1, 0)) (epochQ : ∀ q, sim₁.EpochQ 0 q) (Δ : Nat) :
    ¬ sim₁.α Δ + sim₁.ε ≤ Δ :=
  fun absorb => Nat.lt_irrefl Δ
    (Nat.le_trans (unit_absorb_forced sim₁ (k := 0) (x := 0) (r := Δ) rfl epoch (epochQ _)) absorb)

theorem narrow_bounds : ∀ e : Bool,
    39 ≤ cond e (cond true 39 41) 40 ∧ cond e (cond true 39 41) 40 ≤ 40
  | true => ⟨Nat.le_refl 39, Nat.le_succ 39⟩
  | false => ⟨Nat.le_succ 39, Nat.le_refl 40⟩

theorem drop_le_one {q o : Nat} (hq : q ≤ 40) (ho : 39 ≤ o) : q - o ≤ 1 :=
  Naturals.sub_le_of_le_add (Nat.le_trans hq (Nat.succ_le_succ ho))

/-- Member `true`'s unit-stride lax simulation of the identity macro with epochs narrowed to its
orbit (`Epoch t s := s = (orbit true t, t)`) and macro epoch `39 ≤ q ≤ 40`; `α _ := 1`, `β := id`,
`ε = η = 0`. -/
def narrowSim : LaxSim (P true) R π₀ id M where
  strict k := Nat.lt_succ_self k
  Epoch t s := s = (orbit true t, t)
  EpochQ _ q := 39 ≤ q ∧ q ≤ 40
  epoch_step t _ _ _ ep step :=
    (And.right step).trans ((congrArg (fun v => next true v ()) ep).trans (orbit_next true t))
  epoch_proj k _ ep :=
    Eq.subst (motive := fun v : Nat × Nat => 39 ≤ π₀ v ∧ π₀ v ≤ 40) (Eq.symm ep)
      (narrow_bounds (odd k))
  α _ := 1
  β := id
  α_mono _ := Nat.le_refl 1
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 0
  η := 0
  sim_block k _ q _ w _ epS epQ _ w_len tr :=
    match single_of_length w (w_len.trans (succ_sub_self k)) with
    | ⟨_, same⟩ =>
      ⟨(), q, ⟨trivial, rfl⟩, epQ,
        Eq.subst (motive := fun v : Nat × Nat => q - v.1 ≤ 1)
          ((trace_end tr same).symm.trans
            ((congrArg (fun v => next true v ()) epS).trans (orbit_next true k))).symm
          (drop_le_one epQ.2 (narrow_bounds (odd (k + 1))).1)⟩
  excursion k _ q _ w₁ _ _ _ d_le w₁_lt tr :=
    Nat.le_trans
      (Nat.le_of_eq (congrArg (fun t : Nat × Nat => q - t.1)
        (trace_end tr (nil_of_lt_one w₁
          (Nat.lt_of_lt_of_le w₁_lt (Nat.le_of_eq (succ_sub_self k))))).symm))
      d_le

/-- **Narrowed epochs certify at unit stride**: with `narrowSim`, the macro data `K = {40}` inside
`40 ≤ c`, `Δ = 1` and the margin `floor` certify `39 ≤ x` from `(40, 0)` for member `true` alone.
Against `unit_wide_epochs_never_absorb`: for one process with the identity macro, reading and drop
metric held, whether unit stride absorbs depends on the epoch domain. -/
theorem narrow_unit_certifies : LaxSim.Certifies (fun _ : Unit => narrowSim) guardS s₀ :=
  ⟨guardQ, K, 1, kcert, rfl, fun _ => ⟨Nat.le_refl 1, fun q u gq hd => floor q u.1 gq hd, rfl⟩⟩

end SwitchedDrainWitness

/-! ## Block-aligned controllers as sub-laws of the dwell law -/

section Aligned

universe u₁ v₁

/-- Below the first sample every lookup is `0`. -/
private theorem coarsenAux_below {σ : Nat → Nat} (strict : Strict σ) {t : Nat} (lt : t < σ 0) :
    ∀ n, coarsenAux σ t n = 0
  | 0 => rfl
  | n + 1 =>
    show (if σ (n + 1) ≤ t then n + 1 else coarsenAux σ t n) = 0 from
      (CoreHelpers.ite_neg' (Nat.not_le_of_gt
        (Nat.lt_of_lt_of_le lt (strict_mono_le strict (Nat.zero_le (n + 1)))))).trans
        (coarsenAux_below strict lt n)

/-- **From one clock to the next the block index changes only on arriving at a block start**
(`coarsenIndex_succ`): under `Strict σ`, `coarsenIndex σ (t + 1)` is `coarsenIndex σ t` unless
`t + 1` is some `σ k`. It belongs beside `coarsenIndex_eq` in `MultiScaleViability`; it is proved
here, where it is used. -/
theorem coarsenIndex_succ {σ : Nat → Nat} (strict : Strict σ) (t : Nat) :
    coarsenIndex σ (t + 1) = coarsenIndex σ t ∨ ∃ k, σ k = t + 1 :=
  match Nat.lt_or_ge (t + 1) (σ 0) with
  | .inl below =>
    .inl ((coarsenAux_below strict below (t + 1)).trans
      (coarsenAux_below strict (Nat.lt_trans (Nat.lt_succ_self t) below) t).symm)
  | .inr above =>
    match block_of_strict strict above with
    | ⟨k, hle, hlt⟩ =>
      match Nat.eq_or_lt_of_le hle with
      | .inl at_start => .inr ⟨k, at_start⟩
      | .inr inside =>
        .inl ((coarsenIndex_eq strict hle hlt).trans
          (coarsenIndex_eq strict (Nat.le_of_lt_succ inside)
            (Nat.lt_trans (Nat.lt_succ_self t) hlt)).symm)

/-- **An open-loop schedule is a dwell course** (`scheduledProcess_dwell_step`): under `Strict σ`,
a step of `C.scheduledProcess σ sched` from `(t, s)` is a step of `dwellLaw C.proc σ` from
`(s, t, sched (coarsenIndex σ t))`; the intervention changes only where the block index does,
which is only on arriving at a block start (`coarsenIndex_succ`). -/
theorem scheduledProcess_dwell_step {S : Type u} {A : Type v} {I : Type w}
    {C : CausalSystem S A I} {σ : Nat → Nat} (strict : Strict σ) (sched : Nat → I) :
    ∀ ts a ts', (C.scheduledProcess σ sched).step ts a ts' →
      (dwellLaw C.proc σ).step (ts.2, ts.1, sched (coarsenIndex σ ts.1)) a
        (ts'.2, ts'.1, sched (coarsenIndex σ ts'.1)) :=
  fun ts _ _ ⟨clk, st⟩ =>
    ⟨clk, st, (coarsenIndex_succ strict ts.1).imp
      (fun same => Eq.subst
        (motive := fun n => sched (coarsenIndex σ n) = sched (coarsenIndex σ ts.1))
        clk.symm (congrArg sched same))
      id⟩

/-- **A sample-and-hold controller is a dwell course** (`sampledFeedbackProcess_dwell_step`): a step
of `sampledFeedbackProcess C σ π κ` from `(t, i, s)` is a step of `dwellLaw C.proc σ` from
`(s, t, i)`, whatever the reading `π` and the policy `κ`: the held intervention is updated only
where `Nat.beq (t + 1) (σ (coarsenIndex σ (t + 1)))` holds, that is, on arriving at a block start.
No `Strict σ` is needed. -/
theorem sampledFeedbackProcess_dwell_step {S : Type u} {A : Type v} {I : Type w} {Q : Type z}
    (C : CausalSystem S A I) (σ : Nat → Nat) (π : S → Q) (κ : Q → I) :
    ∀ st a st', (sampledFeedbackProcess C σ π κ).step st a st' →
      (dwellLaw C.proc σ).step (st.2.2, st.1, st.2.1) a (st'.2.2, st'.1, st'.2.1) :=
  fun st _ _ ⟨st_step, clk, upd⟩ =>
    ⟨clk, st_step,
      match hb : Nat.beq (st.1 + 1) (σ (coarsenIndex σ (st.1 + 1))) with
      | true => .inr ⟨coarsenIndex σ (st.1 + 1), (Nat.eq_of_beq_eq_true hb).symm⟩
      | false => .inl (upd.trans (if_neg (fun h => Bool.noConfusion (hb.symm.trans h))))⟩

/-- **A lax simulation into a law is one into any law with more steps** (`LaxSim.widen`): every
field is `sim`'s; a block's macro step is mapped through `incl`. -/
def LaxSim.widen {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R R' : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (incl : ∀ q b q', R.step q b q' → R'.step q b q') :
    LaxSim P R' π σ M where
  strict := sim.strict
  Epoch := sim.Epoch
  EpochQ := sim.EpochQ
  epoch_step := sim.epoch_step
  epoch_proj := sim.epoch_proj
  α := sim.α
  β := sim.β
  α_mono := sim.α_mono
  β_mono := sim.β_mono
  β_ge_id := sim.β_ge_id
  ε := sim.ε
  η := sim.η
  sim_block k s q r w s' ep epQ d hlen tr :=
    match sim.sim_block k s q r w s' ep epQ d hlen tr with
    | ⟨b, q', st, epQ', d'⟩ => ⟨b, q', incl q b q' st, epQ', d'⟩
  excursion := sim.excursion

/-- **One certificate of the pooled menu macro keeps every controller that switches only on a
sub-grid** (`LaxCausalAbs.aligned_kernel`). Premises: a lax causal abstraction `lc` from `C₁` to `C₂`
at `σ`; a menu `ν : ι → I` of interventions; a certificate `K` inside `guardQ` of the pooled menu
macro `pooledLaw (fun j => C₂.proc (ω (ν j)))`; a radius `Δ` with `lc.α Δ + lc.ε ≤ Δ`; the margin
into `guardS`; the start `s₀` in `lc`'s fine epoch at `σ 0` with `K (π s₀)`; a schedule `σ'` whose
every block start is one of `σ`; and a controller `L` with a map `f` sending each of its steps to a
step, with the same action, of the menu's dwell law at `σ'`, and its start `x₀` to
`(s₀, σ 0, m)`. Then every state `L` reaches from `x₀` keeps `guardS` read through `f`. The
certificate tolerates every intervention in the menu, so the controller's policy is not used. One
call each of `LaxSim.dwell_lax_kernel` (members `(lc.toLaxSim (ν j)).widen` into the pooled macro,
common epochs and bounds `lc`'s), `dwell_kernel_of_starts` and `Viability.kernel_of_stepMap`. -/
theorem LaxCausalAbs.aligned_kernel {S : Type u} {A : Type v} {I : Type w}
    {Q : Type z} {B : Type x} {J : Type y}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) {ι : Type u₁} (ν : ι → I)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate (pooledLaw (fun j => C₂.proc (ω (ν j)))) guardQ K)
    (Δ : Nat) (absorb : lc.α Δ + lc.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (epoch₀ : lc.Epoch (σ 0) s₀) (init : K (π s₀))
    {σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k)
    {T : Type v₁} {L : Process T A} (f : T → S × Nat × ι)
    (map : ∀ x a x', L.step x a x' → (dwellLaw (fun j => C₁.proc (ν j)) σ').step (f x) a (f x'))
    {x₀ : T} {m : ι} (start : f x₀ = (s₀, σ 0, m)) :
    Viability.Kernel L (fun y => guardS (f y).1) x₀ :=
  Viability.kernel_of_stepMap (guard := fun x => guardS x.1) f map
    (Eq.subst (motive := fun x => Viability.Kernel (dwellLaw (fun j => C₁.proc (ν j)) σ')
        (fun x => guardS x.1) x) start.symm
      (dwell_kernel_of_starts starts
        (LaxSim.dwell_lax_kernel
          (fun j => (lc.toLaxSim (ν j)).widen (R' := pooledLaw (fun j => C₂.proc (ω (ν j))))
            (fun _ _ _ st => ⟨j, st⟩))
          ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ m lc.α lc.β lc.α_mono lc.β_mono lc.β_ge_id
          lc.ε lc.η (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
          (fun _ => Nat.le_refl _) cert Δ absorb margin m epoch₀ init)))

/-- **A sample-and-hold controller on a sub-grid is kept by one pooled certificate**
(`LaxCausalAbs.sampled_kernel`): with the premises of `aligned_kernel` at the whole menu
(`ν := id`), a schedule `σ'` whose every block start is one of `σ` with `σ' 0 = σ 0`, and any
reading `π'`, policy `κ'` and first intervention `i₀`, the sample-and-hold controller
`sampledFeedbackProcess C₁ σ' π' κ'` keeps `guardS` from `(σ' 0, i₀, s₀)`. A call of
`aligned_kernel` through `sampledFeedbackProcess_dwell_step`. It does not make
`laxCausal_sampledFeedback_kernel_transfer` a case: that transfer stays separate, with a premise
(`ball_closed`) that may rely on the policy. On the slice `σ' = σ`, `π' = π`, `i₀ = κ (π s₀)` this
theorem follows from that transfer, since a pooled certificate gives `ball_closed` (an argument;
that derivation is not stated in Lean here). -/
theorem LaxCausalAbs.sampled_kernel {S : Type u} {A : Type v} {I : Type w}
    {Q : Type z} {B : Type x} {J : Type y}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate (pooledLaw (fun i => C₂.proc (ω i))) guardQ K)
    (Δ : Nat) (absorb : lc.α Δ + lc.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (epoch₀ : lc.Epoch (σ 0) s₀) (init : K (π s₀))
    {σ' : Nat → Nat} (starts : ∀ j, ∃ k, σ' j = σ k) (h0 : σ' 0 = σ 0)
    {Q' : Type v₁} (π' : S → Q') (κ' : Q' → I) (i₀ : I) :
    Viability.Kernel (sampledFeedbackProcess C₁ σ' π' κ') (fun st => guardS st.2.2)
      (σ' 0, i₀, s₀) :=
  lc.aligned_kernel id cert Δ absorb margin epoch₀ init starts
    (fun st => (st.2.2, st.1, st.2.1)) (sampledFeedbackProcess_dwell_step C₁ σ' π' κ')
    (x₀ := (σ' 0, i₀, s₀)) (m := i₀) (congrArg (fun n => (s₀, n, i₀)) h0)

/-- **An open-loop schedule on a sub-grid is kept by one pooled certificate**
(`LaxCausalAbs.scheduled_kernel`): with the premises of `aligned_kernel` at the whole menu
(`ν := id`), a strict schedule `σ'` whose every block start is one of `σ` with `σ' 0 = σ 0`, and
any block schedule `sched`, `C₁.scheduledProcess σ' sched` keeps `guardS` from `(σ' 0, s₀)`. A call
of `aligned_kernel` through `scheduledProcess_dwell_step`. `laxCausal_openLoop_kernel_transfer`
stays separate: it asks a kernel of the scheduled macro, a premise specific to `sched`. -/
theorem LaxCausalAbs.scheduled_kernel {S : Type u} {A : Type v} {I : Type w}
    {Q : Type z} {B : Type x} {J : Type y}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate (pooledLaw (fun i => C₂.proc (ω i))) guardQ K)
    (Δ : Nat) (absorb : lc.α Δ + lc.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (epoch₀ : lc.Epoch (σ 0) s₀) (init : K (π s₀))
    {σ' : Nat → Nat} (strict' : Strict σ') (starts : ∀ j, ∃ k, σ' j = σ k) (h0 : σ' 0 = σ 0)
    (sched : Nat → I) :
    Viability.Kernel (C₁.scheduledProcess σ' sched) (fun ts => guardS ts.2) (σ' 0, s₀) :=
  lc.aligned_kernel id cert Δ absorb margin epoch₀ init starts
    (fun ts => (ts.2, ts.1, sched (coarsenIndex σ' ts.1))) (scheduledProcess_dwell_step strict' sched)
    (x₀ := (σ' 0, s₀)) (m := sched (coarsenIndex σ' (σ' 0)))
    (congrArg (fun n => (s₀, n, sched (coarsenIndex σ' (σ' 0)))) h0)

/-- **A lax causal abstraction restricted to a menu** (`LaxCausalAbs.restrict`): for a menu
`ν : ι → I` and an index `o : ι` taken as passive on both sides, `lc` gives a lax causal abstraction
from the fine system whose intervention `j` runs `C₁.proc (ν j)` to the macro system whose
intervention `j` runs `C₂.proc (ω (ν j))`, along `π`, the alignment `id`, `σ` and `M`. The epochs,
bounds and slacks are `lc`'s; the step, block and excursion fields are `lc`'s at `ν j`. Every theorem
stated for a lax causal abstraction then applies on the menu: the pooled macro of the restriction is
`pooledLaw (fun j => C₂.proc (ω (ν j)))` up to unfolding, so, under `sampled_kernel`'s other
premises (radius, margin, start, a schedule whose block starts are starts of `σ` with
`σ' 0 = σ 0`), `sampled_kernel` of the restriction keeps a sample-and-hold controller that chooses
only from the menu (`ModeMenuWitness.menu_on_grid_kept`). -/
def LaxCausalAbs.restrict {S : Type u} {A : Type v} {I : Type w} {Q : Type z} {B : Type x} {J : Type y}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) {ι : Type u₁} (ν : ι → I) (o : ι) :
    LaxCausalAbs (⟨fun j => C₁.proc (ν j), o⟩ : CausalSystem S A ι)
      (⟨fun j => C₂.proc (ω (ν j)), o⟩ : CausalSystem Q B ι) π id σ M where
  obs_eq := rfl
  strict := lc.strict
  Epoch := lc.Epoch
  EpochQ := lc.EpochQ
  epoch_step j := lc.epoch_step (ν j)
  epoch_proj := lc.epoch_proj
  α := lc.α
  β := lc.β
  α_mono := lc.α_mono
  β_mono := lc.β_mono
  β_ge_id := lc.β_ge_id
  ε := lc.ε
  η := lc.η
  sim_block j := lc.sim_block (ν j)
  excursion j := lc.excursion (ν j)

end Aligned

namespace SwitchedDrainWitness

/-! ### Block-aligned controllers: on the grid kept, off it the guard can be left (on this family) -/

/-- The two members as one interventional system: intervention `p` runs member `p`. -/
def Csys : CausalSystem (Nat × Nat) Unit Bool := ⟨P, false⟩

/-- The identity macro under every intervention. -/
def Cmacro : CausalSystem Nat Unit Bool := ⟨fun _ => R, false⟩

/-- The family as one lax causal abstraction; every field from `sim`. -/
def lcW : LaxCausalAbs Csys Cmacro π₀ id σ₂ M where
  obs_eq := rfl
  strict := (sim false).strict
  Epoch := (sim false).Epoch
  EpochQ := (sim false).EpochQ
  epoch_step i := (sim i).epoch_step
  epoch_proj := (sim false).epoch_proj
  α := id
  β := id
  α_mono le := le
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 0
  η := 1
  sim_block i := (sim i).sim_block
  excursion i := (sim i).excursion

/-- `K = {40}` certifies the pooled macro of the whole menu (`certificate_pooled_iff`, `kcert`). -/
theorem pooled_kcert :
    Viability.Certificate (pooledLaw (fun i : Bool => Cmacro.proc (id i))) guardQ K :=
  Viability.certificate_pooled_iff.mpr ⟨kcert.within, fun _ => kcert.closed⟩

/-- A schedule off the grid of `σ₂`: `0, 3, 5, 7, …`. -/
def σ₃ : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * k + 3

/-- A policy: switch to member `false` on reading `39`, else member `true`. -/
def κ₃ (x : Nat) : Bool := !(Nat.beq x 39)

/-- The blocks of `σ₃` are no shorter than those of `σ₂`. -/
theorem σ₃_long : ∀ k, σ₃ k + 2 ≤ σ₃ (k + 1)
  | 0 => Nat.le_succ 2
  | _ + 1 => Nat.le_refl _

/-- **Off the grid the reserve leaves the guard**: the sample-and-hold controller at `σ₃` with
policy `κ₃` goes from `(0, true, (40, 0))` through `(1, true, (39, 1))`, `(2, true, (40, 2))` and
the switch at the block start `3` to `(3, false, (39, 3))`, then to `(4, false, (38, 4))`. -/
theorem off_grid_leaves :
    Reach (sampledFeedbackProcess Csys σ₃ π₀ κ₃) (σ₃ 0, κ₃ (π₀ s₀), s₀) (4, false, (38, 4)) ∧
      ¬ guardS (38, 4) :=
  ⟨⟨[(), (), (), ()],
    .cons (m := (1, true, (39, 1))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩
      (.cons (m := (2, true, (40, 2))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩
        (.cons (m := (3, false, (39, 3))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩
          (.cons (m := (4, false, (38, 4))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩ (.nil _))))⟩,
   Nat.lt_irrefl 38⟩

/-- **The dwell law at `σ₃` does not keep the guard**: `off_grid_leaves`' course mapped through
`sampledFeedbackProcess_dwell_step`. -/
theorem dwell_off_grid_leaves :
    ¬ Viability.Kernel (dwellLaw P σ₃) (fun x => guardS x.1) (s₀, 0, true) :=
  fun kept => match off_grid_leaves with
    | ⟨⟨w, tr⟩, out⟩ =>
      out (kept ((38, 4), 4, false) ⟨w, trace_map (sampledFeedbackProcess_dwell_step Csys σ₃ π₀ κ₃) tr⟩)

/-- **Sample on the grid; holding long enough is not enough (on this family)**: every
sample-and-hold controller whose block starts are starts of `σ₂` with first sample `0`, with any
reading, policy and first member, keeps `39 ≤ x` from `(40, 0)` (`LaxCausalAbs.sampled_kernel` with
`lcW` and `pooled_kcert`); while a schedule `σ₃` whose blocks are no shorter than `σ₂`'s but whose
starts are off its grid can drain: with policy `κ₃` it does not keep the guard (`off_grid_leaves`).
Shown for this family; not every off-grid schedule is claimed to drain. -/
theorem on_grid_not_off_grid :
    (∀ (σ' : Nat → Nat), (∀ j, ∃ k, σ' j = σ₂ k) → σ' 0 = 0 →
      ∀ {Q' : Type} (π' : Nat × Nat → Q') (κ : Q' → Bool) (i₀ : Bool),
        Viability.Kernel (sampledFeedbackProcess Csys σ' π' κ) (fun st => guardS st.2.2) (σ' 0, i₀, s₀)) ∧
    (∀ k, σ₃ k + 2 ≤ σ₃ (k + 1)) ∧
    ¬ Viability.Kernel (sampledFeedbackProcess Csys σ₃ π₀ κ₃) (fun st => guardS st.2.2)
        (σ₃ 0, κ₃ (π₀ s₀), s₀) :=
  ⟨fun _ starts h0 => fun π' κ i₀ =>
     LaxCausalAbs.sampled_kernel lcW pooled_kcert 0 (Nat.le_refl 0)
       (fun q u gq hd => floor q u.1 gq hd) (s₀ := s₀) rfl rfl starts h0 π' κ i₀,
   σ₃_long,
   fun kept => off_grid_leaves.2 (kept _ off_grid_leaves.1)⟩

end SwitchedDrainWitness

namespace ModeMenuWitness

/-! ### A menu of interventions whose macros differ

Three interventions on a reserve `x` with a clock `n` (state `(x, n)`). In a block of two steps from
an even clock each mode moves the reserve by one (down for `drop` and `leak`, up for `recover`),
returns at the odd clock to a point no lower than the start (the start itself unless `x = 0`) and
then applies its own macro map `g i` on `Nat`, with a threshold at
`40`: `drop` takes `40` to `39` and holds `39`; `recover` takes `39` to `40` and holds `40`; `leak`
holds `40` and takes `39` to `38`. One lax causal abstraction `lcM` at `σ₂ k = 2 k` (reading `x`,
the drop metric, `α r = 2 r`, `β = id`, `ε = 0`, `η = 1`) carries all three; its macro depends on the
intervention. The guards are `38 ≤ x` and `39 ≤ q`. -/

open SwitchedDrainWitness (odd next σ₂ M π₀ s₀ step_drop next_even next_odd cond_twice
  odd_two_mul odd_succ_of_even stride_two)

/-- Three interventions on a reserve. -/
inductive Mode where
  | drop | recover | leak

/-- Each mode's macro step on the reserve `q`, with a threshold at `40`. -/
def g : Mode → Nat → Nat
  | .drop, q => if q < 40 then q else q - 1
  | .recover, q => if q < 40 then q + 1 else q
  | .leak, q => if q < 40 then q - 1 else q

/-- Zig direction inside a block: `true` goes down first. -/
def dir : Mode → Bool
  | .drop => true
  | .recover => false
  | .leak => true

/-- Mode `i`'s fine step: `SwitchedDrainWitness.next (dir i)`, followed at odd clocks by `g i`. -/
def nextM (i : Mode) (s : Nat × Nat) (a : Unit) : Nat × Nat :=
  (cond (odd s.2) (g i (next (dir i) s a).1) (next (dir i) s a).1, s.2 + 1)

/-- The fine system: intervention `i` runs `nextM i`. -/
def Cfine : CausalSystem (Nat × Nat) Unit Mode :=
  ⟨fun i => Viability.disturbed (nextM i) (fun _ => True), .recover⟩

/-- The macro system: intervention `i` runs `g i`. -/
def Cmac : CausalSystem Nat Unit Mode :=
  ⟨fun i => Viability.disturbed (fun q _ => g i q) (fun _ => True), .recover⟩

/-- The menu `{drop, recover}`. -/
def menu : Bool → Mode
  | false => .drop
  | true => .recover

def guardS (s : Nat × Nat) : Prop := 38 ≤ s.1
def guardQ (q : Nat) : Prop := 39 ≤ q
def K (q : Nat) : Prop := q = 39 ∨ q = 40

/-- Each mode's own certificate: `{39, 40}` for `drop`, `{40}` for `recover` and for `leak`. -/
def memberK : Mode → Nat → Prop
  | .drop => K
  | .recover => fun q => q = 40
  | .leak => fun q => q = 40

/-- A policy on the grid: `drop` on reading `40`, `leak` otherwise. -/
def κL (q : Nat) : Mode := cond (Nat.beq q 40) .drop .leak

theorem g_lo {y : Nat} (lo : y < 40) : g .drop y = y ∧ g .recover y = y + 1 ∧ g .leak y = y - 1 :=
  ⟨CoreHelpers.ite_pos' lo, CoreHelpers.ite_pos' lo, CoreHelpers.ite_pos' lo⟩

theorem g_hi {y : Nat} (hi : 40 ≤ y) : g .drop y = y - 1 ∧ g .recover y = y ∧ g .leak y = y :=
  ⟨CoreHelpers.ite_neg' (Nat.not_lt_of_ge hi), CoreHelpers.ite_neg' (Nat.not_lt_of_ge hi),
   CoreHelpers.ite_neg' (Nat.not_lt_of_ge hi)⟩

theorem step_of_eq : ∀ {a b a' b' : Nat}, a' = a → b' = b → a ≤ b ∧ b ≤ a + 2 →
    a' ≤ b' ∧ b' ≤ a' + 2
  | _, _, _, _, rfl, rfl, h => h

theorem step_id (y : Nat) : y ≤ y + 1 ∧ y + 1 ≤ y + 2 :=
  ⟨Nat.le_succ y, Nat.le_succ (y + 1)⟩

theorem step_pred (y : Nat) : y - 1 ≤ y + 1 - 1 ∧ y + 1 - 1 ≤ y - 1 + 2 :=
  ⟨Nat.pred_le y, Nat.le_succ_of_le (CoreHelpers.le_sub_add_nat y 1)⟩

theorem g_step_39 : ∀ i : Mode, g i 39 ≤ g i (39 + 1) ∧ g i (39 + 1) ≤ g i 39 + 2
  | .drop => by decide
  | .recover => by decide
  | .leak => by decide

/-- **Each macro map is monotone and gains at most two per unit.** -/
theorem g_step (i : Mode) (y : Nat) : g i y ≤ g i (y + 1) ∧ g i (y + 1) ≤ g i y + 2 :=
  match Nat.lt_or_ge y 39 with
  | .inl lo =>
    have lo₀ : y < 40 := Nat.lt_trans lo (Nat.lt_succ_self 39)
    have lo₁ : y + 1 < 40 := Nat.succ_lt_succ lo
    match i with
    | .drop => step_of_eq (g_lo lo₀).1 (g_lo lo₁).1 (step_id y)
    | .recover => step_of_eq (g_lo lo₀).2.1 (g_lo lo₁).2.1 (step_id (y + 1))
    | .leak => step_of_eq (g_lo lo₀).2.2 (g_lo lo₁).2.2 (step_pred y)
  | .inr ge =>
    match Nat.eq_or_lt_of_le ge with
    | .inl at39 =>
      Eq.subst (motive := fun y => g i y ≤ g i (y + 1) ∧ g i (y + 1) ≤ g i y + 2) at39 (g_step_39 i)
    | .inr above =>
      have hi : 40 ≤ y := above
      have hi₁ : 40 ≤ y + 1 := Nat.le_succ_of_le hi
      match i with
      | .drop => step_of_eq (g_hi hi).1 (g_hi hi₁).1 (step_pred y)
      | .recover => step_of_eq (g_hi hi).2.1 (g_hi hi₁).2.1 (step_id y)
      | .leak => step_of_eq (g_hi hi).2.2 (g_hi hi₁).2.2 (step_id y)

theorem g_shift (i : Mode) (y : Nat) : ∀ d, g i y ≤ g i (y + d) ∧ g i (y + d) ≤ g i y + 2 * d
  | 0 => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | d + 1 =>
    match g_shift i y d, g_step i (y + d) with
    | ⟨up, gain⟩, ⟨up₁, gain₁⟩ =>
      ⟨Nat.le_trans up up₁,
       Nat.le_trans gain₁ (Nat.le_trans (Nat.add_le_add_right gain 2)
         (Nat.le_of_eq (Nat.add_assoc (g i y) (2 * d) 2)))⟩

theorem g_mono (i : Mode) {a b : Nat} (le : a ≤ b) : g i a ≤ g i b :=
  match le_dest le with
  | ⟨m, same⟩ => Eq.subst (motive := fun c => g i a ≤ g i c) same.symm (g_shift i a m).1

/-- **A drop of at most `r` below `q`, read at a point no lower, is at most `2 r` after `g i`.** -/
theorem g_bound (i : Mode) {q x y r : Nat} (xy : x ≤ y) (d : q - x ≤ r) : g i q - g i y ≤ 2 * r :=
  Naturals.sub_le_of_le_add
    (Nat.le_trans (g_mono i (CoreHelpers.le_add_sub_self_nat q x))
      (Nat.le_trans (g_shift i x (q - x)).2
        (Nat.add_le_add (g_mono i xy) (Nat.mul_le_mul_left 2 d))))

theorem le_block : ∀ (p : Bool) (x : Nat), x ≤ cond p (x - 1 + 1) (x + 1 - 1)
  | true, 0 => Nat.zero_le _
  | true, _ + 1 => Nat.le_refl _
  | false, _ => Nat.le_refl _

theorem nextM_even (i : Mode) (x : Nat) {n : Nat} (even : odd n = false) :
    nextM i (x, n) () = (cond (dir i) (x - 1) (x + 1), n + 1) :=
  (congrArg (fun b => (cond b (g i (next (dir i) (x, n) ()).1) (next (dir i) (x, n) ()).1, n + 1))
    even).trans (congrArg (fun s : Nat × Nat => (s.1, n + 1)) (next_even (dir i) x even))

/-- A mode's block from an even clock ends at `g i` of `x - 1 + 1` (down first) or `x + 1 - 1`. -/
theorem nextM_block (i : Mode) (x : Nat) {n : Nat} (even : odd n = false) :
    nextM i (nextM i (x, n) ()) () = (g i (cond (dir i) (x - 1 + 1) (x + 1 - 1)), n + 1 + 1) :=
  (congrArg (fun s => nextM i s ()) (nextM_even i x even)).trans
    ((congrArg (fun b => (cond b (g i (next (dir i) (cond (dir i) (x - 1) (x + 1), n + 1) ()).1)
        (next (dir i) (cond (dir i) (x - 1) (x + 1), n + 1) ()).1, n + 1 + 1))
      (odd_succ_of_even even)).trans
      (congrArg (fun z => (g i z, n + 1 + 1))
        ((congrArg Prod.fst (next_odd (dir i) (cond (dir i) (x - 1) (x + 1))
          (odd_succ_of_even even))).trans (cond_twice (dir i) x))))

/-- **The three modes as one lax causal abstraction at stride two**; the macro depends on the mode.
A block's fine end is `g i` of a point no lower than its start (`nextM_block`, `le_block`), so a drop
`r` becomes at most `2 r` (`g_bound`); inside a block the dip is at most one (`step_drop`). -/
def lcM : LaxCausalAbs Cfine Cmac π₀ id σ₂ M where
  obs_eq := rfl
  strict := (SwitchedDrainWitness.sim false).strict
  Epoch t s := s.2 = t
  EpochQ _ _ := True
  epoch_step _ _ _ _ _ ep step := (congrArg Prod.snd (And.right step)).trans (congrArg (· + 1) ep)
  epoch_proj _ _ _ := trivial
  α r := 2 * r
  β := id
  α_mono le := Nat.mul_le_mul_left 2 le
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 0
  η := 1
  sim_block i k s q _ w _ epS _ d_le w_len tr :=
    match SwitchedDrainWitness.pair_of_length w (w_len.trans (stride_two k)) with
    | ⟨_, _, same⟩ =>
      ⟨(), g i q, ⟨trivial, rfl⟩, trivial,
        Nat.le_trans
          (Nat.le_of_eq (congrArg (fun t : Nat × Nat => g i q - t.1)
            ((SwitchedDrainWitness.trace_end tr same).symm.trans
              (nextM_block i s.1 ((congrArg odd epS).trans (odd_two_mul k))))))
          (g_bound i (le_block (dir i) s.1) d_le)⟩
  excursion i k s q r w₁ _ epS _ d_le w₁_lt tr :=
    match SwitchedDrainWitness.lt_two w₁ (Nat.lt_of_lt_of_le w₁_lt (Nat.le_of_eq (stride_two k))) with
    | .inl same =>
      Nat.le_trans
        (Nat.le_of_eq (congrArg (fun t : Nat × Nat => q - t.1)
          (SwitchedDrainWitness.trace_end tr same).symm))
        (Nat.le_trans d_le (Nat.le_add_right r 1))
    | .inr ⟨_, same⟩ =>
      Nat.le_trans
        (Nat.le_of_eq (congrArg (fun t : Nat × Nat => q - t.1)
          ((SwitchedDrainWitness.trace_end tr same).symm.trans
            (nextM_even i s.1 ((congrArg odd epS).trans (odd_two_mul k))))))
        (Nat.le_trans (step_drop (dir i) q s.1) (Nat.add_le_add_right d_le 1))

theorem K_within (q : Nat) (held : K q) : guardQ q :=
  Or.elim held (fun e => Nat.le_of_eq e.symm)
    (fun e => Nat.le_trans (Nat.le_succ 39) (Nat.le_of_eq e.symm))

theorem drop_closed {q t : Nat} (step : t = g .drop q) (held : K q) : t = 39 :=
  Or.elim held (fun e => step.trans (congrArg (g .drop) e))
    (fun e => step.trans (congrArg (g .drop) e))

theorem recover_closed {q t : Nat} (step : t = g .recover q) (held : K q) : t = 40 :=
  Or.elim held (fun e => step.trans (congrArg (g .recover) e))
    (fun e => step.trans (congrArg (g .recover) e))

/-- **`{39, 40}` certifies the menu's pooled macro**: `drop` takes `39` and `40` to `39`, `recover`
takes both to `40`. -/
theorem menu_cert : Viability.Certificate (pooledLaw (fun j => Cmac.proc (menu j))) guardQ K :=
  Viability.certificate_pooled_iff.mpr ⟨K_within,
    fun j _ _ _ step held => match j with
      | false => Or.inl (drop_closed (And.right step) held)
      | true => Or.inr (recover_closed (And.right step) held)⟩

/-- **Each mode's macro alone has a certificate containing `40`**: `{39, 40}` for `drop`, `{40}` for
`recover` and for `leak`. -/
theorem member_cert (i : Mode) :
    Viability.Certificate (Cmac.proc i) guardQ (memberK i) ∧ memberK i (π₀ s₀) :=
  match i with
  | .drop => ⟨⟨K_within, fun _ _ _ step held => Or.inl (drop_closed (And.right step) held)⟩,
      Or.inr rfl⟩
  | .recover => ⟨⟨fun q e => K_within q (Or.inr e),
      fun _ _ _ step held => (And.right step).trans (congrArg (g .recover) held)⟩, rfl⟩
  | .leak => ⟨⟨fun q e => K_within q (Or.inr e),
      fun _ _ _ step held => (And.right step).trans (congrArg (g .leak) held)⟩, rfl⟩

/-- The margin: from `39 ≤ q` and a drop of at most one, `38 ≤ x`. -/
theorem floor (q x : Nat) (gq : guardQ q) (hd : q - x ≤ 1) : 38 ≤ x :=
  Nat.le_of_succ_le_succ
    (Nat.le_trans gq (Nat.le_trans (CoreHelpers.le_sub_add_nat q x)
      (Nat.le_trans (Nat.add_le_add_right hd x) (Nat.le_of_eq (Nat.add_comm 1 x)))))

/-- **On a menu with a common certificate, every on-grid sample-and-hold controller on the menu is
kept**
(`menu_on_grid_kept`). The macros of `drop` and `recover` differ, and `{39, 40}` certifies both
(`menu_cert`: the cycle `40 →drop 39 →recover 40`; not the set `{40}` that `member_cert` uses for
`recover`). Every sample-and-hold controller choosing from `{drop, recover}`, on a schedule whose
block starts are starts of `σ₂` with first sample `0`, with any reading, policy and first choice,
keeps `38 ≤ x` from `(40, 0)`. One call of `LaxCausalAbs.sampled_kernel` on
`lcM.restrict menu false`: the menu enters through `LaxCausalAbs.restrict`. -/
theorem menu_on_grid_kept :
    ∀ (σ' : Nat → Nat), (∀ j, ∃ k, σ' j = σ₂ k) → σ' 0 = 0 →
      ∀ {Q' : Type} (π' : Nat × Nat → Q') (κ : Q' → Bool) (j₀ : Bool),
        Viability.Kernel
          (sampledFeedbackProcess (⟨fun j => Cfine.proc (menu j), false⟩ :
            CausalSystem (Nat × Nat) Unit Bool) σ' π' κ)
          (fun st => guardS st.2.2) (σ' 0, j₀, s₀) :=
  fun _ starts h0 => fun π' κ j₀ =>
    (lcM.restrict menu false).sampled_kernel menu_cert 0 (Nat.le_refl 0)
      (fun q u gq hd => floor q u.1 gq hd) (s₀ := s₀) rfl (Or.inr rfl) starts h0 π' κ j₀

/-- **Each intervention alone is certified; the whole set has no pooled certificate, and an on-grid
controller over it leaves the guard** (`members_not_menu`). Each mode held for ever keeps `38 ≤ x`
from `(40, 0)` by its own macro certificate (`member_cert`; one call of `lax_kernel_of_certificate`
each). No certificate inside `39 ≤ q` of the pooled macro of all three modes contains `40`
(`40 →drop 39 →leak 38`). The sample-and-hold controller on the grid `σ₂` itself, reading `π₀` and
starting from `κL (π₀ s₀) = drop`, goes `40, 39, 39, 38, 38, 37` over clocks `0` to `5` (it updates
at clocks `2` and `4`, both times to `leak`) and leaves the guard. So, on this instance,
certificates of each intervention's macro give neither the premise of `aligned_kernel` nor its conclusion. The failure
is in the macro closed loop, `40 →drop 39 →leak 38` under `κL`, which the fine loop follows; it does
not come from the stride or the slack (argued: the macro loop alone leaves `39 ≤ q`), and its near
relatives are `CrossingContexts.pooled_crosses` and `SwitchedDrainWitness.pooled_leaves`. With a
macro the same under every intervention (`SwitchedDrainWitness.lcW`), a member's macro certificate
is a pooled one (argued, not stated in Lean). No converse of `aligned_kernel` is proved here. -/
theorem members_not_menu :
    (∀ i, Viability.Kernel (Cfine.proc i) guardS s₀) ∧
    ¬ (∃ K' : Nat → Prop,
        Viability.Certificate (pooledLaw (fun i => Cmac.proc (id i))) guardQ K' ∧ K' (π₀ s₀)) ∧
    ¬ Viability.Kernel (sampledFeedbackProcess Cfine σ₂ π₀ κL) (fun st => guardS st.2.2)
        (σ₂ 0, κL (π₀ s₀), s₀) :=
  ⟨fun i => lax_kernel_of_certificate (lcM.toLaxSim i) (member_cert i).1 0 (Nat.le_refl 0)
      (fun q u gq hd => floor q u.1 gq hd) (s₀ := s₀) rfl (member_cert i).2,
   fun ⟨_, cert, at40⟩ =>
     Nat.lt_irrefl 38 (cert.within 38 (cert.closed 39 () 38 ⟨Mode.leak, trivial, rfl⟩
       (cert.closed 40 () 39 ⟨Mode.drop, trivial, rfl⟩ at40))),
   fun kept => Nat.lt_irrefl 37 (kept (5, Mode.leak, (37, 5))
     ⟨[(), (), (), (), ()],
      .cons (m := (1, Mode.drop, (39, 1))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩
        (.cons (m := (2, Mode.leak, (39, 2))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩
          (.cons (m := (3, Mode.leak, (38, 3))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩
            (.cons (m := (4, Mode.leak, (38, 4))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩
              (.cons (m := (5, Mode.leak, (37, 5))) ⟨⟨trivial, rfl⟩, rfl, rfl⟩ (.nil _)))))⟩)⟩

end ModeMenuWitness

end Becoming
