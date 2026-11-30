import Becoming.MultiScaleViability
import Becoming.ContextArrivalTraces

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
  (`LaxSim.dwell_lax_kernel`): the dwell law `dwellLaw P σ` carries a clock and the active member,
  which may change only on arriving at a block start `σ k`. A dwell trace with no block start
  strictly inside is one member's trace (`dwell_held_trace`; `no_start_inside` under `Strict σ`),
  so the members' lax simulations with common epochs and common bounds give one of the dwell law
  (`LaxSim.dwellSim`), and one macro certificate keeps the guard under every choice of members at
  the block starts. A step of the dwell law is always the current member's; with a coarser `σ` the
  member is held through each block.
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
  `LaxSim.dwell_lax_kernel`), while pooled the reserve can drain. The law with the member
  held for ever is `retainedLaw P` (`ContextArrivalTraces`); this module names it and does not use
  it. At unit stride with epochs specific to each member, the weaker predicate
  `Certifies` holds together with `FamilyNeeded` (`orbit_weak_needed`), and those epochs are not
  common (`orbit_not_common`): this is why `CommonEpochs` is in `UniformlyCertifies`.

Read together: one certificate with common absorbing bounds and a common margin is kept by
switching at block starts (`dwell_lax_kernel`); at unit stride, uniform certification with common
epochs is kept by the pooled law too (`unit_stride_not_needed`); switching inside a block can lose
it (`SwitchedDrainWitness.needed`). Not covered: a coupled family at stride at least two; a minimum
time between switches that is not aligned with a schedule of block starts (a prescribed coarser
schedule is again a `dwellLaw`, but no theorem here moves a simulation or certificate to it).
Applying either law to a system is a recognition: that the member is fixed within a block, or that
epochs are common, is checked of the system, not proved here.

30 November 2026. Every declaration has an empty axiom report.
-/

namespace Becoming

open Generative

universe u v w z x

/-! ## Certificates of the pooled law -/

namespace Viability

/-- **A certificate of the pooled law is a set inside the guard that every member keeps.** -/
theorem certificate_pooled_iff {ι : Type x} {S : Type u} {A : Type v} {P : ι → Process S A}
    {guard C : S → Prop} :
    Certificate (pooledLaw P) guard C ↔ (∀ s, C s → guard s) ∧ ∀ p, Invariant (P p) C :=
  ⟨fun cert => ⟨cert.within, fun p s a t step held => cert.closed s a t ⟨p, step⟩ held⟩,
   fun ⟨within, closed⟩ => ⟨within, fun s a t ⟨p, step⟩ held => closed p s a t step held⟩⟩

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

/-- **The members' lax simulations give one of the dwell law** (`LaxSim.dwellSim`): with common
epochs, common bounds `α`, `β`, `ε`, `η` on the members' moduli and a member `m₀` to read the macro
epoch from, the dwell law, read through the fine state, simulates `R` at `σ`: a block of the dwell
law is a block of the member active at its start (`dwell_held_trace`, `no_start_inside`), so the
block and excursion bounds are that member's, within the common bounds; the clock, the common
bounds and the representative macro epoch of `m₀` are supplied by the construction. -/
def LaxSim.dwellSim (sim : ∀ p, LaxSim (P p) R π σ M) (common : LaxSim.CommonEpochs sim) (m₀ : ι)
    (α β : Nat → Nat) (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂)
    (β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂) (β_ge_id : ∀ r, r ≤ β r) (ε η : Nat)
    (hα : ∀ p r, (sim p).α r ≤ α r) (hβ : ∀ p r, (sim p).β r ≤ β r)
    (hε : ∀ p, (sim p).ε ≤ ε) (hη : ∀ p, (sim p).η ≤ η) :
    LaxSim (dwellLaw P σ) R (fun x => π x.1) σ M where
  strict := (sim m₀).strict
  Epoch t x := x.2.1 = t ∧ (sim x.2.2).Epoch t x.1
  EpochQ k q := (sim m₀).EpochQ k q
  epoch_step t x a x' ep st :=
    ⟨st.1.trans (congrArg (· + 1) ep.1),
     common.1 x.2.2 x'.2.2 (t + 1) x'.1 ((sim x.2.2).epoch_step t x.1 a x'.1 ep.2 st.2.1)⟩
  epoch_proj k x ep := common.2 x.2.2 m₀ k _ ((sim x.2.2).epoch_proj k x.1 ep.2)
  α := α
  β := β
  α_mono := α_mono
  β_mono := β_mono
  β_ge_id := β_ge_id
  ε := ε
  η := η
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
    Nat.le_trans
      ((sim x.2.2).excursion k x.1 q r w₁ u.1 ep.2 (common.2 m₀ x.2.2 k q epQ) d hlt held)
      (Nat.add_le_add (hβ x.2.2 r) (hη x.2.2))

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

/-- **The stride is needed**: no family of unit-stride lax simulations of these members with
common epochs satisfies `Certifies`, whatever its macro process, reading and metric. -/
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

end SwitchedDrainWitness

end Becoming
