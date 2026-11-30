import Becoming.LaxCoarsening
import Becoming.FamilyLaxViability

/-!
# The reading tube for path closings and restart closure for lax closings at every strict schedule

Fix a fine process `P`, a start `s₀`, a guard `G`, a reading `π`, a slack distance `M` and a macro
step `stepQ : Q → Q`. The class `IterCertifies P π M stepQ n G s₀ Δ` holds the path closings
(`PathLaxSim.CertifiesAt`) at block stride `σ k = (n + 1) k` onto `stepQ` iterated `n + 1` times
(`detProcess`), whose path inside a block is the iterates of `stepQ` (`sim.mid q i =
iterMap stepQ i q` for `i ≤ n`). The epochs, gains and certificate are free. `IterCertifies` fixes
`Δ`, and `iterCertifies_iff_tube` asks whether such a radius exists.

* **The characterization** (`iterCertifies_iff_tube`): a closing in this class at some radius
  exists exactly when, at some `D`, every fine course from `s₀` stays, time for time, within `D` in
  reading of the orbit `iterMap stepQ t (π s₀)` (`ReadingTube`), and every fine state whose
  reading is within `D` of a point of that orbit meets `G` (`OrbitMargin`). Neither condition
  mentions `n`, so closability in the class does not depend on the stride
  (`iterCertifies_stride_iff`). This follows because the in-block path is pinned to the iterates of
  the held step and the epochs and gains are free. The converse is built with constant gains
  (`tubeSim`: `α _ := D`, `β _ := D`, `ε = η = 0`), which make absorption vacuous there
  (`D + 0 ≤ D`), so this closing notion measures no contraction. Its fine epochs are the time-exact
  reach from `s₀`.
* **The tube law** (`PathLaxSim.certifiesAt_tube`): a path closing at stride `n + 1` at `Δ`, with
  `σ k = (n + 1) k`, whose macro steps deterministically along the orbit of `stepQ` by its
  `n + 1`-th iterate (`det`, `live`) and whose path at the orbit's block starts is that orbit
  (`hmid`), each premise asked only on the orbit from `π s₀`, gives the tube and the margin at its
  path margin radius `β Δ + η`. Its route is `PathLaxSim.tiedSet`, the time-exact refinement of
  `PathLaxSim.blockSet` along a deterministic orbit (that relation is said here, not proved as an
  equality): it holds at the start (`tiedSet_start`), every fine step keeps it under absorption
  at `Δ` (`tiedSet_step`, on the pattern of `PathLaxSim.blockSet_invariant`), and each of its states
  lies within `β Δ + η` of the orbit at its own time (`tiedSet_tube`).
  `PathLaxSim.certifiesAt_every_stride` gives the transferred closing at block-start radius
  `D = β Δ + η`, with guard margin at `D + 0`. For `LaxSim.toPath`, `β_ge_id` gives `Δ ≤ D`.
  For a general `PathLaxSim`, comparing `D` with `Δ` requires a separate argument.
  `SwitchedDrainWitness.swap_unit_path` gives a unit path closing at radius one and excludes
  radius zero on that witness.
* **A concrete member** is the unit-stride path closing at radius `1` in
  `SwitchedDrainWitness.swap_unit_path`. More generally, every coarsening `LaxSim.coarsen stepQ det n`
  has `σ k = (n + 1) k`,
  the macro `detProcess (iterMap stepQ (n + 1))` and `mid q i := iterMap stepQ i q`, so a closing of
  it meets `IterCertifies`' mid clause by `rfl` (said here, not stated as a theorem).
* **The restart law** (`LaxSim.unit_step`, one call of `LaxSim.unit_chain` at a one-letter trace):
  for a lax simulation at unit stride whose macro is the deterministic step `stepQ`, a fine step
  from `s` within `r` of a macro state `q` (both in their epochs at `t`) ends within `α r + ε` of
  `stepQ q`. Through `epoch_proj` (`q := π s`, `r := 0`) the macro must restart from every fine
  reading the course passes through: the one-step restart defect `M.d (π s') (stepQ (π s))` is at
  most `α 0 + ε` (`LaxSim.unit_restart_defect`), and at most `Δ` along the reach of a unit-stride
  closing at `Δ` (`LaxSim.UnitCertifiesAt.restart_defect`, the one-letter case of the restart
  tube below). The restart law's route uses
  `epoch_proj`, which a path simulation lacks. On the witness a path closing is not bound by it:
  `SwitchedDrainWitness.swap_unit_path` gives a unit-stride path closing at `1`, while the course
  from `(40, 0)` passes the step `(39, 1) → (40, 2)`, whose restart defect is `2`.
* **The witness** (`SwitchedDrainWitness`, member `true`). The held fine step `swapQ` exchanges
  `39` and `42`. Every step of `R` agrees with two iterates of `swapQ` (`R_square`). At stride two
  `sim true` certifies (`stride_needed_for_swap_step`). No unit-stride lax simulation onto any process
  stepping by `swapQ` closes, in the sense of `LaxSim.UnitCertifiesAt`, at any radius and with any
  epochs and gains
  (`swap_unit_never_closes`: restarting from the reading `39` at time `1` sends the macro to `42`,
  two above the next reading `40`). So for the held fine step `swapQ` a coarser stride is needed
  in the lax class. Beside it, with the identity as the fine step (another square root of the
  identity update), the unit stride closes (`narrow_unit_certifies`, the third conjunct of
  `stride_needed_for_swap_step`): with the coarse macro `R` held, the stride is not needed on this
  witness. In the path class `swapQ` closes at unit stride at block-start radius `1`, and no unit
  path closing onto `swapQ` has radius `0` (`swap_unit_path`). The swap witness separates the
  restart route from orbit tracking: the path class, which has no `epoch_proj`, closes there.
* **The restart tube** (`LaxSim.restart_tube`): a unit-stride lax simulation onto the
  deterministic step `stepQ`, with the start in its epoch and absorbing `Δ`, keeps the reading
  tube at radius `Δ` from every state reached from `s₀`, over courses of every length. So every
  restart defect `M.d (π s') (iterMap stepQ v.length (π s))` along the reach is a radius about
  `π s₀` on which a closing's guard must hold (`LaxSim.UnitCertifiesAt.restart_margin`);
  `swap_unit_never_closes` and `root_unit_never_closes` are each one call of it, and
  `root_relational_never_closes` goes through `LaxSim.restart_relational`. For a relational unit macro, `LaxSim.restart_relational`
  (through `LaxSim.advance_blocks`) gives from every reached `s` a macro trace of length
  `v.length` from `π s` ending at a macro state `q` with `M.d (π s') q ≤ Δ`.
* **Lax closings at a strict schedule** (`laxCertifies_iff_blockRestartClosed`). A closing exists
  exactly when monotone gains `α`, `β` with `r ≤ β r`, slacks `ε`, `η` and a radius `Δ` give a
  restart-closed family, absorption `α Δ + ε ≤ Δ`, and a reach margin at `β Δ + η`. The fine epochs
  can be the time-exact reach and the macro certificate can be reach from the initial reading.
  The greatest fixed point of `BlockRestartOp` gives the canonical macro epochs
  (`blockRestartClosed_gfp_iff`). At unit stride, `unitCertifiesAt_iff_restartGfp` fixes the radius
  and uses one absorbing gain. `BranchWitness.choice_needed` gives a radius-zero closing for which
  the all-traces restart bound and reach margin are incompatible at every absorbing radius.
* **Deterministic and unit cases**. For `detProcess stepQ`, at fixed gains and slacks, a
  restart-closed family exists exactly when the full-block and excursion bounds hold along restarted
  orbits (`blockCross_iff_blockRestartClosed`). Combining this with absorption and the orbit margin
  gives `laxCertifies_iff_blockCross`.
  At unit stride the excursion covers the empty trace, leaving the one-step cross-restart bound,
  absorption and the orbit margin at `Δ` (`unitCertifiesAt_iff_crossRestart`). For a partial macro
  whose steps agree with `stepQ`, liveness of the fine reach suffices to extend a unit closing's
  margin to the whole orbit (`LaxSim.UnitCertifiesAt.orbitMargin`).
* **With the macro free the question is trivial for floors** (`LaxSim.floorSim`,
  `LaxSim.floor_unitCertifies`): under the drop distance, a floor `g` of a reading in `Nat` that
  the fine process keeps is a unit-stride closing at radius `0` onto the constant step `g`, for
  every guard holding wherever the reading is at least `g`.
* **The phase witness** (`PhaseWitness`): a reserve with a hidden phase whose course from `(40, 0)`
  is the cycle `(40, 0) → (39, 1) → (41, 2) → (40, 3)`; the reading `40` recurs at phases `0` and
  `3` with two-step outcomes `41` and `39`. The held coarse macro is `stepR`, by definition `rootQ`
  iterated twice. Stride two closes onto `detProcess stepR` (`grid_certifies`, radius `0`, block
  interior measured against the block-start value with `η = 1`); no unit step `stepQ` with
  `iterMap stepQ 2 40 = stepR 40` (agreement at the start's reading only) gives a unit-stride lax
  closing onto any process stepping by it, at any radius and with any epochs, gains and certificate
  (`root_unit_never_closes`); the same holds for every relational unit macro whose two-step traces
  from `40` all end at `41` (`root_relational_never_closes`); and the constant floor step `39`
  closes at unit stride (`stride_needed_for_macro`). So the neededness is relative to the held
  coarse macro value at the start, not to the process. On this witness the failure does not
  separate the restart route from orbit tracking: for every such `stepQ`, no stride of the path
  class pinned to its iterates closes (`root_iter_never_closes`), so by `iterCertifies_iff_tube`
  its orbit from `π s₀` has no reading tube with orbit margin at any radius.

The stride-two instance `PhaseWitness.grid_restart` reconstructs a closing from the restarted
orbits of the grid simulation with boundary radius zero and orbit margin one.

All declarations have empty axiom reports.
-/

namespace Becoming

open Generative

universe u v w z

/-! ## Iterates and blocks -/

/-- **Iterating `m` and then `n` times is iterating `m + n` times** (`iterMap_add`): by induction on
`n`, with `Viability.iterMap_succ_apply` twice. -/
theorem iterMap_add {X : Type u} (g : X → X) (m : Nat) :
    ∀ (n : Nat) (x : X), Viability.iterMap g (m + n) x = Viability.iterMap g n (Viability.iterMap g m x)
  | 0, _ => rfl
  | n + 1, x =>
    (Viability.iterMap_succ_apply g (m + n) x).trans
      ((congrArg g (iterMap_add g m n x)).trans (Viability.iterMap_succ_apply g n _).symm)

/-- The `n + 1`-th iterate from the orbit point at `(n + 1) k` is the orbit point at
`(n + 1) (k + 1)`. -/
private theorem iterMap_block {X : Type u} (g : X → X) (n k : Nat) (x : X) :
    Viability.iterMap g (n + 1) (Viability.iterMap g ((n + 1) * k) x) =
      Viability.iterMap g ((n + 1) * (k + 1)) x :=
  (iterMap_add g ((n + 1) * k) (n + 1) x).symm.trans
    (congrArg (fun j => Viability.iterMap g j x) (Nat.mul_succ (n + 1) k).symm)

/-- **Every time is a block start plus an offset inside the block** (`block_decompose`): for every
`t` there are `k` and `i ≤ n` with `t = (n + 1) k + i`. By induction on `t`, without division. -/
theorem block_decompose (n : Nat) : ∀ t : Nat, ∃ k i, i ≤ n ∧ t = (n + 1) * k + i
  | 0 => ⟨0, 0, Nat.zero_le n, rfl⟩
  | t + 1 =>
    match block_decompose n t with
    | ⟨k, i, hi, e⟩ =>
      match Nat.decLe (i + 1) n with
      | isTrue inside => ⟨k, i + 1, inside, congrArg (· + 1) e⟩
      | isFalse ends =>
        have hn : i = n := Nat.le_antisymm hi (Nat.le_of_lt_succ (Nat.gt_of_not_le ends))
        ⟨k + 1, 0, Nat.zero_le n,
          (congrArg (· + 1) (e.trans (congrArg ((n + 1) * k + ·) hn))).trans
            (Nat.mul_succ (n + 1) k).symm⟩

/-- A block of a stride `σ k = (n + 1) k` has length `n + 1`. -/
private theorem stride_block {σ : Nat → Nat} {n : Nat} (hσ : ∀ k, σ k = (n + 1) * k) (k : Nat) :
    σ (k + 1) - σ k = n + 1 :=
  (congrArg (· - σ k) (hσ (k + 1))).trans
    ((congrArg ((n + 1) * (k + 1) - ·) (hσ k)).trans (coarsen_block_length n k))

section Tube

variable {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
  {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}

/-! ## The two stride-free conditions and the class -/

/-- **The reading tube** (`ReadingTube`): every fine course from `s₀` stays, time for time, within
`D` in reading of the macro orbit: a trace `w` from `s₀` to `s` has `π s` within `D` of
`iterMap stepQ w.length (π s₀)`. -/
def ReadingTube (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (s₀ : S) (D : Nat) : Prop :=
  ∀ (w : List A) (s : S), Trace P s₀ w s → M.d (π s) (Viability.iterMap stepQ w.length (π s₀)) ≤ D

/-- **The orbit margin** (`OrbitMargin`): every fine state whose reading is within `D` of a point
`iterMap stepQ t (π s₀)` of the macro orbit meets `G`. It asks this of every fine state, reached
or not. -/
def OrbitMargin (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (G : S → Prop) (s₀ : S) (D : Nat) : Prop :=
  ∀ (t : Nat) (u : S), M.d (π u) (Viability.iterMap stepQ t (π s₀)) ≤ D → G u

/-- **The class at stride `n + 1`** (`IterCertifies`): a path simulation at block stride
`σ k = (n + 1) k` onto `stepQ` iterated `n + 1` times, whose path inside a block is the iterates of
`stepQ` (`sim.mid q i = iterMap stepQ i q` for `i ≤ n`), closing at `Δ`
(`PathLaxSim.CertifiesAt`). Its epochs, gains and certificate are free. `n = 0` is the unit
stride. -/
def IterCertifies (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (n : Nat)
    (G : S → Prop) (s₀ : S) (Δ : Nat) : Prop :=
  ∃ sim : PathLaxSim P (detProcess (Viability.iterMap stepQ (n + 1))) π (fun k => (n + 1) * k) M,
    (∀ q i, i ≤ n → sim.mid q i = Viability.iterMap stepQ i q) ∧ sim.CertifiesAt G s₀ Δ

/-! ## The time-tied block set -/

/-- **The time-tied block set** (`PathLaxSim.tiedSet`): `s` at time `t` when `t = (n + 1) k + i`
with `i ≤ n`, and `s` is reached by a trace of length `i` from a block start `u` in the fine epoch
at `σ k`, within `Δ` of the orbit point `iterMap stepQ ((n + 1) k) (π s₀)`, which is in the macro
epoch at `k`. It is the time-exact refinement of `PathLaxSim.blockSet` along a deterministic orbit;
that relation is said here, not proved as an equality. -/
def PathLaxSim.tiedSet (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat) (s₀ : S) (Δ : Nat) :
    Nat → S → Prop :=
  fun t s => ∃ (k i : Nat) (u : S) (w : List A), i ≤ n ∧ t = (n + 1) * k + i ∧
    sim.Epoch (σ k) u ∧ sim.EpochQ k (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) ∧
    M.d (π u) (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) ≤ Δ ∧ w.length = i ∧ Trace P u w s

/-- **The start is in the time-tied set at time `0`** (`PathLaxSim.tiedSet_start`): from the start
in the fine epoch at `σ 0` and its reading in the macro epoch at `0`, with the empty trace. -/
theorem PathLaxSim.tiedSet_start (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat) {s₀ : S}
    (Δ : Nat) (epoch₀ : sim.Epoch (σ 0) s₀) (epochQ₀ : sim.EpochQ 0 (π s₀)) :
    sim.tiedSet stepQ n s₀ Δ 0 s₀ :=
  ⟨0, 0, s₀, [], Nat.zero_le n, rfl, epoch₀, epochQ₀,
    Nat.le_trans (Nat.le_of_eq (M.refl (π s₀))) (Nat.zero_le Δ), rfl, .nil s₀⟩

/-- **Every fine step keeps the time-tied set, one time later** (`PathLaxSim.tiedSet_step`), under
`σ k = (n + 1) k`, a macro deterministic on the orbit from `π s₀` (`det`, asked only at the orbit's
block starts) and absorption `α Δ + ε ≤ Δ`. Inside a block the trace grows by one letter; at the
block's end `sim_block` gives a macro step, which `det` sends to the next orbit point `q'`, with
`M.d (π s') q' ≤ α Δ + ε ≤ Δ`. The fine state `s'` is in its epoch at the new block start
`σ (k + 1)`. The proof follows `PathLaxSim.blockSet_invariant`. -/
theorem PathLaxSim.tiedSet_step (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat)
    (hσ : ∀ k, σ k = (n + 1) * k) {s₀ : S}
    (det : ∀ k b q', R.step (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) b q' →
      q' = Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀))
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) :
    ∀ {t s a s'}, sim.tiedSet stepQ n s₀ Δ t s → P.step s a s' → sim.tiedSet stepQ n s₀ Δ (t + 1) s' :=
  fun {_t s a s'} held step =>
    match held with
    | ⟨k, i, u, w, hi, ht, ep, epQ, hd, hw, tr⟩ =>
      have tr' : Trace P u (w ++ [a]) s' := trace_append_iff.mpr ⟨s, tr, .cons step (.nil s')⟩
      have len : (w ++ [a]).length = i + 1 :=
        (ListTests.length_append w [a]).trans (congrArg (· + 1) hw)
      match Nat.decLe (i + 1) n with
      | isTrue inside => ⟨k, i + 1, u, w ++ [a], inside, congrArg (· + 1) ht, ep, epQ, hd, len, tr'⟩
      | isFalse ends =>
        have hn : i + 1 = n + 1 :=
          congrArg (· + 1) (Nat.le_antisymm hi (Nat.le_of_lt_succ (Nat.gt_of_not_le ends)))
        have full : (w ++ [a]).length = σ (k + 1) - σ k :=
          len.trans (hn.trans (stride_block hσ k).symm)
        have ep' : sim.Epoch (σ (k + 1)) s' :=
          Eq.subst (motive := fun j => sim.Epoch j s')
            ((congrArg (σ k + ·) full).trans (Naturals.add_sub_of_le (Nat.le_of_lt (sim.strict k))))
            (Viability.epochTrace (E := sim.Epoch)
              (fun e st => sim.epoch_step _ _ _ _ e st) ep tr')
        match sim.sim_block k u _ Δ (w ++ [a]) s' ep epQ hd full tr' with
        | ⟨b, q', st, epQ', hd'⟩ =>
          have e : q' = Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀) := det k b q' st
          ⟨k + 1, 0, s', [], Nat.zero_le n,
            (congrArg (· + 1) ht).trans
              ((congrArg ((n + 1) * k + ·) hn).trans (Nat.mul_succ (n + 1) k).symm),
            ep', Eq.subst (motive := sim.EpochQ (k + 1)) e epQ',
            Eq.subst (motive := fun x => M.d (π s') x ≤ Δ) e (Nat.le_trans hd' absorb),
            rfl, .nil s'⟩

/-- **Each state of the time-tied set lies within `β Δ + η` of the orbit at its own time**
(`PathLaxSim.tiedSet_tube`), under `σ k = (n + 1) k` and a path equal to the orbit at the orbit's
block starts (`hmid`): the excursion field at the trace of length `i ≤ n < n + 1`, read through
`hmid`. -/
theorem PathLaxSim.tiedSet_tube (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat)
    (hσ : ∀ k, σ k = (n + 1) * k) {s₀ : S}
    (hmid : ∀ k i, i ≤ n → sim.mid (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) i =
      Viability.iterMap stepQ ((n + 1) * k + i) (π s₀))
    (Δ : Nat) : ∀ {t s}, sim.tiedSet stepQ n s₀ Δ t s →
      M.d (π s) (Viability.iterMap stepQ t (π s₀)) ≤ sim.β Δ + sim.η :=
  fun {_t s} held =>
    match held with
    | ⟨k, i, u, w, hi, ht, ep, epQ, hd, hw, tr⟩ =>
      Eq.subst (motive := fun x => M.d (π s) x ≤ sim.β Δ + sim.η)
        ((congrArg (sim.mid (Viability.iterMap stepQ ((n + 1) * k) (π s₀))) hw).trans
          ((hmid k i hi).trans
            (congrArg (fun j => Viability.iterMap stepQ j (π s₀)) ht.symm)))
        (sim.excursion k u _ Δ w s ep epQ hd
          (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_eq hw) hi))
            (Nat.le_of_eq (stride_block hσ k).symm))
          tr)

/-! ## The tube law and its converse -/

/-- **The tube law** (`PathLaxSim.certifiesAt_tube`): a path closing at `Δ` at block stride
`σ k = (n + 1) k`, whose macro steps deterministically along the orbit of `stepQ` by its
`n + 1`-th iterate (`det`; `live`: that step is a step of `R`) and whose path at the orbit's block
starts is the orbit (`hmid`), each premise asked only on the orbit from `π s₀`, gives the reading
tube and the orbit margin at its path margin radius `β Δ + η`. The tube is `tiedSet_tube` along the
time-tied set (`tiedSet_start`, `tiedSet_step`); the margin is the closing's margin at the orbit's
block starts, which `live` and the certificate keep in `K`, with every time split into a block
start and an offset (`block_decompose`). Apart from the radius `β Δ + η`, the conclusion does not
mention the closing's epochs, its gains or its certificate. -/
theorem PathLaxSim.certifiesAt_tube (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat)
    (hσ : ∀ k, σ k = (n + 1) * k) {s₀ : S}
    (det : ∀ k b q', R.step (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) b q' →
      q' = Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀))
    (live : ∀ k, ∃ b, R.step (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) b
      (Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀)))
    (hmid : ∀ k i, i ≤ n → sim.mid (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) i =
      Viability.iterMap stepQ ((n + 1) * k + i) (π s₀))
    {G : S → Prop} {Δ : Nat} (h : sim.CertifiesAt G s₀ Δ) :
    ReadingTube P π M stepQ s₀ (sim.β Δ + sim.η) ∧ OrbitMargin π M stepQ G s₀ (sim.β Δ + sim.η) :=
  match h with
  | ⟨_, K, cert, init, absorb, margin, epoch₀, epochQ₀⟩ =>
    have orbitK : ∀ k, K (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) := fun k =>
      Nat.rec (motive := fun k => K (Viability.iterMap stepQ ((n + 1) * k) (π s₀))) init
        (fun k ih => match live k with | ⟨b, st⟩ => cert.closed _ b _ st ih) k
    ⟨fun w s tr =>
      Eq.subst (motive := fun j => M.d (π s) (Viability.iterMap stepQ j (π s₀)) ≤ sim.β Δ + sim.η)
        (Nat.zero_add w.length)
        (sim.tiedSet_tube stepQ n hσ hmid Δ
          (Viability.epochTrace (E := sim.tiedSet stepQ n s₀ Δ)
            (fun hE st => sim.tiedSet_step stepQ n hσ det Δ absorb hE st)
            (sim.tiedSet_start stepQ n Δ epoch₀ epochQ₀) tr)),
     fun t u hd =>
      match block_decompose n t with
      | ⟨k, i, hi, ht⟩ =>
        margin (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) i u (cert.within _ (orbitK k))
          ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hi) (Nat.le_of_eq (stride_block hσ 0).symm)⟩
          (Eq.subst (motive := fun x => M.d (π u) x ≤ sim.β Δ + sim.η)
            ((congrArg (fun j => Viability.iterMap stepQ j (π s₀)) ht).trans (hmid k i hi).symm)
            hd)⟩

/-- **From a reading tube, a path simulation at every stride `n + 1`** (`tubeSim`): fine epochs the
time-exact reach from `s₀` (`Epoch t s`: a trace of length `t` from `s₀` to `s`), the macro epoch
at block `k` the orbit point `iterMap stepQ ((n + 1) k) (π s₀)`, gains constant at `D`
(`α _ := D`, `β _ := D`, `ε = η = 0`), and the path the iterates of `stepQ`. Its block and
excursion fields are the tube at the concatenated trace, read through `iterMap_add`. -/
def tubeSim (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (s₀ : S) (D : Nat)
    (tube : ReadingTube P π M stepQ s₀ D) (n : Nat) :
    PathLaxSim P (detProcess (Viability.iterMap stepQ (n + 1))) π (fun k => (n + 1) * k) M where
  strict k := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right ((n + 1) * k) n))
    (Nat.le_of_eq (Nat.mul_succ (n + 1) k).symm)
  Epoch t s := ∃ w : List A, w.length = t ∧ Trace P s₀ w s
  EpochQ k q := q = Viability.iterMap stepQ ((n + 1) * k) (π s₀)
  epoch_step _ s a s' ep step :=
    match ep with
    | ⟨w, hw, tr⟩ =>
      ⟨w ++ [a], (ListTests.length_append w [a]).trans (congrArg (· + 1) hw),
        trace_append_iff.mpr ⟨s, tr, .cons step (.nil s')⟩⟩
  α _ := D
  β _ := D
  α_mono _ := Nat.le_refl D
  β_mono _ := Nat.le_refl D
  ε := 0
  η := 0
  mid q i := Viability.iterMap stepQ i q
  sim_block k s q _ w s' ep epQ _ hlen tr :=
    match ep with
    | ⟨w₀, hw₀, tr₀⟩ =>
      have len : (w₀ ++ w).length = (n + 1) * (k + 1) :=
        (ListTests.length_append w₀ w).trans
          ((congrArg (· + w.length) hw₀).trans
            ((congrArg ((n + 1) * k + ·) (hlen.trans (coarsen_block_length n k))).trans
              (Nat.mul_succ (n + 1) k).symm))
      have epQ' : Viability.iterMap stepQ (n + 1) q =
          Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀) :=
        (congrArg (Viability.iterMap stepQ (n + 1)) epQ).trans (iterMap_block stepQ n k (π s₀))
      ⟨(), Viability.iterMap stepQ (n + 1) q, rfl, epQ',
        Eq.subst (motive := fun x => M.d (π s') x ≤ D)
          ((congrArg (fun j => Viability.iterMap stepQ j (π s₀)) len).trans epQ'.symm)
          (tube (w₀ ++ w) s' (trace_append_iff.mpr ⟨s, tr₀, tr⟩))⟩
  excursion _ s _ _ w₁ u ep epQ _ _ tr :=
    match ep with
    | ⟨w₀, hw₀, tr₀⟩ =>
      Eq.subst (motive := fun x => M.d (π u) x ≤ D)
        ((congrArg (fun j => Viability.iterMap stepQ j (π s₀)) (ListTests.length_append w₀ w₁)).trans
          ((iterMap_add stepQ w₀.length w₁.length (π s₀)).trans
            (congrArg (Viability.iterMap stepQ w₁.length)
              ((congrArg (fun j => Viability.iterMap stepQ j (π s₀)) hw₀).trans epQ.symm))))
        (tube (w₀ ++ w₁) u (trace_append_iff.mpr ⟨s, tr₀, tr⟩))

/-- **The tube and the margin at `D` give a closing of `tubeSim` at `D`** (`tubeSim_certifiesAt`),
at every stride: the certificate is the set of orbit block starts (guard and set alike), closed
under the `n + 1`-th iterate (`iterMap_add`) and holding `π s₀`; absorption is `D + 0 ≤ D`; the
path margin at `iterMap stepQ i q` for an orbit block start `q` is `OrbitMargin` at
`(n + 1) k + i`. -/
theorem tubeSim_certifiesAt (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) {s₀ : S}
    {D : Nat} {G : S → Prop} (tube : ReadingTube P π M stepQ s₀ D) (margin : OrbitMargin π M stepQ G s₀ D)
    (n : Nat) : (tubeSim P π M stepQ s₀ D tube n).CertifiesAt G s₀ D :=
  ⟨fun q => ∃ k, q = Viability.iterMap stepQ ((n + 1) * k) (π s₀),
   fun q => ∃ k, q = Viability.iterMap stepQ ((n + 1) * k) (π s₀),
   ⟨fun _ held => held,
    fun _ _ _ st ⟨k, e⟩ =>
      ⟨k + 1, st.trans
        ((congrArg (Viability.iterMap stepQ (n + 1)) e).trans (iterMap_block stepQ n k (π s₀)))⟩⟩,
   ⟨0, rfl⟩,
   Nat.le_refl D,
   fun _ i u ⟨k, e⟩ _ hd =>
     margin ((n + 1) * k + i) u
       (Eq.subst (motive := fun x => M.d (π u) x ≤ D)
         ((congrArg (Viability.iterMap stepQ i) e).trans (iterMap_add stepQ ((n + 1) * k) i (π s₀)).symm)
         hd),
   ⟨[], rfl, .nil s₀⟩, rfl⟩

/-- **The tube and the margin at `D` give the class at `D`, at every stride**
(`iterCertifies_of_tube`): `tubeSim`, whose path is the iterates by `rfl`, and
`tubeSim_certifiesAt`. -/
theorem iterCertifies_of_tube (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) {s₀ : S}
    {D : Nat} {G : S → Prop} (tube : ReadingTube P π M stepQ s₀ D) (margin : OrbitMargin π M stepQ G s₀ D)
    (n : Nat) : IterCertifies P π M stepQ n G s₀ D :=
  ⟨tubeSim P π M stepQ s₀ D tube n, fun _ _ _ => rfl, tubeSim_certifiesAt P π M stepQ tube margin n⟩

/-- **The characterization** (`iterCertifies_iff_tube`): a path closing at block stride `n + 1`
onto `stepQ` iterated `n + 1` times, with the path inside a block the iterates of `stepQ` and the
epochs, gains, certificate and radius free, exists exactly when, at some `D`, the fine courses from
`s₀` stay time for time within `D` in reading of the orbit (`ReadingTube`) and every fine state
within `D` of the orbit meets `G` (`OrbitMargin`). `mp` is `PathLaxSim.certifiesAt_tube` (the
`detProcess` step is an equation, so `det` and `live` hold by `iterMap_add`), at the radius
`β Δ + η`; `mpr` is `iterCertifies_of_tube`. -/
theorem iterCertifies_iff_tube (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (n : Nat)
    (G : S → Prop) (s₀ : S) :
    (∃ Δ, IterCertifies P π M stepQ n G s₀ Δ) ↔
      ∃ D, ReadingTube P π M stepQ s₀ D ∧ OrbitMargin π M stepQ G s₀ D :=
  ⟨fun ⟨Δ, sim, hmid, h⟩ =>
    ⟨sim.β Δ + sim.η,
      sim.certifiesAt_tube stepQ n (fun _ => rfl)
        (fun k _ _ st => st.trans (iterMap_block stepQ n k (π s₀)))
        (fun k => ⟨(), (iterMap_block stepQ n k (π s₀)).symm⟩)
        (fun k i hi => (hmid _ i hi).trans (iterMap_add stepQ ((n + 1) * k) i (π s₀)).symm)
        h⟩,
   fun ⟨_, tube, margin⟩ => ⟨_, iterCertifies_of_tube P π M stepQ tube margin n⟩⟩

/-- **Closability in the class does not depend on the stride** (`iterCertifies_stride_iff`), for
path closings whose in-block path is pinned to the iterates of the held step `stepQ`, with epochs,
gains and radius free: `iterCertifies_iff_tube` at `n` and at `m`. -/
theorem iterCertifies_stride_iff (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q)
    (G : S → Prop) (s₀ : S) (n m : Nat) :
    (∃ Δ, IterCertifies P π M stepQ n G s₀ Δ) ↔ (∃ Δ, IterCertifies P π M stepQ m G s₀ Δ) :=
  (iterCertifies_iff_tube P π M stepQ n G s₀).trans (iterCertifies_iff_tube P π M stepQ m G s₀).symm

/-- **The radius form** (`PathLaxSim.certifiesAt_every_stride`): a path closing at stride `n + 1` at
`Δ` meeting the premises of `PathLaxSim.certifiesAt_tube` gives a closing in the class at every
stride `m + 1` at the radius `β Δ + η` of its path margin. The built closing's own margin radius is
`β Δ + η` again (constant gains, `η = 0`): the guard-facing radius is unchanged. The block-start
radius becomes `β Δ + η`. It does not decrease when `Δ ≤ β Δ + η`, as for every `LaxSim.toPath` by
`β_ge_id`, and `PathLaxSim` has no such field. The witness shows this rise cannot be avoided at `0`
(`SwitchedDrainWitness.swap_unit_path`). `certifiesAt_tube`, then `iterCertifies_of_tube` at
`m`. -/
theorem PathLaxSim.certifiesAt_every_stride (sim : PathLaxSim P R π σ M) (stepQ : Q → Q) (n : Nat)
    (hσ : ∀ k, σ k = (n + 1) * k) {s₀ : S}
    (det : ∀ k b q', R.step (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) b q' →
      q' = Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀))
    (live : ∀ k, ∃ b, R.step (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) b
      (Viability.iterMap stepQ ((n + 1) * (k + 1)) (π s₀)))
    (hmid : ∀ k i, i ≤ n → sim.mid (Viability.iterMap stepQ ((n + 1) * k) (π s₀)) i =
      Viability.iterMap stepQ ((n + 1) * k + i) (π s₀))
    {G : S → Prop} {Δ : Nat} (h : sim.CertifiesAt G s₀ Δ) (m : Nat) :
    IterCertifies P π M stepQ m G s₀ (sim.β Δ + sim.η) :=
  match sim.certifiesAt_tube stepQ n hσ det live hmid h with
  | ⟨tube, margin⟩ => iterCertifies_of_tube P π M stepQ tube margin m

/-! ## The restart law at unit stride -/

/-- **One fine step at unit stride** (`LaxSim.unit_step`): for a lax simulation at unit stride whose
macro is the deterministic step `stepQ` (`det`), a fine step from `s` within `r` of a macro state
`q`, both in their epochs at `t`, ends within `α r + ε` of `stepQ q`. One call of
`LaxSim.unit_chain` at the one-letter trace. -/
theorem LaxSim.unit_step (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {t : Nat} {s s' : S} {a : A} {q : Q} {r : Nat}
    (ep : sim.Epoch t s) (epQ : sim.EpochQ t q) (d : M.d (π s) q ≤ r) (step : P.step s a s') :
    M.d (π s') (stepQ q) ≤ sim.α r + sim.ε :=
  (sim.unit_chain stepQ det ep epQ d (.cons step (.nil s'))).2

/-- **The macro restarts from every fine reading at unit stride** (`LaxSim.unit_restart_defect`):
when every macro step from `q` ends at `stepQ q`, the one-step restart defect
`M.d (π s') (stepQ (π s))` of a fine step from `s` in its epoch is at most `α 0 + ε`.
`LaxSim.unit_step` at `q := π s` (in the macro epoch by `epoch_proj`) and `r := 0`. -/
theorem LaxSim.unit_restart_defect (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {t : Nat} {s s' : S} {a : A}
    (ep : sim.Epoch t s) (step : P.step s a s') : M.d (π s') (stepQ (π s)) ≤ sim.α 0 + sim.ε :=
  sim.unit_step stepQ det ep (sim.epoch_proj t s ep) (Nat.le_of_eq (M.refl (π s))) step

/-- **The restart tube** (`LaxSim.restart_tube`): for a lax simulation at unit stride whose macro
is the deterministic step `stepQ` (`det`), with the start in its fine epoch at `0` (`epoch₀`) and
absorption `α Δ + ε ≤ Δ`, the reading tube at radius `Δ` holds from every state `s` reached from
`s₀`, not only from `s₀`: every course `v` from `s` to `s'` has `π s'` within `Δ` of
`iterMap stepQ v.length (π s)`. The epoch of `s` is `epoch_trace` from `epoch₀`, its reading is
in the macro epoch by `epoch_proj`, and `LaxSim.unit_chain` from `q := π s`, `r := 0` gives the
iterated slack from `0`, which absorption keeps within `Δ` (`LaxSim.slack_le_of_absorb`). No
certificate or margin is used. -/
theorem LaxSim.restart_tube (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {s₀ : S} (epoch₀ : sim.Epoch 0 s₀)
    {Δ : Nat} (absorb : sim.α Δ + sim.ε ≤ Δ) :
    ∀ (w : List A) (s : S), Trace P s₀ w s → ReadingTube P π M stepQ s Δ :=
  fun w s tr v _ tr' =>
    have ep : sim.Epoch (0 + w.length) s := sim.epoch_trace epoch₀ tr
    Nat.le_trans
      (sim.unit_chain stepQ det ep (sim.epoch_proj (0 + w.length) s ep)
        (Nat.le_of_eq (M.refl (π s))) tr').2
      (Eq.subst (motive := fun x => x ≤ Δ) (LaxSim.slack_eq_iterMap sim.α sim.ε v.length 0)
        (LaxSim.slack_le_of_absorb sim.α_mono absorb v.length 0 (Nat.zero_le Δ)))

/-- **Every restart defect along the reach is a radius of the start's margin**
(`LaxSim.UnitCertifiesAt.restart_margin`): for a unit-stride closing at `Δ` onto a process
stepping deterministically by `stepQ` (`det`), a state `s` reached from `s₀` and a course `v` from
`s` to `s'`, every fine state `u` whose reading is within `M.d (π s') (iterMap stepQ v.length (π s))`
of the start's reading `π s₀` meets `G`. `LaxSim.restart_tube` bounds that defect by `Δ`, and the
closing's margin applies at `π s₀`, which its certificate holds. -/
theorem LaxSim.UnitCertifiesAt.restart_margin (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : sim.UnitCertifiesAt G s₀ Δ) {w v : List A} {s s' : S} (reach : Trace P s₀ w s)
    (tr : Trace P s v s') (u : S)
    (near : M.d (π u) (π s₀) ≤ M.d (π s') (Viability.iterMap stepQ v.length (π s))) : G u :=
  match h with
  | ⟨_, _, cert, init, absorb, margin, epoch₀⟩ =>
    margin (π s₀) u (cert.within _ init)
      (Nat.le_trans near (LaxSim.restart_tube sim stepQ det epoch₀ absorb w s reach v s' tr))

/-- **Along the reach of a unit-stride closing at `Δ` the restart defect is at most `Δ`**
(`LaxSim.UnitCertifiesAt.restart_defect`): when every macro step from `q` ends at `stepQ q`,
a fine step from a state reached from `s₀` has `M.d (π s') (stepQ (π s)) ≤ Δ`. One call of
`LaxSim.restart_tube` at the one-letter course
`[a]`, where `iterMap stepQ 1 (π s)` is `stepQ (π s)`. -/
theorem LaxSim.UnitCertifiesAt.restart_defect (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : sim.UnitCertifiesAt G s₀ Δ) :
    ∀ (w : List A) (s s' : S) (a : A), Trace P s₀ w s → P.step s a s' → M.d (π s') (stepQ (π s)) ≤ Δ :=
  fun w s s' a tr step =>
    match h with
    | ⟨_, _, _, _, absorb, _, epoch₀⟩ =>
      LaxSim.restart_tube sim stepQ det epoch₀ absorb w s tr [a] s' (.cons step (.nil s'))

end Tube

section Restart

section

variable {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
  {P : Process S A} {R : Process Q B} {π : S → Q} {M : SlackDist Q}

/-! ## Restart closure at block boundaries -/

/-- A course of one letter is one step. -/
private theorem single_step {P : Process S A} :
    ∀ {s s' : S} {w : List A}, w.length = 1 → Trace P s w s' → ∃ a, P.step s a s'
  | _, _, [_], _, .cons st (.nil _) => ⟨_, st⟩
  | _, _, [], len, _ => absurd len (Nat.ne_of_lt Nat.zero_lt_one)
  | _, _, _ :: _ :: _, len, _ =>
    absurd len (Nat.ne_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

/-- **The cross-restart bound** (`CrossRestart`): restart the macro step `stepQ` at the reading of
a state `u` reached from `s₀` by `w₁`, and follow its orbit for `j` steps; every state `s` reached
from `s₀` by a course `w₂` of length `w₁.length + j` (related to `u` or not, the case `j = 0`,
`u ≠ s` included) has, after any one fine step to `s'`, `π s'` within
`α (M.d (π s) (iterMap stepQ j (π u))) + ε` of the next orbit point. With a monotone `α`
absorbing `Δ` (`α Δ + ε ≤ Δ`) it says that the `Δ`-ball about each restarted orbit point is kept
over one step by every such pair. For a cross pair at distance `r > Δ`, it bounds the next distance
by `α r + ε`. Its case `u = s`, `j = 0` bounds the one-step restart defect by `α 0 + ε` (as
`LaxSim.unit_restart_defect`). -/
def CrossRestart (P : Process S A) (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (s₀ : S)
    (α : Nat → Nat) (ε : Nat) : Prop :=
  ∀ (w₁ w₂ : List A) (j : Nat) (u s s' : S) (a : A),
    Trace P s₀ w₁ u → Trace P s₀ w₂ s → w₂.length = w₁.length + j → P.step s a s' →
    M.d (π s') (stepQ (Viability.iterMap stepQ j (π u))) ≤
      α (M.d (π s) (Viability.iterMap stepQ j (π u))) + ε

/-- At a reached block start, a full fine block must have a bounded macro successor in `X`. Every
shorter course must satisfy the excursion bound at the current macro state. -/
def BlockRestartOp (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) (X : Nat × Q → Prop) :
    Nat × Q → Prop :=
  fun p => ∀ (w : List A) (s : S), Trace P s₀ w s → σ 0 + w.length = σ p.1 →
    (∀ (v : List A) (s' : S), v.length = σ (p.1 + 1) - σ p.1 → Trace P s v s' →
      ∃ (b : B) (q' : Q), R.step p.2 b q' ∧ X (p.1 + 1, q') ∧
        M.d (π s') q' ≤ α (M.d (π s) p.2) + ε) ∧
    (∀ (v : List A) (u' : S), v.length < σ (p.1 + 1) - σ p.1 → Trace P s v u' →
      M.d (π u') p.2 ≤ β (M.d (π s) p.2) + η)

/-- Enlarging the successor family preserves both clauses of `BlockRestartOp`. -/
theorem blockRestartOp_mono (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) :
    Becoming.Kernel.Modal.MonotoneOp (BlockRestartOp P π M R σ s₀ α β ε η) := by
  intro X Y incl p hx w s tr time
  obtain ⟨block, excursion⟩ := hx w s tr time
  refine ⟨?_, excursion⟩
  intro v s' len course
  obtain ⟨b, q', step, next, bound⟩ := block v s' len course
  exact ⟨b, q', step, incl _ next, bound⟩

/-- A restart-closed family contains the reading of every reached block start and is post-fixed
under `BlockRestartOp`. -/
def BlockRestartClosed (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) (E : Nat × Q → Prop) : Prop :=
  (∀ (w : List A) (s : S) (k : Nat), Trace P s₀ w s → σ 0 + w.length = σ k → E (k, π s)) ∧
    Becoming.Kernel.Modal.PostFixed (BlockRestartOp P π M R σ s₀ α β ε η) E

/-- Every fine state within radius `D` of a macro state reachable from the initial reading satisfies
`G`. -/
def ReachMargin (π : S → Q) (M : SlackDist Q) (R : Process Q B) (G : S → Prop) (s₀ : S)
    (D : Nat) : Prop :=
  ∀ (q : Q) (u : S), Reach R (π s₀) q → M.d (π u) q ≤ D → G u

/-- When the start lies in its fine epoch at `σ 0`, the macro epochs of a lax simulation form a
restart-closed family for its gains and slacks. -/
theorem LaxSim.blockRestartClosed {σ : Nat → Nat} (sim : LaxSim P R π σ M) {s₀ : S}
    (epoch₀ : sim.Epoch (σ 0) s₀) :
    BlockRestartClosed P π M R σ s₀ sim.α sim.β sim.ε sim.η (fun p => sim.EpochQ p.1 p.2) := by
  have fine : ∀ {w : List A} {s : S} {k : Nat}, Trace P s₀ w s → σ 0 + w.length = σ k →
      sim.Epoch (σ k) s := fun tr time =>
    Eq.subst (motive := fun t => sim.Epoch t _) time (sim.epoch_trace epoch₀ tr)
  refine ⟨fun _ s k tr time => sim.epoch_proj k s (fine tr time), ?_⟩
  intro ⟨k, q⟩ epQ w s tr time
  have ep := fine tr time
  exact ⟨fun v s' => sim.sim_block k s q _ v s' ep epQ (Nat.le_refl _),
    fun v u' => sim.excursion k s q _ v u' ep epQ (Nat.le_refl _)⟩

/-- A unit closing at `Δ` gives the reach margin at `Δ` because its certificate contains the start
and is closed under every macro step. -/
theorem LaxSim.UnitCertifiesAt.reachMargin {sim : LaxSim P R π id M} {G : S → Prop} {s₀ : S}
    {Δ : Nat} (h : sim.UnitCertifiesAt G s₀ Δ) : ReachMargin π M R G s₀ Δ :=
  match h with
  | ⟨_, _, cert, init, _, margin, _⟩ =>
    fun q u reach => margin q u (cert.kernel init q reach)

/-- At a strict schedule, a restart-closed family with monotone gains and `r ≤ β r` gives a lax
simulation. Its fine epoch at `t` consists of the states `s` reached by a trace `w` from `s₀` with
`σ 0 + w.length = t`. Its macro epoch at `k` consists of the `q` with `E (k, q)`. -/
def restartClosedSim (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    {σ : Nat → Nat} (strict : Strict σ) (s₀ : S) (α β : Nat → Nat)
    (α_mono : ∀ {a b : Nat}, a ≤ b → α a ≤ α b) (β_mono : ∀ {a b : Nat}, a ≤ b → β a ≤ β b)
    (β_ge_id : ∀ r, r ≤ β r) (ε η : Nat) (E : Nat × Q → Prop)
    (closed : BlockRestartClosed P π M R σ s₀ α β ε η E) : LaxSim P R π σ M where
  strict := strict
  Epoch t s := ∃ w : List A, σ 0 + w.length = t ∧ Trace P s₀ w s
  EpochQ k q := E (k, q)
  epoch_step _ s a s' ep step :=
    match ep with
    | ⟨w, time, tr⟩ =>
      ⟨w ++ [a], (congrArg (σ 0 + ·) (ListTests.length_append w [a])).trans (congrArg (· + 1) time),
        trace_append_iff.mpr ⟨s, tr, .cons step (.nil s')⟩⟩
  epoch_proj k s ep :=
    match ep with
    | ⟨w, time, tr⟩ => closed.1 w s k tr time
  α := α
  β := β
  α_mono h := α_mono h
  β_mono h := β_mono h
  β_ge_id := β_ge_id
  ε := ε
  η := η
  sim_block k s q _ v s' ep epQ d len course :=
    match ep with
    | ⟨w, time, tr⟩ =>
      match (closed.2 (k, q) epQ w s tr time).1 v s' len course with
      | ⟨b, q', step, next, bound⟩ =>
        ⟨b, q', step, next, Nat.le_trans bound (Nat.add_le_add_right (α_mono d) ε)⟩
  excursion k s q _ v u' ep epQ d len course :=
    match ep with
    | ⟨w, time, tr⟩ =>
      Nat.le_trans ((closed.2 (k, q) epQ w s tr time).2 v u' len course)
        (Nat.add_le_add_right (β_mono d) η)

/-- Absorption at `Δ` and a reach margin at `β Δ + η` certify the simulation built from the
restart-closed family. Its certificate is macro reach from the initial reading. -/
theorem restartClosedSim_certifies (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    {σ : Nat → Nat} (strict : Strict σ) {s₀ : S} (α β : Nat → Nat)
    (α_mono : ∀ {a b : Nat}, a ≤ b → α a ≤ α b) (β_mono : ∀ {a b : Nat}, a ≤ b → β a ≤ β b)
    (β_ge_id : ∀ r, r ≤ β r) (ε η : Nat) (E : Nat × Q → Prop)
    (closed : BlockRestartClosed P π M R σ s₀ α β ε η E) {G : S → Prop} {Δ : Nat}
    (absorb : α Δ + ε ≤ Δ) (margin : ReachMargin π M R G s₀ (β Δ + η)) :
    LaxSim.Certifies (fun _ : Unit =>
      restartClosedSim P π M R strict s₀ α β α_mono β_mono β_ge_id ε η E closed) G s₀ :=
  ⟨Reach R (π s₀), Reach R (π s₀), Δ,
    ⟨fun _ held => held, fun _ _ _ step reach => reach.trans (Reach.of_step step)⟩,
    Reach.refl R (π s₀), fun _ => ⟨absorb, margin, ⟨[], rfl, .nil s₀⟩⟩⟩

/-- At a strict schedule, a lax closing exists exactly when there exist monotone gains `α`, `β`,
slacks `ε`, `η`, and a radius `Δ` with `∀ r, r ≤ β r` and `α Δ + ε ≤ Δ`, a restart-closed family
for those gains and slacks, and a reach margin at `β Δ + η`. The constructed simulation uses
time-exact fine epochs. -/
theorem laxCertifies_iff_blockRestartClosed (P : Process S A) (R : Process Q B) (π : S → Q)
    (M : SlackDist Q) {σ : Nat → Nat} (strict : Strict σ) (G : S → Prop) (s₀ : S) :
    (∃ sim : LaxSim P R π σ M, LaxSim.Certifies (fun _ : Unit => sim) G s₀) ↔
      ∃ (α β : Nat → Nat) (ε η Δ : Nat) (E : Nat × Q → Prop),
        (∀ {a b : Nat}, a ≤ b → α a ≤ α b) ∧ (∀ {a b : Nat}, a ≤ b → β a ≤ β b) ∧
        (∀ r, r ≤ β r) ∧ α Δ + ε ≤ Δ ∧
        BlockRestartClosed P π M R σ s₀ α β ε η E ∧ ReachMargin π M R G s₀ (β Δ + η) := by
  constructor
  · intro ⟨sim, _, _, Δ, cert, init, family⟩
    obtain ⟨absorb, margin, epoch₀⟩ := family ()
    exact ⟨sim.α, sim.β, sim.ε, sim.η, Δ, _, fun h => sim.α_mono h, fun h => sim.β_mono h,
      sim.β_ge_id, absorb, sim.blockRestartClosed epoch₀,
      fun q u reach => margin q u (cert.kernel init q reach)⟩
  · intro ⟨α, β, ε, η, Δ, E, am, bm, ge, absorb, closed, margin⟩
    exact ⟨_, restartClosedSim_certifies P π M R strict α β (fun h => am h) (fun h => bm h)
      ge ε η E closed (Δ := Δ) absorb margin⟩

/-- A restart-closed family exists exactly when the greatest fixed point of `BlockRestartOp` is
restart-closed. -/
theorem blockRestartClosed_gfp_iff (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) :
    (∃ E : Nat × Q → Prop, BlockRestartClosed P π M R σ s₀ α β ε η E) ↔
      BlockRestartClosed P π M R σ s₀ α β ε η
        (Becoming.Kernel.Modal.Gfp (BlockRestartOp P π M R σ s₀ α β ε η)) :=
  ⟨fun ⟨_, closed⟩ =>
    ⟨fun w s k tr time => Becoming.Kernel.Modal.gfp_greatest closed.2 _ (closed.1 w s k tr time),
      Becoming.Kernel.Modal.gfp_postfixed (blockRestartOp_mono P π M R σ s₀ α β ε η)⟩,
    fun closed => ⟨_, closed⟩⟩

/-- Compare the macro orbit restarted at any reached block reading with every fine state reached `j`
blocks later. A full block bounds distance to the next orbit point, and each shorter course bounds
distance to the current point. -/
def BlockCross (P : Process S A) (π : S → Q) (M : SlackDist Q) (σ : Nat → Nat) (stepR : Q → Q)
    (s₀ : S) (α β : Nat → Nat) (ε η : Nat) : Prop :=
  ∀ (k j : Nat) (w₁ w₂ : List A) (u s : S),
    σ 0 + w₁.length = σ k → σ 0 + w₂.length = σ (k + j) →
    Trace P s₀ w₁ u → Trace P s₀ w₂ s →
    (∀ (w : List A) (s' : S), w.length = σ (k + j + 1) - σ (k + j) → Trace P s w s' →
      M.d (π s') (stepR (Viability.iterMap stepR j (π u))) ≤
        α (M.d (π s) (Viability.iterMap stepR j (π u))) + ε) ∧
    (∀ (w : List A) (u' : S), w.length < σ (k + j + 1) - σ (k + j) → Trace P s w u' →
      M.d (π u') (Viability.iterMap stepR j (π u)) ≤
        β (M.d (π s) (Viability.iterMap stepR j (π u))) + η)

/-- For a restart-closed family at a strict schedule whose macro steps agree with `stepR`, the orbit
from `π u`, where a trace from `s₀` reaches `u` at block boundary `k`, lies in `E` at block `k + j`
whenever a trace from `s₀` reaches that boundary. The latter trace may follow a different course. -/
theorem BlockRestartClosed.orbit {σ : Nat → Nat} (strict : Strict σ) {stepR : Q → Q}
    (det : ∀ q b q', R.step q b q' → q' = stepR q) {s₀ : S} {α β : Nat → Nat} {ε η : Nat}
    {E : Nat × Q → Prop} (hE : BlockRestartClosed P π M R σ s₀ α β ε η E)
    {k : Nat} {w₁ : List A} {u : S} (h₁ : σ 0 + w₁.length = σ k) (tr₁ : Trace P s₀ w₁ u) :
    ∀ (j : Nat) (w₂ : List A) (s : S), σ 0 + w₂.length = σ (k + j) → Trace P s₀ w₂ s →
      E (k + j, Viability.iterMap stepR j (π u)) := by
  intro j
  induction j with
  | zero => exact fun _ _ _ _ => hE.1 w₁ u k tr₁ h₁
  | succ j ih =>
    intro w₂ s time tr₂
    let t := σ (k + j)
    have fits : t - σ 0 ≤ w₂.length :=
      Naturals.sub_le_of_le_add (Nat.le_trans (Nat.le_of_lt (strict (k + j))) (Nat.le_of_eq time.symm))
    obtain ⟨p, v, y, hp, total, trp, trv⟩ := trace_split (t - σ 0) fits tr₂
    have start : σ 0 + p.length = t :=
      (congrArg (σ 0 + ·) hp).trans (Naturals.add_sub_of_le (strict_mono_le strict (Nat.zero_le _)))
    have finish : t + v.length = σ (k + j + 1) := calc
      t + v.length = (σ 0 + p.length) + v.length := congrArg (· + v.length) start.symm
      _ = σ 0 + (p.length + v.length) := Nat.add_assoc _ _ _
      _ = σ (k + j + 1) := (congrArg (σ 0 + ·) total).trans time
    have blockLen : v.length = σ (k + j + 1) - t :=
      (Naturals.add_sub_cancel_left t v.length).symm.trans (congrArg (· - t) finish)
    have held := ih p y start trp
    obtain ⟨b, q', step, next, _⟩ :=
      (hE.2 (k + j, Viability.iterMap stepR j (π u)) held p y trp start).1 v s blockLen trv
    exact Eq.subst (motive := fun q => E (k + j + 1, q))
      ((det _ b q' step).trans (Viability.iterMap_succ_apply stepR j (π u)).symm) next

/-- At a strict schedule, a restart-closed family for a macro whose steps agree with `stepR` gives
both cross bounds. -/
theorem BlockRestartClosed.blockCross {σ : Nat → Nat} (strict : Strict σ) {stepR : Q → Q}
    (det : ∀ q b q', R.step q b q' → q' = stepR q) {s₀ : S} {α β : Nat → Nat} {ε η : Nat}
    {E : Nat × Q → Prop} (hE : BlockRestartClosed P π M R σ s₀ α β ε η E) :
    BlockCross P π M σ stepR s₀ α β ε η := by
  intro k j w₁ w₂ u s h₁ h₂ tr₁ tr₂
  have held := hE.orbit strict det h₁ tr₁ j w₂ s h₂ tr₂
  obtain ⟨block, excursion⟩ := hE.2 _ held w₂ s tr₂ h₂
  refine ⟨?_, excursion⟩
  intro w s' len course
  obtain ⟨b, q', step, _, bound⟩ := block w s' len course
  exact Eq.subst (motive := fun q => M.d (π s') q ≤ _) (det _ b q' step) bound

/-- Orbits of `stepR` restarted at readings reached at a block start, indexed by the start block
plus the number of iterates. -/
def blockOrbits (P : Process S A) (π : S → Q) (σ : Nat → Nat) (stepR : Q → Q) (s₀ : S) :
    Nat × Q → Prop :=
  fun p => ∃ (k₁ j : Nat) (w : List A) (u : S), k₁ + j = p.1 ∧ σ 0 + w.length = σ k₁ ∧
    Trace P s₀ w u ∧ p.2 = Viability.iterMap stepR j (π u)

/-- The full-block and excursion cross bounds make the restarted orbits a restart-closed family for
`detProcess stepR`. -/
theorem BlockCross.blockRestartClosed {σ : Nat → Nat} {stepR : Q → Q} {s₀ : S}
    {α β : Nat → Nat} {ε η : Nat} (cross : BlockCross P π M σ stepR s₀ α β ε η) :
    BlockRestartClosed P π M (detProcess stepR) σ s₀ α β ε η (blockOrbits P π σ stepR s₀) := by
  refine ⟨fun w s k tr time => ⟨k, 0, w, s, rfl, time, tr, rfl⟩, ?_⟩
  intro ⟨k, q⟩ ⟨k₁, j, w₁, u, clock, h₁, tr₁, orbit⟩ w₂ s tr₂ h₂
  change k₁ + j = k at clock
  change q = Viability.iterMap stepR j (π u) at orbit
  subst k
  subst q
  obtain ⟨block, excursion⟩ := cross k₁ j w₁ w₂ u s h₁ h₂ tr₁ tr₂
  refine ⟨?_, excursion⟩
  intro v s' len course
  exact ⟨(), _, rfl, ⟨k₁, j + 1, w₁, u, rfl, h₁, tr₁,
    (Viability.iterMap_succ_apply stepR j (π u)).symm⟩, block v s' len course⟩

/-- At a strict schedule, the deterministic cross bounds hold exactly when some restart-closed
family exists for `detProcess stepR` with the same gains and slacks. -/
theorem blockCross_iff_blockRestartClosed (P : Process S A) (π : S → Q) (M : SlackDist Q)
    {σ : Nat → Nat} (strict : Strict σ) (stepR : Q → Q) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) :
    BlockCross P π M σ stepR s₀ α β ε η ↔
      ∃ E : Nat × Q → Prop, BlockRestartClosed P π M (detProcess stepR) σ s₀ α β ε η E :=
  ⟨fun cross => ⟨_, cross.blockRestartClosed⟩,
    fun ⟨_, closed⟩ => closed.blockCross strict (fun _ _ _ step => step)⟩

/-- For `detProcess stepQ`, the reach margin and the orbit margin coincide at the same radius. -/
theorem reachMargin_detProcess_iff (π : S → Q) (M : SlackDist Q) (stepQ : Q → Q) (G : S → Prop)
    (s₀ : S) (Δ : Nat) :
    ReachMargin π M (detProcess stepQ) G s₀ Δ ↔ OrbitMargin π M stepQ G s₀ Δ :=
  ⟨fun margin t u => margin _ u (Viability.reach_detProcess_iterMap stepQ t (π s₀)),
    fun margin _ u ⟨w, tr⟩ near => margin w.length u
      (Eq.subst (motive := fun q => M.d (π u) q ≤ Δ) (Viability.trace_detProcess_eq_iterMap stepQ tr) near)⟩

/-- At a strict schedule, a lax simulation whose macro steps agree with `stepR` satisfies both cross
bounds with its own gains and slacks if the start lies in its fine epoch. -/
theorem LaxSim.blockCross {σ : Nat → Nat} (sim : LaxSim P R π σ M) (stepR : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepR q) {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) :
    BlockCross P π M σ stepR s₀ sim.α sim.β sim.ε sim.η :=
  (sim.blockRestartClosed epoch₀).blockCross sim.strict det

/-- At a strict schedule, a lax closing onto `detProcess stepR` exists exactly when there exist
monotone gains `α`, `β`, slacks `ε`, `η`, and a radius `Δ` with `∀ r, r ≤ β r` and `α Δ + ε ≤ Δ`,
both cross bounds for those gains and slacks, and the orbit margin at `β Δ + η`. -/
theorem laxCertifies_iff_blockCross (P : Process S A) (π : S → Q) (M : SlackDist Q)
    {σ : Nat → Nat} (strict : Strict σ) (stepR : Q → Q) (G : S → Prop) (s₀ : S) :
    (∃ sim : LaxSim P (detProcess stepR) π σ M, LaxSim.Certifies (fun _ : Unit => sim) G s₀) ↔
      ∃ (α β : Nat → Nat) (ε η Δ : Nat),
        (∀ {a b : Nat}, a ≤ b → α a ≤ α b) ∧ (∀ {a b : Nat}, a ≤ b → β a ≤ β b) ∧
        (∀ r, r ≤ β r) ∧ α Δ + ε ≤ Δ ∧
        BlockCross P π M σ stepR s₀ α β ε η ∧ OrbitMargin π M stepR G s₀ (β Δ + η) := by
  apply Iff.trans (laxCertifies_iff_blockRestartClosed P (detProcess stepR) π M strict G s₀)
  constructor
  · intro ⟨α, β, ε, η, Δ, E, am, bm, ge, absorb, closed, margin⟩
    exact ⟨α, β, ε, η, Δ, fun h => am h, fun h => bm h, ge, absorb,
      (blockCross_iff_blockRestartClosed P π M strict stepR s₀ α β ε η).mpr ⟨E, closed⟩,
      (reachMargin_detProcess_iff π M stepR G s₀ _).mp margin⟩
  · intro ⟨α, β, ε, η, Δ, am, bm, ge, absorb, cross, margin⟩
    obtain ⟨E, closed⟩ := (blockCross_iff_blockRestartClosed P π M strict stepR s₀ α β ε η).mp cross
    exact ⟨α, β, ε, η, Δ, E, fun h => am h, fun h => bm h, ge, absorb, closed,
      (reachMargin_detProcess_iff π M stepR G s₀ _).mpr margin⟩

/-- At unit stride the full-block cross bound implies the one-step cross-restart bound. -/
theorem BlockCross.crossRestart_id {α β : Nat → Nat} {ε η : Nat} {stepQ : Q → Q} {s₀ : S}
    (h : BlockCross P π M id stepQ s₀ α β ε η) : CrossRestart P π M stepQ s₀ α ε :=
  fun w₁ w₂ j u s s' a tr₁ tr₂ len step =>
    (h w₁.length j w₁ w₂ u s (Nat.zero_add _) ((Nat.zero_add _).trans len) tr₁ tr₂).1
      [a] s' (succ_sub_self _).symm (.cons step (.nil s'))

/-- The one-step cross-restart bound gives the unit block cross bounds with excursion gain `id` and
excursion slack `0`. -/
theorem CrossRestart.blockCross_id {α : Nat → Nat} {ε : Nat} {stepQ : Q → Q} {s₀ : S}
    (h : CrossRestart P π M stepQ s₀ α ε) : BlockCross P π M id stepQ s₀ α id ε 0 := by
  intro k j w₁ w₂ u s h₁ h₂ tr₁ tr₂
  have firstTime : w₁.length = k := (Nat.zero_add _).symm.trans h₁
  have len : w₂.length = w₁.length + j :=
    ((Nat.zero_add _).symm.trans h₂).trans (congrArg (· + j) firstTime.symm)
  constructor
  · intro w s' blockLen course
    obtain ⟨a, step⟩ := single_step (blockLen.trans (succ_sub_self _)) course
    exact h w₁ w₂ j u s s' a tr₁ tr₂ len step
  · intro w u' short course
    cases course with
    | nil => exact Nat.le_refl _
    | cons _ _ =>
      exact absurd (Nat.lt_of_lt_of_le short (Nat.le_of_eq (succ_sub_self _)))
        (fun lt => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ lt))

/-- A unit closing at some radius exists exactly when a singleton-family closing exists at unit
stride. Composing with `laxCertifies_iff_blockRestartClosed` at `id` gives a relational criterion
for existence at some radius. `unitCertifiesAt_iff_restartGfp` gives the criterion at a prescribed
radius using the greatest fixed point of `BlockRestartOp P π M R id s₀ γ id 0 0`. -/
theorem unitCertifiesAt_iff_certifies (P : Process S A) (R : Process Q B) (π : S → Q)
    (M : SlackDist Q) (G : S → Prop) (s₀ : S) :
    (∃ (sim : LaxSim P R π id M) (Δ : Nat), sim.UnitCertifiesAt G s₀ Δ) ↔
      ∃ sim : LaxSim P R π id M, LaxSim.Certifies (fun _ : Unit => sim) G s₀ :=
  ⟨fun ⟨sim, Δ, guardQ, K, cert, init, absorb, margin, epoch₀⟩ =>
    ⟨sim.unitTight, guardQ, K, Δ, cert, init, fun _ => ⟨absorb, margin, epoch₀⟩⟩,
    fun ⟨sim, _, _, Δ, cert, init, family⟩ =>
      ⟨sim, Δ, sim.unitCertifiesAt_of_closing cert Δ (family ()).1 (family ()).2.1 (family ()).2.2 init⟩⟩

/-- At unit stride and prescribed radius `Δ`, a closing exists exactly when macro reach has the guard margin
at that radius and some monotone gain absorbs it, with every reached reading in the greatest
fixed point of the unit block operator at its trace length. -/
theorem unitCertifiesAt_iff_restartGfp (P : Process S A) (R : Process Q B) (π : S → Q)
    (M : SlackDist Q) (G : S → Prop) (s₀ : S) (Δ : Nat) :
    (∃ sim : LaxSim P R π id M, sim.UnitCertifiesAt G s₀ Δ) ↔
      ReachMargin π M R G s₀ Δ ∧ ∃ γ : Nat → Nat,
        (∀ {a b : Nat}, a ≤ b → γ a ≤ γ b) ∧ γ Δ ≤ Δ ∧
        ∀ (w : List A) (s : S), Trace P s₀ w s →
          Becoming.Kernel.Modal.Gfp (BlockRestartOp P π M R id s₀ γ id 0 0) (w.length, π s) := by
  constructor
  · intro ⟨sim, h⟩
    refine ⟨h.reachMargin, fun r => sim.α r + sim.ε,
      fun le => Nat.add_le_add_right (sim.α_mono le) sim.ε, ?_⟩
    obtain ⟨_, _, _, _, absorb, _, epoch₀⟩ := h
    have closed := sim.unitTight.blockRestartClosed epoch₀
    exact ⟨absorb, fun w s tr => Becoming.Kernel.Modal.gfp_greatest closed.2 _
      (closed.1 w s w.length tr (Nat.zero_add _))⟩
  · intro ⟨margin, γ, mono, absorb, reached⟩
    let E := Becoming.Kernel.Modal.Gfp (BlockRestartOp P π M R id s₀ γ id 0 0)
    have closed : BlockRestartClosed P π M R id s₀ γ id 0 0 E := by
      refine ⟨?_, Becoming.Kernel.Modal.gfp_postfixed (blockRestartOp_mono P π M R id s₀ γ id 0 0)⟩
      intro w s k tr time
      exact Eq.subst (motive := fun t => E (t, π s)) ((Nat.zero_add _).symm.trans time) (reached w s tr)
    let sim := restartClosedSim P π M R (σ := id) (fun k => Nat.lt_succ_self k) s₀ γ id
      (fun h => mono h) (fun h => h) (fun r => Nat.le_refl r) 0 0 E closed
    exact ⟨sim, Reach R (π s₀), Reach R (π s₀),
      ⟨fun _ h => h, fun _ _ _ step h => h.trans (.of_step step)⟩, .refl R _, absorb, margin,
      ⟨[], rfl, .nil s₀⟩⟩

/-- A macro trace may restart at `π u` when a fine trace `w` from `s₀` reaches `u` at block
boundary `k`, with `σ 0 + w.length = σ k`. A macro trace `v` from that reading contributes its
endpoint at block index `k + v.length`. -/
def restartTraceEnds (P : Process S A) (π : S → Q) (R : Process Q B) (σ : Nat → Nat)
    (s₀ : S) (p : Nat × Q) : Prop :=
  ∃ (k : Nat) (w : List A) (u : S) (v : List B), σ 0 + w.length = σ k ∧
    Trace P s₀ w u ∧ Trace R (π u) v p.2 ∧ k + v.length = p.1

/-- At every restarted macro endpoint `(k, q)`, compare `q` with each fine state `s` reached
at boundary `k`. For each full-block course from `s` to `s'`, some step from `q` ends at `q'` with
`M.d (π s') q' ≤ α (M.d (π s) q) + ε`. Each shorter course from `s` to `u` satisfies
`M.d (π u) q ≤ β (M.d (π s) q) + η`. -/
def AllTraceRestart (P : Process S A) (π : S → Q) (M : SlackDist Q) (R : Process Q B)
    (σ : Nat → Nat) (s₀ : S) (α β : Nat → Nat) (ε η : Nat) : Prop :=
  ∀ p, restartTraceEnds P π R σ s₀ p →
    BlockRestartOp P π M R σ s₀ α β ε η (fun _ => True) p

/-- At any schedule, the all-traces bounds hold exactly when the family of all restarted macro
trace endpoints is restart-closed for the same gains and slacks. -/
theorem allTraceRestart_iff_blockRestartClosed {σ : Nat → Nat} {s₀ : S}
    {α β : Nat → Nat} {ε η : Nat} :
    AllTraceRestart P π M R σ s₀ α β ε η ↔
      BlockRestartClosed P π M R σ s₀ α β ε η (restartTraceEnds P π R σ s₀) := by
  constructor
  · intro all
    refine ⟨fun w s k tr time => ⟨k, w, s, [], time, tr, .nil _, rfl⟩, ?_⟩
    intro ⟨k, q⟩ endpoint w s tr time
    obtain ⟨block, excursion⟩ := all (k, q) endpoint w s tr time
    refine ⟨?_, excursion⟩
    intro v s' len course
    obtain ⟨b, q', step, _, bound⟩ := block v s' len course
    obtain ⟨j, start, u, path, clock, fine, macroTrace, index⟩ := endpoint
    exact ⟨b, q', step, ⟨j, start, u, path ++ [b], clock, fine,
      trace_append_iff.mpr ⟨q, macroTrace, .cons step (.nil q')⟩,
      (congrArg (j + ·) (ListTests.length_append path [b])).trans (congrArg Nat.succ index)⟩, bound⟩
  · intro closed
    intro p endpoint
    exact blockRestartOp_mono P π M R σ s₀ α β ε η _ _ (fun _ _ => trivial) p (closed.2 p endpoint)

/-- **Live reach has courses of every length** (`traces_of_live`): if every state reached from
`s₀` has a step (`live`), every reached state `u` has a course of every length `j`. By induction
on `j`, extending the course by the step `live` gives at its end. This supplies the fine courses
used by `LaxSim.UnitCertifiesAt.orbitMargin` for a partial deterministic macro. -/
theorem traces_of_live {P : Process S A} {s₀ : S}
    (live : ∀ (w : List A) (s : S), Trace P s₀ w s → ∃ (a : A) (s' : S), P.step s a s') :
    ∀ (j : Nat) (w : List A) (u : S), Trace P s₀ w u →
      ∃ (v : List A) (z : S), v.length = j ∧ Trace P u v z
  | 0, _, u, _ => ⟨[], u, rfl, .nil u⟩
  | j + 1, w, u, tr =>
    match traces_of_live live j w u tr with
    | ⟨v, z, hv, trv⟩ =>
      match live (w ++ v) z (trace_append_iff.mpr ⟨u, tr, trv⟩) with
      | ⟨a, z', st⟩ =>
        ⟨v ++ [a], z', (ListTests.length_append v [a]).trans (congrArg (· + 1) hv),
          trace_append_iff.mpr ⟨z, trv, .cons st (.nil z')⟩⟩

/-- At unit stride, a lax simulation whose macro steps agree with `stepQ` satisfies the
cross-restart bound with its own gain and slack if the start lies in its fine epoch. -/
theorem LaxSim.crossRestart (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {s₀ : S} (epoch₀ : sim.Epoch 0 s₀) :
    CrossRestart P π M stepQ s₀ sim.α sim.ε :=
  (sim.blockCross stepQ det epoch₀).crossRestart_id

/-- **A unit-stride closing's margin covers the whole macro orbit** (`LaxSim.UnitCertifiesAt.orbitMargin`):
for a unit-stride closing at `Δ` onto a process stepping deterministically by `stepQ` (`det`),
when every state reached from `s₀` has a step (`live`), every fine state within `Δ` of a point
`iterMap stepQ t (π s₀)` meets `G`. By induction on `t` the orbit point is in the certificate:
a course of length `t` from `s₀` (`traces_of_live`) and `LaxSim.unit_chain` put it in the macro
epoch at `t`, the step `live` gives at the course's end makes `sim_block` give a macro step from
it, which `det` sends to the next orbit point, and the certificate keeps it. This covers a partial
deterministic macro. For the total `detProcess stepQ`, the unit iff uses the reach margin directly. -/
theorem LaxSim.UnitCertifiesAt.orbitMargin (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (live : ∀ (w : List A) (s : S), Trace P s₀ w s → ∃ (a : A) (s' : S), P.step s a s')
    (h : sim.UnitCertifiesAt G s₀ Δ) : OrbitMargin π M stepQ G s₀ Δ :=
  match h with
  | ⟨_, K, cert, init, _, margin, epoch₀⟩ =>
    have orbitStep : ∀ t, ∃ b, R.step (Viability.iterMap stepQ t (π s₀)) b
        (stepQ (Viability.iterMap stepQ t (π s₀))) := fun t =>
      match traces_of_live live t [] s₀ (.nil s₀) with
      | ⟨v, z, hv, tr⟩ =>
        have c := sim.unit_chain stepQ det epoch₀ (sim.epoch_proj 0 s₀ epoch₀)
          (Nat.le_of_eq (M.refl (π s₀))) tr
        match live v z tr with
        | ⟨a, z', st⟩ =>
          match sim.sim_block (0 + v.length) z (Viability.iterMap stepQ v.length (π s₀)) _ [a] z'
              (sim.epoch_trace epoch₀ tr) c.1 c.2 (succ_sub_self (0 + v.length)).symm (.cons st (.nil z')) with
          | ⟨b, q', stR, _, _⟩ =>
            Eq.subst
              (motive := fun i => ∃ b, R.step (Viability.iterMap stepQ i (π s₀)) b
                (stepQ (Viability.iterMap stepQ i (π s₀)))) hv
              ⟨b, Eq.subst (motive := R.step (Viability.iterMap stepQ v.length (π s₀)) b)
                (det _ b q' stR) stR⟩
    have orbitK : ∀ t, K (Viability.iterMap stepQ t (π s₀)) := fun t =>
      Nat.rec (motive := fun t => K (Viability.iterMap stepQ t (π s₀))) init
        (fun t ih =>
          match orbitStep t with
          | ⟨b, st⟩ =>
            Eq.subst (motive := K) (Viability.iterMap_succ_apply stepQ t (π s₀)).symm
              (cert.closed _ b _ st ih)) t
    fun t u hd => margin _ u (cert.within _ (orbitK t)) hd

/-- A unit-stride closing onto `detProcess stepQ` exists exactly when some monotone gain
absorbs a radius `Δ` with slack `ε`, the one-step cross-restart bound holds, and the orbit
margin holds at `Δ`. This is the unit-stride case of the deterministic block characterization. -/
theorem unitCertifiesAt_iff_crossRestart (P : Process S A) (π : S → Q) (M : SlackDist Q)
    (stepQ : Q → Q) (G : S → Prop) (s₀ : S) :
    (∃ (sim : LaxSim P (detProcess stepQ) π id M) (Δ : Nat), sim.UnitCertifiesAt G s₀ Δ) ↔
      ∃ (α : Nat → Nat) (ε Δ : Nat), (∀ {a b : Nat}, a ≤ b → α a ≤ α b) ∧ α Δ + ε ≤ Δ ∧
        CrossRestart P π M stepQ s₀ α ε ∧ OrbitMargin π M stepQ G s₀ Δ :=
  ⟨fun ⟨sim, Δ, h⟩ =>
    match h with
    | ⟨_, _, _, _, absorb, _, epoch₀⟩ =>
      ⟨sim.α, sim.ε, Δ, fun le => sim.α_mono le, absorb,
        sim.crossRestart stepQ (fun _ _ _ st => st) epoch₀,
        (reachMargin_detProcess_iff π M stepQ G s₀ Δ).mp h.reachMargin⟩,
   fun ⟨α, ε, Δ, α_mono, absorb, cross, margin⟩ => by
     have closed := cross.blockCross_id.blockRestartClosed
     obtain ⟨sim, h⟩ := (unitCertifiesAt_iff_restartGfp P (detProcess stepQ) π M G s₀ Δ).mpr
       ⟨(reachMargin_detProcess_iff π M stepQ G s₀ Δ).mpr margin, fun r => α r + ε,
        fun le => Nat.add_le_add_right (α_mono le) ε, absorb,
        fun w s tr => Becoming.Kernel.Modal.gfp_greatest closed.2 _
          (closed.1 w s w.length tr (Nat.zero_add _))⟩
     exact ⟨sim, Δ, h⟩⟩

/-! ## With the macro free: the floor macro -/

/-- **The constant floor macro** (`LaxSim.floorSim`): for a reading `π : S → Nat` whose floor `g`
the fine process keeps from `s₀` (`kept`), a unit-stride lax simulation onto the constant step
`g` (`detProcess (fun _ => g)`) under the drop distance (`SlackDist.drop`, `d x y = y - x`):
fine epochs the reach from `s₀`, macro epochs `g ≤ q`, gains `α _ := 0`, `β := id`, slacks
`ε = η = 0`. Every fine step from a state reachable from `s₀` ends at another reachable state,
whose reading is at least `g`, so its drop below `g` is `0`. -/
def LaxSim.floorSim (P : Process S A) (π : S → Nat) (g : Nat) (s₀ : S)
    (kept : Viability.Kernel P (fun s => g ≤ π s) s₀) :
    LaxSim P (detProcess (fun _ : Nat => g)) π id SlackDist.drop where
  strict k := Nat.lt_succ_self k
  Epoch _ s := Reach P s₀ s
  EpochQ _ q := g ≤ q
  epoch_step _ _ _ _ ep step := ep.trans (Reach.of_step step)
  epoch_proj _ s ep := kept s ep
  α _ := 0
  β := id
  α_mono _ := Nat.le_refl 0
  β_mono h := h
  β_ge_id r := Nat.le_refl r
  ε := 0
  η := 0
  sim_block _ _ _ _ w s' ep _ _ _ tr :=
    ⟨(), g, rfl, Nat.le_refl g, Nat.le_of_eq (sub_eq_zero_of_le (kept s' (ep.trans ⟨w, tr⟩)))⟩
  excursion k s q r w₁ u _ _ d lt tr := by
    cases w₁ with
    | nil =>
      cases tr with
      | nil _ => exact d
    | cons a rest =>
      exact absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (succ_sub_self k)))
        (fun h => Nat.not_succ_le_zero rest.length (Nat.le_of_succ_le_succ h))

/-- **With the macro free, a kept floor closes at unit stride at radius `0`**
(`LaxSim.floor_unitCertifies`): under the drop distance, if the fine process keeps `g ≤ π s` from
`s₀` (`kept`), `LaxSim.floorSim` closes at `0` for every guard `G` holding wherever the reading is
at least `g` (`margin`). The guard and the certificate are both `g ≤ q`, kept by the constant
step; a drop of `0` below a guarded `q` gives `g ≤ q ≤ π u`. -/
theorem LaxSim.floor_unitCertifies (P : Process S A) (π : S → Nat) (g : Nat) {s₀ : S}
    (kept : Viability.Kernel P (fun s => g ≤ π s) s₀) {G : S → Prop}
    (margin : ∀ u, g ≤ π u → G u) :
    (LaxSim.floorSim P π g s₀ kept).UnitCertifiesAt G s₀ 0 :=
  ⟨fun q => g ≤ q, fun q => g ≤ q,
   ⟨fun _ held => held, fun _ _ _ st _ => Nat.le_of_eq st.symm⟩,
   kept s₀ (Reach.refl P s₀),
   Nat.le_refl 0,
   fun q u gq hd =>
     margin u (Nat.le_trans gq (Nat.le_trans (CoreHelpers.le_sub_add_nat q (π u))
       (Nat.le_trans (Nat.add_le_add_right hd (π u)) (Nat.le_of_eq (Nat.zero_add (π u)))))),
   Reach.refl P s₀⟩

/-! ## The restart law for relational unit macros -/

/-- **The restart law, relational** (`LaxSim.restart_relational`): for a lax simulation at unit
stride onto any macro process `R` (deterministic or not), with the start in its fine epoch at `0`
(`epoch₀`) and absorption `α Δ + ε ≤ Δ`, from every state `s` reached from `s₀` every course `v`
to `s'` has a macro trace of length `v.length` from `π s` ending at a macro state `q` with
`M.d (π s') q ≤ Δ`.
`LaxSim.advance_blocks` at `σ = id` over `v.length` blocks from the epoch of `s`, at `q := π s`
(`epoch_proj`) and `r := 0`; the remaining course is empty, and the iterated slack from `0` is
at most `Δ` (`LaxSim.slack_le_of_absorb`). -/
theorem LaxSim.restart_relational (sim : LaxSim P R π id M) {s₀ : S} (epoch₀ : sim.Epoch 0 s₀)
    {Δ : Nat} (absorb : sim.α Δ + sim.ε ≤ Δ) {w v : List A} {s s' : S}
    (reach : Trace P s₀ w s) (tr : Trace P s v s') :
    ∃ (wR : List B) (q : Q), wR.length = v.length ∧ Trace R (π s) wR q ∧ M.d (π s') q ≤ Δ :=
  have ep : sim.Epoch (0 + w.length) s := sim.epoch_trace epoch₀ reach
  have len : (0 + w.length) + v.length - (0 + w.length) = v.length :=
    Naturals.add_sub_cancel_left (0 + w.length) v.length
  match sim.advance_blocks v.length (0 + w.length) ep (sim.epoch_proj (0 + w.length) s ep)
      (Nat.le_of_eq (M.refl (π s))) (Nat.le_of_eq len) tr with
  | ⟨u, w_rem, wR, q, hrem, hwR, trR, trP, _, _, hd⟩ =>
    have hz : w_rem.length = 0 :=
      Naturals.add_left_cancel
        ((Nat.add_comm v.length w_rem.length).trans
          ((congrArg (w_rem.length + ·) len.symm).trans hrem))
    have bound : M.d (π u) q ≤ Δ :=
      Nat.le_trans hd (LaxSim.slack_le_of_absorb sim.α_mono absorb v.length 0 (Nat.zero_le Δ))
    match w_rem, u, hz, trP, bound with
    | [], _, _, .nil _, bound => ⟨wR, q, hwR, trR, bound⟩
    | _ :: _, _, hz, _, _ => absurd hz (Naturals.succ_ne_zero _)

end

namespace LiveWitness

/-- The process on natural numbers with no steps. -/
def P : Process Nat Unit := ⟨fun _ _ _ => False⟩

/-- Every macro step agrees with successor and the unit simulation closes for equality to zero
at radius zero, yet the successor orbit violates the guard at time one. -/
theorem live_needed :
    (∀ q b q', P.step q b q' → q' = Nat.succ q) ∧
    (∃ sim : LaxSim P P id id SlackDist.nat, sim.UnitCertifiesAt (fun u => u = 0) 0 0) ∧
    ¬ OrbitMargin id SlackDist.nat Nat.succ (fun u => u = 0) 0 0 := by
  have closed : BlockRestartClosed P id SlackDist.nat P id 0 id id 0 0 (fun _ => True) := by
    refine ⟨fun _ _ _ _ _ => trivial, ?_⟩
    intro ⟨k, q⟩ _ w s _ _
    constructor
    · intro v s' len course
      obtain ⟨_, step⟩ := single_step (len.trans (succ_sub_self k)) course
      exact False.elim step
    · intro v u' _ course
      cases course with
      | nil => exact Nat.le_refl _
      | cons step _ => exact False.elim step
  let sim := restartClosedSim P id SlackDist.nat P (σ := id) (fun k => Nat.lt_succ_self k)
    0 id id (fun h => h) (fun h => h) (fun r => Nat.le_refl r) 0 0 _ closed
  have cert : Viability.Certificate P (fun q => q = 0) (fun q => q = 0) :=
    ⟨fun _ held => held, fun _ _ _ step _ => False.elim step⟩
  refine ⟨fun _ _ _ step => False.elim step, ⟨sim, _, _, cert, rfl, Nat.le_refl 0, ?_,
    ⟨[], rfl, .nil 0⟩⟩, fun margin => Nat.noConfusion (margin 1 1 (Nat.le_refl 0))⟩
  intro q u eq near
  subst q
  exact Nat.le_antisymm (Nat.le_trans (Nat.le_add_right u (0 - u)) near) (Nat.zero_le u)

end LiveWitness

namespace BranchWitness

/-- Every fine step ends at seven. -/
def P : Process Nat Unit := detProcess (fun _ => 7)

/-- Five branches to six or seven. Six steps to ten, and seven and ten each step to themselves. -/
def R : Process Nat Unit :=
  ⟨fun q _ q' => ((q = 5 ∨ q = 7) ∧ q' = 7) ∨ (q = 5 ∧ q' = 6) ∨
    ((q = 6 ∨ q = 10) ∧ q' = 10)⟩

/-- The fine reading is at least five. -/
def G (u : Nat) : Prop := 5 ≤ u

/-- Starting from `5`, the fine process `P` has a unit-stride closing onto `R` at radius zero
under `SlackDist.drop` for the guard `5 ≤ u`. No gains, slacks and radius jointly satisfy
the all-traces bounds, absorption and the reach margin at that radius for this start and guard. -/
theorem choice_needed :
    (∃ sim : LaxSim P R id id SlackDist.drop, sim.UnitCertifiesAt G 5 0) ∧
    ¬ ∃ (α β : Nat → Nat) (ε η Δ : Nat), α Δ + ε ≤ Δ ∧
      AllTraceRestart P id SlackDist.drop R id 5 α β ε η ∧ ReachMargin id SlackDist.drop R G 5 Δ := by
  let selected := fun q : Nat => q = 5 ∨ q = 7
  have fine : Invariant P selected := fun _ _ _ step _ => .inr step
  have floor : Invariant R G := by
    intro q a q' step _
    change 5 ≤ q'
    rcases step with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  constructor
  · apply (unitCertifiesAt_iff_restartGfp P R id SlackDist.drop G 5 0).mpr
    refine ⟨?_, id, fun h => h, Nat.le_refl _, ?_⟩
    · intro q u reach near
      have held := floor.reach reach (Nat.le_refl 5)
      exact Nat.le_trans held (le_of_sub_eq_zero (Nat.le_antisymm near (Nat.zero_le _)))
    · intro w s tr
      refine ⟨fun p => selected p.2, ?_, fine.trace tr (.inl rfl)⟩
      intro ⟨k, q⟩ sel v y _ _
      constructor
      · intro path z len course
        obtain ⟨_, step⟩ := single_step (len.trans (succ_sub_self k)) course
        change z = 7 at step
        subst z
        exact ⟨(), 7, .inl ⟨sel, rfl⟩, .inr rfl, Nat.zero_le _⟩
      · intro path z short course
        cases course with
        | nil => exact Nat.le_refl _
        | cons _ _ =>
          exact absurd (Nat.lt_of_lt_of_le short (Nat.le_of_eq (succ_sub_self k)))
            (fun lt => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ lt))
  · intro ⟨α, β, ε, η, Δ, absorb, all, margin⟩
    cases Δ with
    | succ d =>
      exact (by decide : ¬ 5 ≤ 4) (margin 5 4 (.refl R 5) (Nat.succ_le_succ (Nat.zero_le d)))
    | zero =>
      have endpoint : restartTraceEnds P id R id 5 (1, 6) :=
        ⟨0, [], 5, [()], rfl, .nil _, .cons (.inr (.inl ⟨rfl, rfl⟩)) (.nil _), rfl⟩
      have block := (all (1, 6) endpoint [()] 7 (.cons rfl (.nil _)) rfl).1
      obtain ⟨_, q', step, _, bound⟩ := block [()] 7 rfl (.cons rfl (.nil _))
      have forced : q' = 10 := by
        rcases step with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by decide : (6 : Nat) ≠ 5)
        · exact absurd h (by decide : (6 : Nat) ≠ 7)
        · exact absurd h (by decide : (6 : Nat) ≠ 5)
        · exact h
      subst q'
      exact (by decide : ¬ 3 ≤ 0) (Nat.le_trans bound absorb)

end BranchWitness

end Restart

/-! ## The witness: a held fine step for which the lax class needs the stride -/

namespace SwitchedDrainWitness

/-- The fine macro step exchanging `39` and `42` and fixing every other value. -/
def swapQ (c : Nat) : Nat := cond (c == 39) 42 (cond (c == 42) 39 c)

/-- `swapQ` is an involution. -/
theorem swapQ_swapQ : ∀ c, swapQ (swapQ c) = c := by
  intro c
  cases h₁ : (c == 39) with
  | true =>
    have e : c = 39 := of_decide_eq_true (p := c = 39) h₁
    subst e
    rfl
  | false =>
    cases h₂ : (c == 42) with
    | true =>
      have e : c = 42 := of_decide_eq_true (p := c = 42) h₂
      subst e
      rfl
    | false =>
      have hs : swapQ c = c :=
        (congrArg (fun b => cond b 42 (cond (c == 42) 39 c)) h₁).trans
          (congrArg (fun b => cond b 39 c) h₂)
      exact (congrArg swapQ hs).trans hs

/-- Every step `R.step c b c'` ends at `c' = Viability.iterMap swapQ 2 c`. -/
theorem R_square : ∀ c b c', R.step c b c' → c' = Viability.iterMap swapQ 2 c :=
  fun c _ _ st => st.2.trans (swapQ_swapQ c).symm

/-- The orbit of `swapQ` from `40` is constant. -/
theorem orbit_swap : ∀ t, Viability.iterMap swapQ t 40 = 40
  | 0 => rfl
  | t + 1 => orbit_swap t

/-- **No unit-stride lax simulation onto a process stepping by `swapQ` closes** for member `true`,
at any radius and with any epochs, gains and certificate (`swap_unit_never_closes`): the course
`(40, 0) → (39, 1) → (40, 2)` has restart defect `swapQ 39 - 40 = 2` at the one-step course from
`(39, 1)`, and the start's margin at that radius reaches `(38, 0)`, where `39 ≤ 38` fails. One call
of `LaxSim.UnitCertifiesAt.restart_margin`. -/
theorem swap_unit_never_closes {B₁ : Type z} (R₁ : Process Nat B₁)
    (det₁ : ∀ c b c', R₁.step c b c' → c' = swapQ c) (sim₁ : LaxSim (P true) R₁ π₀ id M) (Δ : Nat) :
    ¬ sim₁.UnitCertifiesAt guardS s₀ Δ :=
  fun h => Nat.lt_irrefl 38
    (LaxSim.UnitCertifiesAt.restart_margin sim₁ swapQ det₁ h (w := [()]) (s := (39, 1))
      (.cons ⟨trivial, rfl⟩ (.nil _)) (v := [()]) (s' := (40, 2)) (.cons ⟨trivial, rfl⟩ (.nil _))
      (38, 0)
      (by decide : M.d (π₀ (38, 0)) (π₀ s₀) ≤ M.d (π₀ (40, 2)) (Viability.iterMap swapQ 1 (π₀ (39, 1)))))

/-- Every step of `R` agrees with two iterates of `swapQ` (`R_square`). For member `true`, the data
of `uniform` certify `sim true` at stride two, and `narrowSim` certifies at unit stride for the
identity step (`narrow_unit_certifies`). Both closings use `guardS` and start at `s₀`. -/
theorem stride_needed_for_swap_step :
    (∀ c b c', R.step c b c' → c' = Viability.iterMap swapQ 2 c) ∧
    LaxSim.Certifies (fun _ : Unit => sim true) guardS s₀ ∧
    LaxSim.Certifies (fun _ : Unit => narrowSim) guardS s₀ :=
  ⟨R_square,
   ⟨guardQ, K, 0, kcert, rfl, fun _ => ⟨Nat.le_refl 0, fun q u gq hd => floor q u.1 gq hd, rfl⟩⟩,
   narrow_unit_certifies⟩

/-- **In the path class `swapQ` closes at unit stride at block-start radius `1`, and no unit path
closing has radius `0`** (`swap_unit_path`). First part: `PathLaxSim.certifiesAt_every_stride` at
`(sim true).toPath` with `n := 1` (the orbit of `swapQ` from `40` is constant, `orbit_swap`, and the
constant path of `toPath` meets it there) and `m := 0`, at `β 0 + η = 1`. Second part: the block from
`(40, 0)` to `(39, 1)` has the macro at `swapQ 40 = 40`, a drop of `1`, which absorption at `0`
excludes. -/
theorem swap_unit_path :
    IterCertifies (P true) π₀ M swapQ 0 guardS s₀ 1 ∧
    ∀ sim₀ : PathLaxSim (P true) (detProcess (Viability.iterMap swapQ 1)) π₀ (fun k => (0 + 1) * k) M,
      ¬ sim₀.CertifiesAt guardS s₀ 0 :=
  ⟨PathLaxSim.certifiesAt_every_stride (s₀ := s₀) (sim true).toPath swapQ 1 (fun _ => rfl)
      (fun _ _ _ st => st.2.trans ((orbit_swap _).trans (orbit_swap _).symm))
      (fun _ => ⟨(), trivial, (orbit_swap _).trans (orbit_swap _).symm⟩)
      (fun _ _ _ => (orbit_swap _).trans (orbit_swap _).symm)
      ⟨guardQ, K, kcert, rfl, Nat.le_refl 0, fun q _ u gq _ hd => floor q u.1 gq hd, rfl, trivial⟩
      0,
   fun sim₀ ⟨_, _, _, _, absorb, _, ep₀, epQ₀⟩ =>
     match sim₀.sim_block 0 s₀ (π₀ s₀) 0 [()] (39, 1) ep₀ epQ₀ (Nat.le_of_eq (M.refl (π₀ s₀))) rfl
         (.cons ⟨trivial, rfl⟩ (.nil _)) with
     | ⟨_, _, st, _, d'⟩ =>
       Nat.not_succ_le_zero 0
         (Nat.le_trans
           (Nat.le_trans
             (Nat.le_of_eq (by decide : 1 = M.d (π₀ (39, 1)) (Viability.iterMap swapQ 1 (π₀ s₀))))
             (Eq.subst (motive := fun x => M.d (π₀ (39, 1)) x ≤ sim₀.α 0 + sim₀.ε) st d'))
           absorb)⟩

end SwitchedDrainWitness

/-! ## The phase witness: a held coarse macro value that no unit step agreeing with it closes -/

namespace PhaseWitness

open SwitchedDrainWitness (M π₀ guardS guardQ floor odd s₀ σ₂ stride_two)

/-! A reserve `x` with a phase `p` (state `(x, p)`). From `(40, 0)` the course is the cycle
`(40, 0) → (39, 1) → (41, 2) → (40, 3) → (40, 0)`: the reading `π₀` is `40` at phases `0` and `3`,
and two steps later it is `41` from phase `0` and `39` from phase `3`. The held coarse macro is
`stepR`, by definition `rootQ` iterated twice (`40 ↔ 41`, `39 ↔ 42`); on the grid of even times the
readings are `40, 41, 40, 41, …`, which `stepR` follows exactly. -/

/-- The change of the reserve at each phase. -/
def kick : Nat → Nat → Nat
  | 0, x => x - 1
  | 1, x => x + 2
  | 2, x => x - 1
  | _, x => x

/-- The next phase, back to `0` after `3`. -/
def nextPh (p : Nat) : Nat := cond (p == 3) 0 (p + 1)

/-- The fine step. -/
def next (s : Nat × Nat) (_ : Unit) : Nat × Nat := (kick s.2 s.1, nextPh s.2)

def P : Process (Nat × Nat) Unit := Viability.disturbed next (fun _ => True)

/-- The course from `(40, 0)`. -/
def cyc : Nat → Nat × Nat
  | 0 => s₀
  | t + 1 => next (cyc t) ()

/-- A unit step: `40 → 39 → 41 → 42 → 40`, identity elsewhere. -/
def rootQ (c : Nat) : Nat :=
  cond (c == 40) 39 (cond (c == 39) 41 (cond (c == 41) 42 (cond (c == 42) 40 c)))

/-- The held coarse macro step: `rootQ` iterated twice (`40 ↔ 41`, `39 ↔ 42`). -/
def stepR : Nat → Nat := Viability.iterMap rootQ 2

def Kg (c : Nat) : Prop := c = 40 ∨ c = 41

/-- Every course from a point of the cycle stays on it, time for time. -/
theorem cyc_trace : ∀ {t : Nat} {s s' : Nat × Nat} {w : List Unit},
    s = cyc t → Trace P s w s' → s' = cyc (t + w.length) :=
  fun ep tr =>
    Viability.epochTrace (E := fun t s => s = cyc t)
      (fun ep step => (And.right step).trans (congrArg (fun v => next v ()) ep)) ep tr

/-- At every time `t`, `cyc t` is one of `(40, 0)`, `(39, 1)`, `(41, 2)` and `(40, 3)`. -/
theorem cyc_cases : ∀ t, cyc t = (40, 0) ∨ cyc t = (39, 1) ∨ cyc t = (41, 2) ∨ cyc t = (40, 3)
  | 0 => .inl rfl
  | t + 1 =>
    match cyc_cases t with
    | .inl e => .inr (.inl (congrArg (fun v => next v ()) e))
    | .inr (.inl e) => .inr (.inr (.inl (congrArg (fun v => next v ()) e)))
    | .inr (.inr (.inl e)) => .inr (.inr (.inr (congrArg (fun v => next v ()) e)))
    | .inr (.inr (.inr e)) => .inl (congrArg (fun v => next v ()) e)

/-- On the cycle the reserve is at least `39`. -/
theorem cyc_floor (t : Nat) : 39 ≤ (cyc t).1 :=
  match cyc_cases t with
  | .inl e => Eq.subst (motive := fun v : Nat × Nat => 39 ≤ v.1) e.symm (Nat.le_succ 39)
  | .inr (.inl e) => Eq.subst (motive := fun v : Nat × Nat => 39 ≤ v.1) e.symm (Nat.le_refl 39)
  | .inr (.inr (.inl e)) =>
    Eq.subst (motive := fun v : Nat × Nat => 39 ≤ v.1) e.symm (Nat.le_succ_of_le (Nat.le_succ 39))
  | .inr (.inr (.inr e)) => Eq.subst (motive := fun v : Nat × Nat => 39 ≤ v.1) e.symm (Nat.le_succ 39)

theorem grid_two : ∀ b : Bool,
    next (next (cond b (41, 2) (40, 0)) ()) () = cond (!b) (41, 2) (40, 0)
  | true => rfl
  | false => rfl

/-- On the grid of even times the course is at `(40, 0)` and `(41, 2)` in turn. -/
theorem cyc_grid : ∀ k, cyc (2 * k) = cond (odd k) (41, 2) (40, 0)
  | 0 => rfl
  | k + 1 => (congrArg (fun v => next (next v ()) ()) (cyc_grid k)).trans (grid_two (odd k))

theorem grid_step_values : ∀ b : Bool,
    stepR (cond b (41, 2) (40, 0)).1 = (cond (!b) (41, 2) (40, 0)).1
  | true => rfl
  | false => rfl

/-- On the grid `stepR` follows the course exactly. -/
theorem grid_step (k : Nat) : stepR (cyc (2 * k)).1 = (cyc (2 * (k + 1))).1 :=
  (congrArg (fun v : Nat × Nat => stepR v.1) (cyc_grid k)).trans
    ((grid_step_values (odd k)).trans (congrArg Prod.fst (cyc_grid (k + 1))).symm)

theorem excursion_values : ∀ b : Bool,
    (cond b (41, 2) (40, 0)).1 - (next (cond b (41, 2) (40, 0)) ()).1 ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.le_refl 1

/-- Inside a block the reading dips at most one below the block start's. -/
theorem grid_excursion (k : Nat) : ∀ i, i < 2 → (cyc (2 * k)).1 - (cyc (2 * k + i)).1 ≤ 1
  | 0, _ => Nat.le_trans (Nat.le_of_eq (sub_eq_zero_of_le (Nat.le_refl (cyc (2 * k)).1))) (Nat.zero_le 1)
  | 1, _ =>
    Eq.subst (motive := fun v : Nat × Nat => v.1 - (next v ()).1 ≤ 1) (cyc_grid k).symm
      (excursion_values (odd k))
  | i + 2, hi => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 i))

/-- `{40, 41}` inside `40 ≤ c` is kept by `stepR`. -/
theorem kgcert : Viability.Certificate (detProcess stepR) guardQ Kg :=
  ⟨fun _ held =>
    match held with
    | .inl e => Nat.le_of_eq e.symm
    | .inr e => Eq.subst (motive := guardQ) e.symm (Nat.le_succ 40),
   fun _ _ _ st held =>
    match held with
    | .inl e => .inr (st.trans ((congrArg stepR e).trans (by decide : stepR 40 = 41)))
    | .inr e => .inl (st.trans ((congrArg stepR e).trans (by decide : stepR 41 = 40)))⟩

/-- The fine process keeps the floor `39` from `(40, 0)`. -/
theorem kept : Viability.Kernel P (fun s => 39 ≤ π₀ s) s₀ :=
  fun _ ⟨_, tr⟩ =>
    Eq.subst (motive := fun v : Nat × Nat => 39 ≤ π₀ v) (cyc_trace (t := 0) rfl tr).symm (cyc_floor _)

/-- The stride-two lax simulation onto the held coarse macro `detProcess stepR`: fine epochs the
cycle point at each time, macro epochs the cycle's reading at the grid time `2 k`, `α = β = id`,
`ε = 0`, `η = 1`. -/
def gridSim : LaxSim P (detProcess stepR) π₀ σ₂ M where
  strict _ := Nat.lt_add_of_pos_right (by decide : 0 < 2)
  Epoch t s := s = cyc t
  EpochQ k q := q = (cyc (2 * k)).1
  epoch_step _ _ _ _ ep step := (And.right step).trans (congrArg (fun v => next v ()) ep)
  epoch_proj _ _ ep := congrArg Prod.fst ep
  α := id
  β := id
  α_mono h := h
  β_mono h := h
  β_ge_id r := Nat.le_refl r
  ε := 0
  η := 1
  sim_block k _ q _ w s' ep epQ _ hlen tr :=
    have e' : s' = cyc (2 * (k + 1)) :=
      (cyc_trace ep tr).trans (congrArg (fun j => cyc (2 * k + j)) (hlen.trans (stride_two k)))
    have eq : stepR q = π₀ s' :=
      ((congrArg stepR epQ).trans (grid_step k)).trans (congrArg Prod.fst e').symm
    ⟨(), stepR q, rfl, (congrArg stepR epQ).trans (grid_step k),
      Nat.le_trans
        (Nat.le_of_eq ((congrArg (fun x => x - π₀ s') eq).trans (sub_eq_zero_of_le (Nat.le_refl _))))
        (Nat.zero_le _)⟩
  excursion k _ q r w₁ _ ep epQ _ hlt tr :=
    Nat.le_trans
      (Eq.subst (motive := fun v : Nat × Nat => q - v.1 ≤ 1) (cyc_trace ep tr).symm
        (Eq.subst (motive := fun x => x - (cyc (2 * k + w₁.length)).1 ≤ 1) epQ.symm
          (grid_excursion k w₁.length (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq (stride_two k))))))
      (Nat.le_add_left 1 r)

/-- **Stride two closes onto the held coarse macro** (`grid_certifies`): `gridSim` with
`K = {40, 41}` inside `40 ≤ c`, `Δ = 0` and the margin `floor` (radius `β 0 + η = 1`) certifies
`39 ≤ x` from `(40, 0)`. -/
theorem grid_certifies : LaxSim.Certifies (fun _ : Unit => gridSim) guardS s₀ :=
  ⟨guardQ, Kg, 0, kgcert, .inl rfl, fun _ => ⟨Nat.le_refl 0, fun q u gq hd => floor q u.1 gq hd, rfl⟩⟩

/-- At stride two, `gridSim` gives both cross bounds. The invariant `Kg` and the floor bound give
the reach margin at `1`, hence the orbit margin at `1`. The cross bounds and reach margin certify
the simulation rebuilt from the restarted orbits, using `Δ = 0`. -/
theorem grid_restart :
    ∃ c : BlockCross P π₀ M σ₂ stepR s₀ id id 0 1,
      OrbitMargin π₀ M stepR guardS s₀ 1 ∧
      LaxSim.Certifies (fun _ : Unit =>
        restartClosedSim P π₀ M (detProcess stepR) gridSim.strict s₀ id id (fun h => h) (fun h => h)
          (fun r => Nat.le_refl r) 0 1 (blockOrbits P π₀ σ₂ stepR s₀) c.blockRestartClosed) guardS s₀ := by
  have cross := gridSim.blockCross stepR (fun _ _ _ step => step) (s₀ := s₀) rfl
  have reach : ReachMargin π₀ M (detProcess stepR) guardS s₀ 1 :=
    fun q u reached near => floor q u.1 (kgcert.kernel (.inl rfl : Kg (π₀ s₀)) q reached) near
  exact ⟨cross, (reachMargin_detProcess_iff π₀ M stepR guardS s₀ 1).mp reach,
    restartClosedSim_certifies P π₀ M (detProcess stepR) gridSim.strict id id
      (fun h => h) (fun h => h) (fun r => Nat.le_refl r) 0 1 _ cross.blockRestartClosed
      (Δ := 0) (Nat.le_refl 0) reach⟩

/-- **No unit step agreeing with the held coarse macro at the start closes**
(`root_unit_never_closes`): for every process `R₁` stepping deterministically by `stepQ`
(`det₁`) with `iterMap stepQ 2 40 = stepR 40 = 41` (`root`, agreement at the start's reading only),
no unit-stride lax simulation onto `R₁` closes in the sense of `LaxSim.UnitCertifiesAt`, at any
radius and with any epochs, gains, slacks and certificate. The course reaches `(40, 3)` at time
`3`; its two-step course to `(39, 1)` has restart defect `iterMap stepQ 2 40 - 39 = 41 - 39 = 2`,
and the start's margin at that radius reaches `(38, 0)`, where `39 ≤ 38` fails. One call of
`LaxSim.UnitCertifiesAt.restart_margin`. -/
theorem root_unit_never_closes {B₁ : Type z} (R₁ : Process Nat B₁) (stepQ : Nat → Nat)
    (det₁ : ∀ c b c', R₁.step c b c' → c' = stepQ c)
    (root : Viability.iterMap stepQ 2 (π₀ s₀) = stepR (π₀ s₀))
    (sim₁ : LaxSim P R₁ π₀ id M) (Δ : Nat) : ¬ sim₁.UnitCertifiesAt guardS s₀ Δ :=
  fun h => Nat.lt_irrefl 38
    (LaxSim.UnitCertifiesAt.restart_margin sim₁ stepQ det₁ h (w := [(), (), ()]) (s := (40, 3))
      (.cons (m := (39, 1)) ⟨trivial, rfl⟩ (.cons (m := (41, 2)) ⟨trivial, rfl⟩
        (.cons (m := (40, 3)) ⟨trivial, rfl⟩ (.nil _))))
      (v := [(), ()]) (s' := (39, 1))
      (.cons (m := (40, 0)) ⟨trivial, rfl⟩ (.cons (m := (39, 1)) ⟨trivial, rfl⟩ (.nil _)))
      (38, 0)
      (Nat.le_trans (by decide : M.d (π₀ (38, 0)) (π₀ s₀) ≤ M.d (π₀ (39, 1)) (stepR (π₀ s₀)))
        (Nat.le_of_eq (congrArg (M.d (π₀ (39, 1))) root.symm))))

/-- **No relational unit macro whose two-step traces from `40` all end at `41` closes**
(`root_relational_never_closes`): for every macro process `R₁` (deterministic or not) whose
traces of length `2` from `π₀ s₀ = 40` all end at `stepR 40 = 41` (`root`), no unit-stride lax
simulation onto `R₁` closes in the sense of `LaxSim.UnitCertifiesAt`, at any radius and with any
epochs, gains, slacks and certificate. `LaxSim.restart_relational` at the two-step course from
`(40, 3)` to `(39, 1)` gives a macro trace of length `2` from `40` ending at a macro state `c`
with `M.d 39 c ≤ Δ`. By `root` it ends at `41`, so `2 ≤ Δ`, and the start's margin at that radius
reaches `(38, 0)`, where `39 ≤ 38` fails. -/
theorem root_relational_never_closes {B₁ : Type z} (R₁ : Process Nat B₁)
    (root : ∀ (wR : List B₁) (c : Nat), wR.length = 2 → Trace R₁ (π₀ s₀) wR c → c = stepR (π₀ s₀))
    (sim₁ : LaxSim P R₁ π₀ id M) (Δ : Nat) : ¬ sim₁.UnitCertifiesAt guardS s₀ Δ :=
  fun h =>
    match h with
    | ⟨_, _, cert, init, absorb, margin, epoch₀⟩ =>
      match LaxSim.restart_relational sim₁ epoch₀ absorb (w := [(), (), ()]) (s := (40, 3))
          (.cons (m := (39, 1)) ⟨trivial, rfl⟩ (.cons (m := (41, 2)) ⟨trivial, rfl⟩
            (.cons (m := (40, 3)) ⟨trivial, rfl⟩ (.nil _))))
          (v := [(), ()]) (s' := (39, 1))
          (.cons (m := (40, 0)) ⟨trivial, rfl⟩ (.cons (m := (39, 1)) ⟨trivial, rfl⟩ (.nil _))) with
      | ⟨wR, c, hl, trR, hd⟩ =>
        Nat.lt_irrefl 38 (margin (π₀ s₀) (38, 0) (cert.within _ init)
          (Nat.le_trans (by decide : M.d (π₀ (38, 0)) (π₀ s₀) ≤ M.d (π₀ (39, 1)) (stepR (π₀ s₀)))
            (Eq.subst (motive := fun x => M.d (π₀ (39, 1)) x ≤ Δ) (root wR c hl trR) hd)))

/-- Every time of the cycle is reached from `(40, 0)` by a course of that length. -/
theorem cyc_reach : ∀ t, ∃ w : List Unit, w.length = t ∧ Trace P s₀ w (cyc t)
  | 0 => ⟨[], rfl, .nil _⟩
  | t + 1 =>
    match cyc_reach t with
    | ⟨w, hw, tr⟩ =>
      ⟨w ++ [()], (ListTests.length_append w [()]).trans (congrArg (· + 1) hw),
        trace_append_iff.mpr ⟨cyc t, tr, .cons ⟨trivial, rfl⟩ (.nil _)⟩⟩

private theorem le_of_sub_le_zero {a b : Nat} (h : a - b ≤ 0) : a ≤ b :=
  Nat.le_trans (CoreHelpers.le_sub_add_nat a b)
    (Nat.le_trans (Nat.add_le_add_right h b) (Nat.le_of_eq (Nat.zero_add b)))

private theorem le_of_sub_le_one {a b : Nat} (h : a - b ≤ 1) : a ≤ b + 1 :=
  Nat.le_trans (CoreHelpers.le_sub_add_nat a b)
    (Nat.le_trans (Nat.add_le_add_right h b) (Nat.le_of_eq (Nat.add_comm 1 b)))

/-- **No step agreeing with the held coarse macro at the start closes in the path class pinned to
its iterates, at any stride** (`root_iter_never_closes`): for every `stepQ` with
`iterMap stepQ 2 40 = 41` (`root`), `IterCertifies P π₀ M stepQ n guardS s₀ Δ` fails for every
stride `n + 1` and radius `Δ`. By `iterCertifies_iff_tube` a closing gives a reading tube and an
orbit margin at some `D`, with orbit points `o t = iterMap stepQ t 40`. The margin at `(38, 0)`
excludes `2 ≤ D`. At `D = 1` the tube at time `1` and the margin at `o 1 - 1` give `stepQ 40 = 40`,
against `root`. At `D = 0` the tube and the margin give `stepQ 40 = 39`, so `stepQ 39 = 41`, and
`o 3` is `39` or `40`: at `39` the tube fails at time `4`, at `40` it fails at time `5`. So on this
witness, for every such step, no radius has both a reading tube of its orbit from `π s₀` and the
orbit margin (`iterCertifies_iff_tube`), apart from any restart; at `D ≥ 2` the tube may hold (argued,
not stated in Lean: it does for `rootQ` at `D = 2`) but the margin reaches `(38, 0)`. -/
theorem root_iter_never_closes (stepQ : Nat → Nat) (root : Viability.iterMap stepQ 2 40 = 41)
    (n Δ : Nat) : ¬ IterCertifies P π₀ M stepQ n guardS s₀ Δ :=
  fun hc =>
    match (iterCertifies_iff_tube P π₀ M stepQ n guardS s₀).mp ⟨Δ, hc⟩ with
    | ⟨D, tube, margin⟩ =>
      have upper : ∀ t, Viability.iterMap stepQ t 40 - (cyc t).1 ≤ D := fun t =>
        match cyc_reach t with
        | ⟨w, hw, tr⟩ =>
          Eq.subst (motive := fun i => Viability.iterMap stepQ i 40 - (cyc t).1 ≤ D) hw
            (tube w (cyc t) tr)
      match D, upper, margin with
      | 0, upper, margin =>
        have lower : ∀ t, 39 ≤ Viability.iterMap stepQ t 40 := fun t =>
          margin t (Viability.iterMap stepQ t 40, 0) (Nat.le_of_eq (sub_eq_zero_of_le (Nat.le_refl _)))
        have o1 : stepQ 40 = 39 := Nat.le_antisymm (le_of_sub_le_zero (upper 1)) (lower 1)
        have s39 : stepQ 39 = 41 := (congrArg stepQ o1).symm.trans root
        have up4 : stepQ (Viability.iterMap stepQ 3 40) ≤ 40 := le_of_sub_le_zero (upper 4)
        match Nat.lt_or_ge 39 (Viability.iterMap stepQ 3 40) with
        | .inl lt =>
          have e3 : Viability.iterMap stepQ 3 40 = 40 :=
            Nat.le_antisymm (le_of_sub_le_zero (upper 3)) lt
          have o4 : Viability.iterMap stepQ 4 40 = 39 :=
            (congrArg stepQ e3).trans o1
          have up5 : stepQ (Viability.iterMap stepQ 4 40) ≤ 39 := le_of_sub_le_zero (upper 5)
          Nat.lt_irrefl 39
            (Nat.le_trans (Nat.le_succ 40)
              (Eq.subst (motive := fun x => x ≤ 39) s39
                (Eq.subst (motive := fun x => stepQ x ≤ 39) o4 up5)))
        | .inr ge =>
          have e3 : Viability.iterMap stepQ 3 40 = 39 := Nat.le_antisymm ge (lower 3)
          Nat.lt_irrefl 40
            (Eq.subst (motive := fun x => x ≤ 40) s39
              (Eq.subst (motive := fun x => stepQ x ≤ 40) e3 up4))
      | 1, upper, margin =>
        have l : 39 ≤ stepQ 40 - 1 :=
          margin 1 (stepQ 40 - 1, 0) (SwitchedDrainWitness.sub_pred_le (stepQ 40))
        have pos : 1 ≤ stepQ 40 :=
          Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 38) l) (Nat.sub_le (stepQ 40) 1)
        have o1 : stepQ 40 = 40 :=
          Nat.le_antisymm (le_of_sub_le_one (upper 1))
            (Nat.le_trans (Nat.succ_le_succ l) (Nat.le_of_eq (Naturals.sub_add_cancel pos)))
        absurd (o1.symm.trans ((congrArg stepQ o1).symm.trans root)) (by decide : (40 : Nat) ≠ 41)
      | D + 2, _, margin => Nat.lt_irrefl 38 (margin 0 (38, 0) (Nat.le_add_left 2 D))

/-- **Stride two closes onto `detProcess stepR`, unit stride cannot close onto `detProcess rootQ`,
and unit stride closes onto the constant floor step `39`** (`stride_needed_for_macro`): `gridSim`
certifies at stride two onto `detProcess stepR` (`grid_certifies`); no unit-stride lax simulation
onto `detProcess rootQ`, whose step iterated twice is `stepR` by definition, closes at any radius
(`root_unit_never_closes`, which needs agreement with `stepR` only at `40`); and the constant
floor step `39`, iterated twice sending `40` to `39` rather than to `stepR 40 = 41`, closes at unit
stride at radius `0` (`LaxSim.floor_unitCertifies` with `kept`). -/
theorem stride_needed_for_macro :
    LaxSim.Certifies (fun _ : Unit => gridSim) guardS s₀ ∧
    (∀ (Δ : Nat) (sim₁ : LaxSim P (detProcess rootQ) π₀ id M), ¬ sim₁.UnitCertifiesAt guardS s₀ Δ) ∧
    (LaxSim.floorSim P π₀ 39 s₀ kept).UnitCertifiesAt guardS s₀ 0 :=
  ⟨grid_certifies,
   fun Δ sim₁ => root_unit_never_closes (detProcess rootQ) rootQ (fun _ _ _ st => st) rfl sim₁ Δ,
   LaxSim.floor_unitCertifies P π₀ 39 kept (fun _ h => h)⟩

end PhaseWitness

end Becoming
