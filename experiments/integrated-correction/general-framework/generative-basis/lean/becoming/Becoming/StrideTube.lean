import Becoming.LaxCoarsening
import Becoming.FamilyLaxViability

/-!
# The reading tube: path closings along the iterates of a held step, at every stride

Fix a fine process `P`, a start `s₀`, a guard `G`, a reading `π`, a slack distance `M` and a macro
step `stepQ : Q → Q`. The class `IterCertifies P π M stepQ n G s₀ Δ` holds the path closings
(`PathLaxSim.CertifiesAt`) at block stride `σ k = (n + 1) k` onto `stepQ` iterated `n + 1` times
(`detProcess`), whose path inside a block is the iterates of `stepQ` (`sim.mid q i =
iterMap stepQ i q` for `i ≤ n`); the epochs, the gains, the certificate and the radius are free.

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
  lies within `β Δ + η` of the orbit at its own time (`tiedSet_tube`). Under transfer to every
  stride (`PathLaxSim.certifiesAt_every_stride`) the guard-facing margin radius `β Δ + η` is
  unchanged: the closing built at stride `m + 1` has radius `D = β Δ + η` and margin radius
  `D + 0`. The block-start radius becomes `β Δ + η`. It rises when `Δ ≤ β Δ + η`, as for every
  `LaxSim.toPath` by `β_ge_id`; a `PathLaxSim` has no such field, so in general it may fall. On
  the witness below that rise cannot be avoided at `0` (`SwitchedDrainWitness.swap_unit_path`,
  second half).
* **The class is not empty:** every coarsening `LaxSim.coarsen stepQ det n` has `σ k = (n + 1) k`,
  the macro `detProcess (iterMap stepQ (n + 1))` and `mid q i := iterMap stepQ i q`, so a closing of
  it meets `IterCertifies`' mid clause by `rfl` (said here, not stated as a theorem).
* **The restart law** (`LaxSim.unit_step`, one call of `LaxSim.unit_chain` at a one-letter trace):
  for a lax simulation at unit stride whose macro is the deterministic step `stepQ`, a fine step
  from `s` within `r` of a macro state `q` (both in their epochs at `t`) ends within `α r + ε` of
  `stepQ q`. Through `epoch_proj` (`q := π s`, `r := 0`) the macro must restart from every fine
  reading the course passes through: the one-step restart defect `M.d (π s') (stepQ (π s))` is at
  most `α 0 + ε` (`LaxSim.unit_restart_defect`), and at most `Δ` along the reach of a unit-stride
  closing at `Δ` (`LaxSim.UnitCertifiesAt.restart_defect`). The restart law's route uses
  `epoch_proj`, which a path simulation lacks. On the witness a path closing is not bound by it:
  `SwitchedDrainWitness.swap_unit_path` gives a unit-stride path closing at `1`, while the course
  from `(40, 0)` passes the step `(39, 1) → (40, 2)`, whose restart defect is `2`.
* **The witness** (`SwitchedDrainWitness`, member `true`, with the held fine step `swapQ` exchanging
  `39` and `42`, whose square is the macro `R` there (`R_square`)): at stride two `sim true`
  certifies (`stride_needed_for_swap_step`); no unit-stride lax simulation onto any process
  stepping by `swapQ` closes, in the sense of `LaxSim.UnitCertifiesAt`, at any radius and with any
  epochs and gains
  (`swap_unit_never_closes`: restarting from the reading `39` at time `1` sends the macro to `42`,
  two above the next reading `40`). So for the held fine step `swapQ` a coarser stride is needed
  in the lax class. Beside it, with the identity as the fine step (the other square root of `R`),
  the unit stride closes (`narrow_unit_certifies`, the third conjunct of
  `stride_needed_for_swap_step`): with the coarse macro `R` held, the stride is not needed on this
  witness. In the path class `swapQ` closes at unit stride at block-start radius `1`, and no unit
  path closing onto `swapQ` has radius `0` (`swap_unit_path`).

Of the two routes row CL2 left open, the path-margin route is settled by the characterization; the
reachable-set route is settled in the path class only (`tiedSet`, the time-exact reach epochs of
`tubeSim`); in the lax class this module gives the restart law and one witness, and an iff there
stays open.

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
block's end `sim_block` gives a macro step, which `det` sends to the next orbit point, within
`α Δ + ε ≤ Δ` of the fine state, which is in its epoch at `σ (k + 1)`: a new block start. The proof
follows `PathLaxSim.blockSet_invariant`. -/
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
radius becomes `β Δ + η`; it rises when `Δ ≤ β Δ + η`, as for every `LaxSim.toPath` by `β_ge_id`,
and `PathLaxSim` has no such field. The witness shows this rise cannot be avoided at `0`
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
the one-step restart defect `M.d (π s') (stepQ (π s))` of a fine step from `s` in its epoch is at
most `α 0 + ε`. `LaxSim.unit_step` at `q := π s` (in the macro epoch by `epoch_proj`) and
`r := 0`. -/
theorem LaxSim.unit_restart_defect (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {t : Nat} {s s' : S} {a : A}
    (ep : sim.Epoch t s) (step : P.step s a s') : M.d (π s') (stepQ (π s)) ≤ sim.α 0 + sim.ε :=
  sim.unit_step stepQ det ep (sim.epoch_proj t s ep) (Nat.le_of_eq (M.refl (π s))) step

/-- **Along the reach of a unit-stride closing at `Δ` the restart defect is at most `Δ`**
(`LaxSim.UnitCertifiesAt.restart_defect`): a fine step from a state reached from `s₀` has
`M.d (π s') (stepQ (π s)) ≤ Δ`. The start's epoch carried along the trace, then
`LaxSim.unit_restart_defect`, with `α 0 ≤ α Δ` and absorption. -/
theorem LaxSim.UnitCertifiesAt.restart_defect (sim : LaxSim P R π id M) (stepQ : Q → Q)
    (det : ∀ q b q', R.step q b q' → q' = stepQ q) {G : S → Prop} {s₀ : S} {Δ : Nat}
    (h : sim.UnitCertifiesAt G s₀ Δ) :
    ∀ (w : List A) (s s' : S) (a : A), Trace P s₀ w s → P.step s a s' → M.d (π s') (stepQ (π s)) ≤ Δ :=
  fun w s _ _ tr step =>
    match h with
    | ⟨_, _, _, _, absorb, _, epoch₀⟩ =>
      Nat.le_trans
        (sim.unit_restart_defect stepQ det
          (Eq.subst (motive := fun j => sim.Epoch j s) (Nat.zero_add w.length)
            (sim.epoch_trace epoch₀ tr))
          step)
        (Nat.le_trans (Nat.add_le_add_right (sim.α_mono (Nat.zero_le Δ)) sim.ε) absorb)

end Tube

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

/-- **The macro `R` is `swapQ` squared**, everywhere (`R_square`). -/
theorem R_square : ∀ c b c', R.step c b c' → c' = Viability.iterMap swapQ 2 c :=
  fun c _ _ st => st.2.trans (swapQ_swapQ c).symm

/-- The orbit of `swapQ` from `40` is constant. -/
theorem orbit_swap : ∀ t, Viability.iterMap swapQ t 40 = 40
  | 0 => rfl
  | t + 1 => orbit_swap t

/-- **No unit-stride lax simulation onto a process stepping by `swapQ` closes** for member `true`,
at any radius and with any epochs, gains and certificate (`swap_unit_never_closes`): the course
`(40, 0) → (39, 1) → (40, 2)` has restart defect `swapQ 39 - 40 = 2`, so a closing at `Δ` has
`2 ≤ Δ` (`LaxSim.UnitCertifiesAt.restart_defect`); its margin at the start's reading `40` then
gives `39 ≤ 38` at `(38, 0)`. -/
theorem swap_unit_never_closes {B₁ : Type z} (R₁ : Process Nat B₁)
    (det₁ : ∀ c b c', R₁.step c b c' → c' = swapQ c) (sim₁ : LaxSim (P true) R₁ π₀ id M) (Δ : Nat) :
    ¬ sim₁.UnitCertifiesAt guardS s₀ Δ :=
  fun h =>
    have two : 2 ≤ Δ :=
      Nat.le_trans (Nat.le_of_eq (by decide : 2 = M.d (π₀ (40, 2)) (swapQ (π₀ (39, 1)))))
        (LaxSim.UnitCertifiesAt.restart_defect sim₁ swapQ det₁ h [()] (39, 1) (40, 2) ()
          (.cons ⟨trivial, rfl⟩ (.nil _)) ⟨trivial, rfl⟩)
    match h with
    | ⟨_, _, cert, init, _, margin, _⟩ =>
      Nat.lt_irrefl 38 (margin (π₀ s₀) (38, 0) (cert.within _ init)
        (Nat.le_trans (Nat.le_of_eq (by decide : M.d (π₀ (38, 0)) (π₀ s₀) = 2)) two))

/-- **For the held fine step `swapQ`, stride two closes in the lax class; with the identity, the
other square root of `R`, the unit stride closes** (`stride_needed_for_swap_step`): `R` is `swapQ`
squared (`R_square`); `sim true` certifies at stride two with the data of `uniform`; and
`narrowSim` certifies at unit stride (`narrow_unit_certifies`). With `swap_unit_never_closes`: a
coarser stride is needed for the held fine step `swapQ`, and not for the coarse macro `R` held. -/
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

end Becoming
