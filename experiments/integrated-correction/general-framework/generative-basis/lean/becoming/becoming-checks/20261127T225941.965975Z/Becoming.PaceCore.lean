import Becoming.Capture
import Becoming.Mechanism

/-!
# Pace core: two-level courses, rigidity, reading steps, and held stretches (`Becoming.PaceCore`)

AI-written (Explanatory Compression Wave 4 / ECW4, 28 November 2026). Pure `Init` + `Becoming`
core module (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`).

Factors the `Identification`-free, `IdentificationRuns`-free, `SeekingRuns`-free core of
`Becoming.Pace` (importing only `Becoming.Capture` and `Becoming.Mechanism`) under the exact
original namespaces (`Becoming.Law`, `Becoming.Pace`, `Becoming.Pace.Copying`, `Becoming.Switching`):

* `Becoming.Law.Reachable.back`;
* Two-level course definitions and step laws (`Pace.turn`, `Pace.step`, `Pace.paced`,
  `Pace.heldCourse`, `Pace.paced_count`, `Pace.paced_run`, `Pace.paced_zero`, `Pace.paced_succ`);
* Region invariance (`Pace.stays`, `Pace.stays_turned`);
* Rigid rules that never read (`Pace.rule_kept`, `Pace.never_reads_course`, `Pace.rule_unreached`,
  `Pace.never_reads_lost`, `Pace.never_reads_merged`, `Pace.never_reads_loses`,
  `Pace.turn_byRule`, `Pace.byRule_reabsorbed`);
* Reading steps and pool reading (`Pace.rule_until_reading`, `Pace.rule_alike_until_reading`,
  `Pace.rule_at_reading`, `Pace.rule_through_pool`);
* Witnesses (`Pace.Copying.{fast, slow, rule_parts}`,
  `Switching.{fast, slow, fixed_loses, back_at_four, changing_regains}`);
* Held-rule stretches (`Pace.paced_stretch`, `Pace.paced_held`).

So `Becoming.RuleCapture` and downstream capture modules compile on `Becoming.PaceCore` without
pulling `Becoming.Identification`, `Becoming.IdentificationRuns`, or `Becoming.SeekingRuns`.
No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

open Generative

universe u v w u' v'

/-- **Reachable at `n + k` steps, reachable at `n` steps.** The positive form of `Branching.lost_stays`,
which is its contrapositive. -/
theorem Law.Reachable.back {S : Type u} {next : S → S} {n : Nat} {s : S} :
    ∀ k, Law.Reachable next (n + k) s → Law.Reachable next n s
  | 0, reach => reach
  | k + 1, reach => Law.Reachable.back k reach.earlier

namespace Law

variable {S : Type u} {R : Type v}

/-- **Perturbing the state alone is re-absorbed.** Where the next configuration depends on the
rule and not on the state, two configurations with the same rule have the same orbit from the
next step on: the instance of `Law.reabsorbed` (`Becoming.Mechanism`) with the rule as the
projection. -/
theorem perturbation_reabsorbed {next : S × R → S × R} (byRule : ∀ x x' g, next (x, g) = next (x', g))
    (x x' : S) (g : R) : ∀ n, orbit next (x, g) (n + 1) = orbit next (x', g) (n + 1) :=
  reabsorbed (π := Prod.snd)
    (fun s s' same => (byRule s.1 s'.1 s.2).trans (congrArg (fun h => next (s'.1, h)) same)) rfl

end Law

namespace Pace

variable {S : Type u} {R : Type v} {O : Type w}

/-! ## The two-level course -/

/-- One step of the two levels: the fast configuration steps by the rule; the rule changes by `h`
where the step reads and is kept elsewhere. -/
def turn (f : S → R → S) (h : S → R → R) : Bool → S × R → S × R
  | true, p => (f p.1 p.2, h p.1 p.2)
  | false, p => (f p.1 p.2, p.2)

/-- The law of change of the two levels on the fast configuration, the rule and the step count:
one `turn`, reading where `reads` is true at the step count. -/
def step (f : S → R → S) (h : S → R → R) (reads : Nat → Bool) (p : S × R × Nat) : S × R × Nat :=
  ((turn f h (reads p.2.2) (p.1, p.2.1)).1, (turn f h (reads p.2.2) (p.1, p.2.1)).2, p.2.2 + 1)

/-- The two-level course from `c`: the fast configuration and the rule at each step of the run of
`step` from `c` at step count `0`. -/
def paced (f : S → R → S) (h : S → R → R) (reads : Nat → Bool) (c : S × R) (t : Nat) : S × R :=
  (((Law.run (step f h reads) (c.1, c.2, 0)).state t).1,
    ((Law.run (step f h reads) (c.1, c.2, 0)).state t).2.1)

/-- The course a rule generates where it is held from the fast configuration `x`, read through
`o`: the run of the law the held rule gives. -/
def heldCourse (f : S → R → S) (g : R) (o : S → O) (x : S) (t : Nat) : O :=
  o ((Law.run (fun y => f y g) x).state t)

variable {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}

/-- The step count of the run is the step. -/
theorem paced_count (c : S × R) :
    ∀ t, ((Law.run (step f h reads) (c.1, c.2, 0)).state t).2.2 = t
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (paced_count c t)

/-- **The run of the two levels.** At step `t` the run of `step` holds the two-level course and
the step count `t`. -/
theorem paced_run (c : S × R) (t : Nat) :
    (Law.run (step f h reads) (c.1, c.2, 0)).state t =
      ((paced f h reads c t).1, (paced f h reads c t).2, t) :=
  congrArg (fun n => (((Law.run (step f h reads) (c.1, c.2, 0)).state t).1,
    ((Law.run (step f h reads) (c.1, c.2, 0)).state t).2.1, n)) (paced_count c t)

/-- The two-level course starts at `c`. -/
theorem paced_zero (c : S × R) : paced f h reads c 0 = c := rfl

/-- **The two-level course steps by one turn**, reading where `reads` is true at the step. -/
theorem paced_succ (c : S × R) (t : Nat) :
    paced f h reads c (t + 1) = turn f h (reads t) (paced f h reads c t) :=
  congrArg (fun n => ((turn f h (reads n) (paced f h reads c t)).1,
    (turn f h (reads n) (paced f h reads c t)).2)) (paced_count c t)

/-! ## Regions the step keeps -/

/-- **A region the step keeps holds from where it holds on.** Where every step of the two levels
keeps a region of the fast configuration, the rule and the step count, the run of the step, in
the region at step `t`, is in it at every later step: the region is closed under the law
(`Invariant`), the run reaches each later state from each earlier one (`Run.reach`), and a closed
region holds what is reached (`Invariant.reach`, by `reach_iff_withinClosure`). -/
theorem stays {I : S × R × Nat → Prop} (closed : ∀ p, I p → I (step f h reads p)) (c : S × R)
    {t : Nat} (holds : I ((Law.run (step f h reads) (c.1, c.2, 0)).state t)) (k : Nat) :
    I ((Law.run (step f h reads) (c.1, c.2, 0)).state (t + k)) :=
  Invariant.reach (P := Law.process (step f h reads))
    (fun p _ _ stepped held => Eq.subst (motive := I) stepped.symm (closed p held))
    ((Law.run (step f h reads) (c.1, c.2, 0)).reach t k) holds

/-- **A region of the two levels every turn keeps holds from where it holds on**, reading or not:
`stays`, read on the fast configuration and the rule. -/
theorem stays_turned {Q : S × R → Prop} (closed : ∀ b p, Q p → Q (turn f h b p)) (c : S × R)
    {t : Nat} (holds : Q (paced f h reads c t)) (k : Nat) : Q (paced f h reads c (t + k)) :=
  stays (I := fun p => Q (p.1, p.2.1)) (fun p held => closed (reads p.2.2) (p.1, p.2.1) held) c
    holds k

/-! ## A rule that never reads -/

/-- **A rule that never reads is kept at every step.** -/
theorem rule_kept (never : ∀ t, reads t = false) (c : S × R) :
    ∀ t, (paced f h reads c t).2 = c.2
  | 0 => rfl
  | t + 1 => by
    rw [paced_succ, never t]
    exact rule_kept never c t

/-- **Under a rule that never reads, the fast level is the orbit of the one law the rule
gives.** -/
theorem never_reads_course (never : ∀ t, reads t = false) (c : S × R) :
    ∀ t, paced f h reads c t = (Law.orbit (fun y => f y c.2) c.1 t, c.2)
  | 0 => rfl
  | t + 1 => by
    rw [paced_succ, never t, never_reads_course never c t]
    rfl

/-- **Nothing the fast level meets reaches a rule that never reads.** Two courses from one rule,
whatever their fast configurations, have the same rule at every step. -/
theorem rule_unreached (never : ∀ t, reads t = false) (x x' : S) (g : R) (t : Nat) :
    (paced f h reads (x, g) t).2 = (paced f h reads (x', g) t).2 :=
  (rule_kept never (x, g) t).trans (rule_kept never (x', g) t).symm

/-- **Under a rule that never reads, a fast configuration lost stays lost.** A configuration the
law of the rule cannot give in `n` steps is the fast configuration of no course from that rule at
any step from `n` on (`Branching.lost_stays`). -/
theorem never_reads_lost (never : ∀ t, reads t = false) {g : R} {n : Nat} {s : S}
    (lost : ¬ Law.Reachable (fun y => f y g) n s) (k : Nat) (x : S) :
    (paced f h reads (x, g) (n + k)).1 ≠ s := fun at_s =>
  Branching.lost_stays lost k (Law.reachable_iff.mpr ⟨x, (congrArg Prod.fst (never_reads_course never (x, g) (n + k))).symm.trans at_s⟩)

/-- **Under a rule that never reads, configurations merged stay merged.** Two fast configurations
the rule's law takes to one give the same two-level course from the next step on
(`Law.merged_stays`). -/
theorem never_reads_merged (never : ∀ t, reads t = false) {g : R} {x x' : S}
    (merged : f x g = f x' g) (t : Nat) :
    paced f h reads (x, g) (t + 1) = paced f h reads (x', g) (t + 1) :=
  (never_reads_course never (x, g) (t + 1)).trans
    ((congrArg (fun z => (z, g)) (Law.merged_stays (next := fun y => f y g) merged t)).trans
      (never_reads_course never (x', g) (t + 1)).symm)

/-- **A rule that never reads loses what it merges.** Within finitely many fast configurations,
where the rule's law merges two of them, not every fast configuration is that of some course from
the rule at any step from the list's length on (`Law.Merges.loses`, `Law.Reachable.back`). -/
theorem never_reads_loses (never : ∀ t, reads t = false) {g : R}
    (merges : Law.Merges (fun y => f y g)) {all : List S} (every : ∀ s, s ∈ all) (k : Nat) :
    ¬ ∀ s, ∃ x, (paced f h reads (x, g) (all.length + k)).1 = s := fun onto =>
  Law.Merges.loses merges every fun s =>
    match onto s with
    | ⟨x, at_s⟩ => Law.Reachable.back k (Law.reachable_iff.mpr
        ⟨x, (congrArg Prod.fst (never_reads_course never (x, g) (all.length + k))).symm.trans at_s⟩)

/-- Where neither level's step reads the fast configuration, one turn does not either. -/
theorem turn_byRule (fast : ∀ x x' g, f x g = f x' g) (slow : ∀ x x' g, h x g = h x' g) :
    ∀ (b : Bool) (x x' : S) (g : R), turn f h b (x, g) = turn f h b (x', g)
  | true, x, x', g => by
    show (f x g, h x g) = (f x' g, h x' g)
    rw [fast x x' g, slow x x' g]
  | false, x, x', g => by
    show (f x g, g) = (f x' g, g)
    rw [fast x x' g]

/-- **Where neither level's step reads the fast configuration, a fast perturbation is re-absorbed
at the next step.** Two runs of the two levels from one rule are one from the next step on: the
instance of `Law.perturbation_reabsorbed` (`Becoming.PaceCore`, from `Law.reabsorbed` in
`Becoming.Mechanism`) with the rule and the step count as
the rule of that law. -/
theorem byRule_reabsorbed (fast : ∀ x x' g, f x g = f x' g) (slow : ∀ x x' g, h x g = h x' g)
    (x x' : S) (g : R) (n : Nat) :
    (Law.run (step f h reads) (x, g, 0)).state (n + 1) =
      (Law.run (step f h reads) (x', g, 0)).state (n + 1) :=
  Law.perturbation_reabsorbed (next := step f h reads)
    (fun x x' gt => congrArg (fun p : S × R => (p.1, p.2, gt.2 + 1))
      (turn_byRule fast slow (reads gt.2) x x' gt.1))
    x x' (g, 0) n

/-! ## A fast difference reaches the rule only at a reading step -/

/-- **Up to and including the first reading step, the rule is the one at the start.** -/
theorem rule_until_reading {r : Nat} (before : ∀ u, u < r → reads u = false) (c : S × R) :
    ∀ t, t ≤ r → (paced f h reads c t).2 = c.2 := fun t le =>
  have kept := stays (I := fun p => p.2.2 ≤ r → p.2.1 = c.2)
    (fun p held next => Eq.subst (motive := fun b => (turn f h b (p.1, p.2.1)).2 = c.2)
      (before p.2.2 next).symm (held (Nat.le_of_succ_le next)))
    c (t := 0) (fun _ => rfl) t
  (Eq.subst (motive := fun n => ((Law.run (step f h reads) (c.1, c.2, 0)).state n).2.2 ≤ r →
      ((Law.run (step f h reads) (c.1, c.2, 0)).state n).2.1 = c.2) (Nat.zero_add t) kept)
    (Eq.subst (motive := fun n => n ≤ r) (paced_count c t).symm le)

/-- **A fast difference does not reach the rule before the first reading step has passed.** Two
courses from one rule, whatever their fast configurations, have the same rule at every step up to
and including the first reading step. -/
theorem rule_alike_until_reading {r : Nat} (before : ∀ u, u < r → reads u = false)
    (x x' : S) (g : R) {t : Nat} (le : t ≤ r) :
    (paced f h reads (x, g) t).2 = (paced f h reads (x', g) t).2 :=
  (rule_until_reading before (x, g) t le).trans (rule_until_reading before (x', g) t le).symm

/-- **At a reading step, the next rule is what `h` gives from the fast configuration there.** -/
theorem rule_at_reading {r : Nat} (at_r : reads r = true) (c : S × R) :
    (paced f h reads c (r + 1)).2 = h (paced f h reads c r).1 (paced f h reads c r).2 := by
  rw [paced_succ, at_r]
  rfl

/-- **Reading through what is heard together, at the times of reading.** Where the rule reads the
fast configuration only through what a pool reads of it (`h x g = H (read x) g`), two courses with
one rule at a reading step, whose fast configurations the pool reads alike there, have one rule
after it; so rules part across a reading step only where what the pool reads parts. Between
reading steps no fast difference reaches the rule (`rule_alike_until_reading`). -/
theorem rule_through_pool {read : S → O} {H : O → R → R} (through : ∀ x g, h x g = H (read x) g)
    {r : Nat} (at_r : reads r = true) {c c' : S × R}
    (rule : (paced f h reads c r).2 = (paced f h reads c' r).2)
    (heard : read (paced f h reads c r).1 = read (paced f h reads c' r).1) :
    (paced f h reads c (r + 1)).2 = (paced f h reads c' (r + 1)).2 :=
  (rule_at_reading at_r c).trans ((through _ _).trans
    ((congr (congrArg H heard) rule).trans ((through _ _).symm.trans (rule_at_reading at_r c').symm)))

end Pace

/-! ## Witness: the reading step is exact

The fast level stays; the rule copies the fast configuration at every reading step. -/

namespace Pace.Copying

/-- The fast configuration stays. -/
def fast (x _ : Bool) : Bool := x

/-- The rule copies the fast configuration. -/
def slow (x _ : Bool) : Bool := x

/-- **The reading step is exact.** Reading at every step, two courses with one rule at the start
and different fast configurations have the same rule at step `0` and part in their rule at step
`1`, the step after the first reading step. -/
theorem rule_parts :
    (Pace.paced fast slow (fun _ => true) (true, false) 0).2 =
        (Pace.paced fast slow (fun _ => true) (false, false) 0).2 ∧
      (Pace.paced fast slow (fun _ => true) (true, false) 1).2 ≠
        (Pace.paced fast slow (fun _ => true) (false, false) 1).2 :=
  ⟨rfl, fun same => Bool.noConfusion (same : true = false)⟩

end Pace.Copying

/-! ## Witness: regaining needs a change of rule

The fast level takes the rule's value; the rule, at every step, reads the fast configuration and
takes the other value. -/

namespace Switching

/-- The fast configuration takes the rule's value. -/
def fast (_ g : Bool) : Bool := g

/-- The rule takes the value the fast configuration does not have. -/
def slow (x _ : Bool) : Bool := !x

/-- **Each fixed rule loses a configuration from the first step on.** No run of the law the rule
`true` gives is at `false` at any step from the first on, and no run of the law the rule `false`
gives is at `true` (`Branching.lost_stays`). -/
theorem fixed_loses (k : Nat) (x : Bool) :
    (Law.run (fun x => fast x true) x).state (1 + k) ≠ false ∧
      (Law.run (fun x => fast x false) x).state (1 + k) ≠ true :=
  ⟨fun at_false =>
    Branching.lost_stays (fun r => let ⟨_, at_1⟩ := Law.reachable_iff.mp r; Bool.noConfusion (at_1 : true = false)) k
      (Law.reachable_iff.mpr ⟨x, at_false⟩),
   fun at_true =>
    Branching.lost_stays (fun r => let ⟨_, at_1⟩ := Law.reachable_iff.mp r; Bool.noConfusion (at_1 : false = true)) k
      (Law.reachable_iff.mpr ⟨x, at_true⟩)⟩

/-- The course whose rule reads the fast level at every step comes back after four steps. -/
theorem back_at_four :
    ∀ k, Pace.paced fast slow (fun _ => true) (true, true) (4 * k) = (true, true)
  | 0 => rfl
  | k + 1 => by
    show Pace.paced fast slow (fun _ => true) (true, true) (4 * k + 1 + 1 + 1 + 1) = _
    rw [Pace.paced_succ, Pace.paced_succ, Pace.paced_succ, Pace.paced_succ, back_at_four k]
    rfl

/-- **A rule that changes regains what each fixed rule loses.** The course whose rule reads the
fast level takes the fast configuration `true` at every step `4k` and `false` at every step
`4k + 2`: both, at arbitrarily late steps. -/
theorem changing_regains (k : Nat) :
    (Pace.paced fast slow (fun _ => true) (true, true) (4 * k)).1 = true ∧
      (Pace.paced fast slow (fun _ => true) (true, true) (4 * k + 2)).1 = false :=
  ⟨congrArg Prod.fst (back_at_four k), by
    show (Pace.paced fast slow (fun _ => true) (true, true) (4 * k + 1 + 1)).1 = false
    rw [Pace.paced_succ, Pace.paced_succ, back_at_four k]
    rfl⟩

end Switching

namespace Pace

variable {S : Type u} {R : Type v} {O : Type w}
variable {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}

/-! ## Held rules and their courses -/

/-- **Over a stretch on which the rule is not read, the fast level is the orbit of the law the held
rule gives.** -/
theorem paced_stretch {c : S × R} {a k : Nat} (held : ∀ j, j < k → reads (a + j) = false) :
    ∀ j, j ≤ k → paced f h reads c (a + j) =
      (Law.orbit (fun y => f y (paced f h reads c a).2) (paced f h reads c a).1 j,
        (paced f h reads c a).2)
  | 0, _ => rfl
  | j + 1, le => by
    rw [show a + (j + 1) = a + j + 1 from rfl, paced_succ, paced_stretch held j (Nat.le_of_succ_le le),
      held j (Nat.lt_of_succ_le le)]
    rfl

/-- **Under a rule that never reads, the course read through a map is the course the held rule
generates.** -/
theorem paced_held (never : ∀ t, reads t = false) (o : S → O) (c : S × R) (t : Nat) :
    o (paced f h reads c t).1 = heldCourse f c.2 o c.1 t :=
  congrArg (fun p => o p.1) (never_reads_course never c t)

end Pace

end Becoming
