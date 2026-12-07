import Becoming.IdleRemoval

/-!
# One end whatever the order

Newman's lemma: if rewriting is well founded and each one-step fork can rejoin,
any two finite paths from one start can rejoin. With decidable steps and a complete
finite list of possible successors at each state, every start has a unique irreducible
end. A strictly decreasing natural rank bounds the time any schedule needs to reach it.

On the WT Indian reading (§§B.15, E), Pāṇini's Aṣṭādhyāyī 1.4.2 and the Kāśikāvṛtti
ad loc. address competing rules by prescribing precedence. The split into distinct
irreducibles models the conflict where selecting one outcome requires a choice. In the
four-form example where the branches rejoin, either first rule yields the same outcome.
`Becoming.OrderNormal` reads the endpoint law on arbitrary distinct stretches and the six
stock `Triple` words, and the chip-firing triangle with one sink is an instance in
`Becoming.SinkTriangleFirings`.
-/

namespace Becoming
namespace OneEndWhateverOrder

universe u
variable {X : Type u} {R : X → X → Prop}

/-- No step leaves this state. -/
def Irreducible (R : X → X → Prop) (x : X) : Prop := ∀ y, ¬ R x y

/-- Either branch of a single fork can reach one common state, in zero or more steps. -/
def LocallyJoinable (R : X → X → Prop) : Prop :=
  ∀ {x y z}, R x y → R x z → ∃ w, WithinClosure R y w ∧ WithinClosure R z w

/-- Newman's lemma. Well-founded steps and joinability of one-step forks give
joinability of every pair of finite paths from a common start. -/
theorem paths_join_of_joinable_forks (terminates : WellFounded (fun y x => R x y))
    (joins : LocallyJoinable R) {x y z : X} (xy : WithinClosure R x y)
    (xz : WithinClosure R x z) : ∃ w, WithinClosure R y w ∧ WithinClosure R z w := by
  -- Prove confluence throughout the descendants of the induction point.
  suffices all : ∀ root s : X, WithinClosure R root s → ∀ a b, WithinClosure R s a →
      WithinClosure R s b → ∃ w, WithinClosure R a w ∧ WithinClosure R b w from
    all x x (.refl x) y z xy xz
  intro root
  induction root using terminates.induction with
  | h root ih =>
    intro s rs a b sa sb
    rcases «所闭当且仅当同一或及».mp rs with rfl | tailPath
    · rcases «所闭当且仅当同一或及».mp sa with rfl | sa'
      · exact ⟨b, sb, .refl b⟩
      rcases «所闭当且仅当同一或及».mp sb with rfl | sb'
      · exact ⟨a, .refl a, sa⟩
      obtain ⟨p, sp, pa⟩ := «及当且仅当一步而所闭».mp sa'
      obtain ⟨q, sq, qb⟩ := «及当且仅当一步而所闭».mp sb'
      obtain ⟨c, pc, qc⟩ := joins sp sq
      obtain ⟨d, ad, cd⟩ := ih p sp p (.refl p) a c pa pc
      obtain ⟨e, be, ce⟩ := ih q sq q (.refl q) b c qb qc
      obtain ⟨w, dw, ew⟩ := ih p sp c pc d e cd ce
      exact ⟨w, ad.trans dw, be.trans ew⟩
    · obtain ⟨p, rp, ps⟩ := «及当且仅当一步而所闭».mp tailPath
      exact ih p rp s ps a b sa sb

/-- A strictly decreasing natural rank makes the steps terminate. -/
theorem terminating_of_rank (rank : X → Nat)
    (lowers : ∀ {x y}, R x y → rank y < rank x) : WellFounded (fun y x => R x y) :=
  Subrelation.wf (fun {_ _} step => lowers step) (measure rank).wf

private theorem reached_from_irreducible {x y : X} (stop : Irreducible R x)
    (path : WithinClosure R x y) : y = x :=
  path (fun t => t = x) (fun _ _ same step => (stop _ (same ▸ step)).elim) rfl

/-- Finite successor search in a well-founded system reaches an irreducible state. -/
theorem reaches_irreducible (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (terminates : WellFounded (fun y x => R x y)) (x : X) :
    ∃ z, WithinClosure R x z ∧ Irreducible R z := by
  induction x using terminates.induction with
  | h s ih =>
    cases h : (choices s).find? (fun y => decide (R s y)) with
    | none =>
      exact ⟨s, .refl s, fun y step => Bool.noConfusion
        ((decide_eq_true step).symm.trans (ListTests.find_none_iff.mp h y (covers step)))⟩
    | some t =>
      have step := of_decide_eq_true (ListTests.find_some (p := fun y : X => decide (R s y)) h)
      obtain ⟨z, tz, stop⟩ := ih t step
      exact ⟨z, (WithinClosure.of_rel step).trans tz, stop⟩

/-- A fork can rejoin exactly when the branches admit a common final outcome.
This equivalence assumes termination and successor search, even if other forks diverge. -/
theorem joinable_iff_common_end (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (terminates : WellFounded (fun y x => R x y)) (a b : X) :
    (∃ w, WithinClosure R a w ∧ WithinClosure R b w) ↔
      ∃ z, WithinClosure R a z ∧ WithinClosure R b z ∧ Irreducible R z := by
  constructor
  · rintro ⟨w, aw, bw⟩
    obtain ⟨z, wz, stop⟩ := reaches_irreducible choices covers terminates w
    exact ⟨z, aw.trans wz, bw.trans wz, stop⟩
  · rintro ⟨z, az, bz, _⟩
    exact ⟨z, az, bz⟩

/-- Each start has a reachable irreducible end, and every maximal finite derivation
ends there. `[DecidableRel R]` decides steps globally for every pair. Search scans each state's candidate list. -/
theorem one_end_of_joinable_forks (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (terminates : WellFounded (fun y x => R x y)) (joins : LocallyJoinable R) (x : X) :
    ∃ z, WithinClosure R x z ∧ Irreducible R z ∧
      ∀ y, WithinClosure R x y → Irreducible R y → y = z := by
  obtain ⟨z, xz, stop⟩ := reaches_irreducible choices covers terminates x
  refine ⟨z, xz, stop, ?_⟩
  intro y xy stopY
  obtain ⟨w, yw, zw⟩ := paths_join_of_joinable_forks terminates joins xy xz
  exact (reached_from_irreducible stopY yw).symm.trans (reached_from_irreducible stop zw)

/-- A schedule makes a legal move at every tick with an available step. A stopped
schedule repeats its last state. This permits choices that depend on the whole past. -/
def TakesAvailable (R : X → X → Prop) (course : Nat → X) : Prop :=
  ∀ n, R (course n) (course (n + 1)) ∨
    (Irreducible R (course n) ∧ course (n + 1) = course n)

/-- Every schedule from the start occupies its unique end at every time at least
the starting rank. -/
theorem schedules_agree_by_rank (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (rank : X → Nat) (lowers : ∀ {x y}, R x y → rank y < rank x)
    (joins : LocallyJoinable R) (x : X) :
    ∃ z, WithinClosure R x z ∧ Irreducible R z ∧ ∀ course : Nat → X,
      course 0 = x → TakesAvailable R course → ∀ n, rank x ≤ n → course n = z := by
  obtain ⟨z, xz, stop, unique⟩ := one_end_of_joinable_forks choices covers (terminating_of_rank rank @lowers) joins x
  refine ⟨z, xz, stop, ?_⟩
  intro course start follows n deadline
  subst x
  have track (k : Nat) : WithinClosure R (course 0) (course k) ∧
      (Irreducible R (course k) ∨ rank (course k) + k ≤ rank (course 0)) := by
    induction k with
    | zero => exact ⟨.refl _, .inr (Nat.le_refl _)⟩
    | succ k ih =>
      obtain ⟨path, budget⟩ := ih
      rcases follows k with step | ⟨halt, same⟩
      · refine ⟨path.trans (.of_rel step), ?_⟩
        rcases budget with halt | le
        · exact (halt _ step).elim
        · exact .inr (calc
            rank (course (k+1)) + (k+1) = (rank (course (k+1))).succ + k :=
              (Nat.succ_add (rank (course (k+1))) k).symm
            _ ≤ rank (course k) + k := Nat.add_le_add_right (lowers step) k
            _ ≤ rank (course 0) := le)
      · exact same.symm ▸ ⟨path, Or.inl halt⟩
  obtain ⟨path, halt | budget⟩ := track n
  · exact unique _ path halt
  · have zero : rank (course n) ≤ 0 := le_of_add_le_add_right n
          (show rank (course n) + n ≤ 0 + n from (Nat.zero_add n).symm ▸ Nat.le_trans budget deadline)
    exact unique _ path fun _ step => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (lowers step) zero)

-- Give the four example positions directly, without modular numeral conversion.
local instance instOfNatFin4Zero : OfNat (Fin 4) 0 := ⟨⟨0, by decide⟩⟩
local instance instOfNatFin4One : OfNat (Fin 4) 1 := ⟨⟨1, by decide⟩⟩
local instance instOfNatFin4Two : OfNat (Fin 4) 2 := ⟨⟨2, by decide⟩⟩
local instance instOfNatFin4Three : OfNat (Fin 4) 3 := ⟨⟨3, by decide⟩⟩

namespace CompetingRules

/-- A form can be rewritten to its predecessor. At form 3 a competing rule can
also produce form 0 directly. -/
abbrev Step (x y : Fin 4) : Prop := y.val + 1 = x.val ∨ (x = 3 ∧ y = 0)

/-- The two rules at form 3 lead to 2 and 0. Every maximal derivation from 3
ends at 0, so precedence makes no difference to the outcome. The contrasting
conflict in Pāṇini, Aṣṭādhyāyī 1.4.2 (Kāśikāvṛtti ad loc., WT Indian reading §§B.15, E)
is represented by the unjoinable fork in `Walls.decreasing_fork_has_two_ends`. -/
theorem both_rules_end_at_zero :
    Step 3 2 ∧ Step 3 0 ∧ Irreducible Step 0 ∧
      ∀ y, WithinClosure Step 3 y → Irreducible Step y → y = 0 := by
  have down (a b : Fin 4) (h : Step a b) : b.val < a.val :=
    (by decide : ∀ a b : Fin 4, Step a b → b.val < a.val) a b h
  have toZero (x : Fin 4) : WithinClosure Step x 0 := by
    have cases4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases cases4 x with rfl | rfl | rfl | rfl
    · exact .refl 0
    · exact .of_rel (by decide)
    · exact (WithinClosure.of_rel (rel := Step) (g := 1) (by decide)).trans (.of_rel (by decide))
    · exact .of_rel (by decide)
  have joins : LocallyJoinable Step := fun {_ y z} _ _ => ⟨0, toZero y, toZero z⟩
  have listed : ∀ a : Fin 4, a ∈ ([0,1,2,3] : List (Fin 4)) := by
    letI (a : Fin 4) : Decidable (a ∈ ([0,1,2,3] : List (Fin 4))) := decideMem a _
    decide
  obtain ⟨_, _, _, unique⟩ := one_end_of_joinable_forks (fun _ => _) (fun {x y} _ => listed y)
    (terminating_of_rank Fin.val (fun {a b} => down a b)) joins 3
  have stop : ∀ y, ¬ Step 0 y := by decide
  exact ⟨by decide, by decide, stop, fun y path halt =>
    (unique y path halt).trans (unique 0 (toZero 3) stop).symm⟩

end CompetingRules

namespace Walls

/-- At the root, either of two different sinks may be chosen immediately. -/
abbrev splitStep (x y : Fin 4) : Prop := x = 0 ∧ (y = 2 ∨ y = 3)

/-- A strictly decreasing rank permits two terminal results when the fork fails to rejoin.
This models the need to prescribe one outcome in the vipratiṣedha reading of Pāṇini,
Aṣṭādhyāyī 1.4.2, and the Kāśikāvṛtti ad loc. (WT Indian reading §B.15). -/
theorem decreasing_fork_has_two_ends :
    (∀ x y, splitStep x y → (if y = 0 then 1 else 0) < (if x = 0 then 1 else 0)) ∧
    ¬ LocallyJoinable splitStep ∧
    WithinClosure splitStep 0 2 ∧ WithinClosure splitStep 0 3 ∧
    Irreducible splitStep 2 ∧ Irreducible splitStep 3 ∧ (2 : Fin 4) ≠ 3 := by
  have left : splitStep 0 2 := by decide
  have right : splitStep 0 3 := by decide
  have stop₂ : ∀ y, ¬ splitStep 2 y := by decide
  have stop₃ : ∀ y, ¬ splitStep 3 y := by decide
  have apart : (2 : Fin 4) ≠ 3 := by decide
  refine ⟨by decide, ?_, .of_rel left, .of_rel right, stop₂, stop₃, apart⟩
  intro joins
  obtain ⟨_, a, b⟩ := joins left right
  exact apart ((reached_from_irreducible stop₂ a).symm.trans (reached_from_irreducible stop₃ b))

/-- The cycle 0 → 1 → 0 has separate exits 0 → 2 and 1 → 3. -/
abbrev cycleStep (x y : Fin 4) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ (y = 0 ∨ y = 3))

/-- Every one-step fork rejoins, yet the cycle can repeat and its two exits lead to different sinks. -/
theorem locally_joinable_cycle_has_two_ends :
    LocallyJoinable cycleStep ∧ cycleStep 0 1 ∧ cycleStep 1 0 ∧
    (¬ ∃ rank : Fin 4 → Nat, ∀ x y, cycleStep x y → rank y < rank x) ∧
    WithinClosure cycleStep 0 2 ∧ WithinClosure cycleStep 0 3 ∧
    Irreducible cycleStep 2 ∧ Irreducible cycleStep 3 ∧ (2 : Fin 4) ≠ 3 := by
  have f : cycleStep 0 1 := by decide
  have b : cycleStep 1 0 := by decide
  have exit₂ : cycleStep 0 2 := by decide
  have exit₃ : cycleStep 1 3 := by decide
  have path₂ := (WithinClosure.of_rel b).trans (WithinClosure.of_rel exit₂)
  have path₃ := (WithinClosure.of_rel f).trans (WithinClosure.of_rel exit₃)
  have forks : ∀ x y z, cycleStep x y → cycleStep x z →
      y = z ∨ (y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1) ∨
      (y = 0 ∧ z = 3) ∨ (y = 3 ∧ z = 0) := by decide
  refine ⟨?_, f, b, ?_, .of_rel exit₂, path₃, ?_, ?_, by decide⟩
  · intro x y z hy hz
    rcases forks x y z hy hz with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, .refl _, .refl _⟩
    · exact ⟨_, path₂, .refl _⟩
    · exact ⟨_, .refl _, path₂⟩
    · exact ⟨_, path₃, .refl _⟩
    · exact ⟨_, .refl _, path₃⟩
  · exact fun ⟨_, drops⟩ => Nat.lt_asymm (drops 0 1 f) (drops 1 0 b)
  · exact (by decide : ∀ y, ¬ cycleStep 2 y)
  · exact (by decide : ∀ y, ¬ cycleStep 3 y)

end Walls

end OneEndWhateverOrder
end Becoming
