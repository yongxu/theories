import SharedSubstitution
import PortBoundary

/-!
# Unbounded: Exact Universal Boundary for Arbitrary Nondeterministic Laws

For an arbitrary port signature `P : S → Type u` (unbounded tree height, arbitrary port types),
this module proves the exact universal boundary for `Equiv (Possible R)` to imply `MayUse`
agreement across all well-founded open-input diagrams over **every** local relational law `R`:

  `(∀ (V : Type u) (R : Law P V) (t u : Tree P), Equiv (Possible R) t u →`
  ` ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →`
  `   (MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D)) ↔`
  ` (Nonempty (Tree P) → ∀ a : S, P a → False)`

Unlike the determinate-law boundary (`FinitePorts P`, see `SharedSubstitution`/`PortBoundary`),
local nondeterminism collapses the universal signature condition to empty ports. This is a
cross-family refutation across all relational laws on `P` (not a claim about any single law or
mechanism), and the necessity direction relies on unbounded / infinite joint demand (not finite
or single-output diagrams): `exists_law_finite_joint_not_infinite` satisfies every finite
`Need R` list on both `t` and `u`, separating them only on an infinite `Need R`-family.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-! ### Part 1: Sufficiency Under Empty Ports -/

section

variable {S : Type u} {P : S → Type u} {V N : Type u}

/-- Under empty ports, re-assigning every open-input node `none` from `v` to `w` leaves every
`some a` node's input tuple extensionally identical, preserving diagram feasibility. -/
theorem feasible_pin_of_no_ports (hno : ∀ a : S, P a → False)
    (R : Law P V) (D : Diagram (OpenPorts P) N) {v w : V}
    (hfeas : D.Feasible (pin R v)) : D.Feasible (pin R w) := by
  rcases hfeas with ⟨val, hrun⟩
  let setAt : Option S → N → V := fun a n => match a with | none => w | some _ => val n
  let val' : N → V := fun n => setAt (D.op n) n
  have hstep : ∀ (n : N) (op : Option S) (src : OpenPorts P op → N),
      pin R v op (fun i => val (src i)) (val n) →
      pin R w op (fun i => val' (src i)) (setAt op n) := by
    intro n op src hrun_n
    cases op with
    | none => exact rfl
    | some a =>
      change R a (fun i => val (src i)) (val n) at hrun_n
      change R a (fun i => val' (src i)) (val n)
      have hfun : (fun i : P a => val' (src i)) = (fun i : P a => val (src i)) :=
        funext fun i => False.elim (hno a i)
      rw [hfun]; exact hrun_n
  exact ⟨val', fun n => hstep n (D.op n) (D.src n) (hrun n)⟩

/-- When all constructors have empty ports, single-hole equivalence implies `MayUse` agreement
on every open-input diagram `D`. -/
theorem mayUse_iff_of_no_ports (hno : ∀ a : S, P a → False)
    (R : Law P V) {t u : Tree P} (heq : Equiv (Possible R) t u)
    (D : Diagram (OpenPorts P) N) :
    MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D := by
  have imp : ∀ {x y : Tree P}, Equiv (Possible R) x y →
      MayUse R (Builds R x) D → MayUse R (Builds R y) D := by
    rintro x y hxy ⟨v, hv, hfeas⟩
    rcases (equiv_now hxy).mp ⟨v, hv⟩ with ⟨w, hw⟩
    exact ⟨w, hw, feasible_pin_of_no_ports hno R D hfeas⟩
  exact ⟨imp heq, imp ((equiv_eqv (Possible R)).symm heq)⟩

end

/-! ### Part 2: Uniform Countdown-Threshold Construction -/

namespace Unbounded

/-- Carrier `ℕ ∪ {∞}` in `Type u`: `none` is `∞`, `some m` is finite budget `m`. -/
abbrev Val : Type u := ULift.{u, 0} (Option Nat)

def topVal : Val.{u} := ULift.up none
def finVal (m : Nat) : Val.{u} := ULift.up (some m)

/-- Threshold `v ≥ n` in `ℕ ∪ {∞}` (`∞` satisfies every finite threshold). -/
def Tall (n : Nat) (v : Val.{u}) : Prop := ∀ m : Nat, v.down = some m → n ≤ m

theorem tall_topVal (n : Nat) : Tall n topVal.{u} := fun m hm => by
  change none = some m at hm; cases hm

theorem tall_finVal_iff (n m : Nat) : Tall.{u} n (finVal.{u} m) ↔ n ≤ m :=
  ⟨fun h => h m rfl, fun hle m' hm' => by change some m = some m' at hm'; cases hm'; exact hle⟩

theorem tall_mono {n₁ n₂ : Nat} {v : Val.{u}} (hle : n₁ ≤ n₂) (h : Tall n₂ v) : Tall n₁ v :=
  fun m hm => Nat.le_trans hle (h m hm)

theorem top_eq_tall_zero : (fun _ : Val.{u} => True) = Tall.{u} 0 :=
  funext fun _ => propext ⟨fun _ m _ => Nat.zero_le m, fun _ => trivial⟩

section

variable {S : Type u}

/-- Uniform countdown law: empty-port constructors yield `∞`; inhabited-port constructors
nondeterministically yield any finite `m` whose inputs all satisfy `Tall (m + 1)`. -/
def law (P : S → Type u) : Law P Val.{u} :=
  fun b f w =>
    ((P b → False) ∧ w = topVal.{u}) ∨
    (Nonempty (P b) ∧ ∃ m : Nat, w = finVal.{u} m ∧ ∀ i : P b, Tall (m + 1) (f i))

variable {P : S → Type u}

/-- Every formation tree can realize an arbitrarily high threshold under `law P`. -/
theorem builds_tall (t : Tree P) (n : Nat) : ∃ v : Val.{u}, Builds (law P) t v ∧ Tall n v := by
  induction t generalizing n with
  | node b f ih =>
    by_cases hb : Nonempty (P b)
    · have hkids : ∀ i : P b, ∃ v : Val.{u}, Builds (law P) (f i) v ∧ Tall (n + 1) v :=
        fun i => ih i (n + 1)
      rcases Classical.axiomOfChoice hkids with ⟨g, hg⟩
      refine ⟨finVal.{u} n, ?_, (tall_finVal_iff n n).mpr (Nat.le_refl n)⟩
      exact (builds_node (law P) b f (finVal.{u} n)).mpr
        ⟨g, Or.inr ⟨hb, n, rfl, fun i => (hg i).2⟩, fun i => (hg i).1⟩
    · have hno : P b → False := fun i => hb ⟨i⟩
      refine ⟨topVal.{u}, ?_, tall_topVal n⟩
      exact (builds_empty_ports (law P) hno f topVal.{u}).mpr (Or.inl ⟨hno, rfl⟩)

theorem all_possible (t : Tree P) : Possible (law P) t :=
  let ⟨v, hv, _⟩ := builds_tall t 0; ⟨v, hv⟩

theorem all_equiv (x y : Tree P) : Equiv (Possible (law P)) x y :=
  fun c => ⟨fun _ => all_possible (plug c y), fun _ => all_possible (plug c x)⟩

theorem offer_tall {B : Val.{u} → Prop} (hB : Offer (law P) B) (n : Nat) :
    ∃ v : Val.{u}, B v ∧ Tall n v := by
  rcases (offer_iff (law P) B).mp hB with ⟨t, _, rfl⟩
  exact builds_tall t n

/-- Pulling back `Tall n` through any inhabited port with `Offer (law P)` side-materials
increments the threshold to `Tall (n + 1)`. -/
theorem needsAt_tall_eq {c : S} (j : P c) {B : P c → Val.{u} → Prop}
    (hB : ∀ i, i ≠ j → Offer (law P) (B i)) (n : Nat) :
    NeedsAt (law P) c j B (Tall n) = Tall (n + 1) := by
  funext v
  apply propext
  constructor
  · rintro ⟨f, w, hfj, hR, hTw, _⟩
    unfold law at hR
    cases hR with
    | inl h => exact False.elim (h.1 j)
    | inr h =>
      rcases h.2 with ⟨m, hwm, hfi⟩
      rw [hwm] at hTw
      have hnm : n ≤ m := (tall_finVal_iff n m).mp hTw
      have hfj_tall : Tall (m + 1) v := by rw [← hfj]; exact hfi j
      exact tall_mono (Nat.succ_le_succ hnm) hfj_tall
  · intro hv
    have hchoose :
        ∀ i : P c, ∃ x : Val.{u}, Tall (n + 1) x ∧ (i = j → x = v) ∧ (i ≠ j → B i x) := by
      intro i
      by_cases hij : i = j
      · exact ⟨v, hv, fun _ => rfl, fun hne => False.elim (hne hij)⟩
      · rcases offer_tall (hB i hij) (n + 1) with ⟨x, hBx, hTx⟩
        exact ⟨x, hTx, fun heq => False.elim (hij heq), fun _ => hBx⟩
    rcases Classical.axiomOfChoice hchoose with ⟨f, hf⟩
    exact ⟨f, finVal.{u} n, (hf j).2.1 rfl,
      Or.inr ⟨⟨j⟩, n, rfl, fun i => (hf i).1⟩,
      (tall_finVal_iff n n).mpr (Nat.le_refl n), fun i hij => (hf i).2.2 hij⟩

/-- Every intrinsic requirement in `Need (law P)` is an exact threshold `Tall n`. -/
theorem need_eq_tall {Q : Val.{u} → Prop} (hQ : Need (law P) Q) : ∃ n : Nat, Q = Tall n := by
  induction hQ with
  | top => exact ⟨0, top_eq_tall_zero⟩
  | @pull c j B Q' hB _ ih =>
    rcases ih with ⟨n, rfl⟩
    exact ⟨n + 1, needsAt_tall_eq j hB n⟩

/-- Given any witness tree `t₀` and inhabited port `k : P a`, every `Tall n` lies in `Need (law P)`. -/
theorem need_tall (t₀ : Tree P) {a : S} (k : P a) (n : Nat) : Need (law P) (Tall n) := by
  induction n with
  | zero =>
    have hneed : Need (law P) (fun _ : Val.{u} => True) := Need.top
    rw [top_eq_tall_zero] at hneed; exact hneed
  | succ n ih =>
    let B : P a → Val.{u} → Prop := fun _ => Builds (law P) t₀
    have hB : ∀ i : P a, i ≠ k → Offer (law P) (B i) := fun _ _ => offer_builds (all_possible t₀)
    have hneed : Need (law P) (NeedsAt (law P) a k B (Tall n)) := Need.pull hB ih
    rw [needsAt_tall_eq k hB n] at hneed; exact hneed

private theorem exists_bound_of_need_list (qs : List (Val.{u} → Prop))
    (hqs : ∀ Q, Q ∈ qs → Need (law P) Q) :
    ∃ M : Nat, ∀ Q, Q ∈ qs → ∀ v : Val.{u}, Tall M v → Q v := by
  induction qs with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons Q qs' ih =>
    rcases need_eq_tall (hqs Q (List.Mem.head qs')) with ⟨n, hQn⟩
    rcases ih (fun Q' hQ' => hqs Q' (List.Mem.tail Q hQ')) with ⟨M, hM⟩
    refine ⟨n + M, fun Q' hQ' v hv => ?_⟩
    cases hQ' with
    | head => rw [hQn]; exact tall_mono (Nat.le_add_right n M) hv
    | tail _ hmem => exact hM Q' hmem v (tall_mono (Nat.le_add_left M n) hv)

theorem joint_need_list (s : Tree P) (qs : List (Val.{u} → Prop))
    (hqs : ∀ Q, Q ∈ qs → Need (law P) Q) :
    Joint (Builds (law P) s) (fun Q => Q ∈ qs) := by
  rcases exists_bound_of_need_list qs hqs with ⟨M, hM⟩
  rcases builds_tall s M with ⟨v, hv, hTv⟩
  exact ⟨v, hv, fun Q hQ => hM Q hQ v hTv⟩

theorem joint_leaf_all_need {b : S} (hb : P b → False) :
    Joint (Builds (law P) (leaf b hb)) (Need (law P)) := by
  refine ⟨topVal.{u},
    (builds_empty_ports (law P) hb (fun i => False.elim (hb i)) topVal.{u}).mpr (Or.inl ⟨hb, rfl⟩),
    fun Q hQ => ?_⟩
  rcases need_eq_tall hQ with ⟨n, rfl⟩
  exact tall_topVal n

theorem not_joint_inhabited_all_need (t₀ : Tree P) {a : S} (k : P a) (f : P a → Tree P) :
    ¬ Joint (Builds (law P) (.node a f)) (Need (law P)) := by
  rintro ⟨w, hwu, hwall⟩
  rcases (builds_node (law P) a f w).mp hwu with ⟨_, hR, _⟩
  unfold law at hR
  cases hR with
  | inl h => exact h.1 k
  | inr h =>
    rcases h.2 with ⟨m, hwm, _⟩
    have htall : Tall (m + 1) w := hwall (Tall (m + 1)) (need_tall t₀ k (m + 1))
    rw [hwm] at htall
    exact Nat.lt_irrefl m ((tall_finVal_iff (m + 1) m).mp htall)

end

end Unbounded

/-! ### Part 3: Strengthened Mother Witness and Universal Boundary -/

section

variable {S : Type u}

/-- Strengthened mother witness (**finite joint feasibility does not lift to infinite joint
feasibility**): whenever `Tree P` is nonempty and some constructor `a` has a port `k : P a`,
there exist `(V, R, t, u)` with every tree `Possible R` (hence `Equiv (Possible R) t u`)
such that every **finite** list of `Need R` requirements is jointly satisfied by `t` and by
`u`, yet some (infinite) `Need R`-family is jointly satisfied by `t` and not by `u`; by the
contrapositive of `joint_imp_of_mayUse_imp`, `t` and `u` fail to agree on `MayUse` across
all well-founded open-input diagrams. -/
theorem exists_law_finite_joint_not_infinite {P : S → Type u}
    (hne : Nonempty (Tree P)) {a : S} (k : P a) :
    ∃ (V : Type u) (R : Law P V) (t u : Tree P),
      (∀ s : Tree P, Possible R s) ∧
      Equiv (Possible R) t u ∧
      (∀ qs : List (V → Prop), (∀ Q, Q ∈ qs → Need R Q) →
        Joint (Builds R t) (fun Q => Q ∈ qs) ∧ Joint (Builds R u) (fun Q => Q ∈ qs)) ∧
      (∃ F : (V → Prop) → Prop,
        (∀ Q, F Q → Need R Q) ∧ Joint (Builds R t) F ∧ ¬ Joint (Builds R u) F) ∧
      ¬ (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        (MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D)) := by
  rcases exists_leaf hne with ⟨b, hb⟩
  let t : Tree P := leaf b hb
  let u : Tree P := .node a (fun _ => t)
  refine ⟨Unbounded.Val.{u}, Unbounded.law P, t, u,
    Unbounded.all_possible, Unbounded.all_equiv t u,
    fun qs hqs => ⟨Unbounded.joint_need_list t qs hqs, Unbounded.joint_need_list u qs hqs⟩,
    ⟨Need (Unbounded.law P), fun _ h => h,
      Unbounded.joint_leaf_all_need hb,
      Unbounded.not_joint_inhabited_all_need t k (fun _ => t)⟩,
    ?_⟩
  intro hmay
  exact Unbounded.not_joint_inhabited_all_need t k (fun _ => t)
    (joint_imp_of_mayUse_imp (Unbounded.law P)
      (Builds (Unbounded.law P) t) (Builds (Unbounded.law P) u)
      (fun N D hw => (hmay N D hw).mp)
      (Need (Unbounded.law P)) (fun _ h => h)
      (Unbounded.joint_leaf_all_need hb))

/-- Exact universal boundary across all signatures `P : S → Type u` and all (possibly
nondeterministic) local relational laws `R : Law P V` (cross-family refutation only;
necessity depends on diagrams supporting unbounded / infinite joint demand). -/
theorem universal_equiv_imp_mayUse_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (t u : Tree P), Equiv (Possible R) t u →
      ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        (MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D)) ↔
      (Nonempty (Tree P) → ∀ a : S, P a → False) := by
  constructor
  · intro hall hne a k
    rcases exists_law_finite_joint_not_infinite hne k with ⟨V, R, t, u, _, heq, _, _, hnot⟩
    exact hnot (hall V R t u heq)
  · intro hno V R t u heq N D _
    exact mayUse_iff_of_no_ports (hno ⟨t⟩) R heq D

end

end Intrinsic.Formation
