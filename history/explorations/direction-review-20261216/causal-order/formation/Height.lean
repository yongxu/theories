import Stock
import SharedSubstitution
import UniformTests
import OnePort

/-!
# Height: Uniformly Height-Bounded Formation Histories Across Arbitrary Port Signatures

This module constructs a purely local numerical formation law `Height.law` over
`ULift.{u} Nat` and connects it to the finite-layer union family `Height.Bounded` across
arbitrary (possibly infinite) port signatures `P : S → Type u`, without assuming
`FinitePorts P`, physical clocks, external observers, or preset readouts.

Scope and role:
- This law and condition family are constructed to refute the universal claim that whenever
  every pair of individual feasible histories agrees across all well-founded shared
  open-input diagrams, a recorded diagram-response row of a composite node can be updated
  solely from the rows of its immediate inputs.
- Well-foundedness of `Tree P` guarantees that every individual root-to-leaf path is
  finite, yet on an infinite-port signature it allows trees whose finite branch heights
  have no uniform finite upper bound. Thus `Bounded` (the union of all finite formation
  layers `Stock (fun _ => True) n`) is hereditary on every signature `P` while remaining
  strictly smaller than all of `Tree P` whenever unbounded families of finite towers can
  be gathered under an infinite-port constructor.
- The layer index `n : Nat` in `AtMost n` (and the numerical value built by `law P`)
  measures combinatorial formation depth (height), not physical time.

Main results:
- `hereditary`, `law`, `determinate`, `atMost_iff`, `possible_iff`: `law P` is a purely
  local determinate law on `ULift.{u} Nat` that outputs the least natural number strictly
  above every port input value (`0` on empty ports, and no output if the inputs have no
  finite upper bound), without inspecting trees or `Stock`. A tree lies in `AtMost n` iff
  `law P` builds a value `v` with `v.down ≤ n` (`atMost_iff`), so feasibility under `law P`
  coincides exactly with `Bounded` (`possible_iff`).
- `graft_le`: simultaneously substituting a tree of height at most `m` into every open
  slot of an open-input tree `s` increases height by at most `m`, with no finiteness
  assumption on `P`.
- `transfer_of_bounded`, `row_eq_of_bounded`: under any determinate law `R` whose
  feasible trees are exactly `Bounded` (in particular `law P`), any bounded target history
  `y` satisfies `TransferOn R (Builds R) x y` for every history `x` across all well-founded
  shared open-input diagrams, so all bounded histories share the exact same diagram-response
  row `TransferOn (law P) (Builds (law P))`.
- `leaf_bounded`, `tower_bounded`, `tower_le`, `node_bounded_iff`: zero-input leaves and
  finite `a`-towers remain bounded, every inhabited-port `a`-tower of depth `d` requires
  layer at least `d`, and a composite node `.node a f` is bounded iff its immediate
  children admit a uniform finite layer bound.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

namespace Height

variable {S : Type u} {P : S → Type u}

/-- Formation trees of combinatorial formation height at most `n` (ignoring any extra
feasibility restriction). The index `n` tracks formation depth, not physical time. -/
abbrev AtMost (n : Nat) (t : Tree P) : Prop := Stock (fun _ => True) n t

/-- Union of all finite formation layers `Stock (fun _ => True) n`: trees whose branch
heights admit a uniform finite upper bound. On infinite-port signatures, well-founded
trees may still fail `Bounded` by combining arbitrarily tall finite branches. -/
def Bounded (t : Tree P) : Prop := ∃ n, AtMost n t

/-- `Bounded` is downward closed under passing to immediate sub-formations on any port
signature `P` (without `FinitePorts P`). -/
theorem hereditary (P : S → Type u) : Hereditary (Bounded (P := P)) := by
  intro a f ⟨n, hn⟩ i
  cases n with
  | zero =>
    exact False.elim (((stock_zero (fun _ => True) a f).mp hn).2 i)
  | succ k =>
    exact ⟨k, ((stock_succ (fun _ => True) k a f).mp hn).2 i⟩

/-- Purely local numerical formation law over `ULift.{u} Nat`: given port-indexed input
values `g : P a → ULift.{u} Nat`, outputs the least natural number strictly above every
input value (`0` on empty ports, and no output when the inputs have no finite upper bound).
It inspects neither trees nor `Stock`. -/
def law (P : S → Type u) : Law P (ULift.{u} Nat) :=
  fun _ g w => (∀ i, (g i).down < w.down) ∧ ∀ n : Nat, (∀ i, (g i).down < n) → w.down ≤ n

/-- `law P` is determinate: any two least strict natural upper bounds coincide. -/
theorem determinate (P : S → Type u) : Determinate (law P) := by
  intro _ _ v w hv hw
  cases v with
  | up m =>
    cases w with
    | up n =>
      exact congrArg ULift.up (Nat.le_antisymm (hv.2 n hw.1) (hw.2 m hv.1))

private theorem least_nat {Q : Nat → Prop} {n : Nat} (h : Q n) :
    ∃ w, Q w ∧ ∀ k, Q k → w ≤ k := by
  revert h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k, k < n ∧ Q k
    · rcases hlt with ⟨k, hkn, hqk⟩
      exact ih k hkn hqk
    · exact ⟨n, hn, fun k hqk => Nat.le_of_not_lt fun hkn => hlt ⟨k, hkn, hqk⟩⟩

/-- `law P` produces an output for constructor `a` and port inputs `g` if and only if
the input values `(g i).down` admit a strict natural upper bound `n`. -/
theorem law_output_iff (P : S → Type u) (a : S) (g : P a → ULift.{u} Nat) :
    (∃ w, law P a g w) ↔ ∃ n : Nat, ∀ i, (g i).down < n := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.down, hw.1⟩
  · rintro ⟨n, hn⟩
    rcases least_nat (Q := fun k => ∀ i : P a, (g i).down < k) (n := n) hn with ⟨w, hw, hmin⟩
    exact ⟨ULift.up w, ⟨hw, hmin⟩⟩

private theorem atMost_node_iff {a : S} {f : P a → Tree P} {n : Nat} :
    AtMost n (.node a f) ↔ ∀ i, ∃ m, m < n ∧ AtMost m (f i) := by
  cases n with
  | zero =>
    constructor
    · intro h i
      exact False.elim (((stock_zero (fun _ => True) a f).mp h).2 i)
    · intro h
      refine (stock_zero (fun _ => True) a f).mpr ⟨trivial, fun i => ?_⟩
      rcases h i with ⟨m, hm, _⟩
      exact Nat.not_lt_zero m hm
  | succ k =>
    constructor
    · intro h i
      exact ⟨k, Nat.lt_succ_self k, ((stock_succ (fun _ => True) k a f).mp h).2 i⟩
    · intro h
      refine (stock_succ (fun _ => True) k a f).mpr ⟨trivial, fun i => ?_⟩
      rcases h i with ⟨m, hm, hmi⟩
      exact stock_mono (Nat.le_of_lt_succ hm) hmi

/-- Formation tree `t` has combinatorial height at most `n` if and only if the local law
`law P` builds some value `v` for `t` with `v.down ≤ n`. -/
theorem atMost_iff (t : Tree P) (n : Nat) :
    AtMost n t ↔ ∃ v, Builds (law P) t v ∧ v.down ≤ n := by
  induction t generalizing n with
  | node a f ih =>
    constructor
    · intro h
      have hkids : ∀ i : P a, ∃ v : ULift.{u} Nat, Builds (law P) (f i) v ∧ v.down < n := by
        intro i
        rcases atMost_node_iff.mp h i with ⟨m, hmn, hmi⟩
        rcases (ih i m).mp hmi with ⟨v, hv, hvm⟩
        exact ⟨v, hv, Nat.lt_of_le_of_lt hvm hmn⟩
      rcases Classical.axiomOfChoice hkids with ⟨g, hg⟩
      rcases least_nat (Q := fun k => ∀ i : P a, (g i).down < k) (n := n)
        (fun i => (hg i).2) with ⟨w, hw, hmin⟩
      refine ⟨ULift.up w, ?_, hmin n (fun i => (hg i).2)⟩
      exact (builds_node (law P) a f (ULift.up w)).mpr ⟨g, ⟨hw, hmin⟩, fun i => (hg i).1⟩
    · rintro ⟨v, hv, hvn⟩
      rcases (builds_node (law P) a f v).mp hv with ⟨g, hlaw, hkids⟩
      refine atMost_node_iff.mpr fun i => ?_
      refine ⟨(g i).down, Nat.lt_of_lt_of_le (hlaw.1 i) hvn, ?_⟩
      exact (ih i (g i).down).mpr ⟨g i, hkids i, Nat.le_refl (g i).down⟩

/-- Feasibility under `law P` coincides with `Bounded`. -/
theorem possible_iff (t : Tree P) : Possible (law P) t ↔ Bounded t := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v.down, (atMost_iff t v.down).mpr ⟨v, hv, Nat.le_refl v.down⟩⟩
  · rintro ⟨n, hn⟩
    rcases (atMost_iff t n).mp hn with ⟨v, hv, _⟩
    exact ⟨v, hv⟩

/-- Simultaneously grafting a tree `u` of height at most `m` into every open input slot
of `s` yields a tree of height at most `m + n` whenever grafting `t` into `s` has height
at most `n`, without any finite-port assumption. -/
theorem graft_le {t u : Tree P} {n m : Nat} (hu : AtMost m u)
    (s : Tree (OpenPorts P)) (hn : AtMost n (graft t s)) :
    AtMost (m + n) (graft u s) := by
  induction s generalizing n with
  | node o f ih =>
    cases o with
    | none =>
      rw [graft_none]
      exact stock_mono (Nat.le_add_right m n) hu
    | some a =>
      rw [graft_some] at hn
      rw [graft_some]
      cases n with
      | zero =>
        rcases (stock_zero (fun _ => True) a (fun i => graft t (f i))).mp hn with ⟨_, hempty⟩
        have h0 : AtMost 0 (.node a (fun i => graft u (f i))) :=
          (stock_zero (fun _ => True) a (fun i => graft u (f i))).mpr ⟨trivial, hempty⟩
        exact stock_mono (Nat.zero_le (m + 0)) h0
      | succ k =>
        rcases (stock_succ (fun _ => True) k a (fun i => graft t (f i))).mp hn with ⟨_, hkids⟩
        exact (stock_succ (fun _ => True) (m + k) a (fun i => graft u (f i))).mpr
          ⟨trivial, fun i => ih i (hkids i)⟩

/-- Under any determinate law `R` whose feasible histories are exactly the uniformly
height-bounded trees `Bounded`, any bounded target history `y` can replace any history `x`
across all well-founded shared open-input diagrams, with no finite-port assumption. -/
theorem transfer_of_bounded {V : Type u} (R : Law P V) (hd : Determinate R)
    (hR : ∀ t, Possible R t ↔ Bounded t) {x y : Tree P} (hy : Bounded y) :
    TransferOn R (Builds R) x y := by
  rcases (hR y).mpr hy with ⟨w, hw_y⟩
  rcases hy with ⟨m, hm⟩
  intro M E hw hxrun
  rcases hxrun with ⟨v, hv, hf⟩
  rcases E.unfolds_iff.mpr hw with ⟨s, hs⟩
  have hall_v : ∀ n, Possible (pin R v) (s n) :=
    (feasible_iff_all_possible E hs (pin_determinate hd v)).mp hf
  refine ⟨w, hw_y, (feasible_iff_all_possible E hs (pin_determinate hd w)).mpr fun n => ?_⟩
  have hgx : Possible R (graft x (s n)) :=
    (possible_pin_iff_possible_graft hd hv (s n)).mp (hall_v n)
  rcases (hR (graft x (s n))).mp hgx with ⟨k, hk⟩
  have hgy : Possible R (graft y (s n)) :=
    (hR (graft y (s n))).mpr ⟨m + k, graft_le hm (s n) hk⟩
  exact (possible_pin_iff_possible_graft hd hw_y (s n)).mpr hgy

/-- Every two bounded histories induce the exact same diagram-response row
`TransferOn (law P) (Builds (law P))` across all well-founded shared open-input diagrams. -/
theorem row_eq_of_bounded {x y : Tree P} (hx : Bounded x) (hy : Bounded y) :
    TransferOn (law P) (Builds (law P)) x = TransferOn (law P) (Builds (law P)) y := by
  have hxy : TransferOn (law P) (Builds (law P)) x y :=
    transfer_of_bounded (law P) (determinate P) possible_iff hy
  have hyx : TransferOn (law P) (Builds (law P)) y x :=
    transfer_of_bounded (law P) (determinate P) possible_iff hx
  funext z
  apply propext
  exact ⟨fun hxz => transferOn_trans hyx hxz, fun hyz => transferOn_trans hxy hyz⟩

/-- Every zero-input leaf lies at layer `0` and is therefore bounded. -/
theorem leaf_bounded {b : S} (hb : P b → False) : Bounded (leaf b hb) :=
  ⟨0, (stock_zero (fun _ => True) b (fun i => False.elim (hb i))).mpr ⟨trivial, hb⟩⟩

/-- Wrapping a bounded tree in `d` layers of constructor `a` preserves `Bounded`. -/
theorem tower_bounded {a : S} (d : Nat) {t : Tree P} (ht : Bounded t) :
    Bounded (tower a d t) := by
  induction d with
  | zero => exact ht
  | succ d ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, (stock_succ (fun _ => True) n a (fun _ => tower a d t)).mpr
      ⟨trivial, fun _ => hn⟩⟩

/-- Whenever constructor `a` has at least one port `i : P a`, a `d`-layer `a`-tower
cannot lie in any formation layer strictly below `d`. -/
theorem tower_le {a : S} (i : P a) {d n : Nat} {t : Tree P}
    (h : AtMost n (tower a d t)) : d ≤ n := by
  induction d generalizing n with
  | zero => exact Nat.zero_le n
  | succ d ih =>
    cases n with
    | zero =>
      exact False.elim (((stock_zero (fun _ => True) a (fun _ => tower a d t)).mp h).2 i)
    | succ k =>
      exact Nat.succ_le_succ
        (ih (((stock_succ (fun _ => True) k a (fun _ => tower a d t)).mp h).2 i))

/-- A composite node `.node a f` is uniformly height-bounded iff all of its immediate
children `f i` admit a single uniform finite layer bound (which can fail on infinite
port types even when every individual child `f i` is bounded). -/
theorem node_bounded_iff {a : S} {f : P a → Tree P} :
    Bounded (.node a f) ↔ ∃ n, ∀ i, AtMost n (f i) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      exact ⟨0, fun i => False.elim (((stock_zero (fun _ => True) a f).mp hn).2 i)⟩
    | succ k =>
      exact ⟨k, ((stock_succ (fun _ => True) k a f).mp hn).2⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (stock_succ (fun _ => True) n a f).mpr ⟨trivial, hn⟩⟩

end Height

end Intrinsic.Formation
