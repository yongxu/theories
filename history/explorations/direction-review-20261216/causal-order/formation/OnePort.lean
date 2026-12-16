import FinitePart
import Unbounded

/-!
# OnePort: Shared-Diagram Transfer Under At-Most-One-Port Signatures

When a constructor signature `P : S → Type u` has at most one port across the entire
signature (`∀ i j : Sigma P, i = j`) — allowing arbitrarily many zero-input constructors
and arbitrary nondeterministic local relational laws `R : Law P V` over any carrier `V` —
single-hole contextual equivalence `Equiv (Possible R) t u` suffices for one-way
substitutability `FiniteTransfer R (Builds R t) (Builds R u)` across every finite
well-founded open-input diagram `E` (allowing multiple endpoints, sharing/fan-out, and
non-rootedness; multi-port reconvergence cannot occur because every constructor has at
most one input port).

The stronger structural core (`exists_depth_mayUse_iff_possible_tower_of_bounded`) does
not require finiteness of the node set `M` (infinitely many endpoints and branches are
allowed): when `⟨a, i⟩ : Sigma P` is the unique port, any unfolding `E.Unfolds s` whose
open-slot depth `treeGrade (s n)` has a uniform upper bound `b` admits an exact minimal
bound `d : Nat` (`d = 0 ∨ ∃ n, treeGrade (s n) = some d`, where `d = 0` also covers
diagrams with no node reading the open slot) such that for every law `R` with baseline
feasibility `hfeas₀ : ∃ v₀, E.Feasible (pin R v₀)` and every source tree `u`,
`MayUse R (Builds R u) E` holds if and only if the pure `a`-chain `tower a d u` is
possible under `R`.

- Only under the unary (`≤ 1` port per constructor) condition does `treeGrade` canonically
  measure path depth to the open slot; `none` marks closed branches independent of the
  open slot (terminating at zero-input constructors).
- In the equivalence, the forward direction does not need `hfeas₀` (the `MayUse` witness
  already supplies a run), whereas the backward direction uses `hfeas₀` solely to preserve
  the unaffected closed (`none`) branches.
- `exists_depth_mayUse_iff_possible_tower` follows immediately because any finite cover
  `Covered (fun _ : M => True)` provides a uniform bound on `treeGrade (s ·)`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-! ### Part 1: One-Port Uniqueness and Pure `a`-Towers -/

/-- Under a signature with at most one port across all constructors, any constructor
carrying a port must coincide with `a`. -/
theorem op_eq_of_one_port (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    {b : S} (j : P b) : b = a :=
  congrArg Sigma.fst (hP ⟨b, j⟩ ⟨a, i⟩)

/-- Under a signature with at most one port across all constructors, every port of `a`
coincides with `i`. -/
theorem port_eq_of_one_port (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    (j : P a) : j = i :=
  eq_of_heq (Sigma.mk.inj (hP ⟨a, j⟩ ⟨a, i⟩)).2

/-- Wrap a tree `t` in `d` layers of constructor `a`, feeding the previous layer to every port. -/
def tower (a : S) : Nat → Tree P → Tree P
  | 0, t => t
  | d + 1, t => .node a (fun _ => tower a d t)

/-- Single-hole contextual equivalence is preserved under wrapping by any number of `a`-layers
when `P a` has a unique port `i`. -/
theorem equiv_tower {L : Tree P → Prop} {a : S} (i : P a) (hPort : ∀ j : P a, j = i)
    {t u : Tree P} (heq : Equiv L t u) (d : Nat) :
    Equiv L (tower a d t) (tower a d u) := by
  induction d with
  | zero => exact heq
  | succ d ih =>
    let e : Frame P := { op := a, port := i, rest := fun _ => tower a d t }
    have hput : ∀ x : Tree P, e.put x = .node a (fun _ => x) := fun x =>
      congrArg (Tree.node a) (funext fun j => by rw [hPort j, replace_self])
    have hstep : Equiv L (e.put (tower a d t)) (e.put (tower a d u)) :=
      equiv_put ih e
    rw [hput (tower a d t), hput (tower a d u)] at hstep
    exact hstep

/-- Under a unique port `i : P a`, single-hole equivalence `Equiv (Possible R) t u` implies
possibility agreement on `tower a d t` and `tower a d u` for every depth `d`. -/
theorem possible_tower_iff {R : Law P V} {a : S} (i : P a) (hPort : ∀ j : P a, j = i)
    {t u : Tree P} (heq : Equiv (Possible R) t u) (d : Nat) :
    Possible R (tower a d t) ↔ Possible R (tower a d u) :=
  equiv_now (equiv_tower i hPort heq d)

/-! ### Part 2: Depth Grading on Open-Input Unfoldings -/

private noncomputable def treeGradeSome (b : S) (ih : P b → Option Nat) : Option Nat :=
  open Classical in
  if h : Nonempty (P b) then (ih (Classical.choice h)).map Nat.succ else none

private noncomputable def treeGradeStep :
    (o : Option S) → (OpenPorts P o → Option Nat) → Option Nat
  | none, _ => some 0
  | some b, ih => treeGradeSome b ih

/-- Depth of an open-input unfolding tree relative to the shared open slot (canonically
interpreted as open-slot path depth under the unary `≤ 1` port-per-constructor condition):
`some k` when the tree reaches the open slot after `k` single-port steps, and `none` when
it is independent of the open slot (terminating at a zero-input constructor). -/
noncomputable def treeGrade (s : Tree (OpenPorts P)) : Option Nat :=
  Tree.rec (motive := fun _ : Tree (OpenPorts P) => Option Nat)
    (fun o _ ih => treeGradeStep o ih) s

@[simp] theorem treeGrade_none (f : OpenPorts P none → Tree (OpenPorts P)) :
    treeGrade (.node none f) = some 0 := rfl

theorem treeGrade_some_of_port {b : S} (hPort : ∀ j k : P b, j = k)
    (j : P b) (f : OpenPorts P (some b) → Tree (OpenPorts P)) :
    treeGrade (.node (some b) f) = (treeGrade (f j)).map Nat.succ := by
  change treeGradeSome b (fun i => treeGrade (f i)) = _
  unfold treeGradeSome
  rw [dif_pos (⟨j⟩ : Nonempty (P b))]
  dsimp only
  rw [hPort (Classical.choice ⟨j⟩) j]

theorem treeGrade_some_of_empty {b : S} (hb : P b → False)
    (f : OpenPorts P (some b) → Tree (OpenPorts P)) :
    treeGrade (.node (some b) f) = none := by
  change treeGradeSome b (fun i => treeGrade (f i)) = none
  unfold treeGradeSome
  exact dif_neg (fun ⟨j⟩ => hb j)

/-- If `v` is built by `t` and an open-input tree `s` of grade `some k` builds `x` under
`pin R v`, then `tower a k t` builds `x` under `R`. -/
theorem builds_tower_of_treeGrade {a : S} (i : P a)
    (hOp : ∀ b : S, P b → b = a) (hPort : ∀ j : P a, j = i)
    {R : Law P V} {t : Tree P} {v : V} (hv : Builds R t v)
    (s : Tree (OpenPorts P)) {k : Nat} {x : V}
    (hk : treeGrade s = some k) (hx : Builds (pin R v) s x) :
    Builds R (tower a k t) x := by
  induction s generalizing k x with
  | node o f ih =>
    cases o with
    | none =>
      rw [treeGrade_none] at hk
      cases hk
      rw [builds_node] at hx
      rcases hx with ⟨_, hxv, _⟩
      have hxeq : x = v := hxv
      rw [hxeq]
      exact hv
    | some b =>
      by_cases hb : Nonempty (P b)
      · rcases hb with ⟨j⟩
        rcases (hOp b j).symm with rfl
        rw [treeGrade_some_of_port (fun j₁ j₂ => (hPort j₁).trans (hPort j₂).symm) j f] at hk
        cases hfj : treeGrade (f j) with
        | none =>
          rw [hfj] at hk
          change none = some k at hk
          cases hk
        | some m =>
          rw [hfj] at hk
          change some (m + 1) = some k at hk
          cases hk
          rw [builds_node] at hx
          rcases hx with ⟨g, hR, hkids⟩
          change R a g x at hR
          rw [tower, builds_node]
          refine ⟨g, hR, fun p => ?_⟩
          have hpj : p = j := (hPort p).trans (hPort j).symm
          rw [hpj]
          exact ih j hfj (hkids j)
      · have hno : P b → False := fun j => hb ⟨j⟩
        rw [treeGrade_some_of_empty hno f] at hk
        cases hk

/-! ### Part 3: Extracting a Chain From a Realizable Tower -/

/-- Any value `w` built by `tower a d u` is the `d`-th term of an `a`-chain starting
from a value built by `u`. -/
theorem exists_chain_of_builds_tower {a : S} (i : P a) (hPort : ∀ j : P a, j = i)
    {R : Law P V} {u : Tree P} (d : Nat) {w : V} (hw : Builds R (tower a d u) w) :
    ∃ f : Nat → V, Builds R u (f 0) ∧ f d = w ∧ ∀ k, k < d → R a (fun _ => f k) (f (k + 1)) := by
  induction d generalizing w with
  | zero =>
    exact ⟨fun _ => w, hw, rfl, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ d ih =>
    rw [tower, builds_node] at hw
    rcases hw with ⟨g, hR, hkids⟩
    rcases ih (hkids i) with ⟨f, hf0, hfd, hfstep⟩
    let f' : Nat → V := fun n => if n = d + 1 then w else f n
    have hf'0 : f' 0 = f 0 := if_neg (Nat.zero_ne_add_one d)
    have hf'top : f' (d + 1) = w := if_pos rfl
    refine ⟨f', ?_, hf'top, fun k hk => ?_⟩
    · rw [hf'0]
      exact hf0
    · have hkne : k ≠ d + 1 := fun h => by
        rw [h] at hk
        exact Nat.lt_irrefl (d + 1) hk
      have hf'k : f' k = f k := if_neg hkne
      by_cases hkd : k = d
      · have hf'succ : f' (k + 1) = w := by rw [hkd]; exact hf'top
        have hfk_gi : f k = g i := by rw [hkd]; exact hfd
        have hg_eq : (fun _ : P a => g i) = g :=
          funext fun j => congrArg g (hPort j).symm
        rw [hf'k, hf'succ, hfk_gi, hg_eq]
        exact hR
      · have hsucc_ne : k + 1 ≠ d + 1 := fun h => hkd (congrArg Nat.pred h)
        have hf'succ : f' (k + 1) = f (k + 1) := if_neg hsucc_ne
        rw [hf'k, hf'succ]
        exact hfstep k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkd)

end

/-! ### Part 4: Uniform and Exact Grade Bounds -/

private theorem exists_bound_on_list {M : Type u} (grade : M → Option Nat) (l : List M) :
    ∃ b : Nat, ∀ n, n ∈ l → ∀ k, grade n = some k → k ≤ b := by
  induction l with
  | nil =>
    refine ⟨0, fun _ hn => ?_⟩
    cases hn
  | cons m ms ih =>
    rcases ih with ⟨b, hb⟩
    cases hm : grade m with
    | none =>
      refine ⟨b, fun n hn k hk => ?_⟩
      cases hn with
      | head =>
        rw [hm] at hk
        cases hk
      | tail _ hmem =>
        exact hb n hmem k hk
    | some j =>
      refine ⟨max j b, fun n hn k hk => ?_⟩
      cases hn with
      | head =>
        rw [hm] at hk
        cases hk
        exact Nat.le_max_left _ b
      | tail _ hmem =>
        exact Nat.le_trans (hb n hmem k hk) (Nat.le_max_right j b)

private theorem exists_exact_grade_bound {M : Type u} (grade : M → Option Nat)
    {b : Nat} (hb : ∀ n k, grade n = some k → k ≤ b) :
    ∃ d : Nat, (∀ n k, grade n = some k → k ≤ d) ∧ (d = 0 ∨ ∃ n, grade n = some d) := by
  induction b with
  | zero =>
    exact ⟨0, hb, Or.inl rfl⟩
  | succ b ih =>
    by_cases hex : ∃ n, grade n = some (b + 1)
    · exact ⟨b + 1, hb, Or.inr hex⟩
    · apply ih
      intro n k hk
      have hne : k ≠ b + 1 := fun h => hex ⟨n, hk.trans (congrArg some h)⟩
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hb n k hk) hne)

/-! ### Part 5: Core Depth Reduction and `FiniteTransfer` Sufficiency -/

/-- Stronger structural core for a one-port signature: if `⟨a, i⟩` is the unique port in
`Sigma P`, then any unfolding `E.Unfolds s` (over an arbitrary, possibly infinite node
type `M`) whose open-slot grades `treeGrade (s n)` admit a uniform upper bound `b` has an
exact minimal bound `d` (`d = 0 ∨ ∃ n, treeGrade (s n) = some d`, where `d = 0` also
covers diagrams with no open-slot node) such that for every law `R` with baseline
feasibility `∃ v₀, E.Feasible (pin R v₀)` (needed only in the backward direction to
preserve unaffected closed `none` branches) and every source tree `u`,
`MayUse R (Builds R u) E` holds if and only if `tower a d u` is possible under `R`. -/
theorem exists_depth_mayUse_iff_possible_tower_of_bounded
    {S : Type u} {P : S → Type u} {M : Type u}
    (hP : ∀ x y : Sigma P, x = y) {a : S} (i : P a)
    (E : Diagram (OpenPorts P) M)
    {s : M → Tree (OpenPorts P)} (hs : E.Unfolds s)
    {b : Nat} (hb : ∀ n k, treeGrade (s n) = some k → k ≤ b) :
    ∃ d : Nat,
      (∀ n k, treeGrade (s n) = some k → k ≤ d) ∧
      (d = 0 ∨ ∃ n, treeGrade (s n) = some d) ∧
      ∀ {V : Type u} (R : Law P V),
        (∃ v₀ : V, E.Feasible (pin R v₀)) →
        ∀ u : Tree P, MayUse R (Builds R u) E ↔ Possible R (tower a d u) := by
  have hOp : ∀ c : S, P c → c = a := fun c j => op_eq_of_one_port hP i j
  have hPort : ∀ j : P a, j = i := port_eq_of_one_port hP i
  let grade : M → Option Nat := fun n => treeGrade (s n)
  rcases exists_exact_grade_bound grade hb with ⟨d, hle, hwit⟩
  refine ⟨d, hle, hwit, ?_⟩
  intro V R hfeas₀ u
  constructor
  · rintro ⟨v, hv, g, hg⟩
    cases hwit with
    | inl h0 =>
      rw [h0]
      exact ⟨v, hv⟩
    | inr hex =>
      rcases hex with ⟨n, hn⟩
      have hn' : treeGrade (s n) = some d := hn
      have hbn : Builds (pin R v) (s n) (g n) := E.runs_builds hs hg n
      exact ⟨g n, builds_tower_of_treeGrade i hOp hPort hv (s n) hn' hbn⟩
  · rintro ⟨w, hw_u⟩
    rcases hfeas₀ with ⟨v₀, g₀, hg₀⟩
    rcases exists_chain_of_builds_tower i hPort d hw_u with ⟨f, hf0, _, hfstep⟩
    let g : M → V := fun n =>
      match grade n with
      | none => g₀ n
      | some k => f k
    have hstep : ∀ (n : M) (o : Option S) (src : OpenPorts P o → M),
        s n = .node o (fun j => s (src j)) →
        pin R v₀ o (fun j => g₀ (src j)) (g₀ n) →
        pin R (f 0) o (fun j => g (src j)) (g n) := by
      intro n o src hsn hrun₀
      cases o with
      | none =>
        have hgn : grade n = some 0 := by
          change treeGrade (s n) = some 0
          rw [hsn, treeGrade_none]
        change g n = f 0
        dsimp only [g]
        rw [hgn]
      | some c =>
        change R c (fun j => g₀ (src j)) (g₀ n) at hrun₀
        change R c (fun j => g (src j)) (g n)
        by_cases hc : Nonempty (P c)
        · rcases hc with ⟨j₀⟩
          rcases (hOp c j₀).symm with rfl
          have hgn : grade n = (grade (src j₀)).map Nat.succ := by
            change treeGrade (s n) = (treeGrade (s (src j₀))).map Nat.succ
            rw [hsn]
            exact treeGrade_some_of_port (fun j₁ j₂ => (hPort j₁).trans (hPort j₂).symm)
              j₀ (fun j => s (src j))
          cases hsrc : grade (src j₀) with
          | none =>
            have hgn' : grade n = none :=
              hgn.trans (congrArg (Option.map Nat.succ) hsrc)
            have hgn_val : g n = g₀ n := by dsimp only [g]; rw [hgn']
            have hsrc_val : (fun j : P a => g (src j)) = fun j : P a => g₀ (src j) := by
              funext j
              have hjj₀ : j = j₀ := (hPort j).trans (hPort j₀).symm
              dsimp only [g]
              rw [hjj₀, hsrc]
            rw [hsrc_val, hgn_val]
            exact hrun₀
          | some k =>
            have hgn' : grade n = some (k + 1) :=
              hgn.trans (congrArg (Option.map Nat.succ) hsrc)
            have hgn_val : g n = f (k + 1) := by dsimp only [g]; rw [hgn']
            have hsrc_val : (fun j : P a => g (src j)) = fun _ : P a => f k := by
              funext j
              have hjj₀ : j = j₀ := (hPort j).trans (hPort j₀).symm
              dsimp only [g]
              rw [hjj₀, hsrc]
            have hlt : k < d := hle n (k + 1) hgn'
            rw [hsrc_val, hgn_val]
            exact hfstep k hlt
        · have hno : P c → False := fun j => hc ⟨j⟩
          have hgn : grade n = none := by
            change treeGrade (s n) = none
            rw [hsn]
            exact treeGrade_some_of_empty hno (fun j => s (src j))
          have hgn_val : g n = g₀ n := by dsimp only [g]; rw [hgn]
          have hsrc_val : (fun j : P c => g (src j)) = fun j : P c => g₀ (src j) :=
            funext fun j => False.elim (hno j)
          rw [hsrc_val, hgn_val]
          exact hrun₀
    exact ⟨f 0, hf0, g, fun n => hstep n (E.op n) (E.src n) (hs n) (hg₀ n)⟩

/-- Finite-cover corollary of `exists_depth_mayUse_iff_possible_tower_of_bounded`: every
finite well-founded open-input diagram `E` under a unique port `⟨a, i⟩` admits a fixed
chain depth `d` reducing `MayUse R (Builds R u) E` to `Possible R (tower a d u)` whenever
`E` is feasible for at least one source value. -/
theorem exists_depth_mayUse_iff_possible_tower {S : Type u} {P : S → Type u} {M : Type u}
    (hP : ∀ x y : Sigma P, x = y) {a : S} (i : P a)
    (E : Diagram (OpenPorts P) M)
    (hw : WellFounded E.Earlier) (hcov : Covered (fun _ : M => True)) :
    ∃ d : Nat, ∀ {V : Type u} (R : Law P V),
      (∃ v₀ : V, E.Feasible (pin R v₀)) →
      ∀ u : Tree P, MayUse R (Builds R u) E ↔ Possible R (tower a d u) := by
  rcases E.unfolds_iff.mpr hw with ⟨s, hs⟩
  rcases hcov with ⟨l, hl⟩
  rcases exists_bound_on_list (fun n => treeGrade (s n)) l with ⟨b, hb⟩
  rcases exists_depth_mayUse_iff_possible_tower_of_bounded hP i E hs
      (fun n k hk => hb n (hl n True.intro) k hk) with ⟨d, _, _, hd⟩
  exact ⟨d, hd⟩

/-- Sufficiency for finite well-founded shared-diagram substitutability under arbitrary
(possibly nondeterministic) local laws: whenever `Sigma P` has at most one element
(at most one constructor-port pair across the entire signature), single-hole contextual
equivalence `Equiv (Possible R) t u` implies `FiniteTransfer R (Builds R t) (Builds R u)`. -/
theorem finiteTransfer_of_one_port {S : Type u} {P : S → Type u} {V : Type u}
    (hP : ∀ i j : Sigma P, i = j) (R : Law P V) {t u : Tree P}
    (heq : Equiv (Possible R) t u) :
    FiniteTransfer R (Builds R t) (Builds R u) := by
  intro M E hw hcov hmay
  by_cases hne : Nonempty (Sigma P)
  · rcases hne with ⟨⟨a, i⟩⟩
    have hfeas₀ : ∃ v₀ : V, E.Feasible (pin R v₀) := by
      rcases hmay with ⟨v, _, hfeas⟩
      exact ⟨v, hfeas⟩
    rcases exists_depth_mayUse_iff_possible_tower hP i E hw hcov with ⟨d, hd⟩
    have hpt : Possible R (tower a d t) := (hd R hfeas₀ t).mp hmay
    have hpu : Possible R (tower a d u) :=
      (possible_tower_iff i (port_eq_of_one_port hP i) heq d).mp hpt
    exact (hd R hfeas₀ u).mpr hpu
  · have hno : ∀ b : S, P b → False := fun b j => hne ⟨⟨b, j⟩⟩
    exact (mayUse_iff_of_no_ports hno R heq E).mp hmay

end Intrinsic.Formation
