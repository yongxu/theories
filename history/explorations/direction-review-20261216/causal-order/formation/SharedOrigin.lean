import BranchAssignment

/-!
# SharedOrigin: Exact Non-Identifiability Boundary for Shared Formations

Given a rooted, well-founded (unfolding) formation diagram `D : Diagram P N`,
tree-level realizability `Possible R` — and even the entire tree-to-value table
`Builds R` — can fail to determine whether `D` admits a global run `D.Feasible R`
when a single formation node is reused along multiple backward paths from `D.root`.

Two structural distinctions govern this boundary:

1. **Node identity (`D.NoSharing`) vs. repeated constructors or tree shapes.**
   `D.NoSharing` forbids a single node `n : N` from being reachable along two
   distinct root-to-`n` port addresses `p ≠ q`. It does *not* forbid two distinct
   nodes `n₁ ≠ n₂` from sharing the same constructor `D.op n₁ = D.op n₂` or even
   unfolding to identical subtrees `t n₁ = t n₂`; distinct nodes represent separate
   formations that may realize independently.
2. **Single-value coherence of a shared product.**
   A run `D.Runs R v` assigns one value `v n : V` to each node `n`, so every
   downstream port citing `n` must receive that *same* realized value rather than
   two independently chosen values buildable from `t n`. When `R` is nondeterministic,
   the twin boundary laws `loose L` and `routed L` on the same carrier
   `Tree P × Addr P` agree on every `(t, v)` in `Builds`, yet split `D` whenever
   `L (t D.root) ∧ ¬ D.NoSharing`. By contrast, if `R` is `Determinate`, each tree
   builds at most one value, so tree-level feasibility of `t D.root` already
   determines `D.Feasible R` even with sharing.

The twin laws `loose L` and `routed L` serve solely as a mathematical boundary
construction demonstrating what tree-level feasibility cannot distinguish, not as
additional physical assumptions.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {N V : Type u}

/-- Monotonicity of bottom-up tree realizability under pointwise inclusion of laws. -/
theorem builds_mono {R₁ R₂ : Law P V} (hle : ∀ a g v, R₁ a g v → R₂ a g v)
    {t : Tree P} {v : V} (h : Builds R₁ t v) : Builds R₂ t v := by
  induction t generalizing v with
  | node a f ih =>
    rw [Builds] at h ⊢
    rcases h with ⟨g, hR, hkids⟩
    exact ⟨g, hle a g v hR, fun i => ih i (hkids i)⟩

/-- Boundary-construction law on `Tree P × Addr P`: enforces `L` and records the
assembled formation tree in the first component while leaving the address tag
unconstrained. -/
def loose (L : Tree P → Prop) : Law P (Tree P × Addr P) :=
  fun a g v =>
    L (.node a (fun i => (g i).1)) ∧
    v.1 = .node a (fun i => (g i).1)

/-- Boundary-construction law on `Tree P × Addr P`: imposes the same tree condition
as `loose L` and additionally requires each child's tag to match its use-site address
`⟨a, i⟩ :: v.2` relative to the parent's tag. Used solely as a boundary witness,
not an extra physical assumption. -/
def routed (L : Tree P → Prop) : Law P (Tree P × Addr P) :=
  fun a g v =>
    L (.node a (fun i => (g i).1)) ∧
    v.1 = .node a (fun i => (g i).1) ∧
    ∀ i, (g i).2 = ⟨a, i⟩ :: v.2

/-- Every transition permitted by `routed L` is permitted by `loose L`. -/
theorem routed_le_loose (L : Tree P → Prop) (a : S) (g : P a → Tree P × Addr P)
    (v : Tree P × Addr P) (h : routed L a g v) : loose L a g v :=
  ⟨h.1, h.2.1⟩

/-- Sufficiency for `routed L`: under a hereditary predicate `L`, any tree in `L`
builds `(t, addr)` for every root address `addr` by extending the address to each
child port. -/
theorem builds_routed_of {L : Tree P → Prop} (hL : Hereditary L)
    {t : Tree P} (ht : L t) (addr : Addr P) :
    Builds (routed L) t (t, addr) := by
  revert ht addr
  induction t with
  | node a f ih =>
    intro ht addr
    rw [Builds]
    refine ⟨fun i => (f i, ⟨a, i⟩ :: addr), ⟨ht, rfl, fun _ => rfl⟩, fun i => ?_⟩
    exact ih i (hL ht i) (⟨a, i⟩ :: addr)

/-- Necessity for `loose L`: any built value for `t` witnesses `L t` and has first
projection `t`. -/
theorem builds_loose_mp {L : Tree P → Prop} {t : Tree P} {v : Tree P × Addr P}
    (h : Builds (loose L) t v) : L t ∧ v.1 = t := by
  induction t generalizing v with
  | node a f ih =>
    rw [Builds] at h
    rcases h with ⟨g, ⟨hLnode, hv1⟩, hkids⟩
    have hg : (fun i => (g i).1) = f := funext fun i => (ih i (hkids i)).2
    rw [hg] at hLnode hv1
    exact ⟨hLnode, hv1⟩

/-- Under a hereditary `L`, `routed L` builds `(u, addr)` from `t` if and only if
`L t` and `u = t` (independently of `addr`). -/
theorem builds_routed {L : Tree P → Prop} (hL : Hereditary L)
    (t u : Tree P) (addr : Addr P) :
    Builds (routed L) t (u, addr) ↔ L t ∧ u = t := by
  constructor
  · intro h
    exact builds_loose_mp (builds_mono (routed_le_loose L) h)
  · rintro ⟨ht, rfl⟩
    exact builds_routed_of hL ht addr

/-- Under a hereditary `L`, `loose L` builds `(u, addr)` from `t` if and only if
`L t` and `u = t` (independently of `addr`). -/
theorem builds_loose {L : Tree P → Prop} (hL : Hereditary L)
    (t u : Tree P) (addr : Addr P) :
    Builds (loose L) t (u, addr) ↔ L t ∧ u = t := by
  constructor
  · exact builds_loose_mp
  · rintro ⟨ht, rfl⟩
    exact builds_mono (routed_le_loose L) (builds_routed_of hL ht addr)

/-- `routed L` and `loose L` have identical `Builds` tables across every formation
tree and every output value on their shared carrier `Tree P × Addr P`. -/
theorem builds_routed_iff_loose {L : Tree P → Prop} (hL : Hereditary L)
    (t : Tree P) (v : Tree P × Addr P) :
    Builds (routed L) t v ↔ Builds (loose L) t v := by
  rcases v with ⟨u, addr⟩
  exact (builds_routed hL t u addr).trans (builds_loose hL t u addr).symm

/-- Tree-level feasibility of `loose L` coincides with `L`. -/
theorem possible_loose {L : Tree P → Prop} (hL : Hereditary L) (t : Tree P) :
    Possible (loose L) t ↔ L t := by
  constructor
  · rintro ⟨⟨u, addr⟩, hv⟩
    exact ((builds_loose hL t u addr).mp hv).1
  · intro ht
    exact ⟨(t, []), (builds_loose hL t t []).mpr ⟨ht, rfl⟩⟩

/-- Tree-level feasibility of `routed L` coincides with `L`. -/
theorem possible_routed {L : Tree P → Prop} (hL : Hereditary L) (t : Tree P) :
    Possible (routed L) t ↔ L t := by
  constructor
  · rintro ⟨⟨u, addr⟩, hv⟩
    exact ((builds_routed hL t u addr).mp hv).1
  · intro ht
    exact ⟨(t, []), (builds_routed hL t t []).mpr ⟨ht, rfl⟩⟩

namespace Diagram

variable (D : Diagram P N)

/-- Monotonicity of diagram runs under pointwise inclusion of formation laws. -/
theorem runs_mono {R₁ R₂ : Law P V} (hle : ∀ a g v, R₁ a g v → R₂ a g v)
    {v : N → V} (hv : D.Runs R₁ v) : D.Runs R₂ v :=
  fun n => hle (D.op n) (fun i => v (D.src n i)) (v n) (hv n)

/-- On a rooted unfolding diagram, `loose L` is feasible if and only if the root
unfolding satisfies `L`, witnessed by pairing `t` with the empty address `[]`. -/
theorem feasible_loose {L : Tree P → Prop} (hL : Hereditary L) (hroot : D.Rooted)
    {t : N → Tree P} (ht : D.Unfolds t) :
    D.Feasible (loose L) ↔ L (t D.root) := by
  constructor
  · intro h
    exact (possible_loose hL (t D.root)).mp (D.possible_of_feasible ht h)
  · intro hr
    refine ⟨fun n => (t n, []), fun n => ?_⟩
    obtain ⟨p, hp⟩ := hroot n
    have htn : L (t n) := D.live_of_at hL ht hr hp
    rw [ht n] at htn
    exact ⟨htn, ht n⟩

/-- In any run of `routed L`, every node reached along backward path `p` from
`D.root` carries address tag `p ++ (v D.root).2`. -/
theorem runs_routed_addr {L : Tree P → Prop} {v : N → Tree P × Addr P}
    (hv : D.Runs (routed L) v) {n : N} {p : Addr P} (h : D.At n p) :
    (v n).2 = p ++ (v D.root).2 := by
  induction h with
  | root => rfl
  | @down m q _ i ih =>
    have hstep : (v (D.src m i)).2 = ⟨D.op m, i⟩ :: (v m).2 := (hv m).2.2 i
    rw [hstep, ih]
    rfl

/-- Any run of `routed L` forces `D.NoSharing`: because the run assigns one value
`v n` across all ports citing `n`, two root-to-`n` paths must yield equal prefixes
before `(v D.root).2`. -/
theorem noSharing_of_feasible_routed {L : Tree P → Prop}
    (h : D.Feasible (routed L)) : D.NoSharing := by
  rcases h with ⟨v, hv⟩
  intro n p q hp hq
  have h1 : (v n).2 = p ++ (v D.root).2 := D.runs_routed_addr hv hp
  have h2 : (v n).2 = q ++ (v D.root).2 := D.runs_routed_addr hv hq
  exact List.append_cancel_right (h1.symm.trans h2)

/-- On a rooted unfolding diagram, `routed L` is feasible if and only if the root
unfolding satisfies `L` and no reachable node is shared across distinct addresses. -/
theorem feasible_routed {L : Tree P → Prop} (hL : Hereditary L) (hroot : D.Rooted)
    {t : N → Tree P} (ht : D.Unfolds t) :
    D.Feasible (routed L) ↔ L (t D.root) ∧ D.NoSharing := by
  constructor
  · intro h
    exact ⟨(possible_routed hL (t D.root)).mp (D.possible_of_feasible ht h),
      D.noSharing_of_feasible_routed h⟩
  · rintro ⟨hr, hns⟩
    have hiff : D.Feasible (routed L) ↔ Possible (routed L) (t D.root) :=
      feasible_iff_of_noSharing D hroot hns ht
    exact hiff.mpr ((possible_routed hL (t D.root)).mpr hr)

/-- Exact divergence of the twin laws `loose L` and `routed L` on `D`: despite
sharing carrier `Tree P × Addr P` and agreeing pointwise on `Builds`, `loose L`
is feasible while `routed L` is infeasible if and only if `L (t D.root) ∧ ¬ D.NoSharing`. -/
theorem loose_and_not_routed_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hroot : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    (D.Feasible (loose L) ∧ ¬ D.Feasible (routed L)) ↔
      L (t D.root) ∧ ¬ D.NoSharing := by
  rw [D.feasible_loose hL hroot ht, D.feasible_routed hL hroot ht]
  constructor
  · rintro ⟨hr, hnot⟩
    exact ⟨hr, fun hns => hnot ⟨hr, hns⟩⟩
  · rintro ⟨hr, hnot⟩
    exact ⟨hr, fun h => hnot h.2⟩

/-- Universal feasibility over all laws realizing `L`: every law with `Possible R = L`
makes `D` feasible if and only if `L (t D.root)` and `D` has no shared reachable nodes. -/
theorem forall_feasible_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hroot : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    (∀ (V : Type u) (R : Law P V), (∀ u, Possible R u ↔ L u) → D.Feasible R) ↔
      L (t D.root) ∧ D.NoSharing := by
  constructor
  · intro hall
    exact (D.feasible_routed hL hroot ht).mp
      (hall (Tree P × Addr P) (routed L) (possible_routed hL))
  · rintro ⟨hr, hns⟩ V R hR
    have hiff : D.Feasible R ↔ Possible R (t D.root) :=
      feasible_iff_of_noSharing D hroot hns ht
    exact hiff.mpr ((hR (t D.root)).mpr hr)

/-- Existential feasibility over all laws realizing `L`: at least one law with
`Possible R = L` makes `D` feasible if and only if `L (t D.root)`. -/
theorem exists_feasible_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hroot : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    (∃ (V : Type u) (R : Law P V), (∀ u, Possible R u ↔ L u) ∧ D.Feasible R) ↔
      L (t D.root) := by
  constructor
  · rintro ⟨_, R, hR, hfeas⟩
    exact (hR (t D.root)).mp (D.possible_of_feasible ht hfeas)
  · intro hr
    exact ⟨Tree P × Addr P, loose L, possible_loose hL,
      (D.feasible_loose hL hroot ht).mpr hr⟩

/-- General non-identifiability boundary: two realizations of `L` (over arbitrary
carriers) can assign opposite feasibility to `D` if and only if
`L (t D.root) ∧ ¬ D.NoSharing`. -/
theorem exists_split_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hroot : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    (∃ (V₁ : Type u) (R₁ : Law P V₁) (V₂ : Type u) (R₂ : Law P V₂),
        (∀ u, Possible R₁ u ↔ L u) ∧ (∀ u, Possible R₂ u ↔ L u) ∧
        D.Feasible R₁ ∧ ¬ D.Feasible R₂) ↔
      L (t D.root) ∧ ¬ D.NoSharing := by
  constructor
  · rintro ⟨_, R₁, _, R₂, hR₁, hR₂, h1, h2⟩
    have hr : L (t D.root) := (hR₁ (t D.root)).mp (D.possible_of_feasible ht h1)
    refine ⟨hr, fun hns => h2 ?_⟩
    have hiff : D.Feasible R₂ ↔ Possible R₂ (t D.root) :=
      feasible_iff_of_noSharing D hroot hns ht
    exact hiff.mpr ((hR₂ (t D.root)).mpr hr)
  · rintro ⟨hr, hnot⟩
    refine ⟨Tree P × Addr P, loose L, Tree P × Addr P, routed L,
      possible_loose hL, possible_routed hL, ?_⟩
    exact (D.loose_and_not_routed_iff hL hroot ht).mpr ⟨hr, hnot⟩

/-- Strengthened non-identifiability boundary: even when both laws live on the same
carrier `Tree P × Addr P`, realize the same `L`, and have identical full `Builds`
tables across all trees and outputs, they split `D` if and only if
`L (t D.root) ∧ ¬ D.NoSharing`. -/
theorem exists_same_carrier_builds_split_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hroot : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    (∃ (R₁ R₂ : Law P (Tree P × Addr P)),
        (∀ u, Possible R₁ u ↔ L u) ∧
        (∀ u, Possible R₂ u ↔ L u) ∧
        (∀ u v, Builds R₁ u v ↔ Builds R₂ u v) ∧
        D.Feasible R₁ ∧ ¬ D.Feasible R₂) ↔
      L (t D.root) ∧ ¬ D.NoSharing := by
  constructor
  · rintro ⟨R₁, R₂, hR₁, hR₂, _, h1, h2⟩
    exact (D.exists_split_iff hL hroot ht).mp
      ⟨Tree P × Addr P, R₁, Tree P × Addr P, R₂, hR₁, hR₂, h1, h2⟩
  · rintro ⟨hr, hnot⟩
    refine ⟨loose L, routed L, possible_loose hL, possible_routed hL,
      fun u v => (builds_routed_iff_loose hL u v).symm, ?_⟩
    exact (D.loose_and_not_routed_iff hL hroot ht).mpr ⟨hr, hnot⟩

/-- For any determinate law realizing `L`, tree-level feasibility of `t D.root`
already determines `D.Feasible R`, even when `D` has shared nodes (`¬ D.NoSharing`). -/
theorem feasible_iff_of_determinate_realizing {L : Tree P → Prop}
    (hroot : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t)
    {R : Law P V} (hdet : Determinate R) (hR : ∀ u, Possible R u ↔ L u) :
    D.Feasible R ↔ L (t D.root) := by
  have hiff : D.Feasible R ↔ Possible R (t D.root) :=
    feasible_iff_of_determinate D hroot hdet ht
  exact hiff.trans (hR (t D.root))

/-- Contrast with `forall_feasible_iff`: restricting to determinate realizations of
`L` removes the `D.NoSharing` obstruction completely. -/
theorem forall_determinate_feasible_iff {L : Tree P → Prop} (hL : Hereditary L)
    (hroot : D.Rooted) {t : N → Tree P} (ht : D.Unfolds t) :
    (∀ (V : Type u) (R : Law P V), Determinate R → (∀ u, Possible R u ↔ L u) → D.Feasible R) ↔
      L (t D.root) := by
  constructor
  · intro hall
    exact (D.feasible_literal hL hroot ht).mp
      (hall (Tree P) (literal L) (determinate_literal L) (possible_literal hL))
  · intro hr V R hdet hR
    exact (D.feasible_iff_of_determinate_realizing hroot ht hdet hR).mpr hr

end Diagram

end Intrinsic.Formation
