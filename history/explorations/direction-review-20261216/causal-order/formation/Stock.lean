import Material

/-!
# Stock: Layered Formation Materials and First Layer of Separation

This module stratifies feasible formation trees under `L : Tree P → Prop` by formation
height, without presupposing any physical clock, external observer, or fixed beneficiary.

- `Stock L n t` asserts that `t` is feasible under `L` and has formation depth at most
  `n`: layer `0` consists of feasible zero-input trees (empty port type), and layer
  `n + 1` consists of feasible nodes whose immediate prerequisites all belong to
  `Stock L n`. Stock is cumulative (`stock_step`, `stock_mono`), so `SameWith L (Stock L n)`
  refines monotonically with `n` (`sameWith_stock_mono`).
- For arbitrary port types `P`, whenever layer `n + 1` introduces a distinction absent
  at layer `n` under `Hereditary L`, `new_partner_at_layer` extracts a newly formed
  partner `.node a f` (in `Stock L (n + 1)` outside `Stock L n`, with every prerequisite
  `f i` already in `Stock L n`) that separates two feasible histories—previously
  indistinguishable under `Stock L n`—after a single combination and an old-material
  suffix. Here "first" refers to formation layer `n → n + 1`, not physical time.
- Under `FinitePorts P` and `Hereditary L`, every feasible tree enters some finite layer
  `Stock L n` (`exists_stock_of_live`), every feasible context enters some `Stock L n`
  (`exists_stock_uses`), and full contextual equivalence coincides with layerwise
  indistinguishability `∀ n, SameWith L (Stock L n) x y`
  (`equiv_iff_forall_sameWith_stock`). Consequently, any pair indistinguishable at layer
  `0` yet not contextually equivalent admits a unique earliest layer transition
  `n → n + 1` (`earliest_layer_transition`, `earliest_layer_unique`) witnessed by a
  newly formed partner (`earliest_partner_of_separable`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u}

/-- Formation stock at layer `n`: feasible trees under `L` of formation height at most `n`.
Layer `0` holds feasible zero-input formations (empty port type); layer `n + 1` holds
feasible nodes whose immediate prerequisites all lie in layer `n`. The index `n` tracks
formation depth, not physical time. -/
def Stock (L : Tree P → Prop) : Nat → Tree P → Prop
  | 0, .node a f => L (.node a f) ∧ (P a → False)
  | n + 1, .node a f => L (.node a f) ∧ ∀ i, Stock L n (f i)

@[simp] theorem stock_zero (L : Tree P → Prop) (a : S) (f : P a → Tree P) :
    Stock L 0 (.node a f) ↔ L (.node a f) ∧ (P a → False) :=
  Iff.rfl

@[simp] theorem stock_succ (L : Tree P → Prop) (n : Nat) (a : S) (f : P a → Tree P) :
    Stock L (n + 1) (.node a f) ↔ L (.node a f) ∧ ∀ i, Stock L n (f i) :=
  Iff.rfl

theorem stock_live {L : Tree P → Prop} {n : Nat} {t : Tree P} (h : Stock L n t) : L t := by
  cases n with
  | zero =>
    cases t with
    | node a f => exact ((stock_zero L a f).mp h).1
  | succ k =>
    cases t with
    | node a f => exact ((stock_succ L k a f).mp h).1

/-- Formation stock is cumulative: every tree in layer `n` belongs to layer `n + 1`. -/
theorem stock_step {L : Tree P → Prop} {n : Nat} {t : Tree P} (h : Stock L n t) :
    Stock L (n + 1) t := by
  induction n generalizing t with
  | zero =>
    cases t with
    | node a f =>
      rcases (stock_zero L a f).mp h with ⟨hL, hempty⟩
      exact (stock_succ L 0 a f).mpr ⟨hL, fun i => False.elim (hempty i)⟩
  | succ k ih =>
    cases t with
    | node a f =>
      rcases (stock_succ L k a f).mp h with ⟨hL, hkids⟩
      exact (stock_succ L (k + 1) a f).mpr ⟨hL, fun i => ih (hkids i)⟩

theorem stock_mono {L : Tree P → Prop} {m n : Nat} (hmn : m ≤ n) {t : Tree P}
    (h : Stock L m t) : Stock L n t := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact stock_step ih

/-- Layerwise indistinguishability refines monotonically as formation layers grow. -/
theorem sameWith_stock_mono {L : Tree P → Prop} {m n : Nat} (hmn : m ≤ n)
    {x y : Tree P} (h : SameWith L (Stock L n) x y) :
    SameWith L (Stock L m) x y :=
  SameWith.mono (fun _ ht => stock_mono hmn ht) h

private theorem tree_eq_node (t : Tree P) :
    ∃ (a : S) (f : P a → Tree P), t = .node a f := by
  cases t with
  | node a f => exact ⟨a, f, rfl⟩

/-- Whenever formation layer `n + 1` introduces a distinction between `x` and `y`
absent at layer `n` (for a hereditary `L` and arbitrary port types `P`), there exist
a layer-`n + 1` prefix `c`, a single frame `e` ready at layer `n + 1` but not at
layer `n`, an old-material suffix `d` using only `Stock L n`, and a non-focal port
`j ≠ e.port` carrying a newly formed partner `.node a f` (in `Stock L (n + 1)` outside
`Stock L n`, with every prerequisite `f i` already in `Stock L n`) such that the two
feasible histories `plug c x` and `plug c y` agree under `Stock L n` yet separate via
`d` immediately after combining through `e`. "First" refers to this material layer
`n → n + 1`, not physical time. -/
theorem new_partner_at_layer
    {L : Tree P → Prop} (hL : Hereditary L) {n : Nat} {x y : Tree P}
    (hn : SameWith L (Stock L n) x y)
    (hn1 : ¬ SameWith L (Stock L (n + 1)) x y) :
    ∃ (c : List (Frame P)) (e : Frame P) (d : List (Frame P))
      (j : P e.op) (a : S) (f : P a → Tree P),
      Uses (Stock L (n + 1)) c ∧
      Ready (Stock L (n + 1)) e ∧
      ¬ Ready (Stock L n) e ∧
      j ≠ e.port ∧
      e.rest j = .node a f ∧
      Stock L (n + 1) (.node a f) ∧
      ¬ Stock L n (.node a f) ∧
      (∀ i, Stock L n (f i)) ∧
      Uses (Stock L n) d ∧
      L (plug c x) ∧ L (plug c y) ∧
      SameWith L (Stock L n) (plug c x) (plug c y) ∧
      ¬ (L (plug d (e.put (plug c x))) ↔ L (plug d (e.put (plug c y)))) := by
  rcases first_material_separation hL hn hn1 with
    ⟨c, e, d, hc, he1, heNot0, ⟨j, hjne, hj1, hjNot0⟩, hd, hu, hv, huv, hsep⟩
  rcases tree_eq_node (e.rest j) with ⟨a, f, hrest⟩
  rw [hrest] at hj1 hjNot0
  have hkids : ∀ i, Stock L n (f i) := ((stock_succ L n a f).mp hj1).2
  exact ⟨c, e, d, j, a, f, hc, he1, heNot0, hjne, hrest, hj1, hjNot0, hkids,
    hd, hu, hv, huv, hsep⟩

/-- Global exact criterion at layer `n → n + 1`: layer `n + 1` adds no new distinctions
over layer `n` if and only if every frame ready at layer `n + 1` preserves
`SameWith L (Stock L n)`. Holds for arbitrary port types `P` and arbitrary `L`. -/
theorem noNewDistinction_stock_iff (L : Tree P → Prop) (n : Nat) :
    (∀ x y : Tree P, SameWith L (Stock L (n + 1)) x y ↔ SameWith L (Stock L n) x y) ↔
      (∀ (e : Frame P), Ready (Stock L (n + 1)) e →
        ∀ x y : Tree P, SameWith L (Stock L n) x y →
          SameWith L (Stock L n) (e.put x) (e.put y)) :=
  noNewDistinction_iff_ready_preserves (fun _ h => stock_step h)

private theorem nat_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem nat_le_add_left (a b : Nat) : b ≤ a + b := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact Nat.le.refl
  | succ _ ih =>
    rw [Nat.succ_add]
    exact Nat.le.step ih

private theorem exists_nat_bound_of_list {α : Type u} {Q : α → Nat → Prop}
    (hmono : ∀ a m n, m ≤ n → Q a m → Q a n)
    (l : List α) (h : ∀ a, a ∈ l → ∃ n, Q a n) :
    ∃ N : Nat, ∀ a, a ∈ l → Q a N := by
  induction l with
  | nil => exact ⟨0, fun _ ha => nomatch ha⟩
  | cons x xs ih =>
    rcases h x (List.Mem.head xs) with ⟨nx, hnx⟩
    rcases ih (fun a ha => h a (List.Mem.tail x ha)) with ⟨nxs, hnxs⟩
    refine ⟨nx + nxs, fun a ha => ?_⟩
    cases ha with
    | head => exact hmono x nx (nx + nxs) (nat_le_add_right nx nxs) hnx
    | tail _ hmem => exact hmono a nxs (nx + nxs) (nat_le_add_left nx nxs) (hnxs a hmem)

/-- Under `Hereditary L` and `FinitePorts P`, every feasible formation tree enters
some finite formation layer `Stock L n`. -/
theorem exists_stock_of_live {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P)
    {t : Tree P} (ht : L t) : ∃ n : Nat, Stock L n t := by
  induction t with
  | node a f ih =>
    rcases hf a with ⟨l, hl⟩
    rcases exists_nat_bound_of_list (Q := fun i n => Stock L n (f i))
      (fun _ _ _ hmn h => stock_mono hmn h) l (fun i _ => ih i (hL ht i)) with ⟨N, hN⟩
    exact ⟨N + 1, (stock_succ L N a f).mpr ⟨ht, fun i => hN i (hl i)⟩⟩

/-- Under `Hereditary L` and `FinitePorts P`, every frame whose non-focal siblings are
feasible under `L` becomes ready at some finite formation layer `Stock L n`. -/
theorem exists_stock_ready {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P)
    {e : Frame P} (he : Ready L e) : ∃ n : Nat, Ready (Stock L n) e := by
  rcases hf e.op with ⟨l, hl⟩
  have hstep : ∀ j, j ∈ l → ∃ n : Nat, j ≠ e.port → Stock L n (e.rest j) := by
    intro j _
    by_cases hj : j = e.port
    · exact ⟨0, fun hne => False.elim (hne hj)⟩
    · rcases exists_stock_of_live hL hf (he j hj) with ⟨n, hn⟩
      exact ⟨n, fun _ => hn⟩
  rcases exists_nat_bound_of_list (Q := fun j n => j ≠ e.port → Stock L n (e.rest j))
    (fun _ _ _ hmn h hj => stock_mono hmn (h hj)) l hstep with ⟨N, hN⟩
  exact ⟨N, fun j hj => hN j (hl j) hj⟩

/-- Under `Hereditary L` and `FinitePorts P`, every context whose non-focal siblings
are feasible under `L` draws all of them from some finite formation layer `Stock L n`. -/
theorem exists_stock_uses {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P)
    {c : List (Frame P)} (hc : Uses L c) : ∃ n : Nat, Uses (Stock L n) c := by
  rcases exists_nat_bound_of_list (Q := fun e n => Ready (Stock L n) e)
    (fun _ _ _ hmn h => h.mono (fun _ ht => stock_mono hmn ht)) c
    (fun e he => exists_stock_ready hL hf (hc e he)) with ⟨N, hN⟩
  exact ⟨N, hN⟩

/-- Under `Hereditary L` and `FinitePorts P`, full contextual equivalence coincides with
indistinguishability across all finite formation layers `Stock L n`. -/
theorem equiv_iff_forall_sameWith_stock {L : Tree P → Prop} (hL : Hereditary L)
    (hf : FinitePorts P) {x y : Tree P} :
    Equiv L x y ↔ ∀ n : Nat, SameWith L (Stock L n) x y := by
  constructor
  · intro heq _
    exact sameWith_of_equiv heq
  · intro hall c
    exact Classical.byContradiction fun hsep => by
      rcases exists_stock_uses hL hf (uses_live_of_not_iff hL hsep) with ⟨n, hn⟩
      exact hsep (hall n c hn)

private theorem exists_transition_of_nat {Q : Nat → Prop} (h0 : Q 0) :
    ∀ {N : Nat}, ¬ Q N → ∃ n : Nat, Q n ∧ ¬ Q (n + 1) := by
  intro N
  induction N with
  | zero =>
    intro h
    exact False.elim (h h0)
  | succ k ih =>
    intro hsucc
    by_cases hk : Q k
    · exact ⟨k, hk, hsucc⟩
    · exact ih hk

/-- Under `Hereditary L` and `FinitePorts P`, if `x` and `y` agree on zero-input
materials (`Stock L 0`) yet are not contextually equivalent, then there is an earliest
formation-layer transition `n → n + 1` at which `x` and `y` first become distinguishable.
Here "earliest" refers to formation depth, not physical time. -/
theorem earliest_layer_transition {L : Tree P → Prop} (hL : Hereditary L)
    (hf : FinitePorts P) {x y : Tree P}
    (h0 : SameWith L (Stock L 0) x y) (hne : ¬ Equiv L x y) :
    ∃ n : Nat,
      (∀ m, m ≤ n → SameWith L (Stock L m) x y) ∧
      ¬ SameWith L (Stock L (n + 1)) x y := by
  have hex : ∃ N : Nat, ¬ SameWith L (Stock L N) x y :=
    Classical.byContradiction fun hno =>
      hne ((equiv_iff_forall_sameWith_stock hL hf).mpr fun n =>
        Classical.byContradiction fun hn => hno ⟨n, hn⟩)
  rcases hex with ⟨N, hN⟩
  rcases exists_transition_of_nat (Q := fun k => SameWith L (Stock L k) x y) h0 hN with
    ⟨n, hn, hn1⟩
  exact ⟨n, fun _ hm => sameWith_stock_mono hm hn, hn1⟩

/-- The formation layer `n` where `SameWith L (Stock L n) x y` transitions from holding
to failing is unique. -/
theorem earliest_layer_unique {L : Tree P → Prop} {x y : Tree P} {n₁ n₂ : Nat}
    (h₁ : SameWith L (Stock L n₁) x y ∧ ¬ SameWith L (Stock L (n₁ + 1)) x y)
    (h₂ : SameWith L (Stock L n₂) x y ∧ ¬ SameWith L (Stock L (n₂ + 1)) x y) :
    n₁ = n₂ := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    exact h₂.2 (sameWith_stock_mono hlt h₁.1)
  · apply Nat.le_of_not_lt
    intro hlt
    exact h₁.2 (sameWith_stock_mono hlt h₂.1)

/-- Under `Hereditary L` and `FinitePorts P`, whenever `x` and `y` agree on zero-input
materials (`Stock L 0`) yet are not contextually equivalent, there exists an earliest
formation-layer transition `n → n + 1` together with a newly formed partner `.node a f`
(in `Stock L (n + 1)` outside `Stock L n`, with every prerequisite `f i` in `Stock L n`)
that separates two feasible histories `plug c x` and `plug c y`—indistinguishable under
`Stock L n`—after a single combination `e.put` and an old-material suffix `d`. -/
theorem earliest_partner_of_separable {L : Tree P → Prop} (hL : Hereditary L)
    (hf : FinitePorts P) {x y : Tree P}
    (h0 : SameWith L (Stock L 0) x y) (hne : ¬ Equiv L x y) :
    ∃ (n : Nat) (c : List (Frame P)) (e : Frame P) (d : List (Frame P))
      (j : P e.op) (a : S) (f : P a → Tree P),
      (∀ m, m ≤ n → SameWith L (Stock L m) x y) ∧
      ¬ SameWith L (Stock L (n + 1)) x y ∧
      Uses (Stock L (n + 1)) c ∧
      Ready (Stock L (n + 1)) e ∧
      ¬ Ready (Stock L n) e ∧
      j ≠ e.port ∧
      e.rest j = .node a f ∧
      Stock L (n + 1) (.node a f) ∧
      ¬ Stock L n (.node a f) ∧
      (∀ i, Stock L n (f i)) ∧
      Uses (Stock L n) d ∧
      L (plug c x) ∧ L (plug c y) ∧
      SameWith L (Stock L n) (plug c x) (plug c y) ∧
      ¬ (L (plug d (e.put (plug c x))) ↔ L (plug d (e.put (plug c y)))) := by
  rcases earliest_layer_transition hL hf h0 hne with ⟨n, hle, hn1⟩
  rcases new_partner_at_layer hL (hle n (Nat.le_refl n)) hn1 with
    ⟨c, e, d, j, a, f, hc, he1, heNot0, hjne, hrest, hj1, hjNot0, hkids,
      hd, hu, hv, huv, hsep⟩
  exact ⟨n, c, e, d, j, a, f, hle, hn1, hc, he1, heNot0, hjne, hrest, hj1, hjNot0,
    hkids, hd, hu, hv, huv, hsep⟩

end

end Intrinsic.Formation
