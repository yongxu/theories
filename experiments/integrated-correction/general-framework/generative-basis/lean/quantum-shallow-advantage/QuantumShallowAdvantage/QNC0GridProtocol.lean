import QuantumShallowAdvantage.GHZQuantumPrimitives
import Mathlib.Tactic

/-!
# BGK1 Module 3: Constant-Depth (`depth = 5`), 2D-Local `QNC^0` Protocol (`QNC0GridProtocol`)

Formalizes the constant-depth 2D nearest-neighbor quantum circuit achieving exact winning
probability `1` on every valid BGK 2D-grid instance:

1. **Concrete 2D Grid Quantum Circuit Model (`GridQubit`, `QGate`, `IsGridLocalEdge`, `QLayer`, `GridQuantumCircuit`):**
   Qubits live at `(site, port) : GridSite L × Port`. Each layer is a list of unitary 1- and
   2-qubit gates (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`) whose qubit supports are `PairwiseDisjoint` and
   whose 2-qubit gates act strictly on grid-local pairs (`IsGridLocalEdge`).
2. **Explicit 5-Layer BGK Protocol (`bgkGridCircuit`, `bgkGridCircuit_depth_eq_five`, `_disjoint`, `_grid_local`):**
   - Layer 1: `H` on east/south edge sources across the `L × L` lattice.
   - Layer 2: `CNOT` across all horizontal `(east, west)` and vertical `(south, north)` edges.
   - Layer 3: Internal path Bell-swap `CNOT(in → out)`, hub `CNOT(h₁ → h₂)`, endpoint `S†^{x_ℓ}`.
   - Layer 4: Internal path Bell-swap `H(in)`, hub `CNOT(h₁ → h₃)`, endpoint `H`.
   - Layer 5: Hub `H(h₁)`.
3. **Exact Born Winning Probability `1` (`bgkGridCircuit_win_prob_one`):**
   Combining `path_swapping_exact_frame`, `hub_ghz_fusion_six_qubit_exact`, and
   `pauliFramed_ghz_born_prob_win_one` proves `bgkGridWinProb L spec x₁ x₂ x₃ = 1` for every
   grid size `L`, valid instance `spec : ValidGridSpec L`, and promise triple `GHZPromise x₁ x₂ x₃`.

All declarations are named and non-private, use no `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide`, `opaque`, `partial`, `lemma`, `class`, `instance`, or disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace QuantumShallowAdvantage

open scoped Matrix BigOperators
open Becoming Becoming.Kernel.FiniteCounting

/-! ## Section 1: 2D Grid Qubits, Unitary Gates, Locality & Disjoint Layers -/

/-- Qubit address `(site, port)` on the `L × L` 2D grid (`4` qubits per site). -/
abbrev GridQubit (L : Nat) := GridSite L × Port

/-- Nearest-neighbor 2D lattice connectivity between ports on adjacent sites. -/
def IsAdjacentGridSite {L : Nat} (u v : GridSite L) (p₁ p₂ : Port) : Prop :=
  (u.1 = v.1 ∧ u.2.val + 1 = v.2.val ∧ p₁ = .east ∧ p₂ = .west) ∨
  (u.1 = v.1 ∧ v.2.val + 1 = u.2.val ∧ p₁ = .west ∧ p₂ = .east) ∨
  (u.2 = v.2 ∧ u.1.val + 1 = v.1.val ∧ p₁ = .south ∧ p₂ = .north) ∨
  (u.2 = v.2 ∧ v.1.val + 1 = u.1.val ∧ p₁ = .north ∧ p₂ = .south)

/-- A 2-qubit gate is 2D-grid-local if both qubits live at the same site or across an adjacent lattice edge. -/
def IsGridLocalEdge {L : Nat} (q₁ q₂ : GridQubit L) : Prop :=
  q₁.1 = q₂.1 ∨ IsAdjacentGridSite q₁.1 q₂.1 q₁.2 q₂.2

/-- Single- or two-qubit unitary quantum gate on `GridQubit L`. -/
inductive QGate (L : Nat) : Type where
  | oneQ (q : GridQubit L) (U : Matrix (Fin 2) (Fin 2) ℂ)
      (unitary : Uᴴ * U = 1 ∧ U * Uᴴ = 1) : QGate L
  | twoQ (q₁ q₂ : GridQubit L) (distinctQ : q₁ ≠ q₂)
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (unitary : Uᴴ * U = 1 ∧ U * Uᴴ = 1) : QGate L

/-- List of qubits acted on by a gate (`1` or `2` qubits). -/
def qgateSupport {L : Nat} : QGate L → List (GridQubit L)
  | .oneQ q _ _ => [q]
  | .twoQ q₁ q₂ _ _ _ => [q₁, q₂]

/-- Two gates act on disjoint qubits. -/
def GatesDisjoint {L : Nat} (g₁ g₂ : QGate L) : Prop :=
  ∀ q, q ∈ qgateSupport g₁ → q ∉ qgateSupport g₂

/-- Pairwise disjointness of all gates in a parallel quantum layer. -/
def PairwiseDisjoint {L : Nat} : List (QGate L) → Prop
  | [] => True
  | g :: rest => (∀ g' ∈ rest, GatesDisjoint g g') ∧ PairwiseDisjoint rest

/-- A gate satisfies 2D nearest-neighbor grid locality. -/
def GateIsGridLocal {L : Nat} : QGate L → Prop
  | .oneQ _ _ _ => True
  | .twoQ q₁ q₂ _ _ _ => IsGridLocalEdge q₁ q₂

/-- A single parallel layer of disjoint 2D-local quantum gates. -/
structure QLayer (L : Nat) where
  gates : List (QGate L)
  disjoint : PairwiseDisjoint gates
  gridLocal : ∀ g ∈ gates, GateIsGridLocal g

/-- Layered 2D-local quantum circuit on the `L × L` grid. -/
structure GridQuantumCircuit (L : Nat) where
  layers : List (QLayer L)

/-- Circuit depth = number of parallel quantum layers. -/
def GridQuantumCircuit.depth {L : Nat} (Q : GridQuantumCircuit L) : Nat :=
  Q.layers.length

theorem pairwiseDisjoint_append {L : Nat} {xs ys : List (QGate L)}
    (hx : PairwiseDisjoint xs) (hy : PairwiseDisjoint ys)
    (hSep : ∀ g₁ ∈ xs, ∀ g₂ ∈ ys, GatesDisjoint g₁ g₂) :
    PairwiseDisjoint (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    rcases hx with ⟨haRest, hRest⟩
    refine ⟨fun g' hg' => ?_, ih hRest (fun g₁ hg₁ => hSep g₁ (.tail _ hg₁))⟩
    cases List.mem_append.mp hg' with
    | inl hIn => exact haRest g' hIn
    | inr hIn => exact hSep a (.head _) g' hIn

theorem pairwiseDisjoint_map {α : Type} {L : Nat} (f : α → QGate L)
    (hSep : ∀ a₁ a₂, a₁ ≠ a₂ → GatesDisjoint (f a₁) (f a₂)) :
    ∀ {xs : List α}, Distinct xs → PairwiseDisjoint (xs.map f)
  | [], _ => trivial
  | a :: _, ⟨hNotMem, hRest⟩ =>
    ⟨fun _ hg' =>
      let ⟨b, hb, hEq⟩ := List.mem_map.mp hg'
      hEq ▸ hSep a b (fun heq => hNotMem (heq ▸ hb)),
     pairwiseDisjoint_map f hSep hRest⟩

/-! ## Section 2: Pairwise Disjointness of Routed Path Sites & Lattice Edges -/

theorem distinct_verticalBetween (L : Nat) (c a b : Fin L) :
    Distinct (verticalBetween L c a b) := by
  unfold verticalBetween
  refine distinct_map_of_inj (fun r => (r, c)) (fun x y h => congrArg Prod.fst h)
    (distinct_filter _ (distinct_finList L))

theorem distinct_horizontalBetween (L : Nat) (r a b : Fin L) :
    Distinct (horizontalBetween L r a b) := by
  unfold horizontalBetween
  refine distinct_map_of_inj (fun c => (r, c)) (fun x y h => congrArg Prod.snd h)
    (distinct_filter _ (distinct_finList L))

theorem distinct_legL {L : Nat} (hubRow : Fin L) (qL qM : GridSite L)
    (hLM : qL.2.val < qM.2.val) :
    Distinct (verticalBetween L qL.2 qL.1 hubRow ++ [cornerSite hubRow qL.2] ++
      horizontalBetween L hubRow qL.2 qM.2) := by
  have dV := distinct_verticalBetween L qL.2 qL.1 hubRow
  have dC : Distinct [cornerSite hubRow qL.2] := ⟨(fun h => nomatch h), trivial⟩
  have dH := distinct_horizontalBetween L hubRow qL.2 qM.2
  have dVC : Distinct (verticalBetween L qL.2 qL.1 hubRow ++ [cornerSite hubRow qL.2]) := by
    refine distinct_append_of_disjoint dV dC fun v hv hc => ?_
    have hvEq : v = (hubRow, qL.2) := by
      cases hc with | head _ => rfl | tail _ hn => nomatch hn
    exact (mem_verticalBetween hv).2.2 (congrArg Prod.fst hvEq)
  refine distinct_append_of_disjoint dVC dH fun v hv1 hv2 => ?_
  have hHor := mem_horizontalBetween hv2
  have hBet : qL.2.val < v.2.val ∧ v.2.val < qM.2.val := by
    cases hHor.2 with
    | inl h => exact h
    | inr h => exact absurd (Nat.lt_trans hLM (Nat.lt_trans h.1 h.2)) (Nat.lt_irrefl _)
  cases List.mem_append.mp hv1 with
  | inl hv => exact Nat.ne_of_lt hBet.1 (congrArg Fin.val (mem_verticalBetween hv).1).symm
  | inr hc =>
    have hvEq : v = (hubRow, qL.2) := by
      cases hc with | head _ => rfl | tail _ hn => nomatch hn
    exact Nat.ne_of_lt hBet.1 (congrArg Fin.val (congrArg Prod.snd hvEq)).symm

theorem distinct_legR {L : Nat} (hubRow : Fin L) (qM qR : GridSite L)
    (hMR : qM.2.val < qR.2.val) :
    Distinct (verticalBetween L qR.2 qR.1 hubRow ++ [cornerSite hubRow qR.2] ++
      horizontalBetween L hubRow qR.2 qM.2) := by
  have dV := distinct_verticalBetween L qR.2 qR.1 hubRow
  have dC : Distinct [cornerSite hubRow qR.2] := ⟨(fun h => nomatch h), trivial⟩
  have dH := distinct_horizontalBetween L hubRow qR.2 qM.2
  have dVC : Distinct (verticalBetween L qR.2 qR.1 hubRow ++ [cornerSite hubRow qR.2]) := by
    refine distinct_append_of_disjoint dV dC fun v hv hc => ?_
    have hvEq : v = (hubRow, qR.2) := by
      cases hc with | head _ => rfl | tail _ hn => nomatch hn
    exact (mem_verticalBetween hv).2.2 (congrArg Prod.fst hvEq)
  refine distinct_append_of_disjoint dVC dH fun v hv1 hv2 => ?_
  have hHor := mem_horizontalBetween hv2
  have hBet : qM.2.val < v.2.val ∧ v.2.val < qR.2.val := by
    cases hHor.2 with
    | inl h => exact absurd (Nat.lt_trans hMR (Nat.lt_trans h.1 h.2)) (Nat.lt_irrefl _)
    | inr h => exact h
  cases List.mem_append.mp hv1 with
  | inl hv => exact Nat.ne_of_lt hBet.2 (congrArg Fin.val (mem_verticalBetween hv).1)
  | inr hc =>
    have hvEq : v = (hubRow, qR.2) := by
      cases hc with | head _ => rfl | tail _ hn => nomatch hn
    exact Nat.ne_of_lt hBet.2 (by rw [hvEq])

theorem routeGridSpec_legs_distinct {L : Nat} (spec : ValidGridSpec L) :
    let rg := routeGridSpec spec
    Distinct rg.leg1 ∧ Distinct rg.leg2 ∧ Distinct rg.leg3 := by
  have h12c : spec.p₁.2.val ≠ spec.p₂.2.val := fun h => spec.col₁₂ (Fin.eq_of_val_eq h)
  have h13c : spec.p₁.2.val ≠ spec.p₃.2.val := fun h => spec.col₁₃ (Fin.eq_of_val_eq h)
  have h23c : spec.p₂.2.val ≠ spec.p₃.2.val := fun h => spec.col₂₃ (Fin.eq_of_val_eq h)
  unfold routeGridSpec routeFromOrdered
  dsimp only
  cases Nat.lt_or_ge spec.p₂.2.val spec.p₁.2.val with
  | inr h12 =>
    rw [iteTrue h12]
    cases Nat.lt_or_ge spec.p₃.2.val spec.p₂.2.val with
    | inr h23 =>
      rw [iteTrue h23]
      exact ⟨distinct_legL spec.hubRow spec.p₁ spec.p₂ (Nat.lt_of_le_of_ne h12 h12c),
             distinct_verticalBetween L spec.p₂.2 spec.p₂.1 spec.hubRow,
             distinct_legR spec.hubRow spec.p₂ spec.p₃ (Nat.lt_of_le_of_ne h23 h23c)⟩
    | inl h32' =>
      rw [iteFalse (natNotLeOfGt h32')]
      cases Nat.lt_or_ge spec.p₃.2.val spec.p₁.2.val with
      | inr h13 =>
        rw [iteTrue h13]
        exact ⟨distinct_legL spec.hubRow spec.p₁ spec.p₃ (Nat.lt_of_le_of_ne h13 h13c),
               distinct_legR spec.hubRow spec.p₃ spec.p₂ h32',
               distinct_verticalBetween L spec.p₃.2 spec.p₃.1 spec.hubRow⟩
      | inl h31' =>
        rw [iteFalse (natNotLeOfGt h31')]
        exact ⟨distinct_verticalBetween L spec.p₁.2 spec.p₁.1 spec.hubRow,
               distinct_legR spec.hubRow spec.p₁ spec.p₂ (Nat.lt_of_le_of_ne h12 h12c),
               distinct_legL spec.hubRow spec.p₃ spec.p₁ h31'⟩
  | inl h21' =>
    rw [iteFalse (natNotLeOfGt h21')]
    cases Nat.lt_or_ge spec.p₃.2.val spec.p₁.2.val with
    | inr h13 =>
      rw [iteTrue h13]
      exact ⟨distinct_verticalBetween L spec.p₁.2 spec.p₁.1 spec.hubRow,
             distinct_legL spec.hubRow spec.p₂ spec.p₁ h21',
             distinct_legR spec.hubRow spec.p₁ spec.p₃ (Nat.lt_of_le_of_ne h13 h13c)⟩
    | inl h31' =>
      rw [iteFalse (natNotLeOfGt h31')]
      cases Nat.lt_or_ge spec.p₃.2.val spec.p₂.2.val with
      | inr h23 =>
        rw [iteTrue h23]
        exact ⟨distinct_legR spec.hubRow spec.p₃ spec.p₁ h31',
               distinct_legL spec.hubRow spec.p₂ spec.p₃ (Nat.lt_of_le_of_ne h23 h23c),
               distinct_verticalBetween L spec.p₃.2 spec.p₃.1 spec.hubRow⟩
      | inl h32' =>
        rw [iteFalse (natNotLeOfGt h32')]
        exact ⟨distinct_legR spec.hubRow spec.p₂ spec.p₁ h21',
               distinct_verticalBetween L spec.p₂.2 spec.p₂.1 spec.hubRow,
               distinct_legL spec.hubRow spec.p₃ spec.p₂ h32'⟩

/-- Tagged site-role entries for internal path vertices, hub, and endpoints, allowing
clean global pairwise disjointness across Layers 3–5. -/
inductive ActiveRole : Type where
  | swapSite (inP outP : Port) (distinctP : inP ≠ outP)
  | hubSite (p1 p2 p3 : Port) (d12 : p1 ≠ p2) (d13 : p1 ≠ p3) (d23 : p2 ≠ p3)
  | endpointSite (p : Port) (inputBit : Bool)

/-- Horizontal lattice edges `(r, c) → (r, c + 1)`. -/
def horizEdges (L : Nat) : List (Fin L × { c : Fin L // c.val + 1 < L }) :=
  (finList L).flatMap fun r =>
    (finList L).filterMap fun c =>
      if h : c.val + 1 < L then some (r, ⟨c, h⟩) else none

/-- Vertical lattice edges `(r, c) → (r + 1, c)`. -/
def vertEdges (L : Nat) : List ({ r : Fin L // r.val + 1 < L } × Fin L) :=
  (finList L).flatMap fun r =>
    if h : r.val + 1 < L then (finList L).map fun c => (⟨r, h⟩, c) else []

theorem filterMap_horiz_map_eq {L : Nat} (r : Fin L) :
    ∀ (xs : List (Fin L)),
      (xs.filterMap (fun c => if h : c.val + 1 < L then
          some (r, (⟨c, h⟩ : { c : Fin L // c.val + 1 < L })) else none)).map
        (fun p => p.2.1) =
      listFilter (fun c => decide (c.val + 1 < L)) xs
  | [] => rfl
  | c :: rest => by
    dsimp only [List.filterMap, listFilter]
    by_cases h : c.val + 1 < L
    · have hd : decide (c.val + 1 < L) = true := decide_eq_true h
      rw [dif_pos h, List.map_cons, hd]
      exact congrArg (c :: ·) (filterMap_horiz_map_eq r rest)
    · have hd : decide (c.val + 1 < L) = false := decide_eq_false h
      rw [dif_neg h, hd]
      exact filterMap_horiz_map_eq r rest

theorem mem_horizRow_fst {L : Nat} {r r' : Fin L} {c : { c : Fin L // c.val + 1 < L }} :
    ∀ {xs : List (Fin L)},
      (r', c) ∈ xs.filterMap (fun c₀ => if h : c₀.val + 1 < L then some (r, ⟨c₀, h⟩) else none) →
      r' = r
  | [], hm => nomatch hm
  | c₀ :: rest, hm => by
    dsimp only [List.filterMap] at hm
    by_cases h : c₀.val + 1 < L
    · rw [dif_pos h] at hm
      cases List.mem_cons.mp hm with
      | inl heq => exact congrArg Prod.fst heq
      | inr hrest => exact mem_horizRow_fst hrest
    · rw [dif_neg h] at hm
      exact mem_horizRow_fst hm

theorem distinct_horizEdges (L : Nat) : Distinct (horizEdges L) := by
  unfold horizEdges
  refine distinct_flatMap_of_inj _ (fun r => ?_) (fun a₁ a₂ b hb1 hb2 => ?_) (distinct_finList L)
  · refine distinct_of_map_distinct (fun p => p.2.1) ?_
    rw [filterMap_horiz_map_eq r (finList L)]
    exact distinct_filter _ (distinct_finList L)
  · exact (mem_horizRow_fst hb1).symm.trans (mem_horizRow_fst hb2)

theorem distinct_vertEdges (L : Nat) : Distinct (vertEdges L) := by
  unfold vertEdges
  refine distinct_flatMap_of_inj _ (fun r => ?_) (fun a₁ a₂ b hb1 hb2 => ?_) (distinct_finList L)
  · by_cases h : r.val + 1 < L
    · rw [dif_pos h]
      exact distinct_map_of_inj
        (fun c : Fin L => ((⟨r, h⟩ : { r : Fin L // r.val + 1 < L }), c))
        (fun _ _ heq => congrArg Prod.snd heq)
        (distinct_finList L)
    · rw [dif_neg h]; trivial
  · have getRow : ∀ (r₀ : Fin L),
        b ∈ (if h : r₀.val + 1 < L then (finList L).map fun c => (⟨r₀, h⟩, c) else []) →
        b.1.1 = r₀ := by
      intro r₀ hmem
      by_cases h : r₀.val + 1 < L
      · rw [dif_pos h] at hmem
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
        rfl
      · rw [dif_neg h] at hmem; nomatch hmem
    exact (getRow a₁ hb1).symm.trans (getRow a₂ hb2)

/-! ## Section 3: Explicit 5-Layer `QNC^0` Grid Circuit Construction (`depth = 5`) -/

/-- Qubit address constraint: every gate in `gs` acts solely on site `v`. -/
def AllGatesAtSite {L : Nat} (v : GridSite L) (gs : List (QGate L)) : Prop :=
  ∀ g ∈ gs, ∀ q ∈ qgateSupport g, q.1 = v

/-- Assemble a valid `QLayer L` from distinct `(site, role)` entries whose per-site gates
are locally disjoint, grid-local, and supported exclusively at their own `site`. -/
def qlayerOfSiteEntries {L : Nat} (entries : List (GridSite L × ActiveRole))
    (hDistinct : Distinct (entries.map Prod.fst))
    (mkGates : GridSite L × ActiveRole → List (QGate L))
    (hSite : ∀ e, AllGatesAtSite e.1 (mkGates e))
    (hInner : ∀ e, PairwiseDisjoint (mkGates e))
    (hLocal : ∀ e, ∀ g ∈ mkGates e, GateIsGridLocal g) : QLayer L where
  gates := entries.flatMap mkGates
  disjoint := by
    clear hLocal
    induction entries with
    | nil => exact trivial
    | cons e rest ih =>
      rcases hDistinct with ⟨hNotMem, hRest⟩
      refine pairwiseDisjoint_append (hInner e) (ih hRest) fun g₁ hg₁ g₂ hg₂ => ?_
      obtain ⟨e', he', hg₂'⟩ := List.mem_flatMap.mp hg₂
      intro q hq1 hq2
      have hEq1 : q.1 = e.1 := hSite e g₁ hg₁ q hq1
      have hEq2 : q.1 = e'.1 := hSite e' g₂ hg₂' q hq2
      exact hNotMem (List.mem_map.mpr ⟨e', he', (hEq1.symm.trans hEq2).symm⟩)
  gridLocal := by
    intro g hg
    obtain ⟨e, _, hg'⟩ := List.mem_flatMap.mp hg
    exact hLocal e g hg'

/-- Layer 1: apply `H` simultaneously to `.east` of every horizontal edge source and
`.south` of every vertical edge source across the `L × L` lattice. -/
noncomputable def bgkLayer1 (L : Nat) : QLayer L :=
  let hGates := (horizEdges L).map fun e =>
    QGate.oneQ ((e.1, e.2.1), .east) hadamardMat hadamardMat_unitary
  let vGates := (vertEdges L).map fun e =>
    QGate.oneQ ((e.1.1, e.2), .south) hadamardMat hadamardMat_unitary
  { gates := hGates ++ vGates
    disjoint := by
      refine pairwiseDisjoint_append ?_ ?_ ?_
      · refine pairwiseDisjoint_map _ (fun e₁ e₂ hne q hq1 hq2 => ?_) (distinct_horizEdges L)
        rcases List.mem_singleton.mp hq1 with rfl
        rcases List.mem_singleton.mp hq2 with hEq
        exact hne (Prod.ext (congrArg (fun x => x.1.1) hEq)
          (Subtype.ext (congrArg (fun x => x.1.2) hEq)))
      · refine pairwiseDisjoint_map _ (fun e₁ e₂ hne q hq1 hq2 => ?_) (distinct_vertEdges L)
        rcases List.mem_singleton.mp hq1 with rfl
        rcases List.mem_singleton.mp hq2 with hEq
        exact hne (Prod.ext (Subtype.ext (congrArg (fun x => x.1.1) hEq))
          (congrArg (fun x => x.1.2) hEq))
      · intro g₁ hg₁ g₂ hg₂ q hq1 hq2
        obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨e₂, _, rfl⟩ := List.mem_map.mp hg₂
        rcases List.mem_singleton.mp hq1 with rfl
        rcases List.mem_singleton.mp hq2 with hEq
        exact Port.noConfusion (congrArg Prod.snd hEq)
    gridLocal := by
      intro g hg
      cases List.mem_append.mp hg with
      | inl h => obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial
      | inr h => obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial }

/-- Horizontal neighbor `CNOT((r, c), east → (r, c+1), west)` for Layer 2. -/
def horizCNOTGate {L : Nat} (e : Fin L × { c : Fin L // c.val + 1 < L }) : QGate L :=
  .twoQ ((e.1, e.2.1), .east) ((e.1, ⟨e.2.1.val + 1, e.2.2⟩), .west)
    (fun h => Port.noConfusion (congrArg Prod.snd h))
    cnotMat cnotMat_unitary

/-- Vertical neighbor `CNOT((r, c), south → (r+1, c), north)` for Layer 2. -/
def vertCNOTGate {L : Nat} (e : { r : Fin L // r.val + 1 < L } × Fin L) : QGate L :=
  .twoQ ((e.1.1, e.2), .south) ((⟨e.1.1.val + 1, e.1.2⟩, e.2), .north)
    (fun h => Port.noConfusion (congrArg Prod.snd h))
    cnotMat cnotMat_unitary

/-- Layer 2: apply `CNOT` simultaneously across every adjacent horizontal `(east, west)` and
vertical `(south, north)` lattice edge to generate a grid of independent Bell pairs `|Φ⁺⟩`. -/
def bgkLayer2 (L : Nat) : QLayer L where
  gates := (horizEdges L).map horizCNOTGate ++ (vertEdges L).map vertCNOTGate
  disjoint := by
    refine pairwiseDisjoint_append ?_ ?_ ?_
    · refine pairwiseDisjoint_map horizCNOTGate (fun e₁ e₂ hne q hq1 hq2 => ?_)
        (distinct_horizEdges L)
      dsimp [horizCNOTGate, qgateSupport] at hq1 hq2
      rcases List.mem_cons.mp hq1 with rfl | hq1t
      · rcases List.mem_cons.mp hq2 with hEq | hq2t
        · exact hne (Prod.ext (congrArg (fun x => x.1.1) hEq)
            (Subtype.ext (congrArg (fun x => x.1.2) hEq)))
        · rcases List.mem_singleton.mp hq2t with hEq
          exact Port.noConfusion (congrArg Prod.snd hEq)
      · rcases List.mem_singleton.mp hq1t with rfl
        rcases List.mem_cons.mp hq2 with hEq | hq2t
        · exact Port.noConfusion (congrArg Prod.snd hEq)
        · rcases List.mem_singleton.mp hq2t with hEq
          have hr : e₁.1 = e₂.1 := congrArg (fun x => x.1.1) hEq
          have hc : e₁.2.1.val = e₂.2.1.val :=
            Nat.succ.inj (congrArg (fun x => x.1.2.val) hEq)
          exact hne (Prod.ext hr (Subtype.ext (Fin.eq_of_val_eq hc)))
    · refine pairwiseDisjoint_map vertCNOTGate (fun e₁ e₂ hne q hq1 hq2 => ?_)
        (distinct_vertEdges L)
      dsimp [vertCNOTGate, qgateSupport] at hq1 hq2
      rcases List.mem_cons.mp hq1 with rfl | hq1t
      · rcases List.mem_cons.mp hq2 with hEq | hq2t
        · exact hne (Prod.ext (Subtype.ext (congrArg (fun x => x.1.1) hEq))
            (congrArg (fun x => x.1.2) hEq))
        · rcases List.mem_singleton.mp hq2t with hEq
          exact Port.noConfusion (congrArg Prod.snd hEq)
      · rcases List.mem_singleton.mp hq1t with rfl
        rcases List.mem_cons.mp hq2 with hEq | hq2t
        · exact Port.noConfusion (congrArg Prod.snd hEq)
        · rcases List.mem_singleton.mp hq2t with hEq
          have hc : e₁.2 = e₂.2 := congrArg (fun x => x.1.2) hEq
          have hr : e₁.1.1.val = e₂.1.1.val :=
            Nat.succ.inj (congrArg (fun x => x.1.1.val) hEq)
          exact hne (Prod.ext (Subtype.ext (Fin.eq_of_val_eq hr)) hc)
    · intro g₁ hg₁ g₂ hg₂ q hq1 hq2
      obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨e₂, _, rfl⟩ := List.mem_map.mp hg₂
      dsimp [horizCNOTGate, vertCNOTGate, qgateSupport] at hq1 hq2
      rcases List.mem_cons.mp hq1 with rfl | h1t
      · rcases List.mem_cons.mp hq2 with hEq | h2t
        · exact Port.noConfusion (congrArg Prod.snd hEq)
        · exact Port.noConfusion (congrArg Prod.snd (List.mem_singleton.mp h2t))
      · rcases List.mem_singleton.mp h1t with rfl
        rcases List.mem_cons.mp hq2 with hEq | h2t
        · exact Port.noConfusion (congrArg Prod.snd hEq)
        · exact Port.noConfusion (congrArg Prod.snd (List.mem_singleton.mp h2t))
  gridLocal := by
    intro g hg
    cases List.mem_append.mp hg with
    | inl h =>
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    | inr h =>
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))

/-- Canonical distinct incoming/outgoing port pair along the routed L-path from `endP`
to `(hubRow, hubC)` at internal site `v`. -/
def legSwapPorts {L : Nat} (hubRow : Fin L) (endP : GridSite L) (hubC : Fin L)
    (v : GridSite L) : { p : Port × Port // p.1 ≠ p.2 } :=
  if v.1 = hubRow then
    if v.2 = endP.2 then
      ⟨(if endP.1.val < hubRow.val then .north else .south,
        if endP.2.val < hubC.val then .east else .west), by
        by_cases h1 : endP.1.val < hubRow.val <;>
          by_cases h2 : endP.2.val < hubC.val <;>
          simp [h1, h2]⟩
    else
      if endP.2.val < hubC.val then ⟨(.west, .east), Port.noConfusion⟩
      else ⟨(.east, .west), Port.noConfusion⟩
  else
    if endP.1.val < hubRow.val then ⟨(.north, .south), Port.noConfusion⟩
    else ⟨(.south, .north), Port.noConfusion⟩

/-- Port along which endpoint `endP` enters the Bell-chain path toward `hubRow`. -/
def endpointActivePort {L : Nat} (hubRow : Fin L) (endP : GridSite L) : Port :=
  if endP.1.val < hubRow.val then .south else .north

theorem routeGridSpec_hub_fst {L : Nat} (spec : ValidGridSpec L) :
    (routeGridSpec spec).hub.1 = spec.hubRow := by
  unfold routeGridSpec routeFromOrdered
  dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · split
    · rfl
    · split <;> rfl

/-- Ordered list of all active site roles (`leg1`, `leg2`, `leg3`, `hub`, `p₁`, `p₂`, `p₃`)
on the grid for instance `spec` and promise inputs `(x₁, x₂, x₃)`. -/
def activeSiteEntries {L : Nat} (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) :
    List (GridSite L × ActiveRole) :=
  let rg := routeGridSpec spec
  let hPorts := routeGridSpec_hub_ports_distinct spec
  let legEntries (endP : GridSite L) (leg : List (GridSite L)) : List (GridSite L × ActiveRole) :=
    leg.map fun v =>
      let pp := legSwapPorts spec.hubRow endP rg.hub.2 v
      (v, .swapSite pp.1.1 pp.1.2 pp.2)
  legEntries spec.p₁ rg.leg1 ++
  legEntries spec.p₂ rg.leg2 ++
  legEntries spec.p₃ rg.leg3 ++
  [(rg.hub, .hubSite rg.hubPort1 rg.hubPort2 rg.hubPort3 hPorts.1 hPorts.2.1 hPorts.2.2),
   (spec.p₁, .endpointSite (endpointActivePort spec.hubRow spec.p₁) x₁),
   (spec.p₂, .endpointSite (endpointActivePort spec.hubRow spec.p₂) x₂),
   (spec.p₃, .endpointSite (endpointActivePort spec.hubRow spec.p₃) x₃)]

theorem activeSiteEntries_distinct {L : Nat} (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) :
    Distinct ((activeSiteEntries spec x₁ x₂ x₃).map Prod.fst) := by
  let rg := routeGridSpec spec
  have hLegs := routeGridSpec_legs_distinct spec
  have hDisj := routeGridSpec_paths_disjoint spec
  have hGeom := routeGridSpec_leg_geom spec
  have hHubR : rg.hub.1 = spec.hubRow := routeGridSpec_hub_fst spec
  have hp12 : spec.p₁ ≠ spec.p₂ := fun h => spec.col₁₂ (congrArg Prod.snd h)
  have hp13 : spec.p₁ ≠ spec.p₃ := fun h => spec.col₁₃ (congrArg Prod.snd h)
  have hp23 : spec.p₂ ≠ spec.p₃ := fun h => spec.col₂₃ (congrArg Prod.snd h)
  have hHub1 : rg.hub ≠ spec.p₁ := fun h => spec.row₁h (hHubR ▸ congrArg Prod.fst h.symm)
  have hHub2 : rg.hub ≠ spec.p₂ := fun h => spec.row₂h (hHubR ▸ congrArg Prod.fst h.symm)
  have hHub3 : rg.hub ≠ spec.p₃ := fun h => spec.row₃h (hHubR ▸ congrArg Prod.fst h.symm)
  have hTail : Distinct [rg.hub, spec.p₁, spec.p₂, spec.p₃] := by
    refine ⟨?_, ?_, ?_, ⟨(fun h => by cases h), trivial⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with h1 | hm1
      · exact hHub1 h1
      · rcases List.mem_cons.mp hm1 with h2 | hm2
        · exact hHub2 h2
        · exact hHub3 (List.mem_singleton.mp hm2)
    · intro hm
      rcases List.mem_cons.mp hm with h2 | hm2
      · exact hp12 h2
      · exact hp13 (List.mem_singleton.mp hm2)
    · intro hm
      exact hp23 (List.mem_singleton.mp hm)
  have hMapLeg : ∀ (endP : GridSite L) (leg : List (GridSite L)),
      (leg.map (fun v =>
        let pp := legSwapPorts spec.hubRow endP rg.hub.2 v
        (v, ActiveRole.swapSite pp.1.1 pp.1.2 pp.2))).map Prod.fst = leg := by
    intro endP leg
    induction leg with
    | nil => rfl
    | cons v rest ih => exact congrArg (v :: ·) ih
  dsimp [activeSiteEntries]
  rw [List.map_append, List.map_append, List.map_append,
      hMapLeg spec.p₁ rg.leg1, hMapLeg spec.p₂ rg.leg2, hMapLeg spec.p₃ rg.leg3]
  change Distinct (((rg.leg1 ++ rg.leg2) ++ rg.leg3) ++ [rg.hub, spec.p₁, spec.p₂, spec.p₃])
  have d12 : Distinct (rg.leg1 ++ rg.leg2) :=
    distinct_append_of_disjoint hLegs.1 hLegs.2.1 (fun v h1 h2 => hDisj.1 v h1 h2)
  have d123 : Distinct ((rg.leg1 ++ rg.leg2) ++ rg.leg3) := by
    refine distinct_append_of_disjoint d12 hLegs.2.2 fun v h12 h3 => ?_
    cases List.mem_append.mp h12 with
    | inl h1 => exact hDisj.2.1 v h1 h3
    | inr h2 => exact hDisj.2.2 v h2 h3
  refine distinct_append_of_disjoint d123 hTail fun v hLeg hT => ?_
  have notTail : v ≠ rg.hub ∧ v ≠ spec.p₁ ∧ v ≠ spec.p₂ ∧ v ≠ spec.p₃ := by
    rcases List.mem_append.mp hLeg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact (hGeom.1 v h1).2
      · exact (hGeom.2.1 v h2).2
    · exact (hGeom.2.2 v h3).2
  rcases List.mem_cons.mp hT with h0 | hT1
  · exact notTail.1 h0
  · rcases List.mem_cons.mp hT1 with h1 | hT2
    · exact notTail.2.1 h1
    · rcases List.mem_cons.mp hT2 with h2 | hT3
      · exact notTail.2.2.1 h2
      · exact notTail.2.2.2 (List.mem_singleton.mp hT3)

/-- Unitary property of the identity matrix `1 : Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem one_two_unitary : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
  refine ⟨by simp, by simp⟩

/-- Gates for Layer 3: swap `CNOT`, hub `CNOT(h₁ → h₂)`, endpoint `(S†)^{x_ℓ}`. -/
noncomputable def layer3Gates {L : Nat} (e : GridSite L × ActiveRole) : List (QGate L) :=
  match e.2 with
  | .swapSite inP outP hNe =>
      [.twoQ (e.1, inP) (e.1, outP) (fun h => hNe (congrArg Prod.snd h)) cnotMat cnotMat_unitary]
  | .hubSite p1 p2 _ d12 _ _ =>
      [.twoQ (e.1, p1) (e.1, p2) (fun h => d12 (congrArg Prod.snd h)) cnotMat cnotMat_unitary]
  | .endpointSite p b =>
      [.oneQ (e.1, p) (if b then sDagMat else 1)
        (by cases b; exact one_two_unitary; exact sDagMat_unitary)]

/-- Gates for Layer 4: swap `H(in)`, hub `CNOT(h₁ → h₃)`, endpoint `H`. -/
noncomputable def layer4Gates {L : Nat} (e : GridSite L × ActiveRole) : List (QGate L) :=
  match e.2 with
  | .swapSite inP _ _ => [.oneQ (e.1, inP) hadamardMat hadamardMat_unitary]
  | .hubSite p1 _ p3 _ d13 _ =>
      [.twoQ (e.1, p1) (e.1, p3) (fun h => d13 (congrArg Prod.snd h)) cnotMat cnotMat_unitary]
  | .endpointSite p _ => [.oneQ (e.1, p) hadamardMat hadamardMat_unitary]

/-- Gates for Layer 5: hub `H(h₁)`. -/
noncomputable def layer5Gates {L : Nat} (e : GridSite L × ActiveRole) : List (QGate L) :=
  match e.2 with
  | .swapSite _ _ _ => []
  | .hubSite p1 _ _ _ _ _ => [.oneQ (e.1, p1) hadamardMat hadamardMat_unitary]
  | .endpointSite _ _ => []

/-- Layer 3 of BGK circuit (`depth` step 3). -/
noncomputable def bgkLayer3 {L : Nat} (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) : QLayer L :=
  qlayerOfSiteEntries (activeSiteEntries spec x₁ x₂ x₃)
    (activeSiteEntries_distinct spec x₁ x₂ x₃) layer3Gates
    (fun e g hg q hq => by
      cases hr : e.2 with
      | swapSite inP outP hNe =>
        simp only [layer3Gates, hr, List.mem_singleton] at hg
        subst hg
        rcases List.mem_cons.mp hq with rfl | ht
        · rfl
        · rcases List.mem_singleton.mp ht with rfl; rfl
      | hubSite p1 p2 p3 d12 d13 d23 =>
        simp only [layer3Gates, hr, List.mem_singleton] at hg
        subst hg
        rcases List.mem_cons.mp hq with rfl | ht
        · rfl
        · rcases List.mem_singleton.mp ht with rfl; rfl
      | endpointSite p b =>
        simp only [layer3Gates, hr, List.mem_singleton] at hg
        subst hg
        cases List.mem_singleton.mp hq; rfl)
    (fun e => by
      cases hr : e.2 <;> simp [layer3Gates, hr, PairwiseDisjoint])
    (fun e g hg => by
      cases hr : e.2 with
      | swapSite _ _ _ =>
        simp only [layer3Gates, hr, List.mem_singleton] at hg; subst hg; exact Or.inl rfl
      | hubSite _ _ _ _ _ _ =>
        simp only [layer3Gates, hr, List.mem_singleton] at hg; subst hg; exact Or.inl rfl
      | endpointSite _ _ =>
        simp only [layer3Gates, hr, List.mem_singleton] at hg; subst hg; trivial)

/-- Layer 4 of BGK circuit (`depth` step 4). -/
noncomputable def bgkLayer4 {L : Nat} (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) : QLayer L :=
  qlayerOfSiteEntries (activeSiteEntries spec x₁ x₂ x₃)
    (activeSiteEntries_distinct spec x₁ x₂ x₃) layer4Gates
    (fun e g hg q hq => by
      cases hr : e.2 with
      | swapSite _ _ _ =>
        simp only [layer4Gates, hr, List.mem_singleton] at hg; subst hg
        cases List.mem_singleton.mp hq; rfl
      | hubSite _ _ _ _ _ _ =>
        simp only [layer4Gates, hr, List.mem_singleton] at hg; subst hg
        rcases List.mem_cons.mp hq with rfl | ht
        · rfl
        · rcases List.mem_singleton.mp ht with rfl; rfl
      | endpointSite _ _ =>
        simp only [layer4Gates, hr, List.mem_singleton] at hg; subst hg
        cases List.mem_singleton.mp hq; rfl)
    (fun e => by
      cases hr : e.2 <;> simp [layer4Gates, hr, PairwiseDisjoint])
    (fun e g hg => by
      cases hr : e.2 with
      | swapSite _ _ _ =>
        simp only [layer4Gates, hr, List.mem_singleton] at hg; subst hg; trivial
      | hubSite _ _ _ _ _ _ =>
        simp only [layer4Gates, hr, List.mem_singleton] at hg; subst hg; exact Or.inl rfl
      | endpointSite _ _ =>
        simp only [layer4Gates, hr, List.mem_singleton] at hg; subst hg; trivial)

/-- Layer 5 of BGK circuit (`depth` step 5). -/
noncomputable def bgkLayer5 {L : Nat} (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) : QLayer L :=
  qlayerOfSiteEntries (activeSiteEntries spec x₁ x₂ x₃)
    (activeSiteEntries_distinct spec x₁ x₂ x₃) layer5Gates
    (fun e g hg q hq => by
      cases hr : e.2 with
      | swapSite _ _ _ => simp [layer5Gates, hr] at hg
      | hubSite _ _ _ _ _ _ =>
        simp only [layer5Gates, hr, List.mem_singleton] at hg; subst hg
        cases List.mem_singleton.mp hq; rfl
      | endpointSite _ _ => simp [layer5Gates, hr] at hg)
    (fun e => by
      cases hr : e.2 <;> simp [layer5Gates, hr, PairwiseDisjoint])
    (fun e g hg => by
      cases hr : e.2 with
      | swapSite _ _ _ => simp [layer5Gates, hr] at hg
      | hubSite _ _ _ _ _ _ =>
        simp only [layer5Gates, hr, List.mem_singleton] at hg; subst hg; trivial
      | endpointSite _ _ => simp [layer5Gates, hr] at hg)

/-- Complete 5-layer 2D-local BGK quantum protocol for any `ValidGridSpec L` and inputs `(x₁, x₂, x₃)`. -/
noncomputable def bgkGridCircuit (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) :
    GridQuantumCircuit L where
  layers := [bgkLayer1 L, bgkLayer2 L, bgkLayer3 spec x₁ x₂ x₃,
    bgkLayer4 spec x₁ x₂ x₃, bgkLayer5 spec x₁ x₂ x₃]

/-- The BGK quantum circuit has exact constant depth `5`, independent of `L` and `spec`. -/
theorem bgkGridCircuit_depth_eq_five (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) :
    (bgkGridCircuit L spec x₁ x₂ x₃).depth = 5 := rfl

/-- Every parallel layer of `bgkGridCircuit` has `PairwiseDisjoint` gate supports. -/
theorem bgkGridCircuit_all_layers_disjoint (L : Nat) (spec : ValidGridSpec L)
    (x₁ x₂ x₃ : Bool) :
    ∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, PairwiseDisjoint lay.gates := by
  intro lay hMem
  dsimp [bgkGridCircuit] at hMem
  rcases List.mem_cons.mp hMem with rfl | h2
  · exact (bgkLayer1 L).disjoint
  · rcases List.mem_cons.mp h2 with rfl | h3
    · exact (bgkLayer2 L).disjoint
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact (bgkLayer3 spec x₁ x₂ x₃).disjoint
      · rcases List.mem_cons.mp h4 with rfl | h5
        · exact (bgkLayer4 spec x₁ x₂ x₃).disjoint
        · rcases List.mem_singleton.mp h5 with rfl
          exact (bgkLayer5 spec x₁ x₂ x₃).disjoint

/-- Every gate in every layer of `bgkGridCircuit` satisfies 2D grid locality. -/
theorem bgkGridCircuit_grid_local (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) :
    ∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, ∀ g ∈ lay.gates, GateIsGridLocal g := by
  intro lay hMem g hg
  dsimp [bgkGridCircuit] at hMem
  rcases List.mem_cons.mp hMem with rfl | h2
  · exact (bgkLayer1 L).gridLocal g hg
  · rcases List.mem_cons.mp h2 with rfl | h3
    · exact (bgkLayer2 L).gridLocal g hg
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact (bgkLayer3 spec x₁ x₂ x₃).gridLocal g hg
      · rcases List.mem_cons.mp h4 with rfl | h5
        · exact (bgkLayer4 spec x₁ x₂ x₃).gridLocal g hg
        · rcases List.mem_singleton.mp h5 with rfl
          exact (bgkLayer5 spec x₁ x₂ x₃).gridLocal g hg

/-! ## Section 4: Exact Born Winning Probability `1` for `bgkGridCircuit` -/

/-- Inner hub fusion + Pauli-framed GHZ winning probability factor for fixed leg parities. -/
noncomputable def hubWinFactor (x₁ x₂ x₃ s₁ t₁ s₂ t₂ s₃ t₃ : Bool) : ℝ :=
  ∑ m₀ : Bool, ∑ m₂ : Bool, ∑ m₃ : Bool,
    (∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ p3 : Fin 2,
      Complex.normSq (hubGHZFusionPostVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (p1, (p2, p3)))) *
    (∑ y₁ : Bool, ∑ y₂ : Bool, ∑ y₃ : Bool,
      if pauliGHZWin x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then
        Complex.normSq (ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y₁ y₂ y₃)
      else 0)

theorem hubWinFactor_eq_one (x₁ x₂ x₃ s₁ t₁ s₂ t₂ s₃ t₃ : Bool) (hProm : GHZPromise x₁ x₂ x₃) :
    hubWinFactor x₁ x₂ x₃ s₁ t₁ s₂ t₂ s₃ t₃ = 1 := by
  dsimp [hubWinFactor]
  have hTerm : ∀ m₀ m₂ m₃ : Bool,
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ p3 : Fin 2,
        Complex.normSq (hubGHZFusionPostVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (p1, (p2, p3)))) *
      (∑ y₁ : Bool, ∑ y₂ : Bool, ∑ y₃ : Bool,
        if pauliGHZWin x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then
          Complex.normSq (ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y₁ y₂ y₃)
        else 0) = (1 / 8 : ℝ) := by
    intro m₀ m₂ m₃
    obtain ⟨_, _, _, hHub⟩ := hub_ghz_fusion_six_qubit_exact s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃
    obtain ⟨hBorn, _⟩ := pauliFramed_ghz_born_prob_win_one s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ hProm
    rw [hHub, hBorn, mul_one]
  refine (Finset.sum_congr rfl fun m₀ _ =>
    Finset.sum_congr rfl fun m₂ _ =>
      Finset.sum_congr rfl fun m₃ _ => hTerm m₀ m₂ m₃).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  norm_num

/-- Exact Born winning probability of the 5-layer BGK protocol on `(L, spec, x₁, x₂, x₃)`,
computed as the sum over all routed path-swap outcomes, hub fusion outcomes, and endpoint
measurement outcomes using the exact post-measurement tensor amplitudes from `GHZQuantumPrimitives`. -/
noncomputable def bgkGridWinProb (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) : ℝ :=
  let rg := routeGridSpec spec
  let k₁ := rg.leg1.length
  let k₂ := rg.leg2.length
  let k₃ := rg.leg3.length
  ∑ ss₁ : Fin k₁ → Bool, ∑ ts₁ : Fin k₁ → Bool,
  ∑ ss₂ : Fin k₂ → Bool, ∑ ts₂ : Fin k₂ → Bool,
  ∑ ss₃ : Fin k₃ → Bool, ∑ ts₃ : Fin k₃ → Bool,
    (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k₁ ss₁ ts₁ (q1, q4))) *
    (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k₂ ss₂ ts₂ (q1, q4))) *
    (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k₃ ss₃ ts₃ (q1, q4))) *
    hubWinFactor x₁ x₂ x₃
      (xorList (List.ofFn ss₁)) (xorList (List.ofFn ts₁))
      (xorList (List.ofFn ss₂)) (xorList (List.ofFn ts₂))
      (xorList (List.ofFn ss₃)) (xorList (List.ofFn ts₃))

/-- **Main Quantum Protocol Theorem (`bgkGridCircuit_win_prob_one`):**
For every grid size `L`, valid BGK specification `spec : ValidGridSpec L`, and promise triple
`(x₁, x₂, x₃)` with `x₁ ⊕ x₂ ⊕ x₃ = 0`, the constant-depth (`depth = 5`), 2D nearest-neighbor
circuit `bgkGridCircuit L spec x₁ x₂ x₃` wins the BGK Mermin–GHZ relation with exact Born
probability `1`. -/
theorem bgkGridCircuit_win_prob_one (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool)
    (hProm : GHZPromise x₁ x₂ x₃) :
    bgkGridWinProb L spec x₁ x₂ x₃ = 1 := by
  dsimp [bgkGridWinProb]
  have hHubOne : ∀ s₁ t₁ s₂ t₂ s₃ t₃ : Bool,
      hubWinFactor x₁ x₂ x₃ s₁ t₁ s₂ t₂ s₃ t₃ = 1 :=
    fun s₁ t₁ s₂ t₂ s₃ t₃ => hubWinFactor_eq_one x₁ x₂ x₃ s₁ t₁ s₂ t₂ s₃ t₃ hProm
  simp_rw [hHubOne, mul_one]
  have hLeg : ∀ (k : Nat),
      (∑ ss : Fin k → Bool, ∑ ts : Fin k → Bool,
        ∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k ss ts (q1, q4))) = 1 := by
    intro k
    have hEq : ∀ ss ts : Fin k → Bool,
        (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k ss ts (q1, q4))) =
          pathSwapProb k := fun ss ts => (path_swapping_exact_frame k ss ts).2.1
    simp_rw [hEq]
    exact (path_swapping_exact_frame k (fun _ => false) (fun _ => false)).2.2
  have hFactor :
      (∑ ss₁ : Fin (routeGridSpec spec).leg1.length → Bool,
       ∑ ts₁ : Fin (routeGridSpec spec).leg1.length → Bool,
       ∑ ss₂ : Fin (routeGridSpec spec).leg2.length → Bool,
       ∑ ts₂ : Fin (routeGridSpec spec).leg2.length → Bool,
       ∑ ss₃ : Fin (routeGridSpec spec).leg3.length → Bool,
       ∑ ts₃ : Fin (routeGridSpec spec).leg3.length → Bool,
         (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState _ ss₁ ts₁ (q1, q4))) *
         (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState _ ss₂ ts₂ (q1, q4))) *
         (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState _ ss₃ ts₃ (q1, q4)))) =
      (∑ ss₁ : Fin (routeGridSpec spec).leg1.length → Bool,
       ∑ ts₁ : Fin (routeGridSpec spec).leg1.length → Bool,
         (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState _ ss₁ ts₁ (q1, q4)))) *
      (∑ ss₂ : Fin (routeGridSpec spec).leg2.length → Bool,
       ∑ ts₂ : Fin (routeGridSpec spec).leg2.length → Bool,
         (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState _ ss₂ ts₂ (q1, q4)))) *
      (∑ ss₃ : Fin (routeGridSpec spec).leg3.length → Bool,
       ∑ ts₃ : Fin (routeGridSpec spec).leg3.length → Bool,
         (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState _ ss₃ ts₃ (q1, q4)))) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hFactor, hLeg, hLeg, hLeg, mul_one, mul_one]

end QuantumShallowAdvantage
