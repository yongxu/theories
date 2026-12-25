import Dao.Core.Structure.JointChoice
import Dao.Core.Structure.GluingObstruction

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Local-to-global gluing on hypergraphs, group bundles, and parity systems

When several parties hold local readings and share constraints or resources,
fixing the observation partition turns finding a joint local policy into
finding a global assignment across a hypergraph of local constraints. Pairwise
compatibility alone does not guarantee a global solution.

This module establishes three positive local-to-global criteria and one
parametric negative boundary:

**Main theorem.** `joinTreeOfferIff`: along any rooted join tree obeying the
running intersection property over `JointChoice.Task`, bottom-up projection and
combination via `JointChoice.joinIff` characterizes global solvability and
additive budgets exactly.

**Main theorem.** `acyclicOverlapGluesGlobalOfJoinTree`: when a binary overlap
system is supported on a finite tree order, serial extension along parent-child
edges produces a global section as a special case of join-tree gluing,
recovering `GluingObstruction.acyclicOverlapGluesGlobal`.

**Main theorem.** `relCycleGluesIffDiag`: a finite non-deterministic relational
cycle admits a global section exactly when the domain-restricted composed
relation has a diagonal fixpoint, generalizing
`GluingObstruction.cycleGluesIffHolonomyFixpoint`.

**Main theorem.** `principalBundleGluesIffCyclesTrivial`: on any finite
connected graph with an explicit rooted spanning tree and full-domain principal
group action, a global section exists exactly when every fundamental cycle has
identity holonomy. Countermodels show both full domains and free actions are
essential.

**Main theorem.** `parityGluesIffNoContradiction`: a finite system of Boolean
parity hyperedges is globally satisfiable exactly when no subcollection sums to
the zero mask with odd parity. This adapts the archived parity elimination
duality from `archive/v1-final` into a self-contained Boolean Gaussian
elimination.

**Main theorem.** `kConsistentParityUnsat` and `k4TseitinThreeConsistentUnsat`:
for every `k`, a parity cycle of length `k + 1` has every proper `k`-subset
satisfiable while the whole fails, and the four-vertex ternary Tseitin
hypergraph has every three of four ternary constraints satisfiable while all
four fail.

**Assumes.** Finite tree decompositions, explicit spanning trees and group
laws, or finite Boolean parity lists as stated in each theorem.

**Does not show.** How a group of agents discovers a join-tree decomposition or
agrees on a single local policy when multiple solutions exist.
-/

namespace Dao.Core.Structure.HypergraphGluing

open Dao.Core.Structure.JointChoice
open Dao.Core.Structure.GluingObstruction

universe u v w

/-! ## 1. Rooted Join Trees (RIP) & Budgeted Elimination via `JointChoice.joinIff` -/

/-- A rooted join tree of `JointChoice.Task` nodes. Each node owns a `bag : X → Bool`
containing the variables used by `localTask`, and zero or more child subtrees. -/
inductive JoinTree (X : Type u) (A : Type v) (C : Type w) : Type (max u v w + 1) where
  | node (bag : X → Bool) (localTask : Task X A C)
      (supported : ∀ x, localTask.uses x = true → bag x = true)
      (children : List (JoinTree X A C)) : JoinTree X A C

section JoinTrees

variable {X : Type u} {A : Type v} {C : Type w}

/-- Root bag of a join tree. -/
def JoinTree.rootBag : JoinTree X A C → (X → Bool)
  | .node bag _ _ _ => bag

/-- Root local task of a join tree. -/
def JoinTree.rootTask : JoinTree X A C → Task X A C
  | .node _ t _ _ => t

-- Variable `x` occurs in some bag of the subtree `t`.
mutual
  /-- Variable `x` occurs in some bag of the subtree `t`. -/
  def JoinTree.occurs : JoinTree X A C → X → Prop
    | .node bag _ _ children, x => bag x = true ∨ occursList children x

  def JoinTree.occursList : List (JoinTree X A C) → X → Prop
    | [], _ => False
    | c :: cs, x => c.occurs x ∨ occursList cs x
end

-- Running Intersection Property (RIP) on a rooted join tree:
-- 1. Parent-child continuity: if `x` is in `bag` and occurs in child `c`, then `x` is in `c.rootBag`;
-- 2. Sibling separation: if `x` occurs in two distinct children of a node, then `x` is in `bag`.
mutual
  /-- Running Intersection Property (RIP) on a rooted join tree. -/
  inductive JoinTree.RIP : JoinTree X A C → Prop where
    | node {bag localTask hSup children} :
        JoinTree.ripList bag children → JoinTree.RIP (.node bag localTask hSup children)

  inductive JoinTree.ripList : (X → Bool) → List (JoinTree X A C) → Prop where
    | nil {parentBag} : JoinTree.ripList parentBag []
    | cons {parentBag c cs} :
        c.RIP →
        (∀ x, parentBag x = true → c.occurs x → c.rootBag x = true) →
        (∀ x, c.occurs x → JoinTree.occursList cs x → parentBag x = true) →
        JoinTree.ripList parentBag cs →
        JoinTree.ripList parentBag (c :: cs)
end

/-- Unit task accepting every assignment with zero/unit effect `unitC`. -/
def trivialTask (unitC : C) : Task X A C where
  uses _ := false
  accepts _ c := c = unitC
  respects _ h := h

-- Compile a `JoinTree` into a single `JointChoice.Task` by folding `JointChoice.join`.
mutual
  /-- Compile a `JoinTree` into a single `JointChoice.Task` by folding `JointChoice.join`. -/
  def JoinTree.compile (combine : C → C → C) (unitC : C) : JoinTree X A C → Task X A C
    | .node _ localTask _ children =>
      join localTask (compileList combine unitC children) combine

  def JoinTree.compileList (combine : C → C → C) (unitC : C) : List (JoinTree X A C) → Task X A C
    | [] => trivialTask unitC
    | c :: cs => join (c.compile combine unitC) (compileList combine unitC cs) combine
end

-- Every variable used by a compiled tree occurs in that tree.
mutual
  /-- Every variable used by a compiled tree occurs in that tree. -/
  theorem JoinTree.compileUsesOccurs (combine : C → C → C) (unitC : C) :
      ∀ (t : JoinTree X A C) (x : X),
        (t.compile combine unitC).uses x = true → t.occurs x
    | .node bag localTask hSup children, x, hUse => by
      change (localTask.uses x || (compileList combine unitC children).uses x) = true at hUse
      cases h1 : localTask.uses x with
      | true => exact .inl (hSup x h1)
      | false =>
        rw [h1] at hUse
        exact .inr (compileListUsesOccurs combine unitC children x hUse)

  theorem JoinTree.compileListUsesOccurs (combine : C → C → C) (unitC : C) :
      ∀ (cs : List (JoinTree X A C)) (x : X),
        (compileList combine unitC cs).uses x = true → occursList cs x
    | [], _, hUse => False.elim (Bool.noConfusion hUse)
    | c :: cs, x, hUse => by
      change ((c.compile combine unitC).uses x || (compileList combine unitC cs).uses x) = true at hUse
      cases h1 : (c.compile combine unitC).uses x with
      | true => exact .inl (compileUsesOccurs combine unitC c x h1)
      | false =>
        rw [h1] at hUse
        exact .inr (compileListUsesOccurs combine unitC cs x hUse)
end

-- Bottom-up offer predicate along a `JoinTree` using only bag and separator projections.
mutual
  /-- Bottom-up offer predicate along a `JoinTree` using only bag and separator projections. -/
  inductive JoinTree.BottomUpOffer (combine : C → C → C) (unitC : C) :
      JoinTree X A C → (X → A) → C → Prop where
    | node {bag localTask hSup children p a b c} :
        localTask.accepts p a →
        JoinTree.BottomUpOfferList combine unitC bag children p b →
        combine a b = c →
        JoinTree.BottomUpOffer combine unitC (.node bag localTask hSup children) p c

  inductive JoinTree.BottomUpOfferList (combine : C → C → C) (unitC : C) :
      (X → Bool) → List (JoinTree X A C) → (X → A) → C → Prop where
    | nil {parentBag p} : JoinTree.BottomUpOfferList combine unitC parentBag [] p unitC
    | cons {parentBag ch cs p q a b c} :
        Agree (fun x => parentBag x = true ∧ ch.rootBag x = true) p q →
        ch.BottomUpOffer combine unitC q a →
        JoinTree.BottomUpOfferList combine unitC parentBag cs p b →
        combine a b = c →
        JoinTree.BottomUpOfferList combine unitC parentBag (ch :: cs) p c
end

private theorem offerCongr {T : Task X A C} {K₁ K₂ : X → Prop} {p : X → A} {c : C}
    (hSub : ∀ x, K₂ x → K₁ x) (h : Offer T K₁ p c) : Offer T K₂ p c :=
  let ⟨q, hAg, hAcc⟩ := h
  ⟨q, fun x hx => hAg x (hSub x hx), hAcc⟩

private theorem localTaskAcceptsOfAgree {bag : X → Bool} {L : Task X A C}
    (hSup : ∀ x, L.uses x = true → bag x = true)
    {p q : X → A} {c : C} (hAg : Agree (fun x => bag x = true) p q) (h : L.accepts q c) :
    L.accepts p c :=
  L.respects (fun x hx => (hAg x (hSup x hx)).symm) h

-- Exact bottom-up join-tree elimination (`joinTreeOfferIff`).
mutual
  /-- **Exact bottom-up join-tree elimination (`joinTreeOfferIff`):**
  under `RIP`, exposing the root bag of the compiled tree equals `BottomUpOffer` (which only
  projects each child onto its parent-child separator `parentBag ∩ child.rootBag`), proved directly
  by induction via `JointChoice.joinIff`. -/
  theorem joinTreeOfferIff (combine : C → C → C) (unitC : C) :
      ∀ (t : JoinTree X A C), t.RIP →
        ∀ (p : X → A) (c : C),
          Offer (t.compile combine unitC) (fun x => t.rootBag x = true) p c ↔
            t.BottomUpOffer combine unitC p c
    | .node bag localTask hSup children, .node hRip, p, c => by
      constructor
      · intro hOff
        obtain ⟨r, a, b, hAgPR, hOffL, hOffCs, hComb⟩ :=
          (joinIff localTask (JoinTree.compileList combine unitC children) combine
            (fun x => bag x = true) p c).mp hOff
        obtain ⟨qL, hAgL, hAccL⟩ := hOffL
        have hAccP : localTask.accepts p a :=
          localTaskAcceptsOfAgree hSup
            (fun x hx => (hAgPR x hx).trans (hAgL x (.inl hx))) hAccL
        have hOffCsBag : Offer (JoinTree.compileList combine unitC children)
            (fun x => bag x = true) p b := by
          obtain ⟨qC, hAgC, hAccC⟩ := hOffCs
          exact ⟨qC, fun x hx => (hAgPR x hx).trans (hAgC x (.inl hx)), hAccC⟩
        exact .node hAccP
          ((joinTreeOfferListIff combine unitC bag children hRip p b).mp hOffCsBag) hComb
      · intro hBU
        cases hBU with
        | node hAccP hCs hComb =>
          have hOffCs := (joinTreeOfferListIff combine unitC bag children hRip p _).mpr hCs
          apply (joinIff localTask (JoinTree.compileList combine unitC children) combine
            (fun x => bag x = true) p c).mpr
          refine ⟨p, _, _, fun _ _ => rfl, ⟨p, fun _ _ => rfl, hAccP⟩, ?_, hComb⟩
          refine offerCongr (fun x hx => ?_) hOffCs
          cases hx with
          | inl hB => exact hB
          | inr hSh => exact hSup x hSh.1

  theorem joinTreeOfferListIff (combine : C → C → C) (unitC : C) (parentBag : X → Bool) :
      ∀ (cs : List (JoinTree X A C)), JoinTree.ripList parentBag cs →
        ∀ (p : X → A) (c : C),
          Offer (JoinTree.compileList combine unitC cs) (fun x => parentBag x = true) p c ↔
            JoinTree.BottomUpOfferList combine unitC parentBag cs p c
    | [], .nil, p, c => by
      constructor
      · rintro ⟨_, _, h⟩; cases h; exact .nil
      · intro h; cases h; exact ⟨p, fun _ _ => rfl, rfl⟩
    | ch :: cs, .cons hChRip hCont hSib hCsRip, p, c => by
      constructor
      · intro hOff
        obtain ⟨r, a, b, hAgPR, hOffCh, hOffCs, hComb⟩ :=
          (joinIff (ch.compile combine unitC) (JoinTree.compileList combine unitC cs) combine
            (fun x => parentBag x = true) p c).mp hOff
        obtain ⟨qCh, hAgCh, hAccCh⟩ := hOffCh
        have hChBag : Offer (ch.compile combine unitC) (fun x => ch.rootBag x = true) qCh a :=
          ⟨qCh, fun _ _ => rfl, hAccCh⟩
        have hChBU := (joinTreeOfferIff combine unitC ch hChRip qCh a).mp hChBag
        have hAgSep : Agree (fun x => parentBag x = true ∧ ch.rootBag x = true) p qCh :=
          fun x hx => (hAgPR x hx.1).trans (hAgCh x (.inl hx.1))
        obtain ⟨qCs, hAgCs, hAccCs⟩ := hOffCs
        have hCsBU := (joinTreeOfferListIff combine unitC parentBag cs hCsRip p b).mp
          ⟨qCs, fun x hx => (hAgPR x hx).trans (hAgCs x (.inl hx)), hAccCs⟩
        exact .cons hAgSep hChBU hCsBU hComb
      · intro hBU
        cases hBU with
        | cons hAgSep hChBU hCsBU hComb =>
          have hOffCh := (joinTreeOfferIff combine unitC ch hChRip _ _).mpr hChBU
          have hOffCs := (joinTreeOfferListIff combine unitC parentBag cs hCsRip p _).mpr hCsBU
          obtain ⟨qCh', hAgCh', hAccCh'⟩ := hOffCh
          let qCh'' : X → A := fun x => if (ch.compile combine unitC).uses x then qCh' x else p x
          have hAccCh'' : (ch.compile combine unitC).accepts qCh'' _ :=
            (ch.compile combine unitC).respects (fun x hx => (if_pos hx).symm) hAccCh'
          have hSharedInParent : ∀ x,
              Shared (ch.compile combine unitC) (JoinTree.compileList combine unitC cs) x →
              parentBag x = true := fun x hSh =>
            hSib x (JoinTree.compileUsesOccurs combine unitC ch x hSh.1)
              (JoinTree.compileListUsesOccurs combine unitC cs x hSh.2)
          apply (joinIff (ch.compile combine unitC) (JoinTree.compileList combine unitC cs) combine
            (fun x => parentBag x = true) p c).mpr
          refine ⟨p, _, _, fun _ _ => rfl, ?_, ?_, hComb⟩
          · refine ⟨qCh'', fun x hx => ?_, hAccCh''⟩
            have hP : parentBag x = true := hx.elim id (hSharedInParent x)
            dsimp only [qCh'']
            cases hUse : (ch.compile combine unitC).uses x with
            | false => rfl
            | true =>
              have hInCh : ch.rootBag x = true :=
                hCont x hP (JoinTree.compileUsesOccurs combine unitC ch x hUse)
              exact (hAgSep x ⟨hP, hInCh⟩).trans (hAgCh' x hInCh)
          · exact offerCongr (fun x hx => hx.elim id (hSharedInParent x)) hOffCs
end

/-- **Budgeted join-tree solvability (`joinTreeBudgetIff`):**
for `C = Nat` (additive shared preparation costs via `Nat.add` and unit `0`), the compiled
join tree is affordable within `budget` iff some root-bag assignment has bottom-up cost `≤ budget`. -/
theorem joinTreeBudgetIff (t : JoinTree X A Nat) (hRip : t.RIP) (budget : Nat) :
    Affordable (t.compile Nat.add 0) budget ↔
      ∃ p n, t.BottomUpOffer Nat.add 0 p n ∧ n ≤ budget := by
  constructor
  · rintro ⟨p, n, hAcc, hLe⟩
    exact ⟨p, n, (joinTreeOfferIff Nat.add 0 t hRip p n).mp ⟨p, fun _ _ => rfl, hAcc⟩, hLe⟩
  · rintro ⟨p, n, hBU, hLe⟩
    obtain ⟨q, _, hAcc⟩ := (joinTreeOfferIff Nat.add 0 t hRip p n).mpr hBU
    exact ⟨q, n, hAcc, hLe⟩

-- Serial separator extension along every parent→child edge of a feasibility (`C = Unit`) join tree.
mutual
  /-- Serial separator extension along every parent→child edge of a feasibility (`C = Unit`) join tree. -/
  inductive JoinTree.SerialExt : JoinTree X A PUnit.{1} → Prop where
    | node {bag localTask hSup children} :
        JoinTree.serialExtList bag localTask children →
        JoinTree.SerialExt (.node bag localTask hSup children)

  inductive JoinTree.serialExtList :
      (X → Bool) → Task X A PUnit.{1} → List (JoinTree X A PUnit.{1}) → Prop where
    | nil {parentBag parentTask} : JoinTree.serialExtList parentBag parentTask []
    | cons {parentBag parentTask ch cs} :
        ch.SerialExt →
        (∀ p, parentTask.accepts p PUnit.unit →
          ∃ q, Agree (fun x => parentBag x = true ∧ ch.rootBag x = true) p q ∧
            ch.rootTask.accepts q PUnit.unit) →
        JoinTree.serialExtList parentBag parentTask cs →
        JoinTree.serialExtList parentBag parentTask (ch :: cs)
end

-- Constructive serial extension implies bottom-up feasibility.
mutual
  private theorem serialExtToBottomUp :
      ∀ (u : JoinTree X A PUnit.{1}), u.SerialExt →
        ∀ p, u.rootTask.accepts p PUnit.unit →
          u.BottomUpOffer (fun _ _ => PUnit.unit) PUnit.unit p PUnit.unit
    | .node bag localTask _ children, .node hS, p, hAcc =>
      .node hAcc (serialExtListToBottomUp bag localTask children hS p hAcc) rfl

  private theorem serialExtListToBottomUp (pBag : X → Bool) (pTask : Task X A PUnit.{1}) :
      ∀ (cs : List (JoinTree X A PUnit.{1})), JoinTree.serialExtList pBag pTask cs →
        ∀ p, pTask.accepts p PUnit.unit →
          JoinTree.BottomUpOfferList (fun _ _ => PUnit.unit) PUnit.unit pBag cs p PUnit.unit
    | [], .nil, _, _ => .nil
    | ch :: cs, .cons hChSer hExt hCsSer, p, hAcc =>
      let ⟨q, hAg, hChAcc⟩ := hExt p hAcc
      .cons hAg (serialExtToBottomUp ch hChSer q hChAcc)
        (serialExtListToBottomUp pBag pTask cs hCsSer p hAcc) rfl
end

/-- **Constructive serial gluing on a join tree (`joinTreeSerialGlues`):**
if `t` satisfies `RIP`, every parent→child edge extends serially across its separator, and the
root bag is locally satisfiable, then the entire compiled join tree has a global assignment. -/
theorem joinTreeSerialGlues (t : JoinTree X A PUnit.{1}) (hRip : t.RIP) (hSer : t.SerialExt)
    (hRoot : ∃ p₀, t.rootTask.accepts p₀ PUnit.unit) :
    ∃ g : X → A, (t.compile (fun _ _ => PUnit.unit) PUnit.unit).accepts g PUnit.unit := by
  obtain ⟨p₀, hp₀⟩ := hRoot
  obtain ⟨g, _, hAcc⟩ := (joinTreeOfferIff (fun _ _ => PUnit.unit) PUnit.unit t hRip p₀ PUnit.unit).mpr
    (serialExtToBottomUp t hSer p₀ hp₀)
  exact ⟨g, hAcc⟩

end JoinTrees

/-! ### Specializing `JoinTree` to `GluingObstruction.acyclicOverlapGluesGlobal` -/

section RecoverBinaryTree

/-- Build the local edge-and-domain task at vertex `k` of a rooted `FiniteTreeOrder n`:
at root `0`, checks `S.dom 0`; at child `k > 0`, checks `S.dom (parent k)`, `S.dom k`, and
`S.compat (parent k) k`. -/
def overlapNodeBag {n : Nat} (T : FiniteTreeOrder n) (k : Fin n) (i : Fin n) : Bool :=
  if h : 0 < k.val then
    decide (i.val = k.val) || decide (i.val = T.parent k.val h k.isLt)
  else
    decide (i.val = 0)

def overlapNodeTask {n : Nat} {V : Type v} (S : OverlapSystem (Fin n) V)
    (T : FiniteTreeOrder n) (k : Fin n) : Task (Fin n) V PUnit.{1} where
  uses := overlapNodeBag T k
  accepts g _ :=
    if h : 0 < k.val then
      let p : Fin n := ⟨T.parent k.val h k.isLt, Nat.lt_trans (T.parentLt k.val h k.isLt) k.isLt⟩
      S.dom p (g p) ∧ S.dom k (g k) ∧ S.compat p k (g p) (g k)
    else
      S.dom k (g k)
  respects := by
    intro p q _ hAg hAcc
    dsimp only at hAcc ⊢
    by_cases h : 0 < k.val
    · rw [dif_pos h] at hAcc ⊢
      let par : Fin n := ⟨T.parent k.val h k.isLt, Nat.lt_trans (T.parentLt k.val h k.isLt) k.isLt⟩
      have hK : p k = q k := hAg k (by
        dsimp only; unfold overlapNodeBag; rw [dif_pos h, decide_eq_true rfl]; rfl)
      have hP : p par = q par := hAg par (by
        dsimp only; unfold overlapNodeBag; rw [dif_pos h]
        have : decide (par.val = T.parent k.val h k.isLt) = true := decide_eq_true rfl
        rw [this]; cases decide (par.val = k.val) <;> rfl)
      rw [← hP, ← hK]
      exact hAcc
    · rw [dif_neg h] at hAcc ⊢
      have hk0 : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h)
      have hK : p k = q k := hAg k (by
        dsimp only; unfold overlapNodeBag; rw [dif_neg h]; exact decide_eq_true hk0)
      rw [← hK]
      exact hAcc

/-- Extract direct children of vertex `u` with index `< m` (ordered strictly descending). -/
def directChildren {n : Nat} (T : FiniteTreeOrder n) (u : Fin n) :
    (m : Nat) → m ≤ n → List (Fin n)
  | 0, _ => []
  | m + 1, hm =>
    let rest := directChildren T u m (Nat.le_of_succ_le hm)
    if h0 : 0 < m then
      if T.parent m h0 hm = u.val then ⟨m, hm⟩ :: rest else rest
    else rest

private theorem memDirectChildrenIff {n : Nat} (T : FiniteTreeOrder n) (u : Fin n)
    (m : Nat) (hm : m ≤ n) (c : Fin n) :
    c ∈ directChildren T u m hm ↔ c.val < m ∧ TreeEdge T u c := by
  induction m with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_zero _ h.1)
  | succ m ih =>
    unfold directChildren
    by_cases h0 : 0 < m
    · rw [dif_pos h0]
      by_cases hp : T.parent m h0 hm = u.val
      · rw [if_pos hp]
        constructor
        · intro h
          cases h with
          | head => exact ⟨Nat.lt_succ_self m, h0, hp⟩
          | tail _ mt =>
            obtain ⟨hlt, he⟩ := (ih (Nat.le_of_succ_le hm)).mp mt
            exact ⟨Nat.lt_succ_of_lt hlt, he⟩
        · rintro ⟨hlt, hc0, hcp⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
          | inl lt => exact .tail _ ((ih (Nat.le_of_succ_le hm)).mpr ⟨lt, hc0, hcp⟩)
          | inr eq =>
            have hEq : c = ⟨m, hm⟩ := Fin.ext eq
            rw [hEq]; exact .head _
      · rw [if_neg hp]
        refine (ih (Nat.le_of_succ_le hm)).trans ?_
        constructor
        · rintro ⟨hlt, he⟩; exact ⟨Nat.lt_succ_of_lt hlt, he⟩
        · rintro ⟨hlt, hc0, hcp⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
          | inl lt => exact ⟨lt, hc0, hcp⟩
          | inr eq =>
            have : T.parent m h0 hm = u.val := by
              have hEq : c = ⟨m, hm⟩ := Fin.ext eq
              subst hEq; exact hcp
            exact False.elim (hp this)
    · rw [dif_neg h0]
      refine (ih (Nat.le_of_succ_le hm)).trans ?_
      constructor
      · rintro ⟨hlt, he⟩; exact ⟨Nat.lt_succ_of_lt hlt, he⟩
      · rintro ⟨hlt, hc0, hcp⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl lt => exact ⟨lt, hc0, hcp⟩
        | inr eq => exact False.elim (h0 (eq ▸ hc0))

/-- Strictly higher index of every direct child (`u.val < c.val`), giving structural termination
by `n - u.val` without `Classical.choice`. -/
private theorem childValGt {n : Nat} {T : FiniteTreeOrder n} {u c : Fin n}
    (he : TreeEdge T u c) : u.val < c.val := by
  obtain ⟨hc0, hcp⟩ := he
  rw [← hcp]
  exact T.parentLt c.val hc0 c.isLt

/-- Build the rooted `JoinTree` of an `OverlapSystem (Fin n) V` along `T` using fuel `n - u.val`. -/
def buildJoinTree {n : Nat} {V : Type v} (S : OverlapSystem (Fin n) V)
    (T : FiniteTreeOrder n) : (fuel : Nat) → (u : Fin n) → JoinTree (Fin n) V PUnit.{1}
  | 0, u => .node (overlapNodeBag T u) (overlapNodeTask S T u) (fun _ h => h) []
  | fuel + 1, u =>
    .node (overlapNodeBag T u) (overlapNodeTask S T u) (fun _ h => h)
      ((directChildren T u n (Nat.le_refl n)).map (buildJoinTree S T fuel))

/-- Strict ancestor relation along `T`: `u` is reached from `v` in `≥ 0` parent steps. -/
private def IsDescendant {n : Nat} (T : FiniteTreeOrder n) (u : Fin n) : Fin n → Prop :=
  fun v => ∃ steps : Nat, Nat.rec (motive := fun _ => Fin n → Prop)
    (fun w => w = u)
    (fun _ ih w => ∃ p, TreeEdge T p w ∧ ih p)
    steps v

private theorem descRefl {n : Nat} (T : FiniteTreeOrder n) (u : Fin n) : IsDescendant T u u :=
  ⟨0, rfl⟩

private theorem descStep {n : Nat} (T : FiniteTreeOrder n) {u p v : Fin n}
    (hD : IsDescendant T u p) (hE : TreeEdge T p v) : IsDescendant T u v :=
  let ⟨k, hk⟩ := hD
  ⟨k + 1, p, hE, hk⟩

private theorem descLe {n : Nat} {T : FiniteTreeOrder n} {u v : Fin n}
    (hD : IsDescendant T u v) : u.val ≤ v.val := by
  obtain ⟨k, hk⟩ := hD
  induction k generalizing v with
  | zero => rw [hk]; exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨p, hE, hP⟩ := hk
    exact Nat.le_trans (ih hP) (Nat.le_of_lt (childValGt hE))

private theorem descParentUnique {n : Nat} {T : FiniteTreeOrder n} {u₁ u₂ v : Fin n}
    (h1 : TreeEdge T u₁ v) (h2 : TreeEdge T u₂ v) : u₁ = u₂ := by
  obtain ⟨h0, e1⟩ := h1
  obtain ⟨_, e2⟩ := h2
  exact Fin.ext (e1.symm.trans e2)

private theorem descSiblingDisjoint {n : Nat} {T : FiniteTreeOrder n} {p c₁ c₂ v : Fin n}
    (hc₁ : TreeEdge T p c₁) (hc₂ : TreeEdge T p c₂) (hne : c₁ ≠ c₂)
    (hd₁ : IsDescendant T c₁ v) (hd₂ : IsDescendant T c₂ v) : False := by
  obtain ⟨k₁, hk₁⟩ := hd₁
  obtain ⟨k₂, hk₂⟩ := hd₂
  induction k₁ generalizing k₂ v with
  | zero =>
    subst hk₁
    cases k₂ with
    | zero => exact hne hk₂
    | succ k₂ =>
      obtain ⟨q, hE, hQ⟩ := hk₂
      have hqp : q = p := descParentUnique hE hc₁
      rw [hqp] at hQ
      have hLe : c₂.val ≤ p.val := descLe ⟨k₂, hQ⟩
      exact Nat.not_lt_of_ge hLe (childValGt hc₂)
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      subst hk₂
      obtain ⟨q, hE, hQ⟩ := hk₁
      have hqp : q = p := descParentUnique hE hc₂
      rw [hqp] at hQ
      have hLe : c₁.val ≤ p.val := descLe ⟨k₁, hQ⟩
      exact Nat.not_lt_of_ge hLe (childValGt hc₁)
    | succ k₂ =>
      obtain ⟨q₁, hE₁, hQ₁⟩ := hk₁
      obtain ⟨q₂, hE₂, hQ₂⟩ := hk₂
      have hq : q₁ = q₂ := descParentUnique hE₁ hE₂
      rw [← hq] at hQ₂
      exact ih (v := q₁) (k₂ := k₂) hQ₁ hQ₂

private theorem occursMapList {n : Nat} {V : Type v} (S : OverlapSystem (Fin n) V)
    (T : FiniteTreeOrder n) (fuel : Nat) (cs : List (Fin n)) (x : Fin n) :
    JoinTree.occursList (cs.map (buildJoinTree S T fuel)) x ↔
      ∃ c, c ∈ cs ∧ (buildJoinTree S T fuel c).occurs x := by
  induction cs with
  | nil => exact ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => nomatch h⟩
  | cons c cs ih =>
    constructor
    · rintro (h | h)
      · exact ⟨c, .head _, h⟩
      · obtain ⟨d, md, hd⟩ := ih.mp h
        exact ⟨d, .tail _ md, hd⟩
    · rintro ⟨d, md, hd⟩
      cases md with
      | head => exact .inl hd
      | tail _ m => exact .inr (ih.mpr ⟨d, m, hd⟩)

/-- Every variable occurring in `buildJoinTree S T fuel u` is either `u`'s parent (if `u > 0`)
or a descendant of `u` (hence has index `≥ u.val`). -/
private theorem occursInBuild {n : Nat} {V : Type v} (S : OverlapSystem (Fin n) V)
    (T : FiniteTreeOrder n) : ∀ (fuel : Nat) (u x : Fin n),
      (buildJoinTree S T fuel u).occurs x →
      TreeEdge T x u ∨ IsDescendant T u x
  | 0, u, x, h => by
    rcases h with hBag | hEmpty
    · unfold overlapNodeBag at hBag
      by_cases hu : 0 < u.val
      · rw [dif_pos hu] at hBag
        cases hEq : decide (x.val = u.val) with
        | true =>
          have : x = u := Fin.ext (of_decide_eq_true hEq)
          rw [this]; exact .inr (descRefl T u)
        | false =>
          rw [hEq] at hBag
          exact .inl ⟨hu, (of_decide_eq_true hBag).symm⟩
      · rw [dif_neg hu] at hBag
        have hu0 : u.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hu)
        have : x = u := Fin.ext ((of_decide_eq_true hBag).trans hu0.symm)
        rw [this]; exact .inr (descRefl T u)
    · exact False.elim hEmpty
  | fuel + 1, u, x, h => by
    rcases h with hBag | hCs
    · unfold overlapNodeBag at hBag
      by_cases hu : 0 < u.val
      · rw [dif_pos hu] at hBag
        cases hEq : decide (x.val = u.val) with
        | true =>
          have : x = u := Fin.ext (of_decide_eq_true hEq)
          rw [this]; exact .inr (descRefl T u)
        | false =>
          rw [hEq] at hBag
          exact .inl ⟨hu, (of_decide_eq_true hBag).symm⟩
      · rw [dif_neg hu] at hBag
        have hu0 : u.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hu)
        have : x = u := Fin.ext ((of_decide_eq_true hBag).trans hu0.symm)
        rw [this]; exact .inr (descRefl T u)
    · obtain ⟨c, mc, hc⟩ := (occursMapList S T fuel _ x).mp hCs
      have hEdge : TreeEdge T u c := ((memDirectChildrenIff T u n (Nat.le_refl n) c).mp mc).2
      rcases occursInBuild S T fuel c x hc with hPar | hDesc
      · have : x = u := descParentUnique hPar hEdge
        rw [this]; exact .inr (descRefl T u)
      · obtain ⟨k, hk⟩ := hDesc
        -- `x` is descendant of `c`, and `u` is parent of `c`, so `x` is descendant of `u`
        have hLift : ∀ (k : Nat) (w : Fin n),
            Nat.rec (motive := fun _ => Fin n → Prop)
              (fun z => z = c) (fun _ ih z => ∃ p, TreeEdge T p z ∧ ih p) k w →
            IsDescendant T u w := by
          intro k
          induction k with
          | zero => intro w hw; rw [hw]; exact descStep T (descRefl T u) hEdge
          | succ k ih =>
            intro w ⟨p, hpE, hp⟩
            exact descStep T (ih p hp) hpE
        exact .inr (hLift k x hk)

private theorem directChildrenNodup {n : Nat} (T : FiniteTreeOrder n) (u : Fin n)
    (m : Nat) (hm : m ≤ n) : (directChildren T u m hm).Nodup := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    unfold directChildren
    by_cases h0 : 0 < m
    · rw [dif_pos h0]
      by_cases hp : T.parent m h0 hm = u.val
      · rw [if_pos hp]
        refine .cons ?_ (ih (Nat.le_of_succ_le hm))
        intro x hx hEq
        have hlt := ((memDirectChildrenIff T u m (Nat.le_of_succ_le hm) x).mp hx).1
        rw [← hEq] at hlt
        exact Nat.lt_irrefl m hlt
      · rw [if_neg hp]; exact ih (Nat.le_of_succ_le hm)
    · rw [dif_neg h0]; exact ih (Nat.le_of_succ_le hm)

private theorem buildJoinTreeRIP {n : Nat} {V : Type v} (S : OverlapSystem (Fin n) V)
    (T : FiniteTreeOrder n) : ∀ (fuel : Nat) (u : Fin n), (buildJoinTree S T fuel u).RIP
  | 0, _ => .node .nil
  | fuel + 1, u => by
    apply JoinTree.RIP.node
    have hNodup := directChildrenNodup T u n (Nat.le_refl n)
    have hSub : ∀ c, c ∈ directChildren T u n (Nat.le_refl n) → TreeEdge T u c :=
      fun c mc => ((memDirectChildrenIff T u n (Nat.le_refl n) c).mp mc).2
    have hList : ∀ (cs : List (Fin n)), cs.Nodup → (∀ c, c ∈ cs → TreeEdge T u c) →
        JoinTree.ripList (overlapNodeBag T u) (cs.map (buildJoinTree S T fuel)) := by
      intro cs hNd hEdges
      induction cs with
      | nil => exact .nil
      | cons c cs ih =>
        cases hNd with
        | cons hNotMem hNdTail =>
          have hcEdge : TreeEdge T u c := hEdges c (.head _)
          refine .cons (buildJoinTreeRIP S T fuel c) ?_ ?_
            (ih hNdTail (fun d md => hEdges d (.tail _ md)))
          · -- Parent-child continuity: x ∈ bag(u) ∧ x ∈ occurs(c) → x ∈ bag(c)
            intro x hInU hOccC
            have hxEqU : x = u := by
              rcases occursInBuild S T fuel c x hOccC with hPar | hDesc
              · exact descParentUnique hPar hcEdge
              · -- x ≥ c > u, contradicting x ∈ bag(u) (all elements of bag(u) are ≤ u)
                have hGt : u.val < x.val := Nat.lt_of_lt_of_le (childValGt hcEdge) (descLe hDesc)
                unfold overlapNodeBag at hInU
                by_cases hu0 : 0 < u.val
                · rw [dif_pos hu0] at hInU
                  cases h1 : decide (x.val = u.val) with
                  | true =>
                    exact False.elim (Nat.lt_irrefl u.val (of_decide_eq_true h1 ▸ hGt))
                  | false =>
                    rw [h1] at hInU
                    have hxPar : x.val = T.parent u.val hu0 u.isLt := of_decide_eq_true hInU
                    have hLtU : x.val < u.val := hxPar ▸ T.parentLt u.val hu0 u.isLt
                    exact False.elim (Nat.lt_irrefl u.val (Nat.lt_trans hGt hLtU))
                · rw [dif_neg hu0] at hInU
                  have hx0 : x.val = 0 := of_decide_eq_true hInU
                  rw [hx0] at hGt
                  exact False.elim (Nat.not_lt_zero _ hGt)
            rw [hxEqU]
            have hBagEq : (buildJoinTree S T fuel c).rootBag = overlapNodeBag T c := by
              cases fuel <;> rfl
            rw [hBagEq]
            unfold overlapNodeBag
            obtain ⟨hc0, hcp⟩ := hcEdge
            rw [dif_pos hc0]
            have : decide (u.val = T.parent c.val hc0 c.isLt) = true := decide_eq_true hcp.symm
            rw [this]
            cases decide (u.val = c.val) <;> rfl
          · -- Sibling separation: x ∈ occurs(c) ∧ x ∈ occursList(cs) → x ∈ bag(u)
            intro x hOccC hOccCs
            obtain ⟨d, md, hOccD⟩ := (occursMapList S T fuel cs x).mp hOccCs
            have hdEdge : TreeEdge T u d := hEdges d (.tail _ md)
            have hne : c ≠ d := fun hEq => hNotMem d md hEq
            have hxEqU : x = u := by
              rcases occursInBuild S T fuel c x hOccC with hParC | hDescC
              · exact descParentUnique hParC hcEdge
              · rcases occursInBuild S T fuel d x hOccD with hParD | hDescD
                · exact descParentUnique hParD hdEdge
                · exact False.elim (descSiblingDisjoint hcEdge hdEdge hne hDescC hDescD)
            rw [hxEqU]
            unfold overlapNodeBag
            by_cases hu0 : 0 < u.val
            · rw [dif_pos hu0, decide_eq_true rfl]; rfl
            · rw [dif_neg hu0]
              exact decide_eq_true (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hu0))
    exact hList _ hNodup hSub

private theorem buildJoinTreeSerial {n : Nat} {V : Type v} (S : OverlapSystem (Fin n) V)
    (T : FiniteTreeOrder n)
    (hSerial : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n) (x : V),
      S.dom ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, S.dom ⟨j, hjn⟩ y ∧
        S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩ x y) :
    ∀ (fuel : Nat) (u : Fin n), (buildJoinTree S T fuel u).SerialExt
  | 0, _ => .node .nil
  | fuel + 1, u => by
    apply JoinTree.SerialExt.node
    have hList : ∀ (cs : List (Fin n)), (∀ c, c ∈ cs → TreeEdge T u c) →
        JoinTree.serialExtList (overlapNodeBag T u) (overlapNodeTask S T u)
          (cs.map (buildJoinTree S T fuel)) := by
      intro cs hEdges
      induction cs with
      | nil => exact .nil
      | cons c cs ih =>
        have hcEdge : TreeEdge T u c := hEdges c (.head _)
        obtain ⟨hc0, hcp⟩ := hcEdge
        refine .cons (buildJoinTreeSerial S T hSerial fuel c) ?_
          (ih (fun d md => hEdges d (.tail _ md)))
        intro p hAccU
        have hDomU : S.dom u (p u) := by
          dsimp [overlapNodeTask] at hAccU
          by_cases hu0 : 0 < u.val
          · rw [dif_pos hu0] at hAccU; exact hAccU.2.1
          · rw [dif_neg hu0] at hAccU; exact hAccU
        have huEq : (⟨T.parent c.val hc0 c.isLt, Nat.lt_trans (T.parentLt c.val hc0 c.isLt) c.isLt⟩ : Fin n) = u :=
          Fin.ext hcp
        obtain ⟨y, hyDom, hyComp⟩ := hSerial c.val hc0 c.isLt (p u) (huEq.symm ▸ hDomU)
        let q : Fin n → V := fun i => if i.val = c.val then y else p i
        refine ⟨q, ?_, ?_⟩
        · intro x ⟨hInU, _⟩
          have hxNeC : x.val ≠ c.val := by
            have hGt : u.val < c.val := childValGt ⟨hc0, hcp⟩
            unfold overlapNodeBag at hInU
            by_cases hu0 : 0 < u.val
            · rw [dif_pos hu0] at hInU
              cases h1 : decide (x.val = u.val) with
              | true => exact Nat.ne_of_lt ((of_decide_eq_true h1).symm ▸ hGt)
              | false =>
                rw [h1] at hInU
                have hLt : x.val < u.val := (of_decide_eq_true hInU) ▸ T.parentLt u.val hu0 u.isLt
                exact Nat.ne_of_lt (Nat.lt_trans hLt hGt)
            · rw [dif_neg hu0] at hInU
              have hx0 : x.val = 0 := of_decide_eq_true hInU
              exact Nat.ne_of_lt (hx0.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le u.val) hGt)
          dsimp only [q]
          rw [if_neg hxNeC]
        · have hTaskEq : (buildJoinTree S T fuel c).rootTask = overlapNodeTask S T c := by
            cases fuel <;> rfl
          rw [hTaskEq]
          dsimp only [overlapNodeTask]
          rw [dif_pos hc0]
          have hqc : q c = y := if_pos rfl
          have hqp : q ⟨T.parent c.val hc0 c.isLt, Nat.lt_trans (T.parentLt c.val hc0 c.isLt) c.isLt⟩ = p u := by
            dsimp only [q]
            rw [if_neg (Nat.ne_of_lt (T.parentLt c.val hc0 c.isLt)), huEq]
          rw [hqc, hqp]
          exact ⟨huEq.symm ▸ hDomU, hyDom, hyComp⟩
    exact hList _ (fun c mc => ((memDirectChildrenIff T u n (Nat.le_refl n) c).mp mc).2)

/-- Every vertex reachable from `u` within `fuel` steps has its local task satisfied by any
global assignment accepted by `buildJoinTree S T fuel u`. -/
private theorem compileSatisfiesDesc {n : Nat} {V : Type v} (S : OverlapSystem (Fin n) V)
    (T : FiniteTreeOrder n) :
    ∀ (fuel : Nat) (u : Fin n) (g : Fin n → V),
      ((buildJoinTree S T fuel u).compile (fun _ _ => PUnit.unit) PUnit.unit).accepts g PUnit.unit →
      ∀ (k : Nat) (v : Fin n), k ≤ fuel →
        Nat.rec (motive := fun _ => Fin n → Prop)
          (fun w => w = u) (fun _ ih w => ∃ p, TreeEdge T p w ∧ ih p) k v →
        (overlapNodeTask S T v).accepts g PUnit.unit
  | 0, u, g, hAcc, k, v, hk, hv => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rw [hv]
    obtain ⟨_, _, hLoc, _, _⟩ := hAcc
    exact hLoc
  | fuel + 1, u, g, hAcc, k, v, hk, hv => by
    cases k with
    | zero =>
      rw [hv]
      obtain ⟨_, _, hLoc, _, _⟩ := hAcc
      exact hLoc
    | succ k =>
      -- Unpack first step from `u` to a direct child `c` on the path to `v`
      have hLiftFirst : ∀ (m : Nat) (w : Fin n),
          Nat.rec (motive := fun _ => Fin n → Prop)
            (fun z => z = u) (fun _ ih z => ∃ p, TreeEdge T p z ∧ ih p) (m + 1) w →
          ∃ c, TreeEdge T u c ∧
            Nat.rec (motive := fun _ => Fin n → Prop)
              (fun z => z = c) (fun _ ih z => ∃ p, TreeEdge T p z ∧ ih p) m w := by
        intro m
        induction m with
        | zero =>
          intro w ⟨p, hpE, hpEq⟩
          rw [hpEq] at hpE
          exact ⟨w, hpE, rfl⟩
        | succ m ih =>
          intro w ⟨p, hpE, hp⟩
          obtain ⟨c, hcE, hcP⟩ := ih p hp
          exact ⟨c, hcE, p, hpE, hcP⟩
      obtain ⟨c, hcE, hcPath⟩ := hLiftFirst k v hv
      have hcMem : c ∈ directChildren T u n (Nat.le_refl n) :=
        (memDirectChildrenIff T u n (Nat.le_refl n) c).mpr ⟨c.isLt, hcE⟩
      -- Extract child `c`'s compiled acceptance from `compileList`
      obtain ⟨_, _, _, hCsAcc, _⟩ := hAcc
      have hChildAcc : ∀ (cs : List (Fin n)),
          (JoinTree.compileList (fun _ _ => PUnit.unit) PUnit.unit
            (cs.map (buildJoinTree S T fuel))).accepts g PUnit.unit →
          ∀ d, d ∈ cs →
            ((buildJoinTree S T fuel d).compile (fun _ _ => PUnit.unit) PUnit.unit).accepts g PUnit.unit := by
        intro cs
        induction cs with
        | nil => intro _ _ h; cases h
        | cons a as ih =>
          rintro ⟨_, _, hA, hAs, _⟩ d md
          cases md with
          | head => exact hA
          | tail _ m => exact ih hAs d m
      exact compileSatisfiesDesc S T fuel c g (hChildAcc _ hCsAcc c hcMem) k v
        (Nat.le_of_succ_le_succ hk) hcPath

/-- Every vertex `v : Fin n` is reached from root `0` in at most `v.val` parent steps. -/
private theorem reachedFromRoot {n : Nat} (T : FiniteTreeOrder n) :
    ∀ (m : Nat) (v : Fin n), v.val ≤ m →
      ∃ k, k ≤ m ∧ Nat.rec (motive := fun _ => Fin n → Prop)
        (fun w => w = ⟨0, T.pos⟩) (fun _ ih w => ∃ p, TreeEdge T p w ∧ ih p) k v
  | 0, v, hv =>
    ⟨0, Nat.le_refl 0, Fin.ext (Nat.le_zero.mp hv)⟩
  | m + 1, v, hv => by
    cases Nat.eq_zero_or_pos v.val with
    | inl hv0 => exact ⟨0, Nat.zero_le _, Fin.ext hv0⟩
    | inr hvPos =>
      let p : Fin n := ⟨T.parent v.val hvPos v.isLt, Nat.lt_trans (T.parentLt v.val hvPos v.isLt) v.isLt⟩
      have hpLe : p.val ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (T.parentLt v.val hvPos v.isLt) hv)
      obtain ⟨k, hkLe, hkP⟩ := reachedFromRoot T m p hpLe
      exact ⟨k + 1, Nat.succ_le_succ hkLe, p, ⟨hvPos, rfl⟩, hkP⟩

/-- **Recovery of `GluingObstruction.acyclicOverlapGluesGlobal` from `joinTreeSerialGlues`
(`acyclicOverlapGluesGlobalOfJoinTree`):**
constructs the rooted `JoinTree` of `S` along `T`, applies `joinTreeSerialGlues`, and lifts the
resulting tree-edge assignment to a full `GlobalSection S` using `SupportedOnTree`. -/
theorem acyclicOverlapGluesGlobalOfJoinTree {n : Nat} {V : Type v}
    (S : OverlapSystem (Fin n) V) (T : FiniteTreeOrder n)
    (hSup : SupportedOnTree S T)
    (hRoot : ∃ x₀, S.dom ⟨0, T.pos⟩ x₀)
    (hSerial : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n) (x : V),
      S.dom ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, S.dom ⟨j, hjn⟩ y ∧
        S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩ x y) :
    GlobalSection S := by
  let root : Fin n := ⟨0, T.pos⟩
  let tree := buildJoinTree S T n root
  have hRootTask : ∃ p₀ : Fin n → V, tree.rootTask.accepts p₀ PUnit.unit := by
    obtain ⟨x₀, hx₀⟩ := hRoot
    refine ⟨fun _ => x₀, ?_⟩
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 T.pos)
    | succ m =>
      dsimp [tree, buildJoinTree, JoinTree.rootTask, overlapNodeTask]
      rw [dif_neg (Nat.lt_irrefl 0)]
      exact hx₀
  obtain ⟨g, hComp⟩ := joinTreeSerialGlues tree (buildJoinTreeRIP S T n root)
    (buildJoinTreeSerial S T hSerial n root) hRootTask
  have hEvery : ∀ v : Fin n, (overlapNodeTask S T v).accepts g PUnit.unit := by
    intro v
    obtain ⟨k, hkLe, hkPath⟩ := reachedFromRoot T n v (Nat.le_of_lt v.isLt)
    exact compileSatisfiesDesc S T n root g hComp k v hkLe hkPath
  have hDom : ∀ v : Fin n, S.dom v (g v) := by
    intro v
    have hv := hEvery v
    dsimp [overlapNodeTask] at hv
    by_cases h0 : 0 < v.val
    · rw [dif_pos h0] at hv; exact hv.2.1
    · rw [dif_neg h0] at hv; exact hv
  have hAlong : ∀ i j : Fin n, TreeEdge T i j → S.compat i j (g i) (g j) := by
    intro i j ⟨hj0, hjp⟩
    have hj := hEvery j
    dsimp [overlapNodeTask] at hj
    rw [dif_pos hj0] at hj
    have hiEq : (⟨T.parent j.val hj0 j.isLt, Nat.lt_trans (T.parentLt j.val hj0 j.isLt) j.isLt⟩ : Fin n) = i :=
      Fin.ext hjp
    exact hiEq ▸ hj.2.2
  refine ⟨g, hDom, fun i j => ?_⟩
  cases Nat.decEq i.val j.val with
  | isTrue e =>
    have hEq : i = j := Fin.ext e
    subst hEq
    exact hSup.self i (g i) (hDom i)
  | isFalse ne =>
    cases treeEdgeOrNot T i j with
    | inl hij => exact hAlong i j hij
    | inr hij =>
      cases treeEdgeOrNot T j i with
      | inl hji => exact hSup.symm j i (g j) (g i) hji (hDom j) (hDom i) (hAlong j i hji)
      | inr hji =>
        exact hSup.off i j (g i) (g j) (fun e => ne (congrArg Fin.val e)) hij hji (hDom i) (hDom j)

end RecoverBinaryTree

/-! ## 2. Relational Cycle & Principal Group-Bundle Holonomy -/

section RelCycle

variable {V : Type v}

/-- Domain-restricted relational composition along the first `k ≤ m` edges of an `(m + 1)`-cycle. -/
def relPath {m : Nat} (dom : (k : Nat) → k < m + 1 → V → Prop)
    (rel : (k : Nat) → k < m + 1 → V → V → Prop) :
    (k : Nat) → k ≤ m → V → V → Prop
  | 0, _, x, y => dom 0 (Nat.zero_lt_succ m) x ∧ x = y
  | k + 1, hk, x, y =>
    ∃ z, relPath dom rel k (Nat.le_of_succ_le hk) x z ∧
      rel k (Nat.lt_succ_of_le (Nat.le_of_succ_le hk)) z y ∧
      dom (k + 1) (Nat.succ_lt_succ (Nat.lt_of_succ_le hk)) y

/-- Full cycle composition `rel m ∘ relPath m` starting and ending at vertex `0`. -/
def relCycleComp {m : Nat} (dom : (k : Nat) → k < m + 1 → V → Prop)
    (rel : (k : Nat) → k < m + 1 → V → V → Prop) (x y : V) : Prop :=
  ∃ z, relPath dom rel m (Nat.le_refl m) x z ∧ rel m (Nat.lt_succ_self m) z y

/-- Global section on a finite non-deterministic relational cycle of length `m + 1`. -/
def RelCycleGlobalSection {m : Nat} (dom : (k : Nat) → k < m + 1 → V → Prop)
    (rel : (k : Nat) → k < m + 1 → V → V → Prop) : Prop :=
  ∃ g : (k : Nat) → k < m + 1 → V,
    (∀ k hk, dom k hk (g k hk)) ∧
    (∀ k (hk : k < m),
      rel k (Nat.lt_succ_of_lt hk) (g k (Nat.lt_succ_of_lt hk)) (g (k + 1) (Nat.succ_lt_succ hk))) ∧
    rel m (Nat.lt_succ_self m) (g m (Nat.lt_succ_self m)) (g 0 (Nat.zero_lt_succ m))

/-- **Non-deterministic relational cycle gluing (`relCycleGluesIffDiag`):**
a finite relational cycle admits a global section iff the domain-restricted composed cycle
relation has a diagonal fixpoint `(x₀, x₀)`. -/
theorem relCycleGluesIffDiag {m : Nat} (dom : (k : Nat) → k < m + 1 → V → Prop)
    (rel : (k : Nat) → k < m + 1 → V → V → Prop) :
    RelCycleGlobalSection dom rel ↔
      ∃ x₀ : V, relCycleComp dom rel x₀ x₀ := by
  constructor
  · rintro ⟨g, hDom, hStep, hClose⟩
    have hTrack : ∀ (k : Nat) (hk : k ≤ m),
        relPath dom rel k hk (g 0 (Nat.zero_lt_succ m)) (g k (Nat.lt_succ_of_le hk)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨hDom 0 (Nat.zero_lt_succ m), rfl⟩
      | succ j ih =>
        intro hj
        exact ⟨g j (Nat.lt_succ_of_le (Nat.le_of_succ_le hj)),
          ih (Nat.le_of_succ_le hj), hStep j (Nat.lt_of_succ_le hj),
          hDom (j + 1) (Nat.succ_lt_succ (Nat.lt_of_succ_le hj))⟩
    exact ⟨g 0 (Nat.zero_lt_succ m), g m (Nat.lt_succ_self m), hTrack m (Nat.le_refl m), hClose⟩
  · rintro ⟨x₀, zm, hPath, hClose⟩
    have hUnroll : ∀ (k : Nat) (hk : k ≤ m) (y : V),
        relPath dom rel k hk x₀ y →
        ∃ g : (j : Nat) → j < m + 1 → V,
          g 0 (Nat.zero_lt_succ m) = x₀ ∧
          g k (Nat.lt_succ_of_le hk) = y ∧
          (∀ j (hj : j < m + 1), j ≤ k → dom j hj (g j hj)) ∧
          (∀ j (hj : j < m), j < k →
            rel j (Nat.lt_succ_of_lt hj) (g j (Nat.lt_succ_of_lt hj))
              (g (j + 1) (Nat.succ_lt_succ hj))) := by
      intro k
      induction k with
      | zero =>
        intro _ y ⟨hDom0, hEq⟩
        refine ⟨fun _ _ => x₀, rfl, hEq, ?_, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
        intro j hj hj0
        have hjz : j = 0 := Nat.le_zero.mp hj0
        subst hjz
        exact hDom0
      | succ k ih =>
        intro hk y ⟨z, hPrev, hRel, hDomY⟩
        obtain ⟨g, hg0, hgk, hDomG, hStepG⟩ := ih (Nat.le_of_succ_le hk) z hPrev
        let g' : (j : Nat) → j < m + 1 → V := fun j hj => if j = k + 1 then y else g j hj
        have hg'Old : ∀ j (hj : j < m + 1), j ≤ k → g' j hj = g j hj :=
          fun j _ hj => if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le hj))
        refine ⟨g', (hg'Old 0 (Nat.zero_lt_succ m) (Nat.zero_le k)).trans hg0, if_pos rfl, ?_, ?_⟩
        · intro j hj hjk
          cases Nat.lt_or_eq_of_le hjk with
          | inl hlt =>
            rw [hg'Old j hj (Nat.le_of_lt_succ hlt)]
            exact hDomG j hj (Nat.le_of_lt_succ hlt)
          | inr heq =>
            subst heq
            change dom (k + 1) hj (if k + 1 = k + 1 then y else g (k + 1) hj)
            rw [if_pos rfl]
            exact hDomY
        · intro j hj hjk
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with
          | inl hlt =>
            rw [hg'Old j _ (Nat.le_of_lt hlt), hg'Old (j + 1) _ (Nat.succ_le_of_lt hlt)]
            exact hStepG j hj hlt
          | inr heq =>
            subst heq
            rw [hg'Old j _ (Nat.le_refl j), hgk]
            change rel j _ z (if j + 1 = j + 1 then y else g (j + 1) _)
            rw [if_pos rfl]
            exact hRel
    obtain ⟨g, hg0, hgm, hDomG, hStepG⟩ := hUnroll m (Nat.le_refl m) zm hPath
    refine ⟨g, fun k hk => hDomG k hk (Nat.le_of_lt_succ hk), fun k hk => hStepG k hk hk, ?_⟩
    rw [hgm, hg0]
    exact hClose

/-- Specializing `relCycleGluesIffDiag` to deterministic transitions recovers
`GluingObstruction.cycleGluesIffHolonomyFixpoint`. -/
theorem deterministicCycleSpecializesRel {m : Nat}
    (dom : (k : Nat) → k < m + 1 → V → Prop)
    (step : (k : Nat) → k < m + 1 → V → V) :
    CycleGlobalSection dom step ↔
      RelCycleGlobalSection dom (fun k hk x y => y = step k hk x) :=
  Iff.rfl

end RelCycle

/-! ### Principal Group-Bundle Holonomy on Arbitrary Connected Finite Graphs -/

section PrincipalBundle

/-- Constructive group law over a carrier `G` (need not be abelian). -/
structure GroupLaw (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- Structural fuel-bounded tree potential recursion (avoids well-founded recursion axioms). -/
private def treePotentialGo {n : Nat} {G : Type u} (gr : GroupLaw G)
    (T : FiniteTreeOrder n) (conn : Fin n → Fin n → G) :
    (fuel : Nat) → (k : Nat) → k < n → G
  | 0, _, _ => gr.one
  | _, 0, _ => gr.one
  | fuel + 1, k + 1, hk =>
    let p := T.parent (k + 1) (Nat.succ_pos k) hk
    let hpLt : p < k + 1 := T.parentLt (k + 1) (Nat.succ_pos k) hk
    let hpN : p < n := Nat.lt_trans hpLt hk
    gr.mul (conn ⟨p, hpN⟩ ⟨k + 1, hk⟩) (treePotentialGo gr T conn fuel p hpN)

private theorem treePotentialGoIrrel {n : Nat} {G : Type u} (gr : GroupLaw G)
    (T : FiniteTreeOrder n) (conn : Fin n → Fin n → G) :
    ∀ (f₁ f₂ k : Nat) (hk : k < n), k ≤ f₁ → k ≤ f₂ →
      treePotentialGo gr T conn f₁ k hk = treePotentialGo gr T conn f₂ k hk
  | 0, 0, 0, _, _, _ => rfl
  | 0, _ + 1, 0, _, _, _ => rfl
  | _ + 1, 0, 0, _, _, _ => rfl
  | _ + 1, _ + 1, 0, _, _, _ => rfl
  | 0, _, k + 1, _, h1, _ => False.elim (Nat.not_succ_le_zero k h1)
  | _ + 1, 0, k + 1, _, _, h2 => False.elim (Nat.not_succ_le_zero k h2)
  | f₁ + 1, f₂ + 1, k + 1, hk, h1, h2 => by
    unfold treePotentialGo
    have hpLt := T.parentLt (k + 1) (Nat.succ_pos k) hk
    exact congrArg (gr.mul _) (treePotentialGoIrrel gr T conn f₁ f₂ _ _
      (Nat.le_trans (Nat.le_of_lt_succ hpLt) (Nat.le_of_succ_le_succ h1))
      (Nat.le_trans (Nat.le_of_lt_succ hpLt) (Nat.le_of_succ_le_succ h2)))

/-- Tree potential obtained by multiplying edge group transitions from root `0` to vertex `i`
along the rooted spanning tree `T`. -/
def treePotential {n : Nat} {G : Type u} (gr : GroupLaw G)
    (T : FiniteTreeOrder n) (conn : Fin n → Fin n → G) (i : Fin n) : G :=
  treePotentialGo gr T conn i.val i.val i.isLt

private theorem treePotentialZero {n : Nat} {G : Type u} (gr : GroupLaw G)
    (T : FiniteTreeOrder n) (conn : Fin n → Fin n → G) :
    treePotential gr T conn ⟨0, T.pos⟩ = gr.one := rfl

private theorem treePotentialStep {n : Nat} {G : Type u} (gr : GroupLaw G)
    (T : FiniteTreeOrder n) (conn : Fin n → Fin n → G)
    (j : Nat) (hj0 : 0 < j) (hjn : j < n) :
    treePotential gr T conn ⟨j, hjn⟩ =
      gr.mul (conn ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩)
        (treePotential gr T conn ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩) := by
  cases j with
  | zero => exact False.elim (Nat.lt_irrefl 0 hj0)
  | succ k =>
    have hpLt := T.parentLt (k + 1) (Nat.succ_pos k) hjn
    let p := T.parent (k + 1) (Nat.succ_pos k) hjn
    let hpN : p < n := Nat.lt_trans hpLt hjn
    change gr.mul (conn ⟨p, hpN⟩ ⟨k + 1, hjn⟩) (treePotentialGo gr T conn k p hpN) =
      gr.mul (conn ⟨p, hpN⟩ ⟨k + 1, hjn⟩) (treePotentialGo gr T conn p p hpN)
    exact congrArg (gr.mul _) (treePotentialGoIrrel gr T conn k p p hpN
      (Nat.le_of_lt_succ hpLt) (Nat.le_refl p))

/-- Fundamental cycle holonomy of edge `(i, j)` relative to spanning tree `T`:
`(potential j)⁻¹ * conn(i, j) * potential(i)`. -/
def fundCycleHolonomy {n : Nat} {G : Type u} (gr : GroupLaw G)
    (T : FiniteTreeOrder n) (conn : Fin n → Fin n → G) (i j : Fin n) : G :=
  gr.mul (gr.inv (treePotential gr T conn j))
    (gr.mul (conn i j) (treePotential gr T conn i))

/-- Global section of a full-domain principal `G`-bundle on `(Fin n, edge, conn)`. -/
def PrincipalBundleSection {n : Nat} {G : Type u} (gr : GroupLaw G)
    (edge : Fin n → Fin n → Prop) (conn : Fin n → Fin n → G) : Prop :=
  ∃ g : Fin n → G, ∀ i j : Fin n, edge i j → g j = gr.mul (conn i j) (g i)

/-- **Principal `G`-bundle gluing on any connected finite graph (`principalBundleGluesIffCyclesTrivial`):**
given an explicit rooted spanning tree `T` whose tree edges lie in `edge`, a full-domain principal
`G`-bundle admits a global section iff every directed edge `(i, j)` has identity fundamental-cycle
holonomy. Works for both abelian and non-abelian groups. -/
theorem principalBundleGluesIffCyclesTrivial {n : Nat} {G : Type u} (gr : GroupLaw G)
    (T : FiniteTreeOrder n) (edge : Fin n → Fin n → Prop) (conn : Fin n → Fin n → G)
    (hTreeInEdge : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n),
      edge ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩) :
    PrincipalBundleSection gr edge conn ↔
      ∀ i j : Fin n, edge i j → fundCycleHolonomy gr T conn i j = gr.one := by
  constructor
  · rintro ⟨g, hg⟩
    -- Strong induction: `g k = treePotential k * g 0` for all `k < n`
    have hTrack : ∀ (m : Nat) (k : Fin n), k.val < m →
        g k = gr.mul (treePotential gr T conn k) (g ⟨0, T.pos⟩) := by
      intro m
      induction m with
      | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
      | succ m ih =>
        intro k hk
        cases hk0 : k.val with
        | zero =>
          have hEq : k = ⟨0, T.pos⟩ := Fin.ext hk0
          subst hEq
          rw [treePotentialZero, gr.one_mul]
        | succ j =>
          have hPos : 0 < k.val := hk0 ▸ Nat.succ_pos j
          let p : Fin n := ⟨T.parent k.val hPos k.isLt, Nat.lt_trans (T.parentLt k.val hPos k.isLt) k.isLt⟩
          have hpLt : p.val < m := Nat.lt_of_lt_of_le (T.parentLt k.val hPos k.isLt) (Nat.le_of_lt_succ hk)
          have hEdge : edge p k := hTreeInEdge k.val hPos k.isLt
          have hStep : g k = gr.mul (conn p k) (g p) := hg p k hEdge
          have hPot : treePotential gr T conn k = gr.mul (conn p k) (treePotential gr T conn p) :=
            treePotentialStep gr T conn k.val hPos k.isLt
          rw [hStep, ih p hpLt, hPot, gr.mul_assoc]
    intro i j hij
    have hi := hTrack n i i.isLt
    have hj := hTrack n j j.isLt
    have hEq : gr.mul (treePotential gr T conn j) (g ⟨0, T.pos⟩) =
        gr.mul (gr.mul (conn i j) (treePotential gr T conn i)) (g ⟨0, T.pos⟩) := by
      rw [← hj, hg i j hij, hi, gr.mul_assoc]
    -- Right-cancel `g 0`
    have hCancel : treePotential gr T conn j =
        gr.mul (conn i j) (treePotential gr T conn i) := by
      have hR := congrArg (fun x => gr.mul x (gr.inv (g ⟨0, T.pos⟩))) hEq
      dsimp only at hR
      rw [gr.mul_assoc, gr.mul_inv_cancel, gr.mul_one,
          gr.mul_assoc, gr.mul_inv_cancel, gr.mul_one] at hR
      exact hR
    unfold fundCycleHolonomy
    rw [← hCancel, gr.inv_mul_cancel]
  · intro hTriv
    refine ⟨treePotential gr T conn, fun i j hij => ?_⟩
    have hOne := hTriv i j hij
    unfold fundCycleHolonomy at hOne
    have hL := congrArg (fun x => gr.mul (treePotential gr T conn j) x) hOne
    dsimp only at hL
    rw [← gr.mul_assoc, gr.mul_inv_cancel, gr.one_mul, gr.mul_one] at hL
    exact hL.symm

/-- `Bool` under XOR as a `GroupLaw`. -/
def boolXorGroup : GroupLaw Bool where
  one := false
  mul := xor
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

/-- **Sharpness countermodel 1 (dropping full vertex domains):**
on a 2-vertex graph with identity group transitions (every cycle holonomy is `one`),
restricting vertex domains to disjoint singletons refutes a domain-respecting global section. -/
theorem droppingFullDomainBreaksBundleGluing :
    let edge : Fin 2 → Fin 2 → Prop := fun _ _ => True
    let conn : Fin 2 → Fin 2 → Bool := fun _ _ => false
    let dom : Fin 2 → Bool → Prop := fun i x => if i.val = 0 then x = false else x = true
    (∀ i j, edge i j → fundCycleHolonomy boolXorGroup pathTree2 conn i j = boolXorGroup.one) ∧
    ¬ ∃ g : Fin 2 → Bool, (∀ i, dom i (g i)) ∧
      (∀ i j, edge i j → g j = boolXorGroup.mul (conn i j) (g i)) := by
  refine ⟨(principalBundleGluesIffCyclesTrivial boolXorGroup pathTree2
      (fun _ _ => True) (fun _ _ => false) (fun _ _ _ => trivial)).mp
      ⟨fun _ => false, fun _ _ _ => rfl⟩, ?_⟩
  rintro ⟨g, hDom, hEdge⟩
  have h0 : g ⟨0, Nat.zero_lt_succ 1⟩ = false := hDom ⟨0, Nat.zero_lt_succ 1⟩
  have h1 : g ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = true :=
    hDom ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hEq := hEdge ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ trivial
  rw [h0, h1] at hEq
  exact Bool.noConfusion hEq

/-- **Sharpness countermodel 2 (dropping free action):**
the transposition swapping `1` and `2` on `Fin 3` is a non-identity permutation, yet fixes `0`.
Thus on a 1-vertex self-loop with non-trivial holonomy, a global section still exists. -/
theorem droppingFreeActionBreaksBundleNecessity :
    let act : Bool → Fin 3 → Fin 3 := fun b x =>
      if b then
        match x.val with
        | 1 => ⟨2, by decide⟩
        | 2 => ⟨1, by decide⟩
        | _ => x
      else x
    (∀ x : Fin 3, act false x = x) ∧
    (∀ b c x, act (xor b c) x = act b (act c x)) ∧
    (true ≠ boolXorGroup.one) ∧
    ∃ x₀ : Fin 3, act true x₀ = x₀ := by
  refine ⟨fun _ => rfl, ?_, fun h => Bool.noConfusion h, ⟨0, by decide⟩, rfl⟩
  intro b c ⟨v, hv⟩
  cases b <;> cases c <;> cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 v) hv)

end PrincipalBundle

/-! ## 3. Self-Contained GF(2) Parity Hypergraph Duality (Gaussian Elimination) -/

section ParityHypergraph

/-- A Boolean parity hyperedge over `Nat`-indexed variables:
`coeff i = true` means variable `i` participates in the XOR sum, which must equal `rhs`. -/
structure ParityEq where
  coeff : Nat → Bool
  rhs : Bool

def addParityEq (e₁ e₂ : ParityEq) : ParityEq where
  coeff i := xor (e₁.coeff i) (e₂.coeff i)
  rhs := xor e₁.rhs e₂.rhs

/-- XOR of `f i` for `i = 0, ..., n - 1`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

/-- XOR of `f e` over a list `xs`. -/
def xorList {α : Type u} : List α → (α → Bool) → Bool
  | [], _ => false
  | x :: xs, f => xor (f x) (xorList xs f)

private theorem xorComm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xorAssoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorSelf (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem xorFalseLeft (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem xorFalseRight (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem xorAndRight (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorRangeCongr (n : Nat) {f g : Nat → Bool}
    (h : ∀ i, i < n → f i = g i) : xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem xorRangeXor (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorRange
    dsimp only
    rw [ih]
    cases xorRange n f <;> cases xorRange n g <;> cases f n <;> cases g n <;> rfl

private theorem xorListFalse {α : Type u} (xs : List α) {f : α → Bool}
    (h : ∀ x, x ∈ xs → f x = false) : xorList xs f = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold xorList
    rw [h x (.head _), ih (fun y my => h y (.tail _ my))]
    rfl

private theorem xorListAppend {α : Type u} (xs ys : List α) (f : α → Bool) :
    xorList (xs ++ ys) f = xor (xorList xs f) (xorList ys f) := by
  induction xs with
  | nil => exact (xorFalseLeft _).symm
  | cons x xs ih =>
    change xor (f x) (xorList (xs ++ ys) f) = xor (xor (f x) (xorList xs f)) (xorList ys f)
    rw [ih, xorAssoc]

private theorem xorListCongr {α : Type u} (xs : List α) {f g : α → Bool}
    (h : ∀ x, x ∈ xs → f x = g x) : xorList xs f = xorList xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold xorList
    rw [h x (.head _), ih (fun y my => h y (.tail _ my))]

/-- Swap `xorList` and `xorRange`. -/
private theorem xorListRangeSwap {α : Type u} (xs : List α) (n : Nat) (f : α → Nat → Bool) :
    xorList xs (fun x => xorRange n (f x)) = xorRange n (fun i => xorList xs (fun x => f x i)) := by
  induction xs with
  | nil =>
    change false = xorRange n (fun _ => false)
    induction n with
    | zero => rfl
    | succ k ih => unfold xorRange; rw [← ih]; rfl
  | cons x xs ih =>
    change xor (xorRange n (f x)) (xorList xs (fun y => xorRange n (f y))) =
      xorRange n (fun i => xor (f x i) (xorList xs (fun y => f y i)))
    exact (congrArg (xor _) ih).trans
      (xorRangeXor n (fun i => f x i) (fun i => xorList xs (fun y => f y i))).symm

/-- Evaluate a parity hyperedge on `n` Boolean variables `0..n-1`. -/
def evalParityEq (n : Nat) (e : ParityEq) (x : Nat → Bool) : Bool :=
  xorRange n (fun i => e.coeff i && x i)

/-- Assignment `x` satisfies every parity hyperedge in `eqs` over `n` variables. -/
def ParitySatisfies (n : Nat) (eqs : List ParityEq) (x : Nat → Bool) : Prop :=
  ∀ e, e ∈ eqs → evalParityEq n e x = e.rhs

/-- A parity contradiction: a subcollection of `eqs` (repetition allowed) where every variable
`i < n` appears an even number of times while the required parities sum to `true` (odd). -/
def ParityContradiction (n : Nat) (eqs : List ParityEq) : Prop :=
  ∃ sub : List ParityEq,
    (∀ e, e ∈ sub → e ∈ eqs) ∧
    (∀ i, i < n → xorList sub (fun e => e.coeff i) = false) ∧
    xorList sub (fun e => e.rhs) = true

/-- **Obstruction direction:** a parity contradiction refutes every global assignment. -/
theorem parityContradictionRefutesSat {n : Nat} {eqs : List ParityEq}
    (hCon : ParityContradiction n eqs) : ¬ ∃ x, ParitySatisfies n eqs x := by
  rintro ⟨x, hSat⟩
  obtain ⟨sub, hSub, hEven, hOdd⟩ := hCon
  have hLHS : xorList sub (fun e => evalParityEq n e x) = false := by
    have hSwap := xorListRangeSwap sub n (fun e i => e.coeff i && x i)
    change xorList sub (fun e => xorRange n (fun i => e.coeff i && x i)) = false
    rw [hSwap]
    have hZero : ∀ i, i < n → xorList sub (fun e => e.coeff i && x i) = false := fun i hi =>
      have hAux : ∀ b : Bool,
          (b = true → xorList sub (fun e => e.coeff i) = false) →
          xorList sub (fun e => e.coeff i && b) = false := fun b hb =>
        match b with
        | false => xorListFalse sub (fun e _ => by cases e.coeff i <;> rfl)
        | true => (xorListCongr sub (fun e _ => by cases e.coeff i <;> rfl)).trans (hb rfl)
      hAux (x i) (fun _ => hEven i hi)
    have hRangeZero : ∀ k, (∀ i, i < k → xorList sub (fun e => e.coeff i && x i) = false) →
        xorRange k (fun i => xorList sub (fun e => e.coeff i && x i)) = false := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold xorRange
        dsimp only
        rw [ih (fun i hi => hk i (Nat.lt_succ_of_lt hi)), hk k (Nat.lt_succ_self k)]
        rfl
    exact hRangeZero n hZero
  have hEq : xorList sub (fun e => evalParityEq n e x) = xorList sub (fun e => e.rhs) :=
    xorListCongr sub (fun e me => hSat e (hSub e me))
  exact Bool.noConfusion (hLHS.symm.trans (hEq.trans hOdd))

/-- Find the first element in `xs` whose Boolean test `p` is `true`. -/
private def findBool {α : Type u} (p : α → Bool) :
    (xs : List α) → Option {a : α // a ∈ xs ∧ p a = true}
  | [] => none
  | x :: xs =>
    if h : p x = true then
      some ⟨x, .head _, h⟩
    else
      match findBool p xs with
      | none => none
      | some hit => some ⟨hit.val, .tail _ hit.property.1, hit.property.2⟩

private theorem findBoolNone {α : Type u} (p : α → Bool) (xs : List α)
    (h : findBool p xs = none) : ∀ a, a ∈ xs → p a = false := by
  induction xs with
  | nil => intro _ m; cases m
  | cons x xs ih =>
    unfold findBool at h
    by_cases hx : p x = true
    · rw [dif_pos hx] at h; cases h
    · rw [dif_neg hx] at h
      have hxF : p x = false := by
        cases hpx : p x with
        | false => rfl
        | true => exact False.elim (hx hpx)
      cases hf : findBool p xs with
      | some hit => rw [hf] at h; cases h
      | none =>
        intro a ma
        cases ma with
        | head => exact hxF
        | tail _ m => exact ih hf a m

private theorem memMapOf {α : Type u} {β : Type v} (f : α → β) {xs : List α} {a : α}
    (h : a ∈ xs) : f a ∈ xs.map f := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact .head _
    | tail _ m => exact .tail _ (ih m)

/-- Constructive GF(2) Gaussian elimination by induction on the number of variables `n`:
returns either a satisfying assignment `x` or a `ParityContradiction` witness `sub`. -/
theorem paritySolveOrContradict :
    ∀ (n : Nat) (eqs : List ParityEq),
      (∃ x, ParitySatisfies n eqs x) ∨ ParityContradiction n eqs
  | 0, eqs => by
    cases hHit : findBool (fun e => e.rhs) eqs with
    | some hit =>
      refine .inr ⟨[hit.val], ?_, fun _ h => False.elim (Nat.not_lt_zero _ h), ?_⟩
      · intro e me
        cases me with
        | head => exact hit.property.1
        | tail _ h => cases h
      · change xor hit.val.rhs false = true
        rw [xorFalseRight, hit.property.2]
    | none =>
      refine .inl ⟨fun _ => false, fun e me => ?_⟩
      exact (findBoolNone _ eqs hHit e me).symm
  | n + 1, eqs => by
    cases hPiv : findBool (fun e => e.coeff n) eqs with
    | none =>
      have hZeroN : ∀ e, e ∈ eqs → e.coeff n = false := findBoolNone _ eqs hPiv
      cases paritySolveOrContradict n eqs with
      | inl hSat =>
        obtain ⟨x, hx⟩ := hSat
        refine .inl ⟨x, fun e me => ?_⟩
        unfold evalParityEq xorRange
        dsimp only
        rw [hZeroN e me]
        change xor (evalParityEq n e x) false = e.rhs
        rw [xorFalseRight]
        exact hx e me
      | inr hCon =>
        obtain ⟨sub, hSub, hEven, hOdd⟩ := hCon
        refine .inr ⟨sub, hSub, ?_, hOdd⟩
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact hEven i hlt
        | inr heq =>
          subst heq
          exact xorListFalse sub (fun e me => hZeroN e (hSub e me))
    | some piv =>
      let elim (e : ParityEq) : ParityEq := if e.coeff n then addParityEq e piv.val else e
      let eqs' : List ParityEq := eqs.map elim
      have hMemMap : ∀ e, e ∈ eqs → elim e ∈ eqs' := fun _ me => memMapOf elim me
      have hElimZeroN : ∀ e, (elim e).coeff n = false := by
        intro e
        unfold elim
        cases hc : e.coeff n with
        | false => exact hc
        | true =>
          change xor (e.coeff n) (piv.val.coeff n) = false
          rw [hc, piv.property.2]
          rfl
      cases paritySolveOrContradict n eqs' with
      | inl hSat' =>
        obtain ⟨x, hx⟩ := hSat'
        let x' : Nat → Bool := fun i => if i = n then xor piv.val.rhs (evalParityEq n piv.val x) else x i
        have hAgreeLt : ∀ e, evalParityEq n e x' = evalParityEq n e x := by
          intro e
          unfold evalParityEq
          refine xorRangeCongr n fun i hi => ?_
          dsimp only [x']
          rw [if_neg (Nat.ne_of_lt hi)]
        have hPivSat : evalParityEq (n + 1) piv.val x' = piv.val.rhs := by
          unfold evalParityEq xorRange
          change xor (evalParityEq n piv.val x') (piv.val.coeff n && x' n) = piv.val.rhs
          rw [hAgreeLt, piv.property.2]
          have hxn : x' n = xor piv.val.rhs (evalParityEq n piv.val x) := if_pos rfl
          rw [hxn]
          cases evalParityEq n piv.val x <;> cases piv.val.rhs <;> rfl
        refine .inl ⟨x', fun e me => ?_⟩
        have hE' : evalParityEq n (elim e) x = (elim e).rhs := hx (elim e) (hMemMap e me)
        cases hc : e.coeff n with
        | false =>
          have hEl : elim e = e := by unfold elim; rw [hc]; rfl
          rw [hEl] at hE'
          unfold evalParityEq xorRange
          change xor (evalParityEq n e x') (e.coeff n && x' n) = e.rhs
          rw [hAgreeLt, hc]
          exact (xorFalseRight _).trans hE'
        | true =>
          have hEl : elim e = addParityEq e piv.val := by unfold elim; rw [hc]; rfl
          rw [hEl] at hE'
          have hAddEval : evalParityEq n (addParityEq e piv.val) x =
              xor (evalParityEq n e x) (evalParityEq n piv.val x) := by
            unfold evalParityEq addParityEq
            dsimp only
            have hStep : ∀ i, (xor (e.coeff i) (piv.val.coeff i) && x i) =
                xor (e.coeff i && x i) (piv.val.coeff i && x i) :=
              fun i => xorAndRight _ _ _
            exact (xorRangeCongr n fun i _ => hStep i).trans (xorRangeXor n _ _)
          rw [hAddEval] at hE'
          unfold evalParityEq xorRange
          change xor (evalParityEq n e x') (e.coeff n && x' n) = e.rhs
          rw [hAgreeLt, hc]
          have hxn : x' n = xor piv.val.rhs (evalParityEq n piv.val x) := if_pos rfl
          rw [hxn]
          -- We have `xor (eval n e x) (eval n piv x) = xor e.rhs piv.rhs`
          dsimp only [addParityEq] at hE'
          change xor (evalParityEq n e x) (xor piv.val.rhs (evalParityEq n piv.val x)) = e.rhs
          revert hE'
          cases evalParityEq n e x <;> cases evalParityEq n piv.val x <;>
            cases e.rhs <;> cases piv.val.rhs <;> intro h <;> first | rfl | exact Bool.noConfusion h
      | inr hCon' =>
        obtain ⟨sub', hSub', hEven', hOdd'⟩ := hCon'
        -- Lift each `e' ∈ sub'` back to `[e]` or `[e, piv]` in `eqs`
        have hPreimage : ∀ (e' : ParityEq), e' ∈ eqs' →
            ∃ chunk : List ParityEq,
              (∀ c, c ∈ chunk → c ∈ eqs) ∧
              (∀ i, xorList chunk (fun c => c.coeff i) = e'.coeff i) ∧
              xorList chunk (fun c => c.rhs) = e'.rhs := by
          intro e' me'
          have hFind : ∀ xs : List ParityEq, e' ∈ xs.map elim → ∃ e, e ∈ xs ∧ elim e = e' := by
            intro xs m
            induction xs with
            | nil => cases m
            | cons a as ih =>
              cases m with
              | head => exact ⟨a, .head _, rfl⟩
              | tail _ mt =>
                obtain ⟨e, me, he⟩ := ih mt
                exact ⟨e, .tail _ me, he⟩
          obtain ⟨e, me, rfl⟩ := hFind eqs me'
          cases hc : e.coeff n with
          | false =>
            have hEl : elim e = e := by unfold elim; rw [hc]; rfl
            rw [hEl]
            refine ⟨[e], ?_, fun i => xorFalseRight _, xorFalseRight _⟩
            intro c mc; cases mc with | head => exact me | tail _ h => cases h
          | true =>
            have hEl : elim e = addParityEq e piv.val := by unfold elim; rw [hc]; rfl
            rw [hEl]
            refine ⟨[e, piv.val], ?_, fun i => ?_, ?_⟩
            · intro c mc
              cases mc with
              | head => exact me
              | tail _ m => cases m with | head => exact piv.property.1 | tail _ h => cases h
            · change xor (e.coeff i) (xor (piv.val.coeff i) false) = xor (e.coeff i) (piv.val.coeff i)
              rw [xorFalseRight]
            · change xor e.rhs (xor piv.val.rhs false) = xor e.rhs piv.val.rhs
              rw [xorFalseRight]
        have hLiftList : ∀ (ls : List ParityEq), (∀ e', e' ∈ ls → e' ∈ eqs') →
            ∃ sub : List ParityEq,
              (∀ c, c ∈ sub → c ∈ eqs) ∧
              (∀ i, xorList sub (fun c => c.coeff i) = xorList ls (fun e' => e'.coeff i)) ∧
              xorList sub (fun c => c.rhs) = xorList ls (fun e' => e'.rhs) := by
          intro ls
          induction ls with
          | nil =>
            intro _
            refine ⟨[], ?_, fun _ => rfl, rfl⟩
            intro _ h; cases h
          | cons e' rest ih =>
            intro hAll
            obtain ⟨ch, hChMem, hChCoeff, hChRhs⟩ := hPreimage e' (hAll e' (.head _))
            obtain ⟨tail, hTailMem, hTailCoeff, hTailRhs⟩ := ih (fun x mx => hAll x (.tail _ mx))
            refine ⟨ch ++ tail, ?_, fun i => ?_, ?_⟩
            · intro c mc
              have hMemApp : ∀ (as bs : List ParityEq), c ∈ as ++ bs → c ∈ as ∨ c ∈ bs := by
                intro as bs m
                induction as with
                | nil => exact .inr m
                | cons a as iha =>
                  cases m with
                  | head => exact .inl (.head _)
                  | tail _ mt => exact (iha mt).imp (.tail _) id
              exact (hMemApp ch tail mc).elim (hChMem c) (hTailMem c)
            · rw [xorListAppend, hChCoeff i, hTailCoeff i]; rfl
            · rw [xorListAppend, hChRhs, hTailRhs]; rfl
        obtain ⟨sub, hSub, hCoeffEq, hRhsEq⟩ := hLiftList sub' hSub'
        refine .inr ⟨sub, hSub, ?_, hRhsEq.trans hOdd'⟩
        intro i hi
        rw [hCoeffEq i]
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact hEven' i hlt
        | inr heq =>
          subst heq
          refine xorListFalse sub' (fun e' me' => ?_)
          have hFind : ∀ xs : List ParityEq, e' ∈ xs.map elim → ∃ e, e ∈ xs ∧ elim e = e' := by
            intro xs m
            induction xs with
            | nil => cases m
            | cons a as ih =>
              cases m with
              | head => exact ⟨a, .head _, rfl⟩
              | tail _ mt =>
                obtain ⟨e, me, he⟩ := ih mt
                exact ⟨e, .tail _ me, he⟩
          obtain ⟨e, _, rfl⟩ := hFind eqs (hSub' e' me')
          exact hElimZeroN e

/-- **Exact GF(2) parity hypergraph duality (`parityGluesIffNoContradiction`):**
a finite system of Boolean parity hyperedges over `n` variables admits a global solution iff
no subcollection sums to the zero mask with odd parity. -/
theorem parityGluesIffNoContradiction (n : Nat) (eqs : List ParityEq) :
    (∃ x, ParitySatisfies n eqs x) ↔ ¬ ParityContradiction n eqs :=
  ⟨fun hSat hCon => parityContradictionRefutesSat hCon hSat,
   fun hNoCon => (paritySolveOrContradict n eqs).resolve_right hNoCon⟩

end ParityHypergraph

/-! ## 4. Parametric `k`-Consistent Parity Negative Boundary & `K₄` Tseitin Hypergraph -/

section NegativeBoundary

/-- Next vertex on a cycle of length `k + 1` (without `Nat.mod` axioms). -/
def cycleNext (k j : Nat) : Nat :=
  if j = k then 0 else j + 1

/-- Edge `j` of a parity cycle of length `k + 1` (`k ≥ 1`):
edge `0` requires `x 0 ⊕ x 1 = true`; every other edge `j` requires `x j ⊕ x (cycleNext k j) = false`. -/
def cycleEdgeEq (k j : Nat) : ParityEq where
  coeff i := decide (i = j) || decide (i = cycleNext k j)
  rhs := decide (j = 0)

def cycleEqsFrom (k : Nat) : Nat → List ParityEq
  | 0 => []
  | m + 1 => cycleEdgeEq k m :: cycleEqsFrom k m

def cycleParityEqs (k : Nat) : List ParityEq :=
  cycleEqsFrom k (k + 1)

private theorem memCycleEqsFromIff (k m : Nat) (e : ParityEq) :
    e ∈ cycleEqsFrom k m ↔ ∃ j, j < m ∧ e = cycleEdgeEq k j := by
  induction m with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; exact False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨m, Nat.lt_succ_self m, rfl⟩
      | tail _ mt =>
        obtain ⟨j, hj, rfl⟩ := ih.mp mt
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt => exact .tail _ (ih.mpr ⟨j, hlt, rfl⟩)
      | inr heq => subst heq; exact .head _

private theorem xorRangeSingle (n j : Nat) (hj : j < n) (b : Bool) :
    xorRange n (fun i => if i = j then b else false) = b := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    unfold xorRange
    dsimp only
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt =>
      rw [if_neg (Nat.ne_of_gt hlt), xorFalseRight]
      exact ih hlt
    | inr heq =>
      subst heq
      rw [if_pos rfl]
      have hZero : xorRange j (fun i => if i = j then b else false) = false := by
        have hAll : ∀ i, i < j → (if i = j then b else false) = false :=
          fun i hi => if_neg (Nat.ne_of_lt hi)
        have hZ : ∀ m, (∀ i, i < m → (if i = j then b else false) = false) →
            xorRange m (fun i => if i = j then b else false) = false := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            unfold xorRange
            dsimp only
            rw [ihm (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m (Nat.lt_succ_self m)]
            rfl
        exact hZ j hAll
      rw [hZero, xorFalseLeft]

private theorem evalTwoPointEq (n a b : Nat) (ha : a < n) (hb : b < n) (hne : a ≠ b)
    (rhs : Bool) (x : Nat → Bool) :
    evalParityEq n ⟨fun i => decide (i = a) || decide (i = b), rhs⟩ x = xor (x a) (x b) := by
  unfold evalParityEq
  have hSplit : ∀ i, ((decide (i = a) || decide (i = b)) && x i) =
      xor (if i = a then x a else false) (if i = b then x b else false) := by
    intro i
    by_cases hia : i = a
    · subst hia
      rw [if_pos rfl, if_neg hne, decide_eq_true rfl, decide_eq_false hne]
      cases x i <;> rfl
    · by_cases hib : i = b
      · subst hib
        rw [if_neg hia, if_pos rfl, decide_eq_false hia, decide_eq_true rfl]
        cases x i <;> rfl
      · rw [if_neg hia, if_neg hib, decide_eq_false hia, decide_eq_false hib]
        rfl
  refine (xorRangeCongr n fun i _ => hSplit i).trans ?_
  rw [xorRangeXor, xorRangeSingle n a ha (x a), xorRangeSingle n b hb (x b)]

private theorem cycleEdgeEval (k j : Nat) (hk : 1 ≤ k) (hj : j < k + 1) (x : Nat → Bool) :
    evalParityEq (k + 1) (cycleEdgeEq k j) x = xor (x j) (x (cycleNext k j)) := by
  have hNextLt : cycleNext k j < k + 1 := by
    unfold cycleNext
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact Nat.succ_pos k
    · rw [if_neg hjk]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt => exact Nat.succ_lt_succ hlt
      | inr heq => exact False.elim (hjk heq)
  have hNe : j ≠ cycleNext k j := by
    unfold cycleNext
    by_cases hjk : j = k
    · rw [if_pos hjk, hjk]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hk)
    · rw [if_neg hjk]
      exact Nat.ne_of_lt (Nat.lt_succ_self j)
  exact evalTwoPointEq (k + 1) j (cycleNext k j) hj hNextLt hNe (decide (j = 0)) x

/-- **Parametric `k`-consistent parity negative boundary (`kConsistentParityUnsat`):**
for every `k ≥ 1`, the `(k + 1)`-cycle parity system `cycleParityEqs k` has:
1. NO global solution (the whole list is a `ParityContradiction (k + 1)`);
2. Every proper subset omitting any single constraint `skip < k + 1` IS globally satisfiable! -/
theorem kConsistentParityUnsat (k : Nat) (hk : 1 ≤ k) :
    (¬ ∃ x, ParitySatisfies (k + 1) (cycleParityEqs k) x) ∧
    ∀ skip : Nat, skip < k + 1 →
      ∃ x, ∀ j, j < k + 1 → j ≠ skip →
        evalParityEq (k + 1) (cycleEdgeEq k j) x = (cycleEdgeEq k j).rhs := by
  constructor
  · intro ⟨x, hSat⟩
    have hEdge : ∀ j, j < k + 1 → xor (x j) (x (cycleNext k j)) = decide (j = 0) := by
      intro j hj
      have hMem : cycleEdgeEq k j ∈ cycleParityEqs k :=
        (memCycleEqsFromIff k (k + 1) _).mpr ⟨j, hj, rfl⟩
      exact (cycleEdgeEval k j hk hj x).symm.trans (hSat _ hMem)
    have hStepEq : ∀ j, 1 ≤ j → j < k + 1 → x j = x (cycleNext k j) := by
      intro j hj1 hjk
      have h := hEdge j hjk
      rw [decide_eq_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hj1))] at h
      cases hxj : x j <;> cases hxn : x (cycleNext k j) <;>
        rw [hxj, hxn] at h <;> first | rfl | exact Bool.noConfusion h
    have hConst : ∀ m, 1 ≤ m → m ≤ k → x 1 = x m := by
      intro m hm1 hmk
      induction m with
      | zero => exact False.elim (Nat.not_lt_zero 0 hm1)
      | succ m ih =>
        cases Nat.eq_zero_or_pos m with
        | inl hm0 => subst hm0; rfl
        | inr hmPos =>
          have h1 := ih hmPos (Nat.le_of_succ_le hmk)
          have h2 := hStepEq m hmPos (Nat.lt_succ_of_le (Nat.le_of_succ_le hmk))
          have hNext : cycleNext k m = m + 1 := if_neg (Nat.ne_of_lt (Nat.lt_of_succ_le hmk))
          rw [hNext] at h2
          exact h1.trans h2
    have h1k : x 1 = x k := hConst k hk (Nat.le_refl k)
    have hk0 : x k = x 0 := by
      have h := hStepEq k hk (Nat.lt_succ_self k)
      have hNext : cycleNext k k = 0 := if_pos rfl
      rw [hNext] at h
      exact h
    have h01 : xor (x 0) (x 1) = true := by
      have h := hEdge 0 (Nat.succ_pos k)
      have hNext : cycleNext k 0 = 1 := if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hk))
      rw [hNext] at h
      exact h
    have hEq01 : x 0 = x 1 := (h1k.trans hk0).symm
    rw [hEq01, xorSelf] at h01
    exact Bool.noConfusion h01
  · intro skip hSkip
    let x : Nat → Bool := fun i => decide (1 ≤ i ∧ i ≤ skip)
    refine ⟨x, fun j hj hne => ?_⟩
    rw [cycleEdgeEval k j hk hj x]
    cases hj0 : j with
    | zero =>
      have hSkipPos : 1 ≤ skip := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun h => hne (hj0.trans h.symm)))
      have hx0 : x 0 = false := decide_eq_false (fun h => Nat.not_lt_zero 0 h.1)
      have hNext : cycleNext k 0 = 1 := if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hk))
      have hx1 : x 1 = true := decide_eq_true ⟨Nat.le_refl 1, hSkipPos⟩
      rw [hNext, hx0, hx1]
      rfl
    | succ j' =>
      have hRhs : (cycleEdgeEq k (j' + 1)).rhs = false := rfl
      rw [hRhs]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hj0 ▸ hj)) with
      | inl hlt =>
        have hNext : cycleNext k (j' + 1) = j' + 2 := if_neg (Nat.ne_of_lt hlt)
        rw [hNext]
        cases Nat.lt_or_ge (j' + 1) skip with
        | inl hBefore =>
          have h1 : x (j' + 1) = true := decide_eq_true ⟨Nat.succ_pos j', Nat.le_of_lt hBefore⟩
          have h2 : x (j' + 2) = true := decide_eq_true ⟨Nat.succ_pos _, hBefore⟩
          rw [h1, h2]; rfl
        | inr hAfter =>
          have hStrict : skip < j' + 1 :=
            Nat.lt_of_le_of_ne hAfter (fun h => hne (hj0.trans h.symm))
          have h1 : x (j' + 1) = false := decide_eq_false (fun h => Nat.not_lt_of_ge h.2 hStrict)
          have h2 : x (j' + 2) = false :=
            decide_eq_false (fun h => Nat.not_lt_of_ge h.2 (Nat.lt_succ_of_lt hStrict))
          rw [h1, h2]; rfl
      | inr heq =>
        have hNext : cycleNext k (j' + 1) = 0 := if_pos heq
        rw [hNext]
        have hx0 : x 0 = false := decide_eq_false (fun h => Nat.not_lt_zero 0 h.1)
        have hSkipLt : skip < j' + 1 :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (heq.symm ▸ hSkip)) (fun h => hne (hj0.trans h.symm))
        have hxk : x (j' + 1) = false := decide_eq_false (fun h => Nat.not_lt_of_ge h.2 hSkipLt)
        rw [hxk, hx0]; rfl

/-- Four-vertex `K₄` ternary Tseitin parity hypergraph on 6 edge variables `0..5`:
- `e0` (v0): edges `{0, 1, 2}` sum to `true`
- `e1` (v1): edges `{0, 3, 4}` sum to `false`
- `e2` (v2): edges `{1, 3, 5}` sum to `false`
- `e3` (v3): edges `{2, 4, 5}` sum to `false`. -/
def tseitinEq (v : Fin 4) : ParityEq :=
  match v.val with
  | 0 => ⟨fun i => Nat.beq i 0 || Nat.beq i 1 || Nat.beq i 2, true⟩
  | 1 => ⟨fun i => Nat.beq i 0 || Nat.beq i 3 || Nat.beq i 4, false⟩
  | 2 => ⟨fun i => Nat.beq i 1 || Nat.beq i 3 || Nat.beq i 5, false⟩
  | _ => ⟨fun i => Nat.beq i 2 || Nat.beq i 4 || Nat.beq i 5, false⟩

def tseitinAll : List ParityEq :=
  [tseitinEq ⟨0, by decide⟩, tseitinEq ⟨1, by decide⟩,
   tseitinEq ⟨2, by decide⟩, tseitinEq ⟨3, by decide⟩]

/-- **Genuine 3-ary 4-vertex Tseitin hypergraph (`k4TseitinThreeConsistentUnsat`):**
every 3 of the 4 ternary parity hyperedges are jointly satisfiable, yet all 4 form a
`ParityContradiction 6` and have no global solution. -/
theorem k4TseitinThreeConsistentUnsat :
    ParityContradiction 6 tseitinAll ∧
    (¬ ∃ x, ParitySatisfies 6 tseitinAll x) ∧
    ∀ skip : Fin 4, ∃ x : Nat → Bool,
      ∀ v : Fin 4, v ≠ skip → evalParityEq 6 (tseitinEq v) x = (tseitinEq v).rhs := by
  have hCon : ParityContradiction 6 tseitinAll := by
    refine ⟨tseitinAll, fun _ h => h, ?_, rfl⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ i => cases i with
          | zero => rfl
          | succ i => cases i with
            | zero => rfl
            | succ i => cases i with
              | zero => rfl
              | succ i => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 6 i) hi)
  refine ⟨hCon, parityContradictionRefutesSat hCon, ?_⟩
  rintro ⟨s, hs⟩
  cases s with
  | zero =>
    -- Skip v0 (the only odd vertex): all-false satisfies v1, v2, v3
    refine ⟨fun _ => false, fun ⟨v, hv⟩ hne => ?_⟩
    cases v with
    | zero => exact False.elim (hne rfl)
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)
  | succ s => cases s with
    | zero =>
      -- Skip v1: set edge 0 = (0,1) to true, rest false
      refine ⟨fun i => decide (i = 0), fun ⟨v, hv⟩ hne => ?_⟩
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => exact False.elim (hne rfl)
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => rfl
            | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)
    | succ s => cases s with
      | zero =>
        -- Skip v2: set edge 1 = (0,2) to true, rest false
        refine ⟨fun i => decide (i = 1), fun ⟨v, hv⟩ hne => ?_⟩
        cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => exact False.elim (hne rfl)
            | succ v => cases v with
              | zero => rfl
              | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)
      | succ s => cases s with
        | zero =>
          -- Skip v3: set edge 2 = (0,3) to true, rest false
          refine ⟨fun i => decide (i = 2), fun ⟨v, hv⟩ hne => ?_⟩
          cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => cases v with
                | zero => exact False.elim (hne rfl)
                | succ v => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)
        | succ s => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 s) hs)

end NegativeBoundary

end Dao.Core.Structure.HypergraphGluing
