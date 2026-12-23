import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Openness

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Self-Reference Boundary & Definition Stratification (`Dao.Core.Structure.SelfReferenceBoundary`, Q2)

Strict `0`-axiom `Init`-only (`#[]`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `.injEq` exemption, zero `sorry`) Rank-0 formalization of **Root Question Q2**
(*A World of Possibility*, 2022-04-07, L21):

> *"We couldn't make every concept, such as 'world', 'order', 'pattern' and many others well
> defined. Or it will inevitably become self-referential."*

## Scope & Honesty (`DE-30`)

This module proves separate facts about **formal definition dependency graphs** (`DefGraph`,
`FinDefGraph`) and **boolean self-evaluation code spaces** (`Code → Code → Bool`). It establishes
that in a well-founded graph with given local equations the values of the primitives fix every other
value, that a nonempty finite graph has an undefined primitive or a cycle, and that a code space
closed under negation cannot compute its own diagonal. It does **not** claim to formalize empirical
natural-language semantics or explain how human readers *"get the point, eventually"* (Q14).

## Contents

1. **Definition Dependency Graphs & Stratification:**
   - `DefGraph`, `FinDefGraph`, `FinDefGraph.toDefGraph`, `IsPrimitive`, `DepReach`,
     `HasCycle`, `Acyclic`, `WellFoundedDef`, `RankedDef`.
2. **Positive Half — Grounded Unique Determination:**
   - `rankedImpliesWellFounded`, `wellFoundedImpliesAcyclic`, `rankedImpliesAcyclic`.
   - `DefSpec`, `SatisfiesDefSpec`, constructive `wellFoundedUniqueValuation` (via `Acc.rec`),
     and `wellFoundedExistsValuation` (via `WellFounded.fix`).
3. **Negative Half — Q2 Inevitability of Undefined Primitives or Circularity:**
   - `totalFinDefGraphHasCycle`: on `Fin (n + 1)`, zero undefined primitives forces `HasCycle`
     (constructive `#[]` via `Dao.Core.Kernel.Arithmetic.revisitsWithin` on an `(n + 2)`-node walk).
   - `acyclicFinDefGraphHasPrimitive`: contrapositive — every acyclic `FinDefGraph (n + 1)` leaves
     at least one undefined primitive (`∃ p, IsPrimitive ... p`).
   - `acyclicFinDefGraphWellFounded` and `acyclicFinDefGraphHasRank` (`Acyclic ↔ RankedDef`
     constructively on `FinDefGraph n`).
4. **Diagonal Self-Encoding Obstruction:**
   - `cantorSelfEncodingObstruction` (refining `Dao.Core.Kernel.Openness.gapUnsaid`) and
     `noTotalSelfTruthPredicate` (no negation-closed code space with `eval : Code → Code → Bool`
     internally computes its own diagonal truth predicate).
5. **Concrete Witnesses:**
   - `seedCycleGraph` (`World → Order → Pattern → World` on `Fin 3`): `seedCycleHasCycle` and
     `circularSystemNonUniqueValuation` (two distinct `Bool` valuations satisfying identical
     circular equations, instantiating `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`).
   - `groundedSeedGraph` (`Diff` primitive, `Order → Diff`, `World → Order`, `Pattern → Order`):
     `groundedSeedRanked`, `groundedSeedWellFounded`, `groundedSeedAcyclic`, and
     `groundedSeedUniqueFromDiff`.
   - `wenNativeStratumGraph` (4-stratum `形/名 → 体/面 → 理/律 → 验/证`):
     `wenNativeStratumRanked`, `wenNativeStratumWellFounded`, `wenNativeStratumAcyclic`.
-/

namespace Dao.Core.Structure.SelfReferenceBoundary

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Openness

universe u v

/-! ## 1. Definition Dependency Graphs, Reachability, Cycles & Stratification -/

/-- Directed definition-dependency graph on `Term`: `uses t u` means defining `t` directly
references `u`. -/
structure DefGraph (Term : Type u) where
  uses : Term → Term → Prop

/-- Finite boolean-matrix definition-dependency graph on `Fin n`. -/
structure FinDefGraph (n : Nat) where
  uses : Fin n → Fin n → Bool

/-- Embed a finite boolean dependency matrix into `DefGraph (Fin n)`. -/
def FinDefGraph.toDefGraph {n : Nat} (g : FinDefGraph n) : DefGraph (Fin n) where
  uses t u := g.uses t u = true

/-- A term `t` is an undefined primitive of `g` when its definition references no term. -/
def IsPrimitive {Term : Type u} (g : DefGraph Term) (t : Term) : Prop :=
  ∀ u, ¬ g.uses t u

/-- Non-empty transitive closure of `g.uses`: `DepReach g a b` means `a` depends (directly or
indirectly) on `b`. -/
inductive DepReach {Term : Type u} (g : DefGraph Term) : Term → Term → Prop where
  | single {a b : Term} : g.uses a b → DepReach g a b
  | step {a b c : Term} : g.uses a b → DepReach g b c → DepReach g a c

/-- `DepReach` is transitive. -/
theorem depReachTrans {Term : Type u} {g : DefGraph Term} {a b c : Term}
    (hab : DepReach g a b) (hbc : DepReach g b c) : DepReach g a c := by
  induction hab with
  | single h => exact DepReach.step h hbc
  | step h _ ih => exact DepReach.step h (ih hbc)

/-- `g` has a cycle (circular/self-referential dependency) when some term reaches itself in
at least one dependency step. -/
def HasCycle {Term : Type u} (g : DefGraph Term) : Prop :=
  ∃ t, DepReach g t t

/-- `g` is acyclic when it has no dependency cycles. -/
def Acyclic {Term : Type u} (g : DefGraph Term) : Prop :=
  ¬ HasCycle g

/-- `g` is well-founded when the reversed dependency relation (`u` precedes `t` whenever `t` uses
`u`) has no infinite descending dependency chains. -/
def WellFoundedDef {Term : Type u} (g : DefGraph Term) : Prop :=
  WellFounded (fun u t => g.uses t u)

/-- `g` admits a natural-number stratification when every dependency strictly lowers rank. -/
def RankedDef {Term : Type u} (g : DefGraph Term) : Prop :=
  ∃ rank : Term → Nat, ∀ t u, g.uses t u → rank u < rank t

/-! ## 2. Positive Half: Grounded Unique Determination -/

private theorem rankedAccOfLe {Term : Type u} {g : DefGraph Term} (rank : Term → Nat)
    (hRank : ∀ t u, g.uses t u → rank u < rank t) :
    ∀ k t, rank t ≤ k → Acc (fun u t => g.uses t u) t
  | 0, t, ht =>
    Acc.intro t fun u hUse =>
      absurd (Nat.lt_of_lt_of_le (hRank t u hUse) ht) (Nat.not_lt_zero _)
  | k + 1, t, ht =>
    Acc.intro t fun u hUse =>
      rankedAccOfLe rank hRank k u
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hRank t u hUse) ht))

/-- **Stratification Implies Well-Foundedness (`0` axioms):**
any natural-number rank strictly decreasing along dependencies yields `WellFoundedDef`. -/
@[pillar P4 construction]
theorem rankedImpliesWellFounded {Term : Type u} {g : DefGraph Term}
    (hRanked : RankedDef g) : WellFoundedDef g :=
  match hRanked with
  | ⟨rank, hRank⟩ =>
    WellFounded.intro fun t => rankedAccOfLe rank hRank (rank t) t (Nat.le_refl (rank t))

private theorem accNoSelfDepReach {Term : Type u} {g : DefGraph Term} :
    ∀ {t : Term}, Acc (fun u s => g.uses s u) t → ¬ DepReach g t t
  | _, .intro _ ih, hCycle =>
    match hCycle with
    | .single hSelf => accNoSelfDepReach (ih _ hSelf) (DepReach.single hSelf)
    | .step hStep hRest => accNoSelfDepReach (ih _ hStep) (depReachTrans hRest (DepReach.single hStep))

/-- **Well-Foundedness Implies Acyclicity (`0` axioms):**
proved constructively via `Acc.rec` without classical reasoning. -/
theorem wellFoundedImpliesAcyclic {Term : Type u} {g : DefGraph Term}
    (hwf : WellFoundedDef g) : Acyclic g :=
  fun ⟨t, hCycle⟩ => accNoSelfDepReach (hwf.apply t) hCycle

/-- **Stratification Implies Acyclicity (`0` axioms):**
every ranked definition graph is acyclic. -/
theorem rankedImpliesAcyclic {Term : Type u} {g : DefGraph Term}
    (hRanked : RankedDef g) : Acyclic g :=
  wellFoundedImpliesAcyclic (rankedImpliesWellFounded hRanked)

/-- Local semantic equations for `g` valued in `V`: each defined term's meaning depends only on
its direct dependencies `{ u : Term // g.uses t u }`, extensionally in `deps`. -/
structure DefSpec {Term : Type u} (g : DefGraph Term) (V : Type v) where
  eval : (t : Term) → ({ u : Term // g.uses t u } → V) → V
  congr : ∀ t (f₁ f₂ : { u : Term // g.uses t u } → V),
    (∀ u, f₁ u = f₂ u) → eval t f₁ = eval t f₂

/-- A valuation `val : Term → V` satisfies `spec` when every non-primitive term obeys its local
semantic equation. -/
def SatisfiesDefSpec {Term : Type u} {V : Type v} {g : DefGraph Term}
    (spec : DefSpec g V) (val : Term → V) : Prop :=
  ∀ t, ¬ IsPrimitive g t → val t = spec.eval t (fun u => val u.1)

private theorem accUniqueValuation {Term : Type u} {V : Type v} {g : DefGraph Term}
    (decPrim : ∀ t, Decidable (IsPrimitive g t))
    (spec : DefSpec g V) (val₁ val₂ : Term → V)
    (hSat₁ : SatisfiesDefSpec spec val₁) (hSat₂ : SatisfiesDefSpec spec val₂)
    (hPrim : ∀ p, IsPrimitive g p → val₁ p = val₂ p) :
    ∀ {t : Term}, Acc (fun u s => g.uses s u) t → val₁ t = val₂ t
  | t, .intro _ ih =>
    match decPrim t with
    | isTrue hp => hPrim t hp
    | isFalse hnp =>
      (hSat₁ t hnp).trans
        ((spec.congr t (fun u => val₁ u.1) (fun u => val₂ u.1)
            (fun u => accUniqueValuation decPrim spec val₁ val₂ hSat₁ hSat₂ hPrim (ih u.1 u.2))).trans
          (hSat₂ t hnp).symm)

/-- **Grounded Unique Determination (`wellFoundedUniqueValuation`, `0` axioms):**
on any well-founded definition graph (with decidable primitiveness), two valuations satisfying the
same local equations `DefSpec` and agreeing on all primitives agree everywhere. -/
@[pillar P4 construction]
theorem wellFoundedUniqueValuation {Term : Type u} {V : Type v} {g : DefGraph Term}
    (hwf : WellFoundedDef g) (decPrim : ∀ t, Decidable (IsPrimitive g t))
    (spec : DefSpec g V) (val₁ val₂ : Term → V)
    (hSat₁ : SatisfiesDefSpec spec val₁) (hSat₂ : SatisfiesDefSpec spec val₂)
    (hPrim : ∀ p, IsPrimitive g p → val₁ p = val₂ p) :
    ∀ t, val₁ t = val₂ t :=
  fun t => accUniqueValuation decPrim spec val₁ val₂ hSat₁ hSat₂ hPrim (hwf.apply t)

/-- **Constructive Valuation Existence (`wellFoundedExistsValuation`, `0` axioms):**
given any primitive assignment `primVal`, `WellFounded.fix` constructs a valuation satisfying
`DefSpec` on all non-primitive terms and matching `primVal` on all primitives. -/
theorem wellFoundedExistsValuation {Term : Type u} {V : Type v} {g : DefGraph Term}
    (hwf : WellFoundedDef g) (decPrim : ∀ t, Decidable (IsPrimitive g t))
    (spec : DefSpec g V) (primVal : Term → V) :
    ∃ val : Term → V, SatisfiesDefSpec spec val ∧ (∀ p, IsPrimitive g p → val p = primVal p) := by
  let step : (t : Term) → ((u : Term) → g.uses t u → V) → V :=
    fun t rec =>
      match decPrim t with
      | isTrue _ => primVal t
      | isFalse _ => spec.eval t (fun u => rec u.1 u.2)
  let val : Term → V := WellFounded.fix hwf step
  refine ⟨val, ?_, ?_⟩
  · intro t hnp
    have hEq : val t = step t (fun u _ => val u) := WellFounded.fix_eq hwf step t
    dsimp [step] at hEq
    cases hDec : decPrim t with
    | isTrue hp => exact absurd hp hnp
    | isFalse _ =>
      rw [hDec] at hEq
      exact hEq
  · intro p hp
    have hEq : val p = step p (fun u _ => val u) := WellFounded.fix_eq hwf step p
    dsimp [step] at hEq
    cases hDec : decPrim p with
    | isTrue _ =>
      rw [hDec] at hEq
      exact hEq
    | isFalse hnp => exact absurd hp hnp

/-! ## 3. Negative Half: Q2 Inevitability of Undefined Primitives or Circularity -/

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

private theorem lengthMap {α : Type u} {β : Type v} (f : α → β) :
    ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: ls => congrArg Nat.succ (lengthMap f ls)

private theorem finListLength : ∀ n : Nat, (finList n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ ((lengthMap Fin.succ (finList n)).trans (finListLength n))

private theorem memMapOfMem {α : Type u} {β : Type v} (f : α → β) :
    ∀ {l : List α} {a : α}, a ∈ l → f a ∈ l.map f
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ hMem => .tail _ (memMapOfMem f hMem)

private theorem memFinList : ∀ {n : Nat} (x : Fin n), x ∈ finList n
  | 0, x => absurd x.isLt (Nat.not_lt_zero _)
  | _ + 1, ⟨0, _⟩ => .head _
  | n + 1, ⟨k + 1, hk⟩ =>
    .tail _ (memMapOfMem Fin.succ (memFinList (n := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

private def findDepUpTo {n : Nat} (g : FinDefGraph n) (t : Fin n) :
    (k : Nat) → k ≤ n →
      PSum { u : Fin n // g.uses t u = true } (∀ u : Fin n, u.val < k → g.uses t u ≠ true)
  | 0, _ => PSum.inr fun u hu => absurd hu (Nat.not_lt_zero _)
  | k + 1, hk =>
    let u : Fin n := ⟨k, hk⟩
    match hUse : g.uses t u with
    | true => PSum.inl ⟨u, hUse⟩
    | false =>
      match findDepUpTo g t k (Nat.le_of_lt hk) with
      | PSum.inl witness => PSum.inl witness
      | PSum.inr allPrev =>
        PSum.inr fun v hv =>
          match Nat.lt_succ_iff_lt_or_eq.mp hv with
          | .inl hvLt => allPrev v hvLt
          | .inr hvEq => fun hTrue => by
            have hVu : v = u := Fin.ext hvEq
            rw [hVu, hUse] at hTrue
            cases hTrue

/-- Constructive decidability of `IsPrimitive` on any `FinDefGraph n` (`0` axioms). -/
def finDefGraphDecidableIsPrimitive {n : Nat} (g : FinDefGraph n) (t : Fin n) :
    Decidable (IsPrimitive g.toDefGraph t) :=
  match findDepUpTo g t n (Nat.le_refl n) with
  | PSum.inl ⟨u, hu⟩ => isFalse fun hPrim => hPrim u hu
  | PSum.inr allNone => isTrue fun u hu => allNone u u.isLt hu

private def chooseDep {n : Nat} (g : FinDefGraph n)
    (hTotal : ∀ x : Fin n, ∃ y : Fin n, g.uses x y = true) (x : Fin n) :
    { y : Fin n // g.uses x y = true } :=
  match findDepUpTo g x n (Nat.le_refl n) with
  | PSum.inl witness => witness
  | PSum.inr allNone =>
    False.elim <|
      match hTotal x with
      | ⟨y, hy⟩ => allNone y y.isLt hy

private def walkFrom {n : Nat} (step : Fin (n + 1) → Fin (n + 1)) : Nat → Fin (n + 1)
  | 0 => ⟨0, Nat.zero_lt_succ n⟩
  | k + 1 => step (walkFrom step k)

private theorem walkFromDepReach {n : Nat} {g : FinDefGraph (n + 1)}
    {step : Fin (n + 1) → Fin (n + 1)}
    (hStep : ∀ x, g.uses x (step x) = true) :
    ∀ d i, DepReach g.toDefGraph (walkFrom step i) (walkFrom step (i + d + 1))
  | 0, i => DepReach.single (hStep (walkFrom step i))
  | d + 1, i =>
    DepReach.step (hStep (walkFrom step i))
      (by
        have h := walkFromDepReach hStep d (i + 1)
        have hIdx : i + 1 + d + 1 = i + (d + 1) + 1 :=
          congrArg (· + 1) (Nat.add_right_comm i 1 d)
        rw [hIdx] at h
        exact h)

private theorem depReachWalkBounds {n : Nat} {g : FinDefGraph (n + 1)}
    {step : Fin (n + 1) → Fin (n + 1)}
    (hStep : ∀ x, g.uses x (step x) = true)
    {i j : Nat} (hLt : i < j) (hEq : walkFrom step i = walkFrom step j) :
    HasCycle g.toDefGraph := by
  have hDiff : ∃ d, j = i + d + 1 := by
    obtain ⟨d, hd⟩ := leDest hLt
    exact ⟨d, by rw [hd, Nat.add_right_comm i 1 d]⟩
  obtain ⟨d, hd⟩ := hDiff
  have hReach := walkFromDepReach hStep d i
  rw [← hd, ← hEq] at hReach
  exact ⟨walkFrom step i, hReach⟩

/-- **Q2 Core Negative Half (`totalFinDefGraphHasCycle`, P4 obstruction, `0` axioms):**
on any nonempty finite concept space `Fin (n + 1)`, if every concept depends on some concept (zero
undefined primitives), then circularity (`HasCycle`) is inevitable. Proved constructively via
`Arithmetic.revisitsWithin` on an `(n + 2)`-node walk. -/
@[pillar P4 obstruction]
theorem totalFinDefGraphHasCycle {n : Nat} (g : FinDefGraph (n + 1))
    (hTotal : ∀ x : Fin (n + 1), ∃ y : Fin (n + 1), g.uses x y = true) :
    HasCycle g.toDefGraph := by
  let next : Fin (n + 1) → Fin (n + 1) := fun x => (chooseDep g hTotal x).1
  have hStep : ∀ x, g.uses x (next x) = true := fun x => (chooseDep g hTotal x).2
  have hIn : ∀ m, m ≤ (finList (n + 1)).length → walkFrom next m ∈ finList (n + 1) :=
    fun m _ => memFinList (walkFrom next m)
  obtain ⟨i, j, hLt, _, hEq⟩ := revisitsWithin (finList (n + 1)) (walkFrom next) hIn
  exact depReachWalkBounds hStep hLt hEq

private def findPrimOrTotal {n : Nat} (g : FinDefGraph n) :
    (k : Nat) → k ≤ n →
      PSum { p : Fin n // IsPrimitive g.toDefGraph p }
        (∀ x : Fin n, x.val < k → ∃ y : Fin n, g.uses x y = true)
  | 0, _ => PSum.inr fun x hx => absurd hx (Nat.not_lt_zero _)
  | k + 1, hk =>
    let x : Fin n := ⟨k, hk⟩
    match findDepUpTo g x n (Nat.le_refl n) with
    | PSum.inr allNone => PSum.inl ⟨x, fun u hu => allNone u u.isLt hu⟩
    | PSum.inl ⟨y, hy⟩ =>
      match findPrimOrTotal g k (Nat.le_of_lt hk) with
      | PSum.inl found => PSum.inl found
      | PSum.inr allPrev =>
        PSum.inr fun z hz =>
          match Nat.lt_succ_iff_lt_or_eq.mp hz with
          | .inl hzLt => allPrev z hzLt
          | .inr hzEq => ⟨y, by
              have hZx : z = x := Fin.ext hzEq
              rw [hZx]
              exact hy⟩

/-- **Q2 Contrapositive (`acyclicFinDefGraphHasPrimitive`, `0` axioms):**
every acyclic `FinDefGraph (n + 1)` leaves at least one undefined primitive term. -/
theorem acyclicFinDefGraphHasPrimitive {n : Nat} (g : FinDefGraph (n + 1))
    (hAcyc : Acyclic g.toDefGraph) :
    ∃ p : Fin (n + 1), IsPrimitive g.toDefGraph p :=
  match findPrimOrTotal g (n + 1) (Nat.le_refl (n + 1)) with
  | PSum.inl ⟨p, hp⟩ => ⟨p, hp⟩
  | PSum.inr hTotal => False.elim (hAcyc (totalFinDefGraphHasCycle g fun x => hTotal x x.isLt))

private inductive DepWalk {Term : Type u} (g : DefGraph Term) : Term → Term → Nat → Prop where
  | single {a b : Term} : g.uses a b → DepWalk g a b 1
  | step {a b c : Term} {k : Nat} : g.uses a b → DepWalk g b c k → DepWalk g a c (k + 1)

private def ChainOn {Term : Type u} (g : DefGraph Term) : List Term → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => g.uses a b ∧ ChainOn g (b :: rest)

private def listAt {α : Type u} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: as, k + 1, d => listAt as k d

private theorem chainOnDepReach {Term : Type u} {g : DefGraph Term} :
    ∀ {l : List Term} {i j : Nat} {d : Term},
      ChainOn g l → i < j → j < l.length → DepReach g (listAt l i d) (listAt l j d)
  | [], _, _, _, hChain, _, _ => False.elim hChain
  | [_], _, _, _, _, hLt, hLen =>
    False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hLt (Nat.le_of_lt_succ hLen)))
  | _ :: _ :: _, 0, 0, _, _, hLt, _ => False.elim (Nat.lt_irrefl 0 hLt)
  | _ :: _ :: _, 0, 1, _, ⟨hab, _⟩, _, _ => DepReach.single hab
  | _ :: b :: rest, 0, j + 2, d, ⟨hab, hRest⟩, _, hLen =>
    DepReach.step hab
      (chainOnDepReach (l := b :: rest) (i := 0) (j := j + 1) (d := d)
        hRest (Nat.zero_lt_succ j) (Nat.lt_of_succ_lt_succ hLen))
  | _ :: b :: rest, i + 1, j + 1, d, ⟨_, hRest⟩, hLt, hLen =>
    chainOnDepReach (l := b :: rest) (i := i) (j := j) (d := d)
      hRest (Nat.lt_of_succ_lt_succ hLt) (Nat.lt_of_succ_lt_succ hLen)

private theorem depWalkExistsChain {Term : Type u} {g : DefGraph Term} {a b : Term} {k : Nat}
    (w : DepWalk g a b k) :
    ∃ l : List Term, l.length = k + 1 ∧ (∃ rest, l = a :: rest) ∧ ChainOn g l := by
  induction w with
  | @single x y hab => exact ⟨[x, y], rfl, ⟨[y], rfl⟩, hab, trivial⟩
  | @step x y _ m hxy _ ih =>
    obtain ⟨l, hLen, ⟨rest, rfl⟩, hChain⟩ := ih
    exact ⟨x :: y :: rest, congrArg Nat.succ hLen, ⟨y :: rest, rfl⟩, hxy, hChain⟩

private theorem acyclicFinDepWalkBound {n : Nat} {g : FinDefGraph n}
    (hAcyc : Acyclic g.toDefGraph) :
    ∀ {a b : Fin n} {k : Nat}, DepWalk g.toDefGraph a b k → k ≤ n := by
  intro a b k w
  cases Nat.lt_or_ge n k with
  | inr hk => exact hk
  | inl hnk =>
    exfalso
    obtain ⟨l, hLen, _, hChain⟩ := depWalkExistsChain w
    have hIn : ∀ m, m ≤ (finList n).length → listAt l m a ∈ finList n :=
      fun m _ => memFinList (listAt l m a)
    obtain ⟨i, j, hLt, hjLe, hEq⟩ := revisitsWithin (finList n) (fun m => listAt l m a) hIn
    have hjLeN : j ≤ n := by
      rw [finListLength] at hjLe
      exact hjLe
    have hjLtLen : j < l.length := by
      rw [hLen]
      exact Nat.lt_succ_of_le (Nat.le_trans hjLeN (Nat.le_of_lt hnk))
    have hCycle := chainOnDepReach (g := g.toDefGraph) (d := a) hChain hLt hjLtLen
    rw [← hEq] at hCycle
    exact hAcyc ⟨listAt l i a, hCycle⟩

private theorem accOfRem {n : Nat} {g : FinDefGraph n} :
    ∀ rem (t : Fin n),
      (∀ {s : Fin n} {k : Nat}, DepWalk g.toDefGraph t s k → k ≤ rem) →
      Acc (fun u s => g.uses s u = true) t
  | 0, t, hBudget =>
    Acc.intro t fun _ hUse =>
      absurd (hBudget (DepWalk.single hUse)) (Nat.not_succ_le_zero 0)
  | rem + 1, t, hBudget =>
    Acc.intro t fun u hUse =>
      accOfRem rem u fun w => Nat.le_of_succ_le_succ (hBudget (DepWalk.step hUse w))

/-- Every acyclic `FinDefGraph n` is constructively well-founded (`0` axioms). -/
theorem acyclicFinDefGraphWellFounded {n : Nat} (g : FinDefGraph n)
    (hAcyc : Acyclic g.toDefGraph) : WellFoundedDef g.toDefGraph :=
  WellFounded.intro fun t => accOfRem n t (fun w => acyclicFinDepWalkBound hAcyc w)

private def natMax : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => natMax a b + 1

private theorem natMaxLeLeft : ∀ a b : Nat, a ≤ natMax a b
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl _
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeLeft a b)

private theorem natMaxLeRight : ∀ a b : Nat, b ≤ natMax a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeRight a b)

private def stepFinMax (b : Bool) (acc : Nat) (f : b = true → Nat) : Nat :=
  match b with
  | true => natMax acc (f rfl + 1)
  | false => acc

private theorem stepFinMaxLeAcc (b : Bool) (acc : Nat) (f : b = true → Nat) :
    acc ≤ stepFinMax b acc f :=
  match b with
  | true => natMaxLeLeft acc (f rfl + 1)
  | false => Nat.le_refl acc

private theorem stepFinMaxGe (b : Bool) (acc : Nat) (f : b = true → Nat) (hb : b = true) :
    f hb + 1 ≤ stepFinMax b acc f := by
  cases hb
  exact natMaxLeRight acc (f rfl + 1)

private def foldFinMax {n : Nat} (g : FinDefGraph n) (t : Fin n)
    (rec : (u : Fin n) → g.uses t u = true → Nat) :
    (k : Nat) → k ≤ n → Nat → Nat
  | 0, _, acc => acc
  | k + 1, hk, acc =>
    let u : Fin n := ⟨k, hk⟩
    let nextAcc := stepFinMax (g.uses t u) acc (fun hUse => rec u hUse)
    foldFinMax g t rec k (Nat.le_of_lt hk) nextAcc

private theorem foldFinMaxLeAcc {n : Nat} (g : FinDefGraph n) (t : Fin n)
    (rec : (u : Fin n) → g.uses t u = true → Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : Nat), acc ≤ foldFinMax g t rec k hk acc
  | 0, _, acc => Nat.le_refl acc
  | k + 1, hk, acc =>
    Nat.le_trans
      (stepFinMaxLeAcc (g.uses t ⟨k, hk⟩) acc (fun hUse => rec ⟨k, hk⟩ hUse))
      (foldFinMaxLeAcc g t rec k (Nat.le_of_lt hk) _)

private theorem foldFinMaxGe {n : Nat} (g : FinDefGraph n) (t : Fin n)
    (rec : (u : Fin n) → g.uses t u = true → Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : Nat) (u : Fin n),
      u.val < k → (hu : g.uses t u = true) → rec u hu + 1 ≤ foldFinMax g t rec k hk acc
  | 0, _, _, u, huLt, _ => absurd huLt (Nat.not_lt_zero _)
  | k + 1, hk, acc, u, huLt, hu =>
    match Nat.lt_succ_iff_lt_or_eq.mp huLt with
    | .inl hLt =>
      foldFinMaxGe g t rec k (Nat.le_of_lt hk) _ u hLt hu
    | .inr hEq => by
      have hUk : (⟨k, hk⟩ : Fin n) = u := Fin.ext hEq.symm
      cases hUk
      exact Nat.le_trans
        (stepFinMaxGe (g.uses t ⟨k, hk⟩) acc (fun hUse => rec ⟨k, hk⟩ hUse) hu)
        (foldFinMaxLeAcc g t rec k (Nat.le_of_lt hk) _)

/-- **Finite Stratification Equivalence (`acyclicFinDefGraphHasRank`, `0` axioms):**
on `FinDefGraph n`, acyclicity is constructively equivalent to natural-number rank stratification
(`Acyclic ↔ RankedDef`). -/
@[pillar P4 construction]
theorem acyclicFinDefGraphHasRank {n : Nat} (g : FinDefGraph n) :
    Acyclic g.toDefGraph ↔ RankedDef g.toDefGraph := by
  refine ⟨fun hAcyc => ?_, rankedImpliesAcyclic⟩
  have hwf : WellFoundedDef g.toDefGraph := acyclicFinDefGraphWellFounded g hAcyc
  let step : (t : Fin n) → ((u : Fin n) → g.uses t u = true → Nat) → Nat :=
    fun t rec => foldFinMax g t rec n (Nat.le_refl n) 0
  let rank : Fin n → Nat := WellFounded.fix hwf step
  refine ⟨rank, fun t u hUse => ?_⟩
  have hEq : rank t = step t (fun v _ => rank v) := WellFounded.fix_eq hwf step t
  rw [hEq]
  exact foldFinMaxGe g t (fun v _ => rank v) n (Nat.le_refl n) 0 u u.isLt hUse

/-! ## 4. Diagonal Self-Encoding Obstruction -/

/-- **Lawvere / Cantor Self-Encoding Obstruction (`cantorSelfEncodingObstruction`, P4 obstruction,
`0` axioms):**
for any code space `Code` with self-evaluation `eval : Code → Code → Bool` and any
fixed-point-free boolean shift `f : Bool → Bool`, no code `c : Code` computes `fun x => f (eval x x)`.
Refines `Dao.Core.Kernel.Openness.gapUnsaid`. -/
@[pillar P4 obstruction, refines Dao.Core.Kernel.Openness.gapUnsaid]
theorem cantorSelfEncodingObstruction {Code : Type u} (eval : Code → Code → Bool)
    (f : Bool → Bool) (hMoves : ∀ b : Bool, b ≠ f b) :
    ¬ ∃ c : Code, ∀ x : Code, eval c x = f (eval x x) :=
  Dao.Core.Kernel.Openness.gapUnsaid (same := Eq) hMoves eval

private theorem boolNeNot : ∀ b : Bool, b ≠ !b
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

/-- **No Internal Total Self-Truth Predicate (`noTotalSelfTruthPredicate`, P4 obstruction,
`0` axioms):**
if a code space `(Code, eval)` is closed under pointwise negation (`∀ c, ∃ nc, ∀ x, eval nc x =
!(eval c x)`), no code `t : Code` internally computes the diagonal self-truth predicate
`fun x => eval x x`. -/
@[pillar P4 obstruction]
theorem noTotalSelfTruthPredicate {Code : Type u} (eval : Code → Code → Bool)
    (hNeg : ∀ c : Code, ∃ nc : Code, ∀ x : Code, eval nc x = !(eval c x)) :
    ¬ ∃ t : Code, ∀ x : Code, eval t x = eval x x := by
  rintro ⟨t, ht⟩
  obtain ⟨nt, hnt⟩ := hNeg t
  have hDiag : ∀ x : Code, eval nt x = !(eval x x) := fun x =>
    (hnt x).trans (congrArg Bool.not (ht x))
  exact cantorSelfEncodingObstruction eval Bool.not boolNeNot ⟨nt, hDiag⟩

/-! ## 5. Concrete Witnesses: Seed Cycle, Grounded Seed & `Wen` Native Strata -/

/-- Term index `world` (`0`) in the 3-node seed cycle `World → Order → Pattern → World`. -/
def seedWorld : Fin 3 := ⟨0, by decide⟩

/-- Term index `order` (`1`) in the 3-node seed cycle. -/
def seedOrder : Fin 3 := ⟨1, by decide⟩

/-- Term index `pattern` (`2`) in the 3-node seed cycle. -/
def seedPattern : Fin 3 := ⟨2, by decide⟩

/-- **Seed Cycle Graph (`World → Order → Pattern → World` on `Fin 3`):**
models *A World of Possibility* L21 when `world`, `order`, and `pattern` are each defined via the
next without an undefined primitive. -/
def seedCycleGraph : FinDefGraph 3 where
  uses t u := decide ((t.val + 1) % 3 = u.val)

private def fin3Rec {C : Fin 3 → Sort u}
    (c0 : C seedWorld) (c1 : C seedOrder) (c2 : C seedPattern) : ∀ t : Fin 3, C t
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2
  | ⟨k + 3, hk⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

/-- `seedCycleGraph` has no undefined primitives and exhibits a 3-step dependency cycle (`0` axioms). -/
theorem seedCycleHasCycle :
    (∀ t : Fin 3, ¬ IsPrimitive seedCycleGraph.toDefGraph t) ∧
    HasCycle seedCycleGraph.toDefGraph := by
  refine ⟨fin3Rec (C := fun t => ¬ IsPrimitive seedCycleGraph.toDefGraph t)
    (fun h => h seedOrder rfl)
    (fun h => h seedPattern rfl)
    (fun h => h seedWorld rfl),
    ⟨seedWorld, ?_⟩⟩
  have hWO : seedCycleGraph.toDefGraph.uses seedWorld seedOrder := rfl
  have hOP : seedCycleGraph.toDefGraph.uses seedOrder seedPattern := rfl
  have hPW : seedCycleGraph.toDefGraph.uses seedPattern seedWorld := rfl
  exact DepReach.step hWO (DepReach.step hOP (DepReach.single hPW))

/-- Circular local semantic equations on `seedCycleGraph` (`World = Order = Pattern = World`). -/
def seedCycleSpec : DefSpec seedCycleGraph.toDefGraph Bool where
  eval := fin3Rec
    (fun deps => deps ⟨seedOrder, rfl⟩)
    (fun deps => deps ⟨seedPattern, rfl⟩)
    (fun deps => deps ⟨seedWorld, rfl⟩)
  congr := fin3Rec
    (fun _ _ hEq => hEq ⟨seedOrder, rfl⟩)
    (fun _ _ hEq => hEq ⟨seedPattern, rfl⟩)
    (fun _ _ hEq => hEq ⟨seedWorld, rfl⟩)

private theorem constantSatisfiesSeedCycleSpec (b : Bool) :
    SatisfiesDefSpec seedCycleSpec (fun _ => b) :=
  fun t _ =>
    fin3Rec (C := fun s => b = seedCycleSpec.eval s (fun _ => b)) rfl rfl rfl t

/-- **Circular System Non-Unique Valuation (`circularSystemNonUniqueValuation`, `0` axioms):**
circular equations admit two distinct `Bool` valuations (`false` vs. `true` everywhere), making the
specification `ParamIndep` over `Bool` and linking circularity directly to
`Boundaries.ParamIndep.notEntails` (`独 ⊭`). -/
theorem circularSystemNonUniqueValuation :
    ∃ (val₁ val₂ : Fin 3 → Bool),
      SatisfiesDefSpec seedCycleSpec val₁ ∧
      SatisfiesDefSpec seedCycleSpec val₂ ∧
      val₁ seedWorld ≠ val₂ seedWorld ∧
      let circularLaw : Unit → Bool → Prop := fun _ v => SatisfiesDefSpec seedCycleSpec (fun _ => v)
      ParamIndep circularLaw ∧
      (∀ (Target : Bool → Prop) {v₀ : Bool}, ¬ Target v₀ →
        ¬ (∀ u v, circularLaw u v → Target v)) := by
  refine ⟨fun _ => false, fun _ => true, constantSatisfiesSeedCycleSpec false,
    constantSatisfiesSeedCycleSpec true, by decide, ?_, ?_⟩
  · intro _ _ v' _
    exact constantSatisfiesSeedCycleSpec v'
  · intro Target v₀ hFails hEntails
    have hInd : ParamIndep (fun (_ : Unit) (v : Bool) => SatisfiesDefSpec seedCycleSpec (fun _ => v)) :=
      fun _ _ v' _ => constantSatisfiesSeedCycleSpec v'
    exact hInd.notEntails hEntails hFails (d := ()) (constantSatisfiesSeedCycleSpec false)

/-- Term index `diff` (`0`, primitive) in `groundedSeedGraph`. -/
def groundedDiff : Fin 4 := ⟨0, by decide⟩

/-- Term index `order` (`1`) in `groundedSeedGraph`. -/
def groundedOrder : Fin 4 := ⟨1, by decide⟩

/-- Term index `world` (`2`) in `groundedSeedGraph`. -/
def groundedWorld : Fin 4 := ⟨2, by decide⟩

/-- Term index `pattern` (`3`) in `groundedSeedGraph`. -/
def groundedPattern : Fin 4 := ⟨3, by decide⟩

/-- **Grounded Seed Graph (`Diff` primitive, `Order → Diff`, `World → Order`, `Pattern → Order`):**
restores acyclicity and stratification by leaving `Diff` as the unique undefined primitive. -/
def groundedSeedGraph : FinDefGraph 4 where
  uses t u :=
    (decide (t.val = 1) && decide (u.val = 0)) ||
    (decide (t.val = 2) && decide (u.val = 1)) ||
    (decide (t.val = 3) && decide (u.val = 1))

/-- `groundedDiff` is the sole primitive of `groundedSeedGraph`. -/
theorem groundedDiffIsPrimitive : IsPrimitive groundedSeedGraph.toDefGraph groundedDiff := by
  intro u hu
  match u with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact Bool.noConfusion hu
  | ⟨k + 4, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 k) hk)

/-- `groundedSeedGraph` is stratified (`RankedDef`, `0` axioms). -/
theorem groundedSeedRanked : RankedDef groundedSeedGraph.toDefGraph := by
  refine ⟨fun t => t.val, fun t u hUse => ?_⟩
  match t, u with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ => exact Bool.noConfusion hUse
  | ⟨1, _⟩, ⟨0, _⟩ => exact Nat.zero_lt_one
  | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ => exact Bool.noConfusion hUse
  | ⟨2, _⟩, ⟨0, _⟩ => exact Bool.noConfusion hUse
  | ⟨2, _⟩, ⟨1, _⟩ => exact Nat.lt_succ_self 1
  | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ => exact Bool.noConfusion hUse
  | ⟨3, _⟩, ⟨0, _⟩ => exact Bool.noConfusion hUse
  | ⟨3, _⟩, ⟨1, _⟩ => exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact Bool.noConfusion hUse
  | ⟨k + 4, hk⟩, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 k) hk)
  | _, ⟨k + 4, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 k) hk)

/-- `groundedSeedGraph` is well-founded (`0` axioms). -/
theorem groundedSeedWellFounded : WellFoundedDef groundedSeedGraph.toDefGraph :=
  rankedImpliesWellFounded groundedSeedRanked

/-- `groundedSeedGraph` is acyclic (`0` axioms). -/
theorem groundedSeedAcyclic : Acyclic groundedSeedGraph.toDefGraph :=
  rankedImpliesAcyclic groundedSeedRanked

private theorem fin4Cases {P : Fin 4 → Prop}
    (h0 : P groundedDiff) (h1 : P groundedOrder) (h2 : P groundedWorld) (h3 : P groundedPattern) :
    ∀ t : Fin 4, P t
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨k + 4, hk⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 k) hk)

/-- **Grounded Seed Unique Determination (`groundedSeedUniqueFromDiff`, `0` axioms):**
for any value type `V` and any local semantic specification `DefSpec` over `groundedSeedGraph`,
agreement on `Diff` alone uniquely determines `Order`, `World`, and `Pattern`. -/
theorem groundedSeedUniqueFromDiff {V : Type v} (spec : DefSpec groundedSeedGraph.toDefGraph V)
    (val₁ val₂ : Fin 4 → V)
    (hSat₁ : SatisfiesDefSpec spec val₁) (hSat₂ : SatisfiesDefSpec spec val₂)
    (hDiff : val₁ groundedDiff = val₂ groundedDiff) :
    ∀ t : Fin 4, val₁ t = val₂ t := by
  apply wellFoundedUniqueValuation groundedSeedWellFounded
    (finDefGraphDecidableIsPrimitive groundedSeedGraph) spec val₁ val₂ hSat₁ hSat₂
  exact fin4Cases
    (fun _ => hDiff)
    (fun hp => False.elim (hp groundedDiff rfl))
    (fun hp => False.elim (hp groundedOrder rfl))
    (fun hp => False.elim (hp groundedOrder rfl))

/-- Stratum 0 (`形/名`): syntax & primitive names. -/
def wenXingMing : Fin 4 := ⟨0, by decide⟩

/-- Stratum 1 (`体/面`): structure & module facets. -/
def wenTiMian : Fin 4 := ⟨1, by decide⟩

/-- Stratum 2 (`理/律`): laws & theorems. -/
def wenLiLv : Fin 4 := ⟨2, by decide⟩

/-- Stratum 3 (`验/证`): verification & certificates. -/
def wenYanZheng : Fin 4 := ⟨3, by decide⟩

/-- **`Wen` Native 4-Stratum Graph (`形/名 → 体/面 → 理/律 → 验/证`):**
each stratum may reference strictly lower strata (`u.val < t.val`), keeping `形/名` as the sole
primitive base. -/
def wenNativeStratumGraph : FinDefGraph 4 where
  uses t u := decide (u.val < t.val)

/-- `形/名` (`wenXingMing`) is primitive in `wenNativeStratumGraph` (`0` axioms). -/
theorem wenXingMingIsPrimitive : IsPrimitive wenNativeStratumGraph.toDefGraph wenXingMing := by
  intro u hu
  match u with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact Bool.noConfusion hu
  | ⟨k + 4, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 k) hk)

/-- `wenNativeStratumGraph` admits strict rank stratification (`RankedDef`, `0` axioms). -/
theorem wenNativeStratumRanked : RankedDef wenNativeStratumGraph.toDefGraph :=
  ⟨fun t => t.val, fun _ _ hUse => of_decide_eq_true hUse⟩

/-- `wenNativeStratumGraph` is well-founded (`WellFoundedDef`, `0` axioms). -/
theorem wenNativeStratumWellFounded : WellFoundedDef wenNativeStratumGraph.toDefGraph :=
  rankedImpliesWellFounded wenNativeStratumRanked

/-- `wenNativeStratumGraph` is acyclic (`Acyclic`, `0` axioms). -/
theorem wenNativeStratumAcyclic : Acyclic wenNativeStratumGraph.toDefGraph :=
  rankedImpliesAcyclic wenNativeStratumRanked

end Dao.Core.Structure.SelfReferenceBoundary
