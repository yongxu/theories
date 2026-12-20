import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines

set_option genInjectivity false

/-!
# Anti-Ranking Preorders, Pigeonhole & Cycle Closure (`Dao.Core.Structure.OrderAndCycles`)

**Proved inside this model:** Universal anti-ranking (`Preorder`, `TotalPreorder`, `totalRefutesCrossedRelations`, `totalSafeIffNested`), `BoundedRankChain.stabilizes`, finite pigeonhole (`natPigeonholeBounded`), `EdgeReach` cycle closure, and coprime `(2, 3)` phase collision.

**External assumptions & scope (`DE-30`):** Pure discrete order/combinatorial results over finite or bounded-rank carriers.

**Contract:** `#[]` strict `Init`-only | `Tier 1 Spine`
-/

namespace Dao.Core.Structure.OrderAndCycles

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines

universe u v w z q v₂ w₂ x

/-! ## 2. 4-Line Universal Anti-Ranking Mother Theorem -/

/-- Preorder on a carrier `S`. -/
structure Preorder (S : Type u) where
  le : S → S → Prop
  refl : ∀ s, le s s
  trans : ∀ {a b c}, le a b → le b c → le a c

/-- Total preorder on a carrier `S`. -/
structure TotalPreorder (S : Type u) where
  le : S → S → Prop
  refl : ∀ s, le s s
  trans : ∀ {a b c}, le a b → le b c → le a c
  total : ∀ s t, le s t ∨ le t s

/-- `le` is safe for `live` when moving up in `le` preserves liveness in every context. -/
def SafeOrder {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ∀ x y, le x y → ∀ ctx, live ctx x → live ctx y

/-- All contextual liveness profiles are linearly nested under `ContextDominates`. -/
def NestedProfiles {C : Type u} {S : Type v} (live : C → S → Prop) : Prop :=
  ∀ s t, ContextDominates live s t ∨ ContextDominates live t s

/-- **4-Line Universal Anti-Ranking Mother Theorem (P3 obstruction, `0` axioms):**
whenever two contexts `c, d` cross on states `a, b`, NO total relation `le` preserves liveness
uniformly across contexts. -/
@[pillar P3 obstruction]
theorem totalRefutesCrossedRelations {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) :=
  fun hSafe => match hTotal a b with
    | .inl hAB => hCnB (hSafe a b hAB c hCA)
    | .inr hBA => hDnA (hSafe b a hBA d hDB)

theorem totalSafeIffNested {C : Type u} {S : Type v} (live : C → S → Prop) :
    (∃ P : TotalPreorder S, SafeOrder live P.le) ↔ NestedProfiles live :=
  ⟨fun ⟨P, hSafe⟩ s t => match P.total s t with
     | .inl hST => .inl (fun c hc => hSafe s t hST c hc)
     | .inr hTS => .inr (fun c hc => hSafe t s hTS c hc),
   fun hNest =>
     ⟨{ le := ContextDominates live
        refl := fun _ _ h => h
        trans := fun h1 h2 c hc => h2 c (h1 c hc)
        total := hNest },
      fun _ _ hDom ctx hs => hDom ctx hs⟩⟩

def UpwardClosed {V : Type u} (P : TotalPreorder V) (Cert : V → V → Prop) : Prop :=
  ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Cert x1 y1 → Cert x2 y2

/-- Monotone scalar collapse (`0` axioms): derived directly from `totalRefutesCrossedRelations`. -/
theorem monotoneScalarCollapse {α : Type u} {V : Type v}
    (P : TotalPreorder V) (Viab : α → α → Prop)
    {a b : α} (hComp : Viab a b) (hCloneA : ¬ Viab a a) (hCloneB : ¬ Viab b b)
    (J : α → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y)) :=
  fun ⟨hCompC, hSoundC⟩ =>
    totalRefutesCrossedRelations
      (C := α ⊕ α) (S := α)
      (fun ctx x => Sum.elim (fun y => Viab x y) (fun y => Viab y x) ctx)
      (fun x y => P.le (J x) (J y))
      (fun x y => P.total (J x) (J y))
      (c := Sum.inl b) (d := Sum.inr a) (a := a) (b := b)
      hComp hCloneB hComp hCloneA
      (fun x y hxy ctx => match ctx with
        | .inl z => fun hxz =>
            hSoundC y z (hUp (J x) (J y) (J z) (J z) hxy (P.refl (J z)) (hCompC x z hxz))
        | .inr z => fun hzx =>
            hSoundC z y (hUp (J z) (J z) (J x) (J y) (P.refl (J z)) hxy (hCompC z x hzx)))

theorem monotoneAggregatorCloneDominates {α : Type u} {V : Type v} {W : Type w}
    (P : TotalPreorder V) (Q : Preorder W) (G : V → V → W)
    (hMono : ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Q.le (G x1 y1) (G x2 y2))
    (J : α → V) (a b : α) :
    Q.le (G (J a) (J b)) (G (J a) (J a)) ∨ Q.le (G (J a) (J b)) (G (J b) (J b)) :=
  match P.total (J a) (J b) with
  | .inl hAB => .inr (hMono (J a) (J b) (J b) (J b) hAB (P.refl (J b)))
  | .inr hBA => .inl (hMono (J a) (J a) (J b) (J a) (P.refl (J a)) hBA)

/-! ## 3. Universal Bounded-Rank Stabilization (`BoundedRankChain.stabilizes`) -/

/-- A weakly ascending `Nat`-valued chain bounded above by `N`. -/
structure BoundedRankChain (N : Nat) where
  rank : Nat → Nat
  mono : ∀ k, rank k ≤ rank (k + 1)
  bound : ∀ k, rank k ≤ N

theorem witnessedRankSteadyOrGrown {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat}
    (hBound : ∀ j m, G j m → m ≤ N)
    (hStep : ∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1))
    {c : Nat} (hStart : G 0 c) :
    ∀ j : Nat, (∃ k, k + c ≤ N ∧ Steady k) ∨ G j (c + j)
  | 0 => .inr hStart
  | j + 1 =>
    match witnessedRankSteadyOrGrown hBound hStep hStart j with
    | .inl hFound => .inl hFound
    | .inr hG =>
      match hStep j (c + j) hG with
      | .inl hSteady =>
        .inl ⟨j, Nat.le_trans (Nat.le_of_eq (Nat.add_comm j c)) (hBound j (c + j) hG), hSteady⟩
      | .inr hNext => .inr hNext

theorem witnessedRankStabilizes {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat}
    (hBound : ∀ j m, G j m → m ≤ N)
    (hStep : ∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1))
    {c : Nat} (hStart : G 0 c) :
    ∃ k, k + c ≤ N ∧ Steady k :=
  match witnessedRankSteadyOrGrown hBound hStep hStart (N + 1) with
  | .inl hFound => hFound
  | .inr hG =>
    absurd (Nat.le_trans (Nat.le_add_left (N + 1) c) (hBound (N + 1) (c + (N + 1)) hG))
      (Nat.not_succ_le_self N)

theorem monotoneChainStabilizesWithin (f : Nat → Nat) (N : Nat)
    (hMono : ∀ k, f k ≤ f (k + 1)) (hBound : ∀ k, f k ≤ N) :
    ∀ (s j : Nat), N - f j ≤ s → ∃ k, k ≤ j + s ∧ f k = f (k + 1) :=
  fun _ j hs =>
    match witnessedRankStabilizes (G := fun i m => m ≤ f (j + i))
        (Steady := fun i => f (j + i) = f (j + i + 1)) (N := N)
        (fun i _ hLe => Nat.le_trans hLe (hBound (j + i)))
        (fun i _ hLe => match Nat.eq_or_lt_of_le (hMono (j + i)) with
          | .inl hEq => .inl hEq
          | .inr hLt => .inr (Nat.lt_of_le_of_lt hLe hLt))
        (Nat.le_refl (f j)) with
    | ⟨d, hdLe, hdEq⟩ =>
      have hSlack : d ≤ N - f j :=
        leSubOfAddLe (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (f j) d)) hdLe)
      ⟨j + d, Nat.add_le_add_left (Nat.le_trans hSlack hs) j, hdEq⟩

theorem BoundedRankChain.stabilizesWithinSlack {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N - C.rank 0 ∧ C.rank k = C.rank (k + 1) :=
  match monotoneChainStabilizesWithin C.rank N C.mono C.bound (N - C.rank 0) 0 (Nat.le_refl _) with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.zero_add (N - C.rank 0) ▸ hkLe, hkEq⟩

theorem BoundedRankChain.stabilizes {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N ∧ C.rank k = C.rank (k + 1) :=
  match C.stabilizesWithinSlack with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.le_trans hkLe (Nat.sub_le N (C.rank 0)), hkEq⟩

theorem BoundedRankChain.stabilizesPred {N : Nat} (C : BoundedRankChain N)
    (hPos : 1 ≤ C.rank 0) :
    ∃ k, k ≤ N - 1 ∧ C.rank k = C.rank (k + 1) :=
  match C.stabilizesWithinSlack with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.le_trans hkLe (subAntitone N hPos), hkEq⟩

theorem BoundedRankChain.strictAscentLowerBound {N : Nat} (C : BoundedRankChain N) :
    ∀ L : Nat, (∀ k, k < L → C.rank k < C.rank (k + 1)) → C.rank 0 + L ≤ C.rank L
  | 0, _ => Nat.le_refl (C.rank 0)
  | L + 1, hStrict =>
    have ih := C.strictAscentLowerBound L
      (fun k hk => hStrict k (Nat.lt_trans hk (Nat.lt_succ_self L)))
    Nat.le_trans (Nat.succ_le_succ ih) (hStrict L (Nat.lt_succ_self L))

theorem BoundedRankChain.strictAscentLengthLe {N : Nat} (C : BoundedRankChain N)
    {L : Nat} (hStrict : ∀ k, k < L → C.rank k < C.rank (k + 1)) :
    L ≤ N :=
  Nat.le_trans (Nat.le_add_left L (C.rank 0))
    (Nat.le_trans (C.strictAscentLowerBound L hStrict) (C.bound L))

theorem antitoneLeZero (f : Nat → Nat) (hAnti : ∀ k, f (k + 1) ≤ f k) :
    ∀ k : Nat, f k ≤ f 0
  | 0 => Nat.le_refl (f 0)
  | k + 1 => Nat.le_trans (hAnti k) (antitoneLeZero f hAnti k)

theorem antitoneChainStabilizes (f : Nat → Nat) (hAnti : ∀ k, f (k + 1) ≤ f k) :
    ∃ k, k ≤ f 0 ∧ f (k + 1) = f k :=
  let C : BoundedRankChain (f 0) :=
    { rank := fun k => f 0 - f k
      mono := fun k => subAntitone (f 0) (hAnti k)
      bound := fun k => Nat.sub_le (f 0) (f k) }
  match C.stabilizes with
  | ⟨k, hkLe, hkEq⟩ =>
    have hLeK : f k ≤ f 0 := antitoneLeZero f hAnti k
    have hLeNext : f (k + 1) ≤ f 0 := antitoneLeZero f hAnti (k + 1)
    have hSum : f (k + 1) + (f 0 - f k) = f k + (f 0 - f k) :=
      calc f (k + 1) + (f 0 - f k)
          = f (k + 1) + (f 0 - f (k + 1)) := congrArg (f (k + 1) + ·) hkEq
        _ = f 0 := addSubOfLe hLeNext
        _ = f k + (f 0 - f k) := (addSubOfLe hLeK).symm
    ⟨k, hkLe, addRightCancel (f 0 - f k) hSum⟩

/-! ## 4. Finite Pigeonhole, Cycles & Coprime `(2, 3)` Phase Collision -/

/-- Pairwise non-alike `Nat`-indexed readings cannot all match elements of a finite list `stock`. -/
theorem stockUnheld {B : Type u} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'') :
    ∀ (stock : List B) (d : Nat → B),
      (∀ m n, m < n → ¬ same (d m) (d n)) →
      ¬ ∀ n, ∃ b, b ∈ stock ∧ same b (d n)
  | [], _, _, hCov => match hCov 0 with | ⟨_, hb, _⟩ => nomatch hb
  | a :: rest, d, hDiff, hCov =>
    have notBoth : ¬ ((∃ k, same a (d (k + k))) ∧ (∃ m, same a (d (m + m + 1)))) :=
      fun ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ =>
        have hAlike : same (d (k + k)) (d (m + m + 1)) :=
          hTrans _ _ _ (hSymm _ _ hk) hm
        match Nat.lt_or_gt_of_ne (twoNeOdd k m) with
        | .inl hlt => hDiff _ _ hlt hAlike
        | .inr hgt => hDiff _ _ hgt (hSymm _ _ hAlike)
    have evens : ¬ (∃ k, same a (d (k + k))) → False := fun hNone =>
      stockUnheld hSymm hTrans rest (fun n => d (n + n))
        (fun _ _ hlt => hDiff _ _ (Nat.add_lt_add hlt hlt))
        (fun n => match hCov (n + n) with
          | ⟨b, hb, hSame⟩ => match memConsCases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    have odds : ¬ (∃ m, same a (d (m + m + 1))) → False := fun hNone =>
      stockUnheld hSymm hTrans rest (fun n => d (n + n + 1))
        (fun _ _ hlt => hDiff _ _ (Nat.succ_lt_succ (Nat.add_lt_add hlt hlt)))
        (fun n => match hCov (n + n + 1) with
          | ⟨b, hb, hSame⟩ => match memConsCases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    evens (fun e => odds (fun o => notBoth ⟨e, o⟩))

theorem indexedStockUnheld {A : Type u} {B : Type v} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (L : Nat) (r : Nat → A → B) (d : Nat → A → B)
    (hDiff : ∀ m n, m < n → ¬ ∀ x, same (d m x) (d n x)) :
    ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (r i x) (d n x) :=
  fun hCov =>
    stockUnheld (B := A → B) (same := fun g h => ∀ x, same (g x) (h x))
      (fun _ _ h x => hSymm _ _ (h x))
      (fun _ _ _ h1 h2 x => hTrans _ _ _ (h1 x) (h2 x))
      ((upto L).map r) d hDiff
      (fun n => match hCov n with
        | ⟨i, hi, hr⟩ => ⟨r i, memMapOf (memUpto hi), hr⟩)

theorem noInjectiveIntoShorterList {α : Type u} {β : Type v}
    {xs : List α} {ys : List β} (hDist : Distinct xs) (f : α → β)
    (hCover : ∀ x, x ∈ xs → f x ∈ ys)
    (hInj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y)
    (hShort : ys.length < xs.length) : False :=
  Nat.not_le_of_gt hShort
    (lengthLeOfMatched (S := fun x b => f x = b) hDist
      (fun x hx => ⟨f x, hCover x hx, rfl⟩)
      (fun x y _ hx hy hfx hfy => hInj x y hx hy (hfx.trans hfy.symm)))

theorem cardLowerBoundOfPairwiseSep {α : Type u} {β : Type v} {R : α → α → Prop}
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    {xs : List α} {ys : List β} (hSep : DistinctUnder R xs) (q : α → β)
    (hCover : ∀ x, x ∈ xs → q x ∈ ys)
    (hSound : ∀ x y, x ∈ xs → y ∈ xs → q x = q y → R x y) :
    xs.length ≤ ys.length :=
  lengthLeOfMatched (S := fun x b => q x = b)
    (distinctOfDistinctUnder hRefl hSep)
    (fun x hx => ⟨q x, hCover x hx, rfl⟩)
    (fun x y _ hx hy hqx hqy =>
      eqOfRelOfDistinctUnder hSymm hSep x y hx hy (hSound x y hx hy (hqx.trans hqy.symm)))

/-- Constructive `0`-axiom bounded `Nat` pigeonhole (`J : {0..M} → {0..M-1}` collides). -/
theorem natPigeonholeBounded (M : Nat) (J : Nat → Nat)
    (hBound : ∀ i, i ≤ M → J i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ J i = J j :=
  have hLen : (upto M).length = M := uptoLength M
  match revisitsWithin (upto M) J
      (fun n hn => memUpto (hBound n (hLen ▸ hn))) with
  | ⟨i, j, hlt, hle, hEq⟩ => ⟨i, j, hlt, hLen ▸ hle, hEq⟩

/-- Positive-length reachability along an unlabeled relation `R`. -/
inductive EdgeReach {α : Type u} (R : α → α → Prop) : α → α → Prop
  | one {a b : α} : R a b → EdgeReach R a b
  | more {a b c : α} : R a b → EdgeReach R b c → EdgeReach R a c

theorem EdgeReach.trans {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : EdgeReach R a b) (q : EdgeReach R b c) : EdgeReach R a c :=
  match p with
  | .one r => .more r q
  | .more r rest => .more r (rest.trans q)

theorem EdgeReach.headStep {α : Type u} {R : α → α → Prop} {a b : α} :
    EdgeReach R a b → ∃ y, R a y
  | .one r => ⟨b, r⟩
  | .more r _ => ⟨_, r⟩

theorem EdgeReach.lastStep {α : Type u} {R : α → α → Prop} {a b : α} :
    EdgeReach R a b → R a b ∨ ∃ y, EdgeReach R a y ∧ R y b
  | .one r => .inl r
  | .more r rest => match rest.lastStep with
    | .inl r' => .inr ⟨_, .one r, r'⟩
    | .inr ⟨y, p, r'⟩ => .inr ⟨y, .more r p, r'⟩

/-- `Observation.WriteReach G` coincides with `Composition.EdgeReach G.edge` (`0` axioms). -/
theorem writeReachIffEdgeReach {V : Type u} (G : WriteGraph V) (a b : V) :
    WriteReach G a b ↔ EdgeReach G.edge a b := by
  constructor
  · intro h
    induction h with
    | one hEdge => exact EdgeReach.one hEdge
    | more hEdge _ ih => exact EdgeReach.more hEdge ih
  · intro h
    induction h with
    | one hEdge => exact WriteReach.one hEdge
    | more hEdge _ ih => exact WriteReach.more hEdge ih

/-- `Persistence.relClosure R` coincides with reflexive closure of `Composition.EdgeReach R`
(`0` axioms). -/
theorem relClosureIffEqOrEdgeReach {α : Type u} (R : α → α → Prop) (x y : α) :
    relClosure R x y ↔ x = y ∨ EdgeReach R x y := by
  constructor
  · intro hClos
    exact hClos (fun z => x = z ∨ EdgeReach R x z)
      (fun _ h _ huv => match h with
        | .inl hEq => Or.inr (EdgeReach.one (hEq ▸ huv))
        | .inr hReach => Or.inr (EdgeReach.trans hReach (EdgeReach.one huv)))
      (Or.inl rfl)
  · intro h
    cases h with
    | inl hEq => exact hEq ▸ relClosureRefl R x
    | inr hReach =>
      induction hReach with
      | one huv => exact relClosureStep huv
      | more huv _ ih => exact relClosureTrans (relClosureStep huv) ih

def StepIn {α : Type u} (xs : List α) (R : α → α → Prop) (a b : α) : Prop :=
  a ∈ xs ∧ b ∈ xs ∧ R a b

def PathIn {α : Type u} (xs : List α) (R : α → α → Prop) : α → α → Prop :=
  EdgeReach (StepIn xs R)

def HasPredecessors {α : Type u} (xs : List α) (R : α → α → Prop) : Prop :=
  ∀ x, x ∈ xs → ∃ y, y ∈ xs ∧ R y x

theorem existsPredChain {α : Type u} {xs : List α} {R : α → α → Prop}
    (hPred : HasPredecessors xs R) (x : α) (hx : x ∈ xs) :
    ∀ N : Nat, ∃ g : Nat → α, g 0 = x ∧ (∀ n, n ≤ N → g n ∈ xs) ∧
      (∀ n, n < N → StepIn xs R (g (n + 1)) (g n))
  | 0 => ⟨fun _ => x, rfl, fun _ _ => hx, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | N + 1 =>
    match existsPredChain hPred x hx N with
    | ⟨g, hg0, hgMem, hgStep⟩ =>
      match hPred (g N) (hgMem N (Nat.le_refl N)) with
      | ⟨y, hyMem, hyR⟩ =>
        ⟨fun k => if k = N + 1 then y else g k,
         (iteNeg' (fun h => Nat.noConfusion h)).trans hg0,
         fun n hn => match Nat.eq_or_lt_of_le hn with
           | .inl hEq =>
             Eq.subst (motive := fun z => z ∈ xs) (itePos' hEq).symm hyMem
           | .inr hLt =>
             Eq.subst (motive := fun z => z ∈ xs) (iteNeg' (Nat.ne_of_lt hLt)).symm
               (hgMem n (Nat.le_of_lt_succ hLt)),
         fun n hn => match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with
           | .inl hEq =>
             have h1 : (if n + 1 = N + 1 then y else g (n + 1)) = y :=
               itePos' (congrArg Nat.succ hEq)
             have h0 : (if n = N + 1 then y else g n) = g N :=
               (iteNeg' (Nat.ne_of_lt hn)).trans (congrArg g hEq)
             Eq.subst (motive := fun z => StepIn xs R z (if n = N + 1 then y else g n)) h1.symm
               (Eq.subst (motive := fun z => StepIn xs R y z) h0.symm
                 ⟨hyMem, hgMem N (Nat.le_refl N), hyR⟩)
           | .inr hLt =>
             have h1 : (if n + 1 = N + 1 then y else g (n + 1)) = g (n + 1) :=
               iteNeg' (Nat.ne_of_lt (Nat.succ_lt_succ hLt))
             have h0 : (if n = N + 1 then y else g n) = g n :=
               iteNeg' (Nat.ne_of_lt hn)
             Eq.subst (motive := fun z => StepIn xs R z (if n = N + 1 then y else g n)) h1.symm
               (Eq.subst (motive := fun z => StepIn xs R (g (n + 1)) z) h0.symm
                 (hgStep n hLt))⟩

theorem reachOfBackChain {α : Type u} {xs : List α} {R : α → α → Prop}
    {g : Nat → α} {N : Nat}
    (hgStep : ∀ n, n < N → StepIn xs R (g (n + 1)) (g n)) :
    ∀ d k, k + (d + 1) ≤ N → PathIn xs R (g (k + (d + 1))) (g k)
  | 0, k, hle => .one (hgStep k hle)
  | d + 1, k, hle =>
    have hlt : k + (d + 1) < N :=
      Nat.lt_of_lt_of_le
        ((Nat.add_assoc k (d + 1) 1) ▸ Nat.lt_succ_self (k + (d + 1)))
        ((Nat.add_assoc k (d + 1) 1) ▸ hle)
    have hTail : PathIn xs R (g (k + (d + 1))) (g k) :=
      reachOfBackChain hgStep d k (Nat.le_of_lt hlt)
    have hStep : StepIn xs R (g (k + (d + 1 + 1))) (g (k + (d + 1))) :=
      (Nat.add_assoc k (d + 1) 1) ▸ hgStep (k + (d + 1)) hlt
    EdgeReach.more hStep hTail

theorem hasPredecessorsIffReachedFromCycle {α : Type u} {xs : List α} {R : α → α → Prop} :
    HasPredecessors xs R ↔ ∀ x, x ∈ xs → ∃ c, PathIn xs R c c ∧ PathIn xs R c x := by
  constructor
  · intro hPred x hx
    obtain ⟨g, hg0, hgMem, hgStep⟩ := existsPredChain hPred x hx xs.length
    obtain ⟨i, j, hlt, hle, hEq⟩ := revisitsWithin xs g hgMem
    obtain ⟨d, hj⟩ := gapOfLt hlt
    have hLoop : PathIn xs R (g i) (g i) :=
      Eq.subst (motive := fun z => PathIn xs R z (g i))
        (hEq.trans (congrArg g hj)).symm
        (reachOfBackChain hgStep d i (hj ▸ hle))
    cases i with
    | zero => exact ⟨g 0, hLoop, hg0 ▸ hLoop⟩
    | succ i' =>
      have hiLe : 0 + (i' + 1) ≤ xs.length :=
        (Nat.zero_add (i' + 1)).symm ▸ Nat.le_trans (Nat.le_of_lt hlt) hle
      have hReach : PathIn xs R (g (i' + 1)) x :=
        hg0 ▸ (Nat.zero_add (i' + 1)) ▸ reachOfBackChain hgStep i' 0 hiLe
      exact ⟨g (i' + 1), hLoop, hReach⟩
  · intro hReached x hx
    obtain ⟨c, _, path⟩ := hReached x hx
    match path.lastStep with
    | .inl edge => exact ⟨c, edge.1, edge.2.2⟩
    | .inr ⟨y, _, edge⟩ => exact ⟨y, edge.1, edge.2.2⟩

theorem existsCycleIffNonempty {α : Type u} {xs : List α} {R : α → α → Prop}
    (predecessors : HasPredecessors xs R) :
    (∃ c, PathIn xs R c c) ↔ xs ≠ [] := by
  constructor
  · intro ⟨_, loop⟩ empty
    obtain ⟨_, edge⟩ := loop.headStep
    exact notMemNil (empty ▸ edge.1)
  · intro nonempty
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons head _ =>
      obtain ⟨c, loop, _⟩ := hasPredecessorsIffReachedFromCycle.mp predecessors head (.head _)
      exact ⟨c, loop⟩

theorem cycleHasDistinctPredecessor {α : Type u} {xs : List α} {R : α → α → Prop}
    {x : α} (noSelf : ¬ R x x) (loop : PathIn xs R x x) :
    ∃ y, y ∈ xs ∧ y ≠ x ∧ R y x ∧ PathIn xs R x y := by
  match loop.lastStep with
  | .inl edge => exact absurd edge.2.2 noSelf
  | .inr ⟨y, path, edge⟩ =>
    exact ⟨y, edge.1, fun same => noSelf (same ▸ edge.2.2), edge.2.2, path⟩

theorem singletonHasPredecessorsIff {α : Type u} {R : α → α → Prop} (x : α) :
    HasPredecessors [x] R ↔ R x x :=
  ⟨fun predecessors => match predecessors x (.head _) with
    | ⟨_, listed, edge⟩ => memSingletonIff.mp listed ▸ edge,
   fun self _ listed => ⟨x, .head _, (memSingletonIff.mp listed).symm ▸ self⟩⟩

private theorem mulLtMulOfPosRight {a b c : Nat} (hlt : a < b) (hc : 0 < c) : a * c < b * c := by
  obtain ⟨d, hd⟩ := gapOfLt hlt
  have hPos : 0 < (d + 1) * c := by
    have h1 : 0 < d * c + c := Nat.lt_of_lt_of_le hc (Nat.le_add_left c (d * c))
    exact (Nat.succ_mul d c).symm ▸ h1
  have hEq : b * c = a * c + (d + 1) * c := by
    rw [hd, addMulSplit]
  exact hEq ▸ Nat.lt_add_of_pos_right hPos

def shiftRemoving (r v : Nat) : Nat :=
  match Nat.decLt v r with
  | .isTrue _ => v
  | .isFalse _ => v - 1

theorem shiftRemovingOfLt {r v : Nat} (hlt : v < r) : shiftRemoving r v = v := by
  unfold shiftRemoving
  cases h : Nat.decLt v r with
  | isTrue _ => rfl
  | isFalse hge => exact absurd hlt hge

theorem shiftRemovingOfGe {r v : Nat} (hge : r ≤ v) : shiftRemoving r v = v - 1 := by
  unfold shiftRemoving
  cases h : Nat.decLt v r with
  | isTrue hlt => exact absurd (Nat.lt_of_lt_of_le hlt hge) (Nat.lt_irrefl v)
  | isFalse _ => rfl

theorem surjectiveOfInjOnLt (q : Nat) (f : Nat → Nat)
    (hBound : ∀ k, k < q → f k < q)
    (hInj : ∀ a b, a < q → b < q → f a = f b → a = b)
    (r : Nat) (hr : r < q) :
    ∃ k, k < q ∧ f k = r := by
  cases q with
  | zero => exact absurd hr (Nat.not_lt_zero r)
  | succ m =>
    have hDec : ∀ t, f t ≠ r ∨ f t = r := fun t =>
      match decEq (f t) r with
      | .isTrue hEq => .inr hEq
      | .isFalse hNe => .inl hNe
    match firstOfDecided hDec m with
    | .inr ⟨k, hkLe, hkEq, _⟩ => exact ⟨k, Nat.lt_succ_of_le hkLe, hkEq⟩
    | .inl hMiss =>
      let h : Nat → Nat := fun k => shiftRemoving r (f k)
      have hLess : ∀ i, i ≤ m → h i < m := by
        intro i hi
        have hiLt : i < m + 1 := Nat.lt_succ_of_le hi
        have hfi : f i < m + 1 := hBound i hiLt
        have hne : f i ≠ r := hMiss i hi
        match Nat.lt_or_ge (f i) r with
        | .inl hlt =>
          have heq : h i = f i := shiftRemovingOfLt hlt
          exact Eq.subst (motive := fun z => z < m) heq.symm
            (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hr))
        | .inr hge =>
          have heq : h i = f i - 1 := shiftRemovingOfGe hge
          have hgt : r < f i := match Nat.eq_or_lt_of_le hge with
            | .inl hEq => absurd hEq.symm hne
            | .inr hgt => hgt
          have hpos : 1 ≤ f i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hgt)
          have hltM : f i - 1 < m :=
            Nat.lt_of_succ_lt_succ (Eq.subst (motive := fun z => z < m + 1)
              (subAddCancel hpos).symm hfi)
          exact Eq.subst (motive := fun z => z < m) heq.symm hltM
      match natPigeonholeBounded m h hLess with
      | ⟨i, j, hij, hjLe, hEq⟩ =>
        have hiLe : i ≤ m := Nat.le_trans (Nat.le_of_lt hij) hjLe
        have hiLt : i < m + 1 := Nat.lt_succ_of_le hiLe
        have hjLt : j < m + 1 := Nat.lt_succ_of_le hjLe
        have hfiNe : f i ≠ r := hMiss i hiLe
        have hfjNe : f j ≠ r := hMiss j hjLe
        have hfeq : f i = f j :=
          match Nat.lt_or_ge (f i) r, Nat.lt_or_ge (f j) r with
          | .inl hiR, .inl hjR =>
            ((shiftRemovingOfLt hiR).symm.trans hEq).trans (shiftRemovingOfLt hjR)
          | .inl hiR, .inr hjGe =>
            have hjGt : r < f j := match Nat.eq_or_lt_of_le hjGe with
              | .inl hEq => absurd hEq.symm hfjNe
              | .inr hgt => hgt
            have hle : r ≤ f j - 1 :=
              leSubOfAddLe (Nat.add_comm r 1 ▸ Nat.succ_le_of_lt hjGt)
            have hfiEq : f i = f j - 1 :=
              ((shiftRemovingOfLt hiR).symm.trans hEq).trans (shiftRemovingOfGe hjGe)
            absurd (Nat.lt_of_lt_of_le hiR (hfiEq ▸ hle)) (Nat.lt_irrefl (f i))
          | .inr hiGe, .inl hjR =>
            have hiGt : r < f i := match Nat.eq_or_lt_of_le hiGe with
              | .inl hEq => absurd hEq.symm hfiNe
              | .inr hgt => hgt
            have hle : r ≤ f i - 1 :=
              leSubOfAddLe (Nat.add_comm r 1 ▸ Nat.succ_le_of_lt hiGt)
            have hfjEq : f j = f i - 1 :=
              ((shiftRemovingOfLt hjR).symm.trans hEq.symm).trans (shiftRemovingOfGe hiGe)
            absurd (Nat.lt_of_lt_of_le hjR (hfjEq ▸ hle)) (Nat.lt_irrefl (f j))
          | .inr hiGe, .inr hjGe =>
            have hiGt : r < f i := match Nat.eq_or_lt_of_le hiGe with
              | .inl hEq => absurd hEq.symm hfiNe
              | .inr hgt => hgt
            have hjGt : r < f j := match Nat.eq_or_lt_of_le hjGe with
              | .inl hEq => absurd hEq.symm hfjNe
              | .inr hgt => hgt
            have hiPos : 1 ≤ f i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hiGt)
            have hjPos : 1 ≤ f j := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hjGt)
            have hSubEq : f i - 1 = f j - 1 :=
              ((shiftRemovingOfGe hiGe).symm.trans hEq).trans (shiftRemovingOfGe hjGe)
            ((subAddCancel hiPos).symm.trans (congrArg (· + 1) hSubEq)).trans
              (subAddCancel hjPos)
        exact absurd (hInj i j hiLt hjLt hfeq) (Nat.ne_of_lt hij)

def BezoutCoprime (p q : Nat) : Prop :=
  ∃ x y : Nat, x * p = y * q + 1 ∨ y * q = x * p + 1

def euclidGcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match a, b with
    | 0, b => b
    | a, 0 => a
    | a + 1, b + 1 =>
      match Nat.decLe (a + 1) (b + 1) with
      | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)

theorem bezoutEuclidGcd :
    ∀ (fuel a b : Nat), a + b ≤ fuel →
      ∃ x y : Nat,
        x * a = y * b + euclidGcd fuel a b ∨
        y * b = x * a + euclidGcd fuel a b
  | 0, a, b, hle =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (leOfAddLeRight hle)
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero (leOfAddLeLeft hle)
    ⟨0, 0, .inl (by subst ha0; subst hb0; rfl)⟩
  | fuel + 1, 0, b, _ =>
    ⟨0, 1, .inr (by
      show 1 * b = 0 * 0 + b
      rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add])⟩
  | fuel + 1, a + 1, 0, _ =>
    ⟨1, 0, .inl (by
      show 1 * (a + 1) = 0 * 0 + (a + 1)
      rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add])⟩
  | fuel + 1, a + 1, b + 1, hle => by
    change ∃ x y : Nat,
      x * (a + 1) = y * (b + 1) +
        (match Nat.decLe (a + 1) (b + 1) with
          | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
          | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) ∨
      y * (b + 1) = x * (a + 1) +
        (match Nat.decLe (a + 1) (b + 1) with
          | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
          | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1))
    cases h : Nat.decLe (a + 1) (b + 1) with
    | isTrue hAB =>
      have hSub : (a + 1) + ((b + 1) - (a + 1)) ≤ fuel := by
        have hEq : (a + 1) + ((b + 1) - (a + 1)) = b + 1 := addSubOfLe hAB
        have hLt : b + 1 < (a + 1) + (b + 1) :=
          Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add (b + 1)).symm)
            (Nat.add_lt_add_right (Nat.zero_lt_succ a) (b + 1))
        exact Nat.le_of_lt_succ
          (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le hLt hle))
      match bezoutEuclidGcd fuel (a + 1) ((b + 1) - (a + 1)) hSub with
      | ⟨x, y, .inl hEq⟩ =>
        refine ⟨x + y, y, .inl ?_⟩
        have hb : (b + 1) = (b + 1) - (a + 1) + (a + 1) := (subAddCancel hAB).symm
        calc (x + y) * (a + 1)
            = x * (a + 1) + y * (a + 1) := addMulSplit x y (a + 1)
          _ = (y * ((b + 1) - (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1))) + y * (a + 1) :=
              congrArg (· + y * (a + 1)) hEq
          _ = (y * ((b + 1) - (a + 1)) + y * (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              Nat.add_right_comm _ _ _
          _ = y * ((b + 1) - (a + 1) + (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (· + _) (mulAddNat y _ _).symm
          _ = y * (b + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (fun k => y * k + _) hb.symm
      | ⟨x, y, .inr hEq⟩ =>
        refine ⟨x + y, y, .inr ?_⟩
        have hb : (b + 1) = (b + 1) - (a + 1) + (a + 1) := (subAddCancel hAB).symm
        calc y * (b + 1)
            = y * ((b + 1) - (a + 1) + (a + 1)) := congrArg (y * ·) hb
          _ = y * ((b + 1) - (a + 1)) + y * (a + 1) := mulAddNat y _ _
          _ = (x * (a + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1))) + y * (a + 1) :=
              congrArg (· + y * (a + 1)) hEq
          _ = (x * (a + 1) + y * (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              Nat.add_right_comm _ _ _
          _ = (x + y) * (a + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (· + _) (addMulSplit x y (a + 1)).symm
    | isFalse hNotAB =>
      have hBA : b + 1 ≤ a + 1 := Nat.le_of_lt (Nat.gt_of_not_le hNotAB)
      have hSub : ((a + 1) - (b + 1)) + (b + 1) ≤ fuel := by
        have hEq : ((a + 1) - (b + 1)) + (b + 1) = a + 1 := subAddCancel hBA
        have hLt : a + 1 < (a + 1) + (b + 1) :=
          Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_zero (a + 1)).symm)
            (Nat.add_lt_add_left (Nat.zero_lt_succ b) (a + 1))
        exact Nat.le_of_lt_succ
          (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le hLt hle))
      match bezoutEuclidGcd fuel ((a + 1) - (b + 1)) (b + 1) hSub with
      | ⟨x, y, .inl hEq⟩ =>
        refine ⟨x, y + x, .inl ?_⟩
        have ha : (a + 1) = (a + 1) - (b + 1) + (b + 1) := (subAddCancel hBA).symm
        calc x * (a + 1)
            = x * ((a + 1) - (b + 1) + (b + 1)) := congrArg (x * ·) ha
          _ = x * ((a + 1) - (b + 1)) + x * (b + 1) := mulAddNat x _ _
          _ = (y * (b + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) + x * (b + 1) :=
              congrArg (· + x * (b + 1)) hEq
          _ = (y * (b + 1) + x * (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              Nat.add_right_comm _ _ _
          _ = (y + x) * (b + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (· + _) (addMulSplit y x (b + 1)).symm
      | ⟨x, y, .inr hEq⟩ =>
        refine ⟨x, y + x, .inr ?_⟩
        have ha : (a + 1) = (a + 1) - (b + 1) + (b + 1) := (subAddCancel hBA).symm
        calc (y + x) * (b + 1)
            = y * (b + 1) + x * (b + 1) := addMulSplit y x (b + 1)
          _ = (x * ((a + 1) - (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) + x * (b + 1) :=
              congrArg (· + x * (b + 1)) hEq
          _ = (x * ((a + 1) - (b + 1)) + x * (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              Nat.add_right_comm _ _ _
          _ = x * ((a + 1) - (b + 1) + (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (· + _) (mulAddNat x _ _).symm
          _ = x * (a + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (fun k => x * k + _) ha.symm

theorem bezoutCoprimeOfEuclidGcdOne {p q : Nat} (h : euclidGcd (p + q) p q = 1) :
    BezoutCoprime p q :=
  match bezoutEuclidGcd (p + q) p q (Nat.le_refl (p + q)) with
  | ⟨x, y, hBez⟩ => ⟨x, y, h ▸ hBez⟩

theorem dvdOfBezoutCoprimeMul {p q k : Nat} (hCop : BezoutCoprime p q)
    (hDvd : ∃ m, k * p = m * q) : ∃ c, k = c * q := by
  rcases hDvd with ⟨m, hm⟩
  rcases hCop with ⟨x, y, hBez | hBez⟩
  · have hEq : (k * y) * q + k = (x * m) * q :=
      calc (k * y) * q + k
          = k * (y * q) + k * 1 := by rw [mulAssocNat, Nat.mul_one]
        _ = k * (y * q + 1) := (mulAddNat k _ _).symm
        _ = k * (x * p) := congrArg (k * ·) hBez.symm
        _ = x * (k * p) := mulTurn k x p
        _ = x * (m * q) := congrArg (x * ·) hm
        _ = (x * m) * q := (mulAssocNat x m q).symm
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at hEq
      exact ⟨0, hEq⟩
    | succ q' =>
      have hLe : k * y ≤ x * m := by
        match Nat.lt_or_ge (x * m) (k * y) with
        | .inr hge => exact hge
        | .inl hlt =>
          have hStrict : (x * m) * (q' + 1) < (k * y) * (q' + 1) :=
            mulLtMulOfPosRight hlt (Nat.zero_lt_succ q')
          have hLe2 : (k * y) * (q' + 1) ≤ (x * m) * (q' + 1) :=
            hEq ▸ Nat.le_add_right _ k
          exact absurd (Nat.lt_of_lt_of_le hStrict hLe2) (Nat.lt_irrefl _)
      refine ⟨x * m - k * y, ?_⟩
      have hAdd : (k * y) * (q' + 1) + k = (k * y) * (q' + 1) + (x * m - k * y) * (q' + 1) :=
        calc (k * y) * (q' + 1) + k
            = (x * m) * (q' + 1) := hEq
          _ = (k * y + (x * m - k * y)) * (q' + 1) :=
              congrArg (· * (q' + 1)) (addSubOfLe hLe).symm
          _ = (k * y) * (q' + 1) + (x * m - k * y) * (q' + 1) := addMulSplit _ _ (q' + 1)
      exact addLeftCancel hAdd
  · have hEq : (x * m) * q + k = (k * y) * q :=
      calc (x * m) * q + k
          = x * (m * q) + k := congrArg (· + k) (mulAssocNat x m q)
        _ = x * (k * p) + k := congrArg (fun z => x * z + k) hm.symm
        _ = k * (x * p) + k * 1 := by rw [mulTurn x k p, Nat.mul_one]
        _ = k * (x * p + 1) := (mulAddNat k _ _).symm
        _ = k * (y * q) := congrArg (k * ·) hBez.symm
        _ = (k * y) * q := (mulAssocNat k y q).symm
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at hEq
      exact ⟨0, hEq⟩
    | succ q' =>
      have hLe : x * m ≤ k * y := by
        match Nat.lt_or_ge (k * y) (x * m) with
        | .inr hge => exact hge
        | .inl hlt =>
          have hStrict : (k * y) * (q' + 1) < (x * m) * (q' + 1) :=
            mulLtMulOfPosRight hlt (Nat.zero_lt_succ q')
          have hLe2 : (x * m) * (q' + 1) ≤ (k * y) * (q' + 1) :=
            hEq ▸ Nat.le_add_right _ k
          exact absurd (Nat.lt_of_lt_of_le hStrict hLe2) (Nat.lt_irrefl _)
      refine ⟨k * y - x * m, ?_⟩
      have hAdd : (x * m) * (q' + 1) + k = (x * m) * (q' + 1) + (k * y - x * m) * (q' + 1) :=
        calc (x * m) * (q' + 1) + k
            = (k * y) * (q' + 1) := hEq
          _ = (x * m + (k * y - x * m)) * (q' + 1) :=
              congrArg (· * (q' + 1)) (addSubOfLe hLe).symm
          _ = (x * m) * (q' + 1) + (k * y - x * m) * (q' + 1) := addMulSplit _ _ (q' + 1)
      exact addLeftCancel hAdd

/-- General Coprime Phase-Hit / Chinese Remainder Theorem (`0` axioms, `Init`-only). -/
theorem coprimePhaseHit {p q : Nat} (hCop : BezoutCoprime p q)
    {r₁ r₂ : Nat} (hr₁ : r₁ < p) (hr₂ : r₂ < q) :
    (∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂) ∧
    (∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂) := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂
  let f : Nat → Nat := fun k => (k * p + r₁) % q
  have hfBound : ∀ k, k < q → f k < q := fun k _ => (divModDecomp hq _).2
  have hfInj : ∀ a b, a < q → b < q → f a = f b → a = b := by
    intro a b ha hb hEq
    have aux : ∀ x y, x < y → y < q → f x = f y → False := by
      intro x y hlt hy hxy
      have hle : x * p + r₁ ≤ y * p + r₁ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.le_of_lt hlt)) r₁
      obtain ⟨m, hm⟩ := diffEqMulOfModEq hq hle hxy
      have hDiff : (y * p + r₁) - (x * p + r₁) = (y - x) * p := by
        have h1 : (y * p + r₁) - (x * p + r₁) + (x * p + r₁) = (y - x) * p + (x * p + r₁) :=
          calc (y * p + r₁) - (x * p + r₁) + (x * p + r₁)
              = y * p + r₁ := subAddCancel hle
            _ = ((y - x) * p + x * p) + r₁ := by
                rw [← subMulNat (Nat.le_of_lt hlt) p,
                  subAddCancel (Nat.mul_le_mul_right p (Nat.le_of_lt hlt))]
            _ = (y - x) * p + (x * p + r₁) := Nat.add_assoc _ _ _
        exact addRightCancel (x * p + r₁) h1
      have hMul : (y - x) * p = m * q := hDiff.symm.trans hm
      obtain ⟨c, hc⟩ := dvdOfBezoutCoprimeMul hCop ⟨m, hMul⟩
      have hpos : 0 < y - x := subPosOfLt hlt
      cases c with
      | zero =>
        rw [Nat.zero_mul] at hc
        exact absurd (hc ▸ hpos) (Nat.lt_irrefl 0)
      | succ c' =>
        have hqLe : q ≤ y - x := by
          rw [hc, Nat.succ_mul]
          exact Nat.le_add_left q (c' * q)
        have hltQ : y - x < q := Nat.lt_of_le_of_lt (Nat.sub_le y x) hy
        exact absurd (Nat.lt_of_le_of_lt hqLe hltQ) (Nat.lt_irrefl q)
    match Nat.lt_or_ge a b with
    | .inl hlt => exact False.elim (aux a b hlt hb hEq)
    | .inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | .inl hBA => exact hBA.symm
      | .inr hgt => exact False.elim (aux b a hgt ha hEq.symm)
  have hExist : ∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂ := by
    match surjectiveOfInjOnLt q f hfBound hfInj r₂ hr₂ with
    | ⟨k, hk, hfk⟩ =>
      refine ⟨k * p + r₁, ?_, ?_, hfk⟩
      · have h1 : k * p + r₁ < k * p + p := Nat.add_lt_add_left hr₁ (k * p)
        have h2 : k * p + p = (k + 1) * p := (Nat.succ_mul k p).symm
        have h3 : (k + 1) * p ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hk)
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_comm q p ▸ h3)
      · exact (modMulAddSelf hp r₁ k).trans (modEqSelfOfLt hp hr₁)
  have hUniq : ∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ hmp hmq
    have aux : ∀ x y, x < y → y < p * q → x % p = y % p → x % q = y % q → False := by
      intro x y hlt hy hxp hxq
      obtain ⟨a, ha⟩ := diffEqMulOfModEq hp (Nat.le_of_lt hlt) hxp
      obtain ⟨b, hb⟩ := diffEqMulOfModEq hq (Nat.le_of_lt hlt) hxq
      obtain ⟨c, hc⟩ := dvdOfBezoutCoprimeMul hCop ⟨b, ha.symm.trans hb⟩
      have hDiff : y - x = c * (q * p) :=
        calc y - x = a * p := ha
          _ = (c * q) * p := congrArg (· * p) hc
          _ = c * (q * p) := mulAssocNat c q p
      have hpos : 0 < y - x := subPosOfLt hlt
      cases c with
      | zero =>
        rw [Nat.zero_mul] at hDiff
        exact absurd (hDiff ▸ hpos) (Nat.lt_irrefl 0)
      | succ c' =>
        have hpqLe : p * q ≤ y - x := by
          rw [hDiff, Nat.succ_mul, Nat.mul_comm q p]
          exact Nat.le_add_left (p * q) (c' * (p * q))
        have hltPQ : y - x < p * q := Nat.lt_of_le_of_lt (Nat.sub_le y x) hy
        exact absurd (Nat.lt_of_le_of_lt hpqLe hltPQ) (Nat.lt_irrefl (p * q))
    match Nat.lt_or_ge t₁ t₂ with
    | .inl hlt => exact False.elim (aux t₁ t₂ hlt ht₂ hmp hmq)
    | .inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | .inl hEq => exact hEq.symm
      | .inr hgt => exact False.elim (aux t₂ t₁ hgt ht₁ hmp.symm hmq.symm)
  exact ⟨hExist, hUniq⟩

/-- Single-slot schedule hits `x` within every window of `a` consecutive steps. -/
def WithinWindow {X : Type u} (s : Nat → X) (x : X) (a : Nat) : Prop :=
  ∀ T, ∃ j, j < a ∧ s (T + j) = x

/-- Pinwheel `(2, 3, M)` Obstruction (`0` axioms): no single-slot schedule reads three distinct
targets within every `2`, `3`, and `M` steps. -/
theorem noTwoThreeCollision {X : Type u} {s : Nat → X} {x y z : X}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) (M : Nat) :
    ¬ (WithinWindow s x 2 ∧ WithinWindow s y 3 ∧ WithinWindow s z M) :=
  fun ⟨hTwo, hThree, hMany⟩ =>
    match hMany 1 with
    | ⟨j, _, hThird⟩ =>
      have hMid : s (j + 1) = z := (Nat.add_comm 1 j) ▸ hThird
      have hBefore : s j = x := match hTwo j with
        | ⟨0, _, hRead⟩ => hRead
        | ⟨1, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨_ + 2, hlt, _⟩ =>
          absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero _)
      have hAfter : s (j + 2) = x := match hTwo (j + 1) with
        | ⟨0, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨1, _, hRead⟩ => hRead
        | ⟨_ + 2, hlt, _⟩ =>
          absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero _)
      match hThree j with
      | ⟨0, _, hRead⟩ => hxy (hBefore.symm.trans hRead)
      | ⟨1, _, hRead⟩ => hzy (hMid.symm.trans hRead)
      | ⟨2, _, hRead⟩ => hxy (hAfter.symm.trans hRead)
      | ⟨_ + 3, hlt, _⟩ =>
        absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))
          (Nat.not_lt_zero _)

theorem addSixModTwo (m : Nat) : (m + 6) % 2 = m % 2 := by
  have h2 : 0 < 2 := Nat.succ_pos 1
  have hStep : m + 6 = ((m + 2) + 2) + 2 := rfl
  rw [hStep, modAddSelf 2 h2, modAddSelf 2 h2, modAddSelf 2 h2]

theorem addSixModThree (m : Nat) : (m + 6) % 3 = m % 3 := by
  have h3 : 0 < 3 := Nat.succ_pos 2
  have hStep : m + 6 = (m + 3) + 3 := rfl
  rw [hStep, modAddSelf 3 h3, modAddSelf 3 h3]

theorem mulSixAddModTwo (m : Nat) : ∀ q : Nat, (q * 6 + m) % 2 = m % 2
  | 0 => congrArg (· % 2) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 2) hEq).trans ((addSixModTwo (q * 6 + m)).trans (mulSixAddModTwo m q))

theorem mulSixAddModThree (m : Nat) : ∀ q : Nat, (q * 6 + m) % 3 = m % 3
  | 0 => congrArg (· % 3) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 3) hEq).trans ((addSixModThree (q * 6 + m)).trans (mulSixAddModThree m q))

theorem coprimeTwoThree : BezoutCoprime 2 3 :=
  bezoutCoprimeOfEuclidGcdOne rfl

/-- Modular phase-packing collision at `(2, 3)` (`0` axioms). -/
theorem coprimePhaseHitsOverlap {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ∃ t, t < 6 ∧ t % 2 = r₂ ∧ t % 3 = r₃ :=
  (coprimePhaseHit coprimeTwoThree h₂ h₃).1

/-- Windowed `(2, 3)` modular phase collision from any start time `T` (`0` axioms). -/
theorem coprimePhaseHitsOverlapFrom (T : Nat) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ∃ j, j < 6 ∧ (T + j) % 2 = r₂ ∧ (T + j) % 3 = r₃ := by
  obtain ⟨t, ht6, ht2, ht3⟩ := coprimePhaseHitsOverlap h₂ h₃
  have h6 : 0 < 6 := Nat.succ_pos 5
  have hDecomp := divModDecomp h6 T
  let r := T % 6
  match Nat.lt_or_ge t r with
  | .inr hLe =>
    refine ⟨t - r, Nat.lt_of_le_of_lt (Nat.sub_le t r) ht6, ?_, ?_⟩
    · have hSum : T + (t - r) = (T / 6) * 6 + t := by
        calc T + (t - r)
            = ((T / 6) * 6 + r) + (t - r) := congrArg (· + (t - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + (t - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + t := congrArg ((T / 6) * 6 + ·) (addSubOfLe hLe)
      rw [hSum, mulSixAddModTwo, ht2]
    · have hSum : T + (t - r) = (T / 6) * 6 + t := by
        calc T + (t - r)
            = ((T / 6) * 6 + r) + (t - r) := congrArg (· + (t - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + (t - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + t := congrArg ((T / 6) * 6 + ·) (addSubOfLe hLe)
      rw [hSum, mulSixAddModThree, ht3]
  | .inl hLt =>
    have hrLe : r ≤ t + 6 := Nat.le_trans (Nat.le_of_lt hDecomp.2) (Nat.le_add_left 6 t)
    have hjLt : (t + 6) - r < 6 := by
      have h1 : (t + 6) - r + r < 6 + r := by
        rw [subAddCancel hrLe, Nat.add_comm 6 r]
        exact Nat.add_lt_add_right hLt 6
      have h2 : (t + 6) - r + 1 + r ≤ 6 + r := by
        have hEq : (t + 6) - r + 1 + r = (t + 6) - r + r + 1 :=
          (Nat.add_assoc _ 1 r).trans
            ((congrArg (((t + 6) - r) + ·) (Nat.add_comm 1 r)).trans (Nat.add_assoc _ r 1).symm)
        exact hEq ▸ h1
      exact leOfAddLeAddRight r h2
    refine ⟨(t + 6) - r, hjLt, ?_, ?_⟩
    · have hSum : T + ((t + 6) - r) = (T / 6) * 6 + (t + 6) := by
        calc T + ((t + 6) - r)
            = ((T / 6) * 6 + r) + ((t + 6) - r) := congrArg (· + ((t + 6) - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + ((t + 6) - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + (t + 6) := congrArg ((T / 6) * 6 + ·) (addSubOfLe hrLe)
      rw [hSum, mulSixAddModTwo, addSixModTwo, ht2]
    · have hSum : T + ((t + 6) - r) = (T / 6) * 6 + (t + 6) := by
        calc T + ((t + 6) - r)
            = ((T / 6) * 6 + r) + ((t + 6) - r) := congrArg (· + ((t + 6) - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + ((t + 6) - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + (t + 6) := congrArg ((T / 6) * 6 + ·) (addSubOfLe hrLe)
      rw [hSum, mulSixAddModThree, addSixModThree, ht3]

theorem noDisjointPeriodicTwoThree {X : Type u} {s : Nat → X} {x y : X}
    (hxy : x ≠ y) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ¬ ((∀ t, t % 2 = r₂ → s t = x) ∧ (∀ t, t % 3 = r₃ → s t = y)) :=
  fun ⟨hP2, hP3⟩ =>
    match coprimePhaseHitsOverlap h₂ h₃ with
    | ⟨t, _, ht2, ht3⟩ => hxy ((hP2 t ht2).symm.trans (hP3 t ht3))

end Dao.Core.Structure.OrderAndCycles
