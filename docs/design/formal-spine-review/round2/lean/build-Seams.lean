import Dao.Core.Composition
import Dao.Core.Openness
import Dao.Core.ScaleUnit
import Dao.Core.GroupFactorization
import Dao.Core.Witnesses
import Dao.Core.Kernel

/-!
# Seams between the pillars, and old theorems as applications (`Dao.Core.Seams`)

Landing candidate (round two of the spine review). Not in the repository; checked as a scratch file
against the built `Dao.Core` together with `Kernel.lean`.

Sections
1. P3 × P4: an open unfolding against a bounded rank and against a listed carrier.
2. P1 × P3: a global section is a family of local sections closed on the fibres of the window that
   forgets the patch.
3. P3 × P4: with `same := Eq` the diagonal gap is the one-patch case of the holonomy obstruction.
4. The fishery on its feasible domain.
5. Existing Core theorems as applications of `Dao.Core.Kernel`.

Every theorem here has an empty `#print axioms` (listed at the end of the file).
-/

namespace Dao.Core.Seams

open Dao.Core.Arithmetic
open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Composition
open Dao.Core.Openness
open Dao.Core.ScaleUnit
open Dao.Core.GroupFactorization
open Dao.Core.Witnesses
open Dao.Core.Kernel

universe u v w x y

/-! ## 1. P3 × P4: an open unfolding against bounded rank and against a listed carrier -/

section OpenUnfolding

variable {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}

/-- For an unfolding `φ` with `f` moving every value, and a weakly increasing `rank : Nat → Nat`
such that equal rank at stages `k` and `k + 1` makes everything said at stage `k + 1` said at stage
`k`: `rank` has no upper bound. -/
theorem openUnfoldingNoBoundedRank (U : Unfolds same f φ) (moves : Moves same f)
    (rank : Nat → Nat) (hMono : ∀ k, rank k ≤ rank (k + 1))
    (hDetect : ∀ k, rank k = rank (k + 1) →
      ∀ g, Says same (φ (k + 1)) g → Says same (φ k) g) :
    ¬ ∃ N, ∀ k, rank k ≤ N :=
  fun ⟨_, hB⟩ =>
    match BoundedRankChain.stabilizes ⟨rank, hMono, hB⟩ with
    | ⟨k, _, hEq⟩ => U.neverReturns moves k 0 (hDetect k hEq)

/-- For every `n` and every `i` in `upto n`, `i < n`. -/
theorem ltOfMemUpto : ∀ {n i : Nat}, i ∈ upto n → i < n
  | 0, _, h => nomatch h
  | n + 1, _, h =>
    match memConsIff.mp h with
    | .inl hEq => Eq.subst (motive := fun k => k < n + 1) hEq.symm (Nat.lt_succ_self n)
    | .inr hMem => Nat.lt_succ_of_lt (ltOfMemUpto hMem)

/-- For every `n`, `upto n` has no repeated member. -/
theorem distinctUpto : ∀ n, Distinct (upto n)
  | 0 => trivial
  | n + 1 => ⟨fun h => Nat.lt_irrefl n (ltOfMemUpto h), distinctUpto n⟩

/-- For an unfolding `φ` with `f` moving every value and `same` symmetric and transitive: no member
`a` at any stage `N` says both the gap of stage `m` and the gap of stage `m + 1 + k`. -/
theorem unfoldsOneSpeakerOneGap (U : Unfolds same f φ) (moves : Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (N : Nat) (a : A) (m k : Nat)
    (h₁ : ∀ x, same (φ N a x) (gap f (φ m) x))
    (h₂ : ∀ x, same (φ N a x) (gap f (φ (m + 1 + k)) x)) : False :=
  U.gapsDiffer moves trans m k (fun x => trans _ _ _ (symm _ _ (h₁ x)) (h₂ x))

/-- For an unfolding `φ` and all `i d`: the gap of stage `i` is said at stage `i + 1 + d`. -/
theorem unfoldsGapSaidLater (U : Unfolds same f φ) (i d : Nat) :
    Says same (φ (i + 1 + d)) (gap f (φ i)) :=
  U.keepsOn (i + 1) d (U.chases i)

/-- For an unfolding `φ` over a carrier `A` with `f` moving every value and `same` symmetric and
transitive: for every `n`, any list that contains every member of `A` has length at least `n`. -/
theorem unfoldsStageNeedsMembers (U : Unfolds same f φ) (moves : Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (n : Nat) (all : List A) (hAll : ∀ a, a ∈ all) : n ≤ all.length :=
  have hLe : (upto n).length ≤ all.length :=
    lengthLeOfMatched (S := fun (i : Nat) (a : A) => ∀ x, same (φ n a x) (gap f (φ i) x))
      (distinctUpto n)
      (fun i hi =>
        have hd : i + 1 + (n - (i + 1)) = n :=
          (Nat.add_comm (i + 1) (n - (i + 1))).trans (subAddCancel (ltOfMemUpto hi))
        match unfoldsGapSaidLater U i (n - (i + 1)) with
        | ⟨a, ha⟩ =>
          ⟨a, hAll a,
           Eq.subst (motive := fun m => ∀ x, same (φ m a x) (gap f (φ i) x)) hd ha⟩)
      (fun i i' a _ _ h h' =>
        match Nat.lt_or_ge i i' with
        | .inl hlt =>
          have hk : i + 1 + (i' - (i + 1)) = i' :=
            (Nat.add_comm (i + 1) (i' - (i + 1))).trans (subAddCancel hlt)
          (unfoldsOneSpeakerOneGap U moves symm trans n a i (i' - (i + 1)) h
            (Eq.subst (motive := fun m => ∀ x, same (φ n a x) (gap f (φ m) x)) hk.symm h')).elim
        | .inr hge =>
          match Nat.eq_or_lt_of_le hge with
          | .inl hEq => hEq.symm
          | .inr hlt =>
            have hk : i' + 1 + (i - (i' + 1)) = i :=
              (Nat.add_comm (i' + 1) (i - (i' + 1))).trans (subAddCancel hlt)
            (unfoldsOneSpeakerOneGap U moves symm trans n a i' (i - (i' + 1)) h'
              (Eq.subst (motive := fun m => ∀ x, same (φ n a x) (gap f (φ m) x)) hk.symm h)).elim)
  Eq.subst (motive := fun m => m ≤ all.length) (uptoLength n) hLe

/-- For a carrier `A` all of whose members are in one list, `f` moving every value and `same`
symmetric and transitive: no family `φ` over `A` unfolds. -/
theorem noUnfoldsOnListedCarrier (U : Unfolds same f φ) (moves : Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (all : List A) (hAll : ∀ a, a ∈ all) : False :=
  Nat.not_succ_le_self all.length
    (unfoldsStageNeedsMembers U moves symm trans (all.length + 1) all hAll)

end OpenUnfolding

/-! ## 2. P1 × P3: gluing is closure on the fibres of the patch-forgetting window -/

/-- For a local atlas `A` in which every claim has a covering home patch: a global section exists
iff some family of local sections has its flat-section predicate constant on the fibres of
`patchForgetHorizon A`. -/
theorem globalSectionIffFlatStaticXiang {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c) :
    GlobalSection A ↔
      ∃ σ : (k : Patch) → LocalSection A k,
        StaticXiang (patchForgetHorizon A) (FlatSectionPred σ) :=
  ⟨fun ⟨g, hg⟩ =>
     ⟨fun k => ⟨g, hg k⟩,
      fun p (hp : g p.claim = p.val) p' (hEq : (p.claim, p.val) = (p'.claim, p'.val)) =>
        show g p'.claim = p'.val from
          (congrArg (fun z => g z.1) hEq).symm.trans (hp.trans (congrArg Prod.snd hEq))⟩,
   fun ⟨σ, hClosed⟩ =>
     HorizonAtlas.pairwiseAgreeImpliesGlobal hLoc home hCov σ
       (fun k₁ k₂ c h1 h2 =>
         (hClosed ⟨k₁, c, (σ k₁).sec c, h1⟩ rfl ⟨k₂, c, (σ k₁).sec c, h2⟩ rfl).symm)⟩

/-- `ScaleUnit.twistedAtlasRefutesFlatStaticXiang` is the right-to-left half, contraposed. -/
example {Patch : Type u} {Claim : Type v} {Val : Type w} {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (hNoGlobal : ¬ GlobalSection A) (σ : (k : Patch) → LocalSection A k) :
    ¬ StaticXiang (patchForgetHorizon A) (FlatSectionPred σ) :=
  fun h => hNoGlobal ((globalSectionIffFlatStaticXiang hLoc home hCov).mpr ⟨σ, h⟩)

/-! ## 3. P3 × P4: the diagonal gap as a one-patch holonomy

`gapUnsaidViaHolonomy` has the statement of `Openness.gapUnsaid` at `same := Eq`; its proof is
`ScaleUnit.twistHolonomyRefutesGlobalSection` applied to `diagAtlas f`. -/

/-- The atlas with one patch and one claim whose sections are the values `b` with `b = f b`. -/
def diagAtlas {B : Type v} (f : B → B) : HorizonAtlas Unit Unit B where
  covers _ _ := True
  admissible _ g := g () = f (g ())

/-- The one-step loop of `diagAtlas f`, whose holonomy is `f`. -/
def diagTwist {B : Type v} (f : B → B) (moves : Moves Eq f) : TwistHolonomy (diagAtlas f) where
  base := ()
  loop := .cons ⟨(), trivial, trivial, f, fun _ hg => hg⟩ (.nil ())
  noFixpoint := fun b h => moves b h

/-- For every `f : B → B` without a fixed point and every family `ψ : A → A → B`: no member of `ψ`
equals `gap f ψ` pointwise. -/
theorem gapUnsaidViaHolonomy {A : Type u} {B : Type v} {f : B → B} (moves : Moves Eq f)
    (ψ : A → A → B) : ¬ Says Eq ψ (gap f ψ) :=
  fun ⟨a, h⟩ =>
    twistHolonomyRefutesGlobalSection (diagTwist f moves) ⟨fun _ => ψ a a, fun _ => h a⟩

/-! ## 4. The fishery on its feasible domain -/

/-- For every allocation `o` of the fishery with `source + store = 3`: `2 ≤ source` iff
`store ≤ 1`. -/
theorem fisheryFeasibleDecoder (o : FisheryPlace → Nat) (h : fisherySplit o) :
    2 ≤ o .source ↔ o .store ≤ 1 :=
  ⟨fun h2 =>
     leOfAddLeAddLeft (a := o .store) (b := 1) (k := 2)
       (Eq.subst (motive := fun m => 2 + o .store ≤ m) h (Nat.add_le_add_right h2 (o .store))),
   fun hs =>
     leOfAddLeAddRight (a := 2) (b := o .source) 1
       (Eq.subst (motive := fun m => m ≤ o .source + 1) h (Nat.add_le_add_left hs (o .source)))⟩

/-- On the feasible allocations no two with one `store` split "`2 ≤ source`":
`readsOffOnIffFibers` at the decoder `store ≤ 1`. -/
example : ∀ s t : FisheryPlace → Nat, fisherySplit s → fisherySplit t → s .store = t .store →
    (2 ≤ s .source ↔ 2 ≤ t .source) :=
  (readsOffOnIffFibers (fun o : FisheryPlace → Nat => o .store) fisherySplit
    (fun o => 2 ≤ o .source)).mp ⟨fun k => k ≤ 1, fisheryFeasibleDecoder⟩

/-- The split pair of `Witnesses.twoLakeFishery` leaves the feasible domain: `fisheryBad` is not a
feasible allocation. -/
example : ¬ fisherySplit fisheryBad :=
  fun h => Nat.not_succ_le_zero 1
    (((fisheryFeasibleDecoder fisheryBad h).mpr (Nat.le_refl 1) : 2 ≤ fisheryBad .source))

/-! ## 5. Existing Core theorems as applications -/

/-- `Composition.VSimulation.absorbingClosed` is `pathSimIffClosedTransfer` at the relation
"near within `radius`". -/
example {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w} {Q : Type x} {B : Type y}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {K : Q → Prop} (hClosedR : Closed (stepRel R) K) :
    Closed (stepRel P) (fun s => ∃ q, K q ∧ sim.near s q radius) :=
  (pathSimIffClosedTransfer (stepRel P) (stepRel R) (fun s q => sim.near s q radius)).mp
    (fun _ _ _ ⟨_, hStep⟩ hNear =>
      match sim.absorbStep hAbsorb hStep hNear with
      | ⟨b, q', hR, hN⟩ => ⟨q', relClosureStep ⟨b, hR⟩, hN⟩)
    K hClosedR

/-- `GroupFactorization.writeIsolatedShuTransfersLaw` is `readoutIsolatedTransfers` at `E.read`;
the embedding enters only to name the state `E.emb s`. -/
example {S : Type u} {T : Type v} (E : ShuEmbed S T)
    {stepS : S → S → Prop} {stepT : T → T → Prop}
    (hIso : ReadoutIsolated stepS stepT E.read) :
    (∀ P : S → Prop, Closed stepS P → Closed stepT (fun t => P (E.read t))) ∧
    (∀ (guard : S → Prop) (s : S), Gfp (guardBoxOp stepS guard) s →
      Gfp (guardBoxOp stepT (fun t => guard (E.read t))) (E.emb s)) :=
  ⟨(readoutIsolatedTransfers E.read hIso).1,
   fun guard s h =>
     (readoutIsolatedTransfers E.read hIso).2 guard (E.emb s)
       (Eq.subst (motive := fun k => Gfp (guardBoxOp stepS guard) k) (E.readEmb s).symm h)⟩

/-- `ScaleUnit.ziRetentiveReplenishPreservesFloor` is `floorInvariantByDual` at the unit's own
ledger. -/
example {State : Type u} {Outer : Type y} {Act : Type w} {Chan : Type v} {ChanVal : Type x}
    {V : Type u} (Z : Zi State Outer Act Chan ChanVal V) (hCancel : RightCancellative Z.scale)
    (hRet : ZiRetentive Z) {s s' : State} {a : Act}
    (hFloor : Z.scale.le Z.floor (Z.storage s)) (hRepl : Z.scale.le (Z.draw s a) (Z.supply s a))
    (hStep : Z.step s a s') : Z.scale.le Z.floor (Z.storage s') :=
  floorInvariantByDual (M := Z.scale) Z.step (fun x _ => x) Z.storage
    (fun u x => Z.supply x u) (fun u x => Z.draw x u) hRet hCancel
    (Allowed := fun x u => Z.scale.le (Z.draw x u) (Z.supply x u)) (fun _ _ h => h)
    Z.floor s hFloor s' ⟨a, hRepl, hStep⟩

end Dao.Core.Seams

#print axioms Dao.Core.Seams.openUnfoldingNoBoundedRank
#print axioms Dao.Core.Seams.ltOfMemUpto
#print axioms Dao.Core.Seams.distinctUpto
#print axioms Dao.Core.Seams.unfoldsOneSpeakerOneGap
#print axioms Dao.Core.Seams.unfoldsGapSaidLater
#print axioms Dao.Core.Seams.unfoldsStageNeedsMembers
#print axioms Dao.Core.Seams.noUnfoldsOnListedCarrier
#print axioms Dao.Core.Seams.globalSectionIffFlatStaticXiang
#print axioms Dao.Core.Seams.gapUnsaidViaHolonomy
#print axioms Dao.Core.Seams.fisheryFeasibleDecoder
