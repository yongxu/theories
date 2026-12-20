import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation

set_option genInjectivity false

/-!
# Open Diagonalization, Constructive Unfolding & Non-Sealing (`Dao.Core.Kernel.Openness`, P4 展与开)

Distilled from:
- `Becoming.Kernel.Diagonal` (`b543dedac8`)
- `OpenOntology.Core` (`5f48ced9d0`)

Formalizes:
1. **Lawvere Cartesian Diagonalization:** `Says`, `gap`, `Moves`, `gapUnsaid` (`@[pillar P4 obstruction]`),
   `fixedOfComplete`, `Says.congr`, `movesNot`, `claimsIncomplete`, `claimsGap`,
   `alikeOfComplete`, `completeOfAlike`, `completeIffAlike`.
2. **Constructive Open Diagonal Unfolding:** `Unfolds`, `Unfolds.keepsOn`, `Unfolds.incomplete`,
   `Unfolds.gapNew`, `Unfolds.gapsDiffer`, `Unfolds.neverReturns` (`@[pillar P4 construction]`),
   plus the constructive boolean witness `unfolding` (`unfoldingUnfolds`).
3. **Tri-Valued `OpenLocus` Supervision Lattice & No-Silent-Upgrade Invariant:** `TriVerdict`,
   `TriVerdict.le`, `openLocusNotSilentUpgrade` (`noSilentUpgrade`), and `openLocusSoundAtGap`.
4. **Minimal Non-Sealing Stage Extension:** `OntologyStage`, `RefiningExtension`,
   `SealingConstraint`, `diagBoolStage`, `diagBoolRefining`, and `sealingBlocksDiagonalExtension`.
5. **Endogenous Dimension Genesis & the `观盲 ⇄ 开维` Mother Lemma:** `DynamicFiberSplit`,
   `endogenousSigmaGenesis`, `endogenousGenesisHealsSplit`, `endogenousGenesisSeparatesSplit`,
   `obsLiveStage`, `DynamicFiberSplit.ofAgreeWitness`, and `endogenousGenesisOfAgreeWitness`
   (one `agreeRefutesClosedCert` triple plus one decidable probe both refutes every coarse-closed
   certificate and opens a verified `OpenDimExtension`).

All definitions and theorems are `Init`-only with strictly `#[]` axioms.
-/

namespace Dao.Core.Kernel.Openness

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation

universe u v w

/-! ## 1. Lawvere Cartesian Diagonalization -/

section LawvereDiagonal

variable {A : Type u} {B : Type v}

/-- Some member `a : A` says `g : A → B`: `ψ a x` is alike to `g x` at every `x : A`. -/
def Says (same : B → B → Prop) (ψ : A → A → B) (g : A → B) : Prop :=
  ∃ a, ∀ x, same (ψ a x) (g x)

/-- The diagonal gap of `ψ` under `f`: each member's self-reading shifted by `f`. -/
def gap (f : B → B) (ψ : A → A → B) (x : A) : B :=
  f (ψ x x)

/-- `f` has no fixed point up to `same`: no `b : B` is alike to `f b`. -/
def Moves (same : B → B → Prop) (f : B → B) : Prop :=
  ∀ b, ¬ same b (f b)

/-- **Lawvere Gap Obstruction (P4 obstruction):**
no member of `ψ` says `gap f ψ` whenever `f` moves every value up to `same`. -/
@[pillar P4 obstruction]
theorem gapUnsaid {same : B → B → Prop} {f : B → B} (moves : Moves same f) (ψ : A → A → B) :
    ¬ Says same ψ (gap f ψ) :=
  fun ⟨a, h⟩ => moves (ψ a a) (h a)

/-- **Lawvere Fixed-Point Theorem (`fixedOfComplete`):**
if `ψ` says every reading `A → B`, every endomap `f : B → B` has a value alike to its image. -/
theorem fixedOfComplete {same : B → B → Prop} (ψ : A → A → B) (all : ∀ g, Says same ψ g)
    (f : B → B) : ∃ b, same b (f b) :=
  match all (gap f ψ) with
  | ⟨a, h⟩ => ⟨ψ a a, h a⟩

/-- Saying transfers across pointwise-alike readings when `same` is transitive. -/
theorem Says.congr {same : B → B → Prop}
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    {ψ : A → A → B} {g g' : A → B} (h : Says same ψ g) (e : ∀ x, same (g x) (g' x)) :
    Says same ψ g' :=
  match h with
  | ⟨a, ha⟩ => ⟨a, fun x => trans _ _ _ (ha x) (e x)⟩

/-- No proposition is logically equivalent to its negation. -/
theorem movesNot : Moves Iff Not :=
  fun P h =>
    have np : ¬ P := fun p => h.mp p p
    np (h.mpr np)

/-- No `A`-indexed family of predicates realizes every predicate on `A`. -/
theorem claimsIncomplete (ψ : A → A → Prop) : ¬ ∀ g : A → Prop, Says Iff ψ g :=
  fun all => match fixedOfComplete ψ all Not with
    | ⟨P, h⟩ => movesNot P h

/-- No member realizes the diagonal predicate `fun x => ¬ ψ x x`. -/
theorem claimsGap (ψ : A → A → Prop) : ¬ Says Iff ψ (fun x => ¬ ψ x x) :=
  gapUnsaid movesNot ψ

/-- Where equality with `b` is decided, a complete family collapses all values of `B` to `b`. -/
theorem alikeOfComplete (ψ : A → A → B) (all : ∀ g, Says Eq ψ g) (b b' : B)
    (decided : ∀ x : B, Decidable (x = b)) : b' = b :=
  match fixedOfComplete ψ all (fun x => match decided x with
      | isTrue _ => b'
      | isFalse _ => b) with
  | ⟨x, fixed⟩ => by
    revert fixed
    cases decided x with
    | isTrue same => exact fun fixed => fixed.symm.trans same
    | isFalse differ => exact fun fixed => absurd fixed differ

/-- Where all values of `B` coincide, one constant family says every reading. -/
theorem completeOfAlike (a₀ : A) (b₀ : B) (alike : ∀ b b' : B, b = b') :
    ∃ ψ : A → A → B, ∀ g, Says Eq ψ g :=
  ⟨fun _ _ => b₀, fun g => ⟨a₀, fun x => alike b₀ (g x)⟩⟩

/-- A self-indexed family says every reading under equality iff `B` is subsingleton. -/
theorem completeIffAlike [DecidableEq B] (a₀ : A) (b₀ : B) :
    (∃ ψ : A → A → B, ∀ g, Says Eq ψ g) ↔ ∀ b b' : B, b = b' :=
  ⟨fun ⟨ψ, all⟩ b b' => alikeOfComplete ψ all b' b (fun x => decEq x b'),
   completeOfAlike a₀ b₀⟩

end LawvereDiagonal

/-! ## 2. Constructive Open Diagonal Unfolding -/

/-- A sequence of families that retains everything said so far and adjoins each stage's diagonal gap. -/
structure Unfolds {A : Type u} {B : Type v} (same : B → B → Prop) (f : B → B)
    (φ : Nat → A → A → B) : Prop where
  keeps : ∀ n g, Says same (φ n) g → Says same (φ (n + 1)) g
  chases : ∀ n, Says same (φ (n + 1)) (gap f (φ n))

section Unfolding

variable {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}

/-- Monotonicity of expressive scope across `k` stages of an unfolding. -/
theorem Unfolds.keepsOn (U : Unfolds same f φ) {g : A → B} :
    ∀ n k, Says same (φ n) g → Says same (φ (n + k)) g
  | _, 0, h => h
  | n, k + 1, h => U.keeps (n + k) g (U.keepsOn n k h)

/-- Every stage `n` remains incomplete, missing its own diagonal gap. -/
theorem Unfolds.incomplete (_ : Unfolds same f φ) (moves : Moves same f) (n : Nat) :
    ¬ Says same (φ n) (gap f (φ n)) :=
  gapUnsaid moves (φ n)

/-- Stage `m + k`'s diagonal gap is unsaid at every earlier stage `m`. -/
theorem Unfolds.gapNew (U : Unfolds same f φ) (moves : Moves same f) (m k : Nat) :
    ¬ Says same (φ m) (gap f (φ (m + k))) :=
  fun h => gapUnsaid moves (φ (m + k)) (U.keepsOn m k h)

/-- Any two gaps at distinct stages are non-alike. -/
theorem Unfolds.gapsDiffer (U : Unfolds same f φ) (moves : Moves same f)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'') (m k : Nat) :
    ¬ ∀ x, same (gap f (φ m) x) (gap f (φ (m + 1 + k)) x) :=
  fun e => gapUnsaid moves (φ (m + 1 + k)) ((U.keepsOn (m + 1) k (U.chases m)).congr trans e)

/-- **Open Never-Returns Construction (P4 construction):**
no later stage of an unfolding returns to the expressive scope of an earlier stage. -/
@[pillar P4 construction, refines gapUnsaid]
theorem Unfolds.neverReturns (U : Unfolds same f φ) (moves : Moves same f) (n k : Nat) :
    ¬ ∀ g, Says same (φ (n + 1 + k)) g → Says same (φ n) g :=
  fun back => gapUnsaid moves (φ n) (back _ (U.keepsOn (n + 1) k (U.chases n)))

end Unfolding

/-- Constructive boolean unfolding on `Nat`: stage `n + 1` assigns slot `n + 1` to stage `n`'s gap. -/
def unfolding : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, a, x => if a = n + 1 then !(unfolding n x x) else unfolding n a x

theorem unfoldingFresh : ∀ n a, n < a → ∀ x, unfolding n a x = false
  | 0, _, _, _ => rfl
  | n + 1, a, h, x => by
    have ne : a ≠ n + 1 := fun e => Nat.lt_irrefl (n + 1) (e ▸ h)
    show (if a = n + 1 then !(unfolding n x x) else unfolding n a x) = false
    exact (if_neg ne).trans (unfoldingFresh n a (Nat.lt_of_succ_lt h) x)

theorem unfoldingZero : ∀ n x, unfolding n 0 x = false
  | 0, _ => rfl
  | n + 1, x => by
    show (if (0 : Nat) = n + 1 then !(unfolding n x x) else unfolding n 0 x) = false
    exact (if_neg (fun e : (0 : Nat) = n + 1 => nomatch e)).trans (unfoldingZero n x)

theorem flipMoves : Moves (@Eq Bool) (fun b => !b)
  | true => fun h => nomatch h
  | false => fun h => nomatch h

/-- `unfolding` witnesses `Unfolds Eq (!·)` constructively. -/
theorem unfoldingUnfolds : Unfolds Eq (fun b => !b) unfolding where
  keeps n g := fun ⟨a, ha⟩ =>
    match decEq a (n + 1) with
    | isTrue e => ⟨0, fun x => (unfoldingZero (n + 1) x).trans
        ((unfoldingFresh n a (e.symm ▸ Nat.lt_succ_self n) x).symm.trans (ha x))⟩
    | isFalse ne => ⟨a, fun x => by
        show (if a = n + 1 then !(unfolding n x x) else unfolding n a x) = g x
        exact (if_neg ne).trans (ha x)⟩
  chases n := ⟨n + 1, fun x => by
    show (if n + 1 = n + 1 then !(unfolding n x x) else unfolding n (n + 1) x) = !(unfolding n x x)
    exact if_pos rfl⟩

/-! ## 3. Tri-Valued `OpenLocus` Supervision Lattice & No-Silent-Upgrade Invariant -/

/-- Tri-valued supervision verdict keeping undecided open loci explicitly distinct from
decided `allow` and `reject` verdicts. -/
inductive TriVerdict where
  | allow
  | openLocus
  | reject
  deriving BEq, DecidableEq

/-- Information ordering on `TriVerdict`: `openLocus` is the undecided bottom element, while
`allow` and `reject` are incomparable decided outcomes. -/
def TriVerdict.le : TriVerdict → TriVerdict → Prop
  | .openLocus, .openLocus => True
  | .openLocus, .allow => True
  | .openLocus, .reject => True
  | .allow, .openLocus => False
  | .allow, .allow => True
  | .allow, .reject => False
  | .reject, .openLocus => False
  | .reject, .allow => False
  | .reject, .reject => True

theorem triVerdictLeRefl (v : TriVerdict) : TriVerdict.le v v := by
  cases v <;> trivial

theorem triVerdictLeTrans {a b c : TriVerdict} :
    TriVerdict.le a b → TriVerdict.le b c → TriVerdict.le a c := by
  cases a <;> cases b <;> cases c <;> intro h1 h2 <;> first | trivial | exact False.elim h1 | exact False.elim h2

theorem triVerdictLeAntisymm {a b : TriVerdict} :
    TriVerdict.le a b → TriVerdict.le b a → a = b := by
  cases a <;> cases b <;> intro h1 h2 <;> first | rfl | exact False.elim h1 | exact False.elim h2

theorem triVerdictOpenLocusBottom (v : TriVerdict) : TriVerdict.le .openLocus v := by
  cases v <;> trivial

theorem triVerdictDecidedIncomparable :
    ¬ TriVerdict.le .allow .reject ∧ ¬ TriVerdict.le .reject .allow :=
  ⟨fun h => h, fun h => h⟩

/-- **No-Silent-Upgrade Invariant (`openLocusNotSilentUpgrade`):**
any sound decision rule `upgraded` that factors through an `Agree`-fiber cannot silently upgrade
an `openLocus` state `u₁` to `allow` when `Agree u₁ u₂` merges `u₁` with a counter-state `u₂`
violating `Safe`; any sound upgrade requires a genuine refinement `AgreeFine` separating `u₁` from `u₂`. -/
theorem triValuedJoinNotSilentUpgrade {U : Type u} {Agree : U → U → Prop} {Safe : U → Prop}
    {base upgraded : U → TriVerdict}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (_hOpen : base u₁ = .openLocus)
    (hNo : ¬ Safe u₂)
    (hSound : ∀ u, upgraded u = .allow → Safe u) :
    (Closed Agree (fun u => upgraded u = .allow) → upgraded u₁ ≠ .allow) ∧
    (∀ AgreeFine : U → U → Prop,
      (∀ x y, AgreeFine x y → Agree x y) →
      Closed AgreeFine (fun u => upgraded u = .allow) →
      upgraded u₁ = .allow →
      ¬ AgreeFine u₁ u₂ ∧ (∃ x y, Agree x y ∧ ¬ AgreeFine x y)) := by
  refine ⟨fun hClosed hAllow => ?_, fun AgreeFine _hRef hClosedFine hAllow => ?_⟩
  · exact Closed.notEntails hClosed hSound hAgree hNo hAllow
  · have hSep : ¬ AgreeFine u₁ u₂ := fun hFine =>
      Closed.notEntails hClosedFine hSound hFine hNo hAllow
    exact ⟨hSep, u₁, u₂, hAgree, hSep⟩

/-- [COMPAT ALIAS] Legacy name for `triValuedJoinNotSilentUpgrade`. -/
abbrev openLocusNotSilentUpgrade := @triValuedJoinNotSilentUpgrade
/-- Alias for `triValuedJoinNotSilentUpgrade`. -/
abbrev noSilentUpgrade := @triValuedJoinNotSilentUpgrade

/-- Any rule reading `A → B` that only returns `.allow` when `g` is expressible at stage `n` of
an unfolding `U` never certifies `gap f (φ (n + k))` as `.allow`. -/
theorem openLocusSoundAtGap {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    {φ : Nat → A → A → B} (U : Unfolds same f φ) (moves : Moves same f)
    (rule : (A → B) → TriVerdict) (n k : Nat)
    (hStageSound : ∀ g, rule g = .allow → Says same (φ n) g) :
    rule (gap f (φ (n + k))) ≠ .allow :=
  fun hAllow => U.gapNew moves n k (hStageSound (gap f (φ (n + k))) hAllow)

/-! ## 4. Minimal Non-Sealing Stage Extension -/

/-- Minimal local ontology stage carrying state, observation, and context types. -/
structure OntologyStage : Type (u + 1) where
  State : Type u
  Obs : Type u
  Ctx : Type u
  obs : State → Obs
  live : Ctx → State → Prop

/-- Anchored observational and contextual refinement from `O₁` to `O₂`. -/
structure RefiningExtension (O₁ : OntologyStage.{u}) (O₂ : OntologyStage.{v}) :
    Type (max u v) where
  projState : O₂.State → O₁.State
  obsRefines : ∀ s₂ t₂, O₂.obs s₂ = O₂.obs t₂ → O₁.obs (projState s₂) = O₁.obs (projState t₂)
  embedCtx : O₁.Ctx → O₂.Ctx
  ctxFaithful : ∀ c₁ s₂, O₂.live (embedCtx c₁) s₂ ↔ O₁.live c₁ (projState s₂)

/-- Reflexive refining extension. -/
def RefiningExtension.refl (O : OntologyStage.{u}) : RefiningExtension O O where
  projState s := s
  obsRefines _ _ h := h
  embedCtx c := c
  ctxFaithful _ _ := Iff.rfl

/-- Composition of refining extensions. -/
def RefiningExtension.comp {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {O₃ : OntologyStage.{w}} (e₁₂ : RefiningExtension O₁ O₂)
    (e₂₃ : RefiningExtension O₂ O₃) : RefiningExtension O₁ O₃ where
  projState s₃ := e₁₂.projState (e₂₃.projState s₃)
  obsRefines s₃ t₃ h := e₁₂.obsRefines _ _ (e₂₃.obsRefines s₃ t₃ h)
  embedCtx c₁ := e₂₃.embedCtx (e₁₂.embedCtx c₁)
  ctxFaithful c₁ s₃ :=
    (e₂₃.ctxFaithful (e₁₂.embedCtx c₁) s₃).trans (e₁₂.ctxFaithful c₁ (e₂₃.projState s₃))

/-- Sealing constraint forbidding `ext` from adding any observational distinction finer than `O₁.obs`. -/
def SealingConstraint {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) : Prop :=
  ∀ s₂ t₂, O₁.obs (ext.projState s₂) = O₁.obs (ext.projState t₂) → O₂.obs s₂ = O₂.obs t₂

/-- Observational diagonal extension of a stage `O` adjoining the flipped diagonal bit
`!(vocab s s)` to `O.obs`. -/
def diagBoolStage (O : OntologyStage.{u}) (vocab : O.State → O.State → Bool) :
    OntologyStage.{u} where
  State := O.State
  Obs := O.Obs × Bool
  Ctx := Option O.Ctx
  obs s := (O.obs s, !(vocab s s))
  live
    | some c, s => O.live c s
    | none, s => (!(vocab s s)) = true

/-- Refining extension witnessing `diagBoolStage O vocab` refines `O.obs` and contexts. -/
def diagBoolRefining (O : OntologyStage.{u}) (vocab : O.State → O.State → Bool) :
    RefiningExtension O (diagBoolStage O vocab) where
  projState s := s
  obsRefines _ _ h := congrArg Prod.fst h
  embedCtx := Option.some
  ctxFaithful _ _ := Iff.rfl

/-- Any sealing constraint propagates a legacy observational fiber split into `O₂`, refuting
`ExactSummary` and every `O₂.obs`-closed certificate on the embedded context. -/
theorem sealingBlocksFiberSplitExtension {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) (hSeal : SealingConstraint ext)
    {c₁ : O₁.Ctx} {s₂ t₂ : O₂.State}
    (hLegacyObs : O₁.obs (ext.projState s₂) = O₁.obs (ext.projState t₂))
    (hs : O₁.live c₁ (ext.projState s₂))
    (hnt : ¬ O₁.live c₁ (ext.projState t₂)) :
    O₂.obs s₂ = O₂.obs t₂ ∧
    O₂.live (ext.embedCtx c₁) s₂ ∧
    ¬ O₂.live (ext.embedCtx c₁) t₂ ∧
    ¬ ExactSummary O₂.live O₂.obs ∧
    (∀ cert : O₂.State → Prop, Closed (fun x y => O₂.obs x = O₂.obs y) cert →
      ¬ ((∀ u, O₂.live (ext.embedCtx c₁) u → cert u) ∧
         (∀ u, cert u → O₂.live (ext.embedCtx c₁) u))) := by
  have hObs2 : O₂.obs s₂ = O₂.obs t₂ := hSeal s₂ t₂ hLegacyObs
  have hs2 : O₂.live (ext.embedCtx c₁) s₂ := (ext.ctxFaithful c₁ s₂).mpr hs
  have hnt2 : ¬ O₂.live (ext.embedCtx c₁) t₂ := fun ht => hnt ((ext.ctxFaithful c₁ t₂).mp ht)
  refine ⟨hObs2, hs2, hnt2, ?_, ?_⟩
  · intro hEx
    have hFib := (exactSummaryIffFibers O₂.live O₂.obs).mp hEx s₂ t₂ hObs2 (ext.embedCtx c₁)
    exact hnt2 (hFib.mp hs2)
  · intro cert hClosed
    exact (agreeRefutesClosedCert (Agree := fun x y => O₂.obs x = O₂.obs y)
      (PropU := O₂.live (ext.embedCtx c₁)) hObs2 hs2 hnt2 cert hClosed).2.2

/-- **Non-Sealing Diagonal Extension Theorem (`sealingBlocksDiagonalExtension`):**
(1) Under `SealingConstraint ext`, no `RefiningExtension` can resolve a legacy observational fiber
split (`O₁.obs`-merged pair splitting `O₁.live c₁`), refuting `ExactSummary O₂.live O₂.obs` and
every `O₂.obs`-closed certificate;
(2) Conversely, for any stage `O` and internal probe family `vocab : O.State → O.State → Bool`,
`diagBoolRefining O vocab` escapes every probe in `vocab`, preserves `ExactSummary`, and breaks
`SealingConstraint` whenever two `O.obs`-merged states split the diagonal `fun s => vocab s s`. -/
theorem sealingBlocksDiagonalExtension {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) :
    (SealingConstraint ext →
      ∀ {c₁ : O₁.Ctx} {s₂ t₂ : O₂.State},
        O₁.obs (ext.projState s₂) = O₁.obs (ext.projState t₂) →
        O₁.live c₁ (ext.projState s₂) →
        ¬ O₁.live c₁ (ext.projState t₂) →
        ¬ ExactSummary O₂.live O₂.obs ∧
        (∀ cert : O₂.State → Prop, Closed (fun x y => O₂.obs x = O₂.obs y) cert →
          ¬ ((∀ u, O₂.live (ext.embedCtx c₁) u → cert u) ∧
             (∀ u, cert u → O₂.live (ext.embedCtx c₁) u)))) ∧
    (∀ (O : OntologyStage.{u}) (vocab : O.State → O.State → Bool),
      ¬ Says (@Eq Bool) vocab (fun s => ((diagBoolStage O vocab).obs s).2) ∧
      (ExactSummary O.live O.obs →
        ExactSummary (diagBoolStage O vocab).live (diagBoolStage O vocab).obs) ∧
      (∀ {s₁ s₂ : O.State}, O.obs s₁ = O.obs s₂ → vocab s₁ s₁ ≠ vocab s₂ s₂ →
        ¬ SealingConstraint (diagBoolRefining O vocab))) := by
  refine ⟨fun hSeal c₁ s₂ t₂ hLegacy hYes hNo => ?_, fun O vocab => ?_⟩
  · have hRes := sealingBlocksFiberSplitExtension ext hSeal hLegacy hYes hNo
    exact ⟨hRes.2.2.2.1, hRes.2.2.2.2⟩
  · refine ⟨gapUnsaid flipMoves vocab, ?_, fun {s₁ s₂} hObs hDiff hSeal => ?_⟩
    · intro hEx
      refine (exactSummaryIffFibers (diagBoolStage O vocab).live (diagBoolStage O vocab).obs).mpr ?_
      intro s t hObsExt c
      cases c with
      | some c₀ =>
        exact (exactSummaryIffFibers O.live O.obs).mp hEx s t (congrArg Prod.fst hObsExt) c₀
      | none =>
        have hBit : (!(vocab s s)) = (!(vocab t t)) := congrArg Prod.snd hObsExt
        change (!(vocab s s)) = true ↔ (!(vocab t t)) = true
        exact hBit ▸ Iff.rfl
    · have hBit : (!(vocab s₁ s₁)) = (!(vocab s₂ s₂)) := congrArg Prod.snd (hSeal s₁ s₂ hObs)
      apply hDiff
      cases h1 : vocab s₁ s₁ <;> cases h2 : vocab s₂ s₂
      · rfl
      · exact absurd ((congrArg (fun b => !b) h1).symm.trans (hBit.trans (congrArg (fun b => !b) h2)))
          (fun h => Bool.noConfusion h)
      · exact absurd ((congrArg (fun b => !b) h1).symm.trans (hBit.trans (congrArg (fun b => !b) h2)))
          (fun h => Bool.noConfusion h)
      · rfl

/-! ## 5. Open-Ended Stage-Morphing Dimension Creation (`开维`) -/

/-- Constructive cross-stage dimension-creation extension (`开维`) from `O₁` to `O₂`:
bundles (1) a `RefiningExtension O₁ O₂` plus a section `embedState` witnessing `projState (embedState s) = s`
(conservative embedding of all `O₁` invariants), and (2) an explicit non-vacuous blindspot-breaking
witness (`breakCtx`, `breakA`, `breakB`) whose states merge under `O₁.obs`, split `O₁.live`, and
are separated by `O₂.obs` (refuting empty dimension stacking). -/
structure OpenDimExtension (O₁ : OntologyStage.{u}) (O₂ : OntologyStage.{v}) :
    Type (max u v) where
  base : RefiningExtension O₁ O₂
  embedState : O₁.State → O₂.State
  sectionEq : ∀ s : O₁.State, base.projState (embedState s) = s
  breakCtx : O₁.Ctx
  breakA : O₂.State
  breakB : O₂.State
  breakOldObsEq : O₁.obs (base.projState breakA) = O₁.obs (base.projState breakB)
  breakNewObsNe : O₂.obs breakA ≠ O₂.obs breakB
  breakLiveA : O₁.live breakCtx (base.projState breakA)
  breakNotLiveB : ¬ O₁.live breakCtx (base.projState breakB)

/-- Every `OpenDimExtension` breaks `SealingConstraint` on its underlying `RefiningExtension`. -/
theorem OpenDimExtension.breaksSealing {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : OpenDimExtension O₁ O₂) : ¬ SealingConstraint ext.base :=
  fun hSeal => ext.breakNewObsNe (hSeal ext.breakA ext.breakB ext.breakOldObsEq)

/-- A sealed extension cannot support any `OpenDimExtension` (`开维` rejects vacuous extensions). -/
theorem sealedExtensionCannotOpenDim {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (r : RefiningExtension O₁ O₂) (hSeal : SealingConstraint r) :
    ¬ Nonempty { e : OpenDimExtension O₁ O₂ // e.base = r } :=
  fun ⟨⟨e, hEq⟩⟩ => e.breaksSealing (hEq ▸ hSeal)

/-- Ticket 1 (Conservative Embedding): every universal invariant on `O₁.State` lifts losslessly
along `ext.base.projState` (and drops back via `ext.embedState` using `ext.sectionEq`). -/
theorem OpenDimExtension.conservativeTheoremLift {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : OpenDimExtension O₁ O₂) (P : O₁.State → Prop) :
    (∀ s₁ : O₁.State, P s₁) ↔ (∀ s₂ : O₂.State, P (ext.base.projState s₂)) :=
  ⟨fun h s₂ => h (ext.base.projState s₂),
   fun h s₁ => (ext.sectionEq s₁) ▸ h (ext.embedState s₁)⟩

/-- Conservative lifting of `O₁.live c₁` across an `OpenDimExtension`. -/
theorem OpenDimExtension.conservativeLiveLift {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : OpenDimExtension O₁ O₂) (c₁ : O₁.Ctx) :
    (∀ s₁ : O₁.State, O₁.live c₁ s₁) ↔
      (∀ s₂ : O₂.State, O₂.live (ext.base.embedCtx c₁) s₂) :=
  ⟨fun h s₂ => (ext.base.ctxFaithful c₁ s₂).mpr (h (ext.base.projState s₂)),
   fun h s₁ => (ext.sectionEq s₁) ▸ ((ext.base.ctxFaithful c₁ (ext.embedState s₁)).mp (h (ext.embedState s₁)))⟩

/-- Sequential composition of two `OpenDimExtension` transitions preserves the section and
lifts the earlier blindspot-breaking witness into `O₃`. -/
def OpenDimExtension.comp {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {O₃ : OntologyStage.{w}} (e₁₂ : OpenDimExtension O₁ O₂)
    (e₂₃ : OpenDimExtension O₂ O₃) : OpenDimExtension O₁ O₃ where
  base := e₁₂.base.comp e₂₃.base
  embedState s₁ := e₂₃.embedState (e₁₂.embedState s₁)
  sectionEq s₁ :=
    (congrArg e₁₂.base.projState (e₂₃.sectionEq (e₁₂.embedState s₁))).trans (e₁₂.sectionEq s₁)
  breakCtx := e₁₂.breakCtx
  breakA := e₂₃.embedState e₁₂.breakA
  breakB := e₂₃.embedState e₁₂.breakB
  breakOldObsEq :=
    (congrArg (fun x => O₁.obs (e₁₂.base.projState x)) (e₂₃.sectionEq e₁₂.breakA)).trans
      (e₁₂.breakOldObsEq.trans
        (congrArg (fun x => O₁.obs (e₁₂.base.projState x)) (e₂₃.sectionEq e₁₂.breakB)).symm)
  breakNewObsNe hObs3 :=
    have hObs2Proj :
        O₂.obs (e₂₃.base.projState (e₂₃.embedState e₁₂.breakA)) =
        O₂.obs (e₂₃.base.projState (e₂₃.embedState e₁₂.breakB)) :=
      e₂₃.base.obsRefines _ _ hObs3
    have hA : O₂.obs (e₂₃.base.projState (e₂₃.embedState e₁₂.breakA)) = O₂.obs e₁₂.breakA :=
      congrArg O₂.obs (e₂₃.sectionEq e₁₂.breakA)
    have hB : O₂.obs (e₂₃.base.projState (e₂₃.embedState e₁₂.breakB)) = O₂.obs e₁₂.breakB :=
      congrArg O₂.obs (e₂₃.sectionEq e₁₂.breakB)
    e₁₂.breakNewObsNe (hA.symm.trans (hObs2Proj.trans hB))
  breakLiveA :=
    Eq.mpr (congrArg (fun x => O₁.live e₁₂.breakCtx (e₁₂.base.projState x))
      (e₂₃.sectionEq e₁₂.breakA)) e₁₂.breakLiveA
  breakNotLiveB h :=
    e₁₂.breakNotLiveB (Eq.mp (congrArg (fun x => O₁.live e₁₂.breakCtx (e₁₂.base.projState x))
      (e₂₃.sectionEq e₁₂.breakB)) h)

/-- Dependent Sigma-fiber stage extension (`Σ (s : O.State), Coord s`), adjoining a new
coordinate family `Coord` only where needed rather than forming a flat global product. -/
def sigmaStage (O : OntologyStage.{u}) (Coord : O.State → Type u) (B : Type u)
    (obsExtra : (s : O.State) → Coord s → B)
    (liveExtra : (s : O.State) → Coord s → Prop) : OntologyStage.{u} where
  State := Sigma Coord
  Obs := O.Obs × B
  Ctx := Option O.Ctx
  obs p := (O.obs p.1, obsExtra p.1 p.2)
  live
    | some c, p => O.live c p.1
    | none, p => liveExtra p.1 p.2

/-- Base `RefiningExtension` from `O` to `sigmaStage O Coord B obsExtra liveExtra`. -/
def sigmaRefiningExtension (O : OntologyStage.{u}) (Coord : O.State → Type u) (B : Type u)
    (obsExtra : (s : O.State) → Coord s → B)
    (liveExtra : (s : O.State) → Coord s → Prop) :
    RefiningExtension O (sigmaStage O Coord B obsExtra liveExtra) where
  projState p := p.1
  obsRefines _ _ h := congrArg Prod.fst h
  embedCtx := Option.some
  ctxFaithful _ _ := Iff.rfl

/-- Constructive `OpenDimExtension` onto a dependent Sigma fiber given a section `defaultCoord`
and two base-merged, witness-separated Sigma points. -/
def sigmaOpenDimExtension (O : OntologyStage.{u}) (Coord : O.State → Type u) (B : Type u)
    (obsExtra : (s : O.State) → Coord s → B)
    (liveExtra : (s : O.State) → Coord s → Prop)
    (defaultCoord : (s : O.State) → Coord s)
    (breakCtx : O.Ctx) (breakA breakB : Sigma Coord)
    (hOldObsEq : O.obs breakA.1 = O.obs breakB.1)
    (hNewObsNe : (O.obs breakA.1, obsExtra breakA.1 breakA.2) ≠
                 (O.obs breakB.1, obsExtra breakB.1 breakB.2))
    (hLiveA : O.live breakCtx breakA.1)
    (hNotLiveB : ¬ O.live breakCtx breakB.1) :
    OpenDimExtension O (sigmaStage O Coord B obsExtra liveExtra) where
  base := sigmaRefiningExtension O Coord B obsExtra liveExtra
  embedState s := ⟨s, defaultCoord s⟩
  sectionEq _ := rfl
  breakCtx := breakCtx
  breakA := breakA
  breakB := breakB
  breakOldObsEq := hOldObsEq
  breakNewObsNe := hNewObsNe
  breakLiveA := hLiveA
  breakNotLiveB := hNotLiveB

private def depBranchCoord : Bool → Type
  | true => Bool
  | false => PUnit

private def depBranchDefault : (b : Bool) → depBranchCoord b
  | true => false
  | false => PUnit.unit

private def depBranchObsExtra : (b : Bool) → depBranchCoord b → Bool
  | true, c => c
  | false, _ => false

private def depBranchLiveExtra : (b : Bool) → depBranchCoord b → Prop
  | true, c => c = true
  | false, _ => True

private def depBlindStage : OntologyStage.{0} where
  State := Bool
  Obs := Bool
  Ctx := PUnit
  obs _ := false
  live _ b := b = true

private theorem depSigmaObsNe :
    (depBlindStage.obs true, depBranchObsExtra true true) ≠
    (depBlindStage.obs false, depBranchObsExtra false PUnit.unit) := by
  intro h
  have hSnd : (true : Bool) = false := congrArg Prod.snd h
  exact Bool.noConfusion hSnd

/-- Finite `0`-axiom witness of dependent Sigma-fiber `开维`: only the `true` branch spawns
a `Bool` coordinate (`false` stays `PUnit`), breaking `depBlindStage`'s blindspot. -/
def dependentFiberOpenDimWitness :
    OpenDimExtension depBlindStage
      (sigmaStage depBlindStage depBranchCoord Bool depBranchObsExtra depBranchLiveExtra) :=
  sigmaOpenDimExtension depBlindStage depBranchCoord Bool depBranchObsExtra depBranchLiveExtra
    depBranchDefault PUnit.unit
    ⟨true, true⟩ ⟨false, PUnit.unit⟩
    rfl depSigmaObsNe rfl (fun h => Bool.noConfusion h)

/-! ## 6. Endogenous Behavioral-Quotient Dimension Genesis (`内生开维`) -/

/-- Constructive behavioral split witness on an existing stage `O`:
two states share the exact same coarse observation `O.obs`, yet an internal
decidable probe separates their `O.live splitCtx` outcomes without introducing
any external vocabulary or pre-allocated hidden register. -/
structure DynamicFiberSplit (O : OntologyStage.{u}) : Type u where
  splitCtx : O.Ctx
  probe : O.State → Bool
  probeSound : ∀ s : O.State, probe s = true ↔ O.live splitCtx s
  stateA : O.State
  stateB : O.State
  obsEq : O.obs stateA = O.obs stateB
  liveA : O.live splitCtx stateA
  notLiveB : ¬ O.live splitCtx stateB

/-- Witnessed positive probe evaluation on `split.stateA`. -/
theorem DynamicFiberSplit.probeStateA {O : OntologyStage.{u}}
    (split : DynamicFiberSplit O) : split.probe split.stateA = true :=
  (split.probeSound split.stateA).mpr split.liveA

/-- Witnessed negative probe evaluation on `split.stateB`. -/
theorem DynamicFiberSplit.probeStateB {O : OntologyStage.{u}}
    (split : DynamicFiberSplit O) : split.probe split.stateB = false :=
  match h : split.probe split.stateB with
  | false => rfl
  | true => False.elim (split.notLiveB ((split.probeSound split.stateB).mp h))

/-- Dependent Sigma-fiber branch: only observation classes flagged by `b = true`
spawn a behavioral quotient coordinate (`ULift Bool`), while unsplit classes stay `PUnit`. -/
def endogenousFiber (b : Bool) : Type u :=
  match b with
  | true => ULift.{u} Bool
  | false => PUnit.{u + 1}

/-- Default coordinate value at a fiber branch. -/
def endogenousDefaultAt (b : Bool) (v : Bool) : endogenousFiber.{u} b :=
  match b with
  | true => ULift.up v
  | false => PUnit.unit

/-- Observable projection on an endogenous fiber branch. -/
def endogenousObsAt (b : Bool) : endogenousFiber.{u} b → ULift.{u} Bool :=
  match b with
  | true => fun c => c
  | false => fun _ => ULift.up false

/-- Live predicate on an endogenous fiber branch. -/
def endogenousLiveAt (b : Bool) : endogenousFiber.{u} b → Prop :=
  match b with
  | true => fun c => c.down = true
  | false => fun _ => True

/-- On any flagged split class (`b = true`), the endogenous observation reads back `ULift.up v`. -/
theorem endogenousObsAtEq {b : Bool} (hb : b = true) (v : Bool) :
    endogenousObsAt.{u} b (endogenousDefaultAt.{u} b v) = ULift.up v := by
  subst hb
  rfl

/-- State-indexed dependent Sigma coordinate generated endogenously from `inSplitClass`. -/
def endogenousCoord {O : OntologyStage.{u}} (inSplitClass : O.Obs → Bool) (s : O.State) : Type u :=
  endogenousFiber.{u} (inSplitClass (O.obs s))

/-- Endogenous section coordinate populated from the behavioral probe outcome. -/
def endogenousDefault {O : OntologyStage.{u}}
    (split : DynamicFiberSplit O) (inSplitClass : O.Obs → Bool) (s : O.State) :
    endogenousCoord inSplitClass s :=
  endogenousDefaultAt.{u} (inSplitClass (O.obs s)) (split.probe s)

/-- Endogenous extra observation coordinate on the spawned Sigma fiber. -/
def endogenousObsExtra {O : OntologyStage.{u}}
    (inSplitClass : O.Obs → Bool) (s : O.State) :
    endogenousCoord inSplitClass s → ULift.{u} Bool :=
  endogenousObsAt.{u} (inSplitClass (O.obs s))

/-- Endogenous extra live predicate on the spawned Sigma fiber. -/
def endogenousLiveExtra {O : OntologyStage.{u}}
    (inSplitClass : O.Obs → Bool) (s : O.State) :
    endogenousCoord inSplitClass s → Prop :=
  endogenousLiveAt.{u} (inSplitClass (O.obs s))

/-- Stage obtained by attaching the endogenous behavioral-quotient Sigma fiber to `O`. -/
def endogenousSigmaStage (O : OntologyStage.{u}) (inSplitClass : O.Obs → Bool) :
    OntologyStage.{u} :=
  sigmaStage O (endogenousCoord inSplitClass) (ULift.{u} Bool)
    (endogenousObsExtra inSplitClass) (endogenousLiveExtra inSplitClass)

/-- **Endogenous Sigma-Fiber Dimension Genesis (`endogenousSigmaGenesis`, P4 construction):**
any `DynamicFiberSplit O` whose shared coarse class `O.obs split.stateA` is flagged by
`inSplitClass` automatically induces a verified `OpenDimExtension` (`开维`) onto
`endogenousSigmaStage O inSplitClass`, satisfying conservative embedding (`sectionEq`) and
non-vacuous blindspot breaking without any pre-existing external dimension label. -/
@[pillar P4 construction, analogous_to gapUnsaid]
def endogenousSigmaGenesis {O : OntologyStage.{u}}
    (split : DynamicFiberSplit O)
    (inSplitClass : O.Obs → Bool)
    (hIn : inSplitClass (O.obs split.stateA) = true) :
    OpenDimExtension O (endogenousSigmaStage O inSplitClass) :=
  sigmaOpenDimExtension O
    (endogenousCoord inSplitClass)
    (ULift.{u} Bool)
    (endogenousObsExtra inSplitClass)
    (endogenousLiveExtra inSplitClass)
    (endogenousDefault split inSplitClass)
    split.splitCtx
    ⟨split.stateA, endogenousDefault split inSplitClass split.stateA⟩
    ⟨split.stateB, endogenousDefault split inSplitClass split.stateB⟩
    split.obsEq
    (by
      intro hPair
      have hSnd :
          endogenousObsExtra inSplitClass split.stateA
            (endogenousDefault split inSplitClass split.stateA) =
          endogenousObsExtra inSplitClass split.stateB
            (endogenousDefault split inSplitClass split.stateB) :=
        congrArg Prod.snd hPair
      have hInB : inSplitClass (O.obs split.stateB) = true :=
        split.obsEq ▸ hIn
      have hA :
          endogenousObsExtra inSplitClass split.stateA
            (endogenousDefault split inSplitClass split.stateA) =
          ULift.up true :=
        (endogenousObsAtEq hIn (split.probe split.stateA)).trans
          (congrArg ULift.up split.probeStateA)
      have hB :
          endogenousObsExtra inSplitClass split.stateB
            (endogenousDefault split inSplitClass split.stateB) =
          ULift.up false :=
        (endogenousObsAtEq hInB (split.probe split.stateB)).trans
          (congrArg ULift.up split.probeStateB)
      have hEq : (true : Bool) = false :=
        congrArg ULift.down (hA.symm.trans (hSnd.trans hB))
      exact Bool.noConfusion hEq)
    split.liveA
    split.notLiveB

/-- Every `endogenousSigmaGenesis` step breaks `SealingConstraint`. -/
theorem endogenousGenesisBreaksSealing {O : OntologyStage.{u}}
    (split : DynamicFiberSplit O)
    (inSplitClass : O.Obs → Bool)
    (hIn : inSplitClass (O.obs split.stateA) = true) :
    ¬ SealingConstraint (endogenousSigmaGenesis split inSplitClass hIn).base :=
  (endogenousSigmaGenesis split inSplitClass hIn).breaksSealing

/-- **Split Healing Theorem (`endogenousGenesisHealsSplit`):**
within the flagged coarse class, equal observations in `endogenousSigmaStage` force equal
`O.live split.splitCtx` verdicts, closing the behavioral split. -/
theorem endogenousGenesisHealsSplit {O : OntologyStage.{u}}
    (split : DynamicFiberSplit O)
    (inSplitClass : O.Obs → Bool)
    (hIn : inSplitClass (O.obs split.stateA) = true)
    {s₁ s₂ : O.State}
    (h₁ : inSplitClass (O.obs s₁) = true)
    (h₂ : inSplitClass (O.obs s₂) = true)
    (hObs2 :
      (endogenousSigmaStage O inSplitClass).obs
          ((endogenousSigmaGenesis split inSplitClass hIn).embedState s₁) =
      (endogenousSigmaStage O inSplitClass).obs
          ((endogenousSigmaGenesis split inSplitClass hIn).embedState s₂)) :
    O.live split.splitCtx s₁ ↔ O.live split.splitCtx s₂ := by
  have hSnd :
      endogenousObsExtra inSplitClass s₁ (endogenousDefault split inSplitClass s₁) =
      endogenousObsExtra inSplitClass s₂ (endogenousDefault split inSplitClass s₂) :=
    congrArg Prod.snd hObs2
  have h1Eq :
      endogenousObsExtra inSplitClass s₁ (endogenousDefault split inSplitClass s₁) =
      ULift.up (split.probe s₁) :=
    endogenousObsAtEq h₁ (split.probe s₁)
  have h2Eq :
      endogenousObsExtra inSplitClass s₂ (endogenousDefault split inSplitClass s₂) =
      ULift.up (split.probe s₂) :=
    endogenousObsAtEq h₂ (split.probe s₂)
  have hProbeEq : split.probe s₁ = split.probe s₂ :=
    congrArg ULift.down (h1Eq.symm.trans (hSnd.trans h2Eq))
  exact ⟨fun hl => (split.probeSound s₂).mp (hProbeEq ▸ (split.probeSound s₁).mpr hl),
         fun hr => (split.probeSound s₁).mp (hProbeEq.symm ▸ (split.probeSound s₂).mpr hr)⟩

/-- **Genesis Separates the Split (`endogenousGenesisSeparatesSplit`):** the stage opened by
`endogenousSigmaGenesis` tells `split.stateA` from `split.stateB` on its own observation —
the pair that `O.obs` merged is no longer merged. -/
theorem endogenousGenesisSeparatesSplit {O : OntologyStage.{u}}
    (split : DynamicFiberSplit O)
    (inSplitClass : O.Obs → Bool)
    (hIn : inSplitClass (O.obs split.stateA) = true) :
    (endogenousSigmaStage O inSplitClass).obs
        ((endogenousSigmaGenesis split inSplitClass hIn).embedState split.stateA) ≠
      (endogenousSigmaStage O inSplitClass).obs
        ((endogenousSigmaGenesis split inSplitClass hIn).embedState split.stateB) :=
  fun hEq => split.notLiveB
    ((endogenousGenesisHealsSplit split inSplitClass hIn hIn
      ((congrArg inSplitClass split.obsEq).symm.trans hIn) hEq).mp split.liveA)

/-! ### Mother lemma `观盲 ⇄ 开维` -/

/-- Single-carrier stage reading `obs : S → Q` with one live predicate (`Ctx := PUnit`): the
smallest `OntologyStage` on which an `agreeRefutesClosedCert`-shaped blindspot can be stated. -/
def obsLiveStage {S Q : Type u} (obs : S → Q) (live : S → Prop) : OntologyStage.{u} where
  State := S
  Obs := Q
  Ctx := PUnit
  obs := obs
  live _ := live

/-- **Mother constructor (`DynamicFiberSplit.ofAgreeWitness`, `观盲 ⇄ 开维`):**
the hypothesis triple of `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`, read at
`Agree := (O.obs · = O.obs ·)` and `PropU := O.live ctx` (`hAgree`, `hYes`, `hNo`), together with
one decidable probe sound for `O.live ctx`, *is* a `DynamicFiberSplit O`. The triple that refutes
every `O.obs`-closed certificate is the same datum that opens a dimension; the probe is the only
addition. -/
def DynamicFiberSplit.ofAgreeWitness {O : OntologyStage.{u}} (ctx : O.Ctx)
    (probe : O.State → Bool) (probeSound : ∀ s : O.State, probe s = true ↔ O.live ctx s)
    {a b : O.State} (hAgree : O.obs a = O.obs b)
    (hYes : O.live ctx a) (hNo : ¬ O.live ctx b) : DynamicFiberSplit O where
  splitCtx := ctx
  probe := probe
  probeSound := probeSound
  stateA := a
  stateB := b
  obsEq := hAgree
  liveA := hYes
  notLiveB := hNo

/-- **Mother Lemma (`endogenousGenesisOfAgreeWitness`, P1 obstruction ⇄ P4 construction, `0` axioms):**
from one `agreeRefutesClosedCert` triple at `(O.obs, O.live ctx)` and one decidable sound probe,
on any coarse class `inSplitClass` containing the merged pair:
(1) every `O.obs`-closed certificate for `O.live ctx` fails (the blindspot, `观盲`);
(2) `endogenousSigmaGenesis` on `DynamicFiberSplit.ofAgreeWitness` breaks `SealingConstraint`;
(3) the opened stage separates `a` from `b` (`开维`);
(4) on the flagged class, equal new observations force equal `O.live ctx` verdicts (the split heals). -/
theorem endogenousGenesisOfAgreeWitness {O : OntologyStage.{u}} (ctx : O.Ctx)
    (probe : O.State → Bool) (probeSound : ∀ s : O.State, probe s = true ↔ O.live ctx s)
    {a b : O.State} (hAgree : O.obs a = O.obs b)
    (hYes : O.live ctx a) (hNo : ¬ O.live ctx b)
    (inSplitClass : O.Obs → Bool) (hIn : inSplitClass (O.obs a) = true) :
    (∀ cert : O.State → Prop, Closed (fun x y => O.obs x = O.obs y) cert →
      ¬ ((∀ u, O.live ctx u → cert u) ∧ (∀ u, cert u → O.live ctx u))) ∧
    ¬ SealingConstraint
      (endogenousSigmaGenesis
        (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo)
        inSplitClass hIn).base ∧
    (endogenousSigmaStage O inSplitClass).obs
        ((endogenousSigmaGenesis
          (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo)
          inSplitClass hIn).embedState a) ≠
      (endogenousSigmaStage O inSplitClass).obs
        ((endogenousSigmaGenesis
          (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo)
          inSplitClass hIn).embedState b) ∧
    (∀ s₁ s₂ : O.State,
      inSplitClass (O.obs s₁) = true → inSplitClass (O.obs s₂) = true →
      (endogenousSigmaStage O inSplitClass).obs
          ((endogenousSigmaGenesis
            (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo)
            inSplitClass hIn).embedState s₁) =
        (endogenousSigmaStage O inSplitClass).obs
          ((endogenousSigmaGenesis
            (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo)
            inSplitClass hIn).embedState s₂) →
      (O.live ctx s₁ ↔ O.live ctx s₂)) :=
  ⟨fun cert hClosed =>
     (agreeRefutesClosedCert (Agree := fun x y => O.obs x = O.obs y) (PropU := O.live ctx)
       hAgree hYes hNo cert hClosed).2.2,
   endogenousGenesisBreaksSealing
     (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo) inSplitClass hIn,
   endogenousGenesisSeparatesSplit
     (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo) inSplitClass hIn,
   fun _ _ h₁ h₂ hObs2 => endogenousGenesisHealsSplit
     (DynamicFiberSplit.ofAgreeWitness ctx probe probeSound hAgree hYes hNo)
     inSplitClass hIn h₁ h₂ hObs2⟩

/-- Deterministic action-trace rollout over an arbitrary transition system `step`. -/
def runActionTrace {S : Type u} {Act : Type v} (step : S → Act → S) : List Act → S → S
  | [], s => s
  | a :: rest, s => runActionTrace step rest (step s a)

/-- Convert a finite action-history behavioral divergence into a `DynamicFiberSplit`. -/
def historySplitToDynamicSplit {O : OntologyStage.{u}} {Act : Type v}
    (step : O.State → Act → O.State)
    (hist : List Act)
    (safe : O.State → Bool)
    (splitCtx : O.Ctx)
    (hLive : ∀ s : O.State, safe (runActionTrace step hist s) = true ↔ O.live splitCtx s)
    (stateA stateB : O.State)
    (hObs : O.obs stateA = O.obs stateB)
    (hSafeA : safe (runActionTrace step hist stateA) = true)
    (hSafeB : safe (runActionTrace step hist stateB) = false) :
    DynamicFiberSplit O :=
  DynamicFiberSplit.ofAgreeWitness splitCtx (fun s => safe (runActionTrace step hist s)) hLive
    hObs ((hLive stateA).mp hSafeA)
    (fun hl => Bool.noConfusion (hSafeB.symm.trans ((hLive stateB).mpr hl)))

/-- **Dynamical History-Quotient Genesis (`endogenousHistoryGenesis`):**
derives a verified `OpenDimExtension` directly from a dynamical transition `step`, action
history `hist`, and two coarse-merged states whose rollout outcomes diverge. -/
def endogenousHistoryGenesis {O : OntologyStage.{u}} {Act : Type v}
    (step : O.State → Act → O.State)
    (hist : List Act)
    (safe : O.State → Bool)
    (splitCtx : O.Ctx)
    (hLive : ∀ s : O.State, safe (runActionTrace step hist s) = true ↔ O.live splitCtx s)
    (stateA stateB : O.State)
    (hObs : O.obs stateA = O.obs stateB)
    (hSafeA : safe (runActionTrace step hist stateA) = true)
    (hSafeB : safe (runActionTrace step hist stateB) = false)
    (inSplitClass : O.Obs → Bool)
    (hIn : inSplitClass (O.obs stateA) = true) :
    OpenDimExtension O (endogenousSigmaStage O inSplitClass) :=
  endogenousSigmaGenesis
    (historySplitToDynamicSplit step hist safe splitCtx hLive stateA stateB hObs hSafeA hSafeB)
    inSplitClass
    hIn

/-- Sequential composition of two endogenous `OpenDimExtension` transitions preserves the
conservative section and breaks `SealingConstraint`. -/
def endogenousGenesisChainComp {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {O₃ : OntologyStage.{w}} (e₁₂ : OpenDimExtension O₁ O₂)
    (e₂₃ : OpenDimExtension O₂ O₃) :
    { e : OpenDimExtension O₁ O₃ // ¬ SealingConstraint e.base } :=
  let c := e₁₂.comp e₂₃
  ⟨c, c.breaksSealing⟩

private inductive EndoDemoState where
  | blindLive
  | blindFail
  | separateSafe

private def endoDemoObs : EndoDemoState → Bool
  | .blindLive => false
  | .blindFail => false
  | .separateSafe => true

private def endoDemoStep : EndoDemoState → Unit → EndoDemoState
  | .blindLive, _ => .blindLive
  | .blindFail, _ => .blindFail
  | .separateSafe, _ => .separateSafe

private def endoDemoSafe : EndoDemoState → Bool
  | .blindLive => true
  | .blindFail => false
  | .separateSafe => true

private def endoDemoStage : OntologyStage.{0} where
  State := EndoDemoState
  Obs := Bool
  Ctx := Unit
  obs := endoDemoObs
  live _ s := endoDemoSafe (runActionTrace endoDemoStep [()] s) = true

private def endoDemoSplitClass : Bool → Bool
  | false => true
  | true => false

/-- Finite `0`-axiom dynamical witness of `endogenousHistoryGenesis`: `blindLive` and
`blindFail` share coarse obs `false` and separate along a 1-step rollout, spawning
`ULift Bool` only on the `false` class while `separateSafe` remains `PUnit`. -/
def endogenousDynamicsGenesisWitness :
    OpenDimExtension endoDemoStage
      (endogenousSigmaStage endoDemoStage endoDemoSplitClass) :=
  @endogenousHistoryGenesis endoDemoStage Unit
    endoDemoStep [()] endoDemoSafe ()
    (fun _ => Iff.rfl)
    EndoDemoState.blindLive EndoDemoState.blindFail rfl rfl rfl
    endoDemoSplitClass rfl

end Dao.Core.Kernel.Openness
