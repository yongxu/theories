prelude
import Init.Data.List.Basic
import Dao.Core.Kernel.Unfolding

set_option genInjectivity false

/-!
# Modal Observation, Indistinguishability Bus, Hidden-Stock Floors & Write-Graph Cuts (P1 观与盲)

Distilled from earlier modal-kernel, optimum-base, closed-capture, and write-graph modules.

**Main theorem.** `agreeRefutesClosedCert`: whenever two points agree under `Agree` and split a property, no `Agree`-closed certificate is both sound and complete for that property.

Unifies relational modal box/closure (`Box`, `Closed`), the indistinguishability bus (`FiberSplit`,
`agreeRefutesClosedCert`, `wideningRefinesSeparates`), exact summaries (`ExactSummary`,
`exactSummaryIffFibers`), un-coupled hidden-stock floors (`Exceeds`, `Rising`, `Room`, `Frontier`,
`optimaLackOfBound`, `optimumEndsBeyond`), closed-capture self-sealing locks (`Unread`, `paced`,
`Locked`, `lockedStays`), and backward provenance write-graph cuts (`WriteGraph`, `AirGapCut`,
`airgapCutPreservesExternalPassthrough`), built over `prelude` + `Init.Data.List.Basic` only.
-/

namespace Dao.Core.Kernel.Observation

open Dao.Core.Kernel.Unfolding

universe u v w x

/-! ## 1. Modal Box & Closure -/

/-- Relational modal box: `P` holds at every `R`-successor of `x`. -/
def Box {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) : Prop :=
  ∀ y, R x y → P y

/-- `P` is closed under `R`: every `P`-state satisfies `Box R P`. -/
def Closed {S : Type u} (R : S → S → Prop) (P : S → Prop) : Prop :=
  ∀ x, P x → Box R P x

/-- `Box` is monotone in its predicate argument. -/
theorem boxMono {S : Type u} {R : S → S → Prop} {P Q : S → Prop}
    (hSub : ∀ x, P x → Q x) {x : S} (hBox : Box R P x) : Box R Q x :=
  fun y hxy => hSub y (hBox y hxy)

/-- `Box` is antitone in its transition relation: refining `R` preserves `Box`. -/
theorem boxAntitoneRel {S : Type u} {R R' : S → S → Prop}
    (hRefines : ∀ x y, R' x y → R x y) {P : S → Prop} {x : S} (hBox : Box R P x) :
    Box R' P x :=
  fun y hxy => hBox y (hRefines x y hxy)

/-- `Closed R P` is equivalent to relation-respecting invariance `∀ x y, R x y → P x → P y`. -/
theorem closedIffRespects {S : Type u} {R : S → S → Prop} {P : S → Prop} :
    Closed R P ↔ ∀ x y, R x y → P x → P y :=
  ⟨fun h x y hr hx => h x hx y hr, fun h x hx y hr => h x y hr hx⟩

/-- Refining a relation preserves every closed predicate. -/
theorem closedAntitoneRel {S : Type u} {R R' : S → S → Prop}
    (hRefines : ∀ x y, R' x y → R x y) {P : S → Prop} (hClosed : Closed R P) :
    Closed R' P :=
  fun x hx y hxy => hClosed x hx y (hRefines x y hxy)

/-- Stepwise process invariance is exact modal closure under `stepRel P`. -/
theorem closedIffProcessInvariant {S : Type u} {A : Type v}
    {P : Process S A} {I : S → Prop} :
    Closed (stepRel P) I ↔ Invariant P I :=
  ⟨fun hClosed s a t hStep hs => hClosed s hs t ⟨a, hStep⟩,
   fun hInv s hs t ⟨a, hStep⟩ => hInv s a t hStep hs⟩

/-- Mother Theorem (`respectingReadsAlike`, `0` axioms):
whenever one output `w` reads at most one answer up to `same` (`hOne`), an `R`-step `u₁ → u₂`
carries reading `a` from `j u₁` to `j u₂` (`hPass`), and `j u₂` reads `b`, then `same a b`. -/
theorem respectingReadsAlike {U : Type u} {W : Type v} {V : Type w}
    {R : U → U → Prop} {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {j : U → W} {u₁ u₂ : U} (hR : R u₁ u₂) {a b : V}
    (hPass : R u₁ u₂ → reads (j u₁) a → reads (j u₂) a)
    (ha : reads (j u₁) a) (hb : reads (j u₂) b) : same a b :=
  hOne (j u₂) a b (hPass hR ha) hb

/-- Universal modal firewall: if `P` is closed under `R`, entails `Target`, and `R u u₀` reaches
a counter-instance `¬ Target u₀`, then `¬ P u`. -/
theorem Closed.notEntails {U : Type u} {R : U → U → Prop} {P Target : U → Prop}
    (hClosed : Closed R P) (hEntails : ∀ u, P u → Target u)
    {u u₀ : U} (hRel : R u u₀) (hFails : ¬ Target u₀) : ¬ P u :=
  fun hu =>
    respectingReadsAlike (R := R)
      (reads := fun (c : Prop) (b : Bool) => Bool.casesOn b (¬ c) c)
      (same := fun (a b : Bool) => Bool.casesOn a True (Bool.casesOn b False True))
      (fun _ a => Bool.casesOn a
        (fun _ _ _ => trivial)
        (fun b => Bool.casesOn b (fun ha hb => hb ha) (fun _ _ => trivial)))
      (j := P) (a := true) (b := false) hRel
      (fun hR hPu => hClosed u hPu u₀ hR) hu (fun hPu₀ => hFails (hEntails u₀ hPu₀))

/-- Refutation form of `Closed.notEntails`. -/
theorem Closed.cannotEntail {U : Type u} {R : U → U → Prop} {P Target : U → Prop}
    (hClosed : Closed R P) {u u₀ : U} (hHolds : P u) (hRel : R u u₀) (hFails : ¬ Target u₀) :
    ¬ (∀ x, P x → Target x) :=
  fun hEntails => hClosed.notEntails hEntails hRel hFails hHolds

/-! ## 2. Indistinguishability Bus & Fiber Splitting -/

/-- A predicate `P` splits a fiber of `proj` when two states with equal projection differ on `P`. -/
def FiberSplit {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop) : Prop :=
  Exists fun x => Exists fun y => proj x = proj y ∧ P x ∧ ¬ P y

theorem notClosedOfFiberSplit {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hSplit : FiberSplit proj P) :
    ¬ Closed (fun x y => proj x = proj y) P :=
  fun hClosed => match hSplit with
    | ⟨x, y, hEq, hx, hy⟩ => hy (hClosed x hx y hEq)

theorem closedNotFiberSplit {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hClosed : Closed (fun x y => proj x = proj y) P) :
    ¬ FiberSplit proj P :=
  fun hSplit => notClosedOfFiberSplit hSplit hClosed

theorem closedIffNotFiberSplit {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop) [decP : ∀ s, Decidable (P s)] :
    Closed (fun x y => proj x = proj y) P ↔ ¬ FiberSplit proj P :=
  ⟨closedNotFiberSplit,
   fun hNo x hx y hEq => match decP y with
     | isTrue hy => hy
     | isFalse hny => False.elim (hNo ⟨x, y, hEq, hx, hny⟩)⟩

theorem notClosedIffNotNotFiberSplit {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop) [∀ s, Decidable (P s)] :
    ¬ Closed (fun x y => proj x = proj y) P ↔ ¬¬ FiberSplit proj P :=
  ⟨fun hNc hNf => hNc ((closedIffNotFiberSplit proj P).mpr hNf),
   fun hNnf hC => hNnf (closedNotFiberSplit hC)⟩

/-- Constructive search for a fiber-split partner of `x` across a list `ys`. -/
def findFiberWitnessFor {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop)
    (decP : ∀ s, Decidable (P s)) (decEq : ∀ x y : S₁, Decidable (proj x = proj y))
    (x : S₁) :
    ∀ ys : List S₁,
      Sum { y : S₁ // proj x = proj y ∧ ¬ P y }
          (PLift (∀ y, y ∈ ys → proj x = proj y → P y))
  | [] => .inr ⟨fun _ hy => nomatch hy⟩
  | y :: ys =>
    match decEq x y with
    | isTrue hEq =>
      match decP y with
      | isFalse hny => .inl ⟨y, hEq, hny⟩
      | isTrue hy =>
        match findFiberWitnessFor proj P decP decEq x ys with
        | .inl w => .inl w
        | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzx => by
            cases hz with
            | head => exact hy
            | tail _ hmem => exact hRest z hmem hzx⟩
    | isFalse hne =>
      match findFiberWitnessFor proj P decP decEq x ys with
      | .inl w => .inl w
      | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzx => by
          cases hz with
          | head => exact absurd hzx hne
          | tail _ hmem => exact hRest z hmem hzx⟩

/-- Constructive search for a `FiberSplit` pair across listed states `xs` and `ys`. -/
def findFiberWitness {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop)
    (decP : ∀ s, Decidable (P s)) (decEq : ∀ x y : S₁, Decidable (proj x = proj y))
    (ys : List S₁) :
    ∀ xs : List S₁,
      Sum { p : S₁ × S₁ // proj p.1 = proj p.2 ∧ P p.1 ∧ ¬ P p.2 }
          (PLift (∀ x, x ∈ xs → P x → ∀ y, y ∈ ys → proj x = proj y → P y))
  | [] => .inr ⟨fun _ hx => nomatch hx⟩
  | x :: xs =>
    match decP x with
    | isFalse hnx =>
      match findFiberWitness proj P decP decEq ys xs with
      | .inl w => .inl w
      | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzx => by
          cases hz with
          | head => exact absurd hzx hnx
          | tail _ hmem => exact hRest z hmem hzx⟩
    | isTrue hx =>
      match findFiberWitnessFor proj P decP decEq x ys with
      | .inl ⟨y, hEq, hny⟩ => .inl ⟨(x, y), hEq, hx, hny⟩
      | .inr ⟨hForX⟩ =>
        match findFiberWitness proj P decP decEq ys xs with
        | .inl w => .inl w
        | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzz => by
            cases hz with
            | head => exact fun y hy hEq => hForX y hy hEq
            | tail _ hmem => exact hRest z hmem hzz⟩

/-- Exact constructive characterization of `FiberSplit` on a listed finite carrier. -/
theorem fiberSplitIffNotClosed {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop)
    [decP : ∀ s, Decidable (P s)] [decEq : DecidableEq S₂]
    {all : List S₁} (hAll : ∀ s, s ∈ all) :
    FiberSplit proj P ↔ ¬ Closed (fun x y => proj x = proj y) P :=
  ⟨notClosedOfFiberSplit,
   fun hNotClosed =>
     match findFiberWitness proj P decP (fun x y => decEq (proj x) (proj y)) all all with
     | .inl ⟨⟨x, y⟩, hEq, hx, hny⟩ => ⟨x, y, hEq, hx, hny⟩
     | .inr ⟨hOk⟩ =>
       False.elim (hNotClosed fun x hx y hEq => hOk x (hAll x) hx y (hAll y) hEq)⟩

/-- Any `FiberSplit` along `q₁` persists to every coarser projection `q₂` factoring `q₁`. -/
theorem fiberSplitMapCoarsen {S₁ : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {q₁ : S₁ → Q₁} {q₂ : S₁ → Q₂} {P : S₁ → Prop}
    (hFactor : ∀ s t, q₁ s = q₁ t → q₂ s = q₂ t) (hSplit : FiberSplit q₁ P) :
    FiberSplit q₂ P :=
  match hSplit with
  | ⟨x, y, hEq, hx, hy⟩ => ⟨x, y, hFactor x y hEq, hx, hy⟩

/-- A judge right at two merged states forces their answers alike (`mergedReadsAlike`). -/
theorem mergedReadsAlike {Q : Type u} {W : Type v} {V : Type w}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {judge : Q → W} {k k' : Q} (hk : k = k') {a b : V}
    (ha : reads (judge k) a) (hb : reads (judge k') b) : same a b :=
  respectingReadsAlike (R := Eq) hOne hk
    (fun hEq hRead => Eq.subst (motive := fun z => reads (judge z) a) hEq hRead) ha hb

theorem judgeAlikeOn {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {D : S → Prop} {q : S → Q} {f : S → V} {judge : Q → W}
    (hJudge : ∀ s, D s → reads (judge (q s)) (f s)) :
    ∀ s t, D s → D t → q s = q t → same (f s) (f t) :=
  fun s t hs ht hq => mergedReadsAlike hOne hq (hJudge s hs) (hJudge t ht)

theorem mergedRefutesJudge {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {D : S → Prop} {q : S → Q} {f : S → V} {s t : S}
    (hs : D s) (ht : D t) (hq : q s = q t) (hApart : ¬ same (f s) (f t)) :
    ¬ Exists fun judge : Q → W => ∀ u, D u → reads (judge (q u)) (f u) :=
  fun ⟨_, hJudge⟩ => hApart (judgeAlikeOn hOne hJudge s t hs ht hq)

theorem realizedJudgeExact {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hResp : ∀ w a b, reads w a → same a b → reads w b)
    {D : S → Prop} {q : S → Q} {f : S → V} {pick : Q → W}
    (hPick : ∀ s, D s → Exists fun t => D t ∧ q t = q s ∧ reads (pick (q s)) (f t))
    (hAlike : ∀ s t, D s → D t → q s = q t → same (f s) (f t)) :
    ∀ s, D s → reads (pick (q s)) (f s) :=
  fun s hs =>
    match hPick s hs with
    | ⟨t, ht, hq, hRead⟩ => hResp (pick (q s)) (f t) (f s) hRead (hAlike t s ht hs hq)

/-- An `Agree`-closed certificate pointwise equivalent to `PropU` exists iff `PropU` is `Agree`-closed. -/
theorem factorizingCertIffClosed {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop} :
    (Exists fun cert : U → Prop => Closed Agree cert ∧ ∀ u, cert u ↔ PropU u) ↔
    Closed Agree PropU :=
  ⟨fun ⟨_, hClosed, hEq⟩ x hx y hAgree =>
     (hEq y).mp (hClosed x ((hEq x).mpr hx) y hAgree),
   fun hClosed => ⟨PropU, hClosed, fun _ => Iff.rfl⟩⟩

/-- **Common Indistinguishability Bus (P1 obstruction):**
whenever `Agree u₁ u₂` while `PropU u₁` and `¬ PropU u₂`, any `Agree`-closed certificate `cert`
cannot be both complete and sound. -/
theorem agreeRefutesClosedCert {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hClosed : Closed Agree cert) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  ⟨fun hSound => Closed.notEntails hClosed hSound hAgree hNo,
   fun hComp => hClosed u₁ (hComp u₁ hYes) u₂ hAgree,
   fun ⟨hComp, hSound⟩ => Closed.notEntails hClosed hSound hAgree hNo (hComp u₁ hYes)⟩

/-- Any refinement `AgreeWide ⊆ AgreeCoarse` preserves closure of every `AgreeCoarse`-closed predicate. -/
theorem wideningPreservesClosed {U : Type u} {AgreeCoarse AgreeWide : U → U → Prop}
    {P : U → Prop} (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    (hClosed : Closed AgreeCoarse P) : Closed AgreeWide P :=
  closedAntitoneRel hRefines hClosed

theorem wideningPairBreaksAgree {U : Type u} {AgreeWide : U → U → Prop}
    {PropU : U → Prop} {u₁ u₂ : U} (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hClosed : Closed AgreeWide PropU) : ¬ AgreeWide u₁ u₂ :=
  fun hAgree => hNo (hClosed u₁ hYes u₂ hAgree)

/-- **Strict Widening Separation (P1 construction):**
when `AgreeWide` refines `AgreeCoarse` (`hRefines`), `AgreeCoarse` merges a witnessed split
`(u₁, u₂)` (`PropU u₁ ∧ ¬ PropU u₂`), and `AgreeWide` admits an exact closed certificate for `PropU`:
(1) every `AgreeCoarse`-closed certificate stays `AgreeWide`-closed,
(2) `AgreeCoarse` admits no exact closed certificate for `PropU`,
(3) `AgreeWide` separates `u₁` from `u₂`, and
(4) `AgreeWide` strictly refines `AgreeCoarse`. -/
theorem wideningRefinesSeparates {U : Type u} {AgreeCoarse AgreeWide : U → U → Prop}
    {PropU : U → Prop}
    (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    {u₁ u₂ : U} (hCoarse : AgreeCoarse u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hWide : Exists fun cert : U → Prop => Closed AgreeWide cert ∧ ∀ u, cert u ↔ PropU u) :
    (∀ cert : U → Prop, Closed AgreeCoarse cert → Closed AgreeWide cert) ∧
    (¬ Exists fun cert : U → Prop => Closed AgreeCoarse cert ∧ ∀ u, cert u ↔ PropU u) ∧
    (¬ AgreeWide u₁ u₂) ∧
    (Exists fun x => Exists fun y => AgreeCoarse x y ∧ ¬ AgreeWide x y) :=
  have hWideClosed : Closed AgreeWide PropU := factorizingCertIffClosed.mp hWide
  have hSep : ¬ AgreeWide u₁ u₂ := wideningPairBreaksAgree hYes hNo hWideClosed
  ⟨fun _ hC => wideningPreservesClosed hRefines hC,
   fun ⟨cert, hC, hEq⟩ =>
     (agreeRefutesClosedCert hCoarse hYes hNo cert hC).2.2
       ⟨fun u hu => (hEq u).mpr hu, fun u hu => (hEq u).mp hu⟩,
   hSep,
   ⟨u₁, u₂, hCoarse, hSep⟩⟩

/-! ## 3. Exact Summaries & Contextual Factorization -/

/-- Contextual indistinguishability across a family of predicates `live : C → S → Prop`. -/
def ContextEq {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, live c s ↔ live c t

/-- Contextual dominance: every context keeping `s` live also keeps `t` live. -/
def ContextDominates {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, live c s → live c t

/-- Pointwise exact summary `q : S → Q` admitting a context-indexed decoder. -/
def ExactSummary {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) : Prop :=
  Exists fun decode : C → Q → Prop => ∀ c s, decode c (q s) ↔ live c s

/-- Canonical `Prop`-valued decoder of `P` through `q`. -/
def fiberDecode {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) (z : Q) : Prop :=
  Exists fun s => q s = z ∧ P s

theorem fiberDecodeExactIff {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) :
    (∀ s, fiberDecode q P (q s) ↔ P s) ↔ ∀ s t, q s = q t → P s → P t :=
  ⟨fun hExact s t hq =>
     mergedReadsAlike (reads := Iff) (same := fun a b => a → b)
       (fun _ _ _ h h' ha => h'.mp (h.mpr ha)) (judge := fiberDecode q P) hq (hExact s) (hExact t),
   fun hFib s => ⟨fun ⟨s', hq, hs'⟩ => hFib s' s hq hs', fun hs => ⟨s, rfl, hs⟩⟩⟩

theorem readsOffIffFibers {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) :
    (Exists fun d : Q → Prop => ∀ s, P s ↔ d (q s)) ↔ ∀ s t, q s = q t → (P s ↔ P t) :=
  ⟨fun ⟨d, hd⟩ s t hq =>
     mergedReadsAlike (reads := fun w a => a ↔ w) (same := Iff)
       (fun _ _ _ h h' => h.trans h'.symm) (judge := d) hq (hd s) (hd t),
   fun hFib =>
     ⟨fiberDecode q P,
      fun s => ((fiberDecodeExactIff q P).mpr (fun s t hq => (hFib s t hq).mp) s).symm⟩⟩

theorem exactSummaryIffFibers {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t :=
  ⟨fun ⟨decode, hDec⟩ s t hEq c =>
     mergedReadsAlike (reads := Iff) (same := Iff) (fun _ _ _ h h' => h.symm.trans h')
       (judge := decode c) hEq (hDec c s) (hDec c t),
   fun hFib =>
     ⟨fun c => fiberDecode q (live c),
      fun c => (fiberDecodeExactIff q (live c)).mpr fun s t hEq => (hFib s t hEq c).mp⟩⟩

theorem exactSummaryIffClosedFibers {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ c, Closed (fun s t => q s = q t) (live c) :=
  (exactSummaryIffFibers live q).trans
    ⟨fun hFib c s hs t hEq => (hFib s t hEq c).mp hs,
     fun hClosed s t hEq c => ⟨fun hs => hClosed c s hs t hEq, fun ht => hClosed c t ht s hEq.symm⟩⟩

theorem fiberSplitRefutesReadsOff {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hSplit : FiberSplit proj P) :
    ¬ Exists fun d : S₂ → Prop => ∀ s, P s ↔ d (proj s) :=
  match hSplit with
  | ⟨x, y, hEq, hx, hy⟩ => fun hRead =>
    hy (((readsOffIffFibers proj P).mp hRead x y hEq).mp hx)

theorem fiberSplitRefutesClosedCert {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hSplit : FiberSplit proj P)
    (cert : S₁ → Prop) (hClosed : Closed (fun x y => proj x = proj y) cert) :
    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) :=
  match hSplit with
  | ⟨_, _, hEq, hx, hy⟩ =>
    (@agreeRefutesClosedCert S₁ (fun x y => proj x = proj y) P _ _ hEq hx hy cert hClosed).2.2

/-- Quotient image of a relation `R : S → S → Prop` along `q : S → Q`. -/
def quotRel {S : Type u} {Q : Type v} (q : S → Q) (R : S → S → Prop) (k k' : Q) : Prop :=
  Exists fun s => Exists fun t => q s = k ∧ R s t ∧ q t = k'

theorem quotRelFunctionalIff {S : Type u} {Q : Type v} (q : S → Q) (R : S → S → Prop) :
    (∀ k y z, quotRel q R k y → quotRel q R k z → y = z) ↔
      ∀ s s', q s = q s' → ∀ t t', R s t → R s' t' → q t = q t' :=
  ⟨fun hFunc s s' hq t t' hR hR' =>
     mergedReadsAlike (reads := quotRel q R) (same := Eq) hFunc (judge := fun k => k) hq
       ⟨s, t, rfl, hR, rfl⟩ ⟨s', t', rfl, hR', rfl⟩,
   fun hAlike _ _ _ ⟨s, t, hs, hR, ht⟩ ⟨s', t', hs', hR', ht'⟩ =>
     ht.symm.trans ((hAlike s s' (hs.trans hs'.symm) t t' hR hR').trans ht')⟩

theorem realizedQuotientExistsIff {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : ∀ k, q (sectionMap k) = k) :
    (Exists fun reduced : Q → A → Q => ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  ⟨fun ⟨reduced, hComm⟩ s t hq a =>
     mergedReadsAlike (reads := fun w b => b = w)
       (fun _ _ _ h h' => h.trans h'.symm) (judge := fun k => reduced k a) hq
       (hComm s a) (hComm t a),
   fun hFib =>
     ⟨fun k a => q (next (sectionMap k) a),
      fun s a => hFib s (sectionMap (q s)) (hBack (q s)).symm a⟩⟩

/-! ## 4. Optimum Un-Coupled Hidden-Stock Floor -/

private theorem memConsCases {α : Type u} {a b : α} {q : List α} :
    b ∈ a :: q → b = a ∨ b ∈ q
  | .head _ => .inl rfl
  | .tail _ h => .inr h

/-- Sum of `q` over a list `as` (local helper keeping `Observation` independent of `Arithmetic`). -/
def sumOver {α : Type u} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: as, q => q a + sumOver as q

private theorem sumOverLe {α : Type u} {p q : α → Nat} :
    ∀ as : List α, (∀ a, a ∈ as → p a ≤ q a) → sumOver as p ≤ sumOver as q
  | [], _ => Nat.le_refl 0
  | a :: as, h =>
    Nat.add_le_add (h a (.head as)) (sumOverLe as fun b hb => h b (.tail a hb))

/-- The eligible alternatives no eligible alternative betters. -/
def Frontier {H : Type u} (eligible : H → Prop) (better : H → H → Prop) (a : H) : Prop :=
  eligible a ∧ ∀ b, eligible b → ¬ better b a

/-- One outcome exceeds another on a family `ds`. -/
def Exceeds {C : Type u} (ds : List C) (o' o : C → Nat) : Prop :=
  (∀ c, c ∈ ds → o c ≤ o' c) ∧ Exists fun c => c ∈ ds ∧ o c < o' c

/-- An order rises with a family `ds`: it ranks every outcome exceeding another on `ds` above it. -/
def Rising {C : Type u} (ds : List C) (better : (C → Nat) → (C → Nat) → Prop) : Prop :=
  ∀ o o', Exceeds ds o' o → better o' o

/-- Room beyond: an eligible outcome above another at a condition in `rest` is exceeded on `ds`. -/
def Room {C : Type u} (ds rest : List C) (eligible : (C → Nat) → Prop) : Prop :=
  ∀ o o', eligible o → eligible o' → ∀ c, c ∈ rest → o' c < o c →
    Exists fun o'' => eligible o'' ∧ Exceeds ds o'' o

/-- At the least level beyond: no eligible outcome stands lower at any condition in `rest`. -/
def Least {C : Type u} (rest : List C) (eligible : (C → Nat) → Prop) (o : C → Nat) : Prop :=
  ∀ c, c ∈ rest → ∀ o', eligible o' → o c ≤ o' c

theorem Exceeds.totalLt {C : Type u} {o o' : C → Nat} :
    ∀ {ds : List C}, Exceeds ds o' o → sumOver ds o < sumOver ds o'
  | [], ⟨_, _, mem, _⟩ => nomatch mem
  | a :: ds, ⟨le, c, mem, lt⟩ => match memConsCases mem with
    | .inl same =>
      Eq.subst (motive := fun n => n ≤ o' a + sumOver ds o')
        (Nat.succ_add (o a) (sumOver ds o))
        (Nat.add_le_add (Eq.subst (motive := fun y => o y < o' y) same lt)
          (sumOverLe ds fun b listed => le b (.tail a listed)))
    | .inr rest =>
      Nat.add_le_add (le a (.head ds))
        (Exceeds.totalLt ⟨fun b listed => le b (.tail a listed), c, rest, lt⟩)

/-- The family's total stock is a rising order. -/
theorem risingTotal {C : Type u} (ds : List C) : Rising ds fun o' o => sumOver ds o < sumOver ds o' :=
  fun _ _ exceeds => exceeds.totalLt

theorem Rising.mono {C : Type u} {ds : List C} {better better' : (C → Nat) → (C → Nat) → Prop}
    (rising : Rising ds better) (above : ∀ o' o, better o' o → better' o' o) : Rising ds better' :=
  fun o o' exceeds => above o' o (rising o o' exceeds)

theorem leastIff {C : Type u} {ds rest : List C} {eligible : (C → Nat) → Prop} :
    (∀ better, Rising ds better → ∀ o, Frontier eligible better o → Least rest eligible o) ↔
      ∀ o o', eligible o → eligible o' → ∀ c, c ∈ rest → o' c < o c →
        ¬ ¬ Exists fun o'' => eligible o'' ∧ Exceeds ds o'' o :=
  ⟨fun drives o o' eligibleO eligibleO' c mem lower unbeaten =>
      Nat.not_le_of_gt lower
        (drives (fun o₁ o₂ => Exceeds ds o₁ o₂) (fun _ _ exceeds => exceeds) o
          ⟨eligibleO, fun o'' eligible'' exceeds => unbeaten ⟨o'', eligible'', exceeds⟩⟩
          c mem o' eligibleO'),
   fun beaten _ rising o optimum c mem o' eligibleO' => Nat.ge_of_not_lt fun lower =>
      beaten o o' optimum.1 eligibleO' c mem lower fun ⟨o'', eligible'', exceeds⟩ =>
        optimum.2 o'' eligible'' (rising o o'' exceeds)⟩

/-- With room, every optimum of any rising order stands at the least level beyond. -/
theorem leastOfRoom {C : Type u} {ds rest : List C} {eligible : (C → Nat) → Prop}
    {better : (C → Nat) → (C → Nat) → Prop}
    (rising : Rising ds better) (room : Room ds rest eligible) {o : C → Nat}
    (optimum : Frontier eligible better o) : Least rest eligible o :=
  leastIff.mpr (fun o o' eligibleO eligibleO' c mem lower unbeaten =>
    unbeaten (room o o' eligibleO eligibleO' c mem lower)) better rising o optimum

/-- One unit moved from `c` to `d`. -/
def transfer {C : Type u} [DecidableEq C] (c d : C) (o : C → Nat) : C → Nat :=
  fun x => if x = c then o c - 1 else if x = d then o d + 1 else o x

/-- Shared units: eligible outcomes are closed under moving one unit from `rest` into `ds`. -/
def Shared {C : Type u} [DecidableEq C] (ds rest : List C) (eligible : (C → Nat) → Prop) : Prop :=
  ∀ o, eligible o → ∀ c d, c ∈ rest → d ∈ ds → 0 < o c → eligible (transfer c d o)

theorem transferExceeds {C : Type u} [DecidableEq C] {ds : List C} {c d : C}
    (out : ¬ c ∈ ds) (inside : d ∈ ds) (o : C → Nat) : Exceeds ds (transfer c d o) o :=
  have kept : ∀ x, x ∈ ds → transfer c d o x = if x = d then o d + 1 else o x :=
    fun _ listed => if_neg fun same => out (Eq.subst (motive := fun y => y ∈ ds) same listed)
  ⟨fun x listed => Nat.le_trans
      (match decEq x d with
        | .isTrue same =>
          Nat.le_trans (Nat.le_succ (o x))
            (Nat.le_of_eq ((congrArg (o · + 1) same).trans (if_pos same).symm))
        | .isFalse other => Nat.le_of_eq (if_neg other).symm)
      (Nat.le_of_eq (kept x listed).symm),
   d, inside, Nat.lt_of_lt_of_le (Nat.lt_succ_self (o d))
      (Nat.le_of_eq (((if_pos (rfl : d = d) : (if d = d then o d + 1 else o d) = o d + 1).symm).trans
        (kept d inside).symm))⟩

theorem Shared.room {C : Type u} [DecidableEq C] {ds rest : List C} {eligible : (C → Nat) → Prop}
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds)
    (shared : Shared ds rest eligible) : Room ds rest eligible :=
  fun o _ eligibleO _ c mem lower =>
    ⟨transfer c d o, shared o eligibleO c d mem inside (Nat.lt_of_le_of_lt (Nat.zero_le _) lower),
     transferExceeds (apart c mem) inside o⟩

theorem leastOfShared {C : Type u} [DecidableEq C] {ds rest : List C} {eligible : (C → Nat) → Prop}
    {better : (C → Nat) → (C → Nat) → Prop}
    (rising : Rising ds better) (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds)
    (shared : Shared ds rest eligible) {o : C → Nat} (optimum : Frontier eligible better o) :
    Least rest eligible o :=
  leastOfRoom rising (shared.room apart inside) optimum

theorem risingOptimumIff {C : Type u} {ds : List C} {eligible : (C → Nat) → Prop} {o : C → Nat} :
    (Exists fun better => Rising ds better ∧ Frontier eligible better o) ↔
      eligible o ∧ ∀ o', eligible o' → ¬ Exceeds ds o' o :=
  ⟨fun ⟨_, rising, optimum⟩ => ⟨optimum.1, fun o' eligibleO' exceeds =>
      optimum.2 o' eligibleO' (rising o o' exceeds)⟩,
   fun unexceeded => ⟨Exceeds ds, fun _ _ exceeds => exceeds, unexceeded⟩⟩

theorem optimaLackIff {C : Type u} {ds : List C} {eligible : (C → Nat) → Prop}
    {acceptable : (C → Nat) → Prop} :
    (∀ better, Rising ds better → ∀ o, Frontier eligible better o → ¬ acceptable o) ↔
      ∀ o, eligible o → (∀ o', eligible o' → ¬ Exceeds ds o' o) → ¬ acceptable o :=
  ⟨fun lacking o eligibleO unexceeded =>
      lacking (Exceeds ds) (fun _ _ exceeds => exceeds) o ⟨eligibleO, unexceeded⟩,
   fun lacking _ rising o optimum => lacking o optimum.1 fun o' eligibleO' exceeds =>
      optimum.2 o' eligibleO' (rising o o' exceeds)⟩

/-- With room, if every acceptable outcome satisfies `B ≤ o c` and some eligible outcome has
`low c < B`, then no optimum of any rising order is acceptable. -/
theorem optimaLackOfBound {C : Type u} {ds rest : List C} {eligible : (C → Nat) → Prop}
    (room : Room ds rest eligible) {c : C} (mem : c ∈ rest) {B : Nat}
    {acceptable : (C → Nat) → Prop} (bounded : ∀ o, acceptable o → B ≤ o c) {low : C → Nat}
    (eligibleLow : eligible low) (below : low c < B) :
    ∀ better, Rising ds better → ∀ o, Frontier eligible better o → ¬ acceptable o :=
  fun _ rising o optimum acceptableO => Nat.not_le_of_gt
    (Nat.lt_of_le_of_lt (leastOfRoom rising room optimum c mem low eligibleLow) below)
    (bounded o acceptableO)

theorem optimaLackIffBounded {C : Type u} {ds rest : List C} {c : C} (mem : c ∈ rest) {B : Nat}
    {acceptable : (C → Nat) → Prop} :
    (∀ eligible' : (C → Nat) → Prop, Room ds rest eligible' → (Exists fun o => eligible' o ∧ o c < B) →
        ∀ better, Rising ds better → ∀ o, Frontier eligible' better o → ¬ acceptable o) ↔
      ∀ o, acceptable o → B ≤ o c :=
  ⟨fun lacking o acceptableO => Nat.ge_of_not_lt fun below =>
      lacking (fun o' => o' = o)
        (fun _ _ same same' _ _ lower => by
          subst same; subst same'; exact absurd lower (Nat.lt_irrefl _))
        ⟨o, rfl, below⟩ (Exceeds ds) (fun _ _ exceeds => exceeds) o
        ⟨rfl, fun _ same exceeds => by
          subst same; exact match exceeds with | ⟨_, _, _, lt⟩ => Nat.lt_irrefl _ lt⟩
        acceptableO,
   fun bounded _ room ⟨_, eligibleLow, below⟩ =>
      optimaLackOfBound room mem bounded eligibleLow below⟩

/-- **Optimum Ends Beyond:** an optimum over observed `ds` with `Room` into unobserved `rest`
drives an unobserved condition `c ∈ rest` below `need`, breaking any activity requiring `need ≤ oOpt c`,
and `c` cannot belong to the coupled family `ds`. -/
theorem optimumEndsBeyond {C : Type u} {ds rest : List C} {eligible : (C → Nat) → Prop}
    {better : (C → Nat) → (C → Nat) → Prop}
    (rising : Rising ds better) (room : Room ds rest eligible)
    {oOpt : C → Nat} (optimum : Frontier eligible better oOpt)
    (apart : ∀ x, x ∈ rest → ¬ x ∈ ds)
    {coupled : C → Prop} (listed : ∀ x, coupled x → x ∈ ds)
    {c : C} (mem : c ∈ rest) {need : Nat}
    {oLow : C → Nat} (eligibleLow : eligible oLow) (below : oLow c < need)
    {active : Prop} (requiresNeed : active → need ≤ oOpt c) :
    oOpt c < need ∧ ¬ active ∧ ¬ coupled c :=
  have hLeast : oOpt c ≤ oLow c := leastOfRoom rising room optimum c mem oLow eligibleLow
  have hBroken : oOpt c < need := Nat.lt_of_le_of_lt hLeast below
  ⟨hBroken,
   fun hAct => Nat.not_le_of_gt hBroken (requiresNeed hAct),
   fun hCoup => apart c mem (listed c hCoup)⟩

/-! ## 5. Closed Capture 3-Premise Self-Sealing Lock -/

/-- One step of a two-level course: the fast level steps by `f`; the rule updates by `h` on
reading steps (`true`) and stays fixed otherwise (`false`). -/
def turn {S : Type u} {R : Type v} (f : S → R → S) (h : S → R → R) : Bool → S × R → S × R
  | true, p => (f p.1 p.2, h p.1 p.2)
  | false, p => (f p.1 p.2, p.2)

/-- The two-level course from `c` under reading schedule `reads : Nat → Bool`. -/
def paced {S : Type u} {R : Type v} (f : S → R → S) (h : S → R → R)
    (reads : Nat → Bool) (c : S × R) : Nat → S × R
  | 0 => c
  | t + 1 => turn f h (reads t) (paced f h reads c t)

theorem pacedZero {S : Type u} {R : Type v} (f : S → R → S) (h : S → R → R)
    (reads : Nat → Bool) (c : S × R) : paced f h reads c 0 = c := rfl

theorem pacedSucc {S : Type u} {R : Type v} (f : S → R → S) (h : S → R → R)
    (reads : Nat → Bool) (c : S × R) (t : Nat) :
    paced f h reads c (t + 1) = turn f h (reads t) (paced f h reads c t) := rfl

theorem pacedShift {S : Type u} {R : Type v} (f : S → R → S) (h : S → R → R)
    (reads : Nat → Bool) (c : S × R) (a : Nat) :
    ∀ k, paced f h reads c (a + k) = paced f h (fun u => reads (a + u)) (paced f h reads c a) k
  | 0 => rfl
  | k + 1 =>
    (pacedSucc f h reads c (a + k)).trans
      ((congrArg (turn f h (reads (a + k))) (pacedShift f h reads c a k)).trans
        (pacedSucc f h (fun u => reads (a + u)) (paced f h reads c a) k).symm)

theorem staysTurned {S : Type u} {R : Type v} {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}
    {Q : S × R → Prop} (closed : ∀ b p, Q p → Q (turn f h b p)) (c : S × R)
    {t : Nat} (holds : Q (paced f h reads c t)) :
    ∀ k, Q (paced f h reads c (t + k))
  | 0 => holds
  | k + 1 => closed (reads (t + k)) _ (staysTurned closed c holds k)

/-- Neither the share's next value nor the rule read reads what lies beyond the share `B`. -/
def Unread {A : Type u} {B : Type v} {R : Type w}
    (f : A × B → R → A × B) (h : A × B → R → R) : Prop :=
  (∀ a b b' g, (f (a, b) g).1 = (f (a, b') g).1) ∧ ∀ a b b' g, h (a, b) g = h (a, b') g

theorem turnUnread {A : Type u} {B : Type v} {R : Type w}
    {f : A × B → R → A × B} {h : A × B → R → R} (unread : Unread f h) :
    ∀ (r : Bool) (p q : (A × B) × R), p.1.1 = q.1.1 → p.2 = q.2 →
      (turn f h r p).1.1 = (turn f h r q).1.1 ∧ (turn f h r p).2 = (turn f h r q).2
  | true, ((a, b), g), ((_, b'), _), rfl, rfl => ⟨unread.1 a b b' g, unread.2 a b b' g⟩
  | false, ((a, b), g), ((_, b'), _), rfl, rfl => ⟨unread.1 a b b' g, rfl⟩

/-- When `Unread f h`, courses starting alike in share and rule stay alike forever regardless of `B`. -/
theorem unreadCourse {A : Type u} {B : Type v} {R : Type w}
    {f : A × B → R → A × B} {h : A × B → R → R} (unread : Unread f h)
    (reads : Nat → Bool) {c c' : (A × B) × R} (same : c.1.1 = c'.1.1) (same' : c.2 = c'.2) :
    ∀ t : Nat,
      (paced f h reads c t).1.1 = (paced f h reads c' t).1.1 ∧
      (paced f h reads c t).2 = (paced f h reads c' t).2
  | 0 => ⟨same, same'⟩
  | t + 1 =>
    have ih := unreadCourse unread reads same same' t
    turnUnread unread (reads t) (paced f h reads c t) (paced f h reads c' t) ih.1 ih.2

/-- Courses stay alike in share and rule from every start alike in both iff `Unread f h`. -/
theorem coursesAlikeIffUnread {A : Type u} {B : Type v} {R : Type w}
    {f : A × B → R → A × B} {h : A × B → R → R} :
    (∀ (reads : Nat → Bool) (c c' : (A × B) × R), c.1.1 = c'.1.1 → c.2 = c'.2 → ∀ t,
      (paced f h reads c t).1.1 = (paced f h reads c' t).1.1 ∧
      (paced f h reads c t).2 = (paced f h reads c' t).2) ↔ Unread f h :=
  ⟨fun alike =>
     ⟨fun a b b' g => (alike (fun _ => true) ((a, b), g) ((a, b'), g) rfl rfl 1).1,
      fun a b b' g => (alike (fun _ => true) ((a, b), g) ((a, b'), g) rfl rfl 1).2⟩,
   fun unread reads _ _ same same' t => unreadCourse unread reads same same' t⟩

theorem readsBeyondOfApart {A : Type u} {B : Type v} {R : Type w}
    {f : A × B → R → A × B} {h : A × B → R → R} {reads : Nat → Bool}
    {c c' : (A × B) × R} (same : c.1.1 = c'.1.1) (same' : c.2 = c'.2) {t : Nat}
    (apart : ¬ ((paced f h reads c t).1.1 = (paced f h reads c' t).1.1 ∧
      (paced f h reads c t).2 = (paced f h reads c' t).2)) : ¬ Unread f h :=
  fun unread => apart (unreadCourse unread reads same same' t)

/-- Selection under a favouring rule does not lower the share under order `P`. -/
def Raises {S : Type u} {R : Type v} (P : S → S → Prop) (favours : R → Prop)
    (f : S → R → S) : Prop :=
  ∀ x g, favours g → P x (f x g)

/-- The rule read is monotone in both share and current rule state (non-degenerate, stateful). -/
def ReadsShare {S : Type u} {R : Type v} (P : S → S → Prop) (M : R → R → Prop)
    (h : S → R → R) : Prop :=
  ∀ x y g g', P x y → M g g' → M (h x g) (h y g')

/-- Locked: the rule in force favours, and is no higher than what reading the share gives. -/
def Locked {S : Type u} {R : Type v} (M : R → R → Prop) (favours : R → Prop)
    (h : S → R → R) (c : S × R) : Prop :=
  favours c.2 ∧ M c.2 (h c.1 c.2)

/-- One turn preserves `Locked` and raises neither share nor rule downward. -/
theorem turnLocked {S : Type u} {R : Type v} {P : S → S → Prop} {M : R → R → Prop}
    {favours : R → Prop} {f : S → R → S} {h : S → R → R}
    (hMRefl : ∀ g, M g g) (hMTrans : ∀ {a b c}, M a b → M b c → M a c)
    (raises : Raises P favours f) (monotone : ReadsShare P M h)
    (upper : ∀ {g g'}, M g g' → favours g → favours g') :
    ∀ (b : Bool) (p : S × R), Locked M favours h p →
      Locked M favours h (turn f h b p) ∧ P p.1 (turn f h b p).1 ∧ M p.2 (turn f h b p).2
  | true, (x, g), lock =>
    ⟨⟨upper lock.2 lock.1, monotone x (f x g) g (h x g) (raises x g lock.1) lock.2⟩,
     raises x g lock.1, lock.2⟩
  | false, (x, g), lock =>
    ⟨⟨lock.1, hMTrans lock.2 (monotone x (f x g) g g (raises x g lock.1) (hMRefl g))⟩,
     raises x g lock.1, hMRefl g⟩

/-- 3-premise self-sealing lock (`Raises`, `ReadsShare`, `upper`): once `Locked`, stays locked for all `k : Nat`. -/
theorem lockedStays {S : Type u} {R : Type v} {P : S → S → Prop} {M : R → R → Prop}
    {favours : R → Prop} {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}
    (hMRefl : ∀ g, M g g) (hMTrans : ∀ {a b c}, M a b → M b c → M a c)
    (raises : Raises P favours f) (monotone : ReadsShare P M h)
    (upper : ∀ {g g'}, M g g' → favours g → favours g')
    {c : S × R} {t : Nat} (locked : Locked M favours h (paced f h reads c t)) :
    ∀ k, Locked M favours h (paced f h reads c (t + k)) :=
  staysTurned (fun b p lock => (turnLocked hMRefl hMTrans raises monotone upper b p lock).1) c locked

theorem lockedRises {S : Type u} {R : Type v} {P : S → S → Prop} {M : R → R → Prop}
    {favours : R → Prop} {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}
    (hMRefl : ∀ g, M g g) (hMTrans : ∀ {a b c}, M a b → M b c → M a c)
    (raises : Raises P favours f) (monotone : ReadsShare P M h)
    (upper : ∀ {g g'}, M g g' → favours g → favours g')
    {c : S × R} {t : Nat} (locked : Locked M favours h (paced f h reads c t)) (k : Nat) :
    P (paced f h reads c (t + k)).1 (paced f h reads c (t + k + 1)).1 ∧
      M (paced f h reads c (t + k)).2 (paced f h reads c (t + k + 1)).2 :=
  have turned := turnLocked hMRefl hMTrans raises monotone upper (reads (t + k)) _
    (lockedStays hMRefl hMTrans raises monotone upper locked k)
  ⟨turned.2.1, turned.2.2⟩

theorem lockedNotBelow {S : Type u} {R : Type v} {P : S → S → Prop} {M : R → R → Prop}
    {favours : R → Prop} {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}
    (hPRefl : ∀ x, P x x) (hPTrans : ∀ {a b c}, P a b → P b c → P a c)
    (hMRefl : ∀ g, M g g) (hMTrans : ∀ {a b c}, M a b → M b c → M a c)
    (raises : Raises P favours f) (monotone : ReadsShare P M h)
    (upper : ∀ {g g'}, M g g' → favours g → favours g')
    {c : S × R} {t : Nat} (locked : Locked M favours h (paced f h reads c t)) :
    ∀ k, P (paced f h reads c t).1 (paced f h reads c (t + k)).1 ∧
      M (paced f h reads c t).2 (paced f h reads c (t + k)).2 :=
  fun k =>
    (staysTurned
      (Q := fun q =>
        Locked M favours h q ∧ P (paced f h reads c t).1 q.1 ∧ M (paced f h reads c t).2 q.2)
      (fun b p held =>
        have turned := turnLocked hMRefl hMTrans raises monotone upper b p held.1
        ⟨turned.1, hPTrans held.2.1 turned.2.1, hMTrans held.2.2 turned.2.2⟩)
      c ⟨locked, hPRefl _, hMRefl _⟩ k).2

/-! ## 6. Pure `0`-Axiom Backward `WriteGraph` Closure & `AirGapCut` -/

/-- Directed write-influence graph over provenance nodes `V`. -/
structure WriteGraph (V : Type u) where
  edge : V → V → Prop

/-- Positive-length transitive write reachability `u ⟶⁺ v`. -/
inductive WriteReach {V : Type u} (G : WriteGraph V) : V → V → Prop where
  | one {a b : V} : G.edge a b → WriteReach G a b
  | more {a b c : V} : G.edge a b → WriteReach G b c → WriteReach G a c

theorem WriteReach.trans {V : Type u} {G : WriteGraph V} {a b c : V}
    (p : WriteReach G a b) (q : WriteReach G b c) : WriteReach G a c :=
  match p with
  | .one r => .more r q
  | .more r rest => .more r (rest.trans q)

/-- Nodes reachable in zero or more write hops from `policyWrite`. -/
def WriteClosure {V : Type u} (G : WriteGraph V) (policyWrite : V → Prop) (v : V) : Prop :=
  policyWrite v ∨ Exists fun p => policyWrite p ∧ WriteReach G p v

theorem policyWriteMemWriteClosure {V : Type u} (G : WriteGraph V)
    {policyWrite : V → Prop} {p : V} (hp : policyWrite p) :
    WriteClosure G policyWrite p :=
  Or.inl hp

theorem writeClosureClosed {V : Type u} (G : WriteGraph V) (policyWrite : V → Prop) :
    Closed G.edge (WriteClosure G policyWrite) := by
  intro u hu v hEdge
  cases hu with
  | inl hp => exact Or.inr ⟨u, hp, WriteReach.one hEdge⟩
  | inr h =>
    cases h with
    | intro p hp => exact Or.inr ⟨p, hp.1, WriteReach.trans hp.2 (WriteReach.one hEdge)⟩

theorem unprotectedBackedgeTaintsJudge {V : Type u} (G : WriteGraph V)
    {policyWrite : V → Prop} {p j : V} (hp : policyWrite p) (hPath : WriteReach G p j) :
    WriteClosure G policyWrite j :=
  Or.inr ⟨p, hp, hPath⟩

/-- Protected region `shielded` containing `anchor`, disjoint from `policyWrite`, and
backward-closed under `G.edge`. -/
structure AirGapCut {V : Type u} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V) :
    Type u where
  shielded : V → Prop
  anchorIn : shielded anchor
  policyDisjoint : ∀ v, policyWrite v → ¬ shielded v
  backwardClosed : Closed (fun v u => G.edge u v) shielded

theorem backwardClosedReach {V : Type u} {G : WriteGraph V} {shielded : V → Prop}
    (hClosed : Closed (fun v u => G.edge u v) shielded)
    {u v : V} (hReach : WriteReach G u v) (hv : shielded v) : shielded u := by
  induction hReach with
  | one h => exact hClosed _ hv _ h
  | more h _ ih => exact hClosed _ (ih hv) _ h

/-- Under any `AirGapCut G policyWrite anchor`, no multi-hop write path from `policyWrite` reaches `anchor`. -/
theorem airgapCutPreservesExternalPassthrough {V : Type u} {G : WriteGraph V}
    {policyWrite : V → Prop} {anchor : V} (hCut : AirGapCut G policyWrite anchor) :
    ¬ WriteClosure G policyWrite anchor := by
  intro hCl
  cases hCl with
  | inl hp => exact hCut.policyDisjoint anchor hp hCut.anchorIn
  | inr h =>
    cases h with
    | intro p hp =>
      exact hCut.policyDisjoint p hp.1 (backwardClosedReach hCut.backwardClosed hp.2 hCut.anchorIn)

/-- When two states agree on all `WriteClosure` readouts while splitting `Survives`, no
`WriteClosure`-closed certificate can be both sound and complete. -/
theorem noCutImpliesSelfRefitClosureWall {V : Type u} {S : Type v} (G : WriteGraph V)
    (policyWrite : V → Prop) (readNode : S → V → Nat)
    (Survives : S → Prop) {s₁ s₂ : S}
    (hAgreeOnClosure : ∀ v, WriteClosure G policyWrite v → readNode s₁ v = readNode s₂ v)
    (hYes : Survives s₁) (hNo : ¬ Survives s₂)
    (cert : S → Prop)
    (hClosed : Closed (fun a b => ∀ v, WriteClosure G policyWrite v → readNode a v = readNode b v) cert) :
    ((∀ s, cert s → Survives s) → ¬ cert s₁) ∧
    ((∀ s, Survives s → cert s) → cert s₂) ∧
    ¬ ((∀ s, Survives s → cert s) ∧ (∀ s, cert s → Survives s)) :=
  agreeRefutesClosedCert hAgreeOnClosure hYes hNo cert hClosed

/-! ## 7. Which actions can be chosen from a record?

A single task may tolerate very different states. Exactness for a family of
questions has a stronger meaning: it preserves feasibility on each occupied
fibre for *every* task whose acceptable actions depend only on those answers.
Take the questions to be `Continuation.after` for all finite experiments.
-/

namespace Response

variable {S : Type u} {Q : Type v} {A : Type w}

/-- One action that works in every admitted state behind this record. -/
def Common (B : S → Prop) (q : S → Q) (ok : S → A → Prop) (z : Q) (a : A) : Prop :=
  ∀ s, B s → q s = z → ok s a

/-- The decision maker has a single total rule, including at unused records. -/
def Shared (B : S → Prop) (q : S → Q) (ok : S → A → Prop) : Prop :=
  Exists fun f : Q → A => ∀ s, B s → ok s (f (q s))

/-- Keep the selector in the conclusion. Pointwise existence of a common
action does not itself supply a function selecting one on every fibre. -/
theorem sharedIffCommon (B : S → Prop) (q : S → Q) (ok : S → A → Prop) :
    Shared B q ok ↔ Exists fun f : Q → A => ∀ z, Common B q ok z (f z) :=
  ⟨fun ⟨f, h⟩ => ⟨f, fun _ s b e => e ▸ h s b⟩,
   fun ⟨f, h⟩ => ⟨f, fun s b => h _ s b rfl⟩⟩

/-- A conflicting pair defeats a rule. The two states may coincide:
if a single state admits no action, refining the record cannot help. -/
theorem conflict {B : S → Prop} {q : S → Q} {ok : S → A → Prop} {s t : S}
    (bs : B s) (bt : B t) (same : q s = q t) (apart : ∀ a, ok s a → ok t a → False) :
    ¬ Shared B q ok := by
  intro h
  cases (sharedIffCommon B q ok).mp h with
  | intro f hf => exact apart (f (q t)) (hf _ s bs same) (hf _ t bt rfl)

/-- If every successful action reveals a required value, and that value
suffices to construct a successful action, deciding is exactly recovering
this value. Several actions may reveal the same value. -/
theorem sharedIffDecode {K : Type x} (B : S → Prop) (q : S → Q) (ok : S → A → Prop)
    (need : S → K) (tell : A → K) (act : K → A)
    (forced : ∀ s, B s → ∀ a, ok s a → tell a = need s)
    (enough : ∀ s, B s → ok s (act (need s))) :
    Shared B q ok ↔ Exists fun d : Q → K => ∀ s, B s → d (q s) = need s :=
  ⟨fun ⟨f, hf⟩ => ⟨fun z => tell (f z), fun s b => forced s b _ (hf s b)⟩,
   fun ⟨d, hd⟩ => ⟨fun z => act (d z), fun s b => by
     change ok s (act (d (q s)))
     rw [hd s b]
     exact enough s b⟩⟩

/-- No choice or decidability is needed. The witness may depend on the
occupied fibre. Conversely, asking for the truth of just one question
(as a proposition, not a computed bit) detects each lost distinction. -/
theorem exactSummaryIffCommon {C : Type w} (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔
      ∀ (R : Type x) (ok : S → R → Prop),
        (∀ s t, ContextEq live s t → ∀ a, ok s a → ok t a) →
        (∀ s, Exists fun a => ok s a) →
        ∀ s, Exists fun a => Common (fun _ => True) q ok (q s) a :=
  (exactSummaryIffFibers live q).trans
    ⟨fun answers _ _ respects possible s =>
       match possible s with
       | ⟨a, ha⟩ => ⟨a, fun t _ e => respects s t (answers s t e.symm) a ha⟩,
     fun allTasks s t eq c =>
       match allTasks (ULift.{x} Prop) (fun y r => live c y ↔ r.down)
         (fun _ _ same _ h => (same c).symm.trans h) (fun y => ⟨⟨live c y⟩, Iff.rfl⟩) t with
       | ⟨_, ha⟩ => (ha s trivial eq).trans (ha t trivial rfl).symm⟩

end Response

end Dao.Core.Kernel.Observation
