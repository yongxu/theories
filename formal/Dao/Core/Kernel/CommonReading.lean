import Dao.Core.Kernel.Handoff

/-!
# What can be read independently from either of two records?

**Main theorem.** `sharedFactIff`: a predicate can be read independently from each of two records if and only if it is invariant under chains of single-side ambiguity (`Linked`).

S indexes possible encounters. Their two records need not use the same
alphabet. Pooling the records asks a different question. Here each side
must be able to recover the result from its own record alone.

Chains below compare possibilities. They are not physical executions.
The latter enter separately through Handoff.histories.
-/

namespace Dao.Core.Kernel.CommonReading

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Observation

universe u v
variable {S X Y Z D O : Type u} (l : S → X) (r : S → Y)

/-- A single ambiguity at either side. -/
def ambiguity : Process S Unit :=
  ⟨fun s _ t => l s = l t ∨ r s = r t⟩

def Linked (s t : S) := Reach (ambiguity l r) s t

/-- Each decoder works from its local record. No pooled input. -/
def Independent (q : S → Z) :=
  (∃ f : X → Z, ∀ s, f (l s) = q s) ∧ (∃ g : Y → Z, ∀ s, g (r s) = q s)

def SharedFact (p : S → Prop) :=
  (∃ f : X → Prop, ∀ s, p s ↔ f (l s)) ∧ (∃ g : Y → Prop, ∀ s, p s ↔ g (r s))

/-- No choice or decision procedure on the space of encounters is needed. -/
theorem sharedFactIff (p : S → Prop) :
    SharedFact l r p ↔ ∀ s t, Linked l r s t → (p s ↔ p t) := by
  constructor
  · intro h s t path
    have step (x y : S) (edge : (ambiguity l r).step x () y) : p x ↔ p y :=
      edge.elim ((readsOffIffFibers l p).mp h.1 x y) ((readsOffIffFibers r p).mp h.2 x y)
    have inv : Invariant (ambiguity l r) (fun x => p s ↔ p x) :=
      fun x _ y edge prev => prev.trans (step x y edge)
    exact inv.reach path Iff.rfl
  · intro h
    exact ⟨(readsOffIffFibers l p).mpr fun x y e => h x y (Reach.ofStep (a := ()) (.inl e)),
      (readsOffIffFibers r p).mpr fun x y e => h x y (Reach.ofStep (a := ()) (.inr e))⟩

/-- A separating fact can be generated from one endpoint and the records.
It was not necessary to stipulate a target predicate in advance. -/
theorem linkedIff (s t : S) :
    Linked l r s t ↔ ∀ p, SharedFact l r p → (p s ↔ p t) := by
  constructor
  · exact fun path p h => (sharedFactIff l r p).mp h s t path
  · intro all
    have fact : SharedFact l r (Linked l r s) := by
      have along {x y} (xy : (ambiguity l r).step x () y)
          (yx : (ambiguity l r).step y () x) : Linked l r s x ↔ Linked l r s y :=
        ⟨fun h => Reach.trans h (Reach.ofStep (a := ()) xy),
         fun h => Reach.trans h (Reach.ofStep (a := ()) yx)⟩
      exact ⟨(readsOffIffFibers _ _).mpr fun _ _ e => along (.inl e) (.inl e.symm),
        (readsOffIffFibers _ _).mpr fun _ _ e => along (.inr e) (.inr e.symm)⟩
    exact (all _ fact).mp (Reach.refl _ s)

theorem forced {q : S → Z} (shared : Independent l r q) {s t : S}
    (path : Linked l r s t) : q s = q t := by
  obtain ⟨⟨f,h⟩,⟨g,k⟩⟩ := shared
  have inv : Invariant (ambiguity l r) (fun x => q s = q x) := by
    intro x _ y e prev
    apply prev.trans
    exact e.elim (fun eq => (h x).symm.trans ((congrArg f eq).trans (h y)))
      (fun eq => (k x).symm.trans ((congrArg g eq).trans (k y)))
  exact inv.reach path rfl

/-- If every pairing of attainable reports is possible, any two
encounters are at most two ambiguity steps apart. -/
theorem freePairing (mix : ∀ s t, ∃ z, l s = l z ∧ r z = r t) (s t : S) :
    Linked l r s t := by
  obtain ⟨z,left,right⟩ := mix s t
  exact Reach.trans (Reach.ofStep (a := ()) (.inl left)) (Reach.ofStep (a := ()) (.inr right))

/-- Physical steps invisible on at least one side cannot change any
independent reading. The invisible side may differ from step to step. -/
theorem oneAtATime {A : Type v} (P : Process S A)
    (localStep : ∀ s a t, P.step s a t → l s = l t ∨ r s = r t)
    {q : S → Z} (shared : Independent l r q) {s t : S} (path : Reach P s t) : q s = q t := by
  have inv : Invariant P (fun z => q s = q z) := fun x a y h prev =>
    prev.trans (forced l r shared (Reach.ofStep (a := ()) (localStep x a y h)))
  exact inv.reach path rfl

/-- If each local distinction can be updated, so can their common part. -/
theorem linkedMap (step : S → S)
    (left : ∀ x y, l x = l y → l (step x) = l (step y))
    (right : ∀ x y, r x = r y → r (step x) = r (step y))
    {s t : S} (path : Linked l r s t) : Linked l r (step s) (step t) :=
  Reach.map (P := ambiguity l r) (Q := ambiguity l r) (f := step)
    (fun x _ y e => e.elim (fun h => .inl (left x y h)) (fun h => .inr (right x y h))) path

section Finite

variable [DecidableEq X] [DecidableEq Y]

/-- Start with separate local names, including when both alphabets happen
to be identical. Each observation pair joins just its two current classes. -/
def merge (l : S → X) (r : S → Y) : List S → X ⊕ Y → X ⊕ Y
  | [] => id
  | s :: rest =>
    let old := merge l r rest
    let a := old (.inl (l s))
    let b := old (.inr (r s))
    fun z => if old z = b then a else old z

/-- What one more paired encounter changes: a previously consistent
assignment of meanings to the two sides survives exactly when their
meanings already agree on this newly observed pair. -/
theorem nextPair {W : Type v} (p : X ⊕ Y → W) (rows : List S) (s : S)
    (old : ∀ z, p (merge l r rows z) = p z) :
    (∀ z, p (merge l r (s :: rows) z) = p z) ↔ p (.inl (l s)) = p (.inr (r s)) := by
  constructor
  · intro h
    have pair := h (.inr (r s))
    rw [merge] at pair
    dsimp only at pair
    rw [if_pos rfl, old] at pair
    exact pair
  · intro agree z
    rw [merge]
    dsimp only
    split
    · rename_i eq
      exact (old _).trans (agree.trans ((old _).symm.trans ((congrArg p eq.symm).trans (old z))))
    · exact old z

theorem joins (rows : List S) (s : S) (seen : s ∈ rows) :
    merge l r rows (.inl (l s)) = merge l r rows (.inr (r s)) := by
  induction rows with
  | nil => cases seen
  | cons z rest ih =>
    cases seen with
    | head =>
      rw [merge]
      dsimp only
      rw [if_pos rfl]
      split <;> rfl
    | tail _ mem =>
      rw [merge]
      dsimp only
      rw [ih mem]

private theorem keepsFact (p : X ⊕ Y → Prop)
    (same : ∀ s, p (.inl (l s)) ↔ p (.inr (r s))) (rows : List S) (z : X ⊕ Y) :
    p (merge l r rows z) ↔ p z := by
  induction rows generalizing z with
  | nil => exact Iff.rfl
  | cons s rest ih =>
    rw [merge]
    dsimp only
    split
    · rename_i e
      exact (ih _).trans ((same s).trans
        ((ih _).symm.trans ((Iff.of_eq (congrArg p e.symm)).trans (ih z))))
    · exact ih z

/-- No compatible interpretation changes under any of the merges. -/
theorem retained {W : Type v} (p : X ⊕ Y → W)
    (rows : List S) (same : ∀ s, s ∈ rows → p (.inl (l s)) = p (.inr (r s))) (z : X ⊕ Y) :
    p (merge l r rows z) = p z := by
  induction rows generalizing z with
  | nil => rfl
  | cons s rest ih =>
    exact (nextPair l r p rest s (ih (fun w m => same w (.tail _ m)))).mpr
      (same s (.head _)) z

def code (rows : List S) (s : S) := merge l r rows (.inl (l s))

def Complete (rows : List S) :=
  ∀ s, code l r rows s = merge l r rows (.inr (r s))

/-- All ways to interpret local names which agree on the rows agree
everywhere. Conversely taking merge itself tests completeness. -/
theorem extendsAgreement {rows : List S} (h : Complete l r rows) {W : Type v}
    (p : X ⊕ Y → W) (agree : ∀ s, s ∈ rows → p (.inl (l s)) = p (.inr (r s))) (s : S) :
    p (.inl (l s)) = p (.inr (r s)) :=
  (retained l r p rows agree _).symm.trans
    ((congrArg p (h s)).trans (retained l r p rows agree _))

theorem completeIff (rows : List S) :
    Complete l r rows ↔
    ∀ p : X ⊕ Y → X ⊕ Y, (∀ s, s ∈ rows → p (.inl (l s)) = p (.inr (r s))) →
      ∀ s, p (.inl (l s)) = p (.inr (r s)) :=
  ⟨fun h => extendsAgreement l r h, fun all => all (merge l r rows) (joins l r rows)⟩

theorem independent {rows : List S} (h : Complete l r rows) :
    Independent l r (code l r rows) :=
  ⟨⟨fun x => merge l r rows (.inl x), fun _ => rfl⟩,
    ⟨fun y => merge l r rows (.inr y), fun s => (h s).symm⟩⟩

/-- Even before training is complete, the merges only connect encounters
that no independently readable fact can distinguish. -/
theorem linkedOfCode {rows : List S} {s t : S}
    (e : code l r rows s = code l r rows t) : Linked l r s t := by
  apply (linkedIff l r s t).mpr
  rintro p ⟨⟨f,h⟩,⟨g,k⟩⟩
  let read : X ⊕ Y → Prop := Sum.elim f g
  have agrees (x : S) : read (.inl (l x)) ↔ read (.inr (r x)) := (h x).symm.trans (k x)
  have kept := keepsFact l r read agrees rows
  exact (h s).trans ((kept _).symm.trans
    ((Iff.of_eq (congrArg read e)).trans ((kept _).trans (h t).symm)))

/-- The finest independent distinction, up to renaming. -/
theorem codeIff {rows : List S} (h : Complete l r rows) (s t : S) :
    code l r rows s = code l r rows t ↔ Linked l r s t :=
  ⟨linkedOfCode l r, forced l r (independent l r h)⟩

end Finite

open Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Handoff Dao.Core.Kernel.Guarantee

variable (P : Process S D) (start : Range S) (q : S → O)

/-- Keep all the positive greatest-fixed-point tests at every reachable
handoff. By Guarantee.leastTransfer this also carries least solutions. -/
def Keeps (p : S → Z) :=
  ∀ I, Reach (histories (sensor P q)) start I →
    ∀ (V : Type u) (e : V → Test D (S → Prop) V) (v : V),
      Gfp (unfoldTest (observed (sensor P q)) e) (v,I) →
      Gfp (unfoldTest (observed (sensor P p)) e) (v,I)

/-- Quantify over arbitrary output alphabets and *two* local decoders. -/
def Feasible :=
  ∃ (Z : Type u) (p : S → Z), Independent l r p ∧ Keeps P start q p

/-- Only the endpoints must be possible together. Intermediate encounters
constrain the same decoders, even if they are absent at this handoff. -/
def Compatible :=
  ∀ I, Reach (histories (sensor P q)) start I →
    ∀ d, (∀ s, I.mem s → Enabled P s d) →
      ∀ x y, Possible P I d x → Possible P I d y → Linked l r x y → q x = q y

theorem necessary (ok : Feasible l r P start q) : Compatible l r P start q := by
  obtain ⟨_,p,shared,works⟩ := ok
  intro I path d onD x y hx hy linked
  have fit := (handoffIff (sensor P q) (sensor P p) start).mp works I path
  exact (sensorIff P q p I).mp fit d onD x y hx hy (forced l r shared linked)

/-- An exact independent reading can be obtained by merging local
names, by a physical measurement, or by other means. -/
theorem realizedIff {p : S → Z} (shared : Independent l r p)
    (reflects : ∀ x y, p x = p y → Linked l r x y) :
    Keeps P start q p ↔ Compatible l r P start q := by
  refine ⟨fun good => necessary l r P start q ⟨_,_,shared,good⟩, ?_⟩
  intro ok
  apply (handoffIff (sensor P q) (sensor P p) start).mpr
  intro I path
  exact (sensorIff P q _ I).mpr fun d onD x y hx hy eq =>
    ok I path d onD x y hx hy (reflects x y eq)

/-- It succeeds whenever *any* independent pair of decoders could
preserve the original guarantees. No finiteness assumption. -/
theorem optimal {p : S → Z} (shared : Independent l r p)
    (reflects : ∀ x y, p x = p y → Linked l r x y) :
    Feasible l r P start q ↔ Keeps P start q p :=
  ⟨fun ok => (realizedIff l r P start q shared reflects).mpr (necessary l r P start q ok),
   fun works => ⟨_,_,shared,works⟩⟩

/-- Given a concrete collision, the same one-request question refutes
every candidate independent reading. It still succeeds at the source. -/
theorem separatesAll {I : Range S} (d : D)
    (onD : ∀ s, I.mem s → Enabled P s d) {x y : S}
    (hx : Possible P I d x) (hy : Possible P I d y)
    (chain : Linked l r x y) (different : q x ≠ q y)
    {p : S → Z} (shared : Independent l r p) :
    holds (observed (sensor P q)) (fun _ => False) (identifies d q) I ∧
    ¬ holds (observed (sensor P p)) (fun _ => False) (identifies d q) I :=
  sensorSeparation P q p I d onD hx hy (forced l r shared chain) different

end Dao.Core.Kernel.CommonReading
