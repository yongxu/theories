import Dao.Core.ScaleUnit
import Dao.Core.Boundaries

/-!
Round 2, adversary. Scratch check 1 (mathematics).
Sections A–F are term mode, Core style (no simp / omega / decide / funext / propext); `#print axioms` at the end.
Section G (a four-state countermodel) uses `cases`, `rcases`, `subst`, `exact absurd … (by decide)`:
truth check only, tactics named here.
-/

namespace Attack

open Dao.Core.Unfolding Dao.Core.Observation Dao.Core.Persistence
open Dao.Core.Openness Dao.Core.ScaleUnit

universe u v w x

/-! ## A. `Kernel` is `BestSound`; `m4` is a permutation of binders; `exactReadableCertIff` forgets the kernel -/

def Kernel {S : Type u} (R : S → S → Prop) (G : S → Prop) : S → Prop := Gfp (guardBoxOp R G)

/-- A1. Round one's `Kernel` is the library's `BestSound`, by `rfl`. -/
theorem kernelIsBestSound {S : Type u} (R : S → S → Prop) (G : S → Prop) :
    Kernel R G = BestSound R G := rfl

/-- A2. Right side of `m4`, unfolded: by `rfl`. -/
theorem m4RhsUnfold {X : Type u} {S : Type v} (q : X → S) (T : X → X → Prop) (R : S → S → Prop) :
    (∀ x y, T x y → relClosure R (q x) (q y)) =
      (∀ x y, T x y → ∀ p : S → Prop, Closed R p → p (q x) → p (q y)) := rfl

/-- A3. Left side of `m4`, unfolded: by `rfl`. The two right-hand sides differ by the order of binders only. -/
theorem m4LhsUnfold {X : Type u} {S : Type v} (q : X → S) (T : X → X → Prop) (R : S → S → Prop) :
    (∀ p : S → Prop, Closed R p → Closed T (p ∘ q)) =
      (∀ p : S → Prop, Closed R p → ∀ x, p (q x) → ∀ y, T x y → p (q y)) := rfl

/-- A4. `exactReadableCertIff` with the kernel replaced by an arbitrary predicate: it is
`readsOffIffFibers`, and nothing about `ViabilityKernel` is used. -/
theorem readableIffClosed {S : Type u} {Q : Type v} (q : S → Q) (T : S → Prop) :
    (∃ c : Q → Prop, ∀ s, c (q s) ↔ T s) ↔ Closed (fun a b => q a = q b) T :=
  ⟨fun ⟨c, hc⟩ s hs t hEq =>
     ((readsOffIffFibers q T).mp ⟨c, fun s => (hc s).symm⟩ s t hEq).mp hs,
   fun hCl =>
     match (readsOffIffFibers q T).mpr
       (fun s t hEq => ⟨fun hs => hCl s hs t hEq, fun ht => hCl t ht s hEq.symm⟩) with
     | ⟨d, hd⟩ => ⟨d, fun s => (hd s).symm⟩⟩

theorem exactReadableCertIff' {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) :
    (∃ c : Q → Prop, ∀ s, c (q s) ↔ ViabilityKernel P G s) ↔
      Closed (fun a b => q a = q b) (ViabilityKernel P G) :=
  readableIffClosed q (ViabilityKernel P G)

/-! ## B. The diagonal "as one-patch holonomy" -/

def diagAtlas {B : Type v} (f : B → B) : HorizonAtlas Unit Unit B where
  covers _ _ := True
  admissible _ g := g () = f (g ())

/-- B1. A global section of `diagAtlas f` is a fixed point of `f`, by unfolding. -/
theorem diagGlobalIffFixed {B : Type v} (f : B → B) :
    GlobalSection (diagAtlas f) ↔ ∃ b, b = f b :=
  ⟨fun ⟨g, hg⟩ => ⟨g (), hg ()⟩, fun ⟨b, hb⟩ => ⟨fun _ => b, fun _ => hb⟩⟩

def diagTwist {B : Type v} (f : B → B) (moves : Moves Eq f) : TwistHolonomy (diagAtlas f) where
  base := ()
  loop := .cons ⟨(), trivial, trivial, f, fun _ hg => hg⟩ (.nil ())
  noFixpoint := fun b h => moves b h

/-- B2. The holonomy theorem, applied to `diagAtlas f`, is the identity map on `Moves Eq f`. -/
theorem holonomyOnDiagIsIdentity {B : Type v} (f : B → B) (moves : Moves Eq f) : Moves Eq f :=
  fun b h => twistHolonomyRefutesGlobalSection (diagTwist f moves) ⟨fun _ => b, fun _ => h⟩

/-! ## C. Gluing "as closure on fibres" is pairwise agreement re-encoded -/

/-- C1. Tactics: `intro`, `cases`, `exact`. -/
theorem flatClosedIffPairwise {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (σ : (k : Patch) → LocalSection A k) :
    StaticXiang (patchForgetHorizon A) (FlatSectionPred σ) ↔ PairwiseOverlapAgree A σ := by
  constructor
  · intro hClosed k₁ k₂ c h1 h2
    exact (hClosed ⟨k₁, c, (σ k₁).sec c, h1⟩ rfl ⟨k₂, c, (σ k₁).sec c, h2⟩ rfl).symm
  · intro hAgree p hp p' hEq
    cases p with
    | mk k c v cov =>
      cases p' with
      | mk k' c' v' cov' =>
        have hc : c = c' := congrArg Prod.fst hEq
        have hv : v = v' := congrArg Prod.snd hEq
        cases hc
        cases hv
        exact (hAgree k' k c cov' cov).trans hp

/-! ## D. `persistencePipeline`: two of its premises are the certificate of its first conclusion -/

theorem pipelinePremisesAreTheCert {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (floor : Q → Prop) :
    ((∀ s a t, P.step s a t → floor (q s) → floor (q t)) ∧
        (∀ s, floor (q s) → ∃ a t, P.step s a t)) ↔
      ViabilityCert P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) (fun x => floor (q x)) :=
  ⟨fun ⟨hInv, hLive⟩ => ⟨fun x hx => ⟨hx, hLive x hx⟩, hInv⟩,
   fun c => ⟨c.closed, fun s hs => (c.within s hs).2⟩⟩

/-! ## E. The classification -/

def withJumps {S : Type u} {A : Type v} {Q : Type w} (P : Process S A) (q : S → Q) :
    Process S (Option A) where
  step s o t := match o with
    | some a => P.step s a t
    | none => q s = q t

def JointKernel {S : Type u} {A : Type v} {Q : Type w} (P : Process S A) (q : S → Q)
    (G : S → Prop) : S → Prop :=
  ViabilityKernel (withJumps P q) G

/-- E1. The positive form of the classification is `Iff.rfl`. -/
theorem classificationPositive {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) (s : S) :
    JointKernel P q G s ↔ ∀ t, Reach (withJumps P q) s t → G t := Iff.rfl

/-- E2. A path to a breach refutes the certificate. -/
theorem classificationRefutes {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) (s : S) :
    (∃ t, Reach (withJumps P q) s t ∧ ¬ G t) → ¬ JointKernel P q G s :=
  fun ⟨t, hr, hn⟩ h => hn (h t hr)

/-- E3. The other direction ("no certificate ⇒ a path to a breach"), asked of every triple,
is double-negation elimination. So the `iff` of the dossier §8.3 is not a zero-axiom theorem. -/
theorem classificationConverseIsClassical
    (H : ∀ (S : Type) (P : Process S Unit) (q : S → Unit) (G : S → Prop) (s : S),
        ¬ JointKernel P q G s → ∃ t, Reach (withJumps P q) s t ∧ ¬ G t) :
    ∀ p : Prop, ¬¬ p → p :=
  fun p hnn =>
    let P : Process (Option (PLift p)) Unit := ⟨fun _ _ _ => True⟩
    let G : Option (PLift p) → Prop := fun t => match t with
      | none => True
      | some _ => False
    have hNot : ¬ JointKernel P (fun _ => ()) G none := fun hJK =>
      hnn (fun hp =>
        hJK (some ⟨hp⟩) ⟨[some ()], Trace.cons (show P.step none () (some ⟨hp⟩) from trivial)
          (Trace.nil _)⟩)
    match H (Option (PLift p)) P (fun _ => ()) G none hNot with
    | ⟨none, _, hng⟩ => absurd (show G none from trivial) hng
    | ⟨some ⟨hp⟩, _, _⟩ => hp

/-! ## F. Union kernel versus composite kernel: which one is "the best certificate through a window" -/

theorem jointKernelCert {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) :
    ViabilityCert P G (JointKernel P q G) ∧
      Closed (fun a b => q a = q b) (JointKernel P q G) :=
  have c := kernelCert (withJumps P q) G
  ⟨⟨c.within, fun s a t h hs => c.closed s (some a) t h hs⟩,
   fun s hs t hEq => c.closed s none t hEq hs⟩

theorem jointKernelLargest {S : Type u} {A : Type v} {Q : Type w}
    {P : Process S A} {q : S → Q} {G K : S → Prop}
    (cert : ViabilityCert P G K) (hCl : Closed (fun a b => q a = q b) K) :
    ∀ s, K s → JointKernel P q G s :=
  fun _ hs =>
    ViabilityCert.kernel (P := withJumps P q) (guard := G) (K := K)
      ⟨cert.within, fun s o t => match o with
        | some a => fun h hk => cert.closed s a t h hk
        | none => fun h hk => hCl s hk t h⟩ hs

/-- "The reader knows that `G` holds for ever": every state with the same reading is in the kernel.
By round one's `interiorIffBestSound` this is `BestSound (ker q) (ViabilityKernel P G)`, the library's
own best sound certificate, through `q`, for the property "persists". -/
def KnowsAlways {S : Type u} {A : Type v} {Q : Type w} (P : Process S A) (q : S → Q)
    (G : S → Prop) (s : S) : Prop :=
  ∀ t, q s = q t → ViabilityKernel P G t

/-- F1. The union kernel is inside the composite kernel. -/
theorem jointSubKnowsAlways {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) (s : S) :
    JointKernel P q G s → KnowsAlways P q G s :=
  fun hJ t hEq => (jointKernelCert P q G).1.kernel ((jointKernelCert P q G).2 s hJ t hEq)

/-- F2. `KnowsAlways` is sound for persistence and is a function of the reading. -/
theorem knowsAlwaysSoundReadable {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) :
    (∀ s, KnowsAlways P q G s → ViabilityKernel P G s) ∧
      Closed (fun a b => q a = q b) (KnowsAlways P q G) :=
  ⟨fun s h => h s rfl, fun _ hs _ hEq u hu => hs u (hEq.trans hu)⟩

/-- The mirror image of round one's `ReachLift`: a step followed by a jump can be replaced by a jump
followed by steps (`Reach ; ker q ⊆ ker q ; Reach`). -/
def RecallLift {S : Type u} {A : Type v} {Q : Type w} (P : Process S A) (q : S → Q) : Prop :=
  ∀ s s' t', Reach P s s' → q s' = q t' → ∃ t, q s = q t ∧ Reach P t t'

/-- F3. The two kernels agree for every guard iff `RecallLift`. -/
theorem knowsAlwaysIsJointIff {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) :
    RecallLift P q ↔
      ∀ (G : S → Prop) (s : S), KnowsAlways P q G s → JointKernel P q G s :=
  ⟨fun hRL G =>
     jointKernelLargest (P := P) (q := q) (G := G) (K := KnowsAlways P q G)
       ⟨fun s hs => hs s rfl (s) (Reach.refl P s),
        fun s a s' hStep hs t' hEq =>
          match hRL s s' t' (Reach.ofStep hStep) hEq with
          | ⟨t, hst, hR⟩ => fun u hu => hs t hst u (Reach.trans hR hu)⟩
       (knowsAlwaysSoundReadable P q G).2,
   fun hAll s s' t' hR hEq =>
     have hJ : JointKernel P q (fun u => ∃ t, q s = q t ∧ Reach P t u) s :=
       hAll _ s (fun t ht u hu => ⟨t, ht, hu⟩)
     have c := jointKernelCert P q (fun u => ∃ t, q s = q t ∧ Reach P t u)
     c.1.within t' (c.2 s' (c.1.closed.reach hR hJ) t' hEq)⟩

/-! ## G. A four-state model in which the two differ -/

inductive Four where
  | x | m1 | m2 | bad
  deriving DecidableEq

def fourQ : Four → Nat
  | .x => 0
  | .m1 => 1
  | .m2 => 1
  | .bad => 2

def fourP : Process Four Unit where
  step s _ t := (s = .x ∧ t = .m1) ∨ (s = .m1 ∧ t = .m1) ∨ (s = .m2 ∧ t = .bad)

def fourG : Four → Prop := fun s => s ≠ .bad

/-- G1. At `x` the reader knows that the guard holds for ever (`x` is alone in its fibre and is in the
kernel), and the joint kernel rejects `x` (step to `m1`, jump to `m2`, step to `bad`). -/
theorem unionKernelIsNotBestCertificate :
    KnowsAlways fourP fourQ fourG .x ∧ ¬ JointKernel fourP fourQ fourG .x := by
  constructor
  · intro t hEq
    have ht : t = .x := by
      cases t with
      | x => rfl
      | m1 => exact absurd hEq (by decide)
      | m2 => exact absurd hEq (by decide)
      | bad => exact absurd hEq (by decide)
    subst ht
    refine ViabilityCert.kernel (K := fun s => s = Four.x ∨ s = Four.m1) ⟨?_, ?_⟩ (Or.inl rfl)
    · intro s hs
      rcases hs with hs | hs
      · subst hs; exact (by decide : Four.x ≠ Four.bad)
      · subst hs; exact (by decide : Four.m1 ≠ Four.bad)
    · intro s a t hStep hs
      rcases hStep with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hs', _⟩
      · exact Or.inr ht
      · exact Or.inr ht
      · rcases hs with hs | hs
        · exact absurd (hs.symm.trans hs') (by decide)
        · exact absurd (hs.symm.trans hs') (by decide)
  · intro hJ
    exact hJ .bad
      ⟨[some (), none, some ()],
        Trace.cons (show (withJumps fourP fourQ).step .x (some ()) .m1 from Or.inl ⟨rfl, rfl⟩)
          (Trace.cons (show (withJumps fourP fourQ).step .m1 none .m2 from rfl)
            (Trace.cons (show (withJumps fourP fourQ).step .m2 (some ()) .bad from
                Or.inr (Or.inr ⟨rfl, rfl⟩))
              (Trace.nil _)))⟩
      rfl

end Attack

#print axioms Attack.kernelIsBestSound
#print axioms Attack.m4RhsUnfold
#print axioms Attack.m4LhsUnfold
#print axioms Attack.exactReadableCertIff'
#print axioms Attack.diagGlobalIffFixed
#print axioms Attack.holonomyOnDiagIsIdentity
#print axioms Attack.flatClosedIffPairwise
#print axioms Attack.pipelinePremisesAreTheCert
#print axioms Attack.classificationPositive
#print axioms Attack.classificationRefutes
#print axioms Attack.classificationConverseIsClassical
#print axioms Attack.jointSubKnowsAlways
#print axioms Attack.knowsAlwaysSoundReadable
#print axioms Attack.knowsAlwaysIsJointIff
#print axioms Attack.unionKernelIsNotBestCertificate
