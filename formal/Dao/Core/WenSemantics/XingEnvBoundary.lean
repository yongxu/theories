import Dao.Core.WenSemantics.XingUnifiedMeta

/-!
# Why admission needs more than strict positivity

**Main theorem.** `largeElimGateNeeded`: dropping only the large elimination gate allows typing a closed term of a constructor-less inductive type while all other `EnvWf` and `SigWf` conditions hold.

**Main theorem.** `ctorUniverseNeeded`: dropping only the constructor universe bound similarly allows typing a closed term of a constructor-less inductive type while all other conditions hold.

**Main theorem.** `declOrderNeeded`: replacing declaration order with mere acyclicity allows a chain of transparent constants each inhabited at the empty type.

Subject reduction and confluence of `XingUnifiedMeta` use the closedness and typing parts of `EnvWf`
and `SigWf`, but none of the three conditions below, so they say nothing about whether those matter.
This file shows that none of the three can be dropped: without any one of them, and with all the
others in force, the calculus types a closed term of an inductive type that has no constructors.

- `largeElimGateNeeded`: a proposition with one constructor `box : Prop → T` may be eliminated into
  larger universes. Every other condition holds, and `paradox` has the empty type.
- `ctorUniverseNeeded`: a type in `Sort 1` stores a field ranging over `Sort 1`. Every other
  condition holds, and `paradox` has the empty type.
- `declOrderNeeded`: transparent constants `c₀ := c₁`, `c₁ := c₂`, … never reach themselves, yet
  each one has the empty type.

In the first two the term is Geuvers' short form of the Hurkens paradox. It is checked by a small
type checker whose answers carry their typing derivations, so nothing here depends on the checker
being right or complete.

`ordinaryEnvWf` checks that the conditions still admit ordinary inductive types.

Boundary witnesses and helper laws ported from the retired legacy metatheory modules:

- `naiveSubstBreaksTyping`: omitting de Bruijn shifting under a binder breaks typing, whereas
  capture-avoiding substitution preserves the type of the same redex.
- `fixNotConvSort`: `fix` is not convertible to `Sort 0` in any well-formed environment and closed
  signature, even though operational unfolding is typed under `yunBit`.
- `nonPositiveInductiveRefutesConsistency`: `StrictPos` rejects a negative self-reference, while
  admitting it both inhabits the empty type and refutes consistency semantically.
- `propLargeElimBreaksProofIrrelevance`: the large elimination gate refuses `Type` elimination on a
  two-constructor proposition, while bypassing it yields non-convertible reducts and refutes proof
  irrelevance.
- `untypedAnnotatedEtaBreaksCR`: Nederpelt's counterexample showing that adding untyped
  `η`-contraction directly to domain-annotated `UTm` breaks Church-Rosser.
- Additional lattice, universe-order, strict-positivity, and well-formedness witnesses
  (`wallJoinIdem`, `wallLe_iff_join_eq`, `wallJoin_never_clears_bits`, `wallMaskToBits_li`..`yun`,
  `LevelLe`, `maxComm`, `instLevelPreservesLeq`, `impredicativePropPiWitness`,
  `strictPosSelfDirect`, `fieldSpecIsStrictPos`, `boolPolarityTagSeparated`,
  `unsafePropEnvNotWf`, `nonRecFieldAccepted`, `polySigWfExample`, `instUnivId`,
  `wallTaintMonotonicMulti`, `convWallPreserved`).

**Not shown:** that the remaining conditions are enough. Consistency and normalization of the
calculus are unproved.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.WenSemantics.XingEnvBoundary

open Dao.Core.WenSemantics.XingUnifiedMeta

/-! ## 1. A proof-carrying checker that never uses `EnvWf` -/

section Levels

private def eqLvl : (a b : XingLevel) → Option (PLift (a = b))
  | .zero, .zero => some ⟨rfl⟩
  | .param i, .param j =>
    match Nat.decEq i j with
    | .isTrue h => some ⟨congrArg XingLevel.param h⟩
    | .isFalse _ => none
  | .succ a, .succ b =>
    match eqLvl a b with
    | some ⟨h⟩ => some ⟨congrArg XingLevel.succ h⟩
    | none => none
  | .max a b, .max c d =>
    match eqLvl a c, eqLvl b d with
    | some ⟨h⟩, some ⟨k⟩ => some ⟨h ▸ k ▸ rfl⟩
    | _, _ => none
  | .imax a b, .imax c d =>
    match eqLvl a c, eqLvl b d with
    | some ⟨h⟩, some ⟨k⟩ => some ⟨h ▸ k ▸ rfl⟩
    | _, _ => none
  | _, _ => none

private def closedLvl : XingLevel → Bool
  | .zero => true
  | .param _ => false
  | .succ l => closedLvl l
  | .max a b => match closedLvl a with | true => closedLvl b | false => false
  | .imax a b => match closedLvl a with | true => closedLvl b | false => false

private theorem closedEval : ∀ (l : XingLevel), closedLvl l = true →
    ∀ v w : Nat → Nat, evalLevel v l = evalLevel w l
  | .zero, _, _, _ => rfl
  | .param _, h, _, _ => Bool.noConfusion h
  | .succ l, h, v, w => congrArg (· + 1) (closedEval l h v w)
  | .max a b, h, v, w => by
    unfold closedLvl at h
    cases ha : closedLvl a with
    | false => rw [ha] at h; exact Bool.noConfusion h
    | true =>
      rw [ha] at h
      show natMax _ _ = natMax _ _
      rw [closedEval a ha v w, closedEval b h v w]
  | .imax a b, h, v, w => by
    unfold closedLvl at h
    cases ha : closedLvl a with
    | false => rw [ha] at h; exact Bool.noConfusion h
    | true =>
      rw [ha] at h
      show imaxNat _ _ = imaxNat _ _
      rw [closedEval a ha v w, closedEval b h v w]

private def num : Nat → XingLevel
  | 0 => .zero
  | n + 1 => .succ (num n)

private theorem numEval (v : Nat → Nat) : ∀ n, evalLevel v (num n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (numEval v n)

end Levels

mutual
  private def eqTm : (a b : UTm) → Option (PLift (a = b))
    | .var i, .var j =>
      match Nat.decEq i j with
      | .isTrue h => some ⟨congrArg UTm.var h⟩
      | .isFalse _ => none
    | .sort a, .sort b =>
      match eqLvl a b with
      | some ⟨h⟩ => some ⟨congrArg UTm.sort h⟩
      | none => none
    | .ind i [], .ind j [] =>
      match Nat.decEq i j with
      | .isTrue h => some ⟨congrArg (UTm.ind · []) h⟩
      | .isFalse _ => none
    | .pi a b, .pi c d =>
      match eqTm a c, eqTm b d with
      | some ⟨h⟩, some ⟨k⟩ => some ⟨h ▸ k ▸ rfl⟩
      | _, _ => none
    | .lam a b, .lam c d =>
      match eqTm a c, eqTm b d with
      | some ⟨h⟩, some ⟨k⟩ => some ⟨h ▸ k ▸ rfl⟩
      | _, _ => none
    | .app a b, .app c d =>
      match eqTm a c, eqTm b d with
      | some ⟨h⟩, some ⟨k⟩ => some ⟨h ▸ k ▸ rfl⟩
      | _, _ => none
    | .ctor 1 0 [] as, .ctor 1 0 [] bs =>
      match eqTms as bs with
      | some ⟨h⟩ => some ⟨congrArg (UTm.ctor 1 0 []) h⟩
      | none => none
    | .recTm 1 l [] m ms x, .recTm 1 l' [] m' ms' x' =>
      match eqLvl l l', eqTm m m', eqTms ms ms', eqTm x x' with
      | some ⟨hl⟩, some ⟨hm⟩, some ⟨hs⟩, some ⟨hx⟩ => some ⟨hl ▸ hm ▸ hs ▸ hx ▸ rfl⟩
      | _, _, _, _ => none
    | _, _ => none
  private def eqTms : (a b : List UTm) → Option (PLift (a = b))
    | [], [] => some ⟨rfl⟩
    | a :: as, b :: bs =>
      match eqTm a b, eqTms as bs with
      | some ⟨h⟩, some ⟨k⟩ => some ⟨h ▸ k ▸ rfl⟩
      | _, _ => none
    | _, _ => none
end

section Checker

variable (env : IndEnv) (sig : Sig)

/-- Convertible in every context (no local `let` is ever unfolded here). -/
private abbrev Conv (a b : UTm) : Prop := ∀ Γ : List CtxEntry, UConv env sig Γ a b

/-- Typed under the binders `P`, whatever lies outside them. -/
private abbrev Typed (P : List CtxEntry) (t A : UTm) : Prop :=
  ∀ Γ : List CtxEntry, UHasType env sig WallMask.li (P ++ Γ) t A

private theorem convMap {Γ Δ : List CtxEntry} (C : UTm → UTm)
    (hs : ∀ {x y : UTm}, UStep env sig Γ x y → UStep env sig Δ (C x) (C y))
    (hl : ∀ {x y : UTm}, TermLevelEq x y → TermLevelEq (C x) (C y)) :
    ∀ {x y : UTm}, UConv env sig Γ x y → UConv env sig Δ (C x) (C y) := by
  intro x y h
  induction h with
  | refl _ => exact .refl _
  | step h => exact .step (hs h)
  | level h => exact .level (hl h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem convPi {A A' B B' : UTm} (hA : Conv env sig A A') (hB : Conv env sig B B') :
    Conv env sig (.pi A B) (.pi A' B') := fun Γ => uConvPi (hA Γ) (hB _)

private theorem convLam {A A' b b' : UTm} (hA : Conv env sig A A') (hb : Conv env sig b b') :
    Conv env sig (.lam A b) (.lam A' b') := fun Γ =>
  .trans (convMap env sig (.lam A) .lamBody (.lam (termLevelEqRefl _)) (hb (.bind A :: Γ)))
    (convMap env sig (.lam · b') .lamDom (.lam · (termLevelEqRefl _)) (hA Γ))

private theorem convApp {f f' a a' : UTm} (hf : Conv env sig f f') (ha : Conv env sig a a') :
    Conv env sig (.app f a) (.app f' a') := fun Γ => uConvApp (hf Γ) (ha Γ)

private theorem convCtor {a a' : UTm} (h : Conv env sig a a') :
    Conv env sig (.ctor 1 0 [] [a]) (.ctor 1 0 [] [a']) := fun Γ =>
  convMap env sig (fun x => .ctor 1 0 [] [x]) (fun h => .ctorArgs (.head h))
    (fun h => .ctor 1 0 .nil (.cons h .nil)) (h Γ)

private theorem convRec {ml : XingLevel} {m n x x' : UTm} (hx : Conv env sig x x') :
    Conv env sig (.recTm 1 ml [] m [n] x) (.recTm 1 ml [] m [n] x') := fun Γ =>
  convMap env sig (fun y => .recTm 1 ml [] m [n] y) .recMajor
    (fun h => .recTm 1 (fun _ => rfl) .nil (termLevelEqRefl _) (.cons (termLevelEqRefl _) .nil) h) (hx Γ)

private theorem convBeta {f d b a u : UTm} (hf : Conv env sig f (.lam d b))
    (hu : Conv env sig (substAt 0 a b) u) : Conv env sig (.app f a) u := fun Γ =>
  .trans (.trans (uConvApp (hf Γ) (.refl a)) (.step (.beta Γ d b a))) (hu Γ)

private theorem convIota {ml : XingLevel} {m k x a u : UTm} {f : FieldSpec}
    (hs : lookupCtorSpec env 1 0 = some ⟨[f]⟩) (hx : Conv env sig x (.ctor 1 0 [] [a]))
    (hu : Conv env sig (iotaRhs 1 0 ml [] m [k] [a] [f]) u) :
    Conv env sig (.recTm 1 ml [] m [k] x) u := fun Γ =>
  .trans (.trans (convRec env sig hx Γ)
    (.step (.iota Γ 1 0 ml [] [] m [k] [a] ⟨[f]⟩ hs rfl Nat.le.refl))) (hu Γ)

/-- Weak-head normaliser returning its own conversion proof. -/
private def wh : Nat → (t : UTm) → {u : UTm // Conv env sig t u}
  | 0, t => ⟨t, fun _ => .refl t⟩
  | n + 1, t =>
    match t with
    | .app f a =>
      match wh n f with
      | ⟨.lam _ b, hf⟩ =>
        match wh n (substAt 0 a b) with
        | ⟨u, hu⟩ => ⟨u, convBeta env sig hf hu⟩
      | ⟨f', hf⟩ => ⟨.app f' a, convApp env sig hf (fun _ => .refl a)⟩
    | .recTm 1 ml [] m [k] x =>
      match wh n x with
      | ⟨.ctor 1 0 [] [a], hx⟩ =>
        match hs : lookupCtorSpec env 1 0 with
        | some ⟨[f]⟩ =>
          match wh n (iotaRhs 1 0 ml [] m [k] [a] [f]) with
          | ⟨u, hu⟩ => ⟨u, convIota env sig hs hx hu⟩
        | _ => ⟨.recTm 1 ml [] m [k] (.ctor 1 0 [] [a]), convRec env sig hx⟩
      | ⟨x', hx⟩ => ⟨.recTm 1 ml [] m [k] x', convRec env sig hx⟩
    | t => ⟨t, fun _ => .refl t⟩

/-- Sound (not complete) conversion test: compare as written, then after weak-head reduction,
    then argument by argument. -/
private def conv : Nat → (a b : UTm) → Option (PLift (Conv env sig a b))
  | 0, _, _ => none
  | n + 1, a, b =>
    match eqTm a b with
    | some ⟨e⟩ => some ⟨fun _ => e ▸ .refl a⟩
    | none =>
      match wh env sig n a, wh env sig n b with
      | ⟨a', ha⟩, ⟨b', hb⟩ =>
        match (match a', b' with
          | .pi A B, .pi A' B' =>
            match conv n A A', conv n B B' with
            | some ⟨hA⟩, some ⟨hB⟩ => some ⟨convPi env sig hA hB⟩
            | _, _ => none
          | .lam A x, .lam A' x' =>
            match conv n A A', conv n x x' with
            | some ⟨hA⟩, some ⟨hx⟩ => some ⟨convLam env sig hA hx⟩
            | _, _ => none
          | .app f x, .app f' x' =>
            match conv n f f', conv n x x' with
            | some ⟨hf⟩, some ⟨hx⟩ => some ⟨convApp env sig hf hx⟩
            | _, _ => none
          | .ctor 1 0 [] [x], .ctor 1 0 [] [x'] =>
            match conv n x x' with
            | some ⟨hx⟩ => some ⟨convCtor env sig hx⟩
            | none => none
          | .recTm 1 l [] m [k] x, .recTm 1 l' [] m' [k'] x' =>
            match eqLvl l l', eqTm m m', eqTm k k', conv n x x' with
            | some ⟨hl⟩, some ⟨hm⟩, some ⟨hk⟩, some ⟨hx⟩ =>
              some ⟨hl ▸ hm ▸ hk ▸ convRec env sig hx⟩
            | _, _, _, _ => none
          | x, y =>
            match eqTm x y with
            | some ⟨e⟩ => some ⟨fun _ => e ▸ .refl x⟩
            | none => none : Option (PLift (Conv env sig a' b'))) with
        | some ⟨h⟩ => some ⟨fun Γ => .trans (ha Γ) (.trans (h Γ) (.symm (hb Γ)))⟩
        | none => none

/-- Evaluate a closed universe so that equal universes become syntactically equal. -/
private def tidy {P : List CtxEntry} {t : UTm} {l : XingLevel} (h : Typed env sig P t (.sort l)) :
    {A : UTm // Typed env sig P t A} :=
  match hl : closedLvl l with
  | true => ⟨.sort (num (evalLevel (fun _ => 0) l)), fun Γ => .conv (h Γ) (.sort _)
      (.level (.sort (fun v => (closedEval l hl v _).trans (numEval v _).symm)))⟩
  | false => ⟨.sort l, h⟩

private def asSort (n : Nat) {P : List CtxEntry} {t : UTm} (r : {A : UTm // Typed env sig P t A}) :
    Option {l : XingLevel // Typed env sig P t (.sort l)} :=
  match wh env sig n r.1 with
  | ⟨.sort l, h⟩ => some ⟨l, fun Γ => .conv (r.2 Γ) (.sort l) (h _)⟩
  | _ => none

private theorem lookupOuter (Γ : List CtxEntry) :
    ∀ (P : List CtxEntry) (k : Nat) (A : UTm), lookupTy P k = some A → lookupTy (P ++ Γ) k = some A
  | [], _, _, h => nomatch h
  | .bind _ :: _, 0, _, h => h
  | .defn _ _ :: _, 0, _, h => h
  | e :: P, k + 1, A, h => by
    have step : ∀ Q : List CtxEntry, lookupTy (e :: Q) (k + 1) = (lookupTy Q k).map (shift 1 0) := by
      intro Q; cases e <;> rfl
    rw [step] at h
    show lookupTy (e :: (P ++ Γ)) (k + 1) = some A
    rw [step]
    cases hP : lookupTy P k with
    | none => rw [hP] at h; exact nomatch h
    | some B => rw [lookupOuter Γ P k B hP]; rw [hP] at h; exact h

/-- Closed terms whose type has already been checked. -/
private abbrev Known := List {p : UTm × UTm // Typed env sig [] p.1 p.2}

private def recall : Known env sig → (P : List CtxEntry) → (t : UTm) →
    Option {A : UTm // Typed env sig P t A}
  | [], _, _ => none
  | ⟨(t', A), h⟩ :: ks, P, t =>
    match eqTm t' t with
    | some ⟨e⟩ => some ⟨A, fun Γ => e ▸ h (P ++ Γ)⟩
    | none => recall ks P t

variable (ks : Known env sig)

private def infer : Nat → (P : List CtxEntry) → (t : UTm) → Option {A : UTm // Typed env sig P t A}
  | 0, _, _ => none
  | n + 1, P, t =>
    match recall env sig ks P t with
    | some r => some r
    | none =>
      match t with
      | .var k =>
        match h : lookupTy P k with
        | some A => some ⟨A, fun Γ => .var (lookupOuter Γ P k A h)⟩
        | none => none
      | .sort l => some ⟨_, fun _ => .sort l⟩
      | .ind tag ls =>
        match h : env tag with
        | some e => some (tidy env sig (fun _ => .ind tag ls e h))
        | none => none
      | .pi A B =>
        match infer n P A, infer n (.bind A :: P) B with
        | some rA, some rB =>
          match asSort env sig n rA, asSort env sig n rB with
          | some ⟨_, hA⟩, some ⟨_, hB⟩ => some (tidy env sig (fun Γ => .pi (hA Γ) (hB Γ)))
          | _, _ => none
        | _, _ => none
      | .lam A b =>
        match infer n P A, infer n (.bind A :: P) b with
        | some rA, some ⟨_, hb⟩ =>
          match asSort env sig n rA with
          | some ⟨_, hA⟩ => some ⟨_, fun Γ => .lam (hA Γ) (hb Γ)⟩
          | none => none
        | _, _ => none
      | .app f a =>
        match infer n P f with
        | some ⟨Tf, hf⟩ =>
          match wh env sig n Tf with
          | ⟨.pi A B, hc⟩ =>
            match infer n P A, infer n (.bind A :: P) B, infer n P a with
            | some rA, some rB, some ⟨A', ha⟩ =>
              match asSort env sig n rA, asSort env sig n rB, conv env sig n A' A with
              | some ⟨_, hA⟩, some ⟨_, hB⟩, some ⟨hc'⟩ =>
                some ⟨_, fun Γ => .app (.conv (hf Γ) (.pi (hA Γ) (hB Γ)) (hc _)) (.conv (ha Γ) (hA Γ) (hc' _))⟩
              | _, _, _ => none
            | _, _, _ => none
          | _ => none
        | none => none
      | .ctor tag ci ls [a] =>
        match h : env tag with
        | some e =>
          match hs : getCtorSpec e.ctors ci with
          | some ⟨[f]⟩ =>
            match infer n P a, infer n P (fieldTm tag ls f) with
            | some ⟨A', ha⟩, some rX =>
              match asSort env sig n rX, conv env sig n A' (fieldTm tag ls f) with
              | some ⟨_, hX⟩, some ⟨hc⟩ =>
                some ⟨_, fun Γ => .ctor tag ci ls [a] e ⟨[f]⟩ h hs (.cons (.conv (ha Γ) (hX Γ) (hc _)) .nil)⟩
              | _, _ => none
            | _, _ => none
          | _ => none
        | none => none
      | .recTm tag ml ls m [k] x =>
        match h : env tag with
        | some ⟨al, [c], true⟩ =>
          match infer n P m, infer n P (.pi (.ind tag ls) (.sort ml)),
              infer n P k, infer n P (minorType tag 0 ls m c.fields),
              infer n P x, infer n P (.ind tag ls) with
          | some ⟨M, hm⟩, some rM, some ⟨K, hk⟩, some rK, some ⟨X, hx⟩, some rX =>
            match asSort env sig n rM, conv env sig n M (.pi (.ind tag ls) (.sort ml)),
                asSort env sig n rK, conv env sig n K (minorType tag 0 ls m c.fields),
                asSort env sig n rX, conv env sig n X (.ind tag ls) with
            | some ⟨_, sM⟩, some ⟨cM⟩, some ⟨_, sK⟩, some ⟨cK⟩, some ⟨_, sX⟩, some ⟨cX⟩ =>
              some ⟨_, fun Γ => .recTm tag ml ls m [k] x ⟨al, [c], true⟩ h (.inl rfl)
                (.conv (hm Γ) (sM Γ) (cM _)) (.cons (.conv (hk Γ) (sK Γ) (cK _)) (.nil 1))
                (.conv (hx Γ) (sX Γ) (cX _))⟩
            | _, _, _, _, _, _ => none
          | _, _, _, _, _, _ => none
        | _ => none
      | _ => none

private def check (n : Nat) (t X : UTm) : Option (PLift (Typed env sig [] t X)) :=
  match infer env sig ks n [] t, infer env sig ks n [] X with
  | some ⟨A, h⟩, some rX =>
    match asSort env sig n rX, conv env sig n A X with
    | some ⟨_, hX⟩, some ⟨hc⟩ => some ⟨fun Γ => .conv (h Γ) (hX Γ) (hc _)⟩
    | _, _ => none
  | _, _ => none

private theorem ofIsSome {t X : UTm} :
    ∀ {o : Option (PLift (Typed env sig [] t X))}, o.isSome = true → Typed env sig [] t X
  | some ⟨h⟩, _ => h

end Checker

/-! ## 2. The term (Geuvers' short form of the Hurkens paradox)

`F` is the empty type, `T` has the single constructor `box : S → T`. `code` and `el` go from a type
to an index and back. In the first environment the index is the type itself. In the second it is
its box, so quantifying over the small type `T` quantifies over all of `S`. -/

private def F : UTm := .ind 0 []
private def T : UTm := .ind 1 []

section Term

variable (S : UTm) (ml : XingLevel) (dom : UTm) (el code : UTm → UTm)

private def app2 (f a b : UTm) : UTm := .app (.app f a) b
private def app3 (f a b c : UTm) : UTm := .app (.app (.app f a) b) c
private def arr (A B : UTm) : UTm := .pi A (shift 1 0 B)

private def box (a : UTm) : UTm := .ctor 1 0 [] [a]
private def unbox (t : UTm) : UTm := .recTm 1 ml [] (.lam T S) [.lam S (.var 0)] t

private def R (a : UTm) : UTm := arr (arr (el a) T) (arr (el a) T)
private def V : UTm := .pi dom (arr (R el (.var 0)) (arr (el (.var 0)) T))
private def U : UTm := arr (V dom el) T
private def UT : UTm := arr (U dom el) T

private def sb (z : UTm) : UTm :=
  .lam dom (.lam (R el (.var 0)) (.lam (el (.var 1))
    (app2 (.var 1) (app2 (shift 3 0 z) (.var 2) (.var 1)) (.var 0))))

private def le : UTm :=
  .lam (UT dom el) (.lam (U dom el) (.app (.var 0)
    (.lam dom (.lam (R el (.var 0)) (.lam (el (.var 1)) (.app (.var 4)
      (.lam (V dom el) (app3 (sb dom el (.var 0)) (.var 3) (.var 2) (.var 1)))))))))

private def leAt (i x : UTm) : UTm := unbox S ml (app2 (le dom el) i x)
private def holds (i x : UTm) : UTm := unbox S ml (.app i x)

private def induct (i : UTm) : UTm :=
  .pi (U dom el) (arr (leAt S ml dom el (shift 1 0 i) (.var 0)) (holds S ml (shift 1 0 i) (.var 0)))

private def wf : UTm :=
  .lam (V dom el) (box (induct S ml dom el (app2 (.var 0) (code (U dom el)) (le dom el))))

private def twist (x : UTm) : UTm :=
  .lam (V dom el) (app3 (sb dom el (.var 0)) (code (U dom el)) (le dom el) (shift 1 0 x))

private def twistSet (i : UTm) : UTm :=
  .lam (U dom el) (.app (shift 1 0 i) (twist dom el code (.var 0)))

private def allBelow (x : UTm) : UTm :=
  .pi (UT dom el) (arr (leAt S ml dom el (.var 0) (shift 1 0 x))
    (holds S ml (.var 0) (twist dom el code (shift 1 0 x))))

private def notBelow : UTm := .lam (U dom el) (box (arr (allBelow S ml dom el code (.var 0)) F))

private def omega : UTm :=
  .lam (UT dom el) (.lam (induct S ml dom el (.var 0)) (app2 (.var 0) (wf S ml dom el code)
    (.lam (U dom el) (.lam (leAt S ml dom el (twistSet dom el code (.var 2)) (.var 0))
      (app2 (.var 2) (twist dom el code (.var 1)) (.var 0))))))

private def notBelowInductive : UTm :=
  .lam (U dom el) (.lam (leAt S ml dom el (notBelow S ml dom el code) (.var 0))
    (.lam (allBelow S ml dom el code (.var 1))
      (app3 (.var 0) (notBelow S ml dom el code) (.var 1)
        (.lam (UT dom el) (.app (.var 1) (twistSet dom el code (.var 0)))))))

private def paradox : UTm :=
  .app (.lam (.pi (UT dom el) (arr (induct S ml dom el (.var 0)) (holds S ml (.var 0) (wf S ml dom el code))))
      (app3 (.var 0) (notBelow S ml dom el code) (notBelowInductive S ml dom el code)
        (.lam (UT dom el) (.app (.var 1) (twistSet dom el code (.var 0))))))
    (omega S ml dom el code)

end Term

/-! ## 3. The two environments -/

/-- `T` has one constructor, whose only field ranges over `Sort s`; tag 0 is the empty type. -/
def boxEnv (arity s : XingLevel) : IndEnv
  | 0 => some ⟨arity, [], true⟩
  | 1 => some ⟨arity, [⟨[.nonRec (.sort s) (.succ s)]⟩], true⟩
  | _ => none

private theorem specOf {c : CtorSpec} :
    ∀ {ci : Nat} {s : CtorSpec}, getCtorSpec [c] ci = some s → s = c
  | 0, _, h => (Option.some.inj h).symm
  | _ + 1, _, h => nomatch h

/-- A property of every constructor of `boxEnv` only has to be checked at the one constructor. -/
private theorem forSpec {arity s : XingLevel} {P : Nat → IndEntry → CtorSpec → Prop}
    (h1 : P 1 ⟨arity, [⟨[.nonRec (.sort s) (.succ s)]⟩], true⟩ ⟨[.nonRec (.sort s) (.succ s)]⟩) :
    ∀ tag e, boxEnv arity s tag = some e → ∀ sp, (∃ ci, getCtorSpec e.ctors ci = some sp) → P tag e sp
  | 0, _, h, _, ⟨_, h2⟩ => by cases Option.some.inj h; exact nomatch h2
  | 1, _, h, _, ⟨_, h2⟩ => by cases Option.some.inj h; exact specOf h2 ▸ h1
  | _ + 2, _, h, _, _ => nomatch h

/-- The clauses of `EnvWf` with the two universe clauses left open. -/
def EnvShapeWf (env : IndEnv) (Rest : IndEntry → CtorSpec → Prop) : Prop :=
  ∀ tag entry, env tag = some entry → ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
    allFieldsClosed spec.fields = true ∧ allFieldsIndsLt tag spec.fields = true ∧ Rest entry spec

private theorem boxSigWf (arity s : XingLevel) : SigWf (boxEnv arity s) emptySig where
  closedDef := fun _ _ h => nomatch h
  wallBound := fun _ _ h => nomatch h
  closedTy := fun _ _ h => nomatch h
  tyValid := fun _ _ h => nomatch h
  declOrdered := ⟨id, fun _ _ h => h.elim (fun h => nomatch h) (fun h => nomatch h)⟩
  noAxiomLi := fun _ _ h => nomatch h
  fieldsConstSafe := forSpec (P := fun tag _ sp => ∀ f, f ∈ sp.fields → ∀ cid,
      fieldSpecMentionsConst cid f = true → _) fun f hf c hc => by
    cases hf with
    | head => exact nomatch hc
    | tail _ h => cases h

private theorem boxTypesWf (arity s : XingLevel) (hs : ∀ v, instLevel v s = s) :
    EnvTypesWf (boxEnv arity s) emptySig := forSpec (P := fun _ _ sp => _ ∧ _) (by
  constructor
  · intro ty l hm Γ lvls
    cases hm with
    | head =>
      show UHasType _ _ _ _ (.sort (instLevel _ s)) (.sort (.succ (instLevel _ s)))
      exact .sort _
    | tail _ h => cases h
  · intro _ _ hm
    cases hm with
    | tail _ h => cases h)

namespace Prop1

private abbrev E : IndEnv := boxEnv .zero .zero
private abbrev Passes (ks : Known E emptySig) (t X : UTm) : Prop :=
  (check E emptySig ks 60 t X).isSome = true
private abbrev Holds (t X : UTm) : Prop := Typed E emptySig [] t X

private theorem hV : Holds (V (.sort .zero) id) (.sort .zero) :=
  ofIsSome _ _ (show Passes [] _ _ by decide +kernel)
private def k1 : Known E emptySig := [⟨(_, _), hV⟩]
private theorem hU : Holds (U (.sort .zero) id) (.sort .zero) :=
  ofIsSome _ _ (show Passes k1 _ _ by decide +kernel)
private def k2 : Known E emptySig := ⟨(_, _), hU⟩ :: k1
private theorem hUT : Holds (UT (.sort .zero) id) (.sort .zero) :=
  ofIsSome _ _ (show Passes k2 _ _ by decide +kernel)
private def k3 : Known E emptySig := ⟨(_, _), hUT⟩ :: k2
private theorem hle : Holds (le (.sort .zero) id) (arr (UT (.sort .zero) id) (UT (.sort .zero) id)) :=
  ofIsSome _ _ (show Passes k3 _ _ by decide +kernel)
private def k4 : Known E emptySig := ⟨(_, _), hle⟩ :: k3
private theorem hwf : Holds (wf (.sort .zero) (.succ .zero) (.sort .zero) id id) (U (.sort .zero) id) :=
  ofIsSome _ _ (show Passes k4 _ _ by decide +kernel)
private def k5 : Known E emptySig := ⟨(_, _), hwf⟩ :: k4
private theorem hnb : Holds (notBelow (.sort .zero) (.succ .zero) (.sort .zero) id id) (UT (.sort .zero) id) :=
  ofIsSome _ _ (show Passes k5 _ _ by decide +kernel)
private def k6 : Known E emptySig := ⟨(_, _), hnb⟩ :: k5
theorem absurd : Holds (paradox (.sort .zero) (.succ .zero) (.sort .zero) id id) F :=
  ofIsSome _ _ (show Passes k6 _ _ by decide +kernel)

end Prop1

namespace Type1

private abbrev E : IndEnv := boxEnv (.succ .zero) (.succ .zero)
private abbrev Passes (ks : Known E emptySig) (t X : UTm) : Prop :=
  (check E emptySig ks 60 t X).isSome = true
private abbrev Holds (t X : UTm) : Prop := Typed E emptySig [] t X

private theorem hV : Holds (V T (unbox (.sort (.succ .zero)) (.succ (.succ .zero)))) (.sort (.succ .zero)) :=
  ofIsSome _ _ (show Passes [] _ _ by decide +kernel)
private def k1 : Known E emptySig := [⟨(_, _), hV⟩]
private theorem hU : Holds (U T (unbox (.sort (.succ .zero)) (.succ (.succ .zero)))) (.sort (.succ .zero)) :=
  ofIsSome _ _ (show Passes k1 _ _ by decide +kernel)
private def k2 : Known E emptySig := ⟨(_, _), hU⟩ :: k1
private theorem hUT : Holds (UT T (unbox (.sort (.succ .zero)) (.succ (.succ .zero)))) (.sort (.succ .zero)) :=
  ofIsSome _ _ (show Passes k2 _ _ by decide +kernel)
private def k3 : Known E emptySig := ⟨(_, _), hUT⟩ :: k2
private theorem hle : Holds (le T (unbox (.sort (.succ .zero)) (.succ (.succ .zero)))) (arr (UT T (unbox (.sort (.succ .zero)) (.succ (.succ .zero)))) (UT T (unbox (.sort (.succ .zero)) (.succ (.succ .zero))))) :=
  ofIsSome _ _ (show Passes k3 _ _ by decide +kernel)
private def k4 : Known E emptySig := ⟨(_, _), hle⟩ :: k3
private theorem hwf : Holds (wf (.sort (.succ .zero)) (.succ (.succ .zero)) T (unbox (.sort (.succ .zero)) (.succ (.succ .zero))) box) (U T (unbox (.sort (.succ .zero)) (.succ (.succ .zero)))) :=
  ofIsSome _ _ (show Passes k4 _ _ by decide +kernel)
private def k5 : Known E emptySig := ⟨(_, _), hwf⟩ :: k4
private theorem hnb : Holds (notBelow (.sort (.succ .zero)) (.succ (.succ .zero)) T (unbox (.sort (.succ .zero)) (.succ (.succ .zero))) box) (UT T (unbox (.sort (.succ .zero)) (.succ (.succ .zero)))) :=
  ofIsSome _ _ (show Passes k5 _ _ by decide +kernel)
private def k6 : Known E emptySig := ⟨(_, _), hnb⟩ :: k5
theorem absurd : Holds (paradox (.sort (.succ .zero)) (.succ (.succ .zero)) T (unbox (.sort (.succ .zero)) (.succ (.succ .zero))) box) F :=
  ofIsSome _ _ (show Passes k6 _ _ by decide +kernel)

end Type1

/-! ## 4. None of the three conditions can be dropped -/

/-- **The large elimination gate is needed.** Drop it alone, and a closed term of the empty
    proposition is well typed. -/
theorem largeElimGateNeeded :
    SigWf (boxEnv .zero .zero) emptySig ∧ SigDefsWf (boxEnv .zero .zero) emptySig ∧
    EnvTypesWf (boxEnv .zero .zero) emptySig ∧
    EnvShapeWf (boxEnv .zero .zero) (fun entry spec => CtorUnivOk entry.arityLvl spec.fields) ∧
    ¬ EnvWf (boxEnv .zero .zero) ∧
    ∃ t, UHasType (boxEnv .zero .zero) emptySig WallMask.li [] t (.ind 0 []) :=
  ⟨boxSigWf _ _, (fun _ _ _ h => nomatch h), boxTypesWf _ _ (fun _ => rfl),
    forSpec ⟨rfl, rfl, .inl fun _ => rfl⟩,
    (fun h => match (h 1 _ rfl _ ⟨0, rfl⟩).2.2.2 rfl with
      | .inl never => never (fun _ => 0) rfl
      | .inr one => Nat.noConfusion (one.2 _ (.head _) (fun _ => 0))),
    ⟨_, Prop1.absurd []⟩⟩

/-- **The field universe bound is needed.** Drop it alone, and a closed term of the empty type in
    `Sort 1` is well typed. -/
theorem ctorUniverseNeeded :
    SigWf (boxEnv (.succ .zero) (.succ .zero)) emptySig ∧
    SigDefsWf (boxEnv (.succ .zero) (.succ .zero)) emptySig ∧
    EnvTypesWf (boxEnv (.succ .zero) (.succ .zero)) emptySig ∧
    EnvShapeWf (boxEnv (.succ .zero) (.succ .zero)) LargeElimOk ∧
    ¬ EnvWf (boxEnv (.succ .zero) (.succ .zero)) ∧
    ∃ t, UHasType (boxEnv (.succ .zero) (.succ .zero)) emptySig WallMask.li [] t (.ind 0 []) :=
  ⟨boxSigWf _ _, (fun _ _ _ h => nomatch h), boxTypesWf _ _ (fun _ => rfl),
    forSpec ⟨rfl, rfl, fun _ => .inl fun _ h => Nat.noConfusion h⟩,
    (fun h => match (h 1 _ rfl _ ⟨0, rfl⟩).2.2.1 with
      | .inl zero => Nat.noConfusion (zero (fun _ => 0))
      | .inr le => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (le _ (.head _) (fun _ => 0)))),
    ⟨_, Type1.absurd []⟩⟩

/-- An endless chain of transparent constants `c₀ := c₁`, `c₁ := c₂`, …, all of the empty type. -/
def chainSig : Sig where
  arity := fun _ => 0
  tyOf := fun _ => some (.ind 0 [])
  defOf := fun n => some (.const (n + 1) [])
  wallOf := fun _ => WallMask.li

def emptyOnlyEnv : IndEnv
  | 0 => some ⟨.zero, [], true⟩
  | _ => none

private theorem natEqTrue : ∀ {m n : Nat}, natEqBool m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqTrue h)

private theorem natEqSelf : ∀ n : Nat, natEqBool n n = true
  | 0 => rfl
  | n + 1 => natEqSelf n

private theorem chainAcyclic : SigDefAcyclic chainSig := by
  have up : ∀ {a b : Nat}, ConstReaches chainSig a b → a < b := by
    intro a b h
    induction h with
    | base hd hm =>
      cases Option.some.inj hd
      exact natEqTrue hm ▸ Nat.lt_succ_self _
    | step _ hd hm ih =>
      cases Option.some.inj hd
      exact natEqTrue hm ▸ Nat.lt_succ_of_lt ih
  exact fun _ h => Nat.lt_irrefl _ (up h)

/-- **Declaration order is needed.** Every constant below has a closed, well-typed definition and
    none reaches itself, so every other field of `SigWf` holds; yet each has the empty type, because
    the chain never ends in a real term. -/
theorem declOrderNeeded :
    SigDefAcyclic chainSig ∧ SigClosed chainSig ∧ SigWallBound chainSig ∧
    (∀ id ty, chainSig.tyOf id = some ty → isClosedAt 0 ty = true ∧
      ∃ l, UHasType emptyOnlyEnv chainSig WallMask.li [] ty (.sort l)) ∧
    (∀ id ty, chainSig.tyOf id = some ty → chainSig.defOf id = none →
      chainSig.wallOf id ≠ WallMask.li) ∧
    SigDefsWf emptyOnlyEnv chainSig ∧ IndFieldsConstSafe emptyOnlyEnv chainSig ∧
    EnvWf emptyOnlyEnv ∧ EnvTypesWf emptyOnlyEnv chainSig ∧
    ¬ SigWf emptyOnlyEnv chainSig ∧
    UHasType emptyOnlyEnv chainSig WallMask.li [] (.const 0 []) (.ind 0 []) := by
  have none : ∀ {tag : Nat} {entry : IndEntry}, emptyOnlyEnv tag = some entry →
      ∀ {spec : CtorSpec}, (∃ ci, getCtorSpec entry.ctors ci = some spec) → False := by
    intro tag entry h spec ⟨_, hs⟩
    match tag, h with
    | 0, h => cases Option.some.inj h; exact nomatch hs
  refine ⟨chainAcyclic, ?_, ?_, ?_, (fun _ _ _ h => nomatch h), ?_, fun _ _ h _ hs => (none h hs).elim,
    fun _ _ h _ hs => (none h hs).elim, fun _ _ h _ hs => (none h hs).elim, ?_,
    .const 0 [] (.ind 0 []) rfl rfl (wallLeRefl _)⟩
  · intro _ _ h; cases Option.some.inj h; rfl
  · intro _ _ h; cases Option.some.inj h; exact wallLeRefl _
  · intro _ _ h; cases Option.some.inj h; exact ⟨rfl, _, .ind 0 [] ⟨.zero, [], true⟩ rfl⟩
  · intro id _ _ hd ht
    cases Option.some.inj hd
    cases Option.some.inj ht
    exact .const (id + 1) [] (.ind 0 []) rfl rfl (wallLeRefl _)
  · intro h
    have ⟨rank, hr⟩ := h.declOrdered
    have down : ∀ n, rank n + n ≤ rank 0 := by
      intro n
      induction n with
      | zero => exact Nat.le.refl
      | succ n ih =>
        have hlt := hr n _ (.inr rfl) (n + 1) (natEqSelf (n + 1))
        exact Nat.le_trans (Nat.add_right_comm (rank (n + 1)) n 1 ▸ Nat.add_le_add_right hlt n) ih
    exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_left _ _) (down (rank 0 + 1)))

/-! ## 5. Ordinary inductive types still pass -/

/-- The empty type, a true proposition with large elimination, `Nat : Sort 1`, and
    `Ord : Sort 1` with the positive-arrow constructor `lim : (Nat → Ord) → Ord`. -/
def ordinaryEnv : IndEnv
  | 0 => some ⟨.succ .zero, [], true⟩
  | 1 => some ⟨.zero, [⟨[]⟩], true⟩
  | 2 => some ⟨.succ .zero, [⟨[]⟩, ⟨[.directRec]⟩], true⟩
  | 3 => some ⟨.succ .zero, [⟨[]⟩, ⟨[.directRec]⟩, ⟨[.posArrow [.ind 2 []] [.succ .zero]]⟩], true⟩
  | _ => none

theorem ordinaryEnvWf : EnvWf ordinaryEnv ∧ EnvTypesWf ordinaryEnv emptySig := by
  have never : levelNeverZero (.succ .zero) := fun _ h => Nat.noConfusion h
  have none : ∀ {P : FieldSpec → Prop}, ∀ f, f ∈ ([] : List FieldSpec) → P f := fun _ h => nomatch h
  have one : ∀ {P : FieldSpec → Prop} {g : FieldSpec}, P g → ∀ f, f ∈ [g] → P f := by
    intro P g hg f hf
    cases hf with
    | head => exact hg
    | tail _ h => cases h
  constructor
  · intro tag entry he spec hsp
    match tag, he with
    | 0, he => cases Option.some.inj he; have ⟨_, h⟩ := hsp; exact nomatch h
    | 1, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ => cases Option.some.inj h; exact ⟨rfl, rfl, .inr none, fun _ => .inr ⟨rfl, none⟩⟩
    | 2, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ => cases Option.some.inj h; exact ⟨rfl, rfl, .inr none, fun _ => .inl never⟩
      | ⟨1, h⟩ =>
        cases Option.some.inj h
        exact ⟨rfl, rfl, .inr (one fun _ => Nat.le.refl), fun _ => .inl never⟩
    | 3, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ => cases Option.some.inj h; exact ⟨rfl, rfl, .inr none, fun _ => .inl never⟩
      | ⟨1, h⟩ | ⟨2, h⟩ =>
        cases Option.some.inj h
        exact ⟨rfl, rfl, .inr (one fun _ => Nat.le.refl), fun _ => .inl never⟩
  · intro tag entry he spec hsp
    match tag, he with
    | 0, he => cases Option.some.inj he; have ⟨_, h⟩ := hsp; exact nomatch h
    | 1, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ => cases Option.some.inj h; exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    | 2, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ => cases Option.some.inj h; exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      | ⟨1, h⟩ => cases Option.some.inj h; exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    | 3, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ => cases Option.some.inj h; exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      | ⟨1, h⟩ => cases Option.some.inj h; exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      | ⟨2, h⟩ =>
        cases Option.some.inj h
        refine ⟨(fun _ _ h => nomatch h), ?_⟩
        intro _ _ hm
        cases hm with
        | head => exact fun _ _ => ⟨.ind 2 [] ⟨.succ .zero, [⟨[]⟩, ⟨[.directRec]⟩], true⟩ rfl, trivial⟩
        | tail _ h => cases h

/-! ## 6. Wall Lattice, Universe Level Order & Strict Positivity Laws -/

private theorem wallMaskExt {a b : WallMask}
    (h1 : a.yan = b.yan) (h2 : a.yuan = b.yuan) (h3 : a.wen = b.wen) (h4 : a.yun = b.yun) :
    a = b := by
  cases a; cases b
  cases h1; cases h2; cases h3; cases h4
  rfl

private theorem boolOrIdem (x : Bool) : Bool.or x x = x := by cases x <;> rfl

private theorem boolLeIffOrEq (x y : Bool) : boolLe x y ↔ Bool.or x y = y := by
  constructor
  · intro h; cases x <;> cases y
    · rfl
    · rfl
    · exact (h rfl).symm
    · rfl
  · intro h hx; rw [hx] at h; rw [← h]; rfl

theorem wallJoinIdem (a : WallMask) : wallJoin a a = a :=
  wallMaskExt (boolOrIdem a.yan) (boolOrIdem a.yuan) (boolOrIdem a.wen) (boolOrIdem a.yun)

theorem wallLe_iff_join_eq (a b : WallMask) : wallLe a b ↔ wallJoin a b = b :=
  ⟨fun h => wallMaskExt ((boolLeIffOrEq _ _).mp h.1) ((boolLeIffOrEq _ _).mp h.2.1)
      ((boolLeIffOrEq _ _).mp h.2.2.1) ((boolLeIffOrEq _ _).mp h.2.2.2),
   fun h => ⟨(boolLeIffOrEq _ _).mpr (congrArg WallMask.yan h),
      (boolLeIffOrEq _ _).mpr (congrArg WallMask.yuan h),
      (boolLeIffOrEq _ _).mpr (congrArg WallMask.wen h),
      (boolLeIffOrEq _ _).mpr (congrArg WallMask.yun h)⟩⟩

/-- Joining never clears any non-`LI` bit (`YAN`, `YUAN`, `WEN`, `YUN`). -/
theorem wallJoin_never_clears_bits (a b : WallMask) :
    (a.yan = true → (wallJoin a b).yan = true) ∧
    (a.yuan = true → (wallJoin a b).yuan = true) ∧
    (a.wen = true → (wallJoin a b).wen = true) ∧
    (a.yun = true → (wallJoin a b).yun = true) ∧
    (b.yan = true → (wallJoin a b).yan = true) ∧
    (b.yuan = true → (wallJoin a b).yuan = true) ∧
    (b.wen = true → (wallJoin a b).wen = true) ∧
    (b.yun = true → (wallJoin a b).yun = true) :=
  ⟨(wallLeJoinLeft a b).1, (wallLeJoinLeft a b).2.1,
   (wallLeJoinLeft a b).2.2.1, (wallLeJoinLeft a b).2.2.2,
   (wallLeJoinRight a b).1, (wallLeJoinRight a b).2.1,
   (wallLeJoinRight a b).2.2.1, (wallLeJoinRight a b).2.2.2⟩

theorem wallMaskToBits_li : wallMaskToBits WallMask.li = 0 := rfl
theorem wallMaskToBits_yan : wallMaskToBits WallMask.yanBit = 1 := rfl
theorem wallMaskToBits_yuan : wallMaskToBits WallMask.yuanBit = 2 := rfl
theorem wallMaskToBits_wen : wallMaskToBits WallMask.wenBit = 4 := rfl
theorem wallMaskToBits_yun : wallMaskToBits WallMask.yunBit = 8 := rfl

private theorem natMaxZeroRight : ∀ (a : Nat), natMax a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

private theorem natMaxIdem : ∀ (a : Nat), natMax a a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (natMaxIdem a)

private theorem natMaxComm : ∀ (a b : Nat), natMax a b = natMax b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => congrArg Nat.succ (natMaxComm a b)

private theorem natMaxAssoc : ∀ (a b c : Nat), natMax (natMax a b) c = natMax a (natMax b c)
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, 0 => rfl
  | a + 1, b + 1, c + 1 => congrArg Nat.succ (natMaxAssoc a b c)

private theorem natMaxLeLeft : ∀ (a b : Nat), a ≤ natMax a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeLeft a b)

private theorem natMaxLeRight : ∀ (a b : Nat), b ≤ natMax a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeRight a b)

private theorem natMaxLub : ∀ {a b c : Nat}, a ≤ c → b ≤ c → natMax a b ≤ c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | _ + 1, _ + 1, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (natMaxLub (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

private theorem natMaxMono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    natMax a₁ b₁ ≤ natMax a₂ b₂ :=
  natMaxLub (Nat.le_trans ha (natMaxLeLeft a₂ b₂)) (Nat.le_trans hb (natMaxLeRight a₂ b₂))

private theorem imaxNatZeroLeft : ∀ (b : Nat), imaxNat 0 b = b
  | 0 => rfl
  | _ + 1 => rfl

private theorem imaxNatIdem : ∀ (a : Nat), imaxNat a a = a
  | 0 => rfl
  | a + 1 => natMaxIdem (a + 1)

private theorem imaxNatMono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    imaxNat a₁ b₁ ≤ imaxNat a₂ b₂ := by
  cases b₁ with
  | zero => exact Nat.zero_le _
  | succ _ =>
    cases b₂ with
    | zero => exact absurd hb (Nat.not_succ_le_zero _)
    | succ _ => exact natMaxMono ha hb

/-- Semantic ordering on universe levels across all parameter valuations. -/
abbrev LevelLe (a b : XingLevel) : Prop := levelLeq a b

theorem levelLeRefl (a : XingLevel) : LevelLe a a :=
  fun val => Nat.le_refl (evalLevel val a)

theorem levelLeTrans {a b c : XingLevel} (h1 : LevelLe a b) (h2 : LevelLe b c) : LevelLe a c :=
  fun val => Nat.le_trans (h1 val) (h2 val)

theorem levelLeSucc {a b : XingLevel} (h : LevelLe a b) : LevelLe (.succ a) (.succ b) :=
  fun val => Nat.succ_le_succ (h val)

theorem levelLeMax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelLe a₁ a₂) (hb : LevelLe b₁ b₂) :
    LevelLe (.max a₁ b₁) (.max a₂ b₂) :=
  fun val => natMaxMono (ha val) (hb val)

theorem levelLeImax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelLe a₁ a₂) (hb : LevelLe b₁ b₂) :
    LevelLe (.imax a₁ b₁) (.imax a₂ b₂) :=
  fun val => imaxNatMono (ha val) (hb val)

theorem imaxZeroLeft (b : XingLevel) : LevelEq (.imax .zero b) b :=
  fun val => imaxNatZeroLeft (evalLevel val b)

theorem imaxIdem (a : XingLevel) : LevelEq (.imax a a) a :=
  fun val => imaxNatIdem (evalLevel val a)

theorem maxZeroLeft (b : XingLevel) : LevelEq (.max .zero b) b := fun _ => rfl

theorem maxZeroRight (a : XingLevel) : LevelEq (.max a .zero) a :=
  fun val => natMaxZeroRight (evalLevel val a)

theorem maxIdem (a : XingLevel) : LevelEq (.max a a) a :=
  fun val => natMaxIdem (evalLevel val a)

theorem maxComm (a b : XingLevel) : LevelEq (.max a b) (.max b a) :=
  fun val => natMaxComm (evalLevel val a) (evalLevel val b)

theorem maxAssoc (a b c : XingLevel) : LevelEq (.max (.max a b) c) (.max a (.max b c)) :=
  fun val => natMaxAssoc (evalLevel val a) (evalLevel val b) (evalLevel val c)

theorem instLevelPreservesLeq (sub : Nat → XingLevel) {a b : XingLevel}
    (h : LevelLe a b) : LevelLe (instLevel sub a) (instLevel sub b) := by
  intro val
  rw [instLevelEval val sub a, instLevelEval val sub b]
  exact h (fun p => evalLevel val (sub p))

/-- Impredicative `Prop` witness: `Sort u → Sort 0` lives in `Sort 0` (`imax u 0 ≡ 0`). -/
theorem impredicativePropPiWitness (u : XingLevel) :
    LevelEq (.imax u .zero) .zero ∧ levelNorm (.imax u .zero) = .zero :=
  ⟨imaxZeroRight u, rfl⟩

theorem strictPosSelfDirect : StrictPos 0 .selfInd :=
  StrictPos.selfApp [] rfl rfl

/-- Project a `FieldSpec` to its syntactic `IndTy` shape so every `FieldSpec` satisfies
    `StrictPos 0`. -/
def fieldSpecToIndTy : FieldSpec → IndTy
  | .nonRec _ _ => .base 0
  | .directRec => .selfInd
  | .posArrow doms _ =>
    let rec go : List UTm → IndTy
      | [] => .selfInd
      | _ :: ds => .pi (.base 0) (go ds)
    go doms

theorem fieldSpecIsStrictPos : ∀ f : FieldSpec, StrictPos 0 (fieldSpecToIndTy f)
  | .nonRec _ _ => StrictPos.nonRec (.base 0) rfl
  | .directRec => strictPosSelfDirect
  | .posArrow doms _ =>
    have hgo : ∀ ds : List UTm, StrictPos 0 (fieldSpecToIndTy.go ds) := fun ds => by
      induction ds with
      | nil => exact strictPosSelfDirect
      | cons _ _ ih => exact StrictPos.posArrow (.base 0) _ rfl ih
    hgo doms

/-- Concrete nominal tag separation witness: `Bool` (tag 1) and `Polarity` (tag 2) have identical
    shape yet remain provably distinct `IndDecl`s. -/
def boolIndDecl : IndDecl :=
  { tag := 1
    numParams := 0
    arity := .sort (.succ .zero)
    arityLvl := .succ .zero
    ctorTys := [.selfInd, .selfInd]
    largeElim := true }

def polarityIndDecl : IndDecl :=
  { tag := 2
    numParams := 0
    arity := .sort (.succ .zero)
    arityLvl := .succ .zero
    ctorTys := [.selfInd, .selfInd]
    largeElim := true }

theorem boolPolarityTagSeparated : boolIndDecl ≠ polarityIndDecl :=
  equalShapeDistinctTagSeparated boolIndDecl polarityIndDecl rfl rfl rfl
    (fun h => Nat.noConfusion (congrArg (fun n => n - 1) h))

private theorem congr2B {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

private theorem congr3B {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ :=
  match ha, hb, hc with
  | rfl, rfl, rfl => rfl

private theorem congr5B {α β γ δ ε ζ : Type} (f : α → β → γ → δ → ε → ζ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} {d₁ d₂ : δ} {e₁ e₂ : ε}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) (he : e₁ = e₂) :
    f a₁ b₁ c₁ d₁ e₁ = f a₂ b₂ c₂ d₂ e₂ :=
  match ha, hb, hc, hd, he with
  | rfl, rfl, rfl, rfl, rfl => rfl

private theorem listMapIdB {α : Type} (f : α → α) (hf : ∀ x, f x = x) :
    ∀ xs : List α, xs.map f = xs
  | [] => rfl
  | x :: xs => congr2B List.cons (hf x) (listMapIdB f hf xs)

mutual
  /-- Identity universe instantiation leaves every `UTm` unchanged. -/
  theorem instUnivId : ∀ t : UTm, instUnivTm XingLevel.param t = t
    | .var _ => rfl
    | .sort l => congrArg UTm.sort (instLevelId l)
    | .const id ls => congrArg (UTm.const id) (listMapIdB _ instLevelId ls)
    | .ind tag ls => congrArg (UTm.ind tag) (listMapIdB _ instLevelId ls)
    | .pi d c => congr2B UTm.pi (instUnivId d) (instUnivId c)
    | .lam d b => congr2B UTm.lam (instUnivId d) (instUnivId b)
    | .app f a => congr2B UTm.app (instUnivId f) (instUnivId a)
    | .letBind t v b => congr3B UTm.letBind (instUnivId t) (instUnivId v) (instUnivId b)
    | .fix t b => congr2B UTm.fix (instUnivId t) (instUnivId b)
    | .ctor tag ci ls args =>
      congr2B (UTm.ctor tag ci) (listMapIdB _ instLevelId ls) (instUnivListId args)
    | .recTm tag ml ls m mins maj =>
      congr5B (UTm.recTm tag) (instLevelId ml) (listMapIdB _ instLevelId ls)
        (instUnivId m) (instUnivListId mins) (instUnivId maj)

  theorem instUnivListId : ∀ xs : List UTm, instUnivList XingLevel.param xs = xs
    | [] => rfl
    | x :: xs => congr2B List.cons (instUnivId x) (instUnivListId xs)
end

/-- Multi-step wall taint monotonicity over `USteps`. -/
theorem wallTaintMonotonicMulti (env : IndEnv) (sig : Sig)
    (hwb : SigWallBound sig) (hewb : EnvWallLi env sig)
    {w : WallMask} {Γ : List CtxEntry} {t t' : UTm}
    (hcw : CtxWallBound sig w Γ) (hs : USteps env sig Γ t t')
    (ht : wallLe (wallOfTm sig t) w) :
    wallLe (wallOfTm sig t') w := by
  induction hs with
  | refl _ => exact ht
  | step hstep _ ih => exact ih (uWallTaintMonotonic env sig hwb hewb hcw hstep ht)

mutual
  private theorem termLevelEqWall (sig : Sig) :
      ∀ {a b : UTm}, TermLevelEq a b → wallOfTm sig a = wallOfTm sig b
    | _, _, .var _ => rfl
    | _, _, .sort _ => rfl
    | _, _, .const _ _ => rfl
    | _, _, .ind _ _ => rfl
    | _, _, .pi ha hb => congr2B wallJoin (termLevelEqWall sig ha) (termLevelEqWall sig hb)
    | _, _, .lam ha hb => congr2B wallJoin (termLevelEqWall sig ha) (termLevelEqWall sig hb)
    | _, _, .app hf ha => congr2B wallJoin (termLevelEqWall sig hf) (termLevelEqWall sig ha)
    | _, _, .letBind ht hv hb =>
      congr2B wallJoin (termLevelEqWall sig ht)
        (congr2B wallJoin (termLevelEqWall sig hv) (termLevelEqWall sig hb))
    | _, _, .fix ht hb =>
      congrArg (wallJoin WallMask.yunBit)
        (congr2B wallJoin (termLevelEqWall sig ht) (termLevelEqWall sig hb))
    | _, _, .ctor _ _ _ hargs => termListLevelEqWall sig hargs
    | _, _, .recTm _ _ _ hm hms hmaj =>
      congr2B wallJoin (termLevelEqWall sig hm)
        (congr2B wallJoin (termListLevelEqWall sig hms) (termLevelEqWall sig hmaj))

  private theorem termListLevelEqWall (sig : Sig) :
      ∀ {xs ys : List UTm}, TermListLevelEq xs ys → wallOfList sig xs = wallOfList sig ys
    | _, _, .nil => rfl
    | _, _, .cons h hs => congr2B wallJoin (termLevelEqWall sig h) (termListLevelEqWall sig hs)
end

/-- Convertible terms join at reducts with identical wall taint bounded by their respective
    context wall ceilings. -/
theorem convWallPreserved {env : IndEnv} {sig : Sig}
    (hc : SigClosed sig) (he : EnvWf env)
    (hwb : SigWallBound sig) (hewb : EnvWallLi env sig)
    {w₁ w₂ : WallMask} {Γ : List CtxEntry} {t₁ t₂ : UTm}
    (hcw₁ : CtxWallBound sig w₁ Γ) (hcw₂ : CtxWallBound sig w₂ Γ)
    (h : UConv env sig Γ t₁ t₂)
    (ht₁ : wallLe (wallOfTm sig t₁) w₁) (ht₂ : wallLe (wallOfTm sig t₂) w₂) :
    ∃ u₁ u₂, USteps env sig Γ t₁ u₁ ∧ USteps env sig Γ t₂ u₂ ∧ TermLevelEq u₁ u₂ ∧
      wallLe (wallOfTm sig u₁) w₁ ∧
      wallLe (wallOfTm sig u₂) w₂ ∧
      wallOfTm sig u₁ = wallOfTm sig u₂ := by
  have ⟨u₁, u₂, h1, h2, heq⟩ := uConvChurchRosser hc he h
  exact ⟨u₁, u₂, h1, h2, heq,
    wallTaintMonotonicMulti env sig hwb hewb hcw₁ h1 ht₁,
    wallTaintMonotonicMulti env sig hwb hewb hcw₂ h2 ht₂,
    termLevelEqWall sig heq⟩

/-- Concrete environment containing `Bool` (tag 0) and a non-recursive two-field `Pair` (tag 1)
    to witness that `EnvWf` and `EnvTypesWf` admit `.nonRec` constructor fields. -/
def nonRecEnv : IndEnv
  | 0 => some ⟨.succ .zero, [⟨[]⟩, ⟨[]⟩], true⟩
  | 1 => some ⟨.succ .zero, [⟨[.nonRec (.ind 0 []) (.succ .zero), .nonRec (.ind 0 []) (.succ .zero)]⟩], true⟩
  | _ => none

theorem nonRecFieldAccepted : EnvWf nonRecEnv ∧ EnvTypesWf nonRecEnv emptySig := by
  have never : levelNeverZero (.succ .zero) := fun _ h => Nat.noConfusion h
  constructor
  · intro tag entry he spec hsp
    match tag, he with
    | 0, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ | ⟨1, h⟩ =>
        cases Option.some.inj h
        exact ⟨rfl, rfl, .inr (fun _ hf => nomatch hf), fun _ => .inl never⟩
    | 1, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ =>
        cases Option.some.inj h
        refine ⟨rfl, rfl, .inr ?_, fun _ => .inl never⟩
        intro f hf
        cases hf with
        | head => exact fun _ => Nat.le.refl
        | tail _ hf' =>
          cases hf' with
          | head => exact fun _ => Nat.le.refl
          | tail _ h2 => cases h2
  · intro tag entry he spec hsp
    match tag, he with
    | 0, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ | ⟨1, h⟩ =>
        cases Option.some.inj h
        exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    | 1, he =>
      cases Option.some.inj he
      match hsp with
      | ⟨0, h⟩ =>
        cases Option.some.inj h
        constructor
        · intro ty l hm Γ lvls
          cases hm with
          | head => exact UHasType.ind 0 [] ⟨.succ .zero, [⟨[]⟩, ⟨[]⟩], true⟩ rfl
          | tail _ hm' =>
            cases hm' with
            | head => exact UHasType.ind 0 [] ⟨.succ .zero, [⟨[]⟩, ⟨[]⟩], true⟩ rfl
            | tail _ h2 => cases h2
        · intro _ _ hm
          cases hm with
          | tail _ hm' =>
            cases hm' with
            | tail _ h2 => cases h2

/-- Concrete universe-polymorphic identity constant (`arity 0 = 1`) witnessing non-vacuous `SigWf`
    and `SigDefsWf`. -/
def polySig : Sig where
  arity := fun
    | 0 => 1
    | _ => 0
  tyOf := fun
    | 0 => some (.pi (.sort (.param 0)) (.pi (.var 0) (.var 1)))
    | _ => none
  defOf := fun
    | 0 => some (.lam (.sort (.param 0)) (.lam (.var 0) (.var 0)))
    | _ => none
  wallOf := fun _ => WallMask.li

theorem polySigWfExample :
    polySig.arity 0 = 1 ∧ SigWf emptyIndEnv polySig ∧ SigDefsWf emptyIndEnv polySig := by
  refine ⟨rfl, ?_, ?_⟩
  · exact
      { closedDef := fun
          | 0, _, h => by cases Option.some.inj h; rfl
          | _ + 1, _, h => nomatch h
        wallBound := fun
          | 0, _, h => by cases Option.some.inj h; exact wallLeRefl _
          | _ + 1, _, h => nomatch h
        closedTy := fun
          | 0, _, h => by cases Option.some.inj h; rfl
          | _ + 1, _, h => nomatch h
        tyValid := fun
          | 0, _, h => by
            cases Option.some.inj h
            exact ⟨.imax (.succ (.param 0)) (.imax (.param 0) (.param 0)),
              UHasType.pi (.sort (.param 0)) (UHasType.pi (.var rfl) (.var rfl))⟩
          | _ + 1, _, h => nomatch h
        declOrdered := ⟨id, fun id t ht c hm => by
          match id with
          | 0 =>
            cases ht with
            | inl hty => cases Option.some.inj hty; exact Bool.noConfusion hm
            | inr hd => cases Option.some.inj hd; exact Bool.noConfusion hm
          | _ + 1 =>
            cases ht with
            | inl hty => exact nomatch hty
            | inr hd => exact nomatch hd⟩
        noAxiomLi := fun
          | 0, _, _, h => nomatch h
          | _ + 1, _, h, _ => nomatch h
        fieldsConstSafe := fun _ _ h => nomatch h }
  · intro id d ty hd ht
    match id with
    | 0 =>
      cases Option.some.inj hd
      cases Option.some.inj ht
      exact UHasType.lam (.sort (.param 0)) (UHasType.lam (.var rfl) (.var rfl))
    | _ + 1 => exact nomatch hd

/-! ## 7. Naive Non-Shifting Substitution Witness -/

namespace NaiveSubstWitness

/-- Minimal simply-typed Level-0 types for the de Bruijn capture counterexample. -/
inductive L0Ty where
  | base (id : Nat)
  | arr (dom : L0Ty) (cod : L0Ty)

/-- Minimal Level-0 de Bruijn terms. -/
inductive L0Tm where
  | var (idx : Nat)
  | lam (dom : L0Ty) (body : L0Tm)
  | app (fn : L0Tm) (arg : L0Tm)
  | letBind (ty : L0Ty) (val : L0Tm) (body : L0Tm)
  | const (id : Nat) (ty : L0Ty)

/-- Exact de Bruijn index shift. -/
def shift (d c : Nat) : L0Tm → L0Tm
  | .var k =>
    match natBle c k with
    | true => .var (k + d)
    | false => .var k
  | .const id ty => .const id ty
  | .lam dom body => .lam dom (shift d (c + 1) body)
  | .app fn arg => .app (shift d c fn) (shift d c arg)
  | .letBind ty val body => .letBind ty (shift d c val) (shift d (c + 1) body)

/-- Capture-avoiding single-variable substitution. -/
def substAt (j : Nat) (s : L0Tm) : L0Tm → L0Tm
  | .var k =>
    match natCmp k j with
    | .lt => .var k
    | .eq => s
    | .gt => .var (k - 1)
  | .const id ty => .const id ty
  | .lam dom body => .lam dom (substAt (j + 1) (shift 1 0 s) body)
  | .app fn arg => .app (substAt j s fn) (substAt j s arg)
  | .letBind ty val body => .letBind ty (substAt j s val) (substAt (j + 1) (shift 1 0 s) body)

/-- Buggy substitution that omits `shift 1 0 s` when descending under `lam` and `letBind`. -/
def naiveSubst (j : Nat) (s : L0Tm) : L0Tm → L0Tm
  | .var k =>
    match natCmp k j with
    | .lt => .var k
    | .eq => s
    | .gt => .var (k - 1)
  | .const id ty => .const id ty
  | .lam dom body => .lam dom (naiveSubst (j + 1) s body)
  | .app fn arg => .app (naiveSubst j s fn) (naiveSubst j s arg)
  | .letBind ty val body => .letBind ty (naiveSubst j s val) (naiveSubst (j + 1) s body)

/-- Relational context lookup for de Bruijn indices. -/
inductive Lookup : List L0Ty → Nat → L0Ty → Prop where
  | here (Γ : List L0Ty) (A : L0Ty) : Lookup (A :: Γ) 0 A
  | there (Γ : List L0Ty) (A B : L0Ty) (k : Nat) :
      Lookup Γ k A → Lookup (B :: Γ) (k + 1) A

/-- Simple typing judgment for the Level-0 de Bruijn calculus. -/
inductive HasType : List L0Ty → L0Tm → L0Ty → Prop where
  | var {Γ : List L0Ty} {k : Nat} {A : L0Ty} :
      Lookup Γ k A → HasType Γ (.var k) A
  | const {Γ : List L0Ty} {id : Nat} {A : L0Ty} :
      HasType Γ (.const id A) A
  | lam {Γ : List L0Ty} {A B : L0Ty} {body : L0Tm} :
      HasType (A :: Γ) body B → HasType Γ (.lam A body) (.arr A B)
  | app {Γ : List L0Ty} {fn arg : L0Tm} {A B : L0Ty} :
      HasType Γ fn (.arr A B) → HasType Γ arg A → HasType Γ (.app fn arg) B
  | letBind {Γ : List L0Ty} {val body : L0Tm} {A B : L0Ty} :
      HasType Γ val A → HasType (A :: Γ) body B → HasType Γ (.letBind A val body) B

/-- Explicit counterexample: under `Γ = [base 0]`, the β-redex
    `(λ (_ : base 0). λ (_ : base 1). #1) #0` has type `base 1 → base 0`.
    Capture-avoiding `substAt` yields `λ (_ : base 1). #1 : base 1 → base 0`,
    whereas `naiveSubst` captures `#0` under `λ (_ : base 1)`, yielding
    `λ (_ : base 1). #0`, which cannot have type `base 1 → base 0`. -/
theorem naiveSubstBreaksTyping :
    HasType [L0Ty.base 0]
      (.app (.lam (L0Ty.base 0) (.lam (L0Ty.base 1) (.var 1))) (.var 0))
      (.arr (L0Ty.base 1) (L0Ty.base 0)) ∧
    HasType [L0Ty.base 0]
      (substAt 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
      (.arr (L0Ty.base 1) (L0Ty.base 0)) ∧
    ¬ HasType [L0Ty.base 0]
      (naiveSubst 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
      (.arr (L0Ty.base 1) (L0Ty.base 0)) := by
  have hRedex :
      HasType [L0Ty.base 0]
        (.app (.lam (L0Ty.base 0) (.lam (L0Ty.base 1) (.var 1))) (.var 0))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) :=
    HasType.app
      (HasType.lam (HasType.lam (HasType.var (Lookup.there _ _ _ 0 (Lookup.here _ _)))))
      (HasType.var (Lookup.here _ _))
  have hGood :
      HasType [L0Ty.base 0]
        (substAt 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) :=
    HasType.lam (HasType.var (Lookup.there _ _ _ 0 (Lookup.here _ _)))
  have hBad :
      ¬ HasType [L0Ty.base 0]
        (naiveSubst 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) := by
    intro h
    have hlam : HasType [L0Ty.base 0] (.lam (L0Ty.base 1) (.var 0))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) := h
    cases hlam with
    | lam hbody =>
      cases hbody with
      | var lk => cases lk
  exact ⟨hRedex, hGood, hBad⟩

end NaiveSubstWitness

/-- Re-export of the de Bruijn naive-substitution capture counterexample. -/
theorem naiveSubstBreaksTyping :
    NaiveSubstWitness.HasType [NaiveSubstWitness.L0Ty.base 0]
      (.app (.lam (NaiveSubstWitness.L0Ty.base 0)
        (.lam (NaiveSubstWitness.L0Ty.base 1) (.var 1))) (.var 0))
      (.arr (NaiveSubstWitness.L0Ty.base 1) (NaiveSubstWitness.L0Ty.base 0)) ∧
    NaiveSubstWitness.HasType [NaiveSubstWitness.L0Ty.base 0]
      (NaiveSubstWitness.substAt 0 (.var 0) (.lam (NaiveSubstWitness.L0Ty.base 1) (.var 1)))
      (.arr (NaiveSubstWitness.L0Ty.base 1) (NaiveSubstWitness.L0Ty.base 0)) ∧
    ¬ NaiveSubstWitness.HasType [NaiveSubstWitness.L0Ty.base 0]
      (NaiveSubstWitness.naiveSubst 0 (.var 0) (.lam (NaiveSubstWitness.L0Ty.base 1) (.var 1)))
      (.arr (NaiveSubstWitness.L0Ty.base 1) (NaiveSubstWitness.L0Ty.base 0)) :=
  NaiveSubstWitness.naiveSubstBreaksTyping

/-! ## 8. `fix` Non-Conversion Witness -/

/-- `fix (self : Sort 0). self` is not convertible to `Sort 0` in any well-formed
    environment and closed signature, under any local context `Γ`, even though operational
    `fix` unfolding is well-typed under `WallMask.yunBit`. -/
theorem fixNotConvSort (env : IndEnv) (sig : Sig) (Γ : List CtxEntry)
    (he : EnvWf env) (hc : SigClosed sig) :
    ¬ UConv env sig Γ (.fix (.sort .zero) (.var 0)) (.sort .zero) := by
  intro h
  have ⟨_, _, h1, h2, heq⟩ := uConvChurchRosser hc he h
  have hfixInv : ∀ {x y : UTm}, USteps env sig Γ x y →
      x = .fix (.sort .zero) (.var 0) → y = .fix (.sort .zero) (.var 0) := by
    intro x y hxy
    induction hxy with
    | refl _ => intro hx; exact hx
    | step hs _ _ =>
      intro hx; rw [hx] at hs
      cases hs with
      | fixTy hty => cases hty
      | fixBody hb =>
        cases hb with
        | deltaLocal _ _ _ hk => cases hk
  have hsortInv : ∀ {x y : UTm}, USteps env sig Γ x y →
      x = .sort .zero → y = .sort .zero := by
    intro x y hxy
    induction hxy with
    | refl _ => intro hx; exact hx
    | step hs _ _ => intro hx; rw [hx] at hs; cases hs
  rw [hfixInv h1 rfl, hsortInv h2 rfl] at heq
  cases heq

/-! ## 9. Non-Positive Inductive Refutes Consistency (Curry / Mendler Paradox) -/

/-- Simple types for the unrestricted negative-inductive calculus. -/
inductive NegTy where
  | empty
  | bad
  | arr (dom cod : NegTy)

/-- Terms of the unrestricted calculus adding `mk : (Bad → Empty) → Bad` and
    `out : Bad → (Bad → Empty)`. -/
inductive NegTm where
  | var (k : Nat)
  | lam (dom : NegTy) (body : NegTm)
  | app (fn arg : NegTm)
  | mk (fn : NegTm)
  | out (x : NegTm)

inductive NegLookup : List NegTy → Nat → NegTy → Prop where
  | here (Γ : List NegTy) (A : NegTy) : NegLookup (A :: Γ) 0 A
  | there (Γ : List NegTy) (A B : NegTy) (k : Nat) :
      NegLookup Γ k A → NegLookup (B :: Γ) (k + 1) A

/-- Typing judgment permitting the non-strictly-positive inductive `(Bad → Empty) → Bad`. -/
inductive NegHasType : List NegTy → NegTm → NegTy → Prop where
  | var {Γ : List NegTy} {k : Nat} {A : NegTy} :
      NegLookup Γ k A → NegHasType Γ (.var k) A
  | lam {Γ : List NegTy} {A B : NegTy} {body : NegTm} :
      NegHasType (A :: Γ) body B → NegHasType Γ (.lam A body) (.arr A B)
  | app {Γ : List NegTy} {fn arg : NegTm} {A B : NegTy} :
      NegHasType Γ fn (.arr A B) → NegHasType Γ arg A → NegHasType Γ (.app fn arg) B
  | mk {Γ : List NegTy} {fn : NegTm} :
      NegHasType Γ fn (.arr .bad .empty) → NegHasType Γ (.mk fn) .bad
  | out {Γ : List NegTy} {x : NegTm} :
      NegHasType Γ x .bad → NegHasType Γ (.out x) (.arr .bad .empty)

/-- The non-strictly-positive constructor field `(SelfInd → False) → SelfInd` is
    rejected by `StrictPos`, yet admitting it produces both a closed well-typed term
    of `Empty` and a direct semantic refutation of `False`. -/
theorem nonPositiveInductiveRefutesConsistency :
    ¬ StrictPos 0 (.pi (.pi .selfInd (.base 0)) .selfInd) ∧
    (∃ t : NegTm, NegHasType [] t .empty) ∧
    (∀ (D : Type) (mk : (D → False) → D) (out : D → (D → False)),
      (∀ f : D → False, out (mk f) = f) → False) := by
  have hReject : ¬ StrictPos 0 (.pi (.pi .selfInd (.base 0)) .selfInd) :=
    strictPosRejectsNegArrow
  let delta : NegTm := .lam .bad (.app (.out (.var 0)) (.var 0))
  have hDelta : NegHasType [] delta (.arr .bad .empty) :=
    NegHasType.lam
      (NegHasType.app
        (NegHasType.out (NegHasType.var (NegLookup.here [] .bad)))
        (NegHasType.var (NegLookup.here [] .bad)))
  let omega : NegTm := .mk delta
  have hOmega : NegHasType [] omega .bad := NegHasType.mk hDelta
  have hEmpty : ∃ t : NegTm, NegHasType [] t .empty :=
    ⟨.app delta omega, NegHasType.app hDelta hOmega⟩
  have hFalse : ∀ (D : Type) (mk : (D → False) → D) (out : D → (D → False)),
      (∀ f : D → False, out (mk f) = f) → False := by
    intro D mk out _
    let selfNeg : D → False := fun x => out x x
    exact selfNeg (mk selfNeg)
  exact ⟨hReject, hEmpty, hFalse⟩

/-! ## 10. Large Elimination from `Prop` Breaks Proof Irrelevance -/

def tagBool : Nat := 1
def tagTwoProp : Nat := 6

def boolEntry : IndEntry :=
  { arityLvl := .succ .zero, ctors := [⟨[]⟩, ⟨[]⟩], largeElim := true }

def twoPropEntry : IndEntry :=
  { arityLvl := .zero, ctors := [⟨[]⟩, ⟨[]⟩], largeElim := false }

def twoPropUnsafeEntry : IndEntry :=
  { arityLvl := .zero, ctors := [⟨[]⟩, ⟨[]⟩], largeElim := true }

def safePropEnv : IndEnv
  | 1 => some boolEntry
  | 6 => some twoPropEntry
  | _ => none

def unsafePropEnv : IndEnv
  | 1 => some boolEntry
  | 6 => some twoPropUnsafeEntry
  | _ => none

theorem safePropEnvWf : EnvWf safePropEnv := by
  have never : levelNeverZero (.succ .zero) := fun _ h => Nat.noConfusion h
  intro tag entry he spec hsp
  match tag, he with
  | 1, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ | ⟨1, h⟩ =>
      cases Option.some.inj h
      exact ⟨rfl, rfl, .inr (fun _ hf => nomatch hf), fun _ => .inl never⟩
  | 6, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ | ⟨1, h⟩ =>
      cases Option.some.inj h
      exact ⟨rfl, rfl, .inl (fun _ => rfl), fun h => Bool.noConfusion h⟩

/-- The gate that `EnvWf` enforces (`LargeElimOk`) is exactly what `unsafePropEnv` violates. -/
theorem unsafePropEnvNotWf : ¬ EnvWf unsafePropEnv := fun h =>
  match (h 6 twoPropUnsafeEntry rfl ⟨[]⟩ ⟨0, rfl⟩).2.2.2 rfl with
  | .inl never => never (fun _ => 0) rfl
  | .inr one => Nat.noConfusion (Nat.succ.inj one.1)

private theorem lookupCtorSpecUnsafeToSafe (tag ci : Nat) :
    lookupCtorSpec unsafePropEnv tag ci = lookupCtorSpec safePropEnv tag ci := by
  match tag with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | _ + 7 => rfl

mutual
  private theorem uStepMapEnv {env₁ env₂ : IndEnv} {sig : Sig}
      (heq : ∀ tag ci, lookupCtorSpec env₁ tag ci = lookupCtorSpec env₂ tag ci) :
      ∀ {Γ : List CtxEntry} {a b : UTm}, UStep env₁ sig Γ a b → UStep env₂ sig Γ a b
    | _, _, _, .beta Γ dom body arg => .beta Γ dom body arg
    | _, _, _, .zeta Γ ty val body => .zeta Γ ty val body
    | _, _, _, .deltaLocal Γ k val hk => .deltaLocal Γ k val hk
    | _, _, _, .deltaConst Γ id ls d hd hlen => .deltaConst Γ id ls d hd hlen
    | _, _, _, .iota Γ tag ci ml lvls clvls m mins args spec hspec hlen hci =>
      .iota Γ tag ci ml lvls clvls m mins args spec ((heq tag ci).symm.trans hspec) hlen hci
    | _, _, _, .piDom hs => .piDom (uStepMapEnv heq hs)
    | _, _, _, .piCod hs => .piCod (uStepMapEnv heq hs)
    | _, _, _, .lamDom hs => .lamDom (uStepMapEnv heq hs)
    | _, _, _, .lamBody hs => .lamBody (uStepMapEnv heq hs)
    | _, _, _, .appFun hs => .appFun (uStepMapEnv heq hs)
    | _, _, _, .appArg hs => .appArg (uStepMapEnv heq hs)
    | _, _, _, .letTy hs => .letTy (uStepMapEnv heq hs)
    | _, _, _, .letVal hs => .letVal (uStepMapEnv heq hs)
    | _, _, _, .letBody hs => .letBody (uStepMapEnv heq hs)
    | _, _, _, .fixTy hs => .fixTy (uStepMapEnv heq hs)
    | _, _, _, .fixBody hs => .fixBody (uStepMapEnv heq hs)
    | _, _, _, .ctorArgs hs => .ctorArgs (uStepListMapEnv heq hs)
    | _, _, _, .recMotive hs => .recMotive (uStepMapEnv heq hs)
    | _, _, _, .recMinors hs => .recMinors (uStepListMapEnv heq hs)
    | _, _, _, .recMajor hs => .recMajor (uStepMapEnv heq hs)

  private theorem uStepListMapEnv {env₁ env₂ : IndEnv} {sig : Sig}
      (heq : ∀ tag ci, lookupCtorSpec env₁ tag ci = lookupCtorSpec env₂ tag ci) :
      ∀ {Γ : List CtxEntry} {xs ys : List UTm}, UStepList env₁ sig Γ xs ys → UStepList env₂ sig Γ xs ys
    | _, _, _, .head hs => .head (uStepMapEnv heq hs)
    | _, _, _, .tail hs => .tail (uStepListMapEnv heq hs)
end

private theorem uConvMapEnv {env₁ env₂ : IndEnv} {sig : Sig}
    (heq : ∀ tag ci, lookupCtorSpec env₁ tag ci = lookupCtorSpec env₂ tag ci)
    {Γ : List CtxEntry} {a b : UTm} (h : UConv env₁ sig Γ a b) : UConv env₂ sig Γ a b := by
  induction h with
  | refl t => exact .refl t
  | step hs => exact .step (uStepMapEnv heq hs)
  | level hl => exact .level hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **Large Elimination from `Prop` Breaks Proof Irrelevance:**
    1. `canLargeElim` refuses large elimination on `TwoProp` and `¬ allowsMotive twoPropEntry (.succ .zero)`.
    2. Bypassing the gate (`unsafePropEnv`) yields a well-typed discriminator `TwoProp → Bool`
       mapping `left` to `Bool.true` and `right` to `Bool.false` via ι-reduction, making the
       two results provably non-convertible (`¬ UConv`).
    3. Semantically, an eliminator `elim : P → Bool` separating `p₀ p₁ : P` refutes proof
       irrelevance (`¬ ∀ a b : P, a = b`). -/
theorem propLargeElimBreaksProofIrrelevance :
    (canLargeElim .zero 2 false = false) ∧
    (¬ allowsMotive twoPropEntry (.succ .zero)) ∧
    (let boolTy := UTm.ind tagBool []
     let twoTy  := UTm.ind tagTwoProp []
     let motive := UTm.lam twoTy boolTy
     let bTrue  := UTm.ctor tagBool 0 [] []
     let bFalse := UTm.ctor tagBool 1 [] []
     let pLeft  := UTm.ctor tagTwoProp 0 [] []
     let pRight := UTm.ctor tagTwoProp 1 [] []
     let dLeft  := UTm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pLeft
     let dRight := UTm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pRight
     UHasType unsafePropEnv emptySig WallMask.li [] dLeft (.app motive pLeft) ∧
     UHasType unsafePropEnv emptySig WallMask.li [] dRight (.app motive pRight) ∧
     UStep unsafePropEnv emptySig [] dLeft bTrue ∧
     UStep unsafePropEnv emptySig [] dRight bFalse ∧
     ¬ UConv unsafePropEnv emptySig [] dLeft dRight) ∧
    (∀ (P : Prop) (p₀ p₁ : P) (elim : P → Bool),
      elim p₀ = true → elim p₁ = false → ¬ (∀ a b : P, a = b)) := by
  have hGate : canLargeElim .zero 2 false = false := rfl
  have hNotAllow : ¬ allowsMotive twoPropEntry (.succ .zero) := by
    intro h
    cases h with
    | inl hFalse => exact Bool.noConfusion hFalse
    | inr hZero =>
      have h10 : (1 : Nat) = 0 := hZero (fun _ => 0)
      exact Nat.noConfusion h10
  let boolTy := UTm.ind tagBool []
  let twoTy  := UTm.ind tagTwoProp []
  let motive := UTm.lam twoTy boolTy
  let bTrue  := UTm.ctor tagBool 0 [] []
  let bFalse := UTm.ctor tagBool 1 [] []
  let pLeft  := UTm.ctor tagTwoProp 0 [] []
  let pRight := UTm.ctor tagTwoProp 1 [] []
  let dLeft  := UTm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pLeft
  let dRight := UTm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pRight
  have hMotive : UHasType unsafePropEnv emptySig WallMask.li [] motive (.pi twoTy (.sort (.succ .zero))) :=
    UHasType.lam (UHasType.ind tagTwoProp [] twoPropUnsafeEntry rfl)
      (UHasType.ind tagBool [] boolEntry rfl)
  have hBoolTrue : UHasType unsafePropEnv emptySig WallMask.li [] bTrue boolTy :=
    UHasType.ctor tagBool 0 [] [] boolEntry ⟨[]⟩ rfl rfl UArgsHaveType.nil
  have hBoolFalse : UHasType unsafePropEnv emptySig WallMask.li [] bFalse boolTy :=
    UHasType.ctor tagBool 1 [] [] boolEntry ⟨[]⟩ rfl rfl UArgsHaveType.nil
  have hLeft : UHasType unsafePropEnv emptySig WallMask.li [] pLeft twoTy :=
    UHasType.ctor tagTwoProp 0 [] [] twoPropUnsafeEntry ⟨[]⟩ rfl rfl UArgsHaveType.nil
  have hRight : UHasType unsafePropEnv emptySig WallMask.li [] pRight twoTy :=
    UHasType.ctor tagTwoProp 1 [] [] twoPropUnsafeEntry ⟨[]⟩ rfl rfl UArgsHaveType.nil
  have hMinor0 : UHasType unsafePropEnv emptySig WallMask.li [] bTrue (minorType tagTwoProp 0 [] motive []) := by
    unfold minorType mkMinorTypeAux mkIhPis
    exact UHasType.conv hBoolTrue (UHasType.app hMotive hLeft) (.symm (.step (.beta [] twoTy boolTy pLeft)))
  have hMinor1 : UHasType unsafePropEnv emptySig WallMask.li [] bFalse (minorType tagTwoProp 1 [] motive []) := by
    unfold minorType mkMinorTypeAux mkIhPis
    exact UHasType.conv hBoolFalse (UHasType.app hMotive hRight) (.symm (.step (.beta [] twoTy boolTy pRight)))
  have hMinors : UMinorsHaveType unsafePropEnv emptySig WallMask.li [] tagTwoProp [] motive 0 twoPropUnsafeEntry.ctors [bTrue, bFalse] :=
    UMinorsHaveType.cons hMinor0 (UMinorsHaveType.cons hMinor1 (UMinorsHaveType.nil 2))
  have hDL : UHasType unsafePropEnv emptySig WallMask.li [] dLeft (.app motive pLeft) :=
    UHasType.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pLeft
      twoPropUnsafeEntry rfl (.inl rfl) hMotive hMinors hLeft
  have hDR : UHasType unsafePropEnv emptySig WallMask.li [] dRight (.app motive pRight) :=
    UHasType.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pRight
      twoPropUnsafeEntry rfl (.inl rfl) hMotive hMinors hRight
  have hStepL : UStep unsafePropEnv emptySig [] dLeft bTrue :=
    UStep.iota [] tagTwoProp 0 (.succ .zero) [] [] motive [bTrue, bFalse] [] ⟨[]⟩ rfl rfl (Nat.succ_pos _)
  have hStepR : UStep unsafePropEnv emptySig [] dRight bFalse :=
    UStep.iota [] tagTwoProp 1 (.succ .zero) [] [] motive [bTrue, bFalse] [] ⟨[]⟩ rfl rfl (Nat.succ_lt_succ (Nat.succ_pos _))
  have hNotConv : ¬ UConv unsafePropEnv emptySig [] dLeft dRight := by
    intro hConv
    have h3 : UConv unsafePropEnv emptySig [] bTrue bFalse :=
      .trans (.symm (.step hStepL)) (.trans hConv (.step hStepR))
    have h3Safe : UConv safePropEnv emptySig [] bTrue bFalse :=
      uConvMapEnv lookupCtorSpecUnsafeToSafe h3
    have ⟨_, hci, _⟩ := uConvCtorInj emptySigWf.closedDef safePropEnvWf h3Safe
    exact Nat.noConfusion hci
  have hSem : ∀ (P : Prop) (p₀ p₁ : P) (elim : P → Bool),
      elim p₀ = true → elim p₁ = false → ¬ (∀ a b : P, a = b) := by
    intro P p₀ p₁ elim h0 h1 hIrrel
    have htf : true = false := by
      rw [← h0, ← h1, hIrrel p₀ p₁]
    exact Bool.noConfusion htf
  exact ⟨hGate, hNotAllow, ⟨hDL, hDR, hStepL, hStepR, hNotConv⟩, hSem⟩

/-! ## 11. Nederpelt Counterexample to Untyped Annotated `η` -/

/-- Naive extension of `UStep` with untyped `η`-contraction on domain-annotated `UTm`. -/
inductive UntypedAnnotatedStep (env : IndEnv) (sig : Sig) : List CtxEntry → UTm → UTm → Prop where
  | base {Γ : List CtxEntry} {a b : UTm} :
      UStep env sig Γ a b → UntypedAnnotatedStep env sig Γ a b
  | eta (Γ : List CtxEntry) (A f : UTm) :
      UntypedAnnotatedStep env sig Γ (.lam A (.app (shift 1 0 f) (.var 0))) f

/-- Reflexive-transitive closure of `UntypedAnnotatedStep`. -/
inductive UntypedAnnotatedSteps (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) :
    UTm → UTm → Prop where
  | refl (t : UTm) : UntypedAnnotatedSteps env sig Γ t t
  | step {a b c : UTm} :
      UntypedAnnotatedStep env sig Γ a b →
      UntypedAnnotatedSteps env sig Γ b c →
      UntypedAnnotatedSteps env sig Γ a c

private theorem lamSortVarNormal (l : XingLevel) :
    ∀ {u : UTm}, UntypedAnnotatedStep emptyIndEnv emptySig [] (.lam (.sort l) (.var 0)) u → False := by
  intro u h
  cases h with
  | base hs =>
    cases hs with
    | lamDom hd => cases hd
    | lamBody hb =>
      cases hb with
      | deltaLocal _ _ _ hl => cases hl

private theorem lamSortVarStepsEq (l : XingLevel) :
    ∀ {u : UTm}, UntypedAnnotatedSteps emptyIndEnv emptySig [] (.lam (.sort l) (.var 0)) u →
      u = .lam (.sort l) (.var 0) := by
  intro u h
  cases h with
  | refl _ => rfl
  | step hs _ => exact False.elim (lamSortVarNormal l hs)

/-- **Nederpelt counterexample:** adding untyped `η`-contraction directly to domain-annotated
    `UTm` breaks Church-Rosser. The term `λ (x : Sort 0). (λ (y : Sort 1). y) x` reduces in one
    step both to `λ (x : Sort 0). x` (by `β`) and to `λ (y : Sort 1). y` (by `η`), which are
    distinct normal forms with no `TermLevelEq`-common reduct. -/
theorem untypedAnnotatedEtaBreaksCR :
    let t : UTm := .lam (.sort .zero) (.app (.lam (.sort (.succ .zero)) (.var 0)) (.var 0))
    let r₁ : UTm := .lam (.sort .zero) (.var 0)
    let r₂ : UTm := .lam (.sort (.succ .zero)) (.var 0)
    UntypedAnnotatedStep emptyIndEnv emptySig [] t r₁ ∧
    UntypedAnnotatedStep emptyIndEnv emptySig [] t r₂ ∧
    ¬ ∃ u v, UntypedAnnotatedSteps emptyIndEnv emptySig [] r₁ u ∧
             UntypedAnnotatedSteps emptyIndEnv emptySig [] r₂ v ∧
             TermLevelEq u v := by
  refine ⟨.base (.lamBody (.beta [.bind (.sort .zero)] (.sort (.succ .zero)) (.var 0) (.var 0))),
    .eta [] (.sort .zero) (.lam (.sort (.succ .zero)) (.var 0)), ?_⟩
  intro ⟨u, v, hu, hv, heq⟩
  rw [lamSortVarStepsEq .zero hu, lamSortVarStepsEq (.succ .zero) hv] at heq
  cases heq with
  | lam hdom _ =>
    cases hdom with
    | sort hlv =>
      exact Nat.noConfusion (hlv (fun _ => 0))

end Dao.Core.WenSemantics.XingEnvBoundary
