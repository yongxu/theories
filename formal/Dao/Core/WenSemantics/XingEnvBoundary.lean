import Dao.Core.WenSemantics.XingUnifiedMeta

/-!
# Why admission needs more than strict positivity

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

end Dao.Core.WenSemantics.XingEnvBoundary
