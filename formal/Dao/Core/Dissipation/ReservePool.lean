import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Dissipation.OrderedScale

set_option genInjectivity false

/-!
# Separable Linear Gluing & Reserve Drain, Together or in Turn

**Main theorem.** `concurrentDrainBreachesFloor`: when two drains each preserve a positive reserve floor individually but their sum exceeds available storage plus supply, applying them concurrently breaches the floor.

**Proved inside this model:** `CommMonoid`, `AdditiveHom`, `LinearSystem`, `ReservePool`, `concurrentDrainBreachesFloor`, and `serialSchedulePreservesFloor`.

**External assumptions & scope:** Additive discrete resource accounting; no continuous queueing or game-theoretic bidding.
-/

namespace Dao.Core.Dissipation.ReservePool

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Dissipation.OrderedScale

universe u v w z q v₂ w₂ x

/-! ## 5. Separable Gluing & Reserve Drain, Together or in Turn -/

/-- Commutative monoid for separable linear constraints (`0` axioms). -/
structure CommMonoid (A : Type u) where
  zero : A
  add : A → A → A
  addAssoc : ∀ a b c, add (add a b) c = add a (add b c)
  addComm : ∀ a b, add a b = add b a
  zeroAdd : ∀ a, add zero a = a

namespace CommMonoid

def addZero {A : Type u} (M : CommMonoid A) (a : A) : M.add a M.zero = a :=
  (M.addComm a M.zero).trans (M.zeroAdd a)

def addAddAddComm {A : Type u} (M : CommMonoid A) (a b c d : A) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) :=
  (M.addAssoc a b (M.add c d)).trans
    ((congrArg (M.add a)
      ((M.addAssoc b c d).symm.trans
        ((congrArg (M.add · d) (M.addComm b c)).trans (M.addAssoc c b d)))).trans
      (M.addAssoc a c (M.add b d)).symm)

def totalOf {A : Type u} {X : Type v} (M : CommMonoid A) : List X → (X → A) → A
  | [], _ => M.zero
  | x :: xs, f => M.add (f x) (M.totalOf xs f)

theorem totalOfCongr {A : Type u} {X : Type v} (M : CommMonoid A) {a b : X → A} :
    ∀ {l : List X}, (∀ x, x ∈ l → a x = b x) → M.totalOf l a = M.totalOf l b
  | [], _ => rfl
  | x :: xs, same =>
    Eq.trans
      (congrArg (fun v => M.add v (M.totalOf xs a)) (same x (.head xs)))
      (congrArg (M.add (b x)) (M.totalOfCongr fun y mem => same y (.tail x mem)))

theorem totalOfZero {A : Type u} {X : Type v} (M : CommMonoid A) :
    ∀ l : List X, M.totalOf l (fun _ => M.zero) = M.zero
  | [] => rfl
  | _ :: xs => (M.zeroAdd _).trans (M.totalOfZero xs)

theorem totalOfAdd {A : Type u} {X : Type v} (M : CommMonoid A) (a b : X → A) :
    ∀ l : List X, M.totalOf l (fun x => M.add (a x) (b x)) = M.add (M.totalOf l a) (M.totalOf l b)
  | [] => (M.zeroAdd M.zero).symm
  | x :: xs =>
    (congrArg (M.add (M.add (a x) (b x))) (M.totalOfAdd a b xs)).trans
      (M.addAddAddComm (a x) (b x) (M.totalOf xs a) (M.totalOf xs b))

theorem totalOfSwap {A : Type u} {X : Type v} {Y : Type w} (M : CommMonoid A)
    (f : X → Y → A) :
    ∀ (xs : List X) (ys : List Y),
      M.totalOf xs (fun x => M.totalOf ys (fun y => f x y)) =
        M.totalOf ys (fun y => M.totalOf xs (fun x => f x y))
  | [], ys => (M.totalOfZero ys).symm
  | x :: xs, ys =>
    (congrArg (M.add (M.totalOf ys (f x))) (M.totalOfSwap f xs ys)).trans
      (M.totalOfAdd (fun y => f x y) (fun y => M.totalOf xs (fun x' => f x' y)) ys).symm

theorem totalOfMap {A : Type u} {X : Type v} {Y : Type w} (M : CommMonoid A)
    (g : X → Y) (a : Y → A) :
    ∀ l : List X, M.totalOf (l.map g) a = M.totalOf l (fun x => a (g x))
  | [] => rfl
  | _ :: l => congrArg (M.add _) (M.totalOfMap g a l)

theorem totalOfPerm {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A} :
    ∀ {l l' : List X}, List.Perm l l' → M.totalOf l a = M.totalOf l' a
  | _, _, .nil => rfl
  | _, _, .cons x h => congrArg (M.add (a x)) (M.totalOfPerm h)
  | _, _, .swap x y l =>
    (M.addAssoc (a y) (a x) (M.totalOf l a)).symm.trans
      ((congrArg (M.add · (M.totalOf l a)) (M.addComm (a y) (a x))).trans
        (M.addAssoc (a x) (a y) (M.totalOf l a)))
  | _, _, .trans h₁ h₂ => (M.totalOfPerm h₁).trans (M.totalOfPerm h₂)

theorem totalOfConstLength {A : Type u} {X : Type v} {Y : Type w} (M : CommMonoid A) {t : A} :
    ∀ {l : List X} {l' : List Y}, l.length = l'.length →
      M.totalOf l (fun _ => t) = M.totalOf l' (fun _ => t)
  | [], [], _ => rfl
  | _ :: _, _ :: _, same => congrArg (M.add t) (M.totalOfConstLength (Nat.succ.inj same))
  | [], _ :: _, same => Nat.noConfusion same
  | _ :: _, [], same => Nat.noConfusion same

def Cancellative {A : Type u} (M : CommMonoid A) : Prop :=
  ∀ a b c, M.add a c = M.add b c → a = b

def Invertible {A : Type u} (M : CommMonoid A) (a : A) : Prop :=
  ∃ b, M.add a b = M.zero

theorem summandOfMem {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A} :
    ∀ {l : List X} {x : X}, x ∈ l → ∃ r, M.add (a x) r = M.totalOf l a
  | _ :: l, _, .head _ => ⟨M.totalOf l a, rfl⟩
  | y :: _, x, .tail _ mem => match M.summandOfMem (a := a) mem with
    | ⟨r, e⟩ => ⟨M.add (a y) r, (M.addAssoc (a x) (a y) r).symm.trans
        ((congrArg (M.add · r) (M.addComm (a x) (a y))).trans
          ((M.addAssoc (a y) (a x) r).trans (congrArg (M.add (a y)) e)))⟩

theorem invertibleOfMem {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A}
    {l : List X} {x : X} (mem : x ∈ l) (zero : M.totalOf l a = M.zero) :
    M.Invertible (a x) :=
  match M.summandOfMem (a := a) mem with
  | ⟨r, e⟩ => ⟨r, e.trans zero⟩

theorem invertibleTotalOf {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A} :
    ∀ {l : List X}, (∀ x, x ∈ l → M.Invertible (a x)) → M.Invertible (M.totalOf l a)
  | [], _ => ⟨M.zero, M.zeroAdd M.zero⟩
  | x :: xs, inv => match inv x (.head xs), M.invertibleTotalOf (fun y mem => inv y (.tail x mem)) with
    | ⟨b, e⟩, ⟨c, e'⟩ =>
      ⟨M.add b c,
       (M.addAddAddComm (a x) (M.totalOf xs a) b c).trans
         ((congrArg (fun z => M.add z (M.add (M.totalOf xs a) c)) e).trans
           ((congrArg (M.add M.zero) e').trans (M.zeroAdd M.zero)))⟩

theorem cancelOfInvertible {A : Type u} (M : CommMonoid A) {a x y : A}
    (inv : M.Invertible a) (same : M.add a x = M.add a y) : x = y :=
  match inv with
  | ⟨b, e⟩ =>
    have ba : M.add b a = M.zero := (M.addComm b a).trans e
    calc x = M.add M.zero x := (M.zeroAdd x).symm
      _ = M.add (M.add b a) x := congrArg (M.add · x) ba.symm
      _ = M.add b (M.add a x) := M.addAssoc b a x
      _ = M.add b (M.add a y) := congrArg (M.add b) same
      _ = M.add (M.add b a) y := (M.addAssoc b a y).symm
      _ = M.add M.zero y := congrArg (M.add · y) ba
      _ = y := M.zeroAdd y

end CommMonoid

/-- Additive homomorphism between commutative monoids. -/
structure AdditiveHom {A : Type u} {B : Type v} (M : CommMonoid A) (N : CommMonoid B) where
  map : A → B
  mapZero : map M.zero = N.zero
  mapAdd : ∀ a b, map (M.add a b) = N.add (map a) (map b)

def AdditiveHom.id {A : Type u} (M : CommMonoid A) : AdditiveHom M M :=
  ⟨fun a => a, rfl, fun _ _ => rfl⟩

theorem AdditiveHom.totalOf {A : Type u} {B : Type v} {X : Type w}
    {M : CommMonoid A} {N : CommMonoid B} (h : AdditiveHom M N) (f : X → A) :
    ∀ l : List X, h.map (M.totalOf l f) = N.totalOf l (fun x => h.map (f x))
  | [] => h.mapZero
  | _ :: l => (h.mapAdd _ _).trans (congrArg (N.add _) (h.totalOf f l))

/-- Separable linear system over a commutative monoid `M`. -/
structure LinearSystem (K : Type u) (C : Type v) (G : Type w) {A : Type x} (M : CommMonoid A) where
  claims : List C
  counts : K → C → Bool
  part : K → C → G → A
  target : K → A
  outside : ∀ k c g, counts k c = false → part k c g = M.zero

namespace LinearSystem

def within {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (c : C) : Prop :=
  S.counts k c = true

def value {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (v : C → G) : A :=
  M.totalOf S.claims fun c => S.part k c (v c)

def support {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (v : C → G) : Prop :=
  S.value k v = S.target k

def Annihilates {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B}
    (S : LinearSystem K C G M) (ws : List (K × AdditiveHom M N)) : Prop :=
  ∀ c, c ∈ S.claims → ∀ g, N.totalOf ws (fun w => w.2.map (S.part w.1 c g)) = N.zero

def Contradicts {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B}
    (S : LinearSystem K C G M) (ws : List (K × AdditiveHom M N)) : Prop :=
  S.Annihilates ws ∧ N.totalOf ws (fun w => w.2.map (S.target w.1)) ≠ N.zero

theorem partCongr {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (c : C) {g g' : G} (same : S.within k c → g = g') :
    S.part k c g = S.part k c g' :=
  match counted : S.counts k c with
  | true => congrArg (S.part k c) (same counted)
  | false => (S.outside k c g counted).trans (S.outside k c g' counted).symm

theorem localSupport {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) {v v' : C → G}
    (same : ∀ c, S.within k c → v c = v' c) (met : S.support k v) : S.support k v' :=
  show S.value k v' = S.target k from
    (M.totalOfCongr (a := fun c => S.part k c (v' c)) (b := fun c => S.part k c (v c))
      fun c _ => S.partCongr k c fun w => (same c w).symm).trans met

theorem witnessValue {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (ann : S.Annihilates ws) (v : C → G) :
    N.totalOf ws (fun w => w.2.map (S.value w.1 v)) = N.zero :=
  (N.totalOfCongr (l := ws)
      (a := fun (w : K × AdditiveHom M N) => w.2.map (S.value w.1 v))
      (b := fun (w : K × AdditiveHom M N) => N.totalOf S.claims fun c => w.2.map (S.part w.1 c (v c)))
      fun (w : K × AdditiveHom M N) _ => w.2.totalOf (fun c => S.part w.1 c (v c)) S.claims).trans
    ((N.totalOfSwap (fun (w : K × AdditiveHom M N) c => w.2.map (S.part w.1 c (v c))) ws S.claims).trans
      ((N.totalOfCongr (l := S.claims)
          (a := fun c => N.totalOf ws fun (w : K × AdditiveHom M N) => w.2.map (S.part w.1 c (v c)))
          (b := fun _ => N.zero) fun c mem => ann c mem (v c)).trans
        (N.totalOfZero S.claims)))

theorem notAllMet {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (contra : S.Contradicts ws) (v : C → G) :
    ¬ ∀ w, w ∈ ws → S.support w.1 v :=
  fun all => contra.2
    ((N.totalOfCongr (l := ws)
        (a := fun (w : K × AdditiveHom M N) => w.2.map (S.value w.1 v))
        (b := fun (w : K × AdditiveHom M N) => w.2.map (S.target w.1))
        fun (w : K × AdditiveHom M N) mem => congrArg w.2.map (all w mem)).symm.trans
      (witnessValue contra.1 v))

/-- No context-free reading satisfies every context of a `LinearSystem` contradiction (`0` axioms). -/
theorem contradictsNoGlobal {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (contra : S.Contradicts ws) :
    ¬ ∃ v : C → G, ∀ k, S.support k v :=
  fun ⟨v, all⟩ => notAllMet contra v fun w _ => all w.1

theorem valueExchangeList {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (k : K) {vs us : List (C → G)}
    (perm : ∀ c, c ∈ S.claims → List.Perm (vs.map fun v => v c) (us.map fun v => v c)) :
    M.totalOf vs (S.value k) = M.totalOf us (S.value k) :=
  (M.totalOfSwap (fun (v : C → G) (c : C) => S.part k c (v c)) vs S.claims).trans
    ((M.totalOfCongr
        (a := fun c => M.totalOf vs fun v => S.part k c (v c))
        (b := fun c => M.totalOf us fun v => S.part k c (v c))
        fun c mem => (M.totalOfMap (fun v : C → G => v c) (S.part k c) vs).symm.trans
          ((M.totalOfPerm (a := S.part k c) (perm c mem)).trans
            (M.totalOfMap (fun v : C → G => v c) (S.part k c) us))).trans
      (M.totalOfSwap (fun (v : C → G) (c : C) => S.part k c (v c)) us S.claims).symm)

/-- Four-reading exchange law for separable values (`0` axioms). -/
theorem valueExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (k : K) {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c)) :
    M.add (S.value k v₁) (S.value k v₃) = M.add (S.value k v₂) (S.value k v₄) :=
  (congrArg (M.add (S.value k v₁)) (M.addZero (S.value k v₃))).symm.trans
    ((S.valueExchangeList k (vs := [v₁, v₃]) (us := [v₂, v₄]) fun c mem => match swap c mem with
      | .inl ⟨e₁, e₃⟩ =>
        Eq.subst (motive := fun z => List.Perm [v₁ c, v₃ c] [z, v₄ c]) e₁
          (Eq.subst (motive := fun y => List.Perm [v₁ c, v₃ c] [v₁ c, y]) e₃ (List.Perm.refl _))
      | .inr ⟨e₁, e₃⟩ =>
        Eq.subst (motive := fun y => List.Perm [v₁ c, v₃ c] [v₂ c, y]) e₁
          (Eq.subst (motive := fun z => List.Perm [v₁ c, v₃ c] [z, v₁ c]) e₃
            (List.Perm.swap (v₃ c) (v₁ c) []))).trans
      (congrArg (M.add (S.value k v₂)) (M.addZero (S.value k v₄))))

theorem supportExchangeList {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (cancel : M.Cancellative) (k : K)
    {vs us : List (C → G)} {u : C → G} (length : vs.length = us.length + 1)
    (perm : ∀ c, c ∈ S.claims → List.Perm (vs.map fun v => v c) ((u :: us).map fun v => v c))
    (vmet : ∀ v, v ∈ vs → S.support k v) (umet : ∀ v, v ∈ us → S.support k v) :
    S.support k u :=
  cancel (S.value k u) (S.target k) (M.totalOf us fun _ => S.target k)
    (calc M.add (S.value k u) (M.totalOf us fun _ => S.target k)
        = M.totalOf (u :: us) (S.value k) :=
          congrArg (M.add (S.value k u))
            (M.totalOfCongr (l := us) (a := fun _ => S.target k) (b := S.value k)
              fun v mem => (umet v mem).symm)
      _ = M.totalOf vs (S.value k) := (S.valueExchangeList k perm).symm
      _ = M.totalOf vs (fun _ => S.target k) :=
          M.totalOfCongr (l := vs) (a := S.value k) (b := fun _ => S.target k) vmet
      _ = M.add (S.target k) (M.totalOf us fun _ => S.target k) :=
          M.totalOfConstLength (l := vs) (l' := u :: us) length)

theorem supportExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (cancel : M.Cancellative) (k : K)
    {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c))
    (h₁ : S.support k v₁) (h₂ : S.support k v₂) (h₃ : S.support k v₃) : S.support k v₄ :=
  cancel (S.value k v₄) (S.target k) (S.value k v₂)
    (calc M.add (S.value k v₄) (S.value k v₂) = M.add (S.value k v₂) (S.value k v₄) :=
          M.addComm _ _
      _ = M.add (S.value k v₁) (S.value k v₃) := (S.valueExchange k swap).symm
      _ = M.add (S.target k) (S.target k) := congr (congrArg M.add h₁) h₃
      _ = M.add (S.target k) (S.value k v₂) := congrArg (M.add (S.target k)) h₂.symm)

theorem readValueInvertible {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (ann : S.Annihilates ws)
    {w : K × AdditiveHom M N} (mem : w ∈ ws) (v : C → G) :
    N.Invertible (w.2.map (S.value w.1 v)) :=
  Eq.subst (motive := N.Invertible) (w.2.totalOf (fun c => S.part w.1 c (v c)) S.claims).symm
    (N.invertibleTotalOf fun c cmem =>
      N.invertibleOfMem
        (a := fun w' : K × AdditiveHom M N => w'.2.map (S.part w'.1 c (v c))) mem
        (ann c cmem (v c)))

theorem readSupportExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (ann : S.Annihilates ws)
    {w : K × AdditiveHom M N} (mem : w ∈ ws) {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c))
    (h₁ : S.support w.1 v₁) (h₂ : S.support w.1 v₂) (h₃ : S.support w.1 v₃) :
    w.2.map (S.value w.1 v₄) = w.2.map (S.target w.1) :=
  N.cancelOfInvertible
    (Eq.subst (motive := N.Invertible) (congrArg w.2.map h₂) (readValueInvertible ann mem v₂))
    (calc N.add (w.2.map (S.target w.1)) (w.2.map (S.value w.1 v₄))
        = w.2.map (M.add (S.target w.1) (S.value w.1 v₄)) := (w.2.mapAdd _ _).symm
      _ = w.2.map (M.add (S.value w.1 v₂) (S.value w.1 v₄)) :=
          congrArg (fun a => w.2.map (M.add a (S.value w.1 v₄))) h₂.symm
      _ = w.2.map (M.add (S.value w.1 v₁) (S.value w.1 v₃)) :=
          congrArg w.2.map (S.valueExchange w.1 swap).symm
      _ = w.2.map (M.add (S.target w.1) (S.target w.1)) :=
          congrArg w.2.map (congr (congrArg M.add h₁) h₃)
      _ = N.add (w.2.map (S.target w.1)) (w.2.map (S.target w.1)) := w.2.mapAdd _ _)

/-- Exchange-closure obstruction: any reading allowed directly or reached via one exchange at every
witness entry defeats every separable `LinearSystem` contradiction (`0` axioms). -/
theorem notContradictsOfExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (v : C → G)
    (reach : ∀ w, w ∈ ws → S.support w.1 v ∨ ∃ v₁ v₂ v₃ : C → G,
      (∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v c) ∨ (v₁ c = v c ∧ v₃ c = v₂ c)) ∧
        S.support w.1 v₁ ∧ S.support w.1 v₂ ∧ S.support w.1 v₃) :
    ¬ S.Contradicts ws :=
  fun ⟨ann, nz⟩ => nz
    ((N.totalOfCongr (l := ws)
        (a := fun (w : K × AdditiveHom M N) => w.2.map (S.target w.1))
        (b := fun (w : K × AdditiveHom M N) => w.2.map (S.value w.1 v))
        fun (w : K × AdditiveHom M N) mem => match reach w mem with
        | .inl met => congrArg w.2.map met.symm
        | .inr ⟨_, _, _, swap, h₁, h₂, h₃⟩ => (readSupportExchange ann mem swap h₁ h₂ h₃).symm).trans
      (witnessValue ann v))

end LinearSystem

/-- Shared reserve pool parameterizing concurrent vs. staggered serial draw schedules. -/
structure ReservePool where
  storage : Nat
  floor : Nat
  supply : Nat
  draw : Nat
  deriving BEq, DecidableEq

/-- Single-tick reserve update with replenishment `supply` and total draw `d`. -/
def ReservePool.step (supply d res : Nat) : Nat :=
  (res + supply) - d

/-- Concurrent step where two agents draw `d₁` and `d₂` against one `supply` tick. -/
def ReservePool.concurrentStep (pool : ReservePool) (d₁ d₂ : Nat) : Nat :=
  ReservePool.step pool.supply (d₁ + d₂) pool.storage

/-- Staggered two-step serial execution: agent 1 draws `d₁` (with `supply`), then agent 2 draws
`d₂` (with `supply`). -/
def ReservePool.serialStep (pool : ReservePool) (d₁ d₂ : Nat) : Nat :=
  ReservePool.step pool.supply d₂ (ReservePool.step pool.supply d₁ pool.storage)

/-- Multi-step serialized reserve trajectory under a per-tick draw schedule `sched`. -/
def ReservePool.serialTrace (pool : ReservePool) (sched : Nat → Nat) : Nat → Nat
  | 0 => pool.storage
  | t + 1 => ReservePool.step pool.supply (sched t) (pool.serialTrace sched t)

theorem ReservePool.singleStepPreservesFloor {pool : ReservePool} {d : Nat}
    (hSingle : pool.floor + d ≤ pool.storage + pool.supply) :
    pool.floor ≤ ReservePool.step pool.supply d pool.storage :=
  leSubOfAddLe (Nat.add_comm d pool.floor ▸ hSingle)

/-- **Concurrent Drain Breach (`0` axioms):**
when each agent is individually within single-agent headroom (`floor + dᵢ ≤ storage + supply`) yet
combined concurrent demand exceeds headroom (`storage + supply < floor + (d₁ + d₂)` with
`0 < floor`), both agents stay `≥ floor` alone whereas concurrent execution breaches `floor`. -/
theorem concurrentDrainBreachesFloor (pool : ReservePool) (d₁ d₂ : Nat)
    (hFloorPos : 0 < pool.floor)
    (hSingle₁ : pool.floor + d₁ ≤ pool.storage + pool.supply)
    (hSingle₂ : pool.floor + d₂ ≤ pool.storage + pool.supply)
    (hConcExceeds : pool.storage + pool.supply < pool.floor + (d₁ + d₂)) :
    pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage ∧
    pool.floor ≤ ReservePool.step pool.supply d₂ pool.storage ∧
    pool.concurrentStep d₁ d₂ < pool.floor :=
  ⟨ReservePool.singleStepPreservesFloor hSingle₁,
   ReservePool.singleStepPreservesFloor hSingle₂,
   Nat.lt_of_not_le fun hGe =>
     Nat.not_le_of_lt hConcExceeds ((positiveFloor hFloorPos).mp hGe)⟩

/-- **Serial Schedule Preservation (`0` axioms):**
staggering the two draws across consecutive ticks with replenishment `supply` per tick preserves
`floor` at both intermediate and final states whenever `floor + (d₁ + d₂) ≤ storage + 2 * supply`. -/
theorem serialSchedulePreservesFloor (pool : ReservePool) (d₁ d₂ : Nat)
    (hSingle₁ : pool.floor + d₁ ≤ pool.storage + pool.supply)
    (hSerialRoom : pool.floor + (d₁ + d₂) ≤ pool.storage + (pool.supply + pool.supply)) :
    pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage ∧
    pool.floor ≤ pool.serialStep d₁ d₂ := by
  have hStep1 : pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage :=
    ReservePool.singleStepPreservesFloor hSingle₁
  refine ⟨hStep1, ?_⟩
  unfold ReservePool.serialStep ReservePool.step
  have hD1Le : d₁ ≤ pool.storage + pool.supply :=
    Nat.le_trans (Nat.le_add_left d₁ pool.floor) hSingle₁
  have hS1Add : (pool.storage + pool.supply - d₁) + d₁ = pool.storage + pool.supply :=
    subAddCancel hD1Le
  have hMid : (pool.floor + d₂) + d₁ ≤ ((pool.storage + pool.supply - d₁) + pool.supply) + d₁ := by
    calc (pool.floor + d₂) + d₁
        = pool.floor + (d₂ + d₁) := Nat.add_assoc pool.floor d₂ d₁
      _ = pool.floor + (d₁ + d₂) := congrArg (pool.floor + ·) (Nat.add_comm d₂ d₁)
      _ ≤ pool.storage + (pool.supply + pool.supply) := hSerialRoom
      _ = (pool.storage + pool.supply) + pool.supply := (Nat.add_assoc _ _ _).symm
      _ = ((pool.storage + pool.supply - d₁) + d₁) + pool.supply :=
          congrArg (· + pool.supply) hS1Add.symm
      _ = ((pool.storage + pool.supply - d₁) + pool.supply) + d₁ :=
          Nat.add_right_comm _ d₁ pool.supply
  exact leSubOfAddLe (Nat.add_comm d₂ pool.floor ▸ leOfAddLeAddRight d₁ hMid)

theorem serialTracePreservesFloor (pool : ReservePool) (sched : Nat → Nat)
    (hInit : pool.floor ≤ pool.storage)
    (hReplenished : ∀ t, sched t ≤ pool.supply) :
    ∀ t : Nat, pool.floor ≤ pool.serialTrace sched t
  | 0 => hInit
  | t + 1 =>
    have ih := serialTracePreservesFloor pool sched hInit hReplenished t
    have hBound : pool.floor + sched t ≤ pool.serialTrace sched t + pool.supply :=
      Nat.add_le_add ih (hReplenished t)
    leSubOfAddLe (Nat.add_comm (sched t) pool.floor ▸ hBound)

end Dao.Core.Dissipation.ReservePool
