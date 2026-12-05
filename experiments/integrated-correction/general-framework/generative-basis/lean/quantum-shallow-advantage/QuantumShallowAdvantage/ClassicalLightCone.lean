import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import ProjectionAudit.Core

/-!
# BGK1 Module 1: Classical Light-Cone Isolation & Mermin–GHZ Nonlocal Bound (`ClassicalLightCone`)

Strictly `0`-axiom (`[]`), `Init` + `Becoming.Kernel.{Modal,FiniteCounting}` + `ProjectionAudit.Core`
formalization of the classical lower-bound engine for Bravyi–Gosset–König (Science 2018):

1. **Three-Player Mermin–GHZ Game (`ghz_local_strategy_win_count_le_three`, `ghz_pauli_framed_local_bound`):**
   Every deterministic local strategy `(f₁, f₂, f₃)` wins at most `3` of the `4` promise inputs
   `x₁ ⊕ x₂ ⊕ x₃ = false`, and the Pauli-corrected BGK winning equation reduces identically to
   a local strategy whenever `y_ℓ, s_ℓ, t_ℓ` depend only on `x_ℓ` and `(m₀, m₂, m₃)` are constant.
2. **Concrete Layered Classical Circuits (`ClassicalCircuit`, `lightCone_length_le`, `eval_eq_of_agree_on_lightCone`):**
   Models arbitrary depth-`d` Boolean circuits of fan-in `K` and **unbounded fan-out**. Every output
   wire depends on at most `K ^ d` input wires, joined directly to `Becoming.Kernel.Modal.Closed` and
   `ProjectionAudit.Core.VerbalInvariant`.
3. **2D Grid Geometry, Disjoint 3-Path Routing, & `BGKRelation` (`routeGridSpec_paths_disjoint`):**
   Constructs three pairwise-disjoint vertical/horizontal grid paths from `{p₁, p₂, p₃}` to a hub
   `h = (hubRow, qMid.2)` entering on three distinct ports, proved disjoint and contained in
   `col(p_ℓ.2) ∪ {hubRow}`.
4. **Exact Double-Counting Light-Cone Isolation & Impossibility (`bgk_classical_win_count_le`, `bgk_deterministic_nc0_impossibility`):**
   Over all `L * L * (L - 1) * (L - 1) * (L - 2) * (L - 2) * (L - 3)` valid grid specifications,
   at most `27 * K ^ d * L ^ 6` fail light-cone isolation; every isolated specification wins at
   most `3` of `4` promise triples.

Zero `sorry`, zero `admit`, zero `axiom`, zero `Mathlib`, zero `UniversalKernel`, zero `MARKET_WORDS`,
and strictly `[]` (empty) axiom footprint across all authored and compiler-generated constants.
-/

namespace QuantumShallowAdvantage

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting

/-! ## Section 0: Pure-`Init` Zero-Axiom List, Nat, & Boolean Helpers -/

theorem natBeqRefl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | k + 1 => natBeqRefl k

theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]
    rw [Nat.add_assoc (a * k) (b * k) (a + b),
        Nat.add_comm (b * k) (a + b),
        Nat.add_assoc a b (b * k),
        Nat.add_comm b (b * k),
        ← Nat.add_assoc (a * k) a (b * k + b)]

theorem natMulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem natMulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← natMulAssoc, Nat.mul_comm a b, natMulAssoc]

theorem natSuccSubSucc : ∀ m k : Nat, (m + 1) - (k + 1) = m - k
  | _, 0 => rfl
  | m, k + 1 => by
    rw [Nat.sub_succ (m + 1) (k + 1), natSuccSubSucc m k, Nat.sub_succ m k]

theorem natEqSubOfAddEq {a b c : Nat} (h : a + b = c) : a = c - b := by
  subst h
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, natSuccSubSucc (a + k) k]
    exact ih

theorem boolAnd_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h Bool.noConfusion

theorem boolAnd_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h Bool.noConfusion

theorem mk_pair_eq {α β : Type} {a a' : α} {b b' : β} (ha : a = a') (hb : b = b') :
    (a, b) = (a', b') :=
  ha ▸ hb ▸ rfl

theorem mk_cons_eq {α : Type} {a a' : α} {xs xs' : List α} (ha : a = a') (hxs : xs = xs') :
    a :: xs = a' :: xs' :=
  ha ▸ hxs ▸ rfl

theorem listLengthAppend {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [listLengthAppend xs ys, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

theorem listLengthMap {α β : Type} (f : α → β) : ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (listLengthMap f xs)

/-- Structurally recursive Boolean filter (`0` axioms, definitional step equations). -/
def listFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: rest => match p x with | false => listFilter p rest | true => x :: listFilter p rest

theorem listMemAppendL {α : Type} {a : α} : ∀ {xs ys : List α}, a ∈ xs → a ∈ xs ++ ys
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (listMemAppendL h)

theorem listMemAppendR {α : Type} {a : α} : ∀ (xs : List α) {ys : List α}, a ∈ ys → a ∈ xs ++ ys
  | [], _, h => h
  | _ :: xs, _, h => .tail _ (listMemAppendR xs h)

theorem listMemAppendElim {α : Type} {a : α} : ∀ {xs ys : List α}, a ∈ xs ++ ys → a ∈ xs ∨ a ∈ ys
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: _, ys, .tail _ h =>
    match listMemAppendElim (ys := ys) h with
    | Or.inl hx => Or.inl (.tail _ hx)
    | Or.inr hy => Or.inr hy

theorem listMemMapIntro {α β : Type} (f : α → β) {a : α} :
    ∀ {xs : List α}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, ha => by
    cases ha with
    | head _ => exact .head _
    | tail _ h => exact .tail _ (listMemMapIntro f h)

theorem listMemMapElim {α β : Type} (f : α → β) {b : β} :
    ∀ {xs : List α}, b ∈ xs.map f → ∃ a, a ∈ xs ∧ f a = b
  | _ :: _, .head _ => ⟨_, .head _, rfl⟩
  | _ :: _, .tail _ h =>
    let ⟨a, ha, hEq⟩ := listMemMapElim f h
    ⟨a, .tail _ ha, hEq⟩

theorem listMemFilterIntro {α : Type} {p : α → Bool} {a : α} :
    ∀ {xs : List α}, a ∈ xs → p a = true → a ∈ listFilter p xs
  | x :: _, ha, hp => by
    cases ha with
    | head _ =>
      change a ∈ match p a with | false => listFilter p _ | true => a :: listFilter p _
      rw [hp]
      exact .head _
    | tail _ h =>
      change a ∈ match p x with | false => listFilter p _ | true => x :: listFilter p _
      cases p x
      · exact listMemFilterIntro h hp
      · exact .tail _ (listMemFilterIntro h hp)

theorem listMemFilterElim {α : Type} {p : α → Bool} {a : α} :
    ∀ {xs : List α}, a ∈ listFilter p xs → a ∈ xs ∧ p a = true
  | x :: rest, h => by
    change a ∈ match p x with | false => listFilter p rest | true => x :: listFilter p rest at h
    cases hpx : p x
    · rw [hpx] at h
      have ih := listMemFilterElim h
      exact ⟨.tail _ ih.1, ih.2⟩
    · rw [hpx] at h
      cases h with
      | head _ => exact ⟨.head _, hpx⟩
      | tail _ h' =>
        have ih := listMemFilterElim h'
        exact ⟨.tail _ ih.1, ih.2⟩

theorem listMemFlatMapIntro {α β : Type} {f : α → List β} {a : α} {b : β} :
    ∀ {xs : List α}, a ∈ xs → b ∈ f a → b ∈ xs.flatMap f
  | _ :: _, ha, hb => by
    cases ha with
    | head _ => exact listMemAppendL hb
    | tail _ h => exact listMemAppendR (f _) (listMemFlatMapIntro h hb)

theorem listMemFlatMapElim {α β : Type} {f : α → List β} {b : β} :
    ∀ {xs : List α}, b ∈ xs.flatMap f → ∃ a, a ∈ xs ∧ b ∈ f a
  | x :: rest, hb =>
    match listMemAppendElim hb with
    | Or.inl hfx => ⟨x, .head _, hfx⟩
    | Or.inr hrest =>
      let ⟨a, ha, hfa⟩ := listMemFlatMapElim (xs := rest) hrest
      ⟨a, .tail _ ha, hfa⟩

theorem listAnyTrueIntro {α : Type} {p : α → Bool} {a : α} :
    ∀ {xs : List α}, a ∈ xs → p a = true → xs.any p = true
  | x :: _, ha, hp => by
    cases ha with
    | head _ =>
      change (p a || _) = true
      rw [hp]
      rfl
    | tail _ h =>
      change (p x || _) = true
      rw [listAnyTrueIntro h hp]
      cases p x <;> rfl

theorem listAnyTrueElim {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.any p = true → ∃ a, a ∈ xs ∧ p a = true
  | x :: rest, h => by
    change (p x || rest.any p) = true at h
    cases hpx : p x
    · rw [hpx] at h
      have ⟨a, ha, hpa⟩ := listAnyTrueElim (xs := rest) h
      exact ⟨a, .tail _ ha, hpa⟩
    · exact ⟨x, .head _, hpx⟩

theorem listAllTrueIntro {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, (∀ a, a ∈ xs → p a = true) → xs.all p = true
  | [], _ => rfl
  | x :: rest, hAll => by
    change (p x && rest.all p) = true
    rw [hAll x (.head _), listAllTrueIntro (fun a ha => hAll a (.tail _ ha))]
    rfl

theorem listAllTrueElim {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = true → ∀ a, a ∈ xs → p a = true
  | x :: _, h, a, ha => by
    change (p x && _) = true at h
    cases ha with
    | head _ => exact boolAnd_left h
    | tail _ ha' => exact listAllTrueElim (boolAnd_right h) a ha'

theorem listMapCongr {α β : Type} {f g : α → β} :
    ∀ (xs : List α), (∀ a, a ∈ xs → f a = g a) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: rest, h =>
    mk_cons_eq (h x (.head _)) (listMapCongr rest (fun a ha => h a (.tail _ ha)))

theorem listFilterCongr {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ a, a ∈ xs → p a = q a) → listFilter p xs = listFilter q xs
  | [], _ => rfl
  | x :: rest, h => by
    change (match p x with | false => listFilter p rest | true => x :: listFilter p rest) =
      (match q x with | false => listFilter q rest | true => x :: listFilter q rest)
    rw [h x (.head _)]
    have ih := listFilterCongr rest (fun a ha => h a (.tail _ ha))
    cases q x
    · exact ih
    · exact congrArg (x :: ·) ih

/-- Canonical zero-axiom finite index list `0 .. n-1`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem finList_length : ∀ (n : Nat), (finList n).length = n
  | 0 => rfl
  | n + 1 => by
    change ((finList n).map Fin.succ).length + 1 = n + 1
    rw [listLengthMap, finList_length n]

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | n + 1, ⟨0, _⟩ => .head _
  | n + 1, ⟨k + 1, hk⟩ => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    exact .tail _ (listMemMapIntro Fin.succ (mem_finList ⟨k, hk'⟩))

theorem flatMap_length_le {α β : Type} (f : α → List β) (B : Nat)
    (hBound : ∀ a, (f a).length ≤ B) :
    ∀ (xs : List α), (xs.flatMap f).length ≤ xs.length * B
  | [] => Nat.zero_le _
  | a :: rest => by
    change (f a ++ rest.flatMap f).length ≤ (rest.length + 1) * B
    rw [listLengthAppend, natAddMul, Nat.one_mul, Nat.add_comm (rest.length * B) B]
    exact Nat.add_le_add (hBound a) (flatMap_length_le f B hBound rest)

theorem flatMap_length_const_on {α β : Type} (f : α → List β) (B : Nat) :
    ∀ (xs : List α), (∀ a, a ∈ xs → (f a).length = B) → (xs.flatMap f).length = xs.length * B
  | [], _ => (Nat.zero_mul B).symm
  | a :: rest, hLen => by
    change (f a ++ rest.flatMap f).length = (rest.length + 1) * B
    rw [listLengthAppend, hLen a (.head _),
      flatMap_length_const_on f B rest (fun x hx => hLen x (.tail _ hx)),
      natAddMul, Nat.one_mul, Nat.add_comm (rest.length * B) B]

theorem flatMap_length_le_on {α β : Type} (f : α → List β) (B : Nat) :
    ∀ (xs : List α), (∀ a, a ∈ xs → (f a).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B
  | [], _ => Nat.zero_le _
  | a :: rest, hBound => by
    change (f a ++ rest.flatMap f).length ≤ (rest.length + 1) * B
    rw [listLengthAppend, natAddMul, Nat.one_mul, Nat.add_comm (rest.length * B) B]
    exact Nat.add_le_add (hBound a (.head _))
      (flatMap_length_le_on f B rest (fun x hx => hBound x (.tail _ hx)))

theorem distinct_append_of_disjoint {α : Type} :
    ∀ {xs ys : List α}, Distinct xs → Distinct ys →
      (∀ x, x ∈ xs → x ∈ ys → False) → Distinct (xs ++ ys)
  | [], _, _, hY, _ => hY
  | x :: _, ys, ⟨hNotMem, hRest⟩, hY, hDisj => by
    refine ⟨fun hMem => ?_, distinct_append_of_disjoint hRest hY (fun z hz => hDisj z (.tail _ hz))⟩
    cases listMemAppendElim hMem with
    | inl h1 => exact hNotMem h1
    | inr h2 => exact hDisj x (.head _) h2

theorem distinct_map_of_inj {α β : Type} (f : α → β)
    (hInj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {xs : List α}, Distinct xs → Distinct (xs.map f)
  | [], _ => trivial
  | _ :: _, ⟨hNotMem, hRest⟩ => by
    refine ⟨fun hMem => ?_, distinct_map_of_inj f hInj hRest⟩
    obtain ⟨a', ha', hEq⟩ := listMemMapElim f hMem
    exact hNotMem ((hInj a' _ hEq) ▸ ha')

theorem distinct_of_map_distinct {α β : Type} (f : α → β) :
    ∀ {xs : List α}, Distinct (xs.map f) → Distinct xs
  | [], _ => trivial
  | _ :: _, ⟨hNotMem, hRest⟩ =>
    ⟨fun ha => hNotMem (listMemMapIntro f ha),
     distinct_of_map_distinct f hRest⟩

theorem distinct_flatMap_of_inj {α β : Type} (f : α → List β)
    (hInner : ∀ a, Distinct (f a))
    (hSep : ∀ a₁ a₂ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) :
    ∀ {xs : List α}, Distinct xs → Distinct (xs.flatMap f)
  | [], _ => trivial
  | _ :: _, ⟨hNotMem, hRest⟩ =>
    distinct_append_of_disjoint (hInner _) (distinct_flatMap_of_inj f hInner hSep hRest)
      (fun b hb1 hb2 =>
        let ⟨a', ha', hb2'⟩ := listMemFlatMapElim hb2
        hNotMem ((hSep a' _ b hb2' hb1) ▸ ha'))

theorem distinct_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, Distinct xs → Distinct (listFilter p xs)
  | [], _ => trivial
  | a :: rest, ⟨hNotMem, hRest⟩ => by
    change Distinct (match p a with | false => listFilter p rest | true => a :: listFilter p rest)
    cases p a
    · exact distinct_filter p hRest
    · exact ⟨fun hMem => hNotMem (listMemFilterElim hMem).1, distinct_filter p hRest⟩

theorem distinct_finList : ∀ (n : Nat), Distinct (finList n) := by
  intro n
  induction n with
  | zero => trivial
  | succ m ih =>
    change Distinct (⟨0, Nat.zero_lt_succ m⟩ :: (finList m).map Fin.succ)
    refine ⟨fun hMem => ?_, distinct_map_of_inj Fin.succ (fun a b h => Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val h))) ih⟩
    obtain ⟨_, _, hk⟩ := listMemMapElim Fin.succ hMem
    exact Nat.noConfusion (congrArg Fin.val hk)

theorem filter_length_le {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (listFilter p xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    change (match p a with | false => listFilter p rest | true => a :: listFilter p rest).length ≤ rest.length + 1
    cases p a
    · exact Nat.le_trans (filter_length_le p rest) (Nat.le_succ _)
    · exact Nat.succ_le_succ (filter_length_le p rest)

theorem filter_or_length_le {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (listFilter (fun x => p x || q x) xs).length ≤
      (listFilter p xs).length + (listFilter q xs).length
  | [] => Nat.le_refl 0
  | a :: rest => by
    have ih := filter_or_length_le p q rest
    change (match p a || q a with | false => listFilter (fun x => p x || q x) rest | true => a :: listFilter (fun x => p x || q x) rest).length ≤
      (match p a with | false => listFilter p rest | true => a :: listFilter p rest).length +
      (match q a with | false => listFilter q rest | true => a :: listFilter q rest).length
    cases hpa : p a <;> cases hqa : q a
    · exact ih
    · change (listFilter (fun x => p x || q x) rest).length + 1 ≤
        (listFilter p rest).length + ((listFilter q rest).length + 1)
      rw [← Nat.add_assoc]
      exact Nat.succ_le_succ ih
    · change (listFilter (fun x => p x || q x) rest).length + 1 ≤
        ((listFilter p rest).length + 1) + (listFilter q rest).length
      rw [Nat.add_assoc, Nat.add_comm 1 (listFilter q rest).length, ← Nat.add_assoc]
      exact Nat.succ_le_succ ih
    · change (listFilter (fun x => p x || q x) rest).length + 1 ≤
        ((listFilter p rest).length + 1) + ((listFilter q rest).length + 1)
      have hStep := Nat.succ_le_succ ih
      have hGrow : (listFilter p rest).length + (listFilter q rest).length + 1 ≤
          ((listFilter p rest).length + 1) + ((listFilter q rest).length + 1) := by
        rw [Nat.add_assoc ((listFilter p rest).length) 1 ((listFilter q rest).length + 1),
            Nat.add_comm 1 ((listFilter q rest).length + 1),
            ← Nat.add_assoc ((listFilter p rest).length) ((listFilter q rest).length + 1) 1,
            ← Nat.add_assoc ((listFilter p rest).length) ((listFilter q rest).length) 1]
        exact Nat.le_succ _
      exact Nat.le_trans hStep hGrow

theorem filter_ne_single_length {α : Type} (eqb : α → α → Bool)
    (hEq : ∀ a b, eqb a b = true ↔ a = b) (target : α) :
    ∀ {xs : List α}, Distinct xs → target ∈ xs →
      (listFilter (fun x => !eqb x target) xs).length + 1 = xs.length
  | [], _, hMem => nomatch hMem
  | a :: rest, ⟨hNotMem, hRest⟩, hMem => by
    change (match !eqb a target with | false => listFilter (fun x => !eqb x target) rest | true => a :: listFilter (fun x => !eqb x target) rest).length + 1 = rest.length + 1
    cases hb : eqb a target
    · have hne : a ≠ target := fun heq => Bool.noConfusion (hb.symm.trans ((hEq a target).mpr heq))
      have hInRest : target ∈ rest := match hMem with
        | .head _ => absurd rfl hne
        | .tail _ hm => hm
      have ih := filter_ne_single_length eqb hEq target hRest hInRest
      exact congrArg (· + 1) ih
    · have haEq : a = target := (hEq a target).mp hb
      have hNotInRest : target ∉ rest := haEq ▸ hNotMem
      have hKeepAll : listFilter (fun x => !eqb x target) rest = rest := by
        clear hMem hNotMem hRest haEq hb
        induction rest with
        | nil => rfl
        | cons y ys ihy =>
          have hyNe : y ≠ target := fun heq => hNotInRest (heq ▸ .head _)
          have hyb : eqb y target = false :=
            match hyb0 : eqb y target with
            | true => absurd ((hEq y target).mp hyb0) hyNe
            | false => rfl
          change (match !eqb y target with | false => listFilter (fun x => !eqb x target) ys | true => y :: listFilter (fun x => !eqb x target) ys) = y :: ys
          rw [hyb]
          exact congrArg (y :: ·) (ihy (fun hm => hNotInRest (.tail _ hm)))
      change (listFilter (fun x => !eqb x target) rest).length + 1 = rest.length + 1
      rw [hKeepAll]

theorem filter_and_eq {α : Type} (p q : α → Bool) (xs : List α) :
    listFilter (fun x => p x && q x) xs = listFilter q (listFilter p xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (match p a && q a with | false => listFilter (fun x => p x && q x) rest | true => a :: listFilter (fun x => p x && q x) rest) =
      listFilter q (match p a with | false => listFilter p rest | true => a :: listFilter p rest)
    cases hpa : p a <;> cases hqa : q a
    · exact ih
    · exact ih
    · change listFilter (fun x => p x && q x) rest = match q a with | false => listFilter q (listFilter p rest) | true => a :: listFilter q (listFilter p rest)
      rw [hqa]
      exact ih
    · change a :: listFilter (fun x => p x && q x) rest = match q a with | false => listFilter q (listFilter p rest) | true => a :: listFilter q (listFilter p rest)
      rw [hqa]
      exact congrArg (a :: ·) ih

theorem filter_true_eq {α : Type} : ∀ (xs : List α), listFilter (fun _ => true) xs = xs
  | [] => rfl
  | y :: ys => congrArg (y :: ·) (filter_true_eq ys)

theorem filter_remove_banned_list_length {α : Type} (eqb : α → α → Bool)
    (hEq : ∀ a b, eqb a b = true ↔ a = b) :
    ∀ (banned xs : List α), Distinct xs → Distinct banned →
      (∀ b, b ∈ banned → b ∈ xs) →
      (listFilter (fun x => banned.all (fun b => !eqb x b)) xs).length + banned.length = xs.length
  | [], xs, _, _, _ => by
    change (listFilter (fun _ => true) xs).length + 0 = xs.length
    rw [filter_true_eq, Nat.add_zero]
  | b :: restB, xs, hXDist, ⟨hBNot, hBDist⟩, hSub => by
    have hSubRest : ∀ b', b' ∈ restB → b' ∈ xs := fun b' hb' => hSub b' (.tail _ hb')
    have ih := filter_remove_banned_list_length eqb hEq restB xs hXDist hBDist hSubRest
    have hEqFilt : listFilter (fun x => (b :: restB).all (fun z => !eqb x z)) xs =
        listFilter (fun x => (restB.all (fun z => !eqb x z)) && (!eqb x b)) xs :=
      listFilterCongr xs (fun x _ => Bool.and_comm (!eqb x b) (restB.all (fun z => !eqb x z)))
    rw [hEqFilt, filter_and_eq]
    have hbInFilt : b ∈ listFilter (fun x => restB.all (fun z => !eqb x z)) xs := by
      refine listMemFilterIntro (hSub b (.head _)) ?_
      refine listAllTrueIntro ?_
      intro z hz
      have hne : b ≠ z := fun heq => hBNot (heq ▸ hz)
      cases hbz : eqb b z
      · rfl
      · exact absurd ((hEq b z).mp hbz) hne
    have hOne := filter_ne_single_length eqb hEq b (distinct_filter _ hXDist) hbInFilt
    have hLenB : (b :: restB).length = 1 + restB.length := Nat.add_comm restB.length 1
    rw [hLenB, ← Nat.add_assoc, hOne]
    exact ih

/-! ## Section 1: Three-Player Mermin–GHZ Nonlocal Game -/

/-- Promise predicate for the 3-player Mermin–GHZ game: `x₁ ⊕ x₂ ⊕ x₃ = false`. -/
def GHZPromise (x₁ x₂ x₃ : Bool) : Prop :=
  Bool.xor (Bool.xor x₁ x₂) x₃ = false

/-- Target parity for the 3-player Mermin–GHZ game: `x₁ ∨ x₂ ∨ x₃`. -/
def ghzTarget (x₁ x₂ x₃ : Bool) : Bool :=
  x₁ || x₂ || x₃

/-- Exhaustive list of the 4 promise input triples `(x₁, x₂, x₃)` with `x₁ ⊕ x₂ ⊕ x₃ = false`. -/
def ghzPromiseTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, true, true), (true, false, true), (true, true, false)]

theorem ghzPromiseTriples_length : ghzPromiseTriples.length = 4 := rfl

theorem ghzPromiseTriples_sound (t : Bool × Bool × Bool) (mem : t ∈ ghzPromiseTriples) :
    GHZPromise t.1 t.2.1 t.2.2 := by
  cases mem with
  | head _ => rfl
  | tail _ h1 =>
    cases h1 with
    | head _ => rfl
    | tail _ h2 =>
      cases h2 with
      | head _ => rfl
      | tail _ h3 =>
        cases h3 with
        | head _ => rfl
        | tail _ h4 => nomatch h4

/-- Exact Boolean winning predicate for the Mermin–GHZ game. -/
def ghzWins (x₁ x₂ x₃ y₁ y₂ y₃ : Bool) : Bool :=
  decide (Bool.xor (Bool.xor y₁ y₂) y₃ = ghzTarget x₁ x₂ x₃)

/-- Boolean table checking whether 6 local output bits win all 4 GHZ promise triples. -/
def ghzAllFourBits (b₁₀ b₁₁ b₂₀ b₂₁ b₃₀ b₃₁ : Bool) : Bool :=
  ghzWins false false false b₁₀ b₂₀ b₃₀ &&
  ghzWins false true true b₁₀ b₂₁ b₃₁ &&
  ghzWins true false true b₁₁ b₂₀ b₃₁ &&
  ghzWins true true false b₁₁ b₂₁ b₃₀

theorem ghzAllFourBits_eq_false (b₁₀ b₁₁ b₂₀ b₂₁ b₃₀ b₃₁ : Bool) :
    ghzAllFourBits b₁₀ b₁₁ b₂₀ b₂₁ b₃₀ b₃₁ = false := by
  cases b₁₀ <;> cases b₁₁ <;> cases b₂₀ <;> cases b₂₁ <;> cases b₃₀ <;> cases b₃₁ <;> rfl

theorem listFilter_false {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : p x = false) : listFilter p (x :: xs) = listFilter p xs := by
  change (match p x with | false => listFilter p xs | true => x :: listFilter p xs) = listFilter p xs
  rw [h]

theorem listFilter_true {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : p x = true) : listFilter p (x :: xs) = x :: listFilter p xs := by
  change (match p x with | false => listFilter p xs | true => x :: listFilter p xs) = x :: listFilter p xs
  rw [h]

theorem filter4_len {α : Type} (p : α → Bool) (a b c d : α)
    (hAllFalse : (p a && p b && p c && p d) = false) :
    (listFilter p [a, b, c, d]).length ≤ 3 := by
  cases ha : p a <;> cases hb : p b <;> cases hc : p c <;> cases hd : p d
  · rw [listFilter_false ha, listFilter_false hb, listFilter_false hc, listFilter_false hd]
    exact Nat.zero_le 3
  · rw [listFilter_false ha, listFilter_false hb, listFilter_false hc, listFilter_true hd]
    exact Nat.le_succ_of_le (Nat.le_succ 1)
  · rw [listFilter_false ha, listFilter_false hb, listFilter_true hc, listFilter_false hd]
    exact Nat.le_succ_of_le (Nat.le_succ 1)
  · rw [listFilter_false ha, listFilter_false hb, listFilter_true hc, listFilter_true hd]
    exact Nat.le_succ 2
  · rw [listFilter_false ha, listFilter_true hb, listFilter_false hc, listFilter_false hd]
    exact Nat.le_succ_of_le (Nat.le_succ 1)
  · rw [listFilter_false ha, listFilter_true hb, listFilter_false hc, listFilter_true hd]
    exact Nat.le_succ 2
  · rw [listFilter_false ha, listFilter_true hb, listFilter_true hc, listFilter_false hd]
    exact Nat.le_succ 2
  · rw [listFilter_false ha, listFilter_true hb, listFilter_true hc, listFilter_true hd]
    exact Nat.le_refl 3
  · rw [listFilter_true ha, listFilter_false hb, listFilter_false hc, listFilter_false hd]
    exact Nat.le_succ_of_le (Nat.le_succ 1)
  · rw [listFilter_true ha, listFilter_false hb, listFilter_false hc, listFilter_true hd]
    exact Nat.le_succ 2
  · rw [listFilter_true ha, listFilter_false hb, listFilter_true hc, listFilter_false hd]
    exact Nat.le_succ 2
  · rw [listFilter_true ha, listFilter_false hb, listFilter_true hc, listFilter_true hd]
    exact Nat.le_refl 3
  · rw [listFilter_true ha, listFilter_true hb, listFilter_false hc, listFilter_false hd]
    exact Nat.le_succ 2
  · rw [listFilter_true ha, listFilter_true hb, listFilter_false hc, listFilter_true hd]
    exact Nat.le_refl 3
  · rw [listFilter_true ha, listFilter_true hb, listFilter_true hc, listFilter_false hd]
    exact Nat.le_refl 3
  · rw [ha, hb, hc, hd] at hAllFalse
    exact absurd hAllFalse Bool.noConfusion

/-- Every deterministic local strategy `(f₁, f₂, f₃)` wins at most `3` of the `4` promise triples. -/
theorem ghz_local_strategy_win_count_le_three (f₁ f₂ f₃ : Bool → Bool) :
    (listFilter (fun t => ghzWins t.1 t.2.1 t.2.2 (f₁ t.1) (f₂ t.2.1) (f₃ t.2.2))
      ghzPromiseTriples).length ≤ 3 := by
  change (listFilter (fun t => ghzWins t.1 t.2.1 t.2.2 (f₁ t.1) (f₂ t.2.1) (f₃ t.2.2))
    [(false, false, false), (false, true, true), (true, false, true), (true, true, false)]).length ≤ 3
  exact @filter4_len (Bool × Bool × Bool)
    (fun t => ghzWins t.1 t.2.1 t.2.2 (f₁ t.1) (f₂ t.2.1) (f₃ t.2.2))
    (false, false, false) (false, true, true) (true, false, true) (true, true, false)
    (ghzAllFourBits_eq_false (f₁ false) (f₁ true) (f₂ false) (f₂ true) (f₃ false) (f₃ true))

/-- Every deterministic local strategy fails at least one promise triple. -/
theorem ghz_local_strategy_fails_one (f₁ f₂ f₃ : Bool → Bool) :
    ∃ t ∈ ghzPromiseTriples, ghzWins t.1 t.2.1 t.2.2 (f₁ t.1) (f₂ t.2.1) (f₃ t.2.2) = false := by
  have hFalse := ghzAllFourBits_eq_false (f₁ false) (f₁ true) (f₂ false) (f₂ true) (f₃ false) (f₃ true)
  cases hc0 : ghzWins false false false (f₁ false) (f₂ false) (f₃ false)
  · exact ⟨(false, false, false), .head _, hc0⟩
  · cases hc1 : ghzWins false true true (f₁ false) (f₂ true) (f₃ true)
    · exact ⟨(false, true, true), .tail _ (.head _), hc1⟩
    · cases hc2 : ghzWins true false true (f₁ true) (f₂ false) (f₃ true)
      · exact ⟨(true, false, true), .tail _ (.tail _ (.head _)), hc2⟩
      · cases hc3 : ghzWins true true false (f₁ true) (f₂ true) (f₃ false)
        · exact ⟨(true, true, false), .tail _ (.tail _ (.tail _ (.head _))), hc3⟩
        · have h0 : ghzAllFourBits (f₁ false) (f₁ true) (f₂ false) (f₂ true) (f₃ false) (f₃ true) = true := by
            unfold ghzAllFourBits; rw [hc0, hc1, hc2, hc3]; rfl
          exact absurd (h0.symm.trans hFalse) Bool.noConfusion

/-- Pauli-corrected GHZ winning predicate used by the BGK 2D-grid relation. -/
def pauliGHZWin (x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ : Bool) : Bool :=
  decide
    (Bool.xor
      (Bool.xor
        (Bool.xor (Bool.xor y₁ t₁) (Bool.xor m₀ (x₁ && s₁)))
        (Bool.xor (Bool.xor y₂ t₂) (x₂ && Bool.xor s₂ m₂)))
      (Bool.xor (Bool.xor y₃ t₃) (x₃ && Bool.xor s₃ m₃)) = ghzTarget x₁ x₂ x₃)

/-- Whenever `(y_ℓ, s_ℓ, t_ℓ)` depend only on `x_ℓ` and `(m₀, m₂, m₃)` are constant,
the Pauli-corrected BGK winning count is at most `3` of `4`. -/
theorem ghz_pauli_framed_local_bound
    (y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ : Bool → Bool) (m₀ m₂ m₃ : Bool) :
    (listFilter
      (fun p => pauliGHZWin p.1 p.2.1 p.2.2
        (y₁ p.1) (y₂ p.2.1) (y₃ p.2.2)
        (s₁ p.1) (s₂ p.2.1) (s₃ p.2.2)
        (t₁ p.1) (t₂ p.2.1) (t₃ p.2.2) m₀ m₂ m₃)
      ghzPromiseTriples).length ≤ 3 :=
  ghz_local_strategy_win_count_le_three
    (fun x => Bool.xor (Bool.xor (y₁ x) (t₁ x)) (Bool.xor m₀ (x && s₁ x)))
    (fun x => Bool.xor (Bool.xor (y₂ x) (t₂ x)) (x && Bool.xor (s₂ x) m₂))
    (fun x => Bool.xor (Bool.xor (y₃ x) (t₃ x)) (x && Bool.xor (s₃ x) m₃))

/-! ## Section 2: Bounded Fan-In, Unbounded Fan-Out Classical Circuits & Light Cones -/

/-- Length-indexed Boolean tuple avoiding function extensionality (`0` axioms). -/
inductive BoolVec : Nat → Type where
  | nil : BoolVec 0
  | cons {n : Nat} (hd : Bool) (tl : BoolVec n) : BoolVec (n + 1)

def BoolVec.ofFn : {n : Nat} → (Fin n → Bool) → BoolVec n
  | 0, _ => .nil
  | _ + 1, f => .cons (f ⟨0, Nat.zero_lt_succ _⟩) (BoolVec.ofFn (fun i => f i.succ))

theorem BoolVec.ofFn_congr : {n : Nat} → {f g : Fin n → Bool} →
    (∀ k, f k = g k) → BoolVec.ofFn f = BoolVec.ofFn g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h =>
    mk_cons_boolVec (h ⟨0, Nat.zero_lt_succ _⟩) (BoolVec.ofFn_congr (fun i => h i.succ))
where
  mk_cons_boolVec {n : Nat} {a a' : Bool} {v v' : BoolVec n} (ha : a = a') (hv : v = v') :
      BoolVec.cons a v = BoolVec.cons a' v' :=
    ha ▸ hv ▸ rfl

/-- A `K`-input Boolean gate reading arbitrary `Fin K` wires from the previous layer
(allowing arbitrary wire reuse, i.e., unbounded fan-out). -/
structure GateSpec (Prev : Type) (K : Nat) where
  inputs : Fin K → Prev
  truth : BoolVec K → Bool

/-- Depth-`d` layered Boolean circuit with bounded fan-in `K` and unbounded fan-out. -/
inductive ClassicalCircuit (In : Type) (K : Nat) : Type → Nat → Type 1 where
  | base {Out : Type} (map : Out → In) : ClassicalCircuit In K Out 0
  | layer {Mid Out : Type} {d : Nat} (prev : ClassicalCircuit In K Mid d)
      (gates : Out → GateSpec Mid K) : ClassicalCircuit In K Out (d + 1)

/-- Evaluate a layered Boolean circuit on an input assignment `In → Bool`. -/
def ClassicalCircuit.eval {In : Type} {K : Nat} :
    {Out : Type} → {d : Nat} → ClassicalCircuit In K Out d → (In → Bool) → (Out → Bool)
  | _, _, .base map, x, j => x (map j)
  | _, _, .layer prev gates, x, j =>
    let g := gates j
    g.truth (BoolVec.ofFn (fun k => prev.eval x (g.inputs k)))

/-- Backward light cone of output wire `j` as a list of input-wire indices. -/
def ClassicalCircuit.lightCone {In : Type} {K : Nat} :
    {Out : Type} → {d : Nat} → ClassicalCircuit In K Out d → Out → List In
  | _, _, .base map, j => [map j]
  | _, _, .layer prev gates, j =>
    (finList K).flatMap (fun k => prev.lightCone ((gates j).inputs k))

/-- **Light-Cone Size Bound (`lightCone_length_le`):**
For every `d`-layer circuit of fan-in `K`, each output light cone has length at most `K ^ d`. -/
theorem lightCone_length_le {In : Type} {K : Nat} :
    ∀ {Out : Type} {d : Nat} (C : ClassicalCircuit In K Out d) (j : Out),
      (C.lightCone j).length ≤ K ^ d
  | _, _, .base _, _ => Nat.le_refl 1
  | _, _, .layer prev gates, j => by
    change ((finList K).flatMap (fun k => prev.lightCone ((gates j).inputs k))).length ≤ K ^ (_ + 1)
    have hSub : ∀ k : Fin K, (prev.lightCone ((gates j).inputs k)).length ≤ K ^ _ :=
      fun k => lightCone_length_le prev ((gates j).inputs k)
    have hFlat := flatMap_length_le (fun k : Fin K => prev.lightCone ((gates j).inputs k))
      (K ^ _) hSub (finList K)
    rw [finList_length] at hFlat
    rw [Nat.pow_succ, Nat.mul_comm]
    exact hFlat

/-- **Light-Cone Functional Locality (`eval_eq_of_agree_on_lightCone`):**
If two inputs agree on every wire in `C.lightCone j`, the circuit outputs the same bit at `j`. -/
theorem eval_eq_of_agree_on_lightCone {In : Type} {K : Nat} :
    ∀ {Out : Type} {d : Nat} (C : ClassicalCircuit In K Out d) (j : Out)
      (x x' : In → Bool),
      (∀ i, i ∈ C.lightCone j → x i = x' i) →
      C.eval x j = C.eval x' j
  | _, _, .base map, j, x, x', hAgree => hAgree (map j) (.head _)
  | _, _, .layer prev gates, j, x, x', hAgree => by
    change (gates j).truth (BoolVec.ofFn (fun k => prev.eval x ((gates j).inputs k))) =
      (gates j).truth (BoolVec.ofFn (fun k => prev.eval x' ((gates j).inputs k)))
    have hArgs : BoolVec.ofFn (fun k => prev.eval x ((gates j).inputs k)) =
        BoolVec.ofFn (fun k => prev.eval x' ((gates j).inputs k)) :=
      BoolVec.ofFn_congr (fun k =>
        eval_eq_of_agree_on_lightCone prev ((gates j).inputs k) x x'
          (fun i hi => hAgree i (listMemFlatMapIntro (mem_finList k) hi)))
    exact congrArg (gates j).truth hArgs

/-- **Kernel & ProjectionAudit Join (`eval_closed_under_lightCone`):**
Light-cone agreement induces `Becoming.Kernel.Modal.Closed` and `ProjectionAudit.VerbalInvariant`. -/
theorem eval_closed_under_lightCone {inBits outBits K d : Nat}
    (C : ClassicalCircuit (Fin inBits) K (Fin outBits) d) (j : Fin outBits) :
    Closed (fun x x' => ∀ i, i ∈ C.lightCone j → x i = x' i) (fun x => C.eval x j = true) ∧
    ProjectionAudit.VerbalInvariant
      (fun x : Fin inBits → Bool => fun i : Fin inBits =>
        if (C.lightCone j).any (fun w => Nat.beq i.val w.val) then x i else false)
      (fun x => C.eval x j = true) := by
  refine ⟨?_, ?_⟩
  · intro x hx x' hAgree
    rw [← eval_eq_of_agree_on_lightCone C j x x' hAgree]
    exact hx
  · refine ⟨fun proj => C.eval proj j = true, fun x => ?_⟩
    have hEq : C.eval (fun i =>
        if (C.lightCone j).any (fun w => Nat.beq i.val w.val) then x i else false) j =
        C.eval x j :=
      eval_eq_of_agree_on_lightCone C j _ x (fun i hi => by
        have hAny : (C.lightCone j).any (fun w => Nat.beq i.val w.val) = true :=
          listAnyTrueIntro hi (natBeqRefl i.val)
        change (if (C.lightCone j).any (fun w => Nat.beq i.val w.val) = true then x i else false) = x i
        rw [hAny]
        rfl)
    change C.eval (fun i =>
        if (C.lightCone j).any (fun w => Nat.beq i.val w.val) then x i else false) j = true ↔
      C.eval x j = true
    rw [hEq]

/-! ## Section 3: 2D Grid Geometry, Disjoint 3-Path Routing, & `BGKRelation` -/

/-- A site `(row, col)` on the `L × L` 2D grid. -/
abbrev GridSite (L : Nat) := Fin L × Fin L

/-- Four local ports per grid site (`north`, `south`, `east`, `west`). -/
inductive Port : Type where
  | north
  | south
  | east
  | west

/-- Decidable equality on `Port` (`0` axioms). -/
def portBeq (a b : Port) : Bool :=
  match a with
  | .north => match b with | .north => true | .south => false | .east => false | .west => false
  | .south => match b with | .north => false | .south => true | .east => false | .west => false
  | .east => match b with | .north => false | .south => false | .east => true | .west => false
  | .west => match b with | .north => false | .south => false | .east => false | .west => true

theorem portBeq_eq_true_iff (a b : Port) : portBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> exact ⟨fun h => by cases h <;> rfl, fun h => by cases h <;> rfl⟩

/-- Opposite port across a grid edge. -/
def Port.opposite : Port → Port
  | .north => .south
  | .south => .north
  | .east => .west
  | .west => .east

theorem Port.opposite_involutive (p : Port) : p.opposite.opposite = p := by
  cases p <;> rfl

/-- Valid BGK grid instance specification: 3 endpoints `p₁, p₂, p₃` in distinct columns and
distinct rows, plus a hub row `hubRow` distinct from all 3 endpoint rows. -/
structure ValidGridSpec (L : Nat) where
  p₁ : GridSite L
  p₂ : GridSite L
  p₃ : GridSite L
  hubRow : Fin L
  col₁₂ : p₁.2 ≠ p₂.2
  col₁₃ : p₁.2 ≠ p₃.2
  col₂₃ : p₂.2 ≠ p₃.2
  row₁₂ : p₁.1 ≠ p₂.1
  row₁₃ : p₁.1 ≠ p₃.1
  row₂₃ : p₂.1 ≠ p₃.1
  row₁h : p₁.1 ≠ hubRow
  row₂h : p₂.1 ≠ hubRow
  row₃h : p₃.1 ≠ hubRow

/-- Decidable equality helper for `Fin L` (`0` axioms). -/
def finBeq {L : Nat} (a b : Fin L) : Bool :=
  Nat.beq a.val b.val

theorem finBeq_eq_true_iff {L : Nat} (a b : Fin L) : finBeq a b = true ↔ a = b :=
  ⟨fun h => Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h),
   fun h => h ▸ natBeqRefl a.val⟩

theorem finBeq_false_iff {L : Nat} (a b : Fin L) : finBeq a b = false ↔ a ≠ b :=
  ⟨fun h heq => Bool.noConfusion (h.symm.trans ((finBeq_eq_true_iff a b).mpr heq)),
   fun hne =>
     match h : finBeq a b with
     | true => absurd ((finBeq_eq_true_iff a b).mp h) hne
     | false => rfl⟩

/-- Decidable equality helper for `GridSite L` (`0` axioms). -/
def siteBeq {L : Nat} (u v : GridSite L) : Bool :=
  finBeq u.1 v.1 && finBeq u.2 v.2

theorem siteBeq_eq_true_iff {L : Nat} (u v : GridSite L) : siteBeq u v = true ↔ u = v := by
  constructor
  · intro h
    cases u with | mk ur uc =>
    cases v with | mk vr vc =>
    exact mk_pair_eq
      ((finBeq_eq_true_iff ur vr).mp (boolAnd_left h))
      ((finBeq_eq_true_iff uc vc).mp (boolAnd_right h))
  · intro h
    subst h
    unfold siteBeq
    rw [(finBeq_eq_true_iff u.1 u.1).mpr rfl, (finBeq_eq_true_iff u.2 u.2).mpr rfl]
    rfl

theorem siteBeq_false_iff {L : Nat} (u v : GridSite L) : siteBeq u v = false ↔ u ≠ v :=
  ⟨fun h heq => Bool.noConfusion (h.symm.trans ((siteBeq_eq_true_iff u v).mpr heq)),
   fun hne =>
     match h : siteBeq u v with
     | true => absurd ((siteBeq_eq_true_iff u v).mp h) hne
     | false => rfl⟩

/-- Boolean predicate for `x` strictly between `a` and `b`. -/
def strictBetweenBool (a x b : Nat) : Bool :=
  (decide (a < x) && decide (x < b)) || (decide (b < x) && decide (x < a))

theorem strictBetweenBool_true_iff (a x b : Nat) :
    strictBetweenBool a x b = true ↔ (a < x ∧ x < b) ∨ (b < x ∧ x < a) := by
  unfold strictBetweenBool
  cases h1 : decide (a < x) <;> cases h2 : decide (x < b) <;>
  cases h3 : decide (b < x) <;> cases h4 : decide (x < a)
  all_goals
    try (exact ⟨fun hf => Bool.noConfusion hf, fun h => by
      cases h with
      | inl hl =>
        have e1 := decide_eq_true hl.1
        have e2 := decide_eq_true hl.2
        try (rw [h1] at e1; exact Bool.noConfusion e1)
        try (rw [h2] at e2; exact Bool.noConfusion e2)
      | inr hr =>
        have e3 := decide_eq_true hr.1
        have e4 := decide_eq_true hr.2
        try (rw [h3] at e3; exact Bool.noConfusion e3)
        try (rw [h4] at e4; exact Bool.noConfusion e4)⟩)
    all_goals
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      try exact Or.inl ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      try exact Or.inr ⟨of_decide_eq_true h3, of_decide_eq_true h4⟩

/-- Internal grid-site list along a strict vertical segment in column `c` from row `a` to `b`. -/
def verticalBetween (L : Nat) (c a b : Fin L) : List (GridSite L) :=
  (listFilter (fun r => strictBetweenBool a.val r.val b.val) (finList L)).map (fun r => (r, c))

/-- Internal grid-site list along a strict horizontal segment in row `r` from col `a` to `b`. -/
def horizontalBetween (L : Nat) (r a b : Fin L) : List (GridSite L) :=
  (listFilter (fun c => strictBetweenBool a.val c.val b.val) (finList L)).map (fun c => (r, c))

/-- Corner site where a left or right vertical leg bends onto `hubRow`. -/
def cornerSite {L : Nat} (hubRow col : Fin L) : GridSite L := (hubRow, col)

/-- Player slot tag for column sorting (`0` axioms). -/
inductive PlayerSlot : Type where
  | p1 | p2 | p3

def slotBeq (a b : PlayerSlot) : Bool :=
  match a with
  | .p1 => match b with | .p1 => true | .p2 => false | .p3 => false
  | .p2 => match b with | .p1 => false | .p2 => true | .p3 => false
  | .p3 => match b with | .p1 => false | .p2 => false | .p3 => true

/-- Sorted column assignment: `(qLeft, qMid, qRight, playerAtLeft, playerAtMid, playerAtRight)`. -/
def sortByColumn {L : Nat} (p₁ p₂ p₃ : GridSite L) :
    GridSite L × GridSite L × GridSite L × PlayerSlot × PlayerSlot × PlayerSlot :=
  if p₁.2.val ≤ p₂.2.val then
    if p₂.2.val ≤ p₃.2.val then (p₁, p₂, p₃, .p1, .p2, .p3)
    else if p₁.2.val ≤ p₃.2.val then (p₁, p₃, p₂, .p1, .p3, .p2)
    else (p₃, p₁, p₂, .p3, .p1, .p2)
  else
    if p₁.2.val ≤ p₃.2.val then (p₂, p₁, p₃, .p2, .p1, .p3)
    else if p₂.2.val ≤ p₃.2.val then (p₂, p₃, p₁, .p2, .p3, .p1)
    else (p₃, p₂, p₁, .p3, .p2, .p1)

theorem sortByColumn_ordered {L : Nat} (spec : ValidGridSpec L) :
    let res := sortByColumn spec.p₁ spec.p₂ spec.p₃
    res.1.2.val < res.2.1.2.val ∧ res.2.1.2.val < res.2.2.1.2.val := by
  have c12 : spec.p₁.2.val ≠ spec.p₂.2.val := fun h => spec.col₁₂ (Fin.eq_of_val_eq h)
  have c13 : spec.p₁.2.val ≠ spec.p₃.2.val := fun h => spec.col₁₃ (Fin.eq_of_val_eq h)
  have c23 : spec.p₂.2.val ≠ spec.p₃.2.val := fun h => spec.col₂₃ (Fin.eq_of_val_eq h)
  unfold sortByColumn
  split
  · rename_i h12
    split
    · rename_i h23
      exact ⟨Nat.lt_of_le_of_ne h12 c12, Nat.lt_of_le_of_ne h23 c23⟩
    · rename_i nh23
      have h32 : spec.p₃.2.val < spec.p₂.2.val := Nat.gt_of_not_le nh23
      split
      · rename_i h13
        exact ⟨Nat.lt_of_le_of_ne h13 c13, h32⟩
      · rename_i nh13
        exact ⟨Nat.gt_of_not_le nh13, Nat.lt_of_le_of_ne h12 c12⟩
  · rename_i nh12
    have h21 : spec.p₂.2.val < spec.p₁.2.val := Nat.gt_of_not_le nh12
    split
    · rename_i h13
      exact ⟨h21, Nat.lt_of_le_of_ne h13 c13⟩
    · rename_i nh13
      have h31 : spec.p₃.2.val < spec.p₁.2.val := Nat.gt_of_not_le nh13
      split
      · rename_i h23
        exact ⟨Nat.lt_of_le_of_ne h23 c23, h31⟩
      · rename_i nh23
        exact ⟨Nat.gt_of_not_le nh23, h21⟩

/-- Canonical 3-path routing data for a `ValidGridSpec L`. -/
structure RoutedGrid (L : Nat) where
  hub : GridSite L
  leg1 : List (GridSite L)
  leg2 : List (GridSite L)
  leg3 : List (GridSite L)
  hubPort1 : Port
  hubPort2 : Port
  hubPort3 : Port

/-- Route legs & hub ports for column-ordered sites `qL.2 < qM.2 < qR.2`. -/
def routeFromOrdered {L : Nat} (hubRow : Fin L) (qL qM qR : GridSite L) :
    (List (GridSite L) × Port) × (List (GridSite L) × Port) × (List (GridSite L) × Port) × GridSite L :=
  let h : GridSite L := (hubRow, qM.2)
  let legL := verticalBetween L qL.2 qL.1 hubRow ++ [cornerSite hubRow qL.2] ++
      horizontalBetween L hubRow qL.2 qM.2
  let legM := verticalBetween L qM.2 qM.1 hubRow
  let legR := verticalBetween L qR.2 qR.1 hubRow ++ [cornerSite hubRow qR.2] ++
      horizontalBetween L hubRow qR.2 qM.2
  let portM := if Nat.blt qM.1.val hubRow.val then Port.north else Port.south
  ((legL, Port.west), (legM, portM), (legR, Port.east), h)

/-- Construct canonical disjoint 3-path routing for any `ValidGridSpec L`. -/
def routeGridSpec {L : Nat} (spec : ValidGridSpec L) : RoutedGrid L :=
  if spec.p₁.2.val ≤ spec.p₂.2.val then
    if spec.p₂.2.val ≤ spec.p₃.2.val then
      let (a, b, c, h) := routeFromOrdered spec.hubRow spec.p₁ spec.p₂ spec.p₃
      ⟨h, a.1, b.1, c.1, a.2, b.2, c.2⟩
    else if spec.p₁.2.val ≤ spec.p₃.2.val then
      let (a, c, b, h) := routeFromOrdered spec.hubRow spec.p₁ spec.p₃ spec.p₂
      ⟨h, a.1, b.1, c.1, a.2, b.2, c.2⟩
    else
      let (c, a, b, h) := routeFromOrdered spec.hubRow spec.p₃ spec.p₁ spec.p₂
      ⟨h, a.1, b.1, c.1, a.2, b.2, c.2⟩
  else
    if spec.p₁.2.val ≤ spec.p₃.2.val then
      let (b, a, c, h) := routeFromOrdered spec.hubRow spec.p₂ spec.p₁ spec.p₃
      ⟨h, a.1, b.1, c.1, a.2, b.2, c.2⟩
    else if spec.p₂.2.val ≤ spec.p₃.2.val then
      let (b, c, a, h) := routeFromOrdered spec.hubRow spec.p₂ spec.p₃ spec.p₁
      ⟨h, a.1, b.1, c.1, a.2, b.2, c.2⟩
    else
      let (c, b, a, h) := routeFromOrdered spec.hubRow spec.p₃ spec.p₂ spec.p₁
      ⟨h, a.1, b.1, c.1, a.2, b.2, c.2⟩

theorem mem_verticalBetween {L : Nat} {c a b : Fin L} {v : GridSite L}
    (hv : v ∈ verticalBetween L c a b) :
    v.2 = c ∧ v.1 ≠ a ∧ v.1 ≠ b := by
  obtain ⟨r, hrFilt, rfl⟩ := listMemMapElim (fun r : Fin L => (r, c)) hv
  have hCond := (strictBetweenBool_true_iff a.val r.val b.val).mp (listMemFilterElim hrFilt).2
  refine ⟨rfl, ?_, ?_⟩
  · intro heq; subst heq
    cases hCond with
    | inl h => exact Nat.lt_irrefl r.val h.1
    | inr h => exact Nat.lt_irrefl r.val h.2
  · intro heq; subst heq
    cases hCond with
    | inl h => exact Nat.lt_irrefl r.val h.2
    | inr h => exact Nat.lt_irrefl r.val h.1

theorem mem_horizontalBetween {L : Nat} {r a b : Fin L} {v : GridSite L}
    (hv : v ∈ horizontalBetween L r a b) :
    v.1 = r ∧ ((a.val < v.2.val ∧ v.2.val < b.val) ∨ (b.val < v.2.val ∧ v.2.val < a.val)) := by
  obtain ⟨c, hcFilt, rfl⟩ := listMemMapElim (fun c : Fin L => (r, c)) hv
  exact ⟨rfl, (strictBetweenBool_true_iff a.val c.val b.val).mp (listMemFilterElim hcFilt).2⟩

theorem routeGridSpec_hub_ports_distinct {L : Nat} (spec : ValidGridSpec L) :
    let rg := routeGridSpec spec
    rg.hubPort1 ≠ rg.hubPort2 ∧ rg.hubPort1 ≠ rg.hubPort3 ∧ rg.hubPort2 ≠ rg.hubPort3 := by
  unfold routeGridSpec routeFromOrdered
  dsimp only
  split
  · split
    · cases Nat.blt spec.p₂.1.val spec.hubRow.val <;>
        exact ⟨Port.noConfusion, Port.noConfusion, Port.noConfusion⟩
    · split
      · cases Nat.blt spec.p₃.1.val spec.hubRow.val <;>
          exact ⟨Port.noConfusion, Port.noConfusion, Port.noConfusion⟩
      · cases Nat.blt spec.p₁.1.val spec.hubRow.val <;>
          exact ⟨Port.noConfusion, Port.noConfusion, Port.noConfusion⟩
  · split
    · cases Nat.blt spec.p₁.1.val spec.hubRow.val <;>
        exact ⟨Port.noConfusion, Port.noConfusion, Port.noConfusion⟩
    · split
      · cases Nat.blt spec.p₃.1.val spec.hubRow.val <;>
          exact ⟨Port.noConfusion, Port.noConfusion, Port.noConfusion⟩
      · cases Nat.blt spec.p₂.1.val spec.hubRow.val <;>
          exact ⟨Port.noConfusion, Port.noConfusion, Port.noConfusion⟩

theorem iteTrue {α : Type} {c : Prop} {d : Decidable c} {a b : α} (h : c) :
    @ite α c d a b = a := by
  cases d with
  | isFalse hf => exact absurd h hf
  | isTrue _ => rfl

theorem iteFalse {α : Type} {c : Prop} {d : Decidable c} {a b : α} (h : ¬ c) :
    @ite α c d a b = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue ht => exact absurd ht h

theorem natNotLeOfGt {a b : Nat} (h : b < a) : ¬ (a ≤ b) :=
  fun hle => Nat.lt_irrefl b (Nat.lt_of_lt_of_le h hle)

theorem natMulAssoc1 (a b c : Nat) : a * b * c = a * (b * c) := natMulAssoc a b c

/-- Geometry membership property for every site in `leg1`, `leg2`, `leg3`:
every site on player `ℓ`'s leg lies either in column `p_ℓ.2` or in row `spec.hubRow`,
and is never `hub`, `p₁`, `p₂`, or `p₃`. -/
theorem routeGridSpec_leg_geom {L : Nat} (spec : ValidGridSpec L) :
    let rg := routeGridSpec spec
    (∀ v ∈ rg.leg1, (v.2 = spec.p₁.2 ∨ v.1 = spec.hubRow) ∧
      v ≠ rg.hub ∧ v ≠ spec.p₁ ∧ v ≠ spec.p₂ ∧ v ≠ spec.p₃) ∧
    (∀ v ∈ rg.leg2, (v.2 = spec.p₂.2 ∨ v.1 = spec.hubRow) ∧
      v ≠ rg.hub ∧ v ≠ spec.p₁ ∧ v ≠ spec.p₂ ∧ v ≠ spec.p₃) ∧
    (∀ v ∈ rg.leg3, (v.2 = spec.p₃.2 ∨ v.1 = spec.hubRow) ∧
      v ≠ rg.hub ∧ v ≠ spec.p₁ ∧ v ≠ spec.p₂ ∧ v ≠ spec.p₃) := by
  have h12c : spec.p₁.2.val ≠ spec.p₂.2.val := fun h => spec.col₁₂ (Fin.eq_of_val_eq h)
  have h13c : spec.p₁.2.val ≠ spec.p₃.2.val := fun h => spec.col₁₃ (Fin.eq_of_val_eq h)
  have h23c : spec.p₂.2.val ≠ spec.p₃.2.val := fun h => spec.col₂₃ (Fin.eq_of_val_eq h)
  have checkLegL : ∀ (qL qM qR : GridSite L),
      qL.2.val < qM.2.val → qM.2.val < qR.2.val →
      qL.1 ≠ spec.hubRow → qM.1 ≠ spec.hubRow → qR.1 ≠ spec.hubRow →
      qL.2 ≠ qM.2 → qL.2 ≠ qR.2 → qM.2 ≠ qR.2 →
      ∀ v ∈ verticalBetween L qL.2 qL.1 spec.hubRow ++ [cornerSite spec.hubRow qL.2] ++
          horizontalBetween L spec.hubRow qL.2 qM.2,
        (v.2 = qL.2 ∨ v.1 = spec.hubRow) ∧
        v ≠ (spec.hubRow, qM.2) ∧ v ≠ qL ∧ v ≠ qM ∧ v ≠ qR := by
    intro qL qM qR hLM _ hlh hmh hrh hLMc hLRc _ v hv
    cases listMemAppendElim hv with
    | inl h12 =>
      cases listMemAppendElim h12 with
      | inl hV =>
        obtain ⟨hc, ha, hb⟩ := mem_verticalBetween hV
        refine ⟨Or.inl hc, fun heq => hb (congrArg Prod.fst heq),
          fun heq => ha (congrArg Prod.fst heq),
          fun heq => hLMc (hc.symm.trans (congrArg Prod.snd heq)),
          fun heq => hLRc (hc.symm.trans (congrArg Prod.snd heq))⟩
      | inr hC =>
        have hvEq : v = (spec.hubRow, qL.2) := by
          cases hC with | head _ => rfl | tail _ hnil => nomatch hnil
        rw [hvEq]
        refine ⟨Or.inl rfl,
          fun heq => hLMc (congrArg Prod.snd heq |>.symm.trans rfl).symm,
          fun heq => hlh (congrArg Prod.fst heq).symm,
          fun heq => hmh (congrArg Prod.fst heq).symm,
          fun heq => hrh (congrArg Prod.fst heq).symm⟩
    | inr hH =>
      obtain ⟨hr, hBet⟩ := mem_horizontalBetween hH
      have hBet' : qL.2.val < v.2.val ∧ v.2.val < qM.2.val := by
        cases hBet with
        | inl h => exact h
        | inr h => exact absurd (Nat.lt_trans hLM (Nat.lt_trans h.1 h.2)) (Nat.lt_irrefl _)
      refine ⟨Or.inr hr,
        fun heq => Nat.ne_of_lt hBet'.2 (congrArg Fin.val (congrArg Prod.snd heq : v.2 = (spec.hubRow, qM.2).2)),
        fun heq => hlh ((congrArg Prod.fst heq).symm.trans hr),
        fun heq => hmh ((congrArg Prod.fst heq).symm.trans hr),
        fun heq => hrh ((congrArg Prod.fst heq).symm.trans hr)⟩
  have checkLegM : ∀ (qL qM qR : GridSite L),
      qL.2 ≠ qM.2 → qM.2 ≠ qR.2 →
      ∀ v ∈ verticalBetween L qM.2 qM.1 spec.hubRow,
        (v.2 = qM.2 ∨ v.1 = spec.hubRow) ∧
        v ≠ (spec.hubRow, qM.2) ∧ v ≠ qL ∧ v ≠ qM ∧ v ≠ qR := by
    intro qL qM qR hLMc hMRc v hv
    obtain ⟨hc, ha, hb⟩ := mem_verticalBetween hv
    refine ⟨Or.inl hc, fun heq => hb (congrArg Prod.fst heq),
      fun heq => hLMc ((congrArg Prod.snd heq).symm.trans hc),
      fun heq => ha (congrArg Prod.fst heq),
      fun heq => hMRc (hc.symm.trans (congrArg Prod.snd heq))⟩
  have checkLegR : ∀ (qL qM qR : GridSite L),
      qL.2.val < qM.2.val → qM.2.val < qR.2.val →
      qL.1 ≠ spec.hubRow → qM.1 ≠ spec.hubRow → qR.1 ≠ spec.hubRow →
      qL.2 ≠ qR.2 → qM.2 ≠ qR.2 →
      ∀ v ∈ verticalBetween L qR.2 qR.1 spec.hubRow ++ [cornerSite spec.hubRow qR.2] ++
          horizontalBetween L spec.hubRow qR.2 qM.2,
        (v.2 = qR.2 ∨ v.1 = spec.hubRow) ∧
        v ≠ (spec.hubRow, qM.2) ∧ v ≠ qL ∧ v ≠ qM ∧ v ≠ qR := by
    intro qL qM qR _ hMR hlh hmh hrh hLRc hMRc v hv
    cases listMemAppendElim hv with
    | inl h12 =>
      cases listMemAppendElim h12 with
      | inl hV =>
        obtain ⟨hc, ha, hb⟩ := mem_verticalBetween hV
        refine ⟨Or.inl hc, fun heq => hb (congrArg Prod.fst heq),
          fun heq => hLRc ((congrArg Prod.snd heq).symm.trans hc),
          fun heq => hMRc ((congrArg Prod.snd heq).symm.trans hc),
          fun heq => ha (congrArg Prod.fst heq)⟩
      | inr hC =>
        have hvEq : v = (spec.hubRow, qR.2) := by
          cases hC with | head _ => rfl | tail _ hnil => nomatch hnil
        rw [hvEq]
        refine ⟨Or.inl rfl,
          fun heq => hMRc (congrArg Prod.snd heq).symm,
          fun heq => hlh (congrArg Prod.fst heq).symm,
          fun heq => hmh (congrArg Prod.fst heq).symm,
          fun heq => hrh (congrArg Prod.fst heq).symm⟩
    | inr hH =>
      obtain ⟨hr, hBet⟩ := mem_horizontalBetween hH
      have hBet' : qM.2.val < v.2.val ∧ v.2.val < qR.2.val := by
        cases hBet with
        | inl h => exact absurd (Nat.lt_trans hMR (Nat.lt_trans h.1 h.2)) (Nat.lt_irrefl _)
        | inr h => exact h
      refine ⟨Or.inr hr,
        fun heq => Nat.ne_of_gt hBet'.1 (congrArg Fin.val (congrArg Prod.snd heq : v.2 = (spec.hubRow, qM.2).2)),
        fun heq => hlh ((congrArg Prod.fst heq).symm.trans hr),
        fun heq => hmh ((congrArg Prod.fst heq).symm.trans hr),
        fun heq => hrh ((congrArg Prod.fst heq).symm.trans hr)⟩
  unfold routeGridSpec routeFromOrdered
  dsimp only
  cases Nat.lt_or_ge spec.p₂.2.val spec.p₁.2.val with
  | inr h12 =>
    rw [iteTrue h12]
    cases Nat.lt_or_ge spec.p₃.2.val spec.p₂.2.val with
    | inr h23 =>
      rw [iteTrue h23]
      have h12' : spec.p₁.2.val < spec.p₂.2.val := Nat.lt_of_le_of_ne h12 h12c
      have h23' : spec.p₂.2.val < spec.p₃.2.val := Nat.lt_of_le_of_ne h23 h23c
      refine ⟨?_, ?_, ?_⟩
      · exact checkLegL spec.p₁ spec.p₂ spec.p₃ h12' h23' spec.row₁h spec.row₂h spec.row₃h spec.col₁₂ spec.col₁₃ spec.col₂₃
      · exact checkLegM spec.p₁ spec.p₂ spec.p₃ spec.col₁₂ spec.col₂₃
      · exact checkLegR spec.p₁ spec.p₂ spec.p₃ h12' h23' spec.row₁h spec.row₂h spec.row₃h spec.col₁₃ spec.col₂₃
    | inl h32' =>
      rw [iteFalse (natNotLeOfGt h32')]
      cases Nat.lt_or_ge spec.p₃.2.val spec.p₁.2.val with
      | inr h13 =>
        rw [iteTrue h13]
        have h13' : spec.p₁.2.val < spec.p₃.2.val := Nat.lt_of_le_of_ne h13 h13c
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have r := checkLegL spec.p₁ spec.p₃ spec.p₂ h13' h32' spec.row₁h spec.row₃h spec.row₂h spec.col₁₃ spec.col₁₂ spec.col₂₃.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2, r.2.2.2.1⟩
        · intro v hv
          have r := checkLegR spec.p₁ spec.p₃ spec.p₂ h13' h32' spec.row₁h spec.row₃h spec.row₂h spec.col₁₂ spec.col₂₃.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2, r.2.2.2.1⟩
        · intro v hv
          have r := checkLegM spec.p₁ spec.p₃ spec.p₂ spec.col₁₃ spec.col₂₃.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2, r.2.2.2.1⟩
      | inl h31' =>
        rw [iteFalse (natNotLeOfGt h31')]
        have h12' : spec.p₁.2.val < spec.p₂.2.val := Nat.lt_of_le_of_ne h12 h12c
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have r := checkLegM spec.p₃ spec.p₁ spec.p₂ spec.col₁₃.symm spec.col₁₂ v hv
          exact ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.2.2, r.2.2.1⟩
        · intro v hv
          have r := checkLegR spec.p₃ spec.p₁ spec.p₂ h31' h12' spec.row₃h spec.row₁h spec.row₂h spec.col₂₃.symm spec.col₁₂ v hv
          exact ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.2.2, r.2.2.1⟩
        · intro v hv
          have r := checkLegL spec.p₃ spec.p₁ spec.p₂ h31' h12' spec.row₃h spec.row₁h spec.row₂h spec.col₁₃.symm spec.col₂₃.symm spec.col₁₂ v hv
          exact ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.2.2, r.2.2.1⟩
  | inl h21' =>
    rw [iteFalse (natNotLeOfGt h21')]
    cases Nat.lt_or_ge spec.p₃.2.val spec.p₁.2.val with
    | inr h13 =>
      rw [iteTrue h13]
      have h13' : spec.p₁.2.val < spec.p₃.2.val := Nat.lt_of_le_of_ne h13 h13c
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        have r := checkLegM spec.p₂ spec.p₁ spec.p₃ spec.col₁₂.symm spec.col₁₃ v hv
        exact ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.1, r.2.2.2.2⟩
      · intro v hv
        have r := checkLegL spec.p₂ spec.p₁ spec.p₃ h21' h13' spec.row₂h spec.row₁h spec.row₃h spec.col₁₂.symm spec.col₂₃ spec.col₁₃ v hv
        exact ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.1, r.2.2.2.2⟩
      · intro v hv
        have r := checkLegR spec.p₂ spec.p₁ spec.p₃ h21' h13' spec.row₂h spec.row₁h spec.row₃h spec.col₂₃ spec.col₁₃ v hv
        exact ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.1, r.2.2.2.2⟩
    | inl h31' =>
      rw [iteFalse (natNotLeOfGt h31')]
      cases Nat.lt_or_ge spec.p₃.2.val spec.p₂.2.val with
      | inr h23 =>
        rw [iteTrue h23]
        have h23' : spec.p₂.2.val < spec.p₃.2.val := Nat.lt_of_le_of_ne h23 h23c
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have r := checkLegR spec.p₂ spec.p₃ spec.p₁ h23' h31' spec.row₂h spec.row₃h spec.row₁h spec.col₁₂.symm spec.col₁₃.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.2.2, r.2.2.1, r.2.2.2.1⟩
        · intro v hv
          have r := checkLegL spec.p₂ spec.p₃ spec.p₁ h23' h31' spec.row₂h spec.row₃h spec.row₁h spec.col₂₃ spec.col₁₂.symm spec.col₁₃.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.2.2, r.2.2.1, r.2.2.2.1⟩
        · intro v hv
          have r := checkLegM spec.p₂ spec.p₃ spec.p₁ spec.col₂₃ spec.col₁₃.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.2.2, r.2.2.1, r.2.2.2.1⟩
      | inl h32' =>
        rw [iteFalse (natNotLeOfGt h32')]
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have r := checkLegR spec.p₃ spec.p₂ spec.p₁ h32' h21' spec.row₃h spec.row₂h spec.row₁h spec.col₁₃.symm spec.col₁₂.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.2.2, r.2.2.2.1, r.2.2.1⟩
        · intro v hv
          have r := checkLegM spec.p₃ spec.p₂ spec.p₁ spec.col₂₃.symm spec.col₁₂.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.2.2, r.2.2.2.1, r.2.2.1⟩
        · intro v hv
          have r := checkLegL spec.p₃ spec.p₂ spec.p₁ h32' h21' spec.row₃h spec.row₂h spec.row₁h spec.col₂₃.symm spec.col₁₃.symm spec.col₁₂.symm v hv
          exact ⟨r.1, r.2.1, r.2.2.2.2, r.2.2.2.1, r.2.2.1⟩

/-- Disjointness of internal sites across the three routed legs (`leg1`, `leg2`, `leg3`). -/
theorem routeGridSpec_paths_disjoint {L : Nat} (spec : ValidGridSpec L) :
    let rg := routeGridSpec spec
    (∀ v, v ∈ rg.leg1 → v ∉ rg.leg2) ∧
    (∀ v, v ∈ rg.leg1 → v ∉ rg.leg3) ∧
    (∀ v, v ∈ rg.leg2 → v ∉ rg.leg3) := by
  have disjointLM : ∀ (qL qM : GridSite L), qL.2 ≠ qM.2 → qM.1 ≠ spec.hubRow →
      ∀ v, v ∈ verticalBetween L qL.2 qL.1 spec.hubRow ++ [cornerSite spec.hubRow qL.2] ++
          horizontalBetween L spec.hubRow qL.2 qM.2 →
        v ∉ verticalBetween L qM.2 qM.1 spec.hubRow := by
    intro qL qM hLMc _ v hvL hvM
    obtain ⟨hcM, _, hbM⟩ := mem_verticalBetween hvM
    cases listMemAppendElim hvL with
    | inl h12 =>
      cases listMemAppendElim h12 with
      | inl hV => exact hLMc ((mem_verticalBetween hV).1.symm.trans hcM)
      | inr hC =>
        have hvEq : v = (spec.hubRow, qL.2) := by
          cases hC with | head _ => rfl | tail _ hn => nomatch hn
        exact hbM (congrArg Prod.fst hvEq)
    | inr hH => exact hbM (mem_horizontalBetween hH).1
  have disjointLR : ∀ (qL qM qR : GridSite L),
      qL.2.val < qM.2.val → qM.2.val < qR.2.val → qL.2 ≠ qR.2 →
      ∀ v, v ∈ verticalBetween L qL.2 qL.1 spec.hubRow ++ [cornerSite spec.hubRow qL.2] ++
          horizontalBetween L spec.hubRow qL.2 qM.2 →
        v ∉ verticalBetween L qR.2 qR.1 spec.hubRow ++ [cornerSite spec.hubRow qR.2] ++
          horizontalBetween L spec.hubRow qR.2 qM.2 := by
    intro qL qM qR hLM hMR _ v hvL hvR
    have colRangeL : ∀ u ∈ verticalBetween L qL.2 qL.1 spec.hubRow ++ [cornerSite spec.hubRow qL.2] ++
        horizontalBetween L spec.hubRow qL.2 qM.2, u.2.val < qM.2.val := by
      intro u hu
      cases listMemAppendElim hu with
      | inl h12 =>
        cases listMemAppendElim h12 with
        | inl hV => rw [(mem_verticalBetween hV).1]; exact hLM
        | inr hC =>
          have hue : u = (spec.hubRow, qL.2) := by
            cases hC with | head _ => rfl | tail _ hn => nomatch hn
          rw [hue]; exact hLM
      | inr hH =>
        cases (mem_horizontalBetween hH).2 with
        | inl h => exact h.2
        | inr h => exact absurd (Nat.lt_trans hLM (Nat.lt_trans h.1 h.2)) (Nat.lt_irrefl _)
    have colRangeR : ∀ u ∈ verticalBetween L qR.2 qR.1 spec.hubRow ++ [cornerSite spec.hubRow qR.2] ++
        horizontalBetween L spec.hubRow qR.2 qM.2, qM.2.val < u.2.val := by
      intro u hu
      cases listMemAppendElim hu with
      | inl h12 =>
        cases listMemAppendElim h12 with
        | inl hV => rw [(mem_verticalBetween hV).1]; exact hMR
        | inr hC =>
          have hue : u = (spec.hubRow, qR.2) := by
            cases hC with | head _ => rfl | tail _ hn => nomatch hn
          rw [hue]; exact hMR
      | inr hH =>
        cases (mem_horizontalBetween hH).2 with
        | inl h => exact absurd (Nat.lt_trans hMR (Nat.lt_trans h.1 h.2)) (Nat.lt_irrefl _)
        | inr h => exact h.1
    exact Nat.lt_asymm (colRangeL v hvL) (colRangeR v hvR)
  have disjointMR : ∀ (qM qR : GridSite L), qM.2 ≠ qR.2 → qM.1 ≠ spec.hubRow →
      ∀ v, v ∈ verticalBetween L qM.2 qM.1 spec.hubRow →
        v ∉ verticalBetween L qR.2 qR.1 spec.hubRow ++ [cornerSite spec.hubRow qR.2] ++
          horizontalBetween L spec.hubRow qR.2 qM.2 := by
    intro qM qR hMRc _ v hvM hvR
    obtain ⟨hcM, _, hbM⟩ := mem_verticalBetween hvM
    cases listMemAppendElim hvR with
    | inl h12 =>
      cases listMemAppendElim h12 with
      | inl hV => exact hMRc (hcM.symm.trans (mem_verticalBetween hV).1)
      | inr hC =>
        have hvEq : v = (spec.hubRow, qR.2) := by
          cases hC with | head _ => rfl | tail _ hn => nomatch hn
        exact hbM (congrArg Prod.fst hvEq)
    | inr hH => exact hbM (mem_horizontalBetween hH).1
  have h12c : spec.p₁.2.val ≠ spec.p₂.2.val := fun h => spec.col₁₂ (Fin.eq_of_val_eq h)
  have h13c : spec.p₁.2.val ≠ spec.p₃.2.val := fun h => spec.col₁₃ (Fin.eq_of_val_eq h)
  have h23c : spec.p₂.2.val ≠ spec.p₃.2.val := fun h => spec.col₂₃ (Fin.eq_of_val_eq h)
  unfold routeGridSpec routeFromOrdered
  dsimp only
  cases Nat.lt_or_ge spec.p₂.2.val spec.p₁.2.val with
  | inr h12 =>
    rw [iteTrue h12]
    cases Nat.lt_or_ge spec.p₃.2.val spec.p₂.2.val with
    | inr h23 =>
      rw [iteTrue h23]
      have h12' := Nat.lt_of_le_of_ne h12 h12c
      have h23' := Nat.lt_of_le_of_ne h23 h23c
      exact ⟨disjointLM spec.p₁ spec.p₂ spec.col₁₂ spec.row₂h,
             disjointLR spec.p₁ spec.p₂ spec.p₃ h12' h23' spec.col₁₃,
             disjointMR spec.p₂ spec.p₃ spec.col₂₃ spec.row₂h⟩
    | inl h32' =>
      rw [iteFalse (natNotLeOfGt h32')]
      cases Nat.lt_or_ge spec.p₃.2.val spec.p₁.2.val with
      | inr h13 =>
        rw [iteTrue h13]
        have h13' := Nat.lt_of_le_of_ne h13 h13c
        exact ⟨disjointLR spec.p₁ spec.p₃ spec.p₂ h13' h32' spec.col₁₂,
               disjointLM spec.p₁ spec.p₃ spec.col₁₃ spec.row₃h,
               fun v hv2 hv3 => disjointMR spec.p₃ spec.p₂ spec.col₂₃.symm spec.row₃h v hv3 hv2⟩
      | inl h31' =>
        rw [iteFalse (natNotLeOfGt h31')]
        have h12' := Nat.lt_of_le_of_ne h12 h12c
        exact ⟨fun v hv1 hv2 => disjointMR spec.p₁ spec.p₂ spec.col₁₂ spec.row₁h v hv1 hv2,
               fun v hv1 hv3 => disjointLM spec.p₃ spec.p₁ spec.col₁₃.symm spec.row₁h v hv3 hv1,
               fun v hv2 hv3 => disjointLR spec.p₃ spec.p₁ spec.p₂ h31' h12' spec.col₂₃.symm v hv3 hv2⟩
  | inl h21' =>
    rw [iteFalse (natNotLeOfGt h21')]
    cases Nat.lt_or_ge spec.p₃.2.val spec.p₁.2.val with
    | inr h13 =>
      rw [iteTrue h13]
      have h13' := Nat.lt_of_le_of_ne h13 h13c
      exact ⟨fun v hv1 hv2 => disjointLM spec.p₂ spec.p₁ spec.col₁₂.symm spec.row₁h v hv2 hv1,
             disjointMR spec.p₁ spec.p₃ spec.col₁₃ spec.row₁h,
             disjointLR spec.p₂ spec.p₁ spec.p₃ h21' h13' spec.col₂₃⟩
    | inl h31' =>
      rw [iteFalse (natNotLeOfGt h31')]
      cases Nat.lt_or_ge spec.p₃.2.val spec.p₂.2.val with
      | inr h23 =>
        rw [iteTrue h23]
        have h23' := Nat.lt_of_le_of_ne h23 h23c
        exact ⟨fun v hv1 hv2 => disjointLR spec.p₂ spec.p₃ spec.p₁ h23' h31' spec.col₁₂.symm v hv2 hv1,
               fun v hv1 hv3 => disjointMR spec.p₃ spec.p₁ spec.col₁₃.symm spec.row₃h v hv3 hv1,
               fun v hv2 hv3 => disjointLM spec.p₂ spec.p₃ spec.col₂₃ spec.row₃h v hv2 hv3⟩
      | inl h32' =>
        rw [iteFalse (natNotLeOfGt h32')]
        exact ⟨fun v hv1 hv2 => disjointMR spec.p₂ spec.p₁ spec.col₁₂.symm spec.row₂h v hv2 hv1,
               fun v hv1 hv3 => disjointLR spec.p₃ spec.p₂ spec.p₁ h32' h21' spec.col₁₃.symm v hv3 hv1,
               fun v hv2 hv3 => disjointLM spec.p₃ spec.p₂ spec.col₂₃.symm spec.row₂h v hv3 hv2⟩

/-- Number of classical local input bits per grid site (`8` bits). -/
abbrev siteInBits : Nat := 8

/-- Local per-site input bit encoding of `(spec, x₁, x₂, x₃)`. Outside `{p₁, p₂, p₃}`,
this encoding is strictly independent of `(x₁, x₂, x₃)`. -/
def encodeGridInput {L : Nat} (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) :
    GridSite L → Fin siteInBits → Bool :=
  fun v b =>
    let rg := routeGridSpec spec
    match b.val with
    | 0 => siteBeq v spec.p₁
    | 1 => siteBeq v spec.p₂
    | 2 => siteBeq v spec.p₃
    | 3 => (siteBeq v spec.p₁ && x₁) || (siteBeq v spec.p₂ && x₂) || (siteBeq v spec.p₃ && x₃)
    | 4 => siteBeq v rg.hub
    | 5 => rg.leg1.any (siteBeq v)
    | 6 => rg.leg2.any (siteBeq v)
    | _ => rg.leg3.any (siteBeq v)

theorem encodeGridInput_agree_outside_endpoints {L : Nat} (spec : ValidGridSpec L)
    (x₁ x₂ x₃ x₁' x₂' x₃' : Bool) (v : GridSite L) (b : Fin siteInBits)
    (hv1 : v ≠ spec.p₁) (hv2 : v ≠ spec.p₂) (hv3 : v ≠ spec.p₃) :
    encodeGridInput spec x₁ x₂ x₃ v b = encodeGridInput spec x₁' x₂' x₃' v b := by
  have e1 := (siteBeq_false_iff v spec.p₁).mpr hv1
  have e2 := (siteBeq_false_iff v spec.p₂).mpr hv2
  have e3 := (siteBeq_false_iff v spec.p₃).mpr hv3
  cases b with
  | mk bv hb =>
    match bv with
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 => rfl
    | 3 =>
      change ((siteBeq v spec.p₁ && x₁) || (siteBeq v spec.p₂ && x₂) || (siteBeq v spec.p₃ && x₃)) =
        ((siteBeq v spec.p₁ && x₁') || (siteBeq v spec.p₂ && x₂') || (siteBeq v spec.p₃ && x₃'))
      rw [e1, e2, e3]
      rfl
    | _ + 8 => rfl

theorem encodeGridInput_at_p₁ {L : Nat} (spec : ValidGridSpec L)
    (x₁ x₂ x₃ x₂' x₃' : Bool) (b : Fin siteInBits) :
    encodeGridInput spec x₁ x₂ x₃ spec.p₁ b = encodeGridInput spec x₁ x₂' x₃' spec.p₁ b := by
  have h12 : spec.p₁ ≠ spec.p₂ := fun heq => spec.col₁₂ (congrArg Prod.snd heq)
  have h13 : spec.p₁ ≠ spec.p₃ := fun heq => spec.col₁₃ (congrArg Prod.snd heq)
  have e2 := (siteBeq_false_iff spec.p₁ spec.p₂).mpr h12
  have e3 := (siteBeq_false_iff spec.p₁ spec.p₃).mpr h13
  cases b with
  | mk bv _ =>
    match bv with
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 => rfl
    | 3 =>
      change ((siteBeq spec.p₁ spec.p₁ && x₁) || (siteBeq spec.p₁ spec.p₂ && x₂) || (siteBeq spec.p₁ spec.p₃ && x₃)) =
        ((siteBeq spec.p₁ spec.p₁ && x₁) || (siteBeq spec.p₁ spec.p₂ && x₂') || (siteBeq spec.p₁ spec.p₃ && x₃'))
      rw [e2, e3]
      rfl
    | _ + 8 => rfl

theorem encodeGridInput_at_p₂ {L : Nat} (spec : ValidGridSpec L)
    (x₁ x₂ x₃ x₁' x₃' : Bool) (b : Fin siteInBits) :
    encodeGridInput spec x₁ x₂ x₃ spec.p₂ b = encodeGridInput spec x₁' x₂ x₃' spec.p₂ b := by
  have h21 : spec.p₂ ≠ spec.p₁ := fun heq => spec.col₁₂ (congrArg Prod.snd heq).symm
  have h23 : spec.p₂ ≠ spec.p₃ := fun heq => spec.col₂₃ (congrArg Prod.snd heq)
  have e1 := (siteBeq_false_iff spec.p₂ spec.p₁).mpr h21
  have e3 := (siteBeq_false_iff spec.p₂ spec.p₃).mpr h23
  cases b with
  | mk bv _ =>
    match bv with
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 => rfl
    | 3 =>
      change ((siteBeq spec.p₂ spec.p₁ && x₁) || (siteBeq spec.p₂ spec.p₂ && x₂) || (siteBeq spec.p₂ spec.p₃ && x₃)) =
        ((siteBeq spec.p₂ spec.p₁ && x₁') || (siteBeq spec.p₂ spec.p₂ && x₂) || (siteBeq spec.p₂ spec.p₃ && x₃'))
      rw [e1, e3]
      rfl
    | _ + 8 => rfl

theorem encodeGridInput_at_p₃ {L : Nat} (spec : ValidGridSpec L)
    (x₁ x₂ x₃ x₁' x₂' : Bool) (b : Fin siteInBits) :
    encodeGridInput spec x₁ x₂ x₃ spec.p₃ b = encodeGridInput spec x₁' x₂' x₃ spec.p₃ b := by
  have h31 : spec.p₃ ≠ spec.p₁ := fun heq => spec.col₁₃ (congrArg Prod.snd heq).symm
  have h32 : spec.p₃ ≠ spec.p₂ := fun heq => spec.col₂₃ (congrArg Prod.snd heq).symm
  have e1 := (siteBeq_false_iff spec.p₃ spec.p₁).mpr h31
  have e2 := (siteBeq_false_iff spec.p₃ spec.p₂).mpr h32
  cases b with
  | mk bv _ =>
    match bv with
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 => rfl
    | 3 =>
      change ((siteBeq spec.p₃ spec.p₁ && x₁) || (siteBeq spec.p₃ spec.p₂ && x₂) || (siteBeq spec.p₃ spec.p₃ && x₃)) =
        ((siteBeq spec.p₃ spec.p₁ && x₁') || (siteBeq spec.p₃ spec.p₂ && x₂') || (siteBeq spec.p₃ spec.p₃ && x₃))
      rw [e1, e2]
      rfl
    | _ + 8 => rfl

/-- XOR fold of a list of Booleans. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: rest => Bool.xor b (xorList rest)

/-- **BGK 2D-Grid Relation (`BGKRelation`):**
Checks whether a per-site 3-bit output map `out : GridSite L → Bool × Bool × Bool`
satisfies the Pauli-corrected Mermin–GHZ winning condition along the routed 3 paths of `spec`. -/
def BGKRelation {L : Nat} (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool)
    (out : GridSite L → Bool × Bool × Bool) : Bool :=
  let rg := routeGridSpec spec
  let s₁ := xorList (rg.leg1.map (fun v => (out v).1))
  let t₁ := xorList (rg.leg1.map (fun v => (out v).2.1))
  let s₂ := xorList (rg.leg2.map (fun v => (out v).1))
  let t₂ := xorList (rg.leg2.map (fun v => (out v).2.1))
  let s₃ := xorList (rg.leg3.map (fun v => (out v).1))
  let t₃ := xorList (rg.leg3.map (fun v => (out v).2.1))
  let hubOut := out rg.hub
  let y₁ := (out spec.p₁).1
  let y₂ := (out spec.p₂).1
  let y₃ := (out spec.p₃).1
  pauliGHZWin x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ hubOut.1 hubOut.2.1 hubOut.2.2

/-! ## Section 4: Grid Circuit Light-Cone Isolation & Exact Double-Counting Bound -/

/-- A depth-`d`, fan-in-`K` classical circuit operating on `L × L` grid sites (`8` input bits
and `3` output bits per site). -/
abbrev GridCircuit (L K d : Nat) := ClassicalCircuit (GridSite L × Fin siteInBits) K (GridSite L × Fin 3) d

/-- Evaluate a `GridCircuit L K d` on a per-site grid input. -/
def evalGrid {L K d : Nat} (C : GridCircuit L K d)
    (inp : GridSite L → Fin siteInBits → Bool) (v : GridSite L) : Bool × Bool × Bool :=
  let flat := fun p : GridSite L × Fin siteInBits => inp p.1 p.2
  (C.eval flat (v, ⟨0, by decide⟩), C.eval flat (v, ⟨1, by decide⟩), C.eval flat (v, ⟨2, by decide⟩))

/-- Backward light-cone list of grid sites influencing output site `v`. -/
def siteBackwardCone {L K d : Nat} (C : GridCircuit L K d) (v : GridSite L) : List (GridSite L) :=
  (finList 3).flatMap (fun b => (C.lightCone (v, b)).map Prod.fst)

theorem siteBackwardCone_length_le {L K d : Nat} (C : GridCircuit L K d) (v : GridSite L) :
    (siteBackwardCone C v).length ≤ 3 * K ^ d := by
  have hSub : ∀ b : Fin 3, ((C.lightCone (v, b)).map Prod.fst).length ≤ K ^ d := by
    intro b
    rw [listLengthMap]
    exact lightCone_length_le C (v, b)
  have hFlat := flatMap_length_le (fun b : Fin 3 => (C.lightCone (v, b)).map Prod.fst)
    (K ^ d) hSub (finList 3)
  change (siteBackwardCone C v).length ≤ (finList 3).length * K ^ d at hFlat
  rw [finList_length] at hFlat
  exact hFlat

theorem evalGrid_eq_of_agree_on_cone {L K d : Nat} (C : GridCircuit L K d) (v : GridSite L)
    (inp inp' : GridSite L → Fin siteInBits → Bool)
    (hAgree : ∀ u b, u ∈ siteBackwardCone C v → inp u b = inp' u b) :
    evalGrid C inp v = evalGrid C inp' v := by
  have hBit : ∀ b : Fin 3,
      C.eval (fun p => inp p.1 p.2) (v, b) =
      C.eval (fun p => inp' p.1 p.2) (v, b) := by
    intro b
    apply eval_eq_of_agree_on_lightCone C (v, b)
    intro p hp
    have hpSite : p.1 ∈ siteBackwardCone C v :=
      listMemFlatMapIntro (mem_finList b) (listMemMapIntro Prod.fst hp)
    exact hAgree p.1 p.2 hpSite
  exact mk_pair_eq (hBit ⟨0, by decide⟩) (mk_pair_eq (hBit ⟨1, by decide⟩) (hBit ⟨2, by decide⟩))

/-- **BGK Light-Cone Isolation Condition (`IsIsolated`):**
All sites in column `p_i.2` avoid endpoint `p_j` (`i ≠ j`), and all sites in `spec.hubRow`
avoid all three endpoints `p₁, p₂, p₃`. -/
def IsIsolated {L K d : Nat} (C : GridCircuit L K d) (spec : ValidGridSpec L) : Prop :=
  (∀ r : Fin L, spec.p₂ ∉ siteBackwardCone C (r, spec.p₁.2)) ∧
  (∀ r : Fin L, spec.p₃ ∉ siteBackwardCone C (r, spec.p₁.2)) ∧
  (∀ r : Fin L, spec.p₁ ∉ siteBackwardCone C (r, spec.p₂.2)) ∧
  (∀ r : Fin L, spec.p₃ ∉ siteBackwardCone C (r, spec.p₂.2)) ∧
  (∀ r : Fin L, spec.p₁ ∉ siteBackwardCone C (r, spec.p₃.2)) ∧
  (∀ r : Fin L, spec.p₂ ∉ siteBackwardCone C (r, spec.p₃.2)) ∧
  (∀ c : Fin L, spec.p₁ ∉ siteBackwardCone C (spec.hubRow, c)) ∧
  (∀ c : Fin L, spec.p₂ ∉ siteBackwardCone C (spec.hubRow, c)) ∧
  (∀ c : Fin L, spec.p₃ ∉ siteBackwardCone C (spec.hubRow, c))

/-- Under `IsIsolated C spec`, any site `w` avoiding `p₂` and `p₃` depends only on `x₁`. -/
theorem isolated_site_depends_only_on_player {L K d : Nat} (C : GridCircuit L K d)
    (spec : ValidGridSpec L) {w : GridSite L}
    (hAvoid₂ : spec.p₂ ∉ siteBackwardCone C w)
    (hAvoid₃ : spec.p₃ ∉ siteBackwardCone C w)
    (x₁ x₂ x₃ x₂' x₃' : Bool) :
    evalGrid C (encodeGridInput spec x₁ x₂ x₃) w =
    evalGrid C (encodeGridInput spec x₁ x₂' x₃') w := by
  apply evalGrid_eq_of_agree_on_cone
  intro u b hu
  cases h1b : siteBeq u spec.p₁
  · have h1 : u ≠ spec.p₁ := (siteBeq_false_iff u spec.p₁).mp h1b
    have h2 : u ≠ spec.p₂ := fun heq => hAvoid₂ (heq ▸ hu)
    have h3 : u ≠ spec.p₃ := fun heq => hAvoid₃ (heq ▸ hu)
    exact encodeGridInput_agree_outside_endpoints spec x₁ x₂ x₃ x₁ x₂' x₃' u b h1 h2 h3
  · have h1 : u = spec.p₁ := (siteBeq_eq_true_iff u spec.p₁).mp h1b
    subst h1
    exact encodeGridInput_at_p₁ spec x₁ x₂ x₃ x₂' x₃' b

theorem isolated_site_depends_only_on_p₂ {L K d : Nat} (C : GridCircuit L K d)
    (spec : ValidGridSpec L) {w : GridSite L}
    (hAvoid₁ : spec.p₁ ∉ siteBackwardCone C w)
    (hAvoid₃ : spec.p₃ ∉ siteBackwardCone C w)
    (x₁ x₂ x₃ x₁' x₃' : Bool) :
    evalGrid C (encodeGridInput spec x₁ x₂ x₃) w =
    evalGrid C (encodeGridInput spec x₁' x₂ x₃') w := by
  apply evalGrid_eq_of_agree_on_cone
  intro u b hu
  cases h2b : siteBeq u spec.p₂
  · have h2 : u ≠ spec.p₂ := (siteBeq_false_iff u spec.p₂).mp h2b
    have h1 : u ≠ spec.p₁ := fun heq => hAvoid₁ (heq ▸ hu)
    have h3 : u ≠ spec.p₃ := fun heq => hAvoid₃ (heq ▸ hu)
    exact encodeGridInput_agree_outside_endpoints spec x₁ x₂ x₃ x₁' x₂ x₃' u b h1 h2 h3
  · have h2 : u = spec.p₂ := (siteBeq_eq_true_iff u spec.p₂).mp h2b
    subst h2
    exact encodeGridInput_at_p₂ spec x₁ x₂ x₃ x₁' x₃' b

theorem isolated_site_depends_only_on_p₃ {L K d : Nat} (C : GridCircuit L K d)
    (spec : ValidGridSpec L) {w : GridSite L}
    (hAvoid₁ : spec.p₁ ∉ siteBackwardCone C w)
    (hAvoid₂ : spec.p₂ ∉ siteBackwardCone C w)
    (x₁ x₂ x₃ x₁' x₂' : Bool) :
    evalGrid C (encodeGridInput spec x₁ x₂ x₃) w =
    evalGrid C (encodeGridInput spec x₁' x₂' x₃) w := by
  apply evalGrid_eq_of_agree_on_cone
  intro u b hu
  cases h3b : siteBeq u spec.p₃
  · have h3 : u ≠ spec.p₃ := (siteBeq_false_iff u spec.p₃).mp h3b
    have h1 : u ≠ spec.p₁ := fun heq => hAvoid₁ (heq ▸ hu)
    have h2 : u ≠ spec.p₂ := fun heq => hAvoid₂ (heq ▸ hu)
    exact encodeGridInput_agree_outside_endpoints spec x₁ x₂ x₃ x₁' x₂' x₃ u b h1 h2 h3
  · have h3 : u = spec.p₃ := (siteBeq_eq_true_iff u spec.p₃).mp h3b
    subst h3
    exact encodeGridInput_at_p₃ spec x₁ x₂ x₃ x₁' x₂' b

theorem isolated_site_constant {L K d : Nat} (C : GridCircuit L K d)
    (spec : ValidGridSpec L) {w : GridSite L}
    (hAvoid₁ : spec.p₁ ∉ siteBackwardCone C w)
    (hAvoid₂ : spec.p₂ ∉ siteBackwardCone C w)
    (hAvoid₃ : spec.p₃ ∉ siteBackwardCone C w)
    (x₁ x₂ x₃ x₁' x₂' x₃' : Bool) :
    evalGrid C (encodeGridInput spec x₁ x₂ x₃) w =
    evalGrid C (encodeGridInput spec x₁' x₂' x₃') w := by
  apply evalGrid_eq_of_agree_on_cone
  intro u b hu
  exact encodeGridInput_agree_outside_endpoints spec x₁ x₂ x₃ x₁' x₂' x₃' u b
    (fun heq => hAvoid₁ (heq ▸ hu))
    (fun heq => hAvoid₂ (heq ▸ hu))
    (fun heq => hAvoid₃ (heq ▸ hu))

/-- **Core Isolation Bound (`isolated_spec_wins_at_most_three`):**
Any circuit isolated on `spec` wins `BGKRelation` on at most `3` of the `4` promise triples. -/
theorem isolated_spec_wins_at_most_three {L K d : Nat} (C : GridCircuit L K d)
    (spec : ValidGridSpec L) (hIso : IsIsolated C spec) :
    (listFilter (fun t =>
      BGKRelation spec t.1 t.2.1 t.2.2
        (evalGrid C (encodeGridInput spec t.1 t.2.1 t.2.2))) ghzPromiseTriples).length ≤ 3 := by
  obtain ⟨hc12, hc13, hc21, hc23, hc31, hc32, hhr1, hhr2, hhr3⟩ := hIso
  have hGeom := routeGridSpec_leg_geom spec
  let rg := routeGridSpec spec
  have hHubRow : rg.hub.1 = spec.hubRow := by
    unfold rg routeGridSpec routeFromOrdered
    dsimp only
    split
    · split <;> (try split) <;> rfl
    · split <;> (try split) <;> rfl
  let outAt : Bool → Bool → Bool → GridSite L → Bool × Bool × Bool :=
    fun x₁ x₂ x₃ => evalGrid C (encodeGridInput spec x₁ x₂ x₃)
  have hLeg1 : ∀ x₁ x₂ x₃,
      (rg.leg1.map (fun v => (outAt x₁ x₂ x₃ v).1) =
       rg.leg1.map (fun v => (outAt x₁ false false v).1)) ∧
      (rg.leg1.map (fun v => (outAt x₁ x₂ x₃ v).2.1) =
       rg.leg1.map (fun v => (outAt x₁ false false v).2.1)) := by
    intro x₁ x₂ x₃
    have hPt : ∀ v ∈ rg.leg1, outAt x₁ x₂ x₃ v = outAt x₁ false false v := by
      intro v hv
      have hG := (hGeom.1 v hv).1
      cases hG with
      | inl hCol =>
        have hvEq : v = (v.1, spec.p₁.2) := mk_pair_eq rfl hCol
        rw [hvEq]
        exact isolated_site_depends_only_on_player C spec (hc12 v.1) (hc13 v.1) x₁ x₂ x₃ false false
      | inr hRow =>
        have hvEq : v = (spec.hubRow, v.2) := mk_pair_eq hRow rfl
        rw [hvEq]
        exact isolated_site_depends_only_on_player C spec (hhr2 v.2) (hhr3 v.2) x₁ x₂ x₃ false false
    exact ⟨listMapCongr _ (fun v hv => congrArg Prod.fst (hPt v hv)),
           listMapCongr _ (fun v hv => congrArg (fun p => p.2.1) (hPt v hv))⟩
  have hLeg2 : ∀ x₁ x₂ x₃,
      (rg.leg2.map (fun v => (outAt x₁ x₂ x₃ v).1) =
       rg.leg2.map (fun v => (outAt false x₂ false v).1)) ∧
      (rg.leg2.map (fun v => (outAt x₁ x₂ x₃ v).2.1) =
       rg.leg2.map (fun v => (outAt false x₂ false v).2.1)) := by
    intro x₁ x₂ x₃
    have hPt : ∀ v ∈ rg.leg2, outAt x₁ x₂ x₃ v = outAt false x₂ false v := by
      intro v hv
      have hG := (hGeom.2.1 v hv).1
      cases hG with
      | inl hCol =>
        have hvEq : v = (v.1, spec.p₂.2) := mk_pair_eq rfl hCol
        rw [hvEq]
        exact isolated_site_depends_only_on_p₂ C spec (hc21 v.1) (hc23 v.1) x₁ x₂ x₃ false false
      | inr hRow =>
        have hvEq : v = (spec.hubRow, v.2) := mk_pair_eq hRow rfl
        rw [hvEq]
        exact isolated_site_depends_only_on_p₂ C spec (hhr1 v.2) (hhr3 v.2) x₁ x₂ x₃ false false
    exact ⟨listMapCongr _ (fun v hv => congrArg Prod.fst (hPt v hv)),
           listMapCongr _ (fun v hv => congrArg (fun p => p.2.1) (hPt v hv))⟩
  have hLeg3 : ∀ x₁ x₂ x₃,
      (rg.leg3.map (fun v => (outAt x₁ x₂ x₃ v).1) =
       rg.leg3.map (fun v => (outAt false false x₃ v).1)) ∧
      (rg.leg3.map (fun v => (outAt x₁ x₂ x₃ v).2.1) =
       rg.leg3.map (fun v => (outAt false false x₃ v).2.1)) := by
    intro x₁ x₂ x₃
    have hPt : ∀ v ∈ rg.leg3, outAt x₁ x₂ x₃ v = outAt false false x₃ v := by
      intro v hv
      have hG := (hGeom.2.2 v hv).1
      cases hG with
      | inl hCol =>
        have hvEq : v = (v.1, spec.p₃.2) := mk_pair_eq rfl hCol
        rw [hvEq]
        exact isolated_site_depends_only_on_p₃ C spec (hc31 v.1) (hc32 v.1) x₁ x₂ x₃ false false
      | inr hRow =>
        have hvEq : v = (spec.hubRow, v.2) := mk_pair_eq hRow rfl
        rw [hvEq]
        exact isolated_site_depends_only_on_p₃ C spec (hhr1 v.2) (hhr2 v.2) x₁ x₂ x₃ false false
    exact ⟨listMapCongr _ (fun v hv => congrArg Prod.fst (hPt v hv)),
           listMapCongr _ (fun v hv => congrArg (fun p => p.2.1) (hPt v hv))⟩
  have hP1 : ∀ x₁ x₂ x₃, (outAt x₁ x₂ x₃ spec.p₁).1 = (outAt x₁ false false spec.p₁).1 := by
    intro x₁ x₂ x₃
    have hEq := isolated_site_depends_only_on_player C spec
      (hc12 spec.p₁.1) (hc13 spec.p₁.1) x₁ x₂ x₃ false false
    exact congrArg Prod.fst hEq
  have hP2 : ∀ x₁ x₂ x₃, (outAt x₁ x₂ x₃ spec.p₂).1 = (outAt false x₂ false spec.p₂).1 := by
    intro x₁ x₂ x₃
    have hEq := isolated_site_depends_only_on_p₂ C spec
      (hc21 spec.p₂.1) (hc23 spec.p₂.1) x₁ x₂ x₃ false false
    exact congrArg Prod.fst hEq
  have hP3 : ∀ x₁ x₂ x₃, (outAt x₁ x₂ x₃ spec.p₃).1 = (outAt false false x₃ spec.p₃).1 := by
    intro x₁ x₂ x₃
    have hEq := isolated_site_depends_only_on_p₃ C spec
      (hc31 spec.p₃.1) (hc32 spec.p₃.1) x₁ x₂ x₃ false false
    exact congrArg Prod.fst hEq
  have hHub : ∀ x₁ x₂ x₃, outAt x₁ x₂ x₃ rg.hub = outAt false false false rg.hub := by
    intro x₁ x₂ x₃
    have hvEq : rg.hub = (spec.hubRow, rg.hub.2) := mk_pair_eq hHubRow rfl
    rw [hvEq]
    exact isolated_site_constant C spec (hhr1 rg.hub.2) (hhr2 rg.hub.2) (hhr3 rg.hub.2)
      x₁ x₂ x₃ false false false
  let y₁Fn := fun x => (outAt x false false spec.p₁).1
  let y₂Fn := fun x => (outAt false x false spec.p₂).1
  let y₃Fn := fun x => (outAt false false x spec.p₃).1
  let s₁Fn := fun x => xorList (rg.leg1.map (fun v => (outAt x false false v).1))
  let t₁Fn := fun x => xorList (rg.leg1.map (fun v => (outAt x false false v).2.1))
  let s₂Fn := fun x => xorList (rg.leg2.map (fun v => (outAt false x false v).1))
  let t₂Fn := fun x => xorList (rg.leg2.map (fun v => (outAt false x false v).2.1))
  let s₃Fn := fun x => xorList (rg.leg3.map (fun v => (outAt false false x v).1))
  let t₃Fn := fun x => xorList (rg.leg3.map (fun v => (outAt false false x v).2.1))
  let hConst := outAt false false false rg.hub
  have hEqFilt : listFilter (fun t =>
      BGKRelation spec t.1 t.2.1 t.2.2 (evalGrid C (encodeGridInput spec t.1 t.2.1 t.2.2)))
      ghzPromiseTriples =
      listFilter (fun p => pauliGHZWin p.1 p.2.1 p.2.2
        (y₁Fn p.1) (y₂Fn p.2.1) (y₃Fn p.2.2)
        (s₁Fn p.1) (s₂Fn p.2.1) (s₃Fn p.2.2)
        (t₁Fn p.1) (t₂Fn p.2.1) (t₃Fn p.2.2) hConst.1 hConst.2.1 hConst.2.2)
      ghzPromiseTriples := by
    refine listFilterCongr ghzPromiseTriples (fun p _ => ?_)
    change pauliGHZWin p.1 p.2.1 p.2.2
      (outAt p.1 p.2.1 p.2.2 spec.p₁).1
      (outAt p.1 p.2.1 p.2.2 spec.p₂).1
      (outAt p.1 p.2.1 p.2.2 spec.p₃).1
      (xorList (rg.leg1.map (fun v => (outAt p.1 p.2.1 p.2.2 v).1)))
      (xorList (rg.leg2.map (fun v => (outAt p.1 p.2.1 p.2.2 v).1)))
      (xorList (rg.leg3.map (fun v => (outAt p.1 p.2.1 p.2.2 v).1)))
      (xorList (rg.leg1.map (fun v => (outAt p.1 p.2.1 p.2.2 v).2.1)))
      (xorList (rg.leg2.map (fun v => (outAt p.1 p.2.1 p.2.2 v).2.1)))
      (xorList (rg.leg3.map (fun v => (outAt p.1 p.2.1 p.2.2 v).2.1)))
      (outAt p.1 p.2.1 p.2.2 rg.hub).1
      (outAt p.1 p.2.1 p.2.2 rg.hub).2.1
      (outAt p.1 p.2.1 p.2.2 rg.hub).2.2 = _
    rw [(hLeg1 p.1 p.2.1 p.2.2).1, (hLeg1 p.1 p.2.1 p.2.2).2,
        (hLeg2 p.1 p.2.1 p.2.2).1, (hLeg2 p.1 p.2.1 p.2.2).2,
        (hLeg3 p.1 p.2.1 p.2.2).1, (hLeg3 p.1 p.2.1 p.2.2).2,
        hP1 p.1 p.2.1 p.2.2, hP2 p.1 p.2.1 p.2.2, hP3 p.1 p.2.1 p.2.2]
    have hh := hHub p.1 p.2.1 p.2.2
    change pauliGHZWin p.1 p.2.1 p.2.2 (y₁Fn p.1) (y₂Fn p.2.1) (y₃Fn p.2.2)
      (s₁Fn p.1) (s₂Fn p.2.1) (s₃Fn p.2.2) (t₁Fn p.1) (t₂Fn p.2.1) (t₃Fn p.2.2)
      (outAt p.1 p.2.1 p.2.2 rg.hub).1 (outAt p.1 p.2.1 p.2.2 rg.hub).2.1
      (outAt p.1 p.2.1 p.2.2 rg.hub).2.2 = _
    rw [hh]
  rw [hEqFilt]
  exact ghz_pauli_framed_local_bound y₁Fn y₂Fn y₃Fn s₁Fn s₂Fn s₃Fn t₁Fn t₂Fn t₃Fn
    hConst.1 hConst.2.1 hConst.2.2

/-- 7-coordinate canonical key of a `ValidGridSpec L`. -/
abbrev Tuple7 (L : Nat) := Fin L × Fin L × Fin L × Fin L × Fin L × Fin L × Fin L

def specToTuple7 {L : Nat} (spec : ValidGridSpec L) : Tuple7 L :=
  (spec.p₁.1, spec.p₁.2, spec.p₂.1, spec.p₂.2, spec.p₃.1, spec.p₃.2, spec.hubRow)

theorem specToTuple7_inj {L : Nat} (s₁ s₂ : ValidGridSpec L)
    (hEq : specToTuple7 s₁ = specToTuple7 s₂) : s₁ = s₂ := by
  cases s₁ with
  | mk p1a p2a p3a ha _ _ _ _ _ _ _ _ _ =>
  cases s₂ with
  | mk p1b p2b p3b hb _ _ _ _ _ _ _ _ _ =>
  cases p1a with | mk r1a c1a =>
  cases p2a with | mk r2a c2a =>
  cases p3a with | mk r3a c3a =>
  cases p1b with | mk r1b c1b =>
  cases p2b with | mk r2b c2b =>
  cases p3b with | mk r3b c3b =>
  have hr1 : r1a = r1b := congrArg Prod.fst hEq
  have hc1 : c1a = c1b := congrArg (fun x => x.2.1) hEq
  have hr2 : r2a = r2b := congrArg (fun x => x.2.2.1) hEq
  have hc2 : c2a = c2b := congrArg (fun x => x.2.2.2.1) hEq
  have hr3 : r3a = r3b := congrArg (fun x => x.2.2.2.2.1) hEq
  have hc3 : c3a = c3b := congrArg (fun x => x.2.2.2.2.2.1) hEq
  have hh  : ha  = hb  := congrArg (fun x => x.2.2.2.2.2.2) hEq
  subst hr1; subst hc1; subst hr2; subst hc2; subst hr3; subst hc3; subst hh
  rfl

/-- Exhaustive list of all valid 7-tuples `(r₁, c₁, r₂, c₂, r₃, c₃, h)`. -/
def allValidTuples (L : Nat) : List (Tuple7 L) :=
  (finList L).flatMap fun c₁ =>
  (listFilter (fun c₂ => [c₁].all (fun b => !finBeq c₂ b)) (finList L)).flatMap fun c₂ =>
  (listFilter (fun c₃ => [c₁, c₂].all (fun b => !finBeq c₃ b)) (finList L)).flatMap fun c₃ =>
  (finList L).flatMap fun r₁ =>
  (listFilter (fun r₂ => [r₁].all (fun b => !finBeq r₂ b)) (finList L)).flatMap fun r₂ =>
  (listFilter (fun r₃ => [r₁, r₂].all (fun b => !finBeq r₃ b)) (finList L)).flatMap fun r₃ =>
  (listFilter (fun h => [r₁, r₂, r₃].all (fun b => !finBeq h b)) (finList L)).map fun h =>
    (r₁, c₁, r₂, c₂, r₃, c₃, h)

theorem mem_allValidTuples_of_spec {L : Nat} (spec : ValidGridSpec L) :
    specToTuple7 spec ∈ allValidTuples L := by
  have finMem : ∀ a : Fin L, a ∈ finList L := mem_finList
  have finNe : ∀ {a b : Fin L}, a ≠ b → (!finBeq a b) = true := by
    intro a b hne
    rw [(finBeq_false_iff a b).mpr hne]
    rfl
  unfold allValidTuples
  refine listMemFlatMapIntro (finMem spec.p₁.2) ?_
  refine listMemFlatMapIntro (listMemFilterIntro (finMem spec.p₂.2) ?_) ?_
  · apply listAllTrueIntro
    intro b hb
    cases hb with
    | head _ => exact finNe spec.col₁₂.symm
    | tail _ hn => nomatch hn
  refine listMemFlatMapIntro (listMemFilterIntro (finMem spec.p₃.2) ?_) ?_
  · apply listAllTrueIntro
    intro b hb
    cases hb with
    | head _ => exact finNe spec.col₁₃.symm
    | tail _ hb2 =>
      cases hb2 with
      | head _ => exact finNe spec.col₂₃.symm
      | tail _ hn => nomatch hn
  refine listMemFlatMapIntro (finMem spec.p₁.1) ?_
  refine listMemFlatMapIntro (listMemFilterIntro (finMem spec.p₂.1) ?_) ?_
  · apply listAllTrueIntro
    intro b hb
    cases hb with
    | head _ => exact finNe spec.row₁₂.symm
    | tail _ hn => nomatch hn
  refine listMemFlatMapIntro (listMemFilterIntro (finMem spec.p₃.1) ?_) ?_
  · apply listAllTrueIntro
    intro b hb
    cases hb with
    | head _ => exact finNe spec.row₁₃.symm
    | tail _ hb2 =>
      cases hb2 with
      | head _ => exact finNe spec.row₂₃.symm
      | tail _ hn => nomatch hn
  refine listMemMapIntro _ (listMemFilterIntro (finMem spec.hubRow) ?_)
  apply listAllTrueIntro
  intro b hb
  cases hb with
  | head _ => exact finNe spec.row₁h.symm
  | tail _ hb2 =>
    cases hb2 with
    | head _ => exact finNe spec.row₂h.symm
    | tail _ hb3 =>
      cases hb3 with
      | head _ => exact finNe spec.row₃h.symm
      | tail _ hn => nomatch hn

def guardFalse {α : Type} (p : Bool) (k : p = false → Option α) : Option α :=
  match p with
  | true => none
  | false => k rfl

theorem guardFalse_eq {α : Type} {p : Bool} (hp : p = false) (k : p = false → Option α) :
    guardFalse p k = k hp := by
  subst hp
  rfl

/-- Convert a valid 7-tuple to a `ValidGridSpec L` if all 9 inequalities hold (`Bool`-branched, `0` axioms). -/
def tupleToValidSpec? {L : Nat} (t : Tuple7 L) : Option (ValidGridSpec L) :=
  let (r₁, c₁, r₂, c₂, r₃, c₃, h) := t
  guardFalse (finBeq c₁ c₂) fun hc12 =>
  guardFalse (finBeq c₁ c₃) fun hc13 =>
  guardFalse (finBeq c₂ c₃) fun hc23 =>
  guardFalse (finBeq r₁ r₂) fun hr12 =>
  guardFalse (finBeq r₁ r₃) fun hr13 =>
  guardFalse (finBeq r₂ r₃) fun hr23 =>
  guardFalse (finBeq r₁ h)  fun hr1h =>
  guardFalse (finBeq r₂ h)  fun hr2h =>
  guardFalse (finBeq r₃ h)  fun hr3h =>
    some ⟨(r₁, c₁), (r₂, c₂), (r₃, c₃), h,
      (finBeq_false_iff c₁ c₂).mp hc12,
      (finBeq_false_iff c₁ c₃).mp hc13,
      (finBeq_false_iff c₂ c₃).mp hc23,
      (finBeq_false_iff r₁ r₂).mp hr12,
      (finBeq_false_iff r₁ r₃).mp hr13,
      (finBeq_false_iff r₂ r₃).mp hr23,
      (finBeq_false_iff r₁ h).mp hr1h,
      (finBeq_false_iff r₂ h).mp hr2h,
      (finBeq_false_iff r₃ h).mp hr3h⟩

/-- Exhaustive duplicate-free list of all `ValidGridSpec L`. -/
def allValidSpecs (L : Nat) : List (ValidGridSpec L) :=
  (allValidTuples L).filterMap tupleToValidSpec?

theorem allValidTuples_valid {L : Nat} {t : Tuple7 L} (ht : t ∈ allValidTuples L) :
    ∃ spec : ValidGridSpec L, tupleToValidSpec? t = some spec ∧ specToTuple7 spec = t := by
  have finNeOf : ∀ {a b : Fin L}, (!finBeq a b) = true → finBeq b a = false := by
    intro a b hb
    have hne : a ≠ b := fun heq => by
      have ht0 : finBeq a b = true := (finBeq_eq_true_iff a b).mpr heq
      rw [ht0] at hb
      exact Bool.noConfusion hb
    exact (finBeq_false_iff b a).mpr (fun h => hne h.symm)
  unfold allValidTuples at ht
  obtain ⟨c₁, _, ht1⟩ := listMemFlatMapElim ht
  obtain ⟨c₂, hc₂, ht2⟩ := listMemFlatMapElim ht1
  obtain ⟨c₃, hc₃, ht3⟩ := listMemFlatMapElim ht2
  obtain ⟨r₁, _, ht4⟩ := listMemFlatMapElim ht3
  obtain ⟨r₂, hr₂, ht5⟩ := listMemFlatMapElim ht4
  obtain ⟨r₃, hr₃, ht6⟩ := listMemFlatMapElim ht5
  obtain ⟨h, hh, hEqT⟩ := listMemMapElim _ ht6
  subst hEqT
  have hc12 : finBeq c₁ c₂ = false := finNeOf (listAllTrueElim (listMemFilterElim hc₂).2 c₁ (.head _))
  have hc13 : finBeq c₁ c₃ = false := finNeOf (listAllTrueElim (listMemFilterElim hc₃).2 c₁ (.head _))
  have hc23 : finBeq c₂ c₃ = false := finNeOf (listAllTrueElim (listMemFilterElim hc₃).2 c₂ (.tail _ (.head _)))
  have hr12 : finBeq r₁ r₂ = false := finNeOf (listAllTrueElim (listMemFilterElim hr₂).2 r₁ (.head _))
  have hr13 : finBeq r₁ r₃ = false := finNeOf (listAllTrueElim (listMemFilterElim hr₃).2 r₁ (.head _))
  have hr23 : finBeq r₂ r₃ = false := finNeOf (listAllTrueElim (listMemFilterElim hr₃).2 r₂ (.tail _ (.head _)))
  have hr1h : finBeq r₁ h = false := finNeOf (listAllTrueElim (listMemFilterElim hh).2 r₁ (.head _))
  have hr2h : finBeq r₂ h = false := finNeOf (listAllTrueElim (listMemFilterElim hh).2 r₂ (.tail _ (.head _)))
  have hr3h : finBeq r₃ h = false := finNeOf (listAllTrueElim (listMemFilterElim hh).2 r₃ (.tail _ (.tail _ (.head _))))
  refine ⟨⟨(r₁, c₁), (r₂, c₂), (r₃, c₃), h,
    (finBeq_false_iff c₁ c₂).mp hc12, (finBeq_false_iff c₁ c₃).mp hc13, (finBeq_false_iff c₂ c₃).mp hc23,
    (finBeq_false_iff r₁ r₂).mp hr12, (finBeq_false_iff r₁ r₃).mp hr13, (finBeq_false_iff r₂ r₃).mp hr23,
    (finBeq_false_iff r₁ h).mp hr1h, (finBeq_false_iff r₂ h).mp hr2h, (finBeq_false_iff r₃ h).mp hr3h⟩, ?_, rfl⟩
  unfold tupleToValidSpec?
  dsimp only
  rw [guardFalse_eq hc12, guardFalse_eq hc13, guardFalse_eq hc23,
      guardFalse_eq hr12, guardFalse_eq hr13, guardFalse_eq hr23,
      guardFalse_eq hr1h, guardFalse_eq hr2h, guardFalse_eq hr3h]

theorem filterMap_map_all_some {α β : Type} (f : α → Option β) (g : β → α)
    (xs : List α) (hAll : ∀ a ∈ xs, ∃ b, f a = some b ∧ g b = a) :
    (xs.filterMap f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨b, hfb, hgb⟩ := hAll a (.head _)
    have ih' := ih (fun z hz => hAll z (.tail _ hz))
    change ((match f a with | none => rest.filterMap f | some b' => b' :: rest.filterMap f).map g) = a :: rest
    rw [hfb]
    exact mk_cons_eq hgb ih'

theorem allValidSpecs_map_specToTuple7 (L : Nat) :
    (allValidSpecs L).map specToTuple7 = allValidTuples L :=
  filterMap_map_all_some tupleToValidSpec? specToTuple7 (allValidTuples L)
    (fun _ ht => allValidTuples_valid ht)

theorem mem_allValidSpecs {L : Nat} (spec : ValidGridSpec L) : spec ∈ allValidSpecs L := by
  have ht : specToTuple7 spec ∈ allValidTuples L := mem_allValidTuples_of_spec spec
  rw [← allValidSpecs_map_specToTuple7 L] at ht
  obtain ⟨spec', hs', hEq⟩ := listMemMapElim specToTuple7 ht
  exact (specToTuple7_inj spec' spec hEq) ▸ hs'

theorem distinct_allValidTuples (L : Nat) : Distinct (allValidTuples L) := by
  have hFR := distinct_finList L
  unfold allValidTuples
  refine distinct_flatMap_of_inj _ (fun c₁ => ?_) (fun a₁ a₂ t h1 h2 => ?_) hFR
  · refine distinct_flatMap_of_inj _ (fun c₂ => ?_) (fun a₁ a₂ t h1 h2 => ?_) (distinct_filter _ hFR)
    · refine distinct_flatMap_of_inj _ (fun c₃ => ?_) (fun a₁ a₂ t h1 h2 => ?_) (distinct_filter _ hFR)
      · refine distinct_flatMap_of_inj _ (fun r₁ => ?_) (fun a₁ a₂ t h1 h2 => ?_) hFR
        · refine distinct_flatMap_of_inj _ (fun r₂ => ?_) (fun a₁ a₂ t h1 h2 => ?_) (distinct_filter _ hFR)
          · refine distinct_flatMap_of_inj _ (fun r₃ => ?_) (fun a₁ a₂ t h1 h2 => ?_) (distinct_filter _ hFR)
            · exact distinct_map_of_inj _ (fun x₁ x₂ hx => congrArg (fun t => t.2.2.2.2.2.2) hx)
                (distinct_filter _ hFR)
            · obtain ⟨h₁, _, ht1⟩ := listMemMapElim _ h1
              obtain ⟨h₂, _, ht2⟩ := listMemMapElim _ h2
              have : (r₁, c₁, r₂, c₂, a₁, c₃, h₁) = (r₁, c₁, r₂, c₂, a₂, c₃, h₂) := ht1.trans ht2.symm
              exact congrArg (fun t => t.2.2.2.2.1) this
          · obtain ⟨_, _, h1'⟩ := listMemFlatMapElim h1
            obtain ⟨_, _, h2'⟩ := listMemFlatMapElim h2
            obtain ⟨_, _, h1''⟩ := listMemMapElim _ h1'
            obtain ⟨_, _, h2''⟩ := listMemMapElim _ h2'
            exact congrArg (fun t => t.2.2.1) (h1''.trans h2''.symm)
        · obtain ⟨_, _, h1a⟩ := listMemFlatMapElim h1
          obtain ⟨_, _, h2a⟩ := listMemFlatMapElim h2
          obtain ⟨_, _, h1b⟩ := listMemFlatMapElim h1a
          obtain ⟨_, _, h2b⟩ := listMemFlatMapElim h2a
          obtain ⟨_, _, h1c⟩ := listMemMapElim _ h1b
          obtain ⟨_, _, h2c⟩ := listMemMapElim _ h2b
          exact congrArg Prod.fst (h1c.trans h2c.symm)
      · obtain ⟨_, _, h1a⟩ := listMemFlatMapElim h1
        obtain ⟨_, _, h2a⟩ := listMemFlatMapElim h2
        obtain ⟨_, _, h1b⟩ := listMemFlatMapElim h1a
        obtain ⟨_, _, h2b⟩ := listMemFlatMapElim h2a
        obtain ⟨_, _, h1c⟩ := listMemFlatMapElim h1b
        obtain ⟨_, _, h2c⟩ := listMemFlatMapElim h2b
        obtain ⟨_, _, h1d⟩ := listMemMapElim _ h1c
        obtain ⟨_, _, h2d⟩ := listMemMapElim _ h2c
        exact congrArg (fun t => t.2.2.2.2.2.1) (h1d.trans h2d.symm)
    · obtain ⟨_, _, h1a⟩ := listMemFlatMapElim h1
      obtain ⟨_, _, h2a⟩ := listMemFlatMapElim h2
      obtain ⟨_, _, h1b⟩ := listMemFlatMapElim h1a
      obtain ⟨_, _, h2b⟩ := listMemFlatMapElim h2a
      obtain ⟨_, _, h1c⟩ := listMemFlatMapElim h1b
      obtain ⟨_, _, h2c⟩ := listMemFlatMapElim h2b
      obtain ⟨_, _, h1d⟩ := listMemFlatMapElim h1c
      obtain ⟨_, _, h2d⟩ := listMemFlatMapElim h2c
      obtain ⟨_, _, h1e⟩ := listMemMapElim _ h1d
      obtain ⟨_, _, h2e⟩ := listMemMapElim _ h2d
      exact congrArg (fun t => t.2.2.2.1) (h1e.trans h2e.symm)
  · obtain ⟨_, _, h1a⟩ := listMemFlatMapElim h1
    obtain ⟨_, _, h2a⟩ := listMemFlatMapElim h2
    obtain ⟨_, _, h1b⟩ := listMemFlatMapElim h1a
    obtain ⟨_, _, h2b⟩ := listMemFlatMapElim h2a
    obtain ⟨_, _, h1c⟩ := listMemFlatMapElim h1b
    obtain ⟨_, _, h2c⟩ := listMemFlatMapElim h2b
    obtain ⟨_, _, h1d⟩ := listMemFlatMapElim h1c
    obtain ⟨_, _, h2d⟩ := listMemFlatMapElim h2c
    obtain ⟨_, _, h1e⟩ := listMemFlatMapElim h1d
    obtain ⟨_, _, h2e⟩ := listMemFlatMapElim h2d
    obtain ⟨_, _, h1f⟩ := listMemMapElim _ h1e
    obtain ⟨_, _, h2f⟩ := listMemMapElim _ h2e
    exact congrArg (fun t => t.2.1) (h1f.trans h2f.symm)

theorem distinct_allValidSpecs (L : Nat) : Distinct (allValidSpecs L) := by
  apply distinct_of_map_distinct specToTuple7
  rw [allValidSpecs_map_specToTuple7]
  exact distinct_allValidTuples L

/-- Exact count of all valid grid specifications: `L² (L-1)² (L-2)² (L-3)`. -/
theorem allValidSpecs_length (L : Nat) :
    (allValidSpecs L).length = L * L * (L - 1) * (L - 1) * (L - 2) * (L - 2) * (L - 3) := by
  have hMap := allValidSpecs_map_specToTuple7 L
  have hLenEq : (allValidSpecs L).length = (allValidTuples L).length := by
    rw [← listLengthMap specToTuple7, hMap]
  rw [hLenEq]
  have hFR := distinct_finList L
  have hFRLen : (finList L).length = L := finList_length L
  have finMem : ∀ a : Fin L, a ∈ finList L := mem_finList
  have finNe : ∀ {a b : Fin L}, (!finBeq a b) = true → a ≠ b := by
    intro a b hb heq
    rw [(finBeq_eq_true_iff a b).mpr heq] at hb
    exact Bool.noConfusion hb
  have len1 : ∀ a : Fin L,
      (listFilter (fun x => [a].all (fun b => !finBeq x b)) (finList L)).length = L - 1 := by
    intro a
    have hd1 : Distinct [a] := by
      refine ⟨(fun hm => nomatch hm), True.intro⟩
    have h := filter_remove_banned_list_length finBeq finBeq_eq_true_iff [a] (finList L)
      hFR hd1 (fun b hb => by
        cases hb with | head _ => exact finMem a | tail _ hn => nomatch hn)
    rw [hFRLen] at h
    change (listFilter (fun x => [a].all (fun b => !finBeq x b)) (finList L)).length + 1 = L at h
    exact natEqSubOfAddEq h
  have len2 : ∀ a b : Fin L, a ≠ b →
      (listFilter (fun x => [a, b].all (fun z => !finBeq x z)) (finList L)).length = L - 2 := by
    intro a b hab
    have hd2 : Distinct [a, b] := by
      refine ⟨(fun hm => by cases hm with | head _ => exact hab rfl | tail _ hn => nomatch hn),
        ⟨(fun hm => nomatch hm), True.intro⟩⟩
    have h := filter_remove_banned_list_length finBeq finBeq_eq_true_iff [a, b] (finList L)
      hFR hd2 (fun z hz => by
        cases hz with
        | head _ => exact finMem a
        | tail _ hz2 => cases hz2 with | head _ => exact finMem b | tail _ hn => nomatch hn)
    rw [hFRLen] at h
    change (listFilter (fun x => [a, b].all (fun z => !finBeq x z)) (finList L)).length + 2 = L at h
    exact natEqSubOfAddEq h
  have len3 : ∀ a b c : Fin L, a ≠ b → a ≠ c → b ≠ c →
      (listFilter (fun x => [a, b, c].all (fun z => !finBeq x z)) (finList L)).length = L - 3 := by
    intro a b c hab hac hbc
    have hd3 : Distinct [a, b, c] := by
      refine ⟨(fun hm => by
        cases hm with
        | head _ => exact hab rfl
        | tail _ hm2 => cases hm2 with | head _ => exact hac rfl | tail _ hn => nomatch hn),
        ⟨(fun hm => by cases hm with | head _ => exact hbc rfl | tail _ hn => nomatch hn),
         ⟨(fun hm => nomatch hm), True.intro⟩⟩⟩
    have h := filter_remove_banned_list_length finBeq finBeq_eq_true_iff [a, b, c] (finList L)
      hFR hd3 (fun z hz => by
        cases hz with
        | head _ => exact finMem a
        | tail _ hz2 => cases hz2 with
          | head _ => exact finMem b
          | tail _ hz3 => cases hz3 with | head _ => exact finMem c | tail _ hn => nomatch hn)
    rw [hFRLen] at h
    change (listFilter (fun x => [a, b, c].all (fun z => !finBeq x z)) (finList L)).length + 3 = L at h
    exact natEqSubOfAddEq h
  unfold allValidTuples
  rw [flatMap_length_const_on _ ((L - 1) * (L - 2) * L * (L - 1) * (L - 2) * (L - 3)) (finList L)]
  · rw [hFRLen]
    let a := L - 1
    let b := L - 2
    let c := L - 3
    have h1 : a * b * L = L * a * b := by
      rw [Nat.mul_comm (a * b) L, ← natMulAssoc L a b]
    have h2 : L * a * b * a = L * a * a * b := by
      rw [natMulAssoc (L * a) b a, Nat.mul_comm b a, ← natMulAssoc (L * a) a b]
    change L * (a * b * L * a * b * c) = L * L * a * a * b * b * c
    rw [h1, h2, ← natMulAssoc L (L * a * a * b * b) c,
        ← natMulAssoc L (L * a * a * b) b,
        ← natMulAssoc L (L * a * a) b,
        ← natMulAssoc L (L * a) a,
        ← natMulAssoc L L a]
  · intro c₁ _
    rw [flatMap_length_const_on _ ((L - 2) * L * (L - 1) * (L - 2) * (L - 3))]
    · rw [len1 c₁,
          ← natMulAssoc (L - 1) _ (L - 3),
          ← natMulAssoc (L - 1) _ (L - 2),
          ← natMulAssoc (L - 1) _ (L - 1),
          ← natMulAssoc (L - 1) (L - 2) L]
    · intro c₂ hc₂
      have hc21 : c₁ ≠ c₂ := (finNe (listAllTrueElim (listMemFilterElim hc₂).2 c₁ (.head _))).symm
      rw [flatMap_length_const_on _ (L * (L - 1) * (L - 2) * (L - 3))]
      · rw [len2 c₁ c₂ hc21,
            ← natMulAssoc (L - 2) _ (L - 3),
            ← natMulAssoc (L - 2) _ (L - 2),
            ← natMulAssoc (L - 2) L (L - 1)]
      · intro c₃ _
        rw [flatMap_length_const_on _ ((L - 1) * (L - 2) * (L - 3))]
        · rw [hFRLen,
              ← natMulAssoc L _ (L - 3),
              ← natMulAssoc L (L - 1) (L - 2)]
        · intro r₁ _
          rw [flatMap_length_const_on _ ((L - 2) * (L - 3))]
          · rw [len1 r₁, natMulAssoc]
          · intro r₂ hr₂
            have hr21 : r₁ ≠ r₂ := (finNe (listAllTrueElim (listMemFilterElim hr₂).2 r₁ (.head _))).symm
            rw [flatMap_length_const_on _ (L - 3)]
            · rw [len2 r₁ r₂ hr21]
            · intro r₃ hr₃
              have hr31 : r₁ ≠ r₃ := (finNe (listAllTrueElim (listMemFilterElim hr₃).2 r₁ (.head _))).symm
              have hr32 : r₂ ≠ r₃ := (finNe (listAllTrueElim (listMemFilterElim hr₃).2 r₂ (.tail _ (.head _)))).symm
              rw [listLengthMap, len3 r₁ r₂ r₃ hr21 hr31 hr32]

/-! ## Section 5: Double-Counting Isolation Union Bound & Deterministic Impossibility -/

/-- Decidable Boolean check for each of the 9 light-cone isolation failure modes. -/
def badColCond {L K d : Nat} (C : GridCircuit L K d)
    (getCol getTarget : ValidGridSpec L → GridSite L) (spec : ValidGridSpec L) : Bool :=
  (finList L).any (fun r => (siteBackwardCone C (r, (getCol spec).2)).any (siteBeq (getTarget spec)))

def badHubCond {L K d : Nat} (C : GridCircuit L K d)
    (getTarget : ValidGridSpec L → GridSite L) (spec : ValidGridSpec L) : Bool :=
  (finList L).any (fun c => (siteBackwardCone C (spec.hubRow, c)).any (siteBeq (getTarget spec)))

def isIsolatedBool {L K d : Nat} (C : GridCircuit L K d) (spec : ValidGridSpec L) : Bool :=
  !(badColCond C (·.p₁) (·.p₂) spec ||
    badColCond C (·.p₁) (·.p₃) spec ||
    badColCond C (·.p₂) (·.p₁) spec ||
    badColCond C (·.p₂) (·.p₃) spec ||
    badColCond C (·.p₃) (·.p₁) spec ||
    badColCond C (·.p₃) (·.p₂) spec ||
    badHubCond C (·.p₁) spec ||
    badHubCond C (·.p₂) spec ||
    badHubCond C (·.p₃) spec)

theorem badColCond_false_iff {L K d : Nat} (C : GridCircuit L K d)
    (getCol getTarget : ValidGridSpec L → GridSite L) (spec : ValidGridSpec L) :
    badColCond C getCol getTarget spec = false ↔
    ∀ r : Fin L, getTarget spec ∉ siteBackwardCone C (r, (getCol spec).2) := by
  constructor
  · intro hf r hMem
    have h1 : badColCond C getCol getTarget spec = true := by
      unfold badColCond
      refine listAnyTrueIntro (mem_finList r) (listAnyTrueIntro hMem ?_)
      exact (siteBeq_eq_true_iff _ _).mpr rfl
    exact Bool.noConfusion (hf.symm.trans h1)
  · intro hAll
    cases h : badColCond C getCol getTarget spec
    · rfl
    · unfold badColCond at h
      obtain ⟨r, _, hr⟩ := listAnyTrueElim h
      obtain ⟨u, hu, huEq⟩ := listAnyTrueElim hr
      exact absurd (((siteBeq_eq_true_iff _ _).mp huEq) ▸ hu) (hAll r)

theorem badHubCond_false_iff {L K d : Nat} (C : GridCircuit L K d)
    (getTarget : ValidGridSpec L → GridSite L) (spec : ValidGridSpec L) :
    badHubCond C getTarget spec = false ↔
    ∀ c : Fin L, getTarget spec ∉ siteBackwardCone C (spec.hubRow, c) := by
  constructor
  · intro hf c hMem
    have h1 : badHubCond C getTarget spec = true := by
      unfold badHubCond
      refine listAnyTrueIntro (mem_finList c) (listAnyTrueIntro hMem ?_)
      exact (siteBeq_eq_true_iff _ _).mpr rfl
    exact Bool.noConfusion (hf.symm.trans h1)
  · intro hAll
    cases h : badHubCond C getTarget spec
    · rfl
    · unfold badHubCond at h
      obtain ⟨c, _, hc⟩ := listAnyTrueElim h
      obtain ⟨u, hu, huEq⟩ := listAnyTrueElim hc
      exact absurd (((siteBeq_eq_true_iff _ _).mp huEq) ▸ hu) (hAll c)

theorem isIsolatedBool_eq_true_iff {L K d : Nat} (C : GridCircuit L K d) (spec : ValidGridSpec L) :
    isIsolatedBool C spec = true ↔ IsIsolated C spec := by
  unfold isIsolatedBool IsIsolated
  cases h1 : badColCond C (·.p₁) (·.p₂) spec <;>
  cases h2 : badColCond C (·.p₁) (·.p₃) spec <;>
  cases h3 : badColCond C (·.p₂) (·.p₁) spec <;>
  cases h4 : badColCond C (·.p₂) (·.p₃) spec <;>
  cases h5 : badColCond C (·.p₃) (·.p₁) spec <;>
  cases h6 : badColCond C (·.p₃) (·.p₂) spec <;>
  cases h7 : badHubCond C (·.p₁) spec <;>
  cases h8 : badHubCond C (·.p₂) spec <;>
  cases h9 : badHubCond C (·.p₃) spec
  all_goals
    try (exact ⟨fun hf => absurd hf Bool.noConfusion, fun hIso => by
      try exact absurd ((badColCond_false_iff C (·.p₁) (·.p₂) spec).mpr hIso.1) (h1 ▸ Bool.noConfusion)
      try exact absurd ((badColCond_false_iff C (·.p₁) (·.p₃) spec).mpr hIso.2.1) (h2 ▸ Bool.noConfusion)
      try exact absurd ((badColCond_false_iff C (·.p₂) (·.p₁) spec).mpr hIso.2.2.1) (h3 ▸ Bool.noConfusion)
      try exact absurd ((badColCond_false_iff C (·.p₂) (·.p₃) spec).mpr hIso.2.2.2.1) (h4 ▸ Bool.noConfusion)
      try exact absurd ((badColCond_false_iff C (·.p₃) (·.p₁) spec).mpr hIso.2.2.2.2.1) (h5 ▸ Bool.noConfusion)
      try exact absurd ((badColCond_false_iff C (·.p₃) (·.p₂) spec).mpr hIso.2.2.2.2.2.1) (h6 ▸ Bool.noConfusion)
      try exact absurd ((badHubCond_false_iff C (·.p₁) spec).mpr hIso.2.2.2.2.2.2.1) (h7 ▸ Bool.noConfusion)
      try exact absurd ((badHubCond_false_iff C (·.p₂) spec).mpr hIso.2.2.2.2.2.2.2.1) (h8 ▸ Bool.noConfusion)
      try exact absurd ((badHubCond_false_iff C (·.p₃) spec).mpr hIso.2.2.2.2.2.2.2.2) (h9 ▸ Bool.noConfusion)⟩)
  exact ⟨fun _ => ⟨(badColCond_false_iff C (·.p₁) (·.p₂) spec).mp h1,
    (badColCond_false_iff C (·.p₁) (·.p₃) spec).mp h2,
    (badColCond_false_iff C (·.p₂) (·.p₁) spec).mp h3,
    (badColCond_false_iff C (·.p₂) (·.p₃) spec).mp h4,
    (badColCond_false_iff C (·.p₃) (·.p₁) spec).mp h5,
    (badColCond_false_iff C (·.p₃) (·.p₂) spec).mp h6,
    (badHubCond_false_iff C (·.p₁) spec).mp h7,
    (badHubCond_false_iff C (·.p₂) spec).mp h8,
    (badHubCond_false_iff C (·.p₃) spec).mp h9⟩, fun _ => rfl⟩

/-- Candidate 7-tuple list for any single cone-collision condition, built from a site-builder
`mkSite : Fin L → Fin L → GridSite L` (e.g. `(wRow, c_i)` or `(hRow, wCol)`) and a tuple-builder
`mkTuple : Fin L → GridSite L → Fin L → Fin L → Fin L → Fin L → Tuple7 L`.
Its length is strictly `≤ 3 * K ^ d * L ^ 6`. -/
def collisionCandidates {L K d : Nat} (C : GridCircuit L K d)
    (mkSite : Fin L → Fin L → GridSite L)
    (mkTuple : Fin L → GridSite L → Fin L → Fin L → Fin L → Fin L → Tuple7 L) :
    List (Tuple7 L) :=
  (finList L).flatMap fun a0 =>
  (finList L).flatMap fun wIdx =>
  (siteBackwardCone C (mkSite a0 wIdx)).flatMap fun tgt =>
  (finList L).flatMap fun b1 =>
  (finList L).flatMap fun b2 =>
  (finList L).flatMap fun b3 =>
  (finList L).map fun b4 =>
    mkTuple a0 tgt b1 b2 b3 b4

theorem collisionCandidates_length_le {L K d : Nat} (C : GridCircuit L K d)
    (mkSite : Fin L → Fin L → GridSite L)
    (mkTuple : Fin L → GridSite L → Fin L → Fin L → Fin L → Fin L → Tuple7 L) :
    (collisionCandidates C mkSite mkTuple).length ≤ 3 * K ^ d * L ^ 6 := by
  have hFR := finList_length L
  unfold collisionCandidates
  have h3 : ∀ (a0 wIdx : Fin L) (tgt : GridSite L),
      ((finList L).flatMap fun b1 =>
       (finList L).flatMap fun b2 =>
       (finList L).flatMap fun b3 =>
       (finList L).map fun b4 => mkTuple a0 tgt b1 b2 b3 b4).length = L * L * L * L := by
    intro a0 wIdx tgt
    rw [flatMap_length_const_on _ (L * L * L) _ (fun _ _ => by
      rw [flatMap_length_const_on _ (L * L) _ (fun _ _ => by
        rw [flatMap_length_const_on _ L _ (fun _ _ => by rw [listLengthMap, hFR]), hFR]),
        hFR, ← natMulAssoc L L L]), hFR]
    rw [← natMulAssoc L (L * L) L, ← natMulAssoc L L L]
  have hCone : ∀ (a0 wIdx : Fin L),
      ((siteBackwardCone C (mkSite a0 wIdx)).flatMap fun tgt =>
       (finList L).flatMap fun b1 =>
       (finList L).flatMap fun b2 =>
       (finList L).flatMap fun b3 =>
       (finList L).map fun b4 => mkTuple a0 tgt b1 b2 b3 b4).length ≤
       3 * K ^ d * (L * L * L * L) := by
    intro a0 wIdx
    have hL := flatMap_length_const_on
      (fun tgt => (finList L).flatMap fun b1 =>
        (finList L).flatMap fun b2 =>
        (finList L).flatMap fun b3 =>
        (finList L).map fun b4 => mkTuple a0 tgt b1 b2 b3 b4)
      (L * L * L * L) (siteBackwardCone C (mkSite a0 wIdx)) (fun tgt _ => h3 a0 wIdx tgt)
    rw [hL]
    exact Nat.mul_le_mul_right (L * L * L * L) (siteBackwardCone_length_le C (mkSite a0 wIdx))
  have hOuter := flatMap_length_le_on
    (fun a0 => (finList L).flatMap fun wIdx =>
      (siteBackwardCone C (mkSite a0 wIdx)).flatMap fun tgt =>
      (finList L).flatMap fun b1 =>
      (finList L).flatMap fun b2 =>
      (finList L).flatMap fun b3 =>
      (finList L).map fun b4 => mkTuple a0 tgt b1 b2 b3 b4)
    (L * (3 * K ^ d * (L * L * L * L))) (finList L)
    (fun a0 _ => by
      have hW := flatMap_length_le_on
        (fun wIdx => (siteBackwardCone C (mkSite a0 wIdx)).flatMap fun tgt =>
          (finList L).flatMap fun b1 =>
          (finList L).flatMap fun b2 =>
          (finList L).flatMap fun b3 =>
          (finList L).map fun b4 => mkTuple a0 tgt b1 b2 b3 b4)
        (3 * K ^ d * (L * L * L * L)) (finList L) (fun wIdx _ => hCone a0 wIdx)
      rw [hFR] at hW
      exact hW)
  rw [hFR] at hOuter
  have hPow : L * (L * (3 * K ^ d * (L * L * L * L))) = 3 * K ^ d * L ^ 6 := by
    have hp6 : L ^ 6 = L * (L * (L * (L * (L * L)))) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
          Nat.pow_zero, Nat.one_mul]
      rw [natMulAssoc, natMulAssoc, natMulAssoc, natMulAssoc]
    rw [hp6, natMulLeftComm L (3 * K ^ d) (L * L * L * L),
        natMulLeftComm L (3 * K ^ d) (L * (L * L * L * L))]
    exact congrArg (3 * K ^ d * ·) (congrArg (L * ·) (congrArg (L * ·) (by
      rw [natMulAssoc (L * L) L L, natMulAssoc L L (L * L)])))
  exact hPow ▸ hOuter

theorem mem_collisionCandidates {L K d : Nat} (C : GridCircuit L K d)
    (mkSite : Fin L → Fin L → GridSite L)
    (mkTuple : Fin L → GridSite L → Fin L → Fin L → Fin L → Fin L → Tuple7 L)
    (a0 wIdx : Fin L) (tgt : GridSite L) (b1 b2 b3 b4 : Fin L)
    (hTgt : tgt ∈ siteBackwardCone C (mkSite a0 wIdx)) :
    mkTuple a0 tgt b1 b2 b3 b4 ∈ collisionCandidates C mkSite mkTuple := by
  unfold collisionCandidates
  exact listMemFlatMapIntro (mem_finList a0)
    (listMemFlatMapIntro (mem_finList wIdx)
      (listMemFlatMapIntro hTgt
        (listMemFlatMapIntro (mem_finList b1)
          (listMemFlatMapIntro (mem_finList b2)
            (listMemFlatMapIntro (mem_finList b3)
              (listMemMapIntro _ (mem_finList b4)))))))

/-- Helper bounding a single `badColCond` filter length via `no_injective_into_shorter_list`. -/
theorem badCol_filter_length_le {L K d : Nat} (C : GridCircuit L K d)
    (getCol getTarget : ValidGridSpec L → GridSite L)
    (mkSite : Fin L → Fin L → GridSite L)
    (mkTuple : Fin L → GridSite L → Fin L → Fin L → Fin L → Fin L → Tuple7 L)
    (hSite : ∀ spec : ValidGridSpec L, ∀ w, mkSite (getCol spec).2 w = (w, (getCol spec).2))
    (hCover : ∀ spec : ValidGridSpec L, ∃ b1 b2 b3 b4 : Fin L,
      mkTuple (getCol spec).2 (getTarget spec) b1 b2 b3 b4 = specToTuple7 spec) :
    (listFilter (badColCond C getCol getTarget) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 := by
  let filtered := listFilter (badColCond C getCol getTarget) (allValidSpecs L)
  let cands := collisionCandidates C mkSite mkTuple
  have hDist : Distinct filtered := distinct_filter _ (distinct_allValidSpecs L)
  have hCov : ∀ s ∈ filtered, specToTuple7 s ∈ cands := by
    intro s hs
    have hBad := (listMemFilterElim hs).2
    unfold badColCond at hBad
    obtain ⟨w, _, hw⟩ := listAnyTrueElim hBad
    obtain ⟨u, hu, huEq⟩ := listAnyTrueElim hw
    have huTgt : getTarget s ∈ siteBackwardCone C (w, (getCol s).2) :=
      ((siteBeq_eq_true_iff _ _).mp huEq) ▸ hu
    rw [← hSite s w] at huTgt
    obtain ⟨b1, b2, b3, b4, hEqT⟩ := hCover s
    rw [← hEqT]
    exact mem_collisionCandidates C mkSite mkTuple (getCol s).2 w (getTarget s) b1 b2 b3 b4 huTgt
  have hLen : filtered.length ≤ cands.length := by
    cases Nat.lt_or_ge cands.length filtered.length with
    | inl hLt =>
      exact False.elim (no_injective_into_shorter_list hDist specToTuple7 hCov
        (fun s₁ s₂ _ _ heq => specToTuple7_inj s₁ s₂ heq) hLt)
    | inr hGe => exact hGe
  exact Nat.le_trans hLen (collisionCandidates_length_le C mkSite mkTuple)

/-- Helper bounding a single `badHubCond` filter length via `no_injective_into_shorter_list`. -/
theorem badHub_filter_length_le {L K d : Nat} (C : GridCircuit L K d)
    (getTarget : ValidGridSpec L → GridSite L)
    (mkTuple : Fin L → GridSite L → Fin L → Fin L → Fin L → Fin L → Tuple7 L)
    (hCover : ∀ spec : ValidGridSpec L, ∃ b1 b2 b3 b4 : Fin L,
      mkTuple spec.hubRow (getTarget spec) b1 b2 b3 b4 = specToTuple7 spec) :
    (listFilter (badHubCond C getTarget) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 := by
  let filtered := listFilter (badHubCond C getTarget) (allValidSpecs L)
  let cands := collisionCandidates C (fun h c => (h, c)) mkTuple
  have hDist : Distinct filtered := distinct_filter _ (distinct_allValidSpecs L)
  have hCov : ∀ s ∈ filtered, specToTuple7 s ∈ cands := by
    intro s hs
    have hBad := (listMemFilterElim hs).2
    unfold badHubCond at hBad
    obtain ⟨c, _, hc⟩ := listAnyTrueElim hBad
    obtain ⟨u, hu, huEq⟩ := listAnyTrueElim hc
    have huTgt : getTarget s ∈ siteBackwardCone C (s.hubRow, c) :=
      ((siteBeq_eq_true_iff _ _).mp huEq) ▸ hu
    obtain ⟨b1, b2, b3, b4, hEqT⟩ := hCover s
    rw [← hEqT]
    exact mem_collisionCandidates C (fun h c => (h, c)) mkTuple s.hubRow c (getTarget s) b1 b2 b3 b4 huTgt
  have hLen : filtered.length ≤ cands.length := by
    cases Nat.lt_or_ge cands.length filtered.length with
    | inl hLt =>
      exact False.elim (no_injective_into_shorter_list hDist specToTuple7 hCov
        (fun s₁ s₂ _ _ heq => specToTuple7_inj s₁ s₂ heq) hLt)
    | inr hGe => exact hGe
  exact Nat.le_trans hLen (collisionCandidates_length_le C (fun h c => (h, c)) mkTuple)

/-- **Exact Light-Cone Isolation Union Bound (`nonIsolated_specs_count_le`):**
At most `27 * K ^ d * L ^ 6` valid grid specifications violate `IsIsolated C spec`. -/
theorem nonIsolated_specs_count_le {L K d : Nat} (C : GridCircuit L K d) :
    (listFilter (fun s => !isIsolatedBool C s) (allValidSpecs L)).length ≤ 27 * K ^ d * L ^ 6 := by
  have hb12 : (listFilter (badColCond C (·.p₁) (·.p₂)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badCol_filter_length_le C (·.p₁) (·.p₂) (fun c₁ r => (r, c₁))
      (fun c₁ p₂ r₁ r₃ c₃ h => (r₁, c₁, p₂.1, p₂.2, r₃, c₃, h)) (fun _ _ => rfl)
      (fun s => ⟨s.p₁.1, s.p₃.1, s.p₃.2, s.hubRow, rfl⟩)
  have hb13 : (listFilter (badColCond C (·.p₁) (·.p₃)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badCol_filter_length_le C (·.p₁) (·.p₃) (fun c₁ r => (r, c₁))
      (fun c₁ p₃ r₁ r₂ c₂ h => (r₁, c₁, r₂, c₂, p₃.1, p₃.2, h)) (fun _ _ => rfl)
      (fun s => ⟨s.p₁.1, s.p₂.1, s.p₂.2, s.hubRow, rfl⟩)
  have hb21 : (listFilter (badColCond C (·.p₂) (·.p₁)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badCol_filter_length_le C (·.p₂) (·.p₁) (fun c₂ r => (r, c₂))
      (fun c₂ p₁ r₂ r₃ c₃ h => (p₁.1, p₁.2, r₂, c₂, r₃, c₃, h)) (fun _ _ => rfl)
      (fun s => ⟨s.p₂.1, s.p₃.1, s.p₃.2, s.hubRow, rfl⟩)
  have hb23 : (listFilter (badColCond C (·.p₂) (·.p₃)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badCol_filter_length_le C (·.p₂) (·.p₃) (fun c₂ r => (r, c₂))
      (fun c₂ p₃ r₁ c₁ r₂ h => (r₁, c₁, r₂, c₂, p₃.1, p₃.2, h)) (fun _ _ => rfl)
      (fun s => ⟨s.p₁.1, s.p₁.2, s.p₂.1, s.hubRow, rfl⟩)
  have hb31 : (listFilter (badColCond C (·.p₃) (·.p₁)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badCol_filter_length_le C (·.p₃) (·.p₁) (fun c₃ r => (r, c₃))
      (fun c₃ p₁ r₂ c₂ r₃ h => (p₁.1, p₁.2, r₂, c₂, r₃, c₃, h)) (fun _ _ => rfl)
      (fun s => ⟨s.p₂.1, s.p₂.2, s.p₃.1, s.hubRow, rfl⟩)
  have hb32 : (listFilter (badColCond C (·.p₃) (·.p₂)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badCol_filter_length_le C (·.p₃) (·.p₂) (fun c₃ r => (r, c₃))
      (fun c₃ p₂ r₁ c₁ r₃ h => (r₁, c₁, p₂.1, p₂.2, r₃, c₃, h)) (fun _ _ => rfl)
      (fun s => ⟨s.p₁.1, s.p₁.2, s.p₃.1, s.hubRow, rfl⟩)
  have hh1 : (listFilter (badHubCond C (·.p₁)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badHub_filter_length_le C (·.p₁)
      (fun h p₁ r₂ c₂ r₃ c₃ => (p₁.1, p₁.2, r₂, c₂, r₃, c₃, h))
      (fun s => ⟨s.p₂.1, s.p₂.2, s.p₃.1, s.p₃.2, rfl⟩)
  have hh2 : (listFilter (badHubCond C (·.p₂)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badHub_filter_length_le C (·.p₂)
      (fun h p₂ r₁ c₁ r₃ c₃ => (r₁, c₁, p₂.1, p₂.2, r₃, c₃, h))
      (fun s => ⟨s.p₁.1, s.p₁.2, s.p₃.1, s.p₃.2, rfl⟩)
  have hh3 : (listFilter (badHubCond C (·.p₃)) (allValidSpecs L)).length ≤ 3 * K ^ d * L ^ 6 :=
    badHub_filter_length_le C (·.p₃)
      (fun h p₃ r₁ c₁ r₂ c₂ => (r₁, c₁, r₂, c₂, p₃.1, p₃.2, h))
      (fun s => ⟨s.p₁.1, s.p₁.2, s.p₂.1, s.p₂.2, rfl⟩)
  have hNotFilt : listFilter (fun s => !isIsolatedBool C s) (allValidSpecs L) =
      listFilter (fun s => badColCond C (·.p₁) (·.p₂) s ||
        (badColCond C (·.p₁) (·.p₃) s ||
        (badColCond C (·.p₂) (·.p₁) s ||
        (badColCond C (·.p₂) (·.p₃) s ||
        (badColCond C (·.p₃) (·.p₁) s ||
        (badColCond C (·.p₃) (·.p₂) s ||
        (badHubCond C (·.p₁) s ||
        (badHubCond C (·.p₂) s ||
         badHubCond C (·.p₃) s)))))))) (allValidSpecs L) := by
    refine listFilterCongr (allValidSpecs L) (fun s _ => ?_)
    unfold isIsolatedBool
    rw [Bool.not_not, Bool.or_assoc, Bool.or_assoc, Bool.or_assoc, Bool.or_assoc, Bool.or_assoc,
        Bool.or_assoc, Bool.or_assoc]
  rw [hNotFilt]
  let B := 3 * K ^ d * L ^ 6
  have u1 := filter_or_length_le (badHubCond C (·.p₂)) (badHubCond C (·.p₃)) (allValidSpecs L)
  have u2 := filter_or_length_le (badHubCond C (·.p₁))
    (fun s => badHubCond C (·.p₂) s || badHubCond C (·.p₃) s) (allValidSpecs L)
  have u3 := filter_or_length_le (badColCond C (·.p₃) (·.p₂))
    (fun s => badHubCond C (·.p₁) s || (badHubCond C (·.p₂) s || badHubCond C (·.p₃) s)) (allValidSpecs L)
  have u4 := filter_or_length_le (badColCond C (·.p₃) (·.p₁))
    (fun s => badColCond C (·.p₃) (·.p₂) s || (badHubCond C (·.p₁) s || (badHubCond C (·.p₂) s || badHubCond C (·.p₃) s))) (allValidSpecs L)
  have u5 := filter_or_length_le (badColCond C (·.p₂) (·.p₃))
    (fun s => badColCond C (·.p₃) (·.p₁) s || (badColCond C (·.p₃) (·.p₂) s || (badHubCond C (·.p₁) s || (badHubCond C (·.p₂) s || badHubCond C (·.p₃) s)))) (allValidSpecs L)
  have u6 := filter_or_length_le (badColCond C (·.p₂) (·.p₁))
    (fun s => badColCond C (·.p₂) (·.p₃) s || (badColCond C (·.p₃) (·.p₁) s || (badColCond C (·.p₃) (·.p₂) s || (badHubCond C (·.p₁) s || (badHubCond C (·.p₂) s || badHubCond C (·.p₃) s))))) (allValidSpecs L)
  have u7 := filter_or_length_le (badColCond C (·.p₁) (·.p₃))
    (fun s => badColCond C (·.p₂) (·.p₁) s || (badColCond C (·.p₂) (·.p₃) s || (badColCond C (·.p₃) (·.p₁) s || (badColCond C (·.p₃) (·.p₂) s || (badHubCond C (·.p₁) s || (badHubCond C (·.p₂) s || badHubCond C (·.p₃) s)))))) (allValidSpecs L)
  have u8 := filter_or_length_le (badColCond C (·.p₁) (·.p₂))
    (fun s => badColCond C (·.p₁) (·.p₃) s || (badColCond C (·.p₂) (·.p₁) s || (badColCond C (·.p₂) (·.p₃) s || (badColCond C (·.p₃) (·.p₁) s || (badColCond C (·.p₃) (·.p₂) s || (badHubCond C (·.p₁) s || (badHubCond C (·.p₂) s || badHubCond C (·.p₃) s))))))) (allValidSpecs L)
  have hSum : B + (B + (B + (B + (B + (B + (B + (B + B))))))) = 27 * K ^ d * L ^ 6 := by
    have h9 : ∀ x : Nat, x + (x + (x + (x + (x + (x + (x + (x + x))))))) = 9 * x := by
      intro x
      rw [Nat.mul_comm 9 x, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ,
          Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ,
          Nat.mul_zero, Nat.zero_add,
          Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
          Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    change 3 * K ^ d * L ^ 6 + _ = _
    rw [h9 (3 * K ^ d * L ^ 6), ← natMulAssoc 9 (3 * K ^ d) (L ^ 6), ← natMulAssoc 9 3 (K ^ d)]
  refine Nat.le_trans u8 (Nat.le_trans (Nat.add_le_add hb12 ?_) (Nat.le_of_eq hSum))
  refine Nat.le_trans u7 (Nat.add_le_add hb13 ?_)
  refine Nat.le_trans u6 (Nat.add_le_add hb21 ?_)
  refine Nat.le_trans u5 (Nat.add_le_add hb23 ?_)
  refine Nat.le_trans u4 (Nat.add_le_add hb31 ?_)
  refine Nat.le_trans u3 (Nat.add_le_add hb32 ?_)
  refine Nat.le_trans u2 (Nat.add_le_add hh1 ?_)
  exact Nat.le_trans u1 (Nat.add_le_add hh2 hh3)

/-- Number of GHZ promise triples won by circuit `C` on specification `spec`. -/
def winCountSpec {L K d : Nat} (C : GridCircuit L K d) (spec : ValidGridSpec L) : Nat :=
  (listFilter (fun t =>
    BGKRelation spec t.1 t.2.1 t.2.2 (evalGrid C (encodeGridInput spec t.1 t.2.1 t.2.2)))
    ghzPromiseTriples).length

/-- Total winning `(spec, t)` pairs across `allValidSpecs L × ghzPromiseTriples`. -/
def totalWinCount {L K d : Nat} (C : GridCircuit L K d) : Nat :=
  (allValidSpecs L).foldr (fun spec acc => winCountSpec C spec + acc) 0

theorem totalWinCount_le_sum {L K d : Nat} (C : GridCircuit L K d) :
    ∀ (xs : List (ValidGridSpec L)),
      xs.foldr (fun spec acc => winCountSpec C spec + acc) 0 ≤
      3 * xs.length + (listFilter (fun s => !isIsolatedBool C s) xs).length
  | [] => Nat.le_refl 0
  | s :: rest => by
    have ih := totalWinCount_le_sum C rest
    change winCountSpec C s + rest.foldr (fun spec acc => winCountSpec C spec + acc) 0 ≤
      3 * (rest.length + 1) +
      (match !isIsolatedBool C s with
       | false => listFilter (fun s => !isIsolatedBool C s) rest
       | true => s :: listFilter (fun s => !isIsolatedBool C s) rest).length
    cases hs : isIsolatedBool C s
    · have hMax : winCountSpec C s ≤ 4 := filter_length_le _ ghzPromiseTriples
      change winCountSpec C s + rest.foldr (fun spec acc => winCountSpec C spec + acc) 0 ≤
        3 * (rest.length + 1) + ((listFilter (fun s => !isIsolatedBool C s) rest).length + 1)
      have hStep : winCountSpec C s + rest.foldr (fun spec acc => winCountSpec C spec + acc) 0 ≤
          4 + (3 * rest.length + (listFilter (fun s => !isIsolatedBool C s) rest).length) :=
        Nat.add_le_add hMax ih
      rw [Nat.mul_add, Nat.mul_one]
      have hR : 4 + (3 * rest.length + (listFilter (fun s => !isIsolatedBool C s) rest).length) =
          3 * rest.length + 3 + ((listFilter (fun s => !isIsolatedBool C s) rest).length + 1) := by
        rw [Nat.add_comm (listFilter (fun s => !isIsolatedBool C s) rest).length 1,
            ← Nat.add_assoc (3 * rest.length + 3) 1 _,
            Nat.add_assoc (3 * rest.length) 3 1,
            Nat.add_comm (3 * rest.length) 4,
            Nat.add_assoc 4 (3 * rest.length) _]
      exact Nat.le_trans hStep (Nat.le_of_eq hR)
    · have hIso : IsIsolated C s := (isIsolatedBool_eq_true_iff C s).mp hs
      have hThree : winCountSpec C s ≤ 3 := isolated_spec_wins_at_most_three C s hIso
      change winCountSpec C s + rest.foldr (fun spec acc => winCountSpec C spec + acc) 0 ≤
        3 * (rest.length + 1) + (listFilter (fun s => !isIsolatedBool C s) rest).length
      have hStep : winCountSpec C s + rest.foldr (fun spec acc => winCountSpec C spec + acc) 0 ≤
          3 + (3 * rest.length + (listFilter (fun s => !isIsolatedBool C s) rest).length) :=
        Nat.add_le_add hThree ih
      rw [← Nat.add_assoc, Nat.add_comm 3 (3 * rest.length)] at hStep
      rw [Nat.mul_add, Nat.mul_one]
      exact hStep

/-- **Main L1 Counting Theorem (`bgk_classical_win_count_le`):**
Every depth-`d`, fan-in-`K`, unbounded-fan-out classical circuit wins at most
`3 * (allValidSpecs L).length + 27 * K ^ d * L ^ 6` instances out of `4 * (allValidSpecs L).length`. -/
theorem bgk_classical_win_count_le {L K d : Nat} (C : GridCircuit L K d) :
    totalWinCount C ≤ 3 * (allValidSpecs L).length + 27 * K ^ d * L ^ 6 :=
  Nat.le_trans (totalWinCount_le_sum C (allValidSpecs L))
    (Nat.add_le_add_left (nonIsolated_specs_count_le C) _)

/-- Helper: if `foldr` sum of `winCountSpec` equals `4 * xs.length`, every item in `xs` has `winCountSpec = 4`. -/
theorem exists_failing_of_sum_lt {L K d : Nat} (C : GridCircuit L K d) :
    ∀ (xs : List (ValidGridSpec L)),
      xs.foldr (fun spec acc => winCountSpec C spec + acc) 0 < 4 * xs.length →
      ∃ spec ∈ xs, ∃ t ∈ ghzPromiseTriples,
        BGKRelation spec t.1 t.2.1 t.2.2 (evalGrid C (encodeGridInput spec t.1 t.2.1 t.2.2)) = false
  | [], hLt => absurd hLt (Nat.not_lt_zero 0)
  | s :: rest, hLt => by
    change winCountSpec C s + rest.foldr (fun spec acc => winCountSpec C spec + acc) 0 <
      4 * (rest.length + 1) at hLt
    cases Nat.lt_or_ge (winCountSpec C s) 4 with
    | inl hFail =>
      have hExistsFalse : ∃ t ∈ ghzPromiseTriples,
          BGKRelation s t.1 t.2.1 t.2.2 (evalGrid C (encodeGridInput s t.1 t.2.1 t.2.2)) = false := by
        let p := fun t : Bool × Bool × Bool =>
          BGKRelation s t.1 t.2.1 t.2.2 (evalGrid C (encodeGridInput s t.1 t.2.1 t.2.2))
        cases h0 : p (false, false, false)
        · exact ⟨(false, false, false), .head _, h0⟩
        · cases h1 : p (false, true, true)
          · exact ⟨(false, true, true), .tail _ (.head _), h1⟩
          · cases h2 : p (true, false, true)
            · exact ⟨(true, false, true), .tail _ (.tail _ (.head _)), h2⟩
            · cases h3 : p (true, true, false)
              · exact ⟨(true, true, false), .tail _ (.tail _ (.tail _ (.head _))), h3⟩
              · exfalso
                have hFour : winCountSpec C s = 4 := by
                  unfold winCountSpec ghzPromiseTriples
                  change (listFilter p [(false, false, false), (false, true, true), (true, false, true), (true, true, false)]).length = 4
                  change (match p (false, false, false) with
                    | false => listFilter p [(false, true, true), (true, false, true), (true, true, false)]
                    | true => (false, false, false) ::
                      (match p (false, true, true) with
                       | false => listFilter p [(true, false, true), (true, true, false)]
                       | true => (false, true, true) ::
                         (match p (true, false, true) with
                          | false => listFilter p [(true, true, false)]
                          | true => (true, false, true) ::
                            (match p (true, true, false) with | false => [] | true => [(true, true, false)])))).length = 4
                  rw [h0, h1, h2, h3]
                  rfl
                exact Nat.ne_of_lt hFail hFour
      obtain ⟨t, ht, hFalse⟩ := hExistsFalse
      exact ⟨s, .head _, t, ht, hFalse⟩
    | inr hGe =>
      have hRestLt : rest.foldr (fun spec acc => winCountSpec C spec + acc) 0 < 4 * rest.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (4 * rest.length) 4] at hLt
        exact Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_right hGe _) hLt)
      obtain ⟨s', hs', t, ht, hFalse⟩ := exists_failing_of_sum_lt C rest hRestLt
      exact ⟨s', .tail _ hs', t, ht, hFalse⟩

/-- **Deterministic Classical `NC^0` Impossibility (`bgk_deterministic_nc0_impossibility`):**
Whenever `27 * K ^ d * L ^ 6 < L * L * (L - 1) * (L - 1) * (L - 2) * (L - 2) * (L - 3)`,
no depth-`d`, fan-in-`K` classical circuit (with arbitrary unbounded fan-out) solves every
valid BGK instance. -/
theorem bgk_deterministic_nc0_impossibility {L K d : Nat} (C : GridCircuit L K d)
    (hLarge : 27 * K ^ d * L ^ 6 < L * L * (L - 1) * (L - 1) * (L - 2) * (L - 2) * (L - 3)) :
    ∃ spec : ValidGridSpec L, ∃ t ∈ ghzPromiseTriples,
      BGKRelation spec t.1 t.2.1 t.2.2 (evalGrid C (encodeGridInput spec t.1 t.2.1 t.2.2)) = false := by
  have hLen := allValidSpecs_length L
  have hBound := bgk_classical_win_count_le C
  have hStrict : totalWinCount C < 4 * (allValidSpecs L).length := by
    have h4 : 3 * (allValidSpecs L).length + 27 * K ^ d * L ^ 6 <
        3 * (allValidSpecs L).length + (allValidSpecs L).length :=
      Nat.add_lt_add_left (hLen ▸ hLarge) (3 * (allValidSpecs L).length)
    have hMul4 : 3 * (allValidSpecs L).length + (allValidSpecs L).length =
        4 * (allValidSpecs L).length := by
      rw [Nat.mul_comm 3 _, Nat.mul_comm 4 _]
      exact (Nat.mul_succ (allValidSpecs L).length 3).symm
    exact Nat.lt_of_le_of_lt hBound (hMul4 ▸ h4)
  obtain ⟨spec, _, t, ht, hFalse⟩ := exists_failing_of_sum_lt C (allValidSpecs L) hStrict
  exact ⟨spec, t, ht, hFalse⟩

end QuantumShallowAdvantage
