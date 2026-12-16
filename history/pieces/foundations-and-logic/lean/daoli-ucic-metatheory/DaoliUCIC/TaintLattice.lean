import Init

-- Do not synthesize proposition-equality injectivity lemmas.
set_option genInjectivity false

/-! Executable finite-set taint algebra, corresponding to PRC4 `taint.rs`.
The logical order uses set inclusion, never lexicographic ordering. -/
namespace DaoliUCIC

inductive Stratum : Type where
  | S1 | S2 | S3 | U

def Stratum.rank : Stratum → Nat
  | .S1 => 1 | .S2 => 2 | .S3 => 3 | .U => 255

def Stratum.beq (a b : Stratum) : Bool :=
  match a with
  | .S1 => match b with | .S1 => true | .S2 => false | .S3 => false | .U => false
  | .S2 => match b with | .S1 => false | .S2 => true | .S3 => false | .U => false
  | .S3 => match b with | .S1 => false | .S2 => false | .S3 => true | .U => false
  | .U => match b with | .S1 => false | .S2 => false | .S3 => false | .U => true

theorem Stratum.beq_iff_eq {a b : Stratum} : a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

/-- Elementary Boolean conjunction elimination, without propositional rewriting. -/
theorem and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  all_goals first | exact ⟨rfl, rfl⟩ | rfl | contradiction | exact Bool.noConfusion h.1 | exact Bool.noConfusion h.2

theorem all_true {α : Type} {p : α → Bool} {xs : List α} :
    xs.all p = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons a xs ih =>
    constructor
    · intro h x hx
      have hh := and_true.mp h
      cases hx with
      | head => exact hh.1
      | tail _ ht => exact ih.mp hh.2 x ht
    · intro h
      exact and_true.mpr ⟨h a (.head _), ih.mpr (fun x hx => h x (.tail _ hx))⟩

theorem elem_true {x : Nat} {xs : List Nat} : xs.elem x = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | cons a xs ih =>
    change ((x == a) || xs.elem x) = true ↔ _
    cases hb : (x == a) with
    | true =>
      have eq : x = a := of_decide_eq_true hb
      subst a
      exact ⟨fun _ => .head _, fun _ => rfl⟩
    | false =>
      constructor
      · intro h; exact .tail _ (ih.mp h)
      · intro h
        cases h with
        | head => have t : (x == x) = true := decide_eq_true rfl; rw [hb] at t; cases t
        | tail _ ht => exact ih.mpr ht

def subsetList (xs ys : List Nat) : Bool := xs.all (fun x => ys.elem x)

theorem subsetList_iff {xs ys : List Nat} :
    subsetList xs ys = true ↔ ∀ x, x ∈ xs → x ∈ ys :=
  ⟨fun h x hx => elem_true.mp (all_true.mp h x hx),
   fun h => all_true.mpr (fun x hx => elem_true.mpr (h x hx))⟩

theorem subsetList_refl (xs : List Nat) : subsetList xs xs = true :=
  subsetList_iff.mpr (fun _ h => h)

theorem subsetList_trans {xs ys zs : List Nat}
    (h : subsetList xs ys = true) (k : subsetList ys zs = true) :
    subsetList xs zs = true :=
  subsetList_iff.mpr (fun x hx => subsetList_iff.mp k x (subsetList_iff.mp h x hx))

def unionList (xs ys : List Nat) : List Nat := xs ++ ys

theorem unionList_mem {x : Nat} {xs ys : List Nat} :
    x ∈ unionList xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact ⟨fun h => .inr h, fun h => h.elim (fun h => nomatch h) id⟩
  | cons a xs ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ ht =>
        cases ih.mp ht with
        | inl hl => exact .inl (.tail _ hl)
        | inr hr => exact .inr hr
    · intro h
      cases h with
      | inl hl =>
        cases hl with
        | head => exact .head _
        | tail _ ht => exact .tail _ (ih.mpr (.inl ht))
      | inr hr => exact .tail _ (ih.mpr (.inr hr))

inductive IsCanon : List Nat → Prop where
  | nil : IsCanon []
  | cons {a : Nat} {xs : List Nat} :
      (∀ x, x ∈ xs → a < x) → IsCanon xs → IsCanon (a :: xs)

def insertCanon (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a < b then a :: b :: bs
      else if a = b then b :: bs else b :: insertCanon a bs

def canonList : List Nat → List Nat
  | [] => []
  | a :: xs => insertCanon a (canonList xs)

theorem insertCanon_mem {x a : Nat} {xs : List Nat} :
    x ∈ insertCanon a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h with | head => exact .inl rfl | tail _ h => cases h
    · intro h; cases h with | inl h => subst x; exact .head _ | inr h => cases h
  | cons b bs ih =>
    unfold insertCanon
    split
    · constructor
      · intro h; cases h with | head => exact .inl rfl | tail _ h => exact .inr h
      · intro h; cases h with | inl h => subst x; exact .head _ | inr h => exact .tail _ h
    · split
      · rename_i he
        subst b
        exact ⟨fun h => .inr h, fun h => h.elim (fun h => h ▸ .head _) id⟩
      · constructor
        · intro h
          cases h with
          | head => exact .inr (.head _)
          | tail _ ht =>
            cases ih.mp ht with
            | inl he => exact .inl he
            | inr hm => exact .inr (.tail _ hm)
        · intro h
          cases h with
          | inl he => exact .tail _ (ih.mpr (.inl he))
          | inr hm =>
            cases hm with
            | head => exact .head _
            | tail _ ht => exact .tail _ (ih.mpr (.inr ht))

theorem canonList_mem {x : Nat} {xs : List Nat} : x ∈ canonList xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons a xs ih =>
    constructor
    · intro h
      cases insertCanon_mem.mp h with
      | inl he => subst x; exact .head _
      | inr ht => exact .tail _ (ih.mp ht)
    · intro h
      apply insertCanon_mem.mpr
      cases h with
      | head => exact .inl rfl
      | tail _ ht => exact .inr (ih.mpr ht)

theorem insertCanon_isCanon {a : Nat} {xs : List Nat} (h : IsCanon xs) :
    IsCanon (insertCanon a xs) := by
  induction h with
  | nil => exact .cons (fun _ h => nomatch h) .nil
  | @cons b bs hb hc ih =>
    unfold insertCanon
    split
    · rename_i hab
      apply IsCanon.cons _ (.cons hb hc)
      intro x hx
      cases hx with
      | head => exact hab
      | tail _ ht => exact Nat.lt_trans hab (hb x ht)
    · rename_i hab
      split
      · exact .cons hb hc
      · rename_i hne
        apply IsCanon.cons _ ih
        intro x hx
        cases insertCanon_mem.mp hx with
        | inl he =>
          subst x
          exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) (fun h => hne h.symm)
        | inr ht => exact hb x ht

theorem canonList_isCanon (xs : List Nat) : IsCanon (canonList xs) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact insertCanon_isCanon ih

theorem canon_antisymm {xs ys : List Nat} (hx : IsCanon xs) (hy : IsCanon ys)
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction hx generalizing ys with
  | nil =>
    cases hy with
    | nil => rfl
    | cons _ _ => have bad := (h _).mpr (.head _); cases bad
  | @cons a xs ha hc ih =>
    cases hy with
    | nil => have bad := (h a).mp (.head _); cases bad
    | @cons b ys hb hd =>
      have ab : a ≤ b := by
        have hm := (h b).mpr (.head _)
        cases hm with
        | head => exact Nat.le_refl _
        | tail _ ht => exact Nat.le_of_lt (ha _ ht)
      have ba : b ≤ a := by
        have hm := (h a).mp (.head _)
        cases hm with
        | head => exact Nat.le_refl _
        | tail _ ht => exact Nat.le_of_lt (hb _ ht)
      have he := Nat.le_antisymm ab ba
      subst b
      have ht : ∀ x, x ∈ xs ↔ x ∈ ys := by
        intro x
        constructor
        · intro hm
          have hn := (h x).mp (.tail _ hm)
          cases hn with
          | head => exact False.elim (Nat.lt_irrefl _ (ha _ hm))
          | tail _ ht => exact ht
        · intro hm
          have hn := (h x).mpr (.tail _ hm)
          cases hn with
          | head => exact False.elim (Nat.lt_irrefl _ (hb _ hm))
          | tail _ ht => exact ht
      exact congrArg (List.cons a) (ih hd ht)

theorem canonList_idempotent (xs : List Nat) : canonList (canonList xs) = canonList xs :=
  canon_antisymm (canonList_isCanon _) (canonList_isCanon _) (fun _ => canonList_mem)

structure TaintEffect : Type where
  stratum : Stratum
  offers : List Nat
  effVars : List Nat

namespace TaintEffect

def cleanS1 : TaintEffect := ⟨.S1, [], []⟩
def s2 (offers : List Nat) : TaintEffect := ⟨.S2, canonList offers, []⟩
def s3 (offers : List Nat) : TaintEffect := ⟨.S3, canonList offers, []⟩
def readingU : TaintEffect := ⟨.U, [], []⟩
def effVar (s : Stratum) (v : Nat) : TaintEffect := ⟨s, [], [v]⟩
def isCleanS1 (e : TaintEffect) : Bool :=
  e.stratum.beq .S1 && e.offers.isEmpty && e.effVars.isEmpty
def isReadingU (e : TaintEffect) : Bool := e.stratum.beq .U

def validate (effParamCount : Nat) (e : TaintEffect) : Bool :=
  match e.stratum with
  | .U => e.offers.isEmpty && e.effVars.isEmpty
  | .S1 => e.offers.isEmpty && e.effVars.all (fun v => Nat.blt v effParamCount)
  | .S2 | .S3 => e.effVars.all (fun v => Nat.blt v effParamCount)

def forbidReadingU (e : TaintEffect) : Bool := !(e.stratum.beq .U)

def leTaint (a b : TaintEffect) : Bool :=
  if a.isReadingU then b.isReadingU
  else if b.isReadingU then false
  else Nat.ble a.stratum.rank b.stratum.rank && subsetList a.offers b.offers &&
    subsetList a.effVars b.effVars

def equiv (a b : TaintEffect) : Prop := a.leTaint b = true ∧ b.leTaint a = true

/-- Non-reading effects whose finite sets are canonical and whose S1 offers are empty. -/
def IsCanonTaint (e : TaintEffect) : Prop :=
  e.stratum ≠ .U ∧ IsCanon e.offers ∧ IsCanon e.effVars ∧
    (e.stratum = .S1 → e.offers = [])

def maxStratum (s t : Stratum) : Stratum := if Nat.ble s.rank t.rank then t else s

def promote (s : Stratum) (offers : List Nat) : Stratum :=
  match s with
  | .S1 => if offers.isEmpty then .S1 else .S2
  | .S2 => .S2 | .S3 => .S3 | .U => .U

def joined (a b : TaintEffect) : TaintEffect :=
  let offers := unionList a.offers b.offers
  ⟨promote (maxStratum a.stratum b.stratum) offers, offers,
    unionList a.effVars b.effVars⟩

def join (a b : TaintEffect) : Option TaintEffect :=
  if a.isReadingU then (if b.isReadingU then some readingU else none)
  else if b.isReadingU then none else some (joined a b)

/-- Direct indexing avoids the standard optional-indexing instance's transitive
`propext` dependency. This specialized instance preserves the usual list lookup
and bounds-checked element semantics for effect argument lists. -/
def lookupEffect : List TaintEffect → Nat → Option TaintEffect
  | [] => fun _ => none
  | a :: args => fun i => match i with
    | 0 => some a
    | n + 1 => lookupEffect args n

instance (priority := 1100) effectGetElem :
    GetElem? (List TaintEffect) Nat TaintEffect (fun xs i => i < xs.length) where
  getElem xs i h := xs.get ⟨i, h⟩
  getElem? := lookupEffect

theorem lookupEffect_get {xs : List TaintEffect} {i : Nat} (h : i < xs.length) :
    xs[i]? = some xs[i] := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i h)
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

/-- The loop is kept explicit so its invariant can be reused by substitution theorems. -/
def substLoop (args : List TaintEffect) : List Nat → TaintEffect → Option TaintEffect
  | [], acc => some acc
  | v :: vs, acc =>
    match args[v]? with
    | none => none
    | some arg => if arg.forbidReadingU then
        match acc.join arg with
        | none => none
        | some next => substLoop args vs next
      else none

def base (e : TaintEffect) : TaintEffect := ⟨e.stratum, e.offers, []⟩
def substEffVars (e : TaintEffect) (args : List TaintEffect) : Option TaintEffect :=
  if e.forbidReadingU then substLoop args e.effVars e.base else none

theorem le_nonU_iff {a b : TaintEffect} (ha : a.stratum ≠ .U) (hb : b.stratum ≠ .U) :
    a.leTaint b = true ↔ a.stratum.rank ≤ b.stratum.rank ∧
      (∀ x, x ∈ a.offers → x ∈ b.offers) ∧ (∀ x, x ∈ a.effVars → x ∈ b.effVars) := by
  have aux {s t : Nat} {o p v w : List Nat} :
      (Nat.ble s t && subsetList o p && subsetList v w) = true ↔
      s ≤ t ∧ (∀ x, x ∈ o → x ∈ p) ∧ (∀ x, x ∈ v → x ∈ w) :=
    ⟨fun h => ⟨Nat.le_of_ble_eq_true (and_true.mp (and_true.mp h).1).1,
      subsetList_iff.mp (and_true.mp (and_true.mp h).1).2,
      subsetList_iff.mp (and_true.mp h).2⟩,
     fun h => and_true.mpr ⟨and_true.mpr ⟨Nat.ble_eq_true_of_le h.1,
       subsetList_iff.mpr h.2.1⟩, subsetList_iff.mpr h.2.2⟩⟩
  have formula : a.leTaint b =
      (a.stratum.rank.ble b.stratum.rank && subsetList a.offers b.offers &&
        subsetList a.effVars b.effVars) := by
    cases a with | mk s o v =>
      cases b with | mk t p w =>
        cases s <;> cases t <;> first | rfl | contradiction
  rw [formula]
  exact @aux a.stratum.rank b.stratum.rank _ _ _ _

theorem leTaint_u_isolated {a b : TaintEffect} (h : a.leTaint b = true) :
    a.stratum = .U ↔ b.stratum = .U := by
  cases a with | mk s o v =>
    cases b with | mk t p w =>
      cases s <;> cases t <;> constructor <;> intro he <;>
        first | rfl | exact False.elim (Stratum.noConfusion he) | exact Bool.noConfusion h

theorem leTaint_refl (a : TaintEffect) : a.leTaint a = true := by
  cases hs : a.stratum with
  | U => unfold leTaint isReadingU; rw [hs]; rfl
  | S1 | S2 | S3 =>
    apply (le_nonU_iff (by rw [hs]; intro h; cases h) (by rw [hs]; intro h; cases h)).mpr
    exact ⟨Nat.le_refl _, (fun _ h => h), (fun _ h => h)⟩

theorem leTaint_trans {a b c : TaintEffect} (hab : a.leTaint b = true)
    (hbc : b.leTaint c = true) : a.leTaint c = true := by
  cases hs : a.stratum with
  | U =>
    have hb := (leTaint_u_isolated hab).mp hs
    have hc := (leTaint_u_isolated hbc).mp hb
    unfold leTaint isReadingU; rw [hs, hc]; rfl
  | S1 | S2 | S3 =>
    have ha : a.stratum ≠ .U := by rw [hs]; intro h; cases h
    have hb : b.stratum ≠ .U := fun h => ha ((leTaint_u_isolated hab).mpr h)
    have hc : c.stratum ≠ .U := fun h => hb ((leTaint_u_isolated hbc).mpr h)
    have h := (le_nonU_iff ha hb).mp hab
    have k := (le_nonU_iff hb hc).mp hbc
    exact (le_nonU_iff ha hc).mpr ⟨Nat.le_trans h.1 k.1,
      (fun x hx => k.2.1 x (h.2.1 x hx)), (fun x hx => k.2.2 x (h.2.2 x hx))⟩

theorem rank_injective {s t : Stratum} (h : s.rank = t.rank) : s = t := by
  cases s <;> cases t <;> first | rfl | contradiction

theorem leTaint_antisymm_canon {a b : TaintEffect} (ha : IsCanonTaint a)
    (hb : IsCanonTaint b) (hab : a.leTaint b = true) (hba : b.leTaint a = true) : a = b := by
  have h := (le_nonU_iff ha.1 hb.1).mp hab
  have k := (le_nonU_iff hb.1 ha.1).mp hba
  have hs := rank_injective (Nat.le_antisymm h.1 k.1)
  have ho := canon_antisymm ha.2.1 hb.2.1 (fun x => ⟨h.2.1 x, k.2.1 x⟩)
  have hv := canon_antisymm ha.2.2.1 hb.2.2.1 (fun x => ⟨h.2.2 x, k.2.2 x⟩)
  cases a; cases b; cases hs; cases ho; cases hv; rfl

theorem cleanS1_bot {a : TaintEffect} (ha : a.stratum ≠ .U) : cleanS1.leTaint a = true := by
  apply (le_nonU_iff (by intro h; cases h) ha).mpr
  refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  cases hs : a.stratum <;> first | exact Nat.le_refl _ | exact Nat.le.step (Nat.le_refl _) | exact Nat.le.step (Nat.le.step (Nat.le_refl _)) | exact False.elim (ha hs)

theorem join_some_iff_compatible {a b : TaintEffect} :
    (a.join b).isSome = true ↔ (a.stratum = .U ↔ b.stratum = .U) := by
  cases a with | mk s o v =>
    cases b with | mk t p w =>
      cases s <;> cases t <;> constructor <;> intro h
      all_goals first
        | rfl
        | exact ⟨(fun he => Stratum.noConfusion he), (fun he => Stratum.noConfusion he)⟩
        | exact Bool.noConfusion h
        | exact Stratum.noConfusion (h.mp rfl)
        | exact Stratum.noConfusion (h.mpr rfl)

theorem join_u_mix_none {a b : TaintEffect}
    (h : (a.stratum = .U ∧ b.stratum ≠ .U) ∨ (a.stratum ≠ .U ∧ b.stratum = .U)) :
    a.join b = none := by
  cases a with | mk s o v =>
    cases b with | mk t p w =>
      cases s <;> cases t <;> first
        | rfl
        | cases h with
          | inl h => first | exact False.elim (h.2 rfl) | exact Stratum.noConfusion h.1
          | inr h => first | exact False.elim (h.1 rfl) | exact Stratum.noConfusion h.2

theorem join_nonU {a b : TaintEffect} (ha : a.stratum ≠ .U) (hb : b.stratum ≠ .U) :
    a.join b = some (joined a b) := by
  cases a with | mk s o v =>
    cases b with | mk t p w =>
      cases s <;> cases t <;> first | rfl | contradiction

theorem joined_nonU {a b : TaintEffect} (ha : a.stratum ≠ .U) (hb : b.stratum ≠ .U) :
    (joined a b).stratum ≠ .U := by
  cases a with | mk s o v =>
    cases b with | mk t p w =>
      cases s <;> cases t <;> first
        | contradiction
        | cases o <;> cases p <;> intro h <;> cases h

theorem maxStratum_ge_left (s t : Stratum) : s.rank ≤ (maxStratum s t).rank := by
  cases s <;> cases t <;> decide

theorem maxStratum_ge_right (s t : Stratum) : t.rank ≤ (maxStratum s t).rank := by
  cases s <;> cases t <;> decide

theorem maxStratum_le {s t u : Stratum} (hs : s.rank ≤ u.rank) (ht : t.rank ≤ u.rank) :
    (maxStratum s t).rank ≤ u.rank := by
  unfold maxStratum
  split <;> assumption

theorem promote_ge (s : Stratum) (o : List Nat) : s.rank ≤ (promote s o).rank := by
  cases s <;> cases o <;> first | exact Nat.le_refl _ | exact Nat.le.step (Nat.le_refl _)

theorem join_le_left {a b c : TaintEffect} (h : a.join b = some c) : a.leTaint c = true := by
  cases hs : a.stratum with
  | U =>
    cases ht : b.stratum <;> unfold join isReadingU at h <;> rw [hs, ht] at h
    all_goals cases h
    unfold leTaint isReadingU
    rw [hs]
    rfl
  | S1 | S2 | S3 =>
    have ha : a.stratum ≠ .U := by rw [hs]; intro he; cases he
    have hb : b.stratum ≠ .U := by
      intro ht
      have hn := join_u_mix_none (a := a) (b := b) (.inr ⟨ha, ht⟩)
      rw [hn] at h; cases h
    rw [join_nonU ha hb] at h
    cases Option.some.inj h
    apply (le_nonU_iff ha (joined_nonU ha hb)).mpr
    exact ⟨Nat.le_trans (maxStratum_ge_left _ _) (promote_ge _ _),
      (fun _ hx => unionList_mem.mpr (.inl hx)), (fun _ hx => unionList_mem.mpr (.inl hx))⟩

theorem join_le_right {a b c : TaintEffect} (h : a.join b = some c) : b.leTaint c = true := by
  cases ht : b.stratum with
  | U =>
    cases hs : a.stratum <;> unfold join isReadingU at h <;> rw [hs, ht] at h
    all_goals cases h
    unfold leTaint isReadingU
    rw [ht]
    rfl
  | S1 | S2 | S3 =>
    have hb : b.stratum ≠ .U := by rw [ht]; intro he; cases he
    have ha : a.stratum ≠ .U := by
      intro hs
      have hn := join_u_mix_none (a := a) (b := b) (.inl ⟨hs, hb⟩)
      rw [hn] at h; cases h
    rw [join_nonU ha hb] at h
    cases Option.some.inj h
    apply (le_nonU_iff hb (joined_nonU ha hb)).mpr
    exact ⟨Nat.le_trans (maxStratum_ge_right _ _) (promote_ge _ _),
      (fun _ hx => unionList_mem.mpr (.inr hx)), (fun _ hx => unionList_mem.mpr (.inr hx))⟩

theorem isEmpty_iff {xs : List Nat} : xs.isEmpty = true ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a xs => exact ⟨(fun h => Bool.noConfusion h), (fun h => nomatch h)⟩

theorem validate_nonU_iff {e : TaintEffect} {n : Nat} (he : e.stratum ≠ .U) :
    e.validate n = true ↔ (e.stratum = .S1 → e.offers = []) ∧
      (∀ v, v ∈ e.effVars → v < n) := by
  have bounds {vs : List Nat} : vs.all (fun v => Nat.blt v n) = true ↔
      ∀ v, v ∈ vs → v < n :=
    ⟨fun h v hv => Nat.le_of_ble_eq_true (all_true.mp h v hv),
     fun h => all_true.mpr (fun v hv => Nat.ble_eq_true_of_le (h v hv))⟩
  cases e with | mk s o vs =>
    cases s with
    | U => exact False.elim (he rfl)
    | S1 =>
      constructor
      · intro h
        have hh := and_true.mp h
        exact ⟨fun _ => isEmpty_iff.mp hh.1, bounds.mp hh.2⟩
      · intro h
        exact and_true.mpr ⟨isEmpty_iff.mpr (h.1 rfl), bounds.mpr h.2⟩
    | S2 | S3 =>
      exact ⟨fun h => ⟨(fun hs => Stratum.noConfusion hs), bounds.mp h⟩,
        fun h => bounds.mpr h.2⟩

theorem promote_S1_empty {s : Stratum} {o : List Nat} (h : promote s o = .S1) : o = [] := by
  cases s <;> cases o <;> first | rfl | exact Stratum.noConfusion h

/-- Promotion respects every valid upper bound, including the S1 boundary. -/
theorem promote_le {s : Stratum} {o : List Nat} {u : TaintEffect} {n : Nat}
    (hu : u.stratum ≠ .U) (hv : u.validate n = true)
    (hs : s.rank ≤ u.stratum.rank) (ho : ∀ x, x ∈ o → x ∈ u.offers) :
    (promote s o).rank ≤ u.stratum.rank := by
  cases s with
  | S2 | S3 | U => exact hs
  | S1 =>
    cases o with
    | nil => exact hs
    | cons x xs =>
      cases ht : u.stratum with
      | S1 =>
        have he := ((validate_nonU_iff hu).mp hv).1 ht
        have hm := ho x (.head _)
        rw [he] at hm
        cases hm
      | S2 => exact Nat.le_refl _
      | S3 => exact Nat.le.step (Nat.le_refl _)
      | U => exact False.elim (hu ht)

/-- Strong form: only the upper bound needs to be well formed. -/
theorem join_lub_of_valid_upper {a b c u : TaintEffect} {n : Nat}
    (ha : a.stratum ≠ .U) (hb : b.stratum ≠ .U) (hu : u.stratum ≠ .U)
    (vu : u.validate n = true) (hj : a.join b = some c)
    (hau : a.leTaint u = true) (hbu : b.leTaint u = true) : c.leTaint u = true := by
  have h := (le_nonU_iff ha hu).mp hau
  have k := (le_nonU_iff hb hu).mp hbu
  rw [join_nonU ha hb] at hj
  cases Option.some.inj hj
  have ho : ∀ x, x ∈ unionList a.offers b.offers → x ∈ u.offers :=
    fun x hx => (unionList_mem.mp hx).elim (h.2.1 x) (k.2.1 x)
  exact (le_nonU_iff (joined_nonU ha hb) hu).mpr
    ⟨promote_le hu vu (maxStratum_le h.1 k.1) ho, ho,
      fun x hx => (unionList_mem.mp hx).elim (h.2.2 x) (k.2.2 x)⟩

theorem join_lub {n : Nat} {a b c u : TaintEffect}
    (ha : a.stratum ≠ .U) (hb : b.stratum ≠ .U) (vu : u.validate n = true)
    (hj : a.join b = some c) (hau : a.leTaint u = true) (hbu : b.leTaint u = true) :
    c.leTaint u = true :=
  join_lub_of_valid_upper ha hb (fun eq => ha ((leTaint_u_isolated hau).mpr eq)) vu hj hau hbu

theorem join_preserves_validate {n : Nat} {a b c : TaintEffect}
    (va : a.validate n = true) (vb : b.validate n = true) (hj : a.join b = some c) :
    c.validate n = true := by
  cases hs : a.stratum with
  | U =>
    cases ht : b.stratum <;> unfold join isReadingU at hj <;> rw [hs, ht] at hj
    all_goals cases hj
    rfl
  | S1 | S2 | S3 =>
    have ha : a.stratum ≠ .U := by rw [hs]; intro h; cases h
    have hb : b.stratum ≠ .U := fun h => ha ((leTaint_u_isolated (join_le_left hj)).mpr
      ((leTaint_u_isolated (join_le_right hj)).mp h))
    have av := ((validate_nonU_iff ha).mp va).2
    have bv := ((validate_nonU_iff hb).mp vb).2
    rw [join_nonU ha hb] at hj
    cases Option.some.inj hj
    apply (validate_nonU_iff (joined_nonU ha hb)).mpr
    exact ⟨(fun h => promote_S1_empty h),
      fun v hv => (unionList_mem.mp hv).elim (av v) (bv v)⟩

theorem join_cleanS1_clean : cleanS1.join cleanS1 = some cleanS1 := rfl

theorem forbidReadingU_iff {e : TaintEffect} : e.forbidReadingU = true ↔ e.stratum ≠ .U := by
  cases e with | mk s o v =>
    cases s <;> constructor <;> intro h
    all_goals first | rfl | exact (fun he => Stratum.noConfusion he) | exact Bool.noConfusion h | exact False.elim (h rfl)

theorem substEffVars_of_nonU {e : TaintEffect} {args : List TaintEffect} (he : e.stratum ≠ .U) :
    e.substEffVars args = substLoop args e.effVars e.base := by
  unfold substEffVars
  rw [forbidReadingU_iff.mpr he]
  rfl

theorem substEffVars_forbids_u_self {e : TaintEffect} {args : List TaintEffect}
    (he : e.stratum = .U) : e.substEffVars args = none := by
  unfold substEffVars forbidReadingU
  rw [he]
  rfl

theorem substEffVars_success {e r : TaintEffect} {args : List TaintEffect}
    (h : e.substEffVars args = some r) :
    e.stratum ≠ .U ∧ substLoop args e.effVars e.base = some r := by
  unfold substEffVars at h
  cases hf : e.forbidReadingU with
  | false => rw [hf] at h; cases h
  | true =>
    rw [hf] at h
    exact ⟨forbidReadingU_iff.mp hf, h⟩

theorem substLoop_step {args : List TaintEffect} {v : Nat} {vs : List Nat}
    {acc r : TaintEffect} (h : substLoop args (v :: vs) acc = some r) :
    ∃ arg next, args[v]? = some arg ∧ arg.stratum ≠ .U ∧
      acc.join arg = some next ∧ substLoop args vs next = some r := by
  cases hg : args[v]? with
  | none => rw [substLoop, hg] at h; cases h
  | some arg =>
    rw [substLoop, hg] at h
    change (if arg.forbidReadingU then
      (match acc.join arg with | none => none | some next => substLoop args vs next)
      else none) = some r at h
    cases hf : arg.forbidReadingU with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf] at h
      change (match acc.join arg with | none => none | some next => substLoop args vs next) = some r at h
      cases hj : acc.join arg with
      | none => rw [hj] at h; cases h
      | some next =>
        rw [hj] at h
        exact ⟨arg, next, rfl, forbidReadingU_iff.mp hf, hj, h⟩

private theorem loop_bounds {args : List TaintEffect} {vs : List Nat} {acc r : TaintEffect}
    (h : substLoop args vs acc = some r) :
    acc.leTaint r = true ∧ ∀ v, v ∈ vs →
      ∃ arg, args[v]? = some arg ∧ arg.stratum ≠ .U ∧ arg.leTaint r = true := by
  induction vs generalizing acc with
  | nil =>
    cases Option.some.inj h
    exact ⟨leTaint_refl _, fun _ hm => nomatch hm⟩
  | cons v vs ih =>
    obtain ⟨arg, next, hv, hg, hj, tail⟩ := substLoop_step h
    obtain ⟨hn, rest⟩ := ih tail
    refine ⟨leTaint_trans (join_le_left hj) hn, ?_⟩
    intro w hw
    cases hw with
    | head => exact ⟨arg, hv, hg, leTaint_trans (join_le_right hj) hn⟩
    | tail _ hm => exact rest w hm

theorem substEffVars_ge_base {e r : TaintEffect} {args : List TaintEffect}
    (h : e.substEffVars args = some r) : e.base.leTaint r = true :=
  (loop_bounds (substEffVars_success h).2).1

theorem substEffVars_preserves_nonU {e r : TaintEffect} {args : List TaintEffect}
    (h : e.substEffVars args = some r) : r.stratum ≠ .U :=
  fun hr => (substEffVars_success h).1 ((leTaint_u_isolated (substEffVars_ge_base h)).mpr hr)

theorem substEffVars_ge_arg {e r arg : TaintEffect} {args : List TaintEffect} {v : Nat}
    (h : e.substEffVars args = some r) (hm : v ∈ e.effVars) (hv : args[v]? = some arg) :
    arg.leTaint r = true := by
  obtain ⟨found, hf, _, le⟩ := (loop_bounds (substEffVars_success h).2).2 v hm
  cases Option.some.inj (hf.symm.trans hv)
  exact le

theorem substEffVars_forbids_u_arg {e arg : TaintEffect} {args : List TaintEffect} {v : Nat}
    (hm : v ∈ e.effVars) (hv : args[v]? = some arg) (hu : arg.stratum = .U) :
    e.substEffVars args = none := by
  cases h : e.substEffVars args with
  | none => rfl
  | some r =>
    have hr := (leTaint_u_isolated (substEffVars_ge_arg h hm hv)).mp hu
    exact False.elim (substEffVars_preserves_nonU h hr)

/-- Both entry-point and referenced-argument reading isolation. -/
theorem substEffVars_forbids_u (e : TaintEffect) (args : List TaintEffect) :
    (e.stratum = .U → e.substEffVars args = none) ∧
    (∀ (v : Nat) (arg : TaintEffect), v ∈ e.effVars → args[v]? = some arg →
      arg.stratum = .U → e.substEffVars args = none) :=
  ⟨substEffVars_forbids_u_self, fun _ _ hv hg hu => substEffVars_forbids_u_arg hv hg hu⟩

private theorem loop_le_bound {m : Nat} {args : List TaintEffect} {vs : List Nat}
    {acc r u : TaintEffect} (valid : u.validate m = true) (ha : acc.stratum ≠ .U)
    (le : acc.leTaint u = true)
    (bounds : ∀ v, v ∈ vs → ∀ arg, args[v]? = some arg → arg.leTaint u = true)
    (h : substLoop args vs acc = some r) : r.leTaint u = true := by
  induction vs generalizing acc with
  | nil => cases Option.some.inj h; exact le
  | cons v vs ih =>
    obtain ⟨arg, next, hv, hg, hj, tail⟩ := substLoop_step h
    have hn : next.stratum ≠ .U := fun eq => ha ((leTaint_u_isolated (join_le_left hj)).mpr eq)
    exact ih hn (join_lub ha hg valid hj le (bounds v (.head _) arg hv))
      (fun w hm => bounds w (.tail _ hm)) tail

theorem substEffVars_monotone {m : Nat} {e1 e2 r1 r2 : TaintEffect}
    {args1 args2 : List TaintEffect} (he : e1.leTaint e2 = true)
    (h1 : e1.stratum ≠ .U) (h2 : e2.stratum ≠ .U) (_length : args1.length = args2.length)
    (pointwise : ∀ (i : Nat) (a1 a2 : TaintEffect), args1[i]? = some a1 → args2[i]? = some a2 → a1.leTaint a2 = true)
    (run1 : e1.substEffVars args1 = some r1) (run2 : e2.substEffVars args2 = some r2)
    (valid : r2.validate m = true) : r1.leTaint r2 = true := by
  have parts := (le_nonU_iff h1 h2).mp he
  have bases : e1.base.leTaint e2.base = true :=
    (le_nonU_iff (a := e1.base) (b := e2.base) h1 h2).mpr
      ⟨parts.1, parts.2.1, fun _ hm => nomatch hm⟩
  apply loop_le_bound (acc := e1.base) valid h1 (leTaint_trans bases (substEffVars_ge_base run2)) _
    (substEffVars_success run1).2
  intro i hm a1 hi
  obtain ⟨a2, hj, _, upper⟩ := (loop_bounds (substEffVars_success run2).2).2 i (parts.2.2 i hm)
  exact leTaint_trans (pointwise i a1 a2 hi hj) upper

private theorem loop_valid {m : Nat} {args : List TaintEffect} {vs : List Nat}
    {acc : TaintEffect} (ha : acc.stratum ≠ .U) (va : acc.validate m = true)
    (indices : ∀ v, v ∈ vs → v < args.length)
    (valid : ∀ a, a ∈ args → a.validate m = true ∧ a.stratum ≠ .U) :
    ∃ r, substLoop args vs acc = some r ∧ r.validate m = true ∧ r.stratum ≠ .U := by
  induction vs generalizing acc with
  | nil => exact ⟨acc, rfl, va, ha⟩
  | cons v vs ih =>
    have idx := indices v (.head _)
    obtain ⟨varg, harg⟩ := valid args[v] (List.getElem_mem idx)
    have hj := join_nonU ha harg
    obtain ⟨r, tail, vr, hr⟩ := ih (joined_nonU ha harg) (join_preserves_validate va varg hj)
      (fun w hm => indices w (.tail _ hm))
    refine ⟨r, ?_, vr, hr⟩
    unfold substLoop
    rw [lookupEffect_get idx]
    dsimp only
    rw [forbidReadingU_iff.mpr harg]
    rw [hj]
    exact tail

theorem substEffVars_preserves_validate {m : Nat} {e : TaintEffect} {args : List TaintEffect}
    (ve : e.validate args.length = true) (he : e.stratum ≠ .U)
    (valid : ∀ a, a ∈ args → a.validate m = true ∧ a.stratum ≠ .U) :
    ∃ r, e.substEffVars args = some r ∧ r.validate m = true ∧ r.stratum ≠ .U := by
  have parts := (validate_nonU_iff he).mp ve
  have vb : e.base.validate m = true :=
    (validate_nonU_iff (e := e.base) he).mpr ⟨parts.1, fun _ hm => nomatch hm⟩
  unfold substEffVars
  rw [forbidReadingU_iff.mpr he]
  exact loop_valid (acc := e.base) he vb (fun v hv => parts.2 v hv) valid

end TaintEffect

/-! K-ATK-6 distinguishes lexicographic sorting of lists from logical inclusion. -/

def lexLtList : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then lexLtList xs ys else Nat.blt x y

theorem katk6_lex_not_subset_lattice :
    lexLtList [1] [2] = true ∧ (TaintEffect.s2 [1]).leTaint (TaintEffect.s2 [2]) = false ∧
      (TaintEffect.s2 [2]).leTaint (TaintEffect.s2 [1]) = false := ⟨rfl, rfl, rfl⟩

theorem katk6_s1_with_offer_invalid (n : Nat) :
    ({ stratum := .S1, offers := [1], effVars := [] } : TaintEffect).validate n = false := rfl

/-! K-ATK-8 keeps metadata keys and registration outside the logical declaration table. -/

structure LogicalConstId where
  val : Nat

structure OfferMetaId where
  val : Nat

structure ReadingMetaId where
  val : Nat

structure OfferMeta where
  id : OfferMetaId
  name : String
  summary : String

structure ReadingMeta where
  id : ReadingMetaId
  name : String
  summary : String

structure MetadataTable where
  offers : List OfferMeta := []
  readings : List ReadingMeta := []

def MetadataTable.registerOffer (t : MetadataTable) (offer : OfferMeta)
    (hasLeanAnchors : Bool) : Option MetadataTable :=
  if hasLeanAnchors then none else
    some { t with offers := offer :: t.offers.filter (fun old => old.id.val != offer.id.val) }

def MetadataTable.registerReading (t : MetadataTable) (reading : ReadingMeta) : MetadataTable :=
  { t with readings := reading :: t.readings.filter (fun old => old.id.val != reading.id.val) }

theorem katk8_offer_lean_anchor_rejected (t : MetadataTable) (offer : OfferMeta) :
    t.registerOffer offer true = none := rfl

/-- A key can be routed to a table without erasing its namespace. -/
inductive TableKey where
  | logical (id : LogicalConstId)
  | offer (id : OfferMetaId)
  | reading (id : ReadingMetaId)

/-- Logical payloads are arbitrary. Registration only consumes the metadata component. -/
structure DeclarationTables (α : Type) where
  logical : List (LogicalConstId × α)
  metadata : MetadataTable

def DeclarationTables.registerOffer (t : DeclarationTables α) (offer : OfferMeta)
    (hasLeanAnchors : Bool) : Option (DeclarationTables α) :=
  (t.metadata.registerOffer offer hasLeanAnchors).map (fun m => { t with metadata := m })

def DeclarationTables.registerReading (t : DeclarationTables α) (reading : ReadingMeta) :
    DeclarationTables α :=
  { t with metadata := t.metadata.registerReading reading }

theorem metadata_disjoint_from_logical_consts {α : Type} (t : DeclarationTables α)
    (logicalId : LogicalConstId) (offer : OfferMeta) (reading : ReadingMeta) :
    TableKey.logical logicalId ≠ .offer offer.id ∧ TableKey.logical logicalId ≠ .reading reading.id ∧
    (∀ anchors t', t.registerOffer offer anchors = some t' → t'.logical = t.logical) ∧
    (t.registerReading reading).logical = t.logical := by
  refine ⟨(fun h => nomatch h), (fun h => nomatch h), ?_, rfl⟩
  intro anchors t' h
  cases anchors <;> cases h
  rfl

end DaoliUCIC
