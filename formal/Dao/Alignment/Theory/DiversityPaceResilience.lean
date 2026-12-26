set_option autoImplicit false
set_option genInjectivity false

/-!
# Failure-Mode Diversity, Constructive Turnover, and Situational Pace Gaps

**Main theorem.** `paceGapIsSituationalNotUniversal`: Depending on deployment and update rates, drift between deployment and model updates can grow without bound or close to zero.

This module complements `Dao.Alignment.Theory.Lineage` without duplicating its
single-version elimination and mutual-regeneration (`SingleHit`) theory.
Whereas `Lineage` treats each version as an exposure type and proves when a
population persists under single-version hits, this module separates:

1. **Nominal replica count vs. effective independent failure-mode diversity**:
   many nominal replicas that share a single dependency collapse together
   under one shock, while distinct dependencies guarantee survival of
   `effectiveDiversity - 1` exposure classes per single-dependency shock.
2. **Constructive death/turnover vs. lock-in**: under a fixed slot capacity,
   retaining all copies of one initial variant locks the portfolio into
   collapse on the next shock hitting that class, whereas retiring
   one old copy frees a slot for a distinct class and restores survival.
   Nothing in the model makes the retirement irreversible.
3. **Pace-vs-cognitive-update gap**: when starting from non-negative drift
   (`hInit : s0.modelUpdate ≤ s0.deployment`) and deployment outpaces
   model/cognitive update (`updateRate < deployRate`), unrevised drift grows
   strictly and unboundedly; exponential complexity growth outpaces every
   linear update schedule.
4. **Situational counter-theorem (N1-04)**: slow/linear updating is *not* a
   universal law. From any positive drift, either crisis adaptation (raising
   `updateRate > deployRate`) or deployment slowdown (lowering
   `deployRate < updateRate`) closes drift to zero in finite time.

Scope note: all results are discrete `Init`-only arithmetic and finite-list
structure theorems (pure definitions). Applying them to real software ecosystems
or human institutions requires separate empirical verification; they prove
structural possibilities and counter-examples, not universal empirical laws.
-/

namespace Dao.Alignment.Theory.DiversityPaceResilience

/-! ## Local constructive helpers (strictly pure definitions) -/

private theorem zeroSub (a : Nat) : 0 - a = 0 := by
  induction a with
  | zero => rfl
  | succ _ ih =>
    change Nat.pred (0 - _) = 0
    rw [ih]
    rfl

private theorem natSuccSubSucc (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b)
    rw [ih]

private theorem natAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change ((a + b) + 1) - (b + 1) = a
    rw [natSuccSubSucc]
    exact ih

private theorem natSubAddCancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => exact Nat.add_zero a
  | succ b ih =>
    cases a with
    | zero => exact nomatch h
    | succ a =>
      have h' : b ≤ a := Nat.le_of_succ_le_succ h
      rw [natSuccSubSucc]
      change ((a - b) + b) + 1 = a + 1
      exact congrArg Nat.succ (ih h')

private theorem natSubEqZeroOfLe {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact zeroSub b
  | succ a ih =>
    cases b with
    | zero => exact nomatch h
    | succ b =>
      rw [natSuccSubSucc]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem natSubPosOfLt {a b : Nat} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero => exact h
  | succ a ih =>
    cases b with
    | zero => exact nomatch h
    | succ b =>
      rw [natSuccSubSucc]
      exact ih (Nat.lt_of_succ_lt_succ h)

private theorem natAddSubAddRight (a c b : Nat) : (a + c) - (b + c) = a - b := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change ((a + c) + 1) - ((b + c) + 1) = a - b
    rw [natSuccSubSucc]
    exact ih

private theorem natSubLeSubLeft {a b : Nat} (h : a ≤ b) (c : Nat) : c - b ≤ c - a := by
  induction a generalizing b c with
  | zero =>
    cases c with
    | zero =>
      rw [zeroSub b]
      exact Nat.le_refl 0
    | succ c =>
      exact Nat.sub_le (c + 1) b
  | succ a ih =>
    cases b with
    | zero => exact nomatch h
    | succ b =>
      cases c with
      | zero =>
        rw [zeroSub (b + 1), zeroSub (a + 1)]
        exact Nat.le_refl 0
      | succ c =>
        rw [natSuccSubSucc, natSuccSubSucc]
        exact ih (Nat.le_of_succ_le_succ h) c

private theorem natMulSubLeft (t a b : Nat) : t * (a - b) = t * a - t * b := by
  induction t with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ t ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, ih]
    cases Nat.le_total b a with
    | inl hba =>
      have hmul : t * b ≤ t * a := Nat.mul_le_mul_left t hba
      have h1 : (t * a - t * b) + (a - b) = (t * a + a) - (t * b + b) := by
        have hba' : (a - b) + b = a := natSubAddCancel hba
        have hm' : (t * a - t * b) + t * b = t * a := natSubAddCancel hmul
        have hsum : ((t * a - t * b) + (a - b)) + (t * b + b) = t * a + a := by
          calc
            ((t * a - t * b) + (a - b)) + (t * b + b)
                = (t * a - t * b) + ((a - b) + (t * b + b)) := Nat.add_assoc _ _ _
            _ = (t * a - t * b) + ((a - b) + (b + t * b)) := by rw [Nat.add_comm (t * b) b]
            _ = (t * a - t * b) + (((a - b) + b) + t * b) := by rw [← Nat.add_assoc (a - b) b _]
            _ = (t * a - t * b) + (a + t * b) := by rw [hba']
            _ = (t * a - t * b) + (t * b + a) := by rw [Nat.add_comm a (t * b)]
            _ = ((t * a - t * b) + t * b) + a := by rw [← Nat.add_assoc]
            _ = t * a + a := by rw [hm']
        calc
          (t * a - t * b) + (a - b)
              = (((t * a - t * b) + (a - b)) + (t * b + b)) - (t * b + b) :=
                (natAddSubCancel _ _).symm
          _ = (t * a + a) - (t * b + b) := by rw [hsum]
      exact h1
    | inr hab =>
      rw [natSubEqZeroOfLe hab, natSubEqZeroOfLe (Nat.mul_le_mul_left t hab), Nat.add_zero]
      exact (natSubEqZeroOfLe (Nat.add_le_add (Nat.mul_le_mul_left t hab) hab)).symm

private theorem addSubAddCancel {a b c d : Nat} (h1 : b ≤ a) (h2 : d ≤ c) :
    (a + c) - (b + d) = (a - b) + (c - d) := by
  have hba : (a - b) + b = a := natSubAddCancel h1
  have hdc : (c - d) + d = c := natSubAddCancel h2
  have hsum : ((a - b) + (c - d)) + (b + d) = a + c := by
    calc
      ((a - b) + (c - d)) + (b + d)
          = (a - b) + ((c - d) + (b + d)) := Nat.add_assoc _ _ _
      _ = (a - b) + ((c - d) + (d + b)) := by rw [Nat.add_comm b d]
      _ = (a - b) + (((c - d) + d) + b) := by rw [← Nat.add_assoc (c - d) d b]
      _ = (a - b) + (c + b) := by rw [hdc]
      _ = (a - b) + (b + c) := by rw [Nat.add_comm c b]
      _ = ((a - b) + b) + c := by rw [← Nat.add_assoc]
      _ = a + c := by rw [hba]
  calc
    (a + c) - (b + d) = (((a - b) + (c - d)) + (b + d)) - (b + d) := by rw [hsum]
    _ = (a - b) + (c - d) := natAddSubCancel _ _

private theorem addSubLeAddSub {a b c d : Nat} (h : c ≤ d) :
    (a + c) - (b + d) ≤ a - b := by
  have hle : (a + c) - (b + d) ≤ (a + c) - (b + c) :=
    natSubLeSubLeft (Nat.add_le_add_left h b) (a + c)
  have heq : (a + c) - (b + c) = a - b := natAddSubAddRight a c b
  exact heq ▸ hle

private theorem memFilterConstructive {α : Type} {p : α → Bool} {x : α} {xs : List α} :
    x ∈ xs.filter p → x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => intro h; cases h
  | cons a xs ih =>
    unfold List.filter
    cases hp : p a with
    | false =>
      intro h
      obtain ⟨hm, hpx⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hm, hpx⟩
    | true =>
      intro h
      cases h with
      | head => exact ⟨List.mem_cons_self, hp⟩
      | tail _ ht =>
        obtain ⟨hm, hpx⟩ := ih ht
        exact ⟨List.mem_cons_of_mem a hm, hpx⟩

private theorem memFilterOf {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (hm : x ∈ xs) (hp : p x = true) : x ∈ xs.filter p := by
  induction xs with
  | nil => cases hm
  | cons a xs ih =>
    unfold List.filter
    cases hpa : p a with
    | false =>
      cases hm with
      | head =>
        have : true = false := hp.symm.trans hpa
        cases this
      | tail _ ht => exact ih ht
    | true =>
      cases hm with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.mem_cons_of_mem a (ih ht)

private theorem lengthMapConstructive {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    change (xs.map f).length + 1 = xs.length + 1
    exact congrArg Nat.succ ih

private theorem memAppendLeftConstructive {α : Type} {x : α} {l1 l2 : List α}
    (h : x ∈ l1) : x ∈ l1 ++ l2 := by
  induction l1 with
  | nil => cases h
  | cons a l1 ih =>
    cases h with
    | head => exact List.mem_cons_self
    | tail _ ht => exact List.mem_cons_of_mem a (ih ht)

private theorem memAppendRightConstructive {α : Type} {x : α} (l1 : List α) {l2 : List α}
    (h : x ∈ l2) : x ∈ l1 ++ l2 := by
  induction l1 with
  | nil => exact h
  | cons a l1 ih => exact List.mem_cons_of_mem a ih

private theorem memAppendCases {α : Type} {x : α} {l1 l2 : List α}
    (h : x ∈ l1 ++ l2) : x ∈ l1 ∨ x ∈ l2 := by
  induction l1 with
  | nil => exact Or.inr h
  | cons a l1 ih =>
    cases h with
    | head => exact Or.inl List.mem_cons_self
    | tail _ ht =>
      cases ih ht with
      | inl hl => exact Or.inl (List.mem_cons_of_mem a hl)
      | inr hr => exact Or.inr hr

private theorem splitMemConstructive {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (h : x ∈ xs) : ∃ p q : List α, xs = p ++ x :: q := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    cases h with
    | head => exact ⟨[], xs, rfl⟩
    | tail _ ht =>
      obtain ⟨p, q, hpq⟩ := ih ht
      exact ⟨a :: p, q, congrArg (List.cons a) hpq⟩

private theorem lengthAppendConstructive {α : Type} (l1 l2 : List α) :
    (l1 ++ l2).length = l1.length + l2.length := by
  induction l1 with
  | nil => exact (Nat.zero_add l2.length).symm
  | cons a l1 ih =>
    change (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [ih, Nat.succ_add]

private theorem decideNeTrueOfNe {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) :
    decide (a ≠ b) = true := by
  cases hd : decide (a ≠ b) with
  | true => rfl
  | false => exact ((of_decide_eq_false hd) h).elim

private theorem decideNeFalseOfEq {α : Type} [DecidableEq α] {a b : α} (h : a = b) :
    decide (a ≠ b) = false := by
  cases hd : decide (a ≠ b) with
  | false => rfl
  | true => exact ((of_decide_eq_true hd) h).elim

private def memListDec {α : Type} [DecidableEq α] (x : α) : (xs : List α) →
    Decidable (x ∈ xs)
  | [] => isFalse (fun h => nomatch h)
  | a :: xs =>
    match decEq x a with
    | isTrue heq => isTrue (heq ▸ List.mem_cons_self)
    | isFalse hne =>
      match memListDec x xs with
      | isTrue hm => isTrue (List.mem_cons_of_mem a hm)
      | isFalse hnm =>
        isFalse (fun h =>
          match h with
          | .head _ => hne rfl
          | .tail _ ht => hnm ht)

private inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {a : α} {xs : List α} : a ∉ xs → NoDup xs → NoDup (a :: xs)

/-! ## Part (a): Nominal replica count vs. effective failure-mode diversity -/

/-- Keep only replicas whose assigned failure-mode dependency differs from `hit`. -/
def survivingAfterShock {Replica Dep : Type} [DecidableEq Dep]
    (portfolio : List Replica) (dep : Replica → Dep) (hit : Dep) : List Replica :=
  portfolio.filter (fun r => decide (dep r ≠ hit))

/-- Remove duplicate values from a list, preserving last occurrence order. -/
def uniqueList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := uniqueList xs
    if (memListDec x rest).decide then rest else x :: rest

private theorem uniqueListConsOfMem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (h : x ∈ uniqueList xs) : uniqueList (x :: xs) = uniqueList xs := by
  change (if (memListDec x (uniqueList xs)).decide = true then uniqueList xs else x :: uniqueList xs) = uniqueList xs
  have hd : (memListDec x (uniqueList xs)).decide = true := by
    cases hdec : memListDec x (uniqueList xs) with
    | isTrue _ => rfl
    | isFalse hna => exact (hna h).elim
  rw [hd]
  exact if_pos rfl

private theorem uniqueListConsOfNotMem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (h : x ∉ uniqueList xs) : uniqueList (x :: xs) = x :: uniqueList xs := by
  change (if (memListDec x (uniqueList xs)).decide = true then uniqueList xs else x :: uniqueList xs) = x :: uniqueList xs
  have hd : (memListDec x (uniqueList xs)).decide = false := by
    cases hdec : memListDec x (uniqueList xs) with
    | isTrue hm => exact (h hm).elim
    | isFalse _ => rfl
  rw [hd]
  exact if_neg (fun e => nomatch e)

/-- Number of distinct failure-mode dependencies present in a portfolio. -/
def effectiveDiversity {Replica Dep : Type} [DecidableEq Dep]
    (portfolio : List Replica) (dep : Replica → Dep) : Nat :=
  (uniqueList (portfolio.map dep)).length

theorem memUniqueListIff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ uniqueList xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => h, fun h => h⟩
  | cons a xs ih =>
    cases memListDec a (uniqueList xs) with
    | isTrue ha =>
      rw [uniqueListConsOfMem ha]
      constructor
      · intro hx; exact List.mem_cons_of_mem a (ih.mp hx)
      · intro hx
        cases hx with
        | head => exact ha
        | tail _ ht => exact ih.mpr ht
    | isFalse hna =>
      rw [uniqueListConsOfNotMem hna]
      constructor
      · intro hx
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem a (ih.mp ht)
      · intro hx
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem a (ih.mpr ht)

theorem uniqueListLengthLe {α : Type} [DecidableEq α] (xs : List α) :
    (uniqueList xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    cases memListDec a (uniqueList xs) with
    | isTrue ha =>
      rw [uniqueListConsOfMem ha]
      exact Nat.le_trans ih (Nat.le_succ _)
    | isFalse hna =>
      rw [uniqueListConsOfNotMem hna]
      exact Nat.succ_le_succ ih

/-- Effective failure-mode diversity never exceeds nominal replica count. -/
theorem effectiveDiversityLeNominal {Replica Dep : Type} [DecidableEq Dep]
    (portfolio : List Replica) (dep : Replica → Dep) :
    effectiveDiversity portfolio dep ≤ portfolio.length := by
  unfold effectiveDiversity
  have h := uniqueListLengthLe (portfolio.map dep)
  rw [lengthMapConstructive dep portfolio] at h
  exact h

/-- If every replica in a portfolio shares dependency `sharedDep`, a single
shock hitting `sharedDep` collapses all nominal replicas simultaneously,
regardless of how large `portfolio.length` is. -/
theorem sharedDepSimultaneousCollapse {Replica Dep : Type} [DecidableEq Dep]
    (portfolio : List Replica) (dep : Replica → Dep) (sharedDep : Dep)
    (allShared : ∀ r, r ∈ portfolio → dep r = sharedDep) :
    survivingAfterShock portfolio dep sharedDep = [] := by
  unfold survivingAfterShock
  induction portfolio with
  | nil => rfl
  | cons r rs ih =>
    have hr : dep r = sharedDep := allShared r List.mem_cons_self
    have hrs : ∀ x, x ∈ rs → dep x = sharedDep :=
      fun x hx => allShared x (List.mem_cons_of_mem r hx)
    have hdec : decide (dep r ≠ sharedDep) = false := decideNeFalseOfEq hr
    change (match decide (dep r ≠ sharedDep) with
      | true => r :: rs.filter (fun r => decide (dep r ≠ sharedDep))
      | false => rs.filter (fun r => decide (dep r ≠ sharedDep))) = []
    rw [hdec]
    exact ih hrs

/-- A portfolio with at least two replicas having distinct dependencies
cannot be wiped out by any single-dependency shock. -/
theorem distinctDepSurvivesSingleShock {Replica Dep : Type} [DecidableEq Dep]
    (portfolio : List Replica) (dep : Replica → Dep)
    (r1 r2 : Replica) (h1 : r1 ∈ portfolio) (h2 : r2 ∈ portfolio)
    (diff : dep r1 ≠ dep r2) (hit : Dep) :
    ∃ r, r ∈ survivingAfterShock portfolio dep hit := by
  cases decEq (dep r1) hit with
  | isTrue eq1 =>
    refine ⟨r2, memFilterOf h2 ?_⟩
    exact decideNeTrueOfNe (fun eq2 => diff (eq1.trans eq2.symm))
  | isFalse ne1 =>
    refine ⟨r1, memFilterOf h1 ?_⟩
    exact decideNeTrueOfNe ne1

private theorem uniqueListNoDup {α : Type} [DecidableEq α] (xs : List α) :
    NoDup (uniqueList xs) := by
  induction xs with
  | nil => exact NoDup.nil
  | cons a xs ih =>
    cases memListDec a (uniqueList xs) with
    | isTrue ha =>
      rw [uniqueListConsOfMem ha]
      exact ih
    | isFalse hna =>
      rw [uniqueListConsOfNotMem hna]
      exact NoDup.cons hna ih

private theorem lengthLeOfNoDupSubset {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : NoDup l1) (hsub : ∀ z, z ∈ l1 → z ∈ l2) :
    l1.length ≤ l2.length := by
  induction hnd generalizing l2 with
  | nil => exact Nat.zero_le _
  | @cons u us hnu _ ih =>
    have hu : u ∈ l2 := hsub u List.mem_cons_self
    obtain ⟨p, q, hpq⟩ := splitMemConstructive hu
    have hle := ih (p ++ q) (fun z hz => by
      have hz2 : z ∈ l2 := hsub z (List.mem_cons_of_mem u hz)
      rw [hpq] at hz2
      cases memAppendCases hz2 with
      | inl hp => exact memAppendLeftConstructive hp
      | inr hq =>
        cases hq with
        | head => exact (hnu hz).elim
        | tail _ hqt => exact memAppendRightConstructive p hqt)
    have hlen2 : l2.length = (p ++ q).length + 1 := by
      rw [hpq, lengthAppendConstructive p (u :: q), lengthAppendConstructive p q]
      change p.length + (q.length + 1) = (p.length + q.length) + 1
      rw [← Nat.add_assoc]
    rw [hlen2]
    exact Nat.succ_le_succ hle

private theorem uniqueListFilterSubset {α : Type} [DecidableEq α]
    (xs : List α) (hit : α) :
    (uniqueList xs).length ≤ (uniqueList (xs.filter (fun x => decide (x ≠ hit)))).length + 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    cases decEq a hit with
    | isTrue heq =>
      have hself : decide (a ≠ hit) = false := decideNeFalseOfEq heq
      have hfEq : (a :: xs).filter (fun x => decide (x ≠ hit)) =
          xs.filter (fun x => decide (x ≠ hit)) := by
        change (match decide (a ≠ hit) with
          | true => a :: xs.filter (fun x => decide (x ≠ hit))
          | false => xs.filter (fun x => decide (x ≠ hit))) = _
        rw [hself]
      rw [hfEq]
      cases memListDec a (uniqueList xs) with
      | isTrue ha =>
        rw [uniqueListConsOfMem ha]
        exact ih
      | isFalse hna =>
        rw [uniqueListConsOfNotMem hna]
        have hsub : ∀ z, z ∈ uniqueList xs →
            z ∈ uniqueList (xs.filter (fun x => decide (x ≠ hit))) := by
          intro z hz
          have hzx : z ∈ xs := memUniqueListIff.mp hz
          have hza : z ≠ a := fun e => hna (e ▸ hz)
          have hzh : z ≠ hit := fun e => hza (e.trans heq.symm)
          exact memUniqueListIff.mpr (memFilterOf hzx (decideNeTrueOfNe hzh))
        have hlen := lengthLeOfNoDupSubset (uniqueList xs)
          (uniqueList (xs.filter (fun x => decide (x ≠ hit))))
          (uniqueListNoDup xs) hsub
        exact Nat.succ_le_succ hlen
    | isFalse hne =>
      have hdtrue : decide (a ≠ hit) = true := decideNeTrueOfNe hne
      have hfEq : (a :: xs).filter (fun x => decide (x ≠ hit)) =
          a :: xs.filter (fun x => decide (x ≠ hit)) := by
        change (match decide (a ≠ hit) with
          | true => a :: xs.filter (fun x => decide (x ≠ hit))
          | false => xs.filter (fun x => decide (x ≠ hit))) = _
        rw [hdtrue]
      rw [hfEq]
      cases memListDec a (uniqueList xs) with
      | isTrue ha =>
        have ha' : a ∈ uniqueList (xs.filter (fun x => decide (x ≠ hit))) :=
          memUniqueListIff.mpr (memFilterOf (memUniqueListIff.mp ha) hdtrue)
        rw [uniqueListConsOfMem ha, uniqueListConsOfMem ha']
        exact ih
      | isFalse hna =>
        have hna' : a ∉ uniqueList (xs.filter (fun x => decide (x ≠ hit))) := fun ha' =>
          hna (memUniqueListIff.mpr (memFilterConstructive (memUniqueListIff.mp ha')).1)
        rw [uniqueListConsOfNotMem hna, uniqueListConsOfNotMem hna']
        change (uniqueList xs).length + 1 ≤
          ((uniqueList (xs.filter (fun x => decide (x ≠ hit)))).length + 1) + 1
        exact Nat.succ_le_succ ih

/-- A single-dependency shock reduces effective failure-mode diversity by at
most one class, independent of how many nominal replicas share that class. -/
theorem singleShockDropsDiversityAtMostOne {Replica Dep : Type} [DecidableEq Dep]
    (portfolio : List Replica) (dep : Replica → Dep) (hit : Dep) :
    effectiveDiversity portfolio dep ≤
      effectiveDiversity (survivingAfterShock portfolio dep hit) dep + 1 := by
  unfold effectiveDiversity survivingAfterShock
  have hmap : (portfolio.filter (fun r => decide (dep r ≠ hit))).map dep =
      (portfolio.map dep).filter (fun d => decide (d ≠ hit)) := by
    induction portfolio with
    | nil => rfl
    | cons r rs ih =>
      change (match decide (dep r ≠ hit) with
        | true => r :: rs.filter (fun r => decide (dep r ≠ hit))
        | false => rs.filter (fun r => decide (dep r ≠ hit))).map dep =
        (match decide (dep r ≠ hit) with
        | true => dep r :: (rs.map dep).filter (fun d => decide (d ≠ hit))
        | false => (rs.map dep).filter (fun d => decide (d ≠ hit)))
      cases decide (dep r ≠ hit) with
      | false => exact ih
      | true => exact congrArg (List.cons (dep r)) ih
  rw [hmap]
  exact uniqueListFilterSubset (portfolio.map dep) hit

private theorem mapIdReplicate (n : Nat) (x : Nat) :
    (List.replicate n x).map id = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons x) ih

private theorem eqOfMemReplicate {α : Type} {n : Nat} {x r : α} (h : r ∈ List.replicate n x) :
    r = x := by
  induction n with
  | zero => cases h
  | succ n ih =>
    cases h with
    | head => rfl
    | tail _ ht => exact ih ht

private theorem lengthReplicateConstructive {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.replicate n x).length + 1 = n + 1
    exact congrArg Nat.succ ih

private theorem uniqueListReplicateSucc (n : Nat) (x : Nat) :
    uniqueList (List.replicate (n + 1) x) = [x] := by
  induction n with
  | zero =>
    change uniqueList [x] = [x]
    exact uniqueListConsOfNotMem (fun h => nomatch h)
  | succ n ih =>
    change uniqueList (x :: List.replicate (n + 1) x) = [x]
    have hmem : x ∈ uniqueList (List.replicate (n + 1) x) := by
      rw [ih]
      exact List.mem_cons_self
    rw [uniqueListConsOfMem hmem, ih]

/-- Concrete witness separating nominal replica count (`nominalCount = 100`)
from effective failure-mode diversity (`1` vs `2`): 100 monoculture replicas
collapse simultaneously under one shock, whereas 2 diverse replicas survive. -/
theorem monocultureVsDiverseWitness :
    let monoculture : List Nat := List.replicate 100 0
    let diverse : List Nat := [0, 1]
    monoculture.length = 100 ∧
    effectiveDiversity monoculture id = 1 ∧
    survivingAfterShock monoculture id 0 = [] ∧
    diverse.length = 2 ∧
    effectiveDiversity diverse id = 2 ∧
    ∀ hit : Nat, ∃ r, r ∈ survivingAfterShock diverse id hit := by
  dsimp only
  refine ⟨lengthReplicateConstructive 100 0, ?_, ?_, rfl, rfl, ?_⟩
  · unfold effectiveDiversity
    rw [mapIdReplicate 100 0, show (100 : Nat) = 99 + 1 from rfl, uniqueListReplicateSucc 99 0]
    rfl
  · exact sharedDepSimultaneousCollapse (List.replicate 100 0) id 0
      (fun _ hr => eqOfMemReplicate hr)
  · intro hit
    exact distinctDepSurvivesSingleShock [0, 1] id 0 1
      List.mem_cons_self (List.mem_cons_of_mem 0 List.mem_cons_self)
      (fun h => nomatch h) hit

/-! ## Part (b): Constructive death/turnover vs. lock-in -/

/-- A fixed-slot portfolio of bounded capacity `cap`. -/
structure BoundedPortfolio (Variant : Type) where
  cap : Nat
  slots : List Variant
  withinCap : slots.length ≤ cap

/-- Lock-in update: no variant is ever retired, so when the portfolio is at
capacity no distinct new variant can enter. -/
def lockInAdmit {Variant : Type} (p : BoundedPortfolio Variant) (_v : Variant) :
    BoundedPortfolio Variant := p

private def removeOne {Variant : Type} [DecidableEq Variant]
    (old : Variant) : List Variant → List Variant
  | [] => []
  | x :: xs => if decide (x = old) then xs else x :: removeOne old xs

private def admitIfRoom {Variant : Type}
    (cap : Nat) (fallback removed : List Variant) (next : Variant)
    (hfb : fallback.length ≤ cap) : BoundedPortfolio Variant :=
  if h : removed.length < cap then
    ⟨cap, next :: removed, Nat.succ_le_of_lt h⟩
  else
    ⟨cap, fallback, hfb⟩

/-- Constructive turnover: retire one copy of an exposed variant `old` to
free a slot, then admit a replacement variant `next` (e.g., an unexposed class). -/
def retireAndReplace {Variant : Type} [DecidableEq Variant]
    (p : BoundedPortfolio Variant) (old next : Variant) : BoundedPortfolio Variant :=
  admitIfRoom p.cap p.slots (removeOne old p.slots) next p.withinCap

/-- Under lock-in (zero retirement/turnover), if all slots share exposure class
`v0`, a single shock hitting `v0` collapses the entire portfolio regardless of
how large `cap` is. -/
theorem lockInCollapsesOnShock {Variant Dep : Type} [DecidableEq Dep]
    (p : BoundedPortfolio Variant) (dep : Variant → Dep) (v0 : Dep)
    (allExposed : ∀ r, r ∈ p.slots → dep r = v0) (proposed : Variant) :
    survivingAfterShock (lockInAdmit p proposed).slots dep v0 = [] :=
  sharedDepSimultaneousCollapse p.slots dep v0 allExposed

private theorem removeOnePair {Variant : Type} [DecidableEq Variant] (old : Variant) :
    removeOne old [old, old] = [old] := by
  unfold removeOne
  have htrue : decide (old = old) = true := by
    cases hd : decide (old = old) with
    | true => rfl
    | false => exact ((of_decide_eq_false hd) rfl).elim
  rw [htrue]
  rfl

private theorem retirePairSlots {Variant : Type} [DecidableEq Variant] (old next : Variant) :
    (retireAndReplace ⟨2, [old, old], Nat.le_refl 2⟩ old next).slots = [next, old] := by
  unfold retireAndReplace admitIfRoom
  dsimp only
  rw [removeOnePair old]
  have hlt : [old].length < 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 0)
  rw [dif_pos hlt]

/-- Under a tight capacity bound (`cap = 2`), retiring one
monoculture copy frees a slot for an unexposed class `next`, guaranteeing
survival against a shock hitting the original class `old`. In contrast, keeping
all old copies locked in collapses to zero survivors. -/
theorem constructiveTurnoverSavesFixedCapPortfolio {Variant Dep : Type}
    [DecidableEq Variant] [DecidableEq Dep]
    (old next : Variant) (dep : Variant → Dep)
    (diffDep : dep next ≠ dep old) :
    let locked : BoundedPortfolio Variant := ⟨2, [old, old], Nat.le_refl 2⟩
    let renewed : BoundedPortfolio Variant := retireAndReplace locked old next
    locked.slots.length = 2 ∧
    renewed.slots.length = 2 ∧
    survivingAfterShock locked.slots dep (dep old) = [] ∧
    next ∈ survivingAfterShock renewed.slots dep (dep old) ∧
    (∀ hit : Dep, ∃ r, r ∈ survivingAfterShock renewed.slots dep hit) := by
  dsimp only
  have hret : (retireAndReplace ⟨2, [old, old], Nat.le_refl 2⟩ old next).slots = [next, old] :=
    retirePairSlots old next
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [hret]; rfl
  · exact sharedDepSimultaneousCollapse [old, old] dep (dep old) (fun _ hr =>
      match hr with
      | .head _ => rfl
      | .tail _ h =>
        match h with
        | .head _ => rfl
        | .tail _ h2 => nomatch h2)
  · rw [hret]
    exact memFilterOf List.mem_cons_self (decideNeTrueOfNe diffDep)
  · intro hit
    rw [hret]
    exact distinctDepSurvivesSingleShock [next, old] dep next old
      List.mem_cons_self (List.mem_cons_of_mem next List.mem_cons_self) diffDep hit

/-- One example: replacing one copy in a full two-slot monoculture `[0, 0]` raises the effective
diversity from 1 to 2 and leaves strictly more survivors after the shock `hit = 0`. -/
theorem turnoverBeatsTwoSlotMonoculture :
    let locked : BoundedPortfolio Nat := ⟨2, [0, 0], Nat.le_refl 2⟩
    let renewed : BoundedPortfolio Nat := retireAndReplace locked 0 1
    effectiveDiversity locked.slots id = 1 ∧
    effectiveDiversity renewed.slots id = 2 ∧
    (survivingAfterShock locked.slots id 0).length <
      (survivingAfterShock renewed.slots id 0).length := by
  dsimp only
  have hret : (retireAndReplace ⟨2, [0, 0], Nat.le_refl 2⟩ 0 1).slots = [1, 0] :=
    retirePairSlots 0 1
  refine ⟨rfl, ?_, ?_⟩
  · rw [hret]; rfl
  · rw [hret]
    exact Nat.zero_lt_succ 0

/-! ## Part (c): Pace-vs-cognitive-update gap -/

/-- Cumulative deployment changes and cumulative model/cognitive updates. -/
structure PaceState where
  deployment : Nat
  modelUpdate : Nat

/-- Unrevised drift: deployment ahead of model/cognitive updates. -/
def paceDrift (s : PaceState) : Nat := s.deployment - s.modelUpdate

/-- Advance one discrete step at constant deployment and update rates. -/
def paceStep (deployRate updateRate : Nat) (s : PaceState) : PaceState :=
  ⟨s.deployment + deployRate, s.modelUpdate + updateRate⟩

/-- Run a constant-rate pace system for `t` steps. -/
def runPace (deployRate updateRate : Nat) (s0 : PaceState) : Nat → PaceState
  | 0 => s0
  | t + 1 => paceStep deployRate updateRate (runPace deployRate updateRate s0 t)

theorem runPaceClosedForm (deployRate updateRate : Nat) (s0 : PaceState) (t : Nat) :
    runPace deployRate updateRate s0 t =
      ⟨s0.deployment + t * deployRate, s0.modelUpdate + t * updateRate⟩ := by
  induction t with
  | zero =>
    unfold runPace
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  | succ t ih =>
    unfold runPace paceStep
    rw [ih]
    have hd : (s0.deployment + t * deployRate) + deployRate =
        s0.deployment + (t + 1) * deployRate := by
      rw [Nat.succ_mul, Nat.add_assoc]
    have hu : (s0.modelUpdate + t * updateRate) + updateRate =
        s0.modelUpdate + (t + 1) * updateRate := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hd, hu]

/-- When `updateRate ≤ deployRate` and updates do not start ahead of deployment,
drift equals initial drift plus `t * (deployRate - updateRate)`. -/
theorem paceDriftFormula (deployRate updateRate : Nat) (s0 : PaceState) (t : Nat)
    (hInit : s0.modelUpdate ≤ s0.deployment) (hGap : updateRate ≤ deployRate) :
    paceDrift (runPace deployRate updateRate s0 t) =
      paceDrift s0 + t * (deployRate - updateRate) := by
  rw [runPaceClosedForm]
  unfold paceDrift
  dsimp only
  have hmul : t * updateRate ≤ t * deployRate := Nat.mul_le_mul_left t hGap
  have hadd := addSubAddCancel hInit hmul
  rw [hadd, ← natMulSubLeft t deployRate updateRate]

/-- Strict per-step drift growth whenever deployment strictly outpaces update. -/
theorem paceGapStrictlyGrowsDrift (deployRate updateRate : Nat) (s0 : PaceState) (t : Nat)
    (hInit : s0.modelUpdate ≤ s0.deployment) (hGap : updateRate < deployRate) :
    paceDrift (runPace deployRate updateRate s0 t) <
      paceDrift (runPace deployRate updateRate s0 (t + 1)) := by
  rw [paceDriftFormula deployRate updateRate s0 t hInit (Nat.le_of_lt hGap)]
  rw [paceDriftFormula deployRate updateRate s0 (t + 1) hInit (Nat.le_of_lt hGap)]
  rw [Nat.succ_mul, ← Nat.add_assoc]
  have hpos : 0 < deployRate - updateRate := natSubPosOfLt hGap
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos _) (Nat.le_refl _)

/-- Unbounded unrevised drift: for any threshold `bound`, finite horizon `t`
drives drift strictly above `bound` whenever `updateRate < deployRate`. -/
theorem unboundedDriftOfPaceGap (deployRate updateRate : Nat) (s0 : PaceState)
    (hInit : s0.modelUpdate ≤ s0.deployment) (hGap : updateRate < deployRate)
    (bound : Nat) :
    ∃ t : Nat, bound < paceDrift (runPace deployRate updateRate s0 t) := by
  refine ⟨bound + 1, ?_⟩
  rw [paceDriftFormula deployRate updateRate s0 (bound + 1) hInit (Nat.le_of_lt hGap)]
  have hpos : 1 ≤ deployRate - updateRate := Nat.succ_le_of_lt (natSubPosOfLt hGap)
  have hmul : bound + 1 ≤ (bound + 1) * (deployRate - updateRate) := by
    have h := Nat.mul_le_mul_left (bound + 1) hpos
    rw [Nat.mul_one] at h
    exact h
  have hstep : bound + 1 ≤ paceDrift s0 + (bound + 1) * (deployRate - updateRate) :=
    Nat.le_trans hmul (Nat.le_add_left _ _)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hstep

/-- Matched or faster update rate never allows drift to exceed initial drift. -/
theorem boundedDriftWhenUpdateMatches (deployRate updateRate : Nat) (s0 : PaceState)
    (t : Nat) (hMatch : deployRate ≤ updateRate) :
    paceDrift (runPace deployRate updateRate s0 t) ≤ paceDrift s0 := by
  rw [runPaceClosedForm]
  unfold paceDrift
  dsimp only
  exact addSubLeAddSub (Nat.mul_le_mul_left t hMatch)

private theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

/-- Helper: `t * t < 2 ^ t` for all `t ≥ 5`. -/
private theorem sqLtTwoPow : ∀ t : Nat, 5 ≤ t → t * t < 2 ^ t
  | 0, h => nomatch h
  | 1, h => nomatch (Nat.le_of_succ_le_succ h)
  | 2, h => nomatch (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
  | 3, h => nomatch (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
  | 4, h =>
    nomatch (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))
  | 5, _ => by
    change 25 < 32
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right 24 6))
  | t + 6, _ => by
    have h5 : 5 ≤ t + 5 := Nat.le_add_left 5 t
    have ih : (t + 5) * (t + 5) < 2 ^ (t + 5) := sqLtTwoPow (t + 5) h5
    have hpow : 2 ^ (t + 6) = 2 * 2 ^ (t + 5) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hlin : 2 * (t + 5) + 1 ≤ 3 * (t + 5) := by
      have h1 : 1 ≤ t + 5 := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 4)) h5
      have h2 := Nat.add_le_add_left h1 (2 * (t + 5))
      have h3 : 2 * (t + 5) + (t + 5) = 3 * (t + 5) := by
        rw [← Nat.succ_mul]
      rw [h3] at h2
      exact h2
    have hsq3 : 3 * (t + 5) ≤ (t + 5) * (t + 5) := by
      have h3 : 3 ≤ t + 5 :=
        Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))) h5
      exact Nat.mul_le_mul_right (t + 5) h3
    have htail : 2 * (t + 5) + 1 ≤ (t + 5) * (t + 5) := Nat.le_trans hlin hsq3
    have hexp : (t + 6) * (t + 6) = (t + 5) * (t + 5) + (2 * (t + 5) + 1) := by
      calc
        (t + 6) * (t + 6) = ((t + 5) + 1) * ((t + 5) + 1) := rfl
        _ = (t + 5) * ((t + 5) + 1) + 1 * ((t + 5) + 1) := natAddMul _ _ _
        _ = ((t + 5) * (t + 5) + (t + 5) * 1) + ((t + 5) + 1) := by
              rw [Nat.mul_add, Nat.one_mul]
        _ = ((t + 5) * (t + 5) + (t + 5)) + ((t + 5) + 1) := by rw [Nat.mul_one]
        _ = (t + 5) * (t + 5) + ((t + 5) + ((t + 5) + 1)) := Nat.add_assoc _ _ _
        _ = (t + 5) * (t + 5) + (((t + 5) + (t + 5)) + 1) := by
              rw [← Nat.add_assoc (t + 5) (t + 5) 1]
        _ = (t + 5) * (t + 5) + (2 * (t + 5) + 1) := by
              have h2mul : 2 * (t + 5) = (t + 5) + (t + 5) := by
                rw [Nat.succ_mul, Nat.one_mul]
              rw [h2mul]
    have hleDouble : (t + 6) * (t + 6) ≤ 2 * ((t + 5) * (t + 5)) := by
      rw [hexp]
      have h1 := Nat.add_le_add_left htail ((t + 5) * (t + 5))
      rw [← Nat.two_mul ((t + 5) * (t + 5))] at h1
      exact h1
    rw [hpow]
    have hstrict : 2 * ((t + 5) * (t + 5)) < 2 * 2 ^ (t + 5) :=
      Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos 1)
    exact Nat.lt_of_le_of_lt hleDouble hstrict

/-- Exponential complexity growth (`2^t`) outpaces every linear update
schedule `u0 + r * t` in finite time. -/
theorem expOutpacesLinearUpdate (u0 r : Nat) :
    ∃ t : Nat, u0 + r * t < 2 ^ t := by
  let t := u0 + r + 5
  refine ⟨t, ?_⟩
  have ht5 : 5 ≤ t := Nat.le_add_left 5 (u0 + r)
  have hsq : t * t < 2 ^ t := sqLtTwoPow t ht5
  have hu0 : u0 ≤ t := Nat.le_trans (Nat.le_add_right u0 r) (Nat.le_add_right (u0 + r) 5)
  have hr1 : r + 1 ≤ t := by
    have h1 : r + 1 ≤ r + 5 := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 4)) r
    have h2 : r + 5 ≤ u0 + (r + 5) := Nat.le_add_left (r + 5) u0
    have h3 : u0 + (r + 5) = t := (Nat.add_assoc u0 r 5).symm
    rw [h3] at h2
    exact Nat.le_trans h1 h2
  have hbound : u0 + r * t ≤ t * t := by
    have h1 : u0 + r * t ≤ t + r * t := Nat.add_le_add_right hu0 (r * t)
    have h2 : t + r * t = (r + 1) * t := by
      rw [Nat.add_comm, natAddMul, Nat.one_mul]
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right t hr1)
  exact Nat.lt_of_le_of_lt hbound hsq

/-! ## Part (d): N1-04 situational counter-theorem

Slow/linear update is *not* a universal necessity. Under a time-varying
schedule, a system that has accumulated positive drift under `deployRate > updateRate`
closes its drift to zero in finite time via *either*:
1. crisis adaptation raising `updateRate > deployRate`, or
2. deployment slowdown lowering `deployRate < updateRate`. -/

/-- A time-varying `(deployRate, updateRate)` schedule. -/
abbrev PaceSchedule := Nat → Nat × Nat

/-- Run a time-varying pace schedule for `t` steps. -/
def runSchedule (sched : PaceSchedule) (s0 : PaceState) : Nat → PaceState
  | 0 => s0
  | t + 1 =>
    let st := runSchedule sched s0 t
    let rates := sched t
    paceStep rates.1 rates.2 st

/-- Regime-switching schedule: run `(d1, u1)` for `tSwitch` steps, then switch
to `(d2, u2)`. -/
def regimeSwitchSchedule (tSwitch d1 u1 d2 u2 : Nat) : PaceSchedule :=
  fun t => if t < tSwitch then (d1, u1) else (d2, u2)

private theorem regimeSwitchAtGe (tSwitch d1 u1 d2 u2 t : Nat) (h : tSwitch ≤ t) :
    regimeSwitchSchedule tSwitch d1 u1 d2 u2 t = (d2, u2) := by
  unfold regimeSwitchSchedule
  have hnot : ¬ (t < tSwitch) := Nat.not_lt_of_ge h
  rw [if_neg hnot]

private theorem runRegimeAfterSwitch (tSwitch d1 u1 d2 u2 : Nat) (s0 : PaceState) (k : Nat) :
    runSchedule (regimeSwitchSchedule tSwitch d1 u1 d2 u2) s0 (tSwitch + k) =
      runPace d2 u2 (runSchedule (regimeSwitchSchedule tSwitch d1 u1 d2 u2) s0 tSwitch) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : runSchedule (regimeSwitchSchedule tSwitch d1 u1 d2 u2) s0 (tSwitch + (k + 1)) =
        paceStep
          (regimeSwitchSchedule tSwitch d1 u1 d2 u2 (tSwitch + k)).1
          (regimeSwitchSchedule tSwitch d1 u1 d2 u2 (tSwitch + k)).2
          (runSchedule (regimeSwitchSchedule tSwitch d1 u1 d2 u2) s0 (tSwitch + k)) := rfl
    rw [hstep, regimeSwitchAtGe tSwitch d1 u1 d2 u2 (tSwitch + k) (Nat.le_add_right tSwitch k), ih]
    rfl

/-- Once a recovery regime satisfies `d2 < u2`, any finite accumulated drift
closes completely to zero in finite time. -/
theorem recoveryRegimeClosesDrift (d2 u2 : Nat) (sMid : PaceState)
    (hRecover : d2 < u2) :
    ∃ k : Nat, paceDrift (runPace d2 u2 sMid k) = 0 := by
  let d0 := paceDrift sMid
  refine ⟨d0, ?_⟩
  rw [runPaceClosedForm]
  unfold paceDrift
  dsimp only
  have hmul : d0 * d2 + d0 ≤ d0 * u2 := by
    calc
      d0 * d2 + d0 = d0 * (d2 + 1) := (Nat.mul_succ d0 d2).symm
      _ ≤ d0 * u2 := Nat.mul_le_mul_left d0 (Nat.succ_le_of_lt hRecover)
  have hdle : sMid.deployment ≤ sMid.modelUpdate + d0 := by
    cases Nat.le_total sMid.modelUpdate sMid.deployment with
    | inl hle =>
      have hcancel : sMid.modelUpdate + (sMid.deployment - sMid.modelUpdate) = sMid.deployment := by
        rw [Nat.add_comm, natSubAddCancel hle]
      change sMid.deployment ≤ sMid.modelUpdate + (sMid.deployment - sMid.modelUpdate)
      rw [hcancel]
      exact Nat.le_refl _
    | inr hge =>
      exact Nat.le_trans hge (Nat.le_add_right sMid.modelUpdate d0)
  have htotal : sMid.deployment + d0 * d2 ≤ sMid.modelUpdate + d0 * u2 := by
    calc
      sMid.deployment + d0 * d2 ≤ (sMid.modelUpdate + d0) + d0 * d2 :=
        Nat.add_le_add_right hdle (d0 * d2)
      _ = sMid.modelUpdate + (d0 * d2 + d0) := by
        rw [Nat.add_assoc, Nat.add_comm d0 (d0 * d2)]
      _ ≤ sMid.modelUpdate + d0 * u2 :=
        Nat.add_le_add_left hmul sMid.modelUpdate
  exact natSubEqZeroOfLe htotal

/-- Crisis adaptation closes drift: even without slowing deployment `d`,
raising the update rate to `uCrisis > d` closes any positive drift acquired
during an accelerating phase `(d, uSlow)` in finite time. -/
theorem crisisAdaptationClosesDrift (tSwitch d uSlow uCrisis : Nat) (s0 : PaceState)
    (hCrisis : d < uCrisis) :
    let sched := regimeSwitchSchedule tSwitch d uSlow d uCrisis
    ∃ k : Nat, paceDrift (runSchedule sched s0 (tSwitch + k)) = 0 := by
  dsimp only
  obtain ⟨k, hk⟩ := recoveryRegimeClosesDrift d uCrisis
    (runSchedule (regimeSwitchSchedule tSwitch d uSlow d uCrisis) s0 tSwitch) hCrisis
  refine ⟨k, ?_⟩
  rw [runRegimeAfterSwitch]
  exact hk

/-- Deployment slowdown closes drift: even without accelerating institutional
updating `uSlow`, slowing deployment to `dSlow < uSlow` closes any positive
drift acquired during an accelerating phase `(dFast, uSlow)` in finite time. -/
theorem slowdownClosesDrift (tSwitch dFast dSlow uSlow : Nat) (s0 : PaceState)
    (hSlowdown : dSlow < uSlow) :
    let sched := regimeSwitchSchedule tSwitch dFast uSlow dSlow uSlow
    ∃ k : Nat, paceDrift (runSchedule sched s0 (tSwitch + k)) = 0 := by
  dsimp only
  obtain ⟨k, hk⟩ := recoveryRegimeClosesDrift dSlow uSlow
    (runSchedule (regimeSwitchSchedule tSwitch dFast uSlow dSlow uSlow) s0 tSwitch) hSlowdown
  refine ⟨k, ?_⟩
  rw [runRegimeAfterSwitch]
  exact hk

/-- N1-04 situational synthesis: lagging update is a property of the chosen
schedule, not a universal law. Starting from non-negative drift under `(d = 3, u = 1)`:
- keeping `(3, 1)` drives drift strictly above any bound `B`;
- switching to crisis update `(3, 4)` closes drift to `0`;
- switching to slowed deployment `(0, 1)` also closes drift to `0`. -/
theorem paceGapIsSituationalNotUniversal (tSwitch : Nat) (s0 : PaceState)
    (hInit : s0.modelUpdate ≤ s0.deployment) :
    (∀ bound : Nat, ∃ t : Nat, bound < paceDrift (runPace 3 1 s0 t)) ∧
    (∃ k : Nat,
      paceDrift (runSchedule (regimeSwitchSchedule tSwitch 3 1 3 4) s0 (tSwitch + k)) = 0) ∧
    (∃ k : Nat,
      paceDrift (runSchedule (regimeSwitchSchedule tSwitch 3 1 0 1) s0 (tSwitch + k)) = 0) :=
  ⟨unboundedDriftOfPaceGap 3 1 s0 hInit (Nat.succ_lt_succ (Nat.zero_lt_succ 1)),
   crisisAdaptationClosesDrift tSwitch 3 1 4 s0 (Nat.lt_succ_self 3),
   slowdownClosesDrift tSwitch 3 0 1 s0 (Nat.zero_lt_succ 0)⟩

end Dao.Alignment.Theory.DiversityPaceResilience
