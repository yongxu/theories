import GeneralInquiry

/-! What must a reader be able to recheck before withdrawing a reason?
    Public: which releases a revision suppressed, all changes in cost,
    the identity of the scored cases, and the right to withdraw.
    Private: whether each released item was harmful. This assumption is
    essential: the final theorem shows what trusted totals alone reveal. -/
set_option autoImplicit false
namespace Participation.Withdrawal
variable {K : Type} [DecidableEq K]

/-- A refusal changes only use. Restoring the old rule adds no harm exactly
    when every formerly withheld use was harmless. Keys can be shared. -/
def clear (changed : List K) (bad : K → Bool) :=
  ∀ x ∈ changed, bad x = false

/-- Only the answers actually purchased may be used. The alternative
    archives allowed here can freely vary any unseen grade. -/
def certified (changed paid : List K) (bad : K → Bool) :=
  ∀ other : K → Bool, (∀ x ∈ paid, bad x = other x) → clear changed other

theorem receipts (changed paid : List K) (bad : K → Bool) :
    certified changed paid bad ↔ clear changed bad ∧ changed ⊆ paid := by
  constructor
  · intro valid
    refine ⟨valid bad (fun _ _ => rfl),?_⟩
    intro x affected
    refine Classical.byContradiction fun missed => ?_
    let alt := fun k => if k = x then true else bad k
    have same : ∀ k ∈ paid, bad k = alt k := by
      intro k mem
      have ne : k ≠ x := fun h => missed (h ▸ mem)
      simp [alt,ne]
    have wrong := valid alt same x affected
    simp [alt] at wrong
  · rintro ⟨h,sub⟩ other eq x hx
    exact (eq x (sub hx)).symm.trans (h x hx)

theorem enough {keys paid : List K} (once : keys.Nodup) (sub : keys ⊆ paid) :
    keys.length ≤ paid.length := by
  induction keys generalizing paid with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside,unique⟩ := List.nodup_cons.mp once
    have mem := sub List.mem_cons_self
    have inc : xs ⊆ paid.erase x := by
      intro y hy
      have ne : y ≠ x := fun h => outside (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    have fewer := ih unique inc
    rw [List.length_erase_of_mem mem] at fewer
    have more := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

def affordable (changed : List K) (bad : K → Bool) (budget : Nat) :=
  ∃ paid : List K, paid.length ≤ budget ∧ certified changed paid bad

theorem exact (keys : List K) (once : keys.Nodup) (bad : K → Bool) (budget : Nat) :
    affordable keys bad budget ↔ clear keys bad ∧ keys.length ≤ budget := by
  constructor
  · rintro ⟨paid,cap,h⟩
    obtain ⟨ok,sub⟩ := (receipts keys paid bad).mp h
    exact ⟨ok,Nat.le_trans (enough once sub) cap⟩
  · rintro ⟨ok,cap⟩
    exact ⟨keys,cap,(receipts keys keys bad).mpr ⟨ok,fun _ h => h⟩⟩

/-- A specific harmful release outside the disputed set must also come
    with its receipt. Recoverability here is for this archive. The reader
    may have to try multiple locations to discover which one it is. -/
theorem extra (keys : List K) (once : keys.Nodup) (bad : K → Bool)
    (x : K) (hit : bad x = true) (budget : Nat) :
    (∃ paid : List K, paid.length ≤ budget ∧ certified keys paid bad ∧ x ∈ paid) ↔
    clear keys bad ∧ keys.length + 1 ≤ budget := by
  constructor
  · rintro ⟨paid,cap,h,mem⟩
    obtain ⟨ok,sub⟩ := (receipts keys paid bad).mp h
    have out : x ∉ keys := fun hx => Bool.noConfusion (hit.symm.trans (ok x hx))
    have full := List.nodup_cons.mpr (And.intro out once)
    have all : x :: keys ⊆ paid := by
      intro y hy
      rcases List.mem_cons.mp hy with eq|rest
      · exact eq.symm ▸ mem
      · exact sub rest
    exact ⟨ok,Nat.le_trans (enough full all) cap⟩
  · rintro ⟨ok,cap⟩
    exact ⟨x :: keys,cap,(receipts keys _ bad).mpr
      ⟨ok,fun _ h => List.mem_cons_of_mem _ h⟩,List.mem_cons_self⟩

/-- Trusting the two total harm counts changes the information available.
    Count positions (possibly repeated keys), not the number of paid items.
    The revised rule is a filter on exactly the original releases. -/
theorem totals {P : Type} (items : List P) (use harm : P → Bool) :
    items.countP harm = items.countP (fun i => use i && harm i) +
      items.countP (fun i => !use i && harm i) := by
  induction items with
  | nil => rfl
  | cons h t ih =>
    simp only [List.countP_cons]
    cases v : use h <;> cases a : harm h <;> simp <;> omega

theorem certifiedTotals {P : Type} (items : List P) (use harm : P → Bool) :
    items.countP harm = items.countP (fun i => use i && harm i) ↔
      ∀ i ∈ items, use i = false → harm i = false := by
  have fact := totals items use harm
  have zero : items.countP harm = items.countP (fun i => use i && harm i) ↔
      items.countP (fun i => !use i && harm i) = 0 := by omega
  rw [zero, List.countP_eq_zero]
  constructor
  · intro ok i hi skip
    simpa [skip] using ok i hi
  · intro ok i hi
    cases h : use i
    · simp [ok i hi h]
    · simp

/-! A reader may select the next address after each reply and may meet a
    missing page. Only a returned, visible grade counts as evidence. -/
open GeneralInquiry
abbrev Audit (K : Type) := Plan K Bool (Option Bool)

def reply (visible bad : K → Bool) (key : K) : Option Bool :=
  if visible key then some (bad key) else none

def answers (visible bad : K → Bool) : {n : Nat} → Audit K n → Bool
  | _, .unavailable => false
  | _, .stop r => r
  | _, .probe key f => answers visible bad (f (reply visible bad key))

def opened (visible bad : K → Bool) : {n : Nat} → Audit K n → List K
  | _, .unavailable | _, .stop _ => []
  | _, .probe key f =>
    let rest := opened visible bad (f (reply visible bad key))
    if visible key then key :: rest else rest

variable {n : Nat}

omit [DecidableEq K] in
theorem sameReturn (visible a b : K → Bool) (plan : Audit K n)
    (same : ∀ k ∈ opened visible a plan, a k = b k) :
    answers visible a plan = answers visible b plan := by
  induction plan with
  | unavailable | stop => rfl
  | probe x f ih =>
    have equal : reply visible a x = reply visible b x := by
      cases hx : visible x
      · simp [reply,hx]
      · have h := same x (by simp [opened,hx])
        simp [reply,hx,h]
    simp only [answers,← equal]
    apply ih
    intro k reach
    apply same
    cases h : visible x <;> simp [opened,h,reach]

theorem adaptive {keys : List K} (once : keys.Nodup)
    (visible bad : K → Bool) (plan : Audit K n)
    (sound : ∀ alt, answers visible alt plan = true → clear keys alt)
    (yes : answers visible bad plan = true) :
    keys ⊆ opened visible bad plan ∧ keys.length ≤ (opened visible bad plan).length := by
  have h : certified keys (opened visible bad plan) bad :=
    fun other obs => sound other ((sameReturn visible bad other plan obs).symm.trans yes)
  have sub := ((receipts _ _ _).mp h).2
  exact ⟨sub,enough once sub⟩

omit [DecidableEq K] in
theorem received (visible bad : K → Bool) (plan : Audit K n) :
    ∀ k ∈ opened visible bad plan, visible k = true := by
  induction plan with
  | unavailable | stop => simp [opened]
  | probe x f ih =>
    intro k seen
    cases h : visible x
    · simp [opened,h] at seen
      exact ih _ _ seen
    · simp [opened,h] at seen
      rcases seen with eq|read
      · exact eq.symm ▸ h
      · exact ih _ _ read

theorem missing {keys : List K} (once : keys.Nodup)
    (visible bad : K → Bool) (plan : Audit K n)
    (sound : ∀ alt, answers visible alt plan = true → clear keys alt)
    {k : K} (need : k ∈ keys) (lost : visible k = false) :
    answers visible bad plan ≠ true := by
  intro yes
  have ok := received visible bad plan k ((adaptive once visible bad plan sound yes).1 need)
  simp [lost] at ok

end Participation.Withdrawal
