import Init

/- A fixed finite supply schedule. What is offered at each step comes
    from outside, while what remains *available* depends on all the takes.
    A plan may leave any number of slots unused. All feasible continuations
    count in the optimization, even after alternatives to the actual path. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates

variable {X : Type}
abbrev Plan (X : Type) := List (Option X)
abbrev Sheet (X : Type) := List (List X)

def feasible : Sheet X → Plan X → Prop
  | [],[] => True
  | _::ls,none::p => feasible ls p
  | l::ls,some x::p => x ∈ l ∧ some x ∉ p ∧ feasible ls p
  | _,_ => False

/-- The unused opportunity may involve any later position. -/
def delayed : Sheet X → Plan X → Prop
  | l::ls,none::p => (∃ x ∈ l, some x ∈ p) ∨ delayed ls p
  | _::ls,some _::p => delayed ls p
  | _,_ => False

def total (d : Nat → Nat) (u : Option X → Nat) : Plan X → Nat
  | [] => 0
  | a::p => d (p.length + 1) * u a + total d u p

def earlierBetter (d : Nat → Nat) := ∀ n, d n < d (n+1)

def unique (d : Nat → Nat) (u : Option X → Nat) (ls : Sheet X) (p : Plan X) :=
  ∀ q, feasible ls q → q ≠ p → total d u q < total d u p

variable {d : Nat → Nat} {u : Option X → Nat} {p q : Plan X} {ls : Sheet X}

theorem length_eq (h : feasible ls p) : p.length = ls.length := by
  induction ls generalizing p with
  | nil => cases p <;> simp_all [feasible]
  | cons l ls ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      cases a with
      | none => exact congrArg Nat.succ (ih h)
      | some x => exact congrArg Nat.succ (ih h.2.2)

theorem later (early : earlierBetter d) {i n : Nat} (h : i ≤ n) : d i ≤ d n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step le ih => exact Nat.le_trans ih (Nat.le_of_lt (early _))

/-- Replace one occurrence of taking x with a wait, preserving every
    other action and date. The one-use law makes this edit unique. -/
inductive deleteAt (x : X) : Plan X → Plan X → Prop
  | here (p : Plan X) : deleteAt x (some x::p) (none::p)
  | later {p q : Plan X} (a : Option X) (h : deleteAt x p q) :
      deleteAt x (a::p) (a::q)

/-- Removing just one take creates a slot. Account for what waiting
    would pay at precisely that date. -/
theorem omitOne (u : Option X → Nat) (d : Nat → Nat)
    (hp : feasible ls p) {x : X} (has : some x ∈ p) :
    ∃ q i, deleteAt x p q ∧ feasible ls q ∧ 0 < i ∧ i ≤ p.length ∧ some x ∉ q ∧
      (∀ y, some y ∈ q → some y ∈ p) ∧
      total d u p + d i * u none = total d u q + d i * u (some x) := by
  induction ls generalizing p with
  | nil => cases p <;> contradiction
  | cons l ls ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      have tail : feasible ls p := by cases a; exact hp; exact hp.2.2
      rcases List.mem_cons.mp has with eq | mem
      · subst a
        refine ⟨none::p,p.length + 1,.here _,tail,Nat.succ_pos _,Nat.le_refl _,?_,?_,?_⟩
        · simpa using hp.2.1
        · intro y hy
          exact List.mem_cons_of_mem _ ((List.mem_cons.mp hy).resolve_left (by simp))
        · rw [total,total]; omega
      · obtain ⟨q,i,edit,ok,pos,le,missing,subset,cost⟩ := ih tail mem
        have same := (length_eq ok).trans (length_eq tail).symm
        refine ⟨a::q,i,.later a edit,?_,pos,by simp; omega,?_,?_,?_⟩
        · cases a with
          | none => exact ok
          | some z => exact ⟨hp.1,fun h => hp.2.1 (subset z h),ok⟩
        · intro h
          rcases List.mem_cons.mp h with e | bad
          · subst a; exact hp.2.1 mem
          exact missing bad
        · intro y hy
          exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (subset y))
        · rw [total,total,same]; omega

theorem swap_mul {a b t v : Nat} (ab : a ≤ b) (tv : t ≤ v) :
    a*v + b*t ≤ a*t + b*v := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le tv
  simp only [Nat.add_mul,Nat.mul_add]; omega

/-- A concrete pair of alternative plans: either leave x altogether
    or take it in the earlier vacant slot. One of them does at least
    as well for every stationary valuation of goods *and* waiting. -/
theorem waitWitness (early : earlierBetter d) (u : Option X → Nat)
    {l : List X} (hp : feasible ls p) {x : X} (hx : x ∈ l) (has : some x ∈ p) :
    ∃ q, feasible (l::ls) q ∧ q ≠ none::p ∧ (∀ y, some y ∈ q → some y ∈ none::p) ∧
      total d u (none::p) ≤ total d u q := by
  obtain ⟨q,i,_,ok,_,le,missing,subset,cost⟩ := omitOne u d hp has
  have same := (length_eq ok).trans (length_eq hp).symm
  by_cases more : u (some x) ≤ u none
  · refine ⟨none::q,ok,?_,?_,?_⟩
    · intro e; exact missing ((List.cons.inj e).2.symm ▸ has)
    · intro y hy
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (subset y))
    · have := Nat.mul_le_mul_left (d i) more
      rw [total,total,same]; omega
  · refine ⟨some x::q,⟨hx,missing,ok⟩,by simp,?_,?_⟩
    · intro y hy
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp hy with e | e
      · exact e.symm ▸ has
      exact subset _ e
    have older : d i ≤ d (p.length + 1) := later early (Nat.le_succ_of_le le)
    have := swap_mul older (Nat.le_of_not_ge more)
    rw [total,total,same]; omega

def drawsFrom (q p : Plan X) : Prop := ∀ y, some y ∈ q → some y ∈ p

theorem delayWitness (early : earlierBetter d) (u : Option X → Nat)
    (ok : feasible ls p) (late : delayed ls p) :
    ∃ q, feasible ls q ∧ q ≠ p ∧ drawsFrom q p ∧ total d u p ≤ total d u q := by
  induction ls generalizing p with
  | nil => cases p <;> contradiction
  | cons l ls ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      have tail : feasible ls p := by cases a; exact ok; exact ok.2.2
      by_cases has : delayed ls p
      · obtain ⟨q,e,ne,within,le⟩ := ih tail has
        refine ⟨a::q,?_,by simpa using ne,?_,?_⟩
        · cases a with
          | none => exact e
          | some x => exact ⟨ok.1,fun h => ok.2.1 (within x h),e⟩
        · intro y hy
          exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (within y))
        · rw [total,total,(length_eq e).trans (length_eq tail).symm]; omega
      cases a with
      | some x => exact False.elim (has late)
      | none =>
        rw [delayed] at late
        obtain ⟨x,hx,took⟩ := late.resolve_right has
        exact waitWitness early u tail hx took

theorem delayRulesOut (early : earlierBetter d)
    (ok : feasible ls p) (late : delayed ls p) : ¬unique d u ls p := by
  obtain ⟨q,e,ne,_,le⟩ := delayWitness early u ok late
  exact fun top => Nat.not_le_of_gt (top q e ne) le

#print axioms waitWitness
#print axioms delayRulesOut
end OrbitAudit.Stock.Dates
