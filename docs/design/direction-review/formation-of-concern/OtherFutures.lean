import TakingEarlier

/- To reason about an unobserved branch, keep only what has to be
    respected up to and including its first different action. Afterwards
    allow *any* supplies. The same withdrawal still cannot be made twice. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates

variable {X : Type} {d : Nat → Nat} {p q : Plan X} {ls : Sheet X}

def clean : Plan X → Prop
  | [] => True
  | none::p => clean p
  | some x::p => some x ∉ p ∧ clean p

def visible : Sheet X → Plan X → Plan X → Prop
  | [],[],[] => True
  | l::ls,a::p,b::q => (∀ z, b = some z → z ∈ l) ∧ (b = a → visible ls p q)
  | _,_,_ => False

def possible (ls : Sheet X) (p q : Plan X) :=
  clean q ∧ q.length = p.length ∧ visible ls p q

def robust (d : Nat → Nat) (u : Option X → Nat) (ls : Sheet X) (p : Plan X) :=
  ∀ q, possible ls p q → q ≠ p → total d u q < total d u p

theorem lawful (h : feasible ls p) : clean p := by
  induction ls generalizing p with
  | nil => cases p; exact trivial; contradiction
  | cons l ls ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      cases a with
      | none => exact ih (p := p) h
      | some x => exact ⟨h.2.1,ih h.2.2⟩

theorem follows (h : feasible ls p) (k : feasible ls q) : possible ls p q := by
  refine ⟨lawful k,(length_eq k).trans (length_eq h).symm,?_⟩
  induction ls generalizing p q with
  | nil => cases p <;> cases q <;> first | contradiction | exact trivial
  | cons l ls ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      cases q with
      | nil => contradiction
      | cons b q =>
        rw [visible]
        constructor
        · intro z e; subst b; exact k.1
        · rintro rfl
          cases b
          · exact ih h k
          · exact ih h.2.2 k.2.2

theorem protects {u : Option X → Nat} (h : feasible ls p) (best : robust d u ls p) :
    unique d u ls p :=
  fun _ k ne => best _ (follows h k) ne

theorem total_bound (early : earlierBetter d) (u : Option X → Nat) (p : Plan X)
    {m : Nat} (within : ∀ a, u a ≤ m) :
    total d u p ≤ p.length * (d p.length * m) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    rw [total,List.length_cons,Nat.succ_mul]
    have h := Nat.mul_le_mul_left (d (p.length + 1)) (within a)
    have h' : p.length * (d p.length * m) ≤ p.length * (d (p.length + 1) * m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt (early _)))
    omega

theorem onMembers {u v : Option X → Nat} (p : Plan X)
    (same : ∀ a ∈ p, u a = v a) : total d u p = total d v p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [total,total,same _ (List.mem_cons_self ..),ih (fun b e => same b (List.mem_cons_of_mem _ e))]

/-- If the challenger defers one item, its new, possibly large value
    contributes at most once, and only with a later date's weight. -/
theorem atMostOnce (early : earlierBetter d) {x : X} {u v : Option X → Nat}
    (same : ∀ b, b ≠ some x → v b = u b) (ok : clean q) :
    total d v q ≤ total d u q + d q.length * v (some x) := by
  induction q with
  | nil => exact Nat.zero_le _
  | cons b q ih =>
    rw [total,total,List.length_cons]
    by_cases e : b = some x
    · subst b
      rw [onMembers (u := v) (v := u) q (fun a h =>
        same a (fun eq => ok.1 (eq ▸ h)))]
      omega
    · have tail : clean q := by cases b; exact ok; exact ok.2
      rw [same b e]
      have := ih tail
      have := Nat.mul_le_mul_right (v (some x)) (Nat.le_of_lt (early q.length))
      omega

/-- Until the first different action the same menus must obtain. If
    a competing route uses only items taken on the original route,
    it cannot spend an otherwise empty slot without a delay witness. -/
def winsInside (d : Nat → Nat) (u : Option X → Nat) (ls : Sheet X) (p : Plan X) :=
  ∀ q, possible ls p q → q ≠ p → drawsFrom q p → total d u q < total d u p

theorem priorityPlan (early : earlierBetter d) (ok : feasible ls p) (clear : ¬ delayed ls p) :
    ∃ (m : Nat) (u : Option X → Nat), (∀ a, u a ≤ m) ∧ winsInside d u ls p := by
  classical
  induction ls generalizing p with
  | nil =>
    cases p with
    | nil =>
      refine ⟨0,fun _ => 0,fun _ => Nat.le_refl _,?_⟩
      intro q pos ne _
      exact False.elim (ne (List.eq_nil_of_length_eq_zero pos.2.1))
    | cons => contradiction
  | cons l ls ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      have rem : feasible ls p := by cases a; exact ok; exact ok.2.2
      have nd : ¬ delayed ls p := by
        intro h; apply clear; cases a; exact Or.inr h; exact h
      obtain ⟨m,u,bound,win⟩ := ih rem nd
      cases a with
      | none =>
        refine ⟨m,u,bound,?_⟩
        rintro (_ | ⟨b,q⟩) ⟨fresh,same,seen⟩ ne inc
        · contradiction
        have len := Nat.succ.inj same
        cases b with
        | none =>
          have answer := win q ⟨fresh,len,seen.2 rfl⟩ (fun e => ne (by rw [e])) (by
            intro y hy
            exact (List.mem_cons.mp (inc y (List.mem_cons_of_mem _ hy))).resolve_left (by simp))
          rw [total,total,len]; omega
        | some z =>
          have later' := (List.mem_cons.mp (inc z (List.mem_cons_self ..))).resolve_left (by simp)
          exact False.elim (clear (.inl ⟨z,seen.1 _ rfl,later'⟩))
      | some x =>
        let n := p.length + 1
        let big := n * (d n * m) + 1
        let v := fun a => if a = some x then big else u a
        have top : v (some x) = big := if_pos rfl
        have rest (a : Option X) (ne : a ≠ some x) : v a = u a := if_neg ne
        have sameTotal {z : Plan X} (no : some x ∉ z) : total d v z = total d u z :=
          onMembers z fun a ha => rest _ (fun eq => no (eq ▸ ha))
        refine ⟨max m big,v,?_,?_⟩
        · intro a; unfold v
          split <;> have := bound a <;> omega
        rintro (_ | ⟨b,q⟩) ⟨fresh,same,seen⟩ ne inc
        · contradiction
        have len := Nat.succ.inj same
        have tail : clean q := by cases b; exact fresh; exact fresh.2
        by_cases eq : b = some x
        · subst b
          have answer := win q ⟨tail,len,seen.2 rfl⟩ (fun e => ne (by rw [e])) (by
            intro y hy
            exact (List.mem_cons.mp (inc y (List.mem_cons_of_mem _ hy))).resolve_left
              (fun he => fresh.1 (he ▸ hy)))
          rw [total,total,len,sameTotal fresh.1,sameTotal ok.2.1]; omega
        · have previous : total d u (b::q) < big := by
            have h := total_bound early u (b::q) bound
            rw [List.length_cons,len] at h
            exact Nat.lt_succ_of_le h
          have once := atMostOnce early rest tail
          rw [top,len] at once
          have gain : d p.length * big + big ≤ d (p.length + 1) * big := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (early _)
          rw [total] at previous
          rw [len] at previous
          rw [total,total,len,rest b eq,top]
          omega

#print axioms priorityPlan
end OrbitAudit.Stock.Dates
