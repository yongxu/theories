import BranchSupply

/- A change in future availability cannot be invoked for free. When a
    previously available item is taken after a delay, two edits fixed by
    the observation force a test on the *other* things actually taken. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates
open Inquiry

variable {W X : Type} {p q : Plan X} {x : X}

theorem deleteAt.present (h : deleteAt x p q) : some x ∈ p := by
  induction h with
  | here => exact List.mem_cons_self ..
  | later _ _ ih => exact List.mem_cons_of_mem _ ih

theorem deleteAt.determined {q' : Plan X} (a : deleteAt x p q)
    (b : deleteAt x p q') (ok : clean p) : q = q' := by
  induction a generalizing q' with
  | here =>
    cases b with
    | here => rfl
    | later _ h => exact False.elim (ok.1 h.present)
  | later head h ih =>
    cases b with
    | here => exact False.elim (ok.1 h.present)
    | later _ g =>
      exact congrArg (List.cons _) (ih g (by cases head; exact ok; exact ok.2))

variable [DecidableEq X] {t : Test W X} {s : W} {used : List X}

/-- A first failure of the edited route. Every preceding step in the
    intervention really can be executed. At the failing step the item
    has not been consumed, and the supplier no longer offers it. -/
inductive firstMiss (t : Test W X) (y : X) : W → List X → Plan X → Prop
  | now {s : W} {used : List X} {q : Plan X} (unused : y ∉ used) (gone : y ∉ t.offer s) :
      firstMiss t y s used (some y::q)
  | later {s : W} {used : List X} {a : Option X} {q : Plan X} (can : available (free used (t.offer s)) a)
      (h : firstMiss t y (t.advance s a) (a.toList ++ used) q) :
      firstMiss t y s used (a::q)

theorem firstMiss.impossible {y : X} (h : firstMiss t y s used q) :
    ¬legal t s used q := by
  induction h with
  | now _ gone =>
    intro legal'
    exact gone (List.mem_filter.mp ((legal_cons.mp legal').1 _ rfl)).1
  | later _ _ ih => exact fun ok => ih (legal_cons.mp ok).2

theorem findLoss (fresh : clean q) (prior : ∀ y ∈ used, some y ∉ q)
    (bad : ¬ legal t s used q) :
    ∃ y, some y ∈ q ∧ firstMiss t y s used q := by
  induction q generalizing s used with
  | nil => exact False.elim (bad trivial)
  | cons a q ih =>
    by_cases can : available (free used (t.offer s)) a
    · have no : clean q := by cases a; exact fresh; exact fresh.2
      have left : ∀ y ∈ (a.toList ++ used), some y ∉ q := by
        intro y h
        rcases List.mem_append.mp h with e | e
        · cases a with
          | none => contradiction
          | some x =>
            have eq : y = x := by simpa using e
            exact eq.symm ▸ fresh.1
        exact fun hy => prior y e (List.mem_cons_of_mem _ hy)
      obtain ⟨y,hy,h⟩ := ih no left (s := t.advance s a)
        (fun ok => bad (legal_cons.mpr ⟨can,ok⟩))
      exact ⟨y,List.mem_cons_of_mem _ hy,.later can h⟩
    · cases a with
      | none => exact False.elim (can (by simp [available]))
      | some x =>
        have unused : x ∉ used := fun h => prior x h (List.mem_cons_self ..)
        refine ⟨x,List.mem_cons_self ..,.now unused ?_⟩
        intro offered
        apply can
        intro y e
        have eq : x = y := Option.some.inj e
        exact eq ▸ List.mem_filter.mpr ⟨offered,decide_eq_true unused⟩

/-- The experiment starts at a known wait with x actually available,
    followed by the legal plan p that eventually takes x. In both edits
    the original date of x becomes a wait. The new first action is to
    wait (omit x) or to take x right now. -/
def losesOther (t : Test W X) (s : W) (used : List X) (p q : Plan X) (x : X)
    (a : Option X) :=
  ∃ y, y ≠ x ∧ some y ∈ p ∧ firstMiss t y s used (a::q)

variable {d : Nat → Nat} {u : Option X → Nat}

theorem whatIsBlocked (early : earlierBetter d) (ok : legal t s used (none::p))
    (here : x ∈ free used (t.offer s)) (has : some x ∈ p)
    (winsHere : firstPlace d u t s used (none::p)) :
    ∃ q, deleteAt x p q ∧
      (u (some x) ≤ u none → losesOther t s used p q x none) ∧
      (u none ≤ u (some x) → losesOther t s used p q x (some x)) := by
  have tail := (legal_cons.mp ok).2
  obtain ⟨q,i,edit,fit,_,le,missing,subset,cost⟩ := omitOne u d tail has
  have same := (length_eq fit).trans (length_eq tail).symm
  have lose (a : Option X) (side : a = none ∨ a = some x)
      (beats : total d u (none::p) ≤ total d u (a::q)) : losesOther t s used p q x a := by
    have ne : a::q ≠ none::p := fun eq => missing ((List.cons.inj eq).2.symm ▸ has)
    have bad : ¬ legal t s used (a::q) :=
      fun works => Nat.not_le_of_gt (winsHere _ (by simp [same]) works ne) beats
    have head : available (free used (t.offer s)) a := by
      rcases side with rfl | rfl
      · simp [available]
      · simpa [available] using here
    have notSpent : ∀ y ∈ (a.toList ++ used), some y ∉ q := by
      intro y h
      rcases List.mem_append.mp h with h | h
      · rcases side with rfl | rfl
        · contradiction
        · have e : y = x := by simpa using h
          exact e.symm ▸ missing
      · exact fun e => avoidSpent ok y h (List.mem_cons_of_mem _ (subset y e))
    obtain ⟨y,hy,block⟩ := findLoss (lawful fit) notSpent (t := t) (s := t.advance s a)
      (fun possible => bad (legal_cons.mpr ⟨head,possible⟩))
    exact ⟨y,fun e => missing (e ▸ hy),subset _ hy,.later head block⟩
  refine ⟨q,edit,?_,?_⟩
  · intro more
    apply lose _ (.inl rfl)
    have := Nat.mul_le_mul_left (d i) more
    rw [total,total,same]; omega
  · intro more
    apply lose _ (.inr rfl)
    have older : d i ≤ d (p.length + 1) := later early (Nat.le_succ_of_le le)
    have := swap_mul older more
    rw [total,total,same]; omega

/-- No need to know the values to refute the whole class if *both*
    pre-specified edits are actually feasible. -/
theorem twoTests (early : earlierBetter d) (ok : legal t s used (none::p))
    (here : x ∈ free used (t.offer s)) (has : some x ∈ p)
    (edit : deleteAt x p q)
    (drop : legal t s used (none::q)) (move : legal t s used (some x::q)) :
    ¬∃ u, firstPlace d u t s used (none::p) := by
  rintro ⟨u,top⟩
  obtain ⟨r,change,omitX,moveX⟩ := whatIsBlocked early ok here has top
  obtain rfl := change.determined edit (lawful (legal_cons.mp ok).2)
  rcases Nat.le_total (u (some x)) (u none) with h | h
  · obtain ⟨_,_,_,miss⟩ := omitX h
    exact miss.impossible drop
  · obtain ⟨_,_,_,miss⟩ := moveX h
    exact miss.impossible move

#print axioms whatIsBlocked
#print axioms twoTests
end OrbitAudit.Stock.Dates
