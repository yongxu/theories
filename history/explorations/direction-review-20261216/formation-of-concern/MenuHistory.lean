import AnyContinuation
import WhatARefusalTells

/- Use the actual protocol in AfterOneUse to generate counterfactual
   menus. Observation retains actions and the realized available menus.
   It does not retain the internal state of the supplier. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates
open Inquiry

variable {S X W : Type} {r : Log S X}

def choices (r : Log S X) : Plan X := r.map fun row => row.2.2
def menus (r : Log S X) : Sheet X := r.map fun row => row.2.1

theorem used_iff {x : X} : some x ∈ choices r ↔ usedHere r x := by
  rw [choices,List.mem_map]
  constructor
  · rintro ⟨⟨s,l,a⟩,e,eq⟩
    change a = some x at eq
    subst a
    exact ⟨s,l,e⟩
  · rintro ⟨s,l,e⟩
    exact ⟨(s,l,some x),e,rfl⟩

theorem seenPlan (v : valid r) (o : once r) : feasible (menus r) (choices r) := by
  induction r with
  | nil => exact trivial
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    rw [once] at o
    have tail := ih (fun _ _ _ h => v _ _ _ (List.mem_cons_of_mem _ h)) o.2
    cases a with
    | none => exact tail
    | some x =>
      refine ⟨v _ _ _ (List.mem_cons_self ..),?_,tail⟩
      intro twice
      obtain ⟨i,m,e⟩ := used_iff.mp twice
      exact o.1 x rfl _ _ _ e (v i m x (List.mem_cons_of_mem _ e))

private theorem delay_at (a d : Log S X) (s : S) (l : List X) (x : X)
    (hx : x ∈ l) (h : usedHere d x) :
    delayed (menus (a ++ (s,l,none)::d)) (choices (a ++ (s,l,none)::d)) := by
  induction a with
  | nil => exact Or.inl ⟨x,hx,used_iff.mpr h⟩
  | cons row a ih =>
    obtain ⟨i,m,b⟩ := row
    cases b
    · exact Or.inr ih
    · exact ih

theorem delayed_iff (o : once r) : delayed (menus r) (choices r) ↔ reconsidered r := by
  constructor
  · induction r with
    | nil => intro h; contradiction
    | cons row r ih =>
      obtain ⟨s,l,a⟩ := row
      rw [once] at o
      intro h
      by_cases tail : delayed (menus r) (choices r)
      · obtain ⟨i,m,e,y,hy,j,k,g⟩ := ih o.2 tail
        exact ⟨i,m,List.mem_cons_of_mem _ e,y,hy,j,k,List.mem_cons_of_mem _ g⟩
      cases a with
      | some => exact False.elim (tail h)
      | none =>
        change ((∃ x ∈ l, some x ∈ choices r) ∨ delayed (menus r) (choices r)) at h
        obtain ⟨x,hx,later'⟩ := h.resolve_right tail
        obtain ⟨i,m,e⟩ := used_iff.mp later'
        exact ⟨s,l,List.mem_cons_self ..,x,hx,i,m,List.mem_cons_of_mem _ e⟩
  · intro h
    obtain ⟨a,d,s,l,x,rfl,hx,g⟩ := ordering o h
    exact delay_at a d s l x hx g

variable [DecidableEq X]

/-- Feed proposed actions into the supplier. This function also returns
    menus for illegal plans. Legality is checked separately by feasible. -/
def along (t : Test W X) : W → List X → Plan X → Sheet X
  | _,_,[] => []
  | s,spent,a::p =>
    free spent (t.offer s) :: along t (t.advance s a) (a.toList ++ spent) p

def wins (d : Nat → Nat) (u : Option X → Nat)
    (t : Test W X) (s : W) (p : Plan X) :=
  ∀ q, q.length = p.length → feasible (along t s [] q) q → q ≠ p → total d u q < total d u p

def universal (d : Nat → Nat) (u : Option X → Nat) (r : Log S X) :=
  ∀ (W : Type) (t : Test W X) (s : W), along t s [] (choices r) = menus r →
    wins d u t s (choices r)

theorem ownRun (t : Test S X) (p : Pick S X) (n : Nat) (s : S) (used : List X) :
    along t s used (choices (run t p n s used)) = menus (run t p n s used) := by
  induction n generalizing s used with
  | zero => rfl
  | succ n ih =>
    rw [run]
    exact congrArg (List.cons _) (ih _ _)

theorem respects (t : Test W X) (s : W) (used : List X) (p q : Plan X)
    (len : q.length = p.length) (ok : feasible (along t s used q) q) :
    possible (along t s used p) p q := by
  refine ⟨lawful ok,len,?_⟩
  induction p generalizing q s used with
  | nil => cases q; trivial; contradiction
  | cons a p ih =>
    cases q with
    | nil => contradiction
    | cons b q =>
      rw [along] at ok ⊢
      rw [visible]
      constructor
      · intro x e; subst b; exact ok.1
      · rintro rfl
        apply ih _ _ _ (Nat.succ.inj len)
        cases b; exact ok; exact ok.2.2

def fixedSupply (X : Type) : Test (Sheet X) X where
  offer ls := ls.headD []
  advance ls _ := ls.tail

theorem sameSupply (o : once r) (used : List X) (disjoint : ∀ x ∈ used, absent x r) :
    along (fixedSupply X) (menus r) used (choices r) = menus r := by
  induction r generalizing used with
  | nil => rfl
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    rw [once] at o
    have e : free used l = l := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (fun he => disjoint x he _ _ _ (List.mem_cons_self ..) hx)
    change free used l :: along _ (menus r) (a.toList ++ used) (choices r) = l::menus r
    rw [e]
    apply congrArg (List.cons _)
    apply ih o.2
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact o.1 x (by cases a <;> simp_all)
    exact fun _ _ _ mem => disjoint x h _ _ _ (List.mem_cons_of_mem _ mem)

theorem stillFeasible {q : Plan X} {ls : Sheet X} (ok : feasible ls q)
    (used : List X) (disjoint : ∀ x ∈ used, some x ∉ q) :
    feasible (along (fixedSupply X) ls used q) q := by
  induction ls generalizing q used with
  | nil => cases q; exact trivial; contradiction
  | cons l ls ih =>
    cases q with
    | nil => contradiction
    | cons a q =>
      have later' : ∀ x ∈ used, some x ∉ q :=
        fun x hx h => disjoint x hx (List.mem_cons_of_mem _ h)
      cases a with
      | none => exact ih ok used later'
      | some z =>
        refine ⟨List.mem_filter.mpr ⟨ok.1,decide_eq_true (fun hx =>
          disjoint z hx (List.mem_cons_self ..))⟩,ok.2.1,ih ok.2.2 (z::used) ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact ok.2.1
        exact later' _ h

theorem universal_iff {d : Nat → Nat} (early : earlierBetter d)
    (v : valid r) (o : once r) :
    (∃ u, universal d u r) ↔ ¬ reconsidered r := by
  have ok := seenPlan v o
  rw [← delayed_iff o]
  constructor
  · rintro ⟨u,best⟩
    have same := sameSupply o [] (by simp)
    apply (scheduled_iff early ok).mp
    refine ⟨u,?_⟩
    intro q h ne
    exact best _ _ _ same q ((length_eq h).trans (length_eq ok).symm)
      (stillFeasible h [] (by simp)) ne
  · intro clear
    obtain ⟨u,h⟩ := (all_iff early ok).mpr clear
    refine ⟨u,?_⟩
    intro W t s same q len fit ne
    apply h _ _ ne
    rw [← same]
    exact respects _ _ _ _ _ len fit

theorem sameTest {d : Nat → Nat} (early : earlierBetter d)
    (t : Test S X) {p : Pick S X} (ok : mayWait p)
    (n : Nat) (s : S) (cost : X → Nat) :
    (∃ v, run t (buys v (fun _ => cost)) n s [] = run t p n s []) ↔
      ∃ u, universal d u (run t p n s []) := by
  obtain ⟨v,o,_⟩ := run_once ok t n s []
  rw [stable_run t cost ok,universal_iff early v o]

#print axioms universal_iff
#print axioms sameTest
end OrbitAudit.Stock.Dates
