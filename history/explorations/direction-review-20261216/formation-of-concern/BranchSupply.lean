import MenuHistory

/- What must every compatible feedback law permit? At any point
   an available different action followed by always waiting is legal.
   Nothing further can be inferred about the response of an unrestricted
   supplier, as witnessed by a law that cuts all offers after deviation. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates
open Inquiry

variable {S X W : Type} [DecidableEq X] {p q : Plan X} {r : Log S X}
  {t : Test W X} {s : W} {used : List X} {a : Option X}

def legal (t : Test W X) (s : W) (used : List X) (p : Plan X) :=
  feasible (along t s used p) p

def available (l : List X) (a : Option X) := ∀ x, a = some x → x ∈ l

theorem avoidSpent (ok : legal t s used p) (x : X) (hx : x ∈ used) :
    some x ∉ p := by
  induction p generalizing s used with
  | nil => exact List.not_mem_nil
  | cons a p ih =>
    unfold legal at ok
    rw [along] at ok
    have tail : legal t (t.advance s a) (a.toList ++ used) p := by
      cases a; exact ok; exact ok.2.2
    intro h
    rcases List.mem_cons.mp h with e | e
    · subst a
      exact of_decide_eq_true (List.mem_filter.mp ok.1).2 hx
    exact ih tail (List.mem_append.mpr (.inr hx)) e

theorem legal_cons : legal t s used (a::p) ↔
    available (free used (t.offer s)) a ∧
    legal t (t.advance s a) (a.toList ++ used) p := by
  unfold legal
  rw [along]
  cases a with
  | none => simp [feasible,available]
  | some x =>
    rw [feasible]
    constructor
    · intro h
      exact ⟨fun z e => (Option.some.inj e) ▸ h.1,h.2.2⟩
    · rintro ⟨ok,tail⟩
      exact ⟨ok x rfl,avoidSpent tail x (by simp),tail⟩

theorem idle (t : Test W X) (s : W) (used : List X) (n : Nat) :
    legal t s used (List.replicate n none) := by
  induction n generalizing s used with
  | zero => exact trivial
  | succ n ih =>
    rw [List.replicate_succ,legal_cons]
    exact ⟨by simp [available],ih _ _⟩

def firstPlace (d : Nat → Nat) (u : Option X → Nat)
    (t : Test W X) (s : W) (used : List X) (p : Plan X) :=
  ∀ q : Plan X, q.length = p.length → legal t s used q →
    q ≠ p → total d u q < total d u p

variable {d : Nat → Nat} {u : Option X → Nat}

theorem tailBest (ok : legal t s used (a::p))
    (top : firstPlace d u t s used (a::p)) :
    firstPlace d u t (t.advance s a) (a.toList ++ used) p := by
  intro q len move ne
  have gt := top (a::q) (by simp [len])
    (legal_cons.mpr ⟨(legal_cons.mp ok).1,move⟩) (by simpa using ne)
  rw [total,total,len] at gt; omega

/-- Compare a different first action followed by waiting with the
    observed remaining plan. Repeat on each observed suffix. -/
def beatsIdle (d : Nat → Nat) (u : Option X → Nat) : Log S X → Prop
  | [] => True
  | (_,l,a)::r =>
    (∀ b, available l b → b ≠ a →
      total d u (b :: List.replicate r.length none) < total d u (a::choices r)) ∧
    beatsIdle d u r

theorem requiredAgainstIdle (observed : along t s used (choices r) = menus r)
    (ok : legal t s used (choices r)) (top : firstPlace d u t s used (choices r)) :
    beatsIdle d u r := by
  induction r generalizing s used with
  | nil => exact trivial
  | cons row r ih =>
    obtain ⟨i,l,a⟩ := row
    change free used (t.offer s) ::
      along t (t.advance s a) (a.toList ++ used) (choices r) = l::menus r at observed
    obtain ⟨head,tail⟩ := List.cons.inj observed
    have hs : legal t s used (a::choices r) := ok
    refine ⟨?_,ih tail (legal_cons.mp hs).2 (tailBest hs top)⟩
    intro b hb ne
    have move := legal_cons.mpr (And.intro (head.symm ▸ hb)
      (idle t (t.advance s b) (b.toList ++ used) r.length) :
       available (free used (t.offer s)) b ∧ _)
    exact top _ (by simp [choices]) move (fun e => ne (List.cons.inj e).1)

/-- After the first different choice remove every further offer.
    This is one deliberately fitted completion of an observed history. -/
def cut (S X : Type) [DecidableEq X] : Test (Log S X) X where
  offer
    | [] => []
    | (_,l,_)::_ => l
  advance
    | [],_ => []
    | (_,_,a)::r,b => if b = a then r else []

theorem onPath (o : once r) (spent : ∀ x ∈ used, absent x r) :
    along (cut S X) r used (choices r) = menus r := by
  induction r generalizing used with
  | nil => rfl
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    rw [once] at o
    have e : free used l = l := by
      apply List.filter_eq_self.mpr
      intro x hx; exact decide_eq_true (fun h => spent x h _ _ _ (List.mem_cons_self ..) hx)
    have tail : ∀ x ∈ (a.toList ++ used), absent x r := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact o.1 x (by cases a <;> simp_all)
      exact fun _ _ _ g => spent x h _ _ _ (List.mem_cons_of_mem _ g)
    change free used l :: along _ (if a = a then r else []) (a.toList ++ used) (choices r) =
      l::menus r
    rw [if_pos rfl,e,ih o.2 tail]

theorem afterCut (ok : legal (cut S X) [] used q) :
    q = List.replicate q.length none := by
  induction q generalizing used with
  | nil => rfl
  | cons a q ih =>
    obtain ⟨can,tail⟩ := legal_cons.mp ok
    cases a with
    | none =>
      have h := ih tail
      rw [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons _) h
    | some x => exact False.elim (by have := can x rfl; contradiction)

theorem winsOnCut (beats : beatsIdle d u r) (used : List X) :
    firstPlace d u (cut S X) r used (choices r) := by
  induction r generalizing used with
  | nil =>
    intro q len _ ne
    exact False.elim (ne (List.eq_nil_of_length_eq_zero len))
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    rw [beatsIdle] at beats
    intro q len ok ne
    cases q with
    | nil => contradiction
    | cons b q =>
      have same : q.length = (choices r).length := Nat.succ.inj len
      obtain ⟨can,tail⟩ := legal_cons.mp ok
      change legal _ (if b = a then r else []) _ q at tail
      change total d u (b::q) < total d u (a::choices r)
      by_cases h : b = a
      · subst b
        rw [if_pos rfl] at tail
        have better := ih beats.2 _ _ same tail (fun e => ne (congrArg (List.cons _) e))
        rw [total,total,same]; omega
      rw [if_neg h] at tail
      have alt : available l b := fun z e => (List.mem_filter.mp (can z e)).1
      have eq := afterCut tail
      rw [same,choices,List.length_map] at eq
      rw [eq]
      exact beats.1 _ alt h

def supported (d : Nat → Nat) (u : Option X → Nat) (r : Log S X) : Prop :=
  ∃ (W : Type) (t : Test W X) (s : W), along t s [] (choices r) = menus r ∧
    wins d u t s (choices r)

/-- No restriction on unchosen branches other than the one-use rule
    and the ability to wait. The valuation on both sides is the same. -/
theorem supported_iff (v : valid r) (o : once r) :
    supported d u r ↔ beatsIdle d u r := by
  constructor
  · rintro ⟨W,t,s,seen,top⟩
    apply requiredAgainstIdle seen _ top
    unfold legal
    rw [seen]
    exact seenPlan v o
  · intro h
    exact ⟨_,cut S X,r,onPath o (by simp),winsOnCut h []⟩

#print axioms supported_iff
end OrbitAudit.Stock.Dates
