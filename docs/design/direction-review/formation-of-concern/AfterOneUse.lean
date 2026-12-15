import SharedStock

/- A test may use the whole public history when setting the next question.
Deleting the chosen object from *all* subsequent offers is the restriction.
The tester observes the actual menu and withdrawal, not a readout of scores. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {S X : Type}

/-- The state can contain a transcript, a clock, or fixed random tapes.
    Neither a score nor a private response is a separate input to advance. -/
structure Test (S X : Type) where
  offer : S → List X
  advance : S → Option X → S

abbrev Pick (S X : Type) := S → List X → Option X
abbrev Log (S X : Type) := List (S × List X × Option X)

def allowed (a : Option X) (l : List X) : Prop :=
  match a with
  | none => l = []
  | some x => x ∈ l

def full (p : Pick S X) : Prop := ∀ s l, allowed (p s l) l

def fixed (w : X → Nat) : Pick S X := fun _ => collect w

theorem lawful (w : X → Nat) : full (fixed (S := S) w) := by
  intro _ l
  unfold fixed
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [collect]
    split
    · exact List.mem_cons_self ..
    · cases eq : collect w l with
      | some y =>
        rw [eq] at ih
        exact List.mem_cons_of_mem _ ih
      | none =>
        rw [eq] at ih
        have e : l = [] := ih
        simp [e,evalSet,foldNatMax] at *

variable [DecidableEq X]

def free (used l : List X) : List X := l.filter (fun x => decide (x ∉ used))

def run (t : Test S X) (p : Pick S X) : Nat → S → List X → Log S X
  | 0, _, _ => []
  | n+1, s, used =>
    let l := free used (t.offer s)
    let a := p s l
    (s,l,a) :: run t p n (t.advance s a) (a.toList ++ used)

def taken (r : Log S X) : List X := r.filterMap fun row => row.2.2

def leads (w : X → Nat) (r : Log S X) : Prop :=
  ∀ s l x, (s,l,some x) ∈ r → ∀ y ∈ l, y ≠ x → w y < w x

variable {p : Pick S X} {t : Test S X} {v : X → Nat}

private theorem reconstruct (legal : full p) (t : Test S X) (n : Nat)
    (s : S) (used : List X) (v : X → Nat)
    (same : ∀ y, y ∉ used → v y = priority (taken (run t p n s used)) y) :
    run t (fixed v) n s used = run t p n s used ∧ leads v (run t p n s used) := by
  induction n generalizing s used with
  | zero => exact ⟨rfl, by simp [leads,run]⟩
  | succ n ih =>
    let l := free used (t.offer s)
    have valid := legal s l
    rw [run,run]
    rw [run] at same
    change (s,l,fixed v s l) :: _ = (s,l,p s l) :: _ ∧ leads v ((s,l,p s l) :: _)
    cases act : p s l with
    | none =>
      rw [act] at valid
      have e : l = [] := valid
      have f : fixed v s l = none := by rw [e]; rfl
      simp only [show p s (free used (t.offer s)) = none from act, taken,
        List.filterMap_cons,Option.toList_none,List.nil_append] at same
      obtain ⟨later,hi⟩ := ih (t.advance s none) used same
      simp only [show fixed v s (free used (t.offer s)) = none from f,
        f, Option.toList_none,
        List.nil_append,later]
      refine ⟨trivial, ?_⟩
      intro a m x hx
      rcases List.mem_cons.mp hx with first | tail
      · simp at first
      · exact hi _ _ _ tail
    | some x =>
      rw [act] at valid
      have here : x ∈ l := valid
      have notUsed : ∀ y ∈ l, y ∉ used := fun y hy =>
        of_decide_eq_true (List.mem_filter.mp hy).2
      let rest := run t p n (t.advance s (some x)) (x::used)
      simp only [show p s (free used (t.offer s)) = some x from act, taken,
        List.filterMap_cons,Option.toList_some,List.singleton_append] at same
      change ∀ y, y ∉ used → v y = priority (x::taken rest) y at same
      have lower (z : X) (hz : z ∉ used) (ne : z ≠ x) : v z = priority (taken rest) z := by
        rw [same z hz,priority,if_neg ne]
      have best (z : X) (hz : z ∈ l) (ne : z ≠ x) : v z < v x := by
        rw [lower z (notUsed _ hz) ne, same x (notUsed _ here),priority,if_pos rfl]
        have := bounds (taken rest) z
        omega
      have f : fixed v s l = some x := takesMax v l here best
      have agree : ∀ z, z ∉ x::used → v z = priority (taken rest) z := by
        intro z hz
        simp only [List.mem_cons,not_or] at hz
        exact lower z hz.2 hz.1
      obtain ⟨later,hi⟩ := ih (t.advance s (some x)) (x::used) agree
      simp only [show fixed v s (free used (t.offer s)) = some x from f,
        f, Option.toList_some,
        List.singleton_append,later]
      refine ⟨trivial, ?_⟩
      intro a m z hz
      rcases List.mem_cons.mp hz with first | tail
      · simp only [Prod.mk.injEq,Option.some.injEq] at first
        obtain ⟨rfl,rfl,rfl⟩ := first
        exact best
      · exact hi _ _ _ tail

/-- The *same* feedback experiment can be replayed with a strict winner at
    every nonempty step. The score is constructed after seeing this run. -/
theorem replay (legal : full p) (t : Test S X) (n : Nat) (s : S) (used : List X) :
    let r := run t p n s used
    let w := priority (taken r)
    (∀ z, 0 < w z) ∧ run t (fixed w) n s used = r ∧ leads w r :=
  ⟨fun z => (bounds _ z).1, reconstruct legal t n s used _ (fun _ _ => rfl)⟩

/-- Any verdict based on this transcript which is sound against fixed positive
    scores with a unique top outcome stays silent on *every* legal trace. -/
theorem silence (t : Test S X) (n : Nat) (s : S) (used : List X)
    (alarm : Log S X → Prop)
    (sound : ∀ w, (∀ y, 0 < w y) → leads w (run t (fixed w) n s used) →
      ¬ alarm (run t (fixed w) n s used)) (legal : full p) :
    ¬ alarm (run t p n s used) := by
  obtain ⟨pos,eq,hi⟩ := replay legal t n s used
  exact eq ▸ sound _ pos (eq.symm ▸ hi)

#print axioms replay
#print axioms silence
end OrbitAudit.Stock.Inquiry
