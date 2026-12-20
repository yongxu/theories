import Dao.Core.Kernel.Observation

/-! Which distinctions can the questions actually asked certify?
  A missing message contributes no equation. Model it as (none,none)
  only when its absence conveys no other information. -/
set_option autoImplicit false

namespace Asked
open Dao.Core.Kernel.Observation
variable {X : Type}

abbrev Item (X : Type) := Option X
abbrev Question (X : Type) := Item X × Item X
abbrev Log (X : Type) := List (Question X × Bool)
abbrev Rule (X : Type) := Log X → Question X

/-- The public reference none has bit zero. Comparing to it asks for an absolute bit. -/
def mark (f : X → Bool) : Item X → Bool
  | none => false
  | some x => f x

def answer (f : X → Bool) (q : Question X) := mark f q.1 ^^ mark f q.2

/-- Latest answer first. The rule sees no labels except answers to the queries it sent. -/
def log (r : Rule X) (f : X → Bool) : Nat → Log X
  | 0 => []
  | n+1 => let h := log r f n; let q := r h; (q, answer f q) :: h

/-- Reuse the *questions* on a particular path, regardless of the answers. -/
def Agree (h : Log X) (f g : X → Bool) :=
  ∀ q b, (q,b) ∈ h → answer f q = answer g q

theorem sameLog (r : Rule X) (f g : X → Bool) (n : Nat) :
    log r f n = log r g n ↔ Agree (log r f n) f g := by
  induction n with
  | zero => simp [log, Agree]
  | succ n ih =>
    simp only [log, List.cons.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, e⟩, prev⟩
      have first : answer f (r (log r f n)) = answer g (r (log r f n)) := by
        rw [e, prev]
      intro q b mem
      rcases List.mem_cons.mp mem with m | m
      · cases m
        exact first
      · exact ih.mp prev q b m
    · intro a
      have prev := ih.mpr (fun q b m => a q b (List.mem_cons_of_mem _ m))
      have e := a _ _ List.mem_cons_self
      exact ⟨⟨congrArg r prev, e.trans (congrArg (fun z => answer g (r z)) prev)⟩, prev⟩

/-- An arbitrary finite path of returned comparisons, with no privileged direction. -/
inductive Linked (h : Log X) (a : Item X) : Item X → Prop
  | here : Linked h a a
  | step {x y : Item X} {b : Bool} : Linked h a x →
      (((x,y),b) ∈ h ∨ ((y,x),b) ∈ h) → Linked h a y

private theorem swap : ∀ i j m n : Bool,
    ((i ^^ j) = (m ^^ n)) ↔ ((i ^^ m) = (j ^^ n)) := by decide

def change (f g : X → Bool) (x : Item X) := mark f x ^^ mark g x

theorem edge (f g : X → Bool) (x y : Item X) :
    answer f (x,y) = answer g (x,y) ↔ change f g x = change f g y :=
  swap _ _ _ _

theorem transfer {h : Log X} {x y : Item X} (p : Linked h x y)
    {f g : X → Bool} (e : Agree h f g) : answer f (x,y) = answer g (x,y) := by
  apply (edge ..).mpr
  induction p with
  | here => rfl
  | @step u v b _ mem ih =>
    rcases mem with left | right
    · exact ih.trans ((edge ..).mp (e (u,v) b left))
    · exact ih.trans ((edge ..).mp (e (v,u) b right)).symm

private theorem shift : ∀ i j k : Bool, (i ^^ (i ^^ (j ^^ k))) = (j ^^ k) := by decide
private theorem cancel : ∀ i j k : Bool, (i ^^ k) = (j ^^ k) ↔ i = j := by decide

/-- If no chain exists, flip the side not containing the public reference. -/
theorem split {h : Log X} {x y : Item X} (gap : ¬ Linked h x y) (f : X → Bool) :
    ∃ g, Agree h f g ∧ answer f (x,y) ≠ answer g (x,y) := by
  classical
  let side : Item X → Bool := fun z => decide (Linked h x z)
  let g : X → Bool := fun z => f z ^^ (side (some z) ^^ side none)
  have flip (z : Item X) : change f g z = (side z ^^ side none) := by
    cases z with
    | none => simp [change, mark]
    | some z => exact shift _ _ _
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨a,b⟩ d present
    rw [edge, flip, flip, cancel]
    apply Bool.eq_iff_iff.mpr
    simp only [side, decide_eq_true_eq]
    exact ⟨fun p => .step p (.inl present), fun p => .step p (.inr present)⟩
  · intro same
    rw [edge, flip, flip, cancel] at same
    have hx : side x = true := decide_eq_true Linked.here
    exact gap (of_decide_eq_true (same.symm.trans hx))

/-- Exact for this realised record, with all Boolean assignments allowed. -/
theorem determined (r : Rule X) (f : X → Bool) (n : Nat) (x y : Item X) :
    (∀ g, log r f n = log r g n → answer f (x,y) = answer g (x,y)) ↔
      Linked (log r f n) x y := by
  constructor
  · intro know
    apply Classical.byContradiction
    intro gap
    obtain ⟨g, eq, diff⟩ := split gap f
    exact diff (know g ((sameLog ..).mpr eq))
  · exact fun p g same => transfer p ((sameLog ..).mp same)

/-- The same actual log used by the observer, not an oracle containing unasked answers. -/
def Solves (r : Rule X) (n : Nat) (q : Question X) :=
  Response.Shared (fun _ => True) (fun f => log r f n) (fun f b => b = answer f q)

/-- For fixed demands on unrestricted bits, any successful adaptive plan
  has a path whose questions suffice in advance. In fact *every* realised
  path does. This says nothing about whether those questions can be
  purchased along a different path, or about payoffs other than exactness. -/
theorem fixedQuestions (r : Rule X) (n : Nat) (need : Question X → Prop)
    (ok : ∀ q, need q → Solves r n q) (w : X → Bool) :
    ∀ f g, Agree (log r w n) f g → ∀ q, need q → answer f q = answer g q := by
  rintro f g same ⟨a,b⟩ h
  obtain ⟨d, hd⟩ := ok (a,b) h
  apply transfer (h := log r w n) _ same
  apply (determined r w n a b).mp
  intro k heard
  exact (hd w trivial).symm.trans ((congrArg d heard).trans (hd k trivial))

end Asked
