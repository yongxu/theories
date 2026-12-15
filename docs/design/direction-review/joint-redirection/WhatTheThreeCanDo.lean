import TheThreeLocalRecords

/-! The projected run is exactly the full run on this pair of contacts. The rest of the previous stock and all other registers survive unchanged. No waiting invitation is produced by these attempts. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

structure AtTwo (s : State G) (x y z : G) : Prop where
  start : enabled s x y
  far : z ∈ s
  form : x*y = z
  back : x*z = y

omit [DecidableEq G] in
theorem AtTwo.either (h : AtTwo s x y z) : AtTwo s x z y :=
  ⟨⟨h.start.1,h.far,h.form ▸ (new_partners h.start.2.2).1⟩,h.start.2.1,h.back,h.form⟩

/-- A step may be skipped. The two retention bits come from the
actual full stock. A reset decision at a retained product may be
different for the two contacts. -/
structure Effects where
  first : Bool
  other : Bool
  atFirst : Bool
  atOther : Bool
  deriving DecidableEq

inductive Move
  | idle | first | other
  deriving DecidableEq

def act (A : Effects) (l : Trio) : Move → Trio
  | .idle => l
  | .first => callNear A.first A.atFirst l
  | .other => callFar A.other A.atOther l

def play (A : Effects) (l : Trio) : List Move → Trio
  | [] => l
  | c::cs => play A (act A l c) cs

structure Lot (G : Type u) where
  stock : State G
  marks : Field G

def view (t : Lot G) (x y z : G) := localView t.stock t.marks x y z

def real (R : Rule G) (reset : Call G → Bool) (s : State G) (x y z : G) : Effects :=
  ⟨R s (x,y), R s (x,z), reset (x,y), reset (x,z)⟩

def encounter (R : Rule G) (reset : Call G → Bool) (t : Lot G) (x y : G) : Lot G :=
  ⟨applyRule R t.stock (x,y), exchangeAt R (reset (x,y)) t.stock t.marks (x,y)⟩

def carry (R : Rule G) (reset : Call G → Bool) (x y z : G) (t : Lot G) : Move → Lot G
  | .idle => t
  | .first => encounter R reset t x y
  | .other => encounter R reset t x z

def perform (R : Rule G) (reset : Call G → Bool) (x y z : G) (t : Lot G) :
    List Move → Lot G
  | [] => t
  | c::cs => perform R reset x y z (carry R reset x y z t c) cs

structure confined (x y z : G) (a b : Lot G) : Prop where
  seen : x ∈ b.stock
  rest : onlyThese a.stock b.stock y z
  history : ∀ i, i ≠ x → i ≠ y → i ≠ z → b.marks i = a.marks i

variable {a b : Lot G} {reset : Call G → Bool}

omit [Group G] [DecidableEq G] in
theorem confined.flip (e : confined x y z a b) : confined x z y a b :=
  ⟨e.seen,fun i r l => e.rest i l r,fun i k r l => e.history i k l r⟩

theorem confined.next (e : confined x y z a b) (p : x*y = z)
    (R : Rule G) (reset : Call G → Bool) : confined x y z a (encounter R reset b x y) :=
  ⟨stillHere R e.seen _,frame e.rest p R,fun i k l r =>
    (noOtherChange (t := b.stock) (μ := b.marks) i k l (p.symm ▸ r) _ R).trans
      (e.history i k l r)⟩

theorem closeBy (on : AtTwo a.stock x y z) (e : confined x y z a b)
    (c : Move) (R : Rule G) (reset : Call G → Bool) :
    let t := carry R reset x y z b c
    confined x y z a t ∧
    view t x y z = act (real R reset a.stock x y z) (view b x y z) c := by
  cases c with
  | idle => exact ⟨e,rfl⟩
  | first =>
    exact ⟨e.next on.form R reset,atFullSize e.seen on.start.2.2 on.form
      on.start.2.1 on.far e.rest _ _⟩
  | other =>
    exact ⟨(e.flip.next on.back R reset).flip,otherWay e.seen on.start.2.2 on.form
      on.back on.start.2.1 on.far e.rest _ _⟩

theorem projected (on : AtTwo a.stock x y z) (e : confined x y z a b)
    (cs : List Move) (R : Rule G) (reset : Call G → Bool) :
    let t := perform R reset x y z b cs
    confined x y z a t ∧
    view t x y z = play (real R reset a.stock x y z) (view b x y z) cs := by
  induction cs generalizing b with
  | nil => exact ⟨e,rfl⟩
  | cons c cs ih =>
    obtain ⟨kept,same⟩ := closeBy on e c R reset
    obtain ⟨next,localPart⟩ := ih kept
    rw [same] at localPart
    exact ⟨next,localPart⟩

theorem noNotes (on : AtTwo s x y z) (here : x ∈ t) :
    Standing.update t ∅ x y = ∅ ∧ Standing.update t ∅ x z = ∅ := by
  constructor
  · by_cases h : y ∈ t <;> simp [Standing.update,enabled,here,h,on.start.2.2]
  by_cases h : z ∈ t <;> simp [Standing.update,enabled,here,h,on.either.start.2.2]

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
