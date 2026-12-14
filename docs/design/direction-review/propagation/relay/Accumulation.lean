import PortDelivery
import EventSurvey

/-! A limitation of clocks made only of irreversible event indicators.
In the largest possible laboratory of batches the criterion is exact.
This largest laboratory may branch on the entire current configuration. -/
namespace Intrinsic.System
open Relay
universe u v
variable {W : Type u} {E : Type v} {D : System W} {L : Lab W} {n : Nat}

def Grows (D : System W) (L : Lab W) := ∀ f, L f → ∀ x, D.Reach x (f x)

def allBatches (D : System W) : Lab W := fun f => ∀ x, D.Batch x (f x)

theorem Run_grows {f : W → W} (g : D.Grows L) (run : Run L n f) (x : W) :
    D.Reach x (f x) := by
  induction run with
  | empty => exact .refl _
  | rest _ ih => exact ih
  | next _ a ih => exact ih.trans (g _ a _)

theorem Run_batches {f : W → W} (run : Run D.allBatches n f) (x : W) :
    D.Schedule n x (f x) := by
  induction run with
  | empty => exact .start _
  | rest _ ih => exact .extend ih (.idle _ _)
  | next _ a ih => exact .extend ih (a _)

namespace Presentation
noncomputable section
open scoped Classical

variable (P : D.Presentation E)

def mark (i : E) : Port P.survey where
  site := i
  holds b r := r = b
  possible b := by
    cases b with
    | false => exact ⟨D.root,by simp [survey,P.empty]⟩
    | true =>
      obtain ⟨x,h⟩ := P.visible i
      exact ⟨x,by simp [survey,h]⟩
  distinct _ h g := Bool.false_ne_true (h.symm.trans g)

theorem off (x : W) (i : E) : (P.mark i).atState false x ↔ ¬P.seen x i := by
  simp [Port.atState,mark,survey]

theorem on (x : W) (i : E) : (P.mark i).atState true x ↔ P.seen x i := by
  simp [Port.atState,mark,survey]

theorem isolated (i : E) : (P.mark i).isolated := by
  obtain ⟨t,b⟩ := P.visible i
  have down : Down P.net (fun e => P.net.prec e i) := fun _ _ a c => P.net.precTrans a c
  obtain ⟨s,h⟩ := P.realize t _ (fun _ a => P.down t a b) down
  have sub : ∀ e, P.seen s e → P.seen t e := fun e u => P.down t ((h e).mp u) b
  have no : ¬P.seen s i := fun u => P.net.precIrrefl i ((h i).mp u)
  obtain ⟨y,st,hy⟩ := P.advance_within sub b ⟨no,fun e p => (h e).mpr p⟩
  have end' : P.seen y i := (hy i).mpr (.inr rfl)
  exact ⟨s,y,(P.edit_iff _ _ i).mpr (.inl ⟨st,no,end'⟩),
    (P.off _ _).mpr no,(P.on _ _).mpr end'⟩

theorem dependency (i j : E) :
    (∀ x, P.seen x j → P.seen x i) ↔ i = j ∨ P.net.prec i j := by
  constructor
  · intro necessary
    obtain ⟨t,b⟩ := P.visible j
    have down : Down P.net (fun e => e = j ∨ P.net.prec e j) := by
      intro a c p h
      exact .inr (h.elim (fun eq => eq ▸ p) (P.net.precTrans p))
    obtain ⟨s,h⟩ := P.realize t _ (fun _ q =>
      q.elim (fun eq => eq ▸ b) (fun p => P.down t p b)) down
    exact (h i).mp (necessary s ((h j).mpr (.inl rfl)))
  · rintro (rfl|p) x h
    · exact h
    · exact P.down x p h

theorem only_forward {i j : E} (g : D.Grows L)
    (a : Delivers L n (P.mark i) (P.mark j)) : i = j ∨ P.net.prec i j := by
  obtain ⟨f,run,s⟩ := a
  apply (P.dependency i j).mp
  intro x h
  apply Classical.byContradiction
  intro no
  have b := (P.off _ _).mp (s false x ((P.off _ _).mpr no))
  exact b ((P.reach_iff _ _).mp (Run_grows g run x) j h)

theorem mutually {m : Nat} {i j : E} (g : D.Grows L)
    (a : Delivers L n (P.mark i) (P.mark j)) (b : Delivers L m (P.mark j) (P.mark i)) :
    i = j := by
  rcases P.only_forward g a with h|h
  · exact h
  rcases P.only_forward g b with k|k
  · exact k.symm
  exact (P.net.precIrrefl i (P.net.precTrans h k)).elim

/-- The same rule acts on every state. The selection may use the entire
current state. No local implementability of this rule is claimed. -/
theorem policy (i : E) (n : Nat) (goal : W → Prop) :
    ∃ f, Run D.allBatches n f ∧ (∀ x, ¬P.seen x i → f x = x) ∧
      ∀ x, P.seen x i → (∃ y, D.Schedule n x y ∧ goal y) → goal (f x) := by
  induction n generalizing goal with
  | zero =>
    refine ⟨id,.empty,fun _ _ => rfl,?_⟩
    rintro x _ ⟨y,p,h⟩
    cases p
    exact h
  | succ n ih =>
    let enough := fun z => ∃ y, D.Batch z y ∧ goal y
    obtain ⟨f,run,fixed,get⟩ := ih enough
    let g := fun z => if h : P.seen z i ∧ enough z then Classical.choose h.2 else z
    have legal : D.allBatches g := by
      intro z
      unfold g
      split
      · rename_i h
        exact (Classical.choose_spec h.2).1
      · exact .idle _ _
    refine ⟨g ∘ f,.next run legal,?_,?_⟩
    · intro x no
      simp [fixed x no,g,no]
    · rintro x hx ⟨y,s,h⟩
      cases s with
      | extend p a =>
        have t := get x hx ⟨_,p,y,a,h⟩
        have seen := (P.reach_iff _ _).mp (Run_batches run x).reach _ hx
        simp only [Function.comp_apply,g,dif_pos (And.intro seen t)]
        exact (Classical.choose_spec t).2

theorem sends_iff (i j : E) (n : Nat) :
    Delivers D.allBatches n (P.mark i) (P.mark j) ↔
    (i = j ∨ P.net.prec i j) ∧ ∀ x, P.seen x i →
      ∃ y, D.Schedule n x y ∧ P.seen y j := by
  constructor
  · intro d
    refine ⟨P.only_forward (fun _ h x => (h x).1) d,?_⟩
    obtain ⟨f,r,h⟩ := d
    exact fun x u => ⟨f x,Run_batches r x,(P.on _ _).mp (h _ x ((P.on _ _).mpr u))⟩
  · rintro ⟨dep,t⟩
    obtain ⟨f,r,fixed,get⟩ := P.policy i n (fun x => P.seen x j)
    refine ⟨f,r,?_⟩
    intro b x h
    cases b with
    | false =>
      have u := (P.off _ _).mp h
      rw [fixed x u]
      exact (P.off _ _).mpr (fun a => u ((P.dependency _ _).mpr dep _ a))
    | true =>
      have u := (P.on _ _).mp h
      exact (P.on _ _).mpr (get _ u (t x u))

end
end Presentation
end Intrinsic.System
