import SingleChanges

/-! The direct-effect relation is measured by one-coordinate contrasts.
Its graph can have arbitrary valence. The bound is a bound in that
graph, with no independent claim of spatial locality. -/
namespace Relay
universe u v w
variable {W : Type u} {I : Type v} {O : Type w}

abbrev Lab (W : Type u) := (W → W) → Prop

/-- An open-loop protocol with an upper budget. An admissible map can
itself be a feedback rule on what is available at this stage. -/
inductive Run (L : Lab W) : Nat → (W → W) → Prop
  | empty : Run L 0 id
  | rest {n f} : Run L n f → Run L (n+1) f
  | next {n f g} : Run L n f → L g → Run L (n+1) (g ∘ f)

variable {L : Lab W} {f g : W → W} {m n : Nat}

theorem Run.single (a : L f) : Run L 1 f := .next .empty a

theorem Run.mono (h : Run L m f) (le : m ≤ n) : Run L n f := by
  induction le with
  | refl => exact h
  | step _ ih => exact .rest ih

theorem Run.serial (a : Run L m f) (b : Run L n g) : Run L (m+n) (g ∘ f) := by
  induction b with
  | empty => exact a
  | rest _ ih => exact .rest ih
  | @next n g k _ l ih => exact Run.next (f := g ∘ f) (g := k) ih l

namespace Survey
variable (S : Survey W I O)

def Direct (L : Lab W) (i j : I) :=
  ∃ f, L f ∧ S.Pivot (fun x => S.read (f x) j) i

inductive Via (S : Survey W I O) (L : Lab W) : Nat → I → I → Prop
  | stay (i) : Via S L 0 i i
  | wait {n i j} : Via S L n i j → Via S L (n+1) i j
  | next {n i j k} : Via S L n i j → S.Direct L j k → Via S L (n+1) i k

def Explained (L : Lab W) := ∀ f, L f → ∀ (x y : W) (j : I),
  S.read (f x) j ≠ S.read (f y) j → ∃ i, S.read x i ≠ S.read y i ∧ S.Direct L i j

variable {S} {x y : W} {i j k : I}

theorem Via.serial (a : S.Via L m i j) (b : S.Via L n j k) :
    S.Via L (m+n) i k := by
  induction b with
  | stay => exact a
  | wait _ ih => exact .wait (ih a)
  | next _ l ih => exact .next (ih a) l

/-- No hidden input was read, and no history outside W was spliced.
Consecutive links may still have been witnessed in different contexts. -/
theorem trace_for (h : S.Explained L) (run : Run L n f)
    (diff : S.read (f x) j ≠ S.read (f y) j) :
    ∃ i, S.read x i ≠ S.read y i ∧ S.Via L n i j := by
  induction run generalizing j with
  | empty => exact ⟨j,diff,.stay _⟩
  | rest _ ih =>
    obtain ⟨i,e,u⟩ := ih diff
    exact ⟨i,e,.wait u⟩
  | @next n f g _ a ih =>
    obtain ⟨k,e,p⟩ := h g a (f x) (f y) j diff
    obtain ⟨i,d,u⟩ := ih e
    exact ⟨i,d,.next u p⟩

theorem Connected.explains (h : S.Connected) : S.Explained L := by
  intro f a x y j d
  obtain ⟨i,r,q⟩ := h.trace (f := fun w => S.read (f w) j) (x := x) (y := y) d
  exact ⟨i,r,_,a,q⟩

theorem from_one (h : S.Explained L) (run : Run L n f) (edit : S.Edit i x y)
    (diff : S.read (f x) j ≠ S.read (f y) j) : S.Via L n i j := by
  obtain ⟨k,e,p⟩ := trace_for h run diff
  by_cases eq : k = i
  · exact eq ▸ p
  · exact (e (edit.2 k eq)).elim

end Survey

/-- A site and two nonempty, distinguishable classes of local readings.
Correctness below is universal over all states with each reading. -/
structure Port (S : Survey W I O) where
  site : I
  holds : Bool → O → Prop
  possible : ∀ b, ∃ x, holds b (S.read x site)
  distinct : ∀ r, holds false r → ¬holds true r

variable {S : Survey W I O} {A B C : Port S}

def Port.atState (A : Port S) (b : Bool) (x : W) := A.holds b (S.read x A.site)

def Port.isolated (A : Port S) := ∃ x y, S.Edit A.site x y ∧ A.atState false x ∧ A.atState true y

def Sends (f : W → W) (A B : Port S) :=
  ∀ b x, A.atState b x → B.atState b (f x)

def Delivers (L : Lab W) (n : Nat) (A B : Port S) :=
  ∃ f, Run L n f ∧ Sends f A B

theorem Delivers.stay (L : Lab W) (A : Port S) : Delivers L 0 A A :=
  ⟨id,.empty,fun _ _ => id⟩

theorem Delivers.serial (a : Delivers L m A B) (b : Delivers L n B C) :
    Delivers L (m+n) A C := by
  obtain ⟨f,p,h⟩ := a
  obtain ⟨g,q,k⟩ := b
  exact ⟨g ∘ f,p.serial q,fun c x u => k _ _ (h c x u)⟩

theorem Delivers.mono (a : Delivers L m A B) (le : m ≤ n) : Delivers L n A B := by
  obtain ⟨f,p,h⟩ := a
  exact ⟨f,p.mono le,h⟩

theorem Delivers.via (a : Delivers L n A B) (h : S.Explained L) (s : A.isolated) :
    S.Via L n A.site B.site := by
  obtain ⟨f,p,q⟩ := a
  obtain ⟨x,y,edit,fx,ty⟩ := s
  apply Survey.from_one h p edit
  intro eq
  have t : B.holds true (S.read (f y) B.site) := q _ _ ty
  exact B.distinct _ (q _ _ fx) (eq ▸ t)

theorem Delivers.path (a : Delivers L n A B) (h : S.Connected) (s : A.isolated) :
    S.Via L n A.site B.site := a.via h.explains s

end Relay
