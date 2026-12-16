import JointDecision
import Joint

/-!
An occurrence is used once. At a meeting the participants exchange all
currently held demand records, with origin labels intact. A later holder
cannot use an earlier meeting retroactively. As in the static memory in
Concern.Contact, meetings may overlap and are not directed.
-/
set_option autoImplicit false
namespace JointDecision
open Concern.Contact

universe u v
variable {I : Type u} {E : Type v}

/-- An update with no distinguished sender, recipient or final observer. -/
def exchange (v : I → E → Prop) (m : I → Prop) (j : I) (e : E) :=
  v j e ∨ (m j ∧ ∃ i, m i ∧ v i e)

def pool (v : I → E → Prop) (ms : List (I → Prop)) := ms.foldl exchange v

/-- Only the active requests need travel if absences or the coverage
schedule can be checked independently. -/
theorem actualRead (v : I → E → Prop) (r : E → Prop) (ms : List (I → Prop)) :
    pool (fun i => read v i r) ms = fun i => read (pool v ms) i r := by
  induction ms generalizing v with
  | nil => rfl
  | cons m ms ih =>
    have eq : exchange (fun i => read v i r) m = fun i => read (exchange v m) i r := by
      funext j e
      apply propext
      constructor
      · rintro (here | ⟨hj, i, hi, has, on⟩)
        · exact ⟨.inl here.1, here.2⟩
        · exact ⟨.inr ⟨hj, i, hi, has⟩, on⟩
      · rintro ⟨here | ⟨hj, i, hi, has⟩, on⟩
        · exact .inl ⟨here, on⟩
        · exact .inr ⟨hj, i, hi, has, on⟩
    change pool (exchange _ m) ms = fun i => read (pool (exchange v m) ms) i r
    rw [eq, ih]

inductive Route (v : I → E → Prop) (e : E) : List (I → Prop) → I → Prop where
  | source {i} : v i e → Route v e [] i
  | keep {ms i} (m) : Route v e ms i → Route v e (ms ++ [m]) i
  | hand {ms i j} {m : I → Prop} :
      Route v e ms i → m i → m j → Route v e (ms ++ [m]) j

theorem routeIff (v : I → E → Prop) (e : E) (ms : List (I → Prop)) (j : I) :
    pool v ms j e ↔ Route v e ms j := by
  constructor
  · suffices aux : ∀ ls : List (I → Prop), ∀ i, pool v ls.reverse i e → Route v e ls.reverse i by
      simpa only [List.reverse_reverse] using aux ms.reverse j
    intro ls
    induction ls with
    | nil => exact fun _ h => .source h
    | cons m ls ih =>
      intro k
      rw [List.reverse_cons]
      unfold pool
      rw [List.foldl_append]
      rintro (here | ⟨hj, i, hi, has⟩)
      · exact .keep m (ih k here)
      · exact .hand (ih i has) hi hj
  · intro route
    induction route with
    | source h => exact h
    | keep m _ ih =>
      unfold pool
      rw [List.foldl_append]
      exact .inl ih
    | hand _ hi hj ih =>
      unfold pool
      rw [List.foldl_append]
      exact .inr ⟨hj, _, hi, ih⟩

/-- Retaining edges forever is an upper bound. -/
theorem stored {v : I → E → Prop} {ms : List (I → Prop)} {e : E} {j : I}
    (has : pool v ms j e) :
    ∃ i, v i e ∧ Link (fun m => m ∈ ms) i j := by
  have route := (routeIff ..).mp has
  clear has
  induction route with
  | source h => exact ⟨_, h, .here _⟩
  | keep m _ ih =>
    obtain ⟨i, h, link⟩ := ih
    exact ⟨i, h, link.keep fun _ old => List.mem_append.mpr (.inl old)⟩
  | @hand ms i j m _ hi hj ih =>
    obtain ⟨k, h, link⟩ := ih
    exact ⟨k, h, .hop (link.keep fun _ old => List.mem_append.mpr (.inl old))
      (List.mem_append.mpr (.inr (.head _))) hi hj⟩

/-- Any static route can be realized if its meetings may be scheduled
again, in the order of use. No uniform time bound is asserted. -/
theorem replay (v : I → E → Prop) (e : E) (H : Memory I) (j : I) :
    (∃ ms, (∀ m ∈ ms, H m) ∧ pool v ms j e) ↔ ∃ i, v i e ∧ Link H i j := by
  constructor
  · rintro ⟨ms, ok, has⟩
    obtain ⟨i, old, link⟩ := stored has
    exact ⟨i, old, link.keep ok⟩
  · rintro ⟨i, old, link⟩
    induction link with
    | here => exact ⟨[], (fun _ h => by nomatch h), old⟩
    | @hop _ _ m _ hm left right ih =>
      obtain ⟨ms, ok, has⟩ := ih
      refine ⟨ms ++ [m], ?_, (routeIff ..).mpr (.hand ((routeIff ..).mp has) left right)⟩
      intro n inn
      rcases List.mem_append.mp inn with ang | one
      · exact ok _ ang
      · exact (List.mem_singleton.mp one).symm ▸ hm

/-- Contact only increases the feasible protocol class in this model
when the old local records and the actuation rule are held fixed. -/
theorem moreEvidence {V W : I → E → Prop} (more : ∀ i e, V i e → W i e)
    {T : Type _} {g : T → Team I → Prop} (mono : ∀ t, Increasing (g t))
    {C : Team I} (c : Covers V g C) : Covers W g C :=
  ⟨c.1, fun e t yes =>
    c.2 e t (mono t (fun i h => ⟨h.1, fun old => h.2 (more i e old)⟩) yes)⟩

end JointDecision
