import TwoReadings
import Reference

/-!
Use both sides of a word. One action on each side suffices for the
independent overwrites in Reference. This bounds context length, not the
number of questions or the number of permitted writes.
-/
namespace ShortContext

open Dao.Core.Continuation TwoReadings

section Before

variable {S A C : Type} (step : S → A → S) (ask : C → S → Prop)

/-- A later write either absorbs an earlier one or commutes with it.
The alternative must hold independently of the input state. -/
def overwrites : Prop :=
  ∀ a b, (∀ t, step (step t a) b = step t b) ∨
    (∀ t, step (step t a) b = step (step t b) a)

private theorem slide (h : overwrites step) (a : A) (u : List A) :
    (∀ t, u.foldl step (step t a) = u.foldl step t) ∨
    (∀ t, u.foldl step (step t a) = step (u.foldl step t) a) := by
  induction u with
  | nil => exact .inr fun _ => rfl
  | cons b u ih =>
    simp only [List.foldl_cons]
    rcases h a b with drop | swap
    · left; intro t; rw [drop]
    · rcases ih with hide | pass
      · left; intro t; rw [swap, hide]
      · right; intro t; rw [swap, pass]

/-- An earlier input difference hidden by u is still hidden by p ++ u.
Each write of p is absorbed or becomes a common continuation. -/
private theorem insert (h : overwrites step) (u : List A) {x y : S}
    (e : Same step ask (u.foldl step x) (u.foldl step y)) (p : List A) :
    Same step ask ((p ++ u).foldl step x) ((p ++ u).foldl step y) := by
  induction p with
  | nil => exact e
  | cons b p ih =>
    rw [List.cons_append, List.foldl_cons, List.foldl_cons]
    rcases slide step h b (p ++ u) with drop | pass
    · rw [drop x, drop y]; exact ih
    · rw [pass x, pass y]; exact sameStep ih b

/-- In an overwrite system one earlier action suffices *for this particular
pair*. Unlike reusableIff, this does not assume a test over all pairs of words. -/
theorem oneBefore (h : overwrites step) (s : S) (u v : List A) :
    asRule step ask s u v ↔ asRecord step ask s u v ∧
      ∀ a, asRecord step ask (step s a) u v := by
  refine ⟨fun H => ⟨H [], fun a => H [a]⟩, ?_⟩
  rintro ⟨base, one⟩ p
  induction p with
  | nil => exact base
  | cons a p ih =>
    -- If one word absorbs a, the one-step test shows a is silent on both.
    have quiet (eu : Same step ask (u.foldl step (step s a)) (u.foldl step s))
        (ev : Same step ask (v.foldl step (step s a)) (v.foldl step s)) :
        asRecord step ask s (a :: p ++ u) (a :: p ++ v) :=
      fun k => (insert step ask h u eu p k).trans
        ((ih k).trans (insert step ask h v ev p k).symm)
    rcases slide step h a u with du | mu
    · apply quiet
      · rw [du]; exact fun _ => Iff.rfl
      · exact fun k => (one a k).symm.trans (by rw [du]; exact base k)
    rcases slide step h a v with dv | mv
    · apply quiet
      · exact fun k => (one a k).trans (by rw [dv]; exact (base k).symm)
      · rw [dv]; exact fun _ => Iff.rfl
    -- Otherwise a passes both words. It may still be absorbed by p.
    unfold asRecord
    simp only [List.cons_append, List.foldl_cons, List.foldl_append]
    rcases slide step h a p with drop | pass
    · rw [drop]; simpa only [asRecord, List.foldl_append] using ih
    · rw [pass, mu, mv]
      simpa only [List.foldl_append] using sameStep ih a

end Before

section Writes

variable {I X : Type} [DecidableEq I] (raw : I → X → Prop) (ref : X → Prop)

private theorem independent : overwrites (Reference.step raw ref) := by
  rintro (⟨⟨i, x⟩, hx⟩ | ⟨x, hx⟩) (⟨⟨j, y⟩, hy⟩ | ⟨y, hy⟩)
  · by_cases hij : i = j
    · subst j
      left; intro t; refine Prod.ext (funext fun k => ?_) rfl
      by_cases h : k = i <;> simp [Reference.step, h]
    · right; intro t; refine Prod.ext (funext fun k => ?_) rfl
      by_cases h : k = i
      · subst k; simp [Reference.step, hij]
      · simp only [Reference.step, if_neg h]
  · exact .inr fun _ => rfl
  · exact .inr fun _ => rfl
  · exact .inl fun _ => rfl

/-- Current equality to the reference, and the answers after each single write. -/
def inspect (x y : (I → X) × X) : Prop :=
  (∀ i, Reference.answers i x ↔ Reference.answers i y) ∧
    ∀ b i, Reference.answers i (Reference.step raw ref x b) ↔
      Reference.answers i (Reference.step raw ref y b)

theorem oneAfter (x y : (I → X) × X) :
    Same (Reference.step raw ref) Reference.answers x y ↔ inspect raw ref x y := by
  refine ⟨fun e => ⟨sameNow e, fun b => sameNow (sameStep e b)⟩, ?_⟩
  rintro ⟨now, later⟩
  apply (Reference.sameIff raw ref x y).mpr
  refine ⟨now, ?_, ?_⟩
  · intro i m hm
    simpa [Reference.answers, Reference.ok, Reference.step] using
      later (.inl ⟨(i,m),hm⟩) i
  · intro i m hm
    exact later (.inr ⟨m,hm⟩) i

abbrev Write (I X : Type) (r : I → X → Prop) (f : X → Prop) :=
  {ax : I × X // r ax.1 ax.2} ⊕ {x : X // f x}

/-- For independent writes to either side of the comparison, arbitrary
left and right contexts reduce to at most one letter on each side. -/
theorem shortIff (s : (I → X) × X) (u v : List (Write I X raw ref)) :
    let step := Reference.step raw ref
    let test := fun t => inspect raw ref (u.foldl step t) (v.foldl step t)
    asRule step Reference.answers s u v ↔ test s ∧ ∀ a, test (step s a) := by
  dsimp only
  rw [oneBefore _ _ (independent raw ref)]
  simp only [asRecord, oneAfter]

end Writes

/-! Specialize to the existing reference reader, with independent writes
and the reference fixed. The alphabet and the set of practices can be infinite. -/
section Fixed

private abbrev Act {I X : Type} (raw : I → X → Prop) : Type :=
  Write I X raw (fun _ => False)

variable {I X : Type} [DecidableEq I]

private theorem refPreserved (raw : I → X → Prop) (t : (I → X) × X) (a : Act raw) :
    (Reference.step raw (fun _ => False) t a).2 = t.2 := by
  cases a with
  | inl _ => rfl
  | inr p => exact False.elim p.2

private theorem sameOfAnswers (raw : I → X → Prop) {t₁ t₂ : (I → X) × X}
    (hRef : t₁.2 = t₂.2)
    (hAns : ∀ i, Reference.answers i t₁ ↔ Reference.answers i t₂) :
    Same (Reference.step raw (fun _ => False)) Reference.answers t₁ t₂ :=
  (Reference.sameIff raw (fun _ => False) t₁ t₂).mpr
    ⟨hAns, fun _ _ _ => by rw [hRef], fun _ _ h => False.elim h⟩

private theorem swapOnly (raw : I → X → Prop) (s : (I → X) × X)
    (hraw : ∀ i x y, raw i x → raw i y → (x = s.2 ↔ y = s.2))
    (t : (I → X) × X) (a b : Act raw) (ht : t.2 = s.2) :
    Same (Reference.step raw (fun _ => False)) Reference.answers
      (Reference.step raw (fun _ => False) (Reference.step raw (fun _ => False) t a) b)
      (Reference.step raw (fun _ => False) (Reference.step raw (fun _ => False) t b) a) := by
  match a, b with
  | .inr p, _ => exact False.elim p.2
  | .inl _, .inr q => exact False.elim q.2
  | .inl ⟨(i, x), hx⟩, .inl ⟨(j, y), hy⟩ =>
    refine sameOfAnswers raw rfl fun k => ?_
    change (if k = j then y else if k = i then x else t.1 k) = t.2 ↔
      (if k = i then x else if k = j then y else t.1 k) = t.2
    by_cases kj : k = j
    · by_cases ki : k = i
      · subst i; subst j
        simpa only [if_pos rfl, ht] using hraw k y x hy hx
      · simp only [if_pos kj, if_neg ki]
    · simp only [if_neg kj]

/-- Writing an answer already given and leaving it alone agree as histories.
A previous write tests whether they agree as operations. -/
private theorem markEq (raw : I → X → Prop) (s : (I → X) × X)
    (hreus : reusable (Reference.step raw (fun _ => False)) Reference.answers s)
    {i : I} {x y : X} (hx : raw i x) (hy : raw i y)
    (hinit : s.1 i = s.2 ↔ x = s.2) :
    y = s.2 ↔ x = s.2 := by
  let ax : Act raw := .inl ⟨(i, x), hx⟩
  let ay : Act raw := .inl ⟨(i, y), hy⟩
  have hrec : asRecord (Reference.step raw (fun _ => False)) Reference.answers s [] [ax] := by
    refine sameOfAnswers raw rfl fun k => ?_
    change s.1 k = s.2 ↔ (if k = i then x else s.1 k) = s.2
    by_cases ki : k = i
    · simpa only [if_pos ki, ki] using hinit
    · rw [if_neg ki]
  have h := sameNow (hreus [] [ax] hrec [ay]) i
  change (if i = i then y else s.1 i) = s.2 ↔
    (if i = i then x else if i = i then y else s.1 i) = s.2 at h
  simpa only [if_pos rfl] using h

/-- Precisely one way for a history name to fail as a reusable rule here:
some practice admits both a matching and a nonmatching new mark. -/
theorem fixedIff (raw : I → X → Prop) (s : (I → X) × X) :
    reusable (Reference.step raw (fun _ => False)) Reference.answers s ↔
    (∀ i x y, raw i x → raw i y → (x = s.2 ↔ y = s.2)) := by
  constructor
  · intro hreus i x y hx hy
    have imp : ∀ {a b : X}, raw i a → raw i b → a = s.2 → b = s.2 := by
      intro a b ha hb has
      by_cases hsi : s.1 i = s.2
      · exact (markEq raw s hreus ha hb ⟨fun _ => has, fun _ => hsi⟩).mpr has
      · by_cases hbs : b = s.2
        · exact hbs
        · exact (markEq raw s hreus hb ha
            ⟨fun h => False.elim (hsi h), fun h => False.elim (hbs h)⟩).mp has
    exact ⟨imp hx hy, imp hy hx⟩
  · intro hraw
    exact reusableOfSwapOn (Reference.step raw (fun _ => False)) Reference.answers s
      (fun t => t.2 = s.2) rfl
      (fun t a ht => (refPreserved raw t a).trans ht)
      (swapOnly raw s hraw)

end Fixed

/-- A single-practice witness showing that agreement as a record and after any single
prepended legal write still leaves a length-1 prefix and length-1 suffix that separate
the two words. -/
theorem shortSharp {X : Type} {x y z : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let raw : Unit → X → Prop := fun _ w => w = x ∨ w = z
    let ref : X → Prop := fun w => w = y ∨ w = z
    let W := Write Unit X raw ref
    let st := Reference.step raw ref
    let s₀ : (Unit → X) × X := (fun _ => x, y)
    let wx : W := .inl ⟨((), x), Or.inl rfl⟩
    let wz : W := .inl ⟨((), z), Or.inr rfl⟩
    let ry : W := .inr ⟨y, Or.inl rfl⟩
    let rz : W := .inr ⟨z, Or.inr rfl⟩
    let u : List W := []
    let v : List W := [wx, ry]
    asRecord st Reference.answers s₀ u v ∧
    (∀ a q, Reference.answers q (([a] ++ u).foldl st s₀) ↔
            Reference.answers q (([a] ++ v).foldl st s₀)) ∧
    ¬ (after st Reference.answers ([rz], ()) (([wz] ++ u).foldl st s₀) ↔
       after st Reference.answers ([rz], ()) (([wz] ++ v).foldl st s₀)) := by
  intro raw ref W st s₀ wx wz ry rz u v
  have reset (t : (Unit → X) × X) : v.foldl st t = s₀ :=
    Prod.ext (funext fun i => by cases i; rfl) rfl
  refine ⟨?_, ?_, ?_⟩
  · change Same st Reference.answers s₀ (v.foldl st s₀)
    rw [reset]
    exact fun _ => Iff.rfl
  · intro a q
    cases q
    change Reference.answers () (st s₀ a) ↔ Reference.answers () (v.foldl st (st s₀ a))
    rw [reset]
    rcases a with ⟨⟨⟨⟩, w⟩, hw⟩ | ⟨w, hw⟩
    · change w = x ∨ w = z at hw
      rcases hw with rfl | rfl <;>
        simp [Reference.answers, Reference.ok, st, Reference.step, s₀, hxy, Ne.symm hyz]
    · change w = y ∨ w = z at hw
      rcases hw with rfl | rfl <;>
        simp [Reference.answers, Reference.ok, st, Reference.step, s₀, hxy, hxz]
  · intro eq
    have left : after st Reference.answers ([rz], ()) (([wz] ++ u).foldl st s₀) :=
      (if_pos rfl : (if () = () then z else x) = z)
    have right := eq.mp left
    change Reference.answers () (st (v.foldl st (st s₀ wz)) rz) at right
    rw [reset] at right
    exact hxz right

#print axioms shortSharp
#print axioms oneBefore
#print axioms oneAfter
#print axioms shortIff
#print axioms fixedIff
end ShortContext
