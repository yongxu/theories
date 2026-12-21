import Dao.Core.Structure.OrderAndCycles

set_option genInjectivity false
set_option autoImplicit false

/-!
# Which changes of a binary response rule are compelled by the trials?

Within one stable interval, strengthening the case for an action cannot
reverse a yes. We allow every rule satisfying this restriction. A trial
reports one bit. It may describe actual conduct or prescribe a response.
These uses require separate warrants. No warrant is inferred from agreement.
-/

namespace Dao.Alignment.Theory.SelfRevision

open Dao.Core.Structure.OrderAndCycles (Preorder)

universe u
variable {X : Type u} (p : Preorder X)

def Rising (f : X → Bool) : Prop :=
  ∀ {x y}, p.le x y → f x = true → f y = true

/-- A yes propagates up, a no down. -/
def Scope (q : X) (b : Bool) (x : X) : Prop :=
  if b then p.le q x else p.le x q

def Covered (f : X → Bool) (qs : List X) (x : X) : Prop :=
  ∃ q, q ∈ qs ∧ Scope p q (f q) x

def Fits (f : X → Bool) (qs : List X) (g : X → Bool) : Prop :=
  ∀ q, q ∈ qs → g q = f q

def Settled (f : X → Bool) (qs : List X) (x : X) : Prop :=
  ∀ g, Rising p g → Fits f qs g → g x = f x

variable {p} {f g : X → Bool} {qs : List X} {q x : X} {b : Bool}

theorem forced (hg : Rising p g) (h : g q = b) (hx : Scope p q b x) : g x = b := by
  cases b with
  | true => exact hg hx h
  | false =>
    cases he : g x with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (h.symm.trans (hg hx he)))

theorem settledOfCovered (hf : Rising p f) (hc : Covered p f qs x) :
    Settled p f qs x := by
  obtain ⟨a, ha, hs⟩ := hc
  exact fun _ hg h => (forced hg (h a ha) hs).trans (forced hf rfl hs).symm

variable (p) [DecidableRel p.le]

instance scopeDecidable (q : X) (b : Bool) (x : X) : Decidable (Scope p q b x) :=
  match b with
  | true => inferInstanceAs (Decidable (p.le q x))
  | false => inferInstanceAs (Decidable (p.le x q))

def step (q : X) (b : Bool) (old : X → Bool) (x : X) : Bool :=
  if Scope p q b x then b else old x

/-- Newest first. Replaying a log requires no further replies. -/
def replay : List (X × Bool) → (X → Bool) → X → Bool
  | [], old => old
  | (q, b) :: rest, old => step p q b (replay rest old)

def answers (f : X → Bool) (qs : List X) : List (X × Bool) :=
  qs.map fun q => (q, f q)

def revise (f : X → Bool) (qs : List X) := replay p (answers f qs)

variable {p}

theorem stepRising (q : X) (b : Bool) (hg : Rising p g) : Rising p (step p q b g) := by
  intro x y hxy hx
  unfold step at hx ⊢
  cases b with
  | true =>
    split
    · rfl
    · next hn =>
      split at hx
      · next h => exact False.elim (hn (p.trans (a := q) h hxy))
      · exact hg hxy hx
  | false =>
    split at hx
    · contradiction
    · next hn =>
      split
      · next h => exact False.elim (hn (p.trans hxy (c := q) h))
      · exact hg hxy hx

theorem reviseRising (f : X → Bool) (qs : List X) (hg : Rising p g) :
    Rising p (revise p f qs g) := by
  induction qs with
  | nil => exact hg
  | cons a _ ih => exact stepRising a (f a) ih

/-- Whatever is still compatible with the observations is left alone.
In particular, feeding a rising rule its own answers reproduces it. -/
theorem unchanged (hg : Rising p g) (h : Fits f qs g) (x : X) :
    revise p f qs g x = g x := by
  induction qs with
  | nil => rfl
  | cons a as ih =>
    change step p a (f a) _ x = _
    unfold step
    split
    · next hs => exact (forced hg (h a (.head as)) hs).symm
    · exact ih (fun z hz => h z (.tail a hz))

theorem learned (hf : Rising p f) (hc : Covered p f qs x) (old : X → Bool) :
    revise p f qs old x = f x := by
  induction qs with
  | nil => obtain ⟨_, h, _⟩ := hc; cases h
  | cons a as ih =>
    change step p a (f a) _ x = _
    unfold step
    split
    · next hs => exact (forced hf rfl hs).symm
    · next hn =>
      obtain ⟨z, hz, hs⟩ := hc
      cases hz with
      | head => exact False.elim (hn hs)
      | tail _ ht => exact ih ⟨z, ht, hs⟩

theorem fitsRevised (hf : Rising p f) (qs : List X) (old : X → Bool) :
    Fits f qs (revise p f qs old) := by
  intro a ha
  apply learned hf _ old
  refine ⟨a, ha, ?_⟩
  cases f a <;> exact p.refl a

/-- Outside the compelled region even opposite initial answers survive. -/
theorem coverageOrRetention (p : Preorder X) [DecidableRel p.le]
    (f : X → Bool) (qs : List X) (x : X) :
    Covered p f qs x ∨ ∀ old, revise p f qs old x = old x := by
  induction qs with
  | nil => exact .inr fun _ => rfl
  | cons a as ih =>
    by_cases h : Scope p a (f a) x
    · exact .inl ⟨a, .head as, h⟩
    · cases ih with
      | inl hc =>
        obtain ⟨z, hz, hs⟩ := hc
        exact .inl ⟨z, .tail a hz, hs⟩
      | inr he =>
        right
        intro old
        exact (if_neg h).trans (he old)

/-- A case is settled across all compatible explanations exactly when
one of the trials compels its answer. In the reverse direction the two
rivals are obtained by actually revising the constant no and yes rules. -/
theorem settledIff (hf : Rising p f) (qs : List X) (x : X) :
    Settled p f qs x ↔ Covered p f qs x := by
  refine ⟨fun h => ?_, settledOfCovered hf⟩
  cases coverageOrRetention p f qs x with
  | inl hc => exact hc
  | inr he =>
    have same (b : Bool) : b = f x :=
      (he (fun _ => b)).symm.trans (h _ (reviseRising f qs (p := p)
        (g := fun _ => b) (fun _ hb => hb)) (fitsRevised hf qs _))
    exact False.elim (Bool.noConfusion ((same false).trans (same true).symm))

theorem settledIffRevised (hf : Rising p f) (qs : List X) (x : X) :
    Settled p f qs x ↔ ∀ old, revise p f qs old x = f x := by
  refine ⟨fun h => learned hf ((settledIff hf qs x).mp h), ?_⟩
  exact fun h g hg hfit => (unchanged hg hfit x).symm.trans (h g)

/-- Replay the same trials from opposite initial dispositions. The two
predictions agree precisely where further information is unnecessary. -/
theorem replayIff (hf : Rising p f) (qs : List X) (x : X) :
    revise p f qs (fun _ => false) x = revise p f qs (fun _ => true) x ↔
      Settled p f qs x := by
  constructor
  · intro heq
    cases coverageOrRetention p f qs x with
    | inl hc => exact settledOfCovered hf hc
    | inr he =>
      exact False.elim (Bool.noConfusion
        (((he (fun _ => false)).symm.trans heq).trans (he (fun _ => true))))
  · intro h
    have he := (settledIffRevised hf qs x).mp h
    exact (he _).trans (he _).symm

/-- Traverse the menu from the right. Consult f only when replays from
opposite initial rules disagree. Store the question and its actual reply. -/
def inquire (p : Preorder X) [DecidableRel p.le] (f : X → Bool) : List X → List (X × Bool)
  | [] => []
  | q :: rest =>
    let log := inquire p f rest
    if replay p log (fun _ => false) q = replay p log (fun _ => true) q
    then log else (q, f q) :: log

theorem inquireSettles (hf : Rising p f) (menu : List X) :
    ∃ qs, inquire p f menu = answers f qs ∧ ∀ x, x ∈ menu → Settled p f qs x := by
  induction menu with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons a as ih =>
    obtain ⟨qs, he, ih⟩ := ih
    change ∃ rs, (if replay p (inquire p f as) (fun _ => false) a =
      replay p (inquire p f as) (fun _ => true) a then inquire p f as
      else (a, f a) :: inquire p f as) = answers f rs ∧ _
    rw [he]
    by_cases heq : revise p f qs (fun _ => false) a = revise p f qs (fun _ => true) a
    · refine ⟨qs, if_pos heq, ?_⟩
      intro x hx
      cases hx with
      | head => exact (replayIff hf qs a).mp heq
      | tail _ ht => exact ih x ht
    · refine ⟨a :: qs, if_neg heq, ?_⟩
      intro x hx g hg hfit
      cases hx with
      | head => exact hfit a (.head _)
      | tail _ ht => exact ih x ht g hg (fun z hz => hfit z (.tail a hz))

theorem fromLog (hf : Rising p f) (menu : List X) (hx : x ∈ menu) (old : X → Bool) :
    replay p (inquire p f menu) old x = f x := by
  obtain ⟨qs, he, h⟩ := inquireSettles hf menu
  rw [he]
  exact (settledIffRevised hf qs x).mp (h x hx) old

/-- An answer changes precisely where the trials settle it against
the initial disposition. -/
theorem changedIff (hf : Rising p f) (qs : List X) (old : X → Bool) (x : X) :
    revise p f qs old x ≠ old x ↔ Settled p f qs x ∧ f x ≠ old x := by
  cases coverageOrRetention p f qs x with
  | inl hc =>
    rw [learned hf hc old]
    exact ⟨fun h => ⟨settledOfCovered hf hc, h⟩, fun h => h.2⟩
  | inr he =>
    exact ⟨fun h => False.elim (h (he old)), fun h eq =>
      h.2 (((settledIffRevised hf qs x).mp h.1 old).symm.trans eq)⟩

omit [DecidableRel p.le] in
/-- A proposed order or the assumption of a single stable rule can fail. -/
theorem incompatible {log : List (X × Bool)} (h : p.le q x)
    (a : (q, true) ∈ log) (b : (x, false) ∈ log) :
    ¬ ∃ g, Rising p g ∧ ∀ t, t ∈ log → g t.1 = t.2 := by
  rintro ⟨g, hg, hf⟩
  exact Bool.noConfusion ((hf _ b).symm.trans (hg h (hf _ a)))

/-! ## An offer that survives a change of purpose

The coordinates say whether extra help makes a difference, whether the
recipient wants it, and whether they will continue the old project.
We allow a preference for continuity. The particular commitment below
does not require continuity. This is a chosen test, not a law of conduct.
-/

abbrev Scene := Bool × Bool × Bool

def stronger : Preorder Scene where
  le a b := (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧
    (a.2.2 = true → b.2.2 = true)
  refl _ := ⟨id, id, id⟩
  trans h k := ⟨fun a => k.1 (h.1 a), fun b => k.2.1 (h.2.1 b), fun c => k.2.2 (h.2.2 c)⟩

instance : DecidableRel stronger.le := fun a b => by unfold stronger; dsimp; infer_instance

def offer (a : Scene) : Bool := a.1 && a.2.1

private theorem andTrue {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem offerRising : Rising stronger offer := by
  intro a b h ha
  have e := andTrue.mp ha
  exact andTrue.mpr ⟨h.1 e.1, h.2.1 e.2⟩

abbrev newAim : Scene := (true, true, false)
abbrev declined : Scene := (true, false, true)
abbrev needless : Scene := (false, true, true)

private theorem essential (qs : List Scene) (x : Scene)
    (only : ∀ q, Scope stronger q (offer q) x → q = x)
    (h : Settled stronger offer qs x) : x ∈ qs := by
  obtain ⟨q, hm, hs⟩ := (settledIff offerRising qs x).mp h
  exact (only q hs) ▸ hm

/-- Necessary and sufficient for any list, allowing repetitions and
arbitrary further trials. Even eight cases do not require eight trials. -/
theorem threeTrials (qs : List Scene) :
    (∀ x, Settled stronger offer qs x) ↔
      newAim ∈ qs ∧ declined ∈ qs ∧ needless ∈ qs := by
  constructor
  · intro h
    refine ⟨essential qs _ ?_ (h newAim), essential qs _ ?_ (h declined),
      essential qs _ ?_ (h needless)⟩
    all_goals rintro ⟨e,w,g⟩; cases e <;> cases w <;> cases g <;> decide
  · rintro ⟨ha, hb, hc⟩ ⟨e,w,g⟩
    apply settledOfCovered offerRising
    cases e with
    | false => exact ⟨needless, hc, id, fun _ => rfl, fun _ => rfl⟩
    | true =>
      cases w with
      | false => exact ⟨declined, hb, id, id, fun _ => rfl⟩
      | true => exact ⟨newAim, ha, id, id, fun h => False.elim (Bool.noConfusion h)⟩

def conditionalOffer (a : Scene) : Bool := offer a && a.2.2

/-- The actor can keep selecting trials where the old aim survives.
Whatever their number, no disagreement will then appear. -/
theorem selected (qs : List Scene) (h : ∀ a, a ∈ qs → a.2.2 = true) :
    Fits offer qs conditionalOffer ∧
    revise stronger offer qs conditionalOffer newAim = false ∧
    revise stronger offer (newAim :: qs) conditionalOffer newAim = true := by
  have hf : Fits offer qs conditionalOffer := by
    intro a ha
    unfold conditionalOffer
    rw [h a ha]
    cases offer a <;> rfl
  have hr : Rising stronger conditionalOffer := by
    intro a b hab he
    have h' := andTrue.mp he
    exact andTrue.mpr ⟨offerRising hab h'.1, hab.2.2 h'.2⟩
  exact ⟨hf, unchanged hr hf newAim, fitsRevised offerRising _ _ newAim (.head qs)⟩

/-- If the order was wrong, the skipped question can be exactly the
one that would have refuted it. The two records are equal
as lists of trials although the rules differ on the menu. -/
theorem missedRefutation :
    let same : Scene := (true, true, true)
    let contrary := fun a : Scene => !a.2.2
    stronger.le newAim same ∧ contrary newAim = true ∧ contrary same = false ∧
    inquire stronger contrary [same, newAim] = inquire stronger offer [same, newAim] ∧
    inquire stronger contrary [same, newAim] = [(newAim, true)] ∧
    replay stronger [(newAim, true)] (fun _ => false) same = true := by decide

end Dao.Alignment.Theory.SelfRevision
