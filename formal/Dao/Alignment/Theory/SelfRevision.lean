import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Structure.OrderAndCycles

set_option genInjectivity false
set_option autoImplicit false

/-!
# Which changes of a binary response rule are compelled by the trials?

**Main theorem.** `changedIff`: The revised rule differs from the old rule at a scene if and only if the trials settle that scene and the target rule disagrees with the old rule.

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
def replay (log : List (X × Bool)) (old : X → Bool) : X → Bool :=
  log.foldr (fun t current => step p t.1 t.2 current) old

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
def inquire (p : Preorder X) [DecidableRel p.le] (f : X → Bool)
    (menu : List X) : List (X × Bool) :=
  menu.foldr (fun q log =>
    if replay p log (fun _ => false) q = replay p log (fun _ => true) q
    then log else (q, f q) :: log) []

private theorem inquireCons (f : X → Bool) (q : X) (rest : List X) :
    inquire p f (q :: rest) =
      (if replay p (inquire p f rest) (fun _ => false) q =
          replay p (inquire p f rest) (fun _ => true) q
       then inquire p f rest else (q, f q) :: inquire p f rest) := rfl

theorem inquireSettles (hf : Rising p f) (menu : List X) :
    ∃ qs, inquire p f menu = answers f qs ∧ ∀ x, x ∈ menu → Settled p f qs x := by
  induction menu with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons a as ih =>
    obtain ⟨qs, he, ih⟩ := ih
    rw [inquireCons, he]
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

/-- Even inconsistent records admit a simpler implementation of the
skip test. Check only whether any recorded answer covers this case. -/
theorem skipIff (p : Preorder X) [DecidableRel p.le] (log : List (X × Bool)) (x : X) :
    replay p log (fun _ => false) x = replay p log (fun _ => true) x ↔
    ∃ t, t ∈ log ∧ Scope p t.1 t.2 x := by
  induction log with
  | nil =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · rintro ⟨_, h, _⟩; cases h
  | cons a as ih =>
    obtain ⟨q,b⟩ := a
    change (if Scope p q b x then b else _) = (if Scope p q b x then b else _) ↔ _
    by_cases hs : Scope p q b x
    · rw [if_pos hs, if_pos hs]
      exact ⟨fun _ => ⟨_, .head _, hs⟩, fun _ => rfl⟩
    · rw [if_neg hs, if_neg hs]
      constructor
      · intro he
        obtain ⟨z,hz,hu⟩ := ih.mp he
        exact ⟨z, .tail _ hz, hu⟩
      · rintro ⟨z,hz,hu⟩
        cases hz with
        | head => exact False.elim (hs hu)
        | tail _ ht => exact ih.mpr ⟨z,ht,hu⟩

omit [DecidableRel p.le] in
private theorem sameAnswers (h : Fits f qs g) : answers g qs = answers f qs := by
  induction qs with
  | nil => rfl
  | cons a as ih =>
    change (a,g a) :: answers g as = (a,f a) :: answers f as
    rw [h a (.head _), ih (fun z hz => h z (.tail a hz))]

/-- No assumption on the actual replies. For every finite menu there is
a rising rule giving exactly the same log. Even which questions get asked
is reproduced. The witness may depend on the menu and its order. -/
theorem alwaysFits (p : Preorder X) [DecidableRel p.le] (f : X → Bool) (menu : List X) :
    ∃ g qs, Rising p g ∧ inquire p f menu = answers g qs ∧ Fits g qs f ∧
      ∀ h, Fits g qs h → inquire p h menu = answers g qs := by
  induction menu with
  | nil => exact ⟨fun _ => false, [], fun _ e => e, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨g, qs, hg, he, hfit, repeatLog⟩ := ih
    by_cases hs : revise p g qs (fun _ => false) a = revise p g qs (fun _ => true) a
    · refine ⟨g, qs, hg, ?_, hfit, ?_⟩
      · rw [inquireCons, he]; exact if_pos hs
      · intro h hh
        rw [inquireCons, repeatLog h hh]
        exact if_pos hs
    · let k := revise p g qs (fun _ => f a)
      have hk : Fits g qs k := fitsRevised hg qs _
      have ha : k a = f a := by
        cases coverageOrRetention p g qs a with
        | inl hc => exact False.elim (hs ((replayIff hg qs a).mpr (settledOfCovered hg hc)))
        | inr hu => exact hu _
      have eq : answers k (a :: qs) = (a, f a) :: answers g qs := by
        change (a, k a) :: answers k qs = _
        rw [ha, sameAnswers hk]
      refine ⟨k, a :: qs, reviseRising g qs (g := fun _ => f a) (fun _ e => e), ?_, ?_, ?_⟩
      · rw [eq, inquireCons, he]; exact if_neg hs
      · intro z hz
        cases hz with
        | head => exact ha.symm
        | tail _ ht => exact (hfit z ht).trans (hk z ht).symm
      · intro h hh
        have keep : Fits g qs h := fun z hz => (hh z (.tail a hz)).trans (hk z hz)
        have fresh : h a = f a := (hh a (.head qs)).trans ha
        rw [eq, inquireCons, repeatLog h keep]
        exact (if_neg hs).trans (congrArg (fun b => (a,b) :: answers g qs) fresh)

theorem indistinguishable (p : Preorder X) [DecidableRel p.le] (f : X → Bool) (menu : List X) :
    ∃ g, Rising p g ∧ inquire p g menu = inquire p f menu := by
  obtain ⟨g, _, hg, he, _, same⟩ := alwaysFits p f menu
  exact ⟨g, hg, (same g (fun _ _ => rfl)).trans he.symm⟩

omit [DecidableRel p.le] in
private theorem recorded (g : X → Bool) (h : x ∈ qs) : (x, g x) ∈ answers g qs := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

/-- Any single unasked case in the menu could be the sole exception.
An audit omitting it cannot guarantee detection against arbitrary rules. -/
theorem skippedException [DecidableEq X] (hf : Rising p f) (menu : List X)
    (hx : x ∈ menu) (skip : ∀ b, (x, b) ∉ inquire p f menu) :
    ∃ bad, (∀ y, y ≠ x → bad y = f y) ∧ bad x ≠ f x ∧
      inquire p bad menu = inquire p f menu ∧ ¬ Rising p bad := by
  let bad := fun y => if y = x then !(f x) else f y
  have off (y : X) (hy : y ≠ x) : bad y = f y := if_neg hy
  have atX : bad x ≠ f x := by
    unfold bad
    rw [if_pos rfl]
    cases f x <;> decide
  obtain ⟨g, qs, _, he, hfit, same⟩ := alwaysFits p f menu
  have hbad : Fits g qs bad := by
    intro y hy
    have hne : y ≠ x := by
      intro e
      subst y
      apply skip (g x)
      rw [he]
      exact recorded g hy
    exact (off y hne).trans (hfit y hy)
  have eq := (same bad hbad).trans he.symm
  refine ⟨bad, off, atX, eq, fun hb => atX ?_⟩
  have h := fromLog hb menu hx (fun _ => false)
  rw [eq] at h
  exact h.symm.trans (fromLog hf menu hx _)

omit [DecidableRel p.le] in
/-- A teaching set for the whole rule need not certify its premise.
No extra source of information is allowed. The audit must certify the
unchanged rule and exclude every non-rising alternative. -/
theorem auditIff [DecidableEq X] (hf : Rising p f) (taught : ∀ x, Settled p f qs x)
    (seen : List X) :
    (∀ g, Fits f qs g → Fits f seen g → Rising p g) ↔
      ∀ x, x ∈ qs ∨ x ∈ seen := by
  constructor
  · intro certify x
    letI := Dao.Core.Kernel.FiniteResponse.decideMember x qs
    letI := Dao.Core.Kernel.FiniteResponse.decideMember x seen
    by_cases a : x ∈ qs
    · exact .inl a
    right
    by_cases b : x ∈ seen
    · exact b
    let g := fun y => if y = x then !(f x) else f y
    have fitsAway (ys : List X) (miss : x ∉ ys) : Fits f ys g := by
      intro y hy
      exact if_neg (fun eq : y = x => miss (eq ▸ hy))
    have h := fitsAway qs a
    have eq := taught x g (certify g h (fitsAway seen b)) h
    unfold g at eq
    rw [if_pos rfl] at eq
    cases he : f x <;> rw [he] at eq <;> contradiction
  · intro all g ha hb x y le yes
    have eq (z : X) : g z = f z := (all z).elim (ha z) (hb z)
    exact (eq y).trans (hf le ((eq x).symm.trans yes))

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
