import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Theory.Dialogue
import Dao.Core.Kernel.FiniteResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# When can people jointly answer despite a possible common mistake?

**Main theorem.** `separatesIff`: Given a complete list of channels, the masked readings determine the target if and only if no admissible failure scenario allows two different target values to agree.

A record has one entry per channel. A failure scenario names *all* channels
that may be wrong together. These channels may report anything, including
the truth. Other entries must equal the given reading in the actual world.
There is no probability, independence assumption, or privileged access to
the actual scenario. Repeated observations can share a single failure.

We first characterize agreement among explanations, then give an executable
test for comparisons of stable Boolean positions. All assignments to the
positions are admitted in that specialization. Its feasibility test needs
only lists of channels and scenarios, not a list of assignments.
-/

namespace Dao.Alignment.Theory.JointInquiry

open Dao.Core.Kernel.FiniteResponse

universe u v w z a
variable {X : Type u} {I : Type v} {F : Type w} {O : Type z} {A : Type a}

variable (read : X → I → O) (bad : F → I → Bool) (target : X → A)

def Explains (x : X) (record : I → O) : Prop :=
  ∃ s, ∀ i, bad s i = false → read x i = record i

/-- For each possible record the target has just one value. No requirement
on impossible records. For any world to have a record, F must be inhabited. -/
def Determines : Prop :=
  ∀ r x y, Explains read bad x r → Explains read bad y r → target x = target y

/-- A common record can be made by using y's reading wherever the first
scenario permits a mistake and x's reading everywhere else. -/
theorem commonIff (x y : X) :
    (∃ r, Explains read bad x r ∧ Explains read bad y r) ↔
      ∃ s t, ∀ i, bad s i = false → bad t i = false → read x i = read y i := by
  constructor
  · rintro ⟨r, ⟨s, hs⟩, t, ht⟩
    exact ⟨s, t, fun i a b => (hs i a).trans (ht i b).symm⟩
  · rintro ⟨s, t, same⟩
    refine ⟨fun i => if bad s i then read y i else read x i, ⟨s, ?_⟩, t, ?_⟩
    · intro i clean
      dsimp only
      rw [clean]
      rfl
    · intro i clean
      dsimp only
      cases h : bad s i
      · exact (same i h clean).symm
      · rfl

/-- The two possible failures may be different. The criterion does not
require deciding equality of readings or enumerating the channels. -/
theorem determinesIff :
    Determines read bad target ↔
      ∀ x y s t, (∀ i, bad s i = false → bad t i = false → read x i = read y i) →
        target x = target y := by
  constructor
  · intro ok x y s t h
    obtain ⟨r, a, b⟩ := (commonIff read bad x y).mpr ⟨s, t, h⟩
    exact ok r x y a b
  · intro ok r x y a b
    obtain ⟨s, t, h⟩ := (commonIff read bad x y).mp ⟨r, a, b⟩
    exact ok x y s t h

/-- On a finite channel list we can exhibit a surviving disagreement
for every pair of worlds with different answers, for each pair of masks. -/
theorem separatesIff [DecidableEq O] [DecidableEq A]
    (channels : List I) (cover : ∀ i, i ∈ channels) :
    Determines read bad target ↔
      ∀ x y, target x ≠ target y → ∀ s t,
        ∃ i, bad s i = false ∧ bad t i = false ∧ read x i ≠ read y i := by
  refine (determinesIff read bad target).trans ⟨?_, ?_⟩
  · intro ok x y diff s t
    cases findOrRefute (fun i =>
        bad s i = false ∧ bad t i = false ∧ read x i ≠ read y i) channels with
    | inl hit => exact ⟨hit.val, hit.property.2⟩
    | inr miss =>
      refine (diff (ok x y s t ?_)).elim
      intro i h k
      by_cases eq : read x i = read y i
      · exact eq
      · exact (miss.down i (cover i) ⟨h, k, eq⟩).elim
  · intro sep x y s t same
    by_cases eq : target x = target y
    · exact eq
    · obtain ⟨i, h, k, ne⟩ := sep x y eq s t
      exact (ne (same i h k)).elim

/-- Covering every old channel with any number of copies changes no
guarantee if the copies inherit their source's exposure to mistakes. -/
theorem copiesIff {J : Type} (source : J → I) (onto : ∀ i, ∃ j, source j = i) :
    Determines (fun x j => read x (source j)) (fun s j => bad s (source j)) target ↔
      Determines read bad target := by
  refine (determinesIff _ _ _).trans (Iff.trans ?_ (determinesIff read bad target).symm)
  constructor
  · exact fun ok x y s t same => ok x y s t (fun j => same (source j))
  · intro ok x y s t same
    refine ok x y s t ?_
    intro i
    obtain ⟨j, rfl⟩ := onto i
    exact same j

namespace Comparison

open Dao.Alignment.Theory.UnaskedResponse
open Dao.Core.Kernel.Unfolding

variable {K : Type} (edge : I → K × K)

/-- Each channel reports whether the two indicated positions differ. -/
def compareAt (f : K → Bool) (i : I) : Bool :=
  f (edge i).1 ^^ f (edge i).2

def log (skip r : I → Bool) : List I → List (Reply K)
  | [] => []
  | i :: rest =>
    if skip i then log skip r rest
    else ⟨(edge i).1, (edge i).2, r i⟩ :: log skip r rest

private theorem fitsIff (skip r : I → Bool) (f : K → Bool)
    (channels : List I) (cover : ∀ i, i ∈ channels) :
    Fits (log edge skip r channels) f ↔
      ∀ i, skip i = false → compareAt edge f i = r i := by
  have go (l : List I) :
      Fits (log edge skip r l) f ↔
        ∀ i, i ∈ l → skip i = false → compareAt edge f i = r i := by
    induction l with
    | nil => exact ⟨(fun _ _ m => nomatch m), (fun _ _ m => nomatch m)⟩
    | cons i l ih =>
      rw [log]
      cases h : skip i
      · constructor
        · intro fit j m good
          cases m with
          | head => exact fit _ (.head _)
          | tail _ t => exact ih.mp (fun e a => fit e (.tail _ a)) j t good
        · intro fit e m
          cases m with
          | head => exact fit i (.head _) h
          | tail _ t => exact ih.mpr (fun j a => fit j (.tail _ a)) _ t
      · constructor
        · intro fit j m good
          cases m with
          | head => exact Bool.noConfusion (h.symm.trans good)
          | tail _ t => exact ih.mp fit j t good
        · exact fun fit => ih.mpr (fun j a => fit j (.tail _ a))
  exact (go channels).trans ⟨fun h i => h i (cover i), fun h i _ => h i⟩

private theorem cross (a b c d : Bool) :
    ((a ^^ c) ^^ (b ^^ d)) = false ↔ (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact ⟨fun _ => rfl, fun _ => rfl⟩
          | exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

variable [DecidableEq K]

/-- Ignore all channels potentially compromised in either scenario. The
remaining edges get dummy zero labels. Only connectivity matters here. -/
theorem pathsIff (channels : List I) (cover : ∀ i, i ∈ channels) (x y : K) :
    Determines (compareAt edge) bad (fun f => f x ^^ f y) ↔
      ∀ s t, Reach (graph (log edge (fun i => bad s i || bad t i)
        (fun _ => false) channels)) x y := by
  refine (determinesIff _ _ _).trans ⟨?_, ?_⟩
  · intro ok s t
    let mask := fun i => bad s i || bad t i
    let l := log edge mask (fun _ => false) channels
    have zero : Fits l (fun _ => false) := by
      exact (fitsIff edge mask _ _ channels cover).mpr (fun _ _ => rfl)
    refine (answersIffPath l x y).mp ⟨false, (answerIffAgreement ⟨_, zero⟩ x y false).mpr ?_⟩
    intro f fit
    apply ok f (fun _ => false) s t
    intro i a b
    exact (fitsIff edge mask _ _ channels cover).mp fit i (by unfold mask; rw [a, b]; rfl)
  · intro path f g s t agree
    let mask := fun i => bad s i || bad t i
    let l := log edge mask (fun _ => false) channels
    have zero : Fits l (fun _ => false) :=
      (fitsIff edge mask _ _ channels cover).mpr (fun _ _ => rfl)
    have diff : Fits l (fun k => f k ^^ g k) := by
      refine (fitsIff edge mask _ _ channels cover).mpr ?_
      intro i clean
      have both := Bool.or_eq_false_iff.mp clean
      exact (cross _ _ _ _).mpr (agree i both.1 both.2)
    exact (cross _ _ _ _).mp
      ((answerIffAgreement ⟨_, zero⟩ x y false).mp (answerOfPath zero (path s t)) _ diff)

/-- Test each answer separately. Two successes indicate ambiguity, two
failures an impossible record. Never infer one answer from the failure
of the other alone. The edge added here is hypothetical. -/
def canBe (channels : List I) (scenarios : List F) (r : I → Bool) (x y : K) (b : Bool) :
    Bool :=
  scenarios.any (fun s => Dialogue.consistent (⟨x, y, b⟩ :: log edge (bad s) r channels))

private theorem anyWitness (p : F → Bool) (l : List F) :
    l.any p = true ↔ ∃ s, s ∈ l ∧ p s = true := by
  induction l with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_, m, _⟩
      cases m
  | cons s l ih =>
    refine Dao.Core.Kernel.Arithmetic.orTrueIff.trans ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨s, .head _, h⟩
      · obtain ⟨t, m, h⟩ := ih.mp h
        exact ⟨t, .tail _ m, h⟩
    · rintro ⟨t, m, h⟩
      cases m with
      | head => exact .inl h
      | tail _ m => exact .inr (ih.mpr ⟨t, m, h⟩)

theorem canBeIff (channels : List I) (cover : ∀ i, i ∈ channels)
    (scenarios : List F) (all : ∀ s, s ∈ scenarios) (r : I → Bool) (x y : K) (b : Bool) :
    canBe bad edge channels scenarios r x y b = true ↔
      ∃ f, Explains (compareAt edge) bad f r ∧ (f x ^^ f y) = b := by
  unfold canBe
  refine (anyWitness _ _).trans ⟨?_, ?_⟩
  · rintro ⟨s, _, ok⟩
    obtain ⟨f, fit⟩ := (Dialogue.consistentIff _).mp ok
    exact ⟨f, ⟨s, (fitsIff edge (bad s) r f channels cover).mp
      (fun e mem => fit e (.tail _ mem))⟩, fit _ (.head _)⟩
  · rintro ⟨f, ⟨s, honest⟩, eq⟩
    refine ⟨s, all _, (Dialogue.consistentIff _).mpr ⟨f, ?_⟩⟩
    intro e mem
    cases mem with
    | head => exact eq
    | tail _ m => exact (fitsIff edge (bad s) r f channels cover).mpr honest _ m

/-- The concrete test leaves exactly the true answer on every admissible
report iff the two-deletion connectivity condition holds. -/
theorem recoversIff (channels : List I) (cover : ∀ i, i ∈ channels)
    (scenarios : List F) (all : ∀ s, s ∈ scenarios) (x y : K) :
    (∀ r f, Explains (compareAt edge) bad f r → ∀ b,
      (canBe bad edge channels scenarios r x y b = true ↔ (f x ^^ f y) = b)) ↔
      ∀ s t, Reach (graph (log edge (fun i => bad s i || bad t i)
        (fun _ => false) channels)) x y := by
  have spec := canBeIff bad edge channels cover scenarios all
  refine Iff.trans ?_ (pathsIff bad edge channels cover x y)
  constructor
  · intro exactness r f g a b
    exact (exactness r f a _).mp ((spec r x y _).mpr ⟨g, b, rfl⟩)
  · intro ok r f a b
    refine (spec r x y b).trans ⟨?_, fun h => ⟨f, a, h⟩⟩
    rintro ⟨g, c, h⟩
    exact (ok r f g a c).trans h

end Comparison

namespace Calibration

abbrev Triple := Bool × Bool × Bool

/-- The same two reliable instruments compare a known zero and a new bit.
Their fixed (unknown) wiring cancels. The third may give arbitrary replies
on both occasions. No information identifying that instrument is sent. -/
def Admits (c r : Triple) (x : Bool) : Prop :=
  let a := (c.1 ^^ r.1) = x
  let b := (c.2.1 ^^ r.2.1) = x
  let d := (c.2.2 ^^ r.2.2) = x
  (a ∧ b) ∨ (a ∧ d) ∨ (b ∧ d)

def recover (c r : Triple) : Bool :=
  let a := c.1 ^^ r.1
  if a = (c.2.1 ^^ r.2.1) then a else c.2.2 ^^ r.2.2

theorem sufficient (c r : Triple) (x : Bool) (ok : Admits c r x) : recover c r = x := by
  unfold recover
  dsimp only
  rcases ok with ⟨a, b⟩ | ⟨a, d⟩ | ⟨b, d⟩
  · exact (if_pos (a.trans b.symm)).trans a
  · split <;> assumption
  · split
    · rename_i h
      exact h.trans b
    · exact d

/-- Any two different calibrations collide on some *common* new reading
with opposite answers. At a differing coordinate both panels can be
reliable. Give each panel one of the two remaining coordinates. Thus a
single letter sent before seeing the new reading needs all eight values.
All calibrations are possible even if the preceding item was zero and
repeated the calibration exactly, leaving every failure location open. -/
theorem necessary {M : Type u} (enc : Triple → M) (guess : M → Triple → Bool)
    (ok : ∀ c r x, Admits c r x → guess (enc c) r = x) :
    ∀ c d, enc c = enc d → c = d := by
  intro c d eq
  have collision (r : Triple) (left : Admits c r false) (right : Admits d r true) : False :=
    Bool.noConfusion ((ok c r false left).symm.trans
      ((congrArg (fun m => guess m r) eq).trans (ok d r true right)))
  have same (x : Bool) : (x ^^ x) = false := by cases x <;> rfl
  have flip (x : Bool) : (x ^^ !x) = true := by cases x <;> rfl
  have diff (x y : Bool) (h : x ≠ y) : (y ^^ x) = true := by
    cases x <;> cases y <;> first | rfl | exact (h rfl).elim
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · by_cases h : c.1 = d.1
    · exact h
    · exact (collision (c.1, c.2.1, !d.2.2) (.inl ⟨same _, same _⟩)
        (.inr (.inl ⟨diff _ _ h, flip _⟩))).elim
  · by_cases h : c.2.1 = d.2.1
    · exact h
    · exact (collision (c.1, c.2.1, !d.2.2) (.inl ⟨same _, same _⟩)
        (.inr (.inr ⟨diff _ _ h, flip _⟩))).elim
  · by_cases h : c.2.2 = d.2.2
    · exact h
    · exact (collision (c.1, !d.2.1, c.2.2) (.inr (.inl ⟨same _, same _⟩))
        (.inr (.inr ⟨flip _, diff _ _ h⟩))).elim

end Calibration

/-! ## Does the same source have to be reliable on both readings?

For each scenario, reference and item failures may be linked in *any* way.
Choosing the same mask twice models a persistent faulty group. Permitting
an arbitrary pair models a group which can change between the readings. -/

namespace TwoReadings

variable {J : Type u} {S : Type v}

/-- Unknown fixed wiring and the item bit. The reference input is false. -/
def reading (w : (J → Bool) × Bool) (slot : J × Bool) : Bool :=
  if slot.2 then w.1 slot.1 ^^ w.2 else w.1 slot.1

def masked (reference item : S → J → Bool) (s : S) (slot : J × Bool) : Bool :=
  if slot.2 then item s slot.1 else reference s slot.1

def clear (reference item : S → J → Bool) (s t : S) (j : J) : Prop :=
  reference s j = false ∧ reference t j = false ∧ item s j = false ∧ item t j = false

/-- Two competing explanations must leave a common instrument reliable on
both readings. The converse builds the two wirings, it does not assume that
disagreement at the level of a decoded bit can occur on raw observations. -/
theorem pairedIff (reference item : S → J → Bool)
    (channels : List J) (cover : ∀ j, j ∈ channels) :
    Determines reading (masked reference item) Prod.snd ↔
      ∀ s t, ∃ j, clear reference item s t j := by
  refine (determinesIff reading (masked reference item) Prod.snd).trans ⟨?_, ?_⟩
  · intro unique s t
    let ok (j : J) := reference s j = false ∧ reference t j = false ∧
      item s j = false ∧ item t j = false
    cases findOrRefute ok channels with
    | inl hit => exact ⟨hit.val, hit.property.2⟩
    | inr miss =>
      let w := fun j => reference s j || reference t j
      apply False.elim
      apply Bool.noConfusion (unique (fun _ => false, false) (w, true) s t ?_)
      rintro ⟨j, _ | _⟩ a b
      · change reference s j = false at a
        change reference t j = false at b
        change false = (reference s j || reference t j)
        rw [a, b]
        rfl
      · change false = ((reference s j || reference t j) ^^ true)
        cases h : reference s j with
        | true => rfl
        | false =>
          cases k : reference t j with
          | true => rfl
          | false => exact (miss.down j (cover j) ⟨h, k, a, b⟩).elim
  · intro survives x y s t same
    obtain ⟨j, a, b, c, d⟩ := survives s t
    have ref : x.1 j = y.1 j := same (j, false) a b
    have eq : (x.1 j ^^ x.2) = (y.1 j ^^ y.2) := same (j, true) c d
    rw [ref] at eq
    have cancel (e u v : Bool) (h : (e ^^ u) = (e ^^ v)) : u = v := by
      cases e <;> cases u <;> cases v <;> first | rfl | exact (Bool.noConfusion h)
    exact cancel _ _ _ eq

end TwoReadings
end Dao.Alignment.Theory.JointInquiry
