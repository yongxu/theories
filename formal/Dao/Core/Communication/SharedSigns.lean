import Dao.Core.Kernel.Expression

set_option autoImplicit false
set_option genInjectivity false

/-!
# How does a sign become shared, and what is lost when it does?

**Main theorem.** `shareableIffInUse`: talk over a finite group can make a sign everyone's for a meaning iff someone already uses that sign for it.

Each party has a sign for each meaning, and the meanings are the same for all. In one hearing, a
hearer may take over the speaker's sign for a meaning it already knows. That is all talk does here.
Where talk is said to reach everyone, the parties are given in one finite list.

* `shareableIffInUse`: talk can make a sign everyone's exactly when someone already uses it.
* `mergesIff`: taking over a sign merges two of the hearer's meanings exactly when the hearer
  already used that sign for the other one.
* `separableIff`: talk can part two meanings exactly when someone's sign for the one differs from
  someone's sign for the other. These may be two people, each with one sign for both meanings.
  Once all use one and the same sign for both, no amount of talk parts them. Coining a sign does
  (`coinedReturns`), but coining is not talk.
* `talkCarriesTexts`: talk can bring any finite group to where each understands every text of every
  other, texts no one has heard included. `readableIff`: the one condition is that no two meanings
  with one sign differ in anything asked. This joins the signs here to the texts of `Expression`.
* `fixedStays`: a rule that respects a relation keeps every state related to itself so. Hence
  `evenSplitStays`: if the rule treats parties and signs alike, and the renaming of signs moves every
  sign, an even split never settles.

The last result needs a rule with one outcome, an even start, and no sign that the renaming leaves
alone. Without any one of these a split can settle, though no sign and no party is favoured: by
moving together to a third sign (`thirdSignSettles`), from an uneven start (`unevenStartSettles`),
or when the order of hearing is left open, whichever order comes (`talkIsEvenHanded`,
`eitherOrderSettles`).
Nothing here says that such a process prefers one kind of sign to another.

From the archived Becoming.SharedCodes (tag `archive/v1-final`), restated on `Reach` and
`Invariant`. `separableIff`, `talkCarriesTexts`, `readableIff`, `thirdSignSettles`,
`talkIsEvenHanded` and the symmetry of `majority` were not proved there.
-/

namespace Dao.Core.Communication.SharedSigns

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Expression

universe u v w x y

variable {I : Type u} {M : Type v} {F : Type w} [DecidableEq I] [DecidableEq M]

/-! ## Hearing -/

/-- One party hears another use a sign for one meaning. -/
structure Hearing (I : Type u) (M : Type v) where
  hearer : I
  speaker : I
  meaning : M

/-- What the parties' signs are after a hearing. `adopt` says whether this hearer takes this sign. -/
def hear (adopt : I → I → M → Bool) (e : Hearing I M) (sign : I → M → F) : I → M → F :=
  fun i m =>
    if i = e.hearer ∧ m = e.meaning ∧ adopt e.hearer e.speaker e.meaning = true then
      sign e.speaker m
    else sign i m

/-- Everyone who hears a sign takes it over. -/
def always (_ _ : I) (_ : M) : Bool := true

/-- Talk: any party may hear any other about any meaning, in any order. -/
def talk (adopt : I → I → M → Bool) : Process (I → M → F) (Hearing I M) :=
  ⟨fun sign e next => ∀ i m, next i m = hear adopt e sign i m⟩

variable {adopt : I → I → M → Bool} {e : Hearing I M} {sign : I → M → F}

/-- A hearer who takes a sign over has the speaker's sign for that meaning. -/
theorem hearTaken (h : adopt e.hearer e.speaker e.meaning = true) :
    hear adopt e sign e.hearer e.meaning = sign e.speaker e.meaning :=
  if_pos ⟨rfl, rfl, h⟩

/-- A hearing leaves every other meaning alone. -/
theorem hearOtherMeaning {i : I} {m : M} (h : m ≠ e.meaning) :
    hear adopt e sign i m = sign i m :=
  if_neg fun k => h k.2.1

/-- After a hearing, every sign is one that some party already had for that meaning. -/
theorem hearHeld (adopt : I → I → M → Bool) (e : Hearing I M) (sign : I → M → F) (i : I) (m : M) :
    ∃ j, hear adopt e sign i m = sign j m :=
  if h : i = e.hearer ∧ m = e.meaning ∧ adopt e.hearer e.speaker e.meaning = true then
    ⟨e.speaker, if_pos h⟩
  else ⟨i, if_neg h⟩

/-! ## Talk spreads only what is in use -/

/-- **Talk keeps any property that all signs in use have.** -/
theorem inUseStays (P : M → F → Prop) :
    Invariant (talk (F := F) adopt) (fun sign => ∀ i m, P m (sign i m)) := by
  intro sign e next step h i m
  obtain ⟨j, held⟩ := hearHeld adopt e sign i m
  exact (step i m).trans held ▸ h j m

/-- **Talk brings no new sign.** After any amount of it, each sign was used by someone for that
meaning at the start. -/
theorem onlyFromUse {start later : I → M → F} (h : Reach (talk adopt) start later) (i : I) (m : M) :
    ∃ j, later i m = start j m :=
  (inUseStays (adopt := adopt) (fun m x => ∃ j, x = start j m)).reach h (fun j _ => ⟨j, rfl⟩) i m

/-- **A list of parties can take over `o`'s sign for one meaning**, one after another, and no other
meaning is touched. -/
theorem broadcast (o : I) (m : M) : ∀ (all : List I) (start : I → M → F), ∃ later,
    Reach (talk always) start later ∧ (∀ i, i ∈ all → later i m = start o m) ∧
      (∀ i, start i m = start o m → later i m = start o m) ∧
      ∀ i n, n ≠ m → later i n = start i n
  | [], start => ⟨start, .refl _ _, (fun _ h => nomatch h), (fun _ h => h), fun _ _ _ => rfl⟩
  | k :: all, start => by
    let next := hear (adopt := always) ⟨k, o, m⟩ start
    have keeps : ∀ i, start i m = start o m → next i m = start o m := fun i h =>
      if c : i = k ∧ m = m ∧ always k o m = true then if_pos c else (if_neg c).trans h
    have got : next k m = start o m := hearTaken (e := ⟨k, o, m⟩) (adopt := always) rfl
    have same : next o m = start o m := keeps o rfl
    obtain ⟨later, path, reached, kept, other⟩ := broadcast o m all next
    refine ⟨later, (Reach.ofStep (a := ⟨k, o, m⟩) fun _ _ => rfl).trans path, fun i h => ?_, fun i h => ?_, fun i n h => ?_⟩
    · cases h with
      | head => exact (kept k (got.trans same.symm)).trans same
      | tail _ h => exact (reached i h).trans same
    · exact (kept i ((keeps i h).trans same.symm)).trans same
    · exact (other i n h).trans (hearOtherMeaning (e := ⟨k, o, m⟩) h)

/-- **Talk can make a sign everyone's exactly when someone already uses it.** -/
theorem shareableIffInUse {all : List I} (everyone : ∀ i, i ∈ all) (someone : I)
    (start : I → M → F) (m : M) (x : F) :
    (∃ later, Reach (talk always) start later ∧ ∀ i, later i m = x) ↔ ∃ o, start o m = x := by
  constructor
  · rintro ⟨later, path, shared⟩
    obtain ⟨j, held⟩ := onlyFromUse path someone m
    exact ⟨j, held.symm.trans (shared someone)⟩
  · rintro ⟨o, rfl⟩
    obtain ⟨later, path, reached, _⟩ := broadcast o m all start
    exact ⟨later, path, fun i => reached i (everyone i)⟩

/-! ## What adoption merges -/

/-- **Taking over a sign merges two meanings exactly when the hearer used it for the other.** -/
theorem mergesIff {n : M} (h : n ≠ e.meaning)
    (takes : adopt e.hearer e.speaker e.meaning = true) :
    hear adopt e sign e.hearer n = hear adopt e sign e.hearer e.meaning ↔
      sign e.hearer n = sign e.speaker e.meaning := by
  rw [hearOtherMeaning h, hearTaken takes]

/-- **Talk can part two meanings exactly when someone's sign for the one differs from someone's sign
for the other.** The two may be different people, and each may use one sign for both. -/
theorem separableIff {all : List I} (everyone : ∀ i, i ∈ all) (someone : I) {m n : M} (h : m ≠ n)
    (start : I → M → F) :
    (∃ later, Reach (talk always) start later ∧ ∀ i, later i m ≠ later i n) ↔
      ∃ j k, start j m ≠ start k n := by
  constructor
  · rintro ⟨later, path, apart⟩
    obtain ⟨j, hj⟩ := onlyFromUse path someone m
    obtain ⟨k, hk⟩ := onlyFromUse path someone n
    exact ⟨j, k, fun same => apart someone (hj.trans (same.trans hk.symm))⟩
  · rintro ⟨j, k, apart⟩
    obtain ⟨mid, first, gotM, _, leftN⟩ := broadcast j m all start
    obtain ⟨later, second, gotN, _, leftM⟩ := broadcast k n all mid
    refine ⟨later, first.trans second, fun i same => apart ?_⟩
    have a : later i m = start j m := (leftM i m h).trans (gotM i (everyone i))
    have b : later i n = start k n := (gotN i (everyone i)).trans (leftN k n h.symm)
    exact a.symm.trans (same.trans b)

/-- One party makes up a sign for one meaning. This is not a step of talk. -/
def coin (who : I) (m : M) (x : F) (sign : I → M → F) : I → M → F :=
  fun i n => if i = who ∧ n = m then x else sign i n

/-- **A coined sign brings a lost distinction back.** Where all had one sign for both meanings, one
new sign is enough, once the others hear it. -/
theorem coinedReturns {all : List I} (everyone : ∀ i, i ∈ all) (who : I) {m n : M} (h : m ≠ n)
    {start : I → M → F} {one x : F} (merged : ∀ i, start i n = one) (fresh : x ≠ one) :
    ∃ later, Reach (talk always) (coin who m x start) later ∧ ∀ i, later i m ≠ later i n := by
  refine (separableIff everyone who h (coin who m x start)).mpr ⟨who, who, ?_⟩
  have a : coin who m x start who m = x := if_pos ⟨rfl, rfl⟩
  have b : coin who m x start who n = one :=
    (if_neg fun k => h k.2.symm).trans (merged who)
  exact fun same => fresh (a.symm.trans (same.trans b))

/-! ## Shared signs carry whole texts -/

/-- Everyone can come to speak as `o` speaks, on a list of meanings. -/
private theorem takeUpAll {all : List I} (everyone : ∀ i, i ∈ all) (o : I) :
    ∀ (some_ : List M) (start : I → M → F), ∃ later, Reach (talk always) start later ∧
      ∀ i m, (m ∈ some_ ∨ ∀ j, start j m = start o m) → later i m = start o m
  | [], start => ⟨start, .refl _ _, fun i _ h => h.elim (fun h => nomatch h) fun h => h i⟩
  | n :: some_, start => by
    obtain ⟨mid, first, got, _, other⟩ := broadcast o n all start
    obtain ⟨later, second, reached⟩ := takeUpAll everyone o some_ mid
    have fixed (m : M) : mid o m = start o m :=
      if h : m = n then h ▸ got o (everyone o) else other o m h
    refine ⟨later, first.trans second, fun i m h => (reached i m ?_).trans (fixed m)⟩
    if c : m = n then
      exact .inr fun j => c ▸ (got j (everyone j)).trans (got o (everyone o)).symm
    else
      cases h with
      | inl h =>
        cases h with
        | head => exact absurd rfl c
        | tail _ h => exact .inl h
      | inr h => exact .inr fun j => (other j m c).trans ((h j).trans (fixed m).symm)

variable {S : Type x} {C : Type y}

/-- A hearer who takes each of its own signs for what it means by it: nothing asked later tells the
sign's effect on this hearer from the meaning's own effect. -/
def Takes (act : S → M → S) (ask : C → S → Prop) (own : M → F) (read : S → F → S) : Prop :=
  ∀ m s, Same act ask (act s m) (read s (own m))

omit [DecidableEq M] in
/-- **With shared signs, every text is understood.** If a hearer takes its own signs for what it
means by them, and the speaker uses the same signs, the hearer ends where the speaker meant, for
every text and from every situation. -/
theorem sharedSignsCarryTexts {act : S → M → S} {ask : C → S → Prop} {own spoken : M → F}
    {read : S → F → S} (takes : Takes act ask own read) (shared : ∀ m, spoken m = own m)
    (text : List M) (s : S) : Same act ask (said act s text) (said read s (text.map spoken)) := by
  have heard : ∀ (text : List M) (s : S),
      said read s (text.map spoken) = said (fun s m => read s (spoken m)) s text := by
    intro text
    induction text with
    | nil => exact fun _ => rfl
    | cons m text ih => exact fun s => ih (read s (spoken m))
  rw [heard]
  exact agreeOnText text (fun m _ s => (shared m).symm ▸ takes m s) s

/-- Look a sign up among the meanings one uses it for, and do the first that fits. -/
private def lookUp [DecidableEq F] (act : S → M → S) (own : M → F) : List M → S → F → S
  | [], s, _ => s
  | m :: rest, s, f => if own m = f then act s m else lookUp act own rest s f

omit [DecidableEq M] in
private theorem lookUpFinds [DecidableEq F] (act : S → M → S) (own : M → F) (s : S) (m : M) :
    ∀ (every : List M), m ∈ every → ∃ n, own n = own m ∧ lookUp act own every s (own m) = act s n
  | k :: rest, h =>
    if c : own k = own m then ⟨k, c, if_pos c⟩
    else by
      cases h with
      | head => exact absurd rfl c
      | tail _ h =>
        obtain ⟨n, same, found⟩ := lookUpFinds act own s m rest h
        exact ⟨n, same, (if_neg c).trans found⟩

omit [DecidableEq M] in
/-- **One's own signs can be read rightly exactly when no two meanings with one sign differ in
anything asked.** Two meanings that differ here and share a sign mislead every hearer. -/
theorem readableIff [DecidableEq F] {every : List M} (listed : ∀ m, m ∈ every)
    (act : S → M → S) (ask : C → S → Prop) (own : M → F) :
    (∃ read, Takes act ask own read) ↔
      ∀ m n, own m = own n → ∀ s, Same act ask (act s m) (act s n) := by
  constructor
  · rintro ⟨read, takes⟩ m n same s
    refine sameTrans (takes m s) fun c => ?_
    rw [same]
    exact (takes n s c).symm
  · intro harmless
    refine ⟨lookUp act own every, fun m s => ?_⟩
    obtain ⟨n, same, found⟩ := lookUpFinds act own s m every (listed m)
    rw [found]
    exact harmless m n same.symm s

/-- **Talk can bring a group to where each understands every text of every other.** Take any party
`o`. Some run of hearings leads to where all use `o`'s signs. Then every hearer who takes its own
signs for what it means by them follows every text of every speaker, texts no one has heard included.
`readableIff` says when there are such hearers. The parties and the meanings are finitely many. -/
theorem talkCarriesTexts {all : List I} (everyone : ∀ i, i ∈ all) {every : List M}
    (listed : ∀ m, m ∈ every) (o : I) (start : I → M → F) :
    ∃ later, Reach (talk always) start later ∧ (∀ i m, later i m = start o m) ∧
      ∀ (act : S → M → S) (ask : C → S → Prop) (hearer speaker : I) (read : S → F → S),
        Takes act ask (later hearer) read → ∀ (text : List M) (s : S),
          Same act ask (said act s text) (said read s (text.map (later speaker))) := by
  obtain ⟨later, path, alike⟩ := takeUpAll everyone o every start
  have one : ∀ i m, later i m = start o m := fun i m => alike i m (.inl (listed m))
  exact ⟨later, path, one, fun _ _ hearer speaker _ takes text s =>
    sharedSignsCarryTexts takes (fun m => (one speaker m).trans (one hearer m).symm) text s⟩

/-! ## An even split under an even-handed rule -/

/-- **What a rule respects, it cannot break.** If a deterministic rule keeps a relation, a state
related to itself leads only to states related to themselves. -/
theorem fixedStays {S : Type u} {rule : S → S} {R : S → S → Prop}
    (respects : ∀ s t, R s t → R (rule s) (rule t)) {s t : S} (fixed : R s s)
    (path : Reach (detProcess rule) s t) : R t t :=
  Invariant.reach (P := detProcess rule) (I := fun s => R s s)
    (by rintro s _ _ rfl h; exact respects s s h) path fixed

omit [DecidableEq I] [DecidableEq M] in
/-- **An even split stays split.** Swap the parties by `swap` and rename the signs by `rename`. If
the rule cannot notice this, the start looks the same after it, and the renaming moves every sign,
then a party and its counterpart never come to use the same sign. With only two signs, the exchange of
the two moves both. A third sign would give both sides a way out (`thirdSignSettles`). -/
theorem evenSplitStays {rule : (I → M → F) → I → M → F} (swap : I → I) (rename : M → F → F)
    (evenHanded : ∀ s t : I → M → F, (∀ i m, t i m = rename m (s (swap i) m)) →
      ∀ i m, rule t i m = rename m (rule s (swap i) m))
    {start later : I → M → F} (even : ∀ i m, start i m = rename m (start (swap i) m))
    {m : M} (moves : ∀ x, rename m x ≠ x) (path : Reach (detProcess rule) start later) (i : I) :
    later i m ≠ later (swap i) m := fun agree =>
  moves (later (swap i) m) ((fixedStays (R := fun s t => ∀ i m, t i m = rename m (s (swap i) m))
    evenHanded even path i m).symm.trans agree)

/-! ## The premises matter: a third sign, an uneven start, and any order at all -/

/-- Of three signs, the one that is neither of these two. A sign paired with itself stays. -/
def third : Option Bool → Option Bool → Option Bool
  | some true, some true => some true
  | some false, some false => some false
  | some true, some false => none
  | some false, some true => none
  | some a, none => some (!a)
  | none, some a => some (!a)
  | none, none => none

private theorem thirdOnly : ∀ {x y z : Option Bool}, x ≠ y → z ≠ x → z ≠ y → z = third x y := by
  intro x y z h k l
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rcases z with _ | _ | _ <;>
    first | rfl | exact absurd rfl h | exact absurd rfl k | exact absurd rfl l

private theorem thirdApart : ∀ {x y : Option Bool}, x ≠ y → third x y ≠ x ∧ third x y ≠ y := by
  intro x y h
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
    first | exact absurd rfl h | exact ⟨(fun k => nomatch k), (fun k => nomatch k)⟩

private theorem sameOrNot : ∀ x y : Option Bool, x = y ∨ x ≠ y := by
  intro x y
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
    first | exact .inl rfl | exact .inr (fun h => nomatch h)

/-- **With a third sign an even split can settle.** Two parties who differ both move to the sign that
neither uses. The rule has one outcome, does not notice who is who, and does not notice any renaming
of the three signs, yet they agree after one step. -/
theorem thirdSignSettles :
    (∀ x y, third y x = third x y) ∧
    (∀ rename : Option Bool → Option Bool, (∀ x y, rename x = rename y → x = y) →
      ∀ x y, third (rename x) (rename y) = rename (third x y)) ∧
    third (some true) (some false) = none := by
  refine ⟨fun x y => ?_, fun rename one x y => ?_, rfl⟩
  · rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl
  · rcases sameOrNot x y with rfl | h
    · have still : ∀ z, third z z = z := by intro z; rcases z with _ | _ | _ <;> rfl
      rw [still, still]
    · obtain ⟨k, l⟩ := thirdApart h
      exact (thirdOnly (fun e => h (one _ _ e)) (fun e => k (one _ _ e)) fun e => l (one _ _ e)).symm


/-- Three parties, two signs, and each party goes with the majority. -/
def majority : Bool × Bool × Bool → Bool × Bool × Bool :=
  fun (a, b, c) => let most := (a && b) || (b && c) || (a && c); (most, most, most)

/-- **An uneven start settles under a rule that favours no sign and no party.** -/
theorem unevenStartSettles :
    (∀ a b c, majority (!a, !b, !c) =
      (!(majority (a, b, c)).1, !(majority (a, b, c)).2.1, !(majority (a, b, c)).2.2)) ∧
    (∀ a b c, majority (b, a, c) = majority (a, b, c) ∧ majority (a, c, b) = majority (a, b, c)) ∧
    majority (true, true, false) = (true, true, true) := by
  refine ⟨fun a b c => ?_, fun a b c => ?_, rfl⟩
  · cases a <;> cases b <;> cases c <;> rfl
  · cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩

/-- **Talk favours no party and no sign.** Swap the parties and rename the signs in any way, and
every hearing is still a hearing. -/
theorem talkIsEvenHanded (swap back : I → I) (there : ∀ i, back (swap i) = i)
    (andBack : ∀ i, swap (back i) = i) (rename : M → F → F) {start next : I → M → F}
    (step : (talk always).step start e next) :
    (talk always).step (fun i m => rename m (start (swap i) m))
      ⟨back e.hearer, back e.speaker, e.meaning⟩ (fun i m => rename m (next (swap i) m)) := by
  intro i m
  show rename m (next (swap i) m) = _
  rw [step (swap i) m]
  if h : swap i = e.hearer ∧ m = e.meaning ∧ always e.hearer e.speaker e.meaning = true then
    have k : i = back e.hearer := (there i).symm.trans (congrArg back h.1)
    refine (congrArg (rename m) (if_pos h)).trans (Eq.trans ?_ (if_pos ⟨k, h.2.1, rfl⟩).symm)
    show _ = rename m (start (swap (back e.speaker)) m)
    rw [andBack]
  else
    have k : ¬ (i = back e.hearer ∧ m = e.meaning ∧ always (back e.hearer) (back e.speaker)
        e.meaning = true) := fun k => h ⟨(congrArg swap k.1).trans (andBack _), k.2.1, rfl⟩
    exact (congrArg (rename m) (if_neg h)).trans (if_neg k).symm

/-- **Two parties settle whichever hears first.** Talk favours no one (`talkIsEvenHanded`) and does
not say who hears first, yet one hearing between two different parties ends their disagreement, on
one sign or the other. So `evenSplitStays` rests on the rule having one outcome. With more parties,
`shareableIffInUse` gives from every start some order of hearing after which all agree. -/
theorem eitherOrderSettles (start : Bool → Unit → F) (e : Hearing Bool Unit)
    (two : e.hearer ≠ e.speaker) {later : Bool → Unit → F} (step : (talk always).step start e later) :
    later true () = later false () ∧ later true () = start e.speaker () := by
  obtain ⟨hearer, speaker, ⟨⟩⟩ := e
  have one := step true ()
  have other := step false ()
  cases hearer <;> cases speaker
  · exact absurd rfl two
  · exact ⟨one.trans other.symm, one⟩
  · exact ⟨one.trans other.symm, one⟩
  · exact absurd rfl two

/-! ## Counterexamples ported from Becoming.SharedCodes (tag `archive/v1-final`) -/

/-! Three formations coupled on a path `a - c - b` and indexed `a < b < c`, each following the
least-indexed of itself and the formations it couples with. -/
namespace Path

/-- Iterated application of a pointer map. -/
def orbit {α : Type u} (p : α → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => orbit p (p x) n

private theorem orbitShift {α : Type u} (p : α → α) (x : α) :
    ∀ n, orbit p x (n + 1) = p (orbit p x n)
  | 0 => rfl
  | n + 1 => orbitShift p (p x) n

/-- Every formation takes at once the sign map of the formation `p` points it to. -/
def follow {I : Type u} {M : Type v} {F : Type w} (p : I → I) (X : I → M → F) : I → M → F :=
  fun i => X (p i)

/-- Canonical run of a deterministic rule starting at `s₀`. -/
def detRun {S : Type u} (rule : S → S) (s₀ : S) : Run (detProcess rule) where
  state := orbit rule s₀
  act := fun _ => ()
  step := orbitShift rule s₀

/-- Following, each formation holds the start's code of where its pointer leads. -/
theorem followState {I : Type u} {M : Type v} {F : Type w} (p : I → I) (X : I → M → F) :
    ∀ n i, (detRun (follow p) X).state n i = X (orbit p i n)
  | 0, _ => rfl
  | n + 1, i => (followState p (follow p X) n i).trans (congrArg X (orbitShift p i n).symm)

inductive Node where
  | a
  | b
  | c

def rank : Node → Nat
  | .a => 0
  | .b => 1
  | .c => 2

def couples : Node → Node → Prop
  | .a, .a => False
  | .a, .b => False
  | .a, .c => True
  | .b, .a => False
  | .b, .b => False
  | .b, .c => True
  | .c, .a => True
  | .c, .b => True
  | .c, .c => False

/-- Every two formations are joined through couplings. -/
theorem joined : ∀ i j, i = j ∨ couples i j ∨ (couples i .c ∧ couples .c j)
  | .a, .a => .inl rfl
  | .a, .b => .inr (.inr ⟨trivial, trivial⟩)
  | .a, .c => .inr (.inl trivial)
  | .b, .a => .inr (.inr ⟨trivial, trivial⟩)
  | .b, .b => .inl rfl
  | .b, .c => .inr (.inl trivial)
  | .c, .a => .inr (.inl trivial)
  | .c, .b => .inr (.inl trivial)
  | .c, .c => .inl rfl

def least : Node → Node
  | .a => .a
  | .b => .b
  | .c => .a

/-- `least` points each formation to itself or a formation it couples with. -/
theorem leastCoupled : ∀ i, least i = i ∨ couples i (least i)
  | .a => .inl rfl
  | .b => .inl rfl
  | .c => .inr trivial

/-- `least` selects the least-indexed among itself and its couplings. -/
theorem leastLeast : ∀ i j, (j = i ∨ couples i j) → rank (least i) ≤ rank j
  | .a, _, _ => Nat.zero_le _
  | .c, _, _ => Nat.zero_le _
  | .b, .b, _ => Nat.le.refl
  | .b, .c, _ => Nat.le.step Nat.le.refl
  | .b, .a, .inl h => Node.noConfusion h
  | .b, .a, .inr h => False.elim h

theorem staysA : ∀ n, orbit least .a n = .a
  | 0 => rfl
  | n + 1 => staysA n

theorem staysB : ∀ n, orbit least .b n = .b
  | 0 => rfl
  | n + 1 => staysB n

/-- **Joined and following, they never agree.** Every two formations are joined through
couplings, and `least` points each to the least-indexed of itself and its couplings; yet from the
start naming each formation by itself, `a` and `b` hold different forms at every step. -/
theorem neverAgree :
    (∀ i j, i = j ∨ couples i j ∨ (couples i .c ∧ couples .c j)) ∧
    (∀ i, least i = i ∨ couples i (least i)) ∧
    (∀ i j, (j = i ∨ couples i j) → rank (least i) ≤ rank j) ∧
    ∀ n, (detRun (follow least) (fun i (_ : Unit) => i)).state n .a () ≠
      (detRun (follow least) (fun i (_ : Unit) => i)).state n .b () :=
  ⟨joined, leastCoupled, leastLeast, fun n same => Node.noConfusion ((staysA n).symm.trans
    ((congrFun (followState least _ n .a) ()).symm.trans
      (same.trans ((congrFun (followState least _ n .b) ()).trans (staysB n)))))⟩

end Path

/-! A form whose earlier sense is `0` and a reading `1` taken up: records name one sense each. -/
namespace Gloss

/-- Unique element of a list, if it is a singleton. -/
def unique {M : Type u} : List M → Option M
  | [] => none
  | [e] => some e
  | _ :: _ :: _ => none

private theorem uniqueEqSomeIff {M : Type u} : ∀ {l : List M} {e : M}, unique l = some e ↔ l = [e]
  | [], _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [_], _ => ⟨fun h => congrArg (fun y => [y]) (Option.some.inj h),
      fun h => congrArg some (List.cons.inj h).1⟩
  | _ :: _ :: _, _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

/-- Whether sense `m` stands consistent with every record bearing on the form. -/
def stands {R : Type u} {M : Type v} (bears : R → Bool) (offers : R → M → Bool) :
    List R → M → Bool
  | [], _ => true
  | r :: rs, m => (!bears r || offers r m) && stands bears offers rs m

private theorem standsTrueIff {R : Type u} {M : Type v}
    {bears : R → Bool} {offers : R → M → Bool} :
    ∀ {rs : List R} {m : M}, stands bears offers rs m = true ↔
      ∀ r, r ∈ rs → bears r = true → offers r m = true
  | [], _ => ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | r :: rs, m => by
    unfold stands
    constructor
    · intro h r' hr' hb
      cases h1 : (!bears r || offers r m) with
      | false => rw [h1] at h; exact Bool.noConfusion h
      | true =>
        rw [h1] at h
        cases hr' with
        | head =>
          rw [hb] at h1
          exact h1
        | tail _ hmem => exact standsTrueIff.mp h r' hmem hb
    · intro hall
      have hhead : (!bears r || offers r m) = true := by
        cases hb : bears r with
        | false => rfl
        | true =>
          show (!true || offers r m) = true
          rw [hall r (.head rs) hb]
          rfl
      rw [hhead]
      exact standsTrueIff.mpr fun r' hr' hb => hall r' (.tail r hr') hb

/-- Candidates surviving all records in `rs`. -/
def candidates {R : Type u} {M : Type v} (bears : R → Bool) (offers : R → M → Bool)
    (rep : List M) (rs : List R) : List M :=
  List.filter (stands bears offers rs) rep

private theorem memFilterIff {α : Type u} {p : α → Bool} {a : α} :
    ∀ {l : List α}, a ∈ List.filter p l ↔ a ∈ l ∧ p a = true
  | [] => ⟨(fun h => nomatch h), (fun ⟨h, _⟩ => nomatch h)⟩
  | x :: xs => by
    unfold List.filter
    cases hp : p x with
    | false =>
      exact memFilterIff.trans
        ⟨fun ⟨hm, hpa⟩ => ⟨.tail x hm, hpa⟩,
         fun ⟨hm, hpa⟩ => match hm with
           | .head _ => absurd (hpa.symm.trans hp) Bool.noConfusion
           | .tail _ hm' => ⟨hm', hpa⟩⟩
    | true =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head xs, hp⟩
        | tail _ hm =>
          obtain ⟨hm', hpa⟩ := memFilterIff.mp hm
          exact ⟨.tail x hm', hpa⟩
      · intro ⟨hm, hpa⟩
        cases hm with
        | head => exact .head _
        | tail _ hm' => exact .tail x (memFilterIff.mpr ⟨hm', hpa⟩)

private theorem memCandidates {R : Type u} {M : Type v}
    {bears : R → Bool} {offers : R → M → Bool} {rep : List M} {rs : List R} {m : M} :
    m ∈ candidates bears offers rep rs ↔
      m ∈ rep ∧ ∀ r, r ∈ rs → bears r = true → offers r m = true :=
  memFilterIff.trans (and_congr_right fun _ => standsTrueIff)

/-- What the records resolve the form to: their unique candidate, if there is one. -/
def resolve {R : Type u} {M : Type v} (bears : R → Bool) (offers : R → M → Bool)
    (rep : List M) (rs : List R) : Option M :=
  unique (candidates bears offers rep rs)

/-- One generation reading the previous generation's records: it resolves the form from them and
writes a record of what it resolved; otherwise the records pass on as they were. -/
def nextCohort {R : Type u} {M : Type v} (bears : R → Bool) (offers : R → M → Bool)
    (rep : List M) (writes : M → R) (rs : List R) : List R :=
  match resolve bears offers rep rs with
  | some e => [writes e]
  | none => rs

/-- The record `writes e` bears on the form and offers `e` and nothing else. -/
def WritesExactly {R : Type u} {M : Type v} (bears : R → Bool) (offers : R → M → Bool)
    (writes : M → R) : Prop :=
  ∀ e, bears (writes e) = true ∧ offers (writes e) e = true ∧ ∀ n, n ≠ e → offers (writes e) n = false

/-- Local distinctness predicate avoiding an import of `Arithmetic`. -/
def DistinctList {α : Type u} : List α → Prop
  | [] => True
  | a :: l => (∀ x, x ∈ l → a ≠ x) ∧ DistinctList l

private theorem memSingletonIff {α : Type u} {a b : α} : a ∈ [b] ↔ a = b :=
  ⟨(fun h => match h with | .head _ => rfl | .tail _ h' => nomatch h'),
   fun h => h ▸ List.Mem.head []⟩

private theorem filterEqNil {M : Type u} (p : M → Bool) :
    ∀ {l : List M}, (∀ m, m ∈ l → p m = false) → List.filter p l = []
  | [], _ => rfl
  | y :: ys, hall => by
    unfold List.filter
    rw [hall y (.head ys)]
    exact filterEqNil p fun z hz => hall z (.tail y hz)

private theorem filterEqSingleton {M : Type u} (p : M → Bool) {e : M} :
    ∀ {l : List M}, DistinctList l → e ∈ l → p e = true →
      (∀ m, m ∈ l → m ≠ e → p m = false) → List.filter p l = [e]
  | [], _, hmem, _, _ => nomatch hmem
  | x :: xs, ⟨hhead, hrest⟩, hmem, hpe, hothers => by
    unfold List.filter
    cases hmem with
    | head =>
      rw [hpe]
      have hnil : List.filter p xs = [] :=
        filterEqNil p fun z hz => hothers z (.tail _ hz) (fun heq => hhead z hz heq.symm)
      rw [hnil]
    | tail _ hmem' =>
      have hpx : p x = false := hothers x (.head xs) (hhead e hmem')
      rw [hpx]
      exact filterEqSingleton p hrest hmem' hpe (fun m hm => hothers m (.tail x hm))

private theorem resolveMem {R : Type u} {M : Type v}
    {bears : R → Bool} {offers : R → M → Bool} {rep : List M} {rs : List R} {e : M}
    (h : resolve bears offers rep rs = some e) : e ∈ rep :=
  (memCandidates.mp ((uniqueEqSomeIff.mp h) ▸ List.Mem.head [])).1

private theorem resolveWritten {R : Type u} {M : Type v}
    {bears : R → Bool} {offers : R → M → Bool} {rep : List M} {writes : M → R}
    (exact : WritesExactly bears offers writes) (distinct : DistinctList rep)
    {e : M} (mem : e ∈ rep) : resolve bears offers rep [writes e] = some e := by
  unfold resolve candidates
  apply uniqueEqSomeIff.mpr
  refine filterEqSingleton (stands bears offers [writes e]) distinct mem ?_ ?_
  · show (!bears (writes e) || offers (writes e) e) && true = true
    rw [(exact e).1, (exact e).2.1]
    rfl
  · intro m _ hne
    show ((!bears (writes e) || offers (writes e) m) && true) = false
    rw [(exact e).1, (exact e).2.2 m hne]
    rfl

private theorem nextCohortOfResolved {R : Type u} {M : Type v}
    {bears : R → Bool} {offers : R → M → Bool} {rep : List M} {writes : M → R}
    {rs : List R} {e : M} (h : resolve bears offers rep rs = some e) :
    nextCohort bears offers rep writes rs = [writes e] := by
  unfold nextCohort
  rw [h]

private theorem writtenRests {R : Type u} {M : Type v}
    {bears : R → Bool} {offers : R → M → Bool} {rep : List M} {writes : M → R}
    (exact : WritesExactly bears offers writes) (distinct : DistinctList rep)
    {rs : List R} {e : M} (h : resolve bears offers rep rs = some e) :
    ∀ n, (Path.detRun (nextCohort bears offers rep writes) rs).state (n + 1) = [writes e]
  | 0 => nextCohortOfResolved h
  | n + 1 => by
    change Path.orbit (nextCohort bears offers rep writes) rs (n + 2) = [writes e]
    rw [Path.orbitShift]
    have hprev : Path.orbit (nextCohort bears offers rep writes) rs (n + 1) = [writes e] :=
      writtenRests exact distinct h n
    rw [hprev]
    exact nextCohortOfResolved (resolveWritten exact distinct (resolveMem h))

private theorem omittedRest {R : Type u} {M : Type v}
    {bears : R → Bool} {offers : R → M → Bool} {rep : List M} {writes : M → R}
    (exact : WritesExactly bears offers writes) (distinct : DistinctList rep)
    {rs : List R} {t e : M} (ne : t ≠ e) (h : resolve bears offers rep rs = some e) (n : Nat) :
    t ∉ candidates bears offers rep ((Path.detRun (nextCohort bears offers rep writes) rs).state (n + 1)) ∧
      e ∈ candidates bears offers rep ((Path.detRun (nextCohort bears offers rep writes) rs).state (n + 1)) :=
  have rest := writtenRests (writes := writes) exact distinct h n
  ⟨fun mem =>
    have offered := (memCandidates.mp (rest ▸ mem)).2 (writes e) (.head []) (exact e).1
    Bool.noConfusion (((exact e).2.2 t ne).symm.trans offered),
   rest ▸ memCandidates.mpr ⟨resolveMem h, fun _ inr _ => (memSingletonIff.mp inr) ▸ (exact e).2.1⟩⟩

/-- Records only added to: each step appends the records it adds. -/
def adding {R : Type u} : Process (List R) (List R) := ⟨fun rs more rs' => rs' = rs ++ more⟩

/-- The record `r` bears on the form and offers the sense `r` alone. -/
def offersOne (r m : Nat) : Bool := Nat.beq m r

def rep : List Nat := [0, 1]

private theorem beqSelfNat : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqSelfNat n

theorem exact : WritesExactly (fun _ : Nat => true) offersOne id :=
  fun e => ⟨rfl, beqSelfNat e, fun n ne => show Nat.beq n e = false from
    match h : Nat.beq n e with
    | false => rfl
    | true => absurd (Nat.eq_of_beq_eq_true h) ne⟩

theorem zeroNeOne : (0 : Nat) ≠ 1 := fun h => Bool.noConfusion (congrArg (fun n => Nat.beq n 0) h)

theorem distinct : DistinctList rep :=
  ⟨fun _ mem => by rw [memSingletonIff.mp mem]; exact zeroNeOne,
   (fun _ mem => nomatch mem), trivial⟩

/-- Records of the earlier sense resolve the form to it, and written back it rests. -/
theorem earlierRests (n : Nat) :
    (Path.detRun (nextCohort (fun _ => true) offersOne rep id) [0]).state (n + 1) = [0] :=
  writtenRests exact distinct (rs := [0]) rfl n

/-- **A reading taken up in place of the earlier records locks**: from the record of `1` alone,
every later generation's records are `[1]`, and the earlier sense `0` is never a candidate again. -/
theorem takenUpLocks (n : Nat) :
    (Path.detRun (nextCohort (fun _ => true) offersOne rep id) [1]).state (n + 1) = [1] ∧
      0 ∉ candidates (fun _ => true) offersOne rep
        ((Path.detRun (nextCohort (fun _ => true) offersOne rep id) [1]).state (n + 1)) :=
  ⟨writtenRests exact distinct (rs := [1]) rfl n,
   (omittedRest exact distinct (rs := [1]) zeroNeOne rfl n).1⟩

/-- The record of the reading `1` added to the record of `0`, and nothing added after. -/
def uptake : Run (adding (R := Nat)) where
  state := fun n => match n with
    | 0 => [0]
    | _ + 1 => [0, 1]
  act := fun n => match n with
    | 0 => [1]
    | _ + 1 => []
  step := fun n => match n with
    | 0 => rfl
    | _ + 1 => rfl

/-- **Kept, the earlier records bar it**: where the record of `0` is kept and the record of `1` is
added, the resolution to `0` is lost from then on and never replaced by `1`. -/
theorem uptakeLoses :
    resolve (fun _ => true) offersOne rep (uptake.state 0) = some 0 ∧
      ∀ n, resolve (fun _ => true) offersOne rep (uptake.state (n + 1)) = none :=
  ⟨rfl, fun _ => rfl⟩

end Gloss

end Dao.Core.Communication.SharedSigns
