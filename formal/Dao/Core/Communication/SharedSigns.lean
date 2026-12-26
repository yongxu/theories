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

end Dao.Core.Communication.SharedSigns
