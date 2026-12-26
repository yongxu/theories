import Mathlib.Data.Fintype.Prod

/-!
# A summary today, a question tomorrow, and one chance to look again

**Main theorem.** `capacityIffCover`: a summary space `M` supports answering every question with one permitted probe iff `X` is covered by `M`-indexed groups each admitting a common probe plan.

Every source in `X` may face every question in `Q`. The encoder sees the source
before the question is chosen. The reader first sees the summary and `view q`,
selects one permitted probe, then has the summary, full question and one reply.
The probe can be reconstructed from the summary and full question. There is
no other channel. With `view = id` the reader sees the question before choosing.
A constant view forces the choice before the question is revealed, even if
the reply can be kept in full. Success requires a legal probe and the exact
answer on every run.

The issue beyond a fixed extra signal (`FiniteResponse.onDemandIff`) is which
signal to obtain. A probe chosen for a pair of sources may fail on a third.
Consequently the storage criterion is a cover by groups admitting a common
plan. There need not be a coarsest workable partition. Without a second
reading the criterion reduces to counting distinct answer rows.

This is an existence result using classical choice. The family of questions,
access rights and reply maps are given. No computation cost or formation of
those maps is inferred.
-/

namespace Dao.Analysis.Decision.DelayedQuestion

/-- A probe may be unavailable or too expensive at some sources. Such a
probe cannot be tried there, even to learn from a refusal. A free constant
probe can be included to allow skipping the reading. -/
structure Access (X P R : Type*) where
  allowed : P → X → Prop
  read : P → X → R

variable {X P R Q A K M : Type*}
variable (d : Access X P R) (row : X → Q → A) (view : Q → K)

/-- Neither the choice nor the decoder receives the unobserved source. -/
def CanAnswer (encode : X → M) : Prop :=
  ∃ (pick : M → K → P) (decode : Q → M × R → A), ∀ x q,
    d.allowed (pick (encode x) (view q)) x ∧
    decode q (encode x, d.read (pick (encode x) (view q)) x) = row x q

/-- For each visible question cue, one probe must work throughout the group.
It must resolve every question still possible at that cue. -/
def Fits (s : Set X) : Prop :=
  ∀ k, ∃ p, ∀ q, view q = k →
    (∀ x ∈ s, d.allowed p x) ∧
    ∀ x ∈ s, ∀ y ∈ s, d.read p x = d.read p y → row x q = row y q

section Characterization

variable [Nonempty A]

/-- A test on the source table alone, with no unknown decoder.
Nonempty answers supply a default on unreachable transcripts. -/
theorem canAnswerIff (encode : X → M) :
    CanAnswer d row view encode ↔ ∀ m, Fits d row view {x | encode x = m} := by
  constructor
  · rintro ⟨pick, decode, ok⟩ m k
    refine ⟨pick m k, ?_⟩
    intro q hq
    have localOk (x : X) (hx : encode x = m) :
        d.allowed (pick m k) x ∧ decode q (m, d.read (pick m k) x) = row x q := by
      have h := ok x q
      rwa [hx, hq] at h
    refine ⟨fun x hx => (localOk x hx).1, ?_⟩
    intro x hx y hy same
    rw [← (localOk x hx).2, ← (localOk y hy).2, same]
  · intro fits
    let pick m k := Classical.choose (fits m k)
    have works m q := Classical.choose_spec (fits m (view q)) q rfl
    let record (q : Q) (x : X) := (encode x, d.read (pick (encode x) (view q)) x)
    have exactOn (q : Q) : Function.FactorsThrough (fun x => row x q) (record q) := by
      intro x y same
      have hm : encode x = encode y := congrArg Prod.fst same
      have hr : d.read (pick (encode x) (view q)) x =
          d.read (pick (encode y) (view q)) y := congrArg Prod.snd same
      rw [hm] at hr
      exact (works (encode y) q).2 x hm y rfl hr
    let fallback : M × R → A := fun _ => Classical.ofNonempty
    exact ⟨pick, fun q => Function.extend (record q) (fun x => row x q) fallback,
      fun x q => ⟨(works (encode x) q).1 x rfl, (exactOn q).extend_apply fallback x⟩⟩

/-- For `M = Fin n` this tests any proposed alphabet size. Overlapping groups
are allowed. Each source can be assigned to one of its covering groups before
the question is known, since shrinking a group preserves its plan. -/
theorem capacityIffCover (M : Type*) :
    (∃ encode : X → M, CanAnswer d row view encode) ↔
      ∃ groups : M → Set X, (∀ x, ∃ m, x ∈ groups m) ∧ ∀ m, Fits d row view (groups m) := by
  constructor
  · rintro ⟨encode, ok⟩
    exact ⟨fun m => {x | encode x = m}, fun x => ⟨encode x, rfl⟩,
      (canAnswerIff d row view encode).mp ok⟩
  · rintro ⟨groups, cover, fits⟩
    let encode x := Classical.choose (cover x)
    have inside {m : M} (x : X) (hx : encode x = m) : x ∈ groups m := by
      rw [← hx]
      exact Classical.choose_spec (cover x)
    refine ⟨encode, (canAnswerIff d row view encode).mpr ?_⟩
    intro m k
    obtain ⟨p, hp⟩ := fits m k
    refine ⟨p, fun q hq => ?_⟩
    obtain ⟨legal, resolves⟩ := hp q hq
    exact ⟨fun x hx => legal x (inside x hx),
      fun x hx y hy => resolves x (inside x hx) y (inside y hy)⟩

/-- A probe chosen from the summary alone must recover the *whole* answer
row, even though only one entry will actually be requested. -/
theorem preReadIff [Nonempty Q] (encode : X → M) :
    CanAnswer d row (fun _ => ()) encode ↔
      ∀ m, ∃ p, (∀ x, encode x = m → d.allowed p x) ∧
        ∀ x, encode x = m → ∀ y, encode y = m → d.read p x = d.read p y → row x = row y := by
  rw [canAnswerIff]
  constructor
  · intro h m
    obtain ⟨p, hp⟩ := h m ()
    exact ⟨p, (hp Classical.ofNonempty rfl).1,
      fun x hx y hy e => funext fun q => (hp q rfl).2 x hx y hy e⟩
  · intro h m _
    obtain ⟨p, legal, resolves⟩ := h m
    exact ⟨p, fun q _ => ⟨legal, fun x hx y hy e => congrFun (resolves x hx y hy e) q⟩⟩

/-- No further information can arrive. -/
def closed (X : Type*) : Access X Unit Unit := ⟨fun _ _ => True, fun _ _ => ()⟩

/-- With no rereading, equality of complete answer rows is the coarsest
workable identification. No finiteness assumption is needed here. -/
theorem noReadIff (encode : X → M) :
    CanAnswer (closed X) row id encode ↔ Function.FactorsThrough row encode := by
  rw [canAnswerIff]
  constructor
  · intro fits x y h
    funext q
    obtain ⟨_, hp⟩ := fits (encode y) q
    exact (hp q rfl).2 x h y rfl rfl
  · intro h _ _
    exact ⟨(), fun q _ => ⟨fun _ _ => trivial,
      fun _ hx _ hy _ => congrFun (h (Eq.trans hx (Eq.symm hy))) q⟩⟩

/-- Count only realized rows. Neither the source nor question type itself
has to be finite when there are finitely many distinct rows. -/
theorem noReadCapacity (M : Type*) [Fintype M] [Fintype (Set.range row)] :
    (∃ encode : X → M, CanAnswer (closed X) row id encode) ↔
      Fintype.card (Set.range row) ≤ Fintype.card M := by
  rw [← Function.Embedding.nonempty_iff_card_le]
  constructor
  · rintro ⟨encode, ok⟩
    have h := (noReadIff row encode).mp ok
    let rep (r : Set.range row) := Classical.choose r.property
    have seen (r : Set.range row) : row (rep r) = r.val := Classical.choose_spec r.property
    refine ⟨⟨fun r => encode (rep r), ?_⟩⟩
    intro r s e
    exact Subtype.ext ((seen r).symm.trans ((h e).trans (seen s)))
  · rintro ⟨code⟩
    let encode x := code ⟨row x, x, rfl⟩
    exact ⟨encode, (noReadIff row encode).mpr fun _ _ e => congrArg Subtype.val (code.injective e)⟩

end Characterization

namespace TwoBits

abbrev Source := Bool × Bool

/-- The question asks either for the first bit or for the second. -/
def bit (x : Source) (i : Bool) : Bool := if i then x.2 else x.1

/-- The same two lookups are available at the same unit cost in both timings. -/
def fields : Access Source Bool Bool := ⟨fun _ _ => True, fun i x => bit x i⟩

/-- Once the question is visible, ordinary indexing suffices with no
stored bit. If the lookup must be scheduled early, exactly one stored bit
is necessary and sufficient, even when the early reply can be kept. -/
theorem timing :
    CanAnswer fields bit id (fun _ => ()) ∧
    ¬ CanAnswer fields bit (fun _ => ()) (fun _ => ()) ∧
    CanAnswer fields bit (fun _ => ()) Prod.fst := by
  refine ⟨⟨fun _ i => i, fun _ r => r.2, fun _ _ => ⟨trivial, rfl⟩⟩, ?_,
    ⟨fun _ _ => true, fun i r => bit r i, fun _ _ => ⟨trivial, rfl⟩⟩⟩
  intro early
  obtain ⟨p, _, resolves⟩ := (preReadIff _ _ _).mp early ()
  cases p with
  | false =>
    exact Bool.false_ne_true (congrFun (resolves (false, false) rfl (false, true) rfl rfl) true)
  | true =>
    exact Bool.false_ne_true (congrFun (resolves (false, false) rfl (true, false) rfl rfl) false)

/-- Closing the very same source increases the minimum to four symbols. -/
theorem fourSymbols (M : Type*) [Fintype M] :
    (∃ encode : Source → M, CanAnswer (closed Source) bit id encode) ↔
      4 ≤ Fintype.card M := by
  have distinct : Function.Injective bit := fun _ _ h => Prod.ext (congrFun h false) (congrFun h true)
  let e := Equiv.ofInjective bit distinct
  letI : Fintype (Set.range bit) := Fintype.ofEquiv Source e
  rw [noReadCapacity, ← Fintype.card_congr e]
  rfl

/-- Even if the question is invisible when probing, any pair of sources
can be resolved completely by one of the two lookups. -/
theorem everyPairFits (answers : Source → Q → A) (cue : Q → K) (x y : Source) :
    Fits fields answers cue {x, y} := by
  have pair : ∃ p, fields.read p x = fields.read p y → x = y := by
    by_cases h : x.1 = y.1
    · exact ⟨true, fun e => Prod.ext h e⟩
    · exact ⟨false, fun e => (h e).elim⟩
  obtain ⟨p, hp⟩ := pair
  intro _
  refine ⟨p, fun q _ => ⟨fun _ _ => trivial, ?_⟩⟩
  intro a ha b hb same
  apply congrArg (fun z => answers z q)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact hp same
  · exact (hp same.symm).symm
  · rfl

def parity (x : Source) (_ : Unit) : Bool := x.1 ^^ x.2

/-- A single Boolean question already defeats a common lookup. The unseen
bit can change the answer while the returned bit stays fixed. -/
theorem parityBlocked : ¬ Fits fields parity id Set.univ := by
  intro fits
  obtain ⟨p, hp⟩ := fits ()
  have resolves := (hp () rfl).2
  cases p with
  | false => exact Bool.false_ne_true (resolves (false, false) trivial (false, true) trivial rfl)
  | true => exact Bool.false_ne_true (resolves (false, false) trivial (true, false) trivial rfl)

/-- Either stored bit works by reading the other. Any summary coarser
than both merges all four sources. Thus no workable summary is coarsest,
even though the minimum size is attained. -/
theorem noCoarsest :
    CanAnswer fields parity id Prod.fst ∧ CanAnswer fields parity id Prod.snd ∧
    ∀ encode : Source → M, Function.FactorsThrough encode Prod.fst →
      Function.FactorsThrough encode Prod.snd → ¬ CanAnswer fields parity id encode := by
  refine ⟨⟨fun _ _ => true, fun _ r => r.1 ^^ r.2, fun _ _ => ⟨trivial, rfl⟩⟩,
    ⟨fun _ _ => false, fun _ r => r.2 ^^ r.1, fun _ _ => ⟨trivial, rfl⟩⟩, ?_⟩
  intro encode left right ok
  have all : {x | encode x = encode (false, false)} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (left (a := x) (b := (x.1, false)) rfl).trans (right rfl)
  have h := (canAnswerIff _ _ _ _).mp ok (encode (false, false))
  rw [all] at h
  exact parityBlocked h

end TwoBits

end Dao.Analysis.Decision.DelayedQuestion
