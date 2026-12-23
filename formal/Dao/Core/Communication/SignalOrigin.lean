import Dao.Core.Meta

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# When a body's own difference can do the work of a signal (`Dao.Core.Communication.SignalOrigin`)

Strict `#[]` zero-axiom module. Two situations act on the same body: `s b a` and `t b a` are the
next body when it does `a`. `live` must hold at every step before the last and `goal` at the end.
No sender, reader, channel or score is named. With `goal := live` this reads "is still here after
`n` steps"; with `goal b := b = b₀` and `live := True` it reads "the starting body has been made
again", so no survival set has to be supplied.

**Proved**

1. `ownHistoryIff`, `bothIff`: a rule that may use the record of the body's own past states
   manages both situations for `n` steps exactly when one common course serves both, or a common
   course drives the two bodies apart while each can still finish. `remakeIff` is the case
   "makes itself again". `cueIff`: a lasting outside mark needs only that each be manageable alone.
2. `writtenThenLost`: the two bodies can come apart in time and meet again before the difference is
   needed; then a record of the past manages and no rule on the present body does. The separating
   states there are equally healthy, so nothing singles out harm.
3. `firstResponsePlace`: a changed rule that rescues the failing situation without touching any
   state the succeeding run enters must act differently at a state on the failing run which the
   succeeding run never enters, and from which the old way fails. `noFreeRescue` is the
   resulting wall: no such state, no such rescue. `blindThenReading`: a blind rule, one changed entry, and both situations are managed at
   every horizon. `blindThenReadingRemakes`: the same step told only as "does it come back".
4. `neverWritten`: a difference that never changes the body is never answered.

**Scope.** `ownHistoryIff` is close to a special case of the safety game in
`Dao.Analysis.Decision.BeliefSynthesis` (`winningBeliefIffSafePolicy`); the point here is the
elementary, choice-free form in which the thing observed is the body itself. `live` and `goal` are
arbitrary predicates: the proofs give no support to "harm was the first signal".

**Not proved:** how the body, its edge, its possible doings or the recurring situations came to be;
that a change of rule occurs, is inherited or spreads; anything about historical order; noise;
more than two situations; response delay.
-/

namespace Dao.Core.Communication.SignalOrigin

universe u v

variable {B : Type u} {A : Type v}

/-! ## 1. Coming apart in time -/

/-- Some course of `n` doings keeps `live` along the way and ends in `goal`. -/
def Save (live goal : B → Prop) (step : B → A → B) : Nat → B → Prop
  | 0, b => goal b
  | n + 1, b => live b ∧ ∃ a, Save live goal step n (step b a)

/-- The rule `rule` succeeds for `n` steps. It is given the list of bodies passed through since the
start, so it may use the body's own history and nothing else. -/
def Keeps (live goal : B → Prop) (step : B → A → B) : Nat → (List B → A) → B → Prop
  | 0, _, b => goal b
  | n + 1, rule, b =>
      live b ∧ Keeps live goal step n (fun h => rule (step b (rule []) :: h)) (step b (rule []))

/-- Either the two bodies stay together and the question is put again, or they have just come apart
and each can still finish in its own situation. -/
def Both (live goal : B → Prop) (s t : B → A → B) : Nat → B → Prop
  | 0, b => goal b
  | n + 1, b => live b ∧ ∃ a,
      (s b a = t b a ∧ Both live goal s t n (s b a)) ∨
      (s b a ≠ t b a ∧ Save live goal s n (s b a) ∧ Save live goal t n (t b a))

theorem keepsCongr {live goal : B → Prop} {step : B → A → B} :
    ∀ (n : Nat) {r r' : List B → A} {b : B}, (∀ h, r h = r' h) →
      Keeps live goal step n r b → Keeps live goal step n r' b
  | 0, _, _, _, _, hk => hk
  | n + 1, r, r', b, heq, hk => by
      refine ⟨hk.1, ?_⟩
      have h2 := hk.2
      rw [heq []] at h2
      exact keepsCongr n (fun h => heq _) h2

theorem saveOfKeeps {live goal : B → Prop} {step : B → A → B} :
    ∀ (n : Nat) {r : List B → A} {b : B}, Keeps live goal step n r b → Save live goal step n b
  | 0, _, _, hk => hk
  | n + 1, r, _, hk => ⟨hk.1, r [], saveOfKeeps n hk.2⟩

theorem keepsOfSave [Inhabited A] {live goal : B → Prop} {step : B → A → B} :
    ∀ (n : Nat) {b : B}, Save live goal step n b → ∃ r : List B → A, Keeps live goal step n r b
  | 0, _, hs => ⟨fun _ => default, hs⟩
  | n + 1, _, ⟨hl, a, hs⟩ =>
      match keepsOfSave n hs with
      | ⟨r, hr⟩ => ⟨fun h => match h with | [] => a | _ :: h' => r h', hl, hr⟩

/-- **A body's own history is enough exactly when `Both` holds.** Contract: deterministic steps,
the same starting body, the situation fixed during the run, decidable equality of bodies, and a
rule that may use the whole record of its own past states. -/
@[pillar P2 obstruction]
theorem ownHistoryIff [DecidableEq B] [Inhabited A] {live goal : B → Prop} {s t : B → A → B} :
    ∀ (n : Nat) (b : B),
      (∃ r : List B → A, Keeps live goal s n r b ∧ Keeps live goal t n r b) ↔
        Both live goal s t n b
  | 0, _ => ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨fun _ => default, h, h⟩⟩
  | n + 1, b => by
      constructor
      · intro ⟨r, hs, ht⟩
        refine ⟨hs.1, r [], ?_⟩
        cases decEq (s b (r [])) (t b (r [])) with
        | isTrue he =>
            refine Or.inl ⟨he, (ownHistoryIff n _).1 ⟨_, hs.2, ?_⟩⟩
            have h2 := ht.2
            rw [← he] at h2
            exact h2
        | isFalse hne => exact Or.inr ⟨hne, saveOfKeeps n hs.2, saveOfKeeps n ht.2⟩
      · intro ⟨hl, a, h⟩
        cases h with
        | inl h =>
            match (ownHistoryIff n _).2 h.2 with
            | ⟨r, hs, ht⟩ =>
                refine ⟨fun h => match h with | [] => a | _ :: h' => r h', ⟨hl, hs⟩, hl, ?_⟩
                show Keeps live goal t n r (t b a)
                rw [← h.1]
                exact ht
        | inr h =>
            match keepsOfSave n h.2.1, keepsOfSave n h.2.2 with
            | ⟨r₁, h₁⟩, ⟨r₂, h₂⟩ =>
                refine ⟨fun h => match h with
                  | [] => a
                  | c :: h' => if c = s b a then r₁ h' else r₂ h', ⟨hl, ?_⟩, hl, ?_⟩
                · exact keepsCongr n (fun _ => (if_pos rfl).symm) h₁
                · exact keepsCongr n (fun _ => (if_neg (fun e => h.1 e.symm)).symm) h₂

/-- The body after a list of doings. -/
def after (step : B → A → B) : List A → B → B
  | [], b => b
  | a :: us, b => after step us (step b a)

/-- `live` holds at every body the doings start from. -/
def LiveAlong (live : B → Prop) (step : B → A → B) : List A → B → Prop
  | [], _ => True
  | a :: us, b => live b ∧ LiveAlong live step us (step b a)

theorem saveOfPrefix {live goal : B → Prop} {step : B → A → B} (k : Nat) :
    ∀ (us : List A) (b : B), LiveAlong live step us b →
      Save live goal step k (after step us b) → Save live goal step (us.length + k) b
  | [], b, _, hs => by
      show Save live goal step (0 + k) b
      rw [Nat.zero_add]; exact hs
  | a :: us, b, hl, hs => by
      show Save live goal step (us.length + 1 + k) b
      rw [Nat.succ_add]
      exact ⟨hl.1, a, saveOfPrefix k us _ hl.2 hs⟩

/-- One fixed list of `n` doings serves both situations. -/
def CommonCourse (live goal : B → Prop) (s t : B → A → B) (n : Nat) (b : B) : Prop :=
  ∃ us : List A, us.length = n ∧
    (LiveAlong live s us b ∧ goal (after s us b)) ∧
    (LiveAlong live t us b ∧ goal (after t us b))

/-- Some common doings leave the two bodies different while each can still finish in the `k` steps
that remain. -/
def ApartInTime (live goal : B → Prop) (s t : B → A → B) (n : Nat) (b : B) : Prop :=
  ∃ (us : List A) (k : Nat), us.length + k = n ∧
    LiveAlong live s us b ∧ LiveAlong live t us b ∧ after s us b ≠ after t us b ∧
    Save live goal s k (after s us b) ∧ Save live goal t k (after t us b)

/-- **The same boundary read forwards.** Either nothing has to be told apart, or the body's own
states come apart while there is still time. When both fail, no rule on the body's own history
manages both situations. -/
theorem bothIff [DecidableEq B] {live goal : B → Prop} {s t : B → A → B} :
    ∀ (n : Nat) (b : B), Both live goal s t n b ↔
      CommonCourse live goal s t n b ∨ ApartInTime live goal s t n b
  | 0, b => by
      constructor
      · intro h
        exact Or.inl ⟨[], rfl, ⟨True.intro, h⟩, True.intro, h⟩
      · intro h
        cases h with
        | inl h =>
            match h with
            | ⟨us, hlen, hs, _⟩ =>
                cases us with
                | nil => exact hs.2
                | cons _ _ => exact Nat.noConfusion hlen
        | inr h =>
            match h with
            | ⟨us, k, hlen, _, _, hne, _⟩ =>
                cases us with
                | nil => exact absurd rfl hne
                | cons _ us => exact Nat.noConfusion ((Nat.succ_add us.length k).symm.trans hlen)
  | n + 1, b => by
      constructor
      · intro ⟨hl, a, h⟩
        cases h with
        | inl h =>
            cases (bothIff n _).1 h.2 with
            | inl hc =>
                match hc with
                | ⟨us, hlen, hs, ht⟩ =>
                    rw [h.1] at ht
                    exact Or.inl ⟨a :: us, congrArg Nat.succ hlen, ⟨⟨hl, hs.1⟩, hs.2⟩,
                      ⟨hl, ht.1⟩, ht.2⟩
            | inr hc =>
                match hc with
                | ⟨us, k, hlen, h1, h2, h3, h4, h5⟩ =>
                    rw [h.1] at h2
                    have e : after t us (s b a) = after t us (t b a) := congrArg (after t us) h.1
                    refine Or.inr ⟨a :: us, k, (Nat.succ_add _ _).trans (congrArg Nat.succ hlen),
                      ⟨hl, h1⟩, ⟨hl, h2⟩, fun q => h3 (q.trans e.symm), h4, ?_⟩
                    show Save live goal t k (after t us (t b a))
                    rw [← e]; exact h5
        | inr h =>
            exact Or.inr ⟨[a], n, Nat.add_comm 1 n, ⟨hl, True.intro⟩, ⟨hl, True.intro⟩, h.1,
              h.2.1, h.2.2⟩
      · intro h
        cases h with
        | inl h =>
            match h with
            | ⟨us, hlen, hs, ht⟩ =>
                cases us with
                | nil => exact Nat.noConfusion hlen
                | cons a us =>
                    have hlen' : us.length = n := Nat.succ.inj hlen
                    refine ⟨hs.1.1, a, ?_⟩
                    cases decEq (s b a) (t b a) with
                    | isTrue he =>
                        refine Or.inl ⟨he,
                          (bothIff n _).2 (Or.inl ⟨us, hlen', ⟨hs.1.2, hs.2⟩, ?_⟩)⟩
                        rw [he]; exact ⟨ht.1.2, ht.2⟩
                    | isFalse hne =>
                        have h1 := saveOfPrefix (goal := goal) 0 us (s b a) hs.1.2 hs.2
                        have h2 := saveOfPrefix (goal := goal) 0 us (t b a) ht.1.2 ht.2
                        rw [Nat.add_zero, hlen'] at h1 h2
                        exact Or.inr ⟨hne, h1, h2⟩
        | inr h =>
            match h with
            | ⟨us, k, hlen, h1, h2, h3, h4, h5⟩ =>
                cases us with
                | nil => exact absurd rfl h3
                | cons a us =>
                    have hlen' : us.length + k = n :=
                      Nat.succ.inj ((Nat.succ_add us.length k).symm.trans hlen)
                    refine ⟨h1.1, a, ?_⟩
                    cases decEq (s b a) (t b a) with
                    | isTrue he =>
                        have e : after t us (s b a) = after t us (t b a) :=
                          congrArg (after t us) he
                        refine Or.inl ⟨he,
                          (bothIff n _).2 (Or.inr ⟨us, k, hlen', h1.2, ?_, ?_, h4, ?_⟩)⟩
                        · rw [he]; exact h2.2
                        · intro q; exact h3 (q.trans e)
                        · rw [e]; exact h5
                    | isFalse hne =>
                        have g1 := saveOfPrefix k us (s b a) h1.2 h4
                        have g2 := saveOfPrefix k us (t b a) h2.2 h5
                        rw [hlen'] at g1 g2
                        exact Or.inr ⟨hne, g1, g2⟩

/-- **The body asks only to be made again.** No survival set is given: the end condition is the
starting body itself. -/
theorem remakeIff [DecidableEq B] [Inhabited A] {s t : B → A → B} (n : Nat) (b₀ : B) :
    (∃ r : List B → A, Keeps (fun _ => True) (fun b => b = b₀) s n r b₀ ∧
      Keeps (fun _ => True) (fun b => b = b₀) t n r b₀) ↔
      CommonCourse (fun _ => True) (fun b => b = b₀) s t n b₀ ∨
        ApartInTime (fun _ => True) (fun b => b = b₀) s t n b₀ :=
  (ownHistoryIff n b₀).trans (bothIff n b₀)

/-- With a lasting outside mark that differs between the two situations, both are manageable exactly
when each is manageable alone. -/
theorem cueIff [Inhabited A] {live goal : B → Prop} {s t : B → A → B} (n : Nat) (b : B) :
    (∃ r : Bool → List B → A, Keeps live goal s n (r true) b ∧ Keeps live goal t n (r false) b) ↔
      Save live goal s n b ∧ Save live goal t n b := by
  constructor
  · intro ⟨_, h1, h2⟩
    exact ⟨saveOfKeeps n h1, saveOfKeeps n h2⟩
  · intro ⟨h1, h2⟩
    match keepsOfSave n h1, keepsOfSave n h2 with
    | ⟨r₁, g₁⟩, ⟨r₂, g₂⟩ => exact ⟨fun c => match c with | true => r₁ | false => r₂, g₁, g₂⟩

/-- A difference that never changes the body is never answered: every rule on the body's own history
does equally well in both situations. -/
theorem neverWritten {live goal : B → Prop} {s t : B → A → B} (hst : ∀ b a, s b a = t b a) :
    ∀ (n : Nat) (r : List B → A) (b : B), Keeps live goal s n r b → Keeps live goal t n r b
  | 0, _, _, h => h
  | n + 1, r, b, h => by
      refine ⟨h.1, ?_⟩
      rw [← hst b (r [])]
      exact neverWritten hst n _ _ h.2

/-! ## 2. A rule on the present body, and where its first response can be added -/

/-- The rule `f` on the present body succeeds for `n` steps. -/
def KeepsBy (live goal : B → Prop) (step : B → A → B) (f : B → A) : Nat → B → Prop
  | 0, b => goal b
  | n + 1, b => live b ∧ KeepsBy live goal step f n (step b (f b))

/-- The body after `k` steps under `f`. -/
def orbit (step : B → A → B) (f : B → A) : Nat → B → B
  | 0, b => b
  | k + 1, b => orbit step f k (step b (f b))

/-- **A change off the path costs nothing.** If `f'` agrees with `f` wherever the run under `f` acts
during `n` steps, success under `f` is success under `f'`. -/
theorem freeChange {live goal : B → Prop} {s : B → A → B} {f f' : B → A} :
    ∀ (n : Nat) (b : B), (∀ k, k < n → f' (orbit s f k b) = f (orbit s f k b)) →
      KeepsBy live goal s f n b → KeepsBy live goal s f' n b
  | 0, _, _, h => h
  | n + 1, b, hag, h => by
      have h0 : f' b = f b := hag 0 (Nat.succ_pos n)
      refine ⟨h.1, ?_⟩
      rw [h0]
      exact freeChange n _ (fun k hk => hag (k + 1) (Nat.succ_lt_succ hk)) h.2

/-- **Where the first response has to be.** The old rule `f` manages `s` and fails `t`. A new rule
`f'` manages `t` and leaves alone every state at which the `s`-run acts. Then on the old `t`-run
there is a state which the `s`-run never acts at, where the new rule does something else, from which
the old way fails and the new way succeeds. -/
@[pillar P2 construction]
theorem firstResponsePlace [DecidableEq A] {live goal : B → Prop} {s t : B → A → B} {f f' : B → A}
    (n : Nat) (b : B)
    (hold : ∀ k, k < n → f' (orbit s f k b) = f (orbit s f k b))
    (hfail : ¬ KeepsBy live goal t f n b) (hnew : KeepsBy live goal t f' n b) :
    ∃ k m, k + m = n ∧ 0 < m ∧
      (∀ j, j < n → orbit s f j b ≠ orbit t f k b) ∧
      f' (orbit t f k b) ≠ f (orbit t f k b) ∧
      ¬ KeepsBy live goal t f m (orbit t f k b) ∧
      KeepsBy live goal t f' m (orbit t f k b) := by
  have key : ∀ (n : Nat) (b : B), ¬ KeepsBy live goal t f n b → KeepsBy live goal t f' n b →
      ∃ k m, k + m = n ∧ 0 < m ∧ f' (orbit t f k b) ≠ f (orbit t f k b) ∧
        ¬ KeepsBy live goal t f m (orbit t f k b) ∧ KeepsBy live goal t f' m (orbit t f k b) := by
    intro n
    induction n with
    | zero => intro b h1 h2; exact absurd h2 h1
    | succ n ih =>
        intro b h1 h2
        cases decEq (f' b) (f b) with
        | isFalse hne => exact ⟨0, n + 1, Nat.zero_add _, Nat.succ_pos n, hne, h1, h2⟩
        | isTrue he =>
            have h3 := h2.2
            rw [he] at h3
            match ih (t b (f b)) (fun h => h1 ⟨h2.1, h⟩) h3 with
            | ⟨k, m, e, hm, g1, g2, g3⟩ =>
                exact ⟨k + 1, m, (Nat.succ_add k m).trans (congrArg Nat.succ e), hm, g1, g2, g3⟩
  match key n b hfail hnew with
  | ⟨k, m, e, hm, g1, g2, g3⟩ =>
      refine ⟨k, m, e, hm, fun j hj hEq => g1 ?_, g1, g2, g3⟩
      rw [← hEq]
      exact hold j hj

/-- **The wall.** If the failing run acts only at states where the succeeding run also acts, every
rule that leaves the succeeding run alone still fails. -/
theorem noFreeRescue [DecidableEq A] {live goal : B → Prop} {s t : B → A → B} {f f' : B → A}
    (n : Nat) (b : B)
    (hold : ∀ k, k < n → f' (orbit s f k b) = f (orbit s f k b))
    (hfail : ¬ KeepsBy live goal t f n b)
    (hin : ∀ k, k < n → ∃ j, j < n ∧ orbit s f j b = orbit t f k b) :
    ¬ KeepsBy live goal t f' n b := by
  intro hnew
  match firstResponsePlace n b hold hfail hnew with
  | ⟨k, m, e, hm, hoff, _⟩ =>
      have hk : k < n := by
        rw [← e]; exact Nat.lt_add_of_pos_right hm
      match hin k hk with
      | ⟨j, hj, hEq⟩ => exact hoff j hj hEq

/-- Success for ever under `f` with a set of states that `f` never leaves. -/
theorem keepsByOfClosed {live : B → Prop} {step : B → A → B} {f : B → A} (K : B → Prop)
    (hlive : ∀ b, K b → live b) (hstep : ∀ b, K b → K (step b (f b))) :
    ∀ (n : Nat) (b : B), K b → KeepsBy live live step f n b
  | 0, b, hb => hlive b hb
  | n + 1, b, hb => ⟨hlive b hb, keepsByOfClosed K hlive hstep n _ (hstep b hb)⟩

/-! ## 3. Witnesses -/

/-- Two doings. -/
inductive Doing where
  | stay
  | turn
  deriving DecidableEq

/-- Bodies of the first witness. -/
inductive Wear where
  | well
  | worn
  | gone
  deriving DecidableEq

def Wear.here : Wear → Prop
  | .gone => False
  | _ => True

/-- An easy situation: staying put is fine, turning is fatal. -/
def easy : Wear → Doing → Wear
  | .well, .stay => .well
  | .worn, .turn => .well
  | _, _ => .gone

/-- A hard situation: staying put wears the body, and a worn body that goes on staying put is gone. -/
def hard : Wear → Doing → Wear
  | .well, .stay => .worn
  | .worn, .turn => .well
  | _, _ => .gone

/-- The old rule reads nothing. -/
def blind : Wear → Doing := fun _ => .stay

/-- The same rule with one entry changed. -/
def reading : Wear → Doing
  | .worn => .turn
  | _ => .stay

/-- **From no reading to reading in one step.** The blind rule goes on for ever in the easy
situation and ends in the hard one. No common course serves both for two steps. Changing its answer
at the one state the easy run never enters makes it go on for ever in both. -/
theorem blindThenReading :
    (∀ n, KeepsBy Wear.here Wear.here easy blind n .well) ∧
    ¬ KeepsBy Wear.here Wear.here hard blind 2 .well ∧
    ¬ CommonCourse Wear.here Wear.here easy hard 2 .well ∧
    (∀ n, KeepsBy Wear.here Wear.here easy reading n .well) ∧
    (∀ n, KeepsBy Wear.here Wear.here hard reading n .well) ∧
    (∀ b, reading b ≠ blind b → b = .worn) := by
  refine ⟨fun n => ?_, fun h => h.2.2, ?_, fun n => ?_, fun n => ?_, ?_⟩
  · exact keepsByOfClosed (fun b => b = .well) (fun b h => by cases h; exact True.intro)
      (fun b h => by cases h; rfl) n _ rfl
  · intro h
    match h with
    | ⟨us, hlen, hs, ht⟩ =>
        cases us with
        | nil => exact Nat.noConfusion hlen
        | cons a us =>
            cases us with
            | nil => exact Nat.noConfusion (Nat.succ.inj hlen)
            | cons a' us =>
                cases us with
                | cons _ _ => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hlen))
                | nil =>
                    cases a with
                    | turn => exact hs.1.2.1
                    | stay =>
                        cases a' with
                        | stay => exact ht.2
                        | turn => exact hs.2
  · exact keepsByOfClosed (fun b => b = .well) (fun b h => by cases h; exact True.intro)
      (fun b h => by cases h; rfl) n _ rfl
  · refine keepsByOfClosed Wear.here (fun _ h => h) (fun b h => ?_) n _ True.intro
    cases b with
    | well => exact True.intro
    | worn => exact True.intro
    | gone => exact h
  · intro b h
    cases b with
    | well => exact absurd rfl h
    | worn => rfl
    | gone => exact absurd rfl h

/-- **The same step with nothing called dead.** Ask only whether the starting body is met again.
Under the changed rule it is made again every two steps in both situations. Under the blind rule in
the hard situation it never comes back. -/
theorem blindThenReadingRemakes :
    orbit easy reading 2 .well = .well ∧ orbit hard reading 2 .well = .well ∧
    (∀ k, orbit easy blind k .well = .well) ∧
    (∀ k, orbit hard blind (k + 1) .well ≠ .well) := by
  have hgone : ∀ k, orbit hard blind k .gone = .gone := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  refine ⟨rfl, rfl, fun k => ?_, fun k => ?_⟩
  · induction k with
    | zero => rfl
    | succ k ih => exact ih
  · cases k with
    | zero => intro h; exact Wear.noConfusion h
    | succ k =>
        intro h
        exact Wear.noConfusion ((hgone k).symm.trans h)

/-- Bodies of the second witness. `red` and `blue` are equally healthy. -/
inductive Hue where
  | start
  | red
  | blue
  | meet
  | gone
  deriving DecidableEq

def Hue.here : Hue → Prop
  | .gone => False
  | _ => True

/-- Turns red first; at `meet` only staying is safe. -/
def redWay : Hue → Doing → Hue
  | .start, _ => .red
  | .red, _ => .meet
  | .blue, _ => .meet
  | .meet, .stay => .start
  | _, _ => .gone

/-- Turns blue first; at `meet` only turning is safe. -/
def blueWay : Hue → Doing → Hue
  | .start, _ => .blue
  | .red, _ => .meet
  | .blue, _ => .meet
  | .meet, .turn => .start
  | _, _ => .gone

/-- **Written, then lost.** The two bodies come apart after one step, in colour only, and meet again
before the difference is needed. A rule with a record of its own past manages both. No rule on the
present body does. -/
theorem writtenThenLost :
    (∃ r : List Hue → Doing, Keeps Hue.here Hue.here redWay 3 r .start ∧
      Keeps Hue.here Hue.here blueWay 3 r .start) ∧
    (∀ f : Hue → Doing, ¬ (KeepsBy Hue.here Hue.here redWay f 3 .start ∧
      KeepsBy Hue.here Hue.here blueWay f 3 .start)) ∧
    (∀ a, redWay .red a = redWay .blue a ∧ blueWay .red a = blueWay .blue a) := by
  refine ⟨⟨fun h => match h with
      | .blue :: _ => .turn
      | _ => .stay, ?_, ?_⟩, ?_, fun a => ⟨rfl, rfl⟩⟩
  · exact ⟨True.intro, True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro, True.intro⟩
  · intro f ⟨h1, h2⟩
    have g1 : Hue.here (redWay .meet (f .meet)) := h1.2.2.2
    have g2 : Hue.here (blueWay .meet (f .meet)) := h2.2.2.2
    cases hf : f .meet with
    | stay => rw [hf] at g2; exact g2
    | turn => rw [hf] at g1; exact g1

end Dao.Core.Communication.SignalOrigin
