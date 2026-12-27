import Dao.Core.SelfKeeping.Upkeep

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# What a store is worth depends on where the reader is rebuilt from

A reader, say an ear or a memory cell, wears out and must be rebuilt. What it reads can be stored.
When what is read stops coming, how long is there still a reader? Four worlds of upkeep are set side
by side. In one a reader never wears out. In the others it does, and is rebuilt from the supply, or
from the store, or not at all. There may be many readers, and each ages by itself.

**Main theorem.** `storeHorizon`: cut off from the supply while some reader is there, readers
rebuilt from the store can be kept going for `n` turns exactly when `n` is at most the turns the
longest-lasting one has, this one among them, and one span for each unit in store.

**Main theorem.** `supplyHorizon`: cut off from the supply, readers rebuilt from the supply last as
long as the longest-lasting one, whatever is in store and however many they are; so do readers never
rebuilt, supplied or not. `goneWithinOneSpan`: so if none has more than one span left, none is there
one span later.

**Main theorem.** `neverReturns`: the same tie to the store is what can end it. Once readers and
store are both gone, a reader rebuilt from the store never comes back, even where the supply is
there. One rebuilt from the supply can be there again after one turn (`returns`), and so can one
rebuilt from the store while something is left in it (`rebuiltFromStore`), since rebuilding here
needs no living reader.

While the supply is there, starting with some reader, and with something in store or a reader that
is still there next turn, every reader but the one never rebuilt can be there for ever
(`goesOnWhileSupplied`); rebuilt from the store, it cannot do with less (`startNeeded`). These two
sum up what was put in.

**Assumes.** A rebuilt reader is there for `s` turns, from the next turn on, and nothing shortens or
lengthens that; what needs a rebuilt reader needs `s` to be at least one. The turns are counted from
a longest-lasting reader, so a start with readers of ever greater length and no longest is left out.
The store does not fade. No act makes or uses up the supply, so it is the same all through a
history: a cut is a start without supply, and its return is a new start. Any number of acts may be
done in one turn, so while the supply is there one reader can fill the store to any height at once.

**Does not show.** The reading, the acts, the span and the order inside a turn are put in by hand.
This does not say how a reader first arose, or how it came to be rebuilt from one place and not
another. A thing that keeps itself, or that makes its surroundings: a reader helps the next only by
filling the store, and the supply is neither made nor used up. That a reader which can be kept will
be kept: the acts are chosen freely. An earlier version,
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReaderRebuilding.lean`,
had another turn: it drew one unit from the store, then read, aged and rebuilt at most one reader,
in that order and by rule. So while supplied, a reader in its last turn was rebuilt from what it had
just read, and the start that `startNeeded` asks for was not needed. It also set a height for the
store and a number of readers, and let the supply come and go within one history; for the store it
gives other numbers of turns.
-/

namespace Dao.Core.SelfKeeping.Rebuilding

open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.SelfKeeping.Upkeep
open Dao.Core.Kernel.Arithmetic (addSubOfLe itePos' iteNeg' subAddCancel)

/-! ## 1. Four worlds -/

/-- Readers that are there now and have `n` turns left after this one, what has been read and kept,
and what there is to read. -/
inductive Condition where
  | life (n : Nat)
  | store
  | supply

/-- Where a reader is rebuilt from: it needs no rebuilding, or from the supply, or from the store,
or from nothing. -/
inductive Source where
  | given
  | supply
  | store
  | none

/-- Reading is done by a reader with `n` turns left after this one. -/
inductive Act where
  | read (n : Nat)
  | rebuild

/-- The turns a rebuilt reader is there, when a span is `s` turns. -/
def Source.adds (s : Nat) : Source → Nat
  | .supply | .store => s
  | _ => 0

/-- The turns a reader loses each turn. -/
def Source.fades : Source → Nat
  | .given => 0
  | _ => 1

/-- What one rebuilding takes from the store. -/
def Source.draws : Source → Nat
  | .store => 1
  | _ => 0

/-- The supply one rebuilding needs. -/
def Source.asks : Source → Nat
  | .supply => 1
  | _ => 0

/-- The turns one unit in store is worth. -/
def Source.worth (s : Nat) : Source → Nat
  | .store => s
  | _ => 0

/-- One reader that is there for `s` turns, this one among them; none if `s` is zero. -/
def one (s n : Nat) : Nat := if n + 1 = s then 1 else 0

def takes (src : Source) : Act → Condition → Nat
  | .rebuild, .store => src.draws
  | _, _ => 0

def needs (src : Source) : Act → Condition → Nat
  | .read k, .life n => one (k + 1) n
  | .read _, .supply => 1
  | .rebuild, .supply => src.asks
  | _, _ => 0

def gives (s : Nat) (src : Source) : Act → Condition → Nat
  | .read _, .store => 1
  | .rebuild, .life n => one (src.adds s) n
  | _, _ => 0

def wears (src : Source) (m : Condition → Nat) : Condition → Nat
  | .life n => m (.life (n + src.fades))
  | .store => m .store
  | .supply => m .supply

/-- Reading needs a reader and something to read, and adds one to the store. Rebuilding makes one
reader, at the cost its source sets. -/
def world (s : Nat) (src : Source) : World Condition Act where
  take := takes src
  need := needs src
  give := gives s src
  wear := wears src
  wearUp := fun h c => match c with
    | .life n => h (.life (n + src.fades))
    | .store => h .store
    | .supply => h .supply

/-- Some reader is there. -/
def There (m : Condition → Nat) : Prop := ∃ n, 1 ≤ m (.life n)

/-- No reader has more than `r` turns, this one among them. -/
def Within (r : Nat) (m : Condition → Nat) : Prop := ∀ n, r ≤ n → m (.life n) = 0

/-- The longest-lasting reader has `r` turns, this one among them; there is none if `r` is zero. -/
def Longest (r : Nat) (m : Condition → Nat) : Prop :=
  Within r m ∧ ∀ k, r = k + 1 → 1 ≤ m (.life k)

/-- The same world, going on only while some reader is there. -/
def kept (s : Nat) (src : Source) : Doing (Condition → Nat) (List Act) :=
  (world s src).doing.only (fun _ m => There m)
    (fun h ⟨n, k⟩ => ⟨n, Nat.le_trans k (h (.life n))⟩)

/-- Some course of `n` turns has a reader there at the start of each. -/
def Keeps (s : Nat) (src : Source) (n : Nat) (m : Condition → Nat) : Prop :=
  ∃ ls : List (List Act), ls.length = n ∧ (kept s src).Goes ls m

variable {s n r : Nat} {src : Source} {m : Condition → Nat}

/-! ## 2. One turn -/

theorem oneSelf (n : Nat) : one (n + 1) n = 1 := itePos' rfl

theorem ofOne (h : 0 < one s n) : n + 1 = s :=
  match Nat.decEq (n + 1) s with
  | isTrue e => e
  | isFalse e => absurd (Nat.lt_of_lt_of_le h (Nat.le_of_eq (iteNeg' e))) (Nat.lt_irrefl 0)

theorem totalNone {f : Act → Condition → Nat} {c : Condition} :
    ∀ {l}, (∀ p, p ∈ l → f p c = 0) → total f l c = 0
  | [], _ => rfl
  | p :: l, h => by
      show f p c + total f l c = 0
      rw [h p (.head _), totalNone (fun q hq => h q (.tail _ hq))]

theorem afterLife (l : List Act) : (world s src).doing.after l m (.life n) =
    total (gives s src) l (.life n) + m (.life (n + src.fades)) := by
  show _ + (m (.life (n + src.fades)) - total (takes src) l (.life (n + src.fades))) = _
  rw [totalNone (f := takes src) (fun p _ => by cases p <;> rfl)]; rfl

theorem supplyStays (l : List Act) : (world s src).doing.after l m .supply = m .supply := by
  show total (gives s src) l .supply + (m .supply - total (takes src) l .supply) = _
  rw [totalNone (fun p _ => by cases p <;> rfl), totalNone (fun p _ => by cases p <;> rfl)]
  exact Nat.zero_add _

/-- A new reader comes only from rebuilding, and has one span. -/
theorem newReader {l : List Act} (h : 0 < total (gives s src) l (.life n)) :
    Act.rebuild ∈ l ∧ n + 1 = src.adds s := by
  obtain ⟨p, hp, pos⟩ := someGives _ _ h
  cases p with
  | read => exact absurd pos (Nat.lt_irrefl 0)
  | rebuild => exact ⟨hp, ofOne pos⟩

theorem idle (m : Condition → Nat) : (world s src).doing.can [] m :=
  ⟨fun _ => Nat.zero_le _, fun _ h => nomatch h⟩

theorem canRebuild (d : src.draws ≤ m .store) (a : src.asks ≤ m .supply) :
    (world s src).doing.can [.rebuild] m := by
  refine ⟨fun c => ?_, fun p hp c => ?_⟩
  · cases c with
    | store => exact d
    | life => exact Nat.zero_le _
    | supply => exact Nat.zero_le _
  · cases hp with
    | tail _ no => exact nomatch no
    | head =>
      cases c with
      | supply => exact a
      | life => exact Nat.zero_le _
      | store => exact Nat.zero_le _

theorem canReadToo {k : Nat} {l : List Act} (there : 1 ≤ m (.life k)) (supplied : 1 ≤ m .supply)
    (can : (world s src).doing.can l m) : (world s src).doing.can (.read k :: l) m := by
  refine ⟨fun c => Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (can.1 c), fun p hp c => ?_⟩
  cases hp with
  | tail _ h => exact can.2 p h c
  | head =>
    cases c with
    | store => exact Nat.zero_le _
    | supply => exact supplied
    | life n =>
      cases zeroOrPos (one (k + 1) n) with
      | inl z => exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
      | inr h => cases Nat.succ.inj (ofOne h); exact Nat.le_trans (Nat.le_of_eq (oneSelf k)) there

/-! ## 3. No longer than this -/

/-- Without supply, or never rebuilt, the longest time left falls by one each turn, but for one span
for each unit taken from the store. -/
theorem falls {k : Nat} {l : List Act} (ages : src.fades = 1) (cut : m .supply = 0 ∨ src = .none)
    (can : (world s src).doing.can l m) (w : Within (k + 1) m) :
    Within (k + src.worth s * total (takes src) l .store) ((world s src).doing.after l m) := by
  intro n late
  rw [afterLife, ages, w (n + 1) (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) late))]
  cases zeroOrPos (total (gives s src) l (.life n)) with
  | inl z => exact z
  | inr h =>
    obtain ⟨hp, e⟩ := newReader h
    cases src with
    | given => exact nomatch ages
    | none => exact nomatch e
    | supply =>
        exact cut.elim (fun z => absurd (can.2 _ hp .supply) (by
          rw [z]; exact Nat.not_succ_le_zero 0)) (fun no => nomatch no)
    | store =>
        have paid : s * 1 ≤ s * total (takes .store) l .store :=
          Nat.mul_le_mul_left s (leTotal (takes .store) .store hp)
        rw [Nat.mul_one] at paid
        exact absurd (Nat.le_trans (Nat.le_of_eq e) (Nat.le_trans paid
          (Nat.le_trans (Nat.le_add_left _ k) late))) (Nat.not_succ_le_self n)

/-- What the store is worth after a turn, with what was taken, is what it was worth before. -/
theorem storeBalance {l : List Act} (cut : m .supply = 0 ∨ src = .none)
    (can : (world s src).doing.can l m) :
    src.worth s * total (takes src) l .store + src.worth s * (world s src).doing.after l m .store =
      src.worth s * m .store := by
  cases cut with
  | inr e => rw [e]; exact (addZeros _ _).trans (Nat.zero_mul _).symm
  | inl z =>
    have unread : total (gives s src) l .store = 0 := totalNone (fun p hp => by
      cases p with
      | rebuild => rfl
      | read k => exact absurd (can.2 _ hp .supply) (by rw [z]; exact Nat.not_succ_le_zero 0))
    show _ + _ * (total (gives s src) l .store + (m .store - total (takes src) l .store)) = _
    have whole : total (takes src) l .store + (m .store - total (takes src) l .store) = m .store :=
      addSubOfLe (can.1 .store)
    rw [unread, Nat.zero_add, ← Nat.mul_add, whole]
where
  addZeros (a b : Nat) : 0 * a + 0 * b = 0 := by rw [Nat.zero_mul, Nat.zero_mul]

theorem noLonger (ages : src.fades = 1) : ∀ (ls : List (List Act)) {m : Condition → Nat} {k : Nat},
    Within k m → (m .supply = 0 ∨ src = .none) → (kept s src).Goes ls m →
      ls.length ≤ k + src.worth s * m .store
  | [], _, _, _, _, _ => Nat.zero_le _
  | _ :: _, _, 0, w, _, g => by
      obtain ⟨n, h⟩ := g.1.1
      rw [w n (Nat.zero_le n)] at h; exact absurd h (Nat.not_succ_le_zero 0)
  | l :: ls, m, k + 1, w, cut, g => by
      have rest := noLonger ages ls (falls ages cut g.1.2 w)
        (cut.elim (fun z => Or.inl ((supplyStays l).trans z)) Or.inr) g.2
      have same : k + src.worth s * total (takes src) l .store +
          src.worth s * (world s src).doing.after l m .store = k + src.worth s * m .store := by
        rw [Nat.add_assoc, storeBalance cut g.1.2]
      rw [Nat.succ_add]
      exact Nat.succ_le_succ (Nat.le_trans rest (Nat.le_of_eq same))

/-! ## 4. As long as this -/

theorem oneMore {l : List Act} (there : There m) (can : (world s src).doing.can l m) :
    Keeps s src n ((world s src).doing.after l m) → Keeps s src (n + 1) m
  | ⟨ls, len, g⟩ => ⟨l :: ls, congrArg Nat.succ len, ⟨there, can⟩, g⟩

/-- Do nothing until the last turn of the reader, then rebuild one if the store allows. -/
theorem asLong (ages : src.fades = 1) : ∀ (n : Nat) {m : Condition → Nat} {k : Nat},
    1 ≤ m (.life k) → n ≤ k + 1 + src.worth s * m .store → Keeps s src n m
  | 0, _, _, _, _ => ⟨[], rfl, trivial⟩
  | 1, m, k, h, _ => oneMore ⟨k, h⟩ (idle m) ⟨[], rfl, trivial⟩
  | n + 2, m, k + 1, h, le => by
      refine oneMore ⟨_, h⟩ (idle m) (asLong ages (n + 1) (k := k) ?_ ?_)
      · rw [afterLife, ages]; exact Nat.le_trans h (Nat.le_add_left _ _)
      · show n + 1 ≤ k + 1 + src.worth s * (0 + m .store)
        rw [Nat.zero_add]
        rw [Nat.succ_add] at le
        exact Nat.le_of_succ_le_succ le
  | n + 2, m, 0, h, le => by
      have more : n + 1 ≤ src.worth s * m .store := by
        rw [Nat.zero_add, Nat.add_comm 1] at le; exact Nat.le_of_succ_le_succ le
      have nothing : src.worth s * m .store = 0 → Keeps s src (n + 2) m := fun z => by
        rw [z] at more; exact absurd more (Nat.not_succ_le_zero n)
      have next : ∀ (x : Condition → Nat) j, 1 ≤ x (.life j) →
          n + 1 ≤ j + 1 + src.worth s * x .store → Keeps s src (n + 1) x :=
        fun _ _ => asLong ages (n + 1)
      cases src with
      | given => exact nomatch ages
      | supply => exact nothing (Nat.zero_mul _)
      | none => exact nothing (Nat.zero_mul _)
      | store =>
        cases s with
        | zero => exact nothing (Nat.zero_mul _)
        | succ s =>
          cases zeroOrPos (m .store) with
          | inl z => exact nothing (by rw [z]; rfl)
          | inr some =>
            refine oneMore ⟨0, h⟩ (canRebuild some (Nat.zero_le _)) (next _ s ?_ ?_)
            · rw [afterLife]
              exact Nat.le_trans (Nat.le_of_eq (oneSelf s).symm) (Nat.le_add_right _ _)
            · show n + 1 ≤ s + 1 + (s + 1) * (0 + (m .store - 1))
              rw [Nat.zero_add, Nat.add_comm (s + 1)]
              refine Nat.le_trans more (Nat.le_of_eq ?_)
              show (s + 1) * m .store = (s + 1) * (m .store - 1 + 1)
              rw [subAddCancel some]

/-- Cut off from the supply, readers rebuilt from the store can be kept going for the turns left to
the longest-lasting one and one span for each unit in store, and no longer. -/
theorem storeHorizon (cut : m .supply = 0) (there : 1 ≤ r) (longest : Longest r m) :
    Keeps s .store n m ↔ n ≤ r + s * m .store := by
  refine ⟨fun ⟨ls, len, g⟩ => len ▸ noLonger rfl ls longest.1 (Or.inl cut) g, fun h => ?_⟩
  cases r with
  | zero => exact absurd there (Nat.not_succ_le_zero 0)
  | succ r => exact asLong rfl n (longest.2 r rfl) h

theorem plain (source : src = .supply ∨ src = .none) : src.fades = 1 ∧ src.worth s = 0 := by
  cases source with
  | inl e => rw [e]; exact ⟨rfl, rfl⟩
  | inr e => rw [e]; exact ⟨rfl, rfl⟩

/-- Readers rebuilt from the supply once it is cut, and readers never rebuilt, can be kept going for
the turns left to the longest-lasting one and no longer, whatever is in store. -/
theorem supplyHorizon (source : src = .supply ∨ src = .none) (cut : m .supply = 0 ∨ src = .none)
    (longest : Longest r m) : Keeps s src n m ↔ n ≤ r := by
  constructor
  · intro ⟨ls, len, g⟩
    have h := noLonger (plain (s := s) source).1 ls longest.1 cut g
    rw [len, (plain source).2, Nat.zero_mul] at h; exact h
  · intro h
    cases r with
    | zero => cases Nat.le_antisymm h (Nat.zero_le n); exact ⟨[], rfl, trivial⟩
    | succ r =>
        exact asLong (plain (s := s) source).1 n (longest.2 r rfl)
          (Nat.le_trans h (Nat.le_add_right _ _))

/-- If the supply is cut, or readers are never rebuilt, and none has more than one span left, none
is there one span later or ever after, whatever is in store and whatever is done. -/
theorem goneWithinOneSpan (source : src = .supply ∨ src = .none) (cut : m .supply = 0 ∨ src = .none)
    (short : Within s m) {does : Nat → List Act} (e : (world s src).doing.Endless m does) {t : Nat}
    (late : s ≤ t) : ¬ There ((world s src).doing.state m does t) := by
  have dry : ∀ t, (world s src).doing.state m does t .supply = 0 ∨ src = .none := by
    intro t
    induction t with
    | zero => exact cut
    | succ t ih => exact ih.imp (supplyStays _).trans id
  have gone : ∀ t n, s ≤ n + t → (world s src).doing.state m does t (.life n) = 0 := by
    intro t
    induction t with
    | zero => exact short
    | succ t ih =>
        intro n h
        refine falls (k := n) (plain (s := s) source).1 (dry t) (e t) (fun n' h' =>
          ih n' (Nat.le_trans h ?_)) n (Nat.le_of_eq ?_)
        · rw [Nat.add_comm t, ← Nat.add_assoc]; exact Nat.add_le_add_right h' t
        · rw [(plain source).2, Nat.zero_mul]; rfl
  intro ⟨n, h⟩
  rw [gone t n (Nat.le_trans late (Nat.le_add_left _ _))] at h
  exact absurd h (Nat.not_succ_le_zero 0)

/-! ## 5. While the supply is there -/

/-- Do this first, then go on as given. -/
def andThen (l : List Act) (does : Nat → List Act) : Nat → List Act
  | 0 => l
  | t + 1 => does t

theorem stateThen (D : Doing (Condition → Nat) (List Act)) (l : List Act) (does : Nat → List Act) :
    ∀ t, D.state m (andThen l does) (t + 1) = D.state (D.after l m) does t
  | 0 => rfl
  | t + 1 => congrArg (D.after (does t)) (stateThen D l does t)

theorem endlessThen (D : Doing (Condition → Nat) (List Act)) {l : List Act} (can : D.can l m) :
    (∃ does, D.Endless (D.after l m) does) → ∃ does, D.Endless m does
  | ⟨does, e⟩ => ⟨andThen l does, fun t => match t with
    | 0 => can
    | t + 1 => by rw [stateThen]; exact e t⟩

/-- One reader reads once, and one is rebuilt. -/
def turn (k : Nat) : List Act := [.read k, .rebuild]

theorem canTurn {k : Nat} (there : 1 ≤ m (.life k)) (stored : 1 ≤ m .store)
    (supplied : 1 ≤ m .supply) : (kept s src).can (turn k) m :=
  ⟨⟨k, there⟩, canReadToo there supplied (canRebuild
    (by cases src <;> first | exact stored | exact Nat.zero_le _)
    (by cases src <;> first | exact supplied | exact Nat.zero_le _))⟩

/-- If such a turn always leaves a reader like the one that read, it can be done for ever. -/
theorem steady {k : Nat} (again : ∀ x : Condition → Nat, 1 ≤ x (.life k) →
      1 ≤ (world s src).doing.after (turn k) x (.life k))
    (there : 1 ≤ m (.life k)) (stored : 1 ≤ m .store) (supplied : 1 ≤ m .supply) :
    ∃ does, (kept s src).Endless m does := by
  have holds : ∀ t, let x := (kept s src).state m (fun _ => turn k) t
      1 ≤ x (.life k) ∧ 1 ≤ x .store ∧ 1 ≤ x .supply := by
    intro t
    induction t with
    | zero => exact ⟨there, stored, supplied⟩
    | succ t ih =>
        exact ⟨again _ ih.1, Nat.le_add_right 1 _, Nat.le_trans ih.2.2
          (Nat.le_of_eq (supplyStays (s := s) (src := src) (turn k)).symm)⟩
  exact ⟨fun _ => turn k, fun t => canTurn (holds t).1 (holds t).2.1 (holds t).2.2⟩

theorem onward (lasts : 1 ≤ s) (some : src ≠ .none) {k : Nat} (there : 1 ≤ m (.life k))
    (stored : 1 ≤ m .store) (supplied : 1 ≤ m .supply) :
    ∃ does, (kept s src).Endless m does := by
  cases s with
  | zero => exact absurd lasts (Nat.not_succ_le_zero 0)
  | succ s =>
    have made : src.adds (s + 1) = s + 1 → ∃ does, (kept (s + 1) src).Endless m does := fun e => by
      have fresh : ∀ (x : Condition → Nat) (j : Nat),
          1 ≤ (world (s + 1) src).doing.after (turn j) x (.life s) := fun x j => by
        rw [afterLife]
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        show 1 ≤ 0 + (one (src.adds (s + 1)) s + 0)
        rw [e, oneSelf]; exact Nat.le_refl 1
      exact endlessThen _ (canTurn there stored supplied) (steady (fun x _ => fresh x s) (fresh m k)
        (Nat.le_add_right 1 _) (Nat.le_trans supplied (Nat.le_of_eq (supplyStays _).symm)))
    cases src with
    | none => exact absurd rfl some
    | supply => exact made rfl
    | store => exact made rfl
    | given =>
        refine steady (fun x h => ?_) there stored supplied
        rw [afterLife]; exact Nat.le_trans h (Nat.le_add_left _ _)

/-- While the supply is there, start with some reader, and with something in store or a reader that
is still there next turn. Then some unending history has a reader there at every moment exactly when
it is not the one that is never rebuilt. -/
theorem goesOnWhileSupplied (lasts : 1 ≤ s) (supplied : 1 ≤ m .supply) (there : 1 ≤ r)
    (longest : Longest r m) (ready : 1 ≤ m .store ∨ 2 ≤ r) :
    (∃ does, (kept s src).Endless m does) ↔ src ≠ .none := by
  constructor
  · intro ⟨does, e⟩ no
    cases no
    have h := noLonger rfl _ longest.1 (Or.inr rfl) ((kept s .none).stretchGoes e (r + 1) 0)
    have len : ∀ n i, (Doing.stretch does i n).length = n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun i => congrArg Nat.succ (ih (i + 1))
    rw [len, show Source.none.worth s = 0 from rfl, Nat.zero_mul] at h
    exact absurd h (Nat.not_succ_le_self r)
  · intro some
    match r, there, longest.2, ready with
    | r + 1, _, h, .inl stored => exact onward lasts some (h r rfl) stored supplied
    | r + 2, _, h, .inr _ =>
      have old := h (r + 1) rfl
      have next : ∃ k, 1 ≤ (world s src).doing.after [.read (r + 1)] m (.life k) := by
        cases src with
        | given => exact ⟨r + 1, by rw [afterLife]; exact Nat.le_trans old (Nat.le_add_left _ _)⟩
        | supply => exact ⟨r, by rw [afterLife]; exact Nat.le_trans old (Nat.le_add_left _ _)⟩
        | store => exact ⟨r, by rw [afterLife]; exact Nat.le_trans old (Nat.le_add_left _ _)⟩
        | none => exact absurd rfl some
      obtain ⟨k, hk⟩ := next
      exact endlessThen _ ⟨⟨_, old⟩, canReadToo old supplied (idle m)⟩ (onward lasts some hk
        (Nat.le_add_right 1 _) (Nat.le_trans supplied (Nat.le_of_eq (supplyStays _).symm)))
    | 1, _, _, .inr h => exact absurd h (Nat.not_succ_le_self 1)

/-- Rebuilt from the store, that start is needed. -/
theorem startNeeded (longest : Longest r m) {does : Nat → List Act}
    (e : (kept s .store).Endless m does) : 1 ≤ r ∧ (1 ≤ m .store ∨ 2 ≤ r) := by
  have later : ∀ {n}, 1 ≤ m (.life n) → n + 1 ≤ r := fun {n} h =>
    (Nat.lt_or_ge n r).elim id (fun k => by
      rw [longest.1 n k] at h; exact absurd h (Nat.not_succ_le_zero 0))
  refine ⟨?_, ?_⟩
  · obtain ⟨n, h⟩ := (e 0).1
    exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (later h)
  · obtain ⟨n, h⟩ := (e 1).1
    have h' : 1 ≤ (world s .store).doing.after (does 0) m (.life n) := h
    rw [afterLife] at h'
    cases zeroOrPos (total (gives s .store) (does 0) (.life n)) with
    | inr new =>
        exact Or.inl (Nat.le_trans (leTotal (takes .store) .store (newReader new).1)
          ((e 0).2.1 .store))
    | inl z =>
        rw [z, Nat.zero_add] at h'
        exact Or.inr (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) (later h'))

/-! ## 6. Lost, and lost for good -/

/-- Rebuilt from the store, once readers and store are both gone no reader is ever there again,
whatever is supplied. -/
theorem neverReturns {does : Nat → List Act} (e : (world s .store).doing.Endless m does)
    (lost : ¬ There m) (bare : m .store = 0) (t : Nat) :
    ¬ There ((world s .store).doing.state m does t) := by
  intro ⟨n, h⟩
  have z := (world s .store).goneForGood (gone := fun c => c = .store ∨ ∃ n, c = .life n)
    (fun x none c hc => hc.elim (fun h => by cases h; exact none _ (Or.inl rfl))
      (fun ⟨n, h⟩ => by cases h; exact none _ (Or.inr ⟨n + 1, rfl⟩)))
    (fun p _ _ _ => match p with
      | .read k => ⟨.life k, Or.inr ⟨k, rfl⟩, Or.inr (Nat.le_of_eq (oneSelf k).symm)⟩
      | .rebuild => ⟨.store, Or.inl rfl, Or.inl (Nat.succ_pos 0)⟩) e
    (fun c hc => hc.elim (fun h => by rw [h]; exact bare) (fun ⟨n, h⟩ => by
      rw [h]; exact (zeroOrPos _).elim id (fun p => absurd ⟨n, p⟩ lost))) t (.life n)
    (Or.inr ⟨n, rfl⟩)
  rw [z] at h; exact absurd h (Nat.not_succ_le_zero 0)

/-- Rebuild once, then do nothing. -/
theorem rebuiltOnce (lasts : src.adds s = s ∧ 1 ≤ s) (d : src.draws ≤ m .store)
    (a : src.asks ≤ m .supply) : ∃ does, (world s src).doing.Endless m does ∧
      There ((world s src).doing.state m does 1) := by
  refine ⟨andThen [.rebuild] (fun _ => []), fun t => match t with
    | 0 => canRebuild d a
    | _ + 1 => idle _, ?_⟩
  cases s with
  | zero => exact absurd lasts.2 (Nat.not_succ_le_zero 0)
  | succ s =>
    refine ⟨s, Nat.le_trans ?_ (Nat.le_add_right _ _)⟩
    show 1 ≤ one (src.adds (s + 1)) s
    rw [lasts.1, oneSelf]; exact Nat.le_refl 1

/-- Rebuilt from the supply, a reader can be there after one turn wherever the supply is, though no
reader and no store be left. -/
theorem returns (lasts : 1 ≤ s) (supplied : 1 ≤ m .supply) :
    ∃ does, (world s .supply).doing.Endless m does ∧
      There ((world s .supply).doing.state m does 1) :=
  rebuiltOnce ⟨rfl, lasts⟩ (Nat.zero_le _) supplied

/-- Rebuilt from the store, a reader can be there after one turn if something is left in store,
though no reader be left and the supply be cut. -/
theorem rebuiltFromStore (lasts : 1 ≤ s) (stored : 1 ≤ m .store) :
    ∃ does, (world s .store).doing.Endless m does ∧
      There ((world s .store).doing.state m does 1) :=
  rebuiltOnce ⟨rfl, lasts⟩ stored (Nat.zero_le _)

end Dao.Core.SelfKeeping.Rebuilding
