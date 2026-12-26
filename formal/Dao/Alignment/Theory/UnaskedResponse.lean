import Dao.Core.Kernel.Unfolding

set_option genInjectivity false
set_option autoImplicit false

/-!
# Can one reply settle comparisons nobody asked?

**Main theorem.** `bridgeGain`: Adding a reply between disconnected components settles a previously unanswered pair if and only if the pair's endpoints lie in those two components.

The record contains only pairs of keys and “changed?” bits, newest first.
Keys have decidable equality. A possible explanation assigns a stable Boolean
reading to each key. The receiver is given neither those readings nor paths
between keys. It is given the keys, the comparison law and an update rule.
This distinguishes gaining the ability to answer from inventing that rule.
-/

namespace Dao.Alignment.Theory.UnaskedResponse

open Dao.Core.Kernel.Unfolding

structure Reply (X : Type) where
  left : X
  right : X
  changed : Bool

variable {X : Type}

def Fits (log : List (Reply X)) (f : X → Bool) : Prop :=
  ∀ e ∈ log, (f e.left ^^ f e.right) = e.changed

/-- Replies are usable in either direction. The action records the bit. -/
def graph (log : List (Reply X)) : Process X Bool :=
  ⟨fun x b y => ⟨x, y, b⟩ ∈ log ∨ ⟨y, x, b⟩ ∈ log⟩

variable [DecidableEq X]

/-- Merge the left component into the right one. Every moved key gets
the same correction, the relative bit between the two representatives. -/
def receive (old : X → X × Bool) (e : Reply X) : X → X × Bool :=
  let a := old e.left
  let b := old e.right
  let correction := a.2 ^^ e.changed ^^ b.2
  fun x =>
    let p := old x
    (if p.1 = a.1 then b.1 else p.1, if p.1 = a.1 then p.2 ^^ correction else p.2)

/-- Each key starts in its own component. No enumeration of the domain. -/
def learned : List (Reply X) → X → X × Bool
  | [] => fun x => (x, false)
  | e :: log => receive (learned log) e

def root (log : List (Reply X)) (x : X) : X := (learned log x).1

/-- A meaningful guarantee about the bit requires a consistent record. -/
def answer (log : List (Reply X)) (x y : X) : Option Bool :=
  if root log x = root log y then some ((learned log x).2 ^^ (learned log y).2)
  else none

variable {log : List (Reply X)} {x y : X} {f : X → Bool}

theorem rootStep (e : Reply X) (log : List (Reply X)) (x : X) :
    root (e :: log) x =
      if root log x = root log e.left then root log e.right else root log x := by
  rw [root, learned]
  rfl

private theorem rootEdge (e : Reply X) (h : e ∈ log) : root log e.left = root log e.right := by
  induction h with
  | head =>
    rw [rootStep, rootStep, if_pos rfl]
    split <;> rfl
  | tail _ _ ih => rw [rootStep, rootStep, ih]

omit [DecidableEq X] in
private theorem extendPath (e : Reply X) (p : Reach (graph log) x y) :
    Reach (graph (e :: log)) x y :=
  Reach.map (f := id) (P := graph log) (Q := graph (e :: log))
    (fun _ _ _ h => h.elim (fun l => .inl (.tail e l)) (fun r => .inr (.tail e r))) p

private theorem merged (a b u v : X) :
    (if u = a then b else u) = (if v = a then b else v) ↔
      u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  constructor
  · split <;> split
    · rename_i h k
      exact fun _ => .inl (h.trans k.symm)
    · rename_i h _
      exact fun eq => .inr (.inl ⟨h, eq.symm⟩)
    · rename_i _ k
      exact fun eq => .inr (.inr ⟨eq, k⟩)
    · exact Or.inl
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [if_pos rfl]
      split <;> rfl
    · rw [if_pos rfl]
      split <;> rfl

/-- The computed partition is exactly undirected reachability, even
for inconsistent labels. -/
theorem rootIffPath (log : List (Reply X)) (x y : X) :
    root log x = root log y ↔ Reach (graph log) x y := by
  constructor
  · induction log generalizing x y with
    | nil =>
      intro eq
      change x = y at eq
      subst y
      exact Reach.refl _ _
    | cons e log ih =>
      rw [rootStep, rootStep]
      intro eq
      rcases (merged _ _ _ _).mp eq with h | ⟨l, r⟩ | ⟨l, r⟩
      · exact extendPath e (ih x y h)
      · exact (extendPath e (ih _ _ l)).trans
          ((Reach.ofStep (P := graph (e :: log)) (s := e.left) (t := e.right)
            (a := e.changed) (.inl (.head _))).trans (extendPath e (ih _ _ r.symm)))
      · exact (extendPath e (ih _ _ l)).trans
          ((Reach.ofStep (P := graph (e :: log)) (s := e.right) (t := e.left)
            (a := e.changed) (.inr (.head _))).trans (extendPath e (ih _ _ r.symm)))
  · have inv : Invariant (graph log) (fun z => root log x = root log z) := by
      intro u b v h prev
      exact prev.trans (h.elim (fun l => rootEdge ⟨u, v, b⟩ l)
        (fun r => (rootEdge ⟨v, u, b⟩ r).symm))
    exact fun p => inv.reach p rfl

private theorem combine (x u a b v : Bool) :
    ((x ^^ u) ^^ ((a ^^ u) ^^ (a ^^ b) ^^ (b ^^ v))) = (x ^^ v) := by
  cases x <;> cases u <;> cases a <;> cases b <;> cases v <;> rfl

private theorem relative (fit : Fits log f) (x : X) :
    (learned log x).2 = (f x ^^ f (root log x)) := by
  induction log generalizing x with
  | nil =>
    change false = (f x ^^ f x)
    cases f x <;> rfl
  | cons e log ih =>
    have prior : Fits log f := fun t mem => fit t (.tail e mem)
    have bit := fit e (.head _)
    rw [rootStep, learned]
    change (if root log x = root log e.left then
      (learned log x).2 ^^ ((learned log e.left).2 ^^ e.changed ^^ (learned log e.right).2)
      else (learned log x).2) = _
    split
    · rename_i same
      rw [ih prior, ih prior, ih prior, ← bit, same]
      exact combine _ _ _ _ _
    · exact ih prior _

private theorem cancel (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem answerOfPath (fit : Fits log f) (p : Reach (graph log) x y) :
    answer log x y = some (f x ^^ f y) := by
  have same := (rootIffPath _ _ _).mpr p
  rw [answer, if_pos same, relative fit, relative fit, same, cancel]

/-- Even for a key never seen, the receiver can distinguish an unsupported
comparison from a supported “no change”. -/
theorem answersIffPath (log : List (Reply X)) (x y : X) :
    (∃ b, answer log x y = some b) ↔ Reach (graph log) x y := by
  refine Iff.trans ?_ (rootIffPath _ _ _)
  constructor
  · rintro ⟨b, h⟩
    unfold answer at h
    split at h
    · assumption
    · cases h
  · exact fun eq => ⟨_, if_pos eq⟩

/-- Exactly the pairs across the two old components gain an answer when
a bridge arrives. This includes all their unasked comparisons. -/
theorem bridgeGain (e : Reply X) (separate : ¬ Reach (graph log) e.left e.right) :
    (answer log x y = none ∧ ∃ b, answer (e :: log) x y = some b) ↔
      (Reach (graph log) x e.left ∧ Reach (graph log) y e.right) ∨
      (Reach (graph log) x e.right ∧ Reach (graph log) y e.left) := by
  have ne := fun h => separate ((rootIffPath _ _ _).mp h)
  have step := (answersIffPath (e :: log) x y).trans (rootIffPath _ _ _).symm
  rw [rootStep, rootStep] at step
  have iff := step.trans (merged _ _ _ _)
  constructor
  · rintro ⟨no, yes⟩
    rcases iff.mp yes with h | ⟨l, r⟩ | ⟨l, r⟩
    · rw [answer, if_pos h] at no
      cases no
    · exact .inl ⟨(rootIffPath _ _ _).mp l, (rootIffPath _ _ _).mp r⟩
    · exact .inr ⟨(rootIffPath _ _ _).mp l, (rootIffPath _ _ _).mp r⟩
  · rintro (⟨l, r⟩ | ⟨l, r⟩)
    · have a := (rootIffPath _ _ _).mpr l
      have b := (rootIffPath _ _ _).mpr r
      exact ⟨if_neg (fun h => ne (a.symm.trans (h.trans b))), iff.mpr (.inr (.inl ⟨a, b⟩))⟩
    · have a := (rootIffPath _ _ _).mpr l
      have b := (rootIffPath _ _ _).mpr r
      exact ⟨if_neg (fun h => ne (b.symm.trans (h.symm.trans a))), iff.mpr (.inr (.inr ⟨a, b⟩))⟩

/-- The alternative is computable from any witness. Complement one entire
component, keeping every reply and reversing the proposed new answer. -/
theorem flipComponent (fit : Fits log f) (missing : answer log x y = none) :
    ∃ g, Fits log g ∧ (g x ^^ g y) = !(f x ^^ f y) := by
  have ne : root log y ≠ root log x := by
    intro h
    rw [answer, if_pos h.symm] at missing
    cases missing
  refine ⟨fun z => if root log z = root log x then !f z else f z, ?_, ?_⟩
  · intro e mem
    dsimp only
    rw [rootEdge e mem, ← fit e mem]
    split
    · cases f e.left <;> cases f e.right <;> rfl
    · rfl
  · dsimp only
    rw [if_pos rfl, if_neg ne]
    cases f x <;> cases f y <;> rfl

/-- No claim on impossible records. Among all consistent explanations,
a specific answer is forced exactly when the receiver returns it. -/
theorem answerIffAgreement (possible : ∃ f, Fits log f) (x y : X) (b : Bool) :
    answer log x y = some b ↔ ∀ f, Fits log f → (f x ^^ f y) = b := by
  constructor
  · intro h f fit
    have p := (answersIffPath _ _ _).mp ⟨b, h⟩
    exact Option.some.inj ((answerOfPath fit p).symm.trans h)
  · intro agree
    obtain ⟨f, fit⟩ := possible
    cases h : answer log x y with
    | some c =>
      have p := (answersIffPath _ _ _).mp ⟨c, h⟩
      exact h.symm.trans ((answerOfPath fit p).trans (congrArg some (agree f fit)))
    | none =>
      obtain ⟨g, same, opposite⟩ := flipComponent fit h
      rw [agree g same, agree f fit] at opposite
      cases b <;> cases opposite

private theorem joinBits (x a b y : Bool) :
    (x ^^ y) = ((x ^^ a) ^^ (a ^^ b) ^^ (y ^^ b)) := by
  cases x <;> cases a <;> cases b <;> cases y <;> rfl

/-- Both possible bits on a fresh bridge are realizable. Their contents
give opposite answers across the entire cut, using only the two old answers. -/
theorem bridgeReply (possible : ∃ f, Fits log f) (e : Reply X)
    (fresh : answer log e.left e.right = none) {l r : Bool}
    (left : answer log x e.left = some l) (right : answer log y e.right = some r) :
    (∃ g, Fits (e :: log) g) ∧ answer (e :: log) x y = some (l ^^ e.changed ^^ r) := by
  have next : ∃ g, Fits (e :: log) g := by
    obtain ⟨f, fit⟩ := possible
    have extend (g : X → Bool) (prior : Fits log g) (bit : (g e.left ^^ g e.right) = e.changed) :
        ∃ g, Fits (e :: log) g := by
      refine ⟨g, ?_⟩
      intro t mem
      cases mem with
      | head => exact bit
      | tail _ h => exact prior t h
    by_cases eq : (f e.left ^^ f e.right) = e.changed
    · exact extend _ fit eq
    · obtain ⟨g, prior, opp⟩ := flipComponent fit fresh
      refine extend g prior (opp.trans ?_)
      revert eq
      cases (f e.left ^^ f e.right) <;> cases e.changed <;> intro h <;>
        first | rfl | exact (h rfl).elim
  refine ⟨next, (answerIffAgreement next _ _ _).mpr ?_⟩
  intro g ok
  have prior : Fits log g := fun t h => ok t (.tail _ h)
  rw [joinBits (g x) (g e.left) (g e.right) (g y),
    (answerIffAgreement possible _ _ _).mp left g prior,
    (answerIffAgreement possible _ _ _).mp right g prior, ok e (.head _)]

namespace Notice

/-- The gap keys from correction-choice/NOTICE.zh.md, questions 0, 1, 7.
The first candidate at 7 has gap -1, the second gap 5, the original gap 1. -/
theorem seventh (reply : Bool) :
    let first : List (Reply Int) := [⟨-1, 5, true⟩]
    let both := (⟨5, 1, reply⟩ : Reply Int) :: first
    answer first 1 (-1) = none ∧ answer first 1 5 = none ∧
    answer both 1 (-1) = some (!reply) ∧ answer both 1 5 = some reply := by
  cases reply <;> exact ⟨rfl, rfl, rfl, rfl⟩

def strict (a b : Int) : Bool := decide (a - b > 1)

def localRule (a b : Int) : Bool :=
  if a + b = 7 then strict a b else decide (a - b > 0)

def letters (read : Int → Int → Bool) : Bool × Bool :=
  (read 2 3 ^^ read 5 0, read 6 1 ^^ read 4 3)

def alternatives (read : Int → Int → Bool) : Bool × Bool :=
  (read 5 4 ^^ read 4 5, read 5 4 ^^ read 7 2)

/-- Same letters, opposite successful choices. The local site changes
the reading of gap 1 between (4,3) and (5,4). Identifying those keys
therefore needs grounds beyond agreement on the letters. -/
theorem transferFails :
    letters strict = (true, true) ∧ letters localRule = letters strict ∧
    alternatives strict = (false, true) ∧ alternatives localRule = (true, false) ∧
    localRule 4 3 ≠ localRule 5 4 :=
  ⟨rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h⟩

end Notice

/-- Check a new reply against the *prior* record, before merging it. -/
def conflict (log : List (Reply X)) (e : Reply X) : Bool :=
  decide (answer log e.left e.right = some (!e.changed))

/-- For a feasible history, a new reply destroys feasibility exactly when
the previous evidence forced the opposite bit. This cannot identify which
key, reply, or stability assumption was at fault. -/
theorem conflictIff (possible : ∃ f, Fits log f) (e : Reply X) :
    conflict log e = true ↔ ¬ ∃ g, Fits (e :: log) g := by
  constructor
  · rintro h ⟨g, ok⟩
    have prior : Fits log g := fun t mem => ok t (.tail _ mem)
    have opp := (answerIffAgreement possible e.left e.right (!e.changed)).mp
      (of_decide_eq_true h) g prior
    rw [ok e (.head _)] at opp
    revert opp
    cases e.changed <;> intro h <;> cases h
  · intro impossible
    apply decide_eq_true
    apply (answerIffAgreement possible _ _ _).mpr
    intro g prior
    have ne : (g e.left ^^ g e.right) ≠ e.changed := by
      intro eq
      apply impossible
      refine ⟨g, ?_⟩
      intro t mem
      cases mem with
      | head => exact eq
      | tail _ h => exact prior t h
    revert ne
    cases (g e.left ^^ g e.right) <;> cases e.changed <;> intro h <;>
      first | rfl | exact (h rfl).elim

/-- Retrospective intervention only. The original run chose the second
candidate at 7 but did not request a reply. If it had, the local site's
“unchanged” would have contradicted the previous gap-based prediction. -/
theorem Notice.seventhRechecked :
    let prior : List (Reply Int) := [⟨5, 1, (Notice.letters Notice.localRule).2⟩,
      ⟨-1, 5, (Notice.letters Notice.localRule).1⟩]
    let extra : Reply Int := ⟨1, 5, (Notice.alternatives Notice.localRule).2⟩
    (∃ f, Fits prior f) ∧ answer prior 1 5 = some true ∧ extra.changed = false ∧
      conflict prior extra = true ∧ ¬ ∃ g, Fits (extra :: prior) g := by
  intro prior extra
  have possible : ∃ f, Fits prior f := by
    refine ⟨fun gap => decide (gap > 1), ?_⟩
    intro t mem
    unfold prior at mem
    cases mem with
    | head => rfl
    | tail _ mem =>
      cases mem with
      | head => rfl
      | tail _ mem => cases mem
  exact ⟨possible, (Notice.seventh true).2.2.2, rfl, rfl, (conflictIff possible extra).mp rfl⟩

end Dao.Alignment.Theory.UnaskedResponse
