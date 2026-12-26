import Dao.Core.Kernel.Unfolding
import Dao.Alignment.Theory.ReviewDepth
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.Arithmetic

set_option autoImplicit false
set_option genInjectivity false

/-!
# Unasked Responses, Standpoint Reports, Open Duties, Retry, and Scope of Service

**Main theorem.** `UnaskedResponse.bridgeGain`: Adding a reply between disconnected components settles a previously unanswered pair if and only if the pair's endpoints lie in those two components.
**Main theorem.** `StandpointReports.regroupIff`: Exact condition for regrouping participants into two reports so that every existing answer is preserved and a new participant can be included.
**Main theorem.** `OpenDuties.servesIffRanks`: Over a finite state-and-task product, a policy discharges every continuing duty if and only if there is a strictly decreasing rank function along transfers.
**Main theorem.** `Retry.deadlineIff`: Assume some fixed reading fits the log and there is at least one
**Main theorem.** `ScopeOfService.scopeIff`: Over windows of at least two days, two service scopes accept the same dispatch tables if and only if they agree on every start-port pair.

Consolidated family module combining UnaskedResponse, StandpointReports, OpenDuties, Retry, ScopeOfService.
-/

namespace Dao.Alignment.Theory.ResponseAndService

/-!
## UnaskedResponse: Can one reply settle comparisons nobody asked?

*Key result:* `bridgeGain`: Adding a reply between disconnected components settles a previously unanswered pair if and only if the pair's endpoints lie in those two components.

The record contains only pairs of keys and “changed?” bits, newest first.
Keys have decidable equality. A possible explanation assigns a stable Boolean
reading to each key. The receiver is given neither those readings nor paths
between keys. It is given the keys, the comparison law and an update rule.
This distinguishes gaining the ability to answer from inventing that rule.
-/

namespace UnaskedResponse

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

end UnaskedResponse

/-!
## StandpointReports: Can the missing participant be included again?

*Key result:* `regroupIff`: Exact condition for regrouping participants into two reports so that every existing answer is preserved and a new participant can be included.

Each participant's answers must travel together. A blank imposes no
constraint. Reports fill blanks arbitrarily, without attributing the filler
to the person. The first result is a colouring
criterion with arbitrary report labels. Then we distinguish
keeping today's grouping from changing it while preserving every answer.

In the two-report case, the input for UnaskedResponse is a complete list
of conflicts among those still present. Its bits describe report membership,
not anyone's belief. Neither the reason for an absence nor the accuracy of
an answer follows from representability.
-/

namespace StandpointReports

open Dao.Core.Kernel.Unfolding UnaskedResponse

variable {Q C : Type} {n : Nat}

abbrev Answers (Q : Type) := Q → Option Bool

def Clash (a b : Answers Q) : Prop :=
  ∃ q x y, a q = some x ∧ b q = some y ∧ x ≠ y

def Keeps (a : Answers Q) (r : Q → Bool) : Prop :=
  ∀ q x, a q = some x → r q = x

variable {a : Fin n → Answers Q} {b : Answers Q} {group : Fin n → C}

private theorem noClash {u v : Answers Q} {r : Q → Bool}
    (hu : Keeps u r) (hv : Keeps v r) : ¬ Clash u v := by
  rintro ⟨q, x, y, hx, hy, ne⟩
  exact ne ((hu q x hx).symm.trans (hv q y hy))

def Preserved (a : Fin n → Answers Q) (group : Fin n → C) : Prop :=
  ∃ report : C → Q → Bool, ∀ i, Keeps (a i) (report (group i))

def Proper (a : Fin n → Answers Q) (group : Fin n → C) : Prop :=
  ∀ i j, Clash (a i) (a j) → group i ≠ group j

/-- Each report answers yes precisely where a member recorded yes. No
enumeration of the question space or decidable test for a clash is needed. -/
theorem preservedIffProper [DecidableEq C] :
    Preserved a group ↔ Proper a group := by
  constructor
  · rintro ⟨r, keep⟩ i j clash eq
    have h := keep i
    rw [eq] at h
    exact noClash h (keep j) clash
  · intro proper
    refine ⟨fun c q => if ∀ j, group j = c → a j q ≠ some true then false else true, ?_⟩
    intro i q x hx
    cases x with
    | false =>
      apply if_pos
      intro j eq yes
      exact proper i j ⟨q, false, true, hx, yes, Bool.false_ne_true⟩ eq.symm
    | true => exact if_neg (fun no => no i rfl hx)

/-- Taking C = Fin k recovers the finite k-report criterion. -/
theorem reportingIffColourable (a : Fin n → Answers Q) (C : Type) [DecidableEq C] :
    (∃ group : Fin n → C, Preserved a group) ↔ ∃ group : Fin n → C, Proper a group :=
  ⟨fun ⟨g, h⟩ => ⟨g, preservedIffProper.mp h⟩, fun ⟨g, h⟩ => ⟨g, preservedIffProper.mpr h⟩⟩

/-- Keep all the assignments. Report entries unconstrained by them may
change. Even a silent returnee still needs a report label. -/
def Includes (a : Fin n → Answers Q) (group : Fin n → C) (b : Answers Q) : Prop :=
  ∃ (report : C → Q → Bool) (c : C),
    (∀ i, Keeps (a i) (report (group i))) ∧ Keeps b (report c)

theorem includesIff [DecidableEq C] (old : Preserved a group) :
    Includes a group b ↔ ∃ c, ∀ i, Clash (a i) b → group i ≠ c := by
  constructor
  · rintro ⟨r, c, keep, extra⟩
    refine ⟨c, fun i clash eq => ?_⟩
    have h := keep i
    rw [eq] at h
    exact noClash h extra clash
  · rintro ⟨c, free⟩
    obtain ⟨r, keep⟩ := old
    refine ⟨fun d q => if d = c then (b q).getD (r d q) else r d q, c, ?_, ?_⟩
    · intro i q x hx
      dsimp only
      split
      · rename_i eq
        cases hy : b q with
        | none => exact keep i q x hx
        | some y =>
          exact (show x = y from Decidable.byContradiction fun ne =>
            free i ⟨q, x, y, hx, hy, ne⟩ eq).symm
      · exact keep i q x hx
    · intro q x hx
      dsimp only
      rw [if_pos rfl, hx]
      rfl

/-- Every listed edge is a real disagreement. One orientation of each
disagreement suffices. Unobserved questions need not be enumerable. -/
structure Complete (a : Fin n → Answers Q) (log : List (Reply (Fin n))) : Prop where
  sound : ∀ e ∈ log, e.changed = true ∧ Clash (a e.left) (a e.right)
  cover : ∀ i j, Clash (a i) (a j) → ⟨i, j, true⟩ ∈ log ∨ ⟨j, i, true⟩ ∈ log

variable {log : List (Reply (Fin n))}

theorem twoIffFits (edges : Complete a log) (g : Fin n → Bool) :
    Preserved a g ↔ Fits log g := by
  refine preservedIffProper.trans ⟨?_, ?_⟩
  · intro proper e mem
    obtain ⟨bit, clash⟩ := edges.sound e mem
    rw [bit]
    exact (show ∀ x y : Bool, x ≠ y → (x ^^ y) = true by decide) _ _ (proper _ _ clash)
  · intro fit i j clash eq
    have impossible : ∀ x : Bool, (x ^^ x) ≠ true := by decide
    rcases edges.cover i j clash with h | h
    · have bad : (g i ^^ g j) = true := fit ⟨i, j, true⟩ h
      rw [eq] at bad
      exact impossible _ bad
    · have bad : (g j ^^ g i) = true := fit ⟨j, i, true⟩ h
      rw [eq] at bad
      exact impossible _ bad

/-- With two reports and freedom to regroup, the only obstruction is
a pair of opponents of the returnee forced apart by the old conflicts.
All opponents must fit *simultaneously* on the other report. -/
theorem regroupIff (edges : Complete a log) (old : ∃ g : Fin n → Bool, Preserved a g)
    [DecidablePred (fun i => Clash (a i) b)] :
    (∃ g : Fin n → Bool, Includes a g b) ↔
      ∀ i j, Clash (a i) b → Clash (a j) b → answer log i j ≠ some true := by
  constructor
  · rintro ⟨g, inc⟩ i j ci cj opposite
    have keep : Preserved a g := by
      obtain ⟨r, _, ok, _⟩ := inc
      exact ⟨r, ok⟩
    obtain ⟨c, avoids⟩ := (includesIff keep).mp inc
    have fit := (twoIffFits edges g).mp keep
    have diff := (answerIffAgreement ⟨g, fit⟩ i j true).mp opposite g fit
    exact (show ∀ x y z : Bool, x ≠ z → y ≠ z → (x ^^ y) ≠ true by decide)
      _ _ c (avoids i ci) (avoids j cj) diff
  · intro compatible
    obtain ⟨g, keep⟩ := old
    have fit := (twoIffFits edges g).mp keep
    -- Flip a component if some opponent there currently has the true label.
    let flip (r : Fin n) :=
      if ∀ j, Clash (a j) b → root log j = r → g j ≠ true then false else true
    let h (i : Fin n) := g i ^^ flip (root log i)
    have ok : Preserved a h := by
      apply (twoIffFits edges h).mpr
      intro e mem
      have eq := (rootIffPath log e.left e.right).mpr
        (Reach.ofStep (a := e.changed) (.inl mem))
      dsimp only [h]
      rw [eq, ← fit e mem]
      exact (show ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) by decide) _ _ _
    refine ⟨h, (includesIff ok).mpr ⟨true, ?_⟩⟩
    intro i ci
    have orient : flip (root log i) = g i := by
      unfold flip
      cases hi : g i with
      | true => exact if_neg (fun no => no i ci rfl hi)
      | false =>
        apply if_pos
        intro j cj same yes
        have diff := answerOfPath fit ((rootIffPath _ _ _).mp same)
        rw [hi, yes] at diff
        exact compatible j i cj ci diff
    dsimp only [h]
    rw [orient]
    cases g i <;> exact Bool.false_ne_true

/-! ## A strict loss of voices on a five-cycle -/

/-- Question q is answered yes at q and no at the next vertex of a ring.
Deleting a participant restricts this same table, preserving all other entries. -/
def ring (i q : Fin 5) : Option Bool :=
  if i = q then some true else if (q.val + 1) % 5 = i.val then some false else none

private def Adj (i j : Fin 5) : Prop :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

private theorem ringClash : ∀ i j, Clash (ring i) (ring j) ↔ Adj i j := by
  have only : ∀ i j q x y, ring i q = some x → ring j q = some y → x ≠ y → Adj i j := by
    unfold Adj
    decide
  have next : ∀ i j : Fin 5, (i.val + 1) % 5 = j.val → ring j i = some false := by decide
  intro i j
  constructor
  · rintro ⟨q, x, y, hx, hy, ne⟩
    exact only i j q x y hx hy ne
  · rintro (h | h)
    · exact ⟨i, true, false, if_pos rfl, next i j h, Ne.symm Bool.false_ne_true⟩
    · exact ⟨j, false, true, next j i h, if_pos rfl, Bool.false_ne_true⟩

/-- Everyone together needs three reports. Any subfamily omitting a
participant fits two, with no change in any retained answer. -/
theorem omission :
    (∃ g : Fin 5 → Fin 3, Preserved ring g) ∧
    ¬ (∃ g : Fin 5 → Bool, Preserved ring g) ∧
    ∀ {n : Nat} (family : Fin n → Fin 5) (missing : Fin 5), (∀ i, family i ≠ missing) →
      ∃ g : Fin n → Bool, Preserved (fun i => ring (family i)) g := by
  refine ⟨?_, ?_, ?_⟩
  · let group (i : Fin 5) : Fin 3 :=
      if i.val = 4 then ⟨2, by decide⟩
      else if i.val = 1 ∨ i.val = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have ok : ∀ i j, Adj i j → group i ≠ group j := by
      unfold Adj
      dsimp only [group]
      decide
    exact ⟨group, preservedIffProper.mpr fun i j h => ok i j ((ringClash i j).mp h)⟩
  · rintro ⟨g, keep⟩
    have step (i j : Fin 5) (h : Adj i j) :=
      preservedIffProper.mp keep i j ((ringClash i j).mpr h)
    let v (x : Nat) : Fin 5 := ⟨x % 5, Nat.mod_lt _ (by decide)⟩
    apply step (v 4) (v 0) (.inl (by dsimp only [v]))
    exact (show ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e = a by decide)
      (g (v 0)) (g (v 1)) (g (v 2)) (g (v 3)) (g (v 4))
      (step (v 0) (v 1) (.inl rfl)) (step (v 1) (v 2) (.inl rfl))
      (step (v 2) (v 3) (.inl rfl)) (step (v 3) (v 4) (.inl rfl))
  · intro n family missing absent
    let parity (v i : Fin 5) := decide (((i.val + 5 - v.val) % 5) % 2 = 0)
    have alt : ∀ v i j, i ≠ v → j ≠ v → Adj i j → parity v i ≠ parity v j := by
      unfold Adj
      dsimp only [parity]
      decide
    exact ⟨fun i => parity missing (family i), preservedIffProper.mpr fun i j h =>
      alt _ _ _ (absent i) (absent j) ((ringClash _ _).mp h)⟩

end StandpointReports

/-!
## OpenDuties: An open task can outlive its name

*Key result:* `servesIffRanks`: Over a finite state-and-task product, a policy discharges every continuing duty if and only if there is a strictly decreasing rank function along transfers.

States include the current environment and standards. Local names can
split, merge or disappear. The question concerns every actual continuation
of work left unfinished, not whether today's organization survives.
All states in the declared scope must be covered. A policy sees only the
given reading, which may include memory. The provenance of a continuation,
actual discharge and the acceptability of a change are external judgments.
-/

namespace OpenDuties

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteResponse Dao.Core.Kernel.Observation.Response
open Dao.Alignment.ReviewDepth

universe u v w z
variable {X : Type u}

section Paths

variable (R : X → X → Prop)

def Forever := ∃ f : Nat → X, ∀ n, R (f n) (f (n + 1))

private theorem mono : MonotoneOp (Diamond R) :=
  fun _ _ sub _ h => diamondMono sub h

variable (xs : List X) (cover : ∀ x, x ∈ xs) (edge : ∀ x y, Decidable (R x y))

include cover in
private def test : ∀ n x, Decidable (rounds (Diamond R) n x)
  | 0, _ => .isTrue True.intro
  | n + 1, x =>
    letI : ∀ y, Decidable (R x y) := edge x
    letI : ∀ y, Decidable (rounds (Diamond R) n y) := test n
    match findOrRefute (fun y => R x y ∧ rounds (Diamond R) n y) xs with
    | .inl hit => .isTrue ⟨hit.val, hit.property.2⟩
    | .inr no => .isFalse fun ⟨y, h⟩ => no.down y (cover y) h

/- A finite search turns the coinductive witness into an actual endless
sequence. This does not appeal to dependent choice. -/
include cover edge in
private theorem foreverOfDelay (x : X) (h : rounds (Diamond R) xs.length x) :
    Forever R := by
  let d := test R xs cover edge
  have next : ∀ s, rounds (Diamond R) xs.length s →
      ∃ t, R s t ∧ rounds (Diamond R) xs.length t := by
    intro s hs
    have fixed := gfpIffRounds (mono R) xs cover
    obtain ⟨t, st, ht⟩ := gfpPostfixed (mono R) s ((fixed s).mpr hs)
    exact ⟨t, st, (fixed t).mp ht⟩
  let P := fun s t => R s t ∧ rounds (Diamond R) xs.length t
  letI : ∀ s t, Decidable (R s t) := edge
  letI : ∀ t, Decidable (rounds (Diamond R) xs.length t) := d xs.length
  let choose (s : X) := findOrRefute (P s) xs
  let move (s : X) := match choose s with
    | .inl hit => hit.val
    | .inr _ => s
  have good (s) (hs : rounds (Diamond R) xs.length s) : P s (move s) := by
    unfold move
    cases choose s with
    | inl hit => exact hit.property.2
    | inr no =>
      obtain ⟨t, ok⟩ := next s hs
      exact (no.down t (cover t) ok).elim
  let f (n : Nat) := Nat.rec (motive := fun _ => X) x (fun _ y => move y) n
  have stays (n) : rounds (Diamond R) xs.length (f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact (good _ ih).2
  exact ⟨f, fun n => (good _ (stays n)).1⟩

private def depth (d : ∀ n x, Decidable (rounds (Diamond R) n x)) (x : X) : Nat → Nat
  | 0 => 0
  | n + 1 => @ite _ (rounds (Diamond R) (n + 1) x) (d _ _) (n + 1) (depth d x n)

private theorem depthSpec (d : ∀ n x, Decidable (rounds (Diamond R) n x)) (x : X) (n : Nat) :
    depth R d x n ≤ n ∧ rounds (Diamond R) (depth R d x n) x ∧
    ∀ k, k ≤ n → rounds (Diamond R) k x → k ≤ depth R d x n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, True.intro, fun _ le _ => le⟩
  | succ n ih =>
    rw [depth]
    cases d (n+1) x with
    | isTrue yes => exact ⟨Nat.le_refl _, yes, fun _ le _ => le⟩
    | isFalse no =>
      refine ⟨Nat.le_succ_of_le ih.1, ih.2.1, ?_⟩
      intro k le ok
      cases Nat.eq_or_lt_of_le le with
      | inl eq => exact (no (eq ▸ ok)).elim
      | inr lt => exact ih.2.2 k (Nat.le_of_lt_succ lt) ok

/- A finite upper bound on the rank suffices. It counts transfers,
not all events in the system. -/
include cover edge in
theorem ranksOfStopping (stop : ¬ Forever R) :
    ∃ h : X → Nat, (∀ x, h x < xs.length) ∧ ∀ x y, R x y → h y < h x := by
  let d := test R xs cover edge
  let h := fun x => depth R d x xs.length
  have bound (x) : h x < xs.length := by
    obtain ⟨le, path, _⟩ := depthSpec R d x xs.length
    rcases Nat.eq_or_lt_of_le le with e | lt
    · exact (stop (foreverOfDelay R xs cover edge x (e ▸ path))).elim
    · exact lt
  refine ⟨h, bound, fun x y xy => ?_⟩
  exact (depthSpec R d x xs.length).2.2 (h y + 1) (bound y)
    ⟨y, xy, (depthSpec R d y xs.length).2.1⟩

theorem stopsOfRanks (h : X → Nat) (down : ∀ x y, R x y → h y < h x) :
    ¬ Forever R := by
  rintro ⟨f, step⟩
  have drop (k n : Nat) : h (f (n+k)) + k ≤ h (f n) := by
    induction k generalizing n with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [Nat.add_succ n k, ← Nat.succ_add n k]
      exact Nat.le_trans (Nat.succ_le_succ (ih (n+1))) (down _ _ (step n))
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_left _ _) (drop (h (f 0)+1) 0))

end Paths

variable {S : Type u} {A : Type v} {I : Type w} {O : Type z}

/-- `pending` is local to a state. A new task may even reuse the same
name. Only a continuation in `carry` represents unfinished old work. -/
structure World (S : Type u) (A : Type v) (I : Type w) where
  moves : Process S A
  acceptable : S → A → S → Prop
  pending : S → I → Prop
  finished : S → I → A → S → Prop
  carry : S → I → A → S → I → Prop

variable (W : World S A I)

/-- Each old task must be finished or represented by at least one live heir.
All its heirs must be live, and no part may continue after completion. -/
def sound (s : S) (a : A) : Prop :=
  Enabled W.moves s a ∧ ∀ t, W.moves.step s a t →
    W.acceptable s a t ∧ ∀ i, W.pending s i →
      (W.finished s i a t ∨ ∃ j, W.carry s i a t j) ∧
      ∀ j, W.carry s i a t j → W.pending t j ∧ ¬ W.finished s i a t

def inherits (s : S) (i : I) (a : A) (t : S) (j : I) : Prop :=
  W.pending s i ∧ W.moves.step s a t ∧ W.carry s i a t j

def transfer (play : S → A) (x y : S × I) : Prop :=
  inherits W x.1 x.2 (play x.1) y.1 y.2

def serves (play : S → A) : Prop :=
  (∀ s, sound W s (play s)) ∧ ¬ Forever (transfer W play)

def advances (rank : S × I → Nat) (s : S) (a : A) : Prop :=
  sound W s a ∧ ∀ i t j, inherits W s i a t j → rank (t,j) < rank (s,i)

/-- A single decreasing rank concerns the task being carried, not the world.
The world can return to the same state with newly arrived work. -/
theorem servesIffRanks (nodes : List (S × I)) (cover : ∀ x, x ∈ nodes)
    (play : S → A) (edge : ∀ x y, Decidable (transfer W play x y)) :
    serves W play ↔ ∃ rank : S × I → Nat, (∀ x, rank x < nodes.length) ∧
      ∀ s, advances W rank s (play s) := by
  constructor
  · rintro ⟨ok, stop⟩
    obtain ⟨rank, bound, down⟩ := ranksOfStopping _ nodes cover edge stop
    exact ⟨rank, bound, fun s => ⟨ok s, fun i t j move => down (s,i) (t,j) move⟩⟩
  · rintro ⟨rank, _, ok⟩
    exact ⟨fun s => (ok s).1, stopsOfRanks _ rank fun x y h => (ok x.1).2 _ _ _ h⟩

/-- Which readings support one policy across changing participants and standards?
For *one* choice of ranks, every conflicting family of rows must be split.
The ranks are certificates, never additional observations supplied to the policy. -/
theorem signalIff [DecidableEq O] (see : S → O)
    (nodes : List (S × I)) (allNodes : ∀ x, x ∈ nodes)
    (states : List S) (allStates : ∀ s, s ∈ states)
    (menu : List A) (full : ∀ a, a ∈ menu)
    (edge : ∀ s i a t j, Decidable (inherits W s i a t j))
    (ok : ∀ rank s a, Decidable (advances W rank s a)) :
    (∃ policy : O → A, serves W (fun s => policy (see s))) ↔
      ∃ rank : S × I → Nat, (∀ x, rank x < nodes.length) ∧
        Nonempty (O → A) ∧ SplitsAll states menu (advances W rank) see := by
  have each (rank) : Shared (fun _ => True) see (advances W rank) ↔
      Nonempty (O → A) ∧ SplitsAll states menu (advances W rank) see := by
    letI := ok rank
    exact sharedIff (fun s => ⟨fun _ => allStates s, fun _ => True.intro⟩)
      (fromFullMenu (fun _ a _ _ => full a))
  have decide (f : S → A) (x y : S × I) : Decidable (transfer W f x y) :=
    edge _ _ _ _ _
  constructor
  · rintro ⟨policy, works⟩
    obtain ⟨r, bound, localOk⟩ := (servesIffRanks W nodes allNodes _ (decide _)).mp works
    exact ⟨r, bound, (each r).mp ⟨policy, fun s _ => localOk s⟩⟩
  · rintro ⟨r, bound, split⟩
    obtain ⟨policy, localOk⟩ := (each r).mpr split
    exact ⟨policy, (servesIffRanks W nodes allNodes _ (decide _)).mpr
      ⟨r, bound, fun s => localOk s True.intro⟩⟩

namespace Ports

/- A dispatcher can serve either port. There is one outstanding request
at s. If passed over, it can reappear under either name t tomorrow.
If served, the outstanding request tomorrow is new. The two local jobs
are both real. Only the outstanding one is tracked in this example. -/
def ports : World Bool Bool Bool where
  moves := ⟨fun _ _ _ => True⟩
  acceptable := fun _ _ _ => True
  pending := fun s i => i = s
  finished := fun _ i a _ => a = i
  carry := fun _ i a t j => a ≠ i ∧ j = t

theorem soundAny (s a : Bool) : sound ports s a := by
  refine ⟨⟨s, True.intro⟩, fun t _ => ⟨True.intro, fun i _ => ⟨?_, ?_⟩⟩⟩
  · by_cases eq : a = i
    · exact Or.inl eq
    · exact Or.inr ⟨t, eq, rfl⟩
  · exact fun _ h => ⟨h.2, h.1⟩

/-- Even changing the priority by an arbitrary calendar does not help
against all transfers. The same old request can always be passed over. -/
theorem anyCalendar (dispatch : Nat → Bool) :
    ∃ s : Nat → Bool, ∀ n, inherits ports (s n) (s n) (dispatch n) (s (n+1)) (s (n+1)) := by
  have h (b : Bool) : b ≠ !b := by cases b <;> intro eq <;> cases eq
  exact ⟨fun n => !(dispatch n), fun n => ⟨rfl, True.intro, h _, rfl⟩⟩

theorem servesIff (play : Bool → Bool) :
    serves ports play ↔ ∀ s, play s = s := by
  constructor
  · intro ok s
    by_cases h : play s = s
    · exact h
    · exact (ok.2 ⟨fun _ => (s,s), fun _ => ⟨rfl, True.intro, h, rfl⟩⟩).elim
  · intro known
    refine ⟨fun s => soundAny _ _, ?_⟩
    rintro ⟨f, path⟩
    have h := path 0
    exact h.2.2.1 ((known _).trans (Eq.symm h.1))

theorem portsIff [DecidableEq O] (see : Bool → O) :
    (∃ policy : O → Bool, serves ports (fun s => policy (see s))) ↔ see false ≠ see true := by
  constructor
  · rintro ⟨policy, ok⟩ same
    have h := (servesIff _).mp ok
    have eq := (h false).symm.trans ((congrArg policy same).trans (h true))
    cases eq
  · intro ne
    refine ⟨fun o => if see false = o then false else true, (servesIff _).mpr ?_⟩
    intro s
    cases s
    · exact if_pos rfl
    · exact if_neg ne

end Ports

/- Beyond a finite scope, an unfinished job may take arbitrarily many
steps even from one fixed starting point. Its first transfer chooses
a finite waiting time. Every subsequent transfer counts down. -/
namespace Unbounded

/-- The root is 0. A node k+1 has k transfers left. -/
def waitStep (x y : Nat) : Prop :=
  ∃ m, y = m + 1 ∧ (x = 0 ∨ x = m + 2)

theorem finiteStillMatters :
    ¬ Forever waitStep ∧ ¬ ∃ rank : Nat → Nat, ∀ x y, waitStep x y → rank y < rank x := by
  constructor
  · rintro ⟨f, step⟩
    have ends (m k : Nat) (atTime : f k = m+1) : False := by
      induction m generalizing k with
      | zero =>
        obtain ⟨r, _, h⟩ := step k
        cases h with
        | inl h => exact Nat.noConfusion (atTime.symm.trans h)
        | inr h => exact Nat.noConfusion (Nat.succ.inj (atTime.symm.trans h))
      | succ m ih =>
        obtain ⟨r, eq, h⟩ := step k
        cases h with
        | inl h => exact Nat.noConfusion (atTime.symm.trans h)
        | inr h => exact ih (k+1) (eq.trans (Nat.succ.inj (h.symm.trans atTime)))
    obtain ⟨m, eq, _⟩ := step 0
    exact ends m 1 eq
  · rintro ⟨rank, down⟩
    have lb (n : Nat) : n ≤ rank (n+1) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.lt_of_le_of_lt ih (down (n+2) (n+1) ⟨n, rfl, Or.inr rfl⟩)
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (lb (rank 0))
      (down 0 _ ⟨rank 0, rfl, Or.inl rfl⟩))

end Unbounded

end OpenDuties

/-!
## Retry: How many chances before a request can be served without knowing the code?

Two labels are shown each day. The outstanding request is at port 0 if
the labels have the same hidden reading and port 1 otherwise. The labels may
change arbitrarily. Their reading is fixed but unknown. The dispatcher gets
the earlier comparison log, the pairs shown so far and NO outcome reports.
A miss leaves the request pending. First ask for one service, then for
a service in every window even when the arrival date is unknown.

*Key result:* `deadlineIff`: Assume some fixed reading fits the log and there is at least one
label. A plan can guarantee a service by the nth dispatch exactly when the log does not leave
n + 1 labels in pairwise separate components. `everyWindowIff` gives the same condition for
every window, whatever the arrival day.

An unresolved comparison can cost a day. Each actual miss on such a pair
joins two previously separate components on the hypothetical branch where
the very same request is still outstanding.
-/

namespace Retry

open UnaskedResponse OpenDuties

variable {X : Type}

/-- History in chronological order. No outcome bit is supplied here. -/
abbrev Plan (X : Type) := List (X × X) → X → X → Bool

def afterPair (p : Plan X) (x y : X) : Plan X :=
  fun history => p ((x, y) :: history)

/-- One missed dispatch is exactly a transfer in the port example,
whatever the next port is. -/
theorem passedOver (s a t : Bool) :
    inherits Ports.ports s s a t t ↔ a ≠ s :=
  ⟨fun h => h.2.2.1, fun h => ⟨rfl, True.intro, h, rfl⟩⟩

def Misses (f : X → Bool) : Nat → Plan X → Prop
  | 0, _ => True
  | n+1, p => ∃ x y, p [] x y ≠ (f x ^^ f y) ∧ Misses f n (afterPair p x y)

variable [DecidableEq X] {log : List (Reply X)}

/-- n+1 different components. Repeated occurrences of one label do not count. -/
def Apart (log : List (Reply X)) (n : Nat) : Prop :=
  ∃ u : Nat → X, ∀ i j, i < j → j ≤ n → root log (u i) ≠ root log (u j)

private theorem liftApart {n : Nat} (e : Reply X)
    (ne : root log e.left ≠ root log e.right) (h : Apart (e :: log) n) :
    Apart log (n+1) := by
  obtain ⟨u, apart⟩ := h
  let v := fun i => if root log (u i) = root log e.left then e.right else u i
  have same (i) : root log (v i) = root (e :: log) (u i) := by
    rw [rootStep]
    unfold v
    split <;> rfl
  refine ⟨fun i => Nat.casesOn (motive := fun _ => X) i e.left v, ?_⟩
  intro i j lt le
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ j =>
    cases i with
    | zero =>
      change root log e.left ≠ root log (v j)
      unfold v
      split
      · exact ne
      · exact Ne.symm (by assumption)
    | succ i =>
      change root log (v i) ≠ root log (v j)
      rw [same, same]
      exact apart i j (Nat.lt_of_succ_lt_succ lt) (Nat.le_of_succ_le_succ le)

/-- A guess is only a planning assumption. If we guess 'same' and the
old request is still pending, the comparison must have been 'different'.
There is no claim that this has actually been observed. -/
def retry (log : List (Reply X)) : Plan X
  | [], x, y => (answer log x y).getD false
  | (x,y) :: rest, a, b => retry (⟨x,y,true⟩ :: log) rest a b

theorem costOfMissing (f : X → Bool) (fit : Fits log f) (n : Nat)
    (miss : Misses f n (retry log)) (key : X) : Apart log n := by
  induction n generalizing log with
  | zero =>
    exact ⟨fun _ => key, fun _ _ lt le => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))⟩
  | succ n ih =>
    obtain ⟨x, y, wrong, later⟩ := miss
    have ne : root log x ≠ root log y := by
      intro eq
      have hit := answerOfPath fit ((rootIffPath log x y).mp eq)
      apply wrong
      exact congrArg (fun o : Option Bool => o.getD false) hit
    have bit : (f x ^^ f y) = true := by
      have none : answer log x y = Option.none := if_neg ne
      have wrong : false ≠ (f x ^^ f y) :=
        fun eq => wrong ((congrArg (fun o : Option Bool => o.getD false) none).trans eq)
      cases eq : (f x ^^ f y) with
      | false => exact (wrong eq.symm).elim
      | true => rfl
    let e : Reply X := ⟨x, y, true⟩
    have more : Fits (e :: log) f := by
      intro t mem
      cases mem with
      | head => exact bit
      | tail _ m => exact fit t m
    exact liftApart e ne (ih more later)

/-- The adversary may choose pairs in response to the plan. A single
reading, fixed for the entire history, suffices to witness all the misses. -/
theorem forceMisses (possible : ∃ f, Fits log f) (n : Nat) (apart : Apart log n)
    (p : Plan X) : ∃ f, Fits log f ∧ Misses f n p := by
  induction n generalizing log p with
  | zero =>
    obtain ⟨f, fit⟩ := possible
    exact ⟨f, fit, True.intro⟩
  | succ n ih =>
    obtain ⟨u, sep⟩ := apart
    let e : Reply X := ⟨u 0, u 1, !(p [] (u 0) (u 1))⟩
    have fresh : answer log (u 0) (u 1) = none :=
      if_neg (sep 0 1 (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.zero_le _)))
    have self (x : X) : ∃ b, answer log x x = some b :=
      ⟨_, if_pos rfl⟩
    obtain ⟨_, left⟩ := self (u 0)
    obtain ⟨_, right⟩ := self (u 1)
    have more := (bridgeReply possible e fresh left right).1
    have kept (i) (le : i ≤ n) : root (e :: log) (u (i+1)) = root log (u (i+1)) := by
      rw [rootStep]
      exact if_neg (Ne.symm (sep 0 _ (Nat.zero_lt_succ i) (Nat.succ_le_succ le)))
    have tail : Apart (e :: log) n := by
      refine ⟨fun i => u (i+1), fun i j lt le => ?_⟩
      rw [kept i (Nat.le_trans (Nat.le_of_lt lt) le), kept j le]
      exact sep _ _ (Nat.succ_lt_succ lt) (Nat.succ_le_succ le)
    obtain ⟨g, fit, misses⟩ := ih more tail (afterPair p (u 0) (u 1))
    refine ⟨g, fun t mem => fit t (.tail _ mem), u 0, u 1, ?_, misses⟩
    have h : (g (u 0) ^^ g (u 1)) = !(p [] (u 0) (u 1)) := fit e (.head _)
    rw [h]
    cases p [] (u 0) (u 1) <;> intro he <;> cases he

/-- With at least one key, service by the nth dispatch can be guaranteed
iff there are no n+1 separate components. No finiteness assumption on X. -/
theorem deadlineIff (possible : ∃ f, Fits log f) (key : X) (n : Nat) :
    (∃ p, ∀ f, Fits log f → ¬ Misses f n p) ↔ ¬ Apart log n := by
  constructor
  · rintro ⟨p, safe⟩ apart
    obtain ⟨f, fit, missed⟩ := forceMisses possible n apart p
    exact safe f fit missed
  · exact fun bound => ⟨retry log, fun f fit miss => bound (costOfMissing f fit n miss key)⟩

/-- Remove stability. Even on the very same pair, a sequence of readings
each consistent with the initial record can defeat any sequence of choices. -/
theorem changing (possible : ∃ f, Fits log f) {x y : X} (unknown : answer log x y = none)
    (dispatch : Nat → Bool) :
    ∃ laws : Nat → X → Bool, (∀ n, Fits log (laws n)) ∧
      ∀ n, inherits Ports.ports (laws n x ^^ laws n y) (laws n x ^^ laws n y) (dispatch n)
        (laws (n+1) x ^^ laws (n+1) y) (laws (n+1) x ^^ laws (n+1) y) := by
  obtain ⟨f, fit⟩ := possible
  obtain ⟨g, other, flip⟩ := flipComponent fit unknown
  let laws := fun n => if dispatch n = (f x ^^ f y) then g else f
  refine ⟨laws, fun n => ?_, fun n => (passedOver _ _ _).mpr ?_⟩
  · unfold laws
    split
    · exact other
    · exact fit
  · unfold laws
    split
    · rename_i eq
      rw [eq, flip]
      cases f x ^^ f y <;> intro h <;> cases h
    · assumption

/-- An added edge can merge at most two components. Among n+2 old
representatives, reserve the last as a substitute for the left endpoint. -/
private theorem atMostOne (e : Reply X) {n : Nat} (h : Apart log (n+1)) :
    Apart (e :: log) n := by
  obtain ⟨u, sep⟩ := h
  let v := fun i => if root log (u i) = root log e.left then u (n+1) else u i
  have last (i) (le : i ≤ n) : root log (u i) ≠ root log (u (n+1)) :=
    sep _ _ (Nat.lt_succ_of_le le) (Nat.le_refl _)
  have same (i) (le : i ≤ n) : root (e :: log) (v i) = root log (v i) := by
    rw [rootStep]
    apply if_neg
    unfold v
    split
    · rename_i eq
      exact fun h => last i le (eq.trans h.symm)
    · assumption
  refine ⟨v, fun i j lt le => ?_⟩
  have small := Nat.le_trans (Nat.le_of_lt lt) le
  have diff := sep i j lt (Nat.le_succ_of_le le)
  rw [same i small, same j le]
  unfold v
  split <;> split
  · rename_i hi hj
    exact (diff (hi.trans hj.symm)).elim
  · exact Ne.symm (last j le)
  · exact last i small
  · exact diff

/-- With a finite deadline, one truthful reply across a gap saves exactly
one dispatch in the worst case. If spending a day to get it precludes a dispatch that day,
there is no gain in the guarantee for this one request. -/
theorem oneDay (possible : ∃ f, Fits log f) (e : Reply X)
    (fresh : answer log e.left e.right = none) (n : Nat) :
    (∃ p, ∀ f, Fits (e :: log) f → ¬ Misses f n p) ↔
      (∃ p, ∀ f, Fits log f → ¬ Misses f (n+1) p) := by
  have self (x : X) : ∃ b, answer log x x = some b := ⟨_, if_pos rfl⟩
  obtain ⟨_, left⟩ := self e.left
  obtain ⟨_, right⟩ := self e.right
  have more := (bridgeReply possible e fresh left right).1
  have ne : root log e.left ≠ root log e.right := by
    intro eq
    have yes : answer log e.left e.right = some
        ((learned log e.left).2 ^^ (learned log e.right).2) := if_pos eq
    cases yes.symm.trans fresh
  exact (deadlineIff more e.left n).trans (Iff.trans
    ⟨fun small bad => small (atMostOne e bad), fun small bad => small (liftApart e ne bad)⟩
    (deadlineIff possible e.left (n+1)).symm)

/-! The first request can be served and the next starved. With an empty
record, show the very same two distinct keys every day. If they have equal
readings, retry dispatches correctly on day one and incorrectly forever.
Start a hypothesis for *each* possible arrival date, newest first. -/

abbrev Memory (X : Type) := List (List (Reply X))

def choose (x y : X) : Memory X → Bool
  | [] => false
  | h :: rest => (answer h x y).getD (choose x y rest)

def advance (log : List (Reply X)) (mem : Memory X) (x y : X) : Memory X :=
  let e : Reply X := ⟨x, y, !(choose x y (log :: mem))⟩
  (log :: mem).map (fun t => e :: t)

def rolling (log : List (Reply X)) (mem : Memory X) : Plan X
  | [], x, y => choose x y (log :: mem)
  | (x,y) :: rest, a, b => rolling log (advance log mem x y) rest a b

/-- Up to and including this possible arrival, all hypothetical misses
in the more recent suffixes were real. Older hypotheses may be false. -/
private inductive Through (f : X → Bool) (target : List (Reply X)) : Memory X → Prop where
  | here {rest} : Through f target (target :: rest)
  | later {t rest} : Fits t f → Through f target rest → Through f target (t :: rest)

variable {f : X → Bool} {target : List (Reply X)} {mem : Memory X}

omit [DecidableEq X] in
private theorem fitsMore (fit : Fits target f) (e : Reply X)
    (bit : (f e.left ^^ f e.right) = e.changed) : Fits (e :: target) f := by
  intro r m
  cases m with
  | head => exact bit
  | tail _ old => exact fit r old

omit [DecidableEq X] in
private theorem Through.advance (through : Through f target mem)
    (e : Reply X) (bit : (f e.left ^^ f e.right) = e.changed) :
    Through f (e :: target) (mem.map (fun t => e :: t)) := by
  induction through with
  | here => exact .here
  | later old _ ih => exact .later (fitsMore old e bit) ih

private theorem chosen (fit : Fits target f) (through : Through f target mem)
    (x y : X) (eq : root target x = root target y) : choose x y mem = (f x ^^ f y) := by
  induction through with
  | @here rest =>
    exact congrArg (fun o : Option Bool => o.getD (choose x y rest))
      (answerOfPath fit ((rootIffPath _ _ _).mp eq))
  | @later t rest old _ ih =>
    change (answer t x y).getD (choose x y rest) = _
    cases h : answer t x y with
    | none => exact ih
    | some b => exact ((answerIffAgreement ⟨f, old⟩ x y b).mp h f old).symm

private theorem windowCost (fit : Fits log f) (actual : Fits target f)
    (through : Through f target (log :: mem)) (key : X) (n : Nat)
    (miss : Misses f n (rolling log mem)) : Apart target n := by
  induction n generalizing mem target with
  | zero =>
    exact ⟨fun _ => key, fun _ _ lt le => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))⟩
  | succ n ih =>
    obtain ⟨x, y, wrong, later⟩ := miss
    have ne : root target x ≠ root target y := fun h => wrong (chosen actual through x y h)
    let e : Reply X := ⟨x, y, !(choose x y (log :: mem))⟩
    have bit : (f e.left ^^ f e.right) = e.changed := by
      change choose x y (log :: mem) ≠ (f x ^^ f y) at wrong
      change (f x ^^ f y) = !(choose x y (log :: mem))
      revert wrong
      cases choose x y (log :: mem) <;> cases f x ^^ f y <;> intro h <;>
        first | rfl | exact (h rfl).elim
    have next : Through f (e :: target) (log :: advance log mem x y) :=
      .later fit (through.advance e bit)
    exact liftApart e ne (ih (fitsMore actual e bit) next later)

def resume (p : Plan X) (history : List (X × X)) : Plan X :=
  fun tail => p (history ++ tail)

private theorem resumed (log : List (Reply X)) (history : List (X × X)) (mem : Memory X) :
    ∃ state, resume (rolling log mem) history = rolling log state := by
  induction history generalizing mem with
  | nil => exact ⟨mem, rfl⟩
  | cons item rest ih =>
    obtain ⟨x,y⟩ := item
    exact ih (advance log mem x y)

/-- Every window, with the same deadline as the first one. A request may
start after any history. The policy never observes that starting date,
the outcome of a dispatch, or which of its hypotheses is true. -/
theorem everyWindowIff (possible : ∃ f, Fits log f) (key : X) (n : Nat) :
    (∃ p : Plan X, ∀ past f, Fits log f → ¬ Misses f n (resume p past)) ↔ ¬ Apart log n := by
  constructor
  · rintro ⟨p, safe⟩
    exact (deadlineIff possible key n).mp ⟨p, safe []⟩
  · intro bound
    refine ⟨rolling log [], fun past f fit => ?_⟩
    obtain ⟨state, eq⟩ := resumed log past []
    rw [eq]
    exact fun miss => bound (windowCost fit fit (.here (rest := state)) key n miss)

/-- Repeated labels at the original point of failure. Under equal readings
the first policy serves on day one, then passes over the second request forever.
The second policy already returns to port 0 on the third day. -/
theorem secondRequest :
    let pair := (false, true)
    retry [] [] false true = false ∧
    (∀ n, retry [] (List.replicate (n+1) pair) false true = true) ∧
    rolling [] [] [] false true = false ∧
    rolling [] [] [pair] false true = true ∧
    rolling [] [] [pair, pair] false true = false := by
  intro pair
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  let e : Reply Bool := ⟨false, true, true⟩
  have again (n : Nat) (l : List (Reply Bool)) (fit : Fits l id) :
      retry l (List.replicate (n+1) pair) false true = true := by
    induction n generalizing l with
    | zero =>
      have yes : answer (e :: l) false true = some true :=
        answerOfPath (fitsMore fit e rfl)
          (Dao.Core.Kernel.Unfolding.Reach.ofStep (a := true) (Or.inl (.head _)))
      change (answer (e :: l) false true).getD false = true
      rw [yes]
      rfl
    | succ n ih =>
      rw [List.replicate_succ]
      exact ih _ (fitsMore fit e rfl)
  exact fun n => again n [] fun _ h => nomatch h

end Retry

/-!
## ScopeOfService: What changed when a later arrival began to count?

*Key result:* `scopeIff`: Over windows of at least two days, two service scopes accept the same dispatch tables if and only if they agree on every start-port pair.

One dispatch per day to one of two ports. A request stays at that port.
The test is per possible request, with no competition for capacity. In
Retry this is the special case of the same two labels on every day.
Time is zero-based and unbounded. A finite week tests only full windows.

The effective scope of a guarantee is the set of (start, port) pairs
that may count. It can change either because an agent cares about a new
party or because its picture of what can happen has changed.
-/

namespace ScopeOfService

open Dao.Core.Kernel.Arithmetic

abbrev Table := Nat → Bool
abbrev Scope := Nat → Bool → Prop

def hit (d : Nat) (p : Table) (s : Nat) (b : Bool) : Prop :=
  ∃ t, s ≤ t ∧ t < s + d ∧ p t = b

def accepts (d : Nat) (C : Scope) (p : Table) : Prop :=
  ∀ s b, C s b → hit d p s b

private def alternate (b : Bool) : Table
  | 0 => b
  | t + 1 => !(alternate b t)

private theorem opposite (x b : Bool) : x ≠ b → (!x) = b := by
  cases x <;> cases b <;> intro h <;> first | rfl | exact (h rfl).elim

private theorem nextTwo {d : Nat} (days : 2 ≤ d) (p : Table) (s : Nat)
    (flip : p (s + 1) = !(p s)) (b : Bool) : hit d p s b := by
  have enough : s + 1 < s + d := Nat.add_le_add_left days s
  by_cases eq : p s = b
  · exact ⟨s, Nat.le_refl _, Nat.lt_trans (Nat.lt_succ_self _) enough, eq⟩
  · exact ⟨s+1, Nat.le_succ _, enough, flip.trans (opposite _ _ eq)⟩

/-- Skip exactly one request, the one at port b on the first day.
After d dispatches the route alternates, starting with b. -/
private def firstGap (d : Nat) (b : Bool) (t : Nat) :=
  if t < d then !b else alternate b (t - d)

private theorem firstGapSpec {d : Nat} (days : 2 ≤ d) (b : Bool) (s : Nat) (a : Bool) :
    hit d (firstGap d b) s a ↔ s ≠ 0 ∨ a ≠ b := by
  constructor
  · rintro ⟨t, _, lt, eq⟩
    by_cases zero : s = 0
    · apply Or.inr
      intro same
      rw [zero, Nat.zero_add] at lt
      have no : (!b) ≠ b := by cases b <;> intro h <;> cases h
      exact no ((if_pos lt).symm.trans (eq.trans same))
    · exact Or.inl zero
  · intro diff
    by_cases early : s < d
    · by_cases same : a = b
      · have pos : 0 < s := Nat.pos_of_ne_zero (diff.resolve_right (fun h => h same))
        have later : d < s + d := by
          have h := Nat.add_lt_add_right pos d
          rw [Nat.zero_add] at h
          exact h
        refine ⟨d, Nat.le_of_lt early, later, ?_⟩
        rw [firstGap, if_neg (Nat.lt_irrefl d), Nat.sub_self]
        exact same.symm
      · refine ⟨s, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) days), ?_⟩
        exact (if_pos early).trans (opposite _ _ (Ne.symm same))
    · apply nextTwo days
      have late := Nat.le_of_not_lt early
      obtain ⟨k, sum⟩ := existsAddOfLe late
      have sub : s+1-d = (s-d)+1 := by
        rw [sum, Nat.add_right_comm k d 1, addSubCancel, addSubCancel]
      rw [firstGap, if_neg (Nat.not_lt_of_ge (Nat.le_succ_of_le late)),
        firstGap, if_neg early, sub]
      rfl

/-- Put a dispatch opposite the old first one immediately before the table.
No earlier window fails when we move the gap one day to the right. -/
private def shift (p : Table) : Table
  | 0 => !(p 0)
  | s + 1 => p s

private theorem laterHit (p : Table) (d s : Nat) (b : Bool) :
    hit d (shift p) (s+1) b ↔ hit d p s b := by
  rw [hit, Nat.succ_add]
  constructor
  · rintro ⟨t, le, lt, eq⟩
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ t => exact ⟨t, Nat.le_of_succ_le_succ le, Nat.lt_of_succ_lt_succ lt, eq⟩
  · rintro ⟨t, le, lt, eq⟩
    exact ⟨t+1, Nat.succ_le_succ le, Nat.succ_lt_succ lt, eq⟩

def gap (d : Nat) (b : Bool) : Nat → Table
  | 0 => firstGap d b
  | m+1 => shift (gap d b m)

/-- One route serves every possible arrival within d days except the
specified joint case. It is independent of the scope being tested. -/
theorem gapSpec {d : Nat} (days : 2 ≤ d) (b : Bool) (m s : Nat) (a : Bool) :
    hit d (gap d b m) s a ↔ s ≠ m ∨ a ≠ b := by
  induction m generalizing s with
  | zero => exact firstGapSpec days b s a
  | succ m ih =>
    cases s with
    | zero =>
      refine ⟨fun _ => .inl (fun eq => Nat.noConfusion eq), fun _ => ?_⟩
      apply nextTwo days
      change gap d b m 0 = !(!(gap d b m 0))
      cases gap d b m 0 <;> rfl
    | succ s =>
      refine (laterHit (gap d b m) d s a).trans ((ih s).trans ?_)
      exact ⟨fun h => h.imp_left fun ne eq => ne (Nat.succ.inj eq),
        fun h => h.imp_left fun ne eq => ne (congrArg Nat.succ eq)⟩

variable {d : Nat}

/-- Acceptance of this route is a negative test for a single joint case.
This avoids any decidability assumption on the scope. -/
theorem probe (days : 2 ≤ d) (C : Scope) (m : Nat) (b : Bool) :
    accepts d C (gap d b m) ↔ ¬ C m b := by
  constructor
  · intro ok member
    rcases (gapSpec days b m m b).mp (ok m b member) with h | h <;> exact h rfl
  · intro notIn s a member
    apply (gapSpec days b m s a).mpr
    by_cases st : s = m
    · exact Or.inr fun eq => notIn (st ▸ eq ▸ member)
    · exact Or.inl st

/-- The freedom to *try* a particular route matters. Marking all arrivals
except one as mandatory requires a test that isolates that one case. -/
def isolates (d : Nat) (p : Table) (m : Nat) (b : Bool) : Prop :=
  ¬ hit d p m b ∧ ∀ s a, s ≠ m ∨ a ≠ b → hit d p s a

def separates (d : Nat) (allowed : Table → Prop) : Prop :=
  ∀ C D : Scope, ∀ m b, ¬ C m b → D m b →
    ∃ p, allowed p ∧ accepts d C p ∧ ¬ accepts d D p

/-- Exact requirement on any restricted set of trials, with no cardinality
or computability hypothesis. One witness per joint case is also sufficient. -/
theorem separatesIff (allowed : Table → Prop) :
    separates d allowed ↔ ∀ m b, ∃ p, allowed p ∧ isolates d p m b := by
  constructor
  · intro detects m b
    let C : Scope := fun s a => s ≠ m ∨ a ≠ b
    let D : Scope := fun s a => s = m ∧ a = b
    have missing : ¬ C m b := fun h => h.elim (fun ne => ne rfl) (fun ne => ne rfl)
    obtain ⟨p, avail, ok, bad⟩ := detects C D m b missing ⟨rfl, rfl⟩
    exact ⟨p, avail, fun h => bad fun _ _ ⟨st, eq⟩ => st.symm ▸ eq.symm ▸ h, ok⟩
  · intro tests C D m b missing member
    obtain ⟨p, avail, no, rest⟩ := tests m b
    refine ⟨p, avail, fun s a h => rest s a ?_, fun ok => no (ok m b member)⟩
    by_cases st : s = m
    · exact Or.inr fun eq => missing (st ▸ eq ▸ h)
    · exact Or.inl st

theorem complete (days : 2 ≤ d) : separates d (fun _ => True) := by
  apply (separatesIff _).mpr
  intro m b
  exact ⟨gap d b m, True.intro, fun h => ((gapSpec days b m m b).mp h).elim
    (fun ne => ne rfl) (fun ne => ne rfl), fun s a => (gapSpec days b m s a).mpr⟩

theorem oneDayFails : ¬ separates 1 (fun _ => True) := by
  intro h
  obtain ⟨p, _, _, rest⟩ := (separatesIff _).mp h 1 true
  have forced (a : Bool) : p 0 = a := by
    obtain ⟨t, _, lt, eq⟩ := rest 0 a (.inl (fun no => Nat.noConfusion no))
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)) ▸ eq
  exact Bool.noConfusion ((forced false).symm.trans (forced true))

/-- The same inclusion and exclusion decisions on every route pin down the
effective scope. The origin of the inclusion is a different question. -/
theorem scopeIff (days : 2 ≤ d) (C D : Scope)
    [∀ s b, Decidable (C s b)] [∀ s b, Decidable (D s b)] :
    (∀ p, accepts d C p ↔ accepts d D p) ↔ ∀ s b, C s b ↔ D s b := by
  constructor
  · intro same s b
    have iff := (probe days C s b).symm.trans
      ((same (gap d b s)).trans (probe days D s b))
    constructor
    · intro c
      by_cases h : D s b
      · exact h
      · exact (iff.mpr h c).elim
    · intro v
      by_cases h : C s b
      · exact h
      · exact (iff.mp h v).elim
  · intro same p
    exact ⟨fun ok s b v => ok s b ((same s b).mpr v),
           fun ok s b c => ok s b ((same s b).mp c)⟩

/-- Record one additional joint case. -/
def add (C : Scope) (m : Nat) (b : Bool) : Scope :=
  fun s a => C s a ∨ (s = m ∧ a = b)

/-- A case can change some verdict iff it was not already covered. -/
theorem changesIff (days : 2 ≤ d) (C : Scope) (m : Nat) (b : Bool) :
    (∃ p, accepts d C p ∧ ¬ accepts d (add C m b) p) ↔ ¬ C m b := by
  constructor
  · rintro ⟨p, ok, bad⟩ member
    apply bad
    rintro s a (h | ⟨rfl, rfl⟩)
    · exact ok s a h
    · exact ok _ _ member
  · intro missing
    have fresh : add C m b m b := .inr ⟨rfl, rfl⟩
    exact ⟨_, (probe days C m b).mpr missing, fun ok =>
      (probe days (add C m b) m b).mp ok fresh⟩

/-- Each live world has exactly ONE personal request. There need be no
world in which several arrivals at once are one's own. The timetable
must be chosen before learning which world it is. -/
def own {W : Type} (possible : W → Prop) (mine : W → Nat × Bool) : Scope :=
  fun s a => ∃ w, possible w ∧ mine w = (s,a)

theorem onlyMine {W : Type} (possible : W → Prop) (mine : W → Nat × Bool) (p : Table) :
    (∀ w, possible w → hit d p (mine w).1 (mine w).2) ↔
      accepts d (own possible mine) p := by
  constructor
  · rintro ok s a ⟨w, live, eq⟩
    have served := ok w live
    rw [eq] at served
    exact served
  · exact fun ok w live => ok _ _ ⟨w, live, rfl⟩

def everyone : Scope := fun _ _ => True

theorem onlyMineIff {W : Type} (days : 2 ≤ d) (possible : W → Prop)
    (mine : W → Nat × Bool) [∀ s b, Decidable (own possible mine s b)] :
    (∀ p, (∀ w, possible w → hit d p (mine w).1 (mine w).2) ↔ accepts d everyone p) ↔
      ∀ s b, ∃ w, possible w ∧ mine w = (s,b) := by
  letI : ∀ s b, Decidable (everyone s b) := fun _ _ => .isTrue True.intro
  constructor
  · intro h s b
    have same (p : Table) := (onlyMine (d := d) possible mine p).symm.trans (h p)
    exact ((scopeIff days _ _).mp same s b).mpr True.intro
  · intro covered p
    exact (onlyMine possible mine p).trans
      ⟨fun ok s b _ => ok _ _ (covered s b), fun ok s b _ => ok _ _ True.intro⟩

/-- A case needs both to be considered possible and to matter under the
standard being used. Neither is inferred from an actual choice here. -/
def effective (possible matters : Scope) : Scope := fun s b => possible s b ∧ matters s b

/-- Any history of changing effective scopes has two factorizations, even
if the observer can ask for a verdict on *every* timetable, at every time.
One holds the standard fixed, the other holds the facts fixed. -/
theorem twoReadings {H : Type} (observed : H → Scope) (h : H) (p : Table) :
    accepts d (effective (observed h) everyone) p ↔
    accepts d (effective everyone (observed h)) p :=
  ⟨fun ok s b v => ok s b ⟨v.2, True.intro⟩,
   fun ok s b v => ok s b ⟨True.intro, v.1⟩⟩

/-- The same route can be offered with the relevant facts held fixed.
When the joint case is known possible in both assessments, changing from
acceptance to rejection of this route detects its admission to the standard.
The positive conclusion uses decidable membership in the new scope. -/
theorem holdFacts (days : 2 ≤ d) (known old new : Scope) (m : Nat) (b : Bool)
    (live : known m b) [Decidable (new m b)] :
    (accepts d (effective known old) (gap d b m) ∧
      ¬ accepts d (effective known new) (gap d b m)) ↔
      ¬ old m b ∧ new m b := by
  have past := probe days (effective known old) m b
  have now := probe days (effective known new) m b
  constructor
  · rintro ⟨yes, no⟩
    refine ⟨fun h => past.mp yes ⟨live, h⟩, ?_⟩
    by_cases h : new m b
    · exact h
    · exact (no (now.mpr fun v => h v.2)).elim
  · exact fun h => ⟨past.mpr fun v => h.1 v.2, fun ok => now.mp ok ⟨live, h.2⟩⟩

/-- Reuse the scheduler that passed the first request and left the next
one behind. Day zero is the first dispatch. -/
def original (s : Nat) : Bool :=
  Retry.retry [] (List.replicate s (false,true)) false true

def opening : Scope := fun s _ => s = 0

theorem originalRejudged :
    accepts 2 opening original ∧ ¬ accepts 2 (add opening 1 false) original ∧
    accepts 2 everyone (alternate false) := by
  have east : original 0 = false := Retry.secondRequest.1
  have west (s : Nat) : original (s+1) = true := Retry.secondRequest.2.1 s
  refine ⟨?_, ?_, fun s b _ => nextTwo (Nat.le_refl _) _ _ rfl _⟩
  · intro s a h
    change s = 0 at h
    subst s
    exact nextTwo (Nat.le_refl _) _ _ ((west 0).trans (congrArg (!·) east.symm)) a
  · intro ok
    obtain ⟨t, le, _, atEast⟩ := ok 1 false (.inr ⟨rfl, rfl⟩)
    cases t with
    | zero => exact Nat.not_lt_zero _ le
    | succ t => exact Bool.noConfusion (atEast.symm.trans (west t))

end ScopeOfService

end Dao.Alignment.Theory.ResponseAndService
