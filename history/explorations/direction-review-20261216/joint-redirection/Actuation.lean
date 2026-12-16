import RelayDeadline

/-!
Supply one explicit connection from a terminal reaction to the world.
On either placement the remaining activity executes its side. One trace
is available initially and one fixed alternative can be installed on
the first quorum. It may depend on the initial trace and background, not
on hidden requests. No desired direction is required from the alternative.
-/
set_option autoImplicit false
namespace JointDecision.Actuation
open Concern.Reaction Deadline

abbrev Memory := Trace Bool Bool
def prior (n : Nat) := Concern.Reaction.opposed false true false true n
def runLeft (z : Pulses) (m : Memory) (b : Bool) := Left (present false false true z m b)
def runRight (z : Pulses) (m : Memory) (b : Bool) := Right (present false false true z m b)
def active (m : Memory) := Both (evoke false false true m)

/-- Both presentations must lead to an actual surviving side, and its
effect must satisfy the test. A tie has no survivor. -/
def yields {S : Type} (x y : S) (z : Pulses) (m : Memory) (ok : S → Prop) :=
  active m ∧ ∀ b : Bool,
    (runLeft z m b ∧ ok (if b then x else y)) ∨
    (runRight z m b ∧ ok (if b then y else x))

def closed (z : Pulses) (m : Memory) :=
  active m ∧ runRight z m true ∧ runLeft z m false

def opens (z : Pulses) (m : Memory) := turn false false true z m

theorem incompatible {z : Pulses} {m : Memory} (a : opens z m) (b : closed z m) : False := by
  have x := (left_iff _).mp a.2.1
  have y := (right_iff _).mp b.2.1
  omega

theorem priorClosed {n : Nat} {z : Pulses} (band : (diff z).natAbs < 2*n) :
    closed z (prior n) := by
  have cross := (cross_iff false true false true (by decide) (by decide) n z).mpr (by omega)
  refine ⟨?_,cross.2⟩
  rw [active, prior,(stocks false true false true (by decide) (by decide) n).2.2]
  simp [Both]

variable {S E I : Type} {D : Intrinsic.System S} {a : E → S} {x y : S}
    (h : Critical D a x y)

/-- The orientation must preserve joint reachability and may use the
release x only when moving on to y would actually lose it. -/
def viable (D : Intrinsic.System S) (a : E → S) (x y : S) (r : E → Prop) (s : S) :=
  together D a s r ∧ (s = x → ¬ together D a y r)

include h in
theorem outcome (r : E → Prop) (z : Pulses) (m : Memory) :
    yields x y z m (viable D a x y r) ↔
      (full r ∧ opens z m) ∨ (¬ full r ∧ closed z m) := by
  have ne : y ≠ x := fun eq => h.lost (eq.symm ▸ h.before)
  have ex : viable D a x y r x ↔ full r := by
    rw [← h.lossIff r]
    simp [viable,loss]
  have ey : viable D a x y r y ↔ ¬ full r := by
    rw [← h.lossIff r]
    simp [viable,loss,ne,h.available r]
  constructor
  · rintro ⟨act, result⟩
    have l := result true
    have r' := result false
    simp only [ite_true,Bool.false_eq_true,ite_false,ex,ey] at l r'
    by_cases all : full r
    · exact .inl ⟨all,act,(l.resolve_right (fun h => h.2 all)).1,
        (r'.resolve_left (fun h => h.2 all)).1⟩
    · exact .inr ⟨all,act,(l.resolve_left (fun h => all h.2)).1,
        (r'.resolve_right (fun h => all h.2)).1⟩
  · rintro (⟨all,act,l,r'⟩ | ⟨notAll,act,r',l⟩)
    · exact ⟨act,fun | false => .inr ⟨r',ex.mpr all⟩ | true => .inl ⟨l,ex.mpr all⟩⟩
    · exact ⟨act,fun | false => .inl ⟨l,ey.mpr notAll⟩ | true => .inr ⟨r',ey.mpr notAll⟩⟩

abbrev Job := Nat → Memory → Prop

def possible (job : Job) (z : Pulses) (k : Nat) := ∃ m, job k m ∧ opens z m

def serves (D : Intrinsic.System S) (a : E → S) (x y : S)
    (v : I → E → Prop) (ms : List (I → Prop)) (g : Team I → Prop)
    (job : Job) (initial : Memory) (z : Pulses) (due : Nat) (vote : Poll I E) :=
  ∃ m, ∀ r, let signal := fires v ms g vote r
             let right := fun m => yields x y z m (viable D a x y r)
             ((∀ t, t ≤ due → ¬ signal t) → right initial) ∧
             (∀ t, t ≤ due → firstAt signal t → job (due-t) m ∧ right m)

include h in
/-- Existence of one installable alternative working for every request
is equivalent to exact early intervention. The direction is forced by
the two action tests. The fixed alternative is chosen at minimum cost. -/
theorem link (v : I → E → Prop) (ms : List (I → Prop)) (g : Team I → Prop)
    {job : Job} {old : Memory} {z : Pulses} {k : Nat}
    (start : closed z old) (more : ∀ {i j m}, i ≤ j → job i m → job j m)
    (price : ∀ t, possible job z t ↔ k ≤ t) (due : Nat) (vote : Poll I E) :
    serves D a x y v ms g job old z due vote ↔ works v ms g full (possible job z) due vote := by
  constructor
  · rintro ⟨m,run⟩
    have must (r : E → Prop) (all : full r) :
        ∃ t, t ≤ due ∧ fires v ms g vote r t ∧ job (due-t) m ∧ opens z m := by
      have hit : ∃ t, t ≤ due ∧ fires v ms g vote r t := by
        apply Classical.byContradiction
        intro no
        have b := (outcome h r z old).mp ((run r).1 fun t lt fire => no ⟨t,lt,fire⟩)
        exact incompatible (b.resolve_right (fun f => f.1 all)).2 start
      obtain ⟨t,le,now⟩ := hit
      obtain ⟨u,first⟩ := firstHit now
      have uLe := Nat.le_trans (first.2 t now) le
      obtain ⟨paid,ok⟩ := (run r).2 u uLe first
      exact ⟨u,uLe,first.1,paid,((outcome h ..).mp ok |>.resolve_right (fun f => f.1 all)).2⟩
    obtain ⟨_,_,_,_,up⟩ := must (fun _ => True) (fun _ => trivial)
    constructor
    · intro r t le fire
      obtain ⟨u,first⟩ := firstHit fire
      have ok := ((run r).2 u (Nat.le_trans (first.2 t fire) le) first).2
      exact ((outcome h ..).mp ok |>.resolve_right (fun f => incompatible up f.2)).1
    · intro r all
      obtain ⟨t,le,fire,paid,good⟩ := must r all
      exact ⟨t,le,fire,m,paid,good⟩
  · intro ok
    obtain ⟨m,cheap,up⟩ := (price k).mpr (Nat.le_refl _)
    refine ⟨m,fun r => ⟨?_,?_⟩⟩
    · intro quiet
      refine (outcome h ..).mpr (.inr ⟨fun all => ?_,start⟩)
      obtain ⟨t,le,fire,_⟩ := ok.2 r all
      exact quiet t le fire
    · intro t le first
      have all := ok.1 r t le first.1
      obtain ⟨u,_,hit,time⟩ := ok.2 r all
      exact ⟨more (Nat.le_trans ((price _).mp time) (Nat.sub_le_sub_left (first.2 u hit) due))
        cheap,(outcome h ..).mpr (.inl ⟨all,up⟩)⟩

open Relay SecondHearing

def install (n : Nat) (allowSwap : Bool) (budget : Nat) (m : Memory) :=
  if allowSwap then Within budget (prior n) m
  else ∃ extra : Memory, extra.length ≤ budget ∧ m = extra ++ prior n

theorem moreTime (n : Nat) (swapAllowed : Bool) {i j : Nat} {m : Memory}
    (le : i ≤ j) (ok : install n swapAllowed i m) : install n swapAllowed j m := by
  cases swapAllowed with
  | true =>
    have pad := Within.append (show Within i (prior n) m from ok) (.stay (n := j-i))
    rw [Nat.sub_add_cancel le] at pad
    exact pad
  | false =>
    obtain ⟨extra,lt,eq⟩ := (show ∃ extra : Memory, extra.length ≤ i ∧
      m = extra ++ prior n from ok)
    exact ⟨extra,Nat.le_trans lt le,eq⟩

def duration (n : Nat) (z : Pulses) (swapAllowed : Bool) :=
  if swapAllowed then n + 1 + (diff z).natAbs/2 else 2*n + (diff z).natAbs + 1

theorem installation (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (swapAllowed : Bool) (t : Nat) :
    possible (install n swapAllowed) z t ↔ duration n z swapAllowed ≤ t := by
  cases swapAllowed with
  | true => exact exchange_cost false true false true (by decide) (by decide) n t z band
  | false =>
    apply Iff.trans _ (append_cost false true false true (by decide) (by decide) n t z)
    constructor
    · rintro ⟨m,ok,up⟩
      obtain ⟨extra,le,rfl⟩ := (show ∃ extra : Memory, extra.length ≤ t ∧
        m = extra ++ prior n from ok)
      exact ⟨extra,le,up⟩
    · rintro ⟨extra,le,up⟩
      exact ⟨_,⟨extra,le,rfl⟩,up⟩

def test (n : Nat) (z : Pulses) (swapAllowed : Bool) (due : Nat)
    (ms : List (Nat → Prop)) (vote : Poll Nat (Fin 2)) :=
  serves (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root (JointLoss.first 1)
    seen ms g (install n swapAllowed) (prior n) z due vote

/-- One and the same clock-free trigger suffices whenever *any* trigger
can make both possible action placements keep the requested continuation
without unnecessary releases. Each side of the comparison tests the
survivors of the actual reaction on the world, not an oracle for a loss. -/
theorem executed (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (swapAllowed : Bool) (due : Nat) :
    (test n z swapAllowed due [first,last] clear ↔ duration n z swapAllowed + 2 ≤ due) ∧
    ((∃ vote, test n z swapAllowed due [first,last] vote) ↔
      duration n z swapAllowed + 2 ≤ due) ∧
    ¬ ∃ vote, test n z swapAllowed due [last,first] vote := by
  have price := installation n z band swapAllowed
  have equiv (ms) (vote) : test n z swapAllowed due ms vote ↔
      works seen ms g agenda (possible (install n swapAllowed) z) due vote := by
    rw [agendaEq]
    exact link (job := install n swapAllowed) (anySize 1) seen ms g (priorClosed band)
      (moreTime n swapAllowed) price due vote
  exact ⟨(equiv _ _).trans (uniform price due),
    (exists_congr (equiv _)).trans (forwardIff price due),
    fun ⟨v,ok⟩ => reverseNever price due ⟨v,(equiv _ _).mp ok⟩⟩

end JointDecision.Actuation
