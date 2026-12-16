import Dao.Core.LocalDependence
import SeedGenerations

/-!
Which earlier answers can matter to a later device? The new core theorem
tests one change on a full product. Here that product is the set of possible
raw binary answer tables, *including* inconsistent ones. Validity of a
particular table under a capacity bound is a separate question.
-/
namespace Seed

variable {A O R : Type} {x y : List A → O} {s : List A} {c : Session A O R}

def Session.asked (x : List A → O) (s : List A) : Session A O R → List (List A)
  | .finish _ => []
  | .probe w next => (s ++ w) :: asked x (s ++ w) (next (x (s ++ w)))

/-- Only *one* actual transcript is needed to fix the run in a second
world. In particular, the two worlds need not agree on all potential trials. -/
theorem Session.replay (h : ∀ p, p ∈ c.asked x s → x p = y p) :
    c.run x s = c.run y s := by
  induction c generalizing s with
  | finish _ => rfl
  | probe w next ih =>
    rw [run,run,← h _ (.head _)]
    exact ih _ (fun p m => h p (.tail _ m))

theorem Session.short {d n : Nat} {p : List A} (h : Session.Bounded d n c)
    (m : p ∈ c.asked x s) : p.length ≤ s.length + d*n := by
  induction c generalizing s n with
  | finish _ => cases m
  | probe w next ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      have bound : (s ++ w).length + d*n ≤ s.length + d*(n+1) := by
        rw [len,Nat.add_assoc,Nat.add_comm w.length]
        exact Nat.add_le_add_left (Nat.add_le_add_left h.1 _) _
      rcases memCons.mp m with rfl | t
      · exact Nat.le_trans (Nat.le_add_right _ _) bound
      · exact Nat.le_trans (ih _ (h.2 _) t) bound

open Dao.Core.LocalDependence

variable [DecidableEq A] (abc : Alphabet A) (bits : Alphabet Bool)
    (menus : Nat → List (Wiring A Bool)) (k i : Nat)

/-- Ask the device i+1 generations later. Refusal of a build is observable. -/
def legacy (x : List A → Bool) (u : List A) : Option Bool :=
  (generationsOf abc bits menus ⟨k,x⟩ (i+1)).map (fun child => child.law u)

theorem inherited {x y : List A → Bool}
    (h : ∀ p, p ∈ (learn abc bits k).asked x [] → x p = y p) (u : List A) :
    legacy abc bits menus k i x u = legacy abc bits menus k i y u := by
  have eq : generationsOf abc bits menus ⟨k,x⟩ (i+1) =
      generationsOf abc bits menus ⟨k,y⟩ (i+1) := by
    induction i with
    | zero =>
      change Device.replace ⟨k,x⟩ abc bits (menus 0) = Device.replace ⟨k,y⟩ abc bits (menus 0)
      unfold Device.replace Device.study
      dsimp only
      rw [Session.replay h]
    | succ i ih =>
      rw [generationsOf,ih]
      rfl
  unfold legacy
  rw [eq]

theorem finiteOrigin : Local (legacy abc bits menus k i) := by
  intro u
  refine ⟨words abc ((k+k) * trials abc bits k),?_⟩
  intro x y same
  apply inherited
  intro p m
  have small := Session.short (learnBound abc bits k) m
  change p.length ≤ 0 + _ at small
  rw [Nat.zero_add] at small
  exact same p ((listed abc _ p).mpr small)

/-- A single changed answer that spoils agreement at any later stage must
occur on the successful ancestor's actual path. -/
theorem necessaryWasAsked {target : List A → Option Bool} {p : List A}
    (need : Needed (legacy abc bits menus k i) target p) :
    ∃ x, Dao.Core.LocalDependence.Returns (legacy abc bits menus k i) target x ∧
      p ∈ (learn abc bits k).asked x [] := by
  obtain ⟨x,y,off,ok,u,bad⟩ := need
  refine ⟨x,ok,?_⟩
  cases e : search (fun z => z = p) ((learn abc bits k).asked x []) with
  | some z =>
    obtain ⟨m,q⟩ := found e
    exact q ▸ m
  | none =>
    have same := inherited abc bits menus k i (x := x) (y := y)
      (fun w m => off w (missed e w m)) u
    exact False.elim (bad (same.symm.trans (ok u)))

/-- An exact minimality statement for separate messages at each position.
This says what information suffices. It does not choose the target. -/
theorem keepIff {Q : List A → Type} (msg : ∀ p, Bool → Q p) (target : List A → Option Bool) :
    Sufficient msg (legacy abc bits menus k i) target ↔
      ∀ p, Needed (legacy abc bits menus k i) target p → msg p false ≠ msg p true :=
  sufficientIff msg (finiteOrigin abc bits menus k i)

end Seed
