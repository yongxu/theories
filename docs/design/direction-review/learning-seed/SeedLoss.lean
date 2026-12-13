import SeedSafeTest

/-!
Learning can be correct because it made the interesting future inaccessible.
Two worlds supply opposite safe first actions. Both initially admit unbounded
inquiry. No deterministic session that must learn can preserve both.
-/
namespace Seed.Loss

def bits : Alphabet Bool := ⟨[false,true], by
  intro b
  cases b
  · exact .head _
  · exact .tail _ (.head _)⟩

inductive State where
  | start | gone | first | second | flash

def turn (key : Bool) : State → Bool → State
  | .start, a => if a = key then .first else .gone
  | .gone, _ => .gone
  | .first, _ => .second
  | .second, _ => .flash
  | .flash, _ => .first

def lamp : State → Bool
  | .flash => true
  | .start => false
  | .gone => false
  | .first => false
  | .second => false

def law (key : Bool) (w : List Bool) := lamp (w.foldl (turn key) .start)

def states : Alphabet State :=
  ⟨[.start,.gone,.first,.second,.flash], by
    intro s
    cases s
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

theorem finite (key : Bool) : Cap (law key) (4+1) :=
  capMachine (turn key) lamp State.start states.letters states.covers

theorem initial (key : Bool) : Opportunity (law key) [] := by
  refine ⟨[key],[key,false],false,⟨⟨Reach.via (law key) [] [key],
    Reach.via (law key) [] [key,false],?_,?_⟩,
    Reach.refl _ _, ⟨[false],?_⟩⟩⟩
  · cases key <;> rfl
  · cases key <;> exact Bool.false_ne_true
  · intro u
    cases key <;> rfl

private theorem closed (key : Bool) (u v : List Bool) :
    law key (((!key) :: u) ++ v) = false := by
  have gone (w : List Bool) : w.foldl (turn key) .gone = .gone := by
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  have start : turn key .start (!key) = .gone := by cases key <;> rfl
  change lamp ((u ++ v).foldl (turn key) (turn key .start (!key))) = false
  rw [start, gone]
  rfl

theorem lost (key : Bool) (u : List Bool) : ¬ Can (law key) ((!key) :: u) 1 := by
  rintro ⟨x,y,w,q,_,_⟩
  have fixed (p : List Bool) (h : Reach (law key) ((!key) :: u) p) :
      law key (p ++ w) = false := by
    obtain ⟨v,e⟩ := h
    have a := e w
    rw [assoc] at a
    exact a.symm.trans (closed key u (v ++ w))
  exact q.apart ((fixed x q.left).trans (fixed y q.right).symm)

def Success {R : Type} (predict : R → List Bool → Bool) (c : Session Bool Bool R)
    (key : Bool) :=
  let t := c.run (law key) []
  (∀ w, predict t.2 w = law key (t.1 ++ w)) ∧ Opportunity (law key) t.1

/-- Even given the exact two possibilities, even with an arbitrary result
type, decoder and trial depths. Reading the initial value any number of
times is allowed. The first nonempty action is decisive. -/
theorem incompatible {R : Type} (predict : R → List Bool → Bool) (c : Session Bool Bool R) :
    ¬ (∀ key, Success predict c key) := by
  induction c with
  | finish r =>
    intro h
    have eq := ((h false).1 [false,false,false]).symm.trans ((h true).1 [false,false,false])
    exact (Ne.symm Bool.false_ne_true) eq
  | probe w next ih =>
    intro h
    cases w with
    | nil => exact ih false h
    | cons a u =>
      have live := (h (!a)).2
      obtain ⟨v, e⟩ := (next (law (!a) (a :: u))).extendsStart (law (!a)) (a :: u)
      change Opportunity (law (!a))
        (((next (law (!a) (a :: u))).run (law (!a)) (a :: u)).1) at live
      rw [e] at live
      have dead := lost (!a) (u ++ v)
      cases a <;> exact dead (live.all 1)

/-- Refusal of this pair follows without ever enumerating its large search
space. Knowing both candidate dynamics does not supply a safe experiment. -/
theorem refusal : safeTest bits 4 (law false) (law true) = none := by
  cases e : safeTest bits 4 (law false) (law true) with
  | none => rfl
  | some w =>
    have h := safeIff bits (finite false) (finite true)
    rw [e] at h
    obtain ⟨_,out,c,l,r⟩ := h.mp rfl
    exact False.elim (incompatible out c (by intro key; cases key; exact l; exact r))

/-- A separate obstruction. A single path need not identify the *original*
start, even when all worlds have at most three residual behaviours. -/
def bit (key : Bool) : List Bool → Bool
  | [] => false
  | a :: _ => a == key

def silent (_ : List Bool) := false

theorem bitSmall (key : Bool) : Cap (bit key) 3 := by
  let code : List Bool → Option Bool := fun w => w.head?
  refine capBy _ code [none, some false, some true] ?_ ?_
  · rintro (_ | ⟨a,_⟩)
    · exact .head _
    · cases a
      · exact .tail _ (.head _)
      · exact .tail _ (.tail _ (.head _))
  · intro x y e v
    cases x <;> cases y <;> cases e <;> rfl

theorem silentSmall : Cap silent 3 :=
  (capBy silent (fun _ => ()) [()] (fun _ => .head _) (fun _ _ _ _ => rfl)).larger
    (Nat.le_succ_of_le (Nat.le_succ _))

private theorem blind {R : Type} (c : Session Bool Bool R) (a : Bool) (u : List Bool) :
    c.run (bit (!a)) (a :: u) = c.run silent (a :: u) := by
  induction c generalizing u with
  | finish _ => rfl
  | probe w next ih =>
    have eq : bit (!a) ((a :: u) ++ w) = silent ((a :: u) ++ w) := by cases a <;> rfl
    rw [Session.run, Session.run, eq]
    exact ih false (u ++ w)

theorem noOriginal {R : Type} (predict : R → List Bool → Bool) (c : Session Bool Bool R) :
    ¬ (∀ f : List Bool → Bool, Cap f 3 → f [] = false → ∀ w, predict (c.run f []).2 w = f w) := by
  induction c with
  | finish _ =>
    intro h
    exact (Ne.symm Bool.false_ne_true) ((h _ (bitSmall true) rfl [true]).symm.trans (h _ silentSmall rfl [true]))
  | probe w next ih =>
    intro h
    cases w with
    | nil =>
      refine ih false ?_
      intro f cap dark w
      have e := h f cap dark w
      change predict ((next (f [])).run f []).2 w = f w at e
      rw [dark] at e
      exact e
    | cons a u =>
      have eq := h _ (bitSmall (!a)) rfl [!a]
      have other := h _ silentSmall rfl [!a]
      have same : bit (!a) (a :: u) = false := by cases a <;> rfl
      change predict ((next (bit (!a) (a :: u))).run (bit (!a)) (a :: u)).2 _ = _ at eq
      rw [same, blind] at eq
      have bad := eq.symm.trans other
      cases a <;> exact (Ne.symm Bool.false_ne_true) bad

end Seed.Loss
