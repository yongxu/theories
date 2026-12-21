import Dao.Alignment.Theory.LocalOverwrite
import Dao.Alignment.Theory.FormedSwitch
import Dao.Alignment.Theory.ChangeEvidence

set_option genInjectivity false
set_option autoImplicit false

/-!
# Producing a pair of different responses without naming a carrier

During the first encounter two identical carriers draw from a shared
supply. Each pulse reaches just one carrier. A carrier can react to its
own pulses only. Neither sees the order of draws, the number available,
or which participant took a pulse it did not receive. All allocations
are possible. There is a common end of preparation before the first vote.

A Boolean in the schedule is the observer's name for the physical
recipient. It is never an input to the local transition. These pulses
carry no job or tray labels. This model assumes separate carriers and
exclusive receipt, not one private route per cue.
-/

namespace Dao.Alignment.Theory.SharedPulse

open LocalPairing (Splits parity)
open LocalOverwrite (Copy)
open SwitchCapacity (Rule phased)

variable {S : Type}

/-- The same transition and initial value on both sides.
The recursive call processes the tail first. -/
def draw (update : S → S) (cold : S) : List Bool → S × S
  | [] => (cold,cold)
  | false :: xs => let p := draw update cold xs; (update p.1,p.2)
  | true :: xs => let p := draw update cold xs; (p.1,update p.2)

def counts := draw Nat.succ 0
def roles := draw Bool.not false

def repeatLocal (update : S → S) (cold : S) : Nat → S
  | 0 => cold
  | n+1 => update (repeatLocal update cold n)

/-- Even an unbounded deterministic local state gets no more input
than its own count when absent pulses are not observable. -/
theorem localView (f : S → S) (cold : S) (xs : List Bool) :
    draw f cold xs = (repeatLocal f cold (counts xs).1, repeatLocal f cold (counts xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> rw [draw,ih] <;> rfl

theorem total (xs : List Bool) : (counts xs).1 + (counts xs).2 = xs.length := by
  unfold counts
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · change (draw Nat.succ 0 xs).1.succ + (draw Nat.succ 0 xs).2 = xs.length.succ
      rw [Nat.succ_add,ih]
    · exact congrArg Nat.succ ih

theorem realize (a b : Nat) : ∃ xs, counts xs = (a,b) := by
  induction a with
  | zero =>
    induction b with
    | zero => exact ⟨[],rfl⟩
    | succ b ih =>
      obtain ⟨xs,h⟩ := ih
      exact ⟨true :: xs, congrArg (fun z : Nat × Nat => (z.1,z.2.succ)) h⟩
  | succ a ih =>
    obtain ⟨xs,h⟩ := ih
    exact ⟨false :: xs, congrArg (fun z : Nat × Nat => (z.1.succ,z.2)) h⟩

def Possible (budget : Nat → Prop) (a b : Nat) : Prop :=
  ∃ xs, budget xs.length ∧ counts xs = (a,b)

theorem possibleIff (budget : Nat → Prop) (a b : Nat) :
    Possible budget a b ↔ budget (a+b) := by
  constructor
  · rintro ⟨xs,h,eq⟩
    have ht := total xs
    rw [eq] at ht
    exact (show a+b = xs.length from ht).symm ▸ h
  · intro h
    obtain ⟨xs,e⟩ := realize a b
    refine ⟨xs,?_,e⟩
    rw [← total xs,e]
    exact h

private theorem even {n : Nat} (h : parity n = false) : ∃ k, n = k+k := by
  match n with
  | 0 => exact ⟨0,rfl⟩
  | 1 => cases h
  | k+2 =>
    have prev : parity k = false := by
      rw [parity,parity] at h
      cases e : parity k with
      | false => rfl
      | true => rw [e] at h; cases h
    obtain ⟨i,eq⟩ := even prev
    exact ⟨i+1,by rw [eq,Nat.succ_add]; rfl⟩

theorem paritySplits {budget : Nat → Prop}
    (odd : ∀ n, budget n → parity n = true) : Splits (Possible budget) parity := by
  intro a b e eq
  have h := odd _ ((possibleIff _ _ _).mp e)
  rw [LocalPairing.parityAdd,eq] at h
  revert h
  cases parity b <;> intro bad <;> cases bad

/-- The lower bound allows arbitrary fixed local processing of the entire
count. The upper bound uses a single toggling bit during preparation. -/
theorem budgetIff (budget : Nat → Prop) :
    (∃ m : Copy Nat, m.Copies (Possible budget)) ↔ ∀ n, budget n → parity n = true := by
  refine (LocalOverwrite.copiesIff _).trans ?_
  constructor
  · rintro ⟨pick,sp⟩ n permitted
    cases eq : parity n with
    | true => rfl
    | false =>
      obtain ⟨k,h⟩ := even eq
      exact False.elim (sp k k ((possibleIff _ k k).mpr (h ▸ permitted)) rfl)
  · exact fun h => ⟨_,paritySplits h⟩

/-- When every odd total is allowed, the histories force parity up to
one common exchange of names. For a single known total there may be
other rules. -/
theorem forced {pick : Nat → Bool}
    (sp : Splits (Possible (fun n => parity n = true)) pick) (k : Nat) :
    pick k = (pick 0 ^^ parity k) := by
  have oppose {a b : Nat} (h : parity (a+b) = true) : pick b = !(pick a) := by
    have ne := sp a b ((possibleIff _ _ _).mpr h)
    revert ne
    cases pick a <;> cases pick b <;> intro ne <;> first | rfl | exact False.elim (ne rfl)
  cases h : parity k with
  | true =>
    rw [oppose (a := 0) (b := k) (by rw [Nat.zero_add,h])]
    cases pick 0 <;> rfl
  | false =>
    rw [oppose (a := 1) (b := k) (by rw [LocalPairing.parityAdd,h]; rfl),oppose (a := 0) (b := 1) rfl]
    cases pick 0 <;> rfl

open FormedSwitch

theorem formed {xs : List Bool} (odd : parity xs.length = true) :
    Split id (roles xs) := by
  have pieces : roles xs = (parity (counts xs).1, parity (counts xs).2) := by
    have toggle (n : Nat) : repeatLocal Bool.not false n = parity n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [repeatLocal,parity,ih]
    rw [roles,localView,toggle,toggle]
  rw [pieces]
  exact paritySplits (budget := fun n => parity n = true) (fun _ h => h)
    _ _ ⟨xs,odd,rfl⟩

theorem mirrored (xs : List Bool) :
    roles (xs.map Bool.not) = ((roles xs).2,(roles xs).1) := by
  unfold roles
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · exact congrArg (fun z : Bool × Bool => (z.1,!z.2)) ih
    · exact congrArg (fun z : Bool × Bool => (!z.1,z.2)) ih

variable {xs ys : List Bool}

/-- The addresses are now obtained from the first encounter. From the
very first job, for any underlying local rule, every ordinary report is
reproducible by the old fixed-address model. -/
theorem sameWork (r : Rule S) (hx : parity xs.length = true)
    (hy : parity ys.length = true) (es : List Event) :
    reports (step r id (roles xs) (roles ys)) (observe r id (roles xs) (roles ys))
      (start r) es = reports (originalStep r) (original r) r.start es :=
  (simulation r id (formed hx) (formed hy) es).2

private theorem fixedRun (r : Rule S) (w : Bool) (jobs : List Bool)
    (s : SwitchCapacity.State S) :
    (jobs.map (fun x => (w,x))).foldl (originalStep r) s = jobs.foldl (r.step w) s := by
  induction jobs generalizing s with
  | nil => rfl
  | cons x jobs ih => exact ih (r.step w s x)

private theorem appendRun {A B : Type} (f : A → B → A) (s : A) (xs ys : List B) :
    (xs ++ ys).foldl f s = ys.foldl f (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (f s x)

private theorem sameLength (zs : List Bool) : (zs.map Bool.not).length = zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih => exact congrArg Nat.succ ih

/-- Without intervening in the roles or resetting a carrier, allow any
successful stretch on the old wire and then use one common repair. -/
theorem recover (hx : parity xs.length = true) (hy : parity ys.length = true)
    (w : Bool) (extra : List Bool) :
    let first := ([false,true,false] ++ extra).map fun x => (w,x)
    let more := ChangeEvidence.repair.map fun x => (!w,x)
    let run := fun es : List Event => es.foldl (step phased id (roles xs) (roles ys)) (start phased)
    Perfect phased id (roles xs) (roles ys) w (run first) ∧
    Perfect phased id (roles xs) (roles ys) (!w) (run (first ++ more)) := by
  intro first more run
  have serve (es : List Event) (t : Bool) (x : Bool) :=
    sameReport phased (formed hx) (formed hy) (simulation phased id (formed hx) (formed hy) es).1
      (t,x)
  constructor
  · intro x
    rw [serve first]
    unfold first
    rw [fixedRun,appendRun]
    have h := (ChangeEvidence.oldWire w extra x).1
    exact congrArg ChangeEvidence.Reading.used h
  · intro x
    rw [serve (first ++ more),appendRun]
    unfold first more
    rw [fixedRun,fixedRun,appendRun]
    exact ChangeEvidence.relearn w extra x

/-- The same physical intervention after the same first job, but with
the two draws exchanged. Both orders are possible under the same budget. -/
theorem differentSite (hx : parity xs.length = true) (ys : List Bool)
    (w x : Bool) :
    let flip := fun u : Bool × Bool => (!u.1,u.2)
    let hit := fun zs => (step phased id (roles zs) (roles ys) (start phased) (w,x)).1
    parity (xs.map Bool.not).length = true ∧
    ∀ cue, (Changes phased flip id (roles xs) (hit xs) cue ↔ cue = (x ^^ (roles xs).1)) ∧
      (Changes phased flip id (roles (xs.map Bool.not)) (hit (xs.map Bool.not)) cue ↔
        cue = !(x ^^ (roles xs).1)) := by
  intro flip hit
  refine ⟨by rw [sameLength]; exact hx, ?_⟩
  intro cue
  unfold hit
  rw [mirrored]
  exact intervention phased flip (fun _ => rfl) (formed hx) (roles ys) w x cue

end Dao.Alignment.Theory.SharedPulse
