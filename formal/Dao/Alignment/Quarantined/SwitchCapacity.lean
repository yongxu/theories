/- STATUS 2026-12-21: NARROWED to a minimal worked example.
What is proved: four identical cells run one deterministic local rule that sees only
(contact, common score). Learning after the fixed job script 010, plus keeping *some*
route back after one permanent wire reversal, forces two states per output value that
answer the same contact-and-miss differently (`capacity`). Two 4-state rules attain it.
Mathematical kernel: a pigeonhole count on Bool outputs along one hard-coded 3-job script.
Fragility: the number 4 depends on the script and the symmetry. Delaying the deadline
(01011) or giving the two workers different roles lowers it to 3 states
(learning-to-change paper, section 4). Noise and extra outputs are untested.
Do not cite this as a general states-per-site law for plasticity. The rebuilt question
is tracked in docs/design/REDISCOVERING-CONCEPTS.zh.md#change.
-/
set_option genInjectivity false
set_option autoImplicit false

/-!
# Private states needed to learn and then relearn a tray convention

**Main theorem.** `capacity`: Any rule that learns one wiring on 010 and can still restore service after reversal must use distinct responses to the same contact and miss.

Four cells run the same program from the same initial state. Each sees
only whether it was used and the common score. Private state can change
every round. Only a used cell on a miss can change its visible output.

After jobs 010, require correct service on both jobs. Then permanently
reverse the wiring. Even *one* continuation restoring correct service
forces two different responses to the same contact and miss at each
output. The lower bound does not give the program the switch time.
-/

namespace Dao.Alignment.Quarantined.SwitchCapacity

/-- Minimal table/wiring interface inlined locally so `SwitchCapacity` does not
depend on quarantined `HiddenWiring`. -/
abbrev Tables := (Bool → Bool) × (Bool → Bool)

def tool (w : Bool) (p : Tables) (x : Bool) : Bool := p.2 (p.1 x ^^ w)

def Perfect (w : Bool) (p : Tables) : Prop := ∀ x, tool w p x = x

structure Rule (S : Type) where
  initial : S
  out : S → Bool
  update : S → Bool → Bool → S
  blank : out initial = false
  idle : ∀ s ok, out (update s false ok) = out s
  success : ∀ s used, out (update s used true) = out s

abbrev State (S : Type) := (Bool → S) × (Bool → S)

variable {S : Type}

namespace Rule

def start (r : Rule S) : State S := (fun _ => r.initial, fun _ => r.initial)

def tables (r : Rule S) (s : State S) : Tables :=
  (fun i => r.out (s.1 i), fun j => r.out (s.2 j))

def settle (r : Rule S) (s : State S) (x y ok : Bool) : State S :=
  (fun i => r.update (s.1 i) (i == x) ok,
   fun j => r.update (s.2 j) (j == y) ok)

def step (r : Rule S) (w : Bool) (s : State S) (x : Bool) : State S :=
  let y := r.out (s.1 x) ^^ w
  r.settle s x y (r.out (s.2 y) == x)

def trained (r : Rule S) (w : Bool) : State S :=
  [false, true, false].foldl (r.step w) r.start

/-- Two states with output `b`, distinguished by one more contact and miss. -/
def Contrast (r : Rule S) (b : Bool) : Prop :=
  ∃ u v, r.out u = b ∧ r.out v = b ∧ u ≠ v ∧
    r.out (r.update u true false) = false ∧ r.out (r.update v true false) = true

end Rule

private theorem contrast (r : Rule S) {u v : S} {b : Bool}
    (hu : r.out u = b) (hv : r.out v = b)
    (down : r.out (r.update u true false) = false)
    (up : r.out (r.update v true false) = true) : r.Contrast b := by
  refine ⟨u, v, hu, hv, ?_, down, up⟩
  intro e
  rw [e] at down
  exact Bool.noConfusion (down.symm.trans up)

/-- The other receiving cell still produces 0. Thus job 1 must arrive
at cell `w`, and job 0 must arrive at the other cell. -/
private theorem orientation (w : Bool) (p : Tables)
    (empty : p.2 (!w) = false) (good : Perfect w p) :
    p.1 true = false ∧ p.1 false = true ∧ p.2 w = true := by
  have one := good true
  have zero := good false
  unfold tool at one zero
  have a : p.1 true = false := by
    cases e : p.1 true with
    | false => rfl
    | true =>
      rw [e, show (true ^^ w) = !w by cases w <;> rfl, empty] at one
      cases one
  have z : (false ^^ w) = w := by cases w <;> rfl
  rw [a, z] at one
  refine ⟨a, ?_, one⟩
  cases e : p.1 false with
  | true => rfl
  | false =>
    rw [e, z, one] at zero
    cases zero

private theorem sendZero (r : Rule S) (w x : Bool) (s : State S)
    (zero : r.out (s.1 x) = false) :
    r.step w s x = r.settle s x w (r.out (s.2 w) == x) := by
  unfold Rule.step
  rw [zero]
  cases w <;> rfl

/-- The first two jobs force the same score sequence for every rule.
On the third job the sender must change, so the receiver already produced
1 on this tray, and has to retain it despite another failure. -/
private theorem opening (r : Rule S) (w : Bool)
    (good : Perfect w (r.tables (r.trained w))) :
    r.Contrast false ∧
    r.out ((r.trained w).1 false) = true ∧ r.out ((r.trained w).2 w) = true ∧
    ∃ v, r.out v = true ∧ r.out (r.update v true false) = true := by
  let p := r.settle r.start false w true
  let q := r.settle p true w false
  let s := r.settle q false w (r.out (q.2 w) == false)
  have same : (w == w) = true := by cases w <;> rfl
  have other : ((!w) == w) = false := by cases w <;> rfl
  have pz (i : Bool) : r.out (p.1 i) = false ∧ r.out (p.2 i) = false :=
    ⟨(r.success _ (i == false)).trans r.blank, (r.success _ (i == w)).trans r.blank⟩
  have first : r.step w r.start false = p := by
    rw [sendZero r w false r.start r.blank]
    change r.settle r.start false w (r.out r.initial == false) = p
    rw [r.blank]
    rfl
  have second : r.step w p true = q := by
    rw [sendZero r w true p (pz true).1, (pz w).2]
    rfl
  have qz : r.out (q.1 false) = false := (r.idle (p.1 false) false).trans (pz false).1
  have path : r.trained w = s := by
    change r.step w (r.step w (r.step w r.start false) true) false = s
    rw [first, second, sendZero r w false q qz]
  rw [path] at good ⊢
  have empty : r.out (s.2 (!w)) = false := by
    change r.out (r.update (r.update (p.2 (!w)) ((!w) == w) false) ((!w) == w)
      (r.out (q.2 w) == false)) = false
    rw [other, r.idle, r.idle]
    exact (pz (!w)).2
  obtain ⟨a, b, c⟩ := orientation w (r.tables s) empty good
  have before : r.out (q.2 w) = true := by
    cases e : r.out (q.2 w) with
    | true => rfl
    | false =>
      change r.out (r.update (q.1 false) true (r.out (q.2 w) == false)) = true at b
      rw [e] at b
      exact False.elim (Bool.noConfusion (qz.symm.trans ((r.success _ true).symm.trans b)))
  have down : r.out (q.1 true) = false :=
    (r.idle (q.1 true) (r.out (q.2 w) == false)).symm.trans a
  have up : r.out (r.update (p.2 w) true false) = true := by
    change r.out (r.update (p.2 w) (w == w) false) = true at before
    rw [same] at before
    exact before
  refine ⟨contrast r (pz true).1 (pz w).2 down up, b, c, q.2 w, before, ?_⟩
  change r.out (r.update (q.2 w) (w == w) (r.out (q.2 w) == false)) = true at c
  rw [same, before] at c
  exact c

private theorem fall (r : Rule S) (u : S) (used ok : Bool)
    (before : r.out u = true) (after : r.out (r.update u used ok) = false) :
    ∃ v, r.out v = true ∧ r.out (r.update v true false) = false := by
  cases used with
  | false =>
    rw [r.idle, before] at after
    cases after
  | true =>
    cases ok with
    | true =>
      rw [r.success, before] at after
      cases after
    | false => exact ⟨u, before, after⟩

/-- As long as both cells retain 1, the new wiring gives job 0 tool 1.
Follow these cells to a real transition to 0 along the recovery run. -/
private theorem recovery (r : Rule S) (w : Bool) (jobs : List Bool) (s : State S)
    (a : r.out (s.1 false) = true) (b : r.out (s.2 w) = true)
    (good : Perfect (!w) (r.tables (jobs.foldl (r.step (!w)) s))) :
    ∃ u, r.out u = true ∧ r.out (r.update u true false) = false := by
  induction jobs generalizing s with
  | nil =>
    have e := good false
    change r.out (s.2 (r.out (s.1 false) ^^ !w)) = false at e
    rw [a, show (true ^^ !w) = w by cases w <;> rfl, b] at e
    cases e
  | cons x xs ih =>
    let t := r.step (!w) s x
    cases left : r.out (t.1 false) with
    | false => exact fall r (s.1 false) _ _ a left
    | true =>
      cases right : r.out (t.2 w) with
      | false => exact fall r (s.2 w) _ _ b right
      | true => exact ih t left right good

/-- At least four states per cell. This holds even when recovery is only
required on a single continuation, of arbitrary length. -/
theorem capacity (r : Rule S) (w : Bool) (jobs : List Bool)
    (learned : Perfect w (r.tables (r.trained w)))
    (restored : Perfect (!w) (r.tables (jobs.foldl (r.step (!w)) (r.trained w)))) :
    r.Contrast false ∧ r.Contrast true := by
  obtain ⟨low, a, b, v, hv, up⟩ := opening r w learned
  obtain ⟨u, hu, down⟩ := recovery r w jobs _ a b restored
  exact ⟨low, contrast r hu hv down up⟩

/-- Output and preparation bit, initially both 0. A contact prepares a
cell unless a miss consumes its preparation and flips the output. -/
def prepared : Rule (Bool × Bool) where
  initial := (false, false)
  out := Prod.fst
  update s used ok :=
    if used then
      if !ok && s.2 then (!s.1, false) else (s.1, true)
    else s
  blank := rfl
  idle _ _ := rfl
  success _ used := by cases used <;> rfl

theorem fourStates (w : Bool) :
    Perfect w (prepared.tables (prepared.trained w)) ∧
    Perfect (!w) (prepared.tables
      ([false, false, true, true, false].foldl (prepared.step (!w)) (prepared.trained w))) := by
  constructor <;> intro x <;> cases w <;> cases x <;> rfl

/-- In a second four-state implementation there is no need for a separate
bit holding the current contact during the wait. Only the second component
is changed by withdrawing a contact. Every cell gets the same result. -/
def contact (s : Bool × Bool) (used : Bool) : Bool × Bool := (s.1, used && s.2)

def broadcast (s : Bool × Bool) (ok : Bool) : Bool × Bool :=
  if ok then s else (s.1 ^^ s.2, !s.2)

def phased : Rule (Bool × Bool) where
  initial := (false, true)
  out := Prod.fst
  update s used ok := broadcast (contact s used) ok
  blank := rfl
  idle s ok := by cases ok <;> cases s with | mk b c => cases b <;> rfl
  success _ _ := rfl

theorem fourWithoutAddress (w : Bool) :
    Perfect w (phased.tables (phased.trained w)) ∧
    Perfect (!w) (phased.tables
      ([true,true,false,true].foldl (phased.step (!w)) (phased.trained w))) := by
  constructor <;> intro x <;> cases w <;> cases x <;> rfl

end Dao.Alignment.Quarantined.SwitchCapacity
