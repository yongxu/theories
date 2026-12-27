import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Markov Blanket Critique Triad: Coupling, Conditional Independence, and Linear Steady States

**Main theorem.** `emLosesInternalExternalWithCirculation`: with circulation, the synchronous
Euler–Maruyama steady precision at `h = 1/10` has a nonzero internal–external entry
(`-27800 / 984581`) while the continuous-time precision entry is `0` and the sparse coupling form
(`eulerInnerThroughSensory`) persists.

Clean `Std3` Mathlib port of three archive modules (`archive/v1-final`):
- `Becoming/BlanketCouplings.lean` (Part 1: coupling blanket & 3-level constraint classification)
- `Becoming/BlanketWeights.lean` (Part 2: discrete conditional independence vs sparse coupling)
- `free-energy/LinearBlankets.lean` (Part 3: linear steady-state Helmholtz/Lyapunov, Footnote 13,
  and synchronous Euler–Maruyama discretization loss)

Grounded in `Dao.Core.Kernel.{Unfolding,Observation,FiniteLog}`.

## Honest Standing & Scope Caveats

1. **Near-definitional core.** Both the four-part coupling laws (`innerThroughSensory`,
   `worldThroughActive`) and the detailed-balance theorem (`crossFormOfDetailedBalance`) are
   near-definitional: the latter is Kelly's theorem (Kelly 1979, Theorem 9.3, p. 189) specialized
   to a single internal site with rate ratios in place of rates. Their value lies in making the
   exact boundary conditions explicit and in the 3-level classification of when a blanket constrains.
2. **Purely algebraic linear theory.** Part 3 states steady-state, Helmholtz/Lyapunov, Footnote 13,
   and synchronous Euler–Maruyama identities purely algebraically over `Matrix n n ℝ`. There is
   no stochastic integral, SDE, or Langevin measure theory in Mathlib here; the correspondences
   (`B S + S Bᵀ = 2 D` for OU steady covariance, zero precision entry ↔ Gaussian conditional
   independence, `S = A S Aᵀ + 2 h D` for synchronous EM steady covariance) are external modeling
   bridges.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Dao.Analysis.Dynamics.MarkovBlanketCritique

open Dao.Core.Kernel.Observation

/-! ## Part 1: Coupling Blanket & 3-Level Constraint Classification -/

section Coupling

/-- Four-part state partition: internal, sensory, active, external. -/
structure Parts (I S A E : Type*) where
  internal : I
  sensory : S
  active : A
  external : E

theorem partsEq {I S A E : Type*} {x y : Parts I S A E}
    (hi : x.internal = y.internal) (hs : x.sensory = y.sensory)
    (ha : x.active = y.active) (he : x.external = y.external) : x = y := by
  cases x; cases y; simp_all

def innerReads {I S A E : Type*} (x : Parts I S A E) : I × S × A :=
  (x.internal, x.sensory, x.active)

def innerParts {I S A E : Type*} (x : Parts I S A E) : I × A :=
  (x.internal, x.active)

def worldReads {I S A E : Type*} (x : Parts I S A E) : S × A × E :=
  (x.sensory, x.active, x.external)

def worldParts {I S A E : Type*} (x : Parts I S A E) : S × E :=
  (x.sensory, x.external)

/-- A deterministic four-part law with sparse Markov-blanket coupling:
internal and active next states read only `(internal, sensory, active)`;
sensory and external next states read only `(sensory, active, external)`. -/
structure Blanketed (I S A E : Type*) where
  nextInternal : I → S → A → I
  nextSensory : S → A → E → S
  nextActive : I → S → A → A
  nextExternal : S → A → E → E

namespace Blanketed

variable {I S A E : Type*}

def step (b : Blanketed I S A E) (x : Parts I S A E) : Parts I S A E :=
  ⟨b.nextInternal x.internal x.sensory x.active,
   b.nextSensory x.sensory x.active x.external,
   b.nextActive x.internal x.sensory x.active,
   b.nextExternal x.sensory x.active x.external⟩

def course (b : Blanketed I S A E) (x : Parts I S A E) : ℕ → Parts I S A E
  | 0 => x
  | n + 1 => b.step (b.course x n)

/-- Viewed as a `Dao.Core.Kernel.Unfolding.Process` with trivial action. -/
def toProcess (b : Blanketed I S A E) : Dao.Core.Kernel.Unfolding.Process (Parts I S A E) Unit where
  step x _ y := y = b.step x

/-- Inner-side unfolding: courses starting at the same `(internal, active)` and agreeing on the
sensory course before step `n` agree on `(internal, active)` at step `n`. -/
theorem innerThroughSensory (b : Blanketed I S A E) {x y : Parts I S A E}
    (hi : x.internal = y.internal) (ha : x.active = y.active) :
    ∀ n, (∀ k, k < n → (b.course x k).sensory = (b.course y k).sensory) →
      (b.course x n).internal = (b.course y n).internal ∧
      (b.course x n).active = (b.course y n).active
  | 0, _ => ⟨hi, ha⟩
  | n + 1, hs => by
    have ⟨hni, hna⟩ := b.innerThroughSensory hi ha n fun k hk => hs k (Nat.lt_succ_of_lt hk)
    have hns := hs n (Nat.lt_succ_self n)
    simp only [course, step, hni, hns, hna, and_self]

/-- World-side unfolding: courses starting at the same `(sensory, external)` and agreeing on the
active course before step `n` agree on `(sensory, external)` at step `n`. -/
theorem worldThroughActive (b : Blanketed I S A E) {x y : Parts I S A E}
    (hs : x.sensory = y.sensory) (he : x.external = y.external) :
    ∀ n, (∀ k, k < n → (b.course x k).active = (b.course y k).active) →
      (b.course x n).sensory = (b.course y n).sensory ∧
      (b.course x n).external = (b.course y n).external
  | 0, _ => ⟨hs, he⟩
  | n + 1, ha => by
    have ⟨hns, hne⟩ := b.worldThroughActive hs he n fun k hk => ha k (Nat.lt_succ_of_lt hk)
    have hna := ha n (Nat.lt_succ_self n)
    simp only [course, step, hns, hna, hne, and_self]

/-- No `FiberSplit` between `innerReads` and any predicate on the inner side's next state:
external differences alone cannot change `(nextInternal, nextActive)`. -/
theorem noInnerFiberSplit (b : Blanketed I S A E) (Q : I × A → Prop) :
    ¬ FiberSplit innerReads (fun x => Q (innerParts (b.step x))) := by
  rintro ⟨x, y, hEq, hQx, hQy⟩
  have hi : x.internal = y.internal := congrArg Prod.fst hEq
  have hs : x.sensory = y.sensory := congrArg (fun v => v.2.1) hEq
  have ha : x.active = y.active := congrArg (fun v => v.2.2) hEq
  have hSame : innerParts (b.step x) = innerParts (b.step y) := by
    simp [innerParts, step, hi, hs, ha]
  exact hQy (Eq.mp (congrArg Q hSame) hQx)

end Blanketed

/-- A family of trajectories is part-by-part consistent with a blanket partition when equal
inner-reads yield equal next inner-parts and equal world-reads yield equal next world-parts. -/
def BlanketConsistentFamily {I S A E M : Type*}
    (H : (ℕ → Parts I S A E) → (ℕ → M) → Prop) : Prop :=
  (∀ h m h' m' i j, H h m → H h' m' →
    innerReads (h i) = innerReads (h' j) → m i = m' j →
    innerParts (h (i + 1)) = innerParts (h' (j + 1))) ∧
  (∀ h m h' m' i j, H h m → H h' m' →
    worldReads (h i) = worldReads (h' j) → m i = m' j →
    worldParts (h (i + 1)) = worldParts (h' (j + 1)))

/-- Plain trajectory consistency (determinism of the whole state transition). -/
def ConsistentFamily {X M : Type*} (H : (ℕ → X) → (ℕ → M) → Prop) : Prop :=
  ∀ h m h' m' i j, H h m → H h' m' → h i = h' j → m i = m' j → h (i + 1) = h' (j + 1)

theorem BlanketConsistentFamily.mono {I S A E M : Type*}
    {H H' : (ℕ → Parts I S A E) → (ℕ → M) → Prop}
    (cons : BlanketConsistentFamily H) (sub : ∀ h m, H' h m → H h m) :
    BlanketConsistentFamily H' :=
  ⟨fun h m h' m' i j hm hm' ha hmv => cons.1 h m h' m' i j (sub _ _ hm) (sub _ _ hm') ha hmv,
   fun h m h' m' i j hm hm' hw hmv => cons.2 h m h' m' i j (sub _ _ hm) (sub _ _ hm') hw hmv⟩

theorem blanketedCoursesConsistent {I S A E : Type*} (b : Blanketed I S A E) :
    BlanketConsistentFamily (fun (h : ℕ → Parts I S A E) (_ : ℕ → Unit) =>
      ∃ x, ∀ n, h n = b.course x n) := by
  refine ⟨?_, ?_⟩
  · rintro h m h' m' i j ⟨x, hx⟩ ⟨y, hy⟩ hEq _
    have hi : (h i).internal = (h' j).internal := congrArg Prod.fst hEq
    have hs : (h i).sensory = (h' j).sensory := congrArg (fun v => v.2.1) hEq
    have ha : (h i).active = (h' j).active := congrArg (fun v => v.2.2) hEq
    rw [hx (i + 1), hy (j + 1), Blanketed.course, Blanketed.course,
        ← hx i, ← hy j]
    simp [Blanketed.step, innerParts, hi, hs, ha]
  · rintro h m h' m' i j ⟨x, hx⟩ ⟨y, hy⟩ hEq _
    have hs : (h i).sensory = (h' j).sensory := congrArg Prod.fst hEq
    have ha : (h i).active = (h' j).active := congrArg (fun v => v.2.1) hEq
    have he : (h i).external = (h' j).external := congrArg (fun v => v.2.2) hEq
    rw [hx (i + 1), hy (j + 1), Blanketed.course, Blanketed.course,
        ← hx i, ← hy j]
    simp [Blanketed.step, worldParts, hs, ha, he]

/-! ### Level 1: Course-reading / post-hoc or constant readings constrain nothing -/

/-- A clocked blanketed law whose external part carries `(courseIndex, step)`. -/
def clocked {ρ α : Type*} (x : ρ → ℕ → α) : Blanketed α α Unit (ρ × ℕ) where
  nextInternal _ s _ := s
  nextSensory _ _ e := x e.1 (e.2 + 1)
  nextActive _ _ _ := ()
  nextExternal _ _ e := (e.1, e.2 + 1)

/-- **Level 1 (clocked / post-hoc reading constrains nothing).** Every indexed family of courses
`x : ρ → ℕ → α` is realized identically as the internal course of a `Blanketed` law whose external
state carries the course label and clock step. -/
theorem clockedCourseAlwaysBlanketed {ρ α : Type*} (x : ρ → ℕ → α) (r : ρ) :
    ∀ n, (clocked x).course ⟨x r 0, x r 1, (), (r, 1)⟩ n =
      ⟨x r n, x r (n + 1), (), (r, n + 1)⟩
  | 0 => rfl
  | n + 1 => by
    rw [Blanketed.course, clockedCourseAlwaysBlanketed x r n]
    rfl

/-- Two Boolean courses that agree at step 0 and diverge at step 1 (not consistent as a plain
family, yet realized by `clocked`). -/
def parting : Bool → ℕ → Bool
  | false, _ => false
  | true, 0 => false
  | true, _ + 1 => true

theorem clockedWitnessNotConsistent :
    ¬ ConsistentFamily (fun (h : ℕ → Bool) (_ : ℕ → Unit) => ∃ r, h = parting r) ∧
    BlanketConsistentFamily (fun (h : ℕ → Parts Bool Bool Unit (Bool × ℕ)) (_ : ℕ → Unit) =>
      ∃ x, ∀ n, h n = (clocked parting).course x n) := by
  refine ⟨?_, blanketedCoursesConsistent (clocked parting)⟩
  intro hCons
  have hEq : parting false 0 = parting true 0 := rfl
  have hNext : parting false 1 = parting true 1 :=
    hCons (parting false) (fun _ => ()) (parting true) (fun _ => ()) 0 0
      ⟨false, rfl⟩ ⟨true, rfl⟩ hEq rfl
  exact Bool.noConfusion hNext

def readFamily {X I S A E M : Type*} (π : X → Parts I S A E)
    (H : (ℕ → X) → (ℕ → M) → Prop) : (ℕ → Parts I S A E) → (ℕ → M) → Prop :=
  fun g m => ∃ h, H h m ∧ ∀ n, g n = π (h n)

/-- **Level 1 (constant reading constrains nothing).** Under a constant trivial partition every
family is blanket-consistent. -/
theorem constReadingAlwaysBlanketed {X M : Type*} (H : (ℕ → X) → (ℕ → M) → Prop) :
    BlanketConsistentFamily
      (readFamily (fun _ => (⟨(), (), (), ()⟩ : Parts Unit Unit Unit Unit)) H) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-! ### Level 2: Whole-configuration reading recovers plain determinism -/

def whole {X : Type*} (x : X) : Parts X Unit Unit Unit := ⟨x, (), (), ()⟩

/-- **Level 2.** Under the whole-configuration partition, blanket consistency is equivalent to
plain deterministic consistency. -/
theorem wholeIffConsistent {X M : Type*} {H : (ℕ → X) → (ℕ → M) → Prop} :
    BlanketConsistentFamily (readFamily whole H) ↔ ConsistentFamily H := by
  constructor
  · intro cons h m h' m' i j hm hm' hEq hmv
    have read1 : readFamily whole H (fun n => whole (h n)) m := ⟨h, hm, fun _ => rfl⟩
    have read2 : readFamily whole H (fun n => whole (h' n)) m' := ⟨h', hm', fun _ => rfl⟩
    have hInner := cons.1 _ m _ m' i j read1 read2 (by simp [innerReads, whole, hEq]) hmv
    exact congrArg Prod.fst hInner
  · intro cons
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    rintro g m g' m' i j ⟨h, hm, hg⟩ ⟨h', hm', hg'⟩ hEq hmv
    have hi : h i = h' j := by
      have := congrArg Prod.fst hEq
      rw [hg i, hg' j] at this
      exact this
    have hNext := cons h m h' m' i j hm hm' hi hmv
    simp [innerParts, hg (i + 1), hg' (j + 1), whole, hNext]

/-! ### Level 3: Fixed sparse prior partition refuted on a single run -/

namespace ReadsExternal

inductive Three
  | first | second | third

def next : Three → Three
  | .first => .second
  | .second => .third
  | .third => .first

def isFirst : Three → Bool
  | .first => true
  | .second => false
  | .third => false

def step (x : Parts Bool Unit Unit Three) : Parts Bool Unit Unit Three :=
  ⟨isFirst x.external, (), (), next x.external⟩

def start : Parts Bool Unit Unit Three := ⟨false, (), (), .first⟩

def run : ℕ → Parts Bool Unit Unit Three
  | 0 => start
  | n + 1 => step (run n)

theorem internalCourse :
    (run 0).internal = false ∧ (run 1).internal = true ∧ (run 2).internal = false ∧
      (run 3).internal = false ∧ (run 4).internal = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Level 3 (refutation on one run).** At steps 2 and 3, `(internal, sensory, active)` coincide
(`(false, (), ())`), yet the next internal states differ (`false` vs `true`). -/
theorem readsExternalNotConsistent :
    ¬ BlanketConsistentFamily
      (fun (h : ℕ → Parts Bool Unit Unit Three) (_ : ℕ → Unit) => h = run) := by
  intro cons
  have hNext := cons.1 run (fun _ => ()) run (fun _ => ()) 2 3 rfl rfl rfl rfl
  exact Bool.noConfusion (congrArg Prod.fst hNext)

/-- No `Blanketed` law on these four types can generate `ReadsExternal.run`. -/
theorem readsExternalNotBlanketed :
    ¬ ∃ (b : Blanketed Bool Unit Unit Three) (x : Parts Bool Unit Unit Three),
      ∀ n, b.course x n = run n := by
  rintro ⟨b, x, hx⟩
  apply readsExternalNotConsistent
  exact (blanketedCoursesConsistent b).mono fun h _ hEq =>
    ⟨x, fun n => by rw [hEq, hx n]⟩

/-- Yet under the whole-configuration reading the very same run is blanket-consistent. -/
theorem readsExternalWholeConsistent :
    BlanketConsistentFamily
      (readFamily whole (fun (h : ℕ → Parts Bool Unit Unit Three) (_ : ℕ → Unit) => h = run)) := by
  refine wholeIffConsistent.mpr ?_
  intro h _ h' _ i j hh hh' hEq _
  subst hh; subst hh'
  exact congrArg step hEq

end ReadsExternal

end Coupling

/-! ## Part 2: Discrete Statistical Blanket vs Sparse Coupling -/

section DiscreteWeights

/-- Sum of `f` over a list of `ℕ` weights (self-contained, no `Becoming.*` import). -/
def total {α : Type*} (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun x acc => f x + acc) 0

/-- Weighted mass of a Boolean event over a list. -/
def mass {α : Type*} (l : List α) (w : α → ℕ) (e : α → Bool) : ℕ :=
  total l fun x => if e x then w x else 0

/-- Rational share `(part, whole)` as a pair of naturals to avoid division by zero. -/
structure Share where
  part : ℕ
  whole : ℕ

def Share.Same (a b : Share) : Prop :=
  a.part * b.whole = b.part * a.whole

def share {α : Type*} (l : List α) (w : α → ℕ) (e : α → Bool) : Share :=
  ⟨mass l w e, total l w⟩

def restrict {α : Type*} (r : α → Bool) (w : α → ℕ) (x : α) : ℕ :=
  if r x then w x else 0

def pairs {α β : Type*} (la : List α) (lb : List β) : List (α × β) :=
  la.flatMap fun a => lb.map fun b => (a, b)

/-- Reflexive-transitive closure of a relation. -/
inductive RelClosure {α : Type*} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : RelClosure r a a
  | step {a b c : α} : r a b → RelClosure r b c → RelClosure r a c

theorem totalCongr {α : Type*} {f g : α → ℕ} (h : ∀ x, f x = g x) :
    ∀ l : List α, total l f = total l g
  | [] => rfl
  | x :: xs => by
    simp only [total, List.foldr_cons]
    have ih := totalCongr h xs
    simp only [total] at ih
    rw [h x, ih]

theorem totalCongrOn {α : Type*} {f g : α → ℕ} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → total l f = total l g
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := totalCongrOn fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [total, List.foldr_cons]
    simp only [total] at hxs
    rw [hx, hxs]

theorem totalMul {α : Type*} (c : ℕ) (f : α → ℕ) :
    ∀ l : List α, total l (fun x => c * f x) = c * total l f
  | [] => by simp [total]
  | x :: xs => by
    simp only [total, List.foldr_cons]
    have ih := totalMul c f xs
    simp only [total] at ih
    rw [ih, Nat.mul_add]

theorem totalMulTotal {α β : Type*} (f : α → ℕ) (g : β → ℕ) (as : List α) (bs : List β) :
    total as (fun a => total bs fun b => f a * g b) = total as f * total bs g := by
  have h1 : total as (fun a => total bs fun b => f a * g b) =
      total as (fun a => f a * total bs g) :=
    totalCongr (fun a => totalMul (f a) g bs) as
  rw [h1]
  calc total as (fun a => f a * total bs g)
      = total as (fun a => total bs g * f a) := totalCongr (fun a => Nat.mul_comm _ _) as
    _ = total bs g * total as f := totalMul (total bs g) f as
    _ = total as f * total bs g := Nat.mul_comm _ _

theorem totalPairs {α β : Type*} (la : List α) (lb : List β) (f : α × β → ℕ) :
    total (pairs la lb) f = total la (fun a => total lb fun b => f (a, b)) := by
  induction la with
  | nil => rfl
  | cons a as ih =>
    have hAppend : ∀ (l₁ l₂ : List (α × β)), total (l₁ ++ l₂) f = total l₁ f + total l₂ f := by
      intro l₁ l₂; induction l₁ with
      | nil => simp [total]
      | cons x xs ihx =>
        simp only [List.cons_append, total, List.foldr_cons]
        simp only [total] at ihx
        rw [ihx, Nat.add_assoc]
    have hMap : ∀ (l : List β), total (l.map fun b => (a, b)) f = total l (fun b => f (a, b)) := by
      intro l; induction l with
      | nil => rfl
      | cons b bs ihb =>
        simp only [List.map_cons, total, List.foldr_cons]
        simp only [total] at ihb
        rw [ihb]
    simp only [pairs, List.flatMap_cons, hAppend, hMap]
    simp only [total, List.foldr_cons]
    simp only [pairs, total] at ih
    rw [ih]

theorem leTotalOfMem {α : Type*} {q : α → ℕ} :
    ∀ {l : List α} {x : α}, x ∈ l → q x ≤ total l q
  | _ :: xs, _, List.Mem.head _ => by simp [total]
  | y :: xs, x, List.Mem.tail _ h => by
    simp only [total, List.foldr_cons]
    exact Nat.le_trans (leTotalOfMem h) (Nat.le_add_left _ _)

/-- Cross form: at every blanket state `b`, `w i b e * w i' b e' = w i b e' * w i' b e`. -/
def CrossForm {I B E : Type*} (w : I → B → E → ℕ) : Prop :=
  ∀ i i' b e e', w i b e * w i' b e' = w i b e' * w i' b e

def CrossFormOn {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ) : Prop :=
  ∀ i i' b e e', i ∈ li → i' ∈ li → e ∈ le → e' ∈ le →
    w i b e * w i' b e' = w i b e' * w i' b e

/-- Detailed balance of internal moves at fixed blanket and external states. -/
def DetailedBalance {I B E : Type*} (w : I → B → E → ℕ) (rate : B → E → I → I → ℕ) : Prop :=
  ∀ i i' b e, w i b e * rate b e i i' = w i' b e * rate b e i' i

theorem crossOfMove {a a' c c' r r' s s' : ℕ} (hr : 0 < r) (hs : 0 < s')
    (ha : a * r = a' * r') (hc : c * s = c' * s') (hRatio : r * s' = r' * s) :
    a * c' = a' * c := by
  have key : a * c' * (r * s') = a' * c * (r * s') := by
    calc a * c' * (r * s') = (a * r) * (c' * s') := by ring
      _ = (a' * r') * (c * s) := by rw [ha, ← hc]
      _ = a' * c * (r' * s) := by ring
      _ = a' * c * (r * s') := by rw [hRatio]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hr hs) key

theorem crossTrans {wi wi' wj wj' wk wk' : ℕ} (hj : 0 < wj) (hj' : 0 < wj')
    (h1 : wi * wj' = wi' * wj) (h2 : wj * wk' = wj' * wk) :
    wi * wk' = wi' * wk := by
  have key : wi * wk' * (wj * wj') = wi' * wk * (wj * wj') := by
    calc wi * wk' * (wj * wj') = (wi * wj') * (wj * wk') := by ring
      _ = (wi' * wj) * (wj' * wk) := by rw [h1, h2]
      _ = wi' * wk * (wj * wj') := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hj hj') key

/-- **Kelly (1979, Thm 9.3) at one internal site (near-definitional).**
When internal moves are in detailed balance with a positive weighting, lie in one connected
component of moves present at every external state, and have external-independent rate ratios,
the weighting satisfies the global `CrossForm`. -/
theorem crossFormOfDetailedBalance {I B E : Type*} (w : I → B → E → ℕ)
    (rate : B → E → I → I → ℕ) (move : B → I → I → Prop)
    (pos : ∀ i b e, 0 < w i b e)
    (bal : DetailedBalance w rate)
    (present : ∀ b e i i', move b i i' → 0 < rate b e i i')
    (ratio : ∀ b e e' i i', move b i i' →
      rate b e i i' * rate b e' i' i = rate b e i' i * rate b e' i i')
    (joined : ∀ b i i', RelClosure (move b) i i') :
    CrossForm w := by
  intro i i' b e e'
  have step : ∀ a c, RelClosure (move b) a c → w a b e * w c b e' = w a b e' * w c b e := by
    intro a c h
    induction h with
    | refl x => exact Nat.mul_comm _ _
    | @step x y z hxy _ ih =>
      have hRevPos : 0 < rate b e' y x := by
        have hpos := Nat.mul_pos (pos x b e') (present b e' x y hxy)
        rw [bal x y b e'] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have h1 : w x b e * w y b e' = w x b e' * w y b e := by
        have h := crossOfMove (a := w x b e) (a' := w y b e) (c := w x b e') (c' := w y b e')
          (present b e x y hxy) hRevPos (bal x y b e) (bal x y b e') (ratio b e e' x y hxy)
        exact h.trans (Nat.mul_comm _ _)
      exact crossTrans (pos y b e) (pos y b e') h1 ih
  exact step i i' (joined b i i')

theorem crossFormOfDetailedBalanceUnread {I B E : Type*} (w : I → B → E → ℕ)
    (rate : B → I → I → ℕ) (move : B → I → I → Prop)
    (pos : ∀ i b e, 0 < w i b e)
    (bal : DetailedBalance w (fun b _ => rate b))
    (present : ∀ b i i', move b i i' → 0 < rate b i i')
    (joined : ∀ b i i', RelClosure (move b) i i') :
    CrossForm w :=
  crossFormOfDetailedBalance w (fun b _ => rate b) move pos bal
    (fun b _ i i' h => present b i i' h)
    (fun _ _ _ _ _ _ => Nat.mul_comm _ _)
    joined

theorem ratioOfCrossForm {I B E : Type*} (w : I → B → E → ℕ)
    (rate : B → E → I → I → ℕ)
    (pos : ∀ i b e, 0 < w i b e)
    (bal : DetailedBalance w rate)
    (cross : CrossForm w)
    (b : B) (e e' : E) (i i' : I) :
    rate b e i i' * rate b e' i' i = rate b e i' i * rate b e' i i' := by
  have key : rate b e i i' * rate b e' i' i * (w i b e * w i' b e') =
      rate b e i' i * rate b e' i i' * (w i b e * w i' b e') := by
    calc rate b e i i' * rate b e' i' i * (w i b e * w i' b e')
        = (w i b e * rate b e i i') * (w i' b e' * rate b e' i' i) := by ring
      _ = (w i' b e * rate b e i' i) * (w i b e' * rate b e' i i') := by
          rw [bal i i' b e, bal i' i b e']
      _ = rate b e i' i * rate b e' i i' * (w i b e' * w i' b e) := by ring
      _ = rate b e i' i * rate b e' i i' * (w i b e * w i' b e') := by
          rw [cross i i' b e e']
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos i b e) (pos i' b e')) key

def internalWeight {I B E : Type*} (le : List E) (w : I → B → E → ℕ) (i : I) (b : B) : ℕ :=
  total le fun e => w i b e

def externalWeight {I B E : Type*} (li : List I) (w : I → B → E → ℕ) (b : B) (e : E) : ℕ :=
  total li fun i => w i b e

def blanketWeight {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ) (b : B) : ℕ :=
  total li fun i => total le fun e => w i b e

def FactorsGiven {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ) : Prop :=
  ∀ i b e, i ∈ li → e ∈ le →
    w i b e * blanketWeight li le w b = internalWeight le w i b * externalWeight li w b e

def atBlanket {I B E : Type*} (w : I → B → E → ℕ) (b : B) (c : I × E) : ℕ :=
  w c.1 b c.2

/-- Conditional independence of internal and external events given each blanket state `b`. -/
def IndependentGiven {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ) : Prop :=
  ∀ (b : B) (ev : I → Bool) (r : E → Bool),
    (share (pairs li le) (restrict (fun c => r c.2) (atBlanket w b)) (fun c => ev c.1)).Same
      (share (pairs li le) (atBlanket w b) (fun c => ev c.1))

theorem crossFormOnOfCrossForm {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ)
    (cross : CrossForm w) : CrossFormOn li le w :=
  fun i i' b e e' _ _ _ _ => cross i i' b e e'

theorem factorsGivenOfCrossFormOn {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ)
    (cross : CrossFormOn li le w) : FactorsGiven li le w := by
  intro i b e hi he
  have h1 : w i b e * blanketWeight li le w b =
      total li (fun i' => total le fun e' => w i b e * w i' b e') := by
    rw [blanketWeight, ← totalMul]
    exact totalCongr (fun i' => (totalMul (w i b e) (fun e' => w i' b e') le).symm) li
  have h2 : total li (fun i' => total le fun e' => w i b e * w i' b e') =
      total li (fun i' => total le fun e' => w i b e' * w i' b e) :=
    totalCongrOn fun i' hi' => totalCongrOn fun e' he' => cross i i' b e e' hi hi' he he'
  have h3 : total li (fun i' => total le fun e' => w i b e' * w i' b e) =
      externalWeight li w b e * internalWeight le w i b := by
    rw [totalCongr (fun i' => totalCongr (fun e' => Nat.mul_comm _ _) le) li]
    exact totalMulTotal (fun i' => w i' b e) (fun e' => w i b e') li le
  exact h1.trans (h2.trans (h3.trans (Nat.mul_comm _ _)))

theorem massMulLeft {α : Type*} (c : ℕ) (w : α → ℕ) (e : α → Bool) :
    ∀ l : List α, c * mass l w e = mass l (fun x => c * w x) e
  | [] => by simp [mass, total]
  | x :: xs => by
    simp only [mass, total, List.foldr_cons]
    have ih := massMulLeft c w e xs
    simp only [mass, total] at ih
    cases e x <;> simp [ih, Nat.mul_add]

theorem massMulRight {α : Type*} (c : ℕ) (w : α → ℕ) (e : α → Bool) :
    ∀ l : List α, mass l w e * c = mass l (fun x => w x * c) e
  | [] => by simp [mass, total]
  | x :: xs => by
    simp only [mass, total, List.foldr_cons]
    have ih := massMulRight c w e xs
    simp only [mass, total] at ih
    cases e x <;> simp [ih, Nat.add_mul]

theorem massCongrOn {α : Type*} {w w' : α → ℕ} {e : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, w x = w' x) → mass l w e = mass l w' e
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := massCongrOn (e := e) fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [mass, total, List.foldr_cons]
    simp only [mass, total] at hxs
    rw [hx, hxs]

theorem massAtBlanket {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ)
    (b : B) (p : I → Bool) (q : E → Bool) :
    mass (pairs li le) (atBlanket w b) (fun c => p c.1 && q c.2) =
      mass li (fun i => mass le (fun e => w i b e) q) p := by
  simp only [mass]
  rw [totalPairs]
  refine totalCongr (fun i => ?_) li
  cases hp : p i <;> simp [atBlanket, hp]
  induction le with
  | nil => rfl
  | cons e es ih =>
    simp only [total, List.foldr_cons]
    simp only [total] at ih
    rw [ih]

theorem totalAtBlanket {I B E : Type*} (li : List I) (le : List E) (w : I → B → E → ℕ) (b : B) :
    total (pairs li le) (atBlanket w b) = blanketWeight li le w b := by
  rw [totalPairs]; rfl

theorem massAll {α : Type*} (f : α → ℕ) (l : List α) :
    mass l f (fun _ => true) = total l f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass, total, List.foldr_cons, ite_true]

theorem totalSwap {α β : Type*} (la : List α) (lb : List β) (f : α → β → ℕ) :
    total la (fun a => total lb fun b => f a b) = total lb (fun b => total la fun a => f a b) := by
  induction la with
  | nil =>
    induction lb with
    | nil => rfl
    | cons _ _ ih =>
      simp only [total, List.foldr_cons, List.foldr_nil, Nat.zero_add] at ih ⊢
      exact ih
  | cons a as iha =>
    simp only [total, List.foldr_cons]
    simp only [total] at iha
    rw [iha]
    clear iha
    induction lb with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.foldr_cons] at ihb ⊢
      omega

theorem massZeroOfZero {α : Type*} (l : List α) (e : α → Bool) :
    mass l (fun _ => 0) e = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass, total, List.foldr_cons, ite_self, Nat.zero_add] at ih ⊢
    exact ih

theorem independentGivenOfFactorsGiven {I B E : Type*} (li : List I) (le : List E)
    (w : I → B → E → ℕ) (held : FactorsGiven li le w) : IndependentGiven li le w := by
  intro b ev r
  have hScaled (p : I → Bool) (q : E → Bool) :
      blanketWeight li le w b * mass li (fun i => mass le (fun e => w i b e) q) p =
      mass li (fun i => internalWeight le w i b) p * mass le (fun e => externalWeight li w b e) q := by
    rw [massMulLeft]
    calc mass li (fun i => blanketWeight li le w b * mass le (fun e => w i b e) q) p
        = mass li (fun i => mass le (fun e => blanketWeight li le w b * w i b e) q) p :=
          massCongrOn fun i _ => massMulLeft _ _ _ _
      _ = mass li (fun i => mass le (fun e => internalWeight le w i b * externalWeight li w b e) q) p :=
          massCongrOn fun i hi => massCongrOn fun e he => by rw [Nat.mul_comm, held i b e hi he]
      _ = mass li (fun i => internalWeight le w i b * mass le (fun e => externalWeight li w b e) q) p :=
          massCongrOn fun i _ => (massMulLeft _ _ _ _).symm
      _ = mass li (fun i => internalWeight le w i b) p * mass le (fun e => externalWeight li w b e) q :=
          (massMulRight _ _ _ _).symm
  have hNum : mass (pairs li le) (restrict (fun c => r c.2) (atBlanket w b)) (fun c => ev c.1) =
      mass li (fun i => mass le (fun e => w i b e) r) ev := by
    have hEq : mass (pairs li le) (restrict (fun c => r c.2) (atBlanket w b)) (fun c => ev c.1) =
        mass (pairs li le) (atBlanket w b) (fun c => ev c.1 && r c.2) := by
      simp only [mass]
      refine totalCongr (fun c => ?_) _
      by_cases hev : ev c.1 = true <;> by_cases hr : r c.2 = true <;> simp [restrict, hev, hr]
    rw [hEq, massAtBlanket]
  have hDen : total (pairs li le) (restrict (fun c => r c.2) (atBlanket w b)) =
      mass li (fun i => mass le (fun e => w i b e) r) (fun _ => true) := by
    rw [← massAll, ← massAtBlanket]
    simp only [mass]
    refine totalCongr (fun c => ?_) _
    by_cases hr : r c.2 = true <;> simp [restrict, hr]
  have hNumAll : mass (pairs li le) (atBlanket w b) (fun c => ev c.1) =
      mass li (fun i => mass le (fun e => w i b e) (fun _ => true)) ev := by
    rw [← massAtBlanket]
    simp only [mass]
    exact totalCongr (fun c => by simp) _
  show mass (pairs li le) (restrict (fun c => r c.2) (atBlanket w b)) (fun c => ev c.1) *
        total (pairs li le) (atBlanket w b) =
      mass (pairs li le) (atBlanket w b) (fun c => ev c.1) *
        total (pairs li le) (restrict (fun c => r c.2) (atBlanket w b))
  rw [hNum, hDen, hNumAll, totalAtBlanket]
  set W := blanketWeight li le w b
  set M_ev_r := mass li (fun i => mass le (fun e => w i b e) r) ev
  set M_ev_1 := mass li (fun i => mass le (fun e => w i b e) (fun _ => true)) ev
  set M_1_r := mass li (fun i => mass le (fun e => w i b e) r) (fun _ => true)
  cases hW : W with
  | zero =>
    have h0 : ∀ i ∈ li, ∀ e ∈ le, w i b e = 0 := fun i hi e he =>
      Nat.eq_zero_of_le_zero (hW ▸ Nat.le_trans (leTotalOfMem (q := fun e => w i b e) he)
        (leTotalOfMem (q := fun i => total le fun e => w i b e) hi))
    have hM0 : M_ev_1 = 0 := by
      change mass li (fun i => mass le (fun e => w i b e) (fun _ => true)) ev = 0
      rw [massCongrOn (w' := fun _ => 0) fun i hi => by
        rw [massCongrOn (w' := fun _ => 0) fun e he => h0 i hi e he]
        exact massZeroOfZero le _]
      exact massZeroOfZero li ev
    simp [hM0]
  | succ n =>
    have hPos : 0 < n + 1 := Nat.succ_pos n
    have hKey : (n + 1) * (M_ev_r * (n + 1)) = (n + 1) * (M_ev_1 * M_1_r) := by
      rw [← hW]
      calc W * (M_ev_r * W)
          = (W * M_ev_r) * W := by ring
        _ = (mass li (fun i => internalWeight le w i b) ev *
              mass le (fun e => externalWeight li w b e) r) * W := by rw [hScaled ev r]
        _ = (mass li (fun i => internalWeight le w i b) ev *
              mass le (fun e => externalWeight li w b e) (fun _ => true)) *
              mass le (fun e => externalWeight li w b e) r := by
            have hTot : W = mass le (fun e => externalWeight li w b e) (fun _ => true) := by
              rw [massAll]
              exact totalSwap li le (fun i e => w i b e)
            rw [hTot]; ring
        _ = (W * M_ev_1) * mass le (fun e => externalWeight li w b e) r := by
            rw [hScaled ev (fun _ => true)]
        _ = M_ev_1 * (mass li (fun i => internalWeight le w i b) (fun _ => true) *
              mass le (fun e => externalWeight li w b e) r) := by
            have hTotI : W = mass li (fun i => internalWeight le w i b) (fun _ => true) := by
              rw [massAll]; rfl
            rw [← hTotI]; ring
        _ = M_ev_1 * (W * M_1_r) := by rw [hScaled (fun _ => true) r]
        _ = W * (M_ev_1 * M_1_r) := by ring
    exact Nat.eq_of_mul_eq_mul_left hPos hKey

theorem independentGivenOfCrossFormOn {I B E : Type*} (li : List I) (le : List E)
    (w : I → B → E → ℕ) (cross : CrossFormOn li le w) : IndependentGiven li le w :=
  independentGivenOfFactorsGiven li le w (factorsGivenOfCrossFormOn li le w cross)

theorem independentGivenOfDetailedBalance {I B E : Type*} (li : List I) (le : List E)
    (w : I → B → E → ℕ) (rate : B → E → I → I → ℕ) (move : B → I → I → Prop)
    (pos : ∀ i b e, 0 < w i b e) (bal : DetailedBalance w rate)
    (present : ∀ b e i i', move b i i' → 0 < rate b e i i')
    (ratio : ∀ b e e' i i', move b i i' →
      rate b e i i' * rate b e' i' i = rate b e i' i * rate b e' i i')
    (joined : ∀ b i i', RelClosure (move b) i i') :
    IndependentGiven li le w :=
  independentGivenOfCrossFormOn li le w
    (crossFormOnOfCrossForm li le w
      (crossFormOfDetailedBalance w rate move pos bal present ratio joined))

/-! ### `LagRelay`: sparse coupling holds every step, steady state fails conditional independence -/

namespace LagRelay

abbrev State := Bool × Bool × Bool

/-- Internal flip rate: towards blanket `s` at 3, away at 1, reading NO external state. -/
def rate (s : Bool) (μ μ' : Bool) : ℕ :=
  if μ' = μ then 0 else if μ = s then 1 else 3

/-- Single-coordinate-flip generator with sparse coupling:
- external flips at 1 (reads nothing else);
- blanket flips towards external at 3, away at 1 (reads no internal state);
- internal flips towards blanket at 3, away at 1 (reads no external state). -/
def fullRate (x y : State) : ℕ :=
  match x, y with
  | (μ, s, e), (μ', s', e') =>
    if μ' ≠ μ ∧ s' = s ∧ e' = e then rate s μ μ'
    else if μ' = μ ∧ s' ≠ s ∧ e' = e then (if s = e then 1 else 3)
    else if μ' = μ ∧ s' = s ∧ e' ≠ e then 1 else 0

/-- Exact steady weights (inflow = outflow at all 8 states). -/
def weight : State → ℕ
  | (false, false, false) => 31 | (false, false, true) => 15
  | (false, true, false) => 9   | (false, true, true) => 17
  | (true, false, false) => 17  | (true, false, true) => 9
  | (true, true, false) => 15   | (true, true, true) => 31

def w (μ s e : Bool) : ℕ := weight (μ, s, e)

def flips (x : State) : List State :=
  match x with
  | (μ, s, e) => [(!μ, s, e), (μ, !s, e), (μ, s, !e)]

def inflow (x : State) : ℕ := total (flips x) fun y => weight y * fullRate y x
def outflow (x : State) : ℕ := weight x * total (flips x) fun y => fullRate x y

/-- Sparse coupling holds at every step: internal flip rates ignore `e`, and external/blanket
flip rates ignore `μ`. -/
theorem lagRelayCouplingSparse :
    (∀ μ μ' s e e', fullRate (μ, s, e) (μ', s, e) = fullRate (μ, s, e') (μ', s, e')) ∧
    (∀ μ μ' s s' e e',
      fullRate (μ, s, e) (μ, s', e') = fullRate (μ', s, e) (μ', s', e')) := by
  refine ⟨?_, ?_⟩
  · intro μ μ' s e e'; cases μ <;> cases μ' <;> cases s <;> cases e <;> cases e' <;> rfl
  · intro μ μ' s s' e e'
    cases μ <;> cases μ' <;> cases s <;> cases s' <;> cases e <;> cases e' <;> rfl

/-- The weights are steady: inflow equals outflow at all 8 states. -/
theorem steady (μ s e : Bool) : inflow (μ, s, e) = outflow (μ, s, e) := by
  cases μ <;> cases s <;> cases e <;> rfl

/-- **`LagRelay` counterexample**: sparse coupling holds every step and the weights are steady,
yet conditional independence given the blanket fails (`46 * 24 ≠ 15 * 72` at `s = false`). -/
theorem lagRelayCoupledNotIndependentGiven :
    ¬ IndependentGiven [false, true] [false, true] w := by
  intro h
  have hFalse := h false (fun μ => !μ) (fun e => e)
  change 15 * 72 = 46 * 24 at hFalse
  omega

/-- Because internal rates ignore external states, failure of conditional independence forces
violation of detailed balance: the steady state circulates through the internal moves. -/
theorem circulates : ¬ DetailedBalance w (fun s _ => rate s) := by
  intro bal
  apply lagRelayCoupledNotIndependentGiven
  refine independentGivenOfDetailedBalance [false, true] [false, true] w
    (fun s _ => rate s) (fun _ μ μ' => μ ≠ μ') ?_ bal ?_ ?_ ?_
  · intro μ s e; cases μ <;> cases s <;> cases e <;> exact Nat.succ_pos _
  · intro s _ μ μ' ne; cases s <;> cases μ <;> cases μ' <;> simp_all [rate]
  · intro _ _ _ _ _ _; exact Nat.mul_comm _ _
  · intro _ μ μ'; cases μ <;> cases μ'
    · exact .refl false
    · exact .step (fun h => Bool.noConfusion h) (.refl true)
    · exact .step (fun h => Bool.noConfusion h) (.refl false)
    · exact .refl true

end LagRelay

/-! ### `SynchronousCopy`: exact copy keeps conditional independence; 1-in-4 miss loses it -/

namespace SynchronousCopy

def externalStep (e e' : Bool) : ℕ := if e' = e then 3 else 1
def sensoryStep (miss : ℕ) (e s' : Bool) : ℕ := if s' = e then 4 - miss else miss
def internalStep (s μ' : Bool) : ℕ := if μ' = s then 4 else 0

def kernel (miss : ℕ) (x y : Bool × Bool × Bool) : ℕ :=
  match x, y with
  | (_, s, e), (μ', s', e') => internalStep s μ' * sensoryStep miss e s' * externalStep e e'

def states : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

def exactWeight : Bool × Bool × Bool → ℕ
  | (false, false, false) => 9 | (false, false, true) => 3
  | (false, true, false) => 1  | (false, true, true) => 3
  | (true, false, false) => 3  | (true, false, true) => 1
  | (true, true, false) => 3   | (true, true, true) => 9

def noisyWeight : Bool × Bool × Bool → ℕ
  | (false, false, false) => 6 | (false, false, true) => 3
  | (false, true, false) => 3  | (false, true, true) => 4
  | (true, false, false) => 4  | (true, false, true) => 3
  | (true, true, false) => 3   | (true, true, true) => 6

def exactW (μ s e : Bool) : ℕ := exactWeight (μ, s, e)
def noisyW (μ s e : Bool) : ℕ := noisyWeight (μ, s, e)

theorem exactSteady (μ s e : Bool) :
    total states (fun x => exactWeight x * kernel 0 x (μ, s, e)) = 64 * exactWeight (μ, s, e) := by
  cases μ <;> cases s <;> cases e <;> rfl

theorem noisySteady (μ s e : Bool) :
    total states (fun x => noisyWeight x * kernel 1 x (μ, s, e)) = 64 * noisyWeight (μ, s, e) := by
  cases μ <;> cases s <;> cases e <;> rfl

theorem exactIndependentGiven (li le : List Bool) : IndependentGiven li le exactW :=
  independentGivenOfCrossFormOn li le exactW (crossFormOnOfCrossForm li le exactW fun μ μ' s e e' => by
    cases μ <;> cases μ' <;> cases s <;> cases e <;> cases e' <;> rfl)

theorem noisyNotIndependentGiven : ¬ IndependentGiven [false, true] [false, true] noisyW := by
  intro h
  have hFalse := h false (fun μ => !μ) (fun e => e)
  change 3 * 16 = 9 * 6 at hFalse
  omega

end SynchronousCopy

/-! ### `Uncovered`: `CrossFormOn` on non-covering lists does not imply `CrossForm` -/

namespace Uncovered

def w (μ : ReadsExternal.Three) (_b : Unit) (e : ReadsExternal.Three) : ℕ :=
  match μ, e with
  | .first, .first => 1
  | .second, .second => 1
  | _, _ => 0

theorem crossFormOn : CrossFormOn [ReadsExternal.Three.third] [ReadsExternal.Three.third] w := by
  intro i i' b e e' hi hi' _ _
  simp only [List.mem_singleton] at hi hi'
  subst hi; subst hi'
  rfl

theorem notCrossForm : ¬ CrossForm w := by
  intro h
  have h1 := h .first .second () .first .second
  change 1 * 1 = 0 * 0 at h1
  omega

end Uncovered

end DiscreteWeights

/-! ## Part 3: Linear Steady States (Algebraic Only) -/

section Linear

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lyapunov equation gives the Helmholtz decomposition.** With `S` symmetric and invertible,
`B S + S Bᵀ = 2 D` yields `B = (D - Q) S⁻¹` with `Q = ½ (S Bᵀ - B S)` antisymmetric. -/
theorem helmholtzOfLyapunov (B S D : Matrix n n ℝ) (symm : Sᵀ = S) (hS : IsUnit S.det)
    (lyap : B * S + S * Bᵀ = (2 : ℝ) • D) :
    ((1 / 2 : ℝ) • (S * Bᵀ - B * S))ᵀ = -((1 / 2 : ℝ) • (S * Bᵀ - B * S)) ∧
      B = (D - (1 / 2 : ℝ) • (S * Bᵀ - B * S)) * S⁻¹ := by
  have hD : D = (1 / 2 : ℝ) • (B * S + S * Bᵀ) := by
    rw [lyap, smul_smul]; norm_num
  refine ⟨?_, ?_⟩
  · rw [transpose_smul, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, symm,
      ← smul_neg, neg_sub]
  · have hEq : D - (1 / 2 : ℝ) • (S * Bᵀ - B * S) = B * S := by
      rw [hD, ← smul_sub]
      have : B * S + S * Bᵀ - (S * Bᵀ - B * S) = (2 : ℝ) • (B * S) := by
        rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    rw [hEq, Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one]

/-- Converse: the Helmholtz form gives the Lyapunov equation. -/
theorem lyapunovOfHelmholtz (B D Q P : Matrix n n ℝ) (hP : IsUnit P.det) (symmP : Pᵀ = P)
    (symmD : Dᵀ = D) (anti : Qᵀ = -Q) (helm : B = (D - Q) * P) :
    B * P⁻¹ + P⁻¹ * Bᵀ = (2 : ℝ) • D := by
  have h1 : B * P⁻¹ = D - Q := by rw [helm, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one]
  have hPi : (P⁻¹)ᵀ = P⁻¹ := by rw [transpose_nonsing_inv, symmP]
  have h2 : P⁻¹ * Bᵀ = D + Q := by
    have : (B * P⁻¹)ᵀ = P⁻¹ * Bᵀ := by rw [transpose_mul, hPi]
    rw [← this, h1, transpose_sub, symmD, anti, sub_neg_eq_add]
  rw [h1, h2, two_smul]; abel

/-- **Uniqueness of the Helmholtz decomposition.** Any symmetric `D'` and antisymmetric `Q'`
with `B = (D' - Q') S⁻¹` are uniquely determined. -/
theorem helmholtzUnique (B S D' Q' : Matrix n n ℝ) (symmS : Sᵀ = S) (hS : IsUnit S.det)
    (symmD : D'ᵀ = D') (anti : Q'ᵀ = -Q') (helm : B = (D' - Q') * S⁻¹) :
    D' = (1 / 2 : ℝ) • (B * S + S * Bᵀ) ∧ Q' = (1 / 2 : ℝ) • (S * Bᵀ - B * S) := by
  have h1 : B * S = D' - Q' := by rw [helm, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]
  have h2 : S * Bᵀ = D' + Q' := by
    have : (B * S)ᵀ = S * Bᵀ := by rw [transpose_mul, symmS]
    rw [← this, h1, transpose_sub, symmD, anti, sub_neg_eq_add]
  rw [h1, h2]
  constructor
  · rw [show D' - Q' + (D' + Q') = (2 : ℝ) • D' by rw [two_smul]; abel, smul_smul]; norm_num
  · rw [show D' + Q' - (D' - Q') = (2 : ℝ) • Q' by rw [two_smul]; abel, smul_smul]; norm_num

omit [Fintype n] [DecidableEq n] in
theorem entrySymm {P : Matrix n n ℝ} (symm : Pᵀ = P) (i k : n) : P i k = P k i := by
  have := congrFun (congrFun symm k) i
  rwa [transpose_apply] at this

omit [Fintype n] [DecidableEq n] in
theorem entryAnti {Q : Matrix n n ℝ} (anti : Qᵀ = -Q) (i k : n) : Q i k = -Q k i := by
  have := congrFun (congrFun anti k) i
  rwa [transpose_apply, neg_apply] at this

omit [DecidableEq n] in
/-- Quadratic form of an antisymmetric matrix vanishes. -/
theorem quadAntisymm (Q : Matrix n n ℝ) (anti : Qᵀ = -Q) (v : n → ℝ) : v ⬝ᵥ (Q *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (Q *ᵥ v) = -(v ⬝ᵥ (Q *ᵥ v)) := by
    calc v ⬝ᵥ (Q *ᵥ v) = (v ᵥ* Q) ⬝ᵥ v := dotProduct_mulVec v Q v
      _ = (Qᵀ *ᵥ v) ⬝ᵥ v := by rw [mulVec_transpose]
      _ = -(v ⬝ᵥ (Q *ᵥ v)) := by rw [anti, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

omit [DecidableEq n] in
theorem zeroIffSolenoidal (B D Q P : Matrix n n ℝ) (helm : B = (D - Q) * P)
    (diag : ∀ i k, i ≠ k → D i k = 0) (noisePos : ∀ i, 0 < D i i)
    {i j : n} (absent : B i j = 0) : P i j = 0 ↔ (Q * P) i j = 0 := by
  have hB : B i j = D i i * P i j - (Q * P) i j := by
    rw [helm, Matrix.sub_mul, sub_apply, mul_apply, Finset.sum_eq_single i]
    · intro k _ hk; simp [diag i k (Ne.symm hk)]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [absent] at hB
  constructor
  · intro h; rw [h, mul_zero, zero_sub] at hB; linarith
  · intro h; rw [h, sub_zero] at hB
    exact (mul_eq_zero.mp hB.symm).resolve_left (noisePos i).ne'

/-- **Friston et al. (2023) Footnote 13 generalized to any autonomous coordinate subset `auto`.**
With positive diagonal noise, antisymmetric `Q` vanishing between `auto` and its complement, and
no coordinate in `auto` reading `j`, every precision entry `P i j` with `auto i` is zero. -/
theorem precisionZeroOfAutonomous (B Q P : Matrix n n ℝ) (d : n → ℝ) (dpos : ∀ i, 0 < d i)
    (anti : Qᵀ = -Q) (helm : B = (diagonal d - Q) * P) (auto : n → Prop) [DecidablePred auto]
    (noQ : ∀ i k, auto i → ¬ auto k → Q i k = 0) (j : n) (absent : ∀ i, auto i → B i j = 0) :
    ∀ i, auto i → P i j = 0 := by
  set v : n → ℝ := fun k => if auto k then P k j else 0 with hv
  have row : ∀ i, auto i → ((diagonal d - Q) *ᵥ v) i = B i j := by
    intro i hi
    rw [helm, mul_apply, mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : auto k
    · simp [hv, hk]
    · have hik : i ≠ k := fun e => hk (e ▸ hi)
      simp [hv, hk, diagonal_apply_ne _ hik, noQ i k hi hk]
  have zero : v ⬝ᵥ ((diagonal d - Q) *ᵥ v) = 0 := by
    rw [dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : auto i
    · rw [row i hi, absent i hi, mul_zero]
    · simp [hv, hi]
  rw [sub_mulVec, dotProduct_sub, quadAntisymm Q anti v, sub_zero, dotProduct] at zero
  have each : ∀ i ∈ Finset.univ, v i * (diagonal d *ᵥ v) i = 0 := by
    have nonneg : ∀ i ∈ Finset.univ, 0 ≤ v i * (diagonal d *ᵥ v) i := by
      intro i _; rw [mulVec_diagonal]; nlinarith [dpos i, sq_nonneg (v i)]
    exact (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero
  intro i hi
  have := each i (Finset.mem_univ i)
  rw [mulVec_diagonal] at this
  have hvi : v i = 0 := by
    have hmul : d i * (v i * v i) = 0 := by linarith [this]
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h (dpos i).ne'
    · exact mul_self_eq_zero.mp h
  simpa [hv, hi] using hvi

/-! ### Four-part Euler & Euler–Maruyama coupling form -/

inductive Part | internal | sensory | active | external
  deriving DecidableEq

/-- Sparse coupling of a linear drift `−B x` on the four-part partition. -/
def SparseCoupling (part : n → Part) (B : Matrix n n ℝ) : Prop :=
  ∀ i j, ((part i = .internal ∨ part i = .active) → part j = .external → B i j = 0) ∧
    ((part i = .sensory ∨ part i = .external) → part j = .internal → B i j = 0)

def euler (B : Matrix n n ℝ) (h : ℝ) (x : n → ℝ) : n → ℝ := x - h • (B *ᵥ x)

omit [DecidableEq n] in
theorem eulerCongr (B : Matrix n n ℝ) (h : ℝ) {x y : n → ℝ} {i : n} (same : x i = y i)
    (reads : ∀ j, B i j ≠ 0 → x j = y j) : euler B h x i = euler B h y i := by
  simp only [euler, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  rw [same]; congr 2
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : B i j = 0
  · rw [hj, zero_mul, zero_mul]
  · rw [reads j hj]

/-- Synchronous Euler–Maruyama trajectory with noise sequence `ξ`. -/
def emRun (B : Matrix n n ℝ) (h : ℝ) (ξ : ℕ → n → ℝ) (x : n → ℝ) : ℕ → n → ℝ
  | 0 => x
  | t + 1 => euler B h (emRun B h ξ x t) + ξ t

omit [DecidableEq n] in
/-- **Euler coupling form.** Under sparse coupling, the internal and active coordinates of an
Euler–Maruyama run depend only on their initial values, their own noise, and the sensory course. -/
theorem eulerInnerThroughSensory (part : n → Part) {B : Matrix n n ℝ}
    (sparse : SparseCoupling part B) (h : ℝ) (ξ ξ' : ℕ → n → ℝ) (x y : n → ℝ)
    (start : ∀ j, (part j = .internal ∨ part j = .active) → x j = y j)
    (t : ℕ)
    (noise : ∀ s, s < t → ∀ j, (part j = .internal ∨ part j = .active) → ξ s j = ξ' s j)
    (alike : ∀ s, s < t → ∀ j, part j = .sensory → emRun B h ξ x s j = emRun B h ξ' y s j) :
    ∀ j, (part j = .internal ∨ part j = .active) → emRun B h ξ x t j = emRun B h ξ' y t j := by
  induction t with
  | zero => exact start
  | succ t ih =>
    have prev := ih (fun s lt => noise s (Nat.lt_succ_of_lt lt))
      (fun s lt => alike s (Nat.lt_succ_of_lt lt))
    intro i hi
    simp only [emRun, Pi.add_apply]
    rw [noise t (Nat.lt_succ_self t) i hi]
    congr 1
    apply eulerCongr B h (prev i hi)
    intro j hB
    rcases hpart : part j with _ | _ | _ | _
    · exact prev j (.inl hpart)
    · exact alike t (Nat.lt_succ_self t) j hpart
    · exact prev j (.inr hpart)
    · exact absurd ((sparse i j).1 hi hpart) hB

theorem precisionZeroOfFootnote13 (part : n → Part) {B Q P : Matrix n n ℝ} (d : n → ℝ)
    (dpos : ∀ i, 0 < d i) (anti : Qᵀ = -Q) (helm : B = (diagonal d - Q) * P)
    (sparse : SparseCoupling part B)
    (noQ : ∀ i k, (part i = .internal ∨ part i = .active) →
      ¬ (part k = .internal ∨ part k = .active) → Q i k = 0)
    {i j : n} (hi : part i = .internal ∨ part i = .active) (hj : part j = .external) :
    P i j = 0 :=
  precisionZeroOfAutonomous B Q P d dpos anti helm (fun k => part k = .internal ∨ part k = .active)
    noQ j (fun i' hi' => (sparse i' j).1 hi' hj) i hi

/-- Without circulation (`Q = 0`), a matrix inverse to `P - (h/2) P D P` solves the discrete
Lyapunov equation `S = (1 - h D P) S (1 - h D P)ᵀ + 2 h D`. -/
theorem emSteady (P D S : Matrix n n ℝ) (h : ℝ) (symmP : Pᵀ = P) (symmD : Dᵀ = D)
    (inv : (P - (h / 2) • (P * D * P)) * S = 1) (inv' : S * (P - (h / 2) • (P * D * P)) = 1) :
    S = (1 - h • (D * P)) * S * (1 - h • (D * P))ᵀ + (2 * h) • D := by
  set M := P - (h / 2) • (P * D * P) with hM
  have hAT : (1 - h • (D * P))ᵀ = 1 - h • (P * D) := by
    rw [transpose_sub, transpose_one, transpose_smul, transpose_mul, symmP, symmD]
  have i1 : M * (1 - h • (D * P)) = (1 - h • (P * D)) * M := by
    rw [hM]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
    module
  have i2 : (1 - h • (P * D)) * M * (1 - h • (D * P)) = M - (2 * h) • (M * D * M) := by
    rw [hM]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
    module
  rw [hAT]
  set A := 1 - h • (D * P)
  set AT := 1 - h • (P * D)
  have sms : S * M * S = S := by rw [inv', Matrix.one_mul]
  have smdms : S * (M * D * M) * S = D := by
    calc S * (M * D * M) * S = (S * M) * D * (M * S) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [inv', inv, Matrix.one_mul, Matrix.mul_one]
  have e1 : A * S * AT = S * (M * A) * S * (AT * M) * S := by
    calc A * S * AT = (S * M) * A * S * AT * (M * S) := by
          rw [inv', inv, Matrix.one_mul, Matrix.mul_one]
      _ = S * (M * A) * S * (AT * M) * S := by simp only [Matrix.mul_assoc]
  have e2 : S * (M * A) * S * (AT * M) * S = S * (AT * M * A) * S := by
    rw [i1]; nth_rw 2 [← i1]
    calc S * (AT * M) * S * (M * A) * S = S * AT * (M * S) * M * A * S := by
          simp only [Matrix.mul_assoc]
      _ = S * (AT * M * A) * S := by rw [inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have key : A * S * AT = S - (2 * h) • D := by
    rw [e1, e2, i2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, sms, smdms]
  rw [key]; abel

theorem precisionZeroOfDrift {P : Matrix n n ℝ} {d : n → ℝ} (dpos : ∀ i, 0 < d i) {a b : n}
    (zero : (diagonal d * P) a b = 0) : P a b = 0 := by
  rw [diagonal_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left (dpos a).ne'

theorem emKeepsFourPart (part : n → Part) {P : Matrix n n ℝ} {d : n → ℝ} (dpos : ∀ i, 0 < d i)
    (symm : Pᵀ = P) (sparse : SparseCoupling part (diagonal d * P)) (h : ℝ)
    {i j : n} (hi : part i = .internal) (hj : part j = .external) :
    (P - (h / 2) • (P * diagonal d * P)) i j = 0 := by
  have square : (P * diagonal d * P) i j = 0 := by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_diagonal]
    rcases hk : part k with _ | _ | _ | _
    · rw [precisionZeroOfDrift dpos ((sparse k j).1 (.inl hk) hj), mul_zero]
    · rw [entrySymm symm i k, precisionZeroOfDrift dpos ((sparse k i).2 (.inl hk) hi),
        zero_mul, zero_mul]
    · rw [precisionZeroOfDrift dpos ((sparse k j).1 (.inr hk) hj), mul_zero]
    · rw [entrySymm symm i k, precisionZeroOfDrift dpos ((sparse k i).2 (.inr hk) hi),
        zero_mul, zero_mul]
  rw [sub_apply, smul_apply, square, precisionZeroOfDrift dpos ((sparse i j).1 (.inl hi) hj),
    smul_zero, sub_zero]

/-! ### Circulating 4×4 witness: synchronous EM loses the internal–external precision zero -/

namespace Autonomous

def part : Fin 4 → Part := ![.external, .sensory, .active, .internal]

noncomputable def P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 1, 0, 0; 1, 3, 1, 0; 0, 1, 3, 1; 0, 0, 1, 2]

noncomputable def Q : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

noncomputable def B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -2, -1, 0; 3, 4, 1, 0; 0, 1, 4, 3; 0, -1, -2, 1]

theorem helmholtz : B = (diagonal (fun _ : Fin 4 => (1 : ℝ)) - Q) * P := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B, Q, P, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem antisymmetric : Qᵀ = -Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q]

theorem sparse : SparseCoupling part B := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [part, B]

theorem autonomous : ∀ i k, (part i = .internal ∨ part i = .active) →
    ¬ (part k = .internal ∨ part k = .active) → Q i k = 0 := by
  intro i k; fin_cases i <;> fin_cases k <;> simp [part, Q]

/-- Continuous-time precision zeros hold by Footnote 13. -/
theorem precisionZero : P 3 0 = 0 ∧ P 2 0 = 0 :=
  ⟨precisionZeroOfFootnote13 part (fun _ => 1) (fun _ => one_pos) antisymmetric helmholtz sparse
      autonomous (by simp [part]) (by simp [part]),
    precisionZeroOfFootnote13 part (fun _ => 1) (fun _ => one_pos) antisymmetric helmholtz sparse
      autonomous (by simp [part]) (by simp [part])⟩

noncomputable def emA : Matrix (Fin 4) (Fin 4) ℝ := 1 - (1 / 10 : ℝ) • B

noncomputable def emS : Matrix (Fin 4) (Fin 4) ℝ :=
  !![6805510/9368751, -2616200/9368751, 787340/9368751, -238240/9368751;
     -2616200/9368751, 5868950/9368751, -617000/3122917, 787340/9368751;
     787340/9368751, -617000/3122917, 5868950/9368751, -2616200/9368751;
     -238240/9368751, 787340/9368751, -2616200/9368751, 6805510/9368751]

noncomputable def emM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3272541/1969162, 732890/984581, -3793/4922905, -27800/984581;
     732890/984581, 20736649/9845810, 2776762/4922905, -3793/4922905;
     -3793/4922905, 2776762/4922905, 20736649/9845810, 732890/984581;
     -27800/984581, -3793/4922905, 732890/984581, 3272541/1969162]

theorem emS_steady : emS = emA * emS * emAᵀ + (2 * (1 / 10 : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [emA, B, emS, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

theorem emS_inverse : emS * emM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [emS, emM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- **Synchronous discretization with circulation loses the internal–external precision zero:**
at `h = 1/10`, the steady precision entry is `-27800 / 984581`, while the continuous-time precision
entry `P 3 0 = 0` and the coupling form (`eulerInnerThroughSensory`) both persist. -/
theorem emLosesInternalExternalWithCirculation :
    emM 3 0 = -27800 / 984581 ∧ emM 3 0 ≠ 0 ∧ P 3 0 = 0 := by
  have hVal : emM 3 0 = -27800 / 984581 := by simp [emM]
  refine ⟨hVal, ?_, by simp [P]⟩
  rw [hVal]; norm_num

theorem stillSparseNoCirc : SparseCoupling part (diagonal (fun _ : Fin 4 => (1 : ℝ)) * P) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [part, P]

theorem emKeepsWithoutCirculation (h : ℝ) :
    (P - (h / 2) • (P * diagonal (fun _ : Fin 4 => (1 : ℝ)) * P)) 3 0 = 0 :=
  emKeepsFourPart part (fun _ => one_pos)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [P])
    stillSparseNoCirc h (by simp [part]) (by simp [part])

theorem emLosesActiveExternal (h : ℝ) :
    (P - (h / 2) • (P * diagonal (fun _ : Fin 4 => (1 : ℝ)) * P)) 2 0 = -(h / 2) ∧ P 2 0 = 0 := by
  simp [P]

end Autonomous

end Linear

end Dao.Analysis.Dynamics.MarkovBlanketCritique
