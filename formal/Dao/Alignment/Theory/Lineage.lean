import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Theory.ReviewDepth
import Dao.Core.Kernel.FiniteResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# Descendants under common shocks

**Main theorem.** `finiteIff`: Over the finite exposure graph, a founding set persists under all shock sequences if and only if the mutual-survival pair condition holds.

A version is a type of exposure, not a count of identical copies.
In a single round all versions meet the same shock. Each surviving parent
contributes *all* the children specified by its local rule. This assumes
neither competition for a shared budget nor a separate decision selecting
one child. If births are only possible or random, the support alone does
not certify that the population survives.

We ask for a nonempty population after every finite sequence. There is
no assertion that any named individual or particular task persists.
-/

namespace Dao.Alignment.Lineage

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.FiniteResponse (findOrRefute)
open Dao.Alignment.ReviewDepth

universe u v
variable {V : Type u} {H : Type v}

/-- In the local relation, the label is the shock, not a choice of action. -/
def step (P : Process V H) (S : V → Prop) (h : H) (y : V) : Prop :=
  ∃ x, S x ∧ P.step x h y

def run (P : Process V H) (S : V → Prop) : List H → V → Prop
  | [] => S
  | h :: hs => run P (step P S h) hs

def persists (P : Process V H) (S : V → Prop) : Prop :=
  ∀ hs, ∃ y, run P S hs y

theorem runIff (P : Process V H) (S : V → Prop) (hs : List H) (y : V) :
    run P S hs y ↔ ∃ x, S x ∧ Trace P x hs y := by
  induction hs generalizing S with
  | nil =>
    refine ⟨fun hy => ⟨y, hy, .nil _⟩, ?_⟩
    rintro ⟨x, hx, path⟩
    cases path
    exact hx
  | cons h hs ih =>
    refine (ih (step P S h)).trans ?_
    constructor
    · rintro ⟨z, ⟨x, hx, edge⟩, tail⟩
      exact ⟨x, hx, .cons edge tail⟩
    · rintro ⟨x, hx, path⟩
      obtain ⟨z, edge, tail⟩ := traceConsIff.mp path
      exact ⟨z, ⟨x, hx, edge⟩, tail⟩

/-- For each sequence the founding population must meet the corresponding
set of viable ancestors. The witnesses are read off after the fact. No
agent predicts the sequence or chooses that ancestor. -/
theorem persistsIff (P : Process V H) (S : V → Prop) :
    persists P S ↔ ∀ hs, ∃ x, S x ∧ Feasible P x hs := by
  constructor
  · intro yes hs
    obtain ⟨y, hy⟩ := yes hs
    obtain ⟨x, hx, path⟩ := (runIff P S hs y).mp hy
    exact ⟨x, hx, y, path⟩
  · intro yes hs
    obtain ⟨x, hx, y, path⟩ := yes hs
    exact ⟨y, (runIff P S hs y).mpr ⟨x, hx, path⟩⟩

theorem invariant (P : Process V H) (K : (V → Prop) → Prop)
    (alive : ∀ S, K S → ∃ x, S x) (next : ∀ S, K S → ∀ h, K (step P S h))
    {S : V → Prop} (init : K S) : persists P S := by
  intro hs
  induction hs generalizing S with
  | nil => exact alive _ init
  | cons h hs ih => exact ih (next S init h)

/-! ## Each shock eliminates one version

A survivor keeps its own version and produces every indicated variant.
The rule can be asymmetric. Neither a universal survivor nor a single
lineage selected in advance can withstand all shocks: any version can be
eliminated first. When is the population nevertheless safe?
-/

namespace SingleHit

variable (R : V → V → Prop)

/-- Each possible label suppresses one whole version, including all copies. -/
def process : Process V V :=
  ⟨fun x h y => x ≠ h ∧ (x = y ∨ R x y)⟩

theorem noLoneAncestor (x : V) : ¬ Feasible (process R) x [x] := by
  rintro ⟨_, path⟩
  exact (traceSingletonIff.mp path).1 rfl

/-- A different offspring, itself able to continue in the indicated set. -/
def vary (K : V → Prop) (x : V) : Prop := ∃ y, x ≠ y ∧ R x y ∧ K y

private theorem mono : MonotoneOp (vary R) :=
  fun _ _ sub _ ⟨y, diff, child, good⟩ => ⟨y, diff, child, sub _ good⟩

/-- The largest set in which each member produces at least one *other*
member. Self-copies do not count here, though they matter in the process. -/
def generative : V → Prop := Gfp (vary R)

def pair (S : V → Prop) : Prop :=
  ∃ x y, S x ∧ S y ∧ x ≠ y ∧ generative R x ∧ generative R y

private theorem replenish (S : V → Prop) (h x : V)
    (hx : S x) (safe : x ≠ h) (good : generative R x) :
    pair R (step (process R) S h) := by
  obtain ⟨y, diff, child, gy⟩ := gfpPostfixed (mono R) x good
  exact ⟨x, y, ⟨x, hx, safe, .inl rfl⟩, ⟨x, hx, safe, .inr child⟩, diff, good, gy⟩

theorem sufficient [DecidableEq V] (S : V → Prop) (both : pair R S) :
    persists (process R) S := by
  refine invariant (process R) (pair R)
    (fun _ ⟨x, _, hx, _⟩ => ⟨x, hx⟩) ?_ both
  rintro T ⟨x, y, hx, hy, diff, gx, gy⟩ h
  by_cases hit : x = h
  · exact replenish R T h y hy (fun same => diff (hit.trans same.symm)) gy
  · exact replenish R T h x hx hit gx

/-- Two mutually regenerating versions already separate population
persistence from the existence of any one universally viable ancestor. -/
theorem mutualPair [DecidableEq V] (x y : V) (diff : x ≠ y)
    (xy : R x y) (yx : R y x) :
    persists (process R) (fun v => v = x ∨ v = y) ∧
      ∀ z, ¬ Feasible (process R) z [z] := by
  have closed : PostFixed (vary R) (fun v => v = x ∨ v = y) := by
    rintro _ (rfl | rfl)
    · exact ⟨_, diff, xy, .inr rfl⟩
    · exact ⟨_, Ne.symm diff, yx, .inl rfl⟩
  exact ⟨sufficient R _ ⟨x, y, .inl rfl, .inr rfl, diff,
    gfpGreatest closed x (.inl rfl), gfpGreatest closed y (.inr rfl)⟩, noLoneAncestor R⟩

section Finite
variable [DecidableEq V] [∀ x y, Decidable (R x y)]
variable (vs : List V) (cover : ∀ x, x ∈ vs)

private def testExists (p : V → Prop) [∀ x, Decidable (p x)] :
    Decidable (∃ x, p x) :=
  match findOrRefute p vs with
  | .inl yes => .isTrue ⟨yes.val, yes.property.2⟩
  | .inr no => .isFalse fun ⟨x, hx⟩ => no.down x (cover x) hx

private def testRounds : ∀ n x, Decidable (rounds (vary R) n x)
  | 0, _ => .isTrue True.intro
  | n + 1, x =>
    letI : ∀ y, Decidable (rounds (vary R) n y) := testRounds n
    testExists vs cover (fun y => x ≠ y ∧ R x y ∧ rounds (vary R) n y)

include cover

omit [DecidableEq V] [∀ x y, Decidable (R x y)] in
/-- Membership in the generative region, from finitely many generations
of parent-to-different-child edges. No enumeration of populations. -/
theorem generativeIff (x : V) :
    generative R x ↔ rounds (vary R) vs.length x :=
  gfpIffRounds (mono R) vs cover x

omit [DecidableEq V] [∀ x y, Decidable (R x y)] in
private theorem short (hs : List V) (noRepeats : Distinct hs) :
    hs.length ≤ vs.length :=
  lengthLeOfMatched (S := Eq) noRepeats
    (fun x _ => ⟨x, cover x, rfl⟩) (fun _ _ _ _ _ e f => e.trans f.symm)

/-- Outside the generative region, any nonempty set contains a version
with no distinct parent in the set. Otherwise tracing back N parents yields
a starting point in the region. -/
private theorem source (D : V → Prop) [∀ x, Decidable (D x)]
    (outside : ∀ x, D x → ¬ generative R x) (inhabited : ∃ x, D x) :
    ∃ x, D x ∧ ¬ ∃ y, D y ∧ y ≠ x ∧ R y x := by
  letI : ∀ x, Decidable (∃ y, D y ∧ y ≠ x ∧ R y x) :=
    fun x => testExists vs cover (fun y => D y ∧ y ≠ x ∧ R y x)
  cases testExists vs cover (fun x => D x ∧ ¬ ∃ y, D y ∧ y ≠ x ∧ R y x) with
  | isTrue found => exact found
  | isFalse none =>
    have back (n : Nat) : ∃ x, D x ∧ rounds (vary R) n x := by
      induction n with
      | zero =>
        obtain ⟨x, dx⟩ := inhabited
        exact ⟨x, dx, True.intro⟩
      | succ _ ih =>
        obtain ⟨x, dx, path⟩ := ih
        by_cases pred : ∃ y, D y ∧ y ≠ x ∧ R y x
        · obtain ⟨y, dy, diff, edge⟩ := pred
          exact ⟨y, dy, x, diff, edge, path⟩
        · exact (none ⟨x, dx, pred⟩).elim
    obtain ⟨x, dx, path⟩ := back vs.length
    exact (outside x dx ((generativeIff R vs cover x).mpr path)).elim

/-- Repeatedly remove such a source. Its absence is permanent inside
the remaining closed region. One list eliminates all starting points in D. -/
private theorem peel (n : Nat) (xs : List V) (bound : xs.length ≤ n)
    (D : V → Prop) [∀ x, Decidable (D x)] (listed : ∀ x, D x → x ∈ xs)
    (outside : ∀ x, D x → ¬ generative R x)
    (closed : ∀ x y, D x → R x y → D y) :
    ∃ hs, Distinct hs ∧ (∀ x ∈ hs, D x) ∧
      ∀ x, D x → ¬ Feasible (process R) x hs := by
  induction n generalizing xs D with
  | zero =>
    refine ⟨[], True.intro, (fun _ m => nomatch m), ?_⟩
    intro x dx
    cases xs with
    | nil => exact nomatch listed x dx
    | cons _ _ => exact (Nat.not_succ_le_zero _ bound).elim
  | succ n ih =>
    cases testExists vs cover D with
    | isFalse empty =>
      exact ⟨[], True.intro, (fun _ m => nomatch m), fun x dx => (empty ⟨x, dx⟩).elim⟩
    | isTrue found =>
      obtain ⟨a, da, first⟩ := source R vs cover D outside found
      obtain ⟨p, q, eq⟩ := List.append_of_mem (listed a da)
      have size : xs.length = (p ++ q).length + 1 :=
        (congrArg List.length eq).trans ((lengthAppend p (a :: q)).trans
          ((Nat.add_succ _ _).trans (congrArg Nat.succ (lengthAppend p q).symm)))
      have smaller : (p ++ q).length ≤ n := Nat.le_of_succ_le_succ
        (show (p ++ q).length + 1 ≤ n + 1 from size ▸ bound)
      have stay (x y : V) (dx : D x) (diff : x ≠ a) (edge : R x y) :
          D y ∧ y ≠ a :=
        ⟨closed x y dx edge, fun e => first ⟨x, dx, diff, e ▸ edge⟩⟩
      obtain ⟨hs, apart, mem, ends⟩ := ih (p ++ q) smaller (fun x => D x ∧ x ≠ a)
        (fun x h => memRemove h.2 (eq ▸ listed x h.1))
        (fun x h => outside x h.1) (fun x y h => stay x y h.1 h.2)
      refine ⟨a :: hs, ⟨fun m => (mem a m).2 rfl, apart⟩, ?_, ?_⟩
      · intro x m
        cases m with
        | head => exact da
        | tail _ m => exact (mem x m).1
      · rintro x dx ⟨z, path⟩
        obtain ⟨y, ⟨diff, edge⟩, tail⟩ := traceConsIff.mp path
        refine ends y ?_ ⟨z, tail⟩
        cases edge with
        | inl e => exact e ▸ (show D x ∧ x ≠ a from ⟨dx, diff⟩)
        | inr edge => exact stay x y dx diff edge

/-- The same word extinguishes all nongenerative versions. It strikes
only those versions, each at most once. -/
theorem clearingWord :
    ∃ hs, Distinct hs ∧ (∀ x ∈ hs, ¬ generative R x) ∧
      ∀ x, ¬ generative R x → ¬ Feasible (process R) x hs := by
  letI : ∀ x, Decidable (generative R x) := fun x =>
    letI := testRounds R vs cover vs.length x
    decidable_of_iff _ (generativeIff R vs cover x).symm
  refine peel R vs cover vs.length vs (Nat.le_refl _) (fun x => ¬ generative R x)
    (fun x _ => cover x) (fun _ no => no) ?_
  intro x y no edge gy
  by_cases same : x = y
  · exact no (same.symm ▸ gy)
  · exact no (gfpPrefixed (mono R) x ⟨y, same, edge, gy⟩)

/-- Test the clearing word. Then prepend a strike against one generative
ancestor found by the test. A second, distinct generative ancestor must
already have been present. No decidability of the starting set is needed. -/
theorem necessary (S : V → Prop)
    (ok : ∀ hs, hs.length ≤ vs.length → ∃ y, run (process R) S hs y) :
    pair R S := by
  obtain ⟨hs, apart, outside, ends⟩ := clearingWord R vs cover
  have good (x : V) (path : Feasible (process R) x hs) : generative R x := by
    cases testRounds R vs cover vs.length x with
    | isTrue yes => exact (generativeIff R vs cover x).mpr yes
    | isFalse no => exact (ends x (fun g => no ((generativeIff R vs cover x).mp g)) path).elim
  obtain ⟨z, hz⟩ := ok hs (short vs cover hs apart)
  obtain ⟨x, hx, path⟩ := (runIff _ _ _ _).mp hz
  have gx := good x ⟨z, path⟩
  have more : Distinct (x :: hs) := ⟨fun m => outside x m gx, apart⟩
  obtain ⟨t, ht⟩ := ok (x :: hs) (short vs cover _ more)
  obtain ⟨y, hy, full⟩ := (runIff _ _ (x :: hs) _).mp ht
  obtain ⟨b, ⟨diff, edge⟩, tail⟩ := traceConsIff.mp full
  have gb := good b ⟨t, tail⟩
  refine ⟨x, y, hx, hy, Ne.symm diff, gx, ?_⟩
  by_cases eq : y = b
  · exact eq.symm ▸ gb
  · exact gfpPrefixed (mono R) y ⟨b, eq, edge.resolve_left eq, gb⟩

theorem finiteIff (S : V → Prop) :
    persists (process R) S ↔ pair R S :=
  ⟨fun h => necessary R vs cover S (fun hs _ => h hs), sufficient R S⟩

theorem cutoff (S : V → Prop) :
    persists (process R) S ↔
      ∀ hs, hs.length ≤ vs.length → ∃ y, run (process R) S hs y :=
  ⟨fun h hs _ => h hs, fun ok => sufficient R S (necessary R vs cover S ok)⟩

end Finite

/-! ## An unknown loss on top of the repeated shocks

In addition to hitting a type at each round, some types may be unavailable
for an arbitrary duration (including forever). K is a lower bound on the
opportunities that remain, not a signal supplied to the population.
Within K the ordinary one-type shocks still apply. -/

/-- A mask may suppress parents before reproduction and children afterwards. -/
def exposed : Process V (V × (V → Prop)) :=
  ⟨fun x e y => e.2 x ∧ e.2 y ∧ (process R).step x e.1 y⟩

def withstands (S K : V → Prop) : Prop :=
  ∀ (initial : V → Prop), (∀ x, K x → initial x) →
  ∀ es : List (V × (V → Prop)), (∀ e ∈ es, ∀ x, K x → e.2 x) →
    ∃ y, run (exposed R) (fun x => S x ∧ initial x) es y

/-- If K is always available, being able to persist with K alone suffices
even for changing masks. Necessity tests the constant mask K. This step
would be invalid if additional births could crowd out the other children. -/
theorem residualIff (S K : V → Prop) :
    withstands R S K ↔
    persists (process (fun x y => R x y ∧ K y)) (fun x => S x ∧ K x) := by
  let Q := process (fun x y => R x y ∧ K y)
  constructor
  · intro ok hs
    have lift (as : List V) (T U : V → Prop) (sub : ∀ x, T x → U x) :
        ∀ y, run (exposed R) T (as.map (fun h => (h, K))) y → run Q U as y := by
      induction as generalizing T U with
      | nil => exact sub
      | cons h tail ih =>
        refine ih (step (exposed R) T (h, K)) (step Q U h) ?_
        rintro y ⟨x, hx, _, ky, hit, edge⟩
        exact ⟨x, sub x hx, hit, edge.imp_right (fun r => ⟨r, ky⟩)⟩
    have constant (ls : List V) :
        ∀ e ∈ ls.map (fun h => (h, K)), ∀ x, K x → e.2 x := by
      induction ls with
      | nil => intro _ mem; cases mem
      | cons h tail ih =>
        intro e mem
        cases mem with
        | head => exact fun _ => id
        | tail _ rest => exact ih e rest
    obtain ⟨y, hy⟩ := ok K (fun _ => id) _ (constant hs)
    exact ⟨y, lift hs _ _ (fun _ => id) y hy⟩
  · intro ok initial start es bound
    obtain ⟨y, path⟩ := ok (es.map Prod.fst)
    have lift (ls : List (V × (V → Prop))) (T U : V → Prop)
        (sub : ∀ x, T x → K x ∧ U x) (keep : ∀ e ∈ ls, ∀ x, K x → e.2 x) :
        ∀ z, run Q T (ls.map Prod.fst) z → run (exposed R) U ls z := by
      induction ls generalizing T U with
      | nil => exact fun z hz => (sub z hz).2
      | cons e tail ih =>
        refine ih (step Q T e.1) (step (exposed R) U e) ?_
          (fun a ha => keep a (.tail _ ha))
        rintro z ⟨x, hx, hit, edge⟩
        obtain ⟨kx, ux⟩ := sub x hx
        have kz : K z := edge.elim (fun eq => eq ▸ kx) And.right
        exact ⟨kz, x, ux, keep e (.head _) x kx, keep e (.head _) z kz,
          hit, edge.imp_right And.left⟩
    exact ⟨y, lift es (fun x => S x ∧ K x) (fun x => S x ∧ initial x)
      (fun x hx => ⟨hx.2, hx.1, start x hx.2⟩) bound y path⟩

theorem withstandsIff [DecidableEq V] [∀ x y, Decidable (R x y)]
    (vs : List V) (cover : ∀ x, x ∈ vs) (S K : V → Prop) [∀ x, Decidable (K x)] :
    withstands R S K ↔ pair (fun x y => R x y ∧ K y) (fun x => S x ∧ K x) :=
  (residualIff R S K).trans (finiteIff _ vs cover _)

end SingleHit

/-!
## RecoveryTime: Before the first shock, and between two shocks

*Key result:* `recoveryIff`: Under the isolating-shock hypothesis, persistence after preparation reduces to the stated reachability condition between shocks.

A local edge means the descendant is actually produced. A parent that can
stay present needs a self edge. All of a parent's edges are realized at
once, with no common capacity constraint. The shocks do not announce
themselves, and the same reproduction rule applies before and after them.

We count the descendants after preparation and after each recovery. An
empty intermediate generation cannot have any descendants. The first
result explains a backwards search without a horizon. The second gives
a two-shock test under an extra hypothesis on the possible losses.
-/

section RecoveryTime

variable {V : Type u} {H : Type v}

/-- Predecessors of a requirement on a descendant, using exactly n ticks.
This is inverse image along a relation, with an existential parent-to-child link. -/
def before (birth : V → V → Prop) : Nat → (V → Prop) → V → Prop
  | 0, K => K
  | n+1, K => fun x => ∃ y, birth x y ∧ before birth n K y

variable (birth : V → V → Prop)

/-- Forward spread from all founders in S. -/
def grow (n : Nat) (S : V → Prop) (y : V) : Prop :=
  ∃ x, S x ∧ before birth n (fun z => z = y) x

theorem beforeIff (n : Nat) (K : V → Prop) (x : V) :
    before birth n K x ↔ ∃ y, before birth n (fun z => z = y) x ∧ K y := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun h => ⟨x, rfl, h⟩, ?_⟩
    rintro ⟨y, e, h⟩
    exact (show x = y from e).symm ▸ h
  | succ n ih =>
    constructor
    · rintro ⟨z, edge, reach⟩
      obtain ⟨y, path, ok⟩ := (ih z).mp reach
      exact ⟨y, ⟨z, edge, path⟩, ok⟩
    · rintro ⟨y, ⟨z, edge, path⟩, ok⟩
      exact ⟨z, edge, (ih z).mpr ⟨y, path, ok⟩⟩

/-- Only a surviving parent can contribute to the next generation. -/
def between (spared : H → V → Prop) (gap : H → Nat) : Process V H :=
  ⟨fun x h y => spared h x ∧ before birth (gap h) (fun z => z = y) x⟩

variable (spared : H → V → Prop) (gap : H → Nat)

/-- Start at the end of a word with all types. For each preceding shock
pull back along births and remove the parents killed by that shock. -/
def ancestors : List H → V → Prop
  | [] => fun _ => True
  | h :: hs => fun x => spared h x ∧ before birth (gap h) (ancestors hs) x

theorem ancestorsIff (hs : List H) (x : V) :
    ancestors birth spared gap hs x ↔ Feasible (between birth spared gap) x hs := by
  induction hs generalizing x with
  | nil => exact ⟨fun _ => ⟨x, .nil _⟩, fun _ => True.intro⟩
  | cons h hs ih =>
    constructor
    · rintro ⟨alive, path⟩
      obtain ⟨y, stem, viable⟩ := (beforeIff birth (gap h) _ x).mp path
      obtain ⟨z, tail⟩ := (ih y).mp viable
      exact ⟨z, .cons ⟨alive, stem⟩ tail⟩
    · rintro ⟨z, path⟩
      obtain ⟨y, ⟨alive, stem⟩, tail⟩ := traceConsIff.mp path
      exact ⟨alive, (beforeIff birth (gap h) _ x).mpr ⟨y, stem, (ih y).mpr ⟨z, tail⟩⟩⟩

/-- The existential founder may depend on the whole word. No founder
has to read that word. All of S are present from the start. -/
theorem foundersIff (prep : Nat) (S : V → Prop) :
    persists (between birth spared gap) (grow birth prep S) ↔
      ∀ hs, ∃ x, S x ∧ before birth prep (ancestors birth spared gap hs) x := by
  refine (persistsIff _ _).trans ?_
  constructor
  · intro ok hs
    obtain ⟨y, ⟨x, hx, stem⟩, tail⟩ := ok hs
    exact ⟨x, hx, (beforeIff birth prep _ x).mpr
      ⟨y, stem, (ancestorsIff birth spared gap hs y).mpr tail⟩⟩
  · intro ok hs
    obtain ⟨x, hx, live⟩ := ok hs
    obtain ⟨y, stem, tail⟩ := (beforeIff birth prep _ x).mp live
    exact ⟨y, ⟨x, hx, stem⟩, (ancestorsIff birth spared gap hs y).mp tail⟩

/-- With the ability to keep a copy, a deadline can be relaxed.
This is a property of the birth relation, not a property of time alone. -/
theorem moreTime (wait : ∀ x, birth x x) {n m : Nat} (le : n ≤ m)
    {K : V → Prop} {x : V} (h : before birth n K x) : before birth m K x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ⟨x, wait x, ih⟩

/-- If every type might be the sole refuge, two successive shocks
test initial coverage and recovery of *every* type from the first hit.
Gaps may vary with the shock label, including two timings of the same loss. -/
theorem recoveryIff (inh : Nonempty V)
    (isolate : ∀ x, ∃ h, ∀ y, spared h y → y = x) (prep : Nat) (S : V → Prop) :
    persists (between birth spared gap) (grow birth prep S) ↔
      (∀ x, grow birth prep S x) ∧ (∀ h y, grow birth (gap h) (spared h) y) := by
  constructor
  · intro ok
    constructor
    · intro x
      obtain ⟨h, only⟩ := isolate x
      obtain ⟨a, ha, b, path⟩ := (persistsIff _ _).mp ok [h]
      exact only a (traceSingletonIff.mp path).1 ▸ ha
    · intro h y
      obtain ⟨k, only⟩ := isolate y
      obtain ⟨a, _, b, path⟩ := (persistsIff _ _).mp ok [h, k]
      obtain ⟨c, first, tail⟩ := traceConsIff.mp path
      have ec := only c (traceSingletonIff.mp tail).1
      subst c
      exact ⟨a, first⟩
  · rintro ⟨ready, restore⟩
    refine invariant _ (fun T => ∀ x, T x) ?_ ?_ ready
    · intro T full
      obtain ⟨v⟩ := inh
      exact ⟨v, full v⟩
    · intro T full h y
      obtain ⟨x, hx⟩ := restore h y
      exact ⟨x, full x, hx⟩

/-- For a common gap, even the most exposed survivor must regenerate
every type in the allotted time. A possible total loss is excluded here. -/
theorem fixedGapIff (ticks : Nat) (inh : Nonempty V)
    (some : ∀ h, ∃ x, spared h x) (isolate : ∀ x, ∃ h, ∀ y, spared h y → y = x)
    (prep : Nat) (S : V → Prop) :
    persists (between birth spared (fun _ => ticks)) (grow birth prep S) ↔
      (∀ x, grow birth prep S x) ∧
      (∀ x y, before birth ticks (fun z => z = y) x) := by
  refine (recoveryIff birth spared _ inh isolate prep S).trans ?_
  constructor
  · rintro ⟨ready, recover⟩
    refine ⟨ready, fun x y => ?_⟩
    obtain ⟨h, only⟩ := isolate x
    obtain ⟨a, live, path⟩ := recover h y
    exact only a live ▸ path
  · rintro ⟨ready, all⟩
    refine ⟨ready, fun h y => ?_⟩
    obtain ⟨x, hx⟩ := some h
    exact ⟨x, hx, all x y⟩

namespace SingleHit

/-- A structural lower bound for two different obligations. If the group
withstands losing the complement of K, but in a separate, quiet setting
any single type can recover a missing type, at least one *inside* K must
produce two distinct alternatives in the original graph. -/
theorem branchInside [DecidableEq V] (R : V → V → Prop) [∀ x y, Decidable (R x y)]
    (vs : List V) (cover : ∀ x, x ∈ vs) (S K : V → Prop) [∀ x, Decidable (K x)]
    (safe : withstands R S K) (lost : V) (missing : ¬ K lost)
    (returns : ∀ x, ∃ n, before (fun u v => u = v ∨ R u v) n (fun y => y = lost) x) :
    ∃ u v w, K u ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ R u v ∧ R u w := by
  obtain ⟨x, _, ⟨start, kx⟩, _, apart, ⟨D, post, dx⟩, _⟩ :=
    (withstandsIff R vs cover S K).mp safe
  clear start apart
  obtain ⟨n, path⟩ := returns x
  induction n generalizing x with
  | zero => exact (missing ((show x = lost from path) ▸ kx)).elim
  | succ n ih =>
    obtain ⟨y, edge, rest⟩ := path
    by_cases same : x = y
    · subst y
      exact ih x kx dx rest
    obtain ⟨z, other, ⟨child, kz⟩, dz⟩ := post x dx
    by_cases equal : y = z
    · subst y
      exact ih z kz dz rest
    exact ⟨x, y, z, kx, same, other, equal, edge.resolve_left same, child⟩

end SingleHit

end RecoveryTime

end Dao.Alignment.Lineage
