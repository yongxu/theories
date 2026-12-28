import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.EncounterSediment

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Question-Free Contextual Distinctions and Cut-Induced Causal Order

Without presupposing atomic questions, preset observation windows, candidate menus, or a
pre-factored product carrier `I → V`, when does continuation feasibility induce non-trivial
effective distinctions and exact local deterministic realizations, and when do backward-closed
cuts of local continuation rules induce a rooted causal DAG, a unique minimal cover graph, and
a concurrent event structure?

**Main theorem.** `questionFreeDistinctionIffIncompat`: for a finite-port signature and any
local relational law with decidable tree feasibility, a witnessed single-hole contextual
distinction between two feasible trees exists if and only if the law exhibits offer-level
local incompatibility.

**Main theorem.** `quotientExactRealizationIffCompositional`: for any hereditary feasibility
predicate `L`, simultaneous port congruence (`Compositional L`, automatic for extensional `L`
under finite ports) holds if and only if `L` admits an exact local deterministic realization
over an effective-class carrier (represented constructively without quotients by `(Tree P, Equiv L)`).

**Main theorem.** `encounterStageSameFromFeasibility`: single-hole contextual equivalence under
`L` refines `EncounterSediment.StageSame` at every stage whenever `meet` is realized by
single-hole frames, and coincides with all-stage `StageSame` on binary formation trees
(honestly noting that `L` and its Boolean reflection remain exogenous continuation feasibility,
not closed origin from nothing).

**Main theorem.** `exactCausalDagIffUnionClosedCuts`: on a raw history space with local rules
`J` and decidable effective-class equality `Inquiry.Same`, an effective-class rooted acyclic
causal DAG realizing `Inquiry.Derives` from origin `o` exists if and only if backward-closed
`J`-cuts are closed under arbitrary unions (including the empty union), every nonempty cut
contains `o`, and cuts separate effective classes (with `exactCausalOrderIffUnionClosedCuts`
giving the unconditional order-level biconditional without decidability).

**Main theorem.** `uniqueMinimalCausalGraphIffDiscreteCovers`: on a rooted partial order with
constructive cover/midpoint trichotomy, an inclusion-minimal generating causal graph exists if
and only if the order is discrete (finite cover chains), in which case the cover relation is
the unique minimal (and least) causal graph; decidable finite pasts imply discreteness.

**Main theorem.** `eventStructureIffFinitePastJoinDecomp`: on a decidable rooted partial order,
a concurrent finite-configuration event presentation exists if and only if every state has a
finite past, every bounded pair has a least upper bound, and joins decompose downward.

**Main theorem.** `dumbTotalRelationZeroDistinctions`: under any total local relational law
with finite ports, every tree is feasible and zero contextual distinctions arise.

**Main theorem.** `sharedHistoryBoundary`: on any signature with a zero-port seed and an
operator carrying at least two distinct ports, single-hole contextual equivalence breaks under
two-node DAG sharing (`MayUse` on open-input diagrams).

**Main theorem.** `dumbRawOrderFiberReversal`: whenever two distinct non-root raw histories
share an effective class, arbitrarily reversing their order produces two distinct raw rooted
partial orders with identical observable class-level reachability.

**Main theorem.** `causalOrderParamIndepBoundary`: descriptive contextual-feasibility and
cut-induced causal-order specifications are parameter-independent (`Boundaries.ParamIndep`)
and therefore cannot entail any evaluative target that admits a counter-parameter.

## Standard Mathematical Correspondences and Honest Disclosures

- **Standard correspondences:** contextual equivalence and exact realization correspond to
  Tree Myhill-Nerode congruence; cut-induced preorders correspond to Alexandroff duality
  between down-sets and preorders; unique minimal cover graphs correspond to transitive
  reduction; finite-past join-decomposable rooted orders correspond to prime event structures.
- **No physical reader inside the abstract quotient:** this module proves mathematical
  existence and exact boundaries for contextual classes and cut-induced orders. It does NOT
  construct a physical agent/reader inside the dynamics that carries, updates, or pays for
  these classes.
- **Exogenous inputs kept explicit:** `(S, P, L)` (port signature and continuation feasibility)
  and `(H, ask, pre, J, o)` (history carrier, local transformers, allowed rules, origin) are
  explicit typed inputs, not derived from a closed featureless transition system.

## Source -> Transformation -> Cost Ledger and Dumb Baselines

- **Source:** finite-port signature `(S, P)` and partial hereditary feasibility `L` (or local
  relational law `R`); or history space `H`, local continuation rules `J`, and origin `o`.
- **Transformation:** single-hole continuation contexts carve out `Equiv L` and exact setoid
  realizations without atomic questions; backward-closed `J`-cuts carve out rooted causal
  orders, unique minimal cover graphs, and prime event structures without pre-factored `I → V`.
- **Cost and boundaries:** total local laws yield zero distinctions
  (`dumbTotalRelationZeroDistinctions`); single-hole tree equivalence breaks under 2-port DAG
  sharing (`sharedHistoryBoundary`); non-discrete orders admit no minimal causal graph;
  non-singleton effective classes leave raw intra-class order undetermined
  (`dumbRawOrderFiberReversal`); descriptive causal laws remain normatively neutral
  (`causalOrderParamIndepBoundary`).
-/

namespace Dao.Core.Structure.ContextualCausalOrder

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.EncounterSediment

universe u v w

/-! ## 1. Constructive Finite Choice, Formation Trees, and Contextual Distinctions -/

/-- Constructive finite choice in `Prop` over a listed type with decidable equality. -/
theorem finiteChoice {α : Type u} {β : Type v} [DecidableEq α]
    (l : List α) (hcov : ∀ i : α, i ∈ l) {Q : α → β → Prop}
    (h : ∀ i, ∃ y, Q i y) : ∃ f : α → β, ∀ i, Q i (f i) := by
  suffices aux : ∀ (m : List α), (∃ _ : α → β, True) ∨ (∀ i, i ∈ m) →
      (∀ i, i ∈ m → ∃ y, Q i y) → ∃ f : α → β, ∀ i, i ∈ m → Q i (f i) by
    rcases aux l (Or.inr hcov) (fun i _ => h i) with ⟨f, hf⟩
    exact ⟨f, fun i => hf i (hcov i)⟩
  intro m hbase hm
  induction m with
  | nil =>
    rcases hbase with ⟨f, _⟩ | hnil
    · exact ⟨f, fun _ hi => nomatch hi⟩
    · exact ⟨fun i => False.elim (nomatch hnil i), fun _ hi => nomatch hi⟩
  | cons k ks ih =>
    rcases hm k (List.Mem.head ks) with ⟨y, hy⟩
    rcases ih (Or.inl ⟨fun _ => y, trivial⟩) (fun i hi => hm i (List.Mem.tail k hi)) with ⟨f, hf⟩
    refine ⟨fun i => match decEq i k with | isTrue _ => y | isFalse _ => f i, fun i hi => ?_⟩
    cases hi with
    | head =>
      dsimp only
      cases decEq k k with
      | isTrue _ => exact hy
      | isFalse hne => exact False.elim (hne rfl)
    | tail _ hks =>
      dsimp only
      cases decEq i k with
      | isTrue hEq => exact hEq ▸ hy
      | isFalse _ => exact hf i hks

/-- Well-founded formation trees over constructors `S` with port types `P : S → Type u`. -/
inductive Tree {S : Type u} (P : S → Type u) : Type u where
  | node (a : S) (kids : P a → Tree P)

/-- Pointwise extensional equality of formation trees (avoids function extensionality). -/
inductive TreeEq {S : Type u} {P : S → Type u} : Tree P → Tree P → Prop where
  | node {a : S} {f g : P a → Tree P} (h : ∀ i, TreeEq (f i) (g i)) :
      TreeEq (.node a f) (.node a g)

theorem treeEq_refl {S : Type u} {P : S → Type u} : ∀ t : Tree P, TreeEq t t
  | .node _ f => TreeEq.node fun i => treeEq_refl (f i)

theorem treeEq_symm {S : Type u} {P : S → Type u} {x y : Tree P} (h : TreeEq x y) :
    TreeEq y x := by
  induction h with
  | node _ ih => exact TreeEq.node ih

theorem treeEq_trans {S : Type u} {P : S → Type u} {x y z : Tree P}
    (hxy : TreeEq x y) (hyz : TreeEq y z) : TreeEq x z := by
  induction hxy generalizing z with
  | node _ ih =>
    cases hyz with
    | node h2 => exact TreeEq.node fun i => ih i (h2 i)

/-- A tree predicate is extensional when it respects pointwise equality of child tuples. -/
def ExtPred {S : Type u} {P : S → Type u} (L : Tree P → Prop) : Prop :=
  ∀ ⦃x y : Tree P⦄, TreeEq x y → (L x ↔ L y)

/-- Downward closure of a feasibility predicate `L` to immediate subtrees. -/
def Hereditary {S : Type u} {P : S → Type u} (L : Tree P → Prop) : Prop :=
  ∀ ⦃a : S⦄ ⦃f : P a → Tree P⦄, L (.node a f) → ∀ i, L (f i)

/-- Local relational formation law over carrier `V`. -/
abbrev Law {S : Type u} (P : S → Type u) (V : Type v) := ∀ a : S, (P a → V) → V → Prop

/-- Pointwise extensionality of a local relational law in its input tuple. -/
def ExtLaw {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V) : Prop :=
  ∀ ⦃a : S⦄ ⦃f g : P a → V⦄ ⦃v : V⦄, (∀ i, f i = g i) → R a f v → R a g v

/-- Bottom-up realizability of a formation tree `t` at value `v` under law `R`. -/
def Builds {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V) : Tree P → V → Prop
  | .node a f, v => ∃ g : P a → V, R a g v ∧ ∀ i, Builds R (f i) (g i)

/-- Feasibility of `t` under `R`: some value is built. -/
def Possible {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V) (t : Tree P) : Prop :=
  ∃ v, Builds R t v

theorem hereditary_possible {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V) :
    Hereditary (Possible R) := by
  intro _ _ ⟨_, g, _, hkids⟩ i
  exact ⟨g i, hkids i⟩

theorem builds_treeEq {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V)
    {x y : Tree P} (h : TreeEq x y) : ∀ v, Builds R x v ↔ Builds R y v := by
  induction h with
  | node _ ih =>
    intro v
    constructor
    · rintro ⟨g, hR, hkids⟩
      exact ⟨g, hR, fun i => (ih i (g i)).mp (hkids i)⟩
    · rintro ⟨g, hR, hkids⟩
      exact ⟨g, hR, fun i => (ih i (g i)).mpr (hkids i)⟩

theorem extPred_possible {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V) :
    ExtPred (Possible R) := by
  intro x y hxy
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, (builds_treeEq R hxy v).mp hv⟩
  · rintro ⟨v, hv⟩; exact ⟨v, (builds_treeEq R hxy v).mpr hv⟩

/-- Computable single-port update using decidable equality on the port type. -/
def replace {A : Type u} {B : Type v} [DecidableEq A] (f : A → B) (i : A) (x : B) (j : A) : B :=
  match decEq j i with
  | isTrue _ => x
  | isFalse _ => f j

theorem replace_self {A : Type u} {B : Type v} [DecidableEq A] (f : A → B) (i : A) (x : B) :
    replace f i x i = x := by
  unfold replace
  cases decEq i i with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h rfl)

theorem replace_other {A : Type u} {B : Type v} [DecidableEq A] (f : A → B) {i j : A} (x : B)
    (h : j ≠ i) : replace f i x j = f j := by
  unfold replace
  cases decEq j i with
  | isTrue heq => exact False.elim (h heq)
  | isFalse _ => rfl

/-- Single-hole formation frame: operator `op`, designated hole `port`, and sibling subtrees `rest`. -/
structure Frame {S : Type u} (P : S → Type u) where
  op : S
  port : P op
  rest : P op → Tree P

section Contexts
variable {S : Type u} {P : S → Type u} [∀ a, DecidableEq (P a)]

/-- Plug subtree `t` into the hole of frame `e`. -/
def Frame.put (e : Frame P) (t : Tree P) : Tree P :=
  .node e.op (replace e.rest e.port t)

/-- Plug subtree `t` outward along a path of single-hole frames. -/
def plug : List (Frame P) → Tree P → Tree P
  | [], t => t
  | e :: c, t => plug c (e.put t)

theorem plug_append (b c : List (Frame P)) (x : Tree P) :
    plug (b ++ c) x = plug c (plug b x) := by
  induction b generalizing x with
  | nil => rfl
  | cons e b ih => exact ih (e.put x)

theorem treeEq_put (e : Frame P) {x y : Tree P} (h : TreeEq x y) :
    TreeEq (e.put x) (e.put y) := by
  refine TreeEq.node fun i => ?_
  cases decEq i e.port with
  | isTrue hEq =>
    rw [hEq, replace_self, replace_self]
    exact h
  | isFalse hne =>
    rw [replace_other e.rest x hne, replace_other e.rest y hne]
    exact treeEq_refl _

theorem treeEq_plug (c : List (Frame P)) {x y : Tree P} (h : TreeEq x y) :
    TreeEq (plug c x) (plug c y) := by
  induction c generalizing x y with
  | nil => exact h
  | cons e c ih => exact ih (treeEq_put e h)

/-- Question-free single-hole contextual equivalence under continuation feasibility `L`. -/
def Equiv (L : Tree P → Prop) (x y : Tree P) : Prop :=
  ∀ c : List (Frame P), L (plug c x) ↔ L (plug c y)

/-- Constructively witnessed single-hole contextual separation between `x` and `y`. -/
def ContextApart (L : Tree P → Prop) (x y : Tree P) : Prop :=
  ∃ c : List (Frame P), (L (plug c x) ∧ ¬ L (plug c y)) ∨ (L (plug c y) ∧ ¬ L (plug c x))

/-- Simultaneous port congruence of `Equiv L`. -/
def Compositional (L : Tree P → Prop) : Prop :=
  ∀ (a : S) (f g : P a → Tree P),
    (∀ i, Equiv L (f i) (g i)) → Equiv L (.node a f) (.node a g)

/-- Every operator has finitely many ports listed explicitly. -/
def FinitePorts (P : S → Type u) : Prop :=
  ∀ a : S, ∃ l : List (P a), ∀ i : P a, i ∈ l

theorem equiv_refl (L : Tree P → Prop) (x : Tree P) : Equiv L x x :=
  fun _ => Iff.rfl

theorem equiv_symm {L : Tree P → Prop} {x y : Tree P} (h : Equiv L x y) : Equiv L y x :=
  fun c => (h c).symm

theorem equiv_trans {L : Tree P → Prop} {x y z : Tree P}
    (hxy : Equiv L x y) (hyz : Equiv L y z) : Equiv L x z :=
  fun c => (hxy c).trans (hyz c)

theorem equiv_now {L : Tree P → Prop} {x y : Tree P} (h : Equiv L x y) : L x ↔ L y :=
  h []

theorem equiv_put {L : Tree P → Prop} {x y : Tree P} (h : Equiv L x y) (e : Frame P) :
    Equiv L (e.put x) (e.put y) :=
  fun c => h (e :: c)

theorem equiv_of_treeEq {L : Tree P → Prop} (hExt : ExtPred L) {x y : Tree P} (h : TreeEq x y) :
    Equiv L x y :=
  fun c => hExt (treeEq_plug c h)

theorem not_equiv_of_contextApart {L : Tree P → Prop} {x y : Tree P}
    (h : ContextApart L x y) : ¬ Equiv L x y := by
  intro heq
  rcases h with ⟨c, ⟨hx, hny⟩ | ⟨hy, hnx⟩⟩
  · exact hny ((heq c).mp hx)
  · exact hnx ((heq c).mpr hy)

theorem live_put {L : Tree P → Prop} (hL : Hereditary L) (e : Frame P) {x : Tree P}
    (hx : L (e.put x)) : L x := by
  have h := hL hx e.port
  rw [replace_self] at h
  exact h

theorem live_rest_of_put {L : Tree P → Prop} (hL : Hereditary L) {e : Frame P} {x : Tree P}
    (hx : L (e.put x)) {i : P e.op} (hi : i ≠ e.port) : L (e.rest i) := by
  have h := hL hx i
  rw [replace_other e.rest x hi] at h
  exact h

theorem live_plug {L : Tree P → Prop} (hL : Hereditary L) (c : List (Frame P)) {x : Tree P}
    (hx : L (plug c x)) : L x := by
  induction c generalizing x with
  | nil => exact hx
  | cons e c ih => exact live_put hL e (ih hx)

theorem equiv_node_of_diff_list {L : Tree P → Prop} (hExt : ExtPred L)
    {a : S} {f g : P a → Tree P} (l : List (P a))
    (hdiff : ∀ i, i ∉ l → f i = g i)
    (heq : ∀ i, i ∈ l → Equiv L (f i) (g i)) :
    Equiv L (.node a f) (.node a g) := by
  induction l generalizing f with
  | nil =>
    exact equiv_of_treeEq hExt (TreeEq.node fun i => by rw [hdiff i (fun h => nomatch h)]; exact treeEq_refl _)
  | cons k ks ih =>
    have hnoop : TreeEq (.node a f) (.node a (replace f k (f k))) :=
      TreeEq.node fun i => by
        cases decEq i k with
        | isTrue hEq => rw [hEq, replace_self]; exact treeEq_refl _
        | isFalse hne => rw [replace_other f (f k) hne]; exact treeEq_refl _
    have hstep : Equiv L (.node a f) (.node a (replace f k (g k))) :=
      equiv_trans (equiv_of_treeEq hExt hnoop)
        (equiv_put (heq k (List.Mem.head ks)) ⟨a, k, f⟩)
    have hrest : Equiv L (.node a (replace f k (g k))) (.node a g) := by
      apply ih
      · intro i hi
        cases decEq i k with
        | isTrue hEq => rw [hEq, replace_self]
        | isFalse hne =>
          rw [replace_other f (g k) hne]
          exact hdiff i fun hmem => by
            cases hmem with
            | head => exact hne rfl
            | tail _ hks => exact hi hks
      · intro i hi
        cases decEq i k with
        | isTrue hEq => rw [hEq, replace_self]; exact equiv_refl L _
        | isFalse hne =>
          rw [replace_other f (g k) hne]
          exact heq i (List.Mem.tail k hi)
    exact equiv_trans hstep hrest

/-- Every finite-port signature makes every extensional `L` automatically compositional. -/
theorem compositionalOfFinitePorts {L : Tree P → Prop} (hExt : ExtPred L) (hf : FinitePorts P) :
    Compositional L := by
  intro a f g heq
  rcases hf a with ⟨l, hl⟩
  exact equiv_node_of_diff_list hExt l (fun i hi => False.elim (hi (hl i))) (fun i _ => heq i)

/-- Free recombination: every enabled operator succeeds on every tuple of feasible inputs. -/
def FreeRecombination (L : Tree P → Prop) : Prop :=
  ∀ (a : S) (f g : P a → Tree P), L (.node a f) → (∀ i, L (g i)) → L (.node a g)

/-- Local incompatibility for a tree feasibility predicate `L`. -/
def LocalIncompat (L : Tree P → Prop) : Prop :=
  ∃ (a : S) (f g : P a → Tree P), L (.node a f) ∧ (∀ i, L (g i)) ∧ ¬ L (.node a g)

/-- Unconditional constructive equivalence between collapse of live distinctions and free recombination. -/
theorem allLiveEquivIffFreeRecombination {L : Tree P → Prop}
    (hL : Hereditary L) (hC : Compositional L) :
    (∀ x y, L x → L y → Equiv L x y) ↔ FreeRecombination L := by
  constructor
  · intro hall a f g hf hg
    exact (equiv_now (hC a f g fun i => hall (f i) (g i) (hL hf i) (hg i))).mp hf
  · intro hfree
    have hstep : ∀ (c : List (Frame P)) (x y : Tree P), L y → L (plug c x) → L (plug c y) := by
      intro c
      induction c with
      | nil => intro _ _ hy _; exact hy
      | cons e rest ih =>
        intro x y hy hplug
        have hex : L (e.put x) := live_plug hL rest hplug
        have hey : L (e.put y) := hfree e.op (replace e.rest e.port x) (replace e.rest e.port y) hex fun i => by
          cases decEq i e.port with
          | isTrue hEq => rw [hEq, replace_self]; exact hy
          | isFalse hne => rw [replace_other e.rest y hne]; exact live_rest_of_put hL hex hne
        exact ih (e.put x) (e.put y) hey hplug
    intro x y hx hy c
    exact ⟨hstep c x y hy, hstep c y x hx⟩

/-- Constructive first-separation localization along a separating context path. -/
theorem firstSeparationSplit {L : Tree P → Prop} (hL : Hereditary L) [decL : DecidablePred L]
    {x y : Tree P} (hx : L x) (hy : L y) (c : List (Frame P))
    (hsep : L (plug c x) ∧ ¬ L (plug c y)) :
    ∃ (e : Frame P) (u v : Tree P), L u ∧ L v ∧ L (e.put u) ∧ ¬ L (e.put v) := by
  induction c generalizing x y with
  | nil => exact False.elim (hsep.2 hy)
  | cons e rest ih =>
    have hex : L (e.put x) := live_plug hL rest hsep.1
    cases decL (e.put y) with
    | isFalse hny => exact ⟨e, x, y, hx, hy, hex, hny⟩
    | isTrue hey => exact ih hex hey hsep

/-- Constructive pivotal port extraction under finite ports. -/
theorem pivotalOfFinitePorts {L : Tree P → Prop} (hL : Hereditary L) (hExt : ExtPred L)
    (hfp : FinitePorts P) [decL : DecidablePred L]
    {a : S} {f g : P a → Tree P} (hf : L (.node a f)) (hg_live : ∀ i, L (g i))
    (hg : ¬ L (.node a g)) :
    ∃ (e : Frame P) (x y : Tree P), L x ∧ L y ∧ L (e.put x) ∧ ¬ L (e.put y) := by
  rcases hfp a with ⟨l, hl⟩
  suffices aux : ∀ (m : List (P a)) (h : P a → Tree P),
      (∀ i, i ∉ m → h i = g i) → L (.node a h) → (∀ i, L (h i)) →
      ∃ (e : Frame P) (x y : Tree P), L x ∧ L y ∧ L (e.put x) ∧ ¬ L (e.put y) by
    exact aux l f (fun i hi => False.elim (hi (hl i))) hf (fun i => hL hf i)
  intro m
  induction m with
  | nil =>
    intro h hdiff hh _
    have hEq : TreeEq (.node a h) (.node a g) :=
      TreeEq.node fun i => by rw [hdiff i (fun hi => nomatch hi)]; exact treeEq_refl _
    exact False.elim (hg ((hExt hEq).mp hh))
  | cons k ks ih =>
    intro h hdiff hh hh_live
    let e : Frame P := ⟨a, k, h⟩
    have heh : L (e.put (h k)) := (hExt (TreeEq.node fun i => by
      cases decEq i k with
      | isTrue hEq => rw [hEq, replace_self]; exact treeEq_refl _
      | isFalse hne => rw [replace_other h (h k) hne]; exact treeEq_refl _)).mp hh
    cases decL (e.put (g k)) with
    | isFalse hng => exact ⟨e, h k, g k, hh_live k, hg_live k, heh, hng⟩
    | isTrue hgk =>
      apply ih (replace h k (g k))
      · intro i hi
        cases decEq i k with
        | isTrue hEq => rw [hEq, replace_self]
        | isFalse hne =>
          rw [replace_other h (g k) hne]
          exact hdiff i fun hm => by cases hm with | head => exact hne rfl | tail _ ht => exact hi ht
      · exact hgk
      · intro i
        cases decEq i k with
        | isTrue hEq => rw [hEq, replace_self]; exact hg_live k
        | isFalse hne => rw [replace_other h (g k) hne]; exact hh_live i

/-- Predicate-level equivalence: witnessed contextual distinction iff local incompatibility. -/
theorem localIncompatIffContextApart {L : Tree P → Prop} (hL : Hereditary L) (hExt : ExtPred L)
    (hfp : FinitePorts P) [DecidablePred L] :
    (∃ x y, L x ∧ L y ∧ ContextApart L x y) ↔ LocalIncompat L := by
  constructor
  · rintro ⟨x, y, hx, hy, c, hsep⟩
    have hframe : ∃ (e : Frame P) (u v : Tree P), L u ∧ L v ∧ L (e.put u) ∧ ¬ L (e.put v) :=
      hsep.elim (firstSeparationSplit hL hx hy c) (firstSeparationSplit hL hy hx c)
    rcases hframe with ⟨e, u, v, _, hv, h1, h2⟩
    refine ⟨e.op, replace e.rest e.port u, replace e.rest e.port v, h1, fun i => ?_, h2⟩
    cases decEq i e.port with
    | isTrue hEq => rw [hEq, replace_self]; exact hv
    | isFalse hne => rw [replace_other e.rest v hne]; exact live_rest_of_put hL h1 hne
  · rintro ⟨a, f, g, hf, hg_live, hng⟩
    rcases pivotalOfFinitePorts hL hExt hfp hf hg_live hng with ⟨e, x, y, hx, hy, h1, h2⟩
    exact ⟨x, y, hx, hy, [e], Or.inl ⟨h1, h2⟩⟩

/-! ### Offer-Level Law Incompatibility (`questionFreeDistinctionIffIncompat`) -/

/-- Output value set produced by operator `a` under `R` from port-indexed value sets `B`. -/
def Image {V : Type v} (R : Law P V) (a : S) (B : P a → V → Prop) (v : V) : Prop :=
  ∃ g : P a → V, R a g v ∧ ∀ i, B i (g i)

/-- Least family of nonempty product value sets generated bottom-up by `R`. -/
inductive Offer {V : Type v} (R : Law P V) : (V → Prop) → Prop where
  | make {a : S} {B : P a → V → Prop} :
      (∀ i, Offer R (B i)) → (∃ v, Image R a B v) → Offer R (Image R a B)

/-- Purely law-level incompatibility on generated offers. -/
def Incompatible {V : Type v} (R : Law P V) : Prop :=
  ∃ (a : S) (B C : P a → V → Prop),
    (∀ i, Offer R (B i)) ∧ (∀ i, Offer R (C i)) ∧
    (∃ v, Image R a B v) ∧ ¬ ∃ v, Image R a C v

omit [∀ a, DecidableEq (P a)] in
private theorem image_iff_builds_node {V : Type v} (R : Law P V) {a : S}
    {B : P a → V → Prop} {f : P a → Tree P}
    (h : ∀ i v, B i v ↔ Builds R (f i) v) (v : V) :
    Image R a B v ↔ Builds R (.node a f) v :=
  ⟨fun ⟨g, hR, hBg⟩ => ⟨g, hR, fun i => (h i (g i)).mp (hBg i)⟩,
   fun ⟨g, hR, hfg⟩ => ⟨g, hR, fun i => (h i (g i)).mpr (hfg i)⟩⟩

theorem offerToTree {V : Type v} (R : Law P V) (hfp : FinitePorts P) {B : V → Prop}
    (h : Offer R B) : ∃ t : Tree P, Possible R t ∧ ∀ v, B v ↔ Builds R t v := by
  induction h with
  | @make a Bs _ hne ih =>
    rcases hfp a with ⟨l, hl⟩
    rcases finiteChoice l hl ih with ⟨f, hf⟩
    have hiff : ∀ v, Image R a Bs v ↔ Builds R (.node a f) v :=
      image_iff_builds_node R fun i => (hf i).2
    rcases hne with ⟨v, hv⟩
    exact ⟨.node a f, ⟨v, (hiff v).mp hv⟩, hiff⟩

theorem treeToOffer {V : Type v} (R : Law P V) (hfp : FinitePorts P) :
    ∀ t : Tree P, Possible R t → ∃ B : V → Prop, Offer R B ∧ ∀ v, B v ↔ Builds R t v
  | .node a f, ht => by
    rcases hfp a with ⟨l, hl⟩
    have hkids : ∀ i, ∃ B : V → Prop, Offer R B ∧ ∀ v, B v ↔ Builds R (f i) v :=
      fun i => treeToOffer R hfp (f i) (hereditary_possible R ht i)
    rcases finiteChoice l hl hkids with ⟨Bs, hBs⟩
    have hiff : ∀ v, Image R a Bs v ↔ Builds R (.node a f) v :=
      image_iff_builds_node R fun i => (hBs i).2
    rcases ht with ⟨v, hv⟩
    exact ⟨Image R a Bs, Offer.make (fun i => (hBs i).1) ⟨v, (hiff v).mpr hv⟩, hiff⟩

/-- **Question-Free Distinction iff Local Incompatibility (`questionFreeDistinctionIffIncompat`):**
under finite ports and decidable tree feasibility, a local relational law `R` produces a
witnessed single-hole contextual distinction between two feasible histories if and only if
`R` is incompatible on generated offers. -/
theorem questionFreeDistinctionIffIncompat {V : Type v} (R : Law P V)
    (hfp : FinitePorts P) [DecidablePred (Possible R)] :
    (∃ x y, Possible R x ∧ Possible R y ∧ ContextApart (Possible R) x y) ↔ Incompatible R := by
  refine (localIncompatIffContextApart (hereditary_possible R) (extPred_possible R) hfp).trans ⟨?_, ?_⟩
  · rintro ⟨a, f, g, hf, hg_live, hng⟩
    rcases hfp a with ⟨l, hl⟩
    rcases finiteChoice l hl (fun i => treeToOffer R hfp (f i) (hereditary_possible R hf i)) with ⟨Bs, hBs⟩
    rcases finiteChoice l hl (fun i => treeToOffer R hfp (g i) (hg_live i)) with ⟨Cs, hCs⟩
    have hBiff := image_iff_builds_node R fun i => (hBs i).2
    have hCiff := image_iff_builds_node R fun i => (hCs i).2
    rcases hf with ⟨v, hv⟩
    refine ⟨a, Bs, Cs, fun i => (hBs i).1, fun i => (hCs i).1, ⟨v, (hBiff v).mpr hv⟩, ?_⟩
    rintro ⟨w, hw⟩
    exact hng ⟨w, (hCiff w).mp hw⟩
  · rintro ⟨a, Bs, Cs, hB, hC, ⟨v, hv⟩, hCnv⟩
    rcases hfp a with ⟨l, hl⟩
    rcases finiteChoice l hl (fun i => offerToTree R hfp (hB i)) with ⟨f, hf⟩
    rcases finiteChoice l hl (fun i => offerToTree R hfp (hC i)) with ⟨g, hg⟩
    have hBiff := image_iff_builds_node R fun i => (hf i).2
    have hCiff := image_iff_builds_node R fun i => (hg i).2
    refine ⟨a, f, g, ⟨v, (hBiff v).mp hv⟩, fun i => (hg i).1, ?_⟩
    rintro ⟨w, hw⟩
    exact hCnv ⟨w, (hCiff w).mpr hw⟩

/-! ## 2. Quotient-Free Exact Local Deterministic Realization and `EncounterSediment` Bridge -/

/-- Exact local deterministic realization of `L` on an effective-class carrier `(V, eqV)`,
represented constructively without a quotient type. -/
structure ExactDetRealization (L : Tree P → Prop) {V : Type u}
    (eqV : V → V → Prop) (R : Law P V) : Prop where
  eqv : Equivalence eqV
  respIn : ∀ ⦃a : S⦄ ⦃g₁ g₂ : P a → V⦄ ⦃v : V⦄, (∀ i, eqV (g₁ i) (g₂ i)) → R a g₁ v → R a g₂ v
  respOut : ∀ ⦃a : S⦄ ⦃g : P a → V⦄ ⦃v w : V⦄, eqV v w → R a g v → R a g w
  det : ∀ ⦃a : S⦄ ⦃g₁ g₂ : P a → V⦄ ⦃v w : V⦄, (∀ i, eqV (g₁ i) (g₂ i)) → R a g₁ v → R a g₂ w → eqV v w
  realizes : ∀ t, Possible R t ↔ L t
  exact : ∀ t u, L t → L u → (Equiv L t u ↔ ∃ v w, Builds R t v ∧ Builds R u w ∧ eqV v w)

private theorem builds_respOut {L : Tree P → Prop} {V : Type u} {eqV : V → V → Prop} {R : Law P V}
    (h : ExactDetRealization L eqV R) : ∀ {t : Tree P} {v w : V}, eqV v w → Builds R t v → Builds R t w
  | .node _ _, _, _, hvw, ⟨g, hR, hkids⟩ => ⟨g, h.respOut hvw hR, hkids⟩

private theorem builds_det {L : Tree P → Prop} {V : Type u} {eqV : V → V → Prop} {R : Law P V}
    (h : ExactDetRealization L eqV R) : ∀ {t : Tree P} {v w : V}, Builds R t v → Builds R t w → eqV v w
  | .node _ _, _, _, ⟨_, hR₁, hk₁⟩, ⟨_, hR₂, hk₂⟩ =>
    h.det (fun i => builds_det h (hk₁ i) (hk₂ i)) hR₁ hR₂

omit [∀ a, DecidableEq (P a)] in
private theorem builds_node_congr {V : Type v} {R : Law P V} {a : S} {f f' : P a → Tree P}
    (h : ∀ i w, Builds R (f i) w ↔ Builds R (f' i) w) (v : V) :
    Builds R (.node a f) v ↔ Builds R (.node a f') v :=
  ⟨fun ⟨g, hR, hk⟩ => ⟨g, hR, fun i => (h i (g i)).mp (hk i)⟩,
   fun ⟨g, hR, hk⟩ => ⟨g, hR, fun i => (h i (g i)).mpr (hk i)⟩⟩

private theorem builds_put_congr {V : Type v} {R : Law P V} {t u : Tree P}
    (h : ∀ w, Builds R t w ↔ Builds R u w) (e : Frame P) (v : V) :
    Builds R (e.put t) v ↔ Builds R (e.put u) v := by
  refine builds_node_congr (fun i w => ?_) v
  cases decEq i e.port with
  | isTrue hEq => rw [hEq, replace_self, replace_self]; exact h w
  | isFalse hne => rw [replace_other e.rest t hne, replace_other e.rest u hne]

private theorem builds_plug_congr {V : Type v} {R : Law P V} {t u : Tree P}
    (h : ∀ w, Builds R t w ↔ Builds R u w) (c : List (Frame P)) (v : V) :
    Builds R (plug c t) v ↔ Builds R (plug c u) v := by
  induction c generalizing t u with
  | nil => exact h v
  | cons e c ih => exact ih (builds_put_congr h e)

/-- Canonical quotient-free local law on `(Tree P, Equiv L)`. -/
def quotientLaw (L : Tree P → Prop) : Law P (Tree P) :=
  fun a g v => ∃ f : P a → Tree P, L (.node a f) ∧ (∀ i, Equiv L (g i) (f i)) ∧ Equiv L v (.node a f)

theorem buildsQuotientLaw {L : Tree P → Prop} (hL : Hereditary L) (hC : Compositional L) :
    ∀ (t v : Tree P), Builds (quotientLaw L) t v ↔ L t ∧ Equiv L v t
  | .node a f, v => by
    constructor
    · rintro ⟨g, ⟨f', hf', hgf', hvf'⟩, hkids⟩
      have hff' : ∀ i, Equiv L (f' i) (f i) := fun i =>
        equiv_trans (equiv_symm (hgf' i)) ((buildsQuotientLaw hL hC (f i) (g i)).mp (hkids i)).2
      have hnode : Equiv L (.node a f') (.node a f) := hC a f' f hff'
      exact ⟨(equiv_now hnode).mp hf', equiv_trans hvf' hnode⟩
    · rintro ⟨ht, hv⟩
      exact ⟨f, ⟨f, ht, fun i => equiv_refl L (f i), hv⟩,
        fun i => (buildsQuotientLaw hL hC (f i) (f i)).mpr ⟨hL ht i, equiv_refl L (f i)⟩⟩

/-- **Exact Local Deterministic Realization iff Compositional (`quotientExactRealizationIffCompositional`):**
for any hereditary `L`, simultaneous port congruence holds if and only if `L` admits an exact
local deterministic realization on an effective-class carrier `(V, eqV)`. -/
theorem quotientExactRealizationIffCompositional {L : Tree P → Prop} (hL : Hereditary L) :
    Compositional L ↔
      ∃ (V : Type u) (eqV : V → V → Prop) (R : Law P V), ExactDetRealization L eqV R := by
  constructor
  · intro hC
    refine ⟨Tree P, Equiv L, quotientLaw L, ?_⟩
    exact
      { eqv := ⟨equiv_refl L, fun h => equiv_symm h, fun h1 h2 => equiv_trans h1 h2⟩
        respIn := fun _ _ _ _ hg ⟨f, hf, hgf, hvf⟩ =>
          ⟨f, hf, fun i => equiv_trans (equiv_symm (hg i)) (hgf i), hvf⟩
        respOut := fun _ _ _ _ hvw ⟨f, hf, hgf, hvf⟩ =>
          ⟨f, hf, hgf, equiv_trans (equiv_symm hvw) hvf⟩
        det := fun a _ _ _ _ hg ⟨f₁, _, hg₁, hv⟩ ⟨f₂, _, hg₂, hw⟩ =>
          have h12 : ∀ i, Equiv L (f₁ i) (f₂ i) := fun i =>
            equiv_trans (equiv_symm (hg₁ i)) (equiv_trans (hg i) (hg₂ i))
          equiv_trans hv (equiv_trans (hC a f₁ f₂ h12) (equiv_symm hw))
        realizes := fun t =>
          ⟨fun ⟨v, hv⟩ => ((buildsQuotientLaw hL hC t v).mp hv).1,
           fun ht => ⟨t, (buildsQuotientLaw hL hC t t).mpr ⟨ht, equiv_refl L t⟩⟩⟩
        exact := fun t u ht hu =>
          ⟨fun heq => ⟨t, u, (buildsQuotientLaw hL hC t t).mpr ⟨ht, equiv_refl L t⟩,
            (buildsQuotientLaw hL hC u u).mpr ⟨hu, equiv_refl L u⟩, heq⟩,
           fun ⟨v, w, htv, huw, hvw⟩ =>
            equiv_trans (equiv_symm ((buildsQuotientLaw hL hC t v).mp htv).2)
              (equiv_trans hvw ((buildsQuotientLaw hL hC u w).mp huw).2)⟩ }
  · rintro ⟨_, eqV, R, hR⟩ a f g hfg
    have hdir : ∀ (f₁ f₂ : P a → Tree P), (∀ i, Equiv L (f₁ i) (f₂ i)) →
        ∀ c, L (plug c (.node a f₁)) → L (plug c (.node a f₂)) := by
      intro f₁ f₂ h12 c hlive
      have hnode1 : L (.node a f₁) := live_plug hL c hlive
      have hkids : ∀ i w, Builds R (f₁ i) w ↔ Builds R (f₂ i) w := by
        intro i w
        have h1 : L (f₁ i) := hL hnode1 i
        have h2 : L (f₂ i) := (equiv_now (h12 i)).mp h1
        rcases (hR.exact (f₁ i) (f₂ i) h1 h2).mp (h12 i) with ⟨v₁, v₂, hv₁, hv₂, hv12⟩
        exact ⟨fun hw => builds_respOut hR (hR.eqv.trans (hR.eqv.symm hv12) (builds_det hR hv₁ hw)) hv₂,
               fun hw => builds_respOut hR (hR.eqv.trans hv12 (builds_det hR hv₂ hw)) hv₁⟩
      rcases (hR.realizes (plug c (.node a f₁))).mpr hlive with ⟨v, hv⟩
      exact (hR.realizes (plug c (.node a f₂))).mp
        ⟨v, (builds_plug_congr (builds_node_congr hkids) c v).mp hv⟩
    intro c
    exact ⟨hdir f g hfg c, hdir g f (fun i => equiv_symm (hfg i)) c⟩

/-- Finite-port automatic exact local deterministic realization corollary. -/
theorem exactRealizationOfFinitePorts {L : Tree P → Prop}
    (hL : Hereditary L) (hExt : ExtPred L) (hf : FinitePorts P) :
    ∃ (V : Type u) (eqV : V → V → Prop) (R : Law P V), ExactDetRealization L eqV R :=
  (quotientExactRealizationIffCompositional hL).mp (compositionalOfFinitePorts hExt hf)

end Contexts

/-! ### Bridge to `EncounterSediment.StageSame` -/

/-- Binary-encounter signature with nullary leaves `leaf a` and one binary composition `join`. -/
inductive BinSig (A : Type u) : Type u where
  | leaf (a : A)
  | join

/-- Port family for `BinSig`: empty for leaves, `Bool` (`false` = left, `true` = right) for `join`. -/
def BinPorts {A : Type u} : BinSig A → Type u
  | .leaf _ => PEmpty.{u + 1}
  | .join => ULift.{u} Bool

instance instDecEqBinPorts {A : Type u} : ∀ s : BinSig A, DecidableEq (BinPorts s)
  | .leaf _ => fun x => PEmpty.elim x
  | .join => fun ⟨x⟩ ⟨y⟩ => match decEq x y with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun heq => h (congrArg ULift.down heq))

/-- Binary encounter operation on `Tree BinPorts`. -/
def binMeet {A : Type u} (x y : Tree (@BinPorts A)) : Tree (@BinPorts A) :=
  .node .join fun b => match b.down with | false => x | true => y

/-- Stage-0 seed predicate selecting all nullary leaf trees. -/
def binLeafSeed {A : Type u} : Tree (@BinPorts A) → Prop
  | .node (.leaf _) _ => True
  | .node .join _ => False

private def natMax (a b : Nat) : Nat :=
  match Nat.decLe a b with | isTrue _ => b | isFalse _ => a

private theorem natMax_left (a b : Nat) : a ≤ natMax a b := by
  dsimp only [natMax]
  cases Nat.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact Nat.le_refl a

private theorem natMax_right (a b : Nat) : b ≤ natMax a b := by
  dsimp only [natMax]
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse h => exact Nat.le_of_lt (Nat.lt_of_not_ge h)

private def treeHeight {A : Type u} : Tree (@BinPorts A) → Nat
  | .node (.leaf _) _ => 0
  | .node .join f => natMax (treeHeight (f ⟨false⟩)) (treeHeight (f ⟨true⟩)) + 1

private theorem genMono {U : Type u} (meet : U → U → U) (G₀ : U → Prop) :
    ∀ {m n : Nat} {u : U}, m ≤ n → Gen meet G₀ m u → Gen meet G₀ n u
  | _, _, _, hle, hu => by
    induction hle with
    | refl => exact hu
    | step _ ih => exact Or.inl ih

private theorem binTreeEqMeet {A : Type u} (f : BinPorts (.join : BinSig A) → Tree (@BinPorts A)) :
    TreeEq (.node .join f) (binMeet (f ⟨false⟩) (f ⟨true⟩)) :=
  TreeEq.node fun ⟨b⟩ => by cases b <;> exact treeEq_refl _

private theorem binTreeGenEquiv {A : Type u} :
    ∀ t : Tree (@BinPorts A), ∃ u : Tree (@BinPorts A), TreeEq t u ∧ Gen binMeet binLeafSeed (treeHeight t) u
  | .node (.leaf a) f => ⟨.node (.leaf a) f, treeEq_refl _, trivial⟩
  | .node .join f => by
    rcases binTreeGenEquiv (f ⟨false⟩) with ⟨uL, hEqL, hGenL⟩
    rcases binTreeGenEquiv (f ⟨true⟩) with ⟨uR, hEqR, hGenR⟩
    let m := natMax (treeHeight (f ⟨false⟩)) (treeHeight (f ⟨true⟩))
    have hL' : Gen binMeet binLeafSeed m uL := genMono binMeet binLeafSeed (natMax_left _ _) hGenL
    have hR' : Gen binMeet binLeafSeed m uR := genMono binMeet binLeafSeed (natMax_right _ _) hGenR
    refine ⟨binMeet uL uR, ?_, Or.inr ⟨uL, uR, hL', hR', rfl⟩⟩
    exact treeEq_trans (binTreeEqMeet f) (TreeEq.node fun ⟨b⟩ => by cases b; exact hEqL; exact hEqR)

private def maxFrameHeight {A : Type u} : List (Frame (@BinPorts A)) → Nat
  | [] => 0
  | e :: rest =>
    match e.op, e.port, e.rest with
    | .leaf _, p, _ => PEmpty.elim p
    | .join, ⟨false⟩, r => natMax (treeHeight (r ⟨true⟩)) (maxFrameHeight rest)
    | .join, ⟨true⟩, r => natMax (treeHeight (r ⟨false⟩)) (maxFrameHeight rest)

/-- **Bridge from Continuation Feasibility into `EncounterSediment.StageSame`
(`encounterStageSameFromFeasibility`):**
1. For ANY signature `(S, P)` and any binary operation `meet` realizable by single-hole frames,
   if `feas : Tree P → Bool` reflects `L`, then `Equiv L x y` implies `StageSame meet feas G₀ n x y`
   at every stage `n`.
2. On binary formation trees `Tree BinPorts` with nullary leaf seeds `binLeafSeed`, single-hole
   contextual equivalence `Equiv L x y` is **exact**: it coincides with `∀ n, StageSame binMeet feas binLeafSeed n x y`.

*Honest disclosure:* `L` (and its Boolean reflection `feas`) is an exogenous continuation-feasibility
predicate replacing an arbitrary state readout `obs : U → O`, not closed origin from nothing. -/
theorem encounterStageSameFromFeasibility :
    (∀ {S : Type u} {P : S → Type u} [∀ a, DecidableEq (P a)]
        {L : Tree P → Prop}, ExtPred L → ∀ (feas : Tree P → Bool),
        (∀ t, L t ↔ feas t = true) →
        ∀ (meet : Tree P → Tree P → Tree P) (leftF rightF : Tree P → Frame P),
        (∀ x u, TreeEq ((leftF u).put x) (meet x u)) →
        (∀ x u, TreeEq ((rightF u).put x) (meet u x)) →
        ∀ (G₀ : Tree P → Prop) (n : Nat) {x y : Tree P},
      Equiv L x y → StageSame meet feas G₀ n x y) ∧
    (∀ {A : Type u} {L : Tree (@BinPorts A) → Prop}, ExtPred L →
        ∀ (feas : Tree (@BinPorts A) → Bool), (∀ t, L t ↔ feas t = true) →
        ∀ (x y : Tree (@BinPorts A)),
      Equiv L x y ↔ ∀ n : Nat, StageSame binMeet feas binLeafSeed n x y) := by
  have hBoolEq : ∀ {α : Type u} {L : α → Prop} {feas : α → Bool},
      (∀ t, L t ↔ feas t = true) → ∀ {x y : α}, (L x ↔ L y) → feas x = feas y := by
    intro _ _ feas hF x y hiff
    cases hx : feas x <;> cases hy : feas y
    · rfl
    · exact Bool.noConfusion (((hF x).mp ((hiff.mpr ((hF y).mpr hy)))).symm.trans hx)
    · exact Bool.noConfusion (((hF y).mp ((hiff.mp ((hF x).mpr hx)))).symm.trans hy)
    · rfl
  have hPart1 : ∀ {S : Type u} {P : S → Type u} [∀ a, DecidableEq (P a)]
      {L : Tree P → Prop} (hExt : ExtPred L) (feas : Tree P → Bool)
      (hFeas : ∀ t, L t ↔ feas t = true)
      (meet : Tree P → Tree P → Tree P)
      (leftF rightF : Tree P → Frame P)
      (hLeft : ∀ x u, TreeEq ((leftF u).put x) (meet x u))
      (hRight : ∀ x u, TreeEq ((rightF u).put x) (meet u x))
      (G₀ : Tree P → Prop) (n : Nat) {x y : Tree P},
      Equiv L x y → StageSame meet feas G₀ n x y := by
    intro S P _ L hExt feas hFeas meet leftF rightF hLeft hRight G₀ n x y hxy
    refine sameOfClosed (Equiv L)
      (fun p q hpq o => by
        have heq : feas p = feas q := hBoolEq hFeas (equiv_now hpq)
        exact ⟨fun hp => heq.symm.trans hp, fun hq => heq.trans hq⟩)
      (fun p q hpq act => match act with
        | .inl ⟨u, _⟩ =>
          equiv_trans (equiv_of_treeEq hExt (treeEq_symm (hLeft p u)))
            (equiv_trans (equiv_put hpq (leftF u)) (equiv_of_treeEq hExt (hLeft q u)))
        | .inr ⟨u, _⟩ =>
          equiv_trans (equiv_of_treeEq hExt (treeEq_symm (hRight p u)))
            (equiv_trans (equiv_put hpq (rightF u)) (equiv_of_treeEq hExt (hRight q u))))
      x y hxy
  refine ⟨hPart1, ?_⟩
  intro A L hExt feas hFeas x y
  constructor
  · intro hxy n
    refine hPart1 hExt feas hFeas binMeet
      (fun u => ⟨.join, ⟨false⟩, fun _ => u⟩)
      (fun u => ⟨.join, ⟨true⟩, fun _ => u⟩)
      (fun p u => TreeEq.node fun ⟨b⟩ => by
        dsimp only [Frame.put, binMeet]
        cases b
        · exact treeEq_refl _
        · exact treeEq_refl _)
      (fun p u => TreeEq.node fun ⟨b⟩ => by
        dsimp only [Frame.put, binMeet]
        cases b
        · exact treeEq_refl _
        · exact treeEq_refl _)
      binLeafSeed n hxy
  · intro hall c
    let N := maxFrameHeight c
    suffices hwalk : ∀ (cs : List (Frame (@BinPorts A))) (p q : Tree (@BinPorts A)),
        maxFrameHeight cs ≤ N → StageSame binMeet feas binLeafSeed N p q →
        (L (plug cs p) ↔ L (plug cs q)) by
      exact hwalk c x y (Nat.le_refl N) (hall N)
    intro cs
    induction cs with
    | nil =>
      intro p q _ hS
      have hEq : feas p = feas q := ((sameNow hS (feas p)).mp rfl).symm
      exact ⟨fun hp => (hFeas q).mpr (hEq.symm.trans ((hFeas p).mp hp)),
             fun hq => (hFeas p).mpr (hEq.trans ((hFeas q).mp hq))⟩
    | cons e rest ih =>
      intro p q hle hS
      cases e with
      | mk op port r =>
        cases op with
        | leaf _ => exact PEmpty.elim port
        | join =>
          cases port with
          | up b =>
            cases b with
            | false =>
              dsimp only [maxFrameHeight] at hle
              rcases binTreeGenEquiv (r ⟨true⟩) with ⟨u, hEqU, hGenU⟩
              have hGenN : Gen binMeet binLeafSeed N u :=
                genMono binMeet binLeafSeed (Nat.le_trans (natMax_left _ _) hle) hGenU
              have hStep := sameStep hS (.inl ⟨u, hGenN⟩)
              have hrest := ih (binMeet p u) (binMeet q u) (Nat.le_trans (natMax_right _ _) hle) hStep
              have hP : TreeEq (Frame.put ⟨.join, ⟨false⟩, r⟩ p) (binMeet p u) :=
                TreeEq.node fun ⟨b'⟩ => by
                  cases b'
                  · rw [replace_self]; exact treeEq_refl _
                  · rw [replace_other r p (fun h => Bool.noConfusion (congrArg ULift.down h))]; exact hEqU
              have hQ : TreeEq (Frame.put ⟨.join, ⟨false⟩, r⟩ q) (binMeet q u) :=
                TreeEq.node fun ⟨b'⟩ => by
                  cases b'
                  · rw [replace_self]; exact treeEq_refl _
                  · rw [replace_other r q (fun h => Bool.noConfusion (congrArg ULift.down h))]; exact hEqU
              exact (hExt (treeEq_plug rest hP)).trans (hrest.trans (hExt (treeEq_plug rest hQ)).symm)
            | true =>
              dsimp only [maxFrameHeight] at hle
              rcases binTreeGenEquiv (r ⟨false⟩) with ⟨u, hEqU, hGenU⟩
              have hGenN : Gen binMeet binLeafSeed N u :=
                genMono binMeet binLeafSeed (Nat.le_trans (natMax_left _ _) hle) hGenU
              have hStep := sameStep hS (.inr ⟨u, hGenN⟩)
              have hrest := ih (binMeet u p) (binMeet u q) (Nat.le_trans (natMax_right _ _) hle) hStep
              have hP : TreeEq (Frame.put ⟨.join, ⟨true⟩, r⟩ p) (binMeet u p) :=
                TreeEq.node fun ⟨b'⟩ => by
                  cases b'
                  · rw [replace_other r p (fun h => Bool.noConfusion (congrArg ULift.down h))]; exact hEqU
                  · rw [replace_self]; exact treeEq_refl _
              have hQ : TreeEq (Frame.put ⟨.join, ⟨true⟩, r⟩ q) (binMeet u q) :=
                TreeEq.node fun ⟨b'⟩ => by
                  cases b'
                  · rw [replace_other r q (fun h => Bool.noConfusion (congrArg ULift.down h))]; exact hEqU
                  · rw [replace_self]; exact treeEq_refl _
              exact (hExt (treeEq_plug rest hP)).trans (hrest.trans (hExt (treeEq_plug rest hQ)).symm)

/-! ## 3. Cut-Induced Rooted Causal DAG Without Pre-Factored `I → V` -/

/-- Abstract inquiry framework: atomic questions `ask` and local predicate transformers `pre`. -/
structure Inquiry (H : Type u) (C : Type v) (I : Type w) where
  ask : C → H → Prop
  pre : I → (H → Prop) → H → Prop

/-- Predicate invariance under a binary relation `R`. -/
def PredInvariant {H : Type u} (R : H → H → Prop) (p : H → Prop) : Prop :=
  ∀ ⦃x y : H⦄, R x y → (p x ↔ p y)

/-- A relation `R` is `F`-stable when every `ask c` is `R`-invariant and every `pre i` preserves
`R`-invariance. -/
def Inquiry.Stable {H : Type u} {C : Type v} {I : Type w} (F : Inquiry H C I)
    (R : H → H → Prop) : Prop :=
  (∀ c, PredInvariant R (F.ask c)) ∧ ∀ i p, PredInvariant R p → PredInvariant R (F.pre i p)

/-- Reflexive `F`-stability. -/
def Inquiry.ReflStable {H : Type u} {C : Type v} {I : Type w} (F : Inquiry H C I)
    (R : H → H → Prop) : Prop :=
  (∀ x, R x x) ∧ F.Stable R

/-- Effective-class equivalence: coarsest reflexive `F`-stable relation on `H` (quotient-free). -/
def Inquiry.Same {H : Type u} {C : Type v} {I : Type w} (F : Inquiry H C I) (x y : H) : Prop :=
  ∃ R : H → H → Prop, F.ReflStable R ∧ R x y

namespace Inquiry

variable {H : Type u} {C : Type v} {I : Type w} (F : Inquiry H C I)

theorem same_refl (x : H) : F.Same x x :=
  ⟨Eq, ⟨fun _ => rfl, ⟨fun _ _ _ h => h ▸ Iff.rfl, fun _ _ _ _ _ h => h ▸ Iff.rfl⟩⟩, rfl⟩

theorem same_symm {x y : H} (h : F.Same x y) : F.Same y x := by
  rcases h with ⟨R, ⟨hrefl, hAsk, hPre⟩, hxy⟩
  refine ⟨fun a b => R b a, ⟨hrefl, fun c a b hab => (hAsk c hab).symm, fun i p hp a b hab => ?_⟩, hxy⟩
  exact (hPre i p (fun _ _ h' => (hp h').symm) hab).symm

theorem same_trans {x y z : H} (hxy : F.Same x y) (hyz : F.Same y z) : F.Same x z := by
  rcases hxy with ⟨R₁, ⟨hr₁, hA₁, hP₁⟩, h1⟩
  rcases hyz with ⟨R₂, ⟨hr₂, hA₂, hP₂⟩, h2⟩
  let R : H → H → Prop := fun a c => ∃ b, R₁ a b ∧ R₂ b c
  refine ⟨R, ⟨fun a => ⟨a, hr₁ a, hr₂ a⟩, ?_, ?_⟩, ⟨y, h1, h2⟩⟩
  · intro c a d ⟨b, hab, hbd⟩
    exact (hA₁ c hab).trans (hA₂ c hbd)
  · intro i p hp a d ⟨b, hab, hbd⟩
    have hp1 : PredInvariant R₁ p := fun u v huv => hp ⟨v, huv, hr₂ v⟩
    have hp2 : PredInvariant R₂ p := fun u v huv => hp ⟨u, hr₁ u, huv⟩
    exact (hP₁ i p hp1 hab).trans (hP₂ i p hp2 hbd)

theorem stable_same : F.Stable F.Same := by
  refine ⟨fun c x y ⟨R, ⟨_, hA, _⟩, hxy⟩ => hA c hxy, ?_⟩
  intro i p hp x y ⟨R, ⟨hr, _, hP⟩, hxy⟩
  exact hP i p (fun u v huv => hp ⟨R, ⟨hr, ‹_›, hP⟩, huv⟩) hxy

theorem invariant_sameClass (y : H) : PredInvariant F.Same (F.Same y) :=
  fun _ _ hxz => ⟨fun hyx => F.same_trans hyx hxz, fun hyz => F.same_trans hyz (F.same_symm hxz)⟩

/-- Well-founded derivation closure under allowed local rules `J : I → Prop`. -/
inductive Derives (J : I → Prop) (p : H → Prop) : H → Prop where
  | done {x : H} (hx : p x) : Derives J p x
  | use {i : I} {q : H → Prop} {x : H} (hi : J i) (hq : PredInvariant F.Same q)
      (hx : F.pre i q x) (sub : ∀ y, q y → Derives J p y) : Derives J p x

/-- Backward-closed `J`-cut: a saturated predicate closed under every `J`-permitted local rule. -/
def Cut (J : I → Prop) (K : H → Prop) : Prop :=
  PredInvariant F.Same K ∧
    ∀ i, J i → ∀ q, PredInvariant F.Same q → (∀ y, q y → K y) → ∀ x, F.pre i q x → K x

/-- Every `J`-permitted local affirmation on a saturated subgoal can be witnessed by a single class. -/
def SingleTarget (J : I → Prop) : Prop :=
  ∀ i, J i → ∀ q, PredInvariant F.Same q → ∀ x, F.pre i q x → ∃ y, q y ∧ F.Derives J (F.Same y) x

/-- Arbitrary unions (including the empty union) of `J`-cuts remain `J`-cuts. -/
def UnionClosed (J : I → Prop) : Prop :=
  ∀ B : (H → Prop) → Prop, (∀ K, B K → F.Cut J K) → F.Cut J (fun x => ∃ K, B K ∧ K x)

theorem derives_bind {J : I → Prop} {p q : H → Prop} {x : H}
    (h : F.Derives J p x) (sub : ∀ y, p y → F.Derives J q y) : F.Derives J q x := by
  induction h with
  | done hx => exact sub _ hx
  | use hi hq hx _ ih => exact Derives.use hi hq hx ih

theorem invariant_derives (J : I → Prop) {p : H → Prop} (hp : PredInvariant F.Same p) :
    PredInvariant F.Same (F.Derives J p) := by
  have step : ∀ {x y : H}, F.Same x y → F.Derives J p x → F.Derives J p y := by
    intro x y hxy hx
    cases hx with
    | done hpx => exact Derives.done ((hp hxy).mp hpx)
    | @use i _ _ hi hq hpre hsub => exact Derives.use hi hq ((F.stable_same.2 i _ hq hxy).mp hpre) hsub
  exact fun _ _ hxy => ⟨step hxy, step (F.same_symm hxy)⟩

theorem cut_derives (J : I → Prop) {p : H → Prop} (hp : PredInvariant F.Same p) :
    F.Cut J (F.Derives J p) :=
  ⟨F.invariant_derives J hp, fun _ hi _ hq hsub _ hx => Derives.use hi hq hx hsub⟩

theorem derives_iff_cuts (J : I → Prop) {p : H → Prop} (hp : PredInvariant F.Same p) (x : H) :
    F.Derives J p x ↔ ∀ K, F.Cut J K → (∀ y, p y → K y) → K x := by
  constructor
  · intro h K hK hpK
    induction h with
    | done hy => exact hpK _ hy
    | use hi hq hpre _ ih => exact hK.2 _ hi _ hq ih _ hpre
  · intro hall
    exact hall (F.Derives J p) (F.cut_derives J hp) (fun _ hy => Derives.done hy)

theorem derives_class_iff (J : I → Prop) (x y : H) :
    F.Derives J (F.Same y) x ↔ ∀ K, F.Cut J K → K y → K x :=
  (F.derives_iff_cuts J (F.invariant_sameClass y) x).trans
    ⟨fun h K hK hKy => h K hK (fun _ hyz => (hK.1 hyz).mp hKy),
     fun h K hK hsub => h K hK (hsub y (F.same_refl y))⟩

theorem derives_iff_single (J : I → Prop) (hs : F.SingleTarget J)
    {p : H → Prop} (hp : PredInvariant F.Same p) (x : H) :
    F.Derives J p x ↔ ∃ y, p y ∧ F.Derives J (F.Same y) x := by
  constructor
  · intro h
    induction h with
    | done hx => exact ⟨_, hx, Derives.done (F.same_refl _)⟩
    | use hi hq hpre _ ih =>
      rcases hs _ hi _ hq _ hpre with ⟨y, hqy, hxy⟩
      rcases ih y hqy with ⟨z, hpz, hyz⟩
      refine ⟨z, hpz, F.derives_bind hxy fun u hyu => ?_⟩
      exact (F.invariant_derives J (F.invariant_sameClass z) hyu).mp hyz
  · rintro ⟨y, hpy, hxy⟩
    exact F.derives_bind hxy fun _ hyz => Derives.done ((hp hyz).mp hpy)

theorem singleTargetIffUnionClosed (J : I → Prop) : F.SingleTarget J ↔ F.UnionClosed J := by
  constructor
  · intro hs B hB
    refine ⟨fun x y hxy => ⟨fun ⟨K, hBK, hKx⟩ => ⟨K, hBK, ((hB K hBK).1 hxy).mp hKx⟩,
              fun ⟨K, hBK, hKy⟩ => ⟨K, hBK, ((hB K hBK).1 hxy).mpr hKy⟩⟩, ?_⟩
    intro i hi q hq hsub x hx
    rcases hs i hi q hq x hx with ⟨y, hqy, hder⟩
    rcases hsub y hqy with ⟨K, hBK, hKy⟩
    exact ⟨K, hBK, (F.derives_class_iff J x y).mp hder K (hB K hBK) hKy⟩
  · intro huc i hi q hq x hx
    let B : (H → Prop) → Prop := fun K => ∃ y, q y ∧ K = F.Derives J (F.Same y)
    have hB : ∀ K, B K → F.Cut J K := by
      rintro K ⟨y, _, rfl⟩
      exact F.cut_derives J (F.invariant_sameClass y)
    have hmem : ∃ K, B K ∧ K x :=
      (huc B hB).2 i hi q hq
        (fun y hqy => ⟨F.Derives J (F.Same y), ⟨y, hqy, rfl⟩, Derives.done (F.same_refl y)⟩) x hx
    rcases hmem with ⟨_, ⟨y, hqy, rfl⟩, hder⟩
    exact ⟨y, hqy, hder⟩

end Inquiry

/-- Effective-class reachability along a step relation `step` modulo equivalence `E`. -/
inductive ClassReach {H : Type u} (E : H → H → Prop) (step : H → H → Prop) : H → H → Prop where
  | refl {x y : H} : E x y → ClassReach E step x y
  | tail {x y z : H} : ClassReach E step x y → step y z → ClassReach E step x z

theorem classReach_trans {H : Type u} {E step : H → H → Prop}
    (hResp : ∀ ⦃x x' y y'⦄, E x x' → E y y' → (step x y ↔ step x' y'))
    (hTr : ∀ ⦃x y z⦄, E x y → E y z → E x z) (hRefl : ∀ x, E x x)
    {x y z : H} (hxy : ClassReach E step x y) (hyz : ClassReach E step y z) :
    ClassReach E step x z := by
  induction hyz with
  | refl hEq =>
    cases hxy with
    | refl h1 => exact ClassReach.refl (hTr h1 hEq)
    | tail h1 hstep => exact ClassReach.tail h1 ((hResp (hRefl _) hEq).mp hstep)
  | tail _ hstep ih => exact ClassReach.tail ih hstep

theorem classReach_resp {H : Type u} {E step : H → H → Prop}
    (hResp : ∀ ⦃x x' y y'⦄, E x x' → E y y' → (step x y ↔ step x' y'))
    (hRefl : ∀ x, E x x) (hSymm : ∀ ⦃x y⦄, E x y → E y x)
    (hTr : ∀ ⦃x y z⦄, E x y → E y z → E x z)
    {x x' y y' : H} (hx : E x x') (hy : E y y') (h : ClassReach E step x y) :
    ClassReach E step x' y' :=
  classReach_trans hResp hTr hRefl (ClassReach.refl (hSymm hx))
    (classReach_trans hResp hTr hRefl h (ClassReach.refl hy))

/-- Effective-class rooted causal DAG realizing `F.Derives J` from origin `o` (quotient-free). -/
structure RootedCausalDag {H : Type u} {C : Type v} {I : Type w}
    (F : Inquiry H C I) (J : I → Prop) (o : H) (step : H → H → Prop) : Prop where
  respects : ∀ ⦃x x' y y'⦄, F.Same x x' → F.Same y y' → (step x y ↔ step x' y')
  realizes : ∀ p, PredInvariant F.Same p → ∀ x, F.Derives J p x ↔ ∃ y, ClassReach F.Same step x y ∧ p y
  rooted : ∀ x, ClassReach F.Same step o x
  acyclic : ∀ ⦃x y⦄, step x y → ¬ ClassReach F.Same step y x

/-- Effective-class rooted causal partial order realizing `F.Derives J` from origin `o`. -/
structure RootedCausalOrder {H : Type u} {C : Type v} {I : Type w}
    (F : Inquiry H C I) (J : I → Prop) (o : H) (le : H → H → Prop) : Prop where
  respects : ∀ ⦃x x' y y'⦄, F.Same x x' → F.Same y y' → (le x y ↔ le x' y')
  refl : ∀ x, le x x
  trans : ∀ ⦃x y z⦄, le x y → le y z → le x z
  antisymm : ∀ ⦃x y⦄, le x y → le y x → F.Same x y
  rooted : ∀ x, le o x
  realizes : ∀ p, PredInvariant F.Same p → ∀ x, F.Derives J p x ↔ ∃ y, le x y ∧ p y

/-- Unconditional constructive cut criterion for a rooted causal partial order on effective classes. -/
theorem exactCausalOrderIffUnionClosedCuts {H : Type u} {C : Type v} {I : Type w}
    (F : Inquiry H C I) (J : I → Prop) (o : H) :
    (∃ le : H → H → Prop, RootedCausalOrder F J o le) ↔
      F.UnionClosed J ∧
      (∀ K, F.Cut J K → (∃ x, K x) → K o) ∧
      (∀ x y, (∀ K, F.Cut J K → (K x ↔ K y)) → F.Same x y) := by
  constructor
  · rintro ⟨le, hO⟩
    have hST : F.SingleTarget J := by
      intro i hi q hq x hx
      have hder : F.Derives J q x := Inquiry.Derives.use hi hq hx (fun _ hy => Inquiry.Derives.done hy)
      rcases (hO.realizes q hq x).mp hder with ⟨y, hxy, hqy⟩
      exact ⟨y, hqy, (hO.realizes (F.Same y) (F.invariant_sameClass y) x).mpr ⟨y, hxy, F.same_refl y⟩⟩
    refine ⟨(F.singleTargetIffUnionClosed J).mp hST, ?_, ?_⟩
    · intro K hK ⟨x, hKx⟩
      have hder : F.Derives J K o := (hO.realizes K hK.1 o).mpr ⟨x, hO.rooted x, hKx⟩
      exact (F.derives_iff_cuts J hK.1 o).mp hder K hK (fun _ h => h)
    · intro x y hcut
      have hxy : F.Derives J (F.Same y) x := (F.derives_class_iff J x y).mpr fun K hK hKy => (hcut K hK).mpr hKy
      have hyx : F.Derives J (F.Same x) y := (F.derives_class_iff J y x).mpr fun K hK hKx => (hcut K hK).mp hKx
      rcases (hO.realizes (F.Same y) (F.invariant_sameClass y) x).mp hxy with ⟨y', hxy', hyy'⟩
      rcases (hO.realizes (F.Same x) (F.invariant_sameClass x) y).mp hyx with ⟨x', hyx', hxx'⟩
      exact hO.antisymm ((hO.respects (F.same_refl x) (F.same_symm hyy')).mp hxy')
                        ((hO.respects (F.same_refl y) (F.same_symm hxx')).mp hyx')
  · rintro ⟨huc, hroot, hsep⟩
    have hST : F.SingleTarget J := (F.singleTargetIffUnionClosed J).mpr huc
    refine ⟨fun x y => F.Derives J (F.Same y) x, ?_⟩
    exact
      { respects := fun x x' y y' hx hy =>
          ⟨fun h => (F.derives_class_iff J x' y').mpr fun K hK hKy' =>
              (hK.1 hx).mp ((F.derives_class_iff J x y).mp h K hK ((hK.1 hy).mpr hKy')),
           fun h => (F.derives_class_iff J x y).mpr fun K hK hKy =>
              (hK.1 hx).mpr ((F.derives_class_iff J x' y').mp h K hK ((hK.1 hy).mp hKy))⟩
        refl := fun x => Inquiry.Derives.done (F.same_refl x)
        trans := fun _ _ _ hxy hyz => (F.derives_class_iff J _ _).mpr fun K hK hKz =>
          (F.derives_class_iff J _ _).mp hxy K hK ((F.derives_class_iff J _ _).mp hyz K hK hKz)
        antisymm := fun x y hxy hyx => hsep x y fun K hK =>
          ⟨(F.derives_class_iff J y x).mp hyx K hK, (F.derives_class_iff J x y).mp hxy K hK⟩
        rooted := fun x => (F.derives_class_iff J o x).mpr fun K hK hKx => hroot K hK ⟨x, hKx⟩
        realizes := fun p hp x =>
          (F.derives_iff_single J hST hp x).trans
            ⟨fun ⟨y, hpy, hxy⟩ => ⟨y, hxy, hpy⟩, fun ⟨y, hxy, hpy⟩ => ⟨y, hpy, hxy⟩⟩ }

/-- **Cut-Induced Rooted Causal DAG (`exactCausalDagIffUnionClosedCuts`):**
with decidable effective-class equality `F.Same`, an effective-class rooted acyclic causal DAG
realizing `F.Derives J` from `o` exists if and only if backward-closed `J`-cuts are union-closed
(including the empty union), root-inhabited at `o`, and separating. -/
theorem exactCausalDagIffUnionClosedCuts {H : Type u} {C : Type v} {I : Type w}
    (F : Inquiry H C I) (J : I → Prop) (o : H) [decSame : ∀ x y : H, Decidable (F.Same x y)] :
    (∃ step : H → H → Prop, RootedCausalDag F J o step) ↔
      F.UnionClosed J ∧
      (∀ K, F.Cut J K → (∃ x, K x) → K o) ∧
      (∀ x y, (∀ K, F.Cut J K → (K x ↔ K y)) → F.Same x y) :=
  Iff.trans
    ⟨fun ⟨step, hD⟩ =>
      ⟨ClassReach F.Same step,
        { respects := fun x x' y y' hx hy =>
            ⟨classReach_resp hD.respects F.same_refl (fun _ _ h => F.same_symm h) (fun _ _ _ h1 h2 => F.same_trans h1 h2) hx hy,
             classReach_resp hD.respects F.same_refl (fun _ _ h => F.same_symm h) (fun _ _ _ h1 h2 => F.same_trans h1 h2) (F.same_symm hx) (F.same_symm hy)⟩
          refl := fun x => ClassReach.refl (F.same_refl x)
          trans := fun _ _ _ h1 h2 => classReach_trans hD.respects (fun _ _ _ a b => F.same_trans a b) F.same_refl h1 h2
          antisymm := fun x y hxy hyx => by
            cases hxy with
            | refl h => exact h
            | tail hxz hzy =>
              exact False.elim (hD.acyclic hzy
                (classReach_trans hD.respects (fun _ _ _ a b => F.same_trans a b) F.same_refl hyx hxz))
          rooted := hD.rooted
          realizes := hD.realizes }⟩,
     fun ⟨le, hO⟩ => by
      let step : H → H → Prop := fun x y => le x y ∧ ¬ F.Same x y
      have hResp : ∀ ⦃x x' y y'⦄, F.Same x x' → F.Same y y' → (step x y ↔ step x' y') :=
        fun x x' y y' hx hy =>
          ⟨fun ⟨hle, hne⟩ => ⟨(hO.respects hx hy).mp hle,
              fun hs => hne (F.same_trans hx (F.same_trans hs (F.same_symm hy)))⟩,
           fun ⟨hle, hne⟩ => ⟨(hO.respects hx hy).mpr hle,
              fun hs => hne (F.same_trans (F.same_symm hx) (F.same_trans hs hy))⟩⟩
      have hReachIff : ∀ x y, ClassReach F.Same step x y ↔ le x y := by
        intro x y
        constructor
        · intro hr
          induction hr with
          | refl hs => exact (hO.respects (F.same_refl _) hs).mp (hO.refl _)
          | tail _ hst ih => exact hO.trans ih hst.1
        · intro hle
          cases decSame x y with
          | isTrue hs => exact ClassReach.refl hs
          | isFalse hne => exact ClassReach.tail (ClassReach.refl (F.same_refl x)) ⟨hle, hne⟩
      refine ⟨step, ?_⟩
      exact
        { respects := hResp
          realizes := fun p hp x =>
            (hO.realizes p hp x).trans
              ⟨fun ⟨y, hle, hpy⟩ => ⟨y, (hReachIff x y).mpr hle, hpy⟩,
               fun ⟨y, hr, hpy⟩ => ⟨y, (hReachIff x y).mp hr, hpy⟩⟩
          rooted := fun x => (hReachIff o x).mpr (hO.rooted x)
          acyclic := fun x y ⟨hxy, hne⟩ hyx => hne (hO.antisymm hxy ((hReachIff y x).mp hyx)) }⟩
    (exactCausalOrderIffUnionClosedCuts F J o)

/-! ## 4. Unique Minimal Cover Graph and Concurrent Event Structures -/

/-- A rooted partial order on effective states `H`. -/
structure RootedOrder (H : Type u) where
  root : H
  le : H → H → Prop
  refl : ∀ x, le x x
  trans : ∀ ⦃x y z⦄, le x y → le y z → le x z
  antisymm : ∀ ⦃x y⦄, le x y → le y x → x = y
  least : ∀ x, le root x

/-- Reflexive-transitive reachability along a binary step relation `r`. -/
inductive StepReach {H : Type u} (r : H → H → Prop) : H → H → Prop where
  | refl (x : H) : StepReach r x x
  | tail {x y z : H} : StepReach r x y → r y z → StepReach r x z

theorem stepReach_of_step {H : Type u} {r : H → H → Prop} {x y : H} (h : r x y) :
    StepReach r x y :=
  StepReach.tail (StepReach.refl x) h

theorem stepReach_trans {H : Type u} {r : H → H → Prop} {x y z : H}
    (hxy : StepReach r x y) (hyz : StepReach r y z) : StepReach r x z := by
  induction hyz with
  | refl => exact hxy
  | tail _ hstep ih => exact StepReach.tail ih hstep

theorem stepReach_mono {H : Type u} {r₁ r₂ : H → H → Prop}
    (hsub : ∀ u v, r₁ u v → r₂ u v) {x y : H} (h : StepReach r₁ x y) : StepReach r₂ x y := by
  induction h with
  | refl => exact StepReach.refl _
  | tail _ hstep ih => exact StepReach.tail ih (hsub _ _ hstep)

namespace RootedOrder

variable {H : Type u} (L : RootedOrder H)

/-- Immediate covering edge `x ≺ y`: `x < y` with no strict intermediate element. -/
def Cover (x y : H) : Prop :=
  L.le x y ∧ x ≠ y ∧ ∀ z, L.le x z → L.le z y → z = x ∨ z = y

/-- Positive witness that `x ≤ y` has a strict intermediate element `x < z < y`. -/
def HasMid (x y : H) : Prop :=
  ∃ z, L.le x z ∧ L.le z y ∧ z ≠ x ∧ z ≠ y

/-- `r` generates `L` iff finite reachability under `r` coincides with `L.le`. -/
def Generates (r : H → H → Prop) : Prop :=
  ∀ x y, StepReach r x y ↔ L.le x y

/-- `L` is discrete iff its covering edges generate `L.le`. -/
def Discrete : Prop := L.Generates L.Cover

/-- `r` is an inclusion-minimal generating causal graph of `L`. -/
def MinimalGenerator (r : H → H → Prop) : Prop :=
  L.Generates r ∧ ∀ r', L.Generates r' → (∀ x y, r' x y → r x y) → ∀ x y, r x y → r' x y

/-- Erase edge `(a, b)` from relation `r`. -/
def erase (r : H → H → Prop) (a b : H) (u v : H) : Prop :=
  r u v ∧ ¬ (u = a ∧ v = b)

/-- Every state `y` has a finite list covering its downward past `{x | L.le x y}`. -/
def FinitePast : Prop :=
  ∀ y : H, ∃ xs : List H, ∀ x, L.le x y → x ∈ xs

theorem generates_congr {r₁ r₂ : H → H → Prop} (heq : ∀ x y, r₁ x y ↔ r₂ x y) :
    L.Generates r₁ ↔ L.Generates r₂ :=
  ⟨fun h x y => ⟨fun hr => (h x y).mp (stepReach_mono (fun _ _ huv => (heq _ _).mpr huv) hr),
                  fun hle => stepReach_mono (fun _ _ huv => (heq _ _).mp huv) ((h x y).mpr hle)⟩,
   fun h x y => ⟨fun hr => (h x y).mp (stepReach_mono (fun _ _ huv => (heq _ _).mp huv) hr),
                  fun hle => stepReach_mono (fun _ _ huv => (heq _ _).mpr huv) ((h x y).mpr hle)⟩⟩

theorem step_le_of_generates {r : H → H → Prop} (hr : L.Generates r) {x y : H} (h : r x y) :
    L.le x y :=
  (hr x y).mp (stepReach_of_step h)

/-- Every generating relation of `L` must contain every covering edge `L.Cover`. -/
theorem coverSubsetOfGenerates {r : H → H → Prop} (hr : L.Generates r) {x y : H}
    (hc : L.Cover x y) : r x y := by
  have hreach : StepReach r x y := (hr x y).mpr hc.1
  induction hreach with
  | refl => exact False.elim (hc.2.1 rfl)
  | @tail u z hxu huz ih =>
    have hxz : L.le x u := (hr x u).mp hxu
    have hzy : L.le u z := L.step_le_of_generates hr huz
    rcases hc.2.2 u hxz hzy with rfl | rfl
    · exact huz
    · exact ih hc

private theorem reach_erase_of_le_right {r : H → H → Prop} (hr : L.Generates r)
    {a b z : H} (hzb : L.le z b) (hzbNe : z ≠ b) {u v : H} (huv : StepReach r u v) :
    L.le v z → StepReach (erase r a b) u v := by
  induction huv with
  | refl => intro _; exact StepReach.refl _
  | tail _ hstep ih =>
    intro hvz
    refine StepReach.tail (ih (L.trans (L.step_le_of_generates hr hstep) hvz)) ⟨hstep, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hzbNe (L.antisymm hzb hvz)

private theorem reach_erase_of_le_left {r : H → H → Prop} (hr : L.Generates r)
    {a b z : H} (haz : L.le a z) (hzaNe : z ≠ a) {u v : H} (hzu : L.le z u) (huv : StepReach r u v) :
    StepReach (erase r a b) u v := by
  induction huv with
  | refl => exact StepReach.refl _
  | tail huw hstep ih =>
    have hzw : L.le z _ := L.trans hzu ((hr _ _).mp huw)
    refine StepReach.tail ih ⟨hstep, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hzaNe (L.antisymm hzw haz)

theorem generatesEraseOfEq [DecidableEq H] {r : H → H → Prop} (hr : L.Generates r) (a : H) :
    L.Generates (erase r a a) := by
  intro x y
  refine ⟨fun h => (hr x y).mp (stepReach_mono (fun _ _ h' => h'.1) h), fun hxy => ?_⟩
  have hreach := (hr x y).mpr hxy
  clear hxy
  induction hreach with
  | refl => exact StepReach.refl _
  | @tail u v _ hstep ih =>
    cases decEq u a with
    | isTrue hu =>
      cases decEq v a with
      | isTrue hv => cases hu; cases hv; exact ih
      | isFalse hv => exact StepReach.tail ih ⟨hstep, fun ⟨_, h2⟩ => hv h2⟩
    | isFalse hu => exact StepReach.tail ih ⟨hstep, fun ⟨h1, _⟩ => hu h1⟩

theorem generatesEraseOfHasMid [DecidableEq H] {r : H → H → Prop} (hr : L.Generates r)
    {a b : H} (hmid : L.HasMid a b) : L.Generates (erase r a b) := by
  rcases hmid with ⟨z, haz, hzb, hzaNe, hzbNe⟩
  have hdetour : StepReach (erase r a b) a b :=
    stepReach_trans (L.reach_erase_of_le_right hr hzb hzbNe ((hr a z).mpr haz) (L.refl z))
                    (L.reach_erase_of_le_left hr haz hzaNe (L.refl z) ((hr z b).mpr hzb))
  intro x y
  refine ⟨fun h => (hr x y).mp (stepReach_mono (fun _ _ h' => h'.1) h), fun hxy => ?_⟩
  have hreach := (hr x y).mpr hxy
  clear hxy
  induction hreach with
  | refl => exact StepReach.refl _
  | @tail u v _ hstep ih =>
    cases decEq u a with
    | isTrue hu =>
      cases decEq v b with
      | isTrue hv => cases hu; cases hv; exact stepReach_trans ih hdetour
      | isFalse hv => exact StepReach.tail ih ⟨hstep, fun ⟨_, h2⟩ => hv h2⟩
    | isFalse hu => exact StepReach.tail ih ⟨hstep, fun ⟨h1, _⟩ => hu h1⟩

/-- Inclusion-minimal generating relations coincide uniquely with `L.Cover` under discreteness. -/
theorem minimalGeneratorIffCover [DecidableEq H]
    (hSplit : ∀ x y, L.le x y → x = y ∨ L.Cover x y ∨ L.HasMid x y) (r : H → H → Prop) :
    L.MinimalGenerator r ↔ L.Discrete ∧ ∀ x y, r x y ↔ L.Cover x y := by
  constructor
  · rintro ⟨hr, hmin⟩
    have heq : ∀ x y, r x y ↔ L.Cover x y := by
      intro x y
      refine ⟨fun hxy => ?_, L.coverSubsetOfGenerates hr⟩
      rcases hSplit x y (L.step_le_of_generates hr hxy) with rfl | hc | hmid
      · exact False.elim ((hmin (erase r x x) (L.generatesEraseOfEq hr x) (fun _ _ h => h.1) x x hxy).2 ⟨rfl, rfl⟩)
      · exact hc
      · exact False.elim ((hmin (erase r x y) (L.generatesEraseOfHasMid hr hmid) (fun _ _ h => h.1) x y hxy).2 ⟨rfl, rfl⟩)
    exact ⟨(L.generates_congr heq).mp hr, heq⟩
  · rintro ⟨hdisc, heq⟩
    exact ⟨(L.generates_congr heq).mpr hdisc, fun r' hr' _ x y hxy => L.coverSubsetOfGenerates hr' ((heq x y).mp hxy)⟩

/-- **Unique Minimal Causal Graph iff Discrete Covers (`uniqueMinimalCausalGraphIffDiscreteCovers`):**
an inclusion-minimal generating causal graph exists if and only if `L` is discrete (every
comparable pair connected by a finite cover chain), in which case `L.Cover` is the unique
minimal (and least) causal graph. -/
theorem uniqueMinimalCausalGraphIffDiscreteCovers [DecidableEq H]
    (hSplit : ∀ x y, L.le x y → x = y ∨ L.Cover x y ∨ L.HasMid x y) :
    (∃ r : H → H → Prop, L.MinimalGenerator r) ↔ L.Discrete :=
  ⟨fun ⟨r, hr⟩ => ((L.minimalGeneratorIffCover hSplit r).mp hr).1,
   fun hdisc => ⟨L.Cover, (L.minimalGeneratorIffCover hSplit L.Cover).mpr ⟨hdisc, fun _ _ => Iff.rfl⟩⟩⟩

/-! ### Constructive Finite-Past Discreteness and Concurrent Event Structures -/

private def toBool (p : Prop) [d : Decidable p] : Bool :=
  match d with | isTrue _ => true | isFalse _ => false

private theorem toBool_true {p : Prop} [d : Decidable p] (h : p) : toBool p = true := by
  dsimp only [toBool]; cases d with | isTrue _ => rfl | isFalse hn => exact False.elim (hn h)

private theorem of_toBool_true {p : Prop} [d : Decidable p] (h : toBool p = true) : p := by
  dsimp only [toBool] at h; cases d with | isTrue hp => exact hp | isFalse _ => exact Bool.noConfusion h

private def memBool {α : Type u} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | b :: bs => match decEq a b with | isTrue _ => true | isFalse _ => memBool a bs

private theorem memBool_true_iff {α : Type u} [DecidableEq α] (a : α) :
    ∀ xs : List α, memBool a xs = true ↔ a ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | b :: bs => by
    dsimp only [memBool]
    cases decEq a b with
    | isTrue h => exact ⟨fun _ => h ▸ List.Mem.head bs, fun _ => rfl⟩
    | isFalse hne => exact ⟨fun hm => List.Mem.tail b ((memBool_true_iff a bs).mp hm),
        fun hm => by cases hm with | head => exact False.elim (hne rfl) | tail _ ht => exact (memBool_true_iff a bs).mpr ht⟩

private def keep {α : Type u} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => match p a with | true => a :: keep p as | false => keep p as

private theorem mem_keep {α : Type u} (p : α → Bool) {a : α} :
    ∀ {xs : List α}, a ∈ keep p xs ↔ a ∈ xs ∧ p a = true
  | [] => ⟨fun h => (nomatch h), fun ⟨h, _⟩ => (nomatch h)⟩
  | b :: bs => by
    dsimp only [keep]
    cases hpb : p b with
    | false =>
      refine (mem_keep p).trans ⟨fun ⟨hm, hpa⟩ => ⟨List.Mem.tail b hm, hpa⟩, ?_⟩
      rintro ⟨hm, hpa⟩
      cases hm with
      | head => exact False.elim (Bool.noConfusion (hpa.symm.trans hpb))
      | tail _ ht => exact ⟨ht, hpa⟩
    | true =>
      refine ⟨fun h => ?_, fun ⟨hm, hpa⟩ => ?_⟩
      · cases h with
        | head => exact ⟨List.Mem.head bs, hpb⟩
        | tail _ ht => have ⟨h1, h2⟩ := (mem_keep p).mp ht; exact ⟨List.Mem.tail b h1, h2⟩
      · cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail b ((mem_keep p).mpr ⟨ht, hpa⟩)

private def allBool {α : Type u} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: as => match p a with | true => allBool p as | false => false

private theorem allBool_true_iff {α : Type u} (p : α → Bool) :
    ∀ {xs : List α}, allBool p xs = true ↔ ∀ a, a ∈ xs → p a = true
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | b :: bs => by
    dsimp only [allBool]
    cases hpb : p b with
    | false =>
      exact ⟨fun h => Bool.noConfusion h, fun hall => Bool.noConfusion ((hall b (List.Mem.head bs)).symm.trans hpb)⟩
    | true =>
      refine (allBool_true_iff p).trans ⟨?_, fun hall a ha => hall a (List.Mem.tail b ha)⟩
      intro h a ha
      cases ha with
      | head => exact hpb
      | tail _ ht => exact h a ht

private def dedup {α : Type u} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
    let rest := dedup as
    match memBool a rest with | true => rest | false => a :: rest

private theorem mem_dedup {α : Type u} [DecidableEq α] {a : α} :
    ∀ {xs : List α}, a ∈ dedup xs ↔ a ∈ xs
  | [] => Iff.rfl
  | b :: bs => by
    dsimp only [dedup]
    cases hb : memBool b (dedup bs) with
    | true =>
      have hbm : b ∈ dedup bs := (memBool_true_iff b (dedup bs)).mp hb
      refine ⟨fun h => List.Mem.tail b (mem_dedup.mp h), fun h => ?_⟩
      cases h with
      | head => exact hbm
      | tail _ h' => exact mem_dedup.mpr h'
    | false =>
      refine ⟨fun h => by cases h with | head => exact .head _ | tail _ h' => exact .tail _ (mem_dedup.mp h'),
              fun h => by cases h with | head => exact .head _ | tail _ h' => exact .tail _ (mem_dedup.mpr h')⟩

private inductive Nodup {α : Type u} : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {as : List α} : a ∉ as → Nodup as → Nodup (a :: as)

private theorem nodup_dedup {α : Type u} [DecidableEq α] : ∀ xs : List α, Nodup (dedup xs)
  | [] => Nodup.nil
  | a :: as => by
    dsimp only [dedup]
    cases ha : memBool a (dedup as) with
    | true => exact nodup_dedup as
    | false =>
      exact Nodup.cons (fun hm => Bool.noConfusion (((memBool_true_iff a (dedup as)).mpr hm).symm.trans ha))
        (nodup_dedup as)

private theorem nodup_keep {α : Type u} (p : α → Bool) : ∀ {xs : List α}, Nodup xs → Nodup (keep p xs)
  | [], Nodup.nil => Nodup.nil
  | a :: as, Nodup.cons ha hnd => by
    dsimp only [keep]
    cases p a
    · exact nodup_keep p hnd
    · exact Nodup.cons (fun h => ha ((mem_keep p).mp h).1) (nodup_keep p hnd)

private def eraseOne {α : Type u} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | c :: cs => match decEq c a with | isTrue _ => cs | isFalse _ => c :: eraseOne a cs

private theorem eraseOne_len {α : Type u} [DecidableEq α] (a : α) :
    ∀ (zs : List α), a ∈ zs → (eraseOne a zs).length + 1 = zs.length
  | [], h => nomatch h
  | c :: cs, h => by
    dsimp only [eraseOne]
    cases decEq c a with
    | isTrue _ => rfl
    | isFalse hca =>
      cases h with
      | head => exact False.elim (hca rfl)
      | tail _ hcs => exact congrArg Nat.succ (eraseOne_len a cs hcs)

private theorem mem_eraseOne {α : Type u} [DecidableEq α] {a c : α} :
    ∀ {zs : List α}, c ∈ zs → c ≠ a → c ∈ eraseOne a zs
  | [], h, _ => nomatch h
  | d :: ds, hc, hca => by
    dsimp only [eraseOne]
    cases decEq d a with
    | isTrue hda =>
      cases hc with
      | head => exact False.elim (hca hda)
      | tail _ hds => exact hds
    | isFalse _ =>
      cases hc with
      | head => exact List.Mem.head _
      | tail _ hds => exact List.Mem.tail d (mem_eraseOne hds hca)

private theorem nodup_length_lt {α : Type u} [DecidableEq α] :
    ∀ {xs ys : List α}, Nodup xs → (∀ a, a ∈ xs → a ∈ ys) →
      (∃ b, b ∈ ys ∧ b ∉ xs) → xs.length < ys.length := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ ⟨b, hby, _⟩
    cases ys with
    | nil => nomatch hby
    | cons _ _ => exact Nat.zero_lt_succ _
  | cons a as ih =>
    intro ys hnd hsub ⟨b, hby, hbn⟩
    cases hnd with
    | cons ha hnd' =>
      have hay : a ∈ ys := hsub a (List.Mem.head as)
      have hlen : (eraseOne a ys).length + 1 = ys.length := eraseOne_len a ys hay
      have hsub' : ∀ c, c ∈ as → c ∈ eraseOne a ys := fun c hc =>
        mem_eraseOne (hsub c (List.Mem.tail a hc)) (fun hEq => ha (hEq ▸ hc))
      have hbNe : b ≠ a := fun hEq => hbn (hEq ▸ List.Mem.head as)
      have hlt := ih hnd' hsub' ⟨b, mem_eraseOne hby hbNe, fun h => hbn (List.Mem.tail a h)⟩
      exact Nat.lt_of_lt_of_eq (Nat.succ_lt_succ hlt) hlen

/-- Constructive search for a maximal element in a nonempty list for a decidable partial order. -/
private theorem existsMaxInList [DecidableEq H] [decLe : ∀ x y : H, Decidable (L.le x y)] :
    ∀ (xs : List H), (∃ a, a ∈ xs) → ∃ m, m ∈ xs ∧ ∀ z, z ∈ xs → L.le m z → z = m
  | [], ⟨_, h⟩ => nomatch h
  | [a], _ => ⟨a, List.Mem.head [], fun z hz _ => by cases hz with | head => rfl | tail _ h => nomatch h⟩
  | a :: b :: bs, _ => by
    rcases existsMaxInList (b :: bs) ⟨b, List.Mem.head bs⟩ with ⟨m, hm, hmax⟩
    cases decLe m a with
    | isTrue hma =>
      cases decEq m a with
      | isTrue hEq =>
        refine ⟨a, List.Mem.head _, fun z hz haz => ?_⟩
        cases hz with
        | head => rfl
        | tail _ hzt => exact (hmax z hzt (hEq ▸ haz)).trans hEq
      | isFalse _ =>
        refine ⟨a, List.Mem.head _, fun z hz haz => ?_⟩
        cases hz with
        | head => rfl
        | tail _ hzt =>
          have hzm : z = m := hmax z hzt (L.trans hma haz)
          exact hzm.trans (L.antisymm hma (hzm ▸ haz))
    | isFalse hnma =>
      refine ⟨m, List.Mem.tail a hm, fun z hz hmz => ?_⟩
      cases hz with
      | head => exact False.elim (hnma hmz)
      | tail _ hzt => exact hmax z hzt hmz

/-- Constructive cover/midpoint trichotomy from decidable `FinitePast`. -/
theorem finitePastSplit [DecidableEq H] [decLe : ∀ x y : H, Decidable (L.le x y)]
    (hfp : L.FinitePast) : ∀ x y, L.le x y → x = y ∨ L.Cover x y ∨ L.HasMid x y := by
  intro x y hxy
  cases decEq x y with
  | isTrue h => exact Or.inl h
  | isFalse hne =>
    rcases hfp y with ⟨xs, hxs⟩
    let isMid : H → Bool := fun z => toBool (L.le x z ∧ L.le z y ∧ z ≠ x ∧ z ≠ y)
    match hfilt : keep isMid xs with
    | z :: _ =>
      have hmem : z ∈ keep isMid xs := hfilt ▸ List.Mem.head _
      have hm : L.le x z ∧ L.le z y ∧ z ≠ x ∧ z ≠ y := of_toBool_true ((mem_keep isMid).mp hmem).2
      exact Or.inr (Or.inr ⟨z, hm⟩)
    | [] =>
      refine Or.inr (Or.inl ⟨hxy, hne, fun z hxz hzy => ?_⟩)
      cases decEq z x with
      | isTrue h => exact Or.inl h
      | isFalse hzx =>
        cases decEq z y with
        | isTrue h => exact Or.inr h
        | isFalse hzy' =>
          have hmem : z ∈ keep isMid xs :=
            (mem_keep isMid).mpr ⟨hxs z hzy, toBool_true ⟨hxz, hzy, hzx, hzy'⟩⟩
          rw [hfilt] at hmem
          nomatch hmem

/-- Constructive finite-past discreteness (`FinitePast` + decidable `le` implies `L.Discrete`). -/
theorem finitePastDiscrete [DecidableEq H] [decLe : ∀ x y : H, Decidable (L.le x y)]
    (hfp : L.FinitePast) : L.Discrete := by
  intro x y
  refine ⟨fun hr => by induction hr with | refl => exact L.refl _ | tail _ hc ih => exact L.trans ih hc.1, ?_⟩
  intro hxy
  rcases hfp y with ⟨ys, hys⟩
  let pastList := fun u : H => keep (fun z => toBool (L.le x z ∧ L.le z u ∧ z ≠ u)) (dedup ys)
  suffices aux : ∀ (n : Nat) (u : H), L.le x u → L.le u y → (pastList u).length ≤ n →
      StepReach L.Cover x u by
    exact aux (pastList y).length y hxy (L.refl y) (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hxu huy hlen
    cases decEq x u with
    | isTrue hEq => exact hEq ▸ StepReach.refl x
    | isFalse hne =>
      have hmem : x ∈ pastList u := (mem_keep _).mpr
        ⟨mem_dedup.mpr (hys x (L.trans hxu huy)), toBool_true ⟨L.refl x, hxu, hne⟩⟩
      cases hp : pastList u with
      | nil => rw [hp] at hmem; nomatch hmem
      | cons _ _ => rw [hp] at hlen; exact False.elim (Nat.not_succ_le_zero _ hlen)
  | succ k ih =>
    intro u hxu huy hlen
    cases decEq x u with
    | isTrue hEq => exact hEq ▸ StepReach.refl x
    | isFalse hne =>
      have hxMem : x ∈ pastList u := (mem_keep _).mpr
        ⟨mem_dedup.mpr (hys x (L.trans hxu huy)), toBool_true ⟨L.refl x, hxu, hne⟩⟩
      rcases L.existsMaxInList (pastList u) ⟨x, hxMem⟩ with ⟨w, hwMem, hwMax⟩
      have hwP : L.le x w ∧ L.le w u ∧ w ≠ u := of_toBool_true ((mem_keep _).mp hwMem).2
      have hcov : L.Cover w u := by
        refine ⟨hwP.2.1, hwP.2.2, fun z hwz hzu => ?_⟩
        cases decEq z u with
        | isTrue h => exact Or.inr h
        | isFalse hzuNe =>
          have hzMem : z ∈ pastList u := (mem_keep _).mpr
            ⟨mem_dedup.mpr (hys z (L.trans hzu huy)), toBool_true ⟨L.trans hwP.1 hwz, hzu, hzuNe⟩⟩
          exact Or.inl (hwMax z hzMem hwz)
      have hlt : (pastList w).length < (pastList u).length := by
        refine nodup_length_lt (nodup_keep _ (nodup_dedup ys)) (fun z hz => ?_) ⟨w, hwMem, ?_⟩
        · have hz1 := (mem_keep _).mp hz
          have hzP : L.le x z ∧ L.le z w ∧ z ≠ w := of_toBool_true hz1.2
          have hzuNe : z ≠ u := fun hEq => hwP.2.2 (L.antisymm hwP.2.1 (hEq ▸ hzP.2.1))
          exact (mem_keep _).mpr ⟨hz1.1, toBool_true ⟨hzP.1, L.trans hzP.2.1 hwP.2.1, hzuNe⟩⟩
        · intro hwIn
          exact (of_toBool_true ((mem_keep _).mp hwIn).2).2.2 rfl
      have hreachW : StepReach L.Cover x w :=
        ih w hwP.1 (L.trans hwP.2.1 huy) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen))
      exact StepReach.tail hreachW hcov

/-- Least upper bound `z = x ∨ y` in `L`. -/
def Join (x y z : H) : Prop :=
  L.le x z ∧ L.le y z ∧ ∀ t, L.le x t → L.le y t → L.le z t

/-- Purely order-theoretic event-structure conditions: finite past, bounded joins, join decomposition. -/
structure Configurable : Prop where
  finite : L.FinitePast
  joins : ∀ ⦃x y : H⦄, (∃ t, L.le x t ∧ L.le y t) → ∃ z, L.Join x y z
  decomp : ∀ ⦃x y z w : H⦄, L.Join x y z → L.le w z → ∃ a b, L.le a x ∧ L.le b y ∧ L.Join a b w

/-- Intrinsic event: a non-root join-irreducible state. -/
def Irr (e : H) : Prop :=
  e ≠ L.root ∧ ∀ a b, L.Join a b e → a = e ∨ b = e

/-- Single-event addition `Y = X ∪ {e}` with `e ∉ X`. -/
def Adds {E : Type v} (X Y : E → Prop) : Prop :=
  ∃ e : E, ¬ X e ∧ ∀ f, Y f ↔ X f ∨ f = e

/-- Concurrent finite-configuration event presentation of `L` over event type `E`. -/
structure EventPresentation (E : Type u) where
  decEqE : DecidableEq E
  cause : E → E → Prop
  seen : H → E → Prop
  decSeen : ∀ x e, Decidable (seen x e)
  decCause : ∀ e f, Decidable (cause e f)
  empty : ∀ e, ¬ seen L.root e
  finite : ∀ x, ∃ es : List E, ∀ e, seen x e → e ∈ es
  order_iff : ∀ x y, L.le x y ↔ ∀ e, seen x e → seen y e
  visible : ∀ e, ∃ x, seen x e
  down : ∀ x e f, cause f e → seen x e → seen x f
  realize : ∀ x (U : E → Prop) [DecidablePred U],
    (∀ e, U e → seen x e) → (∀ e f, cause f e → U e → U f) → ∃ y, ∀ e, seen y e ↔ U e
  step_iff : ∀ x y, L.Cover x y ↔ Adds (seen x) (seen y)

private theorem irrIffUniquePre [DecidableEq H] [decLe : ∀ x y : H, Decidable (L.le x y)]
    (hc : L.Configurable) (e : H) :
    L.Irr e ↔ ∃ p, L.le p e ∧ p ≠ e ∧ ∀ a, L.le a e → a ≠ e → L.le a p := by
  constructor
  · rintro ⟨hne, hirr⟩
    rcases hc.finite e with ⟨xs, hxs⟩
    let strict := keep (fun a => toBool (L.le a e ∧ a ≠ e)) xs
    have hrootMem : L.root ∈ strict :=
      (mem_keep _).mpr ⟨hxs L.root (L.least e), toBool_true ⟨L.least e, fun h => hne h.symm⟩⟩
    rcases L.existsMaxInList strict ⟨L.root, hrootMem⟩ with ⟨p, hpMem, hpMax⟩
    have hpP : L.le p e ∧ p ≠ e := of_toBool_true ((mem_keep _).mp hpMem).2
    refine ⟨p, hpP.1, hpP.2, fun a hae hane => ?_⟩
    rcases hc.joins ⟨e, hae, hpP.1⟩ with ⟨z, hJ⟩
    have hze : L.le z e := hJ.2.2 e hae hpP.1
    cases decEq z e with
    | isTrue hEq =>
      rcases hirr a p (hEq ▸ hJ) with rfl | rfl
      · exact False.elim (hane rfl)
      · exact False.elim (hpP.2 rfl)
    | isFalse hzne =>
      have hzMem : z ∈ strict := (mem_keep _).mpr ⟨hxs z hze, toBool_true ⟨hze, hzne⟩⟩
      exact (hpMax z hzMem hJ.2.1) ▸ hJ.1
  · rintro ⟨p, hpe, hpne, htop⟩
    refine ⟨fun hEq => hpne (L.antisymm hpe (hEq ▸ L.least p)), fun a b hJ => ?_⟩
    cases decEq a e with
    | isTrue h => exact Or.inl h
    | isFalse hane =>
      cases decEq b e with
      | isTrue h => exact Or.inr h
      | isFalse hbne =>
        have hep : L.le e p := hJ.2.2 p (htop a hJ.1 hane) (htop b hJ.2.1 hbne)
        exact False.elim (hpne (L.antisymm hpe hep))

/-- Constructive decidability in `Prop` of `L.Irr e` under `Configurable L` and decidable `L.le`. -/
private theorem irrOrNot [DecidableEq H] [decLe : ∀ x y : H, Decidable (L.le x y)]
    (hc : L.Configurable) (e : H) : L.Irr e ∨ ¬ L.Irr e := by
  rcases hc.finite e with ⟨xs, hxs⟩
  let strict := keep (fun a => toBool (L.le a e ∧ a ≠ e)) xs
  let isTop : H → Bool := fun p => allBool (fun a => toBool (L.le a p)) strict
  match hfilt : keep isTop strict with
  | p :: _ =>
    have hpMem : p ∈ keep isTop strict := hfilt ▸ List.Mem.head _
    have hpStrict := ((mem_keep isTop).mp hpMem).1
    have hpP : L.le p e ∧ p ≠ e := of_toBool_true ((mem_keep _).mp hpStrict).2
    have hpAll : ∀ a, a ∈ strict → L.le a p := fun a ha =>
      of_toBool_true ((allBool_true_iff _).mp ((mem_keep isTop).mp hpMem).2 a ha)
    refine Or.inl ((L.irrIffUniquePre hc e).mpr ⟨p, hpP.1, hpP.2, fun a hae hane => ?_⟩)
    exact hpAll a ((mem_keep _).mpr ⟨hxs a hae, toBool_true ⟨hae, hane⟩⟩)
  | [] =>
    refine Or.inr fun hirr => ?_
    rcases (L.irrIffUniquePre hc e).mp hirr with ⟨p, hpe, hpne, htop⟩
    have hpStrict : p ∈ strict := (mem_keep _).mpr ⟨hxs p hpe, toBool_true ⟨hpe, hpne⟩⟩
    have hpTop : isTop p = true := (allBool_true_iff _).mpr fun a ha =>
      have haP : L.le a e ∧ a ≠ e := of_toBool_true ((mem_keep _).mp ha).2
      toBool_true (htop a haP.1 haP.2)
    have hmem : p ∈ keep isTop strict := (mem_keep isTop).mpr ⟨hpStrict, hpTop⟩
    rw [hfilt] at hmem
    nomatch hmem

private theorem irrJoinIff (hc : L.Configurable) {e a b z : H}
    (he : L.Irr e) (hJ : L.Join a b z) : L.le e z ↔ L.le e a ∨ L.le e b := by
  constructor
  · intro hez
    rcases hc.decomp hJ hez with ⟨u, v, hua, hvb, huv⟩
    rcases he.2 u v huv with rfl | rfl
    · exact Or.inl hua
    · exact Or.inr hvb
  · rintro (hea | heb)
    · exact L.trans hea hJ.1
    · exact L.trans heb hJ.2.1

private theorem leIffIrrBelow [DecidableEq H] [decLe : ∀ x y : H, Decidable (L.le x y)]
    (hc : L.Configurable) (x y : H) :
    L.le x y ↔ ∀ e : { u : H // L.Irr u }, L.le e.val x → L.le e.val y := by
  refine ⟨fun hxy e hex => L.trans hex hxy, fun hall => ?_⟩
  rcases hc.finite x with ⟨xs, hxs⟩
  let below := fun u : H => keep (fun z => toBool (L.le z u)) (dedup xs)
  suffices aux : ∀ (n : Nat) (u : H), L.le u x → (below u).length ≤ n →
      (∀ e : { w : H // L.Irr w }, L.le e.val u → L.le e.val y) → L.le u y by
    exact aux (below x).length x (L.refl x) (Nat.le_refl _) hall
  intro n
  induction n with
  | zero =>
    intro u hux hlen _
    have huMem : u ∈ below u := (mem_keep _).mpr ⟨mem_dedup.mpr (hxs u hux), toBool_true (L.refl u)⟩
    cases hb : below u with
    | nil => rw [hb] at huMem; nomatch huMem
    | cons _ _ => rw [hb] at hlen; exact False.elim (Nat.not_succ_le_zero _ hlen)
  | succ k ih =>
    intro u hux hlen huAll
    cases decEq u L.root with
    | isTrue hEq => exact hEq ▸ L.least y
    | isFalse huRoot =>
      rcases L.irrOrNot hc u with hIrr | hNotIrr
      · exact huAll ⟨u, hIrr⟩ (L.refl u)
      · let strict := keep (fun z => toBool (L.le z u ∧ z ≠ u)) (dedup xs)
        have hrootMem : L.root ∈ strict := (mem_keep _).mpr
          ⟨mem_dedup.mpr (hxs L.root (L.least x)), toBool_true ⟨L.least u, fun h => huRoot h.symm⟩⟩
        rcases L.existsMaxInList strict ⟨L.root, hrootMem⟩ with ⟨a, haMem, haMax⟩
        have haP : L.le a u ∧ a ≠ u := of_toBool_true ((mem_keep _).mp haMem).2
        let notBelowA := keep (fun b => toBool (¬ L.le b a)) strict
        match hnb : notBelowA with
        | [] =>
          exfalso
          apply hNotIrr
          refine (L.irrIffUniquePre hc u).mpr ⟨a, haP.1, haP.2, fun b hbu hbne => ?_⟩
          cases decLe b a with
          | isTrue hba => exact hba
          | isFalse hn =>
            have hbS : b ∈ strict := (mem_keep _).mpr
              ⟨mem_dedup.mpr (hxs b (L.trans hbu hux)), toBool_true ⟨hbu, hbne⟩⟩
            have hbN : b ∈ notBelowA := (mem_keep _).mpr ⟨hbS, toBool_true hn⟩
            rw [hnb] at hbN
            nomatch hbN
        | b :: _ =>
          have hbMem : b ∈ notBelowA := hnb ▸ List.Mem.head _
          have hbStrict := ((mem_keep _).mp hbMem).1
          have hbP : L.le b u ∧ b ≠ u := of_toBool_true ((mem_keep _).mp hbStrict).2
          have hbNotA : ¬ L.le b a := of_toBool_true ((mem_keep _).mp hbMem).2
          rcases hc.joins ⟨u, haP.1, hbP.1⟩ with ⟨z, hJ⟩
          have hzu : L.le z u := hJ.2.2 u haP.1 hbP.1
          have hEqZU : z = u := by
            cases decEq z u with
            | isTrue hEq => exact hEq
            | isFalse hzne =>
              have hzS : z ∈ strict := (mem_keep _).mpr
                ⟨mem_dedup.mpr (hxs z (L.trans hzu hux)), toBool_true ⟨hzu, hzne⟩⟩
              have hza : z = a := haMax z hzS hJ.1
              exact False.elim (hbNotA (hza ▸ hJ.2.1))
          have hJ' : L.Join a b u := hEqZU ▸ hJ
          have hlt : ∀ v, L.le v u → v ≠ u → (below v).length < (below u).length := fun v hvu hvne =>
            nodup_length_lt (nodup_keep _ (nodup_dedup xs))
              (fun w hw =>
                have hw1 := (mem_keep _).mp hw
                (mem_keep _).mpr ⟨hw1.1, toBool_true (L.trans (of_toBool_true hw1.2) hvu)⟩)
              ⟨u, (mem_keep _).mpr ⟨mem_dedup.mpr (hxs u hux), toBool_true (L.refl u)⟩,
               fun huIn => hvne (L.antisymm hvu (of_toBool_true ((mem_keep _).mp huIn).2))⟩
          have hay : L.le a y := ih a (L.trans haP.1 hux)
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hlt a haP.1 haP.2) hlen))
            (fun e hea => huAll e (L.trans hea haP.1))
          have hby : L.le b y := ih b (L.trans hbP.1 hux)
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hlt b hbP.1 hbP.2) hlen))
            (fun e heb => huAll e (L.trans heb hbP.1))
          exact hJ'.2.2 y hay hby

private def allSublists {α : Type u} : List α → List (List α)
  | [] => [[]]
  | a :: as =>
    let rest := allSublists as
    rest ++ rest.map (a :: ·)

private theorem mem_append_left {α : Type u} {a : α} {xs : List α} (ys : List α) (h : a ∈ xs) :
    a ∈ xs ++ ys := by
  induction xs with
  | nil => nomatch h
  | cons x xs ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail x (ih ht)

private theorem mem_append_right {α : Type u} {a : α} (xs : List α) {ys : List α} (h : a ∈ ys) :
    a ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact List.Mem.tail x ih

private theorem mem_map_of_mem {α : Type u} {β : Type v} (f : α → β) {a : α} {xs : List α}
    (h : a ∈ xs) : f a ∈ xs.map f := by
  induction xs with
  | nil => nomatch h
  | cons x xs ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail (f x) (ih ht)

private theorem keep_mem_allSublists {α : Type u} (p : α → Bool) :
    ∀ xs : List α, keep p xs ∈ allSublists xs
  | [] => List.Mem.head []
  | a :: as => by
    dsimp only [keep, allSublists]
    cases p a
    · exact mem_append_left _ (keep_mem_allSublists p as)
    · exact mem_append_right _ (mem_map_of_mem (a :: ·) (keep_mem_allSublists p as))

/-- **Concurrent Event Structure iff Finite Past + Bounded Joins + Join Decomposition
(`eventStructureIffFinitePastJoinDecomp`):**
on a decidable rooted partial order `L`, a concurrent finite-configuration event presentation
exists if and only if `L.Configurable` (finite pasts, joins of bounded pairs, and join
decomposition). -/
theorem eventStructureIffFinitePastJoinDecomp [DecidableEq H]
    [decLe : ∀ x y : H, Decidable (L.le x y)] :
    L.Configurable ↔ ∃ E : Type u, Nonempty (L.EventPresentation E) := by
  constructor
  · intro hc
    let E := { e : H // L.Irr e }
    have decEqE : DecidableEq E := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
      match decEq a b with
      | isTrue h => isTrue (by cases h; rfl)
      | isFalse h => isFalse (fun heq => h (congrArg Subtype.val heq))
    have hFin : ∀ x : H, ∃ es : List E, ∀ e : E, L.le e.val x → e ∈ es := by
      intro x
      rcases hc.finite x with ⟨xs, hxs⟩
      suffices aux : ∀ zs : List H, ∃ es : List E, ∀ e : E, e.val ∈ zs → e ∈ es by
        rcases aux xs with ⟨es, hes⟩
        exact ⟨es, fun e hex => hes e (hxs e.val hex)⟩
      intro zs
      induction zs with
      | nil => exact ⟨[], fun _ h => nomatch h⟩
      | cons a as ih =>
        rcases ih with ⟨es, hes⟩
        rcases L.irrOrNot hc a with ha | hna
        · refine ⟨⟨a, ha⟩ :: es, fun e he => ?_⟩
          cases he with
          | head =>
            cases e
            exact List.Mem.head es
          | tail _ ht => exact List.Mem.tail _ (hes e ht)
        · refine ⟨es, fun e he => ?_⟩
          cases he with
          | head => exact False.elim (hna e.property)
          | tail _ ht => exact hes e ht
    have hRealize : ∀ (x : H) (U : E → Prop) [DecidablePred U],
        (∀ e, U e → L.le e.val x) → (∀ e f, L.le f.val e.val → U e → U f) →
        ∃ y : H, ∀ e : E, L.le e.val y ↔ U e := by
      intro x U decU hsub hdown
      rcases hFin x with ⟨es, hes⟩
      let us := keep (fun e => toBool (U e)) es
      suffices fold : ∀ (zs : List E), (∀ e, e ∈ zs → U e) →
          ∃ y : H, L.le y x ∧ ∀ f : E, L.le f.val y ↔ ∃ e, e ∈ zs ∧ L.le f.val e.val by
        rcases fold us (fun e he => of_toBool_true ((mem_keep _).mp he).2) with ⟨y, _, hy⟩
        refine ⟨y, fun f => (hy f).trans ⟨fun ⟨e, he, hfe⟩ => hdown e f hfe (of_toBool_true ((mem_keep _).mp he).2),
          fun hUf => ⟨f, (mem_keep _).mpr ⟨hes f (hsub f hUf), toBool_true hUf⟩, L.refl f.val⟩⟩⟩
      intro zs
      induction zs with
      | nil =>
        intro _
        refine ⟨L.root, L.least x, fun f => ⟨fun hf => False.elim (f.property.1 (L.antisymm hf (L.least f.val))),
          fun ⟨_, h, _⟩ => nomatch h⟩⟩
      | cons e rest ih =>
        intro hzs
        rcases ih (fun f hf => hzs f (List.Mem.tail e hf)) with ⟨y₀, hy₀x, hy₀⟩
        have hex : L.le e.val x := hsub e (hzs e (List.Mem.head rest))
        rcases hc.joins ⟨x, hy₀x, hex⟩ with ⟨y, hJ⟩
        refine ⟨y, hJ.2.2 x hy₀x hex, fun f => (L.irrJoinIff hc f.property hJ).trans ?_⟩
        exact ⟨fun h => h.elim (fun h1 => let ⟨g, hg, hfg⟩ := (hy₀ f).mp h1; ⟨g, List.Mem.tail e hg, hfg⟩)
                               (fun h2 => ⟨e, List.Mem.head rest, h2⟩),
               fun ⟨g, hg, hfg⟩ => by cases hg with | head => exact Or.inr hfg | tail _ hgt => exact Or.inl ((hy₀ f).mpr ⟨g, hgt, hfg⟩)⟩
    have hStep : ∀ x y : H, L.Cover x y ↔ Adds (fun e : E => L.le e.val x) (fun e : E => L.le e.val y) := by
      intro x y
      constructor
      · intro hcov
        rcases hFin y with ⟨es, hes⟩
        let fresh := keep (fun e => toBool (L.le e.val y ∧ ¬ L.le e.val x)) es
        match hf : fresh with
        | [] =>
          have hyx : L.le y x := (L.leIffIrrBelow hc y x).mpr fun e hey =>
            match decLe e.val x with
            | isTrue h => h
            | isFalse hnx =>
              have hm : e ∈ fresh := (mem_keep _).mpr ⟨hes e hey, toBool_true ⟨hey, hnx⟩⟩
              by rw [hf] at hm; nomatch hm
          exact False.elim (hcov.2.1 (L.antisymm hcov.1 hyx))
        | e :: _ =>
          have heMem : e ∈ fresh := hf ▸ List.Mem.head _
          have heP : L.le e.val y ∧ ¬ L.le e.val x := of_toBool_true ((mem_keep _).mp heMem).2
          have hJoin : ∀ g : E, L.le g.val y → ¬ L.le g.val x → L.Join x g.val y := by
            intro g hgy hngx
            rcases hc.joins ⟨y, hcov.1, hgy⟩ with ⟨z, hJ⟩
            have hzy : L.le z y := hJ.2.2 y hcov.1 hgy
            rcases hcov.2.2 z hJ.1 hzy with rfl | rfl
            · exact False.elim (hngx hJ.2.1)
            · exact hJ
          refine ⟨e, heP.2, fun f => ⟨fun hfy => ?_, ?_⟩⟩
          · cases decLe f.val x with
            | isTrue hfx => exact Or.inl hfx
            | isFalse hnfx =>
              have hfe : L.le f.val e.val :=
                ((L.irrJoinIff hc f.property (hJoin e heP.1 heP.2)).mp hfy).resolve_left hnfx
              have hef : L.le e.val f.val :=
                ((L.irrJoinIff hc e.property (hJoin f hfy hnfx)).mp heP.1).resolve_left heP.2
              have hEq : f = e := by
                cases f; cases e; dsimp only at hfe hef; cases L.antisymm hfe hef; rfl
              exact Or.inr hEq
          · rintro (hfx | rfl)
            · exact L.trans hfx hcov.1
            · exact heP.1
      · rintro ⟨e, hnxe, hy⟩
        have hxy : L.le x y := (L.leIffIrrBelow hc x y).mpr fun f hfx => (hy f).mpr (Or.inl hfx)
        have hne : x ≠ y := fun hEq => hnxe (hEq ▸ (hy e).mpr (Or.inr rfl))
        refine ⟨hxy, hne, fun z hxz hzy => ?_⟩
        cases decLe e.val z with
        | isTrue hez =>
          refine Or.inr (L.antisymm hzy ((L.leIffIrrBelow hc y z).mpr fun f hfy => ?_))
          rcases (hy f).mp hfy with hfx | rfl
          · exact L.trans hfx hxz
          · exact hez
        | isFalse hnez =>
          refine Or.inl (L.antisymm ((L.leIffIrrBelow hc z x).mpr fun f hfz => ?_) hxz)
          rcases (hy f).mp (L.trans hfz hzy) with hfx | rfl
          · exact hfx
          · exact False.elim (hnez hfz)
    refine ⟨E, ⟨{
      decEqE := decEqE
      cause := fun e f => L.le e.val f.val
      seen := fun x e => L.le e.val x
      decSeen := fun x e => decLe e.val x
      decCause := fun e f => decLe e.val f.val
      empty := fun e he => e.property.1 (L.antisymm he (L.least e.val))
      finite := hFin
      order_iff := L.leIffIrrBelow hc
      visible := fun e => ⟨e.val, L.refl e.val⟩
      down := fun _ _ _ hfe he => L.trans hfe he
      realize := hRealize
      step_iff := hStep
    }⟩⟩
  · rintro ⟨E, ⟨P⟩⟩
    letI : DecidableEq E := P.decEqE
    letI : ∀ x e, Decidable (P.seen x e) := P.decSeen
    letI : ∀ e f, Decidable (P.cause e f) := P.decCause
    have hJoins : ∀ ⦃x y : H⦄, (∃ t, L.le x t ∧ L.le y t) → ∃ z, L.Join x y z := by
      rintro x y ⟨t, hxt, hyt⟩
      let U : E → Prop := fun e => P.seen x e ∨ P.seen y e
      have hsub : ∀ e, U e → P.seen t e := fun e hU =>
        hU.elim (fun hx => (P.order_iff x t).mp hxt e hx) (fun hy => (P.order_iff y t).mp hyt e hy)
      have hdown : ∀ e f, P.cause f e → U e → U f := fun e f hfe hU =>
        hU.elim (fun hx => Or.inl (P.down x e f hfe hx)) (fun hy => Or.inr (P.down y e f hfe hy))
      rcases P.realize t U hsub hdown with ⟨z, hz⟩
      refine ⟨z, (P.order_iff x z).mpr (fun e hx => (hz e).mpr (Or.inl hx)),
        (P.order_iff y z).mpr (fun e hy => (hz e).mpr (Or.inr hy)), fun w hxw hyw => ?_⟩
      exact (P.order_iff z w).mpr fun e hze =>
        ((hz e).mp hze).elim (fun hx => (P.order_iff x w).mp hxw e hx)
                             (fun hy => (P.order_iff y w).mp hyw e hy)
    have hDecomp : ∀ ⦃x y z w : H⦄, L.Join x y z → L.le w z → ∃ a b, L.le a x ∧ L.le b y ∧ L.Join a b w := by
      intro x y z w hJ hwz
      rcases hJoins ⟨z, hJ.1, hJ.2.1⟩ with ⟨z', hJ'⟩
      have hzz' : z = z' := L.antisymm (hJ.2.2 z' hJ'.1 hJ'.2.1) (hJ'.2.2 z hJ.1 hJ.2.1)
      have hzSeen : ∀ e, P.seen z e ↔ P.seen x e ∨ P.seen y e := by
        let U : E → Prop := fun e => P.seen x e ∨ P.seen y e
        rcases P.realize z U
          (fun e hU => hU.elim (fun hx => (P.order_iff x z).mp hJ.1 e hx) (fun hy => (P.order_iff y z).mp hJ.2.1 e hy))
          (fun e f hfe hU => hU.elim (fun hx => Or.inl (P.down x e f hfe hx)) (fun hy => Or.inr (P.down y e f hfe hy)))
          with ⟨z0, hz0⟩
        have hz0Eq : z0 = z := L.antisymm
          ((P.order_iff z0 z).mpr fun e h => ((hz0 e).mp h).elim
            (fun hx => (P.order_iff x z).mp hJ.1 e hx) (fun hy => (P.order_iff y z).mp hJ.2.1 e hy))
          (hJ.2.2 z0 ((P.order_iff x z0).mpr fun e hx => (hz0 e).mpr (Or.inl hx))
                     ((P.order_iff y z0).mpr fun e hy => (hz0 e).mpr (Or.inr hy)))
        exact fun e => hz0Eq ▸ hz0 e
      let Ua : E → Prop := fun e => P.seen w e ∧ P.seen x e
      let Ub : E → Prop := fun e => P.seen w e ∧ P.seen y e
      rcases P.realize x Ua (fun _ h => h.2)
        (fun e f hfe ⟨hw, hx⟩ => ⟨P.down w e f hfe hw, P.down x e f hfe hx⟩) with ⟨a, ha⟩
      rcases P.realize y Ub (fun _ h => h.2)
        (fun e f hfe ⟨hw, hy⟩ => ⟨P.down w e f hfe hw, P.down y e f hfe hy⟩) with ⟨b, hb⟩
      refine ⟨a, b, (P.order_iff a x).mpr (fun e h => ((ha e).mp h).2),
        (P.order_iff b y).mpr (fun e h => ((hb e).mp h).2),
        (P.order_iff a w).mpr (fun e h => ((ha e).mp h).1),
        (P.order_iff b w).mpr (fun e h => ((hb e).mp h).1), fun t hat hbt => ?_⟩
      refine (P.order_iff w t).mpr fun e hwe => ?_
      rcases (hzSeen e).mp ((P.order_iff w z).mp hwz e hwe) with hxe | hye
      · exact (P.order_iff a t).mp hat e ((ha e).mpr ⟨hwe, hxe⟩)
      · exact (P.order_iff b t).mp hbt e ((hb e).mpr ⟨hwe, hye⟩)
    have hFinPast : L.FinitePast := by
      intro y
      rcases P.finite y with ⟨es, hes⟩
      suffices collect : ∀ (subs : List (List E)), ∃ xs : List H,
          ∀ (s : List E) (x : H), s ∈ subs → L.le x y → (∀ e, P.seen x e ↔ e ∈ s) → x ∈ xs by
        rcases collect (allSublists es) with ⟨xs, hxs⟩
        refine ⟨xs, fun x hxy => ?_⟩
        let sx := keep (fun e => toBool (P.seen x e)) es
        refine hxs sx x (keep_mem_allSublists _ es) hxy fun e => ?_
        exact ⟨fun hxe => (mem_keep _).mpr ⟨hes e ((P.order_iff x y).mp hxy e hxe), toBool_true hxe⟩,
               fun hm => of_toBool_true ((mem_keep _).mp hm).2⟩
      intro subs
      induction subs with
      | nil => exact ⟨[], fun _ _ h => nomatch h⟩
      | cons s ss ih =>
        rcases ih with ⟨xs, hxs⟩
        have decMemS : DecidablePred (fun e : E => e ∈ s) := fun e =>
          match hmb : memBool e s with
          | true => isTrue ((memBool_true_iff e s).mp hmb)
          | false => isFalse fun hm => Bool.noConfusion (((memBool_true_iff e s).mpr hm).symm.trans hmb)
        let p1 : Bool := allBool (fun e => toBool (P.seen y e)) s
        let p2 : Bool := allBool (fun e => allBool (fun f => toBool (P.cause f e → f ∈ s)) es) s
        cases hp1 : p1 with
        | false =>
          refine ⟨xs, fun s' x hm hxy hseen => ?_⟩
          cases hm with
          | head =>
            have h1 : p1 = true := (allBool_true_iff _).mpr fun e he =>
              toBool_true ((P.order_iff x y).mp hxy e ((hseen e).mpr he))
            exact False.elim (Bool.noConfusion (h1.symm.trans hp1))
          | tail _ ht => exact hxs s' x ht hxy hseen
        | true =>
          cases hp2 : p2 with
          | false =>
            refine ⟨xs, fun s' x hm hxy hseen => ?_⟩
            cases hm with
            | head =>
              have h2 : p2 = true := (allBool_true_iff _).mpr fun e he =>
                (allBool_true_iff _).mpr fun f _ =>
                  toBool_true fun hfe => (hseen f).mp (P.down x e f hfe ((hseen e).mpr he))
              exact False.elim (Bool.noConfusion (h2.symm.trans hp2))
            | tail _ ht => exact hxs s' x ht hxy hseen
          | true =>
            have hsub : ∀ e, e ∈ s → P.seen y e := fun e he =>
              of_toBool_true ((allBool_true_iff _).mp hp1 e he)
            have hdown : ∀ e f, P.cause f e → e ∈ s → f ∈ s := fun e f hfe he =>
              have hfy : P.seen y f := P.down y e f hfe (hsub e he)
              of_toBool_true ((allBool_true_iff _).mp ((allBool_true_iff _).mp hp2 e he) f (hes f hfy)) hfe
            rcases @P.realize y (fun e => e ∈ s) decMemS hsub hdown with ⟨x0, hx0⟩
            refine ⟨x0 :: xs, fun s' x hm hxy hseen => ?_⟩
            cases hm with
            | head =>
              have hEq : x = x0 := L.antisymm
                ((P.order_iff x x0).mpr fun e h => (hx0 e).mpr ((hseen e).mp h))
                ((P.order_iff x0 x).mpr fun e h => (hseen e).mpr ((hx0 e).mp h))
              exact hEq ▸ List.Mem.head xs
            | tail _ ht => exact List.Mem.tail x0 (hxs s' x ht hxy hseen)
    exact ⟨hFinPast, hJoins, hDecomp⟩

end RootedOrder

/-! ## 5. Mandatory Dumb-Baseline Duals and Normative Boundary -/

/-! ### 5.1 Total Local Law Collapses All Contextual Distinctions -/

/-- A local relational law `R` is total when every constructor and input tuple permits an output. -/
def TotalLaw {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V) : Prop :=
  ∀ (a : S) (g : P a → V), ∃ v : V, R a g v

/-- Constructively, under finite ports and a total local law, every formation tree is feasible. -/
theorem possibleOfTotal {S : Type u} {P : S → Type u} {V : Type v}
    [∀ a, DecidableEq (P a)] (R : Law P V) (hfp : FinitePorts P) (ht : TotalLaw R) :
    ∀ t : Tree P, Possible R t
  | .node a f => by
    rcases hfp a with ⟨l, hl⟩
    rcases finiteChoice l hl (fun i => possibleOfTotal R hfp ht (f i)) with ⟨g, hg⟩
    rcases ht a g with ⟨v, hv⟩
    exact ⟨v, g, hv, hg⟩

/-- **Dumb-Baseline Dual 1 (`dumbTotalRelationZeroDistinctions`):**
under any total local relational law with finite ports, every tree is feasible, all trees are
contextually equivalent, and zero contextual distinctions arise. -/
theorem dumbTotalRelationZeroDistinctions {S : Type u} {P : S → Type u} {V : Type v}
    [∀ a, DecidableEq (P a)] (R : Law P V) (hfp : FinitePorts P) (ht : TotalLaw R) :
    (∀ t : Tree P, Possible R t) ∧
    (∀ x y : Tree P, Equiv (Possible R) x y) ∧
    ¬ (∃ x y : Tree P, ContextApart (Possible R) x y) := by
  have hall : ∀ t : Tree P, Possible R t := possibleOfTotal R hfp ht
  refine ⟨hall, fun x y c => ⟨fun _ => hall (plug c y), fun _ => hall (plug c x)⟩, ?_⟩
  rintro ⟨x, y, c, ⟨_, hny⟩ | ⟨_, hnx⟩⟩
  · exact hny (hall (plug c y))
  · exact hnx (hall (plug c x))

/-! ### 5.2 DAG Sharing Boundary (`sharedHistoryBoundary`) -/

/-- Extend constructor ports `P` with an open input constructor `none` carrying no ports. -/
def OpenPorts {S : Type u} (P : S → Type u) : Option S → Type u
  | none => PEmpty.{u + 1}
  | some a => P a

/-- Pin every `none` open-input node to a single shared value `v`, keeping `R` at `some a`. -/
def pin {S : Type u} {P : S → Type u} {V : Type v} (R : Law P V) (v : V) : Law (OpenPorts P) V
  | none, _, w => w = v
  | some a, g, w => R a g w

/-- A finite/well-founded open-input diagram over node type `N` allowing shared source edges. -/
structure OpenDiagram {S : Type u} (P : S → Type u) (N : Type u) where
  op : N → Option S
  src : ∀ n : N, OpenPorts P (op n) → N

/-- A node assignment `val : N → V` is a valid run of open diagram `D` under law `R`. -/
def OpenDiagram.Runs {S : Type u} {P : S → Type u} {N : Type u} {V : Type v}
    (D : OpenDiagram P N) (R : Law (OpenPorts P) V) (val : N → V) : Prop :=
  ∀ n : N, R (D.op n) (fun i => val (D.src n i)) (val n)

/-- Open diagram `D` is feasible under law `R`. -/
def OpenDiagram.Feasible {S : Type u} {P : S → Type u} {N : Type u} {V : Type v}
    (D : OpenDiagram P N) (R : Law (OpenPorts P) V) : Prop :=
  ∃ val : N → V, D.Runs R val

/-- Single-value DAG sharing test: some built value `v ∈ X` makes open diagram `D` feasible
when every open input reads the SAME value `v`. -/
def MayUse {S : Type u} {P : S → Type u} {N : Type u} {V : Type v}
    (R : Law P V) (X : V → Prop) (D : OpenDiagram P N) : Prop :=
  ∃ v : V, X v ∧ D.Feasible (pin R v)

/-- Three-value carrier for the 2-port DAG sharing counterexample. -/
inductive Val3 : Type where
  | v0
  | v1
  | v2
  deriving DecidableEq

/-- **Sharing Boundary (`sharedHistoryBoundary`):**
on ANY signature `(S, P)` with decidable constructors/ports, a zero-port seed `z`, and an
operator `a` carrying at least two distinct ports `p₁ ≠ p₂`, single-hole contextual equivalence
`Equiv (Possible R)` strictly breaks under 2-node DAG sharing: there exists a 3-value local law
`R`, two feasible trees `x, y` with `∀ t, Possible R t` (hence `Equiv (Possible R) x y`), and a
2-node shared open diagram `D` (wiring all ports of `a` to one shared open input) such that
`MayUse R (Builds R y) D` holds while `¬ MayUse R (Builds R x) D`. -/
theorem sharedHistoryBoundary {S : Type u} {P : S → Type u}
    [DecidableEq S] [∀ s, DecidableEq (P s)]
    (z : S) (hz : P z → False) (a : S) (p₁ p₂ : P a) (hNe : p₁ ≠ p₂) :
    ∃ (R : Law P Val3) (x y : Tree P) (D : OpenDiagram P (ULift.{u} Bool)),
      Possible R x ∧ Possible R y ∧ Equiv (Possible R) x y ∧
      MayUse R (Builds R y) D ∧ ¬ MayUse R (Builds R x) D := by
  have hza : z ≠ a := fun hEq => hz (hEq ▸ p₁)
  let R : Law P Val3 := fun s g w =>
    match decEq s z with
    | isTrue _ => w = .v0 ∨ w = .v1
    | isFalse _ =>
      match decEq s a with
      | isTrue hEq => w = .v2 ∧ (g (hEq ▸ p₁) = .v2 ∨ g (hEq ▸ p₂) = .v2 ∨ g (hEq ▸ p₁) ≠ g (hEq ▸ p₂))
      | isFalse _ => w = .v2
  let pickVal : Tree P → Val3 → Val3 := fun u pref =>
    match u with
    | .node r _ => match decEq r z with | isTrue _ => pref | isFalse _ => .v2
  have hPickBuilds : ∀ (u : Tree P) (pref : Val3), (pref = .v0 ∨ pref = .v1) →
      ((Builds R u .v0 ∧ Builds R u .v1) ∨ Builds R u .v2) → Builds R u (pickVal u pref) := by
    intro u pref hpref hu
    cases u with
    | node r rf =>
      dsimp only [pickVal]
      cases hrz : decEq r z with
      | isTrue hrzEq =>
        have hrEmpty : P r → False := fun i => hz (hrzEq ▸ i)
        refine ⟨fun i => False.elim (hrEmpty i), ?_, fun i => False.elim (hrEmpty i)⟩
        dsimp only [R]; rw [hrz]; exact hpref
      | isFalse hrzNe =>
        rcases hu with ⟨⟨_, hRg0, _⟩, _⟩ | hb2
        · dsimp only [R] at hRg0; rw [hrz] at hRg0
          cases hra : decEq r a with
          | isTrue _ => rw [hra] at hRg0; exact Val3.noConfusion hRg0.1
          | isFalse _ => rw [hra] at hRg0; exact Val3.noConfusion hRg0
        · exact hb2
  have hTreeBuilds : ∀ t : Tree P, (Builds R t .v0 ∧ Builds R t .v1) ∨ Builds R t .v2 := by
    intro t
    induction t with
    | node s f ih =>
      cases hsz : decEq s z with
      | isTrue hEq =>
        have hfEmpty : P s → False := fun i => hz (hEq ▸ i)
        refine Or.inl ⟨⟨fun i => False.elim (hfEmpty i), ?_, fun i => False.elim (hfEmpty i)⟩,
                       ⟨fun i => False.elim (hfEmpty i), ?_, fun i => False.elim (hfEmpty i)⟩⟩
        · dsimp only [R]; rw [hsz]; exact Or.inl rfl
        · dsimp only [R]; rw [hsz]; exact Or.inr rfl
      | isFalse hneZ =>
        cases hsa : decEq s a with
        | isTrue hEq =>
          cases hEq
          let g : P a → Val3 := fun i =>
            match decEq i p₁ with
            | isTrue _ => pickVal (f i) .v0
            | isFalse _ => pickVal (f i) .v1
          have hgKids : ∀ i, Builds R (f i) (g i) := fun i => by
            dsimp only [g]
            cases decEq i p₁ with
            | isTrue _ => exact hPickBuilds (f i) .v0 (Or.inl rfl) (ih i)
            | isFalse _ => exact hPickBuilds (f i) .v1 (Or.inr rfl) (ih i)
          have hgp1 : g p₁ = .v0 ∨ g p₁ = .v2 := by
            dsimp only [g]
            cases decEq p₁ p₁ with
            | isFalse h => exact False.elim (h rfl)
            | isTrue _ =>
              cases f p₁ with
              | node r _ =>
                dsimp only [pickVal]
                cases decEq r z with
                | isTrue _ => exact Or.inl rfl
                | isFalse _ => exact Or.inr rfl
          have hgp2 : g p₂ = .v1 ∨ g p₂ = .v2 := by
            dsimp only [g]
            cases decEq p₂ p₁ with
            | isTrue h => exact False.elim (hNe h.symm)
            | isFalse _ =>
              cases f p₂ with
              | node r _ =>
                dsimp only [pickVal]
                cases decEq r z with
                | isTrue _ => exact Or.inl rfl
                | isFalse _ => exact Or.inr rfl
          have hCond : g p₁ = .v2 ∨ g p₂ = .v2 ∨ g p₁ ≠ g p₂ := by
            rcases hgp1 with h1 | h1
            · rcases hgp2 with h2 | h2
              · exact Or.inr (Or.inr (by rw [h1, h2]; exact Val3.noConfusion))
              · exact Or.inr (Or.inl h2)
            · exact Or.inl h1
          refine Or.inr ⟨g, ?_, hgKids⟩
          dsimp only [R]; rw [hsz, hsa]; exact ⟨rfl, hCond⟩
        | isFalse hneA =>
          refine Or.inr ⟨fun i => pickVal (f i) .v0, ?_, fun i => hPickBuilds (f i) .v0 (Or.inl rfl) (ih i)⟩
          dsimp only [R]; rw [hsz, hsa]
  have hAllPos : ∀ t : Tree P, Possible R t := fun t =>
    (hTreeBuilds t).elim (fun ⟨h0, _⟩ => ⟨.v0, h0⟩) (fun h2 => ⟨.v2, h2⟩)
  let x : Tree P := .node z (fun i => False.elim (hz i))
  let y : Tree P := .node a (fun _ => x)
  let D : OpenDiagram P (ULift.{u} Bool) :=
    { op := fun b => match b.down with | false => none | true => some a
      src := fun b => match b with
        | ⟨false⟩ => fun i => PEmpty.elim i
        | ⟨true⟩ => fun _ => ⟨false⟩ }
  have hyBuilds2 : Builds R y .v2 := by
    rcases hTreeBuilds y with ⟨⟨_, hR, _⟩, _⟩ | h2
    · dsimp only [R] at hR
      cases hne : decEq a z with
      | isTrue hEq => exact False.elim (hza hEq.symm)
      | isFalse _ =>
        rw [hne] at hR
        cases haa : decEq a a with
        | isFalse h => exact False.elim (h rfl)
        | isTrue _ => rw [haa] at hR; exact Val3.noConfusion hR.1
    · exact h2
  have hMayY : MayUse R (Builds R y) D := by
    refine ⟨.v2, hyBuilds2, fun _ => .v2, fun b => ?_⟩
    cases b with
    | up b =>
      cases b with
      | false => rfl
      | true =>
        dsimp only [D, pin, R]
        cases hne : decEq a z with
        | isTrue hEq => exact False.elim (hza hEq.symm)
        | isFalse _ =>
          cases haa : decEq a a with
          | isFalse h => exact False.elim (h rfl)
          | isTrue _ => exact ⟨rfl, Or.inl rfl⟩
  have hNotMayX : ¬ MayUse R (Builds R x) D := by
    rintro ⟨v, ⟨_, hRx, _⟩, val, hRun⟩
    have hv01 : v = .v0 ∨ v = .v1 := by
      dsimp only [R] at hRx
      cases hzz : decEq z z with
      | isFalse h => exact False.elim (h rfl)
      | isTrue _ => rw [hzz] at hRx; exact hRx
    have hVal0 : val ⟨false⟩ = v := hRun ⟨false⟩
    have hRun1 := hRun ⟨true⟩
    dsimp only [D, pin, R] at hRun1
    cases hne : decEq a z with
    | isTrue hEq => exact False.elim (hza hEq.symm)
    | isFalse _ =>
      rw [hne] at hRun1
      cases haa : decEq a a with
      | isFalse h => exact False.elim (h rfl)
      | isTrue _ =>
        rw [haa] at hRun1
        rcases hRun1.2 with h1 | h2 | hne'
        · rw [hVal0] at h1
          rcases hv01 with rfl | rfl <;> exact Val3.noConfusion h1
        · rw [hVal0] at h2
          rcases hv01 with rfl | rfl <;> exact Val3.noConfusion h2
        · exact hne' rfl
  exact ⟨R, x, y, D, hAllPos x, hAllPos y,
    fun c => ⟨fun _ => hAllPos _, fun _ => hAllPos _⟩, hMayY, hNotMayX⟩

/-! ### 5.3 Raw Order Fiber Reversal (`dumbRawOrderFiberReversal` & `rawOrderUniqueIff`) -/

/-- A raw rooted partial order `A` on `H` lies above effective order `L` on `X` along `f : H → X`
at root `o` iff `A.root = o` and observable class-level reachability matches `L.le`. -/
def Above {X : Type u} {H : Type v} (L : RootedOrder X) (f : H → X) (o : H)
    (A : RootedOrder H) : Prop :=
  A.root = o ∧ ∀ x y : H, L.le (f x) (f y) ↔ ∃ z, A.le x z ∧ f z = f y

private def fiberRel {X : Type u} {H : Type v} (L : RootedOrder X) (f : H → X) (o : H)
    (V : H → Prop) (a b : H) : Prop :=
  a = b ∨ a = o ∨ (L.le (f a) (f b) ∧ V b ∧ b ≠ o ∧ (f a ≠ f b ∨ ¬ V a))

private def fiberOrder {X : Type u} {H : Type v} (L : RootedOrder X) (f : H → X) (o : H)
    (V : H → Prop) : RootedOrder H where
  root := o
  le := fiberRel L f o V
  refl _ := Or.inl rfl
  trans := by
    intro a b c hab hbc
    rcases hab with rfl | rfl | hab3
    · exact hbc
    · exact Or.inr (Or.inl rfl)
    · rcases hbc with rfl | rfl | ⟨hfbc, hVc, hcNe, hsep⟩
      · exact Or.inr (Or.inr hab3)
      · exact False.elim (hab3.2.2.1 rfl)
      · rcases hab3 with ⟨hfab, hVb, _, _⟩
        have hfbcNe : f b ≠ f c := hsep.elim id (fun hnVb => False.elim (hnVb hVb))
        have hfacNe : f a ≠ f c := fun hfac =>
          hfbcNe ((L.antisymm hfab (hfac.symm ▸ hfbc)).symm.trans hfac)
        exact Or.inr (Or.inr ⟨L.trans hfab hfbc, hVc, hcNe, Or.inl hfacNe⟩)
  antisymm := by
    intro a b hab hba
    rcases hab with rfl | rfl | ⟨hfab, _, hbNe, hsep⟩
    · rfl
    · rcases hba with rfl | rfl | ⟨_, _, haNe, _⟩
      · rfl
      · rfl
      · exact False.elim (haNe rfl)
    · rcases hba with rfl | rfl | ⟨hfba, hVa, _, _⟩
      · rfl
      · exact False.elim (hbNe rfl)
      · exact hsep.elim (fun hne => False.elim (hne (L.antisymm hfab hfba)))
                        (fun hnVa => False.elim (hnVa hVa))
  least _ := Or.inr (Or.inl rfl)

private theorem fiberOrder_above {X : Type u} {H : Type v} [DecidableEq X]
    (L : RootedOrder X) (f : H → X) (o : H) (h0 : f o = L.root)
    {V : H → Prop} (hV : ∀ y, ∃ z, f z = f y ∧ V z) :
    Above L f o (fiberOrder L f o V) := by
  refine ⟨rfl, fun x y => ⟨?_, ?_⟩⟩
  · intro hxy
    cases decEq (f x) (f y) with
    | isTrue hfx => exact ⟨x, Or.inl rfl, hfx⟩
    | isFalse hfx =>
      rcases hV y with ⟨z, hfz, hVz⟩
      have hzNe : z ≠ o := fun hzo => by
        have hfyRoot : f y = L.root := hfz.symm.trans (hzo.symm ▸ h0)
        have hfxRoot : f x = L.root := L.antisymm (hfyRoot ▸ hxy) (L.least (f x))
        exact hfx (hfxRoot.trans hfyRoot.symm)
      refine ⟨z, Or.inr (Or.inr ⟨hfz.symm ▸ hxy, hVz, hzNe, Or.inl fun hEq => hfx (hEq.trans hfz)⟩), hfz⟩
  · rintro ⟨z, hxz, hfz⟩
    rw [← hfz]
    rcases hxz with rfl | rfl | ⟨hfxz, _, _, _⟩
    · exact L.refl (f x)
    · exact h0.symm ▸ L.least (f z)
    · exact hfxz

/-- **Dumb-Baseline Dual 2 (`dumbRawOrderFiberReversal`):**
whenever two distinct non-root raw histories `x, y` share the same effective class (`f x = f y`),
there exist two raw rooted partial orders `A₁, A₂` above `L` with IDENTICAL root `o` and IDENTICAL
observable class-level reachability (`Above L f o A₁ ∧ Above L f o A₂`), yet `A₁` orders `x < y`
while `A₂` reverses them to `y < x`. -/
theorem dumbRawOrderFiberReversal {X : Type u} {H : Type v} [DecidableEq X] [DecidableEq H]
    (L : RootedOrder X) (f : H → X) (o : H) (h0 : f o = L.root)
    {x y : H} (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o) (hSame : f x = f y) :
    ∃ A₁ A₂ : RootedOrder H,
      Above L f o A₁ ∧ Above L f o A₂ ∧
      (A₁.le x y ∧ ¬ A₁.le y x) ∧ (A₂.le y x ∧ ¬ A₂.le x y) := by
  have hVx : ∀ w, ∃ z, f z = f w ∧ z ≠ x := fun w =>
    match decEq w x with
    | isTrue h => ⟨y, hSame.symm.trans (congrArg f h.symm), fun heq => hxy heq.symm⟩
    | isFalse h => ⟨w, rfl, h⟩
  have hVy : ∀ w, ∃ z, f z = f w ∧ z ≠ y := fun w =>
    match decEq w y with
    | isTrue h => ⟨x, hSame.trans (congrArg f h.symm), hxy⟩
    | isFalse h => ⟨w, rfl, h⟩
  let A₁ := fiberOrder L f o (fun w => w ≠ x)
  let A₂ := fiberOrder L f o (fun w => w ≠ y)
  refine ⟨A₁, A₂, fiberOrder_above L f o h0 hVx, fiberOrder_above L f o h0 hVy, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Or.inr (Or.inr ⟨hSame ▸ L.refl (f x), fun h => hxy h.symm, hyo, Or.inr fun h => h rfl⟩)
  · rintro (h | h | ⟨_, hVx', _, _⟩)
    · exact hxy h.symm
    · exact hyo h
    · exact hVx' rfl
  · exact Or.inr (Or.inr ⟨hSame ▸ L.refl (f x), hxy, hxo, Or.inr fun h => h rfl⟩)
  · rintro (h | h | ⟨_, hVy', _, _⟩)
    · exact hxy h
    · exact hxo h
    · exact hVy' rfl

/-- Exact constructive uniqueness criterion for raw rooted partial orders above `L`:
all lifts above `L` agree pointwise iff `f` is injective off the root `o`. -/
theorem rawOrderUniqueIff {X : Type u} {H : Type v} [DecidableEq X] [DecidableEq H]
    (L : RootedOrder X) (f : H → X) (o : H) (h0 : f o = L.root) :
    (∀ A B : RootedOrder H, Above L f o A → Above L f o B → ∀ u v, A.le u v ↔ B.le u v) ↔
      ∀ x y : H, x ≠ o → y ≠ o → f x = f y → x = y := by
  constructor
  · intro huniq x y hxo hyo hfx
    cases decEq x y with
    | isTrue h => exact h
    | isFalse hne =>
      rcases dumbRawOrderFiberReversal L f o h0 hne hxo hyo hfx with ⟨A₁, A₂, hA₁, hA₂, ⟨h1, _⟩, ⟨_, hn2⟩⟩
      exact False.elim (hn2 ((huniq A₁ A₂ hA₁ hA₂ x y).mp h1))
  · intro hinj A B hA hB u v
    have hdir : ∀ {C D : RootedOrder H}, Above L f o C → Above L f o D → C.le u v → D.le u v := by
      intro C D hC hD huv
      cases decEq u v with
      | isTrue h => exact h ▸ D.refl u
      | isFalse huvNe =>
        cases decEq u o with
        | isTrue huo => exact huo ▸ (hD.1 ▸ D.least v)
        | isFalse huo =>
          have hvo : v ≠ o := fun hv => huo (C.antisymm (hv ▸ huv) (hC.1 ▸ C.least u))
          have hle : L.le (f u) (f v) := (hC.2 u v).mpr ⟨v, huv, rfl⟩
          rcases (hD.2 u v).mp hle with ⟨z, huz, hfz⟩
          cases decEq z o with
          | isTrue hzo =>
            have hfvRoot : f v = L.root := hfz.symm.trans (hzo.symm ▸ h0)
            have hfuRoot : f u = L.root := L.antisymm (hfvRoot ▸ hle) (L.least (f u))
            exact False.elim (huvNe (hinj u v huo hvo (hfuRoot.trans hfvRoot.symm)))
          | isFalse hzo =>
            exact (hinj z v hzo hvo hfz) ▸ huz
    exact ⟨hdir hA hB, hdir hB hA⟩

/-! ### 5.4 Normative Independence Boundary (`Boundaries.ParamIndep`) -/

/-- **Normative Boundary (`causalOrderParamIndepBoundary`):**
any purely descriptive causal-order specification `CausalLaw : D → Prop` (covering contextual
feasibility, exact realization, cut-induced causal DAGs, minimal cover graphs, or event
structures) is independent of every evaluative parameter `v : V` (`Boundaries.ParamIndep`),
cannot entail any evaluative target `Ought : V → Prop` admitting a counter-parameter `v₀`, and
cannot yield a sound-and-complete certificate for any split `Ought`. -/
theorem causalOrderParamIndepBoundary {D : Type u} {V : Type v}
    (CausalLaw : D → Prop) (Ought : V → Prop) {d : D} (hHolds : CausalLaw d)
    {v v₀ : V} (hYes : Ought v) (hNo : ¬ Ought v₀) :
    ParamIndep (fun d' (_ : V) => CausalLaw d') ∧
    ¬ (∀ d' v', CausalLaw d' → Ought v') ∧
    ¬ ((∀ p : D × V, Ought p.2 → CausalLaw p.1) ∧ (∀ p : D × V, CausalLaw p.1 → Ought p.2)) :=
  have hInd : ParamIndep (fun d' (_ : V) => CausalLaw d') := paramIndepOfDynamics CausalLaw
  ⟨hInd, hInd.cannotEntail (d := d) (v := v) hHolds hNo,
   (paramIndepRefutesClosedCert hInd (d := d) hYes hNo).2.2⟩

end Dao.Core.Structure.ContextualCausalOrder


