import Becoming.GrammarMap

/-!
# GrammarMap Region Witnesses (`Becoming.GrammarMapWitnesses`)

Extracted from `Becoming.GrammarMap` (`Map.step`, `Map.Endless.*`, `Map.Still.*`,
`Map.Short.*`, `Map.StepWhere.*`, `Map.Branch`, `Map.fork`, `Map.«生守相杂»`, and
`«尽则有终当且仅当排中»`) so `Becoming.GrammarMap` stays free of toy model witnesses.
-/

namespace Becoming

/-! ## The three regions, inhabited -/

namespace Map

/-- Endless renewal: each number conditions the next. Under the one the pattern goes on, and under
identity each step begins a new part. -/
def step : «际» Nat := fun m n => n = m + 1

theorem step_irrefl : ∀ n, ¬ step n n
  | 0, h => Nat.noConfusion h
  | n + 1, h => step_irrefl n (Nat.succ.inj h)

/-! The reach laws of the successor, stated once here, below every module that reads a line along it
(`MapRegions`, `WideningOnTheMap`'s `Steps.reached_le`, `HeldPossible`, and `Sampling`'s `arises_within`
after HE2's item 1). -/

/-- What a line along the steps reaches is later. -/
theorem step_reached_le {L : «际» Nat} : ∀ {x y : Nat}, «所及» step L x y → x ≤ y := by
  intro x y h
  match h with
  | .inl e => exact Nat.le_of_eq e
  | .inr l =>
    have later : ∀ {a b : Nat}, «相续» step L a b → a + 1 ≤ b := by
      intro a b l
      induction l with
      | one c => exact Nat.le_of_eq c.1.symm
      | more c _ ih => exact c.1 ▸ Nat.le_of_succ_le ih
    exact Nat.le_of_succ_le (later l)

/-- Under the one, the steps from the first reach every step. -/
theorem step_reaches : ∀ n, «所及» step «一» 0 n
  | 0 => .inl rfl
  | n + 1 => «所及之传递» (step_reaches n) (.inr (.one ⟨rfl, trivial⟩))

/-- Under the one, the steps reach every later step. -/
theorem step_reaches_of_le : ∀ {z n : Nat}, z ≤ n → «所及» step «一» z n := by
  intro z n le
  induction le with
  | refl => exact .inl rfl
  | step _ ih => exact «所及之传递» ih (.inr (.one ⟨rfl, trivial⟩))

/-- 全生成 is inhabited: the endless chain, under the one, renews at every step, since under identity
every step leaves its kind. `Endless.generation_in_pairs` has it under a class that also goes on. -/
theorem Endless.generation : «全生成» step «一» «静» 0 := by
  refine ⟨fun y _ => ⟨y + 1, rfl, trivial⟩, fun y _ => ⟨y, y + 1, .inl rfl, ⟨rfl, trivial⟩, ?_⟩⟩
  intro ⟨z, hz, e⟩
  cases e
  exact step_irrefl _ hz

/-- Half a number, rounded down: the block of two it lies in. -/
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

/-- The class of lying in one block of two. -/
def pairs : «际» Nat := fun a b => half a = half b

/-- Beyond every number lies a step into a new block. -/
theorem half_rises_beyond : ∀ y, ∃ u, y ≤ u ∧ half (u + 1) = half u + 1
  | 0 => ⟨1, Nat.zero_le _, rfl⟩
  | y + 1 => match half_rises_beyond y with
    | ⟨u, le, e⟩ => ⟨u + 2, Nat.succ_le_succ (Nat.le_succ_of_le le), congrArg (· + 1) e⟩

/-- **全生成 where a kind goes on**: under the class of lying in one block of two, the endless chain
renews beyond every point, though the step from `0` continues its kind. So generation does not need
identity, under which no step continues. -/
theorem Endless.generation_in_pairs :
    «全生成» step «一» pairs 0 ∧ «续» step pairs 0 1 := by
  refine ⟨⟨fun y _ => ⟨y + 1, rfl, trivial⟩, fun y _ => ?_⟩, rfl, rfl⟩
  match half_rises_beyond y with
  | ⟨u, le, e⟩ =>
    refine ⟨u, u + 1, step_reaches_of_le le, ⟨rfl, trivial⟩, ?_⟩
    intro ⟨z, hz, same⟩
    have uz : u = z := Nat.succ.inj hz
    subst uz
    exact Nat.succ_ne_self _ (e.symm.trans same.symm)

/-- A pattern that stays as it is: one occurrence conditioning itself. -/
def still : «际» Unit := fun _ _ => True

/-- 全守 is inhabited: the still pattern never ends and never renews. -/
theorem Still.keeping : «全守» still «一» «一» () :=
  ⟨fun _ _ => ⟨(), trivial, trivial⟩, ⟨(), .inl rfl, fun _ _ _ ⟨_, hb⟩ => hb ⟨(), trivial, trivial⟩⟩⟩

/-- A short life: two occurrences, the first conditioning the second, and no more. -/
def short : «际» Bool := fun a b => a = false ∧ b = true

theorem short_end : «亡» short «一» true :=
  fun ⟨_, h, _⟩ => Bool.noConfusion h.1

/-- An end is inhabited: the short life reaches an end (有终); that the same point degenerates is
`Map.Short.ends`. -/
theorem Short.reaches_end : «有终» short «一» false :=
  ⟨true, .inr (.one ⟨⟨rfl, rfl⟩, trivial⟩), short_end⟩

/-- Renewal does not decide the region: the short life renews (its second occurrence begins a new
part under identity, carried by the pattern) and still ends. -/
theorem Short.renews_and_ends : «新而有终» short «一» «静» false := by
  refine ⟨Short.reaches_end, false, true, .inl rfl, ⟨⟨rfl, rfl⟩, trivial⟩, ?_⟩
  intro ⟨z, hz, e⟩
  cases e
  exact Bool.noConfusion hz.1

/-- The endless chain generates on its branch. -/
theorem Endless.generates : «生成» step «一» «静» 0 :=
  ⟨fun _ => True, trivial, fun z _ => ⟨z + 1, trivial, rfl, trivial⟩,
   fun z _ => ⟨z, z + 1, trivial, trivial, .inl rfl, ⟨rfl, trivial⟩, fun ⟨w, hw, e⟩ => by
     cases e; exact step_irrefl _ hw⟩⟩

/-- The still pattern keeps on its branch. -/
theorem Still.keeps : «守» still «一» «一» () :=
  ⟨fun _ => True, trivial, fun _ _ => ⟨(), trivial, trivial, trivial⟩,
   fun _ _ _ _ ⟨_, hb⟩ => hb ⟨(), trivial, trivial⟩⟩

/-- The short life ends on every branch. -/
theorem Short.ends : «退化» short «一» false :=
  .mk fun y c => match y, c with
    | true, _ => .mk fun z c' => absurd c'.1.1 (by intro h; cases h)
    | false, c => absurd c.1.2 (by intro h; cases h)

/-- The short life renews and still ends on every branch. -/
theorem Short.renews_and_ends_everywhere : «新而尽» short «一» «静» false :=
  ⟨Short.ends, false, true, .inl rfl, ⟨⟨rfl, rfl⟩, trivial⟩, fun ⟨z, hz, e⟩ => by
    cases e; exact Bool.noConfusion hz.1⟩

/-! ### Reaching an end needs the decision -/

namespace StepWhere

/-- The short life gated by `P`: its one step, from `false` to `true`, taken exactly where `P`
holds. -/
def relation (P : Prop) : «际» Bool := fun x y => short x y ∧ P

/-- Witness lemma: under the one (`«一»`), the line from `false` ends on every branch, at every
proposition: a step from `false` reaches `true`, and nothing steps from `true`. -/
theorem ends (P : Prop) : «尽» (relation P) «一» false :=
  .mk fun _ c => .mk fun _ c' => Bool.noConfusion (c.1.1.2.symm.trans c'.1.1.1)

/-- Witness lemma: `false` has a continuation exactly where `P` holds. -/
theorem has_next_iff (P : Prop) : «有后» (relation P) «一» false ↔ P :=
  ⟨fun ⟨_, c⟩ => c.1.2, fun p => ⟨true, ⟨⟨rfl, rfl⟩, p⟩, trivial⟩⟩

/-- Witness lemma: **reaching an end from `false` decides `P`.** -/
theorem end_decides {P : Prop} (h : «有终» (relation P) «一» false) : P ∨ ¬ P :=
  match h with
  | ⟨_, .inl same, ends⟩ =>
    .inr fun p => ends (Eq.subst (motive := fun z => «有后» (relation P) «一» z) same
      ((has_next_iff P).mpr p))
  | ⟨_, .inr (.one c), _⟩ => .inl c.1.2
  | ⟨_, .inr (.more c _), _⟩ => .inl c.1.2

end StepWhere

/-- A root with two branches: a chain that renews at every step, and a still occurrence. -/
inductive Branch | root | chain (n : Nat) | still

/-- The root conditions the chain's first link and the still occurrence; each link the next; the
still occurrence itself. -/
def fork : «际» Branch
  | .root, .root => False
  | .root, .chain n => n = 0
  | .root, .still => True
  | .chain _, .root => False
  | .chain n, .chain m => m = n + 1
  | .chain _, .still => False
  | .still, .root => False
  | .still, .chain _ => False
  | .still, .still => True

theorem fork_chain_begins (n : Nat) : «生» fork «静» (.chain n) := fun ⟨w, hw, e⟩ => by
  cases e; exact step_irrefl n hw

/-- **The mixed region is inhabited (生守相杂).** At the root, the pattern generates along the chain
and keeps along the still occurrence: on a branching net a point can lie in both regions. -/
theorem «生守相杂» : «生成» fork «一» «静» .root ∧ «守» fork «一» «静» .root := by
  refine ⟨⟨fun z => match z with | .root => True | .chain _ => True | .still => False, trivial, ?_, ?_⟩,
          ⟨fun z => match z with | .root => True | .chain _ => False | .still => True, trivial, ?_, ?_⟩⟩
  · intro z hz
    match z, hz with
    | .root, _ => exact ⟨.chain 0, trivial, rfl, trivial⟩
    | .chain n, _ => exact ⟨.chain (n + 1), trivial, rfl, trivial⟩
  · intro z hz
    match z, hz with
    | .root, _ => exact ⟨.root, .chain 0, trivial, trivial, .inl rfl, ⟨rfl, trivial⟩, fork_chain_begins 0⟩
    | .chain n, _ => exact ⟨.chain n, .chain (n + 1), trivial, trivial, .inl rfl, ⟨rfl, trivial⟩,
        fork_chain_begins (n + 1)⟩
  · intro z hz
    match z, hz with
    | .root, _ => exact ⟨.still, trivial, trivial, trivial⟩
    | .still, _ => exact ⟨.still, trivial, trivial, trivial⟩
  · intro u v hu hv ⟨⟨r, _⟩, hb⟩
    match u, v, hu, hv with
    | .root, .root, _, _ => exact r
    | .root, .still, _, _ => exact hb ⟨.still, trivial, rfl⟩
    | .still, .root, _, _ => exact r
    | .still, .still, _, _ => exact hb ⟨.still, trivial, rfl⟩

end Map

/-! ## Ending on every branch and reaching an end -/

/-- **That every line ending on every branch reaches an end is exactly excluded middle**, at every
carrier and relation. The forward direction is witnessed by `Map.StepWhere` alone: what is
undecided is not whether a course goes on without end, since every branch ends, but whether its
one step is taken. -/
theorem «尽则有终当且仅当排中» :
    (∀ (β : Type) (R L : «际» β) (x : β), «尽» R L x → «有终» R L x) ↔ ∀ P : Prop, P ∨ ¬ P :=
  ⟨fun h P => Map.StepWhere.end_decides (h _ _ _ _ (Map.StepWhere.ends P)),
   fun em _ _ _ _ ends => «尽而续可定则有终» ends fun _ _ => em _⟩

end Becoming
