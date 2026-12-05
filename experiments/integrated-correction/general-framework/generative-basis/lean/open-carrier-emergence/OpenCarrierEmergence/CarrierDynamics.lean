import Becoming.Growth
import Becoming.CoreHelpers

/-!
# Pillar A — Open-Carrier Webs, Birth/Split/Merge Dynamics, and Conservative Widening (`OpenCarrierEmergence.CarrierDynamics`)

Pure `0`-axiom, `Init`-only open-carrier dynamics layer depending only on `Becoming.Growth` and
`Becoming.CoreHelpers` (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`, `0` warnings).

## What this module establishes
1. **Externally Parameterized Time-Varying Open Carriers (`OpenCarrierWeb Form Cond`):**
   - Parameterizes carrier families `Form Cond : Nat → Type` externally so fixed-family instances
     and run codes remain cleanly in `Type 0`.
   - Carries constructive finite active lists (`activeList`, `Distinct`), condition lists
     (`condList`, `Distinct`), `Bool`-valued `lineage : ∀ t, Form t → Form (t + 1) → Bool`,
     explicit parent/child enumeration (`parentsOf`, `childrenOf`), admission predicates `admits`,
     and subtraction-free `Nat` flows `gives` and `takes`.
   - Defines constructive carrier-turnover predicates `IsBirth`, `IsSplit`, and `IsMerge`,
     proving exact parent/child cardinality characterizations (`isBirth_iff_no_active_parent`,
     `IsSplit.two_le_children_length`, `IsMerge.two_le_parents_length`).
2. **Split-Allocation Conservation and Merge Inheritance:**
   - Under `SplitAllocationBound`, any `IsSplit t f g₁ g₂` obeys
     `totalGivesAt (t + 1) g₁ + totalGivesAt (t + 1) g₂ ≤ totalGivesAt t f` (no free reserve
     duplication across split daughters).
   - Under `LineageInherits`, any `IsMerge t f₁ f₂ g` inherits obligations from either parent
     (`IsMerge.inherits_obligation`) and dominates both parents under `foldNatMax` and summed
     parent totals (`IsMerge.natMax_le_parents`, `IsMerge.add_le_parents_total`).
3. **Open Widening (`OpenWidens`), Conservativity with `Becoming.Growth`, and Composition:**
   - `OpenWidens` compares admitted active slices along time-indexed embeddings
     `e : ∀ t, Form₁ t → Form₂ t`.
   - Proves exact conservativity recovering `Becoming.Web.widensAlong_id_iff` on constant carriers
     (`openWidens_fixedWeb_iff`) and `Becoming.Web.grow_widensAlong_iff` on sum-grown carriers
     (`openWidens_grownWeb_iff`).
   - Distinguishes composition with a strict final step (`OpenIncludes.openWidens_comp`, always
     valid) from preserving an earlier strict gain (`OpenWidens.comp_of_inj`, requiring
     injectivity on active admitted slices, or `OpenWidens.comp_of_witness_survives`), paired with
     a concrete non-injective merge counterexample (`merge_collapses_earlier_openWidens`).
-/

namespace OpenCarrierEmergence

open Becoming

/-! ## 1. Pure `0`-Axiom `List` and `total` Helpers -/

/-- Filtering a `Distinct` list preserves `Distinct`. -/
theorem distinct_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, Distinct xs → Distinct (xs.filter p)
  | [], _ => trivial
  | a :: xs, ⟨hFresh, hDist⟩ => by
    show Distinct (match p a with | true => a :: xs.filter p | false => xs.filter p)
    cases p a with
    | true =>
      exact ⟨fun hm => hFresh (ListTests.mem_filter_iff.mp hm).1, distinct_filter p hDist⟩
    | false =>
      exact distinct_filter p hDist

/-- Every member of a `List` contributes at most the list `total`. -/
theorem le_total_of_mem {α : Type} (q : α → Nat) {a : α} :
    ∀ {xs : List α}, a ∈ xs → q a ≤ total xs q
  | [], ha => nomatch ha
  | x :: xs, ha =>
    match mem_cons_cases ha with
    | .inl hax =>
      Eq.subst (motive := fun y => q y ≤ q x + total xs q) hax.symm
        (Nat.le_add_right (q x) (total xs q))
    | .inr ha' =>
      Nat.le_trans (le_total_of_mem q ha') (Nat.le_add_left (total xs q) (q x))

/-- Two distinct members of a `Distinct` list yield length at least `2`. -/
theorem two_le_length_of_distinct_two {α : Type} {a b : α} (hne : a ≠ b) :
    ∀ {xs : List α}, Distinct xs → a ∈ xs → b ∈ xs → 2 ≤ xs.length
  | [], _, ha, _ => nomatch ha
  | _ :: xs, ⟨_, hDist⟩, ha, hb =>
    match mem_cons_cases ha, mem_cons_cases hb with
    | .inl hax, .inl hbx => absurd (hax.trans hbx.symm) hne
    | .inl _, .inr hb' => Nat.succ_le_succ (length_pos_of_mem hb')
    | .inr ha', .inl _ => Nat.succ_le_succ (length_pos_of_mem ha')
    | .inr ha', .inr hb' =>
      Nat.le_trans (two_le_length_of_distinct_two hne hDist ha' hb') (Nat.le_succ xs.length)

/-- Two distinct members of a `Distinct` list sum to at most the list `total`. -/
theorem add_le_total_of_distinct_two {α : Type} (q : α → Nat) {a b : α} (hne : a ≠ b) :
    ∀ {xs : List α}, Distinct xs → a ∈ xs → b ∈ xs → q a + q b ≤ total xs q
  | [], _, ha, _ => nomatch ha
  | x :: xs, ⟨_, hDist⟩, ha, hb =>
    match mem_cons_cases ha, mem_cons_cases hb with
    | .inl hax, .inl hbx => absurd (hax.trans hbx.symm) hne
    | .inl hax, .inr hb' =>
      Eq.subst (motive := fun y => q y + q b ≤ q x + total xs q) hax.symm
        (Nat.add_le_add_left (le_total_of_mem q hb') (q x))
    | .inr ha', .inl hbx =>
      have hle : q b + q a ≤ q x + total xs q :=
        Eq.subst (motive := fun y => q y + q a ≤ q x + total xs q) hbx.symm
          (Nat.add_le_add_left (le_total_of_mem q ha') (q x))
      Eq.subst (motive := fun z => z ≤ q x + total xs q) (Nat.add_comm (q b) (q a)) hle
    | .inr ha', .inr hb' =>
      Nat.le_trans (add_le_total_of_distinct_two q hne hDist ha' hb')
        (Nat.le_add_left (total xs q) (q x))

/-- Disjoint sum embedding of two `Distinct` lists remains `Distinct`. -/
theorem distinct_sum_lists {F N : Type} {fs : List F} {ns : List N}
    (hF : Distinct fs) (hN : Distinct ns) :
    Distinct (fs.map (Sum.inl (β := N)) ++ ns.map (Sum.inr (α := F))) :=
  distinct_append
    (distinct_map_on (fun _ _ _ _ h => Sum.inl.inj h) hF)
    (distinct_map_on (fun _ _ _ _ h => Sum.inr.inj h) hN)
    (fun _ hL hR =>
      match preimage_of_mem_map hL, preimage_of_mem_map hR with
      | ⟨_, _, h1⟩, ⟨_, _, h2⟩ => nomatch (h1.trans h2.symm))

/-- Mapping a list shifts `total` to the composed quantity. -/
theorem total_map {α β : Type} (φ : α → β) (q : β → Nat) :
    ∀ xs : List α, total (xs.map φ) q = total xs (fun a => q (φ a))
  | [] => rfl
  | a :: xs => congrArg (q (φ a) + ·) (total_map φ q xs)

/-! ## 2. Externally Parameterized Open-Carrier Webs and Birth/Split/Merge -/

set_option genInjectivity false in
/-- Time-varying open-carrier web parameterized externally by carrier families `Form Cond : Nat → Type`.
Every slice carries a finite `Distinct` active formation list, finite `Distinct` condition list,
constructive `Bool`-valued `lineage`, admission predicate `admits`, and subtraction-free `Nat`
`gives` and `takes` flows. -/
structure OpenCarrierWeb (Form Cond : Nat → Type) : Type where
  activeList : ∀ t, List (Form t)
  activeDistinct : ∀ t, Distinct (activeList t)
  condList : ∀ t, List (Cond t)
  condDistinct : ∀ t, Distinct (condList t)
  lineage : ∀ t, Form t → Form (t + 1) → Bool
  admits : ∀ t, Form t → Prop
  gives : ∀ t, Form t → Cond t → Nat
  takes : ∀ t, Form t → Cond t → Nat

namespace OpenCarrierWeb

variable {Form Cond : Nat → Type}

/-- Membership in the active formation slice at step `t`. -/
def Active (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t) : Prop :=
  f ∈ O.activeList t

/-- Active and admitted formation at step `t`. -/
def ActiveAdmits (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t) : Prop :=
  O.Active t f ∧ O.admits t f

/-- Constructive enumeration of active parents at step `t` of a formation `g : Form (t + 1)`. -/
def parentsOf (O : OpenCarrierWeb Form Cond) (t : Nat) (g : Form (t + 1)) : List (Form t) :=
  (O.activeList t).filter (fun f => O.lineage t f g)

/-- Constructive enumeration of active children at step `t + 1` of a formation `f : Form t`. -/
def childrenOf (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t) : List (Form (t + 1)) :=
  (O.activeList (t + 1)).filter (fun g => O.lineage t f g)

/-- Total `gives` emitted by `f` across all listed conditions at step `t`. -/
def totalGivesAt (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t) : Nat :=
  total (O.condList t) (fun c => O.gives t f c)

/-- Total `takes` drawn by `f` across all listed conditions at step `t`. -/
def totalTakesAt (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t) : Nat :=
  total (O.condList t) (fun c => O.takes t f c)

theorem mem_parentsOf_iff (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t)
    (g : Form (t + 1)) :
    f ∈ O.parentsOf t g ↔ O.Active t f ∧ O.lineage t f g = true :=
  ListTests.mem_filter_iff

theorem mem_childrenOf_iff (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t)
    (g : Form (t + 1)) :
    g ∈ O.childrenOf t f ↔ O.Active (t + 1) g ∧ O.lineage t f g = true :=
  ListTests.mem_filter_iff

theorem distinct_parentsOf (O : OpenCarrierWeb Form Cond) (t : Nat) (g : Form (t + 1)) :
    Distinct (O.parentsOf t g) :=
  distinct_filter (fun f => O.lineage t f g) (O.activeDistinct t)

theorem distinct_childrenOf (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t) :
    Distinct (O.childrenOf t f) :=
  distinct_filter (fun g => O.lineage t f g) (O.activeDistinct (t + 1))

/-- **Constructive birth predicate:** `g` is active at `t + 1` with zero active parents at `t`. -/
def IsBirth (O : OpenCarrierWeb Form Cond) (t : Nat) (g : Form (t + 1)) : Prop :=
  O.Active (t + 1) g ∧ O.parentsOf t g = []

/-- **Constructive split predicate:** active `f` at `t` has two distinct active children `g₁ ≠ g₂`
at `t + 1`. -/
def IsSplit (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t)
    (g₁ g₂ : Form (t + 1)) : Prop :=
  O.Active t f ∧ O.Active (t + 1) g₁ ∧ O.Active (t + 1) g₂ ∧
    g₁ ≠ g₂ ∧ O.lineage t f g₁ = true ∧ O.lineage t f g₂ = true

/-- **Constructive merge predicate:** two distinct active parents `f₁ ≠ f₂` at `t` share active
child `g` at `t + 1`. -/
def IsMerge (O : OpenCarrierWeb Form Cond) (t : Nat) (f₁ f₂ : Form t)
    (g : Form (t + 1)) : Prop :=
  O.Active t f₁ ∧ O.Active t f₂ ∧ O.Active (t + 1) g ∧
    f₁ ≠ f₂ ∧ O.lineage t f₁ g = true ∧ O.lineage t f₂ g = true

/-- Exact characterization of `IsBirth`: active at `t + 1` and `lineage t f g = false` for every
active `f` at `t`. -/
theorem isBirth_iff_no_active_parent (O : OpenCarrierWeb Form Cond) (t : Nat) (g : Form (t + 1)) :
    O.IsBirth t g ↔ O.Active (t + 1) g ∧ ∀ f, O.Active t f → O.lineage t f g = false := by
  constructor
  · intro ⟨hAct, hNil⟩
    refine ⟨hAct, fun f hf => ?_⟩
    exact ListTests.false_iff_not.mpr fun hTrue => by
      have hm : f ∈ O.parentsOf t g := (O.mem_parentsOf_iff t f g).mpr ⟨hf, hTrue⟩
      rw [hNil] at hm
      exact ListTests.not_mem_nil hm
  · intro ⟨hAct, hNone⟩
    refine ⟨hAct, ?_⟩
    cases hP : O.parentsOf t g with
    | nil => rfl
    | cons f rest =>
      have hm : f ∈ O.parentsOf t g := hP ▸ List.Mem.head rest
      have hBoth := (O.mem_parentsOf_iff t f g).mp hm
      exact Bool.noConfusion ((hNone f hBoth.1).symm.trans hBoth.2)

/-- Every split produces at least two listed active children of `f`. -/
theorem IsSplit.two_le_children_length {O : OpenCarrierWeb Form Cond} {t : Nat}
    {f : Form t} {g₁ g₂ : Form (t + 1)} (hSplit : O.IsSplit t f g₁ g₂) :
    2 ≤ (O.childrenOf t f).length :=
  two_le_length_of_distinct_two hSplit.2.2.2.1 (O.distinct_childrenOf t f)
    ((O.mem_childrenOf_iff t f g₁).mpr ⟨hSplit.2.1, hSplit.2.2.2.2.1⟩)
    ((O.mem_childrenOf_iff t f g₂).mpr ⟨hSplit.2.2.1, hSplit.2.2.2.2.2⟩)

/-- Every merge has at least two listed active parents of `g`. -/
theorem IsMerge.two_le_parents_length {O : OpenCarrierWeb Form Cond} {t : Nat}
    {f₁ f₂ : Form t} {g : Form (t + 1)} (hMerge : O.IsMerge t f₁ f₂ g) :
    2 ≤ (O.parentsOf t g).length :=
  two_le_length_of_distinct_two hMerge.2.2.2.1 (O.distinct_parentsOf t g)
    ((O.mem_parentsOf_iff t f₁ g).mpr ⟨hMerge.1, hMerge.2.2.2.2.1⟩)
    ((O.mem_parentsOf_iff t f₂ g).mpr ⟨hMerge.2.1, hMerge.2.2.2.2.2⟩)

/-! ## 3. Split-Allocation Conservation and Merge Inheritance -/

/-- **Split-allocation conservation law:** the summed `gives` of all active children of `f` across
step `t → t + 1` is bounded by `alloc` (preventing free reserve duplication across splits). -/
def SplitAllocationBound (O : OpenCarrierWeb Form Cond) (t : Nat) (f : Form t) (alloc : Nat) : Prop :=
  total (O.childrenOf t f) (fun g => O.totalGivesAt (t + 1) g) ≤ alloc

/-- **No free reserve duplication across a split:** under `SplitAllocationBound O t f (O.totalGivesAt t f)`,
any two distinct split children `g₁ ≠ g₂` together give at most the parent's `totalGivesAt`. -/
theorem IsSplit.allocation_conserved {O : OpenCarrierWeb Form Cond} {t : Nat}
    {f : Form t} {g₁ g₂ : Form (t + 1)} (hSplit : O.IsSplit t f g₁ g₂)
    (hBound : O.SplitAllocationBound t f (O.totalGivesAt t f)) :
    O.totalGivesAt (t + 1) g₁ + O.totalGivesAt (t + 1) g₂ ≤ O.totalGivesAt t f :=
  Nat.le_trans
    (add_le_total_of_distinct_two (fun g => O.totalGivesAt (t + 1) g) hSplit.2.2.2.1
      (O.distinct_childrenOf t f)
      ((O.mem_childrenOf_iff t f g₁).mpr ⟨hSplit.2.1, hSplit.2.2.2.2.1⟩)
      ((O.mem_childrenOf_iff t f g₂).mpr ⟨hSplit.2.2.1, hSplit.2.2.2.2.2⟩))
    hBound

/-- Forward lineage inheritance of a predicate `Obl : ∀ t, Form t → Prop` across active links. -/
def LineageInherits (O : OpenCarrierWeb Form Cond) (Obl : ∀ t, Form t → Prop) : Prop :=
  ∀ t f g, O.Active t f → O.Active (t + 1) g → O.lineage t f g = true → Obl t f → Obl (t + 1) g

/-- **Merge obligation inheritance:** a merge inherits obligations from either parent (no erasure
of parent obligations by merging). -/
theorem IsMerge.inherits_obligation {O : OpenCarrierWeb Form Cond} {Obl : ∀ t, Form t → Prop}
    (hInh : O.LineageInherits Obl) {t : Nat} {f₁ f₂ : Form t} {g : Form (t + 1)}
    (hMerge : O.IsMerge t f₁ f₂ g) (hEither : Obl t f₁ ∨ Obl t f₂) :
    Obl (t + 1) g :=
  match hEither with
  | .inl h1 => hInh t f₁ g hMerge.1 hMerge.2.2.1 hMerge.2.2.2.2.1 h1
  | .inr h2 => hInh t f₂ g hMerge.2.1 hMerge.2.2.1 hMerge.2.2.2.2.2 h2

/-- Under any merge `f₁, f₂ → g`, the folded parent maximum dominates both parents. -/
theorem IsMerge.natMax_le_parents {O : OpenCarrierWeb Form Cond} {t : Nat}
    {f₁ f₂ : Form t} {g : Form (t + 1)} (hMerge : O.IsMerge t f₁ f₂ g) (val : Form t → Nat) :
    CoreHelpers.natMax (val f₁) (val f₂) ≤ CoreHelpers.foldNatMax (O.parentsOf t g) val :=
  CoreHelpers.natMax_le
    (CoreHelpers.le_foldNatMax_of_mem ((O.mem_parentsOf_iff t f₁ g).mpr ⟨hMerge.1, hMerge.2.2.2.2.1⟩))
    (CoreHelpers.le_foldNatMax_of_mem ((O.mem_parentsOf_iff t f₂ g).mpr ⟨hMerge.2.1, hMerge.2.2.2.2.2⟩))

/-- Under any merge `f₁, f₂ → g`, the summed parent total dominates `val f₁ + val f₂`. -/
theorem IsMerge.add_le_parents_total {O : OpenCarrierWeb Form Cond} {t : Nat}
    {f₁ f₂ : Form t} {g : Form (t + 1)} (hMerge : O.IsMerge t f₁ f₂ g) (val : Form t → Nat) :
    val f₁ + val f₂ ≤ total (O.parentsOf t g) val :=
  add_le_total_of_distinct_two val hMerge.2.2.2.1 (O.distinct_parentsOf t g)
    ((O.mem_parentsOf_iff t f₁ g).mpr ⟨hMerge.1, hMerge.2.2.2.2.1⟩)
    ((O.mem_parentsOf_iff t f₂ g).mpr ⟨hMerge.2.1, hMerge.2.2.2.2.2⟩)

end OpenCarrierWeb

/-! ## 4. Open-Carrier Widening (`OpenWidens`), Conservativity, and Composition -/

/-- **Open inclusion on admitted active slices:** every active admitted formation in `O₁` maps
under `e` to an active admitted formation in `O₂` at the same step. -/
def OpenIncludes {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (O₁ : OpenCarrierWeb Form₁ Cond₁) (O₂ : OpenCarrierWeb Form₂ Cond₂)
    (e : ∀ t, Form₁ t → Form₂ t) : Prop :=
  ∀ t f, O₁.ActiveAdmits t f → O₂.ActiveAdmits t (e t f)

/-- **Open exceeding on admitted active slices:** at some step `t`, `O₂` has an active admitted
formation `g` that is the image of no active admitted formation in `O₁`. -/
def OpenExceeds {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (O₁ : OpenCarrierWeb Form₁ Cond₁) (O₂ : OpenCarrierWeb Form₂ Cond₂)
    (e : ∀ t, Form₁ t → Form₂ t) : Prop :=
  ∃ t g, O₂.ActiveAdmits t g ∧ ∀ f, e t f = g → ¬ O₁.ActiveAdmits t f

/-- **Open widening (`OpenWidens`):** `O₂` includes `O₁` along `e` on admitted active slices and
strictly exceeds it at some step. -/
def OpenWidens {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (O₁ : OpenCarrierWeb Form₁ Cond₁) (O₂ : OpenCarrierWeb Form₂ Cond₂)
    (e : ∀ t, Form₁ t → Form₂ t) : Prop :=
  OpenIncludes O₁ O₂ e ∧ OpenExceeds O₁ O₂ e

/-- Open inclusion composes along time-indexed embeddings. -/
theorem OpenIncludes.comp {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ : Nat → Type}
    {O₁ : OpenCarrierWeb Form₁ Cond₁} {O₂ : OpenCarrierWeb Form₂ Cond₂}
    {O₃ : OpenCarrierWeb Form₃ Cond₃}
    {e₁₂ : ∀ t, Form₁ t → Form₂ t} {e₂₃ : ∀ t, Form₂ t → Form₃ t}
    (h₁₂ : OpenIncludes O₁ O₂ e₁₂) (h₂₃ : OpenIncludes O₂ O₃ e₂₃) :
    OpenIncludes O₁ O₃ (fun t f => e₂₃ t (e₁₂ t f)) :=
  fun t f hf => h₂₃ t (e₁₂ t f) (h₁₂ t f hf)

/-- **Composition with a strict final step:** if `O₁ ⊆ O₂` along `e₁₂` and `O₂` strictly widens to
`O₃` along `e₂₃`, then `O₁` strictly widens to `O₃` along `e₂₃ ∘ e₁₂` (no injectivity required). -/
theorem OpenIncludes.openWidens_comp {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ : Nat → Type}
    {O₁ : OpenCarrierWeb Form₁ Cond₁} {O₂ : OpenCarrierWeb Form₂ Cond₂}
    {O₃ : OpenCarrierWeb Form₃ Cond₃}
    {e₁₂ : ∀ t, Form₁ t → Form₂ t} {e₂₃ : ∀ t, Form₂ t → Form₃ t}
    (h₁₂ : OpenIncludes O₁ O₂ e₁₂) (h₂₃ : OpenWidens O₂ O₃ e₂₃) :
    OpenWidens O₁ O₃ (fun t f => e₂₃ t (e₁₂ t f)) :=
  ⟨h₁₂.comp h₂₃.1,
   match h₂₃.2 with
   | ⟨t, g, hg, hBeyond⟩ =>
     ⟨t, g, hg, fun f hEq hf => hBeyond (e₁₂ t f) hEq (h₁₂ t f hf)⟩⟩

/-- **Preserving an earlier strict gain via witness survival:** if `O₁` widens to `O₂` at a witness
`(t, g)` whose image `e₂₃ t g` collides with no `e₂₃ t (e₁₂ t f)` for active admitted `f`, then
`O₁` widens to `O₃` along `e₂₃ ∘ e₁₂`. -/
theorem OpenWidens.comp_of_witness_survives {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ : Nat → Type}
    {O₁ : OpenCarrierWeb Form₁ Cond₁} {O₂ : OpenCarrierWeb Form₂ Cond₂}
    {O₃ : OpenCarrierWeb Form₃ Cond₃}
    {e₁₂ : ∀ t, Form₁ t → Form₂ t} {e₂₃ : ∀ t, Form₂ t → Form₃ t}
    (h₁₂ : OpenIncludes O₁ O₂ e₁₂) (h₂₃ : OpenIncludes O₂ O₃ e₂₃)
    {t : Nat} {g : Form₂ t} (hg : O₂.ActiveAdmits t g)
    (hSurvive : ∀ f, O₁.ActiveAdmits t f → e₂₃ t (e₁₂ t f) ≠ e₂₃ t g) :
    OpenWidens O₁ O₃ (fun s f => e₂₃ s (e₁₂ s f)) :=
  ⟨h₁₂.comp h₂₃, ⟨t, e₂₃ t g, h₂₃ t g hg, fun f hEq hf => hSurvive f hf hEq⟩⟩

/-- **Preserving an earlier strict gain via injectivity:** if `O₁` widens to `O₂` along `e₁₂`,
`O₂ ⊆ O₃` along `e₂₃`, and `e₂₃` is injective on `O₂`'s active admitted slice, then `O₁` widens to
`O₃` along `e₂₃ ∘ e₁₂`. -/
theorem OpenWidens.comp_of_inj {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ : Nat → Type}
    {O₁ : OpenCarrierWeb Form₁ Cond₁} {O₂ : OpenCarrierWeb Form₂ Cond₂}
    {O₃ : OpenCarrierWeb Form₃ Cond₃}
    {e₁₂ : ∀ t, Form₁ t → Form₂ t} {e₂₃ : ∀ t, Form₂ t → Form₃ t}
    (h₁₂ : OpenWidens O₁ O₂ e₁₂) (h₂₃ : OpenIncludes O₂ O₃ e₂₃)
    (hInj : ∀ t g₁ g₂, O₂.ActiveAdmits t g₁ → O₂.ActiveAdmits t g₂ →
      e₂₃ t g₁ = e₂₃ t g₂ → g₁ = g₂) :
    OpenWidens O₁ O₃ (fun t f => e₂₃ t (e₁₂ t f)) :=
  match h₁₂.2 with
  | ⟨t, g, hg, hBeyond⟩ =>
    OpenWidens.comp_of_witness_survives h₁₂.1 h₂₃ hg
      (fun f hf hEq => hBeyond f (hInj t (e₁₂ t f) g (h₁₂.1 t f hf) hg hEq) hf)

/-! ### Exact Conservativity with `Becoming.Growth` -/

/-- Lift a fixed-carrier `Becoming.Web F C` at level path `l` into an `OpenCarrierWeb`. -/
def ofFixedWeb {F C : Type} (W : Web F C) (l : Nat → C → Nat)
    (forms : List F) (hF : Distinct forms) (conds : List C) (hC : Distinct conds) :
    OpenCarrierWeb (fun _ => F) (fun _ => C) where
  activeList _ := forms
  activeDistinct _ := hF
  condList _ := conds
  condDistinct _ := hC
  lineage _ _ _ := true
  admits t f := W.Admits (l t) t f
  gives _ _ _ := 0
  takes _ _ _ := 0

/-- Lift a sum-grown `Becoming.Web.grow W X` at level path `l'` into an `OpenCarrierWeb`. -/
def ofGrownWeb {F C N D : Type} (W : Web F C) (X : Web.Growth F N D C) (l' : Nat → C ⊕ D → Nat)
    (forms : List F) (hF : Distinct forms) (newForms : List N) (hN : Distinct newForms)
    (conds : List C) (hC : Distinct conds) (newConds : List D) (hD : Distinct newConds) :
    OpenCarrierWeb (fun _ => F ⊕ N) (fun _ => C ⊕ D) where
  activeList _ := forms.map Sum.inl ++ newForms.map Sum.inr
  activeDistinct _ := distinct_sum_lists hF hN
  condList _ := conds.map Sum.inl ++ newConds.map Sum.inr
  condDistinct _ := distinct_sum_lists hC hD
  lineage _ _ _ := true
  admits t x := (W.grow X).Admits (l' t) t x
  gives _ _ _ := 0
  takes _ _ _ := 0

/-- **Conservativity 1 (Constant carrier):** when `forms` covers `F`, `OpenWidens` along the
identity recovers `Becoming.Web.WidensAlong W id l l'` and hence `Becoming.Web.Widens l' l`
(`Becoming.Web.widensAlong_id_iff`). -/
theorem openWidens_fixedWeb_iff {F C : Type} (W : Web F C) (l l' : Nat → C → Nat)
    (forms : List F) (hF : Distinct forms) (hCover : ∀ f : F, f ∈ forms)
    (conds : List C) (hC : Distinct conds) :
    OpenWidens (ofFixedWeb W l forms hF conds hC) (ofFixedWeb W l' forms hF conds hC)
      (fun _ f => f) ↔ W.Widens l' l := by
  have hAlong :
      OpenWidens (ofFixedWeb W l forms hF conds hC) (ofFixedWeb W l' forms hF conds hC)
        (fun _ f => f) ↔ W.WidensAlong W id l l' := by
    constructor
    · intro ⟨hInc, ⟨t, g, hg, hBeyond⟩⟩
      exact ⟨fun s f hf => (hInc s f ⟨hCover f, hf⟩).2,
        ⟨t, g, hg.2, fun f hEq hf => hBeyond f hEq ⟨hCover f, hf⟩⟩⟩
    · intro ⟨hInc, ⟨t, g, hg, hBeyond⟩⟩
      exact ⟨fun s f hf => ⟨hCover f, hInc s f hf.2⟩,
        ⟨t, g, ⟨hCover g, hg⟩, fun f hEq hf => hBeyond f hEq hf.2⟩⟩
  exact hAlong.trans Web.widensAlong_id_iff

/-- **Conservativity 2 (Sum growth):** when `forms` covers `F` and `newForms` covers `N`,
`OpenWidens` along `Sum.inl` recovers `Becoming.Web.WidensAlong (W.grow X) Sum.inl l l'` and
hence `Becoming.Web.grow_widensAlong_iff`. -/
theorem openWidens_grownWeb_iff {F C N D : Type} (W : Web F C) (X : Web.Growth F N D C)
    (l : Nat → C → Nat) (l' : Nat → C ⊕ D → Nat)
    (forms : List F) (hF : Distinct forms) (hCoverF : ∀ f : F, f ∈ forms)
    (newForms : List N) (hN : Distinct newForms) (hCoverN : ∀ n : N, n ∈ newForms)
    (conds : List C) (hC : Distinct conds) (newConds : List D) (hD : Distinct newConds) :
    OpenWidens (ofFixedWeb W l forms hF conds hC)
      (ofGrownWeb W X l' forms hF newForms hN conds hC newConds hD)
      (fun _ f => Sum.inl f) ↔
      W.Includes (Web.oldLevels l') l ∧
        (W.Exceeds (Web.oldLevels l') l ∨ ∃ t n, (W.grow X).Admits (l' t) t (.inr n)) := by
  have hCoverSum : ∀ x : F ⊕ N, x ∈ forms.map Sum.inl ++ newForms.map Sum.inr := fun x =>
    match x with
    | .inl f => mem_append_of_left _ (ListTests.mem_map_of (hCoverF f))
    | .inr n => mem_append_of_right _ (ListTests.mem_map_of (hCoverN n))
  have hAlong :
      OpenWidens (ofFixedWeb W l forms hF conds hC)
        (ofGrownWeb W X l' forms hF newForms hN conds hC newConds hD)
        (fun _ f => Sum.inl f) ↔ W.WidensAlong (W.grow X) Sum.inl l l' := by
    constructor
    · intro ⟨hInc, ⟨t, g, hg, hBeyond⟩⟩
      exact ⟨fun s f hf => (hInc s f ⟨hCoverF f, hf⟩).2,
        ⟨t, g, hg.2, fun f hEq hf => hBeyond f hEq ⟨hCoverF f, hf⟩⟩⟩
    · intro ⟨hInc, ⟨t, g, hg, hBeyond⟩⟩
      exact ⟨fun s f hf => ⟨hCoverSum (.inl f), hInc s f hf.2⟩,
        ⟨t, g, ⟨hCoverSum g, hg⟩, fun f hEq hf => hBeyond f hEq hf.2⟩⟩
  exact hAlong.trans Web.grow_widensAlong_iff

/-! ### Concrete Non-Injective Merge Counterexample -/

/-- One-formation constant open web on `Unit`. -/
def unitCarrierWeb : OpenCarrierWeb (fun _ => Unit) (fun _ => Unit) where
  activeList _ := [()]
  activeDistinct _ := ⟨ListTests.not_mem_nil, trivial⟩
  condList _ := [()]
  condDistinct _ := ⟨ListTests.not_mem_nil, trivial⟩
  lineage _ _ _ := true
  admits _ _ := True
  gives _ _ _ := 0
  takes _ _ _ := 0

/-- Two-formation constant open web on `Bool`. -/
def boolCarrierWeb : OpenCarrierWeb (fun _ => Bool) (fun _ => Unit) where
  activeList _ := [false, true]
  activeDistinct _ :=
    ⟨(fun hm => match mem_cons_cases hm with
      | .inl h => Bool.noConfusion h
      | .inr h => nomatch h),
     ⟨ListTests.not_mem_nil, trivial⟩⟩
  condList _ := [()]
  condDistinct _ := ⟨ListTests.not_mem_nil, trivial⟩
  lineage _ _ _ := true
  admits _ _ := True
  gives _ _ _ := 0
  takes _ _ _ := 0

/-- **Concrete merge counterexample:** `unitCarrierWeb` strictly widens into `boolCarrierWeb` along
`fun _ _ => false`, and `boolCarrierWeb` includes into `unitCarrierWeb` along the non-injective
merge `fun _ _ => ()`, yet the composite fails `OpenWidens` because the merge collapses the earlier
strict gain `true` onto `()`. -/
theorem merge_collapses_earlier_openWidens :
    OpenWidens unitCarrierWeb boolCarrierWeb (fun _ _ => false) ∧
    OpenIncludes boolCarrierWeb unitCarrierWeb (fun _ _ => ()) ∧
    ¬ OpenWidens unitCarrierWeb unitCarrierWeb (fun _ _ => ()) := by
  refine ⟨⟨fun _ _ _ => ⟨List.Mem.head _, trivial⟩,
           ⟨0, true, ⟨List.Mem.tail _ (List.Mem.head _), trivial⟩,
            fun _ hEq _ => Bool.noConfusion hEq⟩⟩,
          fun _ _ _ => ⟨List.Mem.head _, trivial⟩,
          ?_⟩
  intro ⟨_, ⟨t, g, _, hBeyond⟩⟩
  cases g
  exact hBeyond () rfl ⟨List.Mem.head _, trivial⟩

/-! ## 5. Flagship Pillar A Theorem (`openWidens_conservative_splitMerge_and_D6`) -/

/-- **Pillar A Flagship Theorem (`openWidens_conservative_splitMerge_and_D6`, `0` axioms):**
Packages (1) exact conservativity of `OpenWidens` with `Becoming.Web.widensAlong_id_iff` (constant
carrier) and `Becoming.Web.grow_widensAlong_iff` (sum growth), (2) split-allocation conservation
and merge inheritance, and (3) exact composition distinguishing strict final steps from injective
preservation of earlier gains, paired with the concrete merge collapse counterexample. -/
theorem openWidens_conservative_splitMerge_and_D6
    {F C N D : Type} (W : Web F C) (X : Web.Growth F N D C)
    (l l' : Nat → C → Nat) (lGrow : Nat → C ⊕ D → Nat)
    (forms : List F) (hF : Distinct forms) (hCoverF : ∀ f : F, f ∈ forms)
    (newForms : List N) (hN : Distinct newForms) (hCoverN : ∀ n : N, n ∈ newForms)
    (conds : List C) (hC : Distinct conds) (newConds : List D) (hD : Distinct newConds)
    {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ : Nat → Type}
    (O₁ : OpenCarrierWeb Form₁ Cond₁) (O₂ : OpenCarrierWeb Form₂ Cond₂)
    (O₃ : OpenCarrierWeb Form₃ Cond₃)
    (e₁₂ : ∀ t, Form₁ t → Form₂ t) (e₂₃ : ∀ t, Form₂ t → Form₃ t) :
    (OpenWidens (ofFixedWeb W l forms hF conds hC) (ofFixedWeb W l' forms hF conds hC)
      (fun _ f => f) ↔ W.Widens l' l) ∧
    (OpenWidens (ofFixedWeb W l forms hF conds hC)
      (ofGrownWeb W X lGrow forms hF newForms hN conds hC newConds hD)
      (fun _ f => Sum.inl f) ↔
      W.Includes (Web.oldLevels lGrow) l ∧
        (W.Exceeds (Web.oldLevels lGrow) l ∨ ∃ t n, (W.grow X).Admits (lGrow t) t (.inr n))) ∧
    (∀ t f g₁ g₂, O₁.IsSplit t f g₁ g₂ →
      O₁.SplitAllocationBound t f (O₁.totalGivesAt t f) →
      O₁.totalGivesAt (t + 1) g₁ + O₁.totalGivesAt (t + 1) g₂ ≤ O₁.totalGivesAt t f) ∧
    (∀ (Obl : ∀ t, Form₁ t → Prop), O₁.LineageInherits Obl →
      ∀ t f₁ f₂ g, O₁.IsMerge t f₁ f₂ g → (Obl t f₁ ∨ Obl t f₂) → Obl (t + 1) g) ∧
    (OpenIncludes O₁ O₂ e₁₂ → OpenWidens O₂ O₃ e₂₃ →
      OpenWidens O₁ O₃ (fun t f => e₂₃ t (e₁₂ t f))) ∧
    (OpenWidens O₁ O₂ e₁₂ → OpenIncludes O₂ O₃ e₂₃ →
      (∀ t g₁ g₂, O₂.ActiveAdmits t g₁ → O₂.ActiveAdmits t g₂ →
        e₂₃ t g₁ = e₂₃ t g₂ → g₁ = g₂) →
      OpenWidens O₁ O₃ (fun t f => e₂₃ t (e₁₂ t f))) ∧
    (OpenWidens unitCarrierWeb boolCarrierWeb (fun _ _ => false) ∧
      OpenIncludes boolCarrierWeb unitCarrierWeb (fun _ _ => ()) ∧
      ¬ OpenWidens unitCarrierWeb unitCarrierWeb (fun _ _ => ())) :=
  ⟨openWidens_fixedWeb_iff W l l' forms hF hCoverF conds hC,
   openWidens_grownWeb_iff W X l lGrow forms hF hCoverF newForms hN hCoverN conds hC newConds hD,
   fun _ _ _ _ hSplit hBound => hSplit.allocation_conserved hBound,
   fun _ hInh _ _ _ _ hMerge hEither => hMerge.inherits_obligation hInh hEither,
   fun h12 h23 => h12.openWidens_comp h23,
   fun h12 h23 hInj => h12.comp_of_inj h23 hInj,
   merge_collapses_earlier_openWidens⟩

end OpenCarrierEmergence
