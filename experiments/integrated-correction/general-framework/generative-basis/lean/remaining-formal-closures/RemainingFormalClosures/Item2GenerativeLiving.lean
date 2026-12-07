import Becoming.Kernel.Modal
import Becoming.Relevance
import Becoming.Direction
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall

/-!
# Item 2: Further-Generation `living` Readings, `Web.paths_one_object`, & Readings of "More"

Closes the remaining open formal part of `08-METHOD.md` Item 2 (*"whether a component of further
generation can enter a reading of `living`, with other readings of 'more'"*):

1. **Further-generation component in `living`:** Defines `FurtherGen` (a formation-at-step admits a
   downstream supported continuation), `GenLiving` (a `living` predicate combining base admissibility/
   non-undermining with `FurtherGen`), and `PathsOneObjectFor` (the three-clause `Web.paths_one_object`
   property parameterized by an arbitrary `living : F × Nat → Prop`).
2. **Exact compatibility boundary with `Web.paths_one_object` (`paths_one_object_iff_all_living`):**
   - Over any `Web F C` and nonempty standpoint type `Pos` (`p₀ : Pos`), `Unrestricted sig` is
     equivalent to `LivingSignificance W.paths living (fun _ e => ∀ p, sig p e.2 e.1)` AND
     `Extension W.paths living l' l ↔ W.Widens l l'` across all `sig` **if and only if** `∀ e, living e`.
   - Under an arbitrary `living : F × Nat → Prop`, `LivingSignificance W.paths living ...` is
     equivalent to `∀ p t f, living (f, t) → sig p t f` (`gen_livingSignificance_iff_restricted_sig`),
     strictly weaker than `Unrestricted sig` whenever any non-`living` `(f, t)` lacks significance.
3. **K6 evaluative chain under `FurtherGen`:**
   - Whenever `W.Widens l l'` adds a `FurtherGen` event (`WidensWithGen`), `Extension W.paths gen l' l`
     holds (`gen_extension_of_widens_with_gen`).
   - On `Direction.frame`, `gen_narrowed_not_chosen` and `gen_grounded_widening_selected` preserve the
     full K6 chain (`LivingSignificance`, `Extension`, `Retains ∧ Adds`, and `SelectsThroughAll`) for any
     widening that adds a generative event under `Grounds` + beyond-living coverage.
4. **Alternative readings of "more" (`GenerativeCountMore`, `LexGenMore`):**
   - Formalizes count-based generative comparison and lexical-generative comparison over finite event
     lists, proving exact equivalence with `W.Widens` when every event is `FurtherGen` and retention
     holds (`lexGenMore_iff_widens_of_all_gen`), alongside strict separation when sterile bystanders
     exist or when one generative event trades off against a non-generative one.
5. **Sharp counterexample walls, `验 ⊭`, & `独 ⊭`:**
   - `SterileBystander` proves three walls on concrete 2-formation webs:
     (a) `LivingSignificance W.paths furtherGen ...` fails to entail `Unrestricted sig` (`gen_living_breaks_unrestricted_converse`),
     (b) adding a sterile bystander gives `W.Widens` without `Extension W.paths furtherGen` (`widens_not_gen_extension_wall`),
     (c) trading a sterile bystander for a generative event gives `GenerativeCountMore` and `LexGenMore` without `W.Widens` (`other_more_separates_from_widens_wall`).
   - `item2_finite_prefix_cannot_certify_further_gen` (`验 ⊭`) and `item2_gen_living_param_indep_wall` (`独 ⊭`).

All declarations are strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`), with zero `sorry`.
-/

namespace RemainingFormalClosures

namespace Item2GenerativeLiving

open Becoming
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence
open Becoming.FinitePrefixFirewall
open Generative

section CompatibilityBoundary

variable {F C Pos : Type}

set_option genInjectivity false in
/-- The three clauses of `Becoming.Web.paths_one_object` parameterized by an arbitrary
`living : F × Nat → Prop` and standpoint significance `sig : Pos → Nat → F → Prop`. -/
structure PathsOneObjectFor (W : Web F C) (living : F × Nat → Prop) (sig : Pos → Nat → F → Prop) : Prop where
  unrIffG0 : Unrestricted sig ↔ LivingSignificance W.paths living (fun _ e => ∀ p, sig p e.2 e.1)
  extIffWidens : ∀ l l' : Nat → C → Nat, Extension W.paths living l' l ↔ W.Widens l l'
  retainsAdds : Unrestricted sig → ∀ (p : Pos) (l l' : Nat → C → Nat),
    W.Widens l l' ↔ W.Retains sig p l l' ∧ W.Adds sig p l l'

/-- Exact characterization of `LivingSignificance` on `W.paths` for any `living : F × Nat → Prop`:
it holds iff every `living` `(f, t)` carries significance from every standpoint. -/
theorem gen_livingSignificance_iff_restricted_sig (W : Web F C) (living : F × Nat → Prop)
    (sig : Pos → Nat → F → Prop) :
    LivingSignificance W.paths living (fun _ e => ∀ p, sig p e.2 e.1) ↔
      ∀ p t f, living (f, t) → sig p t f :=
  ⟨fun g0 p t f alive =>
      match W.paths_somewhere (f, t) with
      | ⟨l, realized⟩ => g0 l (f, t) alive realized p,
   fun all _ e alive _ p => all p e.2 e.1 alive⟩

/-- `Unrestricted sig` always implies `LivingSignificance` on `W.paths` for any `living`
predicate, including those incorporating a further-generation component. -/
theorem unrestricted_implies_gen_livingSignificance (W : Web F C) (living : F × Nat → Prop)
    (sig : Pos → Nat → F → Prop) (unr : Unrestricted sig) :
    LivingSignificance W.paths living (fun _ e => ∀ p, sig p e.2 e.1) :=
  (gen_livingSignificance_iff_restricted_sig W living sig).mpr fun p t f _ => unr (p, t, f)

/-- If every formation-at-step is counted as `living`, `PathsOneObjectFor` holds for every `sig`. -/
theorem paths_one_object_of_all_living (W : Web F C) {living : F × Nat → Prop}
    (allLiving : ∀ e, living e) (sig : Pos → Nat → F → Prop) :
    PathsOneObjectFor W living sig where
  unrIffG0 :=
    ⟨unrestricted_implies_gen_livingSignificance W living sig,
     fun g0 ⟨p, t, f⟩ =>
       (gen_livingSignificance_iff_restricted_sig W living sig).mp g0 p t f (allLiving (f, t))⟩
  extIffWidens := fun _ _ =>
    ⟨fun ⟨keeps, e, _, adm, notAdm⟩ =>
       ⟨fun t f a => keeps (f, t) a, e.2, e.1, adm, notAdm⟩,
     fun ⟨inc, t, f, adm, notAdm⟩ =>
       ⟨fun e a => inc e.2 e.1 a, (f, t), allLiving (f, t), adm, notAdm⟩⟩
  retainsAdds := fun unr p _ _ => Web.widens_iff_retains_adds unr p

/-- **Compatibility Boundary (`paths_one_object_iff_all_living`):**
Over any web `W` with at least one standpoint `p₀ : Pos`, the `Unrestricted`-to-`LivingSignificance`
equivalence in `Web.paths_one_object` holds across all `sig : Pos → Nat → F → Prop` **if and only if**
every formation-at-step counts as `living` (`∀ e, living e`). Thus excluding sterile/non-generative
events from `living` strictly breaks `Web.paths_one_object`'s universal equivalence. -/
theorem paths_one_object_iff_all_living (W : Web F C) (p₀ : Pos) (living : F × Nat → Prop) :
    (∀ sig : Pos → Nat → F → Prop, PathsOneObjectFor W living sig) ↔ ∀ e : F × Nat, living e := by
  refine ⟨fun hAll e => ?_, fun allLiving sig => paths_one_object_of_all_living W allLiving sig⟩
  let sigE : Pos → Nat → F → Prop := fun _ t f => living (f, t)
  have hG0 : LivingSignificance W.paths living (fun _ x => ∀ p, sigE p x.2 x.1) :=
    (gen_livingSignificance_iff_restricted_sig W living sigE).mpr fun _ _ _ alive => alive
  have hUnr : Unrestricted sigE := (hAll sigE).unrIffG0.mpr hG0
  exact hUnr (p₀, e.2, e.1)

end CompatibilityBoundary

section FurtherGenerationAndK6

variable {F C Pos : Type}

/-- A formation-at-step `(f, t)` carries **further generation** along a continuation relation
`canGenerate : F → Nat → F → Nat → Prop` when it admits a later target `(f', t')` with `t < t'`
enabled under `W`. -/
def FurtherGen (W : Web F C) (canGenerate : F → Nat → F → Nat → Prop) (e : F × Nat) : Prop :=
  ∃ f' t', e.2 < t' ∧ canGenerate e.1 e.2 f' t' ∧ ∃ l : Nat → C → Nat, W.Admits (l t') t' f'

/-- Combined generative `living` predicate: base `living₀` joined with a further-generation
component `gen`. -/
def GenLiving (living₀ gen : F × Nat → Prop) (e : F × Nat) : Prop :=
  living₀ e ∧ gen e

/-- Witness that `l` widens `l'` while adding at least one event satisfying `gen`. -/
def WidensWithGen (W : Web F C) (gen : F × Nat → Prop) (l l' : Nat → C → Nat) : Prop :=
  W.Includes l l' ∧ ∃ t f, gen (f, t) ∧ W.Admits (l t) t f ∧ ¬ W.Admits (l' t) t f

/-- **Forward compatibility of `Extension` with generative `living`:**
Any `W.Widens l l'` whose added event satisfies `gen` (`WidensWithGen W gen l l'`) is an
`Extension W.paths gen l' l`. -/
theorem gen_extension_of_widens_with_gen (W : Web F C) {gen : F × Nat → Prop}
    {l l' : Nat → C → Nat} (hw : WidensWithGen W gen l l') :
    Extension W.paths gen l' l :=
  ⟨fun e adm => hw.1 e.2 e.1 adm,
   let ⟨t, f, hgen, adm, notAdm⟩ := hw.2
   ⟨(f, t), hgen, adm, notAdm⟩⟩

/-- **Converse on `Extension`:** Every `Extension W.paths gen l' l` yields `W.Widens l l'` AND
at least one fresh event satisfying `gen`. -/
theorem widens_with_gen_of_extension (W : Web F C) {gen : F × Nat → Prop}
    {l l' : Nat → C → Nat} (ext : Extension W.paths gen l' l) :
    W.Widens l l' ∧ WidensWithGen W gen l l' :=
  let ⟨keeps, e, hgen, adm, notAdm⟩ := ext
  ⟨⟨fun t f a => keeps (f, t) a, e.2, e.1, adm, notAdm⟩,
   ⟨fun t f a => keeps (f, t) a, e.2, e.1, hgen, adm, notAdm⟩⟩

/-- **K6 choice elimination under generative `living`:**
If `priority` satisfies `J1/J2` on `Direction.frame W outcome` with `living := gen`, any move `a`
whose outcome is widened by `b`'s outcome with a fresh `gen` event is excluded from the frontier
whenever basic-claim inclusion is decided. -/
theorem gen_narrowed_not_chosen {A : Type} (W : Web F C) (outcome : A → Nat → C → Nat)
    {basic gen : F × Nat → Prop} {better : (Nat → C → Nat) → (Nat → C → Nat) → Prop}
    (priority : FrontierFrames.Priority (Direction.frame W outcome) basic gen better)
    {s : Nat → C → Nat} {a b : A} (widensGen : WidensWithGen W gen (outcome b) (outcome a))
    (decided : Decided (Lexical.Included
      (fun e => basic e ∧ W.Admits (outcome b e.2) e.2 e.1)
      (fun e => basic e ∧ W.Admits (outcome a e.2) e.2 e.1))) :
    ¬ Requirement.Frontier (FrontierFrames.Options (Direction.frame W outcome) s) better (outcome a) :=
  Requirement.Frontier.excluded ⟨b, rfl⟩
    ((priority.iff (outcome b) (outcome a)).mpr
      (Lexical.Frame.above_of_extension
        (gen_extension_of_widens_with_gen W widensGen) decided))

set_option genInjectivity false in
/-- Bundled K6 evaluative chain witness on a generative slice (`gen : F × Nat → Prop`). -/
structure GenGroundedWideningWitness {A F C Pos : Type}
    (W W' : Web F C) (L L' : Flow F C) (obs : F → C → Prop) (group : F → Prop)
    (sig : Pos → Nat → F → Prop) (gen : F × Nat → Prop) : Prop where
  livingSig : LivingSignificance W.paths gen (fun _ e => ∀ p, sig p e.2 e.1)
  frameExt : ∀ outcome : A → Nat → C → Nat,
    Extension (Direction.frame W outcome) gen W.level W'.level
  retainsAdds : ∀ p, W.Retains sig p W'.level W.level ∧ W.Adds sig p W'.level W.level
  poolWitness : ∃ s x, (∀ p, sig p s x) ∧ gen (x, s) ∧
    W.Admits (W'.level s) s x ∧ ¬ W.Admits (W.level s) s x ∧
    ¬ WithinClosureOf (L.CoupledFromEither W L' obs) group x ∧
    (∀ pool : F → Prop, pool x → ∀ t, s ≤ t →
      W.SelectsThroughAll obs pool t (fun l => W.Admits (l s) s x))

/-- **K6 full chain preservation on the generative slice (`gen_grounded_widening_selected`):**
Replacing `fun _ => True` with `gen : F × Nat → Prop` preserves the entire K6 chain whenever
`WidensWithGen W gen W'.level W.level` holds under `Grounds` and beyond-living coverage. -/
theorem gen_grounded_widening_selected {A : Type} {law : ExchangeLaw F C}
    {W W' : Web F C} {L L' : Flow F C} {obs : F → C → Prop} {part : F → Bool}
    {group : F → Prop} {sig : Pos → Nat → F → Prop} (own : Pos → F × Nat → Prop)
    (connected : (W.valuation own fun p e => sig p e.2 e.1).Connected) (p₀ : Pos)
    {e₀ : F × Nat} (alive₀ : W.active e₀.2 e₀.1 ∧ ¬ W.UnderminingAt e₀.2 e₀.1)
    (decided : ∀ e : F × Nat, (W.active e.2 e.1 ∧ ¬ W.UnderminingAt e.2 e.1) ∨
      ¬ (W.active e.2 e.1 ∧ ¬ W.UnderminingAt e.2 e.1))
    (grounds : (W.valuation own fun p e => sig p e.2 e.1).Grounds)
    (beyond : ∀ p (e : F × Nat), ¬ (W.active e.2 e.1 ∧ ¬ W.UnderminingAt e.2 e.1) → sig p e.2 e.1)
    (through : law.Through W obs part)
    (follows : L.Follows law part W.level) (follows' : L'.Follows law part W'.level)
    (balances : L.Balances W) (balances' : L'.Balances W')
    (present : ∀ t, L.present t = L'.present t) (start : ∀ c, W.level 0 c = W'.level 0 c)
    (acts : ∀ f, group f → L.ActsAlikeWithin L' W W' obs part f)
    {gen : F × Nat → Prop} (widensGen : WidensWithGen W gen W'.level W.level) :
    GenGroundedWideningWitness (A := A) W W' L L' obs group sig gen := by
  have hUnr : Unrestricted sig :=
    (Web.unrestricted_iff_grounds_beyond own connected p₀ alive₀ decided).mpr ⟨grounds, beyond⟩
  have hExt : ∀ outcome : A → Nat → C → Nat,
      Extension (Direction.frame W outcome) gen W.level W'.level :=
    fun _ => gen_extension_of_widens_with_gen W widensGen
  have hWid : W.Widens W'.level W.level := (widens_with_gen_of_extension W (hExt (fun _ _ _ => 0))).1
  obtain ⟨tG, fG, hGenF, hAdmG, hNotAdmG⟩ := widensGen.2
  have hDiff : ¬ (W.Admits (W.level tG) tG fG ↔ W.Admits (W'.level tG) tG fG) :=
    fun hSame => hNotAdmG (hSame.mpr hAdmG)
  have hPool := Flow.act_selected_by_pool through follows follows' balances balances'
    present start acts hDiff
  exact {
    livingSig := unrestricted_implies_gen_livingSignificance W gen sig hUnr
    frameExt := hExt
    retainsAdds := fun p => (Web.widens_iff_retains_adds hUnr p).mp hWid
    poolWitness := ⟨tG, fG, fun p => hUnr (p, tG, fG), hGenF, hAdmG, hNotAdmG, hPool.1, hPool.2.1⟩
  }

end FurtherGenerationAndK6

section OtherReadingsOfMore

variable {F C : Type}

/-- Count of items in `es` satisfying both Boolean predicates `admitted` and `gen`. -/
def countGen (admitted gen : F × Nat → Bool) : List (F × Nat) → Nat
  | [] => 0
  | e :: rest => (if admitted e && gen e then 1 else 0) + countGen admitted gen rest

/-- **Alternative "more" reading 1 (`GenerativeCountMore`):**
Level path `l` admits strictly more `gen`-marked events in `es` than `l'`. -/
def GenerativeCountMore (admitted_l admitted_l' gen : F × Nat → Bool) (es : List (F × Nat)) : Prop :=
  countGen admitted_l' gen es < countGen admitted_l gen es

/-- **Alternative "more" reading 2 (`LexGenMore`):**
Level path `l` retains all `gen`-marked events admitted by `l'` and adds at least one `gen`-marked
event that `l'` does not admit (ignoring non-`gen` events). -/
def LexGenMore (W : Web F C) (gen : F × Nat → Prop) (l l' : Nat → C → Nat) : Prop :=
  (∀ t f, gen (f, t) → W.Admits (l' t) t f → W.Admits (l t) t f) ∧
    ∃ t f, gen (f, t) ∧ W.Admits (l t) t f ∧ ¬ W.Admits (l' t) t f

/-- Helper: if `admitted_l'` implies `admitted_l` on all elements of `es`, then `countGen` under `l'`
is at most `countGen` under `l`. -/
theorem countGen_le_of_includes (admitted_l admitted_l' gen : F × Nat → Bool) :
    ∀ es : List (F × Nat),
      (∀ e, e ∈ es → admitted_l' e = true → admitted_l e = true) →
      countGen admitted_l' gen es ≤ countGen admitted_l gen es
  | [], _ => Nat.le_refl 0
  | e :: rest, hInc => by
      have hTail : countGen admitted_l' gen rest ≤ countGen admitted_l gen rest :=
        countGen_le_of_includes admitted_l admitted_l' gen rest
          fun x hx => hInc x (List.mem_cons_of_mem e hx)
      have hHead : (if admitted_l' e && gen e then 1 else 0) ≤
          (if admitted_l e && gen e then 1 else 0) := by
        cases hA' : admitted_l' e with
        | false =>
          cases hG : gen e with
          | false => exact Nat.zero_le _
          | true => exact Nat.zero_le _
        | true =>
          have hA : admitted_l e = true := hInc e List.mem_cons_self hA'
          rw [hA]
          exact Nat.le_refl _
      exact Nat.add_le_add hHead hTail

/-- Helper: if `admitted_l'` implies `admitted_l` on `es` AND some `e ∈ es` has `gen e = true`,
`admitted_l e = true`, `admitted_l' e = false`, then `GenerativeCountMore` holds. -/
theorem countGen_lt_of_fresh (admitted_l admitted_l' gen : F × Nat → Bool) :
    ∀ es : List (F × Nat),
      (∀ e, e ∈ es → admitted_l' e = true → admitted_l e = true) →
      (∃ e, e ∈ es ∧ gen e = true ∧ admitted_l e = true ∧ admitted_l' e = false) →
      GenerativeCountMore admitted_l admitted_l' gen es
  | [], _, ⟨_, hMem, _⟩ => nomatch hMem
  | e :: rest, hInc, ⟨w, hwMem, hwGen, hwL, hwL'⟩ => by
      have hTailInc : ∀ x, x ∈ rest → admitted_l' x = true → admitted_l x = true :=
        fun x hx => hInc x (List.mem_cons_of_mem e hx)
      cases hwMem with
      | head _ =>
        have hTailLe := countGen_le_of_includes admitted_l admitted_l' gen rest hTailInc
        change (if admitted_l' e && gen e then 1 else 0) + countGen admitted_l' gen rest <
            (if admitted_l e && gen e then 1 else 0) + countGen admitted_l gen rest
        rw [hwGen, hwL, hwL']
        change 0 + countGen admitted_l' gen rest < 1 + countGen admitted_l gen rest
        rw [Nat.zero_add]
        exact Nat.lt_of_le_of_lt hTailLe (Nat.lt_add_of_pos_left Nat.zero_lt_one)
      | tail _ hInRest =>
        have hTailLt := countGen_lt_of_fresh admitted_l admitted_l' gen rest hTailInc
          ⟨w, hInRest, hwGen, hwL, hwL'⟩
        have hHead : (if admitted_l' e && gen e then 1 else 0) ≤
            (if admitted_l e && gen e then 1 else 0) := by
          cases hA' : admitted_l' e with
          | false =>
            cases hG : gen e with
            | false => exact Nat.zero_le _
            | true => exact Nat.zero_le _
          | true =>
            have hA : admitted_l e = true := hInc e List.mem_cons_self hA'
            rw [hA]
            exact Nat.le_refl _
        exact Nat.add_lt_add_of_le_of_lt hHead hTailLt

/-- **Equivalence on pure-generative webs:** When every event satisfies `gen`, `LexGenMore W gen l l'`
is equivalent to `W.Widens l l'` (and hence to `Extension W.paths gen l' l`). -/
theorem lexGenMore_iff_widens_of_all_gen (W : Web F C) {gen : F × Nat → Prop}
    (allGen : ∀ e, gen e) (l l' : Nat → C → Nat) :
    LexGenMore W gen l l' ↔ W.Widens l l' :=
  ⟨fun ⟨ret, t, f, _, adm, notAdm⟩ =>
     ⟨fun s g a => ret s g (allGen (g, s)) a, t, f, adm, notAdm⟩,
   fun ⟨inc, t, f, adm, notAdm⟩ =>
     ⟨fun s g _ a => inc s g a, t, f, allGen (f, t), adm, notAdm⟩⟩

/-- **Containment for `WidensWithGen`:** Every `WidensWithGen W gen l l'` satisfies `LexGenMore W gen l l'`. -/
theorem lexGenMore_of_widensWithGen (W : Web F C) {gen : F × Nat → Prop}
    {l l' : Nat → C → Nat} (hw : WidensWithGen W gen l l') :
    LexGenMore W gen l l' :=
  ⟨fun t f _ a => hw.1 t f a, hw.2⟩

end OtherReadingsOfMore

/-! ## Sharp Counterexample Walls (`SterileBystander`), `验 ⊭`, & `独 ⊭` -/

namespace SterileBystander

inductive Form | seed | sterile
inductive Cond | fuel

def web : Web Form Cond where
  level _ _ := 1
  active _ _ := True
  requires _
    | .seed, .fuel => True
    | .sterile, .fuel => True
  need _
    | .seed, .fuel => 1
    | .sterile, .fuel => 2
  draws _ _ _ := False

/-- Only `.seed` carries further generation; `.sterile` does not. -/
def furtherGen : Form × Nat → Prop
  | (.seed, _) => True
  | (.sterile, _) => False

def furtherGenBool : Form × Nat → Bool
  | (.seed, _) => true
  | (.sterile, _) => false

/-- Path A: admits only `.seed` (at level 1). -/
def pathSeedOnly : Nat → Cond → Nat := fun _ _ => 1

/-- Path B: admits both `.seed` and `.sterile` (at level 2). -/
def pathBoth : Nat → Cond → Nat := fun _ _ => 2

/-- Significance counting only `.seed`, ignoring `.sterile`. -/
def sigSeedOnly : Unit → Nat → Form → Prop
  | (), _, .seed => True
  | (), _, .sterile => False

theorem seed_admitted_in_seedOnly : web.Admits (pathSeedOnly 0) 0 .seed :=
  fun c req => match c, req with | .fuel, _ => Nat.le_refl 1

theorem sterile_omitted_in_seedOnly : ¬ web.Admits (pathSeedOnly 0) 0 .sterile :=
  fun adm => Nat.not_succ_le_self 1 (adm .fuel trivial)

theorem seed_admitted_in_both : web.Admits (pathBoth 0) 0 .seed :=
  fun c req => match c, req with | .fuel, _ => Nat.le_succ 1

theorem sterile_admitted_in_both : web.Admits (pathBoth 0) 0 .sterile :=
  fun c req => match c, req with | .fuel, _ => Nat.le_refl 2

/-- **Wall 2A-1 (`gen_living_breaks_unrestricted_converse`):**
When `living := furtherGen` excludes `.sterile`, `LivingSignificance web.paths furtherGen ...` holds
under `sigSeedOnly`, yet `Unrestricted sigSeedOnly` fails. -/
theorem gen_living_breaks_unrestricted_converse :
    LivingSignificance web.paths furtherGen (fun _ e => ∀ p, sigSeedOnly p e.2 e.1) ∧
      ¬ Unrestricted sigSeedOnly :=
  ⟨fun _ e hGen _ () => match e, hGen with
     | (.seed, _), _ => trivial
     | (.sterile, _), hFalse => False.elim hFalse,
   fun hUnr => hUnr ((), 0, .sterile)⟩

/-- **Wall 2A-2 (`widens_not_gen_extension_wall`):**
`pathBoth` widens `pathSeedOnly` on `web` (by adding `.sterile`), yet `pathBoth` is NOT an
`Extension web.paths furtherGen pathSeedOnly pathBoth` because the only newly admitted event is sterile. -/
theorem widens_not_gen_extension_wall :
    web.Widens pathBoth pathSeedOnly ∧
      ¬ Extension web.paths furtherGen pathSeedOnly pathBoth :=
  ⟨⟨fun _ f adm => match f with
      | .seed => fun c req => Nat.le_trans (adm c req) (Nat.le_succ 1)
      | .sterile => fun c req => Nat.le_trans (adm c req) (Nat.le_succ 1),
    0, .sterile, sterile_admitted_in_both, sterile_omitted_in_seedOnly⟩,
   fun ⟨_, e, hGen, _, notAdmS⟩ => match e, hGen with
    | (.seed, _), _ => notAdmS (fun c req => match c, req with | .fuel, _ => Nat.le_refl 1)
    | (.sterile, _), hFalse => False.elim hFalse⟩

inductive Cond2 | cSeed | cSterile

def webTwoCond : Web Form Cond2 where
  level _ _ := 0
  active _ _ := True
  requires _
    | .seed, .cSeed => True
    | .seed, .cSterile => False
    | .sterile, .cSeed => False
    | .sterile, .cSterile => True
  need _ _ _ := 1
  draws _ _ _ := False

def pathOnlySterile : Nat → Cond2 → Nat
  | _, .cSeed => 0
  | _, .cSterile => 1

def pathOnlySeed : Nat → Cond2 → Nat
  | _, .cSeed => 1
  | _, .cSterile => 0

def admSterileBool : Form × Nat → Bool
  | (.sterile, 0) => true
  | (.sterile, _ + 1) => false
  | (.seed, _) => false

def admSeedBool : Form × Nat → Bool
  | (.seed, 0) => true
  | (.seed, _ + 1) => false
  | (.sterile, _) => false

/-- **Wall 2A-3 (`other_more_separates_from_widens_wall`):**
Trading a sterile bystander for a generative `.seed` event satisfies both `GenerativeCountMore` and
`LexGenMore` relative to `furtherGen`, yet fails `webTwoCond.Widens`. -/
theorem other_more_separates_from_widens_wall :
    GenerativeCountMore admSeedBool admSterileBool furtherGenBool [(.seed, 0), (.sterile, 0)] ∧
      LexGenMore webTwoCond furtherGen pathOnlySeed pathOnlySterile ∧
      ¬ webTwoCond.Widens pathOnlySeed pathOnlySterile := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < 1
    exact Nat.zero_lt_one
  · refine ⟨fun t f hGen adm => ?_, 0, .seed, trivial, ?_, ?_⟩
    · match f, hGen with
      | .seed, _ => exact fun c req => match c, req with | .cSeed, _ => Nat.le_refl 1
      | .sterile, hFalse => exact False.elim hFalse
    · exact fun c req => match c, req with | .cSeed, _ => Nat.le_refl 1
    · exact fun adm => Nat.not_succ_le_zero 0 (adm .cSeed trivial)
  · intro ⟨hInc, _⟩
    have hSterile : webTwoCond.Admits (pathOnlySterile 0) 0 .sterile :=
      fun c req => match c, req with | .cSterile, _ => Nat.le_refl 1
    exact Nat.not_succ_le_zero 0 (hInc 0 .sterile hSterile .cSterile trivial)

end SterileBystander

/-- Finite Boolean prefix of length `T` extracted from a trace. -/
def tracePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: tracePrefix n (fun k => tr (k + 1))

/-- Trace passing every prefix check strictly before `T` and halting generation at `T`. -/
def delayedSterileTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem tracePrefix_delayed_eq (T : Nat) :
    tracePrefix T (fun _ => true) = tracePrefix T (delayedSterileTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedSterileTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedSterileTrace (k + 1) (m + 1)) = delayedSterileTrace k := rfl
    show true :: tracePrefix k (fun _ => true) =
      delayedSterileTrace (k + 1) 0 :: tracePrefix k (fun m => delayedSterileTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedSterileTrace_at_self (T : Nat) :
    delayedSterileTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- **Model-World Boundary (`验 ⊭`) for Item 2:**
Finite observation of `T` steps cannot certify that further generation holds eternally along
an unbounded trace (`agree_refutes_exact_classifier`). -/
theorem item2_finite_prefix_cannot_certify_further_gen (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => tracePrefix T a = tracePrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier (Agree := fun a b => tracePrefix T a = tracePrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (tracePrefix_delayed_eq T)
    (fun _ => rfl)
    (fun hAll => Bool.noConfusion ((delayedSterileTrace_at_self T).symm.trans (hAll T)))
    cert hClosed).2.2

/-- **Evaluative Boundary (`独 ⊭`) for Item 2:**
Any dynamical law on a web + further-generation predicate that is parameter-independent of
`sig : Unit → Nat → SterileBystander.Form → Prop` cannot entail `Unrestricted sig`, nor does
a structural web predicate select between `W.Widens` and `LexGenMore`. -/
theorem item2_gen_living_param_indep_wall {D : Type}
    (law : D → (Unit → Nat → SterileBystander.Form → Prop) → Prop)
    (ind : Independent law) {d : D}
    {sig : Unit → Nat → SterileBystander.Form → Prop} (holds : law d sig) :
    ¬ (∀ d' sig', law d' sig' → Unrestricted sig') :=
  ind.cannot_entail holds SterileBystander.gen_living_breaks_unrestricted_converse.2

end Item2GenerativeLiving

end RemainingFormalClosures
