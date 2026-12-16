import FinitePart
import Splicing
import Substitution

/-!
# FiniteRange: Local Finite Candidate Ranges on Arbitrary Well-Founded Diagrams

Under `FinitePorts P` (each constructor has finitely many input ports) and
`FiniteOutputs R` (each fixed constructor and input tuple permits finitely many
outputs), every node with a well-founded predecessor cone (`Acc D.Earlier n`)
in an arbitrary (possibly uncountable) diagram admits a finite covering list of
all values it can take across all closed partial runs. No finiteness of the
diagram, carrier `V`, or constructor set `S` is assumed.

- `FiniteOutputs R` asserts pointwise finite branching of `R` at every fixed
  input tuple; `finiteOutputs_of_covered` derives it whenever the carrier `V`
  itself is finitely covered.
- `finitePorts_open` lifts `FinitePorts P` to `OpenPorts P`.
- `outputs_covered` deduces `Covered (D.outputs R)` for every closed diagram
  `D : Diagram P N` whose root has a well-founded predecessor cone
  `Acc D.Earlier D.root` (nodes unrelated to `D.root` need not be well-founded,
  though runs in `D.outputs R` still require whole-diagram feasibility).
- `partial_ranges` bounds every node of a well-founded open diagram
  `D : Diagram (OpenPorts P) N` uniformly across all closed subsets `A`,
  source values `y` in a finitely covered set `Y`, and partial runs
  `D.RunsOn (pin R y) A f`.
- `finite_closed_cover` extends any finite node list `l : List N` in a
  well-founded open diagram to a finitely covered downward-closed subset `A`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V N : Type u}

/-- Pointwise finite branching of a formation law: every constructor and fixed
input tuple permits only finitely many output values. -/
def FiniteOutputs (R : Law P V) : Prop :=
  ∀ a f, Covered (R a f)

/-- If the carrier `V` itself is finitely covered, every law on `V` has finite
outputs. -/
theorem finiteOutputs_of_covered {R : Law P V} (hv : Covered (fun _ : V => True)) :
    FiniteOutputs R := by
  rcases hv with ⟨l, hl⟩
  intro a f
  exact ⟨l, fun v _ => hl v trivial⟩

/-- Extending `P` with the portless open-input constructor `none` preserves
`FinitePorts`. -/
theorem finitePorts_open (hp : FinitePorts P) : FinitePorts (OpenPorts P) := by
  intro o
  cases o with
  | none => exact ⟨[], fun i => PEmpty.elim i⟩
  | some a => exact hp a

private noncomputable def enumFuncs {I V : Type u} (cand : I → List V) (f₀ : I → V) :
    List I → List (I → V)
  | [] => [f₀]
  | k :: ks =>
    (enumFuncs cand f₀ ks).flatMap (fun g =>
      (cand k).flatMap (fun x => [replace g k x]))

private theorem mem_enumFuncs {I V : Type u} (cand : I → List V) {f₀ : I → V}
    (hf₀ : ∀ i, f₀ i ∈ cand i) (l : List I) {f : I → V}
    (hdiff : ∀ i, i ∉ l → f i = f₀ i)
    (hmem : ∀ i, i ∈ l → f i ∈ cand i) :
    f ∈ enumFuncs cand f₀ l := by
  induction l generalizing f with
  | nil =>
    have hf : f = f₀ := funext fun i => hdiff i (fun h => by cases h)
    rw [hf]
    dsimp only [enumFuncs]
    exact List.Mem.head []
  | cons k ks ih =>
    let g : I → V := replace f k (f₀ k)
    have hg : g ∈ enumFuncs cand f₀ ks := by
      apply ih
      · intro i hi
        by_cases hik : i = k
        · rw [hik]
          exact replace_self f k (f₀ k)
        · rw [show g i = f i from replace_other f (f₀ k) hik]
          exact hdiff i (fun hm => by
            cases hm with
            | head => exact hik rfl
            | tail _ hks => exact hi hks)
      · intro i hi
        by_cases hik : i = k
        · rw [hik, show g k = f₀ k from replace_self f k (f₀ k)]
          exact hf₀ k
        · rw [show g i = f i from replace_other f (f₀ k) hik]
          exact hmem i (List.Mem.tail k hi)
    have hx : f k ∈ cand k := hmem k (List.Mem.head ks)
    have heq : replace g k (f k) = f := by
      funext i
      by_cases hik : i = k
      · rw [hik, replace_self]
      · rw [replace_other g (f k) hik]
        exact replace_other f (f₀ k) hik
    rw [← heq]
    dsimp only [enumFuncs]
    exact List.mem_flatMap.mpr ⟨g, hg, List.mem_flatMap.mpr ⟨f k, hx, List.Mem.head []⟩⟩

private theorem covered_funcs {I V : Type u} (hl : ∃ l : List I, ∀ i : I, i ∈ l)
    (cand : I → List V) :
    Covered (fun f : I → V => ∀ i, f i ∈ cand i) := by
  by_cases hex : ∃ f₀ : I → V, ∀ i, f₀ i ∈ cand i
  · rcases hex with ⟨f₀, hf₀⟩
    rcases hl with ⟨l, hcov⟩
    refine ⟨enumFuncs cand f₀ l, fun f hf => ?_⟩
    exact mem_enumFuncs cand hf₀ l
      (fun i hi => False.elim (hi (hcov i)))
      (fun i _ => hf i)
  · exact ⟨[], fun f hf => False.elim (hex ⟨f, hf⟩)⟩

private theorem covered_step {R : Law P V} (hp : FinitePorts P) (hr : FiniteOutputs R)
    (a : S) (cand : P a → List V) :
    ∃ l : List V, ∀ (g : P a → V), (∀ i, g i ∈ cand i) → ∀ v, R a g v → v ∈ l := by
  rcases covered_funcs (hp a) cand with ⟨fs, hfs⟩
  refine ⟨fs.flatMap (fun g => Classical.choose (hr a g)), ?_⟩
  intro g hg v hR
  exact List.mem_flatMap.mpr ⟨g, hfs g hg, Classical.choose_spec (hr a g) v hR⟩

/-- Every node with a well-founded predecessor cone admits a finite candidate
list covering its values across all downward-closed partial runs of `R`. -/
theorem partial_ranges_law {R : Law P V} (hp : FinitePorts P) (hr : FiniteOutputs R)
    (D : Diagram P N) (n : N) (hn : Acc D.Earlier n) :
    ∃ l : List V, ∀ (A : N → Prop), D.Closed A → A n → ∀ f, D.RunsOn R A f → f n ∈ l := by
  induction hn with
  | intro n _ ih =>
    let cand : P (D.op n) → List V := fun i => Classical.choose (ih (D.src n i) ⟨i, rfl⟩)
    have hcand : ∀ (i : P (D.op n)) (A : N → Prop), D.Closed A → A (D.src n i) →
        ∀ f, D.RunsOn R A f → f (D.src n i) ∈ cand i :=
      fun i => Classical.choose_spec (ih (D.src n i) ⟨i, rfl⟩)
    rcases covered_step hp hr (D.op n) cand with ⟨l, hl⟩
    refine ⟨l, fun A hcl hAn f hrun => ?_⟩
    exact hl (fun i => f (D.src n i))
      (fun i => hcand i A hcl (hcl n hAn i) f hrun)
      (f n) (hrun n hAn)

/-- Every closed diagram whose root has a well-founded predecessor cone
(`Acc D.Earlier D.root`), under a finitely-ported, finitely-branching law, has
a finitely covered root-output set (nodes unrelated to `D.root` need not be
well-founded, though runs in `D.outputs R` still require whole-diagram
feasibility). -/
theorem outputs_covered {R : Law P V} (hp : FinitePorts P) (hr : FiniteOutputs R)
    (D : Diagram P N) (hw : Acc D.Earlier D.root) : Covered (D.outputs R) := by
  rcases partial_ranges_law hp hr D D.root hw with ⟨l, hl⟩
  refine ⟨l, fun x hx => ?_⟩
  rcases hx with ⟨f, hf, rfl⟩
  exact hl (fun _ => True) (fun _ _ _ => trivial) trivial f (fun m _ => hf m)

private def openLaw (R : Law P V) (Y : V → Prop) : Law (OpenPorts P) V
  | none, _ => Y
  | some a, g => R a g

private theorem finiteOutputs_openLaw {R : Law P V} {Y : V → Prop}
    (hr : FiniteOutputs R) (hy : Covered Y) : FiniteOutputs (openLaw R Y) := by
  intro o g
  cases o with
  | none => exact hy
  | some a => exact hr a g

private theorem openLaw_of_pin {R : Law P V} {Y : V → Prop} {y : V} (hyy : Y y)
    {o : Option S} {g : OpenPorts P o → V} {x : V} (h : pin R y o g x) :
    openLaw R Y o g x := by
  cases o with
  | none =>
    change x = y at h
    change Y x
    rw [h]
    exact hyy
  | some a => exact h

/-- Uniform nodewise finite candidate lists for an arbitrary well-founded open
diagram across all downward-closed subsets `A`, source values `y` in a finitely
covered set `Y`, and partial runs `D.RunsOn (pin R y) A f`. -/
theorem partial_ranges {R : Law P V} {Y : V → Prop} (hp : FinitePorts P) (hr : FiniteOutputs R)
    (hy : Covered Y) (D : Diagram (OpenPorts P) N) (hw : WellFounded D.Earlier) :
    ∀ n, ∃ l : List V, ∀ (A : N → Prop), D.Closed A → A n → ∀ y, Y y →
      ∀ f, D.RunsOn (pin R y) A f → f n ∈ l := by
  intro n
  rcases partial_ranges_law (finitePorts_open hp) (finiteOutputs_openLaw hr hy) D n (hw.apply n) with ⟨l, hl⟩
  refine ⟨l, fun A hcl hAn y hyy f hrun => ?_⟩
  exact hl A hcl hAn f (fun m hAm => openLaw_of_pin hyy (hrun m hAm))

private theorem closed_list_node (hp : FinitePorts P) (D : Diagram P N)
    (hw : WellFounded D.Earlier) :
    ∀ n : N, ∃ L : List N, D.Closed (fun m => m ∈ L) ∧ n ∈ L := by
  intro n
  refine hw.induction (C := fun n => ∃ L : List N, D.Closed (fun m => m ∈ L) ∧ n ∈ L) n ?_
  intro n ih
  rcases hp (D.op n) with ⟨ports, hports⟩
  let sub : P (D.op n) → List N := fun i => Classical.choose (ih (D.src n i) ⟨i, rfl⟩)
  have hsub : ∀ i, D.Closed (fun m => m ∈ sub i) ∧ D.src n i ∈ sub i :=
    fun i => Classical.choose_spec (ih (D.src n i) ⟨i, rfl⟩)
  refine ⟨n :: ports.flatMap sub, ?_, List.Mem.head _⟩
  intro m hm
  cases hm with
  | head =>
    intro j
    exact List.Mem.tail n (List.mem_flatMap.mpr ⟨j, hports j, (hsub j).2⟩)
  | tail _ hflat =>
    intro j
    rcases List.mem_flatMap.mp hflat with ⟨i, hi, hmi⟩
    exact List.Mem.tail n (List.mem_flatMap.mpr ⟨i, hi, (hsub i).1 m hmi j⟩)

/-- Any finite list of nodes in a well-founded diagram with finite ports extends to a finitely covered downward-closed subset. -/
theorem finite_closed_cover_gen (hp : FinitePorts P) (D : Diagram P N)
    (hw : WellFounded D.Earlier) (l : List N) :
    ∃ A, D.Closed A ∧ Covered A ∧ ∀ n, n ∈ l → A n := by
  have hnode := closed_list_node hp D hw
  let sub : N → List N := fun n => Classical.choose (hnode n)
  have hsub : ∀ n, D.Closed (fun m => m ∈ sub n) ∧ n ∈ sub n :=
    fun n => Classical.choose_spec (hnode n)
  refine ⟨fun m => m ∈ l.flatMap sub, ?_, ⟨l.flatMap sub, fun _ hm => hm⟩, ?_⟩
  · intro m hm j
    rcases List.mem_flatMap.mp hm with ⟨n, hn, hmn⟩
    exact List.mem_flatMap.mpr ⟨n, hn, (hsub n).1 m hmn j⟩
  · intro n hn
    exact List.mem_flatMap.mpr ⟨n, hn, (hsub n).2⟩

/-- Every finite list of nodes in a well-founded open diagram with finite ports
is contained in a finitely covered downward-closed subset. -/
theorem finite_closed_cover (hp : FinitePorts P) (D : Diagram (OpenPorts P) N)
    (hw : WellFounded D.Earlier) (l : List N) :
    ∃ A, D.Closed A ∧ Covered A ∧ ∀ n, n ∈ l → A n :=
  finite_closed_cover_gen (finitePorts_open hp) D hw l

end Intrinsic.Formation
