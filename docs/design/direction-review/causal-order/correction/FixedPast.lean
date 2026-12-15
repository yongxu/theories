import FinitePart

/-!
# FixedPast: Common Input-Free Antecedents Across Parallel Continuation Vectors

This module packages runs under all inputs `m ∈ X` into the universal parallel
diagram `Trial R X := catalogue (allInputs R X)` and isolates the common fixed
past `Agreed R X`.

- `PendingInput D A` designates a downward-closed prefix `A` of `D` whose nodes
  contain no future open inputs (`D.op n ≠ none`).
- `Continues R D A a m` asserts that input `m` admits a full `pin R m`-run on
  `D` that preserves the already-fixed values `a` on `A`.
- `Agreed R X` concerns only common antecedents containing no future inputs:
  it is the union of all `PendingInput` prefixes of `Trial R X` on which every
  node's coordinate vector agrees across all `m ∈ X`.
- `past_maps` maps any well-founded open diagram `D` with a `PendingInput`
  prefix `A` continuing for every `m ∈ X` into `Trial R X`, sending `A` into
  `Agreed R X` with all coordinates equal to `a`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Handoff

open Intrinsic.Formation

universe u

variable {S M N : Type u} {P : S → Type u}

/-- A downward-closed prefix `A` of `D` containing no open-input (`none`) nodes. -/
def PendingInput (D : Diagram (OpenPorts P) N) (A : N → Prop) : Prop :=
  D.Closed A ∧ ∀ n, A n → D.op n ≠ none

/-- Input `m` admits a `pin R m`-run on `D` that agrees with the fixed past `a` on `A`. -/
def Continues (R : Law P M) (D : Diagram (OpenPorts P) N) (A : N → Prop) (a : N → M) (m : M) :
    Prop :=
  ∃ g, D.Runs (pin R m) g ∧ ∀ n, A n → g n = a n

/-- Universal parallel diagram packing runs for all inputs in `X` simultaneously. -/
abbrev Trial (R : Law P M) (X : M → Prop) :=
  catalogue (allInputs R X)

/-- A node of `Trial R X`: a certificate of `together R X` carrying an `X`-indexed value vector. -/
abbrev Point (R : Law P M) (X : M → Prop) :=
  Certificate (together R X)

/-- Common fixed past on `Trial R X`: `Agreed R X` concerns only common antecedents
without future open inputs (`PendingInput`), formed as the union of all such prefixes
on which every node takes the same value across all coordinates `i, j : {m // X m}`. -/
def Agreed (R : Law P M) (X : M → Prop) (c : Point R X) : Prop :=
  ∃ A, PendingInput (Trial R X) A ∧ (∀ d, A d → ∀ i j, d.1 i = d.1 j) ∧ A c

/-- The union `Agreed R X` of all agreeing input-free prefixes is itself a `PendingInput`
prefix of `Trial R X`. -/
theorem agreed_pending (R : Law P M) (X : M → Prop) :
    PendingInput (Trial R X) (Agreed R X) := by
  refine ⟨?_, ?_⟩
  · intro c hc i
    rcases hc with ⟨A, ⟨hclosed, hne⟩, heq, hAc⟩
    exact ⟨A, ⟨hclosed, hne⟩, heq, hclosed c hAc i⟩
  · intro c hc
    rcases hc with ⟨_, ⟨_, hne⟩, _, hAc⟩
    exact hne c hAc

/-- Every node in `Agreed R X` has equal coordinates across all inputs in `X`. -/
theorem agreed_eq {R : Law P M} {X : M → Prop} {c : Point R X}
    (h : Agreed R X c) (i j : {m // X m}) :
    c.1 i = c.1 j := by
  rcases h with ⟨_, _, heq, hc⟩
  exact heq c hc i j

/-- Projecting `Trial R X` onto coordinate `i : {m // X m}` yields a `pin R i.val`-run. -/
theorem trial_runs (R : Law P M) (X : M → Prop) (i : {m // X m}) :
    (Trial R X).Runs (pin R i.val) (fun c => c.1 i) :=
  fun c => catalogue_runs (allInputs R X) c i

/-- Any well-founded diagram `D` whose input-free prefix `A` (with fixed values `a`)
continues under every `m ∈ X` admits a wiring morphism `f : N → Point R X` into
`Trial R X` sending `A` into `Agreed R X` with every coordinate on `A` equal to `a`. -/
theorem past_maps {R : Law P M} {X : M → Prop} {D : Diagram (OpenPorts P) N}
    {A : N → Prop} {a : N → M}
    (hw : WellFounded D.Earlier) (ha : PendingInput D A)
    (h : ∀ m, X m → Continues R D A a m) :
    ∃ f : N → Point R X, D.Runs (Trial R X).incidence f ∧
      ∀ n, A n → Agreed R X (f n) ∧ ∀ i, (f n).1 i = a n := by
  rcases ha with ⟨hAclosed, hAne⟩
  let g : {m // X m} → N → M := fun i => Classical.choose (h i.val i.property)
  have hg_runs : ∀ i : {m // X m}, D.Runs (pin R i.val) (g i) :=
    fun i => (Classical.choose_spec (h i.val i.property)).1
  have hg_eq : ∀ (i : {m // X m}) (n : N), A n → g i n = a n :=
    fun i => (Classical.choose_spec (h i.val i.property)).2
  let x : N → ({m // X m} → M) := fun n i => g i n
  have hx : D.Runs (together R X) x := fun n i => hg_runs i n
  rcases lift_to_catalogue D hw hx with ⟨f, hproj, hinc⟩
  have hf : D.Runs (Trial R X).incidence f := hinc (allInputs R X)
  have hcoord : ∀ n, A n → ∀ i : {m // X m}, (f n).1 i = a n := fun n hn i =>
    (congrFun (hproj n) i).trans (hg_eq i n hn)
  let L : Point R X → Prop := fun c => ∃ n, A n ∧ f n = c
  have hLclosed : (Trial R X).Closed L := by
    rintro c ⟨n, hn, rfl⟩
    have e :
        (⟨D.op n, fun k => f (D.src n k)⟩ : Σ b, OpenPorts P b → Point R X) =
          ⟨(Trial R X).op (f n), (Trial R X).src (f n)⟩ :=
      hf n
    have hpre : ∀ k : OpenPorts P (D.op n), L (f (D.src n k)) :=
      fun k => ⟨D.src n k, hAclosed n hn k, rfl⟩
    exact (congrArg (fun z : Σ b, OpenPorts P b → Point R X => ∀ k, L (z.2 k)) e).mp hpre
  have hLne : ∀ c, L c → (Trial R X).op c ≠ none := by
    rintro c ⟨n, hn, rfl⟩
    have e :
        (⟨D.op n, fun k => f (D.src n k)⟩ : Σ b, OpenPorts P b → Point R X) =
          ⟨(Trial R X).op (f n), (Trial R X).src (f n)⟩ :=
      hf n
    have hop : D.op n = (Trial R X).op (f n) := congrArg Sigma.fst e
    exact fun hnone => hAne n hn (hop.trans hnone)
  have hLeq : ∀ d, L d → ∀ i j : {m // X m}, d.1 i = d.1 j := by
    rintro d ⟨n, hn, rfl⟩ i j
    exact (hcoord n hn i).trans (hcoord n hn j).symm
  exact ⟨f, hf, fun n hn => ⟨⟨L, ⟨hLclosed, hLne⟩, hLeq, ⟨n, hn, rfl⟩⟩, hcoord n hn⟩⟩

end Intrinsic.Repair.Handoff
