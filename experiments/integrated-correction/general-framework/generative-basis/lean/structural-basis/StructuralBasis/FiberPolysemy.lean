import Becoming.Kernel.Modal

/-!
# `(字, 位)` Fiber Polysemy & `当` Same-Slot FW2 Leak (`StructuralBasis.FiberPolysemy`)

P2-1 `Init`-only, `0`-axiom (`[]`), `0`-sorry formalization bridging directly to
`Becoming.Kernel.Modal.exactSummary_iff_fibers`:
1. **§1. `(字, 位)` Disjointness ⇔ Lossless Polysemy (`slotDisjoint_iff_lossless_polysemy`):**
   Formalizes `SlotDisjoint` (no two contextually distinct senses share a `(Glyph, Slot)` pair,
   corresponding to `FPC1` fiber independence) and proves it is equivalent to
   `LosslessPolysemy` (`ExactSummary live surfaceSlot`) via `exactSummary_iff_fibers`.
2. **§2. Lawful Polysemy Witness (`lawful_slot_polysemy_witness`):**
   Demonstrates that ONE glyph with distinct `(字, 位)` slots achieves lossless decoding.
3. **§3. Explicit Finite Witness for `当` (`same_slot_clique_causes_fw2_leak`):**
   Conflating `当[↔]`, `当[now]`, and `当[O]` into one `(当, pure_grammar)` slot creates a
   same-slot confusion clique that breaks `SlotDisjoint`, destroys `LosslessPolysemy`, and
   induces a Firewall-2 leak (`agree_refutes_closed_cert` + `ParamIndep`).
4. **§4. Split Resolution (`dang_split_restores_lossless_and_fw2`):**
   Splitting `当` into `即(↔)`, `今(now)`, and isolated `应(O)` restores `SlotDisjoint`,
   `LosslessPolysemy`, and Firewall-2 isolation.

All authored declarations use strictly `0` axioms (`[]`).
-/

namespace StructuralBasis

namespace FiberPolysemy

open Becoming
open Becoming.Kernel.Modal

universe u v w z

/-! ## §1. `(字, 位)` Fiber Disjointness & Lossless Polysemy -/

/-- `(字, 位)` slot disjointness: whenever two occurrences `s, t : S` map to the same
`(Glyph, Slot)` pair under `surfaceSlot`, they agree in every semantic context `c : C`. -/
def SlotDisjoint {C : Type u} {S : Type v} {G : Type w} {Slot : Type z}
    (live : C → S → Prop) (surfaceSlot : S → G × Slot) : Prop :=
  ∀ s t, surfaceSlot s = surfaceSlot t → ContextEq live s t

/-- Lossless polysemy decoding: a context-indexed decoder `decode : C → (G × Slot) → Prop`
recovers `live c s` exactly from `surfaceSlot s`. -/
def LosslessPolysemy {C : Type u} {S : Type v} {G : Type w} {Slot : Type z}
    (live : C → S → Prop) (surfaceSlot : S → G × Slot) : Prop :=
  ExactSummary live surfaceSlot

/-- **Core Bridge Theorem (`slotDisjoint_iff_lossless_polysemy`):**
A `(字, 位)` slot assignment supports lossless contextual decoding across all contexts `c : C`
iff every `(Glyph, Slot)` fiber preserves `ContextEq live` (via `exactSummary_iff_fibers`). -/
theorem slotDisjoint_iff_lossless_polysemy {C : Type u} {S : Type v} {G : Type w} {Slot : Type z}
    (live : C → S → Prop) (surfaceSlot : S → G × Slot) :
    SlotDisjoint live surfaceSlot ↔ LosslessPolysemy live surfaceSlot :=
  (exactSummary_iff_fibers live surfaceSlot).symm

/-- Closed-fiber equivalence via `exactSummary_iff_closed_fibers`. -/
theorem lossless_polysemy_iff_closed_fibers {C : Type u} {S : Type v} {G : Type w} {Slot : Type z}
    (live : C → S → Prop) (surfaceSlot : S → G × Slot) :
    LosslessPolysemy live surfaceSlot ↔
      ∀ c, Closed (fun s t => surfaceSlot s = surfaceSlot t) (live c) :=
  exactSummary_iff_closed_fibers live surfaceSlot

/-- A single same-slot confusion pair `(s, t)` (`surfaceSlot s = surfaceSlot t` with `¬ ContextEq live s t`)
refutes both `SlotDisjoint` and `LosslessPolysemy`. -/
theorem slotCollision_refutes_lossless_polysemy {C : Type u} {S : Type v} {G : Type w} {Slot : Type z}
    (live : C → S → Prop) (surfaceSlot : S → G × Slot) {s t : S}
    (hSame : surfaceSlot s = surfaceSlot t) (hSplit : ¬ ContextEq live s t) :
    ¬ SlotDisjoint live surfaceSlot ∧ ¬ LosslessPolysemy live surfaceSlot := by
  have hNotDisj : ¬ SlotDisjoint live surfaceSlot := fun hDisj => hSplit (hDisj s t hSame)
  exact ⟨hNotDisj, fun hLoss => hNotDisj ((slotDisjoint_iff_lossless_polysemy live surfaceSlot).mpr hLoss)⟩

/-! ## §2. Positive Witness: Lawful Multi-Slot Polysemy -/

/-- A single glyph (`以`) serving two disjoint syntactic slots (`causal` vs `instrumental`). -/
inductive YiGlyph where
  | yi

inductive YiSlot where
  | slotCausal
  | slotInstrumental

inductive YiOcc where
  | occCausal
  | occInstrumental

def yiSurface : YiOcc → YiGlyph × YiSlot
  | .occCausal => (.yi, .slotCausal)
  | .occInstrumental => (.yi, .slotInstrumental)

def yiLive : YiSlot → YiOcc → Prop
  | .slotCausal, .occCausal => True
  | .slotCausal, .occInstrumental => False
  | .slotInstrumental, .occCausal => False
  | .slotInstrumental, .occInstrumental => True

/-- **Lawful Polysemy Witness (`lawful_slot_polysemy_witness`):**
One glyph (`以`) with disjoint slots achieves `SlotDisjoint` and `LosslessPolysemy`. -/
theorem lawful_slot_polysemy_witness :
    SlotDisjoint yiLive yiSurface ∧ LosslessPolysemy yiLive yiSurface := by
  have hDisj : SlotDisjoint yiLive yiSurface := by
    intro s t hSame c
    cases s <;> cases t <;> first | exact Iff.rfl | exact False.elim (nomatch hSame)
  exact ⟨hDisj, (slotDisjoint_iff_lossless_polysemy yiLive yiSurface).mp hDisj⟩

/-! ## §3. Explicit Finite Witness for `当` (`same_slot_clique_causes_fw2_leak`) -/

/-- The three distinct semantic roles conflated on `当` in unsplit `pure_grammar`. -/
inductive DangOcc where
  | s1Iff    -- 当[↔]: Stratum-1 biconditional ("iff")
  | s1Now    -- 当[now]: Stratum-1 temporal index ("at present")
  | s3Ought  -- 当[O]: Stratum-3 normative obligation ("ought / should")

/-- Semantic contexts separating Stratum-1 biconditional, Stratum-1 present time, and Stratum-3 obligation. -/
inductive DangContext where
  | ctxIff
  | ctxNow
  | ctxOught

/-- Exact context satisfaction for `DangOcc` (exhaustive, zero wildcards). -/
def dangLive : DangContext → DangOcc → Prop
  | .ctxIff, .s1Iff => True
  | .ctxIff, .s1Now => False
  | .ctxIff, .s3Ought => False
  | .ctxNow, .s1Iff => False
  | .ctxNow, .s1Now => True
  | .ctxNow, .s3Ought => False
  | .ctxOught, .s1Iff => False
  | .ctxOught, .s1Now => False
  | .ctxOught, .s3Ought => True

/-- Surface glyph tag for `当` vs its clean split targets `即 / 今 / 应`. -/
inductive DangSurfaceGlyph where
  | dang -- 当 (conflated)
  | ji   -- 即 (↔)
  | jin  -- 今 (now)
  | ying -- 应 (O)

/-- Surface slot tag. -/
inductive SurfaceSlot where
  | pureGrammar
  | timeSlot
  | fw2Normative

/-- Conflated unsplit assignment: all three senses of `当` collapse into `(当, pureGrammar)`. -/
def dangConflatedSummary : DangOcc → DangSurfaceGlyph × SurfaceSlot
  | .s1Iff   => (.dang, .pureGrammar)
  | .s1Now   => (.dang, .pureGrammar)
  | .s3Ought => (.dang, .pureGrammar)

/-- Predicate marking Stratum-1 non-normative occurrences (excluding `s3Ought`). -/
def isStratum1Dang : DangOcc → Prop
  | .s1Iff => True
  | .s1Now => True
  | .s3Ought => False

/-- **Same-Slot Confusion Clique Causes Firewall-2 Leak (`same_slot_clique_causes_fw2_leak`):**
Conflating `当[↔]` (`s1Iff`) and `当[O]` (`s3Ought`) into `(当, pureGrammar)`:
1. Forms a same-slot clique (`dangConflatedSummary .s1Iff = dangConflatedSummary .s3Ought`);
2. Breaks `ContextEq dangLive .s1Iff .s3Ought`;
3. Breaks `SlotDisjoint dangLive dangConflatedSummary` and `LosslessPolysemy dangLive dangConflatedSummary`;
4. Breaks Firewall 2 via `agree_refutes_closed_cert`: any certificate closed under the conflated
   summary (`Closed (fun x y => dangConflatedSummary x = dangConflatedSummary y) cert`) either
   rejects legitimate Stratum-1 `当[↔]` or falsely accepts Stratum-3 `当[O]`, and cannot be both
   sound and complete for `isStratum1Dang`;
5. Combined with `ParamIndep`, any Stratum-1 surface law invariant under normative parameter `v : Bool`
   cannot certify `s3Ought` (`ParamIndep.cannot_entail`). -/
theorem same_slot_clique_causes_fw2_leak :
    (dangConflatedSummary .s1Iff = dangConflatedSummary .s3Ought) ∧
    (¬ ContextEq dangLive .s1Iff .s3Ought) ∧
    (¬ SlotDisjoint dangLive dangConflatedSummary) ∧
    (¬ LosslessPolysemy dangLive dangConflatedSummary) ∧
    (∀ cert : DangOcc → Prop,
      Closed (fun x y => dangConflatedSummary x = dangConflatedSummary y) cert →
      ((∀ u, cert u → isStratum1Dang u) → ¬ cert .s1Iff) ∧
      ((∀ u, isStratum1Dang u → cert u) → cert .s3Ought) ∧
      ¬ ((∀ u, isStratum1Dang u → cert u) ∧ (∀ u, cert u → isStratum1Dang u))) ∧
    (∀ (law : DangSurfaceGlyph × SurfaceSlot → Bool → Prop),
      ParamIndep law → law (.dang, .pureGrammar) true →
      ¬ (∀ d' v', law d' v' → v' = true)) := by
  have hSame : dangConflatedSummary .s1Iff = dangConflatedSummary .s3Ought := rfl
  have hNotCtx : ¬ ContextEq dangLive .s1Iff .s3Ought := by
    intro hEq
    have hO := (hEq .ctxOught).mpr trivial
    exact hO
  have hCol := slotCollision_refutes_lossless_polysemy dangLive dangConflatedSummary hSame hNotCtx
  refine ⟨hSame, hNotCtx, hCol.1, hCol.2, ?_, ?_⟩
  · intro cert hClosed
    exact agree_refutes_closed_cert
      (Agree := fun x y => dangConflatedSummary x = dangConflatedSummary y)
      (PropU := isStratum1Dang)
      (u₁ := .s1Iff) (u₂ := .s3Ought)
      rfl trivial (fun h => h) cert hClosed
  · intro law hInd hHolds
    exact hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)

/-! ## §4. Clean Split Resolution (`即 / 今 / 应`) -/

/-- Clean `(字, 位)` split for `当`: `当[↔] ↦ (即, pureGrammar)`, `当[now] ↦ (今, timeSlot)`,
`当[O] ↦ (应, fw2Normative)`. -/
def dangSplitSummary : DangOcc → DangSurfaceGlyph × SurfaceSlot
  | .s1Iff   => (.ji, .pureGrammar)
  | .s1Now   => (.jin, .timeSlot)
  | .s3Ought => (.ying, .fw2Normative)

/-- **Split Resolution Theorem (`dang_split_restores_lossless_and_fw2`):**
Splitting `当` into `(即, pureGrammar)`, `(今, timeSlot)`, and `(应, fw2Normative)` restores
`SlotDisjoint`, `LosslessPolysemy`, and clean Stratum-1 / Stratum-3 separation. -/
theorem dang_split_restores_lossless_and_fw2 :
    SlotDisjoint dangLive dangSplitSummary ∧
    LosslessPolysemy dangLive dangSplitSummary ∧
    (∃ cert : DangOcc → Prop,
      Closed (fun x y => dangSplitSummary x = dangSplitSummary y) cert ∧
      ∀ u, cert u ↔ isStratum1Dang u) := by
  have hDisj : SlotDisjoint dangLive dangSplitSummary := by
    intro s t hSame c
    cases s <;> cases t <;> first | exact Iff.rfl | exact False.elim (nomatch hSame)
  have hLoss : LosslessPolysemy dangLive dangSplitSummary :=
    (slotDisjoint_iff_lossless_polysemy dangLive dangSplitSummary).mp hDisj
  have hClosed : Closed (fun x y => dangSplitSummary x = dangSplitSummary y) isStratum1Dang := by
    intro x hx y hSame
    cases x <;> cases y <;> first | exact hx | exact False.elim (nomatch hSame)
  exact ⟨hDisj, hLoss, ⟨isStratum1Dang, hClosed, fun _ => Iff.rfl⟩⟩

end FiberPolysemy

end StructuralBasis
