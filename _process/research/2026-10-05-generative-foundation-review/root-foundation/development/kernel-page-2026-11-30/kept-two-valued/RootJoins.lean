import Becoming.Prelude
import Becoming.Grammar
import Becoming.GrammarLaws
import GenerativeCore
import Becoming.CommonResponse
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched

/-!
# Fit check: two recognitions between the November kernel and the root (scratch, not a module of the package)

The count of 30 November found that no theorem of the five kernel files other than five bridges
reaches the grammar, and that the root theorem's notions (constancy `«有常»`, the core `«核»`) are
reached by no kernel law. This file writes down two places where they meet. Both are unfoldings:
each restates one notion as a case of another, needs no new idea and saves no proof. The head is
written after an independent read (Opus, read-only).

1. **Constancy is plain self-simulation: the case of the kernel's `VSimulation` in which the
   radius is ignored.** For a relation `R` read as a process with one unlabeled move (`relProc`),
   a class `E` is constant under `R` exactly when there is a `VSimulation` of that process by
   itself whose nearness is `E` at every radius (`constancy_iff_self_simulation`). Unfolded, the
   right side is `«有常之逐点»` with the structure's other fields unused: the gain is arbitrary
   and both monotonicity fields hold trivially, so everything the scale carries is thrown away.
   The kernel's notion is the more general one, graded by a radius; the root has its degenerate
   case. (`VSimulation` is not `LaxSim`, which `KERNEL.md` calls lax simulation.)
   * `constancy_along_traces`: one call of the kernel's `VSimulation.trace_sim`. From an `R`-path
     of length `n` from `s`, with `E s q`, there is an `R`-path of the same length from `q` to
     some `q'` alike to the end. A routine lifting, stated with `Trace` and lists; no law of
     constancy along `«及»` was found in the grammar by the reader.
   * `core_iff_self_simulation`: `«核»`'s definition with the first theorem rewritten under its
     `∃ S`. The symmetric thing is `S`.
   On main `VSimulation` is named in no file but `Kernel/Enriched.lean`; if this landed it would
   be its first instance. The lead was already written, as unchecked, in the kernel page draft.
2. **The home already has the second one.** `closed_fibres_iff_common_response`: a predicate is
   closed under "same summary" exactly when a response common over that reading exists for the
   requirement "the act is the predicate's truth value". This is the home's own lumping-law case,
   `«映应共应当且仅当同读同应»` (`Becoming.CommonResponse`), with `↔` in place of `=` on the acts,
   which avoids `propext`; chapter 08's "Sameness" row already ties that theorem to
   `Learning.goAlike_iff_lumped`. A direct proof from the definitions is about as short as the one
   here through `«共应当且仅当所闭之承遍»`. `exactSummary_iff_common_responses` is the same under
   `∀ c`, composed with the kernel's `exactSummary_iff_closed_fibers`.
   `Becoming.CommonResponse` is not a `Grammar*` module and itself imports `Becoming.Kernel.Modal`;
   chapter 08 gives the theorem's base as the root, which is a matter of vocabulary.

Not claimed: that either makes a kernel law *derived* in the 1 November record's sense; that the
kernel and the root are one thing; anything about simulation with a radius that does work.
-/

namespace Becoming.FitCheck.RootJoins

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w

/-! ## 1. Constancy as a self-simulation -/

/-- A relation as a process with one unlabeled move. -/
def relProc {α : Type u} (R : «际» α) : Process α Unit := ⟨fun x _ y => R x y⟩

/-- The self-simulation a constant class gives: nearness is the class at every radius. -/
def constantSim {V : Type v} (M : OrderedScale V) {α : Type u} {R E : «际» α}
    (h : «有常» R E) : VSimulation M (relProc R) (relProc R) where
  near := fun s q _ => E s q
  gain := fun r => r
  near_mono := fun _ hn => hn
  gain_mono := fun hr => hr
  step_sim := @fun s _ s' q _ hstep hnear =>
    match («有常之逐点» R E).mp h s q hnear s' hstep with
    | ⟨q', hr, he⟩ => ⟨(), q', hr, he⟩

/-- Constancy is exactly having a self-simulation whose nearness is the class at every radius. -/
theorem constancy_iff_self_simulation {V : Type v} (M : OrderedScale V) {α : Type u}
    (R E : «际» α) :
    «有常» R E ↔
      ∃ sim : VSimulation M (relProc R) (relProc R), ∀ s q r, sim.near s q r ↔ E s q :=
  ⟨fun h => ⟨constantSim M h, fun _ _ _ => Iff.rfl⟩,
   fun ⟨sim, hn⟩ => («有常之逐点» R E).mpr fun u u' he v hr =>
     match sim.step_sim (a := ()) hr ((hn u u' M.zero).mpr he) with
     | ⟨_, v', hr', hnear⟩ => ⟨v', hr', (hn v v' _).mp hnear⟩⟩

/-- A constant class is kept along every trace: one call of the kernel's `VSimulation.trace_sim`. -/
theorem constancy_along_traces {α : Type u} {R E : «际» α} (h : «有常» R E)
    {s s' : α} {as : List Unit} {q : α} (tr : Trace (relProc R) s as s') (he : E s q) :
    ∃ (bs : List Unit) (q' : α),
      bs.length = as.length ∧ Trace (relProc R) q bs q' ∧ E s' q' :=
  (constantSim natOrderedScale h).trace_sim (r := 0) tr he

/-- The core: related by a symmetric self-simulation inside the class. -/
theorem core_iff_self_simulation {V : Type v} (M : OrderedScale V) {α : Type u}
    (R E : «际» α) (x y : α) :
    «核» R E x y ↔
      ∃ S : «际» α, «则» S E ∧ «则» S («逆» S) ∧
        (∃ sim : VSimulation M (relProc R) (relProc R), ∀ s q r, sim.near s q r ↔ S s q) ∧ S x y :=
  ⟨fun ⟨S, hE, hs, hc, hxy⟩ => ⟨S, hE, hs, (constancy_iff_self_simulation M R S).mp hc, hxy⟩,
   fun ⟨S, hE, hs, hsim, hxy⟩ => ⟨S, hE, hs, (constancy_iff_self_simulation M R S).mpr hsim, hxy⟩⟩

/-! ## 2. The judge law as the common-response law -/

/-- Closed under "same summary" exactly when a response common over that reading exists for the
requirement "the act is the predicate's truth value". -/
theorem closed_fibres_iff_common_response {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) :
    Closed (fun s t : S => q s = q t) P ↔
      ∃ J, «共应» (fun s t : S => q s = q t) (fun (a : Prop) (s : S) => (a ↔ P s)) J :=
  have sym : «则» (fun s t : S => q s = q t) («逆» (fun s t : S => q s = q t)) :=
    fun _ _ e => e.symm
  ⟨fun hC =>
     («共应当且仅当所闭之承遍» (fun s t : S => q s = q t) (fun (a : Prop) (s : S) => (a ↔ P s))).mpr
       fun s => ⟨P s, fun t w =>
         ⟨fun hs => closed_closure hC hs w,
          fun ht => closed_closure hC ht («所闭之对称» sym s t w)⟩⟩,
   fun hJ x hx y e =>
     match («共应当且仅当所闭之承遍» (fun s t : S => q s = q t)
        (fun (a : Prop) (s : S) => (a ↔ P s))).mp hJ x with
     | ⟨_, held⟩ => (held y («缘在所闭» e)).mp ((held x («所闭之自反» _ x)).mpr hx)⟩

/-- The kernel's exact-summary law, restated: a summary is exact exactly when in every context a
common response exists for "the act is whether the state is live". -/
theorem exactSummary_iff_common_responses {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔
      ∀ c, ∃ J, «共应» (fun s t : S => q s = q t) (fun (a : Prop) (s : S) => (a ↔ live c s)) J :=
  (exactSummary_iff_closed_fibers live q).trans
    ⟨fun h c => (closed_fibres_iff_common_response q (live c)).mp (h c),
     fun h c => (closed_fibres_iff_common_response q (live c)).mpr (h c)⟩

end Becoming.FitCheck.RootJoins
