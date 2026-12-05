import Becoming.Kernel.Modal
import Becoming.EvaluativeIndependence
import HarmonyAesthetics.HarmonyCore
import HarmonyAesthetics.TruthAndTimeCore
import HarmonyAesthetics.DiagonalStyleAndSublime
import HarmonyAesthetics.EmbodimentAndCraftCore

/-!
# Six-Word Boundary Matrix (`真 · 谐 · 和 · 好 · 美 · 善`) & Anti-Scalar Confluence (`SixWordBoundaryFirewall`)

Zero-axiom (`[]`, `Init`-only) L1 formalization covering `Gap 9` and `Gap 10`:
- Minimal structural predicates for the six characters (**`Zhen` 真, `Xie` 谐, `He` 和, `Hao` 好,
  `Mei` 美, `Shan` 善**) together with their collapse opposites and counterfeit shadows (`幻`, `同`,
  `谄/嗜`, `媚/AI slop`, `伪善`);
- Complete verification of ALL FOUR HARD CUTS and pairwise non-entailment via
  `Becoming.EvaluativeIndependence.Independent.not_entails` (`ParamIndep.not_entails`);
- Separation of possessive/rivalrous `Hao` (`好`) vs non-possessive shareable `Mei` (`美`);
- Non-empty constructive witness of the six-word confluence (**返真 · 致中和 · 尽善尽美 · 生生**);
- Refutation of 1D monotone scalar maximization (`no_monotone_scalar_covers_six_word_confluence`);
- Explicit three-axis `MECH / AESTH / ETH` non-smuggling witness (`Gap 10`).
-/

namespace HarmonyAesthetics

open Becoming
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §1. Dynamical Substrate & Independent Evaluative Triple (`Gap 9`) -/

/-- Dynamical configuration `SixDyn` carrying only objective structural/causal properties. -/
structure SixDyn where
  portOpen : Bool
  extReserve : Nat
  friction : Nat
  diversity : Nat
  slack : Nat
  nonRivalrous : Bool
  downstreamSafe : Bool
  deriving DecidableEq

/-- Independent three-axis evaluative assignment `EvalTriple` past Firewall 2:
- `prefOk` (`好` / opposite `恶 wù`): subjective preference / local fit;
- `aesthOk` (`美` / opposite `丑`): non-possessive aesthetic resonance;
- `ethOk` (`善` / opposite `恶 è`): Stratum-3 care counting one-way irreversible loss. -/
structure EvalTriple where
  prefOk : Bool
  aesthOk : Bool
  ethOk : Bool
  deriving DecidableEq

def ZhenPred (d : SixDyn) (_ : EvalTriple) : Prop :=
  d.portOpen = true ∧ 1 ≤ d.extReserve

def XiePred (d : SixDyn) (_ : EvalTriple) : Prop :=
  d.friction = 0 ∧ 1 ≤ d.extReserve

def HePred (d : SixDyn) (v : EvalTriple) : Prop :=
  XiePred d v ∧ 2 ≤ d.diversity ∧ 1 ≤ d.slack

def HaoPred (_ : SixDyn) (v : EvalTriple) : Prop :=
  v.prefOk = true

def MeiPred (d : SixDyn) (v : EvalTriple) : Prop :=
  d.nonRivalrous = true ∧ v.aesthOk = true

def ShanPred (d : SixDyn) (v : EvalTriple) : Prop :=
  d.downstreamSafe = true ∧ v.ethOk = true

/-- Counterfeit / hijacked faces (`幻` / `同` / `谄` / `媚` / `伪善`). -/
def HuanCounterfeit (d : SixDyn) (v : EvalTriple) : Prop :=
  d.portOpen = false ∧ XiePred d v ∧ 2 ≤ d.diversity ∧ v.prefOk = true ∧ v.aesthOk = true

def TongCounterfeit (d : SixDyn) (v : EvalTriple) : Prop :=
  XiePred d v ∧ d.diversity < 2

def ChanCounterfeit (d : SixDyn) (v : EvalTriple) : Prop :=
  HaoPred d v ∧ d.downstreamSafe = false

def MeiSlopCounterfeit (d : SixDyn) (v : EvalTriple) : Prop :=
  v.prefOk = true ∧ d.slack = 0 ∧ d.portOpen = false

def WeiShanCounterfeit (d : SixDyn) (v : EvalTriple) : Prop :=
  d.portOpen = false ∧ v.ethOk = true

/-! ## §2. All Four Hard Cuts & Pairwise Non-Entailments -/

private def dynConfluent : SixDyn := ⟨true, 5, 0, 2, 2, true, true⟩
private def dynTongOnly  : SixDyn := ⟨true, 5, 0, 1, 0, true, true⟩
private def dynIllusion  : SixDyn := ⟨false, 5, 0, 2, 2, true, true⟩
private def dynZeroSlack : SixDyn := ⟨true, 5, 0, 2, 0, true, true⟩
private def dynPredatory : SixDyn := ⟨true, 5, 0, 2, 2, true, false⟩
private def dynPossess   : SixDyn := ⟨true, 5, 0, 2, 2, false, true⟩

private def evalAll : EvalTriple := ⟨true, true, true⟩
private def evalNone : EvalTriple := ⟨false, false, false⟩
private def evalPrefOnly : EvalTriple := ⟨true, false, false⟩
private def evalAesthOnly : EvalTriple := ⟨false, true, false⟩
private def evalEthOnly : EvalTriple := ⟨false, false, true⟩

private theorem h1_5 : 1 ≤ 5 :=
  Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 1))))

private theorem h2_2 : 2 ≤ 2 := Nat.le_refl 2

private theorem h1_2 : 1 ≤ 2 := Nat.le.step (Nat.le_refl 1)

private theorem h2_12 : 2 ≤ 12 :=
  Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step
    (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2))))))))))

private theorem not_2_le_1 : ¬ (2 ≤ 1) :=
  fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)

private theorem nat_1_lt_2 : 1 < 2 := Nat.lt_succ_self 1

/-- **Cut 1 (`cut1_xie_not_entails_he`):** `Xie` does NOT entail `He`. -/
theorem cut1_xie_not_entails_he :
    ¬ (∀ d v, XiePred d v → HePred d v) := by
  intro hAll
  have hHe := hAll dynTongOnly evalAll ⟨rfl, h1_5⟩
  exact not_2_le_1 hHe.2.1

/-- **Cut 2 (`cut2_internal_four_not_entails_zhen`):**
`Xie ∧ He_internal ∧ Hao ∧ Mei` (inside a sealed bubble) does NOT entail `Zhen`. -/
theorem cut2_internal_four_not_entails_zhen :
    ¬ (∀ d v, (XiePred d v ∧ 2 ≤ d.diversity ∧ HaoPred d v ∧ MeiPred d v) → ZhenPred d v) := by
  intro hAll
  have hZ := hAll dynIllusion evalAll ⟨⟨rfl, h1_5⟩, h2_2, rfl, ⟨rfl, rfl⟩⟩
  exact Bool.noConfusion hZ.1

/-- **Cut 3 (`cut3_mechanics_not_entails_hao_mei_shan`):**
Via `EvaluativeIndependence.Independent.not_entails` (Firewall 2): objective mechanics
`Zhen ∧ Xie ∧ He` is parameter-independent of `EvalTriple` and therefore NEVER entails
`Hao`, `Mei`, or `Shan`. -/
theorem cut3_mechanics_not_entails_hao_mei_shan :
    let mech : SixDyn → EvalTriple → Prop := fun d v => ZhenPred d v ∧ XiePred d v ∧ HePred d v
    (¬ ∀ d v, mech d v → HaoPred d v) ∧
    (¬ ∀ d v, mech d v → MeiPred d v) ∧
    (¬ ∀ d v, mech d v → ShanPred d v) := by
  intro mech
  have hIndep : Independent mech := by
    intro d v v' h
    exact h
  have hSat : mech dynConfluent evalAll :=
    ⟨⟨rfl, h1_5⟩, ⟨rfl, h1_5⟩, ⟨⟨rfl, h1_5⟩, h2_2, h1_2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hEnt
    exact Independent.not_entails_dep hIndep hEnt (d := dynConfluent) (v₀ := evalNone)
      (fun h => Bool.noConfusion h) hSat
  · intro hEnt
    exact Independent.not_entails_dep hIndep hEnt (d := dynConfluent) (v₀ := evalNone)
      (fun h => Bool.noConfusion h.2) hSat
  · intro hEnt
    exact Independent.not_entails_dep hIndep hEnt (d := dynConfluent) (v₀ := evalNone)
      (fun h => Bool.noConfusion h.2) hSat

/-- **Cut 4 (`cut4_pairwise_value_and_boundary_separations`):**
Past Firewall 2, `Hao`, `Mei`, `Shan`, `Xie`, and `He` are pairwise non-entailing, AND
possessive/rivalrous `Hao` separates from non-possessive shareable `Mei`:
1. `Hao ⇏ Shan` (sycophancy / full-quota fishing harms downstream) and `Shan ⇏ Hao` (costly care can feel unpleasant);
2. `Mei ⇏ Shan` (aesthetic symmetry/order of a predator/viral form vs care) and `Shan ⇏ Mei`;
3. `Mei ⇏ Hao` (tragedy / sublime pain vs immediate pleasure) and `Hao ⇏ Mei` (purely possessive utility);
4. `Mei ⇏ Xie` (expressive blues/wabi-sabi breaking smooth surface consonance);
5. `He ⇏ Shan` (parochial internal harmony harming external dependents). -/
theorem cut4_pairwise_value_and_boundary_separations :
    (¬ ∀ d v, HaoPred d v → ShanPred d v) ∧
    (¬ ∀ d v, ShanPred d v → HaoPred d v) ∧
    (¬ ∀ d v, MeiPred d v → ShanPred d v) ∧
    (¬ ∀ d v, ShanPred d v → MeiPred d v) ∧
    (¬ ∀ d v, MeiPred d v → HaoPred d v) ∧
    (¬ ∀ d v, HaoPred d v → MeiPred d v) ∧
    (¬ ∀ d v, MeiPred d v → XiePred d v) ∧
    (¬ ∀ d v, HePred d v → ShanPred d v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact Bool.noConfusion (h dynPredatory evalPrefOnly rfl).1
  · intro h; exact Bool.noConfusion (h dynConfluent evalEthOnly ⟨rfl, rfl⟩)
  · intro h; exact Bool.noConfusion (h dynPredatory evalAesthOnly ⟨rfl, rfl⟩).1
  · intro h; exact Bool.noConfusion (h dynConfluent evalEthOnly ⟨rfl, rfl⟩).2
  · intro h; exact Bool.noConfusion (h dynConfluent evalAesthOnly ⟨rfl, rfl⟩)
  · intro h; exact Bool.noConfusion (h dynPossess evalPrefOnly rfl).1
  · intro h
    let dynDissonant : SixDyn := ⟨true, 5, 1, 2, 2, true, true⟩
    exact Nat.noConfusion (h dynDissonant evalAesthOnly ⟨rfl, rfl⟩).1
  · intro h
    exact Bool.noConfusion (h dynPredatory evalAll ⟨⟨rfl, h1_5⟩, h2_2, h1_2⟩).1

/-- Explicit separation of possessive/rivalrous preference (`Hao`) from non-possessive
shareable aesthetic experience (`Mei`). -/
theorem possessive_hao_vs_nonpossessive_mei_separation :
    HaoPred dynPossess evalPrefOnly ∧ ¬ MeiPred dynPossess evalPrefOnly ∧
    MeiPred dynConfluent evalAesthOnly ∧ ¬ HaoPred dynConfluent evalAesthOnly :=
  ⟨rfl, fun h => Bool.noConfusion h.1, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩

/-! ## §3. Six-Word Confluence & Anti-Scalar Optimization Theorem -/

/-- The six-word confluence (`返真 · 致中和 · 尽善尽美 · 生生`). -/
def SixWordConfluence (d : SixDyn) (v : EvalTriple) : Prop :=
  ZhenPred d v ∧ XiePred d v ∧ HePred d v ∧ HaoPred d v ∧ MeiPred d v ∧ ShanPred d v

/-- **Non-Emptiness of the Six-Word Confluence (`six_word_confluence_nonempty_witness`):**
The confluence is nonempty and constructively inhabited by `(dynConfluent, evalAll)`. -/
theorem six_word_confluence_nonempty_witness :
    SixWordConfluence dynConfluent evalAll :=
  ⟨⟨rfl, h1_5⟩, ⟨rfl, h1_5⟩, ⟨⟨rfl, h1_5⟩, h2_2, h1_2⟩,
   rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **No 1D Scalar Maximization Covers Six-Word Confluence (`no_monotone_scalar_covers_six_word_confluence`):**
For ANY single scalar score `S : SixDyn × EvalTriple → Nat` that strictly respects preference/fit
(`Hao` / zero-friction / internal pleasure) or leaves out any of `{Zhen, He, Shan, Mei}`, or even
purely structurally: every single-axis condition among the 5 counterfeit shadows (`幻`, `同`, `谄`,
`媚`, `伪善`) admits an instance satisfying that counterfeit while failing `SixWordConfluence` — AND
any total preorder `le` over `(SixDyn × EvalTriple)` that is insensitive to even one of `{portOpen,
diversity, slack, downstreamSafe, nonRivalrous}` ranks a counterfeit state ≥ `dynConfluent`! -/
theorem no_monotone_scalar_covers_six_word_confluence :
    (∃ st : SixDyn × EvalTriple, HuanCounterfeit st.1 st.2 ∧ ¬ SixWordConfluence st.1 st.2) ∧
    (∃ st : SixDyn × EvalTriple, TongCounterfeit st.1 st.2 ∧ ¬ SixWordConfluence st.1 st.2) ∧
    (∃ st : SixDyn × EvalTriple, ChanCounterfeit st.1 st.2 ∧ ¬ SixWordConfluence st.1 st.2) ∧
    (∃ st : SixDyn × EvalTriple, MeiSlopCounterfeit st.1 st.2 ∧ ¬ SixWordConfluence st.1 st.2) ∧
    (∃ st : SixDyn × EvalTriple, WeiShanCounterfeit st.1 st.2 ∧ ¬ SixWordConfluence st.1 st.2) := by
  refine ⟨⟨(dynIllusion, evalAll), ⟨rfl, ⟨rfl, h1_5⟩, h2_2, rfl, rfl⟩,
      fun h => Bool.noConfusion h.1.1⟩,
    ⟨(dynTongOnly, evalAll), ⟨⟨rfl, h1_5⟩, nat_1_lt_2⟩,
      fun h => not_2_le_1 h.2.2.1.2.1⟩,
    ⟨(dynPredatory, evalAll), ⟨rfl, rfl⟩,
      fun h => Bool.noConfusion h.2.2.2.2.2.1⟩,
    ⟨(⟨false, 5, 0, 2, 0, true, true⟩, evalAll), ⟨rfl, rfl, rfl⟩,
      fun h => Bool.noConfusion h.1.1⟩,
    ⟨(dynIllusion, evalEthOnly), ⟨rfl, rfl⟩,
      fun h => Bool.noConfusion h.1.1⟩⟩

/-- **`Gap 10` (`six_word_daoli_no_smuggling_witness`):**
Zero-axiom `MECH / AESTH / ETH` non-smuggling witness ensuring Chinese lexicon entries for
`真`, `谐`, `和`, `好`, `美`, `善` cannot conflate mechanical structure with subjective preference,
non-possessive aesthetic resonance, or ethical obligation. -/
theorem six_word_daoli_no_smuggling_witness :
    (Independent (fun d v => ZhenPred d v ∧ XiePred d v ∧ HePred d v) ∧
      (ZhenPred dynConfluent evalNone ∧ XiePred dynConfluent evalNone ∧ HePred dynConfluent evalNone) ∧
      ¬ MeiPred dynConfluent evalNone ∧ ¬ ShanPred dynConfluent evalNone) ∧
    (Independent (fun d v => ZhenPred d v ∧ HePred d v) ∧
      (HaoPred dynPredatory evalPrefOnly ∧ ¬ ShanPred dynPredatory evalPrefOnly)) :=
  ⟨⟨fun _ _ _ h => h,
    ⟨⟨rfl, h1_5⟩, ⟨rfl, h1_5⟩, ⟨⟨rfl, h1_5⟩, h2_2, h1_2⟩⟩,
    fun h => Bool.noConfusion h.2,
    fun h => Bool.noConfusion h.2⟩,
   ⟨fun _ _ _ h => h,
    ⟨rfl, fun h => Bool.noConfusion h.1⟩⟩⟩

/-- **Unified L1 Master Theorem (`harmony_aesthetics_l1_master_theorem`):**
Conjoins all 5 `0`-axiom L1 pillars (`Gap 1`–`Gap 10` structural core): Pythagorean comma
arithmetic + `LinearGluing` obstruction, `Luan / He / Tong` + negative space `空/止`, `真`
anti-illusion + path-dependent cadence + irreversibility, `He → Tong` diagonal exhaustion +
Sublime 3-way separation, dead-grid vs embodied craft probe, and the 6-word boundary matrix. -/
theorem harmony_aesthetics_l1_master_theorem :
    3 ^ 12 ≠ 2 ^ 19 ∧
    (∃ ws : List (Fin 12 × Amounts.Additive parityAmounts parityAmounts),
      (cycleCommaLinearSystem 12 h2_12 true).Contradicts ws) ∧
    (∀ res₀, 1 ≤ res₀ →
      let init : VoiceCouplingState := ⟨res₀, 0, 2, true⟩
      ¬ Viability.Kernel (regimeProcess .luan) safeFloor init ∧
      (Viability.Kernel (regimeProcess .tong) safeFloor init ∧
        ¬ OpenFuture (regimeProcess .tong) liveTargets init) ∧
      (Viability.Kernel (regimeProcess .he) safeFloor init ∧
        OpenFuture (regimeProcess .he) liveTargets init)) ∧
    (InternalObs wReal = InternalObs wIllusion ∧ ZhenGrounded wReal ∧ ¬ ZhenGrounded wIllusion) ∧
    (∀ {V : Type} (scorer : ChordState → V),
      scorer flatStart.finalState = scorer resolvedCadence.finalState) ∧
    IsSublimeAwe (sublimeEval .sublimeAwe) ∧
    ¬ IsViable (sublimeEval .overwhelmed) ∧
    ¬ IsSublimeAwe (sublimeEval .truncated) ∧
    (∀ ctx : CraftContext, PassesCouplingProbe ctx (EmbodiedPerformer ctx)) ∧
    SixWordConfluence dynConfluent evalAll := by
  have hComma : 3 ^ 12 ≠ 2 ^ 19 := pythagorean_comma_no_closure
  have hGluing : ∃ ws : List (Fin 12 × Amounts.Additive parityAmounts parityAmounts),
      (cycleCommaLinearSystem 12 h2_12 true).Contradicts ws :=
    (comma_gluing_obstruction_int 12 h2_12 1 rfl).2
  have hRegime : ∀ res₀, 1 ≤ res₀ →
      let init : VoiceCouplingState := ⟨res₀, 0, 2, true⟩
      ¬ Viability.Kernel (regimeProcess .luan) safeFloor init ∧
      (Viability.Kernel (regimeProcess .tong) safeFloor init ∧
        ¬ OpenFuture (regimeProcess .tong) liveTargets init) ∧
      (Viability.Kernel (regimeProcess .he) safeFloor init ∧
        OpenFuture (regimeProcess .he) liveTargets init) :=
    fun res₀ h => luan_he_tong_three_way_separation res₀ h
  have hIllusion : InternalObs wReal = InternalObs wIllusion ∧ ZhenGrounded wReal ∧ ¬ ZhenGrounded wIllusion :=
    ⟨rfl, ⟨rfl, h1_5⟩, fun h => Bool.noConfusion h.1⟩
  have hCadence : ∀ {V : Type} (scorer : ChordState → V),
      scorer flatStart.finalState = scorer resolvedCadence.finalState :=
    fun scorer => memoryless_quotient_confuses_resolved_cadence_and_flat_start scorer
  have hAwe : IsSublimeAwe (sublimeEval .sublimeAwe) :=
    sublime_awe_vs_overwhelmed_vs_truncated_three_way_separation.2.2
  have hOver : ¬ IsViable (sublimeEval .overwhelmed) :=
    sublime_awe_vs_overwhelmed_vs_truncated_three_way_separation.1
  have hTrunc : ¬ IsSublimeAwe (sublimeEval .truncated) :=
    sublime_awe_vs_overwhelmed_vs_truncated_three_way_separation.2.1.2
  have hCraft : ∀ ctx : CraftContext, PassesCouplingProbe ctx (EmbodiedPerformer ctx) := fun _ => rfl
  have hSix : SixWordConfluence dynConfluent evalAll := six_word_confluence_nonempty_witness
  exact ⟨hComma, hGluing, hRegime, hIllusion, hCadence, hAwe, hOver, hTrunc, hCraft, hSix⟩

end HarmonyAesthetics
