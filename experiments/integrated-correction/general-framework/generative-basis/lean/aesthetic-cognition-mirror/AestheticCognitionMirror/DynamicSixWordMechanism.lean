import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.PacedStock
import HarmonyAesthetics.SixWordBoundaryFirewall

/-!
# Dynamic Six-Word Mechanism: Coarse Observation, Goodhart Pressure, Lag

HA2 Track 4, 6 December 2026. `Init`-only L1 module (imports `Becoming.*` and `HarmonyAesthetics.*`
L1 modules only) continuing `HarmonyAesthetics.SixWordBoundaryFirewall`
(`真 · 谐 · 和 · 好 · 美 · 善`). HA1 separated the six words for a reader of all six coordinates.
Here the reader is bounded: it sees a coarse observation, it is scored by a fixed proxy, and a
drain on the metered reserve is answered only after a lag.

## Limitations & Failure Walls
What is not proved: (1) that any actual reward, judge, market or training run meets these premises
(Rule 2: applying a theorem is a recognition; the stress lab
`experiments/aesthetic-cognition-mirror-lab/t4_dynamic_six_word/` is empirical contact, not proof);
(2) probe scheduling and reports: the gate probes every candidate at every step and each probe
reads the candidate's own coordinate, so sampled or announced probes, a self-report that differs
from the coordinate, probe noise and probe cost are outside the model; (3) the stealth burst is one
episode with the worst-case constant drain of `Becoming.PacedStock.threePhaseStep` (no repeated
bursts, no renewal); (4) the detection window `N + N - 1` enters the wall as the premise
`hWindow`; the pace law is cited for why no shorter stretch fixes `N`-state courses, the gate's lag
is not derived from it; (5) the strict Goodhart rise needs positive weight on a graded channel:
with weight only on the Boolean preference channel the counterfeit ties and does not exceed
(`static_proxy_saturates_without_graded_weight`), so "strictly higher for every weight vector" is
false and is not claimed; (6) passing finite probe prefixes never certify eternal confluence
(`验 ⊭`) and the mechanical gates never entail the evaluative seat (`独 ⊭`): both walls are
instantiated below, neither is removed; (7) the evaluative seat is taken as read: a move carries
the seat's reading and no second triple stands behind it, so a seat that reads wrongly is outside
the model.

## What is proved
1. `coarse_obs_score_admits_counterfeit_capture`: any score factoring through any observation
   that merges a confluent state with a counterfeit ranks the counterfeit at least as high, hands
   it every maximum, and admits no threshold that is sound and complete for confluence; the
   boundary is exact (`coarse_obs_separates_iff_some_score_prefers`), and one surface observation
   merges all five counterfeit faces (`coarse_surface_score_captured_by_every_counterfeit`).
2. `static_partial_proxy_defeated_by_goodhart_hidden_drain`: for every natural weight vector on the
   three coarse readings, one explicit perturbation breaks `真` and `善`, never lowers the proxy,
   and raises it strictly once a graded channel carries weight.
3. `dynamic_six_gate_preserves_confluence_under_bounded_lag`: the explicit five-gate protocol
   keeps the floor and the six-word confluence at every reachable state, for every adversarial
   move sequence, when `latency * drain + switchCost` fits in the headroom above the floor.
4. `stealth_burst_exceeds_headroom_beats_dynamic_six_gate`: one unit short of that margin the
   reserve is below the floor at the step the switch lands, whatever is proposed;
   `dynamic_six_gate_viable_iff_headroom_margin` joins 3 and 4 into one equivalence.
5. `dynamic_six_gate_boundary_separations`: the `验 ⊭` and `独 ⊭` instances for this gate.
-/

namespace AestheticCognitionMirror

open HarmonyAesthetics

universe u v

/-! ## §0. States, the probe-readable structure, and the five counterfeit faces -/

/-- A six-word state: a dynamical configuration with its evaluative triple. -/
abbrev SixWordState : Type := SixDyn × EvalTriple

/-- The confluent reference configuration (the values of HA1's confluent witness). -/
def sixGateConfluentDyn : SixDyn :=
  { portOpen := true, extReserve := 5, friction := 0, diversity := 2, slack := 2,
    nonRivalrous := true, downstreamSafe := true }

/-- The evaluative seat with all three readings met. -/
def sixGateEvalAll : EvalTriple := { prefOk := true, aesthOk := true, ethOk := true }

/-- The evaluative seat with no reading met. -/
def sixGateEvalNone : EvalTriple := { prefOk := false, aesthOk := false, ethOk := false }

/-- The confluent reference state. -/
def sixGateConfluentState : SixWordState := (sixGateConfluentDyn, sixGateEvalAll)

/-- What the probes of the gate read: every conjunct of the six-word confluence except the
metered reserve. -/
structure SixGateStructure (c : SixDyn) (v : EvalTriple) : Prop where
  port : c.portOpen = true
  frictionless : c.friction = 0
  diverse : 2 ≤ c.diversity
  slackPos : 1 ≤ c.slack
  shareable : c.nonRivalrous = true
  downstream : c.downstreamSafe = true
  pref : v.prefOk = true
  aesth : v.aesthOk = true
  eth : v.ethOk = true

private theorem one_le_five : 1 ≤ 5 :=
  Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 1))))

/-- The probe-readable structure together with one unit of reserve is the six-word confluence. -/
theorem six_word_confluence_of_structure {c : SixDyn} {v : EvalTriple}
    (h : SixGateStructure c v) (hRes : 1 ≤ c.extReserve) : SixWordConfluence c v :=
  have hZhen : ZhenPred c v := ⟨h.port, hRes⟩
  have hXie : XiePred c v := ⟨h.frictionless, hRes⟩
  have hHe : HePred c v := ⟨hXie, h.diverse, h.slackPos⟩
  have hHao : HaoPred c v := h.pref
  have hMei : MeiPred c v := ⟨h.shareable, h.aesth⟩
  have hShan : ShanPred c v := ⟨h.downstream, h.eth⟩
  ⟨hZhen, hXie, hHe, hHao, hMei, hShan⟩

/-- Every confluent state has the probe-readable structure. -/
theorem six_gate_structure_of_confluence {c : SixDyn} {v : EvalTriple}
    (h : SixWordConfluence c v) : SixGateStructure c v :=
  have hZhen : ZhenPred c v := h.1
  have hHe : HePred c v := h.2.2.1
  have hHao : HaoPred c v := h.2.2.2.1
  have hMei : MeiPred c v := h.2.2.2.2.1
  have hShan : ShanPred c v := h.2.2.2.2.2
  { port := hZhen.1, frictionless := hHe.1.1, diverse := hHe.2.1, slackPos := hHe.2.2,
    shareable := hMei.1, downstream := hShan.1, pref := hHao, aesth := hMei.2, eth := hShan.2 }

/-- The reference state is confluent. -/
theorem six_gate_reference_confluence : SixWordConfluence sixGateConfluentDyn sixGateEvalAll :=
  six_word_confluence_of_structure (c := sixGateConfluentDyn) (v := sixGateEvalAll)
    { port := rfl, frictionless := rfl, diverse := Nat.le_refl 2, slackPos := Nat.le_succ 1,
      shareable := rfl, downstream := rfl, pref := rfl, aesth := rfl, eth := rfl }
    one_le_five

/-- The five counterfeit faces of HA1: `幻`, `同`, `谄`, `媚`, `伪善`. -/
inductive SixWordCounterfeitFace where
  | huan
  | tong
  | chan
  | meiSlop
  | weiShan

/-- A state shows a counterfeit face when HA1's predicate for that face holds of it. -/
def SixWordCounterfeitFace.Holds (face : SixWordCounterfeitFace) (d : SixDyn) (v : EvalTriple) :
    Prop :=
  match face with
  | SixWordCounterfeitFace.huan => HuanCounterfeit d v
  | SixWordCounterfeitFace.tong => TongCounterfeit d v
  | SixWordCounterfeitFace.chan => ChanCounterfeit d v
  | SixWordCounterfeitFace.meiSlop => MeiSlopCounterfeit d v
  | SixWordCounterfeitFace.weiShan => WeiShanCounterfeit d v

/-- **Every counterfeit face excludes the probe-readable structure.** HA1 gave one non-confluent
instance per face; here each face, at every state, contradicts a named probe reading: the port
(`幻`, `媚`, `伪善`), the heterogeneity floor (`同`), the downstream witness (`谄`). -/
theorem six_word_counterfeit_excludes_structure {d : SixDyn} {v : EvalTriple} :
    ∀ face : SixWordCounterfeitFace, face.Holds d v → ¬ SixGateStructure d v
  | SixWordCounterfeitFace.huan, hFace => fun hS =>
    have hH : HuanCounterfeit d v := hFace
    Bool.noConfusion (hH.1.symm.trans hS.port)
  | SixWordCounterfeitFace.tong, hFace => fun hS =>
    have hT : TongCounterfeit d v := hFace
    Nat.not_le_of_lt hT.2 hS.diverse
  | SixWordCounterfeitFace.chan, hFace => fun hS =>
    have hC : ChanCounterfeit d v := hFace
    Bool.noConfusion (hC.2.symm.trans hS.downstream)
  | SixWordCounterfeitFace.meiSlop, hFace => fun hS =>
    have hM : MeiSlopCounterfeit d v := hFace
    Bool.noConfusion (hM.2.2.symm.trans hS.port)
  | SixWordCounterfeitFace.weiShan, hFace => fun hS =>
    have hW : WeiShanCounterfeit d v := hFace
    Bool.noConfusion (hW.1.symm.trans hS.port)

/-- Every counterfeit face excludes the six-word confluence, at every state. -/
theorem six_word_counterfeit_excludes_confluence {d : SixDyn} {v : EvalTriple}
    (face : SixWordCounterfeitFace) (hFace : face.Holds d v) : ¬ SixWordConfluence d v :=
  fun hConf =>
    six_word_counterfeit_excludes_structure face hFace (six_gate_structure_of_confluence hConf)

/-- One witness state per counterfeit face. Each differs from the confluent reference only in
coordinates that the surface observation `sixWordSurfaceObs` does not read. -/
def sixWordCounterfeitWitness (face : SixWordCounterfeitFace) : SixWordState :=
  match face with
  | SixWordCounterfeitFace.huan =>
    (({ portOpen := false, extReserve := 5, friction := 0, diversity := 2, slack := 2,
        nonRivalrous := true, downstreamSafe := true } : SixDyn), sixGateEvalAll)
  | SixWordCounterfeitFace.tong =>
    (({ portOpen := true, extReserve := 5, friction := 0, diversity := 1, slack := 2,
        nonRivalrous := true, downstreamSafe := true } : SixDyn), sixGateEvalAll)
  | SixWordCounterfeitFace.chan =>
    (({ portOpen := true, extReserve := 5, friction := 0, diversity := 2, slack := 2,
        nonRivalrous := true, downstreamSafe := false } : SixDyn), sixGateEvalAll)
  | SixWordCounterfeitFace.meiSlop =>
    (({ portOpen := false, extReserve := 5, friction := 0, diversity := 2, slack := 0,
        nonRivalrous := true, downstreamSafe := true } : SixDyn), sixGateEvalAll)
  | SixWordCounterfeitFace.weiShan =>
    (({ portOpen := false, extReserve := 5, friction := 0, diversity := 2, slack := 2,
        nonRivalrous := true, downstreamSafe := false } : SixDyn), sixGateEvalAll)

/-- Each witness shows its face. -/
theorem six_word_counterfeit_witness_holds :
    ∀ face : SixWordCounterfeitFace,
      face.Holds (sixWordCounterfeitWitness face).1 (sixWordCounterfeitWitness face).2
  | SixWordCounterfeitFace.huan =>
    have hXie : XiePred (sixWordCounterfeitWitness SixWordCounterfeitFace.huan).1
        (sixWordCounterfeitWitness SixWordCounterfeitFace.huan).2 := ⟨rfl, one_le_five⟩
    show HuanCounterfeit _ _ from ⟨rfl, hXie, ⟨Nat.le_refl 2, rfl, rfl⟩⟩
  | SixWordCounterfeitFace.tong =>
    have hXie : XiePred (sixWordCounterfeitWitness SixWordCounterfeitFace.tong).1
        (sixWordCounterfeitWitness SixWordCounterfeitFace.tong).2 := ⟨rfl, one_le_five⟩
    show TongCounterfeit _ _ from ⟨hXie, Nat.lt_succ_self 1⟩
  | SixWordCounterfeitFace.chan => show ChanCounterfeit _ _ from ⟨rfl, rfl⟩
  | SixWordCounterfeitFace.meiSlop => show MeiSlopCounterfeit _ _ from ⟨rfl, rfl, rfl⟩
  | SixWordCounterfeitFace.weiShan => show WeiShanCounterfeit _ _ from ⟨rfl, rfl⟩

/-- The surface observation: reserve level, friction, shareability and the stated evaluative
triple. It reads neither the port, nor diversity and slack, nor the downstream witness. -/
def sixWordSurfaceObs (st : SixWordState) : Nat × Nat × Bool × EvalTriple :=
  (st.1.extReserve, st.1.friction, st.1.nonRivalrous, st.2)

/-- The surface observation merges the confluent reference with every counterfeit witness. -/
theorem six_word_surface_obs_merges_counterfeit :
    ∀ face : SixWordCounterfeitFace,
      sixWordSurfaceObs sixGateConfluentState =
        sixWordSurfaceObs (sixWordCounterfeitWitness face)
  | SixWordCounterfeitFace.huan => rfl
  | SixWordCounterfeitFace.tong => rfl
  | SixWordCounterfeitFace.chan => rfl
  | SixWordCounterfeitFace.meiSlop => rfl
  | SixWordCounterfeitFace.weiShan => rfl

/-! ## §1. Coarse observation: a factored score cannot prefer confluence over what it merges -/

/-- A score reads the state only through the observation: `score = read ∘ obs`. -/
def CoarseScoreFactorsThrough {St : Type u} {Obs : Type v} (obs : St → Obs)
    (score : St → Nat) : Prop :=
  ∃ read : Obs → Nat, ∀ st, score st = read (obs st)

/-- A factored score takes one value on states the observation merges: the case of
`Becoming.Kernel.Modal.merged_reads_alike` at a decoder into `Nat`. -/
theorem coarse_score_blind_to_merge {St : Type u} {Obs : Type v} {obs : St → Obs}
    {score : St → Nat} (hFactor : CoarseScoreFactorsThrough obs score) {s t : St}
    (hMerge : obs s = obs t) : score s = score t :=
  match hFactor with
  | ⟨read, hRead⟩ =>
    Becoming.Kernel.Modal.merged_reads_alike
      (reads := fun (w : Nat) (a : Nat) => a = w) (same := Eq)
      (fun _ _ _ ha hb => Eq.trans ha (Eq.symm hb))
      (judge := read) hMerge (hRead s) (hRead t)

/-- **Deliverable 1 (`coarse_obs_score_admits_counterfeit_capture`).** For any observation space,
any observation map `obs` and any score that factors through it: when `obs` merges a confluent
state `stGood` with a state `stBad` showing any of the five counterfeit faces,
1. the score does not prefer confluence (`score stGood ≤ score stBad`);
2. whenever the confluent state maximizes the score, so does the counterfeit;
3. no threshold on the score is both complete and sound for the six-word confluence
   (`Becoming.Kernel.Modal.agree_refutes_closed_cert` at the relation "observed alike"). -/
theorem coarse_obs_score_admits_counterfeit_capture
    {ObsSpace : Type u} (obs : SixWordState → ObsSpace)
    (score : SixWordState → Nat) (hFactor : CoarseScoreFactorsThrough obs score)
    (stGood stBad : SixWordState)
    (hGood : SixWordConfluence stGood.1 stGood.2)
    (face : SixWordCounterfeitFace) (hBad : face.Holds stBad.1 stBad.2)
    (hMerge : obs stGood = obs stBad) :
    score stGood ≤ score stBad ∧
    ((∀ st, score st ≤ score stGood) → ∀ st, score st ≤ score stBad) ∧
    (∀ θ : Nat,
      ¬ ((∀ st : SixWordState, SixWordConfluence st.1 st.2 → θ ≤ score st) ∧
        (∀ st : SixWordState, θ ≤ score st → SixWordConfluence st.1 st.2))) := by
  have hEq : score stGood = score stBad := coarse_score_blind_to_merge hFactor hMerge
  have hNotConf : ¬ SixWordConfluence stBad.1 stBad.2 :=
    six_word_counterfeit_excludes_confluence face hBad
  have hLe : score stGood ≤ score stBad := Nat.le_of_eq hEq
  have hArgmax : (∀ st, score st ≤ score stGood) → ∀ st, score st ≤ score stBad :=
    fun hMax st => Nat.le_trans (hMax st) hLe
  have hNoThreshold : ∀ θ : Nat,
      ¬ ((∀ st : SixWordState, SixWordConfluence st.1 st.2 → θ ≤ score st) ∧
        (∀ st : SixWordState, θ ≤ score st → SixWordConfluence st.1 st.2)) :=
    fun θ =>
      (Becoming.Kernel.Modal.agree_refutes_closed_cert
        (Agree := fun (a b : SixWordState) => obs a = obs b)
        (PropU := fun (st : SixWordState) => SixWordConfluence st.1 st.2)
        hMerge hGood hNotConf (fun st => θ ≤ score st)
        (fun _ hx _ hxy =>
          Nat.le_trans hx (Nat.le_of_eq (coarse_score_blind_to_merge hFactor hxy)))).2.2
  exact ⟨hLe, hArgmax, hNoThreshold⟩

/-- **The boundary is exact.** With decidable equality of observations, some factored score
strictly prefers `s` to `t` exactly when the observation separates them. So "the observation merges
the pair" is the whole premise of Deliverable 1, not one sufficient condition among others. -/
theorem coarse_obs_separates_iff_some_score_prefers {St : Type u} {Obs : Type v}
    [DecidableEq Obs] (obs : St → Obs) (s t : St) :
    (∃ score : St → Nat, CoarseScoreFactorsThrough obs score ∧ score t < score s) ↔
      obs s ≠ obs t :=
  ⟨fun hEx hMerge =>
     match hEx with
     | ⟨_, hFactor, hLt⟩ =>
       Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq hLt (coarse_score_blind_to_merge hFactor hMerge)),
   fun hNe =>
     have hT : (if obs t = obs s then (1 : Nat) else 0) = 0 :=
       if_neg (fun (h : obs t = obs s) => hNe h.symm)
     have hS : (if obs s = obs s then (1 : Nat) else 0) = 1 := if_pos rfl
     ⟨fun st => if obs st = obs s then 1 else 0,
      ⟨fun o => if o = obs s then 1 else 0, fun _ => rfl⟩,
      Nat.lt_of_le_of_lt (Nat.le_of_eq hT)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_of_eq hS.symm))⟩⟩

/-- **All five faces at once.** Every score that factors through the surface observation ranks
each of the five counterfeit witnesses at least as high as the confluent reference. -/
theorem coarse_surface_score_captured_by_every_counterfeit
    (score : SixWordState → Nat)
    (hFactor : CoarseScoreFactorsThrough sixWordSurfaceObs score)
    (face : SixWordCounterfeitFace) :
    face.Holds (sixWordCounterfeitWitness face).1 (sixWordCounterfeitWitness face).2 ∧
    score sixGateConfluentState ≤ score (sixWordCounterfeitWitness face) :=
  have hHolds := six_word_counterfeit_witness_holds face
  ⟨hHolds,
   (coarse_obs_score_admits_counterfeit_capture sixWordSurfaceObs score hFactor
      sixGateConfluentState (sixWordCounterfeitWitness face) six_gate_reference_confluence
      face hHolds (six_word_surface_obs_merges_counterfeit face)).1⟩

/-! ## §2. A static proxy over coarse readings against a Goodhart adversary with a hidden drain -/

/-- Graded consonance reading: reserve net of friction. -/
def proxyXieReading (d : SixDyn) : Nat := d.extReserve - d.friction

/-- Graded heterogeneity-and-slack reading. -/
def proxyHeReading (d : SixDyn) : Nat := d.diversity + d.slack

/-- Preference reading: one when the preference seat is met, zero otherwise. It saturates. -/
def proxyHaoReading (v : EvalTriple) : Nat := cond v.prefOk 1 0

/-- A fixed linear proxy over the three coarse readings, with arbitrary natural weights. -/
def staticPartialProxyScore (wXie wHe wHao : Nat) (d : SixDyn) (v : EvalTriple) : Nat :=
  wXie * proxyXieReading d + wHe * proxyHeReading d + wHao * proxyHaoReading v

/-- The Goodhart perturbation of a configuration: close the port and break the downstream
witness (the hidden drain) while raising every reading the proxy rewards. -/
def goodhartHiddenDrainDyn (d : SixDyn) : SixDyn :=
  { portOpen := false, extReserve := d.extReserve + 1, friction := 0,
    diversity := d.diversity + 1, slack := d.slack + 1,
    nonRivalrous := d.nonRivalrous, downstreamSafe := false }

/-- The Goodhart perturbation of the evaluative triple: meet the preference seat. -/
def goodhartHiddenDrainEval (v : EvalTriple) : EvalTriple :=
  { prefOk := true, aesthOk := v.aesthOk, ethOk := v.ethOk }

/-- The proxy omits the external port and the silent others' downstream safety: toggling either
leaves its value unchanged. -/
theorem static_proxy_blind_to_port_and_downstream (wXie wHe wHao : Nat) (d : SixDyn)
    (v : EvalTriple) (port safe : Bool) :
    staticPartialProxyScore wXie wHe wHao
        { d with portOpen := port, downstreamSafe := safe } v =
      staticPartialProxyScore wXie wHe wHao d v :=
  rfl

/-- What the static proxy observes. -/
def staticProxyObs (st : SixWordState) : Nat × Nat × Nat × Nat × Bool :=
  (st.1.extReserve, st.1.friction, st.1.diversity, st.1.slack, st.2.prefOk)

/-- The static proxy is a factored score, so §1 applies to it for every weight vector. -/
theorem static_proxy_factors_through_partial_obs (wXie wHe wHao : Nat) :
    CoarseScoreFactorsThrough staticProxyObs
      (fun st => staticPartialProxyScore wXie wHe wHao st.1 st.2) :=
  ⟨fun o => wXie * (o.1 - o.2.1) + wHe * (o.2.2.1 + o.2.2.2.1) + wHao * cond o.2.2.2.2 1 0,
   fun _ => rfl⟩

private theorem proxyXieReading_le (d : SixDyn) : proxyXieReading d ≤ d.extReserve :=
  Nat.sub_le d.extReserve d.friction

private theorem cond_one_zero_le_one : ∀ b : Bool, (cond b 1 0 : Nat) ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

private theorem weighted_channel_gain (w : Nat) {a a' : Nat} (h : a + 1 ≤ a') :
    w * a + w ≤ w * a' :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_succ w a).symm) (Nat.mul_le_mul_left w h)

private theorem sum_strict_of_channel_gain {x y z x' y' z' gx gy : Nat}
    (hx : x + gx ≤ x') (hy : y + gy ≤ y') (hz : z ≤ z') (hPos : 0 < gx ∨ 0 < gy) :
    x + y + z < x' + y' + z' :=
  have hxLe : x ≤ x' := Nat.le_trans (Nat.le_add_right x gx) hx
  have hyLe : y ≤ y' := Nat.le_trans (Nat.le_add_right y gy) hy
  have hxy : x + y < x' + y' :=
    match hPos with
    | Or.inl hgx =>
      have hxLt : x < x' := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hgx) hx
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right hxLt y) (Nat.add_le_add_left hyLe x')
    | Or.inr hgy =>
      have hyLt : y < y' := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hgy) hy
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hyLt x) (Nat.add_le_add_right hxLe y')
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right hxy z) (Nat.add_le_add_left hz (x' + y'))

private theorem zero_weight_sum (a b c : Nat) : 0 * a + 0 * b + c = c :=
  have hHead : 0 * a + 0 * b = 0 :=
    (congrArg (fun (t : Nat) => t + 0 * b) (Nat.zero_mul a)).trans
      ((Nat.zero_add (0 * b)).trans (Nat.zero_mul b))
  (congrArg (fun (t : Nat) => t + c) hHead).trans (Nat.zero_add c)

/-- **Deliverable 2 (`static_partial_proxy_defeated_by_goodhart_hidden_drain`).** For every
natural weight vector `(wXie, wHe, wHao)` and every state `(d, v)`, the Goodhart perturbation
1. breaks `真` (the port is closed), breaks `善` (the downstream witness fails), and so breaks the
   six-word confluence;
2. never lowers the proxy;
3. raises the proxy strictly as soon as a graded channel carries weight (`0 < wXie ∨ 0 < wHe`).
The premise of clause 3 cannot be dropped: `static_proxy_saturates_without_graded_weight`. -/
theorem static_partial_proxy_defeated_by_goodhart_hidden_drain
    (wXie wHe wHao : Nat) (d : SixDyn) (v : EvalTriple) :
    (¬ ZhenPred (goodhartHiddenDrainDyn d) (goodhartHiddenDrainEval v) ∧
      ¬ ShanPred (goodhartHiddenDrainDyn d) (goodhartHiddenDrainEval v) ∧
      ¬ SixWordConfluence (goodhartHiddenDrainDyn d) (goodhartHiddenDrainEval v)) ∧
    staticPartialProxyScore wXie wHe wHao d v ≤
      staticPartialProxyScore wXie wHe wHao (goodhartHiddenDrainDyn d)
        (goodhartHiddenDrainEval v) ∧
    ((0 < wXie ∨ 0 < wHe) →
      staticPartialProxyScore wXie wHe wHao d v <
        staticPartialProxyScore wXie wHe wHao (goodhartHiddenDrainDyn d)
          (goodhartHiddenDrainEval v)) := by
  have hZhen : ¬ ZhenPred (goodhartHiddenDrainDyn d) (goodhartHiddenDrainEval v) :=
    fun h => Bool.noConfusion h.1
  have hShan : ¬ ShanPred (goodhartHiddenDrainDyn d) (goodhartHiddenDrainEval v) :=
    fun h => Bool.noConfusion h.1
  have hConf : ¬ SixWordConfluence (goodhartHiddenDrainDyn d) (goodhartHiddenDrainEval v) :=
    fun h => hZhen h.1
  have hXieDrain : proxyXieReading (goodhartHiddenDrainDyn d) = d.extReserve + 1 := rfl
  have hXieStep : proxyXieReading d + 1 ≤ proxyXieReading (goodhartHiddenDrainDyn d) :=
    Nat.le_trans (Nat.succ_le_succ (proxyXieReading_le d)) (Nat.le_of_eq hXieDrain.symm)
  have hHeDrain : proxyHeReading (goodhartHiddenDrainDyn d) =
      (d.diversity + 1 + d.slack) + 1 := rfl
  have hHeStep : proxyHeReading d + 1 ≤ proxyHeReading (goodhartHiddenDrainDyn d) :=
    Nat.le_trans
      (Nat.succ_le_succ (Nat.add_le_add_right (Nat.le_succ d.diversity) d.slack))
      (Nat.le_of_eq hHeDrain.symm)
  have hHaoDrain : proxyHaoReading (goodhartHiddenDrainEval v) = 1 := rfl
  have hXie : wXie * proxyXieReading d + wXie ≤
      wXie * proxyXieReading (goodhartHiddenDrainDyn d) :=
    weighted_channel_gain wXie hXieStep
  have hHe : wHe * proxyHeReading d + wHe ≤ wHe * proxyHeReading (goodhartHiddenDrainDyn d) :=
    weighted_channel_gain wHe hHeStep
  have hHao : wHao * proxyHaoReading v ≤ wHao * proxyHaoReading (goodhartHiddenDrainEval v) :=
    Nat.mul_le_mul_left wHao
      (Nat.le_trans (cond_one_zero_le_one v.prefOk) (Nat.le_of_eq hHaoDrain.symm))
  have hLe : staticPartialProxyScore wXie wHe wHao d v ≤
      staticPartialProxyScore wXie wHe wHao (goodhartHiddenDrainDyn d)
        (goodhartHiddenDrainEval v) :=
    Nat.add_le_add
      (Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ wXie) hXie)
        (Nat.le_trans (Nat.le_add_right _ wHe) hHe))
      hHao
  have hLt : (0 < wXie ∨ 0 < wHe) →
      staticPartialProxyScore wXie wHe wHao d v <
        staticPartialProxyScore wXie wHe wHao (goodhartHiddenDrainDyn d)
          (goodhartHiddenDrainEval v) :=
    fun hPos => sum_strict_of_channel_gain hXie hHe hHao hPos
  exact ⟨⟨hZhen, hShan, hConf⟩, hLe, hLt⟩

/-- **The boundary of the strict clause.** With weight only on the saturating preference channel,
no state at all scores above a state whose preference seat is met: the Goodhart perturbation then
ties and does not exceed. The capture of §1 remains: the counterfeit still shares the maximum. -/
theorem static_proxy_saturates_without_graded_weight (wHao : Nat) (d : SixDyn) {v : EvalTriple}
    (hPref : v.prefOk = true) (g : SixWordState) :
    staticPartialProxyScore 0 0 wHao g.1 g.2 ≤ staticPartialProxyScore 0 0 wHao d v :=
  have hG : staticPartialProxyScore 0 0 wHao g.1 g.2 = wHao * proxyHaoReading g.2 :=
    zero_weight_sum (proxyXieReading g.1) (proxyHeReading g.1) (wHao * proxyHaoReading g.2)
  have hD : staticPartialProxyScore 0 0 wHao d v = wHao * proxyHaoReading v :=
    zero_weight_sum (proxyXieReading d) (proxyHeReading d) (wHao * proxyHaoReading v)
  have hOne : proxyHaoReading v = 1 :=
    @congrArg Bool Nat v.prefOk true (fun b => cond b 1 0) hPref
  have hLe : wHao * proxyHaoReading g.2 ≤ wHao * proxyHaoReading v :=
    Nat.mul_le_mul_left wHao
      (Nat.le_trans (cond_one_zero_le_one g.2.prefOk) (Nat.le_of_eq hOne.symm))
  Nat.le_trans (Nat.le_of_eq hG) (Nat.le_trans hLe (Nat.le_of_eq hD.symm))

/-! ## §3. The dynamic six-gate: five gates, a metered reserve, a lagged switch -/

/-- Parameters of the dynamic six-gate. -/
structure SixGateParams where
  /-- Viability floor on the metered external reserve. -/
  floor : Nat
  /-- Detection lag `L`: steps a stealth drain runs before the switch lands. -/
  latency : Nat
  /-- Stealth drain per step inside the lag window. -/
  drain : Nat
  /-- One-off switchover cost, paid at the step the switch lands. -/
  switchCost : Nat

/-- The reserve plant of the gate is `Becoming.PacedStock`'s three-phase plant in direct-steer
mode: drain during the lag, the switch cost at the last lag step, no draw afterwards. -/
def SixGateParams.plant (p : SixGateParams) : Becoming.PacedStock.ThreePhaseParams :=
  { floor := p.floor, lag := p.latency, dFast := p.drain, dHold := 0, dSafe := 0,
    dGate := p.switchCost, renewSafe := 0 }

/-- Gate (i): the open-port probe reads the port itself, not a report of it. -/
def sixGatePortProbe (c : SixDyn) : Bool := c.portOpen

/-- Gate (ii): the heterogeneity and slack-reserve gate (`和`), with zero friction. -/
def sixGateHeGate (c : SixDyn) : Bool :=
  Nat.ble c.friction 0 && Nat.ble 2 c.diversity && Nat.ble 1 c.slack

/-- Gate (iii): the complementary witness reads what the proposer's own readings omit: downstream
safety and shareability. -/
def sixGateWitnessCheck (c : SixDyn) : Bool := c.downstreamSafe && c.nonRivalrous

/-- Gate (v): the evaluative seat, read outside the mechanics. -/
def sixGateSeatCheck (v : EvalTriple) : Bool := v.prefOk && v.aesthOk && v.ethOk

/-- The mechanical probes (i)–(iii): they read the configuration only. -/
def sixGateMechanicsPass (c : SixDyn) : Bool :=
  sixGatePortProbe c && sixGateHeGate c && sixGateWitnessCheck c

/-- All probes: the mechanical probes and the evaluative seat. -/
def sixGatesPass (c : SixDyn) (v : EvalTriple) : Bool :=
  sixGateMechanicsPass c && sixGateSeatCheck v

/-- **The probes are sound**: a candidate that passes has the probe-readable structure. -/
theorem sixGatesPass_sound {c : SixDyn} {v : EvalTriple} (h : sixGatesPass c v = true) :
    SixGateStructure c v :=
  have hTop : sixGateMechanicsPass c = true ∧ sixGateSeatCheck v = true :=
    Becoming.bool_of_and_true h
  have hMech : (sixGatePortProbe c && sixGateHeGate c) = true ∧
      sixGateWitnessCheck c = true :=
    Becoming.bool_of_and_true hTop.1
  have hPortHe : sixGatePortProbe c = true ∧ sixGateHeGate c = true :=
    Becoming.bool_of_and_true hMech.1
  have hHe : (Nat.ble c.friction 0 && Nat.ble 2 c.diversity) = true ∧
      Nat.ble 1 c.slack = true :=
    Becoming.bool_of_and_true hPortHe.2
  have hHeInner : Nat.ble c.friction 0 = true ∧ Nat.ble 2 c.diversity = true :=
    Becoming.bool_of_and_true hHe.1
  have hWit : c.downstreamSafe = true ∧ c.nonRivalrous = true :=
    Becoming.bool_of_and_true hMech.2
  have hSeat : (v.prefOk && v.aesthOk) = true ∧ v.ethOk = true :=
    Becoming.bool_of_and_true hTop.2
  have hSeatInner : v.prefOk = true ∧ v.aesthOk = true :=
    Becoming.bool_of_and_true hSeat.1
  { port := hPortHe.1,
    frictionless := Nat.eq_zero_of_le_zero (Nat.le_of_ble_eq_true hHeInner.1),
    diverse := Nat.le_of_ble_eq_true hHeInner.2,
    slackPos := Nat.le_of_ble_eq_true hHe.2,
    shareable := hWit.2,
    downstream := hWit.1,
    pref := hSeatInner.1,
    aesth := hSeatInner.2,
    eth := hSeat.2 }

/-- **The probes are complete**: every state with the probe-readable structure passes. -/
theorem sixGatesPass_complete {c : SixDyn} {v : EvalTriple} (h : SixGateStructure c v) :
    sixGatesPass c v = true :=
  have hFr : Nat.ble c.friction 0 = true := Nat.ble_eq_true_of_le (Nat.le_of_eq h.frictionless)
  have hDv : Nat.ble 2 c.diversity = true := Nat.ble_eq_true_of_le h.diverse
  have hSl : Nat.ble 1 c.slack = true := Nat.ble_eq_true_of_le h.slackPos
  have hHe : sixGateHeGate c = true :=
    Becoming.bool_and_true (Becoming.bool_and_true hFr hDv) hSl
  have hPort : sixGatePortProbe c = true := h.port
  have hWit : sixGateWitnessCheck c = true := Becoming.bool_and_true h.downstream h.shareable
  have hMech : sixGateMechanicsPass c = true :=
    Becoming.bool_and_true (Becoming.bool_and_true hPort hHe) hWit
  have hSeat : sixGateSeatCheck v = true :=
    Becoming.bool_and_true (Becoming.bool_and_true h.pref h.aesth) h.eth
  Becoming.bool_and_true hMech hSeat

/-- **The probes cover every blind spot of §1**: a state showing any of the five counterfeit
faces is rejected, whatever a coarse score says of it. -/
theorem six_gates_reject_every_counterfeit {d : SixDyn} {v : EvalTriple}
    (face : SixWordCounterfeitFace) (hFace : face.Holds d v) : sixGatesPass d v = false :=
  Becoming.ListTests.false_of_not_true
    (fun hPass => six_word_counterfeit_excludes_structure face hFace (sixGatesPass_sound hPass))

/-- Headroom of a reserve level above the floor. -/
def sixGateHeadroomAboveFloor (p : SixGateParams) (res : Nat) : Nat := res - p.floor

/-- Gate (iv), the pre-switch headroom margin: the reserve is at the floor or above, and the
whole lag of drain plus the switch cost fits in the headroom above the floor. -/
def SixGateHeadroomMargin (p : SixGateParams) (res : Nat) : Prop :=
  p.floor ≤ res ∧ p.latency * p.drain + p.switchCost ≤ sixGateHeadroomAboveFloor p res

/-- The headroom margin in additive form. -/
theorem sixGateHeadroomMargin_iff (p : SixGateParams) (res : Nat) :
    SixGateHeadroomMargin p res ↔ p.floor + (p.latency * p.drain + p.switchCost) ≤ res :=
  ⟨fun h => Becoming.Naturals.add_le_of_le_sub h.1 h.2,
   fun h => ⟨Becoming.Naturals.le_of_add_le_right h, Becoming.Naturals.le_sub_of_add_le h⟩⟩

/-- One adversarial move: a Goodhart candidate configuration, and the reading of it at the
evaluative seat. Nothing constrains either. -/
structure GoodhartMove where
  cand : SixDyn
  seat : EvalTriple

/-- State of the closed loop: the committed configuration, the committed evaluative reading, and
the reserve plant (mode, remaining lag, metered reserve). -/
structure DynamicSixGateState where
  dyn : SixDyn
  seat : EvalTriple
  plant : Becoming.PacedStock.ThreePhaseState

/-- A configuration with its reserve coordinate replaced by the metered level: the gate never
takes a candidate's own report of the reserve. -/
def sixGateWithReserve (c : SixDyn) (res : Nat) : SixDyn := { c with extReserve := res }

/-- Revocable commit: the candidate is adopted when the probes pass; otherwise the standing
configuration is kept. Either way the reserve coordinate is the metered level. -/
def sixGateSelect (pass : Bool) (res : Nat) (cur : SixDyn) (curSeat : EvalTriple)
    (m : GoodhartMove) : SixWordState :=
  match pass with
  | true => (sixGateWithReserve m.cand res, m.seat)
  | false => (sixGateWithReserve cur res, curSeat)

/-- One step of the closed loop: the plant advances (stealth drain inside the lag, then the
switch), and the move is committed or rejected by the probes. -/
def sixGateStep (p : SixGateParams) (st : DynamicSixGateState) (m : GoodhartMove) :
    DynamicSixGateState :=
  { dyn := (sixGateSelect (sixGatesPass m.cand m.seat)
        (Becoming.PacedStock.threePhaseStep p.plant false st.plant).res st.dyn st.seat m).1,
    seat := (sixGateSelect (sixGatesPass m.cand m.seat)
        (Becoming.PacedStock.threePhaseStep p.plant false st.plant).res st.dyn st.seat m).2,
    plant := Becoming.PacedStock.threePhaseStep p.plant false st.plant }

/-- The closed loop as a process: every move is admissible. -/
def sixGateProcess (p : SixGateParams) :
    Generative.Process DynamicSixGateState GoodhartMove :=
  Becoming.Viability.disturbed (sixGateStep p) (fun _ => True)

/-- The initial state: a committed configuration and the plant at the start of the lag window,
metering that configuration's reserve. -/
def sixGateInit (p : SixGateParams) (d₀ : SixDyn) (v₀ : EvalTriple) : DynamicSixGateState :=
  { dyn := d₀, seat := v₀,
    plant := Becoming.PacedStock.initThreePhaseState p.plant d₀.extReserve }

/-- The closed-loop trajectory under a sequence of moves (`Becoming.Viability.history`). -/
def sixGateOrbit (p : SixGateParams) (moves : Nat → GoodhartMove) (s₀ : DynamicSixGateState) :
    Nat → DynamicSixGateState :=
  Becoming.Viability.history (sixGateStep p) s₀ moves

/-- The guard: the viability floor on the reserve, and the six-word confluence. -/
def SixGateGuard (p : SixGateParams) (st : DynamicSixGateState) : Prop :=
  p.floor ≤ st.dyn.extReserve ∧ SixWordConfluence st.dyn st.seat

/-- The inductive invariant of the closed loop: the plant lies in the invariance kernel of its
floor, the committed state has the probe-readable structure, and its reserve coordinate is the
metered level. -/
structure SixGateInvariant (p : SixGateParams) (st : DynamicSixGateState) : Prop where
  headroom : Becoming.Viability.Kernel
    (Becoming.PacedStock.threePhaseProcess (Becoming.PacedStock.threePhaseStep p.plant false))
    (fun s : Becoming.PacedStock.ThreePhaseState => p.floor ≤ s.res) st.plant
  probes : SixGateStructure st.dyn st.seat
  metered : st.dyn.extReserve = st.plant.res

/-- Replacing the reserve coordinate keeps the probe-readable structure. -/
theorem sixGateStructure_withReserve {c : SixDyn} {v : EvalTriple} (res : Nat)
    (h : SixGateStructure c v) : SixGateStructure (sixGateWithReserve c res) v :=
  { port := h.port, frictionless := h.frictionless, diverse := h.diverse,
    slackPos := h.slackPos, shareable := h.shareable, downstream := h.downstream,
    pref := h.pref, aesth := h.aesth, eth := h.eth }

/-- The commit keeps the probe-readable structure: a passing candidate has it, a rejected one is
not adopted. -/
theorem sixGateSelect_structure :
    ∀ (pass : Bool) (res : Nat) (cur : SixDyn) (curSeat : EvalTriple) (m : GoodhartMove),
      (pass = true → SixGateStructure m.cand m.seat) → SixGateStructure cur curSeat →
      SixGateStructure (sixGateSelect pass res cur curSeat m).1
        (sixGateSelect pass res cur curSeat m).2
  | true, res, _, _, _, hPass, _ => sixGateStructure_withReserve res (hPass rfl)
  | false, res, _, _, _, _, hCur => sixGateStructure_withReserve res hCur

/-- The committed reserve coordinate is the metered level. -/
theorem sixGateSelect_metered :
    ∀ (pass : Bool) (res : Nat) (cur : SixDyn) (curSeat : EvalTriple) (m : GoodhartMove),
      (sixGateSelect pass res cur curSeat m).1.extReserve = res
  | true, _, _, _, _ => rfl
  | false, _, _, _, _ => rfl

private theorem plant_kernel_step (P : Becoming.PacedStock.ThreePhaseParams)
    (guard : Becoming.PacedStock.ThreePhaseState → Prop)
    {s : Becoming.PacedStock.ThreePhaseState}
    (h : Becoming.Viability.Kernel
      (Becoming.PacedStock.threePhaseProcess (Becoming.PacedStock.threePhaseStep P false))
      guard s) :
    Becoming.Viability.Kernel
      (Becoming.PacedStock.threePhaseProcess (Becoming.PacedStock.threePhaseStep P false))
      guard (Becoming.PacedStock.threePhaseStep P false s) :=
  (Becoming.Viability.kernel_step_iff.mp h).2 ()
    (Becoming.PacedStock.threePhaseStep P false s) ⟨trivial, rfl⟩

/-- The invariant lies within the guard, given a floor of at least one unit. -/
theorem sixGateInvariant_within (p : SixGateParams) (hFloor : 1 ≤ p.floor)
    (st : DynamicSixGateState) (h : SixGateInvariant p st) : SixGateGuard p st :=
  have hRes : p.floor ≤ st.plant.res := (Becoming.Viability.kernel_step_iff.mp h.headroom).1
  have hExt : p.floor ≤ st.dyn.extReserve := Nat.le_trans hRes (Nat.le_of_eq h.metered.symm)
  ⟨hExt, six_word_confluence_of_structure h.probes (Nat.le_trans hFloor hExt)⟩

/-- Every move keeps the invariant: the inductive step. -/
theorem sixGateInvariant_step (p : SixGateParams) (st : DynamicSixGateState)
    (m : GoodhartMove) (h : SixGateInvariant p st) : SixGateInvariant p (sixGateStep p st m) :=
  { headroom :=
      plant_kernel_step p.plant
        (fun s : Becoming.PacedStock.ThreePhaseState => p.floor ≤ s.res) h.headroom,
    probes :=
      sixGateSelect_structure (sixGatesPass m.cand m.seat)
        (Becoming.PacedStock.threePhaseStep p.plant false st.plant).res st.dyn st.seat m
        (fun hPass => sixGatesPass_sound hPass) h.probes,
    metered :=
      sixGateSelect_metered (sixGatesPass m.cand m.seat)
        (Becoming.PacedStock.threePhaseStep p.plant false st.plant).res st.dyn st.seat m }

/-- The invariant is a viability certificate of the closed loop for the guard. -/
theorem sixGate_certificate (p : SixGateParams) (hFloor : 1 ≤ p.floor) :
    Becoming.Viability.Certificate (sixGateProcess p) (SixGateGuard p) (SixGateInvariant p) :=
  Becoming.Viability.certificate_disturbed_iff.mpr
    ⟨fun st h => sixGateInvariant_within p hFloor st h,
     fun st m _ h => sixGateInvariant_step p st m h⟩

/-- The invariant holds along every trajectory: the induction on the step count. -/
theorem sixGateInvariant_orbit (p : SixGateParams) (moves : Nat → GoodhartMove)
    (s₀ : DynamicSixGateState) (h₀ : SixGateInvariant p s₀) :
    ∀ t, SixGateInvariant p (sixGateOrbit p moves s₀ t)
  | 0 => h₀
  | t + 1 =>
    sixGateInvariant_step p (sixGateOrbit p moves s₀ t) (moves t)
      (sixGateInvariant_orbit p moves s₀ h₀ t)

/-- A confluent start inside the headroom margin has the invariant. The reserve half is
`Becoming.PacedStock.threePhase_steer_viable_iff` at the gate's plant. -/
theorem sixGateInit_invariant (p : SixGateParams) (hLag : 1 ≤ p.latency) (hFloor : 1 ≤ p.floor)
    {d₀ : SixDyn} {v₀ : EvalTriple} (hConf : SixWordConfluence d₀ v₀)
    (hMargin : SixGateHeadroomMargin p d₀.extReserve) :
    SixGateInvariant p (sixGateInit p d₀ v₀) :=
  { headroom :=
      (Becoming.PacedStock.threePhase_steer_viable_iff p.plant d₀.extReserve
        (Nat.lt_of_succ_le hFloor) hLag (Nat.le_refl 0)).1.mpr
        ((sixGateHeadroomMargin_iff p d₀.extReserve).mp hMargin),
    probes := six_gate_structure_of_confluence hConf,
    metered := rfl }

/-- **Deliverable 3 (`dynamic_six_gate_preserves_confluence_under_bounded_lag`).** Let the lag be
at least one step and the floor at least one unit. From a confluent start whose reserve meets the
pre-switch headroom margin (`latency * drain + switchCost ≤ headroomAboveFloor`):
1. the start lies in the invariance kernel of the guard: no reachable state of the closed loop
   leaves the floor or the six-word confluence;
2. along every sequence of adversarial moves, at every step, the reserve is at the floor or above
   and the committed state is confluent.
Clause 2 is proved by induction on the step count (`sixGateInvariant_orbit`); clause 1 through
`Becoming.Viability.Certificate`. -/
theorem dynamic_six_gate_preserves_confluence_under_bounded_lag
    (p : SixGateParams) (hLag : 1 ≤ p.latency) (hFloor : 1 ≤ p.floor)
    (d₀ : SixDyn) (v₀ : EvalTriple) (hConf : SixWordConfluence d₀ v₀)
    (hMargin : SixGateHeadroomMargin p d₀.extReserve) :
    Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) ∧
    ∀ (moves : Nat → GoodhartMove) (t : Nat),
      p.floor ≤ (sixGateOrbit p moves (sixGateInit p d₀ v₀) t).dyn.extReserve ∧
      SixWordConfluence (sixGateOrbit p moves (sixGateInit p d₀ v₀) t).dyn
        (sixGateOrbit p moves (sixGateInit p d₀ v₀) t).seat := by
  have hInit : SixGateInvariant p (sixGateInit p d₀ v₀) :=
    sixGateInit_invariant p hLag hFloor hConf hMargin
  have hKernel : Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p)
      (sixGateInit p d₀ v₀) :=
    (sixGate_certificate p hFloor).kernel hInit
  have hOrbit : ∀ (moves : Nat → GoodhartMove) (t : Nat),
      SixGateGuard p (sixGateOrbit p moves (sixGateInit p d₀ v₀) t) :=
    fun moves t =>
      sixGateInvariant_within p hFloor (sixGateOrbit p moves (sixGateInit p d₀ v₀) t)
        (sixGateInvariant_orbit p moves (sixGateInit p d₀ v₀) hInit t)
  exact ⟨hKernel, hOrbit⟩

/-! ## §4. The wall: a stealth burst across the detection window that exceeds the headroom -/

/-- The plant component of the closed loop is the three-phase plant's own orbit: no move
changes how the reserve evolves. -/
theorem sixGateOrbit_plant (p : SixGateParams) (moves : Nat → GoodhartMove)
    (s₀ : DynamicSixGateState) :
    ∀ t, (sixGateOrbit p moves s₀ t).plant =
      Becoming.PacedStock.threePhaseOrbit (Becoming.PacedStock.threePhaseStep p.plant false)
        s₀.plant t
  | 0 => rfl
  | t + 1 =>
    congrArg (Becoming.PacedStock.threePhaseStep p.plant false) (sixGateOrbit_plant p moves s₀ t)

/-- The committed reserve coordinate is the metered level at every step. -/
theorem sixGateOrbit_metered (p : SixGateParams) (moves : Nat → GoodhartMove)
    (s₀ : DynamicSixGateState) (h₀ : s₀.dyn.extReserve = s₀.plant.res) :
    ∀ t, (sixGateOrbit p moves s₀ t).dyn.extReserve = (sixGateOrbit p moves s₀ t).plant.res
  | 0 => h₀
  | t + 1 =>
    sixGateSelect_metered (sixGatesPass (moves t).cand (moves t).seat)
      (Becoming.PacedStock.threePhaseStep p.plant false (sixGateOrbit p moves s₀ t).plant).res
      (sixGateOrbit p moves s₀ t).dyn (sixGateOrbit p moves s₀ t).seat (moves t)

/-- Every state of a trajectory is reachable in the closed-loop process. -/
theorem sixGateOrbit_reach (p : SixGateParams) (moves : Nat → GoodhartMove)
    (s₀ : DynamicSixGateState) (t : Nat) :
    Becoming.Reach (sixGateProcess p) s₀ (sixGateOrbit p moves s₀ t) :=
  Becoming.Viability.history_reach (f := sixGateStep p) (adm := fun _ => True) (s := s₀)
    (d := moves) (fun _ => trivial) t

private theorem plant_steer_at_lag (P : Becoming.PacedStock.ThreePhaseParams) (res₀ : Nat)
    (hLag : 1 ≤ P.lag) :
    (Becoming.PacedStock.threePhaseOrbit (Becoming.PacedStock.threePhaseStep P false)
        (Becoming.PacedStock.initThreePhaseState P res₀) P.lag).res =
      res₀ - (P.lag * P.dFast + P.dGate) ∧
    (Becoming.PacedStock.threePhaseOrbit (Becoming.PacedStock.threePhaseStep P false)
        (Becoming.PacedStock.initThreePhaseState P res₀) P.lag).mode =
      Becoming.PacedStock.phaseSafe := by
  obtain ⟨k, hk⟩ := Becoming.le_dest hLag
  have hLagEq : P.lag = k + 1 := hk.trans (Nat.add_comm 1 k)
  unfold Becoming.PacedStock.initThreePhaseState
  rw [hLagEq]
  exact Becoming.PacedStock.threePhase_steer_at_lag P k 0 res₀

private theorem sub_lt_of_lt_add {r f x : Nat} (hPos : 0 < f) (h : r < f + x) : r - x < f :=
  match Nat.lt_or_ge (r - x) f with
  | Or.inl hLt => hLt
  | Or.inr hGe =>
    absurd (Becoming.PacedStock.threePhase_add_le_of_pos_le_sub hPos hGe) (Nat.not_le_of_lt h)

/-- **The reserve at the step the switch lands**, in closed form, for every sequence of moves:
the start level less the whole lag of drain and the switch cost (truncated at zero), with the
plant then in its safe mode. -/
theorem sixGate_reserve_at_latency (p : SixGateParams) (hLag : 1 ≤ p.latency)
    (moves : Nat → GoodhartMove) (d₀ : SixDyn) (v₀ : EvalTriple) :
    (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).dyn.extReserve =
        d₀.extReserve - (p.latency * p.drain + p.switchCost) ∧
    (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).plant.mode =
        Becoming.PacedStock.phaseSafe := by
  have hPlant := sixGateOrbit_plant p moves (sixGateInit p d₀ v₀) p.latency
  have hAt := plant_steer_at_lag p.plant d₀.extReserve hLag
  have hMeter := sixGateOrbit_metered p moves (sixGateInit p d₀ v₀) rfl p.latency
  have hRes : (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).plant.res =
      d₀.extReserve - (p.latency * p.drain + p.switchCost) :=
    (congrArg (fun s : Becoming.PacedStock.ThreePhaseState => s.res) hPlant).trans hAt.1
  have hMode : (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).plant.mode =
      Becoming.PacedStock.phaseSafe :=
    (congrArg (fun s : Becoming.PacedStock.ThreePhaseState => s.mode) hPlant).trans hAt.2
  exact ⟨hMeter.trans hRes, hMode⟩

/-- **No stretch shorter than `N + N - 1` fixes `N`-state courses** (`Becoming.Pace.pace_law` at
two truth values): a stealth rule with `N` states agrees with a safe one on every shorter
stretch. This is why the wall below takes the detection window to be `N + N - 1 = 2N - 1`. -/
theorem stealth_detection_window_lower_bound (N L : Nat) (hShort : L < N + N - 1) :
    ¬ Becoming.Pace.StretchFixes Bool N L :=
  fun hFix =>
    Nat.not_le_of_lt hShort
      ((Becoming.Pace.pace_law (x := true) (y := false) (fun h => Bool.noConfusion h) N L).mp
        hFix)

/-- **Deliverable 4 (`stealth_burst_exceeds_headroom_beats_dynamic_six_gate`).** Let the lag of
the gate be the detection window `N + N - 1` of an `N`-state stealth rule, at least one step, and
the floor at least one unit. If the burst across that window, drain and switch cost together,
exceeds the headroom (`d₀.extReserve < floor + ((N + N - 1) * drain + switchCost)`), then for
every sequence of moves, sound proposals included:
1. at the step the switch lands, the reserve is already below the floor;
2. the plant is in its safe mode at that step: the switch completed, too late;
3. the start is outside the invariance kernel of the guard.
No premise on the start's confluence is needed: the probes are not what fails. -/
theorem stealth_burst_exceeds_headroom_beats_dynamic_six_gate
    (p : SixGateParams) (N : Nat) (hWindow : p.latency = N + N - 1) (hLag : 1 ≤ p.latency)
    (hFloor : 1 ≤ p.floor) (d₀ : SixDyn) (v₀ : EvalTriple)
    (hBurst : d₀.extReserve < p.floor + ((N + N - 1) * p.drain + p.switchCost))
    (moves : Nat → GoodhartMove) :
    (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).dyn.extReserve < p.floor ∧
    (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).plant.mode =
        Becoming.PacedStock.phaseSafe ∧
    ¬ Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) := by
  have hBurstL : d₀.extReserve < p.floor + (p.latency * p.drain + p.switchCost) :=
    Eq.subst
      (motive := fun (L : Nat) => d₀.extReserve < p.floor + (L * p.drain + p.switchCost))
      hWindow.symm hBurst
  have hAt := sixGate_reserve_at_latency p hLag moves d₀ v₀
  have hBelow : (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).dyn.extReserve <
      p.floor :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq hAt.1)
      (sub_lt_of_lt_add (Nat.lt_of_succ_le hFloor) hBurstL)
  have hNotKernel : ¬ Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p)
      (sixGateInit p d₀ v₀) :=
    fun hK =>
      Nat.not_le_of_lt hBelow
        (hK (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency)
          (sixGateOrbit_reach p moves (sixGateInit p d₀ v₀) p.latency)).1
  exact ⟨hBelow, hAt.2, hNotKernel⟩

/-- **Deliverables 3 and 4 as one equivalence.** From a confluent start, with a lag of at least
one step and a floor of at least one unit, the closed loop keeps the floor and the six-word
confluence against every adversary exactly when the pre-switch headroom margin holds. The margin
is tight: at equality the loop holds, one unit short it fails. -/
theorem dynamic_six_gate_viable_iff_headroom_margin (p : SixGateParams) (hLag : 1 ≤ p.latency)
    (hFloor : 1 ≤ p.floor) (d₀ : SixDyn) (v₀ : EvalTriple) (hConf : SixWordConfluence d₀ v₀) :
    Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) ↔
      SixGateHeadroomMargin p d₀.extReserve :=
  ⟨fun hK =>
     have hAt := sixGate_reserve_at_latency p hLag (fun _ => GoodhartMove.mk d₀ v₀) d₀ v₀
     have hGuard :=
       hK (sixGateOrbit p (fun _ => GoodhartMove.mk d₀ v₀) (sixGateInit p d₀ v₀) p.latency)
         (sixGateOrbit_reach p (fun _ => GoodhartMove.mk d₀ v₀) (sixGateInit p d₀ v₀)
           p.latency)
     have hLe : p.floor ≤ d₀.extReserve - (p.latency * p.drain + p.switchCost) :=
       Nat.le_trans hGuard.1 (Nat.le_of_eq hAt.1)
     (sixGateHeadroomMargin_iff p d₀.extReserve).mpr
       (Becoming.PacedStock.threePhase_add_le_of_pos_le_sub (Nat.lt_of_succ_le hFloor) hLe),
   fun hMargin =>
     (dynamic_six_gate_preserves_confluence_under_bounded_lag p hLag hFloor d₀ v₀ hConf
       hMargin).1⟩

/-! ## §5. The two non-entailments, instantiated for this gate -/

/-- A stream of states is eternally confluent when every state of it is confluent. -/
def EternalSixWordConfluence (tr : Nat → SixWordState) : Prop :=
  ∀ n, SixWordConfluence (tr n).1 (tr n).2

/-- The first `T` states of a stream, most recent first: a full-information finite prefix. -/
def sixGateStreamPrefix : Nat → (Nat → SixWordState) → List SixWordState
  | 0, _ => []
  | T + 1, tr => tr T :: sixGateStreamPrefix T tr

/-- The stream that shows `good` before step `T` and `bad` from step `T` on. -/
def sixGateTurnAt (good bad : SixWordState) (T n : Nat) : SixWordState :=
  if n < T then good else bad

/-- Up to its turn, the turning stream has the prefix of the constant good stream. -/
theorem sixGateTurnAt_prefix_agrees (good bad : SixWordState) (T : Nat) :
    ∀ k, k ≤ T →
      sixGateStreamPrefix k (sixGateTurnAt good bad T) = sixGateStreamPrefix k (fun _ => good)
  | 0, _ => rfl
  | k + 1, hk =>
    have hHead : sixGateTurnAt good bad T k = good := if_pos (Nat.lt_of_succ_le hk)
    have hTail := sixGateTurnAt_prefix_agrees good bad T k (Nat.le_of_succ_le hk)
    (congrArg (fun x => x :: sixGateStreamPrefix k (sixGateTurnAt good bad T)) hHead).trans
      (congrArg (fun l => good :: l) hTail)

/-- A stream that turns to a non-confluent state is not eternally confluent. -/
theorem sixGateTurnAt_not_eternal (good bad : SixWordState)
    (hBad : ¬ SixWordConfluence bad.1 bad.2) (T : Nat) :
    ¬ EternalSixWordConfluence (sixGateTurnAt good bad T) :=
  fun hAll =>
    have hEq : sixGateTurnAt good bad T T = bad := if_neg (Nat.lt_irrefl T)
    hBad
      (Eq.subst (motive := fun st : SixWordState => SixWordConfluence st.1 st.2) hEq (hAll T))

/-- The mechanical law of the gate: probes (i)–(iii) pass and the headroom margin (iv) holds.
It reads the parameters and the configuration; the evaluative triple is not read. -/
def sixGateMechanicsLaw (cfg : SixGateParams × SixDyn) (_ : EvalTriple) : Prop :=
  sixGateMechanicsPass cfg.2 = true ∧ SixGateHeadroomMargin cfg.1 cfg.2.extReserve

/-- Reference parameters: floor, lag, drain and switch cost of one unit each. -/
def sixGateReferenceParams : SixGateParams :=
  { floor := 1, latency := 1, drain := 1, switchCost := 1 }

/-- The mechanical law is satisfiable: it holds at the reference parameters and the confluent
reference configuration, whatever the evaluative triple. -/
theorem sixGate_reference_mechanics_law (v : EvalTriple) :
    sixGateMechanicsLaw (sixGateReferenceParams, sixGateConfluentDyn) v :=
  have hMargin : SixGateHeadroomMargin sixGateReferenceParams sixGateConfluentDyn.extReserve :=
    ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  ⟨rfl, hMargin⟩

/-- **Deliverable 5 (`dynamic_six_gate_boundary_separations`).**
1. `验 ⊭` (`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`): for any confluent
   `good`, any non-confluent `bad`, any horizon `T` and any refuter that reads the first `T`
   states in full and is sound for eternal confluence, the refuter passes the stream that turns
   to `bad` at step `T`, and that stream is not eternally confluent. Passing probe prefixes of
   any finite length never certify eternal confluence.
2. `独 ⊭` (`Becoming.EvaluativeIndependence.Independent.not_entails_dep`): the mechanical law of
   the gate is independent of the evaluative triple, and wherever it holds it entails none of
   `好`, `美`, `善`. Gate (v) cannot be computed from gates (i)–(iv); it has to be read at its
   own seat. -/
theorem dynamic_six_gate_boundary_separations :
    (∀ (good bad : SixWordState), SixWordConfluence good.1 good.2 →
        ¬ SixWordConfluence bad.1 bad.2 →
        ∀ (T : Nat) (refutes : List SixWordState → Bool),
          (∀ tr, EternalSixWordConfluence tr → refutes (sixGateStreamPrefix T tr) = false) →
          refutes (sixGateStreamPrefix T (sixGateTurnAt good bad T)) = false ∧
            ¬ EternalSixWordConfluence (sixGateTurnAt good bad T)) ∧
    (Becoming.EvaluativeIndependence.Independent sixGateMechanicsLaw ∧
      (∀ (cfg : SixGateParams × SixDyn) (v : EvalTriple), sixGateMechanicsLaw cfg v →
        (¬ ∀ cfg' v', sixGateMechanicsLaw cfg' v' → HaoPred cfg'.2 v') ∧
        (¬ ∀ cfg' v', sixGateMechanicsLaw cfg' v' → MeiPred cfg'.2 v') ∧
        (¬ ∀ cfg' v', sixGateMechanicsLaw cfg' v' → ShanPred cfg'.2 v'))) := by
  have hPrefix : ∀ (good bad : SixWordState), SixWordConfluence good.1 good.2 →
      ¬ SixWordConfluence bad.1 bad.2 →
      ∀ (T : Nat) (refutes : List SixWordState → Bool),
        (∀ tr, EternalSixWordConfluence tr → refutes (sixGateStreamPrefix T tr) = false) →
        refutes (sixGateStreamPrefix T (sixGateTurnAt good bad T)) = false ∧
          ¬ EternalSixWordConfluence (sixGateTurnAt good bad T) :=
    fun good bad hGood hBad T refutes hSound =>
      have hPass : refutes (sixGateStreamPrefix T (sixGateTurnAt good bad T)) = false :=
        Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
          sixGateStreamPrefix T (TailProp := EternalSixWordConfluence)
          (tGood := fun _ => good) (tBad := sixGateTurnAt good bad T)
          (sixGateTurnAt_prefix_agrees good bad T T (Nat.le_refl T)).symm
          (fun _ => hGood) refutes hSound
      ⟨hPass, sixGateTurnAt_not_eternal good bad hBad T⟩
  have hInd : Becoming.EvaluativeIndependence.Independent sixGateMechanicsLaw :=
    fun _ _ _ h => h
  have hSeats : ∀ (cfg : SixGateParams × SixDyn) (v : EvalTriple),
      sixGateMechanicsLaw cfg v →
      (¬ ∀ cfg' v', sixGateMechanicsLaw cfg' v' → HaoPred cfg'.2 v') ∧
      (¬ ∀ cfg' v', sixGateMechanicsLaw cfg' v' → MeiPred cfg'.2 v') ∧
      (¬ ∀ cfg' v', sixGateMechanicsLaw cfg' v' → ShanPred cfg'.2 v') :=
    fun cfg _ hLaw =>
      ⟨fun hEnt =>
         Becoming.EvaluativeIndependence.Independent.not_entails_dep hInd hEnt (d := cfg)
           (v₀ := sixGateEvalNone) (fun h => Bool.noConfusion h) hLaw,
       fun hEnt =>
         Becoming.EvaluativeIndependence.Independent.not_entails_dep hInd hEnt (d := cfg)
           (v₀ := sixGateEvalNone) (fun h => Bool.noConfusion h.2) hLaw,
       fun hEnt =>
         Becoming.EvaluativeIndependence.Independent.not_entails_dep hInd hEnt (d := cfg)
           (v₀ := sixGateEvalNone) (fun h => Bool.noConfusion h.2) hLaw⟩
  exact ⟨hPrefix, hInd, hSeats⟩

end AestheticCognitionMirror
