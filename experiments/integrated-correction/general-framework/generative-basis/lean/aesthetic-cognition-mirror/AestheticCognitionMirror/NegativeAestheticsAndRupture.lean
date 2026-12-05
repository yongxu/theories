import Becoming.Viability
import HarmonyAesthetics.HarmonyCore
import HarmonyAesthetics.DiagonalStyleAndSublime

/-!
# Negative Aesthetics, Satiation Repulsion, Dissonant Excursion, and Rupture (`NegativeAestheticsAndRupture`)

Zero-axiom (`[]`, `Init`-only, no Mathlib) L1 module of row `HA2`, track `T1`: the mirror side of
`HA1` (`HarmonyAesthetics`). `HA1` seated the positive words (`真·谐·和·好·美·善`); this module
proves why their negative partners — satiation and disgust (`腻 / 厌`), controlled dissonance
(`不协和`), rupture, and the asymmetric imperfection of `wabi-sabi` (`侘寂`) — do constructive work
inside a system that must persist, and exactly where rupture becomes trauma.

The one quantity that runs through all four results is **headroom above a floor**,
`res - floor`: a reserve `res` that must stay at or above `floor` for the activity to go on.

1. **Two-sided satiation sandwich** (`satiation_repulsion_escapes_tong_vs_luan`). A bounded
   agent sees motifs; each exposure without a push raises its satiation counter. With zero
   satiation repulsion the agent stays viable but its motif stream is exactly `HA1`'s
   `IsExhaustedTong` for the frozen predictor and its diversity stays `1` (`同`). Any positive push
   that fits the headroom escapes into ever-growing diversity and breaks exhaustion against the
   constant initial-motif predictor (`fun _ => a.motif`) (`和`). A push larger than the headroom breaches the floor at once and the reserve
   never returns above it (`乱`).
2. **Monotone consonance trap vs. bounded dissonant excursion**
   (`monotone_consonance_trapped_vs_dissonant_excursion`). On a five-site consonance landscape
   (shallow peak `2`, dissonant barrier `0`, plateau `3`), every trajectory that never lowers
   consonance from the shallow basin stays in it (a `Viability.Kernel` of the basin), and from the
   shallow peak nothing else is reachable at all; under the same monotone rule the plateau keeps
   two live targets open (`OpenFuture`). A dissonant excursion that pays its consonance drop from
   reserve crosses into the plateau exactly when the barrier depth fits the headroom, and cannot
   leave the shallow basin when it does not.
3. **Trauma margin wall** (`excursion_exceeding_headroom_causes_irreversible_trauma`). For a
   reserve hit by an arbitrary shock sequence, with full recovery when a shock fits the headroom
   and no recovery once below the floor: a single shock is survived exactly when it fits the
   headroom; shocks that always fit leave the reserve unchanged forever; a first shock above the
   headroom puts the reserve below the floor at every later step, whatever the later shocks are.
4. **`Wabi-sabi` generative asymmetry** (`wabi_sabi_asymmetry_preserves_slack_and_open_future`).
   On `HA1`'s `NegativeSpaceFrame`, imperfect asymmetric craft with positive slack, an open port
   and viable reserve absorbs every perturbation up to its slack without drawing reserve and keeps
   room for co-creation; flawless zero-slack perfection admits no co-creation and turns every
   perturbation into a reserve draw (so a draw above headroom breaches the floor); chaotic breakdown
   is already below the floor and stays there under every perturbation. Viable wabi-sabi craft is
   disjoint from both dead perfection and chaotic breakdown (zero-defect, zero-slack craft below the
   floor satisfies both the latter).

## Limitations & Failure Walls
What is not proved: that any actual feeling of boredom, disgust, dissonance, grief, or beauty in a
person, culture, artwork, or AI system meets these premises (Rule 2: applying a theorem is a
recognition, and finite passing observations never certify the premises, `验 ⊭`); that real
recovery is all-or-nothing at the headroom line (the models assume full recovery within headroom
and none below the floor — irreversibility below the floor is a modelling premise, and the theorem
is what follows from it); that asymmetry *causes* slack (`symDefect` is carried beside the slack,
and the dynamics read only slack and reserve); and anything normative: none of these dynamics
entails that rupture, dissonance, or imperfection *ought* to be sought (`独 ⊭`). The landscape in
§2 is one finite witness, not a classification of landscapes; the Python stress lab
(`experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics/`) tests the stochastic
regime, including the wall where shock variance pushes bounded excursions across the trauma line.
-/

namespace AestheticCognitionMirror

open Becoming Generative
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §0. Constructive `Nat` helpers (no `omega`, no `simp`) -/

private theorem nar_succ_ne_zero (n : Nat) : n + 1 ≠ 0 :=
  fun h => Nat.noConfusion h

private theorem nar_zero_sub : ∀ k : Nat, 0 - k = 0
  | 0 => rfl
  | k + 1 => congrArg Nat.pred (nar_zero_sub k)

private theorem nar_succ_sub_succ : ∀ a b : Nat, (a + 1) - (b + 1) = a - b
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.pred (nar_succ_sub_succ a b)

private theorem nar_pred_le : ∀ n : Nat, Nat.pred n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le.step (Nat.le_refl n)

private theorem nar_sub_le (n : Nat) : ∀ m : Nat, n - m ≤ n
  | 0 => Nat.le_refl n
  | m + 1 => Nat.le_trans (nar_pred_le (n - m)) (nar_sub_le n m)

private theorem nar_le_add_right (a : Nat) : ∀ δ : Nat, a ≤ a + δ
  | 0 => Nat.le_refl a
  | δ + 1 => Nat.le.step (nar_le_add_right a δ)

private theorem nar_lt_add_pos_right (a : Nat) : ∀ {δ : Nat}, 0 < δ → a < a + δ
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | δ + 1, _ => Nat.lt_of_le_of_lt (nar_le_add_right a δ) (Nat.lt_succ_self (a + δ))

/-- Over-headroom subtraction: if `res < floor + rep` and the floor is positive, then
`res - rep < floor`. -/
private theorem nar_sub_lt_floor : ∀ (rep res floor : Nat), 0 < floor → res < floor + rep →
    res - rep < floor
  | 0, _, _, _, h => h
  | k + 1, 0, floor, hF, _ =>
    Eq.mpr (congrArg (fun x => x < floor) (nar_zero_sub (k + 1))) hF
  | k + 1, r + 1, floor, hF, h =>
    Eq.mpr (congrArg (fun x => x < floor) (nar_succ_sub_succ r k))
      (nar_sub_lt_floor k r floor hF (Nat.le_of_succ_le_succ h))

/-- Within-headroom subtraction: if `a + b ≤ c` then `a ≤ c - b`. -/
private theorem nar_le_sub_of_add_le : ∀ (b a c : Nat), a + b ≤ c → a ≤ c - b
  | 0, _, _, h => h
  | b + 1, a, 0, h => absurd h (Nat.not_succ_le_zero (a + b))
  | b + 1, a, c + 1, h =>
    Eq.mpr (congrArg (fun x => a ≤ x) (nar_succ_sub_succ c b))
      (nar_le_sub_of_add_le b a c (Nat.le_of_succ_le_succ h))

private theorem nar_lt_of_not_le : ∀ {a b : Nat}, ¬ (a ≤ b) → b < a
  | 0, b, h => absurd (Nat.zero_le b) h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h =>
    Nat.succ_lt_succ (@nar_lt_of_not_le a b (fun hle => h (Nat.succ_le_succ hle)))

/-! ## §1. Two-sided satiation / disgust sandwich (`腻 / 厌`: `同` vs `和` vs `乱`) -/

/-- A bounded agent exposed to motifs: reserve `res` that must stay at or above `floor`, the
current `motif`, a satiation counter `sat` (exposures since the last push), and `diversity`
(motifs visited so far). -/
structure SatiationAgent where
  res : Nat
  floor : Nat
  motif : Nat
  sat : Nat
  diversity : Nat

/-- Satiation after a step: without a push (`0`) one more exposure; after a push it resets. -/
def satAfter : Nat → Nat → Nat
  | 0, s => s + 1
  | _ + 1, _ => 0

/-- Diversity gained by a step: a push to a new motif adds one; no push adds none. -/
def noveltyGain : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

/-- One step under satiation repulsion `rep`. If the push fits the headroom
(`floor + rep ≤ res`), the agent moves `rep` motifs on, the transient dip `res - rep` stays at or
above the floor, and the reserve recovers in full. If it does not fit, the push is a rupture: the
reserve drops by `rep` and nothing new is explored. -/
def satiationStep (rep : Nat) (a : SatiationAgent) : SatiationAgent :=
  if a.floor + rep ≤ a.res then
    { res := a.res, floor := a.floor, motif := a.motif + rep, sat := satAfter rep a.sat,
      diversity := a.diversity + noveltyGain rep }
  else
    { res := a.res - rep, floor := a.floor, motif := a.motif, sat := a.sat,
      diversity := a.diversity }

/-- The agent after `t` steps at constant repulsion `rep`. -/
def satiationIter (rep : Nat) : Nat → SatiationAgent → SatiationAgent
  | 0, a => a
  | t + 1, a => satiationStep rep (satiationIter rep t a)

private theorem nar_sat_within (rep : Nat) (a : SatiationAgent) (h : a.floor + rep ≤ a.res) :
    satiationStep rep a =
      { res := a.res, floor := a.floor, motif := a.motif + rep, sat := satAfter rep a.sat,
        diversity := a.diversity + noveltyGain rep } :=
  if_pos h

private theorem nar_sat_over (rep : Nat) (a : SatiationAgent) (h : ¬ (a.floor + rep ≤ a.res)) :
    satiationStep rep a =
      { res := a.res - rep, floor := a.floor, motif := a.motif, sat := a.sat,
        diversity := a.diversity } :=
  if_neg h

private theorem nar_noveltyGain_pos : ∀ rep : Nat, 0 < rep → noveltyGain rep = 1
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _ => rfl

/-- Zero repulsion: the agent repeats its motif forever and only its satiation grows. -/
private theorem nar_zero_orbit (a : SatiationAgent) (h : a.floor ≤ a.res) :
    ∀ t, satiationIter 0 t a =
      { res := a.res, floor := a.floor, motif := a.motif, sat := a.sat + t,
        diversity := a.diversity }
  | 0 => rfl
  | t + 1 => by
    have ih := nar_zero_orbit a h t
    show satiationStep 0 (satiationIter 0 t a) = _
    rw [ih]
    exact if_pos h

/-- Positive repulsion within headroom: reserve and floor are kept and diversity grows by one
per step. -/
private theorem nar_push_orbit (rep : Nat) (a : SatiationAgent) (hRep : 0 < rep)
    (h : a.floor + rep ≤ a.res) :
    ∀ t, (satiationIter rep t a).res = a.res ∧ (satiationIter rep t a).floor = a.floor ∧
      (satiationIter rep t a).diversity = a.diversity + t
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    have ih := nar_push_orbit rep a hRep h t
    have hb : (satiationIter rep t a).floor + rep ≤ (satiationIter rep t a).res := by
      rw [ih.1, ih.2.1]
      exact h
    show (satiationStep rep (satiationIter rep t a)).res = a.res ∧
      (satiationStep rep (satiationIter rep t a)).floor = a.floor ∧
      (satiationStep rep (satiationIter rep t a)).diversity = a.diversity + (t + 1)
    rw [nar_sat_within rep _ hb]
    refine ⟨ih.1, ih.2.1, ?_⟩
    exact (congrArg (fun x => (satiationIter rep t a).diversity + x)
      (nar_noveltyGain_pos rep hRep)).trans (congrArg (fun x => x + 1) ih.2.2)

/-- Repulsion above the headroom: after the first step the reserve is below the floor and stays
there; nothing new is explored. -/
private theorem nar_over_orbit (rep : Nat) (a : SatiationAgent) (hF : 0 < a.floor)
    (hOver : a.res < a.floor + rep) :
    ∀ t, (satiationIter rep (t + 1) a).floor = a.floor ∧
      (satiationIter rep (t + 1) a).res < a.floor ∧
      (satiationIter rep (t + 1) a).diversity = a.diversity
  | 0 => by
    have hn : ¬ (a.floor + rep ≤ a.res) := fun hle =>
      Nat.lt_irrefl a.res (Nat.lt_of_lt_of_le hOver hle)
    show (satiationStep rep a).floor = a.floor ∧ (satiationStep rep a).res < a.floor ∧
      (satiationStep rep a).diversity = a.diversity
    rw [nar_sat_over rep a hn]
    exact ⟨rfl, nar_sub_lt_floor rep a.res a.floor hF hOver, rfl⟩
  | t + 1 => by
    have ih := nar_over_orbit rep a hF hOver t
    have hn : ¬ ((satiationIter rep (t + 1) a).floor + rep ≤ (satiationIter rep (t + 1) a).res) := by
      intro hle
      have h1 : (satiationIter rep (t + 1) a).floor ≤ (satiationIter rep (t + 1) a).res :=
        Nat.le_trans (nar_le_add_right _ rep) hle
      have h2 : a.floor ≤ (satiationIter rep (t + 1) a).res :=
        Eq.mp (congrArg (fun x => x ≤ (satiationIter rep (t + 1) a).res) ih.1) h1
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ih.2.1 h2)
    show (satiationStep rep (satiationIter rep (t + 1) a)).floor = a.floor ∧
      (satiationStep rep (satiationIter rep (t + 1) a)).res < a.floor ∧
      (satiationStep rep (satiationIter rep (t + 1) a)).diversity = a.diversity
    rw [nar_sat_over rep _ hn]
    exact ⟨ih.1, Nat.lt_of_le_of_lt (nar_sub_le (satiationIter rep (t + 1) a).res rep) ih.2.1,
      ih.2.2⟩

/-- **Two-sided satiation / disgust sandwich (`satiation_repulsion_escapes_tong_vs_luan`).**
For a viable agent (`floor ≤ res`, positive floor) that has seen one motif:

1. **Zero repulsion locks `同`.** At every step the agent stays viable, its diversity stays `≤ 1`,
   its satiation is `sat + t`, and its motif stream is `HA1`'s `IsExhaustedTong` for the frozen
   predictor that always predicts the first motif.
2. **Bounded repulsion opens `和`.** For every push `0 < rep` with `floor + rep ≤ res`, the agent
   stays viable at every step, has diversity `≥ 2` after every step, and its motif stream is *not*
   exhausted by that frozen predictor.
3. **Over-headroom repulsion is `乱`.** For every push with `res < floor + rep`, the reserve is
   below the floor after every step from the first on.

So satiation repulsion is needed against lock-in and must be bounded by the headroom; both edges
are sharp at `rep = 0` and at `rep = res - floor`. -/
theorem satiation_repulsion_escapes_tong_vs_luan (a : SatiationAgent) (hFloor : 0 < a.floor)
    (hViable : a.floor ≤ a.res) (hOne : a.diversity = 1) :
    ((∀ t, a.floor ≤ (satiationIter 0 t a).res ∧ (satiationIter 0 t a).diversity ≤ 1 ∧
        (satiationIter 0 t a).sat = a.sat + t) ∧
      HarmonyAesthetics.IsExhaustedTong (fun _ => a.motif)
        (fun t => (satiationIter 0 t a).motif)) ∧
    (∀ rep, 0 < rep → a.floor + rep ≤ a.res →
      (∀ t, a.floor ≤ (satiationIter rep t a).res ∧
        2 ≤ (satiationIter rep (t + 1) a).diversity) ∧
      ¬ HarmonyAesthetics.IsExhaustedTong (fun _ => a.motif)
        (fun t => (satiationIter rep t a).motif)) ∧
    (∀ rep, a.res < a.floor + rep → ∀ t, (satiationIter rep (t + 1) a).res < a.floor) := by
  have hTongOrbit : ∀ t, a.floor ≤ (satiationIter 0 t a).res ∧
      (satiationIter 0 t a).diversity ≤ 1 ∧ (satiationIter 0 t a).sat = a.sat + t := by
    intro t
    have hEq := nar_zero_orbit a hViable t
    have hRes : a.floor ≤ (satiationIter 0 t a).res :=
      Eq.mpr (congrArg (fun x => a.floor ≤ x) (congrArg SatiationAgent.res hEq)) hViable
    have hDiv : (satiationIter 0 t a).diversity = 1 :=
      (congrArg SatiationAgent.diversity hEq).trans hOne
    have hDivLe : (satiationIter 0 t a).diversity ≤ 1 :=
      Eq.mpr (congrArg (fun x => x ≤ 1) hDiv) (Nat.le_refl 1)
    exact ⟨hRes, hDivLe, congrArg SatiationAgent.sat hEq⟩
  have hTong : HarmonyAesthetics.IsExhaustedTong (fun _ => a.motif)
      (fun t => (satiationIter 0 t a).motif) :=
    fun t => if_pos (congrArg SatiationAgent.motif (nar_zero_orbit a hViable t)).symm
  have hHe : ∀ rep, 0 < rep → a.floor + rep ≤ a.res →
      (∀ t, a.floor ≤ (satiationIter rep t a).res ∧
        2 ≤ (satiationIter rep (t + 1) a).diversity) ∧
      ¬ HarmonyAesthetics.IsExhaustedTong (fun _ => a.motif)
        (fun t => (satiationIter rep t a).motif) := by
    intro rep hRep hHead
    have hOrbit := nar_push_orbit rep a hRep hHead
    have hRun : ∀ t, a.floor ≤ (satiationIter rep t a).res ∧
        2 ≤ (satiationIter rep (t + 1) a).diversity := by
      intro t
      have hRes : a.floor ≤ (satiationIter rep t a).res :=
        Eq.mpr (congrArg (fun x => a.floor ≤ x) (hOrbit t).1) hViable
      have hDivEq : (satiationIter rep (t + 1) a).diversity = 1 + (t + 1) :=
        (hOrbit (t + 1)).2.2.trans (congrArg (fun x => x + (t + 1)) hOne)
      have hDiv : 2 ≤ (satiationIter rep (t + 1) a).diversity :=
        Eq.mpr (congrArg (fun x => 2 ≤ x) hDivEq) (Nat.succ_le_succ (nar_le_add_right 1 t))
      exact ⟨hRes, hDiv⟩
    have hNovel : ¬ HarmonyAesthetics.IsExhaustedTong (fun _ => a.motif)
        (fun t => (satiationIter rep t a).motif) := by
      intro hT
      have hm : (satiationIter rep 1 a).motif = a.motif + rep :=
        congrArg SatiationAgent.motif (nar_sat_within rep a hHead)
      have hne : ¬ (a.motif = (satiationIter rep 1 a).motif) := by
        intro heq
        have hself : a.motif = a.motif + rep := heq.trans hm
        have hlt : a.motif < a.motif + rep := nar_lt_add_pos_right a.motif hRep
        exact Nat.lt_irrefl a.motif (Eq.mp (congrArg (fun x => a.motif < x) hself.symm) hlt)
      have h1 : HarmonyAesthetics.noveltyResidual (fun _ => a.motif)
          (fun t => (satiationIter rep t a).motif) 1 = 1 := if_neg hne
      exact nar_succ_ne_zero 0 (h1.symm.trans (hT 1))
    exact ⟨hRun, hNovel⟩
  have hLuan : ∀ rep, a.res < a.floor + rep → ∀ t,
      (satiationIter rep (t + 1) a).res < a.floor :=
    fun rep hOver t => (nar_over_orbit rep a hFloor hOver t).2.1
  exact ⟨⟨hTongOrbit, hTong⟩, hHe, hLuan⟩

/-! ## §2. Monotone consonance trap vs. bounded dissonant excursion (`不协和`) -/

/-- A five-site consonance landscape: a shallow basin `{0, 1}` with its peak `2` at site `1`, a
dissonant barrier `0` at site `2`, and a higher plateau `3` at sites `3` and `4`. -/
def landscapeConsonance : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 3
  | 4 => 3
  | _ => 0

/-- A move to an adjacent site that never lowers consonance. -/
def MonoStep (p q : Nat) : Prop :=
  (q = p + 1 ∨ p = q + 1) ∧ landscapeConsonance p ≤ landscapeConsonance q

/-- Locally monotone, consonance-preserving search on the landscape. -/
def monoProcess : Process Nat Unit :=
  { step := fun p _ q => MonoStep p q }

/-- The two plateau sites, each as a target that should stay reachable. -/
def plateauTargets (g : Nat → Prop) : Prop :=
  g = (fun s => s = 3) ∨ g = (fun s => s = 4)

/-- The reserve a move draws: the consonance it gives up (zero for a move up). -/
def drawCost (p q : Nat) : Nat := landscapeConsonance p - landscapeConsonance q

/-- The depth of the dissonant barrier seen from the shallow peak. -/
def barrierDepth : Nat := landscapeConsonance 1 - landscapeConsonance 2

/-- A site together with the reserve left for dissonance. -/
structure ExcursionState where
  pos : Nat
  res : Nat

/-- A dissonant excursion move: to an adjacent site, paying its consonance drop from reserve, and
only if the reserve stays at or above `floor`. -/
def ExcStep (floor : Nat) (s s' : ExcursionState) : Prop :=
  (s'.pos = s.pos + 1 ∨ s.pos = s'.pos + 1) ∧ floor + drawCost s.pos s'.pos ≤ s.res ∧
    s'.res = s.res - drawCost s.pos s'.pos

/-- Excursion search with floor `floor`. -/
def excursionProcess (floor : Nat) : Process ExcursionState Unit :=
  { step := fun s _ s' => ExcStep floor s s' }

private theorem nar_mono_step : ∀ p q : Nat, p ≤ 1 → MonoStep p q → q ≤ 1
  | 0, q, _, hst => by
    rcases hst with ⟨hadj, _⟩
    cases hadj with
    | inl hq =>
      subst hq
      exact Nat.le_refl 1
    | inr hq => exact absurd hq.symm (nar_succ_ne_zero q)
  | 1, q, _, hst => by
    rcases hst with ⟨hadj, hc⟩
    cases hadj with
    | inl hq =>
      subst hq
      exact absurd hc (Nat.not_succ_le_zero 1)
    | inr hq =>
      have h0 : q = 0 := (Nat.succ.inj hq).symm
      subst h0
      exact Nat.zero_le 1
  | n + 2, _, hp, _ => absurd (Nat.le_of_succ_le_succ hp) (Nat.not_succ_le_zero n)

private theorem nar_peak_no_step : ∀ q : Nat, ¬ MonoStep 1 q := by
  intro q hst
  rcases hst with ⟨hadj, hc⟩
  cases hadj with
  | inl hq =>
    subst hq
    exact Nat.not_succ_le_zero 1 hc
  | inr hq =>
    have h0 : q = 0 := (Nat.succ.inj hq).symm
    subst h0
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hc)

private theorem nar_plateau_step : ∀ p q : Nat, (p = 3 ∨ p = 4) → MonoStep p q →
    (q = 3 ∨ q = 4) := by
  intro p q hp hst
  rcases hst with ⟨hadj, hc⟩
  rcases hp with hp | hp
  · subst hp
    cases hadj with
    | inl hq => exact Or.inr hq
    | inr hq =>
      have h2 : q = 2 := (Nat.succ.inj hq).symm
      subst h2
      exact absurd hc (Nat.not_succ_le_zero 2)
  · subst hp
    cases hadj with
    | inl hq =>
      subst hq
      exact absurd hc (Nat.not_succ_le_zero 2)
    | inr hq => exact Or.inl (Nat.succ.inj hq).symm

private theorem nar_mono_trace_stays : ∀ u as v, Trace monoProcess u as v → u ≤ 1 → v ≤ 1 := by
  intro u as v hT
  induction hT with
  | nil _ => exact fun h => h
  | cons hs _ ih =>
    intro hU
    exact ih (nar_mono_step _ _ hU hs)

private theorem nar_plateau_trace_stays : ∀ u as v, Trace monoProcess u as v →
    (u = 3 ∨ u = 4) → (v = 3 ∨ v = 4) := by
  intro u as v hT
  induction hT with
  | nil _ => exact fun h => h
  | cons hs _ ih =>
    intro hU
    exact ih (nar_plateau_step _ _ hU hs)

private theorem nar_exc_pos (floor r : Nat) : ∀ p q : Nat, p ≤ 1 → r < floor + barrierDepth →
    (q = p + 1 ∨ p = q + 1) → floor + drawCost p q ≤ r → q ≤ 1
  | 0, q, _, _, hadj, _ => by
    cases hadj with
    | inl hq =>
      subst hq
      exact Nat.le_refl 1
    | inr hq => exact absurd hq.symm (nar_succ_ne_zero q)
  | 1, q, _, hr, hadj, hd => by
    cases hadj with
    | inl hq =>
      subst hq
      exact absurd (Nat.lt_of_lt_of_le hr hd) (Nat.lt_irrefl r)
    | inr hq =>
      have h0 : q = 0 := (Nat.succ.inj hq).symm
      subst h0
      exact Nat.zero_le 1
  | n + 2, _, hp, _, _, _ => absurd (Nat.le_of_succ_le_succ hp) (Nat.not_succ_le_zero n)

private theorem nar_exc_step (floor : Nat) (u v : ExcursionState) (hp : u.pos ≤ 1)
    (hr : u.res < floor + barrierDepth) (hs : ExcStep floor u v) :
    v.pos ≤ 1 ∧ v.res < floor + barrierDepth := by
  rcases hs with ⟨hadj, hhead, hres⟩
  have hPos : v.pos ≤ 1 := nar_exc_pos floor u.res u.pos v.pos hp hr hadj hhead
  have hRes : v.res < floor + barrierDepth :=
    Eq.mpr (congrArg (fun x => x < floor + barrierDepth) hres)
      (Nat.lt_of_le_of_lt (nar_sub_le u.res (drawCost u.pos v.pos)) hr)
  exact ⟨hPos, hRes⟩

private theorem nar_exc_trace_stays (floor : Nat) : ∀ u as v,
    Trace (excursionProcess floor) u as v →
    (u.pos ≤ 1 ∧ u.res < floor + barrierDepth) → (v.pos ≤ 1 ∧ v.res < floor + barrierDepth) := by
  intro u as v hT
  induction hT with
  | nil _ => exact fun h => h
  | cons hs _ ih =>
    intro hU
    exact ih (nar_exc_step floor _ _ hU.1 hU.2 hs)

/-- **Monotone consonance trap vs. bounded dissonant excursion
(`monotone_consonance_trapped_vs_dissonant_excursion`).** On `landscapeConsonance`:

1. **Trap.** From every site of the shallow basin (`p ≤ 1`), every locally monotone
   consonance-preserving trajectory stays in the basin: the basin is in its own
   `Viability.Kernel` under `monoProcess`.
2. **One-point lock.** From the shallow peak (site `1`) no monotone move exists, so the only
   reachable site is the peak itself (`同`).
3. **Plural plateau.** Under the same monotone rule the plateau keeps both of its sites reachable
   from everywhere reachable (`OpenFuture` for `plateauTargets`, `和`), and its consonance `3`
   exceeds the shallow peak's `2`.
4. **Bounded excursion crosses.** If the barrier depth fits the headroom
   (`floor + barrierDepth ≤ res`), the excursion `1 → 2 → 3` is a trace of `excursionProcess floor`,
   and it lands on the plateau with reserve `res - barrierDepth ≥ floor`.
5. **Unfunded excursion cannot cross.** If `res < floor + barrierDepth`, every guarded excursion
   from the shallow peak stays in the shallow basin.

No consonance-only rule can find the higher harmony here; a dissonant passage paid from headroom
can, and the headroom needed is exactly the barrier depth. -/
theorem monotone_consonance_trapped_vs_dissonant_excursion (floor res : Nat) :
    (∀ p, p ≤ 1 → Viability.Kernel monoProcess (fun q => q ≤ 1) p) ∧
    (∀ q, Reach monoProcess 1 q → q = 1) ∧
    (OpenFuture monoProcess plateauTargets 3 ∧ landscapeConsonance 1 < landscapeConsonance 3) ∧
    (floor + barrierDepth ≤ res →
      Reach (excursionProcess floor) ⟨1, res⟩ ⟨3, res - barrierDepth⟩ ∧
        floor ≤ res - barrierDepth) ∧
    (res < floor + barrierDepth →
      ∀ s, Reach (excursionProcess floor) ⟨1, res⟩ s → s.pos ≤ 1) := by
  have hTrap : ∀ p, p ≤ 1 → Viability.Kernel monoProcess (fun q => q ≤ 1) p := by
    intro p hp t hReach
    rcases hReach with ⟨as, hTr⟩
    exact nar_mono_trace_stays p as t hTr hp
  have hPeak : ∀ q, Reach monoProcess 1 q → q = 1 := by
    intro q hReach
    rcases hReach with ⟨as, hTr⟩
    cases hTr with
    | nil _ => rfl
    | cons hs _ => exact absurd hs (nar_peak_no_step _)
  have hPlateau : OpenFuture monoProcess plateauTargets 3 := by
    intro t hReach g hg
    rcases hReach with ⟨as, hTr⟩
    have ht : t = 3 ∨ t = 4 := nar_plateau_trace_stays 3 as t hTr (Or.inl rfl)
    have s34 : monoProcess.step 3 () 4 := ⟨Or.inl rfl, Nat.le_refl 3⟩
    have s43 : monoProcess.step 4 () 3 := ⟨Or.inr rfl, Nat.le_refl 3⟩
    rcases hg with hg | hg
    · subst hg
      rcases ht with ht | ht
      · subst ht
        exact ⟨3, Reach.refl _ 3, rfl⟩
      · subst ht
        exact ⟨3, Reach.of_step s43, rfl⟩
    · subst hg
      rcases ht with ht | ht
      · subst ht
        exact ⟨4, Reach.of_step s34, rfl⟩
      · subst ht
        exact ⟨4, Reach.refl _ 4, rfl⟩
  have hHigher : landscapeConsonance 1 < landscapeConsonance 3 := Nat.le_refl 3
  have hCross : floor + barrierDepth ≤ res →
      Reach (excursionProcess floor) ⟨1, res⟩ ⟨3, res - barrierDepth⟩ ∧
        floor ≤ res - barrierDepth := by
    intro h
    have hd : floor ≤ res - barrierDepth := nar_le_sub_of_add_le barrierDepth floor res h
    have s12 : (excursionProcess floor).step ⟨1, res⟩ () ⟨2, res - barrierDepth⟩ :=
      ⟨Or.inl rfl, h, rfl⟩
    have hz : drawCost 2 3 = 0 := rfl
    have hd23 : floor + drawCost 2 3 ≤ res - barrierDepth :=
      Eq.mpr (congrArg (fun x => floor + x ≤ res - barrierDepth) hz) hd
    have hr23 : res - barrierDepth = res - barrierDepth - drawCost 2 3 :=
      (congrArg (fun x => res - barrierDepth - x) hz).symm
    have s23 : (excursionProcess floor).step ⟨2, res - barrierDepth⟩ () ⟨3, res - barrierDepth⟩ :=
      ⟨Or.inl rfl, hd23, hr23⟩
    exact ⟨⟨[(), ()], Trace.cons s12 (Trace.cons s23 (Trace.nil _))⟩, hd⟩
  have hBlocked : res < floor + barrierDepth →
      ∀ s, Reach (excursionProcess floor) ⟨1, res⟩ s → s.pos ≤ 1 := by
    intro hLow s hReach
    rcases hReach with ⟨as, hTr⟩
    exact (nar_exc_trace_stays floor _ as s hTr ⟨Nat.le_refl 1, hLow⟩).1
  exact ⟨hTrap, hPeak, ⟨hPlateau, hHigher⟩, hCross, hBlocked⟩

/-! ## §3. Trauma margin wall: rupture within headroom vs. trauma beyond it -/

/-- A reserve hit by a shock: a shock that fits the headroom (`floor + shock ≤ res`) is absorbed
and the reserve recovers in full; a shock that does not fit is taken from the reserve. -/
def shockStep (floor res shock : Nat) : Nat :=
  if floor + shock ≤ res then res else res - shock

/-- The reserve after `t` shocks of the sequence `shocks`, starting from `res₀`. -/
def reserveAfter (floor res₀ : Nat) (shocks : Nat → Nat) : Nat → Nat
  | 0 => res₀
  | t + 1 => shockStep floor (reserveAfter floor res₀ shocks t) (shocks t)

private theorem nar_shock_within (floor r s : Nat) (h : floor + s ≤ r) :
    shockStep floor r s = r :=
  if_pos h

private theorem nar_shock_over (floor r s : Nat) (hF : 0 < floor) (h : r < floor + s) :
    shockStep floor r s < floor := by
  have hn : ¬ (floor + s ≤ r) := fun hle => Nat.lt_irrefl r (Nat.lt_of_lt_of_le h hle)
  have he : shockStep floor r s = r - s := if_neg hn
  exact Eq.mpr (congrArg (fun x => x < floor) he) (nar_sub_lt_floor s r floor hF h)

private theorem nar_shock_below (floor r s : Nat) (h : r < floor) : shockStep floor r s < floor := by
  have hn : ¬ (floor + s ≤ r) := fun hle =>
    Nat.lt_irrefl r (Nat.lt_of_lt_of_le h (Nat.le_trans (nar_le_add_right floor s) hle))
  have he : shockStep floor r s = r - s := if_neg hn
  exact Eq.mpr (congrArg (fun x => x < floor) he) (Nat.lt_of_le_of_lt (nar_sub_le r s) h)

private theorem nar_reserve_recovers (floor res₀ : Nat) (shocks : Nat → Nat)
    (h : ∀ t, floor + shocks t ≤ res₀) : ∀ t, reserveAfter floor res₀ shocks t = res₀
  | 0 => rfl
  | t + 1 => by
    have ih := nar_reserve_recovers floor res₀ shocks h t
    show shockStep floor (reserveAfter floor res₀ shocks t) (shocks t) = res₀
    rw [ih]
    exact nar_shock_within floor res₀ (shocks t) (h t)

private theorem nar_trauma_persists (floor res₀ : Nat) (shocks : Nat → Nat) (hF : 0 < floor)
    (hOver : res₀ < floor + shocks 0) : ∀ t, reserveAfter floor res₀ shocks (t + 1) < floor
  | 0 => nar_shock_over floor res₀ (shocks 0) hF hOver
  | t + 1 =>
    nar_shock_below floor (reserveAfter floor res₀ shocks (t + 1)) (shocks (t + 1))
      (nar_trauma_persists floor res₀ shocks hF hOver t)

/-- **Trauma margin wall (`excursion_exceeding_headroom_causes_irreversible_trauma`).**
For a positive floor and any shock sequence:

1. **Exact line.** A single shock `s` leaves the reserve at or above the floor exactly when it
   fits the headroom: `floor + s ≤ res₀ ↔ floor ≤ shockStep floor res₀ s`.
2. **Generative tension.** If every shock fits the headroom, the reserve is `res₀` at every
   step: rupture within headroom is absorbed without loss.
3. **Trauma.** If the first shock exceeds the headroom (`res₀ < floor + shocks 0`), the reserve is
   below the floor at every step from the first on, whatever the later shocks — even none.

Item 3 rests on the model's premise that nothing recovers below the floor; what is proved is that
under this premise a single over-headroom shock is never undone. -/
theorem excursion_exceeding_headroom_causes_irreversible_trauma (floor res₀ : Nat)
    (shocks : Nat → Nat) (hFloor : 0 < floor) :
    (∀ s, floor + s ≤ res₀ ↔ floor ≤ shockStep floor res₀ s) ∧
    ((∀ t, floor + shocks t ≤ res₀) → ∀ t, reserveAfter floor res₀ shocks t = res₀) ∧
    (res₀ < floor + shocks 0 → ∀ t, reserveAfter floor res₀ shocks (t + 1) < floor) := by
  have hIff : ∀ s, floor + s ≤ res₀ ↔ floor ≤ shockStep floor res₀ s := by
    intro s
    constructor
    · intro h
      exact Eq.mpr (congrArg (fun x => floor ≤ x) (nar_shock_within floor res₀ s h))
        (Nat.le_trans (nar_le_add_right floor s) h)
    · intro hSafe
      match Nat.decLe (floor + s) res₀ with
      | .isTrue h => exact h
      | .isFalse hn =>
        exact absurd (Nat.lt_of_le_of_lt hSafe
          (nar_shock_over floor res₀ s hFloor (nar_lt_of_not_le hn))) (Nat.lt_irrefl floor)
  have hRecover : (∀ t, floor + shocks t ≤ res₀) → ∀ t, reserveAfter floor res₀ shocks t = res₀ :=
    nar_reserve_recovers floor res₀ shocks
  have hTrauma : res₀ < floor + shocks 0 → ∀ t, reserveAfter floor res₀ shocks (t + 1) < floor :=
    nar_trauma_persists floor res₀ shocks hFloor
  exact ⟨hIff, hRecover, hTrauma⟩

/-! ## §4. `Wabi-sabi` (`侘寂`) generative asymmetry vs. dead perfection vs. chaotic breakdown -/

/-- A piece of craft: `HA1`'s negative-space frame (capacity, fill, slack), a symmetry defect, a
reserve with its floor, and a co-creation port. -/
structure WabiCraft where
  frame : HarmonyAesthetics.NegativeSpaceFrame
  symDefect : Nat
  res : Nat
  floor : Nat
  portOpen : Bool

/-- The craft's slack is its frame's negative space. -/
def WabiCraft.slack (c : WabiCraft) : Nat := c.frame.slack

/-- The reserve after a perturbation `δ`: absorbed by slack when it fits, otherwise the excess is
drawn from the reserve. -/
def perturbRes (c : WabiCraft) (δ : Nat) : Nat :=
  if δ ≤ c.slack then c.res else c.res - (δ - c.slack)

/-- Imperfect asymmetric craft: a positive symmetry defect, positive slack, an open port, and a
viable reserve. -/
def IsWabiSabi (c : WabiCraft) : Prop :=
  0 < c.symDefect ∧ 0 < c.slack ∧ c.portOpen = true ∧ c.floor ≤ c.res

/-- Flawless perfection: no symmetry defect and no slack. -/
def IsDeadPerfection (c : WabiCraft) : Prop :=
  c.symDefect = 0 ∧ c.slack = 0

/-- Chaotic breakdown: no slack and the reserve already below the floor. -/
def IsChaoticBreakdown (c : WabiCraft) : Prop :=
  c.slack = 0 ∧ c.res < c.floor

private theorem nar_perturb_zero_slack (c : WabiCraft) (h : c.slack = 0) :
    ∀ δ, perturbRes c δ = c.res - δ
  | 0 => if_pos (Nat.zero_le c.slack)
  | d + 1 => by
    have hn : ¬ (d + 1 ≤ c.slack) := fun hle =>
      Nat.not_succ_le_zero d (Eq.mp (congrArg (fun x => d + 1 ≤ x) h) hle)
    have he : perturbRes c (d + 1) = c.res - ((d + 1) - c.slack) := if_neg hn
    exact he.trans (congrArg (fun x => c.res - ((d + 1) - x)) h)

/-- **`Wabi-sabi` generative asymmetry (`wabi_sabi_asymmetry_preserves_slack_and_open_future`).**

1. **`Wabi-sabi`.** Imperfect asymmetric craft absorbs every perturbation plus co-creation input
   that fits its slack without breaching capacity (`HA1`'s `negative_space_slack_and_co_creation_port`),
   keeps room for at least one co-creative input, leaves its reserve untouched and viable under
   every perturbation up to its slack, and is neither dead perfection nor chaotic breakdown.
2. **Dead perfection.** Zero-slack flawless craft admits no positive co-creation input, turns
   every perturbation `δ` into a reserve draw (`perturbRes c δ = res - δ`), and, with a positive
   floor, breaches the floor under every perturbation above its headroom.
3. **Chaotic breakdown.** Already outside viability, and below the floor after every perturbation.

The slack, not the symmetry defect, does the work in these dynamics; that imperfection is where
living craft keeps its slack is the reading this theorem is offered for, not something it proves. -/
theorem wabi_sabi_asymmetry_preserves_slack_and_open_future (c : WabiCraft) :
    (IsWabiSabi c →
      (∀ δ obsIn, δ + obsIn ≤ c.slack → c.frame.fill + δ + obsIn ≤ c.frame.cap) ∧
      c.frame.fill + 1 ≤ c.frame.cap ∧
      (∀ δ, δ ≤ c.slack → perturbRes c δ = c.res ∧ c.floor ≤ perturbRes c δ) ∧
      ¬ IsDeadPerfection c ∧ ¬ IsChaoticBreakdown c) ∧
    (IsDeadPerfection c →
      (∀ obsIn, 0 < obsIn → c.frame.cap < c.frame.fill + obsIn) ∧
      (∀ δ, perturbRes c δ = c.res - δ) ∧
      (0 < c.floor → ∀ δ, c.res < c.floor + δ → perturbRes c δ < c.floor)) ∧
    (IsChaoticBreakdown c → ¬ (c.floor ≤ c.res) ∧ ∀ δ, perturbRes c δ < c.floor) := by
  have hPort := HarmonyAesthetics.negative_space_slack_and_co_creation_port c.frame
  have hWabi : IsWabiSabi c →
      (∀ δ obsIn, δ + obsIn ≤ c.slack → c.frame.fill + δ + obsIn ≤ c.frame.cap) ∧
      c.frame.fill + 1 ≤ c.frame.cap ∧
      (∀ δ, δ ≤ c.slack → perturbRes c δ = c.res ∧ c.floor ≤ perturbRes c δ) ∧
      ¬ IsDeadPerfection c ∧ ¬ IsChaoticBreakdown c := by
    intro hw
    have hTol : ∀ δ obsIn, δ + obsIn ≤ c.slack → c.frame.fill + δ + obsIn ≤ c.frame.cap :=
      hPort.2
    have hRoom : c.frame.fill + 1 ≤ c.frame.cap := hPort.2 1 0 hw.2.1
    have hAbsorb : ∀ δ, δ ≤ c.slack → perturbRes c δ = c.res ∧ c.floor ≤ perturbRes c δ := by
      intro δ hδ
      have he : perturbRes c δ = c.res := if_pos hδ
      exact ⟨he, Eq.mpr (congrArg (fun x => c.floor ≤ x) he) hw.2.2.2⟩
    have hNotDead : ¬ IsDeadPerfection c := fun hd =>
      Nat.lt_irrefl 0 (Eq.mp (congrArg (fun x => 0 < x) hd.1) hw.1)
    have hNotChaos : ¬ IsChaoticBreakdown c := fun hc =>
      Nat.lt_irrefl 0 (Eq.mp (congrArg (fun x => 0 < x) hc.1) hw.2.1)
    exact ⟨hTol, hRoom, hAbsorb, hNotDead, hNotChaos⟩
  have hDead : IsDeadPerfection c →
      (∀ obsIn, 0 < obsIn → c.frame.cap < c.frame.fill + obsIn) ∧
      (∀ δ, perturbRes c δ = c.res - δ) ∧
      (0 < c.floor → ∀ δ, c.res < c.floor + δ → perturbRes c δ < c.floor) := by
    intro hd
    have hNoCo : ∀ obsIn, 0 < obsIn → c.frame.cap < c.frame.fill + obsIn := (hPort.1 hd.2).2
    have hDraw : ∀ δ, perturbRes c δ = c.res - δ := nar_perturb_zero_slack c hd.2
    have hBreach : 0 < c.floor → ∀ δ, c.res < c.floor + δ → perturbRes c δ < c.floor := by
      intro hF δ hOver
      exact Eq.mpr (congrArg (fun x => x < c.floor) (hDraw δ))
        (nar_sub_lt_floor δ c.res c.floor hF hOver)
    exact ⟨hNoCo, hDraw, hBreach⟩
  have hChaos : IsChaoticBreakdown c → ¬ (c.floor ≤ c.res) ∧ ∀ δ, perturbRes c δ < c.floor := by
    intro hc
    have hNotViable : ¬ (c.floor ≤ c.res) := fun hle =>
      Nat.lt_irrefl c.res (Nat.lt_of_lt_of_le hc.2 hle)
    have hStay : ∀ δ, perturbRes c δ < c.floor := fun δ =>
      Eq.mpr (congrArg (fun x => x < c.floor) (nar_perturb_zero_slack c hc.1 δ))
        (Nat.lt_of_le_of_lt (nar_sub_le c.res δ) hc.2)
    exact ⟨hNotViable, hStay⟩
  exact ⟨hWabi, hDead, hChaos⟩

end AestheticCognitionMirror
