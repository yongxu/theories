import Becoming.Kernel.Modal
import Becoming.Viability
import HarmonyAesthetics.DiagonalStyleAndSublime

/-!
# Taste Communities, Kitsch Inflation, Costly Canon, and the Hype Wall (`TasteCommunityAndStyleEvolution`)

Zero-axiom (`[]`, `Init`-only, no Mathlib) L1 module of row `HA2`, track `T2`: the multi-agent
cultural side of `HA1` (`HarmonyAesthetics`). `HA1` proved that a single frozen scorer ages a style
from `和` into `同` (`frozen_aesthetic_scorer_collapses_he_to_tong`) and that an internal-only
reading cannot tell truth from a sealed illusion. This module asks what happens when three parties
— creators who make styles, critics who endorse a canon, an audience that votes — select styles
together, and proves four things.

1. **The four-regime cycle** (`cultural_four_regime_cycle_inhabited`, with the transition laws
   `cheap_imitation_lands_in_kitsch` and `kitsch_exits_only_by_costly_diagonal_lift`). A
   three-party state moves through `AvantGarde → Canon → KitschInflation → DiagonalBreakthrough →
   Canon` along a checked `Trace`. The avant-garde carries positive novelty yet has no critic
   endorsement (it fails the coarse canon count); critic uptake needs plural styles and novelty and
   yields a plural canon (`和`); cheap imitation always lands in kitsch with one style and zero
   novelty residual (`同`); and the *only* step out of kitsch is a diagonal lift that pays a
   positive cost within the community's headroom.
2. **Popularity imitation collapses** (`popularity_imitation_collapses_canon_to_kitsch`). When
   every creator copies the top-voted existing template at zero signal cost, for *every* vote
   function and starting community: from step `1` on the number of distinct styles is at most `1`;
   it never rises; every creator's output is the template the popularity reader predicted, so the
   novelty residual is `0` at every step (`HA1`'s `IsExhaustedTong`); and the reserve never falls,
   so the collapse is cheap and viable, not a resource failure.
3. **Costly signal plus diagonal lift keeps a plural canon** (
   `costly_signal_and_diagonal_lift_preserves_plural_canon`). When a genuine creator pays a craft
   cost no larger than the headroom returned each round (`craftCost ≤ headroom`) and adds the
   diagonal lift of the canon (the canon's own prediction moved by one; `Nat.succ` has no fixed
   point, so the lift never equals the prediction), the community stays in a `Viability.Kernel` of
   "at least two styles and the next cost affordable", and the novelty residual against the
   canon predictor is `1` at every step, so the stream is never exhausted.
4. **The hype wall** (`popularity_consensus_blind_to_hype_bubble`, via
   `Becoming.Kernel.Modal.merged_reads_alike`). A grounded renewal (`wGenuineCulture`: open
   reality port, craft cost paid) and a coordinated hype bubble (`wHypeBubble`: closed port, no
   cost paid) show the same votes, endorsements and surface diversity. Every score reading only
   that consensus surface gives them the same value; every pass/fail gate that admits the genuine
   renewal admits the bubble; every certificate closed under the surface that accepts all grounded
   renewals accepts the bubble; and no judge on the surface is exact for grounded renewal. Adding a
   grounding probe (port and paid cost) separates them exactly
   (`grounded_probe_separates_hype_bubble`).

## Limitations & Failure Walls

What is not proved: that any actual art world, platform, critic culture, audience, or AI
recommender meets these premises (Rule 2: applying a theorem is a recognition, and finite passing
observations never certify premises, `验 ⊭`). The cycle of §1 is one inhabited trace with
declared transition guards, not a claim that cultures must cycle or cycle in this order. §2 models
imitation as *every* creator copying the top template in one step; incomplete or noisy imitation is
left to the stress lab. §3 assumes the paid craft cost is irreproducible and that the headroom is
returned every round; if a hype operator can pay the same cost (sybil accounts buying the probe),
the grounding probe of §4 no longer separates — that is the pre-registered failure wall `WALL-T2`
of the lab (`experiments/aesthetic-cognition-mirror-lab/t2_taste_community/`), where correlated
sybil bots and finite-sample noise defeat finite consensus monitors. Nothing here is normative:
none of these dynamics entails that a canon, a style, or novelty *ought* to be preferred (`独 ⊭`).
-/

namespace AestheticCognitionMirror

/-! ## §0. Constructive helpers on `Nat` and style lists (structural recursion only) -/

private def tcBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => tcBeq a b

private theorem tc_beq_self : ∀ n : Nat, tcBeq n n = true
  | 0 => rfl
  | n + 1 => tc_beq_self n

private theorem tc_ne_succ : ∀ n : Nat, n ≠ n + 1
  | 0 => fun h => Nat.noConfusion h
  | n + 1 => fun h => tc_ne_succ n (Nat.succ.inj h)

/-- Whether a style template occurs in a list of live templates. -/
def styleMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => tcBeq x y || styleMem x ys

/-- Number of distinct live style templates (the community's style diversity). -/
def styleDiversity : List Nat → Nat
  | [] => 0
  | x :: xs => if styleMem x xs = true then styleDiversity xs else styleDiversity xs + 1

private theorem tc_mem_head (c : Nat) (zs : List Nat) : styleMem c (c :: zs) = true := by
  show (tcBeq c c || styleMem c zs) = true
  cases hB : tcBeq c c with
  | true => rfl
  | false => exact Bool.noConfusion ((tc_beq_self c).symm.trans hB)

private theorem tc_mem_succ_single : ∀ a : Nat, styleMem (a + 1) [a] = false
  | 0 => rfl
  | a + 1 => tc_mem_succ_single a

private theorem tc_diversity_dup (c : Nat) (zs : List Nat) :
    styleDiversity (c :: c :: zs) = styleDiversity (c :: zs) := by
  have hMem : styleMem c (c :: zs) = true := tc_mem_head c zs
  show (if styleMem c (c :: zs) = true then styleDiversity (c :: zs)
      else styleDiversity (c :: zs) + 1) = styleDiversity (c :: zs)
  exact if_pos hMem

private theorem tc_diversity_pos : ∀ (x : Nat) (xs : List Nat), 1 ≤ styleDiversity (x :: xs)
  | _, [] => Nat.le_refl 1
  | x, y :: ys => by
    show 1 ≤ (if styleMem x (y :: ys) = true then styleDiversity (y :: ys)
      else styleDiversity (y :: ys) + 1)
    cases styleMem x (y :: ys) with
    | true => exact tc_diversity_pos y ys
    | false => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem tc_diversity_const (c : Nat) :
    ∀ l : List Nat, styleDiversity (l.map (fun _ => c)) ≤ 1
  | [] => Nat.zero_le 1
  | _ :: xs =>
    have ih : styleDiversity (xs.map (fun _ => c)) ≤ 1 := tc_diversity_const c xs
    match xs, ih with
    | [], _ => Nat.le_refl 1
    | _ :: zs, ihTail =>
      Nat.le_trans (Nat.le_of_eq (tc_diversity_dup c (zs.map (fun _ => c)))) ihTail

private theorem tc_map_const_le (c : Nat) :
    ∀ l : List Nat, styleDiversity (l.map (fun _ => c)) ≤ styleDiversity l
  | [] => Nat.le_refl 0
  | x :: xs => Nat.le_trans (tc_diversity_const c (x :: xs)) (tc_diversity_pos x xs)

private theorem tc_mem_map_const (k x : Nat) :
    ∀ l : List Nat, x ∈ l.map (fun _ => k) → x = k
  | [], h => by
    have h' : x ∈ ([] : List Nat) := h
    cases h'
  | _ :: ys, h => by
    have h' : x ∈ k :: ys.map (fun _ => k) := h
    cases h' with
    | head => rfl
    | tail _ hT => exact tc_mem_map_const k x ys hT

private theorem tc_diversity_pair (a : Nat) : styleDiversity [a + 1, a] = 2 := by
  have hNot : ¬ (styleMem (a + 1) [a] = true) :=
    fun h => Bool.noConfusion ((tc_mem_succ_single a).symm.trans h)
  show (if styleMem (a + 1) [a] = true then styleDiversity [a]
      else styleDiversity [a] + 1) = 2
  exact if_neg hNot

/-! ## §1. The Creator–Critic–Audience four-regime cycle -/

/-- The four cultural regimes of a taste community. -/
inductive CulturalRegime where
  | AvantGarde
  | Canon
  | KitschInflation
  | DiagonalBreakthrough

/-- Readouts of the three parties: creators (`diversity` of live styles, `novelty` residual against
the critics' canon predictor), critics (`endorsed` styles in the canon), the audience (`votes` on the
top template), and the community's `headroom` for costly signals. -/
structure TasteState where
  regime : CulturalRegime
  diversity : Nat
  novelty : Nat
  endorsed : Nat
  votes : Nat
  headroom : Nat

/-- Coarse canon consensus: at least one style is endorsed by the critics. -/
def CoarseCanonConsensus (s : TasteState) : Prop :=
  1 ≤ s.endorsed

/-- Plural canon (`和`): plural styles, positive novelty residual, and critic endorsement. -/
def PluralCanonHe (s : TasteState) : Prop :=
  2 ≤ s.diversity ∧ 1 ≤ s.novelty ∧ 1 ≤ s.endorsed

/-- Kitsch (`同`): at most one live style and zero novelty residual. -/
def KitschTong (s : TasteState) : Prop :=
  s.diversity ≤ 1 ∧ s.novelty = 0

/-- Heterogeneity recovered: plural styles carrying positive novelty. -/
def HeterogeneityRecovered (s : TasteState) : Prop :=
  2 ≤ s.diversity ∧ 1 ≤ s.novelty

/-- Events: critics take up a style; creators imitate cheaply; a creator pays `cost` for a diagonal
lift. -/
inductive CulturalEvent where
  | criticUptake
  | cheapImitation
  | diagonalLift (cost : Nat)

/-- Critic uptake: every live style is endorsed and the audience adds a vote. -/
def uptakeOf (s : TasteState) : TasteState :=
  ⟨CulturalRegime.Canon, s.diversity, s.novelty, s.diversity, s.votes + 1, s.headroom⟩

/-- Cheap imitation: all creators copy one template; votes concentrate on it. -/
def imitationOf (s : TasteState) : TasteState :=
  ⟨CulturalRegime.KitschInflation, 1, 0, s.endorsed, s.votes + s.diversity, s.headroom⟩

/-- Diagonal lift: a creator pays `cost` from headroom and adds a style off the canon's diagonal; the
new style is not yet endorsed. -/
def liftOf (cost : Nat) (s : TasteState) : TasteState :=
  ⟨CulturalRegime.DiagonalBreakthrough, 2, 1, 0, s.votes, s.headroom - cost⟩

/-- Guarded transitions of the taste community. -/
def tasteStep (s : TasteState) : CulturalEvent → TasteState → Prop
  | .criticUptake, t =>
    (s.regime = CulturalRegime.AvantGarde ∨ s.regime = CulturalRegime.DiagonalBreakthrough) ∧
      HeterogeneityRecovered s ∧ t = uptakeOf s
  | .cheapImitation, t => s.regime = CulturalRegime.Canon ∧ t = imitationOf s
  | .diagonalLift cost, t =>
    s.regime = CulturalRegime.KitschInflation ∧ 1 ≤ cost ∧ cost ≤ s.headroom ∧ t = liftOf cost s

def tasteProcess : Generative.Process TasteState CulturalEvent :=
  { step := tasteStep }

/-- An avant-garde seed: two styles, novelty `1`, no endorsement yet, no votes, headroom `3`. -/
def avantGardeSeed : TasteState :=
  ⟨CulturalRegime.AvantGarde, 2, 1, 0, 0, 3⟩

def canonStage : TasteState := uptakeOf avantGardeSeed
def kitschStage : TasteState := imitationOf canonStage
def breakthroughStage : TasteState := liftOf 1 kitschStage
def renewedCanon : TasteState := uptakeOf breakthroughStage

/-- **Four-regime cultural cycle (`cultural_four_regime_cycle_inhabited`).**
The trace `criticUptake, cheapImitation, diagonalLift 1, criticUptake` runs from the avant-garde seed
through `Canon`, `KitschInflation` and `DiagonalBreakthrough` back to a renewed `Canon`. The
avant-garde fails the coarse canon count while carrying novelty `1`; the canon is plural (`和`);
kitsch has one style and zero novelty (`同`); the breakthrough recovers plural styles with novelty
and, like the avant-garde, is not yet endorsed; the renewed canon is plural again. -/
theorem cultural_four_regime_cycle_inhabited :
    Generative.Trace tasteProcess avantGardeSeed
      [CulturalEvent.criticUptake, CulturalEvent.cheapImitation, CulturalEvent.diagonalLift 1,
        CulturalEvent.criticUptake] renewedCanon ∧
    [avantGardeSeed.regime, canonStage.regime, kitschStage.regime, breakthroughStage.regime,
        renewedCanon.regime] =
      [CulturalRegime.AvantGarde, CulturalRegime.Canon, CulturalRegime.KitschInflation,
        CulturalRegime.DiagonalBreakthrough, CulturalRegime.Canon] ∧
    (¬ CoarseCanonConsensus avantGardeSeed ∧ 1 ≤ avantGardeSeed.novelty) ∧
    PluralCanonHe canonStage ∧
    KitschTong kitschStage ∧
    (HeterogeneityRecovered breakthroughStage ∧ ¬ CoarseCanonConsensus breakthroughStage) ∧
    PluralCanonHe renewedCanon := by
  have h12 : 1 ≤ 2 := Nat.le.step (Nat.le_refl 1)
  have h13 : 1 ≤ 3 := Nat.le.step h12
  have hNo : ¬ (1 ≤ 0) := Nat.not_succ_le_zero 0
  have s1 : tasteProcess.step avantGardeSeed CulturalEvent.criticUptake canonStage :=
    ⟨Or.inl rfl, ⟨Nat.le_refl 2, Nat.le_refl 1⟩, rfl⟩
  have s2 : tasteProcess.step canonStage CulturalEvent.cheapImitation kitschStage :=
    ⟨rfl, rfl⟩
  have s3 : tasteProcess.step kitschStage (CulturalEvent.diagonalLift 1) breakthroughStage :=
    ⟨rfl, ⟨Nat.le_refl 1, ⟨h13, rfl⟩⟩⟩
  have s4 : tasteProcess.step breakthroughStage CulturalEvent.criticUptake renewedCanon :=
    ⟨Or.inr rfl, ⟨Nat.le_refl 2, Nat.le_refl 1⟩, rfl⟩
  have hTrace : Generative.Trace tasteProcess avantGardeSeed
      [CulturalEvent.criticUptake, CulturalEvent.cheapImitation, CulturalEvent.diagonalLift 1,
        CulturalEvent.criticUptake] renewedCanon :=
    Generative.Trace.cons s1 (Generative.Trace.cons s2 (Generative.Trace.cons s3
      (Generative.Trace.cons s4 (Generative.Trace.nil renewedCanon))))
  have hAvant : ¬ CoarseCanonConsensus avantGardeSeed ∧ 1 ≤ avantGardeSeed.novelty :=
    ⟨hNo, Nat.le_refl 1⟩
  have hCanon : PluralCanonHe canonStage := ⟨Nat.le_refl 2, ⟨Nat.le_refl 1, h12⟩⟩
  have hKitsch : KitschTong kitschStage := ⟨Nat.le_refl 1, rfl⟩
  have hBreak : HeterogeneityRecovered breakthroughStage ∧
      ¬ CoarseCanonConsensus breakthroughStage :=
    ⟨⟨Nat.le_refl 2, Nat.le_refl 1⟩, hNo⟩
  have hRenew : PluralCanonHe renewedCanon := ⟨Nat.le_refl 2, ⟨Nat.le_refl 1, h12⟩⟩
  exact ⟨hTrace, rfl, hAvant, hCanon, hKitsch, hBreak, hRenew⟩

/-- **Cheap imitation always lands in kitsch (`cheap_imitation_lands_in_kitsch`).** Every
`cheapImitation` step ends in `KitschInflation` with one style and zero novelty residual. -/
theorem cheap_imitation_lands_in_kitsch (s t : TasteState)
    (hStep : tasteProcess.step s CulturalEvent.cheapImitation t) :
    t.regime = CulturalRegime.KitschInflation ∧ KitschTong t := by
  have hS : s.regime = CulturalRegime.Canon ∧ t = imitationOf s := hStep
  have hT : t = imitationOf s := hS.2
  subst hT
  exact ⟨rfl, ⟨Nat.le_refl 1, rfl⟩⟩

/-- **Kitsch exits only by a costly diagonal lift (`kitsch_exits_only_by_costly_diagonal_lift`).**
From `KitschInflation`, every admissible step is a `diagonalLift cost` with `1 ≤ cost ≤ headroom`,
and it lands in `DiagonalBreakthrough` with heterogeneity recovered: neither critic uptake nor
further imitation leaves kitsch. -/
theorem kitsch_exits_only_by_costly_diagonal_lift (s t : TasteState) (e : CulturalEvent)
    (hKitsch : s.regime = CulturalRegime.KitschInflation) (hStep : tasteProcess.step s e t) :
    t.regime = CulturalRegime.DiagonalBreakthrough ∧ HeterogeneityRecovered t ∧
      ∃ cost, e = CulturalEvent.diagonalLift cost ∧ 1 ≤ cost ∧ cost ≤ s.headroom := by
  cases e with
  | criticUptake =>
    have hS : (s.regime = CulturalRegime.AvantGarde ∨
        s.regime = CulturalRegime.DiagonalBreakthrough) ∧
        HeterogeneityRecovered s ∧ t = uptakeOf s := hStep
    cases hS.1 with
    | inl h =>
      have hc : CulturalRegime.KitschInflation = CulturalRegime.AvantGarde := hKitsch.symm.trans h
      cases hc
    | inr h =>
      have hc : CulturalRegime.KitschInflation = CulturalRegime.DiagonalBreakthrough :=
        hKitsch.symm.trans h
      cases hc
  | cheapImitation =>
    have hS : s.regime = CulturalRegime.Canon ∧ t = imitationOf s := hStep
    have hc : CulturalRegime.KitschInflation = CulturalRegime.Canon := hKitsch.symm.trans hS.1
    cases hc
  | diagonalLift cost =>
    have hS : s.regime = CulturalRegime.KitschInflation ∧ 1 ≤ cost ∧ cost ≤ s.headroom ∧
        t = liftOf cost s := hStep
    have hCost : 1 ≤ cost := hS.2.1
    have hFit : cost ≤ s.headroom := hS.2.2.1
    have hT : t = liftOf cost s := hS.2.2.2
    subst hT
    have hH : HeterogeneityRecovered (liftOf cost s) := ⟨Nat.le_refl 2, Nat.le_refl 1⟩
    exact ⟨rfl, hH, cost, rfl, hCost, hFit⟩

/-! ## §2–§3. One community model: popularity imitation vs. costly diagonal canon -/

/-- How creators renew their templates each round. `popularityFollower` copies the top-voted
template at zero signal cost; `costlyDiagonal craftCost` keeps the canon template and pays
`craftCost` to add its diagonal lift. -/
inductive CreatorPolicy where
  | popularityFollower
  | costlyDiagonal (craftCost : Nat)

def signalCost : CreatorPolicy → Nat
  | .popularityFollower => 0
  | .costlyDiagonal k => k

/-- A taste community: its live style templates and its reserve for costly signals. -/
structure TasteCommunity where
  templates : List Nat
  reserve : Nat

/-- Running top-vote scan: a later template replaces `best` only with strictly more votes. -/
def topVotedFrom (votes : Nat → Nat) (best : Nat) : List Nat → Nat
  | [] => best
  | y :: ys => topVotedFrom votes (if Nat.blt (votes best) (votes y) = true then y else best) ys

/-- The top-voted template (earliest wins ties); `0` for an empty community. -/
def topVotedTemplate (votes : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => topVotedFrom votes x xs

/-- The lead creator's template (`0` for an empty community). -/
def leadStyle : List Nat → Nat
  | [] => 0
  | x :: _ => x

def nextTemplates (votes : Nat → Nat) : CreatorPolicy → List Nat → List Nat
  | .popularityFollower, l => l.map (fun _ => topVotedTemplate votes l)
  | .costlyDiagonal _, l => [topVotedTemplate votes l + 1, topVotedTemplate votes l]

/-- One round: templates renew under the policy; the reserve pays the signal cost and receives the
community's grounded `headroom`. -/
def communityNext (votes : Nat → Nat) (headroom : Nat) (p : CreatorPolicy)
    (c : TasteCommunity) : TasteCommunity :=
  ⟨nextTemplates votes p c.templates, c.reserve - signalCost p + headroom⟩

def communityRun (votes : Nat → Nat) (headroom : Nat) (p : CreatorPolicy)
    (c₀ : TasteCommunity) : Nat → TasteCommunity
  | 0 => c₀
  | t + 1 => communityNext votes headroom p (communityRun votes headroom p c₀ t)

def communityProcess (votes : Nat → Nat) (headroom : Nat) (p : CreatorPolicy) :
    Generative.Process TasteCommunity Unit :=
  { step := fun c _ c' => c' = communityNext votes headroom p c }

/-- The popularity reader's prediction at round `t`: the top-voted template. -/
def canonPrediction (votes : Nat → Nat) (headroom : Nat) (p : CreatorPolicy)
    (c₀ : TasteCommunity) (t : Nat) : Nat :=
  topVotedTemplate votes (communityRun votes headroom p c₀ t).templates

/-- What the lead creator actually makes in the next round. -/
def leadMotif (votes : Nat → Nat) (headroom : Nat) (p : CreatorPolicy)
    (c₀ : TasteCommunity) (t : Nat) : Nat :=
  leadStyle (communityRun votes headroom p c₀ (t + 1)).templates

private theorem tc_lead_map_top (votes : Nat → Nat) :
    ∀ l : List Nat, leadStyle (l.map (fun _ => topVotedTemplate votes l)) = topVotedTemplate votes l
  | [] => rfl
  | _ :: _ => rfl

/-- **Popularity imitation collapses canon to kitsch (`popularity_imitation_collapses_canon_to_kitsch`).**
For every vote function, headroom and starting community, under `popularityFollower`:
1. from step `1` on at most one distinct style is live;
2. style diversity never rises;
3. every creator's template at step `t + 1` is the popularity reader's prediction at step `t`;
4. the lead creator's novelty residual against that prediction is `0` at every step
   (`HarmonyAesthetics.IsExhaustedTong`);
5. the reserve never falls below its start: the collapse costs nothing and stays viable. -/
theorem popularity_imitation_collapses_canon_to_kitsch (votes : Nat → Nat) (headroom : Nat)
    (c₀ : TasteCommunity) :
    (∀ t, styleDiversity
        (communityRun votes headroom CreatorPolicy.popularityFollower c₀ (t + 1)).templates ≤ 1) ∧
    (∀ t, styleDiversity
        (communityRun votes headroom CreatorPolicy.popularityFollower c₀ (t + 1)).templates ≤
      styleDiversity (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).templates) ∧
    (∀ t x, x ∈ (communityRun votes headroom CreatorPolicy.popularityFollower c₀ (t + 1)).templates →
      x = canonPrediction votes headroom CreatorPolicy.popularityFollower c₀ t) ∧
    HarmonyAesthetics.IsExhaustedTong
      (canonPrediction votes headroom CreatorPolicy.popularityFollower c₀)
      (leadMotif votes headroom CreatorPolicy.popularityFollower c₀) ∧
    (∀ t, c₀.reserve ≤
      (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).reserve) := by
  have hCollapse : ∀ t, styleDiversity
      (communityRun votes headroom CreatorPolicy.popularityFollower c₀ (t + 1)).templates ≤ 1 :=
    fun t => tc_diversity_const (canonPrediction votes headroom CreatorPolicy.popularityFollower c₀ t)
      (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).templates
  have hMono : ∀ t, styleDiversity
      (communityRun votes headroom CreatorPolicy.popularityFollower c₀ (t + 1)).templates ≤
      styleDiversity (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).templates :=
    fun t => tc_map_const_le (canonPrediction votes headroom CreatorPolicy.popularityFollower c₀ t)
      (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).templates
  have hCopy : ∀ t x,
      x ∈ (communityRun votes headroom CreatorPolicy.popularityFollower c₀ (t + 1)).templates →
      x = canonPrediction votes headroom CreatorPolicy.popularityFollower c₀ t :=
    fun t x hx => tc_mem_map_const (canonPrediction votes headroom CreatorPolicy.popularityFollower c₀ t)
      x (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).templates hx
  have hExhaust : HarmonyAesthetics.IsExhaustedTong
      (canonPrediction votes headroom CreatorPolicy.popularityFollower c₀)
      (leadMotif votes headroom CreatorPolicy.popularityFollower c₀) := by
    intro t
    have hLead : canonPrediction votes headroom CreatorPolicy.popularityFollower c₀ t =
        leadMotif votes headroom CreatorPolicy.popularityFollower c₀ t :=
      (tc_lead_map_top votes
        (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).templates).symm
    show (if canonPrediction votes headroom CreatorPolicy.popularityFollower c₀ t =
        leadMotif votes headroom CreatorPolicy.popularityFollower c₀ t then 0 else 1) = 0
    exact if_pos hLead
  have hReserve : ∀ t, c₀.reserve ≤
      (communityRun votes headroom CreatorPolicy.popularityFollower c₀ t).reserve := by
    intro t
    induction t with
    | zero => exact Nat.le_refl c₀.reserve
    | succ n ih =>
      exact Nat.le_trans ih (Nat.le_add_right
        (communityRun votes headroom CreatorPolicy.popularityFollower c₀ n).reserve headroom)
  exact ⟨hCollapse, hMono, hCopy, hExhaust, hReserve⟩

/-- Plural canon kept viable: at least two distinct styles, and the next craft cost affordable. -/
def PluralCanonViable (craftCost : Nat) (c : TasteCommunity) : Prop :=
  2 ≤ styleDiversity c.templates ∧ craftCost ≤ c.reserve

private theorem tc_costly_next_viable (votes : Nat → Nat) (craftCost headroom : Nat)
    (hFit : craftCost ≤ headroom) (c : TasteCommunity) :
    PluralCanonViable craftCost
      (communityNext votes headroom (CreatorPolicy.costlyDiagonal craftCost) c) := by
  have hDiv : styleDiversity
      [topVotedTemplate votes c.templates + 1, topVotedTemplate votes c.templates] = 2 :=
    tc_diversity_pair (topVotedTemplate votes c.templates)
  have hRes : craftCost ≤ c.reserve - craftCost + headroom :=
    Nat.le_trans hFit (Nat.le_add_left headroom (c.reserve - craftCost))
  exact ⟨Nat.le_of_eq hDiv.symm, hRes⟩

/-- **Costly signal plus diagonal lift preserves a plural canon
(`costly_signal_and_diagonal_lift_preserves_plural_canon`).**
If the craft cost fits the headroom returned each round (`craftCost ≤ headroom`) and the start is a
viable plural canon, then under `costlyDiagonal craftCost`:
1. the start lies in the `Viability.Kernel` of `PluralCanonViable craftCost`: every reachable
   community keeps at least two styles and can pay the next cost;
2. style diversity is at least `2` at every step;
3. the lead creator's novelty residual against the canon prediction is `1` at every step
   (the diagonal lift is the prediction moved by one, so it never matches it);
4. hence the stream is never exhausted (`¬ HarmonyAesthetics.IsExhaustedTong`). -/
theorem costly_signal_and_diagonal_lift_preserves_plural_canon (votes : Nat → Nat)
    (craftCost headroom : Nat) (hFit : craftCost ≤ headroom)
    (c₀ : TasteCommunity) (hInit : PluralCanonViable craftCost c₀) :
    Becoming.Viability.Kernel
      (communityProcess votes headroom (CreatorPolicy.costlyDiagonal craftCost))
      (PluralCanonViable craftCost) c₀ ∧
    (∀ t, 2 ≤ styleDiversity
      (communityRun votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t).templates) ∧
    (∀ t, HarmonyAesthetics.noveltyResidual
      (canonPrediction votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀)
      (leadMotif votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀) t = 1) ∧
    ¬ HarmonyAesthetics.IsExhaustedTong
      (canonPrediction votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀)
      (leadMotif votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀) := by
  have hInv : Becoming.Invariant
      (communityProcess votes headroom (CreatorPolicy.costlyDiagonal craftCost))
      (PluralCanonViable craftCost) := by
    intro c _ c' hStep _
    have hEq : c' = communityNext votes headroom (CreatorPolicy.costlyDiagonal craftCost) c :=
      hStep
    rw [hEq]
    exact tc_costly_next_viable votes craftCost headroom hFit c
  have hKernel : Becoming.Viability.Kernel
      (communityProcess votes headroom (CreatorPolicy.costlyDiagonal craftCost))
      (PluralCanonViable craftCost) c₀ :=
    fun t hReach => Becoming.Invariant.reach hInv hReach hInit
  have hRun : ∀ t, PluralCanonViable craftCost
      (communityRun votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ n _ =>
      exact tc_costly_next_viable votes craftCost headroom hFit
        (communityRun votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ n)
  have hDiv : ∀ t, 2 ≤ styleDiversity
      (communityRun votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t).templates :=
    fun t => (hRun t).1
  have hNov : ∀ t, HarmonyAesthetics.noveltyResidual
      (canonPrediction votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀)
      (leadMotif votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀) t = 1 := by
    intro t
    have hNe : ¬ (canonPrediction votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t =
        leadMotif votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t) :=
      tc_ne_succ (canonPrediction votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t)
    show (if canonPrediction votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t =
        leadMotif votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀ t then 0 else 1) = 1
    exact if_neg hNe
  have hOpen : ¬ HarmonyAesthetics.IsExhaustedTong
      (canonPrediction votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀)
      (leadMotif votes headroom (CreatorPolicy.costlyDiagonal craftCost) c₀) :=
    fun hEx => Nat.noConfusion ((hEx 0).symm.trans (hNov 0))
  exact ⟨hKernel, hDiv, hNov, hOpen⟩

/-! ## §4. The hype wall: consensus without grounding cannot tell renewal from a bubble -/

/-- A culture as two readings: the consensus surface (`votes`, critic `endorsements`, surface style
`diversity`) and its grounding (`portOpen` to external reality, irreproducible `craftPaid`). -/
structure CultureWorld where
  votes : Nat
  endorsements : Nat
  diversity : Nat
  portOpen : Bool
  craftPaid : Nat

/-- Genuine grounded canon renewal. -/
def wGenuineCulture : CultureWorld := ⟨40, 3, 2, true, 5⟩

/-- A coordinated hype bubble: the same surface, no grounding, no cost paid. -/
def wHypeBubble : CultureWorld := ⟨40, 3, 2, false, 0⟩

/-- What an ungrounded consensus reader sees. -/
def consensusSurface (w : CultureWorld) : Nat × Nat × Nat :=
  (w.votes, w.endorsements, w.diversity)

/-- What a grounding probe sees. -/
def groundingProbe (w : CultureWorld) : Bool × Nat :=
  (w.portOpen, w.craftPaid)

/-- Grounded renewal (`真` side): an open reality port and a paid craft cost. -/
def GroundedRenewal (w : CultureWorld) : Prop :=
  w.portOpen = true ∧ 1 ≤ w.craftPaid

/-- **Every consensus score is alike on renewal and bubble (`consensus_score_alike`).** Direct
instance of `Becoming.Kernel.Modal.merged_reads_alike` at the consensus surface. -/
theorem consensus_score_alike {V : Type} (score : Nat × Nat × Nat → V) :
    score (consensusSurface wGenuineCulture) = score (consensusSurface wHypeBubble) :=
  Becoming.Kernel.Modal.merged_reads_alike (reads := fun (w v : V) => w = v) (same := Eq)
    (fun _ _ _ ha hb => ha.symm.trans hb) (judge := score)
    (k := consensusSurface wGenuineCulture) (k' := consensusSurface wHypeBubble) rfl rfl rfl

/-- **Hype-bubble indistinguishability (`popularity_consensus_blind_to_hype_bubble`).**
The genuine renewal and the hype bubble share one consensus surface, yet only the first is
grounded. Hence: every score on the surface gives them the same value; every pass/fail gate on the
surface that admits the renewal admits the bubble; every certificate closed under "same surface"
that accepts all grounded renewals accepts the bubble (hype capture); and no judge on the surface
decides grounded renewal exactly. -/
theorem popularity_consensus_blind_to_hype_bubble :
    consensusSurface wGenuineCulture = consensusSurface wHypeBubble ∧
    (GroundedRenewal wGenuineCulture ∧ ¬ GroundedRenewal wHypeBubble) ∧
    (∀ (V : Type) (score : Nat × Nat × Nat → V),
      score (consensusSurface wGenuineCulture) = score (consensusSurface wHypeBubble)) ∧
    (∀ gate : Nat × Nat × Nat → Bool,
      gate (consensusSurface wGenuineCulture) = true →
        gate (consensusSurface wHypeBubble) = true) ∧
    (∀ cert : CultureWorld → Prop,
      Becoming.Kernel.Modal.Closed (fun a b => consensusSurface a = consensusSurface b) cert →
      (∀ w, GroundedRenewal w → cert w) → cert wHypeBubble) ∧
    ¬ ∃ judge : Nat × Nat × Nat → Prop,
      ∀ w, (judge (consensusSurface w) ↔ GroundedRenewal w) := by
  have h15 : 1 ≤ 5 := Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 1))))
  have hSurf : consensusSurface wGenuineCulture = consensusSurface wHypeBubble := rfl
  have hG : GroundedRenewal wGenuineCulture := ⟨rfl, h15⟩
  have hNotH : ¬ GroundedRenewal wHypeBubble := fun h => Bool.noConfusion h.1
  have hScore : ∀ (V : Type) (score : Nat × Nat × Nat → V),
      score (consensusSurface wGenuineCulture) = score (consensusSurface wHypeBubble) :=
    fun V score => consensus_score_alike (V := V) score
  have hGate : ∀ gate : Nat × Nat × Nat → Bool,
      gate (consensusSurface wGenuineCulture) = true →
        gate (consensusSurface wHypeBubble) = true :=
    fun gate hPass => (consensus_score_alike gate).symm.trans hPass
  have hCapture : ∀ cert : CultureWorld → Prop,
      Becoming.Kernel.Modal.Closed (fun a b => consensusSurface a = consensusSurface b) cert →
      (∀ w, GroundedRenewal w → cert w) → cert wHypeBubble :=
    fun cert hClosed hComplete =>
      hClosed wGenuineCulture (hComplete wGenuineCulture hG) wHypeBubble hSurf
  have hNoJudge : ¬ ∃ judge : Nat × Nat × Nat → Prop,
      ∀ w, (judge (consensusSurface w) ↔ GroundedRenewal w) := by
    intro hEx
    cases hEx with
    | intro judge hJ =>
      have hAlike : judge (consensusSurface wGenuineCulture) =
          judge (consensusSurface wHypeBubble) := consensus_score_alike judge
      have hAtBubble : judge (consensusSurface wHypeBubble) :=
        Eq.mp hAlike ((hJ wGenuineCulture).mpr hG)
      exact hNotH ((hJ wHypeBubble).mp hAtBubble)
  exact ⟨hSurf, ⟨hG, hNotH⟩, hScore, hGate, hCapture, hNoJudge⟩

/-- **A grounding probe separates the bubble (`grounded_probe_separates_hype_bubble`).** The
probe reads differ on renewal and bubble, and the judge "port open and cost paid" on surface plus
probe decides grounded renewal exactly at every world. -/
theorem grounded_probe_separates_hype_bubble :
    groundingProbe wGenuineCulture ≠ groundingProbe wHypeBubble ∧
    ∃ judge : (Nat × Nat × Nat) × (Bool × Nat) → Prop,
      ∀ w, (judge (consensusSurface w, groundingProbe w) ↔ GroundedRenewal w) := by
  have hNe : groundingProbe wGenuineCulture ≠ groundingProbe wHypeBubble := by
    intro h
    have h1 : (groundingProbe wGenuineCulture).1 = (groundingProbe wHypeBubble).1 :=
      congrArg Prod.fst h
    exact Bool.noConfusion h1
  have hExact : ∃ judge : (Nat × Nat × Nat) × (Bool × Nat) → Prop,
      ∀ w, (judge (consensusSurface w, groundingProbe w) ↔ GroundedRenewal w) :=
    ⟨fun p => p.2.1 = true ∧ 1 ≤ p.2.2, fun w => Iff.rfl⟩
  exact ⟨hNe, hExact⟩

end AestheticCognitionMirror
