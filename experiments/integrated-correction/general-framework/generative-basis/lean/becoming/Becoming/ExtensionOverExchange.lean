import Becoming.OverExchange
import Becoming.UnifiedDrawdownBridges
import Becoming.EndogenousOrder
import Becoming.EvolutionaryDrawdown

/-!
# Extension laws over every relation of exchange

AI-written (Explanatory Compression Wave 4, 28 November 2026).

`Becoming.OverExchange` discharges the four premises that tie readings of one exchange together —
balance (`Flow.Balances` / `Flow.BalancesOn`), only active relata giving (`Flow.Acting`), only
active relata taking and only from what they draw on (`Flow.Taking`), and activity needing support
(`Web.Dependent`) — across the spine's central laws by counting the rest of the whole as one more
relatum (`World.withRest`) and reading requirement as necessary response (`World.ReadOffExchange`).
This module gives the matching exchange forms for the three extension-spine laws whose binders take
one or more of those four tying premises:

* **Over every world, with its rest counted.** Only active relata give holds of every world with
  its rest counted (`World.withRest_acting`), with no reading of requirement assumed. So
  threshold emergence and lineage persistence holds there with `Flow.Acting` discharged, keeping
  the assortment population `α` distinct from the lineage relata `w.withRest.Relatum`
  (`World.withRest_assorted_wide_scope_emerges`, reaching
  `EndogenousOrder.assorted_wide_scope_emerges`).
* **Over every world read off a relation of exchange.** Where the world is read off a relation of
  exchange (`World.ReadOffExchange`), balance (`World.withRest_balanced`), only active relata
  giving (`World.withRest_acting`), and activity needing support (`World.ReadOffExchange.dependent`)
  all hold by the reading. Both finite-horizon depletion theorems therefore hold with those tying
  premises discharged:
  - parametric local-store depletion (`World.ReadOffExchange.parametric_local_accounts_depletion`,
    reaching `UnifiedDrawdown.parametric_local_accounts_depletion`), discharging local balance on
    `[cSub]` and every local store `fam i`, giver support across `[0, n + k)`, and dependence at
    step `n + k`;
  - derived selection-surplus drawdown collapse
    (`World.ReadOffExchange.derived_surplus_drawdown_collapse`, reaching
    `EvolutionaryDrawdown.derived_surplus_drawdown_collapse`), discharging global balance,
    `Flow.Acting`, and `Web.Dependent`.

**What is not derived.** Which law or relation of exchange holds; each theorem's non-tying
structural, assortment, local-exchange, and transduction hypotheses; and whether any actual system
meets them (an empirical recognition outside Lean, per `AGENTS.md` Rule 2). The representation
commits to discrete steps and natural-number amounts. No ethical predicate, ranking, or axiom
occurs; every declaration has an empty axiom report (`0` axioms).
-/

namespace Becoming

/-! ## Over every world, with its rest counted -/

namespace World

variable {w : World}

/-- **Threshold emergence and persistence**, in every world with its rest counted
(`EndogenousOrder.assorted_wide_scope_emerges`): `Flow.Acting` holds by the reading
(`World.withRest_acting`), while the assortment population `α` stays distinct from the lineage
relata `w.withRest.Relatum`. -/
theorem withRest_assorted_wide_scope_emerges {α F_n C_n K_n F_w C_w K_w Y : Type}
    (gs : List (List α)) (fit a : α → Nat) {B s q K m : Nat}
    (equal : ∀ g, g ∈ gs → g.length = m)
    (returns : ∀ g, g ∈ gs → ∀ p, p ∈ g → fit p + K * a p = B + s * a p + q * total g a)
    (above : K * SelectionTerm.concord (SelectionLevels.whole gs) a a <
      s * SelectionTerm.concord (SelectionLevels.whole gs) a a +
        m * q * SelectionLevels.concordAmong gs a a)
    {G : SelectionTerm.Generations w.withRest.Relatum}
    (descended : SelectionTerm.Flow.Descended w.withRest.flow w.withRest.web G)
    {lgs : List (List w.withRest.Relatum)}
    (listed : SelectionLevels.whole lgs = G.family 0)
    (exact : ∀ t, SelectionTerm.Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    {v : List w.withRest.Relatum → Nat}
    (founded : ∀ g, g ∈ lgs → ∀ p, p ∈ g → G.amount 0 p = v g)
    {t : Nat}
    (inactive : ∀ g h, g ∈ lgs → h ∈ lgs → v h < v g →
      ∀ p, p ∈ SelectionLevels.lineage G h t → ¬ w.withRest.web.active t p)
    {g h : List w.withRest.Relatum} (mg : g ∈ lgs) (mh : h ∈ lgs) (less : v h < v g)
    {p q' : w.withRest.Relatum} (mp : p ∈ SelectionLevels.lineage G g t)
    (mq : q' ∈ SelectionLevels.lineage G h t)
    (leaves : 0 < G.offspringNumber t p)
    (sys : ScopeDynamics.MutualFateSystem F_n C_n K_n F_w C_w K_w Y) :
    SelectionTerm.discord (SelectionLevels.whole gs) fit a <
        SelectionTerm.concord (SelectionLevels.whole gs) fit a ∧
      G.Raises t ∧
      (∀ k y, ¬ y ∈ sys.narrowLin.G.family (sys.narrowLin.T + sys.narrowLin.n + k + 1)) ∧
      (∀ s', sys.wide.S_safe ≤ sys.wide.sub.level s' ∧ sys.wide.sub.level s' ≤ sys.wide.hi) :=
  EndogenousOrder.assorted_wide_scope_emerges gs fit a equal returns above
    (L := w.withRest.flow) (W := w.withRest.web) withRest_acting descended listed exact founded
    inactive mg mh less mp mq leaves sys

end World

/-! ## Over every world read off a relation of exchange -/

namespace World

namespace ReadOffExchange

variable {w : World}

/-- **Parametric accurate-local-stores joint depletion**, in every world read off a relation of
exchange, with its rest counted (`UnifiedDrawdown.parametric_local_accounts_depletion`): local
balance on `[cSub]` and each local store `fam i`, giver support on `[0, n + k)`, and dependence
at step `n + k` hold by the reading. -/
theorem parametric_local_accounts_depletion (read : w.ReadOffExchange)
    {α : Type} [DecidableEq w.withRest.Relatum]
    {obs : w.withRest.Relatum → w.withRest.Relatum → Prop}
    {agents : List α} (distinctA : Distinct agents)
    (toF : α → w.withRest.Relatum)
    (injOn : ∀ i j, i ∈ agents → j ∈ agents → toF i = toF j → i = j)
    (fam : α → List w.withRest.Relatum) (cSub : w.withRest.Relatum) (lose : α → Nat)
    (model : (i : α) → FreeEnergyGuarantees.RiskAndNeeds.Chooser Nat)
    {n k m d : Nat} {g : w.withRest.Relatum} (dPos : 0 < d)
    (present : ∀ t, t < n → ∀ i, i ∈ agents → toF i ∈ w.withRest.flow.present t)
    (distinctP : ∀ t, t < n → Distinct (w.withRest.flow.present t))
    (gated : ∀ j f, j < n + k → f ∈ w.withRest.flow.present j →
      0 < w.withRest.flow.give j f cSub →
      w.withRest.web.requires j f cSub ∧ m ≤ w.withRest.web.need j f cSub)
    (alone : ∀ t, t < n → ∀ i, i ∈ agents → ∀ q, q ∈ w.withRest.flow.present t → ¬ q = toF i →
      ∀ x, x ∈ fam i → w.withRest.flow.take t q x = 0 ∧ w.withRest.flow.give t q x = 0)
    (held : ∀ t, t < n → ∀ i, i ∈ agents →
      w.withRest.web.stock (fam i) (t + 1) = w.withRest.web.stock (fam i) t)
    (giveZero : ∀ t, t < n → ∀ i, i ∈ agents → w.withRest.flow.give t (toF i) cSub = 0)
    (exchangeEq : ∀ t, t < n → ∀ i, i ∈ agents →
      lose i + total (fam i) (w.withRest.flow.give t (toF i)) + w.withRest.flow.give t (toF i) cSub =
        total (fam i) (w.withRest.flow.take t (toF i)) + w.withRest.flow.take t (toF i) cSub)
    (predictEq : ∀ i s a, (model i).predict s a = s + a - lose i)
    (choiceEq : ∀ t, t < n → ∀ i, i ∈ agents →
      w.withRest.flow.take t (toF i) cSub = (model i).chosen (w.withRest.web.stock (fam i) t))
    (prefEq : ∀ t, t < n → ∀ i, i ∈ agents → (model i).preferred = w.withRest.web.stock (fam i) t)
    (menuMem : ∀ i, i ∈ agents → lose i = (model i).first ∨ lose i ∈ (model i).others)
    (ownHeadroom : ∀ t, t < n → ∀ i, i ∈ agents →
      w.withRest.flow.take t (toF i) cSub ≤ w.withRest.flow.given t cSub)
    (otherHeadroom : ∀ t, t < n → ∀ q, q ∈ w.withRest.flow.present t →
      (∀ i, i ∈ agents → q ≠ toF i) → w.withRest.flow.take t q cSub ≤ w.withRest.flow.given t cSub)
    (exceeds : ∀ t, t < n →
      w.withRest.flow.restGiven (UnifiedDrawdown.holdersOf agents toF) t cSub + d ≤
        AdaptiveLoops.sumDraws agents (fun i _ => lose i) ())
    (start : w.withRest.web.level 0 cSub < n * d + m)
    (req : w.withRest.web.requires (n + k) g cSub)
    (needGe : m ≤ w.withRest.web.need (n + k) g cSub)
    (listed : ∀ i x, i ∈ agents → w.withRest.web.CoupledInto obs (toF i) x → x ∈ fam i)
    (apart : ∀ i, i ∈ agents → ¬ cSub ∈ fam i) :
    (∀ t, t < n → ∀ i, i ∈ agents →
      w.withRest.web.stock (fam i) (t + 1) =
          w.withRest.web.stock (fam i) t + w.withRest.flow.take t (toF i) cSub - lose i ∧
      w.withRest.flow.take t (toF i) cSub = lose i ∧
      UnifiedDrawdown.localError (model i) (fun u => w.withRest.web.stock (fam i) u)
        (fun u => w.withRest.flow.take u (toF i) cSub) t = 0 ∧
      (model i).risk (w.withRest.web.stock (fam i) t) (w.withRest.flow.take t (toF i) cSub) = 0) ∧
    (∀ t, t < n → w.withRest.flow.WithinOwn t cSub ∧ ¬ w.withRest.flow.WithinJoint t cSub) ∧
    (∀ i, i ∈ agents → ¬ w.withRest.web.CoupledInto obs (toF i) cSub) ∧
    (∀ l_safe : Nat → w.withRest.Relatum → Nat,
      (∀ s, s ≤ n → ∀ i, i ∈ agents → ∀ x, x ∈ fam i → l_safe s x = w.withRest.web.level s x) →
      w.withRest.web.AlikeThroughAll obs
          (fun f => UnifiedDrawdown.holdersOf agents toF f = true)
          w.withRest.web.level l_safe n ∧
      ∀ select, w.withRest.web.SelectsThroughAll obs
          (fun f => UnifiedDrawdown.holdersOf agents toF f = true) n select →
        (select w.withRest.web.level ↔ select l_safe)) ∧
    w.withRest.web.level n cSub < m ∧
    (∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ n →
      w.withRest.web.level t₂ cSub + (t₂ - t₁) * d ≤ w.withRest.web.level t₁ cSub) ∧
    (∀ t₁ t₂, t₁ < t₂ → t₂ ≤ n → w.withRest.web.level t₂ cSub < w.withRest.web.level t₁ cSub) ∧
    ¬ w.withRest.web.active (n + k) g :=
  UnifiedDrawdown.parametric_local_accounts_depletion (L := w.withRest.flow) (W := w.withRest.web)
    distinctA toF injOn fam cSub lose model dPos present distinctP
    (fun j _ => Flow.Balances.on (withRest_balanced (w := w)) [cSub] j)
    (fun t _ i _ => Flow.Balances.on (withRest_balanced (w := w)) (fam i) t)
    gated
    (fun j _ => Flow.Acting.giversSupported (withRest_acting (w := w)) read.dependent j cSub)
    alone held giveZero exchangeEq predictEq choiceEq prefEq menuMem ownHeadroom otherHeadroom
    exceeds start (read.dependent (n + k) g) req needGe listed apart

/-- **Non-vacuous finite-horizon derived selection-to-collapse loop**, in every world read off a
relation of exchange, with its rest counted
(`EvolutionaryDrawdown.derived_surplus_drawdown_collapse`): balance, `Flow.Acting`, and
`Web.Dependent` hold by the reading. -/
theorem derived_surplus_drawdown_collapse (read : w.ReadOffExchange)
    {G : SelectionTerm.Generations w.withRest.Relatum} {ds : List w.withRest.Relatum}
    {m R m_need T n : Nat}
    (rep_cap : ∀ t, w.withRest.flow.replenishment ds t ≤ R)
    (depends_ds : ∀ p, p ∈ G.family (T + (R + 1) + n) →
      w.withRest.web.active (T + (R + 1) + n) p →
      ∃ e, e ∈ ds ∧ w.withRest.web.requires (T + (R + 1) + n) p e ∧
        m_need ≤ w.withRest.web.need (T + (R + 1) + n) p e)
    (conv : EvolutionaryDrawdown.EmbodiedConversion w.withRest.flow w.withRest.web G ds m)
    (byNum : ∀ t, t < T + (R + 1) → ∀ p, p ∈ G.family t → G.amount t p = G.offspringNumber t p)
    (top : ∀ t, t < T + (R + 1) → ∀ p, p ∈ G.family t → w.withRest.web.Supported t p →
      ∀ q, q ∈ G.family t → G.amount t q ≤ G.amount t p)
    (exact : ∀ t, t < T + (R + 1) →
      SelectionTerm.Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (init_replace : G.size 0 ≤ G.size 1)
    (moved : G.size 0 * G.sum T ≠ G.size T * G.sum 0)
    (plateau : ∀ k, k < n → R + 1 ≤ G.size (T + (R + 1) + k + 1))
    (start : w.withRest.web.stock ds (T + (R + 1)) < n + m_need) :
    let T_ex := T + (R + 1)
    (∃ t, t < T ∧ G.discordAt t < G.concordAt t) ∧
    R + 2 ≤ G.size T_ex ∧
    (∀ k, k < n →
      w.withRest.flow.replenishment ds (T_ex + k) < w.withRest.flow.uptake ds (T_ex + k)) ∧
    w.withRest.web.stock ds (T_ex + n) < m_need ∧
    (∀ p, p ∈ G.family (T_ex + n) → ¬ w.withRest.web.active (T_ex + n) p) ∧
    G.size (T_ex + n + 1) = 0 :=
  EvolutionaryDrawdown.derived_surplus_drawdown_collapse
    (L := w.withRest.flow) (W := w.withRest.web)
    withRest_balanced withRest_acting read.dependent
    rep_cap depends_ds conv byNum top exact init_replace moved plateau start

end ReadOffExchange

end World

end Becoming
