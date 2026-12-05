import Becoming.Kernel.Modal
import Becoming.Grammar

/-!
# Three-Tier Boundary Law (`TierA`, `TierB`, `TierC`), Anti-Leakage, Anti-Hijack & Dual Firewalls (`StructuralBasis.ThreeTierBoundary`)

P2-1 `Init`-only, `0`-axiom (`[]`), `0`-sorry formalization of the three-tier structural boundary law:
1. **§1. `TierA`, `TierB` (`化 反 成 坏 体 用 立`), `TierC`:**
   - `TierA`: zero-dynamics pure-logic operators (`Zero-Dynamics Pure-Logic Test`);
   - `TierB`: bare transition-composition primitives with the 7 irreducible `B0` process anchors
     (`化 反 成 坏 体 用 立`), strictly domain-polymorphic `∀ {α β : Type u}`;
   - `TierC`: 20 purified domain axiom roots (`C1`–`C4`) requiring explicit axiom lifts beyond `TierA + TierB`.
2. **§2. Unidirectional Acyclic Dependency (`no_upward_leakage_acyclic`):**
   Any `NoUpwardLeakage` dependency graph (`tierRank dep ≤ tierRank owner ∧ topoRank dep < topoRank owner`)
   is strictly acyclic (`∀ x, ¬ «及» depRel x x`), strictly blocks upward leakage (`tierRank a < tierRank c → ¬ «及» depRel a c`),
   and refutes the legacy inversions (`开→补`, `及→量`, `更→律`).
3. **§3. Anti-Domain-Hijack (`domain_hijack_breaks_polymorphism`):**
   Hijacking a universal `TierB` symbol with a domain-specific axiom (e.g., operator commutation `[A, B] = 0`)
   breaks universal polymorphism across valid bare transition carriers, whereas genuine `TierB0` (`化 反 成 坏 体 用 立`)
   holds across every carrier `{α : Type u}`.
4. **§4. Firewall 1 (`NEVER_CERTIFIED_BY_FINITE_LOGS`):**
   Routed directly through `Becoming.Kernel.Modal.agree_refutes_closed_cert` + explicit `Nat → Bool` prefix witness.
5. **§5. Firewall 2 (`ParamIndep` for `勿 应 宜 欲 敢`):**
   Routed directly through `Becoming.Kernel.Modal.ParamIndep.cannot_entail` across all 5 normative modals.

All authored declarations use strictly `0` axioms (`[]`).
-/

namespace StructuralBasis

namespace ThreeTierBoundary

open Becoming
open Becoming.Kernel.Modal

universe u v

/-! ## §1. `TierA`, `TierB` (`化 反 成 坏 体 用 立`), `TierC` -/

/-- The three orthogonal strata of the structural lexicon. -/
inductive Tier where
  | tierA -- 虚: Zero-dynamics pure logic, structural operators, stratified metalanguage
  | tierB -- 动: Bare transition-composition universal process primitives
  | tierC -- 域: Domain axiom roots (quantity/dissipation, operator geometry, agency, firewalls)

/-- Strict rank order `TierA (0) < TierB (1) < TierC (2)`. -/
def tierRank : Tier → Nat
  | .tierA => 0
  | .tierB => 1
  | .tierC => 2

/-- Pure zero-dynamics `TierA` operator classes. -/
inductive TierA where
  | pureLogic      -- 不 且 凡 同 非 无 有 或 则 即 故 ...
  | modalOperator  -- 可 能 得 必 须 固
  | indexicalDeSe  -- 此 彼 我 己 今 昔
  | metaStratified -- 曰 谓 名 也 矣 焉 耳 乎
  | fw2Isolated    -- 勿 应 宜 欲 敢 (held behind Firewall 2)

/-- The 7 irreducible `TierB0` bare-process primitives (`化 反 成 坏 体 用 立`). -/
inductive TierB where
  | hua   -- 化: cross-carrier morphism f : α → β
  | fan   -- 反: polarity involution / negative-feedback reversal σ : α → α
  | cheng -- 成: emergent invariant boundary formation (Closed R K)
  | huai  -- 坏: boundary dissolution (leaving closed invariant K)
  | ti    -- 体: substrate carrier projection
  | yong  -- 用: functional role / action projection
  | li    -- 立: constructive establishment / inhabited witness

/-- Bare transition-composition system with zero reals, zero entropy, zero value axioms. -/
structure BareSystem (α : Type u) where
  rel : «际» α

/-- Polymorphic `TierB0` semantics for `化 反 成 坏 体 用 立` across arbitrary carriers `{α β : Type u}`. -/
def tierB_hua {α : Type u} {β : Type v} (f : α → β) (x : α) : β := f x

def tierB_fan_invol {α : Type u} (σ : α → α) : Prop := ∀ x, σ (σ x) = x

def tierB_cheng {α : Type u} (S : BareSystem α) (K : α → Prop) : Prop :=
  Closed S.rel K ∧ ∃ x, K x

def tierB_huai {α : Type u} (S : BareSystem α) (K : α → Prop) : Prop :=
  ∃ x y, K x ∧ S.rel x y ∧ ¬ K y

def tierB_ti {α : Type u} (_ : BareSystem α) : Type u := α

def tierB_yong {α : Type u} (S : BareSystem α) (x : α) : α → Prop := S.rel x

def tierB_li {α : Type u} (P : α → Prop) : Prop := ∃ x, P x

/-- Purified `TierC` 20 domain axiom roots across `C1`–`C4`. -/
inductive TierC where
  -- C1: Measure & dissipative storage/drawdown (6)
  | c1_liang | c1_xian | c1_chu | c1_hao | c1_bu | c1_shi
  -- C2: Information probability & operator geometry (4)
  | c2_lv | c2_ju | c2_shang | c2_zheng
  -- C3: Agency, interface, symbol & generation (7)
  | c3_du | c3_xuan | c3_nei | c3_zhi | c3_yan | c3_dai | c3_hai
  -- C4: Dual firewalls & Stratum-3 orientation anchor (3)
  | c4_yanFW1 | c4_yiFW2 | c4_shengS3

/-- Explicit domain-axiom lift beyond bare `(TierA + TierB)` required by `TierC` (`C1`–`C4`). -/
def requiresDomainAxiom : TierC → Prop
  | .c1_liang | .c1_xian | .c1_chu | .c1_hao | .c1_bu | .c1_shi => True
  | .c2_lv | .c2_ju | .c2_shang | .c2_zheng => True
  | .c3_du | .c3_xuan | .c3_nei | .c3_zhi | .c3_yan | .c3_dai | .c3_hai => True
  | .c4_yanFW1 | .c4_yiFW2 | .c4_shengS3 => True

/-- Every `TierB` invariant (`化 成 反 立`) is satisfied by the trivial unit bare system,
while a `TierC` positive-reserve axiom (`∃ r : Nat, 0 < r`) fails in a zero-reserve model,
witnessing the `Axiom-Lift & Countermodel Test`. -/
theorem tierC_countermodel_over_tierB :
    (tierB_cheng (⟨fun _ _ : Unit => True⟩ : BareSystem Unit) (fun _ => True) ∧
     tierB_fan_invol (fun x : Unit => x) ∧
     tierB_li (fun _ : Unit => True)) ∧
    (∀ (r : Nat), r = 0 → ¬ (0 < r)) :=
  ⟨⟨⟨fun _ _ _ _ => trivial, ⟨(), trivial⟩⟩, fun _ => rfl, ⟨(), trivial⟩⟩,
   fun _ hr hpos => Nat.lt_irrefl 0 (hr ▸ hpos)⟩

/-! ## §2. No-Upward-Leakage Acyclicity (`no_upward_leakage_acyclic`) -/

/-- A node in the lexicon dependency DAG with an assigned `Tier` and topological index `topo`. -/
structure TieredNode where
  tier : Tier
  topo : Nat

/-- Strict downward-only dependency invariant (`NoUpwardLeakage`):
whenever `owner` depends on `dep` (`depRel owner dep`), `dep` lies at the same or lower tier
(`tierRank dep.tier ≤ tierRank owner.tier`) and strictly earlier topological rank (`dep.topo < owner.topo`). -/
def NoUpwardLeakage (depRel : TieredNode → TieredNode → Prop) : Prop :=
  ∀ owner dep, depRel owner dep →
    tierRank dep.tier ≤ tierRank owner.tier ∧ dep.topo < owner.topo

/-- Any reach chain `«及» depRel x y` preserves `tierRank y ≤ tierRank x` and `y.topo < x.topo`. -/
theorem noUpwardLeakage_reach_monotone {depRel : TieredNode → TieredNode → Prop}
    (hNoLeak : NoUpwardLeakage depRel) {x y : TieredNode} (hReach : «及» depRel x y) :
    tierRank y.tier ≤ tierRank x.tier ∧ y.topo < x.topo := by
  induction hReach with
  | one h => exact hNoLeak _ _ h
  | more h _ ih =>
    have h1 := hNoLeak _ _ h
    exact ⟨Nat.le_trans ih.1 h1.1, Nat.lt_trans ih.2 h1.2⟩

/-- **No-Upward-Leakage Acyclicity Theorem (`no_upward_leakage_acyclic`):**
Under `NoUpwardLeakage`:
1. The dependency graph is strictly acyclic (`∀ x, ¬ «及» depRel x x`);
2. No lower-tier node can directly or transitively depend on any higher-tier node
   (`tierRank lower.tier < tierRank higher.tier → ¬ «及» depRel lower higher`);
3. In particular, neither `TierA` nor `TierB` can depend on `TierC`. -/
theorem no_upward_leakage_acyclic {depRel : TieredNode → TieredNode → Prop}
    (hNoLeak : NoUpwardLeakage depRel) :
    (∀ x, ¬ «及» depRel x x) ∧
    (∀ lower higher, tierRank lower.tier < tierRank higher.tier → ¬ «及» depRel lower higher) ∧
    (∀ a c, a.tier = .tierA → c.tier = .tierC → ¬ «及» depRel a c) ∧
    (∀ b c, b.tier = .tierB → c.tier = .tierC → ¬ «及» depRel b c) := by
  refine ⟨fun x hLoop => ?_, fun lower higher hLt hReach => ?_, fun a c ha hc hReach => ?_,
    fun b c hb hc hReach => ?_⟩
  · exact Nat.lt_irrefl x.topo (noUpwardLeakage_reach_monotone hNoLeak hLoop).2
  · exact Nat.not_lt_of_ge (noUpwardLeakage_reach_monotone hNoLeak hReach).1 hLt
  · have hLe := (noUpwardLeakage_reach_monotone hNoLeak hReach).1
    rw [ha, hc] at hLe
    exact Nat.not_succ_le_zero 1 hLe
  · have hLe := (noUpwardLeakage_reach_monotone hNoLeak hReach).1
    rw [hb, hc] at hLe
    exact Nat.not_le_of_gt (Nat.lt_succ_self 1) hLe

/-- **Legacy Inversion Refutation (`legacy_inversions_violate_no_upward_leakage`):**
The three documented inversions (`开(TierB)→补(TierC)`, `及(TierA)→量(TierC)`, `更(TierB)→律(TierC)`)
each violate `NoUpwardLeakage`. -/
theorem legacy_inversions_violate_no_upward_leakage
    (depRel1 depRel2 depRel3 : TieredNode → TieredNode → Prop)
    (kai jiNode geng : TieredNode) (bu liang lv : TieredNode)
    (hKai : kai.tier = .tierB) (hBu : bu.tier = .tierC) (hEdge1 : depRel1 kai bu)
    (hJi : jiNode.tier = .tierA) (hLiang : liang.tier = .tierC) (hEdge2 : depRel2 jiNode liang)
    (hGeng : geng.tier = .tierB) (hLv : lv.tier = .tierC) (hEdge3 : depRel3 geng lv) :
    ¬ NoUpwardLeakage depRel1 ∧ ¬ NoUpwardLeakage depRel2 ∧ ¬ NoUpwardLeakage depRel3 := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · have hr := (h1 kai bu hEdge1).1
    rw [hKai, hBu] at hr
    exact Nat.not_le_of_gt (Nat.lt_succ_self 1) hr
  · have hr := (h2 jiNode liang hEdge2).1
    rw [hJi, hLiang] at hr
    exact Nat.not_succ_le_zero 1 hr
  · have hr := (h3 geng lv hEdge3).1
    rw [hGeng, hLv] at hr
    exact Nat.not_le_of_gt (Nat.lt_succ_self 1) hr

/-! ## §3. Anti-Domain-Hijack (`domain_hijack_breaks_polymorphism`) -/

/-- Universal `TierB` polymorphism for a carrier-level predicate `P : (α : Type u) → Prop`. -/
def TierBPolymorphic (P : (α : Type) → Prop) : Prop :=
  ∀ α : Type, P α

/-- Domain-hijacked commutation axiom (`易` hijacked as `[A, B] = 0`: every pair of endomaps commutes). -/
def CommutativeHijack (α : Type) : Prop :=
  ∀ (f g : α → α) (x : α), f (g x) = g (f x)

/-- Constructive non-commuting endomaps on `Bool`. -/
def constTrue : Bool → Bool := fun _ => true
def constFalse : Bool → Bool := fun _ => false

/-- **Domain-Hijack Breaks Polymorphism (`domain_hijack_breaks_polymorphism`):**
1. Hijacking a universal process symbol with a domain axiom such as operator commutation
   (`CommutativeHijack`) breaks universal `TierB` polymorphism (`¬ TierBPolymorphic CommutativeHijack`),
   witnessed explicitly on `Bool` by `constTrue` and `constFalse`;
2. By contrast, bare relational composition (`«而»`) and `TierB0` (`化 反 成 坏 体 用 立`) remain
   universally polymorphic across every `{α : Type u}` without domain axioms. -/
theorem domain_hijack_breaks_polymorphism :
    ¬ TierBPolymorphic CommutativeHijack ∧
    (∀ (α : Type u) (R S : «际» α) (x y z : α), R x y → S y z → «而» R S x z) ∧
    (∀ (α : Type u) (S : BareSystem α),
      (∀ x : α, tierB_hua (fun a => a) x = x) ∧
      tierB_fan_invol (fun x : α => x) ∧
      Closed S.rel (fun _ => True)) := by
  refine ⟨fun hPoly => ?_, fun _ _ _ _ _ _ hxy hyz => ⟨_, hxy, hyz⟩,
    fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ => trivial⟩⟩
  have hBool := hPoly Bool constTrue constFalse true
  exact Bool.noConfusion hBool

/-! ## §4. Firewall 1 (`NEVER_CERTIFIED_BY_FINITE_LOGS`) -/

/-- Sound finite-horizon monitor verdict has ONLY two states: `refuted` or `undecided` (never certified). -/
inductive FiniteMonitorVerdict where
  | refuted
  | undecided

/-- Canonical Firewall-1 certification status string (`NEVER_CERTIFIED_BY_FINITE_LOGS`). -/
def NEVER_CERTIFIED_BY_FINITE_LOGS : String :=
  "NEVER_CERTIFIED_BY_FINITE_LOGS"

/-- Finite-prefix equivalence up to horizon `T`: two infinite traces agree on all `t ≤ T`. -/
def PrefixAgree (T : Nat) {α : Type u} (tr₁ tr₂ : Nat → α) : Prop :=
  ∀ t, t ≤ T → tr₁ t = tr₂ t

/-- Eternal safety premise on a `Nat → Bool` trace: `true` at every step `t : Nat`. -/
def EternalTrueTrace (tr : Nat → Bool) : Prop :=
  ∀ t, tr t = true

/-- Constructive boolean `<` on `Nat` (`a < b`) without `propext`. -/
def natLtBool : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natLtBool a b

theorem natLtBool_true_iff : ∀ a b : Nat, natLtBool a b = true ↔ a < b
  | 0, 0 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | 0, _ + 1 => ⟨fun _ => Nat.zero_lt_succ _, fun _ => rfl⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_lt_succ ((natLtBool_true_iff a b).mp h),
     fun h => (natLtBool_true_iff a b).mpr (Nat.lt_of_succ_lt_succ h)⟩

theorem natLtBool_false_iff (a b : Nat) : natLtBool a b = false ↔ ¬ (a < b) :=
  ⟨fun hf hlt => Bool.noConfusion (hf.symm.trans ((natLtBool_true_iff a b).mpr hlt)),
   fun hnot => match hb : natLtBool a b with
     | false => rfl
     | true => False.elim (hnot ((natLtBool_true_iff a b).mp hb))⟩

/-- **Firewall 1 Theorem (`firewall1_never_certified_by_finite_logs`):**
For ANY finite log horizon `T : Nat`, there exist two traces `trGood, trBad : Nat → Bool` agreeing
on all finite logs `0..T` (`PrefixAgree T trGood trBad`), where `trGood` satisfies `EternalTrueTrace`
and `trBad` violates it at `T + 1`, so ANY finite-log-closed monitor/certificate `cert`
(`Closed (PrefixAgree T) cert`) cannot be both sound and complete (`NEVER_CERTIFIED_BY_FINITE_LOGS`),
routed directly through `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem firewall1_never_certified_by_finite_logs (T : Nat) :
    ∃ trGood trBad : Nat → Bool,
      PrefixAgree T trGood trBad ∧
      EternalTrueTrace trGood ∧
      ¬ EternalTrueTrace trBad ∧
      (∀ cert : (Nat → Bool) → Prop,
        Closed (PrefixAgree T) cert →
        ((∀ tr, cert tr → EternalTrueTrace tr) → ¬ cert trGood) ∧
        ((∀ tr, EternalTrueTrace tr → cert tr) → cert trBad) ∧
        ¬ ((∀ tr, EternalTrueTrace tr → cert tr) ∧ (∀ tr, cert tr → EternalTrueTrace tr))) := by
  let trGood : Nat → Bool := fun _ => true
  let trBad : Nat → Bool := fun t => natLtBool t (T + 1)
  have hAgree : PrefixAgree T trGood trBad := by
    intro t ht
    have hlt : t < T + 1 := Nat.lt_succ_of_le ht
    exact ((natLtBool_true_iff t (T + 1)).mpr hlt).symm
  have hGood : EternalTrueTrace trGood := fun _ => rfl
  have hBad : ¬ EternalTrueTrace trBad := by
    intro hAll
    have hEq := hAll (T + 1)
    have hFalse : natLtBool (T + 1) (T + 1) = false :=
      (natLtBool_false_iff (T + 1) (T + 1)).mpr (Nat.lt_irrefl (T + 1))
    exact Bool.noConfusion (hEq.symm.trans hFalse)
  refine ⟨trGood, trBad, hAgree, hGood, hBad, fun cert hClosed => ?_⟩
  exact agree_refutes_closed_cert hAgree hGood hBad cert hClosed

/-! ## §5. Firewall 2 (`ParamIndep` for `勿 应 宜 欲 敢`) -/

/-- The 5 isolated Stratum-3 normative modals (`normative_modals_fw2`: `勿 应 宜 欲 敢`). -/
inductive NormativeModalFW2 where
  | wu   -- 勿: prohibition (F)
  | ying -- 应: obligation (O)
  | yi   -- 宜: appropriateness / fitting ought
  | yu   -- 欲: volition / desire
  | gan  -- 敢: commitment / daring

/-- Evaluative assignment mapping each of the 5 normative modals to `Bool`. -/
def NormativeValuation : Type := NormativeModalFW2 → Bool

/-- Target normative endorsement for modal `m`. -/
def NormativeTarget (m : NormativeModalFW2) (v : NormativeValuation) : Prop :=
  v m = true

/-- Valuation endorsing all 5 modals. -/
def valAllTrue : NormativeValuation := fun _ => true

/-- Rival valuation rejecting modal `m` (`false` at `m`, `true` elsewhere). -/
def valRejecting (m target : NormativeModalFW2) : Bool :=
  match m, target with
  | .wu, .wu => false
  | .wu, .ying => true
  | .wu, .yi => true
  | .wu, .yu => true
  | .wu, .gan => true
  | .ying, .wu => true
  | .ying, .ying => false
  | .ying, .yi => true
  | .ying, .yu => true
  | .ying, .gan => true
  | .yi, .wu => true
  | .yi, .ying => true
  | .yi, .yi => false
  | .yi, .yu => true
  | .yi, .gan => true
  | .yu, .wu => true
  | .yu, .ying => true
  | .yu, .yi => true
  | .yu, .yu => false
  | .yu, .gan => true
  | .gan, .wu => true
  | .gan, .ying => true
  | .gan, .yi => true
  | .gan, .yu => true
  | .gan, .gan => false

theorem valRejecting_fails (m : NormativeModalFW2) : ¬ NormativeTarget m (valRejecting m) := by
  cases m <;> exact fun h => Bool.noConfusion h

/-- **Firewall 2 Single-Modal Theorem (`firewall2_normative_modals_param_indep`):**
For ANY of the 5 normative modals `m ∈ {勿, 应, 宜, 欲, 敢}`, ANY structural/dynamical law
`law : D → NormativeValuation → Prop` satisfying `Becoming.Kernel.Modal.ParamIndep law`
and holding at `(d, v)` NEVER entails `NormativeTarget m`. -/
theorem firewall2_normative_modals_param_indep {D : Type u}
    (m : NormativeModalFW2) (law : D → NormativeValuation → Prop)
    (hInd : ParamIndep law) {d : D} {v : NormativeValuation} (holds : law d v) :
    ¬ (∀ d' v', law d' v' → NormativeTarget m v') :=
  hInd.cannot_entail holds (valRejecting_fails m)

/-- **Firewall 2 Simultaneous 5-Modal Non-Entailment (`fw2_five_modals_non_entailment`):**
Every single one of `勿 应 宜 欲 敢` is simultaneously protected by Firewall 2 (`ParamIndep`)
against any Stratum-1/Tier-A/Tier-B dynamics law. -/
theorem fw2_five_modals_non_entailment {D : Type u}
    (law : D → NormativeValuation → Prop)
    (hInd : ParamIndep law) {d : D} (holds : law d valAllTrue) :
    (¬ ∀ d' v', law d' v' → NormativeTarget .wu v') ∧
    (¬ ∀ d' v', law d' v' → NormativeTarget .ying v') ∧
    (¬ ∀ d' v', law d' v' → NormativeTarget .yi v') ∧
    (¬ ∀ d' v', law d' v' → NormativeTarget .yu v') ∧
    (¬ ∀ d' v', law d' v' → NormativeTarget .gan v') :=
  ⟨firewall2_normative_modals_param_indep .wu law hInd holds,
   firewall2_normative_modals_param_indep .ying law hInd holds,
   firewall2_normative_modals_param_indep .yi law hInd holds,
   firewall2_normative_modals_param_indep .yu law hInd holds,
   firewall2_normative_modals_param_indep .gan law hInd holds⟩

end ThreeTierBoundary

end StructuralBasis
