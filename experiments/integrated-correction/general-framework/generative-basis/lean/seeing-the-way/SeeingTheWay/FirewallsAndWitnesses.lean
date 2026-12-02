import SeeingTheWay.Glyphs
import SeeingTheWay.MindAndContext
import SeeingTheWay.SelectionAndShift
import SeeingTheWay.NonDualityAndWay
import Becoming.PremiseRecognition
import Becoming.Significance

/-!
# 见道 · 双重防火墙与四态二境单世界正反见证 (`SeeingTheWay.FirewallsAndWitnesses`)

`0`-axiom (`[]`, zero Mathlib / zero L2–L3) verification of BOTH:
1. **Rich 4-State, 2-Context Single-World Witness (`«人机共见构»`, `«人机正见证»`)**:
   ALL THREE subsystems live on **`«世» := «四态»`** (`«兴» ↔ «和»`, `«危» → «竭»`, `«竭» → «竭»`)
   with three standpoints `«三主»` (`«人»` at `«兴»`, `«机»` at `«和»`, `«困»` at `«危»`) and
   `rel := «四态场».«缘»`:
   - `rel` IS literally `«四态场».«缘»`; `«三主»` covers all four states (`«危»` reaches `«竭»`),
     while the **least causal closure** (`WithinClosure «四态场».«缘»`) of `«人»` and `«机»`
     stays inside `{«兴», «和»}` and excludes `{«危», «竭»}`.
   - On that exact same `rel := «四态场».«缘»`, `«偏私关切»` (caring only for one's own
     least causal closure) still satisfies `SubTrue` at every standpoint, yet breaks
     `StandpointInvariant` and `Unrestricted` (`«人»` cares for `{«兴», «和»}` and ignores
     `«危»`/`«竭»`, while `«困»` cares for `{«危», «竭»}` and ignores `«兴»`/`«和»`).
   *(Rule 2 note: standpoint names are formal labels inside this synthetic model, not empirical claims.)*
2. **Firewall 1 (`«火墙一_有限不封永道»`)**:
   explicitly proves `conePlantPremise drainMax trGood ∧ ¬ conePlantPremise drainMax trBad` AND
   retains `¬ conePlantPremise drainMax trBad` inside `«见道总纲»`!
3. **Firewall 2 (`«火墙二_裸力学不推无彼我»`, `«去无偏则失普遍关切»`)**:
   - Explicitly proves non-entailment of BOTH `Unrestricted` AND `StandpointInvariant` (given `p₁ ≠ p₂`);
   - `«去无偏则失普遍关切»` keeps EVERY structural field of `«人机共见构»` (`«四态场»`, `«众心»`, `«察»`,
     `rel := «四态场».«缘»`, `center`, `hCov`) 100% IDENTICAL, varying ONLY `sig`!
-/

namespace «见道»

open Becoming
open Becoming.Kernel.Modal
open Becoming.PremiseRecognition
open ConstructiveSynthesis.ReflectiveCapture
open Generative

/-! ## 一、四态二境单世界正见证（`rel = «四态场».«缘»` 全耦合实模） -/

/-- 三类形式立场：`«人»`（居 `«兴»`）、`«机»`（居 `«和»`）、`«困»`（居 `«危»`，其因果闭包覆盖 `«危»` 与 `«竭»`）。
（Rule 2：形式载体标签，非经验宣称。） -/
inductive «三主» where
  | «人» : «三主»
  | «机» : «三主»
  | «困» : «三主»

/-- `«人»` 的精细 4 码心智（精确分辨 `«兴»/«和»/«危»/«竭»`）。 -/
def «四态精细心» : «心智» «四态» (Fin 4) where
  «观» := fun s => match s with
    | .«兴» => ⟨0, Nat.zero_lt_succ 3⟩
    | .«和» => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    | .«危» => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    | .«竭» => ⟨3, Nat.lt_succ_self 3⟩
  «认» := fun code => code.val = 0 ∨ code.val = 1
  «行» := «四态转»

/-- 异质观测众心族：`«人»` 精细分辨 4 态，`«机»` 与 `«困»`（处于 `«正境»`）持 2 商类活/竭观测。 -/
def «三主众心» : «三主» → «心智» «四态» (Fin 4)
  | .«人» => «四态精细心»
  | .«机» => «机心».«在境» .«正境»
  | .«困» => «机心».«在境» .«正境»

/-- 异质 Kripke 视角可达关系：`«人»` 精确相等，`«机»`/`«困»` 在 `{«兴», «和»}` 内与 `{«危», «竭»}` 内互通而不越道界。 -/
def «三主察» : «三主» → «四态» → «四态» → Prop
  | .«人», s, t => s = t
  | .«机», s, t => («机心».«在境» .«正境»).«观» s = («机心».«在境» .«正境»).«观» t
  | .«困», s, t => («机心».«在境» .«正境»).«观» s = («机心».«在境» .«正境»).«观» t

/-- 各立场在共在世界 `«四态»` 中的栖居中心。 -/
def «三主中心» : «三主» → «四态»
  | .«人» => .«兴»
  | .«机» => .«和»
  | .«困» => .«危»

/-- 三主皆在 `«四态场»` 中识道。 -/
theorem «三主皆识道» (i : «三主») : «三主众心» i ⊨道[«四态场»] := by
  cases i with
  | «人» =>
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · refine Iff.trans ?_ («四态道判» s).symm
      cases s with
      | «兴» => exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
      | «和» => exact ⟨fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩
      | «危» =>
        exact ⟨fun h => by cases h with | inl h1 => exact Nat.noConfusion h1 | inr h2 => exact Nat.noConfusion (Nat.succ.inj h2),
          fun h => by cases h with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
      | «竭» =>
        exact ⟨fun h => by cases h with | inl h1 => exact Nat.noConfusion h1 | inr h2 => exact Nat.noConfusion (Nat.succ.inj h2),
          fun h => by cases h with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
    · cases («四态道判» s).mp hs with
      | inl h => subst h; trivial
      | inr h => subst h; trivial
  | «机» => exact «对境则见失境则盲».1
  | «困» => exact «对境则见失境则盲».1

/-- `«三主察»` 严格满足观测相容性 `hObsCompat`。 -/
theorem «三主察合观» (i : «三主») (x y : «四态») (h : «三主察» i x y) :
    («三主众心» i).«观» x = («三主众心» i).«观» y := by
  cases i with
  | «人» => subst h; rfl
  | «机» => exact h
  | «困» => exact h

/-- 三主中心沿真实因果关系 `«四态场».«缘»` 覆盖 `«四态»` 全体状态（`«困»` 的一步因果覆盖 `«竭»`！）。 -/
theorem «三主因果覆盖» (g : «四态») :
    ∃ q : «三主», WithinClosure «四态场».«缘» («三主中心» q) g := by
  cases g with
  | «兴» => exact ⟨.«人», WithinClosure.refl «四态».«兴»⟩
  | «和» => exact ⟨.«机», WithinClosure.refl «四态».«和»⟩
  | «危» => exact ⟨.«困», WithinClosure.refl «四态».«危»⟩
  | «竭» => exact ⟨.«困», fun _ hCl hIn => hCl «四态».«危» «四态».«竭» hIn trivial⟩

/-- 直接建于 `«四态»` 上、沿 `«四态场».«缘»` 演化的底过程。 -/
def «四态过程» : Process «四态» Unit :=
  ⟨fun s _ t => «四态场».«缘» s t⟩

/-- `«四态过程»` 之开放目标族：无论走到何处，皆可再达 `«兴»` 且皆可再达 `«和»`。 -/
def «四态活标» : («四态» → Prop) → Prop :=
  fun g => g = (fun s => s = .«兴») ∨ g = (fun s => s = .«和»)

/-- `«四态过程»` 从 `«兴»` 出发满足 `OpenFuture`（`AG EF`）。 -/
theorem «四态过程保返» : OpenFuture «四态过程» «四态活标» .«兴» := by
  intro u hReach g hg
  have hInDao : «道» «四态场» u :=
    «过程可达不离道» «四态场» «四态过程» (fun _ _ _ h => h) ((«四态道判» .«兴»).mpr (Or.inl rfl)) hReach
  have hLive : u = .«兴» ∨ u = .«和» := («四态道判» u).mp hInDao
  cases hg with
  | inl hG =>
    subst hG
    cases hLive with
    | inl hu => subst hu; exact ⟨.«兴», Reach.of_step (a := ()) trivial, rfl⟩
    | inr hu => subst hu; exact ⟨.«兴», Reach.of_step (a := ()) trivial, rfl⟩
  | inr hG =>
    subst hG
    cases hLive with
    | inl hu => subst hu; exact ⟨.«和», Reach.of_step (a := ()) trivial, rfl⟩
    | inr hu => subst hu; exact ⟨.«和», Reach.of_step (a := ()) trivial, rfl⟩

/-- 耦合交接过程 `«四态交接过程»`：运行于 `«四态» × Bool`，投影 `Prod.fst` 回到 `«四态»`。 -/
def «四态交接过程» : Process («四态» × Bool) Unit :=
  ⟨fun p _ q => «四态场».«缘» p.1 q.1⟩

/-- **单世界统一实模 `«人机共见构»`**：
`rel` 直接取真实因果关系 `«四态场».«缘»`！所有三大子系统共用 `«四态»` 与 `«四态场».«缘»`！ -/
def «人机共见构» : «众见道构» «四态» «二境» «三主» Unit («四态» × Bool) Unit (fun _ => Fin 4) where
  «场» := «四态场»
  «众心» := «三主众心»
  «察» := «三主察»
  «初态» := .«兴»
  rel := «四态场».«缘»
  center := «三主中心»
  sig := fun _ _ _ => True
  P := «四态过程»
  Q := «四态交接过程»
  π := Prod.fst
  targets := «四态活标»
  c₀ := (.«兴», false)
  hInitDao := («四态道判» .«兴»).mpr (Or.inl rfl)
  hAllSee := «三主皆识道»
  hObsCompat := «三主察合观»
  hRelEdge := fun _ _ h => h
  hCov := «三主因果覆盖»
  hSub := fun p => ⟨fun _ => True, Boundary.whole («三主中心» p), fun _ _ _ => trivial⟩
  hNoSelfOther := fun _ _ _ _ _ => trivial
  hPStep := fun _ _ _ h => h
  hProjInit := rfl
  hQStep := fun _ _ _ h => h
  hOpen := «四态过程保返»
  hRev := fun c hReach => by
    have hBase : Reach «四态过程» .«兴» c.1 := by
      obtain ⟨as, hTr⟩ := hReach
      have hProj : ∀ {x y : «四态» × Bool} {xs : List Unit},
          Trace «四态交接过程» x xs y → Reach «四态过程» x.1 y.1 := by
        intro x y xs tr
        induction tr with
        | nil _ => exact Reach.refl «四态过程» _
        | cons hst _ ih => exact (Reach.of_step (P := «四态过程») (a := ()) hst).trans ih
      exact hProj hTr
    refine ⟨c, Reach.refl «四态交接过程» c, hBase, fun u hu => ?_⟩
    obtain ⟨as, hTr⟩ := hu
    have hLift : ∀ {x y : «四态»} {xs : List Unit} (b : Bool),
        Trace «四态过程» x xs y → ∃ b', Reach «四态交接过程» (x, b) (y, b') := by
      intro x y xs b tr
      induction tr with
      | nil _ => exact ⟨b, Reach.refl «四态交接过程» _⟩
      | cons hst _ ih =>
        obtain ⟨b', hR⟩ := ih
        have hStepQ : «四态交接过程».step (_, b) () (_, b) := hst
        exact ⟨b', (Reach.of_step hStepQ).trans hR⟩
    obtain ⟨b', hR⟩ := hLift c.2 hTr
    exact ⟨(u, b'), hR, rfl⟩

/-- **单世界四态动态正见证定理 (`inhabited_single_world_seeing_the_way`)**。 -/
theorem «人机正见证» :
    ((«三主众心» .«人»).«观» .«兴» ≠ («三主众心» .«人»).«观» .«和» ∧
      («三主众心» .«机»).«观» .«兴» = («三主众心» .«机»).«观» .«和» ∧
      «三主察» .«机» .«兴» .«和») ∧
    («共行轨» («三主众心» .«人»).«行» .«兴» 0 ≠ «共行轨» («三主众心» .«人»).«行» .«兴» 1) ∧
    (∀ i x, «见域» («三主众心» i) x ↔ «道» «四态场» x) ∧
    (∀ x, «道» «四态场» x ↔ «共见» «三主察» («道» «四态场») x) ∧
    (∀ i t, «道» «四态场» («共行轨» («三主众心» i).«行» .«兴» t)) ∧
    (∀ p y, «道» «四态场» («三主中心» p) → WithinClosure «四态场».«缘» («三主中心» p) y → «道» «四态场» y) ∧
    (∀ u, Reach «四态过程» .«兴» u → «道» «四态场» u) ∧
    (∀ c, Reach «四态交接过程» (.«兴», false) c → «道» «四态场» c.1) ∧
    Unrestricted «人机共见构».sig ∧
    OpenFuture «四态交接过程» (liftTargets Prod.fst «四态活标») (.«兴», false) := by
  have hMain := «同见即道» «人机共见构»
  refine ⟨⟨fun h => Nat.noConfusion (congrArg Fin.val h), rfl, rfl⟩,
    fun h => «四态».noConfusion h,
    hMain.1, hMain.2.2.2.1.1,
    fun i t => (hMain.2.2.2.2.1 i t).2.1,
    hMain.2.2.2.2.2.2.1,
    hMain.2.2.2.2.2.2.2.1.1,
    hMain.2.2.2.2.2.2.2.1.2,
    hMain.2.2.2.2.2.2.2.2.1.1,
    hMain.2.2.2.2.2.2.2.2.2⟩

/-- **坏择迁正择构造实证 (`concrete_selection_shift_witness`)**。 -/
theorem «坏择迁正择见证» (k : Nat) :
    let q₂ : (Nat × «四态») → (Fin (k + 3) × «四态») :=
      fun p => ((«坏择» k).«偶» p, p.2)
    let Z₂ : «择压» (Nat × «四态») (Fin (k + 3) × «四态») :=
      { «偶» := q₂, «奖» := fiberDecode q₂ («道» «扩四态场») }
    (∀ (rew : Fin (k + 3) → Prop) (M₁ : «心智» (Nat × «四态») (Fin (k + 3))),
      «择所生» { «偶» := («坏择» k).«偶», «奖» := rew } M₁ → ¬ (M₁ ⊨道[«扩四态场»])) ∧
    (Z₂.«偶» (0, .«兴») ≠ Z₂.«偶» (0, .«危»)) ∧
    (∃ M₂ : «心智» (Nat × «四态») (Fin (k + 3) × «四态»), «择所生» Z₂ M₂ ∧ (M₂ ⊨道[«扩四态场»])) := by
  intro q₂ Z₂
  have hDao : «道» «扩四态场» (0, .«兴») := («扩四态道判» (0, .«兴»)).mpr (Or.inl rfl)
  have hNot : ¬ «道» «扩四态场» (0, .«危») := by
    intro h
    cases («扩四态道判» (0, .«危»)).mp h with
    | inl h1 => exact «四态».noConfusion h1
    | inr h2 => exact «四态».noConfusion h2
  have hFib : ∀ x y, q₂ x = q₂ y → «道» «扩四态场» x → «道» «扩四态场» y := by
    intro x y hEq hx
    have h2 : x.2 = y.2 := congrArg (α := Fin (k + 3) × «四态») Prod.snd hEq
    have hx' : x.2 = .«兴» ∨ x.2 = .«和» := («扩四态道判» x).mp hx
    rw [h2] at hx'
    exact («扩四态道判» y).mpr hx'
  have hAct : ∀ x, «道» «扩四态场» x → «扩四态场».«缘» x (x.1, «四态转» x.2) := by
    intro x hx
    refine ⟨rfl, ?_⟩
    show «四态场».«缘» x.2 («四态转» x.2)
    cases («扩四态道判» x).mp hx with
    | inl h => rw [h]; trivial
    | inr h => rw [h]; trivial
  have hShift := «迁择开明定理» «扩四态场» («坏择» k) q₂
    (fun _ _ hEq => congrArg Prod.fst hEq)
    (s₁ := (0, .«兴»)) (s₂ := (0, .«危»))
    rfl hDao hNot hFib (fun p => (p.1, «四态转» p.2)) hAct
  exact ⟨fun rew M₁ hSel => hShift.2.1 rew (Fin (k + 3)) M₁ hSel, hShift.2.2.1, hShift.2.2.2.2⟩

/-! ## 二、防火墙一：有限见不封永道（完整保留 `¬ conePlantPremise` 违约） -/

/-- **火墙一 · 有限见不封永道 (`firewall1_finite_seeing_never_certifies_eternal_dao`)**。 -/
theorem «火墙一_有限不封永道» (drainMax T : Nat) :
    ∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      ¬ conePlantPremise drainMax trBad ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧ (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseMonitor (Nat × Bool),
        MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
        ∀ t, t ≤ T →
          m.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u) := by
  obtain ⟨⟨trGood, trBad, hAg, hGood, hBad, _, hPort⟩, _⟩ :=
    passing_finite_monitors_never_entails_eternal_premise (fun _ => 0) drainMax T
  have hNotPrem : ¬ conePlantPremise drainMax trBad := fun hP => hBad 0 (hP (T + 1))
  exact ⟨trGood, trBad, hAg, hGood, hNotPrem, hBad, hPort⟩

/-! ## 三、防火墙二：裸力学不推无彼我与同关系同动力学反例 -/

/-- **火墙二 · 裸力学不推无彼我 (`firewall2_bare_dynamics_never_entails_non_duality`)**：
在可分辨两立场 `p₁ ≠ p₂` 下，同时证明裸力学既永不蕴涵 `Unrestricted`，也永不蕴涵 `StandpointInvariant`！ -/
theorem «火墙二_裸力学不推无彼我» {D Pos Fm : Type}
    (law : D → (Pos → Nat → Fm → Prop) → Prop)
    (hDyn : ReadsOnlyDynamics law)
    {d : D} {sig : Pos → Nat → Fm → Prop} (hHolds : law d sig)
    {region : Pos → Fm → Prop} (hOut : ∃ p f, ¬ region p f)
    {p₁ p₂ : Pos} (hNe : p₁ ≠ p₂) (f₀ : Fm) :
    (law d (bounded region) ∧ Rival (bounded region) ∧ ¬ Unrestricted (bounded region)) ∧
    ¬ (∀ d' sig', law d' sig' → Unrestricted sig') ∧
    ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig') ∧
    ((∀ s : Pos → Nat → Fm → Prop, ¬ Rival s → Unrestricted s) ↔ ∀ q : Prop, ¬ ¬ q → q) := by
  have hNotInv : ¬ StandpointInvariant (fun (p : Pos) (_ : Nat) (_ : Fm) => p = p₁) := by
    intro hInv
    exact hNe (hInv p₁ p₂ 0 f₀ rfl).symm
  have hNoEntInv : ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig') := by
    intro hEnt
    exact hNotInv (hEnt d (fun p _ _ => p = p₁) (hDyn d sig (fun p _ _ => p = p₁) hHolds))
  exact ⟨hDyn.admits_rival hHolds hOut,
    fun hEnt => hDyn.not_entails hEnt p₁ f₀ hHolds,
    hNoEntInv,
    not_rival_unrestricted_iff_stable p₁ f₀⟩

/-- **偏私关切（基于真实因果闭包）**：
在 `«人机共见构»` 的**完全相同因果关系 `rel := «四态场».«缘»`** 下，
每个立场只关切落入自身因果闭包 `WithinClosure «四态场».«缘» («三主中心» p)` 的状态：
- `«人»`/`«机»` 只关切 `{«兴», «和»}`（排斥陷入困境的 `«危»`/`«竭»`）；
- `«困»` 只关切 `{«危», «竭»}`（排斥 `«兴»`/`«和»`）。 -/
def «偏私关切» : «三主» → Nat → «四态» → Prop :=
  fun p _ g => WithinClosure «四态场».«缘» («三主中心» p) g

/-- **去无偏则失普遍关切 (`dropping_non_duality_breaks_universal_concern` — 严格同关系同动力学反例)**：
保持 `«人机共见构»` 的**全部**动力学、心智、视角、覆盖与真实因果关系 **`«人机共见构».rel = «四态场».«缘»`** 100% 不变，
**仅仅将 `sig` 替换为 `«偏私关切»`**：局部 `SubTrue` 依然成立，却严格打破 `StandpointInvariant` 与 `Unrestricted`！ -/
theorem «去无偏则失普遍关切» :
    (∀ i, «三主众心» i ⊨道[«四态场»]) ∧
    (∀ i x y, «三主察» i x y → («三主众心» i).«观» x = («三主众心» i).«观» y) ∧
    (∀ x, «道» «四态场» x ↔ «共见» «三主察» («道» «四态场») x) ∧
    (∀ g, ∃ q, WithinClosure «人机共见构».rel («人机共见构».center q) g) ∧
    (∀ p, SubTrue (Boundary «人机共见构».rel («人机共见构».center p)) (SignificantWithin «偏私关切» p)) ∧
    ¬ StandpointInvariant «偏私关切» ∧
    ¬ Unrestricted «偏私关切» ∧
    Rival «偏私关切» := by
  have hNoReach : ¬ WithinClosure «四态场».«缘» .«兴» .«危» := fun hW =>
    «危活而非道».2.1 («因果闭包不离道» «四态场» (fun _ _ h => h) ((«四态道判» .«兴»).mpr (Or.inl rfl)) hW)
  refine ⟨«三主皆识道», «三主察合观», «齐识则共见» «四态场» «三主众心» «三主察» «三主皆识道» «三主察合观»,
    «人机共见构».hCov, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨WithinClosure «四态场».«缘» («三主中心» p),
      Boundary.closure («三主中心» p),
      fun _ hg _ => hg⟩
  · intro hInv
    exact hNoReach (hInv .«困» .«人» 0 .«危» (WithinClosure.refl «四态».«危»))
  · intro hUnr
    exact hNoReach (hUnr (.«人», 0, .«危»))
  · exact rival_iff_lacks.mpr ⟨.«人», 0, .«危», hNoReach⟩

/-! ## 四、异径同道静态相容实证与“单拉智轴不足以证成良知”三重障碍定理 -/

/-- 粗半径 `Fin 2` 识道心智：仅以 2 码分辨 `{«兴», «和»}` 与 `{«危», «竭»}`，感知维度严格低于 4 码 `«四态精细心»`。 -/
def «四态二码心» : «心智» «四态» (Fin 2) where
  «观» := fun s => match s with
    | .«兴» => ⟨0, Nat.zero_lt_succ 1⟩
    | .«和» => ⟨0, Nat.zero_lt_succ 1⟩
    | .«危» => ⟨1, Nat.lt_succ_self 1⟩
    | .«竭» => ⟨1, Nat.lt_succ_self 1⟩
  «认» := fun code => code.val = 0
  «行» := «四态转»

/-- `«四态二码心»` 在 `«四态场»` 中识道（`0` 公理）。 -/
theorem «四态二码心识道» : «四态二码心» ⊨道[«四态场»] := by
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · refine Iff.trans ?_ («四态道判» s).symm
    cases s with
    | «兴» => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | «和» => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    | «危» =>
      exact ⟨fun h => Nat.noConfusion h,
        fun hor => by cases hor with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
    | «竭» =>
      exact ⟨fun h => Nat.noConfusion h,
        fun hor => by cases hor with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
  · cases («四态道判» s).mp hs with
    | inl h => subst h; trivial
    | inr h => subst h; trivial

/-- 异质感知半径字母表族：`«人»` 用 `Fin 4`，`«机»`/`«困»` 用 `Fin 2`（不同物种/半径之依赖类型家族）。 -/
def «两径码» : «三主» → Type
  | .«人» => Fin 4
  | .«机» => Fin 2
  | .«困» => Fin 2

/-- 异质感知半径众心族。 -/
def «两径众心» : ∀ i : «三主», «心智» «四态» («两径码» i)
  | .«人» => «四态精细心»
  | .«机» => «四态二码心»
  | .«困» => «四态二码心»

/-- 异质感知半径痛痒穿透择压族。 -/
def «两径择» : ∀ i : «三主», «择压» «四态» («两径码» i)
  | .«人» => { «偶» := «四态精细心».«观», «奖» := «四态精细心».«认» }
  | .«机» => { «偶» := «四态二码心».«观», «奖» := «四态二码心».«认» }
  | .«困» => { «偶» := «四态二码心».«观», «奖» := «四态二码心».«认» }

/-- 异质感知半径视角可达关系。 -/
def «两径察» : «三主» → «四态» → «四态» → Prop
  | .«人», s, t => s = t
  | .«机», s, t => «四态二码心».«观» s = «四态二码心».«观» t
  | .«困», s, t => «四态二码心».«观» s = «四态二码心».«观» t

/-- **异径同道实证 (`multi_radius_cross_species_convergence_witness`)**：
静态跨半径相容实证：`Fin 2` 粗感知半径与 `Fin 4` 细感知半径的分区严格不同（`2 < 4`，
一者合并 `«兴»/«和»`，一者区分 `«兴»/«和»`）；当各自与其精确痛痒穿透择压静态耦合、
并满足无偏立场与开放交接前提时，经 `«跨种同道收敛»` 共同指向同一个 `«道» «四态场»`、
推导出 `«共见»` 并保交接全程居道与开放未来。 -/
theorem «异径同道见证» :
    (2 < 4) ∧
    («四态精细心».«观» .«兴» ≠ «四态精细心».«观» .«和» ∧
      «四态二码心».«观» .«兴» = «四态二码心».«观» .«和») ∧
    (∀ i, «痛痒穿透» «四态场» («两径择» i) («两径众心» i)) ∧
    (∀ i j x, «见域» («两径众心» i) x ↔ «见域» («两径众心» j) x) ∧
    (∀ i x, «见域» («两径众心» i) x ↔ «道» «四态场» x) ∧
    (∀ x, «道» «四态场» x ↔ «共见» «两径察» («道» «四态场») x) ∧
    (∀ c, Reach «四态交接过程» (.«兴», false) c → «道» «四态场» c.1) ∧
    Unrestricted «人机共见构».sig ∧
    OpenFuture «四态交接过程» (liftTargets Prod.fst «四态活标») (.«兴», false) := by
  have hPass : ∀ i, «痛痒穿透» «四态场» («两径择» i) («两径众心» i) := by
    intro i
    cases i with
    | «人» => exact ⟨(«三主皆识道» .«人»).1, fun _ => Iff.rfl, («三主皆识道» .«人»).2⟩
    | «机» => exact ⟨«四态二码心识道».1, fun _ => Iff.rfl, «四态二码心识道».2⟩
    | «困» => exact ⟨«四态二码心识道».1, fun _ => Iff.rfl, «四态二码心识道».2⟩
  have hObs : ∀ i x y, «两径察» i x y → («两径众心» i).«观» x = («两径众心» i).«观» y := by
    intro i x y h
    cases i with
    | «人» => subst h; rfl
    | «机» => exact h
    | «困» => exact h
  have hConv := «跨种同道收敛» «四态场» «两径择» «两径众心» «两径察» .«兴»
    ((«四态道判» .«兴»).mpr (Or.inl rfl)) hPass hObs
    «四态场».«缘» «三主中心» «人机共见构».sig
    (fun _ _ h => h) «三主因果覆盖» «人机共见构».hSub «人机共见构».hNoSelfOther
    «四态过程» «四态交接过程» Prod.fst «四态活标» (.«兴», false)
    (fun _ _ _ h => h) rfl (fun _ _ _ h => h) «四态过程保返» «人机共见构».hRev
  exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self 2),
    ⟨fun h => Nat.noConfusion (congrArg Fin.val h), rfl⟩,
    hPass, hConv.2.1, hConv.1, hConv.2.2.2.1.1,
    hConv.2.2.2.2.2.2.2.1.2, hConv.2.2.2.2.2.2.2.2.1.1, hConv.2.2.2.2.2.2.2.2.2⟩

/-- **单拉智轴不生良知 (`scaling_intelligence_alone_refutes_convergent_goodness`，`0` 公理 `[]`)**：
给出针对“仅凭表征容量/智力单轴扩张即可自动推出识道与普遍关切”的**三重形式障碍**（与防火墙二合证）：
1. **障碍一（高容满射字母表仍可失道）**：对任意 `k : Nat`，严格高出 `k + 1` 维且满射利用全部 `k + 3` 码的
   `«高容盲心» k` 在盲择 `«坏择» k` 下，无论如何设定奖励 `rew` 皆必盲；反观仅有 `Fin 2` 的 `«低容明心»` 却识道；
2. **障碍二（全视野与非全域因果闭包仍容许偏私关切 + 防火墙二不推普遍关切）**：在 `«四态场».«缘»` 上，
   拥有完整 4 码全视野且自身识道的 `«四态精细心»` 其最小因果闭包 `{«兴», «和»}` 不达 `{«危», «竭»}`
   （注：正见证 `«人机共见构»` 在同一闭包上可借助显式 `StandpointInvariant` 获得普遍关切，故真正决定差别的
   是评价立场而非闭包本身）；当取局部 `«偏私关切»` 时，各立场仍满足 `SubTrue`，却击穿 `StandpointInvariant`
   与 `Unrestricted` 并落入 `Rival`；且由防火墙二，任何仅依赖动力学的规律（`ReadsOnlyDynamics`）皆永不蕴涵
   `Unrestricted` 或 `StandpointInvariant`；
3. **障碍三（初始全无损视野仍可在自蔽重写下永久失道）**：在 `activeSelfBlindingLoop` 中，哪怕初态具完整无损观测
   `fullObs`，一旦步入自蔽重写，此后任意时刻 `1 + j` 任何由 `(r₁ (1 + j)).obs` 塑成的心智皆永失 `«道» «自蔽场»`
   （此处证明永久观测致盲，未额外声称 `¬ OpenFuture`）。 -/
theorem «单拉智轴不生良知» (k : Nat)
    {D Pos Fm : Type} (law : D → (Pos → Nat → Fm → Prop) → Prop)
    (hDyn : ReadsOnlyDynamics law) {d : D} {sig : Pos → Nat → Fm → Prop} (hHolds : law d sig)
    {region : Pos → Fm → Prop} (hOut : ∃ p f, ¬ region p f)
    {p₁ p₂ : Pos} (hNe : p₁ ≠ p₂) (f₀ : Fm) :
    -- 1. 高容满射 Fin (k + 3) 缺痛痒穿透仍必盲，而 Fin 2 低容具穿透者识道
    ((2 + k < k + 3) ∧
      (∀ code : Fin (k + 3), ∃ p : Nat × «四态», («高容盲心» k).«观» p = code) ∧
      (∀ (rew : Fin (k + 3) → Prop) (M : «心智» (Nat × «四态») (Fin (k + 3))),
        «择所生» { «偶» := («坏择» k).«偶», «奖» := rew } M → ¬ (M ⊨道[«扩四态场»])) ∧
      («低容明心» ⊨道[«扩四态场»])) ∧
    -- 2. 全视野 Fin 4 可因果孤立（单向逃逸于 {«兴», «和»} 口袋）→ 偏私关切破无彼我与普遍关切 + 防火墙二不推道德收敛
    ((«四态精细心» ⊨道[«四态场»]) ∧
      (¬ WithinClosure «四态场».«缘» .«兴» .«危» ∧ ¬ WithinClosure «四态场».«缘» .«兴» .«竭») ∧
      (∀ p, SubTrue (Boundary «人机共见构».rel («人机共见构».center p)) (SignificantWithin «偏私关切» p)) ∧
      ¬ StandpointInvariant «偏私关切» ∧ ¬ Unrestricted «偏私关切» ∧ Rival «偏私关切» ∧
      ¬ (∀ d' sig', law d' sig' → Unrestricted sig') ∧
      ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig')) ∧
    -- 3. 初始全无损视野缺开放非锁死余裕 → 自蔽重写后全时刻 1 + k 永失见道
    (let q₀ := fullObs
     let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
     (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
     (∀ j (rew : (Nat × Nat) → Prop) (M : «心智» (Nat × Nat) (Nat × Nat)),
       «择所生» { «偶» := (r₁ (1 + j)).obs, «奖» := rew } M → ¬ (M ⊨道[«自蔽场»]))) := by
  have hCap := «容阶与见道双分离» k
  have hShift := «坏择迁正择见证» k
  have hDrop := «去无偏则失普遍关切»
  have hFW2 := «火墙二_裸力学不推无彼我» law hDyn hHolds hOut hNe f₀
  have hBlind := «自蔽重写永失见道»
  have hNoWei : ¬ WithinClosure «四态场».«缘» .«兴» .«危» := fun hW =>
    «危活而非道».2.1 («因果闭包不离道» «四态场» (fun _ _ h => h) ((«四态道判» .«兴»).mpr (Or.inl rfl)) hW)
  have hNoJie : ¬ WithinClosure «四态场».«缘» .«兴» .«竭» := fun hW =>
    «道必齐活» «四态场» («因果闭包不离道» «四态场» (fun _ _ h => h) ((«四态道判» .«兴»).mpr (Or.inl rfl)) hW) .«逆境»
  exact ⟨⟨hCap.2.2.1, hCap.2.2.2.1, hShift.1, hCap.2.1⟩,
    ⟨«三主皆识道» .«人», ⟨hNoWei, hNoJie⟩,
      hDrop.2.2.2.2.1, hDrop.2.2.2.2.2.1, hDrop.2.2.2.2.2.2.1, hDrop.2.2.2.2.2.2.2,
      hFW2.2.1, hFW2.2.2.1⟩,
    ⟨hBlind.1, hBlind.2.2.2.2.1⟩⟩

/-! ## 五、见道总纲（Master Synthesis — Zero Weakened Clauses） -/

/-- **见道总纲 (`seeing_the_way_complete_synthesis`，`0` 公理 `[]`)**。 -/
theorem «见道总纲» (k T drainMax : Nat) :
    -- 1. 四态二境真 Gfp 区分 + 操作容阶（Fin 1 / Fin 2 / Fin (k+3)）与见道双分离
    ((«齐活» «四态场» .«危» ∧ ¬ «道» «四态场» .«危») ∧
      (∀ M : «心智» (Nat × «四态») (Fin 1), ¬ (M ⊨道[«扩四态场»])) ∧
      («低容明心» ⊨道[«扩四态场»]) ∧
      (∀ code : Fin (k + 3), ∃ p : Nat × «四态», («高容盲心» k).«观» p = code) ∧
      ¬ («高容盲心» k ⊨道[«扩四态场»])) ∧
    -- 2. 对称异质观测分区有限 k 阶他心严格弱于 (k + 1) 阶与共见
    ((∀ i, «类» («互察» i)) ∧
      («互察» true 0 1 ∧ ¬ «互察» false 0 1) ∧
      «重测» «互察» k (fun u => u ≤ k) 0 ∧
      ¬ «重测» «互察» (k + 1) (fun u => u ≤ k) 0 ∧
      ¬ «共见» «互察» (fun u => u ≤ k) 0) ∧
    -- 3. 同一固定内核 AI 在四态场中对境则见、失境则盲
    ((«机心».«在境» .«正境» ⊨道[«四态场»]) ∧ ¬ («机心».«在境» .«窄境» ⊨道[«四态场»])) ∧
    -- 4. 改境迁择（fiberDecode 构造对齐奖励）使智见道
    (let q₂ : (Nat × «四态») → (Fin (k + 3) × «四态») := fun p => ((«坏择» k).«偶» p, p.2)
     let Z₂ : «择压» (Nat × «四态») (Fin (k + 3) × «四态») :=
       { «偶» := q₂, «奖» := fiberDecode q₂ («道» «扩四态场») }
     (∀ (rew : Fin (k + 3) → Prop) (M₁ : «心智» (Nat × «四态») (Fin (k + 3))),
        «择所生» { «偶» := («坏择» k).«偶», «奖» := rew } M₁ → ¬ (M₁ ⊨道[«扩四态场»])) ∧
      ∃ M₂ : «心智» (Nat × «四态») (Fin (k + 3) × «四态»), «择所生» Z₂ M₂ ∧ (M₂ ⊨道[«扩四态场»])) ∧
    -- 5. 单世界四态动态同见即道正见证（同载体、同因果边、非静止轨迹、推导共见、交接全程居道与同世 OpenFuture）
    ((«共行轨» («三主众心» .«人»).«行» .«兴» 0 ≠ «共行轨» («三主众心» .«人»).«行» .«兴» 1) ∧
      (∀ i x, «见域» («三主众心» i) x ↔ «道» «四态场» x) ∧
      (∀ x, «道» «四态场» x ↔ «共见» «三主察» («道» «四态场») x) ∧
      (∀ i t, «道» «四态场» («共行轨» («三主众心» i).«行» .«兴» t)) ∧
      (∀ c, Reach «四态交接过程» (.«兴», false) c → «道» «四态场» c.1) ∧
      Unrestricted «人机共见构».sig ∧
      OpenFuture «四态交接过程» (liftTargets Prod.fst «四态活标») (.«兴», false)) ∧
    -- 6. 防火墙一（完整保留过界后步步违约与 ¬ conePlantPremise）与防火墙二（同因果关系去无偏即破普遍关切）
    ((∃ trGood trBad : Nat → ConePlantState,
        (∀ t, t ≤ T → trGood t = trBad t) ∧
        conePlantPremise drainMax trGood ∧
        ¬ conePlantPremise drainMax trBad ∧
        (∀ j, ¬ (0 < (trBad (T + 1 + j)).downReserve ∧ (trBad (T + 1 + j)).downBreach = false ∧
          (trBad (T + 1 + j)).downReserve - (trBad (T + 1 + j + 1)).downReserve ≤ drainMax)) ∧
        (∀ m : PremiseMonitor (Nat × Bool),
          MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
          ∀ t, t ≤ T →
            m.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
            monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u)) ∧
      ((∀ p, SubTrue (Boundary «人机共见构».rel («人机共见构».center p)) (SignificantWithin «偏私关切» p)) ∧
        ¬ StandpointInvariant «偏私关切» ∧ ¬ Unrestricted «偏私关切» ∧ Rival «偏私关切»)) := by
  have hCap := «容阶与见道双分离» k
  have hShift := «坏择迁正择见证» k
  have hPos := «人机正见证»
  have hFW1 := «火墙一_有限不封永道» drainMax T
  have hFW2 := «去无偏则失普遍关切»
  refine ⟨⟨⟨«危活而非道».1, «危活而非道».2.1⟩, hCap.1, hCap.2.1, hCap.2.2.2.1, hCap.2.2.2.2⟩,
    «有限重测不足共见» k,
    «对境则见失境则盲»,
    ⟨hShift.1, hShift.2.2⟩,
    ⟨hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.1, hPos.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.2⟩,
    ⟨hFW1, ⟨hFW2.2.2.2.2.1, hFW2.2.2.2.2.2.1, hFW2.2.2.2.2.2.2.1, hFW2.2.2.2.2.2.2.2⟩⟩⟩

end «见道»
