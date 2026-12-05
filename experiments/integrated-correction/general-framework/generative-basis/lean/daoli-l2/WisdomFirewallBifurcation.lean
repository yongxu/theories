import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.EvaluativeIndependence
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Firewall-2 Automatic Bifurcation & Classical Wisdom Mechanism Proofs (`daoli-l2/WisdomFirewallBifurcation.lean`)

Pure `Init`-only (`0` axioms, `0` Mathlib, `0` `sorry`) meta-theorems and concrete mechanism
proofs demonstrating why projecting traditional wisdom glyphs (`道理仁义智信和谐友善...`) onto
the `30`-root Daoli DAG automatically enforces **Firewall 2 (`ParamIndep` / `not_entails`)**:

## Part I — Compositional Firewall-2 Propagation & Auto-Bifurcation Meta-Theorems
1. Closure of `ParamIndep` across connectives (`top`, `bot`, `neg`, `conj`, `disj`, `imp`,
   `forall`, `exists`) and modal kernel operators (`Box`, `Closed`, `Gfp`).
2. `usesNormative_false_paramIndep`: Any concept DAG `e : ConceptExpr D V` containing zero
   normative (`生`) atoms (`usesNormative e = false`) evaluates to a `ParamIndep` law.
3. `mech_dag_cannot_entail_normative`: No mechanistic concept DAG (`usesNormative e = false`)
   can entail any target virtue `Target : D → V → Prop` that fails at an admissible counter-
   parameter `v₀` under the same dynamics `d`.
4. `normative_sensitive_requires_eth_ancestor` + `syntactic_eth_not_sufficient_witness`:
   Any genuinely evaluative predicate (`EvalSensitive (eval e)`) MUST contain at least one
   normative ancestor (`usesNormative e = true`), while mere syntactic occurrence of `ethAtom`
   in a vacuous expression is NOT sufficient.
5. `dual_aspect_splitting`: Exact 4-part decomposition theorem for dual-aspect classical
   concepts `Dual d v := Mech d ∧ Eth d v` (`道`, `德`, `义`, `公`, `正`, `友`).

## Part II — Concrete 0-Axiom Mechanism Proofs for Classical Wisdom Concepts
1. `cheng_vs_wei_dichotomy` (`诚` / `信` vs `伪`): `Modal.widening_refines_separates` instantiation.
2. `qian_vs_ao_blindspot` (`谦` vs `傲`): keeping interface refinement open vs sealing coarse view.
3. `jian_gfp_viability`, `reserve_strict_drain_bound`, `tan_infinite_excess_impossible` (`节/俭` vs `贪/竭`):
   eternal `Gfp` reserve viability under `draw ≤ supply` vs finite exhaustion bound (`n ≤ reserve 0`).
4. `ren_you_dual_splitting_witness` (`仁`/`友`): symmetric mutual sustenance (`cyclic_pair_dissipative_invariant`)
   paired with scope-indexed `CountsOther` parameter, proving necessity of mutual sustenance and
   non-entailment from mutual sustenance alone.
5. `ji_xiong_hui_lin_lattice` (`吉 / 凶 / 悔 / 吝`): four-way separation across `OpenFuture`, breach,
   revocable handoff recovery, and static safe-trap lock.
6. `jie_ding_hui_chain` (`戒 / 定 / 慧`): `Closed` guard (`戒`) certifies `Gfp` kernel invariance (`定`)
   and interface widening (`慧`) heals coarse blind spots while preserving closed certificates.
7. `fang_bei_jiu_clock_law` (`防 / 备 / 救` vs `急 / 怠`): `reflective_competing_clocks_iff` (`0` axioms).
8. `zhong_yong_boundary_balance` (`中 / 节 / 衡`): weighted cyclic balance preserves joint `Gfp`
   viability along every finite trace.
-/

namespace WisdomFirewallBifurcation

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.EvaluativeIndependence
open ConstructiveSynthesis.ReflectiveCapture

universe u v w

/-! ## Part I.1 — Closure of `ParamIndep` Across Connectives & Modal Kernel Operators -/

theorem paramIndep_top {D : Type u} {V : Type v} :
    ParamIndep (fun (_ : D) (_ : V) => True) :=
  fun _ _ _ h => h

theorem paramIndep_bot {D : Type u} {V : Type v} :
    ParamIndep (fun (_ : D) (_ : V) => False) :=
  fun _ _ _ h => h

theorem paramIndep_neg {D : Type u} {V : Type v} {P : D → V → Prop}
    (hP : ParamIndep P) : ParamIndep (fun d v => ¬ P d v) :=
  fun d v v' hNot hv' => hNot (hP d v' v hv')

theorem paramIndep_conj {D : Type u} {V : Type v} {P Q : D → V → Prop}
    (hP : ParamIndep P) (hQ : ParamIndep Q) :
    ParamIndep (fun d v => P d v ∧ Q d v) :=
  fun d v v' ⟨hp, hq⟩ => ⟨hP d v v' hp, hQ d v v' hq⟩

theorem paramIndep_disj {D : Type u} {V : Type v} {P Q : D → V → Prop}
    (hP : ParamIndep P) (hQ : ParamIndep Q) :
    ParamIndep (fun d v => P d v ∨ Q d v) :=
  fun d v v' hpq => match hpq with
    | Or.inl hp => Or.inl (hP d v v' hp)
    | Or.inr hq => Or.inr (hQ d v v' hq)

theorem paramIndep_imp {D : Type u} {V : Type v} {P Q : D → V → Prop}
    (hP : ParamIndep P) (hQ : ParamIndep Q) :
    ParamIndep (fun d v => P d v → Q d v) :=
  fun d v v' hImp hp' => hQ d v v' (hImp (hP d v' v hp'))

theorem paramIndep_forall {I : Type w} {D : Type u} {V : Type v}
    {P : I → D → V → Prop} (hP : ∀ i, ParamIndep (P i)) :
    ParamIndep (fun d v => ∀ i, P i d v) :=
  fun d v v' hAll i => hP i d v v' (hAll i)

theorem paramIndep_exists {I : Type w} {D : Type u} {V : Type v}
    {P : I → D → V → Prop} (hP : ∀ i, ParamIndep (P i)) :
    ParamIndep (fun d v => ∃ i, P i d v) :=
  fun d v v' ⟨i, hi⟩ => ⟨i, hP i d v v' hi⟩

theorem paramIndep_box {D : Type u} {V : Type v} (R : D → D → Prop)
    {P : D → V → Prop} (hP : ParamIndep P) :
    ParamIndep (fun d v => Box R (fun d' => P d' v) d) :=
  fun _ v v' hBox d' hr => hP d' v v' (hBox d' hr)

theorem paramIndep_closed {D : Type u} {V : Type v} (R : D → D → Prop)
    {P : D → V → Prop} (hP : ParamIndep P) :
    ParamIndep (fun d v => Closed R (fun d' => P d' v) ∧ P d v) :=
  fun d v v' ⟨hCl, hp⟩ =>
    ⟨fun x hx y hr => hP y v v' (hCl x (hP x v' v hx) y hr), hP d v v' hp⟩

theorem paramIndep_gfp {D : Type u} {V : Type v} (R : D → D → Prop)
    {P : D → V → Prop} (hP : ParamIndep P) :
    ParamIndep (fun d v => Gfp (guardBoxOp R (fun d' => P d' v)) d) := by
  intro d v v' ⟨K, hPost, hd⟩
  refine ⟨K, fun x hx => ?_, hd⟩
  have hStep := hPost x hx
  exact ⟨hP x v v' hStep.1, hStep.2⟩

/-! ## Part I.2 — Concept DAG Syntax, Normative Ancestry & Auto-Bifurcation -/

/-- Compositional concept DAG over dynamical type `D` and evaluative parameter type `V`.
- `mechAtom P`: pure Stratum-1/2 mechanistic/dynamical predicate depending only on `D`.
- `ethAtom Q`: Stratum-3 normative/evaluative predicate (anchored on `生`, `∅_dyn`).
- Logical & modal constructors preserve `ParamIndep` whenever zero `ethAtom` occurs. -/
inductive ConceptExpr (D : Type u) (V : Type v) : Type (max u v + 1)
  | mechAtom (P : D → Prop) : ConceptExpr D V
  | ethAtom (Q : D → V → Prop) : ConceptExpr D V
  | top : ConceptExpr D V
  | bot : ConceptExpr D V
  | neg (e : ConceptExpr D V) : ConceptExpr D V
  | conj (e₁ e₂ : ConceptExpr D V) : ConceptExpr D V
  | disj (e₁ e₂ : ConceptExpr D V) : ConceptExpr D V
  | imp (e₁ e₂ : ConceptExpr D V) : ConceptExpr D V
  | modalBox (R : D → D → Prop) (e : ConceptExpr D V) : ConceptExpr D V
  | modalGfp (R : D → D → Prop) (e : ConceptExpr D V) : ConceptExpr D V

/-- Semantic interpretation of a concept DAG as a predicate `D → V → Prop`. -/
def ConceptExpr.eval {D : Type u} {V : Type v} : ConceptExpr D V → D → V → Prop
  | .mechAtom P, d, _ => P d
  | .ethAtom Q, d, v => Q d v
  | .top, _, _ => True
  | .bot, _, _ => False
  | .neg e, d, v => ¬ e.eval d v
  | .conj e₁ e₂, d, v => e₁.eval d v ∧ e₂.eval d v
  | .disj e₁ e₂, d, v => e₁.eval d v ∨ e₂.eval d v
  | .imp e₁ e₂, d, v => e₁.eval d v → e₂.eval d v
  | .modalBox R e, d, v => Box R (fun d' => e.eval d' v) d
  | .modalGfp R e, d, v => Gfp (guardBoxOp R (fun d' => e.eval d' v)) d

/-- Transitive syntactic ancestry check: whether `e` depends on any Stratum-3 (`生`) atom. -/
def ConceptExpr.usesNormative {D : Type u} {V : Type v} : ConceptExpr D V → Bool
  | .mechAtom _ => false
  | .ethAtom _ => true
  | .top => false
  | .bot => false
  | .neg e => e.usesNormative
  | .conj e₁ e₂ => e₁.usesNormative || e₂.usesNormative
  | .disj e₁ e₂ => e₁.usesNormative || e₂.usesNormative
  | .imp e₁ e₂ => e₁.usesNormative || e₂.usesNormative
  | .modalBox _ e => e.usesNormative
  | .modalGfp _ e => e.usesNormative

/-- Genuine evaluative sensitivity: holding `d` fixed, changing `v` flips truth of `P`. -/
def EvalSensitive {D : Type u} {V : Type v} (P : D → V → Prop) : Prop :=
  ∃ d v₁ v₂, P d v₁ ∧ ¬ P d v₂

/-- **Theorem 1 (Firewall-2 Propagation along the Glyph DAG, `0` axioms):**
If a concept DAG `e` has NO Stratum-3 (`生`) ancestor (`e.usesNormative = false`), then its
semantics is parameter-independent (`ParamIndep e.eval`). -/
theorem usesNormative_false_paramIndep {D : Type u} {V : Type v} (e : ConceptExpr D V) :
    e.usesNormative = false → ParamIndep e.eval := by
  induction e with
  | mechAtom P =>
      intro _; exact paramIndep_of_dynamics P
  | ethAtom Q =>
      intro h; cases h
  | top =>
      intro _; exact paramIndep_top
  | bot =>
      intro _; exact paramIndep_bot
  | neg e ih =>
      intro h; exact paramIndep_neg (ih h)
  | conj e₁ e₂ ih₁ ih₂ =>
      intro h
      cases h₁ : e₁.usesNormative with
      | true =>
          rw [ConceptExpr.usesNormative, h₁] at h
          cases h
      | false =>
          rw [ConceptExpr.usesNormative, h₁] at h
          exact paramIndep_conj (ih₁ h₁) (ih₂ h)
  | disj e₁ e₂ ih₁ ih₂ =>
      intro h
      cases h₁ : e₁.usesNormative with
      | true =>
          rw [ConceptExpr.usesNormative, h₁] at h
          cases h
      | false =>
          rw [ConceptExpr.usesNormative, h₁] at h
          exact paramIndep_disj (ih₁ h₁) (ih₂ h)
  | imp e₁ e₂ ih₁ ih₂ =>
      intro h
      cases h₁ : e₁.usesNormative with
      | true =>
          rw [ConceptExpr.usesNormative, h₁] at h
          cases h
      | false =>
          rw [ConceptExpr.usesNormative, h₁] at h
          exact paramIndep_imp (ih₁ h₁) (ih₂ h)
  | modalBox R e ih =>
      intro h; exact paramIndep_box R (ih h)
  | modalGfp R e ih =>
      intro h; exact paramIndep_gfp R (ih h)

/-- **Theorem 2 (Mechanistic DAG Non-Entailment of Normative Virtues, `0` axioms):**
Any `0`-`生` concept DAG `e` holding at `(d, v)` can NEVER universally entail a target virtue
`Target : D → V → Prop` that fails at an admissible counter-parameter `v₀` under the same `d`. -/
theorem mech_dag_cannot_entail_normative {D : Type u} {V : Type v}
    (e : ConceptExpr D V) (hNoEth : e.usesNormative = false)
    {Target : D → V → Prop} {d : D} {v : V}
    (hHolds : e.eval d v) {v₀ : V} (hFails : ¬ Target d v₀) :
    ¬ (∀ d' v', e.eval d' v' → Target d' v') :=
  (usesNormative_false_paramIndep e hNoEth).cannot_entail_dep hHolds hFails

/-- **Theorem 3 (Syntactic Necessity of `生`-Ancestry for Genuine Normativity, `0` axioms):**
Every genuinely evaluative concept DAG (`EvalSensitive e.eval`) MUST trace transitively to
at least one `ethAtom` (`e.usesNormative = true`). Proof is strictly constructive (`0` axioms). -/
theorem normative_sensitive_requires_eth_ancestor {D : Type u} {V : Type v}
    (e : ConceptExpr D V) (hSens : EvalSensitive e.eval) :
    e.usesNormative = true := by
  cases h : e.usesNormative with
  | true => rfl
  | false =>
      rcases hSens with ⟨d, v₁, v₂, h₁, h₂⟩
      exact False.elim (h₂ (usesNormative_false_paramIndep e h d v₁ v₂ h₁))

/-- **Theorem 3b (Syntactic Mention Alone is Not Sufficient, `0` axioms):**
Merely mentioning `ethAtom` inside an inconsistent or degenerate DAG yields `usesNormative = true`
yet still collapses to `ParamIndep` and fails `EvalSensitive`. -/
theorem syntactic_eth_not_sufficient_witness {D : Type u} {V : Type v} (Q : D → V → Prop) :
    let e : ConceptExpr D V := .conj .bot (.ethAtom Q)
    e.usesNormative = true ∧ ParamIndep e.eval ∧ ¬ EvalSensitive e.eval := by
  refine ⟨rfl, ?_, ?_⟩
  · intro d v v' h; exact False.elim h.1
  · intro ⟨d, v₁, v₂, h₁, _⟩; exact h₁.1

/-- **Theorem 4 (Dual-Aspect Concept Splitting — `道 / 德 / 义 / 公 / 正 / 友`, `0` axioms):**
Whenever a classical wisdom concept splits into a mechanistic precondition `Mech : D → Prop` and
an evaluative orientation `Eth : D → V → Prop`, with `Mech d₀`, `Eth d₀ v₁`, and `¬ Eth d₀ v₀`:
(1) `Mech` is necessary for `Dual`;
(2) `Mech` NEVER entails `Dual`;
(3) `Dual` is genuinely `EvalSensitive`;
(4) there exists a rival witness sharing identical `Mech d₀` yet failing `Dual d₀ v₀`. -/
theorem dual_aspect_splitting {D : Type u} {V : Type v}
    (Mech : D → Prop) (Eth : D → V → Prop)
    {d₀ : D} {v₁ v₀ : V} (hMech : Mech d₀) (hYes : Eth d₀ v₁) (hNo : ¬ Eth d₀ v₀) :
    let Dual : D → V → Prop := fun d v => Mech d ∧ Eth d v
    (∀ d v, Dual d v → Mech d) ∧
    (¬ ∀ d v, Mech d → Dual d v) ∧
    EvalSensitive Dual ∧
    (Mech d₀ ∧ ¬ Dual d₀ v₀) := by
  refine ⟨fun _ _ h => h.1, ?_, ?_, ⟨hMech, fun hDual => hNo hDual.2⟩⟩
  · intro hEntails; exact hNo (hEntails d₀ v₀ hMech).2
  · exact ⟨d₀, v₁, v₀, ⟨hMech, hYes⟩, fun hDual => hNo hDual.2⟩

/-! ## Part II — Concrete 0-Axiom Proofs for Classical Wisdom Glyphs -/

/-- **Theorem 5 (`诚 / 信` vs `伪`, Trustworthy Integrity vs. Facade, `0` axioms):**
Under a coarse public agreement relation `PublicAgree` that identifies an honest instance `u₁`
and a deceptive facade `u₂`, no `PublicAgree`-closed certificate can be both sound and complete.
Widening observation via a private probe `WideProbe` (`∀ x y, WideProbe x y → PublicAgree x y`)
separates `诚` (`PropU u₁`) from `伪` (`¬ PropU u₂`) while preserving every coarse certificate. -/
theorem cheng_vs_wei_dichotomy {U : Type u} {PublicAgree WideProbe : U → U → Prop}
    {PropU : U → Prop}
    (hRefines : ∀ x y, WideProbe x y → PublicAgree x y)
    {u₁ u₂ : U} (hCoarseSame : PublicAgree u₁ u₂) (hCheng : PropU u₁) (hWei : ¬ PropU u₂)
    (hWideSeparates : ∃ cert : U → Prop, Closed WideProbe cert ∧ ∀ u, cert u ↔ PropU u) :
    (∀ cert : U → Prop, Closed PublicAgree cert → Closed WideProbe cert) ∧
    (¬ ∃ cert : U → Prop, Closed PublicAgree cert ∧ ∀ u, cert u ↔ PropU u) ∧
    (¬ WideProbe u₁ u₂) ∧
    (∃ x y, PublicAgree x y ∧ ¬ WideProbe x y) :=
  widening_refines_separates hRefines hCoarseSame hCheng hWei hWideSeparates

/-- **Theorem 6 (`谦` vs `傲`, Open-Boundary Epistemic Humility vs. Sealed Arrogance, `0` axioms):**
Refining one's observation boundary (`谦`, `Wide`) recovers exact separation wherever a coarse
sealed frame (`傲`, `Coarse`) blinds across an agreeing pair; holding fast to the coarse frame
makes any closed sound-and-complete certificate impossible, and any sound coarse certificate
wrongly rejects the viable state `u₁` or leaks the failing state `u₂`. -/
theorem qian_vs_ao_blindspot {U : Type u} {CoarseAgree WideAgree : U → U → Prop}
    {PropU : U → Prop}
    (hRefines : ∀ x y, WideAgree x y → CoarseAgree x y)
    {u₁ u₂ : U} (hCoarseSame : CoarseAgree u₁ u₂) (hViable : PropU u₁) (hFail : ¬ PropU u₂)
    (certCoarse : U → Prop) (hClosedCoarse : Closed CoarseAgree certCoarse) :
    ((∀ u, certCoarse u → PropU u) → ¬ certCoarse u₁) ∧
    ((∀ u, PropU u → certCoarse u) → certCoarse u₂) ∧
    ¬ ((∀ u, PropU u → certCoarse u) ∧ (∀ u, certCoarse u → PropU u)) ∧
    ((∃ wcert : U → Prop, Closed WideAgree wcert ∧ ∀ u, wcert u ↔ PropU u) → ¬ WideAgree u₁ u₂) :=
  let h3 := agree_refutes_closed_cert hCoarseSame hViable hFail certCoarse hClosedCoarse
  ⟨h3.1, h3.2.1, h3.2.2,
   fun hWide => (widening_refines_separates hRefines hCoarseSame hViable hFail hWide).2.2.1⟩

/-- Constructive `0`-axiom proof that `¬ (n + 1 ≤ n)`. -/
theorem nat_not_succ_le : ∀ (n : Nat), ¬ (n + 1 ≤ n)
  | 0, h => nomatch h
  | n + 1, h => nat_not_succ_le n (Nat.le_of_succ_le_succ h)

/-- Helper lemma (`0` axioms): if a natural-number reserve strictly loses at least `1` unit at
every step along a trace, then `reserve n + n ≤ reserve 0`. -/
theorem reserve_strict_drain_bound (r : Nat → Nat)
    (hDrop : ∀ t, r (t + 1) + 1 ≤ r t) :
    ∀ n, r n + n ≤ r 0
  | 0 => Nat.le_refl (r 0)
  | n + 1 =>
      have hStep : (r (n + 1) + 1) + n ≤ r n + n := Nat.add_le_add_right (hDrop n) n
      have hEq : r (n + 1) + (n + 1) = (r (n + 1) + 1) + n :=
        (Nat.add_assoc (r (n + 1)) n 1).symm.trans (Nat.add_right_comm (r (n + 1)) n 1)
      have h1 : r (n + 1) + (n + 1) ≤ r n + n :=
        Nat.le_trans (Nat.le_of_eq hEq) hStep
      Nat.le_trans h1 (reserve_strict_drain_bound r hDrop n)

/-- **Theorem 7a (`节 / 俭`, Temperance & Frugal Balance, `0` axioms):**
Under paired neutrality (`draw ≤ supply`), every burden sublevel `{x | D.storage x ≤ R}` lying
within `guard` yields an eternal `Modal.Gfp` viability certificate and holds on all traces. -/
theorem jian_gfp_viability {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat natOrderedScale X U Y) {Allowed : X → U → Prop}
    {guard : X → Prop} (R : Nat)
    (hNeutral : ∀ x u, Allowed x u → D.inRate u (D.out x u) ≤ D.outRate u (D.out x u))
    (hSound : ∀ x, D.sublevel R x → guard x)
    {x : X} (hx : D.sublevel R x) :
    Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x ∧
    (∀ x', (∃ us, Trace (D.toProcess Allowed) x us x') → guard x') :=
  neutral_pair_gfp_viability D R natOrderedScale_rightCancellative hNeutral hSound hx

/-- **Theorem 7b (`贪 / 竭`, Excess Extraction Exhaustion Wall, `0` axioms):**
For any natural reserve `reserve : Nat → Nat` obeying dissipative reserve accounting
`reserve (t + 1) + draw t ≤ reserve t + replenish t`, persistent excess extraction
(`∀ t, replenish t + 1 ≤ draw t`) forces `∀ n, reserve n + n ≤ reserve 0`, and therefore
is impossible along any unbounded discrete trajectory (`reserve 0 + 1 ≤ reserve 0`, contradiction). -/
theorem tan_infinite_excess_impossible (reserve draw replenish : Nat → Nat)
    (hBalance : ∀ t, reserve (t + 1) + draw t ≤ reserve t + replenish t)
    (hExcess : ∀ t, replenish t + 1 ≤ draw t) :
    False := by
  have hDrop : ∀ t, reserve (t + 1) + 1 ≤ reserve t := by
    intro t
    have h1 : reserve (t + 1) + (replenish t + 1) ≤ reserve (t + 1) + draw t :=
      Nat.add_le_add_left (hExcess t) (reserve (t + 1))
    have hEq : (reserve (t + 1) + 1) + replenish t = reserve (t + 1) + (replenish t + 1) :=
      (Nat.add_right_comm (reserve (t + 1)) 1 (replenish t)).trans
        (Nat.add_assoc (reserve (t + 1)) (replenish t) 1)
    have h2 : (reserve (t + 1) + 1) + replenish t ≤ reserve t + replenish t :=
      Nat.le_trans (Nat.le_of_eq hEq) (Nat.le_trans h1 (hBalance t))
    exact natOrderedScale_rightCancellative h2
  have hBound := reserve_strict_drain_bound reserve hDrop (reserve 0 + 1)
  have hAbsurd : reserve 0 + 1 ≤ reserve 0 :=
    Nat.le_trans (Nat.le_add_left (reserve 0 + 1) (reserve (reserve 0 + 1))) hBound
  exact nat_not_succ_le (reserve 0) hAbsurd

/-- **Theorem 8 (`仁 / 友` Dual-Aspect Mechanism + Firewall-2 Splitting Witness, `0` axioms):**
Pair two dissipative parties under cyclic mutual sustenance `MutualSustenance` (proved eternal
`Gfp`-viable by `cyclic_pair_dissipative_invariant`) with a normative scope parameter
`countsOther : Bool` (`true` = counts both boundaries `仁/友`; `false` = counts self only):
- Mutual sustenance yields eternal joint `Gfp` viability (`0` axioms);
- `RenYou d countsOther := MutualSustenance d ∧ countsOther = true` requires `MutualSustenance`,
  is genuinely `EvalSensitive`, and CANNOT be entailed by `MutualSustenance` alone. -/
theorem ren_you_dual_splitting_witness {X₁ U₁ Y₁ X₂ U₂ Y₂ : Type}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat) (x₁ : X₁) (x₂ : X₂)
    (hCyclic : ∀ a₁ a₂ u₁ u₂, Allowed (a₁, a₂) (u₁, u₂) →
      D₁.inRate u₁ (D₁.out a₁ u₁) + D₂.inRate u₂ (D₂.out a₂ u₂) ≤
      D₁.outRate u₁ (D₁.out a₁ u₁) + D₂.outRate u₂ (D₂.out a₂ u₂))
    (hInit : D₁.storage x₁ + D₂.storage x₂ ≤ R) :
    let MutualGfp : Nat → Prop := fun bound =>
      D₁.storage x₁ + D₂.storage x₂ ≤ bound →
      Gfp (guardBoxOp ((coupledPair D₁ D₂).allowedStepRel Allowed)
            (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ bound)) (x₁, x₂)
    let RenYou : Nat → Bool → Prop := fun bound countsOther =>
      MutualGfp bound ∧ countsOther = true
    (∀ bound, MutualGfp bound → ∀ x₁' x₂' us,
      D₁.storage x₁ + D₂.storage x₂ ≤ bound →
      Trace ((coupledPair D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
      D₁.storage x₁' + D₂.storage x₂' ≤ bound) ∧
    (∀ bound v, RenYou bound v → MutualGfp bound) ∧
    (¬ ∀ bound v, MutualGfp bound → RenYou bound v) ∧
    EvalSensitive RenYou := by
  have hInv := cyclic_pair_dissipative_invariant D₁ D₂ Allowed R hCyclic
  have hGfpR : Gfp (guardBoxOp ((coupledPair D₁ D₂).allowedStepRel Allowed)
        (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R)) (x₁, x₂) :=
    hInv.2.1 x₁ x₂ hInit
  have hMutualR : ∀ (_ : D₁.storage x₁ + D₂.storage x₂ ≤ R),
      Gfp (guardBoxOp ((coupledPair D₁ D₂).allowedStepRel Allowed)
        (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R)) (x₁, x₂) := fun _ => hGfpR
  have hSplit := dual_aspect_splitting
    (Mech := fun bound =>
      D₁.storage x₁ + D₂.storage x₂ ≤ bound →
      Gfp (guardBoxOp ((coupledPair D₁ D₂).allowedStepRel Allowed)
            (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ bound)) (x₁, x₂))
    (Eth := fun (_ : Nat) (b : Bool) => b = true)
    (d₀ := R) (v₁ := true) (v₀ := false)
    hMutualR rfl (fun h => Bool.noConfusion h)
  refine ⟨?_, hSplit.1, hSplit.2.1, hSplit.2.2.1⟩
  intro bound _ x₁' x₂' us hSub hTr
  exact (cyclic_pair_dissipative_invariant D₁ D₂ Allowed bound hCyclic).2.2 x₁ x₂ x₁' x₂' us hSub hTr

/-- **Theorem 9 (`吉 / 凶 / 悔 / 吝`, Yijing Fourfold Lattice, `0` axioms):**
Separates the four classical Yijing trajectory assessments constructively:
- `吉`: `OpenFuture` on an open bidirectional state space (`openBoolProcess`);
- `凶`: guard breach (`¬ safeGuard .collapsed`);
- `悔`: revocable handoff recovers `OpenFuture` whereas irreversible coupling loses it;
- `吝`: static `Viability.Kernel` holds while `OpenFuture` is permanently lost (`safe-trap`). -/
theorem ji_xiong_hui_lin_lattice :
    OpenFuture openBoolProcess boolTargets false ∧
    (¬ safeGuard .collapsed) ∧
    (OpenFuture revocableCoupledProcess (liftTargets Prod.fst boolTargets) (false, false) ∧
      ¬ OpenFuture irrevCoupledProcess coupledBoolTargets (false, false)) ∧
    (Viability.Kernel irreversibleBranchProcess safeGuard .hub ∧
      ¬ OpenFuture irreversibleBranchProcess branchTargets .hub) :=
  ⟨openBoolProcess_openFuture false,
   openFuture_strictly_stronger_than_safety.1,
   ⟨revocable_coupling_preserves_openFuture.1,
    openFuture_lost_under_irreversible_coupling.2.2.2⟩,
   ⟨openFuture_strictly_stronger_than_safety.2.1,
    openFuture_strictly_stronger_than_safety.2.2.2⟩⟩

/-- **Theorem 10 (`戒 / 定 / 慧`, Discipline → Stability → Insight Chain, `0` axioms):**
1. A `Closed` boundary guard (`戒`) lying within `guard` certifies eternal `Modal.Gfp` invariance (`定`)
   and preserves `guard` along every reachable finite trace;
2. Coarse blinding on `AgreeCoarse` admits no exact certificate, while interface refinement (`慧`)
   preserves every `戒`-closed predicate and recovers exact separation. -/
theorem jie_ding_hui_chain {U : Type u} {AgreeCoarse AgreeWide : U → U → Prop}
    {guard K PropU : U → Prop}
    (hWithin : ∀ u, K u → guard u) (hClosedK : Closed AgreeCoarse K)
    (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    {u₁ u₂ : U} (hCoarse : AgreeCoarse u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hWide : ∃ cert : U → Prop, Closed AgreeWide cert ∧ ∀ u, cert u ↔ PropU u) :
    (∀ u, K u → Gfp (guardBoxOp AgreeCoarse guard) u) ∧
    Closed AgreeWide K ∧
    (¬ ∃ cert : U → Prop, Closed AgreeCoarse cert ∧ ∀ u, cert u ↔ PropU u) ∧
    (¬ AgreeWide u₁ u₂) :=
  let hGfp : ∀ u, K u → Gfp (guardBoxOp AgreeCoarse guard) u :=
    gfp_greatest ((postFixed_guardBoxOp_iff AgreeCoarse guard K).mpr ⟨hWithin, hClosedK⟩)
  let hSep := widening_refines_separates hRefines hCoarse hYes hNo hWide
  ⟨hGfp, hSep.1 K hClosedK, hSep.2.1, hSep.2.2.1⟩

/-- **Theorem 11 (`防 / 备 / 救` vs `急 / 怠`, Early Prevention Clock Law, `0` axioms):**
A single causal policy successfully prevents depletion, lockout, and self-blinding across all
admissible disturbances iff total detect-plus-switch latency is strictly below the earliest wall. -/
theorem fang_bei_jiu_clock_law (C : CompetingClocks) :
    (∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) :=
  reflective_competing_clocks_iff C

/-- **Theorem 12 (`中 / 节 / 衡`, Weighted Cyclic Boundary Balance, `0` axioms):**
Rescaling coupled dissipative subsystems by weights `w₁, w₂` maintains joint `Gfp` viability
and preserves weighted storage bounds along all finite trajectories whenever pooled weighted
draw stays below pooled weighted supply. -/
theorem zhong_yong_boundary_balance {X₁ U₁ Y₁ X₂ U₂ Y₂ : Type}
    (w₁ w₂ : Nat)
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat)
    (hWeightedNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      w₁ * D₁.inRate u₁ (D₁.out x₁ u₁) + w₂ * D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      w₁ * D₁.outRate u₁ (D₁.out x₁ u₁) + w₂ * D₂.outRate u₂ (D₂.out x₂ u₂)) :
    Closed ((weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R) ∧
    (∀ x₁ x₂, w₁ * D₁.storage x₁ + w₂ * D₂.storage x₂ ≤ R →
      Gfp (guardBoxOp ((weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
            (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, w₁ * D₁.storage x₁ + w₂ * D₂.storage x₂ ≤ R →
      Trace ((weightedCoupledPair w₁ w₂ D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
      w₁ * D₁.storage x₁' + w₂ * D₂.storage x₂' ≤ R) :=
  have hClosed : Closed ((weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R) :=
    weighted_cyclic_pair_dissipative_invariant w₁ w₂ D₁ D₂ Allowed R hWeightedNeutral
  have hGfp : ∀ x₁ x₂, w₁ * D₁.storage x₁ + w₂ * D₂.storage x₂ ≤ R →
      Gfp (guardBoxOp ((weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
            (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R)) (x₁, x₂) :=
    fun x₁ x₂ hx => gfp_greatest ((postFixed_guardBoxOp_iff
      ((weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R)).mpr ⟨fun _ h => h, hClosed⟩)
      (x₁, x₂) hx
  ⟨hClosed, hGfp, fun x₁ x₂ x₁' x₂' us hx hTr =>
    (gfp_step_viability ((weightedCoupledPair w₁ w₂ D₁ D₂).toProcess Allowed)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R) (x₁, x₂)).mp
      (hGfp x₁ x₂ hx) (x₁', x₂') ⟨us, hTr⟩⟩

/-! ## Strict Zero-Axiom Audit (`#print axioms` for all 26 theorems) -/

#print axioms paramIndep_top
#print axioms paramIndep_bot
#print axioms paramIndep_neg
#print axioms paramIndep_conj
#print axioms paramIndep_disj
#print axioms paramIndep_imp
#print axioms paramIndep_forall
#print axioms paramIndep_exists
#print axioms paramIndep_box
#print axioms paramIndep_closed
#print axioms paramIndep_gfp
#print axioms usesNormative_false_paramIndep
#print axioms mech_dag_cannot_entail_normative
#print axioms normative_sensitive_requires_eth_ancestor
#print axioms syntactic_eth_not_sufficient_witness
#print axioms dual_aspect_splitting
#print axioms cheng_vs_wei_dichotomy
#print axioms qian_vs_ao_blindspot
#print axioms nat_not_succ_le
#print axioms reserve_strict_drain_bound
#print axioms jian_gfp_viability
#print axioms tan_infinite_excess_impossible
#print axioms ren_you_dual_splitting_witness
#print axioms ji_xiong_hui_lin_lattice
#print axioms jie_ding_hui_chain
#print axioms fang_bei_jiu_clock_law
#print axioms zhong_yong_boundary_balance

end WisdomFirewallBifurcation
