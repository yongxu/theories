import GenerativeCore

/-!
# Core Kernel I — Modal Box, Indistinguishability Bus, Parameter Firewall, and `Gfp` (`Becoming.Kernel.Modal`)

Core Kernel I, 28 November 2026. Pure `0`-axiom, `Init`-only relational modal nucleus
depending only on `GenerativeCore` (`0` axioms, `0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`, `0` warnings).

Unifies four recurring relational primitives across the `Becoming` spine under one modal operator:
1. **Unified Relational Modal Box (`Box`, `Closed`):**
   `Box R P x := ∀ y, R x y → P y`, and `Closed R P := ∀ x, P x → Box R P x`.
2. **Indistinguishability Bus & Contextual Summaries:**
   `factorizing_cert_iff_closed`, `agree_refutes_closed_cert`, `widening_preserves_closed`,
   `widening_refines_separates` (genuinely consuming `hRefines` to connect coarse preservation with
   strict pair separation), and `0`-axiom contextual summary factorization (`ContextEq`,
   `ContextDominates`, `ExactSummary`, `exactSummary_iff_fibers`, `exactSummary_iff_closed_fibers`).
3. **3-Line Universal Parameter Firewall (`Closed.not_entails`, `ParamIndep`):**
   Identifies parameter independence `ParamIndep law` with modal closure under same-dynamics pairs
   (`paramIndep_iff_closed`), deriving `ParamIndep.not_entails`, `ParamIndep.not_entails_dep`,
   `ParamIndep.cannot_entail`, `ParamIndep.cannot_entail_dep`, `ParamIndep.entails_iff_universal`,
   `ParamIndep.entails_iff_universal_at_dep`, `ParamIndep.admits_rival`, and help-irrelevance laws.
4. **Abstract `0`-Axiom Knaster–Tarski Greatest Fixed Point (`Gfp`):**
   `MonotoneOp`, `PostFixed`, `Gfp`, `gfp_greatest`, `gfp_postfixed`, `gfp_prefixed`, `gfp_fixed`,
   and the step-viability specialization `guardBoxOp` / `gfp_step_viability`, recovering process
   invariance kernels and certificates in two lines without external axioms.
   For any relation `Agree : U → U → Prop` (no symmetry or equivalence assumed), `SoundFor Agree S T`
   (`Closed Agree S ∧ ∀ u, S u → T u`) is equivalent to `PostFixed (guardBoxOp Agree T) S`
   (`soundFor_iff_postFixed`); `BestSound Agree T := Gfp (guardBoxOp Agree T)` is itself sound
   (`best_soundFor`) and pointwise contains every `SoundFor Agree S T` (`SoundFor.within_best`). Every
   `SoundFor Agree S T` refuses `u₁` whenever `Agree u₁ u₂` and `¬ T u₂` (`SoundFor.refuses_blurred`).
-/

namespace Becoming.Kernel.Modal

open Generative

universe u v w

/-! ## 1. Unified Relational Modal Box (`Box`) and Closure (`Closed`) -/

/-- Relational modal box: `P` holds at every `R`-successor of `x`. -/
def Box {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) : Prop :=
  ∀ y, R x y → P y

/-- `P` is closed under `R`: every `P`-state satisfies `Box R P`. -/
def Closed {S : Type u} (R : S → S → Prop) (P : S → Prop) : Prop :=
  ∀ x, P x → Box R P x

/-- `Box` is monotone in its predicate argument. -/
theorem box_mono {S : Type u} {R : S → S → Prop} {P Q : S → Prop}
    (hSub : ∀ x, P x → Q x) {x : S} (hBox : Box R P x) : Box R Q x :=
  fun y hxy => hSub y (hBox y hxy)

/-- `Box` is antitone in its transition relation: refining `R` preserves `Box`. -/
theorem box_antitone_rel {S : Type u} {R R' : S → S → Prop}
    (hRefines : ∀ x y, R' x y → R x y) {P : S → Prop} {x : S} (hBox : Box R P x) :
    Box R' P x :=
  fun y hxy => hBox y (hRefines x y hxy)

/-- `Closed R P` is equivalent to relation-respecting invariance `∀ x y, R x y → P x → P y`. -/
theorem closed_iff_respects {S : Type u} {R : S → S → Prop} {P : S → Prop} :
    Closed R P ↔ ∀ x y, R x y → P x → P y :=
  ⟨fun h x y hr hx => h x hx y hr, fun h x hx y hr => h x y hr hx⟩

/-- Refining a relation preserves every closed predicate. -/
theorem closed_antitone_rel {S : Type u} {R R' : S → S → Prop}
    (hRefines : ∀ x y, R' x y → R x y) {P : S → Prop} (hClosed : Closed R P) :
    Closed R' P :=
  fun x hx y hxy => hClosed x hx y (hRefines x y hxy)

/-- One-step unlabeled transition relation induced by a `Generative.Process`. -/
def procStepRel {S : Type u} {A : Type v} (P : Process S A) : S → S → Prop :=
  fun s t => ∃ a, P.step s a t

/-- Stepwise process invariance is exact modal closure under `procStepRel P`. -/
theorem closed_iff_process_invariant {S : Type u} {A : Type v}
    {P : Process S A} {I : S → Prop} :
    Closed (procStepRel P) I ↔ ∀ s a t, P.step s a t → I s → I t :=
  ⟨fun hClosed s a t hStep hs => hClosed s hs t ⟨a, hStep⟩,
   fun hInv s hs t ⟨a, hStep⟩ => hInv s a t hStep hs⟩

/-- **2-Line Unified Judging/Refuting/Firewall Mother Theorem (`respecting_reads_alike`, `0` axioms):**
Whenever one output `w` reads at most one answer up to `same` (`hOne`), an `R`-step `u₁ → u₂`
carries reading `a` from `j u₁` to `j u₂` (`hPass`), and `j u₂` reads `b`, then `same a b`.
Unifies summary judging (`merged_reads_alike`), indistinguishability refutation
(`agree_refutes_closed_cert`), and the universal modal firewall (`Closed.not_entails`). -/
theorem respecting_reads_alike {U : Type u} {W : Type v} {V : Type w}
    {R : U → U → Prop} {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {j : U → W} {u₁ u₂ : U} (hR : R u₁ u₂) {a b : V}
    (hPass : R u₁ u₂ → reads (j u₁) a → reads (j u₂) a)
    (ha : reads (j u₁) a) (hb : reads (j u₂) b) : same a b :=
  hOne (j u₂) a b (hPass hR ha) hb

/-- **Universal 1-Line Modal Firewall (`Closed.not_entails`):**
If `P` is closed under `R`, entails `Target`, and `R u u₀` reaches a counter-instance `¬ Target u₀`,
then `¬ P u` (via `respecting_reads_alike`). -/
theorem Closed.not_entails {U : Type u} {R : U → U → Prop} {P Target : U → Prop}
    (hClosed : Closed R P) (hEntails : ∀ u, P u → Target u)
    {u u₀ : U} (hRel : R u u₀) (hFails : ¬ Target u₀) : ¬ P u :=
  fun hu =>
    respecting_reads_alike (R := R)
      (reads := fun (c : Prop) (b : Bool) => Bool.casesOn b (¬ c) c)
      (same := fun (a b : Bool) => Bool.casesOn a True (Bool.casesOn b False True))
      (fun _ a => Bool.casesOn a
        (fun _ _ _ => trivial)
        (fun b => Bool.casesOn b (fun ha hb => hb ha) (fun _ _ => trivial)))
      (j := P) (a := true) (b := false) hRel
      (fun hR hPu => hClosed u hPu u₀ hR) hu (fun hPu₀ => hFails (hEntails u₀ hPu₀))

/-- Refutation form of `Closed.not_entails`: no satisfiable `R`-closed predicate reaching a
counter-instance of `Target` entails `Target`. -/
theorem Closed.cannot_entail {U : Type u} {R : U → U → Prop} {P Target : U → Prop}
    (hClosed : Closed R P) {u u₀ : U} (hHolds : P u) (hRel : R u u₀) (hFails : ¬ Target u₀) :
    ¬ (∀ x, P x → Target x) :=
  fun hEntails => hClosed.not_entails hEntails hRel hFails hHolds

/-! ## 2. Indistinguishability Bus and Contextual Summaries -/

/-- An `Agree`-closed certificate pointwise equivalent to `PropU` exists iff `PropU` is `Agree`-closed. -/
theorem factorizing_cert_iff_closed {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop} :
    (∃ cert : U → Prop, Closed Agree cert ∧ ∀ u, cert u ↔ PropU u) ↔
    Closed Agree PropU :=
  ⟨fun ⟨_, hClosed, hEq⟩ x hx y hAgree =>
     (hEq y).mp (hClosed x ((hEq x).mpr hx) y hAgree),
   fun hClosed => ⟨PropU, hClosed, fun _ => Iff.rfl⟩⟩

/-- **Common Indistinguishability Bus (`agree_refutes_closed_cert`):**
Whenever `u₁, u₂ : U` satisfy `Agree u₁ u₂` while `PropU u₁` and `¬ PropU u₂`, any `Agree`-closed
certificate `cert` (1) if sound, fails to certify `u₁`, (2) if complete, falsely certifies `u₂`,
and (3) cannot be both complete and sound. -/
theorem agree_refutes_closed_cert {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hClosed : Closed Agree cert) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  ⟨fun hSound => Closed.not_entails hClosed hSound hAgree hNo,
   fun hComp => hClosed u₁ (hComp u₁ hYes) u₂ hAgree,
   fun ⟨hComp, hSound⟩ => Closed.not_entails hClosed hSound hAgree hNo (hComp u₁ hYes)⟩

/-- Any refinement `AgreeWide ⊆ AgreeCoarse` preserves closure of every `AgreeCoarse`-closed predicate. -/
theorem widening_preserves_closed {U : Type u} {AgreeCoarse AgreeWide : U → U → Prop}
    {P : U → Prop} (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    (hClosed : Closed AgreeCoarse P) : Closed AgreeWide P :=
  closed_antitone_rel hRefines hClosed

/-- Closure of `PropU` under `AgreeWide` forbids `AgreeWide u₁ u₂` on any split `(u₁, u₂)`. -/
theorem widening_pair_breaks_agree {U : Type u} {AgreeWide : U → U → Prop}
    {PropU : U → Prop} {u₁ u₂ : U} (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hClosed : Closed AgreeWide PropU) : ¬ AgreeWide u₁ u₂ :=
  fun hAgree => hNo (hClosed u₁ hYes u₂ hAgree)

/-- **Strict Widening Separation (`widening_refines_separates`):**
When `AgreeWide` refines `AgreeCoarse` (`hRefines`), `AgreeCoarse` merges a witnessed split
`(u₁, u₂)` (`PropU u₁ ∧ ¬ PropU u₂`), and `AgreeWide` admits an exact closed certificate for `PropU`:
(1) every `AgreeCoarse`-closed certificate stays `AgreeWide`-closed (using `hRefines`),
(2) `AgreeCoarse` admits no exact closed certificate for `PropU`,
(3) `AgreeWide` separates `u₁` from `u₂` (`¬ AgreeWide u₁ u₂`), and
(4) `AgreeWide` strictly refines `AgreeCoarse` (`∃ x y, AgreeCoarse x y ∧ ¬ AgreeWide x y`). -/
theorem widening_refines_separates {U : Type u} {AgreeCoarse AgreeWide : U → U → Prop}
    {PropU : U → Prop}
    (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    {u₁ u₂ : U} (hCoarse : AgreeCoarse u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hWide : ∃ cert : U → Prop, Closed AgreeWide cert ∧ ∀ u, cert u ↔ PropU u) :
    (∀ cert : U → Prop, Closed AgreeCoarse cert → Closed AgreeWide cert) ∧
    (¬ ∃ cert : U → Prop, Closed AgreeCoarse cert ∧ ∀ u, cert u ↔ PropU u) ∧
    (¬ AgreeWide u₁ u₂) ∧
    (∃ x y, AgreeCoarse x y ∧ ¬ AgreeWide x y) :=
  have hWideClosed : Closed AgreeWide PropU := factorizing_cert_iff_closed.mp hWide
  have hSep : ¬ AgreeWide u₁ u₂ := widening_pair_breaks_agree hYes hNo hWideClosed
  ⟨fun _ hC => widening_preserves_closed hRefines hC,
   fun ⟨cert, hC, hEq⟩ =>
     (agree_refutes_closed_cert hCoarse hYes hNo cert hC).2.2
       ⟨fun u hu => (hEq u).mpr hu, fun u hu => (hEq u).mp hu⟩,
   hSep,
   ⟨u₁, u₂, hCoarse, hSep⟩⟩

/-! ### Exact reading through a summary: typed answers, on a part of the carrier

29 November 2026. The general form of the contextual-summary law
`exactSummary_iff_fibers` below, which is its case at Prop-valued answers on the whole carrier.
A judge `judge : Q → W` sees a state only through its summary `q : S → Q`. Its output `w` reads
an answer `a : V` where `reads w a`; `same` compares answers. The uses are `reads := Eq` or its
mirror `fun w a => a = w` (a decoder into a type), `reads := Iff` (a Prop-valued decoder) and
`reads := fun o a => o = some a` (a partial decoder).

* **One way, no section.** One output reads at most one answer up to `same` (`hOne`). So a judge
  right at two states with one summary forces their answers alike (`merged_reads_alike`); on a
  part `D` of the carrier this is `judge_alike_on`, and a merged pair of `D` with answers apart
  refutes every judge (`merged_refutes_judge`).
* **The converse needs a decoder; two constructions give one.** A chooser that answers, at each
  summary met on `D`, with the answer of some state of `D` having that summary is exact wherever
  the answers are alike on merged states (`realized_judge_exact`): a section of the summary, a
  partial section, and the first listed member of a listed part are such choosers. For
  Prop-valued answers no chooser is needed: the decoder "some state with this summary has the
  property" (`fiberDecode`) is exact exactly where the property passes along merged states
  (`fiberDecode_exact_iff`); at one context this is `reads_off_iff_fibers`. -/

universe x

/-- **A judge right at two merged states forces their answers alike (`merged_reads_alike`).**
Premise `hOne`: one output reads at most one answer up to `same`. Where the judge's output at
summary `k` reads `a`, its output at `k'` reads `b`, and `k = k'`, the answers `a` and `b` are
the same. No section, decision or domain is used. -/
theorem merged_reads_alike {Q : Type u} {W : Type v} {V : Type w}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {judge : Q → W} {k k' : Q} (hk : k = k') {a b : V}
    (ha : reads (judge k) a) (hb : reads (judge k') b) : same a b :=
  respecting_reads_alike (R := Eq) hOne hk
    (fun hEq hRead => Eq.subst (motive := fun z => reads (judge z) a) hEq hRead) ha hb

/-- **On a part `D` of the carrier, a judge of `f` through `q` forces `f` alike across the states
of `D` that `q` merges (`judge_alike_on`).** -/
theorem judge_alike_on {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {D : S → Prop} {q : S → Q} {f : S → V} {judge : Q → W}
    (hJudge : ∀ s, D s → reads (judge (q s)) (f s)) :
    ∀ s t, D s → D t → q s = q t → same (f s) (f t) :=
  fun s t hs ht hq => merged_reads_alike hOne hq (hJudge s hs) (hJudge t ht)

/-- **A merged pair with answers apart refutes every judge (`merged_refutes_judge`).** Two states
of `D` with one summary whose answers are not the same: no judge reading only the summary gives
`f` at every state of `D`. -/
theorem merged_refutes_judge {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → same a b)
    {D : S → Prop} {q : S → Q} {f : S → V} {s t : S}
    (hs : D s) (ht : D t) (hq : q s = q t) (hApart : ¬ same (f s) (f t)) :
    ¬ ∃ judge : Q → W, ∀ u, D u → reads (judge (q u)) (f u) :=
  fun ⟨_, hJudge⟩ => hApart (judge_alike_on hOne hJudge s t hs ht hq)

/-- **A chooser that answers with a member of the fibre is exact where the answers are alike on
merged states (`realized_judge_exact`).** Premise `hResp`: reading passes along `same`. Premise
`hPick`: at the summary of each state of `D`, `pick` reads the answer of some state of `D` with
that summary. Then, where `f` is alike across the states of `D` that `q` merges, `pick` reads `f`
at every state of `D`. (An exact judge meets `hPick` at the state itself, so `hPick` is the whole
of what the converse of `judge_alike_on` needs beyond its conclusion.) -/
theorem realized_judge_exact {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} {same : V → V → Prop}
    (hResp : ∀ w a b, reads w a → same a b → reads w b)
    {D : S → Prop} {q : S → Q} {f : S → V} {pick : Q → W}
    (hPick : ∀ s, D s → ∃ t, D t ∧ q t = q s ∧ reads (pick (q s)) (f t))
    (hAlike : ∀ s t, D s → D t → q s = q t → same (f s) (f t)) :
    ∀ s, D s → reads (pick (q s)) (f s) :=
  fun s hs =>
    match hPick s hs with
    | ⟨t, ht, hq, hRead⟩ => hResp (pick (q s)) (f t) (f s) hRead (hAlike t s ht hs hq)

/-- The canonical Prop-valued decoder of `P` through `q`: some state with summary `z` has `P`. -/
def fiberDecode {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) (z : Q) : Prop :=
  ∃ s, q s = z ∧ P s

/-- **The canonical decoder is exact exactly where the property passes along merged states
(`fiberDecode_exact_iff`).** No section is used; the right side is `Closed (fun s t => q s = q t) P`
in the form of `closed_iff_respects`. -/
theorem fiberDecode_exact_iff {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) :
    (∀ s, fiberDecode q P (q s) ↔ P s) ↔ ∀ s t, q s = q t → P s → P t :=
  ⟨fun hExact s t hq =>
     merged_reads_alike (reads := Iff) (same := fun a b => a → b)
       (fun _ _ _ h h' ha => h'.mp (h.mpr ha)) (judge := fiberDecode q P) hq (hExact s) (hExact t),
   fun hFib s => ⟨fun ⟨s', hq, hs'⟩ => hFib s' s hq hs', fun hs => ⟨s, rfl, hs⟩⟩⟩

/-- **A property is read off a summary exactly where it is alike on merged states
(`reads_off_iff_fibers`).** The one-context form of `exactSummary_iff_fibers`, with the decoder on
the right of the `↔` as its callers write it. -/
theorem reads_off_iff_fibers {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) :
    (∃ d : Q → Prop, ∀ s, P s ↔ d (q s)) ↔ ∀ s t, q s = q t → (P s ↔ P t) :=
  ⟨fun ⟨d, hd⟩ s t hq =>
     merged_reads_alike (reads := fun w a => a ↔ w) (same := Iff)
       (fun _ _ _ h h' => h.trans h'.symm) (judge := d) hq (hd s) (hd t),
   fun hFib =>
     ⟨fiberDecode q P,
      fun s => ((fiberDecode_exact_iff q P).mpr (fun s t hq => (hFib s t hq).mp) s).symm⟩⟩

/-- Contextual indistinguishability across a family of predicates `live : C → S → Prop`. -/
def ContextEq {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, live c s ↔ live c t

/-- Contextual dominance: every context keeping `s` live also keeps `t` live. -/
def ContextDominates {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) : Prop :=
  ∀ c, live c s → live c t

/-- Pointwise exact summary `q : S → Q` admitting a context-indexed decoder `decode : C → Q → Prop`. -/
def ExactSummary {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) : Prop :=
  ∃ decode : C → Q → Prop, ∀ c s, decode c (q s) ↔ live c s

/-- **Zero-Axiom Contextual Summary Factorization (`exactSummary_iff_fibers`):**
`q : S → Q` admits a pointwise-exact decoder across all contexts `c : C` iff `q`-fibers preserve
`ContextEq live` (`0` axioms, constructing `decode c z := ∃ s, q s = z ∧ live c s`). -/
theorem exactSummary_iff_fibers {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t :=
  ⟨fun ⟨decode, hDec⟩ s t hEq c =>
     merged_reads_alike (reads := Iff) (same := Iff) (fun _ _ _ h h' => h.symm.trans h')
       (judge := decode c) hEq (hDec c s) (hDec c t),
   fun hFib =>
     ⟨fun c => fiberDecode q (live c),
      fun c => (fiberDecode_exact_iff q (live c)).mpr fun s t hEq => (hFib s t hEq c).mp⟩⟩

/-- Contextual exactness is equivalent to modal closure of every context slice `live c` under `q`-fibers. -/
theorem exactSummary_iff_closed_fibers {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ c, Closed (fun s t => q s = q t) (live c) :=
  (exactSummary_iff_fibers live q).trans
    ⟨fun hFib c s hs t hEq => (hFib s t hEq c).mp hs,
     fun hClosed s t hEq c => ⟨fun hs => hClosed c s hs t hEq, fun ht => hClosed c t ht s hEq.symm⟩⟩

/-- Quotient image of a transition relation `R : S → S → Prop` along `q : S → Q`. -/
def quotRel {S : Type u} {Q : Type v} (q : S → Q) (R : S → S → Prop) (k k' : Q) : Prop :=
  ∃ s t, q s = k ∧ R s t ∧ q t = k'

/-- The quotient image `quotRel q R` is functional iff `R` sends `q`-merged states to
`q`-merged successors (`merged_reads_alike` in the forward direction). -/
theorem quotRel_functional_iff {S : Type u} {Q : Type v} (q : S → Q) (R : S → S → Prop) :
    (∀ k y z, quotRel q R k y → quotRel q R k z → y = z) ↔
      ∀ s s', q s = q s' → ∀ t t', R s t → R s' t' → q t = q t' :=
  ⟨fun hFunc s s' hq t t' hR hR' =>
     merged_reads_alike (reads := quotRel q R) (same := Eq) hFunc (judge := fun k => k) hq
       ⟨s, t, rfl, hR, rfl⟩ ⟨s', t', rfl, hR', rfl⟩,
   fun hAlike _ _ _ ⟨s, t, hs, hR, ht⟩ ⟨s', t', hs', hR', ht'⟩ =>
     ht.symm.trans ((hAlike s s' (hs.trans hs'.symm) t t' hR hR').trans ht')⟩

/-- **Section-Backed Quotient Existence (`realized_quotient_exists_iff`, `0` axioms):**
Given an explicit section `sectionMap : Q → S` (`∀ k, q (sectionMap k) = k`), a reduced transition
law `reduced : Q → A → Q` commuting with `q` exists iff `next` has consistent `q`-fibers. -/
theorem realized_quotient_exists_iff {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : ∀ k, q (sectionMap k) = k) :
    (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  ⟨fun ⟨reduced, hComm⟩ s t hq a =>
     merged_reads_alike (reads := fun w b => b = w)
       (fun _ _ _ h h' => h.trans h'.symm) (judge := fun k => reduced k a) hq
       (hComm s a) (hComm t a),
   fun hFib =>
     ⟨fun k a => q (next (sectionMap k) a),
      fun s a => hFib s (sectionMap (q s)) (hBack (q s)).symm a⟩⟩

/-! ## 3. Universal Modal Firewall (`Closed.not_entails` & `ParamIndep`) -/

/-- Parameter independence: `law : D → V → Prop` does not vary with the parameter `v : V`. -/
def ParamIndep {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  ∀ d v v', law d v → law d v'

/-- Parameter independence is exact modal closure under same-dynamics pairs `(d, v) ~ (d', v') ↔ d = d'`. -/
theorem paramIndep_iff_closed {D : Type u} {V : Type v} (law : D → V → Prop) :
    ParamIndep law ↔ Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2) :=
  ⟨fun hInd p hp q hEq => match p, q, hEq with
     | (d, v), (_, v'), rfl => hInd d v v' hp,
   fun hClosed d v v' hv => hClosed (d, v) hv (d, v') rfl⟩

/-- Any predicate over `D` alone is independent of every parameter type `V`. -/
theorem paramIndep_of_dynamics {D : Type u} {V : Type v} (law : D → Prop) :
    ParamIndep (fun d (_ : V) => law d) :=
  fun _ _ _ holds => holds

/-- A parameter-independent law holding at `(d, v)` admits every rival parameter `v₀` violating `Target`. -/
theorem ParamIndep.admits_rival {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop} {d : D} {v : V}
    (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    law d v₀ ∧ ¬ Target v₀ :=
  ⟨ind d v v₀ holds, fails⟩

/-- Universal parameter firewall (`ParamIndep.not_entails`), derived directly from `Closed.not_entails`. -/
theorem ParamIndep.not_entails {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop}
    (entails : ∀ d v, law d v → Target v)
    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :
    ¬ law d v :=
  ((paramIndep_iff_closed law).mp ind).not_entails
    (Target := fun p : D × V => Target p.2)
    (fun p hp => entails p.1 p.2 hp)
    (u := (d, v)) (u₀ := (d, v₀)) rfl fails

/-- Instance-dependent parameter firewall (`ParamIndep.not_entails_dep`), derived from `Closed.not_entails`. -/
theorem ParamIndep.not_entails_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : D → V → Prop}
    (entails : ∀ d v, law d v → Target d v)
    {d : D} {v₀ : V} (fails : ¬ Target d v₀) {v : V} :
    ¬ law d v :=
  ((paramIndep_iff_closed law).mp ind).not_entails
    (Target := fun p : D × V => Target p.1 p.2)
    (fun p hp => entails p.1 p.2 hp)
    (u := (d, v)) (u₀ := (d, v₀)) rfl fails

/-- Refutation form: no satisfiable `V`-independent law entails `Target` when a counter-parameter exists. -/
theorem ParamIndep.cannot_entail {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun entails => ind.not_entails entails fails holds

/-- Instance-dependent refutation form for `Target : D → V → Prop`. -/
theorem ParamIndep.cannot_entail_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : D → V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  fun entails => ind.not_entails_dep entails fails holds

/-- Sharp global holding-witness biconditional: a satisfiable `V`-independent law entails `Target`
iff `Target` holds for every `v'`. -/
theorem ParamIndep.entails_iff_universal {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop} {d : D} {v : V} (holds : law d v) :
    (∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v' :=
  ⟨fun entails v' => entails d v' (ind d v v' holds),
   fun univ _ v' _ => univ v'⟩

/-- Sharp fixed-instance biconditional for `Target : D → V → Prop`. -/
theorem ParamIndep.entails_iff_universal_at_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : D → V → Prop} {d : D} {v : V} (holds : law d v) :
    (∀ v', law d v' → Target d v') ↔ ∀ v', Target d v' :=
  ⟨fun entails v' => entails v' (ind d v v' holds),
   fun univ v' _ => univ v'⟩

/-- Help-irrelevance: beside a satisfiable `V`-independent helper `help d`, any premise entailing
`Target` together with `help d` already implies `Target` on its own. -/
theorem ParamIndep.implies_target {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : ParamIndep help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) {v : V} (given : premise v) :
    Target v :=
  entails v given (ind d v₀ v holds)

/-- No premise met by a counter-parameter of `Target` entails `Target` even with `V`-independent help. -/
theorem ParamIndep.not_strictly_weaker {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : ParamIndep help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) :
    ¬ ∃ v, premise v ∧ ¬ Target v :=
  fun ⟨_, given, fails⟩ => fails (ind.implies_target entails holds given)

/-- A premise implied by `Target` that entails `Target` beside `V`-independent help is equivalent to `Target`. -/
theorem ParamIndep.iff_of_weaker {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : ParamIndep help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) (weaker : ∀ v, Target v → premise v) (v : V) :
    premise v ↔ Target v :=
  ⟨ind.implies_target entails holds, weaker v⟩

/-! ## 4. Abstract `0`-Axiom Knaster–Tarski Greatest Fixed Point (`Gfp`) -/

/-- Monotone predicate transformer on `S → Prop`. -/
def MonotoneOp {S : Type u} (F : (S → Prop) → (S → Prop)) : Prop :=
  ∀ P Q, (∀ x, P x → Q x) → ∀ x, F P x → F Q x

/-- A post-fixed point (coinductive invariant) of `F`: `K ⊆ F K`. -/
def PostFixed {S : Type u} (F : (S → Prop) → (S → Prop)) (K : S → Prop) : Prop :=
  ∀ x, K x → F K x

/-- Impredicative `0`-axiom Knaster–Tarski greatest fixed point of `F`: union of all post-fixed points. -/
def Gfp {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  ∃ K, PostFixed F K ∧ K x

/-- Every post-fixed point of `F` lies inside `Gfp F` (coinduction principle). -/
theorem gfp_greatest {S : Type u} {F : (S → Prop) → (S → Prop)} {K : S → Prop}
    (hPost : PostFixed F K) : ∀ x, K x → Gfp F x :=
  fun _ hx => ⟨K, hPost, hx⟩

/-- For monotone `F`, `Gfp F` is itself a post-fixed point (`Gfp F ⊆ F (Gfp F)`). -/
theorem gfp_postfixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    PostFixed F (Gfp F) :=
  fun x ⟨K, hPost, hx⟩ => hMono K (Gfp F) (gfp_greatest hPost) x (hPost x hx)

/-- For monotone `F`, `Gfp F` is also a pre-fixed point (`F (Gfp F) ⊆ Gfp F`). -/
theorem gfp_prefixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, F (Gfp F) x → Gfp F x :=
  fun _ hfx =>
    ⟨F (Gfp F),
     fun y hy => hMono (Gfp F) (F (Gfp F)) (gfp_postfixed hMono) y hy,
     hfx⟩

/-- **Knaster–Tarski Fixed-Point Theorem (`gfp_fixed`, `0` axioms):**
For every monotone operator `F : (S → Prop) → (S → Prop)`, `Gfp F` is pointwise a fixed point of `F`. -/
theorem gfp_fixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, Gfp F x ↔ F (Gfp F) x :=
  fun x => ⟨gfp_postfixed hMono x, gfp_prefixed hMono x⟩

/-- `Gfp` is monotone in its operator `F`. -/
theorem gfp_mono {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hLe : ∀ P x, F P x → G P x) : ∀ x, Gfp F x → Gfp G x :=
  fun _ ⟨K, hPost, hx⟩ => ⟨K, fun y hy => hLe K y (hPost y hy), hx⟩

/-! ### Step-Viability Specialization (`guardBoxOp` & `gfp_step_viability`) -/

/-- Guarded modal step operator `K ↦ guard ∧ Box R K`. -/
def guardBoxOp {S : Type u} (R : S → S → Prop) (guard : S → Prop)
    (K : S → Prop) (x : S) : Prop :=
  guard x ∧ Box R K x

/-- `guardBoxOp R guard` is monotone for every relation `R` and guard `guard`. -/
theorem guardBoxOp_mono {S : Type u} (R : S → S → Prop) (guard : S → Prop) :
    MonotoneOp (guardBoxOp R guard) :=
  fun _ _ hSub _ ⟨hg, hBox⟩ => ⟨hg, box_mono hSub hBox⟩

/-- A post-fixed point of `guardBoxOp R guard` is exactly an `R`-closed predicate inside `guard`. -/
theorem postFixed_guardBoxOp_iff {S : Type u} (R : S → S → Prop) (guard K : S → Prop) :
    PostFixed (guardBoxOp R guard) K ↔ (∀ x, K x → guard x) ∧ Closed R K :=
  ⟨fun hPost => ⟨fun x hx => (hPost x hx).1, fun x hx => (hPost x hx).2⟩,
   fun ⟨hWithin, hClosed⟩ x hx => ⟨hWithin x hx, hClosed x hx⟩⟩

/-! ### Soundness through a relation (`SoundFor`, `BestSound`)

For any relation `Agree : U → U → Prop` (no symmetry, reflexivity, or transitivity assumed), a
predicate `S` that is `Agree`-closed and implies `T` (`SoundFor Agree S T`) is a post-fixed point
of `guardBoxOp Agree T`, and the pointwise largest such predicate is `BestSound Agree T := Gfp (guardBoxOp Agree T)`.
When `Agree` is an indistinguishability relation, `Closed Agree S` says `S` reads only what `Agree`
keeps. Row LG (30 November 2026), moved here from `Becoming.Soundness` as the kernel's reading of
the guarded box. -/

/-- `S` is sound for `T` under `Agree`: `S` is `Agree`-closed (`Closed Agree S`, i.e. preserved
forward along `Agree`) and passes only cases of `T` (`∀ u, S u → T u`). When `Agree` is symmetric,
this says `S` reads only what `Agree` keeps. -/
def SoundFor {U : Type u} (Agree : U → U → Prop) (S T : U → Prop) : Prop :=
  Closed Agree S ∧ ∀ u, S u → T u

/-- `SoundFor Agree S T` holds iff `S` is a post-fixed point of `guardBoxOp Agree T`
(`postFixed_guardBoxOp_iff`). -/
theorem soundFor_iff_postFixed {U : Type u} {Agree : U → U → Prop} {S T : U → Prop} :
    SoundFor Agree S T ↔ PostFixed (guardBoxOp Agree T) S :=
  ⟨fun ⟨closed, within⟩ => (postFixed_guardBoxOp_iff Agree T S).mpr ⟨within, closed⟩,
   fun post => match (postFixed_guardBoxOp_iff Agree T S).mp post with
     | ⟨within, closed⟩ => ⟨closed, within⟩⟩

/-- Greatest fixed point `Gfp (guardBoxOp Agree T)`: pointwise largest among predicates
satisfying `SoundFor Agree _ T` (`best_soundFor`, `SoundFor.within_best`). -/
def BestSound {U : Type u} (Agree : U → U → Prop) (T : U → Prop) : U → Prop :=
  Gfp (guardBoxOp Agree T)

/-- **Every predicate `S` with `SoundFor Agree S T` implies `BestSound Agree T` pointwise**
(`gfp_greatest`). -/
theorem SoundFor.within_best {U : Type u} {Agree : U → U → Prop} {S T : U → Prop}
    (sound : SoundFor Agree S T) : ∀ u, S u → BestSound Agree T u :=
  gfp_greatest (soundFor_iff_postFixed.mp sound)

/-- **`BestSound Agree T` is itself `SoundFor Agree _ T`** (`gfp_postfixed`), with no extra
hypotheses on `Agree` or `T`. -/
theorem best_soundFor {U : Type u} (Agree : U → U → Prop) (T : U → Prop) :
    SoundFor Agree (BestSound Agree T) T :=
  soundFor_iff_postFixed.mpr (gfp_postfixed (guardBoxOp_mono Agree T))

/-- **Every `SoundFor Agree S T` refuses `u₁` (`¬ S u₁`) whenever `Agree u₁ u₂` and `¬ T u₂`**,
without assuming symmetry of `Agree` or `¬ T u₁` (`Closed.not_entails`). -/
theorem SoundFor.refuses_blurred {U : Type u} {Agree : U → U → Prop} {S T : U → Prop}
    (sound : SoundFor Agree S T) {u₁ u₂ : U} (agree : Agree u₁ u₂) (no : ¬ T u₂) : ¬ S u₁ :=
  sound.1.not_entails sound.2 agree no

/-- Every `PostFixed` witness of `guardBoxOp (procStepRel P) guard` stays inside `K` along any `Trace`. -/
theorem postFixed_trace_preserved {S : Type u} {A : Type v}
    {P : Process S A} {guard K : S → Prop}
    (hPost : PostFixed (guardBoxOp (procStepRel P) guard) K) :
    ∀ {s t : S} {as : List A}, Trace P s as t → K s → K t
  | _, _, [], .nil _, hs => hs
  | _, _, _ :: _, .cons hStep rest, hs =>
    postFixed_trace_preserved hPost rest ((hPost _ hs).2 _ ⟨_, hStep⟩)

/-- **Step-Viability Specialization (`gfp_step_viability`, `0` axioms):**
Instantiating `Gfp` at `guardBoxOp (procStepRel P) guard` recovers the process invariance kernel
(`∀ t, (∃ as, Trace P s as t) → guard t`) in two lines. -/
theorem gfp_step_viability {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    Gfp (guardBoxOp (procStepRel P) guard) s ↔
      ∀ t, (∃ as, Trace P s as t) → guard t :=
  ⟨fun ⟨_, hPost, hs⟩ t ⟨_, hTr⟩ => (hPost t (postFixed_trace_preserved hPost hTr hs)).1,
   fun hReach =>
     ⟨fun u => ∀ t, (∃ as, Trace P u as t) → guard t,
      fun u hu => ⟨hu u ⟨[], .nil u⟩, fun _ ⟨a, hStep⟩ t ⟨as, hTr⟩ => hu t ⟨a :: as, .cons hStep hTr⟩⟩,
      hReach⟩⟩

/-- Certificate characterization of `gfp_step_viability`: `s` lies in `Gfp` iff some `P`-invariant
certificate inside `guard` contains `s`. -/
theorem gfp_step_viability_iff_cert {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    Gfp (guardBoxOp (procStepRel P) guard) s ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ (∀ x a y, P.step x a y → K x → K y) :=
  ⟨fun ⟨K, hPost, hs⟩ =>
     ⟨K, hs, (postFixed_guardBoxOp_iff (procStepRel P) guard K).mp hPost |>.1,
      closed_iff_process_invariant.mp ((postFixed_guardBoxOp_iff (procStepRel P) guard K).mp hPost).2⟩,
   fun ⟨K, hs, hWithin, hInv⟩ =>
     ⟨K, (postFixed_guardBoxOp_iff (procStepRel P) guard K).mpr
           ⟨hWithin, closed_iff_process_invariant.mpr hInv⟩, hs⟩⟩

/-! ## 5. Dual Fixed Points (`Diamond`, `PreFixed`, `Lfp`) & Relational Closure -/

/-- Modal closure `Closed R P` is definitionally identical (`rfl`) to `PostFixed (Box R) P`. -/
theorem closed_iff_postFixed {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    Closed R P ↔ PostFixed (Box R) P :=
  Iff.rfl

/-- `Closed.not_entails` alias kept for backward compatibility (`0` axioms). -/
theorem closed_not_entails_of_respecting {U : Type u} {R : U → U → Prop} {P Target : U → Prop}
    (hClosed : Closed R P) (hEntails : ∀ u, P u → Target u)
    {u u₀ : U} (hRel : R u u₀) (hFails : ¬ Target u₀) : ¬ P u :=
  hClosed.not_entails hEntails hRel hFails

/-- Relational modal diamond (dual of `Box`): some `R`-successor of `x` satisfies `P`. -/
def Diamond {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) : Prop :=
  ∃ y, R x y ∧ P y

/-- `Diamond` is monotone in its predicate argument. -/
theorem diamond_mono {S : Type u} {R : S → S → Prop} {P Q : S → Prop}
    (hSub : ∀ x, P x → Q x) {x : S} (hDia : Diamond R P x) : Diamond R Q x :=
  match hDia with
  | ⟨y, hxy, hy⟩ => ⟨y, hxy, hSub y hy⟩

/-- `Diamond` is monotone in its transition relation. -/
theorem diamond_mono_rel {S : Type u} {R R' : S → S → Prop}
    (hSub : ∀ x y, R x y → R' x y) {P : S → Prop} {x : S} (hDia : Diamond R P x) :
    Diamond R' P x :=
  match hDia with
  | ⟨y, hxy, hy⟩ => ⟨y, hSub x y hxy, hy⟩

/-- Constructive one-step box/diamond duality (`0` axioms, no excluded middle). -/
theorem box_not_diamond_not {S : Type u} {R : S → S → Prop} {P : S → Prop} {x : S}
    (hBox : Box R P x) : ¬ Diamond R (fun y => ¬ P y) x :=
  fun ⟨y, hxy, hNotP⟩ => hNotP (hBox y hxy)

/-- A pre-fixed point (inductive invariant) of `F`: `F K ⊆ K`. -/
def PreFixed {S : Type u} (F : (S → Prop) → (S → Prop)) (K : S → Prop) : Prop :=
  ∀ x, F K x → K x

/-- Impredicative `0`-axiom Knaster–Tarski least fixed point of `F`: intersection of all
pre-fixed points. -/
def Lfp {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  ∀ K, PreFixed F K → K x

/-- `Lfp F` is contained in every pre-fixed point of `F` (induction principle). -/
theorem lfp_least {S : Type u} {F : (S → Prop) → (S → Prop)} {K : S → Prop}
    (hPre : PreFixed F K) : ∀ x, Lfp F x → K x :=
  fun _ hx => hx K hPre

/-- For monotone `F`, `Lfp F` is itself a pre-fixed point (`F (Lfp F) ⊆ Lfp F`). -/
theorem lfp_prefixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    PreFixed F (Lfp F) :=
  fun x hfx K hPre => hPre x (hMono (Lfp F) K (lfp_least hPre) x hfx)

/-- For monotone `F`, `Lfp F` is also a post-fixed point (`Lfp F ⊆ F (Lfp F)`). -/
theorem lfp_postfixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, Lfp F x → F (Lfp F) x :=
  lfp_least (fun x hfx => hMono (F (Lfp F)) (Lfp F) (lfp_prefixed hMono) x hfx)

/-- **Knaster–Tarski Least Fixed-Point Theorem (`lfp_fixed`, `0` axioms):**
For every monotone operator `F : (S → Prop) → (S → Prop)`, `Lfp F` is pointwise a fixed point of `F`. -/
theorem lfp_fixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, Lfp F x ↔ F (Lfp F) x :=
  fun x => ⟨lfp_postfixed hMono x, lfp_prefixed hMono x⟩

/-- `Lfp` is monotone in its operator `F`. -/
theorem lfp_mono {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hLe : ∀ P x, F P x → G P x) : ∀ x, Lfp F x → Lfp G x :=
  fun _ hx K hPreG => hx K (fun y hfy => hPreG y (hLe K y hfy))

/-- **3-Line Constructive Modal Fixed-Point Duality (`lfp_box_not_gfp_diamond`, `0` axioms):**
Any state in the well-founded termination kernel `Lfp (Box R)` cannot lie in the eternal
continuation kernel `Gfp (Diamond R)` (zero excluded middle). -/
theorem lfp_box_not_gfp_diamond {S : Type u} {R : S → S → Prop} {x : S}
    (hLfp : Lfp (Box R) x) : ¬ Gfp (Diamond R) x :=
  hLfp (fun u => ¬ Gfp (Diamond R) u) fun u hBox hGfp =>
    match gfp_postfixed (F := Diamond R) (fun _ _ hSub _ => diamond_mono hSub) u hGfp with
    | ⟨v, huv, hGfpV⟩ => hBox v huv hGfpV

/-- **Guarded Modal Fixed-Point Duality (`lfp_force_not_gfp_avoid`, `0` axioms):**
Any state inevitably forced into `Q` (`Lfp (fun K u => Q u ∨ Box R K u)`, i.e. `AF Q`) cannot
eternally avoid `Q` along an `R`-path (`Gfp (fun K u => ¬ Q u ∧ Diamond R K u)`, i.e. `EG ¬Q`). -/
theorem lfp_force_not_gfp_avoid {S : Type u} {R : S → S → Prop} {Q : S → Prop} {x : S}
    (hForce : Lfp (fun K u => Q u ∨ Box R K u) x) :
    ¬ Gfp (fun K u => ¬ Q u ∧ Diamond R K u) x :=
  hForce (fun u => ¬ Gfp (fun K y => ¬ Q y ∧ Diamond R K y) u) fun u hStep hGfp =>
    match gfp_postfixed (F := fun K y => ¬ Q y ∧ Diamond R K y)
        (fun _ _ hSub _ h => ⟨h.1, diamond_mono hSub h.2⟩) u hGfp with
    | ⟨hNotQ, ⟨v, huv, hGfpV⟩⟩ =>
      match hStep with
      | .inl hQ => hNotQ hQ
      | .inr hBox => hBox v huv hGfpV

/-- Relational closure of `Q`: `y` lies in every `Q`-closed predicate holding `x`. -/
def relClosure {S : Type u} (Q : S → S → Prop) (x y : S) : Prop :=
  ∀ P : S → Prop, Closed Q P → P x → P y

/-- Sequential composition of two relations `R₁` and `R₂` (`R₁ ; R₂`). -/
def seqRel {S : Type u} (R₁ R₂ : S → S → Prop) (x z : S) : Prop :=
  ∃ y, R₁ x y ∧ R₂ y z

theorem relClosure_refl {S : Type u} (Q : S → S → Prop) (x : S) : relClosure Q x x :=
  fun _ _ hx => hx

theorem relClosure_step {S : Type u} {Q : S → S → Prop} {x y : S} (h : Q x y) :
    relClosure Q x y :=
  fun _ hClosed hx => hClosed x hx y h

theorem relClosure_trans {S : Type u} {Q : S → S → Prop} {x y z : S}
    (h₁ : relClosure Q x y) (h₂ : relClosure Q y z) : relClosure Q x z :=
  fun P hClosed hx => h₂ P hClosed (h₁ P hClosed hx)

theorem not_not_relClosure_of_le {S : Type u} {Q : S → S → Prop} {g : Nat → S} {N : Nat}
    (hStill : ∀ t, N ≤ t → ¬¬ Q (g t) (g (t + 1))) :
    ∀ {t : Nat}, N ≤ t → ¬¬ relClosure Q (g N) (g t)
  | _, .refl => fun hNo => hNo (relClosure_refl Q (g N))
  | _, .step hLe => fun hNo =>
    not_not_relClosure_of_le hStill hLe fun hClos =>
      hStill _ hLe fun hStep =>
        hNo (relClosure_trans hClos (relClosure_step hStep))

/-- **Undecidable Global Non-Recurrence from `Lfp (Box R)` (`lfp_box_nonrecurrent`, `0` axioms):**
If `g T` lies in the well-founded termination kernel `Lfp (Box R)`, then `g` cannot have, from
every `N ≥ T`, an unrefuted later step `g (t + 1)` (`N ≤ t`) staying `R`-reachable from `g N`. -/
theorem lfp_box_nonrecurrent {S : Type u} {R : S → S → Prop} {g : Nat → S} {T : Nat}
    (hLfp : Lfp (Box R) (g T)) :
    ¬ ∀ N, T ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1)) :=
  fun hRec =>
    (hLfp (fun x => ∀ T', g T' = x →
        (∀ N, T' ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1))) → False)
      fun _ hBox T' hx hRec' =>
        hRec' T' (Nat.le_refl T') fun ⟨t, hLe, hR⟩ =>
          hBox (g (t + 1)) (Eq.subst (motive := fun z => R z (g (t + 1))) hx hR)
            (t + 1) rfl fun N hN =>
              hRec' N (Nat.le_trans hLe (Nat.le_of_succ_le hN)))
      T rfl hRec

/-- **Undecidable Non-Recurrence Along `Q`-Steps with `F`-Events (`lfp_box_closure_nonrecurrent`, `0` axioms):**
Whenever `g` stays in `Q` up to double negation from `T` on, and `g T` lies in
`Lfp (Box (seqRel (relClosure Q) F))`, `F`-steps along `g` cannot recur up to double negation from `T` on. -/
theorem lfp_box_closure_nonrecurrent {S : Type u} {Q F : S → S → Prop} {g : Nat → S} {T : Nat}
    (hStill : ∀ t, T ≤ t → ¬¬ Q (g t) (g (t + 1)))
    (hLfp : Lfp (Box (seqRel (relClosure Q) F)) (g T)) :
    ¬ ∀ N, T ≤ N → ¬¬ ∃ t, N ≤ t ∧ F (g t) (g (t + 1)) :=
  fun hRec =>
    lfp_box_nonrecurrent hLfp fun N hTN hNo =>
      hRec N hTN fun ⟨t, hNt, hFall⟩ =>
        not_not_relClosure_of_le (fun u hu => hStill u (Nat.le_trans hTN hu)) hNt fun hClos =>
          hNo ⟨t, hNt, g t, hClos, hFall⟩

/-! ## 6. Quotient Fiber Splitting (`FiberSplit`, `0` axioms) -/

/-- A predicate `P` splits a fiber of `proj` when two states with identical projection differ on `P`. -/
def FiberSplit {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop) : Prop :=
  ∃ x y, proj x = proj y ∧ P x ∧ ¬ P y

/-- **Constructive fiber-split refutation (`not_closed_of_fiberSplit`, `0` axioms):**
Any `FiberSplit` along `proj` refutes modal closure under `fun x y => proj x = proj y`. -/
theorem not_closed_of_fiberSplit {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hSplit : FiberSplit proj P) :
    ¬ Closed (fun x y => proj x = proj y) P :=
  fun hClosed => match hSplit with
    | ⟨x, y, hEq, hx, hy⟩ => hy (hClosed x hx y hEq)

/-- Modal closure under `proj`-fibers forbids any `FiberSplit` along `proj`. -/
theorem closed_not_fiberSplit {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hClosed : Closed (fun x y => proj x = proj y) P) :
    ¬ FiberSplit proj P :=
  fun hSplit => not_closed_of_fiberSplit hSplit hClosed

/-- Under decidable `P`, modal closure under `proj`-fibers holds iff `P` admits no `FiberSplit` (`0` axioms). -/
theorem closed_iff_not_fiberSplit {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop) [decP : ∀ s, Decidable (P s)] :
    Closed (fun x y => proj x = proj y) P ↔ ¬ FiberSplit proj P :=
  ⟨closed_not_fiberSplit,
   fun hNo x hx y hEq => match decP y with
     | isTrue hy => hy
     | isFalse hny => False.elim (hNo ⟨x, y, hEq, hx, hny⟩)⟩

/-- Double-negation equivalence for decidable `P` on arbitrary carriers (`0` axioms). -/
theorem not_closed_iff_not_not_fiberSplit {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop) [∀ s, Decidable (P s)] :
    ¬ Closed (fun x y => proj x = proj y) P ↔ ¬¬ FiberSplit proj P :=
  not_congr (closed_iff_not_fiberSplit proj P)

/-- Constructive search for a fiber-split partner of `x` across a list `ys`. -/
def findFiberWitnessFor {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop)
    (decP : ∀ s, Decidable (P s)) (decEq : ∀ x y : S₁, Decidable (proj x = proj y))
    (x : S₁) :
    ∀ ys : List S₁,
      Sum { y : S₁ // proj x = proj y ∧ ¬ P y }
          (PLift (∀ y, y ∈ ys → proj x = proj y → P y))
  | [] => .inr ⟨fun _ hy => nomatch hy⟩
  | y :: ys =>
    match decEq x y with
    | isTrue hEq =>
      match decP y with
      | isFalse hny => .inl ⟨y, hEq, hny⟩
      | isTrue hy =>
        match findFiberWitnessFor proj P decP decEq x ys with
        | .inl w => .inl w
        | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzx => by
            cases hz with
            | head => exact hy
            | tail _ hmem => exact hRest z hmem hzx⟩
    | isFalse hne =>
      match findFiberWitnessFor proj P decP decEq x ys with
      | .inl w => .inl w
      | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzx => by
          cases hz with
          | head => exact absurd hzx hne
          | tail _ hmem => exact hRest z hmem hzx⟩

/-- Constructive search for a `FiberSplit` pair across listed states `xs` and `ys`. -/
def findFiberWitness {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop)
    (decP : ∀ s, Decidable (P s)) (decEq : ∀ x y : S₁, Decidable (proj x = proj y))
    (ys : List S₁) :
    ∀ xs : List S₁,
      Sum { p : S₁ × S₁ // proj p.1 = proj p.2 ∧ P p.1 ∧ ¬ P p.2 }
          (PLift (∀ x, x ∈ xs → P x → ∀ y, y ∈ ys → proj x = proj y → P y))
  | [] => .inr ⟨fun _ hx => nomatch hx⟩
  | x :: xs =>
    match decP x with
    | isFalse hnx =>
      match findFiberWitness proj P decP decEq ys xs with
      | .inl w => .inl w
      | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzx => by
          cases hz with
          | head => exact absurd hzx hnx
          | tail _ hmem => exact hRest z hmem hzx⟩
    | isTrue hx =>
      match findFiberWitnessFor proj P decP decEq x ys with
      | .inl ⟨y, hEq, hny⟩ => .inl ⟨(x, y), hEq, hx, hny⟩
      | .inr ⟨hForX⟩ =>
        match findFiberWitness proj P decP decEq ys xs with
        | .inl w => .inl w
        | .inr ⟨hRest⟩ => .inr ⟨fun z hz hzz => by
            cases hz with
            | head => exact fun y hy hEq => hForX y hy hEq
            | tail _ hmem => exact hRest z hmem hzz⟩

/-- **Exact constructive characterization (`fiberSplit_iff_not_closed`, `0` axioms):**
On a listed finite carrier `all` with decidable `P` and decidable projection equality, `FiberSplit proj P`
holds iff `P` is not closed under `proj`-fibers. -/
theorem fiberSplit_iff_not_closed {S₁ : Type u} {S₂ : Type v}
    (proj : S₁ → S₂) (P : S₁ → Prop)
    [decP : ∀ s, Decidable (P s)] [decEq : DecidableEq S₂]
    {all : List S₁} (hAll : ∀ s, s ∈ all) :
    FiberSplit proj P ↔ ¬ Closed (fun x y => proj x = proj y) P :=
  ⟨not_closed_of_fiberSplit,
   fun hNotClosed =>
     match findFiberWitness proj P decP (fun x y => decEq (proj x) (proj y)) all all with
     | .inl ⟨⟨x, y⟩, hEq, hx, hny⟩ => ⟨x, y, hEq, hx, hny⟩
     | .inr ⟨hOk⟩ =>
       False.elim (hNotClosed fun x hx y hEq => hOk x (hAll x) hx y (hAll y) hEq)⟩

/-- **Monotonicity along window coarsening (`fiberSplit_map_coarsen`, `0` axioms):**
Any `FiberSplit` along `q₁` persists to every coarser projection `q₂` factoring `q₁`. -/
theorem fiberSplit_map_coarsen {S₁ : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {q₁ : S₁ → Q₁} {q₂ : S₁ → Q₂} {P : S₁ → Prop}
    (hFactor : ∀ s t, q₁ s = q₁ t → q₂ s = q₂ t) (hSplit : FiberSplit q₁ P) :
    FiberSplit q₂ P :=
  match hSplit with
  | ⟨x, y, hEq, hx, hy⟩ => ⟨x, y, hFactor x y hEq, hx, hy⟩

/-- Any `FiberSplit` of `P` along `proj` refutes every exact decoder `d : S₂ → Prop` (`reads_off_iff_fibers`). -/
theorem fiberSplit_refutes_reads_off {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hSplit : FiberSplit proj P) :
    ¬ ∃ d : S₂ → Prop, ∀ s, P s ↔ d (proj s) :=
  match hSplit with
  | ⟨x, y, hEq, hx, hy⟩ => fun hRead =>
    hy (((reads_off_iff_fibers proj P).mp hRead x y hEq).mp hx)

/-- Any `FiberSplit` of `P` along `proj` refutes every `proj`-fiber-closed certificate (`agree_refutes_closed_cert`). -/
theorem fiberSplit_refutes_closed_cert {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hSplit : FiberSplit proj P)
    (cert : S₁ → Prop) (hClosed : Closed (fun x y => proj x = proj y) cert) :
    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) :=
  match hSplit with
  | ⟨_, _, hEq, hx, hy⟩ =>
    (@agree_refutes_closed_cert S₁ (fun x y => proj x = proj y) P _ _ hEq hx hy cert hClosed).2.2

end Becoming.Kernel.Modal
