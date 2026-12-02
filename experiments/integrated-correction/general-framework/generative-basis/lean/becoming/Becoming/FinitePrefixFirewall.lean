import Becoming.Kernel.Modal

/-!
# FinitePrefixFirewall: unified `0`-axiom Firewall-1 law for finite prefixes and bounded data

Rule-9 compression layer sitting below `Becoming.Learning`, `Becoming.Parting`,
`Becoming.PremiseRecognition`, and `Becoming.LabelledRoles` (`0` axioms, `Init`-only).

Routes finite-prefix / bounded-data impossibility and non-certification theorems through
`Becoming.Kernel.Modal` (`agree_refutes_closed_cert`, `Closed`, `merged_reads_alike`):

1. **`agree_refutes_exact_classifier`:**
   Any classifier/monitor closed under an indistinguishability relation `Agree` cannot be both
   sound and complete for any tail or unselected property `TailProp` whenever two continuations
   share `Agree` and split `TailProp`.
2. **`prefix_factored_closed` & `sound_prefix_monitor_passes_bad`:**
   Any sound finite-prefix Boolean refuter (`∀ tr, TailProp tr → refutes (prefixOf T tr) = false`)
   is `Kernel.Modal.Closed` under `T`-prefix equality, so it must return `false` (undecided) on
   any continuation sharing its prefix up to `T` with a `TailProp` continuation
   (`PremiseRecognition.no_green_light_from_agreement`).
3. **`prefix_split_not_both_right`:**
   No partial/functional extrapolation reading only a shared summary/prefix can be right on two
   continuations that share the summary and differ at the target value (`Parting.not_right_on_both`).
4. **`through_closed` & `unselected_beyond_agree`:**
   A selection respecting an indistinguishability relation `Agree` (`∀ x y, Agree x y → (select x ↔ select y)`)
   is `Kernel.Modal.Closed` under `Agree` and its converse, so any free witness agreeing on the
   observed part inherits selection (`Learning.Training.unselected_beyond_data`).
-/

namespace Becoming

namespace FinitePrefixFirewall

universe u v w x

/-! ## 1. General Indistinguishability & Finite-Prefix Certification Impossibility -/

/-- **General Indistinguishability Classifier Impossibility (`agree_refutes_exact_classifier`):**
Direct specialization of `Kernel.Modal.agree_refutes_closed_cert`: whenever `Agree u₁ u₂` merges
`u₁` and `u₂` while `TailProp u₁` and `¬ TailProp u₂`, any `Agree`-closed classifier `cert`:
(1) if sound for `TailProp`, rejects `u₁`,
(2) if complete for `TailProp`, accepts `u₂`, and
(3) cannot be both complete and sound. -/
theorem agree_refutes_exact_classifier {U : Type u} {Agree : U → U → Prop} {TailProp : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : TailProp u₁) (hNo : ¬ TailProp u₂)
    (cert : U → Prop) (hClosed : Kernel.Modal.Closed Agree cert) :
    ((∀ u, cert u → TailProp u) → ¬ cert u₁) ∧
    ((∀ u, TailProp u → cert u) → cert u₂) ∧
    ¬ ((∀ u, TailProp u → cert u) ∧ (∀ u, cert u → TailProp u)) :=
  Kernel.Modal.agree_refutes_closed_cert hAgree hYes hNo cert hClosed

/-- Any classifier `clf : Q → Prop` reading only `prefixOf T` is `Kernel.Modal.Closed` under
`T`-prefix equality. -/
theorem prefix_factored_closed {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (clf : Q → Prop) :
    Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) (fun t => clf (prefixOf T t)) :=
  fun _ h _ heq => Eq.subst (motive := clf) heq h

/-- **No-Green-Light Sound Monitor Theorem (`sound_prefix_monitor_passes_bad`):**
Every sound finite-prefix Boolean refuter `refutes : Q → Bool` (`TailProp tr → refutes (prefixOf T tr) = false`)
must pass `tBad` (`refutes (prefixOf T tBad) = false`) whenever `tGood` and `tBad` share
`prefixOf T` and `TailProp tGood` (via `prefix_factored_closed` / `Kernel.Modal.Closed`). -/
theorem sound_prefix_monitor_passes_bad {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {TailProp : Tr → Prop}
    {tGood tBad : Tr} (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hYes : TailProp tGood)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) :
    refutes (prefixOf T tBad) = false :=
  prefix_factored_closed prefixOf T (fun q => refutes q = false) tGood (hSound tGood hYes) tBad hAgree

/-! ## 2. Prefix Extrapolation Split & Selection Transfer -/

/-- **Shared Prefix Cannot Extrapolate Both Split Continuations (`prefix_split_not_both_right`):**
Routes extrapolation disagreement across a shared prefix/summary `q` through
`Kernel.Modal.merged_reads_alike`. -/
theorem prefix_split_not_both_right {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} (hOne : ∀ w a b, reads w a → reads w b → a = b)
    (pred : Q → W) {q : S → Q} {val : S → V} {s₁ s₂ : S}
    (hAgree : q s₁ = q s₂) (hDiff : val s₁ ≠ val s₂) :
    ¬ (reads (pred (q s₁)) (val s₁) ∧ reads (pred (q s₂)) (val s₂)) :=
  fun ⟨h₁, h₂⟩ =>
    hDiff (Kernel.Modal.merged_reads_alike (reads := reads) (same := Eq) hOne hAgree h₁ h₂)

/-- A bidirectional selection `∀ x y, Agree x y → (select x ↔ select y)` is `Kernel.Modal.Closed`
both forward under `Agree` and backward under `fun a b => Agree b a`. -/
theorem through_closed {U : Type u} {Agree : U → U → Prop} {select : U → Prop}
    (through : ∀ x y, Agree x y → (select x ↔ select y)) :
    Kernel.Modal.Closed Agree select ∧ Kernel.Modal.Closed (fun a b => Agree b a) select :=
  ⟨fun x hx y hxy => (through x y hxy).mp hx,
   fun x hx y hyx => (through y x hyx).mpr hx⟩

/-- **Unselected Tail / Beyond-Data Transfer (`unselected_beyond_agree`):**
Routes selection preservation across an agreeing witness through `Kernel.Modal.Closed`. -/
theorem unselected_beyond_agree {U : Type u} {Agree : U → U → Prop}
    {C select Tail : U → Prop} {g : U}
    (through : ∀ x y, Agree x y → (select x ↔ select y))
    (hWitness : ∃ h, C h ∧ Agree h g ∧ Tail h) (chosen : select g) :
    ∃ h, C h ∧ select h ∧ Agree h g ∧ Tail h :=
  match hWitness with
  | ⟨h, hC, hAgree, hTail⟩ =>
    ⟨h, hC, (through_closed through).2 g chosen h hAgree, hAgree, hTail⟩

end FinitePrefixFirewall

end Becoming
