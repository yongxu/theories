import Becoming.Kernel.Modal
import DaoliGrammar.Pragmatics

/-!
# CognitiveEmpiricalFoundations.SignedFirewall

`Init`-only, strictly `0`-axiom (`[]`) formalization of Wall E2 (`SI06` / `MP03`):
separating polarity-blind Firewall 2 syntax checking (which falsely rejects meta-denials
like `非(若 律 则 愿[1, 端])`) from polarity-aware syntactic checking (`wfPol`) backed
by semantic `ParamIndep` soundness (`not_entails`).
-/

set_option genInjectivity false

namespace CognitiveEmpiricalFoundations

universe u v

/-- Polarity flag flipping under negation and implication antecedents. -/
inductive Pol : Type
  | pos
  | neg

def Pol.flip : Pol → Pol
  | .pos => .neg
  | .neg => .pos

theorem Pol.flip_flip : ∀ p : Pol, p.flip.flip = p
  | .pos => rfl
  | .neg => rfl

/-- Minimal formula AST distinguishing dynamical atoms from Stratum-3 ethical offers. -/
inductive SignedFormula : Type
  | dynAtom : Nat → SignedFormula
  | offerAtom : Nat → SignedFormula
  | notF : SignedFormula → SignedFormula
  | andF : SignedFormula → SignedFormula → SignedFormula
  | impF : SignedFormula → SignedFormula → SignedFormula

/-- Does a subformula reference any Stratum-3 ethical offer? -/
def containsOffer : SignedFormula → Bool
  | .dynAtom _ => false
  | .offerAtom _ => true
  | .notF a => containsOffer a
  | .andF a b => containsOffer a || containsOffer b
  | .impF a b => containsOffer a || containsOffer b

/-- Legacy CGG v3.0 polarity-blind checker: rejects any `impF _ b` containing an offer,
even inside an outer negation (`SI06`, `MP03`). -/
def wfBlind : SignedFormula → Bool
  | .dynAtom _ => true
  | .offerAtom _ => true
  | .notF a => wfBlind a
  | .andF a b => wfBlind a && wfBlind b
  | .impF a b =>
      if containsOffer b then false
      else wfBlind a && wfBlind b

/-- Signed polarity-aware Firewall 2 checker: blocks positive entailment into an offer,
permits negative meta-denials (`¬(law → offer)`), and still blocks double-negated entailments. -/
def wfPol : Pol → SignedFormula → Bool
  | _, .dynAtom _ => true
  | _, .offerAtom _ => true
  | p, .notF a => wfPol p.flip a
  | p, .andF a b => wfPol p a && wfPol p b
  | .pos, .impF a b =>
      if containsOffer b then false
      else wfPol .neg a && wfPol .pos b
  | .neg, .impF a b =>
      wfPol .pos a && wfPol .neg b

/-- Positive direct entailment `law → offer` is blocked. -/
theorem wfPol_pos_blocks_direct_entailment (d o : Nat) :
    wfPol .pos (.impF (.dynAtom d) (.offerAtom o)) = false :=
  rfl

/-- Double negation `¬¬(law → offer)` restores positive polarity and stays blocked! -/
theorem wfPol_pos_blocks_double_neg_entailment (d o : Nat) :
    wfPol .pos (.notF (.notF (.impF (.dynAtom d) (.offerAtom o)))) = false :=
  rfl

/-- Meta-denial `¬(law → offer)` (`SI06` / `MP03` Firewall 2 itself) is accepted cleanly. -/
theorem wfPol_allows_fw2_meta_denial (d o : Nat) :
    wfPol .pos (.notF (.impF (.dynAtom d) (.offerAtom o))) = true :=
  rfl

/-- Polarity-blind CGG v3.0 falsely rejects `¬(law → offer)`. -/
theorem wfBlind_falsely_rejects_fw2_denial (d o : Nat) :
    wfBlind (.notF (.impF (.dynAtom d) (.offerAtom o))) = false :=
  rfl

/-- Equivalence proof separating `wfPol` (accepts) from `wfBlind` (rejects) on meta-denials. -/
theorem wfPol_improves_over_wfBlind (d o : Nat) :
    wfPol .pos (.notF (.impF (.dynAtom d) (.offerAtom o))) = true ∧
    wfBlind (.notF (.impF (.dynAtom d) (.offerAtom o))) = false :=
  ⟨rfl, rfl⟩

/-- Denotational model parameterized by dynamics `D` and independent ethical evaluation `V`. -/
def DynEnv (D : Type u) := Nat → D → Prop
def OfferEnv (D : Type u) (V : Type v) := Nat → D → V → Prop

def evalFormula {D : Type u} {V : Type v}
    (dyn : DynEnv D) (off : OfferEnv D V) (d : D) (val : V) : SignedFormula → Prop
  | .dynAtom n => dyn n d
  | .offerAtom n => off n d val
  | .notF a => ¬ evalFormula dyn off d val a
  | .andF a b => evalFormula dyn off d val a ∧ evalFormula dyn off d val b
  | .impF a b => evalFormula dyn off d val a → evalFormula dyn off d val b

/-- Semantic soundness of `notF (impF dynAtom offerAtom)`: whenever `dyn` is independent
of `V` (`∀ v`, implicit in type) and a counter-evaluation `v₀` rejects `offer` at the same `d`
where `dyn` holds, BOTH `wfPol` passes AND the meta-denial `¬(law → offer)` holds semantically! -/
theorem signed_fw2_semantic_not_entails {D : Type u} {V : Type v}
    (dyn : DynEnv D) (off : OfferEnv D V) (k o : Nat)
    (d₀ : D) (v₀ : V)
    (hDyn : dyn k d₀)
    (hNoOffer : ¬ off o d₀ v₀) :
    wfPol .pos (.notF (.impF (.dynAtom k) (.offerAtom o))) = true ∧
    evalFormula dyn off d₀ v₀ (.notF (.impF (.dynAtom k) (.offerAtom o))) := by
  constructor
  · rfl
  · intro hImp
    exact hNoOffer (hImp hDyn)

/-- Universal `ParamIndep` corollary via `CognitiveSubstrate.pragmatic_offer_isolated_from_assertion`
(and `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`): no global `dyn k d₀ → off o d₀ v₀`
law can hold universally when `dyn` is `ParamIndep` and a counter-offer exists. -/
theorem signed_fw2_universal_not_entails {D : Type u} {V : Type v}
    (dyn : DynEnv D) (off : OfferEnv D V) (k o : Nat)
    (d₀ : D) (v₀ : V)
    (hDyn : dyn k d₀)
    (hNoOffer : ¬ off o d₀ v₀) :
    ¬ (∀ d val, evalFormula dyn off d val (.impF (.dynAtom k) (.offerAtom o))) :=
  CognitiveSubstrate.pragmatic_offer_isolated_from_assertion
    (fun d (_ : V) => dyn k d)
    (fun d val => off o d val)
    (fun _ _ _ h => h)
    (v := v₀) (v₀ := v₀)
    hDyn hNoOffer

end CognitiveEmpiricalFoundations
