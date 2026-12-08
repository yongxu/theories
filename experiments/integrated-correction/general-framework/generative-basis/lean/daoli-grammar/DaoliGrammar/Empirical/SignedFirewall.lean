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

private theorem pol_flip_involutive : ∀ p : Pol, p.flip.flip = p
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

/-! ## V₄ TimeSupport Lattice, Difference Subgroups & Firewall-1 Temporal Guard -/

/-- Four temporal atoms induced by `(YinBit, GuoBit) ∈ Bool × Bool ≅ V₄`:
- `dao`: `(false, false)` — eternal / invariant
- `ji` : `(true,  false)` — closed past (`因`)
- `jin`: `(true,  true)`  — present (`因 ∧ 果`, central PT element)
- `wei`: `(false, true)`  — open future (`果`) -/
inductive TimeAtom : Type
  | dao
  | ji
  | jin
  | wei

def TimeAtom.yinPast : TimeAtom → Bool
  | .dao => false
  | .ji => true
  | .jin => true
  | .wei => false

def TimeAtom.guoFuture : TimeAtom → Bool
  | .dao => false
  | .ji => false
  | .jin => true
  | .wei => true

def TimeAtom.parity : TimeAtom → Bool
  | .dao => false
  | .ji => true
  | .jin => false
  | .wei => true

def TimeAtom.xor (a b : TimeAtom) : TimeAtom :=
  match a with
  | .dao => b
  | .ji =>
    match b with
    | .dao => .ji
    | .ji => .dao
    | .jin => .wei
    | .wei => .jin
  | .jin =>
    match b with
    | .dao => .jin
    | .ji => .wei
    | .jin => .dao
    | .wei => .ji
  | .wei =>
    match b with
    | .dao => .wei
    | .ji => .jin
    | .jin => .ji
    | .wei => .dao

theorem TimeAtom.xor_self (a : TimeAtom) : a.xor a = .dao := by
  cases a <;> rfl

/-- Join-semilattice over subsets of `{dao, ji, jin, wei}` (monotone accumulation,
NOT reversible V₄ XOR, preserving the irreversible Firewall-1 boundary). -/
structure TimeSupport : Type where
  hasDao : Bool
  hasJi : Bool
  hasJin : Bool
  hasWei : Bool

def TimeSupport.empty : TimeSupport :=
  { hasDao := false, hasJi := false, hasJin := false, hasWei := false }

def TimeSupport.singleton : TimeAtom → TimeSupport
  | .dao => { hasDao := true, hasJi := false, hasJin := false, hasWei := false }
  | .ji => { hasDao := false, hasJi := true, hasJin := false, hasWei := false }
  | .jin => { hasDao := false, hasJi := false, hasJin := true, hasWei := false }
  | .wei => { hasDao := false, hasJi := false, hasJin := false, hasWei := true }

def TimeSupport.contains (s : TimeSupport) : TimeAtom → Bool
  | .dao => s.hasDao
  | .ji => s.hasJi
  | .jin => s.hasJin
  | .wei => s.hasWei

def TimeSupport.join (a b : TimeSupport) : TimeSupport :=
  { hasDao := a.hasDao || b.hasDao
    hasJi := a.hasJi || b.hasJi
    hasJin := a.hasJin || b.hasJin
    hasWei := a.hasWei || b.hasWei }

theorem timeSupport_join_idempotent (s : TimeSupport) : s.join s = s := by
  cases s with
  | mk d j n w =>
    cases d <;> cases j <;> cases n <;> cases w <;> rfl

theorem past_join_past_ne_dao :
    (TimeSupport.singleton .ji).join (TimeSupport.singleton .ji) ≠
    TimeSupport.singleton .dao := by
  intro h
  cases h

/-- The 5 subgroups of Klein V₄ classifying information loss under mixed temporal support. -/
inductive DiffSubgroup : Type
  | trivial
  | daoJi
  | daoWei
  | daoJin
  | fullV4

def TimeSupport.diffSubgroup (s : TimeSupport) : DiffSubgroup :=
  match s.hasDao with
  | false =>
    match s.hasJi with
    | false =>
      match s.hasJin with
      | false => .trivial
      | true =>
        match s.hasWei with
        | false => .trivial
        | true => .daoJi
    | true =>
      match s.hasJin with
      | false =>
        match s.hasWei with
        | false => .trivial
        | true => .daoJin
      | true =>
        match s.hasWei with
        | false => .daoWei
        | true => .fullV4
  | true =>
    match s.hasJi with
    | false =>
      match s.hasJin with
      | false =>
        match s.hasWei with
        | false => .trivial
        | true => .daoWei
      | true =>
        match s.hasWei with
        | false => .daoJin
        | true => .fullV4
    | true =>
      match s.hasJin with
      | false =>
        match s.hasWei with
        | false => .daoJi
        | true => .fullV4
      | true => .fullV4

/-- Three linear F₂ queries on `(YinBit, GuoBit)` coordinates. -/
inductive TimeQuery : Type
  | yinPast
  | guoFuture
  | parityYinXorGuo

def TimeAtom.evalQuery (q : TimeQuery) (a : TimeAtom) : Bool :=
  match q with
  | .yinPast => a.yinPast
  | .guoFuture => a.guoFuture
  | .parityYinXorGuo => a.parity

def DiffSubgroup.preservesQuery (g : DiffSubgroup) (q : TimeQuery) : Bool :=
  match g with
  | .trivial => true
  | .daoJi =>
    match q with
    | .yinPast => false
    | .guoFuture => true
    | .parityYinXorGuo => false
  | .daoWei =>
    match q with
    | .yinPast => true
    | .guoFuture => false
    | .parityYinXorGuo => false
  | .daoJin =>
    match q with
    | .yinPast => false
    | .guoFuture => false
    | .parityYinXorGuo => true
  | .fullV4 => false

def DiffSubgroup.preservedBits : DiffSubgroup → Nat
  | .trivial => 2
  | .daoJi => 1
  | .daoWei => 1
  | .daoJin => 1
  | .fullV4 => 0

/-- Annihilator soundness & completeness: `s.diffSubgroup.preservesQuery q = true`
iff `q` takes a constant value on every pair of atoms present in `s`. -/
theorem diffSubgroup_preserves_iff_constant (s : TimeSupport) (q : TimeQuery) :
    s.diffSubgroup.preservesQuery q = true ↔
    (∀ a b : TimeAtom, s.contains a = true → s.contains b = true → a.evalQuery q = b.evalQuery q) := by
  cases s with
  | mk d j n w =>
    cases d <;> cases j <;> cases n <;> cases w <;> cases q
    all_goals
      constructor
      · intro h a b ha hb
        cases a <;> cases b <;> (
          try rfl
          try cases ha
          try cases hb
          try cases h)
      · intro h
        try rfl
        try (
          have h1 := h .dao .ji rfl rfl
          cases h1)
        try (
          have h1 := h .dao .jin rfl rfl
          cases h1)
        try (
          have h1 := h .dao .wei rfl rfl
          cases h1)
        try (
          have h1 := h .ji .jin rfl rfl
          cases h1)
        try (
          have h1 := h .ji .wei rfl rfl
          cases h1)
        try (
          have h1 := h .jin .wei rfl rfl
          cases h1)

theorem daoJin_preserves_only_parity :
    let s1 : TimeSupport := { hasDao := true, hasJi := false, hasJin := true, hasWei := false }
    let s2 : TimeSupport := { hasDao := false, hasJi := true, hasJin := false, hasWei := true }
    s1.diffSubgroup = .daoJin ∧ s2.diffSubgroup = .daoJin ∧
    s1.diffSubgroup.preservesQuery .parityYinXorGuo = true ∧
    s1.diffSubgroup.preservesQuery .yinPast = false ∧
    s1.diffSubgroup.preservesQuery .guoFuture = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fullV4_collapses_all_time_queries :
    let s3 : TimeSupport := { hasDao := false, hasJi := true, hasJin := true, hasWei := true }
    let s4 : TimeSupport := { hasDao := true, hasJi := true, hasJin := true, hasWei := true }
    s3.diffSubgroup = .fullV4 ∧ s4.diffSubgroup = .fullV4 ∧
    s3.diffSubgroup.preservesQuery .yinPast = false ∧
    s3.diffSubgroup.preservesQuery .guoFuture = false ∧
    s3.diffSubgroup.preservesQuery .parityYinXorGuo = false ∧
    s4.diffSubgroup.preservedBits = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Polarity-aware Firewall-1 temporal implication formula AST. -/
inductive TempFormula : Type
  | atom : TimeAtom → TempFormula
  | notF : TempFormula → TempFormula
  | andF : TempFormula → TempFormula → TempFormula
  | impF : TempFormula → TempFormula → TempFormula

def TempFormula.support : TempFormula → TimeSupport
  | .atom t => TimeSupport.singleton t
  | .notF a => a.support
  | .andF a b => a.support.join b.support
  | .impF a b => a.support.join b.support

def TimeSupport.hasEmpiricalPastOrPresent (s : TimeSupport) : Bool :=
  (s.hasJi || s.hasJin) && !s.hasDao

def TimeSupport.isPureDaoTarget (s : TimeSupport) : Bool :=
  s.hasDao && !s.hasJi

/-- Polarity-aware Firewall-1 temporal implication checker: blocks positive
entailment from empirical past/present (`ji`/`jin`) into eternal `dao`, while
permitting negative meta-denials (`¬(ji → dao)`). -/
def wfTempPol : Pol → TempFormula → Bool
  | _, .atom _ => true
  | p, .notF a => wfTempPol p.flip a
  | p, .andF a b => wfTempPol p a && wfTempPol p b
  | .pos, .impF a b =>
      if a.support.hasEmpiricalPastOrPresent && b.support.isPureDaoTarget then false
      else wfTempPol .neg a && wfTempPol .pos b
  | .neg, .impF a b =>
      wfTempPol .pos a && wfTempPol .neg b

theorem wfTempPol_blocks_past_to_eternal :
    wfTempPol .pos (.impF (.atom .ji) (.atom .dao)) = false :=
  rfl

theorem wfTempPol_blocks_double_neg_past_to_eternal :
    wfTempPol .pos (.notF (.notF (.impF (.atom .ji) (.atom .dao)))) = false :=
  rfl

theorem wfTempPol_allows_fw1_meta_denial :
    wfTempPol .pos (.notF (.impF (.atom .ji) (.atom .dao))) = true :=
  rfl

end CognitiveEmpiricalFoundations
