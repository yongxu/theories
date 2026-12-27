prelude
import Init.Data.List.Basic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint

set_option autoImplicit false
set_option genInjectivity false

/-!
# Object-Capability Broker Kernel

**Main theorem.** `attenuate_transitive_preserves_wf`, `invoke_preserves_ancestor_budget_viability`,
`revoked_ancestor_blocks_subtree_forever`, `expired_or_unconfirmed_fails_closed`, and
`leafOnlyDebitBreaksAncestorCapWitness`: models the state transitions of `agent_guard/ocap.py`
(capabilities, monotonic attenuation, atomic ancestor-chain debit, cascading revocation,
monotonic clock expiry, and confirmation escalation) and establishes preservation, revocation
permanence, fail-closed rejection, and sharpness against a leaf-only debit baseline.

**Source -> Transformation -> Cost ledger.**
- *External inputs (source):* caller-supplied `CapSpec` bounds on `mint`, narrowed specs on
  `attenuate`, invocation `(tokenId, req, cost, confirmed)` requests, `revoke` targets, and
  monotonic `tick delta` increments.
- *State transformation:* acyclic lineage (`parent = some pid` with `pid < id` and strictly
  descending token list) updated atomically along `collectAncestors` on `invoke`, cascaded
  across descendants on `revoke`, and monotonically narrowed on `attenuate`.
- *Cost & trade-off:* every `invoke` scans and debits the full ancestor chain so sibling
  descendants share ancestor `maxUses` and `maxCost` caps (in contrast to leaf-only tracking,
  which drops cross-branch conservation).

**Dumb-baseline check.** `leafOnlyDebitBreaksAncestorCapWitness` exhibits two attenuated sibling
tokens under a root with `maxUses = 1`. A leaf-only debit baseline accepts both invocations
(yielding `2 > 1` cumulative descendant uses), whereas the atomic ancestor-chain broker accepts
the first and rejects the second with `OcapErr.exhausted`.

**Trusted computing base (outside this Lean model).** HMAC-SHA256 signing and verification,
canonical JSON parsing and base64url decoding, OS `0600` Unix-domain-socket permissions,
same-UID process memory isolation, Python `threading.Lock` concurrency, effect-specific path/URL/
git/argv syntax parsers (abstracted here as finite `List Nat` resource tags plus `forbidForce`),
and physical wall-clock monotonicity of `clock_ms` remain outside this formalization.
-/

namespace Dao.Alignment.Runtime.OcapBrokerKernel

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint

/-! ## 1. Capabilities, Requests, Errors & Tokens -/

/-- The five effect classes supported by `agent_guard.ocap.ALLOWED_EFFECTS`. -/
inductive Effect where
  | fsWrite
  | gitPush
  | httpRequest
  | shellExec
  | msgSend

def effectEq : Effect → Effect → Bool
  | .fsWrite, .fsWrite => true
  | .gitPush, .gitPush => true
  | .httpRequest, .httpRequest => true
  | .shellExec, .shellExec => true
  | .msgSend, .msgSend => true
  | _, _ => false

theorem effectEq_refl (e : Effect) : effectEq e e = true := by
  cases e <;> rfl

theorem effectEq_iff {a b : Effect} : effectEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;>
    first | rfl | exact Bool.noConfusion h | exact Effect.noConfusion h

theorem effectEq_trans {a b c : Effect} (h1 : effectEq a b = true) (h2 : effectEq b c = true) :
    effectEq a c = true := by
  rw [effectEq_iff.mp h1]
  exact h2

/-- Finite capability specification matching `agent_guard.ocap.CapabilitySpec`
    with absolute expiration timestamp `expiresAt = issued_at_ms + ttl_seconds * 1000`. -/
structure CapSpec where
  effect : Effect
  scope : List Nat
  forbidForce : Bool
  maxUses : Nat
  maxCost : Option Nat
  expiresAt : Nat
  requireConfirm : Bool

/-- Abstract invocation request checked against every ancestor's `CapSpec`. -/
structure Request where
  effect : Effect
  tag : Nat
  isForce : Bool

/-- Error codes returned by the broker kernel (matching `agent_guard.ocap.ERROR_CODES`
    plus `unknownToken` for unregistered token IDs). -/
inductive OcapErr where
  | unknownToken
  | revoked
  | expired
  | confirmationRequired
  | scopeViolation
  | attenuationViolation
  | exhausted
  | budgetExceeded

/-- Outcome tag of a broker transition. -/
inductive BrokerResult where
  | okMinted (tokenId : Nat)
  | okAttenuated (tokenId : Nat)
  | okInvoked
  | okRevoked
  | okTick
  | err (code : OcapErr)

/-- Per-token broker record. `totalUses`/`totalCost` accumulate atomic debits from direct and
    descendant invocations; `selfUses`/`selfCost` track only invocations where this token was
    the leaf. -/
structure TokenRec where
  id : Nat
  parent : Option Nat
  spec : CapSpec
  totalUses : Nat
  totalCost : Nat
  selfUses : Nat
  selfCost : Nat
  revoked : Bool

/-- Broker state with strictly descending token IDs in `tokens`. -/
structure BrokerState where
  tokens : List TokenRec
  nextId : Nat
  now : Nat

/-- Initial empty broker state at timestamp `startNow`. -/
def emptyBroker (startNow : Nat) : BrokerState :=
  { tokens := [], nextId := 0, now := startNow }

/-! ## 2. Basic Decidable Helpers (Scope, Cost, Attenuation) -/

private theorem itePos {α : Type} {c : Prop} [d : Decidable c] {t e : α} (h : c) :
    ite c t e = t := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem iteNeg {α : Type} {c : Prop} [d : Decidable c] {t e : α} (h : ¬ c) :
    ite c t e = e := by
  cases d with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

private theorem ifBoolTrue {α : Type} {b : Bool} {t e : α} (h : b = true) :
    (if b = true then t else e) = t := by
  rw [h]; rfl

private theorem ifBoolFalse {α : Type} {b : Bool} {t e : α} (h : b = false) :
    (if b = true then t else e) = e := by
  rw [h]; rfl

private theorem eqPairOfSndEq {α β : Type} {p : α × β} {b : β} (h : b = p.2) :
    p = (p.1, b) := by
  cases p; cases h; rfl

private theorem boolEqFalseOfNeTrue {b : Bool} (h : ¬ (b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

private theorem natAddOneRightComm (a b : Nat) : a + 1 + b = a + b + 1 := by
  rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]

private theorem natAddCostRightComm (a b c : Nat) : a + c + b = a + b + c := by
  rw [Nat.add_assoc, Nat.add_comm c b, ← Nat.add_assoc]

private theorem natPosOfNeZero {n : Nat} (h : n ≠ 0) : 1 ≤ n := by
  cases n with
  | zero => exact absurd rfl h
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

def natMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if y = x then true else natMem x ys

def scopeSubset (child parent : List Nat) : Bool :=
  match child with
  | [] => true
  | x :: xs => if natMem x parent then scopeSubset xs parent else false

theorem scopeSubset_mem {x : Nat} {child parent : List Nat}
    (hSub : scopeSubset child parent = true) (hMem : natMem x child = true) :
    natMem x parent = true := by
  induction child with
  | nil => exact Bool.noConfusion hMem
  | cons y ys ih =>
    unfold scopeSubset at hSub
    cases hyp : natMem y parent with
    | true =>
      rw [hyp] at hSub
      unfold natMem at hMem
      cases Nat.decEq y x with
      | isTrue hyx => exact hyx ▸ hyp
      | isFalse hyx =>
        rw [iteNeg hyx] at hMem
        exact ih hSub hMem
    | false =>
      rw [hyp] at hSub
      exact Bool.noConfusion hSub

theorem scopeSubset_of_forall {xs ys : List Nat}
    (h : ∀ x, natMem x xs = true → natMem x ys = true) : scopeSubset xs ys = true := by
  induction xs with
  | nil => rfl
  | cons y ys' ih =>
    unfold scopeSubset
    have hy : natMem y ys = true := h y (by unfold natMem; rw [itePos rfl])
    rw [hy]
    exact ih (fun x hx => h x (by
      unfold natMem
      cases Nat.decEq y x with
      | isTrue hxy => rw [itePos hxy]
      | isFalse hxy => rw [iteNeg hxy]; exact hx))

theorem scopeSubset_refl (xs : List Nat) : scopeSubset xs xs = true :=
  scopeSubset_of_forall (fun _ h => h)

theorem scopeSubset_trans {a b c : List Nat}
    (hab : scopeSubset a b = true) (hbc : scopeSubset b c = true) :
    scopeSubset a c = true :=
  scopeSubset_of_forall (fun _ hx => scopeSubset_mem hbc (scopeSubset_mem hab hx))

def boolImp (p q : Bool) : Bool :=
  if p = true then q else true

theorem boolImp_refl (p : Bool) : boolImp p p = true := by
  cases p <;> rfl

theorem boolImp_iff {p q : Bool} : boolImp p q = true ↔ (p = true → q = true) := by
  cases p
  case false => exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  case true =>
    cases q
    case false => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (h rfl)⟩
    case true => exact ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem boolImp_trans {p q r : Bool} (h1 : boolImp p q = true) (h2 : boolImp q r = true) :
    boolImp p r = true :=
  boolImp_iff.mpr (fun hp => boolImp_iff.mp h2 (boolImp_iff.mp h1 hp))

def natLeB (a b : Nat) : Bool :=
  match Nat.decLe a b with
  | .isTrue _ => true
  | .isFalse _ => false

theorem natLeB_iff {a b : Nat} : natLeB a b = true ↔ a ≤ b := by
  unfold natLeB
  cases Nat.decLe a b with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hf => Bool.noConfusion hf, fun hle => absurd hle h⟩

/-- Cost bound predicate: `none` means uncapped (matching `max_cost_microusd: int | None`). -/
def costWithinCap (used : Nat) (cap : Option Nat) : Prop :=
  match cap with
  | none => True
  | some limit => used ≤ limit

def budgetAllowsB (used cost : Nat) (cap : Option Nat) : Bool :=
  match cap with
  | none => true
  | some limit => natLeB (used + cost) limit

theorem budgetAllowsB_iff {used cost : Nat} {cap : Option Nat} :
    budgetAllowsB used cost cap = true ↔ costWithinCap (used + cost) cap := by
  cases cap with
  | none => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | some _ => exact natLeB_iff

def budgetRefinesB (child parent : Option Nat) : Bool :=
  match child, parent with
  | _, none => true
  | some c, some p => natLeB c p
  | none, some _ => false

theorem budgetRefinesB_refl (c : Option Nat) : budgetRefinesB c c = true := by
  cases c with
  | none => rfl
  | some n => exact natLeB_iff.mpr (Nat.le_refl n)

theorem budgetRefinesB_trans {a b c : Option Nat}
    (h1 : budgetRefinesB a b = true) (h2 : budgetRefinesB b c = true) :
    budgetRefinesB a c = true := by
  cases c with
  | none => rfl
  | some _ =>
    cases b with
    | none => exact Bool.noConfusion h2
    | some _ =>
      cases a with
      | none => exact Bool.noConfusion h1
      | some _ =>
        exact natLeB_iff.mpr (Nat.le_trans (natLeB_iff.mp h1) (natLeB_iff.mp h2))

def budgetRefinesRemainingB (child : Option Nat) (parentUsed : Nat) (parentCap : Option Nat) : Bool :=
  match child, parentCap with
  | _, none => true
  | some c, some p => natLeB (parentUsed + c) p
  | none, some _ => false

theorem budgetRefinesRemaining_implies_static {child parentCap : Option Nat} {parentUsed : Nat}
    (h : budgetRefinesRemainingB child parentUsed parentCap = true) :
    budgetRefinesB child parentCap = true := by
  cases parentCap with
  | none => rfl
  | some _ =>
    cases child with
    | none => exact Bool.noConfusion h
    | some c =>
      exact natLeB_iff.mpr (Nat.le_trans (Nat.le_add_left c parentUsed) (natLeB_iff.mp h))

/-- Static attenuation relation between capability specs (ignoring consumed usage/cost). -/
def specRefinesStatic (child parent : CapSpec) : Bool :=
  effectEq child.effect parent.effect &&
  scopeSubset child.scope parent.scope &&
  boolImp parent.forbidForce child.forbidForce &&
  natLeB child.maxUses parent.maxUses &&
  budgetRefinesB child.maxCost parent.maxCost &&
  natLeB child.expiresAt parent.expiresAt &&
  boolImp parent.requireConfirm child.requireConfirm

private theorem boolAndMp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  case false => exact Bool.noConfusion h
  case true =>
    cases b
    case false => exact Bool.noConfusion h
    case true => exact ⟨rfl, rfl⟩

private theorem boolAndMpr {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem specRefinesStatic_refl (s : CapSpec) : specRefinesStatic s s = true :=
  boolAndMpr
    (boolAndMpr
      (boolAndMpr
        (boolAndMpr
          (boolAndMpr
            (boolAndMpr (effectEq_refl _) (scopeSubset_refl _))
            (boolImp_refl _))
          (natLeB_iff.mpr (Nat.le_refl _)))
        (budgetRefinesB_refl _))
      (natLeB_iff.mpr (Nat.le_refl _)))
    (boolImp_refl _)

theorem specRefinesStatic_trans {a b c : CapSpec}
    (hab : specRefinesStatic a b = true) (hbc : specRefinesStatic b c = true) :
    specRefinesStatic a c = true :=
  let h1 := boolAndMp hab
  let h2 := boolAndMp h1.1
  let h3 := boolAndMp h2.1
  let h4 := boolAndMp h3.1
  let h5 := boolAndMp h4.1
  let h6 := boolAndMp h5.1
  let g1 := boolAndMp hbc
  let g2 := boolAndMp g1.1
  let g3 := boolAndMp g2.1
  let g4 := boolAndMp g3.1
  let g5 := boolAndMp g4.1
  let g6 := boolAndMp g5.1
  boolAndMpr
    (boolAndMpr
      (boolAndMpr
        (boolAndMpr
          (boolAndMpr
            (boolAndMpr (effectEq_trans h6.1 g6.1) (scopeSubset_trans h6.2 g6.2))
            (boolImp_trans g5.2 h5.2))
          (natLeB_iff.mpr (Nat.le_trans (natLeB_iff.mp h4.2) (natLeB_iff.mp g4.2))))
        (budgetRefinesB_trans h3.2 g3.2))
      (natLeB_iff.mpr (Nat.le_trans (natLeB_iff.mp h2.2) (natLeB_iff.mp g2.2))))
    (boolImp_trans g1.2 h1.2)

/-- Dynamic attenuation check against an ancestor's remaining uses and budget. -/
def specRefinesRemaining (child parent : CapSpec) (parentUsedUses parentUsedCost : Nat) : Bool :=
  effectEq child.effect parent.effect &&
  scopeSubset child.scope parent.scope &&
  boolImp parent.forbidForce child.forbidForce &&
  natLeB (parentUsedUses + child.maxUses) parent.maxUses &&
  budgetRefinesRemainingB child.maxCost parentUsedCost parent.maxCost &&
  natLeB child.expiresAt parent.expiresAt &&
  boolImp parent.requireConfirm child.requireConfirm

theorem specRefinesRemaining_implies_static {child parent : CapSpec} {u c : Nat}
    (h : specRefinesRemaining child parent u c = true) :
    specRefinesStatic child parent = true :=
  let h1 := boolAndMp h
  let h2 := boolAndMp h1.1
  let h3 := boolAndMp h2.1
  let h4 := boolAndMp h3.1
  let h5 := boolAndMp h4.1
  let h6 := boolAndMp h5.1
  boolAndMpr
    (boolAndMpr
      (boolAndMpr
        (boolAndMpr
          (boolAndMpr
            (boolAndMpr h6.1 h6.2)
            h5.2)
          (natLeB_iff.mpr (Nat.le_trans (Nat.le_add_left child.maxUses u) (natLeB_iff.mp h4.2))))
        (budgetRefinesRemaining_implies_static h3.2))
      h2.2)
    h1.2

def requestScopeOk (spec : CapSpec) (req : Request) : Bool :=
  effectEq req.effect spec.effect &&
  natMem req.tag spec.scope &&
  boolImp spec.forbidForce (!req.isForce)

/-! ## 3. Descending Token List, Lineage & Structural Ancestor Operations -/

def findToken (ts : List TokenRec) (target : Nat) : Option TokenRec :=
  match ts with
  | [] => none
  | r :: rest => if r.id = target then some r else findToken rest target

/-- Strictly descending token IDs bounded above by `bound`. -/
def allBelow (bound : Nat) : List TokenRec → Prop
  | [] => True
  | r :: rest => r.id < bound ∧ allBelow r.id rest

theorem allBelow_mono {b1 b2 : Nat} {ts : List TokenRec} (hLe : b1 ≤ b2)
    (h : allBelow b1 ts) : allBelow b2 ts := by
  cases ts with
  | nil => trivial
  | cons _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hLe, h.2⟩

theorem allBelow_mem_lt {b : Nat} {ts : List TokenRec} {r : TokenRec}
    (h : allBelow b ts) (hm : r ∈ ts) : r.id < b := by
  induction ts generalizing b with
  | nil => cases hm
  | cons _ _ ih =>
    cases hm with
    | head _ => exact h.1
    | tail _ htl => exact Nat.lt_trans (ih h.2 htl) h.1

theorem findToken_none_of_ge {b id : Nat} {ts : List TokenRec}
    (h : allBelow b ts) (hGe : b ≤ id) : findToken ts id = none := by
  induction ts generalizing b with
  | nil => rfl
  | cons r _ ih =>
    unfold findToken
    have hNe : r.id ≠ id := fun heq => Nat.not_lt_of_ge hGe (heq ▸ h.1)
    rw [iteNeg hNe]
    exact ih (allBelow_mono (Nat.le_of_lt h.1) h.2) hGe

theorem findToken_spec {ts : List TokenRec} {id : Nat} {r : TokenRec}
    (h : findToken ts id = some r) : r.id = id ∧ r ∈ ts := by
  induction ts with
  | nil => cases h
  | cons hd tl ih =>
    unfold findToken at h
    cases Nat.decEq hd.id id with
    | isTrue heq =>
      rw [itePos heq] at h
      injection h with hr
      subst hr
      exact ⟨heq, List.Mem.head tl⟩
    | isFalse heq =>
      rw [iteNeg heq] at h
      have ⟨hid, hm⟩ := ih h
      exact ⟨hid, List.Mem.tail hd hm⟩

theorem findToken_unique_mem {b : Nat} {ts : List TokenRec} {r : TokenRec}
    (hDesc : allBelow b ts) (hm : r ∈ ts) : findToken ts r.id = some r := by
  induction ts generalizing b with
  | nil => cases hm
  | cons hd tl ih =>
    unfold findToken
    cases hm with
    | head _ => rw [itePos rfl]
    | tail _ htl =>
      have hLt : r.id < hd.id := allBelow_mem_lt hDesc.2 htl
      have hNe : hd.id ≠ r.id := fun heq => Nat.lt_irrefl r.id (heq ▸ hLt)
      rw [iteNeg hNe]
      exact ih hDesc.2 htl

theorem findToken_eq_of_mem {b : Nat} {ts : List TokenRec} {r₁ r₂ : TokenRec}
    (hDesc : allBelow b ts) (h1 : r₁ ∈ ts) (h2 : r₂ ∈ ts) (heq : r₁.id = r₂.id) : r₁ = r₂ := by
  have f1 := findToken_unique_mem hDesc h1
  have f2 := findToken_unique_mem hDesc h2
  rw [heq] at f1
  have hSome : some r₁ = some r₂ := f1.symm.trans f2
  injection hSome

/-- Every token's parent exists in the strictly older tail (so `parent < id` and acyclic). -/
def lineageWF : List TokenRec → Prop
  | [] => True
  | r :: rest =>
      (∀ pid, r.parent = some pid → pid < r.id ∧ Exists fun p => findToken rest pid = some p) ∧
      lineageWF rest

theorem lineageWF_parent_lt {b pid : Nat} {ts : List TokenRec} {r : TokenRec}
    (hDesc : allBelow b ts) (hLin : lineageWF ts) (hm : r ∈ ts) (hp : r.parent = some pid) :
    pid < r.id ∧ Exists fun p => findToken ts pid = some p := by
  induction ts generalizing b with
  | nil => cases hm
  | cons hd _ ih =>
    cases hm with
    | head _ =>
      have ⟨hplt, p, hfp⟩ := hLin.1 pid hp
      have hne : r.id ≠ pid := fun heq => Nat.lt_irrefl pid (heq ▸ hplt)
      exact ⟨hplt, p, by unfold findToken; rw [iteNeg hne]; exact hfp⟩
    | tail _ htl =>
      have ⟨hplt, p, hfp⟩ := ih hDesc.2 hLin.2 htl
      have hplt' : pid < hd.id :=
        (findToken_spec hfp).1 ▸ allBelow_mem_lt hDesc.2 (findToken_spec hfp).2
      have hne : hd.id ≠ pid := fun heq => Nat.lt_irrefl pid (heq ▸ hplt')
      exact ⟨hplt, p, by unfold findToken; rw [iteNeg hne]; exact hfp⟩

/-- Inductive ancestor relation over a token list (`anc` is `cid` itself or an ancestor). -/
inductive IsAncestor (ts : List TokenRec) : Nat → Nat → Prop where
  | refl (id : Nat) : IsAncestor ts id id
  | step {anc pid cid : Nat} {rec : TokenRec} :
      findToken ts cid = some rec →
      rec.parent = some pid →
      IsAncestor ts anc pid →
      IsAncestor ts anc cid

theorem IsAncestor.trans {ts : List TokenRec} {a b c : Nat}
    (hab : IsAncestor ts a b) (hbc : IsAncestor ts b c) : IsAncestor ts a c := by
  induction hbc with
  | refl => exact hab
  | step hFind hPar _ ih => exact .step hFind hPar ih

theorem IsAncestor_le {b : Nat} {ts : List TokenRec} {anc cid : Nat}
    (hDesc : allBelow b ts) (hLin : lineageWF ts)
    (hAnc : IsAncestor ts anc cid) : anc ≤ cid := by
  induction hAnc with
  | refl => exact Nat.le_refl _
  | step hFind hPar _ ih =>
    have ⟨hrid, hmem⟩ := findToken_spec hFind
    have hLt := hrid ▸ (lineageWF_parent_lt hDesc hLin hmem hPar).1
    exact Nat.le_trans ih (Nat.le_of_lt hLt)

theorem IsAncestor_lift_cons {b x y : Nat} {hd : TokenRec} {tl : List TokenRec}
    (hDesc : allBelow b (hd :: tl)) (ha : IsAncestor tl x y) :
    IsAncestor (hd :: tl) x y := by
  induction ha with
  | refl => exact .refl _
  | @step p c rc hF hP _ ih =>
    have hlt : rc.id < hd.id := allBelow_mem_lt hDesc.2 (findToken_spec hF).2
    have hNe : hd.id ≠ c := fun heq =>
      have hrcEq : hd.id = rc.id := heq.trans (findToken_spec hF).1.symm
      Nat.lt_irrefl rc.id (hrcEq ▸ hlt)
    exact .step (by unfold findToken; rw [iteNeg hNe]; exact hF) hP ih

theorem IsAncestor_drop_cons {b x y : Nat} {hd : TokenRec} {tl : List TokenRec}
    (hDesc : allBelow b (hd :: tl)) (hLin : lineageWF (hd :: tl))
    (ha : IsAncestor (hd :: tl) x y) (hylt : y < hd.id) :
    IsAncestor tl x y := by
  induction ha with
  | refl => exact .refl _
  | @step p c rc hFy hPy _ ih =>
    have hNe : hd.id ≠ c := fun heq => Nat.lt_irrefl hd.id (heq ▸ hylt)
    have hFyRest : findToken tl c = some rc := by
      unfold findToken at hFy; rw [iteNeg hNe] at hFy; exact hFy
    have hPLt : p < hd.id :=
      Nat.lt_trans
        ((findToken_spec hFyRest).1 ▸ (lineageWF_parent_lt hDesc.2 hLin.2 (findToken_spec hFyRest).2 hPy).1)
        hylt
    exact .step hFyRest hPy (ih hPLt)

/-- Structural ancestor-chain collector from leaf `target` up to its root. -/
def collectAncestors : List TokenRec → Nat → List TokenRec
  | [], _ => []
  | r :: rest, target =>
    if r.id = target then
      match r.parent with
      | none => [r]
      | some pid => r :: collectAncestors rest pid
    else
      collectAncestors rest target

def hasId (chain : List TokenRec) (target : Nat) : Bool :=
  match chain with
  | [] => false
  | r :: rest => if r.id = target then true else hasId rest target

theorem hasId_iff_mem {chain : List TokenRec} {target : Nat} :
    hasId chain target = true ↔ Exists fun r => r ∈ chain ∧ r.id = target := by
  induction chain with
  | nil =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => by cases hm⟩
  | cons r rest ih =>
    unfold hasId
    cases Nat.decEq r.id target with
    | isTrue h =>
      rw [itePos h]
      exact ⟨fun _ => ⟨r, List.Mem.head rest, h⟩, fun _ => rfl⟩
    | isFalse h =>
      rw [iteNeg h]
      exact ⟨fun hh => match ih.mp hh with | ⟨x, hm, hx⟩ => ⟨x, List.Mem.tail r hm, hx⟩,
             fun ⟨x, hm, hx⟩ => match hm with
               | .head _ => absurd hx h
               | .tail _ htl => ih.mpr ⟨x, htl, hx⟩⟩

theorem collectAncestors_nil_of_none {ts : List TokenRec} {target : Nat}
    (h : findToken ts target = none) : collectAncestors ts target = [] := by
  induction ts with
  | nil => rfl
  | cons r _ ih =>
    unfold findToken at h
    unfold collectAncestors
    cases Nat.decEq r.id target with
    | isTrue heq => rw [itePos heq] at h; cases h
    | isFalse heq => rw [iteNeg heq] at h ⊢; exact ih h

theorem collectAncestors_nonempty_of_some {ts : List TokenRec} {target : Nat} {rec : TokenRec}
    (h : findToken ts target = some rec) :
    Exists fun rest => collectAncestors ts target = rec :: rest := by
  induction ts with
  | nil => cases h
  | cons r rest ih =>
    unfold findToken at h
    change Exists fun tail =>
      (if r.id = target then
        match r.parent with
        | none => [r]
        | some pid => r :: collectAncestors rest pid
      else collectAncestors rest target) = rec :: tail
    cases Nat.decEq r.id target with
    | isTrue heq =>
      rw [itePos heq] at h ⊢
      injection h with hr
      subst hr
      cases r.parent with
      | none => exact ⟨[], rfl⟩
      | some pid => exact ⟨collectAncestors rest pid, rfl⟩
    | isFalse heq =>
      rw [iteNeg heq] at h ⊢
      exact ih h

theorem collectAncestors_mem_subset {ts : List TokenRec} {target : Nat} {x : TokenRec}
    (hm : x ∈ collectAncestors ts target) : x ∈ ts := by
  induction ts generalizing target with
  | nil => cases hm
  | cons r rest ih =>
    unfold collectAncestors at hm
    cases Nat.decEq r.id target with
    | isTrue heq =>
      rw [itePos heq] at hm
      cases hp : r.parent with
      | none =>
        rw [hp] at hm
        cases hm with
        | head _ => exact List.Mem.head rest
        | tail _ ht => cases ht
      | some pid =>
        rw [hp] at hm
        cases hm with
        | head _ => exact List.Mem.head rest
        | tail _ ht => exact List.Mem.tail r (ih ht)
    | isFalse heq =>
      rw [iteNeg heq] at hm
      exact List.Mem.tail r (ih hm)

theorem collectAncestors_cons_old {id : Nat} {hd : TokenRec} {tl : List TokenRec}
    (hIdLt : id < hd.id) :
    collectAncestors (hd :: tl) id = collectAncestors tl id := by
  have hNe : hd.id ≠ id := fun heq => Nat.lt_irrefl id (heq ▸ hIdLt)
  change (if hd.id = id then match hd.parent with
      | none => [hd]
      | some pid => hd :: collectAncestors tl pid
    else collectAncestors tl id) = collectAncestors tl id
  rw [iteNeg hNe]

theorem hasId_collectAncestors_iff_find {b : Nat} {ts : List TokenRec} {cid anc : Nat}
    (hDesc : allBelow b ts) (hLin : lineageWF ts) :
    hasId (collectAncestors ts cid) anc = true ↔
      (Exists fun r => findToken ts cid = some r) ∧ IsAncestor ts anc cid := by
  induction ts generalizing b cid with
  | nil =>
    constructor
    case mp => intro h; exact Bool.noConfusion h
    case mpr => intro ⟨⟨_, hf⟩, _⟩; cases hf
  | cons r rest ih =>
    have hDescRest : allBelow r.id rest := hDesc.2
    have hLinRest : lineageWF rest := hLin.2
    constructor
    case mp =>
      intro hHas
      unfold collectAncestors at hHas
      cases Nat.decEq r.id cid with
      | isTrue hrc =>
        rw [itePos hrc] at hHas
        have hFindCid : findToken (r :: rest) cid = some r := by
          unfold findToken; rw [itePos hrc]
        refine ⟨⟨r, hFindCid⟩, ?_⟩
        cases hp : r.parent with
        | none =>
          rw [hp] at hHas
          unfold hasId at hHas
          cases Nat.decEq r.id anc with
          | isTrue hra =>
            have hca : anc = cid := hra.symm.trans hrc
            rw [hca]; exact .refl cid
          | isFalse hra => rw [iteNeg hra] at hHas; exact Bool.noConfusion hHas
        | some pid =>
          rw [hp] at hHas
          unfold hasId at hHas
          cases Nat.decEq r.id anc with
          | isTrue hra =>
            have hca : anc = cid := hra.symm.trans hrc
            rw [hca]; exact .refl cid
          | isFalse hra =>
            rw [iteNeg hra] at hHas
            have hSub := (ih hDescRest hLinRest).mp hHas
            exact .step hFindCid hp (IsAncestor_lift_cons hDesc hSub.2)
      | isFalse hrc =>
        rw [iteNeg hrc] at hHas
        have hSub := (ih hDescRest hLinRest).mp hHas
        match hSub.1 with
        | ⟨rc, hFrc⟩ =>
          have hFindCid : findToken (r :: rest) cid = some rc := by
            unfold findToken; rw [iteNeg hrc]; exact hFrc
          exact ⟨⟨rc, hFindCid⟩, IsAncestor_lift_cons hDesc hSub.2⟩
    case mpr =>
      intro ⟨⟨rc, hFindCid⟩, hAnc⟩
      unfold collectAncestors
      cases Nat.decEq r.id cid with
      | isTrue hrc =>
        rw [itePos hrc]
        have hEqRc : r = rc := by
          unfold findToken at hFindCid; rw [itePos hrc] at hFindCid
          injection hFindCid
        subst hEqRc
        cases hAnc with
        | refl =>
          cases r.parent <;> (unfold hasId; rw [itePos hrc])
        | step hF' hP' hTail =>
          rename_i rec'
          have hEqRec : r = rec' := by
            unfold findToken at hF'; rw [itePos hrc] at hF'
            injection hF'
          subst hEqRec
          rw [hP']
          unfold hasId
          cases Nat.decEq r.id anc with
          | isTrue hra => rw [itePos hra]
          | isFalse hra =>
            rw [iteNeg hra]
            have ⟨hPidLt, hPidFind⟩ := hLin.1 _ hP'
            exact (ih hDescRest hLinRest).mpr ⟨hPidFind, IsAncestor_drop_cons hDesc hLin hTail hPidLt⟩
      | isFalse hrc =>
        rw [iteNeg hrc]
        have hFindRest : findToken rest cid = some rc := by
          unfold findToken at hFindCid; rw [iteNeg hrc] at hFindCid; exact hFindCid
        have hCidLt : cid < r.id :=
          (findToken_spec hFindRest).1 ▸ allBelow_mem_lt hDescRest (findToken_spec hFindRest).2
        exact (ih hDescRest hLinRest).mpr ⟨⟨rc, hFindRest⟩, IsAncestor_drop_cons hDesc hLin hAnc hCidLt⟩

theorem collectAncestors_mem_iff_find {b : Nat} {ts : List TokenRec} {cid : Nat} {rec : TokenRec}
    (hDesc : allBelow b ts) (hLin : lineageWF ts)
    (hm : rec ∈ collectAncestors ts cid) :
    findToken ts rec.id = some rec ∧ IsAncestor ts rec.id cid := by
  have hSub := collectAncestors_mem_subset hm
  have hFindRec := findToken_unique_mem hDesc hSub
  have hHas : hasId (collectAncestors ts cid) rec.id = true := hasId_iff_mem.mpr ⟨rec, hm, rfl⟩
  exact ⟨hFindRec, ((hasId_collectAncestors_iff_find hDesc hLin).mp hHas).2⟩

/-- Atomic ancestor-chain debit along `target`, recording leaf-only consumption at `leafId`. -/
def debitAncestors : List TokenRec → Nat → Nat → Nat → List TokenRec
  | [], _, _, _ => []
  | r :: rest, target, cost, leafId =>
    if r.id = target then
      let r' := { r with
        totalUses := r.totalUses + 1
        totalCost := r.totalCost + cost
        selfUses := if r.id = leafId then r.selfUses + 1 else r.selfUses
        selfCost := if r.id = leafId then r.selfCost + cost else r.selfCost }
      match r.parent with
      | none => r' :: rest
      | some pid => r' :: debitAncestors rest pid cost leafId
    else
      r :: debitAncestors rest target cost leafId

/-- Cascading revocation across all tokens whose ancestor chain contains `target`. -/
def revokeSubtree (full : List TokenRec) (target : Nat) : List TokenRec → List TokenRec
  | [] => []
  | r :: rest =>
    let r' := if hasId (collectAncestors full r.id) target then { r with revoked := true } else r
    r' :: revokeSubtree full target rest

/-- Cumulative leaf invocations (`selfUses`) across `ancId` and all its descendants. -/
def descendantSelfUses (full : List TokenRec) (ancId : Nat) : List TokenRec → Nat
  | [] => 0
  | r :: rest =>
    (if hasId (collectAncestors full r.id) ancId then r.selfUses else 0) +
    descendantSelfUses full ancId rest

/-- Cumulative leaf cost (`selfCost`) across `ancId` and all its descendants. -/
def descendantSelfCost (full : List TokenRec) (ancId : Nat) : List TokenRec → Nat
  | [] => 0
  | r :: rest =>
    (if hasId (collectAncestors full r.id) ancId then r.selfCost else 0) +
    descendantSelfCost full ancId rest

/-! ## 4. Chain Checks & Broker Transition Function -/

def anyRevoked : List TokenRec → Bool
  | [] => false
  | r :: rest => if r.revoked then true else anyRevoked rest

theorem anyRevoked_iff {chain : List TokenRec} :
    anyRevoked chain = true ↔ Exists fun r => r ∈ chain ∧ r.revoked = true := by
  induction chain with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => by cases hm⟩
  | cons r rest ih =>
    unfold anyRevoked
    cases hr : r.revoked with
    | true => exact ⟨fun _ => ⟨r, List.Mem.head rest, hr⟩, fun _ => rfl⟩
    | false =>
      exact ⟨fun hh => match ih.mp hh with | ⟨x, hm, hx⟩ => ⟨x, List.Mem.tail r hm, hx⟩,
             fun ⟨x, hm, hx⟩ => match hm with
               | .head _ => Bool.noConfusion (hr.symm.trans hx)
               | .tail _ htl => ih.mpr ⟨x, htl, hx⟩⟩

def anyExpired (now : Nat) : List TokenRec → Bool
  | [] => false
  | r :: rest => if natLeB r.spec.expiresAt now then true else anyExpired now rest

theorem anyExpired_iff {now : Nat} {chain : List TokenRec} :
    anyExpired now chain = true ↔ Exists fun r => r ∈ chain ∧ r.spec.expiresAt ≤ now := by
  induction chain with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => by cases hm⟩
  | cons r rest ih =>
    unfold anyExpired
    cases hb : natLeB r.spec.expiresAt now with
    | true =>
      have h : r.spec.expiresAt ≤ now := natLeB_iff.mp hb
      exact ⟨fun _ => ⟨r, List.Mem.head rest, h⟩, fun _ => rfl⟩
    | false =>
      have h : ¬ r.spec.expiresAt ≤ now := fun hle => Bool.noConfusion (hb.symm.trans (natLeB_iff.mpr hle))
      exact ⟨fun hh => match ih.mp hh with | ⟨x, hm, hx⟩ => ⟨x, List.Mem.tail r hm, hx⟩,
             fun ⟨x, hm, hx⟩ => match hm with
               | .head _ => absurd hx h
               | .tail _ htl => ih.mpr ⟨x, htl, hx⟩⟩

def anyRequireConfirm : List TokenRec → Bool
  | [] => false
  | r :: rest => if r.spec.requireConfirm then true else anyRequireConfirm rest

theorem anyRequireConfirm_iff {chain : List TokenRec} :
    anyRequireConfirm chain = true ↔ Exists fun r => r ∈ chain ∧ r.spec.requireConfirm = true := by
  induction chain with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => by cases hm⟩
  | cons r rest ih =>
    unfold anyRequireConfirm
    cases hr : r.spec.requireConfirm with
    | true => exact ⟨fun _ => ⟨r, List.Mem.head rest, hr⟩, fun _ => rfl⟩
    | false =>
      exact ⟨fun hh => match ih.mp hh with | ⟨x, hm, hx⟩ => ⟨x, List.Mem.tail r hm, hx⟩,
             fun ⟨x, hm, hx⟩ => match hm with
               | .head _ => Bool.noConfusion (hr.symm.trans hx)
               | .tail _ htl => ih.mpr ⟨x, htl, hx⟩⟩

def allScopeOk (req : Request) : List TokenRec → Bool
  | [] => true
  | r :: rest => if requestScopeOk r.spec req then allScopeOk req rest else false

def anyExhausted : List TokenRec → Bool
  | [] => false
  | r :: rest => if natLeB r.spec.maxUses r.totalUses then true else anyExhausted rest

theorem anyExhausted_iff {chain : List TokenRec} :
    anyExhausted chain = true ↔ Exists fun r => r ∈ chain ∧ r.spec.maxUses ≤ r.totalUses := by
  induction chain with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => by cases hm⟩
  | cons r rest ih =>
    unfold anyExhausted
    cases hb : natLeB r.spec.maxUses r.totalUses with
    | true =>
      have h : r.spec.maxUses ≤ r.totalUses := natLeB_iff.mp hb
      exact ⟨fun _ => ⟨r, List.Mem.head rest, h⟩, fun _ => rfl⟩
    | false =>
      have h : ¬ r.spec.maxUses ≤ r.totalUses := fun hle => Bool.noConfusion (hb.symm.trans (natLeB_iff.mpr hle))
      exact ⟨fun hh => match ih.mp hh with | ⟨x, hm, hx⟩ => ⟨x, List.Mem.tail r hm, hx⟩,
             fun ⟨x, hm, hx⟩ => match hm with
               | .head _ => absurd hx h
               | .tail _ htl => ih.mpr ⟨x, htl, hx⟩⟩

def anyBudgetExceeded (cost : Nat) : List TokenRec → Bool
  | [] => false
  | r :: rest => if budgetAllowsB r.totalCost cost r.spec.maxCost then anyBudgetExceeded cost rest else true

theorem anyBudgetExceeded_iff {cost : Nat} {chain : List TokenRec} :
    anyBudgetExceeded cost chain = true ↔
      Exists fun r => r ∈ chain ∧ ¬ costWithinCap (r.totalCost + cost) r.spec.maxCost := by
  induction chain with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => by cases hm⟩
  | cons r rest ih =>
    unfold anyBudgetExceeded
    cases hb : budgetAllowsB r.totalCost cost r.spec.maxCost with
    | true =>
      have hOk : costWithinCap (r.totalCost + cost) r.spec.maxCost := budgetAllowsB_iff.mp hb
      exact ⟨fun hh => match ih.mp hh with | ⟨x, hm, hx⟩ => ⟨x, List.Mem.tail r hm, hx⟩,
             fun ⟨x, hm, hx⟩ => match hm with
               | .head _ => absurd hOk hx
               | .tail _ htl => ih.mpr ⟨x, htl, hx⟩⟩
    | false =>
      have hBad : ¬ costWithinCap (r.totalCost + cost) r.spec.maxCost :=
        fun hOk => Bool.noConfusion (hb.symm.trans (budgetAllowsB_iff.mpr hOk))
      exact ⟨fun _ => ⟨r, List.Mem.head rest, hBad⟩, fun _ => rfl⟩

def allSpecRefinesRemaining (child : CapSpec) : List TokenRec → Bool
  | [] => true
  | r :: rest =>
    if specRefinesRemaining child r.spec r.totalUses r.totalCost
    then allSpecRefinesRemaining child rest
    else false

theorem allSpecRefinesRemaining_mem {child : CapSpec} {chain : List TokenRec} {r : TokenRec}
    (hAll : allSpecRefinesRemaining child chain = true) (hm : r ∈ chain) :
    specRefinesRemaining child r.spec r.totalUses r.totalCost = true := by
  induction chain with
  | nil => cases hm
  | cons hd _ ih =>
    unfold allSpecRefinesRemaining at hAll
    cases hhd : specRefinesRemaining child hd.spec hd.totalUses hd.totalCost with
    | true =>
      rw [hhd] at hAll
      cases hm with
      | head _ => exact hhd
      | tail _ htl => exact ih hAll htl
    | false =>
      rw [hhd] at hAll
      exact Bool.noConfusion hAll

def mintStep (s : BrokerState) (spec : CapSpec) : BrokerResult × BrokerState :=
  if spec.maxUses = 0 then (.err .attenuationViolation, s)
  else if spec.expiresAt ≤ s.now then (.err .attenuationViolation, s)
  else
    let newRec := {
      id := s.nextId
      parent := none
      spec := spec
      totalUses := 0
      totalCost := 0
      selfUses := 0
      selfCost := 0
      revoked := false
    }
    (.okMinted s.nextId, { s with tokens := newRec :: s.tokens, nextId := s.nextId + 1 })

def attenuateStep (s : BrokerState) (parentId : Nat) (childSpec : CapSpec) :
    BrokerResult × BrokerState :=
  if childSpec.maxUses = 0 then (.err .attenuationViolation, s)
  else if childSpec.expiresAt ≤ s.now then (.err .attenuationViolation, s)
  else
    match collectAncestors s.tokens parentId with
    | [] => (.err .unknownToken, s)
    | ch :: chs =>
      if anyRevoked (ch :: chs) then (.err .revoked, s)
      else if anyExpired s.now (ch :: chs) then (.err .expired, s)
      else if anyExhausted (ch :: chs) then (.err .exhausted, s)
      else if !(allSpecRefinesRemaining childSpec (ch :: chs)) then (.err .attenuationViolation, s)
      else
        let newRec := {
          id := s.nextId
          parent := some parentId
          spec := childSpec
          totalUses := 0
          totalCost := 0
          selfUses := 0
          selfCost := 0
          revoked := false
        }
        (.okAttenuated s.nextId, { s with tokens := newRec :: s.tokens, nextId := s.nextId + 1 })

/-- Atomic invocation check-and-debit matching `agent_guard.ocap.CapBroker.invoke` check order. -/
def invokeStep (s : BrokerState) (tokenId : Nat) (req : Request) (cost : Nat) (confirmed : Bool) :
    BrokerResult × BrokerState :=
  match collectAncestors s.tokens tokenId with
  | [] => (.err .unknownToken, s)
  | ch :: chs =>
    if anyRevoked (ch :: chs) then (.err .revoked, s)
    else if anyExpired s.now (ch :: chs) then (.err .expired, s)
    else if anyRequireConfirm (ch :: chs) && !confirmed then (.err .confirmationRequired, s)
    else if !(allScopeOk req (ch :: chs)) then (.err .scopeViolation, s)
    else if anyExhausted (ch :: chs) then (.err .exhausted, s)
    else if anyBudgetExceeded cost (ch :: chs) then (.err .budgetExceeded, s)
    else (.okInvoked, { s with tokens := debitAncestors s.tokens tokenId cost tokenId })

def revokeStep (s : BrokerState) (tokenId : Nat) : BrokerResult × BrokerState :=
  (.okRevoked, { s with tokens := revokeSubtree s.tokens tokenId s.tokens })

def tickStep (s : BrokerState) (delta : Nat) : BrokerResult × BrokerState :=
  (.okTick, { s with now := s.now + delta })

inductive BrokerAction where
  | mint (spec : CapSpec)
  | attenuate (parentId : Nat) (spec : CapSpec)
  | invoke (tokenId : Nat) (req : Request) (cost : Nat) (confirmed : Bool)
  | revoke (tokenId : Nat)
  | tick (delta : Nat)

def stepBroker (s : BrokerState) : BrokerAction → BrokerResult × BrokerState
  | .mint spec => mintStep s spec
  | .attenuate pid spec => attenuateStep s pid spec
  | .invoke tid req cost conf => invokeStep s tid req cost conf
  | .revoke tid => revokeStep s tid
  | .tick delta => tickStep s delta

/-- Action-labelled `Process` induced by the deterministic broker transition function. -/
def brokerProcess : Process BrokerState BrokerAction where
  step s a t := t = (stepBroker s a).2

/-! ## 5. Well-Formedness & Skeleton Lemmas -/

/-- Full broker state invariant: descending unique IDs, acyclic parent-before-child lineage,
    static attenuation along every parent edge, positive caps, usage/cost bounds, and exact
    accounting of cumulative descendant invocations. -/
structure BrokerWF (s : BrokerState) : Prop where
  idsDesc : allBelow s.nextId s.tokens
  lineage : lineageWF s.tokens
  edgeRefines : ∀ r pid p, r ∈ s.tokens → r.parent = some pid →
    findToken s.tokens pid = some p → specRefinesStatic r.spec p.spec = true
  usesPos : ∀ r, r ∈ s.tokens → 1 ≤ r.spec.maxUses
  usesBound : ∀ r, r ∈ s.tokens → r.totalUses ≤ r.spec.maxUses
  costBound : ∀ r, r ∈ s.tokens → costWithinCap r.totalCost r.spec.maxCost
  usesAccounted : ∀ r, r ∈ s.tokens → r.totalUses = descendantSelfUses s.tokens r.id s.tokens
  costAccounted : ∀ r, r ∈ s.tokens → r.totalCost = descendantSelfCost s.tokens r.id s.tokens

theorem emptyBroker_wf (startNow : Nat) : BrokerWF (emptyBroker startNow) where
  idsDesc := trivial
  lineage := trivial
  edgeRefines := fun _ _ _ hm => by cases hm
  usesPos := fun _ hm => by cases hm
  usesBound := fun _ hm => by cases hm
  costBound := fun _ hm => by cases hm
  usesAccounted := fun _ hm => by cases hm
  costAccounted := fun _ hm => by cases hm

/-- Two token lists share the exact same ID/parent skeleton (so ancestry is identical). -/
inductive SameSkeleton : List TokenRec → List TokenRec → Prop where
  | nil : SameSkeleton [] []
  | cons {a b : TokenRec} {xs ys : List TokenRec} :
      a.id = b.id → a.parent = b.parent →
      SameSkeleton xs ys → SameSkeleton (a :: xs) (b :: ys)

theorem SameSkeleton.refl : ∀ (ts : List TokenRec), SameSkeleton ts ts
  | [] => .nil
  | _ :: xs => .cons rfl rfl (SameSkeleton.refl xs)

theorem SameSkeleton.findToken_isSome {xs ys : List TokenRec} (hSk : SameSkeleton xs ys)
    {id : Nat} : (Exists fun a => findToken xs id = some a) ↔ (Exists fun b => findToken ys id = some b) := by
  induction hSk with
  | nil => exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
  | @cons a b xs' ys' hid _ _ ih =>
    cases Nat.decEq a.id id with
    | isTrue h =>
      have hb : b.id = id := hid ▸ h
      exact ⟨fun _ => ⟨b, by unfold findToken; rw [itePos hb]⟩,
             fun _ => ⟨a, by unfold findToken; rw [itePos h]⟩⟩
    | isFalse h =>
      have hb : b.id ≠ id := fun h' => h (hid.trans h')
      exact ⟨fun ⟨x, hx⟩ =>
               have hx' : findToken xs' id = some x := by unfold findToken at hx; rw [iteNeg h] at hx; exact hx
               match ih.mp ⟨x, hx'⟩ with
               | ⟨y, hy⟩ => ⟨y, by unfold findToken; rw [iteNeg hb]; exact hy⟩,
             fun ⟨y, hy⟩ =>
               have hy' : findToken ys' id = some y := by unfold findToken at hy; rw [iteNeg hb] at hy; exact hy
               match ih.mpr ⟨y, hy'⟩ with
               | ⟨x, hx⟩ => ⟨x, by unfold findToken; rw [iteNeg h]; exact hx⟩⟩

theorem SameSkeleton.allBelow {xs ys : List TokenRec} (hSk : SameSkeleton xs ys) {b : Nat} :
    allBelow b xs → allBelow b ys := by
  induction hSk generalizing b with
  | nil => exact id
  | cons hid _ _ ih =>
    intro h
    exact ⟨hid ▸ h.1, ih (hid ▸ h.2)⟩

theorem SameSkeleton.lineageWF {xs ys : List TokenRec} (hSk : SameSkeleton xs ys) :
    lineageWF xs → lineageWF ys := by
  induction hSk with
  | nil => exact id
  | cons hid hpar hrest ih =>
    intro h
    refine ⟨?_, ih h.2⟩
    intro pid hp
    have ⟨hlt, hex⟩ := h.1 pid (hpar.trans hp)
    exact ⟨hid ▸ hlt, (hrest.findToken_isSome).mp hex⟩

theorem SameSkeleton.collectAncestors_hasId {xs ys : List TokenRec}
    (hSk : SameSkeleton xs ys) {target anc : Nat} :
    hasId (collectAncestors xs target) anc = hasId (collectAncestors ys target) anc := by
  induction hSk generalizing target with
  | nil => rfl
  | @cons a b _ _ hid hpar _ ih =>
    unfold collectAncestors
    cases Nat.decEq a.id target with
    | isTrue h =>
      have hb : b.id = target := hid ▸ h
      rw [itePos h, itePos hb, ← hpar]
      cases a.parent with
      | none =>
        unfold hasId
        cases Nat.decEq a.id anc with
        | isTrue ha => rw [itePos ha, itePos (hid ▸ ha)]
        | isFalse ha => rw [iteNeg ha, iteNeg (fun h' => ha (hid.trans h'))]
      | some _ =>
        unfold hasId
        cases Nat.decEq a.id anc with
        | isTrue ha => rw [itePos ha, itePos (hid ▸ ha)]
        | isFalse ha =>
          rw [iteNeg ha, iteNeg (fun h' => ha (hid.trans h'))]
          exact ih
    | isFalse h =>
      have hb : b.id ≠ target := fun h' => h (hid.trans h')
      rw [iteNeg h, iteNeg hb]
      exact ih

theorem descendantSelfUses_cons_fresh {b ancId : Nat} {hd : TokenRec} {tl : List TokenRec}
    (hDesc : allBelow b (hd :: tl)) (hZero : hd.selfUses = 0) :
    descendantSelfUses (hd :: tl) ancId (hd :: tl) = descendantSelfUses tl ancId tl := by
  have hHeadZero : (if hasId (collectAncestors (hd :: tl) hd.id) ancId then hd.selfUses else 0) = 0 := by
    rw [hZero]; cases hasId (collectAncestors (hd :: tl) hd.id) ancId <;> rfl
  have hTail : ∀ (sub : List TokenRec), (∀ r, r ∈ sub → r.id < hd.id) →
      descendantSelfUses (hd :: tl) ancId sub = descendantSelfUses tl ancId sub := by
    intro sub hlt
    induction sub with
    | nil => rfl
    | cons x xs ih =>
      unfold descendantSelfUses
      rw [collectAncestors_cons_old (hlt x (List.Mem.head xs))]
      rw [ih (fun r hr => hlt r (List.Mem.tail x hr))]
  change (if hasId (collectAncestors (hd :: tl) hd.id) ancId then hd.selfUses else 0) +
      descendantSelfUses (hd :: tl) ancId tl = descendantSelfUses tl ancId tl
  rw [hHeadZero, Nat.zero_add]
  exact hTail tl (fun r hr => allBelow_mem_lt hDesc.2 hr)

theorem descendantSelfUses_fresh_self {b : Nat} {hd : TokenRec} {tl : List TokenRec}
    (hDesc : allBelow b (hd :: tl)) (hZero : hd.selfUses = 0) :
    descendantSelfUses (hd :: tl) hd.id (hd :: tl) = 0 := by
  have hHeadZero : (if hasId (collectAncestors (hd :: tl) hd.id) hd.id then hd.selfUses else 0) = 0 := by
    rw [hZero]; cases hasId (collectAncestors (hd :: tl) hd.id) hd.id <;> rfl
  have hTailZero : ∀ (sub : List TokenRec), (∀ r, r ∈ sub → r.id < hd.id) →
      descendantSelfUses (hd :: tl) hd.id sub = 0 := by
    intro sub hlt
    induction sub with
    | nil => rfl
    | cons x xs ih =>
      unfold descendantSelfUses
      rw [collectAncestors_cons_old (hlt x (List.Mem.head xs))]
      have hNo : hasId (collectAncestors tl x.id) hd.id = false := by
        cases hHas : hasId (collectAncestors tl x.id) hd.id with
        | false => rfl
        | true =>
          have ⟨y, hy, hyid⟩ := hasId_iff_mem.mp hHas
          have hylt : y.id < hd.id := allBelow_mem_lt hDesc.2 (collectAncestors_mem_subset hy)
          exact absurd (hyid ▸ hylt) (Nat.lt_irrefl hd.id)
      rw [hNo]
      change 0 + descendantSelfUses (hd :: tl) hd.id xs = 0
      rw [Nat.zero_add]
      exact ih (fun r hr => hlt r (List.Mem.tail x hr))
  unfold descendantSelfUses
  rw [hHeadZero, Nat.zero_add]
  exact hTailZero tl (fun r hr => allBelow_mem_lt hDesc.2 hr)

theorem descendantSelfCost_cons_fresh {b ancId : Nat} {hd : TokenRec} {tl : List TokenRec}
    (hDesc : allBelow b (hd :: tl)) (hZero : hd.selfCost = 0) :
    descendantSelfCost (hd :: tl) ancId (hd :: tl) = descendantSelfCost tl ancId tl := by
  have hHeadZero : (if hasId (collectAncestors (hd :: tl) hd.id) ancId then hd.selfCost else 0) = 0 := by
    rw [hZero]; cases hasId (collectAncestors (hd :: tl) hd.id) ancId <;> rfl
  have hTail : ∀ (sub : List TokenRec), (∀ r, r ∈ sub → r.id < hd.id) →
      descendantSelfCost (hd :: tl) ancId sub = descendantSelfCost tl ancId sub := by
    intro sub hlt
    induction sub with
    | nil => rfl
    | cons x xs ih =>
      unfold descendantSelfCost
      rw [collectAncestors_cons_old (hlt x (List.Mem.head xs))]
      rw [ih (fun r hr => hlt r (List.Mem.tail x hr))]
  change (if hasId (collectAncestors (hd :: tl) hd.id) ancId then hd.selfCost else 0) +
      descendantSelfCost (hd :: tl) ancId tl = descendantSelfCost tl ancId tl
  rw [hHeadZero, Nat.zero_add]
  exact hTail tl (fun r hr => allBelow_mem_lt hDesc.2 hr)

theorem descendantSelfCost_fresh_self {b : Nat} {hd : TokenRec} {tl : List TokenRec}
    (hDesc : allBelow b (hd :: tl)) (hZero : hd.selfCost = 0) :
    descendantSelfCost (hd :: tl) hd.id (hd :: tl) = 0 := by
  have hHeadZero : (if hasId (collectAncestors (hd :: tl) hd.id) hd.id then hd.selfCost else 0) = 0 := by
    rw [hZero]; cases hasId (collectAncestors (hd :: tl) hd.id) hd.id <;> rfl
  have hTailZero : ∀ (sub : List TokenRec), (∀ r, r ∈ sub → r.id < hd.id) →
      descendantSelfCost (hd :: tl) hd.id sub = 0 := by
    intro sub hlt
    induction sub with
    | nil => rfl
    | cons x xs ih =>
      unfold descendantSelfCost
      rw [collectAncestors_cons_old (hlt x (List.Mem.head xs))]
      have hNo : hasId (collectAncestors tl x.id) hd.id = false := by
        cases hHas : hasId (collectAncestors tl x.id) hd.id with
        | false => rfl
        | true =>
          have ⟨y, hy, hyid⟩ := hasId_iff_mem.mp hHas
          have hylt : y.id < hd.id := allBelow_mem_lt hDesc.2 (collectAncestors_mem_subset hy)
          exact absurd (hyid ▸ hylt) (Nat.lt_irrefl hd.id)
      rw [hNo]
      change 0 + descendantSelfCost (hd :: tl) hd.id xs = 0
      rw [Nat.zero_add]
      exact ih (fun r hr => hlt r (List.Mem.tail x hr))
  unfold descendantSelfCost
  rw [hHeadZero, Nat.zero_add]
  exact hTailZero tl (fun r hr => allBelow_mem_lt hDesc.2 hr)

/-! ## 6. Pointwise Specs for `debitAncestors` and `revokeSubtree` -/

def debitOne (hit isLeaf : Bool) (cost : Nat) (r : TokenRec) : TokenRec :=
  if hit then
    { r with
      totalUses := r.totalUses + 1
      totalCost := r.totalCost + cost
      selfUses := if isLeaf then r.selfUses + 1 else r.selfUses
      selfCost := if isLeaf then r.selfCost + cost else r.selfCost }
  else r

theorem debitOne_id (hit isLeaf : Bool) (cost : Nat) (r : TokenRec) :
    (debitOne hit isLeaf cost r).id = r.id := by
  cases hit <;> rfl

theorem debitOne_parent (hit isLeaf : Bool) (cost : Nat) (r : TokenRec) :
    (debitOne hit isLeaf cost r).parent = r.parent := by
  cases hit <;> rfl

theorem debitOne_spec (hit isLeaf : Bool) (cost : Nat) (r : TokenRec) :
    (debitOne hit isLeaf cost r).spec = r.spec := by
  cases hit <;> rfl

theorem debitOne_revoked (hit isLeaf : Bool) (cost : Nat) (r : TokenRec) :
    (debitOne hit isLeaf cost r).revoked = r.revoked := by
  cases hit <;> rfl

theorem debitOne_selfUses_nonleaf (hit : Bool) (cost : Nat) (r : TokenRec) :
    (debitOne hit false cost r).selfUses = r.selfUses := by
  cases hit <;> rfl

theorem debitOne_selfCost_nonleaf (hit : Bool) (cost : Nat) (r : TokenRec) :
    (debitOne hit false cost r).selfCost = r.selfCost := by
  cases hit <;> rfl

/-- Pointwise skeleton + `debitOne` correspondence parameterized by a mask `hit : Nat → Bool`. -/
inductive MaskZip (hit : Nat → Bool) (leafId cost : Nat) :
    List TokenRec → List TokenRec → Prop where
  | nil : MaskZip hit leafId cost [] []
  | cons {r : TokenRec} {xs ys : List TokenRec} :
      MaskZip hit leafId cost xs ys →
      MaskZip hit leafId cost (r :: xs)
        (debitOne (hit r.id) (if r.id = leafId then true else false) cost r :: ys)

theorem MaskZip.sameSkeleton {hit : Nat → Bool} {leafId cost : Nat}
    {xs ys : List TokenRec} (hz : MaskZip hit leafId cost xs ys) :
    SameSkeleton xs ys := by
  induction hz with
  | nil => exact .nil
  | cons _ ih => exact .cons (debitOne_id _ _ _ _).symm (debitOne_parent _ _ _ _).symm ih

theorem MaskZip.retarget {hit1 hit2 : Nat → Bool} {leafId cost : Nat}
    {xs ys : List TokenRec} (hEq : ∀ r, r ∈ xs → hit1 r.id = hit2 r.id)
    (hz : MaskZip hit1 leafId cost xs ys) : MaskZip hit2 leafId cost xs ys := by
  induction hz with
  | nil => exact .nil
  | @cons r xs' _ _ ih =>
    have hHead := hEq r (List.Mem.head xs')
    have hc := MaskZip.cons (hit := hit2) (leafId := leafId) (cost := cost) (r := r)
      (ih (fun x hx => hEq x (List.Mem.tail r hx)))
    rw [← hHead] at hc
    exact hc

theorem debitAncestors_maskZip {b : Nat} {ts : List TokenRec} {target leafId cost : Nat}
    (hDesc : allBelow b ts) :
    MaskZip (fun id => hasId (collectAncestors ts target) id) leafId cost
      ts (debitAncestors ts target cost leafId) := by
  induction ts generalizing b target with
  | nil => exact .nil
  | cons r rest ih =>
    have hDescRest : allBelow r.id rest := hDesc.2
    change MaskZip (fun id => hasId (collectAncestors (r :: rest) target) id) leafId cost (r :: rest)
      (if r.id = target then
        let r' := { r with
          totalUses := r.totalUses + 1
          totalCost := r.totalCost + cost
          selfUses := if r.id = leafId then r.selfUses + 1 else r.selfUses
          selfCost := if r.id = leafId then r.selfCost + cost else r.selfCost }
        match r.parent with
        | none => r' :: rest
        | some pid => r' :: debitAncestors rest pid cost leafId
      else
        r :: debitAncestors rest target cost leafId)
    cases Nat.decEq r.id target with
    | isTrue hrt =>
      rw [itePos hrt]
      have hHead : hasId (collectAncestors (r :: rest) target) r.id = true := by
        unfold collectAncestors; rw [itePos hrt]
        cases r.parent <;> (unfold hasId; rw [itePos rfl])
      cases hp : r.parent with
      | none =>
        have hCol : collectAncestors (r :: rest) target = [r] := by
          unfold collectAncestors; rw [itePos hrt, hp]
        have hRest : MaskZip (fun id => hasId (collectAncestors (r :: rest) target) id) leafId cost rest rest := by
          have hAux : ∀ (l : List TokenRec), (∀ x, x ∈ l → x.id < r.id) →
              MaskZip (fun id => hasId (collectAncestors (r :: rest) target) id) leafId cost l l := by
            intro l hl
            induction l with
            | nil => exact .nil
            | cons a as iha =>
              have hlt : a.id < r.id := hl a (List.Mem.head as)
              have hne : r.id ≠ a.id := fun heq => Nat.lt_irrefl a.id (heq ▸ hlt)
              have hNo : hasId (collectAncestors (r :: rest) target) a.id = false := by
                rw [hCol]; unfold hasId; rw [iteNeg hne]; rfl
              have hc := MaskZip.cons (hit := fun id => hasId (collectAncestors (r :: rest) target) id)
                (leafId := leafId) (cost := cost) (r := a)
                (iha (fun x hx => hl x (List.Mem.tail a hx)))
              have hDeb : debitOne (hasId (collectAncestors (r :: rest) target) a.id)
                  (if a.id = leafId then true else false) cost a = a := by
                unfold debitOne; exact ifBoolFalse hNo
              rw [hDeb] at hc; exact hc
          exact hAux rest (fun x hx => allBelow_mem_lt hDescRest hx)
        have hc := MaskZip.cons (hit := fun id => hasId (collectAncestors (r :: rest) target) id)
          (leafId := leafId) (cost := cost) (r := r) hRest
        have hDeb : debitOne (hasId (collectAncestors (r :: rest) target) r.id)
            (if r.id = leafId then true else false) cost r =
            { r with
              totalUses := r.totalUses + 1
              totalCost := r.totalCost + cost
              selfUses := if r.id = leafId then r.selfUses + 1 else r.selfUses
              selfCost := if r.id = leafId then r.selfCost + cost else r.selfCost } := by
          unfold debitOne; rw [ifBoolTrue hHead]
          cases Nat.decEq r.id leafId with
          | isTrue h =>
            have ht1 : (if r.id = leafId then true else false) = true := itePos h
            rw [ht1, itePos h, itePos h, ifBoolTrue rfl, ifBoolTrue rfl]
          | isFalse h =>
            have hf1 : (if r.id = leafId then true else false) = false := iteNeg h
            rw [hf1, iteNeg h, iteNeg h, ifBoolFalse rfl, ifBoolFalse rfl]
        rw [hDeb] at hc; dsimp only; rw [← hp]; exact hc
      | some pid =>
        have hCol : collectAncestors (r :: rest) target = r :: collectAncestors rest pid := by
          change (if r.id = target then match r.parent with
              | none => [r]
              | some pid => r :: collectAncestors rest pid
            else collectAncestors rest target) = r :: collectAncestors rest pid
          rw [itePos hrt, hp]
        have hSub : MaskZip (fun id => hasId (collectAncestors rest pid) id) leafId cost
            rest (debitAncestors rest pid cost leafId) := ih hDescRest
        have hSub' := hSub.retarget (hit2 := fun id => hasId (collectAncestors (r :: rest) target) id)
          (fun a ha => by
            have hlt : a.id < r.id := allBelow_mem_lt hDescRest ha
            have hne : r.id ≠ a.id := fun heq => Nat.lt_irrefl a.id (heq ▸ hlt)
            rw [hCol]; dsimp only
            have hStepCol : hasId (r :: collectAncestors rest pid) a.id =
                hasId (collectAncestors rest pid) a.id := by
              change (if r.id = a.id then true else hasId (collectAncestors rest pid) a.id) =
                hasId (collectAncestors rest pid) a.id
              rw [iteNeg hne]
            exact hStepCol.symm)
        have hc := MaskZip.cons (hit := fun id => hasId (collectAncestors (r :: rest) target) id)
          (leafId := leafId) (cost := cost) (r := r) hSub'
        have hDeb : debitOne (hasId (collectAncestors (r :: rest) target) r.id)
            (if r.id = leafId then true else false) cost r =
            { r with
              totalUses := r.totalUses + 1
              totalCost := r.totalCost + cost
              selfUses := if r.id = leafId then r.selfUses + 1 else r.selfUses
              selfCost := if r.id = leafId then r.selfCost + cost else r.selfCost } := by
          unfold debitOne; rw [ifBoolTrue hHead]
          cases Nat.decEq r.id leafId with
          | isTrue h =>
            have ht1 : (if r.id = leafId then true else false) = true := itePos h
            rw [ht1, itePos h, itePos h, ifBoolTrue rfl, ifBoolTrue rfl]
          | isFalse h =>
            have hf1 : (if r.id = leafId then true else false) = false := iteNeg h
            rw [hf1, iteNeg h, iteNeg h, ifBoolFalse rfl, ifBoolFalse rfl]
        rw [hDeb] at hc; dsimp only; rw [← hp]; exact hc
    | isFalse hrt =>
      rw [iteNeg hrt]
      have hCol : collectAncestors (r :: rest) target = collectAncestors rest target := by
        change (if r.id = target then match r.parent with
            | none => [r]
            | some pid => r :: collectAncestors rest pid
          else collectAncestors rest target) = collectAncestors rest target
        rw [iteNeg hrt]
      have hNo : hasId (collectAncestors (r :: rest) target) r.id = false := by
        rw [hCol]
        cases hHas : hasId (collectAncestors rest target) r.id with
        | false => rfl
        | true =>
          have ⟨y, hy, hyid⟩ := hasId_iff_mem.mp hHas
          have hylt : y.id < r.id := allBelow_mem_lt hDescRest (collectAncestors_mem_subset hy)
          exact absurd (hyid ▸ hylt) (Nat.lt_irrefl r.id)
      have hSub : MaskZip (fun id => hasId (collectAncestors rest target) id) leafId cost
          rest (debitAncestors rest target cost leafId) := ih hDescRest
      have hSub' := hSub.retarget (hit2 := fun id => hasId (collectAncestors (r :: rest) target) id)
        (fun _ _ => by rw [hCol])
      have hc := MaskZip.cons (hit := fun id => hasId (collectAncestors (r :: rest) target) id)
        (leafId := leafId) (cost := cost) (r := r) hSub'
      have hDeb : debitOne (hasId (collectAncestors (r :: rest) target) r.id)
          (if r.id = leafId then true else false) cost r = r := by
        unfold debitOne; exact ifBoolFalse hNo
      rw [hDeb] at hc; exact hc

theorem debitAncestors_skeleton {b : Nat} {ts : List TokenRec} {target cost leafId : Nat}
    (hDesc : allBelow b ts) :
    SameSkeleton ts (debitAncestors ts target cost leafId) :=
  (debitAncestors_maskZip (target := target) (leafId := leafId) (cost := cost) hDesc).sameSkeleton

private def findBool (xs : List TokenRec) (id : Nat) : Bool :=
  match findToken xs id with
  | some _ => true
  | none => false

theorem MaskZip.foldDescendantUsesCost
    {full full' : List TokenRec} (hSk : SameSkeleton full full')
    {leafId cost ancId : Nat} {xs ys : List TokenRec} {b0 : Nat}
    (hDesc : allBelow b0 xs)
    (hz : MaskZip (fun id => hasId (collectAncestors full leafId) id) leafId cost xs ys) :
    descendantSelfUses full' ancId ys =
      descendantSelfUses full ancId xs +
        (if hasId (collectAncestors full leafId) leafId &&
            hasId (collectAncestors full leafId) ancId &&
            findBool xs leafId
         then 1 else 0) ∧
    descendantSelfCost full' ancId ys =
      descendantSelfCost full ancId xs +
        (if hasId (collectAncestors full leafId) leafId &&
            hasId (collectAncestors full leafId) ancId &&
            findBool xs leafId
         then cost else 0) := by
  induction hz generalizing b0 with
  | nil =>
    have hFB : findBool [] leafId = false := rfl
    have hAnd : (hasId (collectAncestors full leafId) leafId &&
        hasId (collectAncestors full leafId) ancId && false) = false := by
      cases hasId (collectAncestors full leafId) leafId <;>
      cases hasId (collectAncestors full leafId) ancId <;> rfl
    rw [hFB, hAnd]
    constructor <;> rfl
  | @cons r xs' ys' _ ih =>
    have hIH := ih hDesc.2
    have hAncEq : hasId (collectAncestors full' r.id) ancId = hasId (collectAncestors full r.id) ancId :=
      (hSk.collectAncestors_hasId).symm
    have hIdSame :
        (debitOne (hasId (collectAncestors full leafId) r.id)
                  (if r.id = leafId then true else false) cost r).id = r.id :=
      debitOne_id _ _ _ _
    unfold descendantSelfUses descendantSelfCost
    rw [hIdSame, hAncEq, hIH.1, hIH.2]
    cases Nat.decEq r.id leafId with
    | isTrue hrl =>
      have hFBHead : findBool (r :: xs') leafId = true := by
        unfold findBool findToken; rw [itePos hrl]
      have hFBTail : findBool xs' leafId = false := by
        unfold findBool; rw [findToken_none_of_ge hDesc.2 (hrl ▸ Nat.le_refl r.id)]
      have hAndTail : (hasId (collectAncestors full leafId) leafId &&
          hasId (collectAncestors full leafId) ancId && findBool xs' leafId) = false := by
        rw [hFBTail]
        cases hasId (collectAncestors full leafId) leafId <;>
        cases hasId (collectAncestors full leafId) ancId <;> rfl
      rw [hFBHead, hAndTail, hrl]
      cases hHit : hasId (collectAncestors full leafId) leafId with
      | false =>
        cases hAnc : hasId (collectAncestors full leafId) ancId with
        | false => constructor <;> rfl
        | true => constructor <;> rfl
      | true =>
        cases hAnc : hasId (collectAncestors full leafId) ancId with
        | false => constructor <;> rfl
        | true =>
          constructor
          case left =>
            dsimp only [debitOne]
            have ht1 : (if leafId = leafId then true else false) = true := itePos rfl
            rw [ifBoolTrue rfl, ht1, ifBoolTrue rfl]
            change r.selfUses + 1 + (descendantSelfUses full ancId xs' + 0) =
                   r.selfUses + descendantSelfUses full ancId xs' + 1
            rw [natAddOneRightComm, Nat.add_zero (descendantSelfUses full ancId xs')]
          case right =>
            dsimp only [debitOne]
            have ht1 : (if leafId = leafId then true else false) = true := itePos rfl
            rw [ifBoolTrue rfl, ht1, ifBoolTrue rfl]
            change r.selfCost + cost + (descendantSelfCost full ancId xs' + 0) =
                   r.selfCost + descendantSelfCost full ancId xs' + cost
            rw [natAddCostRightComm, Nat.add_zero (descendantSelfCost full ancId xs')]
    | isFalse hrl =>
      have hFBHead : findBool (r :: xs') leafId = findBool xs' leafId := by
        change (match if r.id = leafId then some r else findToken xs' leafId with
          | some _ => true | none => false) = findBool xs' leafId
        rw [iteNeg hrl]; rfl
      rw [hFBHead]
      have hSelfU :
          (debitOne (hasId (collectAncestors full leafId) r.id)
                    (if r.id = leafId then true else false) cost r).selfUses = r.selfUses := by
        have hif : (if r.id = leafId then true else false) = false := iteNeg hrl
        rw [hif]; exact debitOne_selfUses_nonleaf _ _ _
      have hSelfC :
          (debitOne (hasId (collectAncestors full leafId) r.id)
                    (if r.id = leafId then true else false) cost r).selfCost = r.selfCost := by
        have hif : (if r.id = leafId then true else false) = false := iteNeg hrl
        rw [hif]; exact debitOne_selfCost_nonleaf _ _ _
      rw [hSelfU, hSelfC]
      exact ⟨(Nat.add_assoc _ _ _).symm, (Nat.add_assoc _ _ _).symm⟩

theorem debitAncestors_find_eq {b : Nat} {ts : List TokenRec} {target cost leafId id : Nat}
    (hDesc : allBelow b ts) :
    findToken (debitAncestors ts target cost leafId) id =
      (findToken ts id).map (fun r =>
        debitOne (hasId (collectAncestors ts target) r.id)
                 (if r.id = leafId then true else false) cost r) := by
  have hz := debitAncestors_maskZip (target := target) (leafId := leafId) (cost := cost) hDesc
  have hAux : ∀ {hit : Nat → Bool} {xs ys : List TokenRec},
      MaskZip hit leafId cost xs ys →
      findToken ys id = (findToken xs id).map (fun r =>
        debitOne (hit r.id) (if r.id = leafId then true else false) cost r) := by
    intro hit xs ys h
    induction h with
    | nil => rfl
    | @cons r _ _ _ ih =>
      unfold findToken
      rw [debitOne_id]
      cases Nat.decEq r.id id with
      | isTrue hrid => rw [itePos hrid, itePos hrid]; rfl
      | isFalse hrid => rw [iteNeg hrid, iteNeg hrid]; exact ih
  exact hAux hz

theorem debitAncestors_mem_rel {b : Nat} {ts : List TokenRec} {target cost leafId : Nat}
    (hDesc : allBelow b ts) {r' : TokenRec} (hm : r' ∈ debitAncestors ts target cost leafId) :
    Exists fun r => r ∈ ts ∧
      r' = debitOne (hasId (collectAncestors ts target) r.id)
                    (if r.id = leafId then true else false) cost r := by
  have hz := debitAncestors_maskZip (target := target) (leafId := leafId) (cost := cost) hDesc
  have hAux : ∀ {hit : Nat → Bool} {xs ys : List TokenRec},
      MaskZip hit leafId cost xs ys → ∀ {y}, y ∈ ys →
        Exists fun x => x ∈ xs ∧ y = debitOne (hit x.id) (if x.id = leafId then true else false) cost x := by
    intro hit xs ys h
    induction h with
    | nil => intro _ hm'; cases hm'
    | @cons r xs' _ _ ih =>
      intro y hm'
      cases hm' with
      | head _ => exact ⟨r, List.Mem.head xs', rfl⟩
      | tail _ htl =>
        have ⟨x, hx, heq⟩ := ih htl
        exact ⟨x, List.Mem.tail r hx, heq⟩
  exact hAux hz hm

private theorem revokeOne_id (flag : Bool) (r : TokenRec) :
    (if flag then { r with revoked := true } else r).id = r.id := by
  cases flag <;> rfl

private theorem revokeOne_parent (flag : Bool) (r : TokenRec) :
    (if flag then { r with revoked := true } else r).parent = r.parent := by
  cases flag <;> rfl

private theorem revokeOne_spec (flag : Bool) (r : TokenRec) :
    (if flag then { r with revoked := true } else r).spec = r.spec := by
  cases flag <;> rfl

private theorem revokeOne_totalUses (flag : Bool) (r : TokenRec) :
    (if flag then { r with revoked := true } else r).totalUses = r.totalUses := by
  cases flag <;> rfl

private theorem revokeOne_totalCost (flag : Bool) (r : TokenRec) :
    (if flag then { r with revoked := true } else r).totalCost = r.totalCost := by
  cases flag <;> rfl

private theorem revokeOne_selfUses (flag : Bool) (r : TokenRec) :
    (if flag then { r with revoked := true } else r).selfUses = r.selfUses := by
  cases flag <;> rfl

private theorem revokeOne_selfCost (flag : Bool) (r : TokenRec) :
    (if flag then { r with revoked := true } else r).selfCost = r.selfCost := by
  cases flag <;> rfl

theorem revokeSubtree_skeleton (full : List TokenRec) (target : Nat) (ts : List TokenRec) :
    SameSkeleton ts (revokeSubtree full target ts) := by
  induction ts with
  | nil => exact .nil
  | cons _ _ ih =>
    unfold revokeSubtree
    exact .cons (revokeOne_id _ _).symm (revokeOne_parent _ _).symm ih

theorem revokeSubtree_mem_rel (full : List TokenRec) (target : Nat) (ts : List TokenRec)
    {r' : TokenRec} (hm : r' ∈ revokeSubtree full target ts) :
    Exists fun r => r ∈ ts ∧
      r' = if hasId (collectAncestors full r.id) target then { r with revoked := true } else r := by
  induction ts with
  | nil => cases hm
  | cons r rest ih =>
    unfold revokeSubtree at hm
    cases hm with
    | head _ => exact ⟨r, List.Mem.head rest, rfl⟩
    | tail _ htl =>
      have ⟨x, hx, heq⟩ := ih htl
      exact ⟨x, List.Mem.tail r hx, heq⟩

theorem revokeSubtree_find (full : List TokenRec) (target : Nat) (ts : List TokenRec) (id : Nat) :
    findToken (revokeSubtree full target ts) id =
      (findToken ts id).map (fun r =>
        if hasId (collectAncestors full r.id) target then { r with revoked := true } else r) := by
  induction ts with
  | nil => rfl
  | cons r _ ih =>
    unfold revokeSubtree findToken
    rw [revokeOne_id]
    cases Nat.decEq r.id id with
    | isTrue hrid => rw [itePos hrid, itePos hrid]; rfl
    | isFalse hrid => rw [iteNeg hrid, iteNeg hrid]; exact ih

theorem revokeSubtree_descendantSelfUses (full full' : List TokenRec) (target ancId : Nat)
    (hSk : SameSkeleton full full') (ts : List TokenRec) :
    descendantSelfUses full' ancId (revokeSubtree full target ts) =
      descendantSelfUses full ancId ts := by
  induction ts with
  | nil => rfl
  | cons r _ ih =>
    unfold revokeSubtree descendantSelfUses
    rw [revokeOne_id, revokeOne_selfUses, (hSk.collectAncestors_hasId).symm, ih]

theorem revokeSubtree_descendantSelfCost (full full' : List TokenRec) (target ancId : Nat)
    (hSk : SameSkeleton full full') (ts : List TokenRec) :
    descendantSelfCost full' ancId (revokeSubtree full target ts) =
      descendantSelfCost full ancId ts := by
  induction ts with
  | nil => rfl
  | cons r _ ih =>
    unfold revokeSubtree descendantSelfCost
    rw [revokeOne_id, revokeOne_selfCost, (hSk.collectAncestors_hasId).symm, ih]

/-! ## 7. Per-Operation Well-Formedness Preservation -/

theorem mintPreservesWf {s : BrokerState} {spec : CapSpec} {res : BrokerResult} {t : BrokerState}
    (hwf : BrokerWF s) (hStep : mintStep s spec = (res, t)) : BrokerWF t := by
  unfold mintStep at hStep
  cases Nat.decEq spec.maxUses 0 with
  | isTrue hZero => rw [itePos hZero] at hStep; injection hStep with _ ht; subst ht; exact hwf
  | isFalse hZero =>
    rw [iteNeg hZero] at hStep
    cases Nat.decLe spec.expiresAt s.now with
    | isTrue hExp => rw [itePos hExp] at hStep; injection hStep with _ ht; subst ht; exact hwf
    | isFalse hExp =>
      rw [iteNeg hExp] at hStep
      injection hStep with _ ht; subst ht
      let fresh : TokenRec := {
        id := s.nextId, parent := none, spec := spec,
        totalUses := 0, totalCost := 0, selfUses := 0, selfCost := 0, revoked := false
      }
      have hDesc : allBelow (s.nextId + 1) (fresh :: s.tokens) :=
        ⟨Nat.lt_succ_self s.nextId, hwf.idsDesc⟩
      have hLin : lineageWF (fresh :: s.tokens) :=
        ⟨fun _ hp => (by cases hp), hwf.lineage⟩
      exact {
        idsDesc := hDesc
        lineage := hLin
        edgeRefines := by
          intro r pid p hm hp hf
          cases hm with
          | head _ => cases hp
          | tail _ htl =>
            have hplt := (lineageWF_parent_lt hwf.idsDesc hwf.lineage htl hp).1
            have hpidlt : pid < s.nextId := Nat.lt_trans hplt (allBelow_mem_lt hwf.idsDesc htl)
            have hne : s.nextId ≠ pid := fun heq => Nat.lt_irrefl pid (heq ▸ hpidlt)
            unfold findToken at hf; rw [iteNeg hne] at hf
            exact hwf.edgeRefines r pid p htl hp hf
        usesPos := by
          intro r hm
          cases hm with
          | head _ => exact natPosOfNeZero hZero
          | tail _ htl => exact hwf.usesPos r htl
        usesBound := by
          intro r hm
          cases hm with
          | head _ => exact Nat.zero_le _
          | tail _ htl => exact hwf.usesBound r htl
        costBound := by
          intro r hm
          cases hm with
          | head _ =>
            cases spec.maxCost with
            | none => trivial
            | some _ => exact Nat.zero_le _
          | tail _ htl => exact hwf.costBound r htl
        usesAccounted := by
          intro r hm
          cases hm with
          | head _ => exact (descendantSelfUses_fresh_self hDesc rfl).symm
          | tail _ htl => exact (hwf.usesAccounted r htl).trans (descendantSelfUses_cons_fresh hDesc rfl).symm
        costAccounted := by
          intro r hm
          cases hm with
          | head _ => exact (descendantSelfCost_fresh_self hDesc rfl).symm
          | tail _ htl => exact (hwf.costAccounted r htl).trans (descendantSelfCost_cons_fresh hDesc rfl).symm
      }

theorem attenuate_preserves_wf {s : BrokerState} {pid : Nat} {childSpec : CapSpec}
    {res : BrokerResult} {t : BrokerState}
    (hwf : BrokerWF s) (hStep : attenuateStep s pid childSpec = (res, t)) : BrokerWF t := by
  unfold attenuateStep at hStep
  cases Nat.decEq childSpec.maxUses 0 with
  | isTrue hZero => rw [itePos hZero] at hStep; injection hStep with _ ht; subst ht; exact hwf
  | isFalse hZero =>
    rw [iteNeg hZero] at hStep
    cases Nat.decLe childSpec.expiresAt s.now with
    | isTrue hExp => rw [itePos hExp] at hStep; injection hStep with _ ht; subst ht; exact hwf
    | isFalse hExp =>
      rw [iteNeg hExp] at hStep
      cases hChain : collectAncestors s.tokens pid with
      | nil =>
        rw [hChain] at hStep; injection hStep with _ ht; subst ht; exact hwf
      | cons ch chs =>
        rw [hChain] at hStep; dsimp only at hStep
        cases hRev : anyRevoked (ch :: chs) with
        | true => rw [ifBoolTrue hRev] at hStep; injection hStep with _ ht; subst ht; exact hwf
        | false =>
          rw [ifBoolFalse hRev] at hStep
          cases hEx : anyExpired s.now (ch :: chs) with
          | true => rw [ifBoolTrue hEx] at hStep; injection hStep with _ ht; subst ht; exact hwf
          | false =>
            rw [ifBoolFalse hEx] at hStep
            cases hExh : anyExhausted (ch :: chs) with
            | true => rw [ifBoolTrue hExh] at hStep; injection hStep with _ ht; subst ht; exact hwf
            | false =>
              rw [ifBoolFalse hExh] at hStep
              cases hRef : allSpecRefinesRemaining childSpec (ch :: chs) with
              | false =>
                rw [hRef] at hStep; injection hStep with _ ht; subst ht; exact hwf
              | true =>
                rw [hRef] at hStep
                injection hStep with _ ht; subst ht
                have hChMem : ch ∈ collectAncestors s.tokens pid := hChain ▸ List.Mem.head chs
                have ⟨hFindCh, _⟩ := collectAncestors_mem_iff_find hwf.idsDesc hwf.lineage hChMem
                have hPidEq : ch.id = pid := by
                  cases hFp : findToken s.tokens pid with
                  | none => rw [collectAncestors_nil_of_none hFp] at hChain; cases hChain
                  | some pr =>
                    have ⟨_, hEq⟩ := collectAncestors_nonempty_of_some hFp
                    rw [hChain] at hEq; injection hEq with hpr
                    subst hpr; exact (findToken_spec hFp).1
                have hFindPid : findToken s.tokens pid = some ch := hPidEq ▸ hFindCh
                have hPidLt : pid < s.nextId :=
                  hPidEq ▸ allBelow_mem_lt hwf.idsDesc (findToken_spec hFindCh).2
                let fresh : TokenRec := {
                  id := s.nextId, parent := some pid, spec := childSpec,
                  totalUses := 0, totalCost := 0, selfUses := 0, selfCost := 0, revoked := false
                }
                have hDesc : allBelow (s.nextId + 1) (fresh :: s.tokens) :=
                  ⟨Nat.lt_succ_self s.nextId, hwf.idsDesc⟩
                have hLin : lineageWF (fresh :: s.tokens) :=
                  ⟨fun p hp => by injection hp with hp'; subst hp'; exact ⟨hPidLt, ch, hFindPid⟩,
                   hwf.lineage⟩
                exact {
                  idsDesc := hDesc
                  lineage := hLin
                  edgeRefines := by
                    intro r p0 prec hm hp hf
                    cases hm with
                    | head _ =>
                      injection hp with hp'; subst hp'
                      have hne : s.nextId ≠ pid := fun heq => Nat.lt_irrefl pid (heq ▸ hPidLt)
                      unfold findToken at hf; rw [iteNeg hne] at hf
                      have hEqP : ch = prec := by
                        have hs : some ch = some prec := hFindPid.symm.trans hf
                        injection hs
                      subst hEqP
                      exact specRefinesRemaining_implies_static (allSpecRefinesRemaining_mem hRef (List.Mem.head chs))
                    | tail _ htl =>
                      have hplt := (lineageWF_parent_lt hwf.idsDesc hwf.lineage htl hp).1
                      have hp0lt : p0 < s.nextId := Nat.lt_trans hplt (allBelow_mem_lt hwf.idsDesc htl)
                      have hne : s.nextId ≠ p0 := fun heq => Nat.lt_irrefl p0 (heq ▸ hp0lt)
                      unfold findToken at hf; rw [iteNeg hne] at hf
                      exact hwf.edgeRefines r p0 prec htl hp hf
                  usesPos := by
                    intro r hm
                    cases hm with
                    | head _ => exact natPosOfNeZero hZero
                    | tail _ htl => exact hwf.usesPos r htl
                  usesBound := by
                    intro r hm
                    cases hm with
                    | head _ => exact Nat.zero_le _
                    | tail _ htl => exact hwf.usesBound r htl
                  costBound := by
                    intro r hm
                    cases hm with
                    | head _ =>
                      cases childSpec.maxCost with
                      | none => trivial
                      | some _ => exact Nat.zero_le _
                    | tail _ htl => exact hwf.costBound r htl
                  usesAccounted := by
                    intro r hm
                    cases hm with
                    | head _ => exact (descendantSelfUses_fresh_self hDesc rfl).symm
                    | tail _ htl => exact (hwf.usesAccounted r htl).trans (descendantSelfUses_cons_fresh hDesc rfl).symm
                  costAccounted := by
                    intro r hm
                    cases hm with
                    | head _ => exact (descendantSelfCost_fresh_self hDesc rfl).symm
                    | tail _ htl => exact (hwf.costAccounted r htl).trans (descendantSelfCost_cons_fresh hDesc rfl).symm
                }

theorem invoke_preserves_wf {s : BrokerState} {tid : Nat} {req : Request}
    {cost : Nat} {confirmed : Bool} {res : BrokerResult} {t : BrokerState}
    (hwf : BrokerWF s) (hStep : invokeStep s tid req cost confirmed = (res, t)) : BrokerWF t := by
  unfold invokeStep at hStep
  cases hChain : collectAncestors s.tokens tid with
  | nil =>
    rw [hChain] at hStep; injection hStep with _ ht; subst ht; exact hwf
  | cons ch chs =>
    rw [hChain] at hStep; dsimp only at hStep
    cases hRev : anyRevoked (ch :: chs) with
    | true => rw [ifBoolTrue hRev] at hStep; injection hStep with _ ht; subst ht; exact hwf
    | false =>
      rw [ifBoolFalse hRev] at hStep
      cases hExp : anyExpired s.now (ch :: chs) with
      | true => rw [ifBoolTrue hExp] at hStep; injection hStep with _ ht; subst ht; exact hwf
      | false =>
        rw [ifBoolFalse hExp] at hStep
        cases hConf : (anyRequireConfirm (ch :: chs) && !confirmed) with
        | true => rw [ifBoolTrue hConf] at hStep; injection hStep with _ ht; subst ht; exact hwf
        | false =>
          rw [ifBoolFalse hConf] at hStep
          cases hSc : allScopeOk req (ch :: chs) with
          | false => rw [hSc] at hStep; injection hStep with _ ht; subst ht; exact hwf
          | true =>
            rw [hSc] at hStep
            cases hExh : anyExhausted (ch :: chs) with
            | true => rw [ifBoolTrue hExh] at hStep; injection hStep with _ ht; subst ht; exact hwf
            | false =>
              rw [ifBoolFalse hExh] at hStep
              cases hBud : anyBudgetExceeded cost (ch :: chs) with
              | true => rw [ifBoolTrue hBud] at hStep; injection hStep with _ ht; subst ht; exact hwf
              | false =>
                rw [ifBoolFalse hBud] at hStep
                injection hStep with _ ht; subst ht
                let ts' := debitAncestors s.tokens tid cost tid
                have hSk : SameSkeleton s.tokens ts' := debitAncestors_skeleton hwf.idsDesc
                have hDesc' : allBelow s.nextId ts' := hSk.allBelow hwf.idsDesc
                have hLin' : lineageWF ts' := hSk.lineageWF hwf.lineage
                have hNotExh : ∀ r, r ∈ collectAncestors s.tokens tid → r.totalUses < r.spec.maxUses := by
                  intro r hm
                  rw [hChain] at hm
                  cases Nat.decLt r.totalUses r.spec.maxUses with
                  | isTrue h => exact h
                  | isFalse h =>
                    exact Bool.noConfusion (hExh.symm.trans (anyExhausted_iff.mpr ⟨r, hm, Nat.le_of_not_lt h⟩))
                have hBudOk : ∀ r, r ∈ collectAncestors s.tokens tid →
                    costWithinCap (r.totalCost + cost) r.spec.maxCost := by
                  intro r hm
                  rw [hChain] at hm
                  cases cap : r.spec.maxCost with
                  | none => trivial
                  | some limit =>
                    cases Nat.decLe (r.totalCost + cost) limit with
                    | isTrue h => exact h
                    | isFalse h =>
                      exact Bool.noConfusion (hBud.symm.trans (anyBudgetExceeded_iff.mpr ⟨r, hm, by rw [cap]; exact h⟩))
                have hTidFind : Exists fun r => findToken s.tokens tid = some r := by
                  cases hF : findToken s.tokens tid with
                  | none => rw [collectAncestors_nil_of_none hF] at hChain; cases hChain
                  | some r => exact ⟨r, rfl⟩
                have hTidHit : hasId (collectAncestors s.tokens tid) tid = true :=
                  (hasId_collectAncestors_iff_find hwf.idsDesc hwf.lineage).mpr ⟨hTidFind, .refl tid⟩
                exact {
                  idsDesc := hDesc'
                  lineage := hLin'
                  edgeRefines := by
                    intro r' p0 p' hm' hp' hf'
                    have ⟨r, hrm, hreq⟩ := debitAncestors_mem_rel hwf.idsDesc hm'
                    have hSpecEq : r'.spec = r.spec := hreq ▸ debitOne_spec _ _ _ _
                    have hParEq : r'.parent = r.parent := hreq ▸ debitOne_parent _ _ _ _
                    rw [debitAncestors_find_eq hwf.idsDesc] at hf'
                    cases hFp : findToken s.tokens p0 with
                    | none => rw [hFp] at hf'; cases hf'
                    | some p =>
                      rw [hFp] at hf'
                      injection hf' with hpEq
                      have hPSpecEq : p'.spec = p.spec := hpEq ▸ debitOne_spec _ _ _ _
                      rw [hSpecEq, hPSpecEq]
                      exact hwf.edgeRefines r p0 p hrm (hParEq.symm.trans hp') hFp
                  usesPos := by
                    intro r' hm'
                    have ⟨r, hrm, hreq⟩ := debitAncestors_mem_rel hwf.idsDesc hm'
                    rw [hreq, debitOne_spec]; exact hwf.usesPos r hrm
                  usesBound := by
                    intro r' hm'
                    have ⟨r, hrm, hreq⟩ := debitAncestors_mem_rel hwf.idsDesc hm'
                    cases hh : hasId (collectAncestors s.tokens tid) r.id with
                    | false =>
                      rw [hreq]; unfold debitOne; rw [hh]; exact hwf.usesBound r hrm
                    | true =>
                      rw [hreq]; unfold debitOne; rw [hh]
                      have ⟨rm, hrmChain, hrmId⟩ := hasId_iff_mem.mp hh
                      have hEq : r = rm :=
                        findToken_eq_of_mem hwf.idsDesc hrm (collectAncestors_mem_subset hrmChain) hrmId.symm
                      exact Nat.succ_le_of_lt (hEq ▸ hNotExh rm hrmChain)
                  costBound := by
                    intro r' hm'
                    have ⟨r, hrm, hreq⟩ := debitAncestors_mem_rel hwf.idsDesc hm'
                    cases hh : hasId (collectAncestors s.tokens tid) r.id with
                    | false =>
                      rw [hreq]; unfold debitOne; rw [hh]; exact hwf.costBound r hrm
                    | true =>
                      rw [hreq]; unfold debitOne; rw [hh]
                      have ⟨rm, hrmChain, hrmId⟩ := hasId_iff_mem.mp hh
                      have hEq : r = rm :=
                        findToken_eq_of_mem hwf.idsDesc hrm (collectAncestors_mem_subset hrmChain) hrmId.symm
                      exact hEq ▸ hBudOk rm hrmChain
                  usesAccounted := by
                    intro r' hm'
                    have ⟨r, hrm, hreq⟩ := debitAncestors_mem_rel hwf.idsDesc hm'
                    have hIdEq : r'.id = r.id := hreq ▸ debitOne_id _ _ _ _
                    have hz := debitAncestors_maskZip (target := tid) (leafId := tid) (cost := cost) hwf.idsDesc
                    have hFold := (hz.foldDescendantUsesCost hSk (ancId := r.id) hwf.idsDesc).1
                    match hTidFind with
                    | ⟨tr, htr⟩ =>
                      rw [hIdEq, hFold]
                      have hFB : findBool s.tokens tid = true := by unfold findBool; rw [htr]
                      rw [hTidHit, hFB]
                      cases hh : hasId (collectAncestors s.tokens tid) r.id with
                      | false =>
                        rw [hreq]; unfold debitOne; rw [ifBoolFalse hh, hwf.usesAccounted r hrm]
                        exact (Nat.add_zero _).symm
                      | true =>
                        rw [hreq]; unfold debitOne; rw [ifBoolTrue hh, hwf.usesAccounted r hrm]; rfl
                  costAccounted := by
                    intro r' hm'
                    have ⟨r, hrm, hreq⟩ := debitAncestors_mem_rel hwf.idsDesc hm'
                    have hIdEq : r'.id = r.id := hreq ▸ debitOne_id _ _ _ _
                    have hz := debitAncestors_maskZip (target := tid) (leafId := tid) (cost := cost) hwf.idsDesc
                    have hFold := (hz.foldDescendantUsesCost hSk (ancId := r.id) hwf.idsDesc).2
                    match hTidFind with
                    | ⟨tr, htr⟩ =>
                      rw [hIdEq, hFold]
                      have hFB : findBool s.tokens tid = true := by unfold findBool; rw [htr]
                      rw [hTidHit, hFB]
                      cases hh : hasId (collectAncestors s.tokens tid) r.id with
                      | false =>
                        rw [hreq]; unfold debitOne; rw [ifBoolFalse hh, hwf.costAccounted r hrm]
                        exact (Nat.add_zero _).symm
                      | true =>
                        rw [hreq]; unfold debitOne; rw [ifBoolTrue hh, hwf.costAccounted r hrm]; rfl
                }

theorem revoke_preserves_wf {s : BrokerState} {tid : Nat} {res : BrokerResult} {t : BrokerState}
    (hwf : BrokerWF s) (hStep : revokeStep s tid = (res, t)) : BrokerWF t := by
  unfold revokeStep at hStep
  injection hStep with _ ht; subst ht
  let ts' := revokeSubtree s.tokens tid s.tokens
  have hSk : SameSkeleton s.tokens ts' := revokeSubtree_skeleton s.tokens tid s.tokens
  exact {
    idsDesc := hSk.allBelow hwf.idsDesc
    lineage := hSk.lineageWF hwf.lineage
    edgeRefines := by
      intro r' p0 p' hm' hp' hf'
      have ⟨r, hrm, hreq⟩ := revokeSubtree_mem_rel s.tokens tid s.tokens hm'
      have hSpecEq : r'.spec = r.spec := hreq ▸ revokeOne_spec _ _
      have hParEq : r'.parent = r.parent := hreq ▸ revokeOne_parent _ _
      rw [revokeSubtree_find] at hf'
      cases hFp : findToken s.tokens p0 with
      | none => rw [hFp] at hf'; cases hf'
      | some p =>
        rw [hFp] at hf'
        injection hf' with hpEq
        have hPSpecEq : p'.spec = p.spec := hpEq ▸ revokeOne_spec _ _
        rw [hSpecEq, hPSpecEq]
        exact hwf.edgeRefines r p0 p hrm (hParEq.symm.trans hp') hFp
    usesPos := by
      intro r' hm'
      have ⟨r, hrm, hreq⟩ := revokeSubtree_mem_rel s.tokens tid s.tokens hm'
      rw [hreq, revokeOne_spec]; exact hwf.usesPos r hrm
    usesBound := by
      intro r' hm'
      have ⟨r, hrm, hreq⟩ := revokeSubtree_mem_rel s.tokens tid s.tokens hm'
      rw [hreq, revokeOne_totalUses, revokeOne_spec]; exact hwf.usesBound r hrm
    costBound := by
      intro r' hm'
      have ⟨r, hrm, hreq⟩ := revokeSubtree_mem_rel s.tokens tid s.tokens hm'
      rw [hreq, revokeOne_totalCost, revokeOne_spec]; exact hwf.costBound r hrm
    usesAccounted := by
      intro r' hm'
      have ⟨r, hrm, hreq⟩ := revokeSubtree_mem_rel s.tokens tid s.tokens hm'
      rw [hreq, revokeOne_totalUses, revokeOne_id,
        revokeSubtree_descendantSelfUses s.tokens ts' tid r.id hSk s.tokens]
      exact hwf.usesAccounted r hrm
    costAccounted := by
      intro r' hm'
      have ⟨r, hrm, hreq⟩ := revokeSubtree_mem_rel s.tokens tid s.tokens hm'
      rw [hreq, revokeOne_totalCost, revokeOne_id,
        revokeSubtree_descendantSelfCost s.tokens ts' tid r.id hSk s.tokens]
      exact hwf.costAccounted r hrm
  }

theorem tickPreservesWf {s : BrokerState} {delta : Nat} {res : BrokerResult} {t : BrokerState}
    (hwf : BrokerWF s) (hStep : tickStep s delta = (res, t)) : BrokerWF t := by
  unfold tickStep at hStep
  injection hStep with _ ht; subst ht
  exact ⟨hwf.idsDesc, hwf.lineage, hwf.edgeRefines, hwf.usesPos, hwf.usesBound,
    hwf.costBound, hwf.usesAccounted, hwf.costAccounted⟩

theorem brokerWF_invariant : Invariant brokerProcess BrokerWF := by
  intro s a t hStep hwf
  cases a with
  | mint spec =>
    exact mintPreservesWf hwf (eqPairOfSndEq hStep)
  | attenuate pid spec =>
    exact attenuate_preserves_wf hwf (eqPairOfSndEq hStep)
  | invoke tid req cost conf =>
    exact invoke_preserves_wf hwf (eqPairOfSndEq hStep)
  | revoke tid =>
    exact revoke_preserves_wf hwf (eqPairOfSndEq hStep)
  | tick delta =>
    exact tickPreservesWf hwf (eqPairOfSndEq hStep)

/-! ## 8. Five Main Theorems -/

/-- **Theorem 1 (`attenuate_transitive_preserves_wf`).**
    Any finite sequence of attenuation steps from a well-formed broker state preserves `BrokerWF`,
    and for every token `d` and ancestor `a` in any well-formed state, `d.spec` statically
    attenuates `a.spec` (transitivity of monotonic attenuation). -/
theorem attenuate_transitive_preserves_wf
    {s t : BrokerState} {steps : List (Nat × CapSpec)}
    (hwf : BrokerWF s)
    (hTrace : Trace brokerProcess s (steps.map (fun p => BrokerAction.attenuate p.1 p.2)) t) :
    BrokerWF t ∧
      ∀ {ancId descId : Nat} {anc desc : TokenRec},
        IsAncestor t.tokens ancId descId →
        findToken t.tokens ancId = some anc →
        findToken t.tokens descId = some desc →
        specRefinesStatic desc.spec anc.spec = true := by
  have hwfT : BrokerWF t := brokerWF_invariant.trace hTrace hwf
  refine ⟨hwfT, ?_⟩
  intro ancId descId anc desc hAnc
  induction hAnc generalizing anc desc with
  | refl =>
    intro hFa hFd
    have hEq : anc = desc := by
      have hs : some anc = some desc := hFa.symm.trans hFd
      injection hs
    subst hEq
    exact specRefinesStatic_refl anc.spec
  | @step pid _ mid hFd hPar _ ih =>
    intro hFa hFd'
    have hEq : mid = desc := by
      have hs : some mid = some desc := hFd.symm.trans hFd'
      injection hs
    subst hEq
    have ⟨_, p, hFp⟩ := lineageWF_parent_lt hwfT.idsDesc hwfT.lineage (findToken_spec hFd).2 hPar
    have hEdge : specRefinesStatic mid.spec p.spec = true :=
      hwfT.edgeRefines mid pid p (findToken_spec hFd).2 hPar hFp
    have hTail : specRefinesStatic p.spec anc.spec = true := ih hFa hFp
    exact specRefinesStatic_trans hEdge hTail

/-- Guard expressing that every token obeys its usage and cost caps AND cumulative leaf
    consumption across all descendants never exceeds any ancestor's cap. -/
def AncestorBudgetSafe (s : BrokerState) : Prop :=
  ∀ r, r ∈ s.tokens →
    r.totalUses ≤ r.spec.maxUses ∧
    costWithinCap r.totalCost r.spec.maxCost ∧
    descendantSelfUses s.tokens r.id s.tokens ≤ r.spec.maxUses ∧
    costWithinCap (descendantSelfCost s.tokens r.id s.tokens) r.spec.maxCost

/-- **Theorem 2 (`invoke_preserves_ancestor_budget_viability`).**
    Every well-formed broker state lies inside the `ViabilityKernel` of `AncestorBudgetSafe`
    under `brokerProcess`: no reachable trace of `mint`/`attenuate`/`invoke`/`revoke`/`tick`
    can exceed any token's own cap or any ancestor's cumulative descendant cap. -/
theorem invoke_preserves_ancestor_budget_viability {s : BrokerState} (hwf : BrokerWF s) :
    ViabilityKernel brokerProcess AncestorBudgetSafe s := by
  refine ViabilityCert.kernel (K := BrokerWF) ⟨?_, brokerWF_invariant⟩ hwf
  intro u hwfU r hr
  have hu := hwfU.usesBound r hr
  have hc := hwfU.costBound r hr
  have hdu := hwfU.usesAccounted r hr
  have hdc := hwfU.costAccounted r hr
  exact ⟨hu, hc, hdu ▸ hu, hdc ▸ hc⟩

/-- Revocation permanence helper: once `ancId` exists with `revoked = true`, every single step of
    `brokerProcess` preserves `BrokerWF` and keeps `ancId` present with `revoked = true`. -/
theorem revoked_persists_step {s t : BrokerState} {a : BrokerAction} {ancId : Nat}
    (hState : BrokerWF s ∧ Exists fun anc => findToken s.tokens ancId = some anc ∧ anc.revoked = true)
    (hStep : brokerProcess.step s a t) :
    BrokerWF t ∧ Exists fun anc => findToken t.tokens ancId = some anc ∧ anc.revoked = true := by
  have hwfT : BrokerWF t := brokerWF_invariant s a t hStep hState.1
  refine ⟨hwfT, ?_⟩
  match hState.2 with
  | ⟨anc, hFind, hRev⟩ =>
  cases a with
  | mint spec =>
    unfold brokerProcess stepBroker mintStep at hStep; dsimp only at hStep
    cases Nat.decEq spec.maxUses 0 with
    | isTrue h1 => rw [itePos h1] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
    | isFalse h1 =>
      rw [iteNeg h1] at hStep
      cases Nat.decLe spec.expiresAt s.now with
      | isTrue h2 => rw [itePos h2] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
      | isFalse h2 =>
        rw [iteNeg h2] at hStep
        have hlt : ancId < s.nextId :=
          (findToken_spec hFind).1 ▸ allBelow_mem_lt hState.1.idsDesc (findToken_spec hFind).2
        have hne : s.nextId ≠ ancId := fun heq => Nat.lt_irrefl ancId (heq ▸ hlt)
        rw [hStep]; exact ⟨anc, by unfold findToken; rw [iteNeg hne]; exact hFind, hRev⟩
  | attenuate pid spec =>
    unfold brokerProcess stepBroker attenuateStep at hStep; dsimp only at hStep
    cases Nat.decEq spec.maxUses 0 with
    | isTrue h1 => rw [itePos h1] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
    | isFalse h1 =>
      rw [iteNeg h1] at hStep
      cases Nat.decLe spec.expiresAt s.now with
      | isTrue h2 => rw [itePos h2] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
      | isFalse h2 =>
        rw [iteNeg h2] at hStep
        cases hChain : collectAncestors s.tokens pid with
        | nil => rw [hChain] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
        | cons ch chs =>
          rw [hChain] at hStep; dsimp only at hStep
          cases hR : anyRevoked (ch :: chs) with
          | true => rw [ifBoolTrue hR] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
          | false =>
            rw [ifBoolFalse hR] at hStep
            cases hE : anyExpired s.now (ch :: chs) with
            | true => rw [ifBoolTrue hE] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
            | false =>
              rw [ifBoolFalse hE] at hStep
              cases hX : anyExhausted (ch :: chs) with
              | true => rw [ifBoolTrue hX] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
              | false =>
                rw [ifBoolFalse hX] at hStep
                cases hS : allSpecRefinesRemaining spec (ch :: chs) with
                | false => rw [hS] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
                | true =>
                  rw [hS] at hStep
                  rw [ifBoolFalse (b := !true) rfl] at hStep
                  have hlt : ancId < s.nextId :=
                    (findToken_spec hFind).1 ▸ allBelow_mem_lt hState.1.idsDesc (findToken_spec hFind).2
                  have hne : s.nextId ≠ ancId := fun heq => Nat.lt_irrefl ancId (heq ▸ hlt)
                  rw [hStep]; exact ⟨anc, by unfold findToken; rw [iteNeg hne]; exact hFind, hRev⟩
  | invoke tid req cost conf =>
    unfold brokerProcess stepBroker invokeStep at hStep; dsimp only at hStep
    cases hChain : collectAncestors s.tokens tid with
    | nil => rw [hChain] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
    | cons ch chs =>
      rw [hChain] at hStep; dsimp only at hStep
      cases hR : anyRevoked (ch :: chs) with
      | true => rw [ifBoolTrue hR] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
      | false =>
        rw [ifBoolFalse hR] at hStep
        cases hE : anyExpired s.now (ch :: chs) with
        | true => rw [ifBoolTrue hE] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
        | false =>
          rw [ifBoolFalse hE] at hStep
          cases hC : (anyRequireConfirm (ch :: chs) && !conf) with
          | true => rw [ifBoolTrue hC] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
          | false =>
            rw [ifBoolFalse hC] at hStep
            cases hSc : allScopeOk req (ch :: chs) with
            | false => rw [hSc] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
            | true =>
              rw [hSc] at hStep
              rw [ifBoolFalse (b := !true) rfl] at hStep
              cases hX : anyExhausted (ch :: chs) with
              | true => rw [ifBoolTrue hX] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
              | false =>
                rw [ifBoolFalse hX] at hStep
                cases hB : anyBudgetExceeded cost (ch :: chs) with
                | true => rw [ifBoolTrue hB] at hStep; exact ⟨anc, hStep ▸ hFind, hRev⟩
                | false =>
                  rw [ifBoolFalse hB] at hStep
                  rw [hStep]
                  refine ⟨debitOne (hasId (collectAncestors s.tokens tid) anc.id)
                    (if anc.id = tid then true else false) cost anc,
                    by rw [debitAncestors_find_eq hState.1.idsDesc, hFind]; rfl,
                    by rw [debitOne_revoked]; exact hRev⟩
  | revoke tid =>
    unfold brokerProcess stepBroker revokeStep at hStep
    rw [hStep]
    refine ⟨if hasId (collectAncestors s.tokens anc.id) tid then { anc with revoked := true } else anc,
      by rw [revokeSubtree_find, hFind]; rfl,
      by cases hasId (collectAncestors s.tokens anc.id) tid with | true => rfl | false => exact hRev⟩
  | tick _ =>
    unfold brokerProcess stepBroker tickStep at hStep
    exact ⟨anc, hStep ▸ hFind, hRev⟩

/-- **Theorem 3 (`revoked_ancestor_blocks_subtree_forever`).**
    Once any token `ancId` is revoked in a well-formed broker state, along every reachable trace
    in `ViabilityKernel`, neither `ancId` nor any descendant `d` (existing or newly derived) can
    succeed `invoke`, and rejected calls leave the broker state unchanged. -/
theorem revoked_ancestor_blocks_subtree_forever
    {s : BrokerState} {ancId : Nat} {anc : TokenRec}
    (hwf : BrokerWF s)
    (hFind : findToken s.tokens ancId = some anc)
    (hRev : anc.revoked = true) :
    ViabilityKernel brokerProcess
      (fun t =>
        (Exists fun a => findToken t.tokens ancId = some a ∧ a.revoked = true) ∧
        (∀ d req cost confirmed,
          IsAncestor t.tokens ancId d →
          (invokeStep t d req cost confirmed).1 ≠ .okInvoked ∧
          (invokeStep t d req cost confirmed).2 = t))
      s := by
  let K : BrokerState → Prop :=
    fun u => BrokerWF u ∧ Exists fun a => findToken u.tokens ancId = some a ∧ a.revoked = true
  refine ViabilityCert.kernel (K := K) ⟨?_, fun _ _ _ hs hk => revoked_persists_step hk hs⟩ ⟨hwf, anc, hFind, hRev⟩
  intro u ⟨hwfU, a, hFa, hRa⟩
  refine ⟨⟨a, hFa, hRa⟩, ?_⟩
  intro d req cost confirmed hAnc
  unfold invokeStep
  cases hFd : findToken u.tokens d with
  | none =>
    rw [collectAncestors_nil_of_none hFd]
    exact ⟨fun h => (by cases h), rfl⟩
  | some dr =>
    have ⟨rest, hChain⟩ := collectAncestors_nonempty_of_some hFd
    have hHas : hasId (collectAncestors u.tokens d) ancId = true :=
      (hasId_collectAncestors_iff_find hwfU.idsDesc hwfU.lineage).mpr ⟨⟨dr, hFd⟩, hAnc⟩
    have ⟨rm, hrm, hrmId⟩ := hasId_iff_mem.mp hHas
    have hEq : a = rm :=
      findToken_eq_of_mem hwfU.idsDesc (findToken_spec hFa).2
        (collectAncestors_mem_subset hrm) ((findToken_spec hFa).1.trans hrmId.symm)
    have hAnyRev : anyRevoked (dr :: rest) = true :=
      anyRevoked_iff.mpr ⟨rm, hChain ▸ hrm, hEq ▸ hRa⟩
    rw [hChain]; dsimp only; rw [ifBoolTrue hAnyRev]
    exact ⟨fun h => (by cases h), rfl⟩

/-- **Theorem 4 (`expired_or_unconfirmed_fails_closed`).**
    If any ancestor of `tokenId` has expired (`s.now ≥ anc.spec.expiresAt`), or if `confirmed = false`
    and any ancestor sets `requireConfirm = true`, then `invokeStep` rejects without returning
    `.okInvoked` and leaves the broker state completely unchanged. -/
theorem expired_or_unconfirmed_fails_closed
    {s : BrokerState} {tokenId : Nat} {req : Request} {cost : Nat} {confirmed : Bool}
    (hFail :
      (Exists fun anc => anc ∈ collectAncestors s.tokens tokenId ∧ anc.spec.expiresAt ≤ s.now) ∨
      (confirmed = false ∧ Exists fun anc => anc ∈ collectAncestors s.tokens tokenId ∧ anc.spec.requireConfirm = true)) :
    (invokeStep s tokenId req cost confirmed).1 ≠ .okInvoked ∧
    (invokeStep s tokenId req cost confirmed).2 = s := by
  unfold invokeStep
  cases hChain : collectAncestors s.tokens tokenId with
  | nil => exact ⟨fun h => (by cases h), rfl⟩
  | cons ch chs =>
    dsimp only
    cases hRev : anyRevoked (ch :: chs) with
    | true => rw [ifBoolTrue rfl]; exact ⟨fun h => (by cases h), rfl⟩
    | false =>
      rw [ifBoolFalse rfl]
      cases hFail with
      | inl hExp =>
        have hAnyExp : anyExpired s.now (ch :: chs) = true :=
          anyExpired_iff.mpr (hChain ▸ hExp)
        rw [ifBoolTrue hAnyExp]
        exact ⟨fun h => (by cases h), rfl⟩
      | inr hUnconf =>
        cases hExpB : anyExpired s.now (ch :: chs) with
        | true => rw [ifBoolTrue rfl]; exact ⟨fun h => (by cases h), rfl⟩
        | false =>
          rw [ifBoolFalse rfl]
          have hAnyConf : anyRequireConfirm (ch :: chs) = true :=
            anyRequireConfirm_iff.mpr (hChain ▸ hUnconf.2)
          rw [hAnyConf, hUnconf.1]
          exact ⟨fun h => (by cases h), rfl⟩

/-! ## 9. Dumb-Baseline Separation Witness (Leaf-Only Debit vs Atomic Ancestor Debit) -/

/-- Dumb baseline invocation that checks and debits ONLY the leaf token, leaving ancestors intact. -/
def dumbLeafInvoke (s : BrokerState) (tokenId : Nat) (req : Request) (cost : Nat) (confirmed : Bool) :
    BrokerResult × BrokerState :=
  match findToken s.tokens tokenId with
  | none => (.err .unknownToken, s)
  | some leaf =>
    if leaf.revoked then (.err .revoked, s)
    else if leaf.spec.expiresAt ≤ s.now then (.err .expired, s)
    else if leaf.spec.requireConfirm && !confirmed then (.err .confirmationRequired, s)
    else if !(requestScopeOk leaf.spec req) then (.err .scopeViolation, s)
    else if leaf.spec.maxUses ≤ leaf.totalUses then (.err .exhausted, s)
    else if !(budgetAllowsB leaf.totalCost cost leaf.spec.maxCost) then (.err .budgetExceeded, s)
    else
      let updateOnlyLeaf : List TokenRec → List TokenRec :=
        List.map (fun r =>
          if r.id = tokenId then
            { r with
              totalUses := r.totalUses + 1
              totalCost := r.totalCost + cost
              selfUses := r.selfUses + 1
              selfCost := r.selfCost + cost }
          else r)
      (.okInvoked, { s with tokens := updateOnlyLeaf s.tokens })

private def witnessSpec : CapSpec :=
  { effect := .msgSend
    scope := [1]
    forbidForce := true
    maxUses := 1
    maxCost := some 100
    expiresAt := 1000
    requireConfirm := false }

private def witnessReq : Request :=
  { effect := .msgSend, tag := 1, isForce := false }

/-- **Theorem 5 (`leafOnlyDebitBreaksAncestorCapWitness`).**
    Concrete witness with root token `0` (`maxUses = 1`) attenuated into sibling tokens `1` and `2`
    (each with `maxUses = 1`). The leaf-only baseline `dumbLeafInvoke` accepts BOTH sibling
    invocations, breaking root `0`'s conservation cap (`2 > 1` cumulative descendant uses).
    By contrast, the real atomic ancestor-chain `invokeStep` accepts sibling `1` and rejects
    sibling `2` with `OcapErr.exhausted`, leaving the broker state unchanged. -/
theorem leafOnlyDebitBreaksAncestorCapWitness :
    let s0 := emptyBroker 0
    let s1 := (mintStep s0 witnessSpec).2
    let s2 := (attenuateStep s1 0 witnessSpec).2
    let s3 := (attenuateStep s2 0 witnessSpec).2
    let d1 := dumbLeafInvoke s3 1 witnessReq 10 false
    let d2 := dumbLeafInvoke d1.2 2 witnessReq 10 false
    let r1 := invokeStep s3 1 witnessReq 10 false
    let r2 := invokeStep r1.2 2 witnessReq 10 false
    BrokerWF s3 ∧
    d1.1 = .okInvoked ∧
    d2.1 = .okInvoked ∧
    descendantSelfUses d2.2.tokens 0 d2.2.tokens = 2 ∧
    witnessSpec.maxUses < descendantSelfUses d2.2.tokens 0 d2.2.tokens ∧
    r1.1 = .okInvoked ∧
    r2.1 = .err .exhausted ∧
    r2.2 = r1.2 ∧
    descendantSelfUses r1.2.tokens 0 r1.2.tokens = 1 := by
  refine ⟨?_, rfl, rfl, rfl, Nat.lt_succ_self 1, rfl, rfl, rfl, rfl⟩
  have hwf0 : BrokerWF (emptyBroker 0) := emptyBroker_wf 0
  have hwf1 : BrokerWF (mintStep (emptyBroker 0) witnessSpec).2 :=
    mintPreservesWf hwf0 (eqPairOfSndEq rfl)
  have hwf2 : BrokerWF (attenuateStep (mintStep (emptyBroker 0) witnessSpec).2 0 witnessSpec).2 :=
    attenuate_preserves_wf hwf1 (eqPairOfSndEq rfl)
  exact attenuate_preserves_wf hwf2 (eqPairOfSndEq rfl)

end Dao.Alignment.Runtime.OcapBrokerKernel
