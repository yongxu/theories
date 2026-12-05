import Becoming.RelSpan

/-!
# Relational Span Toy Witnesses (`Becoming.RelSpanWitnesses`)

Extracted from `Becoming.RelSpan` (`bc_empty_family_trivial_counterexample`,
`EmergentCrossSeamWitness`, `C2RelativeLossWitness`) under `Becoming.OplaxHistory.*`
to keep the relational span calculus in `Becoming.RelSpan` free of concrete witnesses.
-/

namespace Becoming

namespace OplaxHistory

/-- **Empty-Family Vacuity Counterexample (`v9 formal/61 §2`):**
Choosing the empty set family `E _ := Empty` makes `bcMap` trivially bijective for EVERY functor and
pair `(H, K)` — even when `chi` radically collapses `2 → 1` or misses targets `0 → 1`! -/
theorem bc_empty_family_trivial_counterexample (F : SpanFunctor) {A D C : Type}
    (H : RelSpan A D) (K : RelSpan D C) (v : F.obj K.W) :
    IsBijective (bcMap F H K (fun _ => Empty) v) :=
  ⟨fun a => Empty.elim a.val, fun b => Empty.elim b.val⟩

/- Constructive cross-side emergent global witness (`0 → 1` & `2 → 4`, `v9 §6.1`). -/
namespace EmergentCrossSeamWitness

/-- A 2-piece + 1-seam finite diagram object `D_L ← D_S → D_R`. -/
structure SeamObj where
  L : Type
  R : Type
  S : Type
  lMap : S → L
  rMap : S → R

/-- Morphism of 2-piece + 1-seam diagrams. -/
structure SeamHom (X Y : SeamObj) where
  fL : X.L → Y.L
  fR : X.R → Y.R
  fS : X.S → Y.S
  commL : ∀ s, Y.lMap (fS s) = fL (X.lMap s)
  commR : ∀ s, Y.rMap (fS s) = fR (X.rMap s)

/-- Pullback of two composable seam diagrams `W → D ← V`. -/
def seamPullback {W V D : SeamObj} (rW : SeamHom W D) (lV : SeamHom V D) : SeamObj where
  L := PullbackElem rW.fL lV.fL
  R := PullbackElem rW.fR lV.fR
  S := PullbackElem rW.fS lV.fS
  lMap s :=
    ⟨W.lMap s.fst, V.lMap s.snd,
      (rW.commL s.fst).symm.trans ((congrArg D.lMap s.mid).trans (lV.commL s.snd))⟩
  rMap s :=
    ⟨W.rMap s.fst, V.rMap s.snd,
      (rW.commR s.fst).symm.trans ((congrArg D.rMap s.mid).trans (lV.commR s.snd))⟩

/-- Universal colimit (pushout) specification on a `SeamObj`. -/
structure PushoutSpec (X : SeamObj) (Q : Type) where
  inl : X.L → Q
  inr : X.R → Q
  glue : ∀ s : X.S, inl (X.lMap s) = inr (X.rMap s)

/-- Trivial middle state `D`: single left, single seam, single right glued to `Unit`. -/
def midD : SeamObj where
  L := Unit; R := Unit; S := Unit; lMap _ := (); rMap _ := ()

/-- Step 1 witness `W`: left active (`Unit`), right empty (`Empty`), seam empty (`Empty`). -/
def stepW : SeamObj where
  L := Unit; R := Empty; S := Empty; lMap := Empty.elim; rMap := Empty.elim

/-- Step 2 witness `V`: left empty (`Empty`), right active (`Unit`), seam empty (`Empty`). -/
def stepV : SeamObj where
  L := Empty; R := Unit; S := Empty; lMap := Empty.elim; rMap := Empty.elim

def rW : SeamHom stepW midD where
  fL _ := (); fR := Empty.elim; fS := Empty.elim
  commL s := Empty.elim s
  commR s := Empty.elim s

def lV : SeamHom stepV midD where
  fL := Empty.elim; fR _ := (); fS := Empty.elim
  commL s := Empty.elim s
  commR s := Empty.elim s

/-- Exact pushouts for `midD`, `stepW`, `stepV`, and local pullback `seamPullback rW lV`. -/
def qMid : PushoutSpec midD Unit where inl _ := (); inr _ := (); glue _ := rfl
def qW : PushoutSpec stepW Unit where inl _ := (); inr := Empty.elim; glue s := Empty.elim s
def qV : PushoutSpec stepV Unit where inl := Empty.elim; inr _ := (); glue s := Empty.elim s
def qLoc : PushoutSpec (seamPullback rW lV) Empty where
  inl p := Empty.elim p.snd; inr p := Empty.elim p.fst; glue s := Empty.elim s.fst

/-- Comparison `χ₀ : Empty → Unit ×_{Unit} Unit` (`0 → 1`). -/
def chiZeroToOne : Empty → PullbackElem (fun _ : Unit => ()) (fun _ : Unit => ()) :=
  Empty.elim

/-- **Non-Surjectivity Witness (`0 → 1`):** cross-side gluing yields a global witness with NO local preimage! -/
theorem chiZeroToOne_not_surjective : ¬ Surj chiZeroToOne := by
  intro hsurj
  obtain ⟨e, _⟩ := hsurj ⟨(), (), rfl⟩
  exact Empty.elim e

/-- Independent two-side witness (`2 → 4`, `v8 / v9 §6`): diagonal local vs mixed global. -/
def chiTwoToFour : Bool → Bool × Bool
  | false => (false, false)
  | true => (true, true)

theorem chiTwoToFour_not_surjective : ¬ Surj chiTwoToFour := by
  intro hsurj
  obtain ⟨b, hb⟩ := hsurj (false, true)
  cases b with
  | false => exact Bool.noConfusion (congrArg Prod.snd hb)
  | true => exact Bool.noConfusion (congrArg Prod.fst hb)

end EmergentCrossSeamWitness

/- Group-action relational collapse witness (`C₂` orbit `2 → 1` and `2^n → 1`, `v9 §6.3`). -/
namespace C2RelativeLossWitness

/-- Diagonal `C₂` action on a pair `(b₁, b₂) : Bool × Bool`. -/
def diagFlip (p : Bool × Bool) : Bool × Bool :=
  (!p.1, !p.2)

theorem diagFlip_invol (p : Bool × Bool) : diagFlip (diagFlip p) = p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> rfl

/-- Canonical `C₂` orbit on `Bool × Bool`: `true` iff in-phase (`b₁ == b₂`), `false` iff anti-phase. -/
def pairOrbit : Bool × Bool → Bool
  | (b₁, b₂) => b₁ == b₂

theorem pairOrbit_invariant (p : Bool × Bool) : pairOrbit (diagFlip p) = pairOrbit p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> rfl

/-- Universal orbit completeness: any `diagFlip`-invariant map `f` factors through `pairOrbit`. -/
theorem pairOrbit_universal {Y : Type} (f : Bool × Bool → Y)
    (hinv : ∀ p, f (diagFlip p) = f p) (p q : Bool × Bool) (horb : pairOrbit p = pairOrbit q) :
    f p = f q := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
    first | rfl | exact absurd horb Bool.noConfusion | exact (hinv _).symm | exact hinv _

/-- Canonical `C₂` orbit on a single `Bool` under `b ↦ !b` collapses `2 → 1` (`Unit`). -/
def singleOrbit : Bool → Unit := fun _ => ()

/-- The `2 → 1` comparison from joint `C₂`-orbits (`Bool`: same vs opposite) to component-wise orbits (`Unit`). -/
def c2ChiTwoToOne : Bool → Unit := fun _ => ()

/-- **Non-Injectivity Witness (`2 → 1`):** `C₂` relative phase (`true` = same, `false` = opposite)
is erased by component-wise abstraction (`¬ Inj c2ChiTwoToOne`), while `Surj` still holds! -/
theorem c2_chi_two_to_one : ¬ Inj c2ChiTwoToOne ∧ Surj c2ChiTwoToOne :=
  ⟨fun hinj => Bool.noConfusion (hinj true false rfl), fun _ => ⟨true, rfl⟩⟩

theorem sub_lt_of_ge_lt_double {a m : Nat} (hle : a ≤ m) (hlt : m < a + a) : m - a < a := by
  obtain ⟨r, rfl⟩ := le_dest hle
  rw [Naturals.add_sub_cancel_left a r]
  exact Nat.lt_of_add_lt_add_left hlt

/-- Recursive enumeration of distinct `(Nat → Bool)` representatives agreeing beyond `n`,
indexed directly by an integer `m < powTwo n`. -/
def nthBits : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, m, k =>
    if m < powTwo n then
      if k = n then false else nthBits n m k
    else
      if k = n then true else nthBits n (m - powTwo n) k

theorem nthBits_above : ∀ (n m k : Nat), n ≤ k → nthBits n m k = false
  | 0, _, _, _ => rfl
  | n + 1, m, k, hge => by
    dsimp only [nthBits]
    have hne : k ≠ n := fun eq => Nat.not_lt_of_ge hge (eq ▸ Nat.lt_succ_self n)
    cases hlt : Nat.decLt m (powTwo n) with
    | isTrue ht =>
      rw [if_pos ht, if_neg hne]
      exact nthBits_above n m k (Nat.le_of_lt (Nat.lt_of_succ_le hge))
    | isFalse hf =>
      rw [if_neg hf, if_neg hne]
      exact nthBits_above n (m - powTwo n) k (Nat.le_of_lt (Nat.lt_of_succ_le hge))

theorem nthBits_inj : ∀ {n m₁ m₂ : Nat}, m₁ < powTwo n → m₂ < powTwo n →
    (∀ k, k < n → nthBits n m₁ k = nthBits n m₂ k) → m₁ = m₂
  | 0, 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, hm1, _, _ => absurd (Nat.lt_of_succ_lt_succ hm1) (Nat.not_lt_zero _)
  | 0, _, _ + 1, _, hm2, _ => absurd (Nat.lt_of_succ_lt_succ hm2) (Nat.not_lt_zero _)
  | n + 1, m₁, m₂, hm1, hm2, hagree => by
    have htop := hagree n (Nat.lt_succ_self n)
    dsimp only [nthBits] at htop
    cases hm₁ : Nat.decLt m₁ (powTwo n) with
    | isTrue ht1 =>
      cases hm₂ : Nat.decLt m₂ (powTwo n) with
      | isTrue ht2 =>
        exact nthBits_inj ht1 ht2 fun k hk => by
          have hkne : k ≠ n := Nat.ne_of_lt hk
          have hk1 := hagree k (Nat.lt_trans hk (Nat.lt_succ_self n))
          dsimp only [nthBits] at hk1
          rw [if_pos ht1, if_neg hkne, if_pos ht2, if_neg hkne] at hk1
          exact hk1
      | isFalse hf2 =>
        exfalso
        rw [if_pos ht1, if_pos rfl, if_neg hf2, if_pos rfl] at htop
        exact Bool.noConfusion htop
    | isFalse hf1 =>
      cases hm₂ : Nat.decLt m₂ (powTwo n) with
      | isTrue ht2 =>
        exfalso
        rw [if_neg hf1, if_pos rfl, if_pos ht2, if_pos rfl] at htop
        exact Bool.noConfusion htop
      | isFalse hf2 =>
        have hle1 : powTwo n ≤ m₁ := Nat.le_of_not_lt hf1
        have hle2 : powTwo n ≤ m₂ := Nat.le_of_not_lt hf2
        have hsub : m₁ - powTwo n = m₂ - powTwo n :=
          nthBits_inj (sub_lt_of_ge_lt_double hle1 hm1) (sub_lt_of_ge_lt_double hle2 hm2)
            fun k hk => by
              have hkne : k ≠ n := Nat.ne_of_lt hk
              have hk1 := hagree k (Nat.lt_trans hk (Nat.lt_succ_self n))
              dsimp only [nthBits] at hk1
              rw [if_neg hf1, if_neg hkne, if_neg hf2, if_neg hkne] at hk1
              exact hk1
        exact (add_sub_of_le hle1).symm.trans
          ((congrArg (powTwo n + ·) hsub).trans (add_sub_of_le hle2))

/-- Component-wise orbit projection collapses all `powTwo n` relative-phase orbits onto `()`. -/
def c2ChainChi (_n : Nat) : (Nat → Bool) → Unit := fun _ => ()

/-- **Arbitrary-Depth Relational Collapse (`v9 §6.3` `2^n → 1`):**
For every `n : Nat`, there exist `powTwo n` distinct local `(n + 1)`-step `C₂` phase histories
that map to the EXACT same global component-wise collapsed history. -/
theorem c2_n_step_collapse (n : Nat) :
    ∀ m₁ m₂, m₁ < powTwo n → m₂ < powTwo n →
      c2ChainChi n (nthBits n m₁) = c2ChainChi n (nthBits n m₂) ∧
      ((∀ k, k < n → nthBits n m₁ k = nthBits n m₂ k) → m₁ = m₂) :=
  fun _ _ _ _ => ⟨rfl, nthBits_inj ‹_› ‹_›⟩

end C2RelativeLossWitness

end OplaxHistory

end Becoming
