import Inquiry
import SquareLift

set_option autoImplicit false

namespace Intrinsic.System

universe u v w

/-!
## Coarsest joint refinement preserving an inquiry, commuting squares, and forbidden pairs

Combining inquiry stability with forbidden-pair avoidance, square protection, and two-step
restoration does not in general admit a coarsest valid equivalence relation, because these
geometric constraints need not survive transitive closure. We take `D.Chain F B`—the
finite-chain closure of all valid relations, which is unconditionally an `F`-stable
equivalence—so that any coarsest valid relation must equal it, reducing existence to three
explicit geometric conditions (or dual obstruction witnesses) on `Chain`.
-/

section

variable {H : Type u} {C : Type v} {I : Type w}

/-- A relation `R` on `H` is valid for `(D, F, B)` when it is an `F`-stable equivalence relation
that avoids all pairs in `B`, keeps middle corners of non-degenerate commuting squares in `D`
apart, and restores two-step forks in `D`. -/
structure Valid (D : System H) (F : Inquiry H C I) (B R : H → H → Prop) : Prop where
  equiv : Equivalence R
  stable : F.Stable R
  avoids : ∀ ⦃x y⦄, B x y → ¬ R x y
  protects : D.Protects R
  restores : D.Restores R

variable (D : System H) (F : Inquiry H C I) (B : H → H → Prop)

/-- `R` is the coarsest valid relation for `(D, F, B)` when `R` is valid and contains every valid
relation `S`. -/
def Coarsest (R : H → H → Prop) : Prop :=
  D.Valid F B R ∧ ∀ S, D.Valid F B S → ∀ ⦃x y⦄, S x y → R x y

end

/-- Finite-chain closure of all valid relations for `(D, F, B)`: two points are linked when joined
by a finite sequence of steps, each justified by some valid relation. -/
inductive Chain {H : Type u} {C : Type v} {I : Type w}
    (D : System H) (F : Inquiry H C I) (B : H → H → Prop) : H → H → Prop where
  | refl (x : H) : Chain D F B x x
  | link {R : H → H → Prop} (h : D.Valid F B R) {x y : H} (hR : R x y) : Chain D F B x y
  | trans {x y z : H} : Chain D F B x y → Chain D F B y z → Chain D F B x z

section

variable {H : Type u} {C : Type v} {I : Type w} (D : System H) (F : Inquiry H C I) (B : H → H → Prop)

/-- Whenever `B` is irreflexive, equality `Eq` is valid for `(D, F, B)` (with no assumptions on
`D` or `F`). -/
theorem valid_eq (hirr : ∀ x, ¬ B x x) : D.Valid F B Eq where
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  stable := ⟨fun _ _ _ h => h ▸ Iff.rfl, fun _ _ _ _ _ h => h ▸ Iff.rfl⟩
  avoids := fun x _ hB hEq => by
    subst hEq
    exact hirr x hB
  protects := fun _ _ _ _ _ _ _ _ hne => hne
  restores := fun _ _ b _ _ _ _ hxb hbw hzw _ => by
    subst hzw
    exact ⟨b, hxb, hbw, rfl⟩

/-- A valid relation for `(D, F, B)` exists if and only if `B` is irreflexive (witnessed
canonically by `Eq`). Mere existence of a valid relation therefore imposes no joint-refinement
constraint, unlike existence of a coarsest valid relation (`coarsest_iff`). -/
theorem exists_valid_iff :
    (∃ R, D.Valid F B R) ↔ ∀ x, ¬ B x x :=
  ⟨fun ⟨_, hR⟩ x hB => hR.avoids hB (hR.equiv.refl x),
   fun hirr => ⟨Eq, D.valid_eq F B hirr⟩⟩

/-- `D.Chain F B` is always an equivalence relation on `H` (without assuming `B` irreflexive or
any structure on `D`, `F`). -/
theorem chain_equiv : Equivalence (D.Chain F B) where
  refl := Chain.refl
  symm := by
    intro x y hxy
    induction hxy with
    | refl x => exact Chain.refl x
    | link hV hR => exact Chain.link hV (hV.equiv.symm hR)
    | trans _ _ ih₁ ih₂ => exact Chain.trans ih₂ ih₁
  trans := Chain.trans

private theorem invariant_chain_of_valid {p : H → Prop}
    (hp : ∀ R, D.Valid F B R → Invariant R p) :
    Invariant (D.Chain F B) p := by
  intro x y hxy
  induction hxy with
  | refl _ => exact Iff.rfl
  | link hV hR => exact hp _ hV hR
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `D.Chain F B` is always `F`-stable: every atomic question is invariant under every valid link,
and any `Chain`-invariant predicate is invariant under each valid relation `R`, hence its image
under `F.pre i` is invariant under every valid link and therefore across finite chains. -/
theorem stable_chain : F.Stable (D.Chain F B) := by
  constructor
  · intro c
    exact D.invariant_chain_of_valid F B (fun _ hV => hV.stable.1 c)
  · intro i p hp
    exact D.invariant_chain_of_valid F B fun R hV =>
      hV.stable.2 i p fun _ _ hR => hp (Chain.link hV hR)

/-- Any coarsest valid relation for `(D, F, B)` coincides extensionally with `D.Chain F B`. -/
theorem iff_chain_of_coarsest {R : H → H → Prop} (hR : D.Coarsest F B R) (x y : H) :
    R x y ↔ D.Chain F B x y := by
  constructor
  · exact Chain.link hR.1
  · intro hch
    induction hch with
    | refl x => exact hR.1.equiv.refl x
    | link hS hSxy => exact hR.2 _ hS hSxy
    | trans _ _ ih₁ ih₂ => exact hR.1.equiv.trans ih₁ ih₂

/-- If a coarsest valid relation for `(D, F, B)` exists, it is unique up to extensional
equivalence. -/
theorem coarsest_unique {R S : H → H → Prop}
    (hR : D.Coarsest F B R) (hS : D.Coarsest F B S) (x y : H) :
    R x y ↔ S x y :=
  (D.iff_chain_of_coarsest F B hR x y).trans (D.iff_chain_of_coarsest F B hS x y).symm

/-- `D.Chain F B` is coarsest for `(D, F, B)` if and only if it is valid. -/
theorem coarsest_chain_iff_valid :
    D.Coarsest F B (D.Chain F B) ↔ D.Valid F B (D.Chain F B) :=
  ⟨fun h => h.1, fun hv => ⟨hv, fun _ hS _ _ hxy => Chain.link hS hxy⟩⟩

/-- For any relation `R` on `H`, `D.Restores R` is equivalent to the unconditional form dropping
the `¬ R a b` hypothesis (when `R a b` holds, `c := a` witnesses the restoration). -/
theorem restores_iff_unconditional (R : H → H → Prop) :
    D.Restores R ↔
      ∀ ⦃x a b z w⦄, D.step x a → D.step a z → D.step x b → D.step b w →
        R z w → ∃ c, D.step x c ∧ D.step c z ∧ R c b := by
  constructor
  · intro hrest x a b z w hxa haz hxb hbw hzw
    by_cases hab : R a b
    · exact ⟨a, hxa, haz, hab⟩
    · exact hrest hxa haz hxb hbw hzw hab
  · intro huncond x a b z w hxa haz hxb hbw hzw _
    exact huncond hxa haz hxb hbw hzw

/-- Exact existence criterion for a coarsest valid relation (for arbitrary `D`, `F`, `B`, with no
finiteness or decidability assumptions): a coarsest valid relation exists iff `D.Chain F B` links
no pair in `B`, links no distinct middle corners of any commuting square in `D`, and restores every
pair of two-step paths `x → a → z` and `x → b → w` with `Chain`-linked endpoints `z, w`. -/
theorem coarsest_iff :
    (∃ R, D.Coarsest F B R) ↔
      (∀ ⦃x y⦄, B x y → ¬ D.Chain F B x y) ∧
      D.Protects (D.Chain F B) ∧
      (∀ ⦃x a b z w⦄, D.step x a → D.step a z → D.step x b → D.step b w →
        D.Chain F B z w → ∃ c, D.step x c ∧ D.step c z ∧ D.Chain F B c b) := by
  constructor
  · rintro ⟨R, hR⟩
    have hiff := D.iff_chain_of_coarsest F B hR
    refine ⟨?_, ?_, ?_⟩
    · intro x y hB hch
      exact hR.1.avoids hB ((hiff x y).mpr hch)
    · intro x a b z hxa haz hxb hbz hne hch
      exact hR.1.protects hxa haz hxb hbz hne ((hiff a b).mpr hch)
    · intro x a b z w hxa haz hxb hbw hzw
      rcases (D.restores_iff_unconditional R).mp hR.1.restores hxa haz hxb hbw
          ((hiff z w).mpr hzw) with ⟨c, hxc, hcz, hcb⟩
      exact ⟨c, hxc, hcz, (hiff c b).mp hcb⟩
  · intro ⟨havoids, hprot, hrest⟩
    have hv : D.Valid F B (D.Chain F B) :=
      ⟨D.chain_equiv F B, D.stable_chain F B, havoids, hprot,
        (D.restores_iff_unconditional (D.Chain F B)).mpr hrest⟩
    exact ⟨D.Chain F B, (D.coarsest_chain_iff_valid F B).mpr hv⟩

/-- Explicit obstruction characterization of non-existence of a coarsest valid relation: no coarsest
valid relation exists iff `D.Chain F B` exhibits one of three witnesses:
1. a forbidden pair in `B` connected by a chain;
2. two distinct middle corners of a commuting square in `D` connected by a chain; or
3. two co-initial two-step paths `x → a → z` and `x → b → w` with chain-connected endpoints `z, w`
   such that no two-step path `x → c → z` has `c` chain-connected to `b`. -/
theorem not_exists_coarsest_iff :
    (¬ ∃ R, D.Coarsest F B R) ↔
      (∃ x y, B x y ∧ D.Chain F B x y) ∨
      (∃ x a b z, D.step x a ∧ D.step a z ∧ D.step x b ∧ D.step b z ∧
        a ≠ b ∧ D.Chain F B a b) ∨
      (∃ x a b z w, D.step x a ∧ D.step a z ∧ D.step x b ∧ D.step b w ∧
        D.Chain F B z w ∧ ∀ c, D.step x c → D.step c z → ¬ D.Chain F B c b) := by
  constructor
  · intro hno
    refine Classical.byContradiction fun hnob => hno ((D.coarsest_iff F B).mpr ?_)
    refine ⟨?_, ?_, ?_⟩
    · intro x y hB hch
      exact hnob (Or.inl ⟨x, y, hB, hch⟩)
    · intro x a b z hxa haz hxb hbz hne hch
      exact hnob (Or.inr (Or.inl ⟨x, a, b, z, hxa, haz, hxb, hbz, hne, hch⟩))
    · intro x a b z w hxa haz hxb hbw hzw
      exact Classical.byContradiction fun hnoc =>
        hnob (Or.inr (Or.inr ⟨x, a, b, z, w, hxa, haz, hxb, hbw, hzw,
          fun c hxc hcz hcb => hnoc ⟨c, hxc, hcz, hcb⟩⟩))
  · intro hobs hex
    rcases (D.coarsest_iff F B).mp hex with ⟨havoids, hprot, hrest⟩
    rcases hobs with ⟨x, y, hB, hch⟩ | ⟨x, a, b, z, hxa, haz, hxb, hbz, hne, hch⟩ |
        ⟨x, a, b, z, w, hxa, haz, hxb, hbw, hzw, hnoc⟩
    · exact havoids hB hch
    · exact hprot hxa haz hxb hbz hne hch
    · rcases hrest hxa haz hxb hbw hzw with ⟨c, hxc, hcz, hcb⟩
      exact hnoc c hxc hcz hcb

/-- `F.Same` is the coarsest valid relation for `(D, F, B)` if and only if it satisfies the three
geometric conditions: avoiding `B`, protecting commuting squares in `D`, and restoring two-step
forks in `D`. -/
theorem coarsest_same_iff :
    D.Coarsest F B F.Same ↔
      (∀ ⦃x y⦄, B x y → ¬ F.Same x y) ∧
      D.Protects F.Same ∧
      D.Restores F.Same := by
  constructor
  · intro h
    exact ⟨h.1.avoids, h.1.protects, h.1.restores⟩
  · intro ⟨havoids, hprot, hrest⟩
    exact ⟨⟨F.same_equiv, F.stable_same, havoids, hprot, hrest⟩,
      fun _ hS _ _ hxy => F.coarsest hS.stable hxy⟩

end

end Intrinsic.System
