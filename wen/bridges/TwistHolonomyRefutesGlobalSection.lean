import WenBridges.Common

/-!
# Bridge: 环戾拒全局 `cover_mobius_holonomy_refutes_global` → `Dao.Core.Structure.HorizonAtlas.twistHolonomyRefutesGlobalSection`

Grade (c), **instance** (see "Grades of correspondence" in `wen/bridges/README.md`). The Dao theorem
says that any horizon atlas with a closed transport loop whose monodromy has no fixed point has no
global section. The Wen law is one such atlas, closed: the three-site cover `覆位` with the Möbius
twist (`莫比乌斯扭`, identity on two overlaps and the flip on the third) has no global section
(`覆全`). So the bridge has one transport, the Wen law from the Dao theorem, at the substitution

* `Patch, Claim := 覆位` (`CoverSite`), `Val := 然否` (the cone's own `Bool`);
* `A := mobiusAtlas`: patch `i` covers `i` and `cover_next i`, and admits `g` iff
  `g (cover_next i) = bool_xor (mobius_twist i) (g i)` (Wen's `Eq`), which is Wen's
  `OverlapAgrees mobius_twist g i` unfolded, so `GlobalSection mobius_twist` read patch by patch
  (the trunk names the transport `bool_xor`, 然异或; the earlier hand port called it `cover_transport`);
* `tw := mobiusTwist`: the loop `a → b → c → a` of the three transport steps, whose monodromy is
  `bool_neg` and so has no fixed point (`noFix`, by the cone's `Bool.rec`).

What is specialised: the atlas, the loop and the value type are fixed; the Dao theorem's
arbitrary-loop, arbitrary-atlas generality is not used. Wen side: `wen/wen-native/01_c1_four_laws.wenz`,
unit `C2-COVER` (same law in `wen/wen-core/01_c1_four_laws.wenc`), exported into
`WenCone.cover_mobius_holonomy_refutes_global`. Dao side: `formal/Dao/Core/Structure/HorizonAtlas.lean`.
-/

namespace WenBridges.TwistHolonomyRefutesGlobalSection

open WenBridges WenBridges.CoverMobius
open WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export
  (CoverSite cover_next bool_xor mobius_twist bool_neg)

universe u v w

set_option linter.unusedVariables false

/-! ## 2. The Wen statement (no binders) -/

namespace WenEntry

def conclusion : Prop :=
  WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Not
    (WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Exists
      (CoverSite → WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool)
      (fun g => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.GlobalSection mobius_twist g))

end WenEntry

def WenStatement : Prop := WenEntry.conclusion

theorem wenStatementIsExport : WenStatement :=
  @WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.cover_mobius_holonomy_refutes_global

/-! ## 3. The Dao statement, entry by entry -/

namespace DaoEntry

def conclusion (Patch : Type u) (Claim : Type v) (Val : Type w)
    (A : Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val) (tw : Dao.Core.Structure.HorizonAtlas.TwistHolonomy A) :
    Prop :=
  ¬ Dao.Core.Structure.HorizonAtlas.GlobalSection A

end DaoEntry

def DaoStatement.{a, b, c} : Prop :=
  ∀ (Patch : Type a) (Claim : Type b) (Val : Type c) (A : Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val)
    (tw : Dao.Core.Structure.HorizonAtlas.TwistHolonomy A), DaoEntry.conclusion Patch Claim Val A tw

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Structure.HorizonAtlas.twistHolonomyRefutesGlobalSection

/-! ## 4. The substitution and the glue (use neither theorem) -/

/-- The cone's `Bool` has no fixed point of `bool_neg`, in Lean's `Eq` (by the cone's `Bool.rec`). -/
theorem noFix (b : WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool) :
    ¬ b = bool_neg b :=
  WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool.rec
    (motive := fun b => ¬ b = bool_neg b)
    (fun h => Eq.rec
      (motive := fun y _ => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool.rec
        (motive := fun _ => Prop) True False y) True.intro h)
    (fun h => Eq.rec
      (motive := fun y _ => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool.rec
        (motive := fun _ => Prop) False True y) True.intro h)
    b

noncomputable section

def σPatch : Type := CoverSite
def σClaim : Type := CoverSite
def σVal : Type := WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool

/-- The Möbius cover as a Dao horizon atlas: patch `i` covers `i` and its successor and admits `g`
iff `g` crosses the overlap `i → cover_next i` by the Wen transport (`覆全`, read at `i`). -/
def σA : Dao.Core.Structure.HorizonAtlas.HorizonAtlas CoverSite CoverSite
    WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool where
  covers i c := c = i ∨ c = cover_next i
  admissible i g :=
    WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Eq
      WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Bool
      (g (cover_next i)) (bool_xor (mobius_twist i) (g i))

/-- The transport step across the overlap `i → cover_next i`. -/
def step (i : CoverSite) : Dao.Core.Structure.HorizonAtlas.TransportStep σA i (cover_next i) where
  patch := i
  covSrc := Or.inl (Eq.refl i)
  covDst := Or.inr (Eq.refl (cover_next i))
  step := bool_xor (mobius_twist i)
  preserves := fun g h => (eqIff _ _).mp h

/-- The loop `a → b → c → a`; its monodromy is `bool_neg`, which has no fixed point. -/
def σtw : Dao.Core.Structure.HorizonAtlas.TwistHolonomy σA where
  base := CoverSite.cover_site_a
  loop := .cons (step CoverSite.cover_site_a) (.cons (step CoverSite.cover_site_b)
    (.cons (step CoverSite.cover_site_c) (.nil CoverSite.cover_site_a)))
  noFixpoint := noFix

end

/-- The Wen conclusion from the Dao conclusion instance: a Wen global section is a global section
of `σA` (the same equations, patch by patch). -/
theorem conclusionGlue (h : DaoEntry.conclusion σPatch σClaim σVal σA σtw) : WenEntry.conclusion :=
  fun hw => falseIff.mpr
    (h (WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Exists.rec
      (motive := fun _ => Dao.Core.Structure.HorizonAtlas.GlobalSection σA)
      (fun g hg => Exists.intro g (fun k => hg k)) hw))

/-! ## 5. One transport: the Wen law from the Dao theorem at the substitution -/

theorem wenFromDao : WenStatement :=
  conclusionGlue (@Dao.Core.Structure.HorizonAtlas.twistHolonomyRefutesGlobalSection σPatch σClaim σVal σA σtw)

open WenBridges.Guard in
def spec : Spec where
  id := "cover_mobius_holonomy_refutes_global"
  wenZh := "环戾拒全局"
  wenEn := "cover_mobius_holonomy_refutes_global"
  wenUnit := "C2-COVER"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  wenThm := ``WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.cover_mobius_holonomy_refutes_global
  daoThm := ``Dao.Core.Structure.HorizonAtlas.twistHolonomyRefutesGlobalSection
  daoFile := "formal/Dao/Core/Structure/HorizonAtlas.lean"
  -- the cone has no `And`; the conclusion is one leaf
  wenAnd := ``And
  wenAndIntro := ``And.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  entries := []
  grade := "c"
  relation := "instance"
  specialised := "Patch, Claim := CoverSite (three sites), Val := the cone's Bool, A := the Möbius atlas (patch i admits g iff g (cover_next i) = bool_xor (mobius_twist i) (g i)), tw := the loop a → b → c → a with monodromy bool_neg; universes 0"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Patch", glue := ``σPatch },
    { sort := "carrier", index := 1, name := "Claim", glue := ``σClaim },
    { sort := "carrier", index := 2, name := "Val", glue := ``σVal },
    { sort := "carrier", index := 3, name := "A", glue := ``σA },
    { sort := "carrier", index := 4, name := "tw", glue := ``σtw },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion,
      glue := ``conclusionGlue }]
  dataBridges := CoverMobius.dataBridges
  helpers := [``noFix, ``step] ++ sharedHelpers
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao

#eval WenBridges.Guard.run spec `WenBridges.TwistHolonomyRefutesGlobalSection

#print axioms CoverMobius.falseIff
#print axioms CoverMobius.notIff
#print axioms CoverMobius.existsIff
#print axioms CoverMobius.eqIff
#print axioms noFix
#print axioms σA
#print axioms σtw
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end WenBridges.TwistHolonomyRefutesGlobalSection
