import RecordCompletion
import PatternClosure

/-!
# Completion for a single experiment per goal

Unlike disjunctions, one success pattern must account for all affirmative
comparisons associated with a particular denial. This yields a different
criterion, still forced by binary records alone.
-/
set_option autoImplicit false
namespace SingleCompletion

open ChoiceTests CommonTest BinaryEvidence EvidenceClosure FiniteEvidence
open RecordLimit DiagramEvidence Intrinsic.Formation ContinuationChoice
universe u v w z
variable {H : Type v} {T : Type w} {G : Type z} {K : Concern.History H}
  {Y : H → T → Prop} {Z : H → G → Prop}

def Complete (Y : H → T → Prop) (Z : H → G → Prop) :=
  ∀ p : H → Prop, PatternClosure.Approx (fun _ => True) Y p →
    (∃ a, p a) → (∃ b, ¬ p b) → ∃ t, ∀ x, Z x t ↔ p x

theorem pass (whole : Complete Y Z) (parts : Fragments Y K) : Raw Z K := by
  apply rawIff.mpr
  rintro y x ⟨⟨o,h⟩,r,c⟩
  let negative := fun a b => a = y ∧ b = x
  have pieces : EveryFragment (fun _ => True) Y (yes K) negative := by
    intro es ns pe pn
    obtain ⟨os,inK,all⟩ := RecordCompletion.retain pe
    have sub : ∀ i ∈ o::os, K i := by
      intro i m
      cases m with
      | head => exact h
      | tail _ m => exact inK _ m
    have ok := parts _ sub ⟨o::os,fun _ m => m⟩
    obtain ⟨t,hit,miss,close⟩ := rawIff.mp ok y x ⟨⟨o,.head _⟩,r,c⟩
    apply GoalLanguage.witnesses.mpr
    intro a b n
    obtain ⟨rfl,rfl⟩ := pn a b n
    refine ⟨t,⟨trivial,?_⟩,hit,miss⟩
    intro u v m
    obtain ⟨⟨i,k⟩,p,q⟩ := all u v m
    exact close u v ⟨⟨i,.tail _ k⟩,p,q⟩
  obtain ⟨p,⟨approx,keep⟩,hit,miss⟩ :=
    PatternClosure.pattern pieces (x := y) (y := x) ⟨rfl,rfl⟩
  obtain ⟨t,eq⟩ := whole p approx ⟨x,hit⟩ ⟨y,miss⟩
  exact ⟨t,(eq _).mpr hit,fun v => miss ((eq _).mp v),
    fun a b m v => (eq _).mpr (keep a b m ((eq _).mp v))⟩

theorem pieces {p : H → Prop} {x y : H} (h : p x) (n : ¬ p y)
    (approx : PatternClosure.Approx (fun _ => True) Y p) :
    Fragments Y (BinaryEvidence.split (pattern p h n)) := by
  intro J sub fin
  obtain ⟨rs,onJ⟩ := options (fun o j => binaryMenus (binary _) o (sub o j)) fin
  obtain ⟨t,_,eq⟩ := approx rs
  let W := fun a (_ : Unit) => p a
  have ok : Raw W (pattern p h n) := (patternIff h n).mpr ⟨(),fun _ => Iff.rfl⟩
  exact ProbeBank.raw (Y := W) (fun _ => ⟨t,eq⟩) onJ (shrinks sub (same.mpr ok))

theorem criterion :
    (∀ K, Binary K → Fragments Y K → Raw Z K) ↔ Complete Y Z := by
  constructor
  · rintro all p approx ⟨x,h⟩ ⟨y,n⟩
    exact (patternIff h n).mp (same.mp (all _ (binary _) (pieces h n approx)))
  · exact fun whole _ _ => pass whole

variable {S : Type u} {P : S → Type u} {V : Type u} {R : Law P V} {X : H → V → Prop}

theorem exact (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    (∀ K, Menus K → (Raw (usable R X) K ↔ Fragments (part R X) K)) ↔
      Complete (part R X) (usable R X) := by
  constructor
  · intro all
    exact criterion.mp fun K b => (all K (binaryMenus b)).mpr
  · exact fun whole _ menus => ⟨RecordLimit.pieces ports out supply menus,pass whole⟩

#print axioms pass
#print axioms pieces
#print axioms criterion
#print axioms exact

end SingleCompletion
