import LostCombination
import Evidence
import ConcernTransfer

/-!
A comparison between executing a step and withholding it. Two different
requests can be asked of the same available pair. The full-trial convention
compares the complete best sets; neither silence nor an unchosen option is
treated as exclusion. The trial records are derived tests, not observations
that anyone in a distributed protocol is assumed to have made.
-/
set_option autoImplicit false
namespace JointDecision
open Intrinsic Concern Concern.Contact

universe u v w z l
variable {S : Type u} {E : Type v} {Z : Type w} {I : Type z} {T : Type l}
    {D : System S} {a : E → S} {x y : S}

def separate (D : System S) (a : E → S) (r : E → Prop) (s : S) :=
  ∀ q : E → Prop, (∀ e, q e → r e) → (∃ e, r e ∧ ¬ q e) → together D a s q

variable (h : Critical D a x y) (r : E → Prop)

/-- Every proper subfamily has a continuation even after the act. -/
theorem Critical.partialPass (c : Critical D a x y) (r : E → Prop) :
    separate D a r y := by
  rintro q _ ⟨i, _, absent⟩
  obtain ⟨u, path, hits⟩ := c.withoutOne i
  exact ⟨u, path, fun e m => hits e fun eq => absent (eq ▸ m)⟩

def subtest (D : System S) (a : E → S) (x y : S) (r : E → Prop) (act : Bool) :=
  separate D a r (if act then y else x)

def jointTest (D : System S) (a : E → S) (x y : S) (r : E → Prop) (act : Bool) :=
  together D a (if act then y else x) r

def early (h : Critical D a x y) (r : E → Prop) :=
  fullTrial (subtest D a x y r) false true (.inl (fun q _ _ => h.available q))

def later (h : Critical D a x y) (r : E → Prop) :=
  fullTrial (jointTest D a x y r) false true (.inl (h.available r))

def trials (h : Critical D a x y) (r : E → Prop) := add (only (early h r)) (later h r)

theorem initially : (early h r).picked true ∧ (early h r).picked false :=
  ⟨⟨.inr rfl, fun _ _ _ => h.partialPass r⟩, ⟨.inl rfl, fun _ _ _ q _ _ => h.available q⟩⟩

theorem opposed : (later h r).rejected true ↔ loss D a x y r :=
  ⟨fun denied => ⟨h.available r, fun pass => denied.2 fun _ _ _ => pass⟩,
    fun bad => ⟨.inr rfl, fun win => bad.2 (win false (.inl rfl) bad.1)⟩⟩

/-- This holds even if the proposed fixed description distinguishes both
acts perfectly. Altering the readout changes this conclusion. -/
theorem reconsider (p : Bool → Z) :
    ¬ Fits p (trials h r) ↔ loss D a x y r := by
  constructor
  · intro no
    refine ⟨h.available r, ?_⟩
    intro pass
    apply no
    apply picks_alone
    rintro o (first | eq) b rejected
    · cases (show o = early h r from first)
      cases b
      · exact rejected.2 (initially h r).2.2
      · exact rejected.2 (initially h r).1.2
    · subst o
      apply rejected.2
      cases b
      · exact fun _ _ _ => h.available r
      · exact fun _ _ _ => pass
  · rintro bad ⟨rel, law, fits⟩
    exact clamp_refutes law (early := early h r) (late := later h r) (p := p) (q := p) (x := false) (y := true)
      rfl rfl (initially h r).1 (initially h r).2.1
      ⟨.inl rfl, fun _ _ _ => h.available r⟩ ((opposed h r).mpr bad)
      (fits _ (.inl rfl)) (fits _ (.inr rfl))

/-- The two trials still admit a single transitive rule applied to the
current test result. Refuting a fixed description does not identify a
change in ultimate ends. -/
theorem oneRule :
    ∃ rel : Prop → Prop → Prop, OrderLaw rel ∧
      Agrees (subtest D a x y r) rel (early h r) (early h r).offered ∧
      Agrees (jointTest D a x y r) rel (later h r) (later h r).offered := by
  obtain ⟨rel, law, all⟩ := same_response_rule Bool
  exact ⟨rel, law, all _ _ _ _, all _ _ _ _⟩

open SignedChoices EvidenceClosure ConcernTransfer in
def fixedLabelEnds (p : Bool → Z) (H : History Bool) :=
  EvidenceClosure.Fits (fun _ => True) (Hits (outcome p))
    (positive (menu H) (pick H)) (negative (pick H) (reject H))

theorem fixedIff (p : Bool → Z) :
    ¬ fixedLabelEnds p (trials h r) ↔ full r :=
  (not_congr (ConcernTransfer.fits p (trials h r)).symm).trans
    ((reconsider h r p).trans (h.lossIff r))

/-- For any specified actuation rule, the same conditions decide whether
the dispersed parties can trigger a reopening exactly at a loss, an
exclusion, or a failure of *all* fixed goal families on the frozen labels. -/
theorem reopening (p : Bool → Z) (V : I → E → Prop)
    {g : T → Team I → Prop} (mono : ∀ t, Increasing (g t)) :
    (∃ vote, Exact (read V) (fun _ => g)
      (fun q => ¬ fixedLabelEnds p (trials h q)) vote) ↔ ∃ C, Covers V g C := by
  rw [show (fun q => ¬ fixedLabelEnds p (trials h q)) = full from
    funext fun q => propext (fixedIff h q p)]
  exact coverIff mono

end JointDecision
