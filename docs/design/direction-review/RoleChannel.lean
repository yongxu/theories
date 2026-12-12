import RoleDetermination
import OneSidedReport

/-!
# Which noisy comparisons can replace the two-bit inspection?

Own bit is read exactly. Given the pair of bits, each holder receives a
fresh private report, independent of the other holder and of earlier
reports. P b is the report law if the other bit differs from b, Q b if
it agrees. The two decoders may use private coins. The induced rule must
still withstand unilateral deviations with full information.
-/

namespace RoleChannel

open RoleCycle RoleOptions RoleGame RoleHorizon RoleReading RoleRisk
open RoleDetermination OneSidedReport Dao.Analysis.Probability

deriving instance Fintype, DecidableEq for RoleCycle.Act

noncomputable section

def weight (p : Mix) : Act → ℝ
  | .inner => p.inner
  | .outer => p.outer
  | .saveInner => p.saveInner
  | .saveOuter => p.saveOuter
  | .rest => p.rest

def distribution (p : Mix) (law : Legal p) : FinDist Act where
  w := weight p
  nonneg x := by
    cases x
    · exact law.idle
    · exact law.slow
    · exact law.fast
    · exact law.fund
    · exact law.spare
  sumEqOne := by
    rw [show (Finset.univ : Finset Act) = {.rest,.outer,.inner,.saveOuter,.saveInner} by decide]
    simp [weight]
    simpa [add_assoc] using law.total

theorem ordinary {r : Stage → Mix} (law : ∀ s, Legal (r s)) (u : Rotates r)
    (b : Bool) : distribution (r (.ready b (!b))) (law _) = diracDist (localAct b) := by
  apply FinDist.ext
  intro x
  change weight _ _ = _
  cases b <;> cases x <;> simp [u.1,u.2,localAct,weight,diracDist,fund,turn]

variable {Y : Type} [Fintype Y] {d a c t i : ℝ}

/-- The image distribution is required at every state, including a tie
which the successful path will never visit. -/
def Through (d a : ℝ) (P Q : Bool → FinDist Y) :=
  ∃ r v, ∃ h : Checks d a r v, ∀ b, ∃ k : FinKernel Y Act,
    pushKernel k (P b) = distribution (r (.ready b (!b))) (h.1 _) ∧
    pushKernel k (Q b) = distribution (r (.ready b b)) (h.1 _)

theorem criterion (h : Region d a) (u : Lottery d a c t i) (P Q : Bool → FinDist Y) :
    Through d a P Q ↔ forced (P false) (Q false) ≤ t ∧ forced (P true) (Q true) ≤ i := by
  have rule {r : Stage → Mix} {v : Stage → ℝ} (ok : Checks d a r v) (b : Bool) :
      (∃ k : FinKernel Y Act,
        pushKernel k (P b) = distribution (r (.ready b (!b))) (ok.1 _) ∧
        pushKernel k (Q b) = distribution (r (.ready b b)) (ok.1 _)) ↔
        forced (P b) (Q b) ≤ (if b then i else t) := by
    rw [ordinary ok.1 ok.2.1 b]
    refine (OneSidedReport.exact _ _ _ _).trans ?_
    change (_ ≤ weight (r (.ready b b)) (localAct b)) ↔ _
    rw [(determined h ok u b).2]
    cases b <;> rfl
  constructor
  · rintro ⟨r,v,ok,implementation⟩
    exact ⟨(rule ok false).mp (implementation false),(rule ok true).mp (implementation true)⟩
  · rintro ⟨left,right⟩
    have possible : Possible d a := ⟨h.strict.1.le,h.strict.2.le⟩
    have ok : Checks d a (play t i) (value d a c) :=
      ⟨lawful u,⟨rfl,rfl⟩,defends h.toTerms possible u⟩
    refine ⟨_,_,ok,fun b => (rule ok b).mpr ?_⟩
    cases b
    · exact left
    · exact right

/-- Positive probability at every ordinary signal, however small, can
block exact rotation. Only one side's failed test is needed. -/
theorem impossible (h : Region d a) (P Q : Bool → FinDist Y) (b : Bool)
    (covered : ∀ y, 0 < (Q b).w y → 0 < (P b).w y) : ¬ Through d a P Q := by
  obtain ⟨c,t,i,u⟩ := lottery h.toTerms ⟨h.strict.1.le,h.strict.2.le⟩
  intro ok
  have e := (criterion h u P Q).mp ok
  have all := full (P b) (Q b) covered
  cases b
  · linarith [u.sum,u.grab,e.1]
  · obtain ⟨r,v,k,_⟩ := ok
    obtain ⟨t',i',mix,g⟩ := response h k true
    have z := mix.symm.trans (determined h k u true).2
    have eq : i' = i := congrArg Mix.inner z
    linarith [e.2,g.small]

#print axioms ordinary
#print axioms criterion
#print axioms impossible

end
end RoleChannel
