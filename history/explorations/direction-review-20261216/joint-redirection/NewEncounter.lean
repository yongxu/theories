import TwoAreNeeded
import OnlyOneRun

/-! A row that has vanished cannot resume its old contacts. A later
division may nevertheless create a new contact in that family. Only
division and conservation of the reading are assumed. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] {s : Stock I K} {p : I}
    {t : Stock (Option I) (Option K)}

theorem fromZero (z : s p = 0) (e : Event s p t) :
    gain (t none) (t (some p)) = (t none none)^2 ∧
    ∀ k, t none k + t (some p) k = 0 := by
  have split : Split s p t := e.rigid (by simp [z])
  exact ⟨split.siblings,fun k => by rw [e.balance,z]; cases k <;> rfl⟩

variable [DecidableEq I]

def portion (v : Values I) (p : I) (y : ℤ) : Values (Option I)
  | none => y
  | some q => if q = p then v p - y else v q

theorem anyShare (v : Values I) (p : I) (y : ℤ) : inherits v p (portion v p y) :=
  ⟨by simp [portion],fun _ h => by simp [portion,h]⟩

/-- A mere nonzero coupling suffices for another contact. To recover
every old total at the receiver, whatever the split, requires a unit. -/
theorem restoresIff (z : s p = 0) (e : Event s p t) (v : Values I) :
    (∀ u, inherits v p u → Division.send t u none (some p) (some p) = v p) ↔
      Cut.UnitGain (t none none) := by
  rw [show Cut.UnitGain (t none none) ↔ (t none none)^2 = 1 from
    (sq_eq_one_iff).symm]
  constructor
  · intro all
    have h := all _ (anyShare v p 1)
    simp [effect,portion,(fromZero z e).1] at h
    omega
  · intro unit u h
    rw [effect,if_pos rfl,(fromZero z e).1,unit,mul_one,add_comm,h.1]

structure Rejoined {J H : Type} [Fintype H] [DecidableEq J] (r : Stock J H)
    (v : Values J) (i j : J) (x : ℤ) : Prop where
  possible : Meets r i j
  kept : Division.send r v i j j = x
  paid : pass r v i j j = x
  empty : retain r i j j = 0
  both : pay r i j i = 0 ∧ pay r i j j = 0

theorem addTogether {i j : I} (ne : i ≠ j) (gainOne : gain (s i) (s j) = 1)
    (opp : ∀ k, s i k + s j k = 0) {v : Values I} {x : ℤ} (value : v i + v j = x) :
    Rejoined s v i j x := by
  have gone : retain s i j j = 0 := by
    funext k
    rw [retained,tilt,gainOne,one_mul,add_comm,opp]
    rfl
  refine ⟨⟨ne,by rw [gainOne];decide⟩,?_,?_,gone,spent gainOne,?_⟩
  · rw [effect,if_pos rfl,gainOne,mul_one,add_comm,value]
  · rw [(passes_unit v ne gainOne).2,add_comm,value]
  · funext k; rw [pay,if_neg ne.symm,gone]

theorem rejoin (z : s p = 0) (e : Event s p t) (fresh : Cut.UnitGain (t none none))
    {v : Values I} {u : Values (Option I)} (h : inherits v p u) (δ : Values (Option I)) :
    let x := v p + δ none + δ (some p)
    Rejoined t (u + δ) none (some p) x ∧ Rejoined t (u + δ) (some p) none x := by
  obtain ⟨g,opp⟩ := fromZero z e
  rw [sq_eq_one_iff.mpr fresh] at g
  have eq := h.1
  refine ⟨addTogether (by simp) g opp ?_,
    addTogether (by simp) (by rw [swap,g]) (fun k => by rw [add_comm,opp]) ?_⟩ <;>
    simp only [Pi.add_apply] <;> omega

end JointDecision.Field
