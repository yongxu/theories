import ReportClock
import Models
import Mathlib.Tactic.NormNum

/-! The event recorder may inspect the last live call. Only its prepared
output will reach the reader. The mathematical index of a history is never
an input to an action plan. -/
set_option autoImplicit false
namespace InTime

open JointDecision JointDecision.Hidden JointDecision.Attempts Composite Finset
noncomputable section

def powers : Finset Nat := {0, 2, 4}
abbrev Past := ↥powers

/-- The stored exponents are 2, 4, 6. The old construction subtracts two. -/
def history : Fin 3 ≃ Past where
  toFun i := ⟨2 * i.val, by fin_cases i <;> decide⟩
  invFun h := ⟨h.val / 2, by
    obtain ⟨i, hi⟩ := h
    simp [powers] at hi
    change i / 2 < 3
    omega⟩
  left_inv i := by apply Fin.ext; dsimp; omega
  right_inv h := by
    obtain ⟨i, hi⟩ := h
    apply Subtype.ext
    change 2 * (i / 2) = i
    simp [powers] at hi
    omega

theorem spaced : spacing powers ≠ 1 := by
  norm_num [spacing, powers, Finset.gcd_insert, Finset.gcd_singleton]
  decide

theorem reindex (p : Past → Prop) :
    width p = width (fun i => p (history i)) := by
  classical
  symm
  exact card_equiv history (by intro i; simp)

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G}

/-- A supplied instrument at the contact, with two equality tests.
Its fallback symbol also covers other calls outside the three histories. -/
def record (d : Two G) (p : Call G) : Fin 3 :=
  if p.2 = d.mark 0 then 0 else if p.2 = d.mark 2 then 1 else 2

theorem recorded (fr : d.Free) (i : Fin 3) :
    note d powers (record d) (history i) = i := by
  fin_cases i <;> simp [note, record, history, fr.mark_inj.eq_iff]

theorem origin (fr : d.Free) :
    ∃ L, ∀ i : Fin 3, ∃ p, Live d.seed (L ++ [p]) ∧
      run d.seed (L ++ [p]) = scene d powers (history i) ∧ record d p = i := by
  obtain ⟨L, all⟩ := saved fr powers (record d)
  refine ⟨L, fun i => ?_⟩
  obtain ⟨p, live, final, eq⟩ := all (history i)
  exact ⟨p, live, final, eq.trans (recorded fr i)⟩

def old (d : Two G) := former d (history 0)

theorem fails (fr : d.Free) : ∃ h, ∀ m, ¬ reacts d powers m h (old d) :=
  ⟨history 1, fun m ok => (by decide : (1 : Fin 3) ≠ 0)
    (history.injective ((oldResult fr _ _ m).mp ok).2)⟩

/- All and only the histories where a given adaptive script really
leaves the scene equal to the old scene with A erased. -/
open Classical in
def wins (d : Two G) (m : Nat) (plan : Plan G) : Finset (Fin 3) :=
  univ.filter fun i => reacts d powers m (history i) plan

theorem winIff (m : Nat) (plan : Plan G) (i : Fin 3) :
    i ∈ wins d m plan ↔ reacts d powers m (history i) plan := by
  simp [wins]

theorem capacity (fr : d.Free) (m : Nat) (plan : Plan G) :
    (wins d m plan).card ≤ m := by
  have b := (smallWidth _ _).mp (adapt fr (mt (blocks fr) spaced) m plan)
  rw [reindex] at b
  exact b

theorem implement (fr : d.Free) (m : Nat) (S : Finset (Fin 3)) (fits : S.card ≤ m) :
    ∃ plan, wins d m plan = S := by
  let p := fun h : Past => history.symm h ∈ S
  have size : width p = S.card := by
    rw [reindex]
    unfold width
    congr 1
    ext i
    simp [p]
  obtain ⟨plan, ok⟩ := (realizable fr (mt (blocks fr) spaced) (U := p) (k := m)).mpr
    ((smallWidth p m).mpr (size ▸ fits))
  refine ⟨plan, ?_⟩
  ext i
  rw [winIff, ok]
  simp [p]

end
end InTime
