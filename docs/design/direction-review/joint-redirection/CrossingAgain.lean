import Descendants

/-!
The last event is an actual cross-cut contact whose coefficient has
property P. Count only the earlier divisions. Any number of intervening
contacts under either law is allowed.
Input values do not enter the test for a possible contact.
-/
set_option autoImplicit false
namespace JointDecision.Field.Cut
open Division

inductive Mode | whole | sharing

inductive Reach (m : Mode) (P : ℤ → Prop) :
    {I K : Type} → Stock I K → (I → Bool) → ℕ → Prop
  | hit {I K : Type} [Fintype K] {s : Stock I K} {b : I → Bool} {i j : I} :
      b i ≠ b j → Meets s i j → P (gain (s i) (s j)) → Reach m P s b 0
  | keep {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {b : I → Bool} {i j : I}
      {n : ℕ} : Meets s i j → Reach m P (retain s i j) b n → Reach m P s b n
  | pay {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {b : I → Bool} {i j : I}
      {n : ℕ} : Meets s i j → Reach m P (Division.pay s i j) b n → Reach m P s b n
  | divide {I K : Type} {s : Stock I K} {p : I} {t : Stock (Option I) (Option K)}
      {b : I → Bool} {n : ℕ} : Event s p t → (m = .whole → Split s p t) →
      Reach m P t (heirs b p) n → Reach m P s b (n+1)

variable {I K : Type} {s : Stock I K} {b : I → Bool} {d : ℤ} {n : ℕ}
    {m : Mode} {P : ℤ → Prop}

theorem Reach.lower (found : Reach m P s b n) (choice : d ≠ 0 → m = .whole ∨ n = 0)
    (barrier : Divides s b d) : ∃ r, r ≠ 0 ∧ d ∣ r ∧ P r := by
  induction found with
  | hit ne on ok => exact ⟨_,on.2,barrier.amount ne,ok⟩
  | keep _ _ ih => exact ih choice (barrier.keep _ _)
  | pay _ _ ih => exact ih choice (barrier.pay _ _)
  | divide event strict _ ih =>
    have hard : d ≠ 0 → m = .whole := fun nz => (choice nz).resolve_right (Nat.succ_ne_zero _)
    exact ih (fun nz => Or.inl (hard nz)) (barrier.fork event fun nz => strict (hard nz))

theorem never (h : Divides s b 0) (m : Mode) (P : ℤ → Prop) (n : ℕ) :
    ¬ Reach m P s b n := by
  intro found
  obtain ⟨_,nz,dvd,_⟩ := found.lower (d := 0) (by simp) h
  exact nz (zero_dvd_iff.mp dvd)

def alone [DecidableEq I] (p : I) (i : I) : Bool := decide (i = p)

/-- New internal interactions are not excluded.
None can regain contact with the other families via these laws. -/
theorem afterZero [DecidableEq I] {p : I} (gone : s p = 0) (m : Mode) (P : ℤ → Prop) (n : ℕ) :
    ¬Reach m P s (alone p) n := by
  apply never
  intro i j off k
  by_cases ip : i = p
  · simp [ip,gone]
  by_cases jp : j = p
  · simp [jp,gone]
  simp [alone,ip,jp] at off

end JointDecision.Field.Cut
