import PrivateStop

/-! Remove the arbitrary-allocation hypothesis. At initial gain four,
an unknown length of one or two need not cost a separate label. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division

/-- 0 means wait, ±1 select the corresponding history. -/
def duty (f : ℤ → ℤ) (m u t : ℤ) := f (-(u*m)) = 0 ∧ f (t + u*m) = t

/-- x is the FIRST sender's share. The next sender can be either
that sender or the first recipient. Both original shares are bounded. -/
def within (B : ℕ) (f : ℤ → ℤ) :=
  ∀ x t : ℤ, (t = -1 ∨ t = 1) → - (B : ℤ) ≤ x → x ≤ B →
    - (B : ℤ) ≤ t-x → t-x ≤ B →
    duty f 3 x t ∧ duty f 35 (-(x*3)) t ∧ duty f 35 (t+x*3) t

def nearOrFar (z : ℤ) :=
  if -34 ≤ z ∧ z ≤ 34 then (z+1) % 3 - 1 else (z+1) % 35 - 1

private theorem farDuty (t u : ℤ) (cases : t = -1 ∨ t = 1) (off : u ≠ -t) :
    duty nearOrFar 35 u t := by
  unfold duty nearOrFar
  constructor <;> split <;> omega

theorem smallShares {B : ℕ} (small : B ≤ 11) : within B nearOrFar := by
  intro x t sign a b _ _
  refine ⟨?_, farDuty _ _ sign (by omega), farDuty _ _ sign (by omega)⟩
  unfold duty nearOrFar
  constructor <;> split <;> omega

/-- For B=12, first send 12 of total +1, or send 0 of total
−1 and then reverse. At the same site −36 must mean both wait and act. -/
theorem exactBound (B : ℕ) : (∃ f, within B f) ↔ B ≤ 11 := by
  constructor
  · rintro ⟨f, ok⟩
    by_contra! large
    have wait : f (-36) = 0 :=
      (ok 12 1 (.inr rfl) (by omega) (by omega) (by omega) (by omega)).1.1
    have act : f (-36) = -1 :=
      (ok 0 (-1) (.inl rfl) (by omega) (by omega) (by omega) (by omega)).2.2.2
    omega
  · exact fun small => ⟨_, smallShares small⟩

/-- Transport the three tests to the actual paid paths, not a choice
of independently assigned intermediate readings. -/
theorem onShortPath {I K : Type} [Fintype K] [DecidableEq I]
    {s : Stock I K} {i j : I} (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (four : gain (s i) (s j) = 4) {B : ℕ} {f : ℤ → ℤ} (ok : within B f)
    (v : Values I) (sign : v i + v j = -1 ∨ v i + v j = 1)
    (a : -(B : ℤ) ≤ v i ∧ v i ≤ B) (b : -(B : ℤ) ≤ v j ∧ v j ≤ B)
    (L : Plan I) (inside : internalTo i j L) (short : L.length ≤ 1) :
    let out := exchange s v (L ++ [(i,j)])
    Allowed s (L ++ [(i,j)]) ∧ f (out i) = 0 ∧ f (out j) = v i + v j := by
  obtain ⟨legal, left, right⟩ := terminalViews ne opp four.ge id v L inside
  have e := congrArg Prod.snd left
  have r := congrArg Prod.snd right
  simp only [localView, four] at e r
  refine ⟨legal, ?_⟩
  dsimp only
  rw [e, r]
  have orig := ok (v i) _ sign a.1 a.2 (by omega) (by omega)
  cases L with
  | nil => exact orig.1
  | cons p L =>
    have nil : L = [] := by simpa using short
    subst L
    rcases inside p (.head _) with rfl | rfl
    · have val : exchange s v [(i,j)] i = -(v i * 3) := by
        simp [exchange, pass, four]
        ring
      rw [val]
      exact orig.2.1
    · have val : exchange s v [(j,i)] i = v i + v j + v j * 3 := by
        simp [exchange, pass, ne, effect, swap (s j) (s i), four]
        ring
      rw [val]
      exact (ok (v j) _ sign b.1 b.2 (by omega) (by omega)).2.2

open JointDecision.Attempts Composite

def fromValue {X : Type*} (a b : X) (view : Unit × ℤ) :=
  let n := nearOrFar view.2
  if n = 0 then none else if n = -1 then some a else some b

/-- The local classifier supplies a complete policy including an effective
private refusal. It needs neither a depth report nor a size diagnostic. -/
theorem boundedRefusal {I K : Type} [Fintype K] [DecidableEq I]
    {s : Stock I K} {i j : I} (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (four : gain (s i) (s j) = 4) (v : Values I)
    (a : -11 ≤ v i ∧ v i ≤ 11) (b : -11 ≤ v j ∧ v j ≤ 11)
    {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h p q : Past}
    (fr : d.Free) (which : (v i + v j = -1 ∧ h = p) ∨ (v i + v j = 1 ∧ h = q)) :
    let act := quietOnStop (fromValue (restoreOne d p) (restoreOne d q))
    listens (fun n => n ≤ 1) (fun _ => ()) s v i j d h act act := by
  apply mayDecline
  intro L inside short
  obtain ⟨legal, stop, sign⟩ := onShortPath ne opp four (smallShares (B := 11) le_rfl)
    v (which.imp And.left And.left) a b L inside short
  refine ⟨legal, ?_, ?_⟩
  · simp [localView, fromValue, stop]
  · rcases which with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨_, by simp [localView, fromValue, sign, t], restores fr _⟩
    · exact ⟨_, by simp [localView, fromValue, sign, t], restores fr _⟩

variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {i j : I}
  {G : Type*} [Group G] [DecidableEq G] {d : Two G}

/-- The final direction can change. Each policy stays at its own site. -/
def eitherWay (s : Stock I K) (i j : I) (B : ℕ) (d : Two G) (p q : Past)
    (l r : Policy Unit G) :=
  ∀ (v : Values I) (h : Past), -(B : ℤ) ≤ v i ∧ v i ≤ B → -(B : ℤ) ≤ v j ∧ v j ≤ B →
    (v i + v j = -1 ∧ h = p) ∨ (v i + v j = 1 ∧ h = q) →
    listens (fun n => n ≤ 1) (fun _ => ()) s v i j d h l r ∧
    listens (fun n => n ≤ 1) (fun _ => ()) s v j i d h r l

theorem bothDirectionsIff (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (four : gain (s i) (s j) = 4) (fr : d.Free) (p q : Past) (B : ℕ) :
    (∃ l r, eitherWay s i j B d p q l r) ↔ B ≤ 11 := by
  have back := (swap (s j) (s i)).trans four
  have rev : ∀ k, s j k + s i k = 0 := fun k => (add_comm ..).trans (opp k)
  constructor
  · rintro ⟨l, r, ok⟩
    by_contra! large
    let v : Values I := fun k => if k = i then 12 else -11
    let w : Values I := fun k => if k = i then 0 else -1
    have a : v i = 12 := if_pos rfl
    have b : v j = -11 := if_neg ne.symm
    have c : w i = 0 := if_pos rfl
    have e : w j = -1 := if_neg ne.symm
    have short := (ok v q (by omega) (by omega) (.inr ⟨by omega, rfl⟩)).1
    have long := (ok w p (by omega) (by omega) (.inl ⟨by omega, rfl⟩)).2
    have idle := (forcedByStop short [] (by simp [internalTo]) (by simp)).2.1
    have inside : internalTo j i [(i,j)] := by simp [internalTo]
    obtain ⟨plan, sent, _⟩ := (forcedByStop long [(i,j)] inside (by simp)).2.2
    have x : localView (fun _ => ()) s v ([] ++ [(i,j)]) i = ((), -36) := by
      simp [localView, exchange, pass, a, four]
    have y : localView (fun _ => ()) s w ([(i,j)] ++ [(j,i)]) i = ((), -36) := by
      rw [(terminalViews ne.symm rev back.ge (fun _ => ()) w _ inside).2.2]
      rw [back, e, c]
      have val : exchange s w [(i,j)] j = -1 := by
        simp [exchange, pass, ne.symm, effect, c, e]
      rw [val]
      rfl
    change l (localView (fun _ => ()) s v ([] ++ [(i,j)]) i) false = none at idle
    change l (localView (fun _ => ()) s w ([(i,j)] ++ [(j,i)]) i) false = some plan at sent
    rw [x] at idle
    rw [y, idle] at sent
    contradiction
  · intro small
    let act := quietOnStop (fromValue (restoreOne d p) (restoreOne d q))
    refine ⟨act, act, ?_⟩
    intro v h hi hj signs
    constructor
    · exact boundedRefusal ne opp four v (by omega) (by omega) fr signs
    · rw [add_comm (v i)] at signs
      exact boundedRefusal ne.symm rev back v (by omega) (by omega) fr signs

end InTime.WhoActs
