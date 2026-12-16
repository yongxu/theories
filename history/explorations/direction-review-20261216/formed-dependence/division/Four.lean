import Divisors

namespace Division.Demo

def weights : Values I
  | none => 1
  | some none => 4
  | some (some _) => 2

theorem scale : Scale (three 1 1 1) weights := by
  rintro (_|(_|⟨⟩)) (_|(_|⟨⟩)) <;>
    simp [weights,three,gain,Fintype.sum_option]

theorem input (i : I) : weights i ∣ spike a 1 i := by
  by_cases e : i = a
  · subst i; exact one_dvd _
  simp [spike,e]

/-- Two successive gains of two. No single cut by multiples of four,
yet every transfer is divisible by four under both policies. -/
theorem four :
    ¬Barrier (three 1 1 1) (fun _ => True) a m 4 ∧
    (∀ L, (4:ℤ) ∣ influence (three 1 1 1) L a m) ∧
    (∀ L, Allowed (three 1 1 1) L → (4:ℤ) ∣ exchange (three 1 1 1) (spike a 1) L m) := by
  refine ⟨?_,fun L => scale.kept input L m,fun L ok => scale.paid input ok m⟩
  rintro ⟨side,h,k,cross⟩
  have edges := shares 1
  by_cases e : side b
  · have p := cross b m e k ⟨trivial,trivial,edges.2.2.1.rev⟩
    rw [swap,mb] at p
    exact (by decide : ¬(4:ℤ) ∣ 1*(1+1)) p
  · have p := cross a b h e ⟨trivial,trivial,edges.2.1⟩
    rw [ab] at p
    exact (by decide : ¬(4:ℤ) ∣ 1*(1+1)) p

theorem exact_four :
    Active (three 1 1 1) (fun _ => True) [(a,b),(b,m)] ∧
    influence (three 1 1 1) [(a,b),(b,m)] a m = 4 := by
  have off : ¬Meets (three 1 1 1) a m := by rw [(shares _).2.2.2]; decide
  have e := shares 1
  obtain ⟨h,g⟩ := moving_relay (live := fun _ => True) (by decide : a ≠ m) off
    ⟨trivial,trivial,e.2.1⟩ ⟨trivial,trivial,e.2.2.1.rev⟩
  refine ⟨h,g.trans ?_⟩
  change response (retain (three 1 1 1) b m) [(a,m)] a m = 4
  rw [one_use _ (by decide : a ≠ m),change _ (by decide : a ≠ m),am,ab,
    swap (three _ _ _ b),mb]
  decide

/-- The same four units reach the receiver if both transmissions
also debit the sources. The first sender changes sign, not the second leg. -/
theorem paid_four :
    Allowed (three 1 1 1) [(a,b),(b,m)] ∧
    exchange (three 1 1 1) (spike a 1) [(a,b),(b,m)] m = 4 := by
  let s := three 1 1 1
  have e := shares 1
  have first : gain (s a) (s b) = 2 := by rw [ab]; decide
  have second : gain (pay s a b b) (pay s a b m) = 2 := by
    rw [swap,survives (by decide : m ≠ a) (by decide : a ≠ b),
      change s (by decide : m ≠ b),swap (s m) (s a)]
    unfold s
    rw [mb,am,ab]; decide
  have h : Meets (pay s a b) b m := ⟨by decide,by rw [second]; decide⟩
  refine ⟨⟨e.2.1,h,trivial⟩,?_⟩
  change pass (pay s a b) (pass s (spike a 1) a b) b m m = 4
  simp only [pass,effect,if_true,if_neg (by decide : m ≠ b),if_neg (by decide : b ≠ a),
    if_neg (by decide : m ≠ a),spike,first,second]
  decide

end Division.Demo

namespace Division

theorem zero_after_payment {I K : Type} [Fintype K] [DecidableEq I]
    {s : Stock I K} {i j : I} (on : Meets s i j) :
    pay s i j i = (fun _ => 0) ↔ gain (s i) (s j) = 1 := by
  refine ⟨fun e => ?_,fun g => spent g⟩
  by_contra ne
  apply no_meeting (i := i) _ j on
  funext k
  have z := congrFun e k
  simp only [pay,if_true] at z
  have a : (1 - gain (s i) (s j)) * s i k = 0 := by rw [sub_mul,one_mul]; exact z
  exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (Ne.symm ne))

end Division
