import ThirdReply

/-! A bound for actual rounds, without supplying the roles in a trace.
A tie made by this protocol itself cannot give rise to the two
opposing remainders that another protocol can leave behind. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I] {m : I}
    {r t u v : State I K} {f : ℤ → Bool}

theorem threeChanges (h : Hub r.rows m) (z : r.data m = 0)
    (a : round f r t) (x : t ≠ r) (b : round f t u) (y : u ≠ t)
    (c : round f u v) (w : v ≠ u) :
    (∃ i j k, three f r m i j k ∧ t = meet r i m ∧ u = meet t m j ∧
      v = meet u j k ∧ New r.rows u.rows j k ∧ v.data k ≠ u.data k) ∧
    ∀ next, round f v next ↔ next = v := by
  obtain ⟨i,l,a'⟩ := consent a x
  obtain ⟨rfl,p⟩ := (inbound h z).mp a'
  obtain rfl := (matched h a').mp a
  have ht := (fire h a'.1.2.1).2.1
  obtain ⟨n,j,b'⟩ := consent b y
  obtain ⟨rfl,q⟩ := (outbound h z p).mp b'
  obtain rfl := (matched ht b').mp b
  have hu := (fire ht b'.1.2.1).2.1
  obtain ⟨o,k,c'⟩ := consent c w
  obtain ⟨rfl,go⟩ := (thirdIff h z p q o k).mp c'
  obtain rfl := (matched hu c').mp c
  obtain ⟨link,_,diff,_⟩ := thirdUse h z p q go
  exact ⟨⟨_,_,_,⟨a',b',c'⟩,rfl,rfl,rfl,link,diff⟩,(afterThird h z p q go).2⟩

/-- If the hub is full, the only admitted target has the sign
opposite to it. No untouched opposite pair can survive. -/
theorem noOpposites (h : Hub r.rows m) (active : r.data m ≠ 0)
    {j : I} (go : agrees f r m j) (cancels : (meet r m j).data j = 0) (k l : I) :
    0 ≤ (meet r m j).data k * (meet r m j).data l := by
  have ok := ((fromFull h active).mp go.1).2.2
  have same (i : I) : 0 ≤ r.data m * (meet r m j).data i := by
    by_cases im : i = m
    · rw [im,(fire h go.1.2.1).2.2.1,mul_zero]
    by_cases ij : i = j
    · rw [ij,cancels,mul_zero]
    rw [(OpenContact.untouched h go.1.2.1 im ij).2]
    exact le_of_not_gt fun neg => ij (go.2.1 i ((fromFull h active).mpr ⟨rfl,neg,ok⟩))
  have prod := mul_nonneg (same k) (same l)
  rw [mul_mul_mul_comm] at prod
  exact nonneg_of_mul_nonneg_right prod (mul_self_pos.mpr active)

/-- Hence no two further rounds can alter the graph. -/
theorem afterOwnTie (h : Hub r.rows m) (active : r.data m ≠ 0)
    {j : I} (go : agrees f r m j) (cancels : (meet r m j).data j = 0) (g : ℤ → Bool) :
    ¬changesLinks g (meet r m j) := by
  rw [twoIff (fire h go.1.2.1).2.1 cancels]
  rintro ⟨k,l,_,q⟩
  exact (noOpposites h active go cancels k l).not_gt q.1

end Division.Return.Replies
