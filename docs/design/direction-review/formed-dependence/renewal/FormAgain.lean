import Renew

/-! Relate the fresh-coordinate language of the preceding stage to the
actual pulse. A new name is not evidence of a new independent mode. -/
namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {i j k : I}

theorem extension (v : Row K) : size (extend v) = size v := by
  simp [size,gain,Fintype.sum_option,extend]

/-- Even if the old components may be shared, a fresh component cannot
be omitted in an energy-matched old-style division after full payment. -/
theorem needed (r : Ready s i j) {t : Stock (Option I) (Option K)}
    (e : Event (pay s i j) j t) :
    size (t none) + size (t (some j)) = size (s i) + size (s j) ↔
      (t none none)^2 = 1 + shared t j := by
  have net : total (t none) (t (some j)) = extend (pay s i j j) := by
    funext l; simpa [total,shift] using e.balance l
  have a := congrArg size net
  rw [weight,extension,(payment r.on r.2.1).2,weight,r.2.1,e.coupling] at a
  omega

theorem cannot_skip (r : Ready s i j) {t : Stock (Option I) (Option K)}
    (e : Event (pay s i j) j t)
    (cost : size (t none) + size (t (some j)) = size (s i) + size (s j)) :
    t none none ≠ 0 ∧ Meets t none (some j) := by
  have eq := (needed r e).mp cost
  have nn : 0 ≤ shared t j := Finset.sum_nonneg fun k _ => e.share k
  rw [e.criterion]
  constructor
  · intro z; rw [z,zero_pow (by decide : (2:Nat) ≠ 0)] at eq; omega
  · omega

def splitView (s : Stock I K) (i j : I) :=
  divide (pay s i j) j (fun _ => false) 1

def fold (r : Row K) (v : Row (Option K)) : Row K :=
  fun k => v (some k) + v none * r k

theorem children (r : Ready s i j) :
    Event (pay s i j) j (splitView s i j) ∧
    fold (back (s i) (s j)) (splitView s i j none) = step s i j i ∧
    fold (back (s i) (s j)) (splitView s i j (some j)) = step s i j j ∧
    (∀ l, l ≠ j → fold (back (s i) (s j)) (splitView s i j (some l)) = pay s i j l) := by
  refine ⟨(division _ _ _ _).event,?_,?_,?_⟩
  · funext k; simp [fold,splitView,divide,source]
  · funext k
    rw [target s r.1,(compute _ _ k).2]
    simp [fold,splitView,divide,(payment r.on r.2.1).2,total,shift,sub_eq_add_neg]
  · intro l n; funext k; simp [fold,splitView,divide,n]

/-- For the new role and any surviving bystander, the fresh description
always predicts zero. The folded one is equivalent precisely when the
return mode is orthogonal to that bystander. -/
theorem compare (r : Ready s i j) (a : k ≠ i) (b : k ≠ j) :
    (gain (splitView s i j (some k)) (splitView s i j none) =
      gain (step s i j k) (step s i j i) ↔ gain (s k) (back (s i) (s j)) = 0) ∧
    (gain (splitView s i j (some k)) (splitView s i j (some j)) =
      gain (step s i j k) (step s i j j) ↔ gain (s k) (back (s i) (s j)) = 0) := by
  have e : Split (pay s i j) j (splitView s i j) := division _ _ _ _
  have l : gain (splitView s i j none) (splitView s i j (some k)) = 0 := by
    rw [e.away k b,gain,Fintype.sum_option]; simp [splitView,divide,extend]
  have m := e.conservation b
  have q : pay s i j k = s k := by
    funext t; rw [pay,if_neg a,untouched _ b]
  rw [l,zero_add,q,(payment r.on r.2.1).2] at m
  have n : gain (s k) (forth (s i) (s j)) =
      gain (total (s i) (s j)) (s k) - gain (s k) (back (s i) (s j)) := by
    have p : forth (s i) (s j) = shift (total (s i) (s j)) (-1) (back (s i) (s j)) := by
      funext x; rw [(compute _ _ x).2,shift,total,shift]; ring
    rw [p,swap,shift_gain,swap (back _ _)]; ring
  rw [outside s a b,source,target s r.1,swap _ (splitView _ _ _ none),l,
    swap _ (splitView _ _ _ (some j)),m,n]
  omega

end Division.Return
