import AnySender

/-!
An additional coupling protocol. In one round, proposals and replies
can travel on the existing links at once. The common sending test f
only sees the local reading. Each endpoint requires a single partner.
There is no ordered list of trials or choice of an initiator.
-/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact Amount
variable {I K : Type} [Fintype K] {r : State I K} {m i j : I} {f : ℤ → Bool}

def strong (x : Row K) (n : ℤ) :=
  let p := fromValue n x x
  p.x*p.y < -(p.x*p.x)

def asks (f : ℤ → Bool) (r : State I K) (i j : I) :=
  let n := r.data i
  let p := fromValue n (r.rows i) (r.rows j)
  f n = true ∧ 0 < p.x*p.y ∧
    ((r.data j = 0 ∧ strong (r.rows j) p.y) ∨
     (p.y * r.data j < 0 ∧ strong (r.rows i) n))

def agrees (f : ℤ → Bool) (r : State I K) (i j : I) :=
  asks f r i j ∧ (∀ k, asks f r i k → k = j) ∧ ∀ k, asks f r k j → k = i

theorem power (x : Row K) {n : ℤ} (ne : n ≠ 0) : strong x n ↔ 1 < size x := by
  dsimp only [strong]
  rw [driven,(trace x x).1]
  change n*1 * (n * gain x x) < -(n*1 * (n*1)) ↔ _
  rw [mul_one,← mul_assoc,← mul_neg_one (n*n),
    mul_lt_mul_iff_of_pos_left (mul_self_pos.mpr ne)]
  unfold size;omega

theorem whereStrong (h : Hub r.rows m) (i : I) {n : ℤ} (ne : n ≠ 0) :
    strong (r.rows i) n ↔ i = m := by
  rw [power _ ne]
  by_cases e : i = m
  · subst i; simp [h.large]
  rw [h.unit _ e];simp [e]

theorem onLink (h : Hub r.rows m) :
    asks f r i j ↔ f (r.data i) = true ∧ r.data i ≠ 0 ∧ Ready r.rows i j ∧
      ((r.data j = 0 ∧ j = m) ∨ (r.data i * r.data j < 0 ∧ i = m)) := by
  dsimp only [asks]
  change (f (r.data i) = true ∧ accepts r.rows r.data i j ∧ _) ↔ _
  rw [admissible h]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨nz,on⟩,q⟩
    have y : (fromValue (r.data i) (r.rows i) (r.rows j)).y = r.data i := by
      rw [driven,(trace _ _).1];simp [times,on.2.1]
    rw [y,whereStrong h _ nz,whereStrong h _ nz] at q
    exact ⟨nz,on,q⟩
  · rintro ⟨nz,on,q⟩
    have y : (fromValue (r.data i) (r.rows i) (r.rows j)).y = r.data i := by
      rw [driven,(trace _ _).1];simp [times,on.2.1]
    refine ⟨⟨nz,on⟩,?_⟩
    rw [y,whereStrong h _ nz,whereStrong h _ nz]
    exact q

theorem intoEmpty (h : Hub r.rows m) (silent : r.data m = 0) :
    asks f r i j ↔ j = m ∧ r.data i ≠ 0 ∧ f (r.data i) = true := by
  rw [onLink h]
  constructor
  · rintro ⟨yes,ne,_,⟨_,e⟩|⟨_,e⟩⟩
    · exact ⟨e,ne,yes⟩
    · exact (ne (e ▸ silent)).elim
  · rintro ⟨rfl,nz,yes⟩
    have d : i ≠ j := by rintro rfl;contradiction
    exact ⟨yes,nz,(h.forward d).reverse,.inl ⟨silent,rfl⟩⟩

theorem fromFull (h : Hub r.rows m) (active : r.data m ≠ 0) :
    asks f r i j ↔ i = m ∧ r.data m * r.data j < 0 ∧ f (r.data m) = true := by
  rw [onLink h]
  constructor
  · rintro ⟨yes,_,_,⟨z,e⟩|⟨neg,rfl⟩⟩
    · exact (active (e ▸ z)).elim
    · exact ⟨rfl,neg,yes⟩
  · rintro ⟨rfl,neg,yes⟩
    have d : j ≠ i := by rintro rfl;exact (mul_self_nonneg _).not_gt neg
    exact ⟨yes,active,h.forward d,.inr ⟨neg,rfl⟩⟩

end Division.Return.Replies
