import Mixing

/-! For two linear records, names can be chosen invariant under
changes invisible to one side. Pick a common base on each orbit, then
look at the possible integer displacements from that base. -/
set_option autoImplicit false
namespace JointDecision.Reports

variable {V M : Type} [AddCommGroup V] [AddCommGroup M]
  {f : Maps V M} {v w u : V} {x y : ℤ}

def related (f : Maps V M) (v w : V) := ∃ x, cross f v w x

omit [AddCommGroup V] [AddCommGroup M] in
theorem hasBase (f : Maps V M) (v : V) : ∃ u, related f u v :=
  ⟨v,0,cross.refl f v⟩

noncomputable def base (f : Maps V M) (v : V) := (hasBase f v).choose

theorem sameBase (h : linear f) (p : cross f v w x) : base f v = base f w := by
  have ex : (fun u => related f u v) = (fun u => related f u w) := by
    funext u
    exact propext ⟨fun ⟨y,q⟩ => ⟨_,q.follow h p⟩,fun ⟨y,q⟩ => ⟨_,q.follow h (p.back h)⟩⟩
  have congr {S T : V → Prop} (e : S = T) (a : ∃ j, S j) (b : ∃ j, T j) :
      a.choose = b.choose := by subst T; rfl
  exact congr ex (hasBase f v) (hasBase f w)

def best (S : ℤ → Prop) (p : ℤ) :=
  S p ∧ (∀ z, S z → 0 ≤ z → 0 ≤ p ∧ p ≤ z) ∧ (p < 0 → ∀ z, S z → z ≤ p)

theorem canonical (S : ℤ → Prop) (ex : ∃ z, S z) : ∃ p, best S p := by
  classical
  by_cases ok : ∃ n : Nat, S n
  · refine ⟨Nat.find ok,Nat.find_spec ok,?_,by omega⟩
    intro z sz nonneg
    have hb := Nat.find_min' ok (m := z.toNat) (by rwa [Int.toNat_of_nonneg nonneg])
    omega
  · have neg : ∀ z, S z → z < 0 := by
      intro z sz
      by_contra ge
      exact ok ⟨z.toNat,by rwa [Int.toNat_of_nonneg (by omega)]⟩
    have other : ∃ n : Nat, S (- (n : ℤ)) := by
      obtain ⟨z,sz⟩ := ex
      have := neg z sz
      exact ⟨(-z).toNat,by rwa [Int.toNat_of_nonneg (by omega),neg_neg]⟩
    refine ⟨- (Nat.find other : ℤ),Nat.find_spec other,fun z sz ge =>
      False.elim (by have := neg z sz;omega),?_⟩
    intro _ z sz
    have := neg z sz
    have hb := Nat.find_min' other (m := (-z).toNat)
      (by rwa [Int.toNat_of_nonneg (by omega),neg_neg])
    omega

noncomputable def pos (f : Maps V M) (v : V) :=
  (canonical (cross f (base f v) v) (hasBase f v).choose_spec).choose

omit [AddCommGroup V] [AddCommGroup M] in
theorem chosen (f : Maps V M) (v : V) :
    best (cross f (base f v) v) (pos f v) :=
  (canonical _ (hasBase f v).choose_spec).choose_spec

theorem unique {S : ℤ → Prop} (a : best S x) (b : best S y) : x = y := by
  obtain ⟨sx,hx,lx⟩ := a
  obtain ⟨sy,hy,ly⟩ := b
  have := hx y sy
  have := hy x sx
  by_cases p : x < 0
  · have q : y < 0 := by omega
    have := lx p y sy
    have := ly q x sx
    omega
  · omega

theorem positions (h : linear f) (p : cross f v w x) :
    cross f (base f v) w (pos f v + x) ∧
    cross f (base f w) v (pos f w - x) ∧
    hidden f (pos f v + x - pos f w) := by
  have l := (chosen f v).1.follow h p
  have r := (chosen f w).1.follow h (p.back h)
  refine ⟨l,by rwa [sub_eq_add_neg],base f w,?_⟩
  rw [sameBase h p] at l
  rw [sub_eq_add_neg]
  exact l.follow h ((chosen f w).1.back h)

theorem noChange (h : linear f) (p : cross f v w 0) : pos f v = pos f w := by
  have a := chosen f v
  have b := chosen f w
  have eq : cross f (base f v) v = cross f (base f w) w := by
    rw [sameBase h p]
    funext i
    apply propext
    exact ⟨fun q => by simpa using q.follow h p,fun q => by simpa using q.follow h (p.back h)⟩
  rw [eq] at a
  exact unique a b

theorem step (h : linear f) (p : cross f v w 1) (b : pos f w ≠ 0) :
    pos f w = pos f v + 1 := by
  obtain ⟨l,r,_⟩ := positions h p
  rw [sameBase h p] at l
  rw [← sameBase h p] at r
  obtain ⟨_,vx,vy⟩ := chosen f v
  obtain ⟨_,wx,wy⟩ := chosen f w
  have := vx _ r
  have := wx _ l
  by_cases z : pos f v < 0
  · have k : pos f w < 0 := by omega
    have := vy z _ r
    have := wy k _ l
    omega
  · omega

end JointDecision.Reports
