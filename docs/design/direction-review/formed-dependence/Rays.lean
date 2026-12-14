import Potential

namespace Contact.Square
variable {G : Type*} [Group G] {r : G → Nat} {s t : Nat → G} {w : Net G}

theorem Evolves.rays (p : Evolves r s t w) (i j : Nat) :
    (∃ g, w.h i j = carry g (s i)) ∧ (∃ g, w.v i j = carry g (t j)) := by
  constructor
  · induction j with
    | zero => exact ⟨1, by simp [p.bottom, carry]⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := (transported r (w.h i j) (w.v i j)).1
      exact ⟨b * a, by rw [p.up, hb, compose, ha]⟩
  · induction i with
    | zero => exact ⟨1, by simp [p.left, carry]⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := (transported r (w.h i j) (w.v i j)).2
      exact ⟨b * a, by rw [p.across, hb, compose, ha]⟩

theorem vacuum (g x : G) : carry g x = 1 ↔ x = 1 := by
  constructor
  · intro e
    rw [← undo g x, e]
    simp [carry]
  · rintro rfl
    simp [carry]

/-- No creation or destruction of an individual front by a collision. -/
theorem Evolves.support (p : Evolves r s t w) (i j : Nat) :
    (w.h i j = 1 ↔ s i = 1) ∧ (w.v i j = 1 ↔ t j = 1) := by
  obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := p.rays i j
  rw [hg, hk, vacuum, vacuum]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Test a change of outgoing transport, without prescribing what caused it. -/
def Hit (w : Net G) (i j : Nat) :=
  (w.h i (j+1), w.v (i+1) j) ≠ (w.h i j, w.v i j)

theorem Evolves.hit (p : Evolves r s t w) (i j : Nat) :
    Hit w i j ↔ ¬Commute (w.h i j) (w.v i j) := by
  rw [Hit, p.up, p.across, Prod.mk.eta, event]

theorem Evolves.where_hit (p : Evolves r s t w) {i j : Nat} (e : Hit w i j) :
    s i ≠ 1 ∧ t j ≠ 1 := by
  rw [p.hit] at e
  exact ⟨fun a => e (by rw [(p.support i j).1.mpr a]; exact Commute.one_left _),
    fun a => e (by rw [(p.support i j).2.mpr a]; exact Commute.one_right _)⟩

/-- Link changes are carried through an arbitrary empty interval. -/
theorem Evolves.free_h (p : Evolves r s t w) (i : Nat) {lo hi : Nat} (le : lo ≤ hi)
    (gap : ∀ j, lo ≤ j → j < hi → t j = 1) : w.h i hi = w.h i lo := by
  induction hi, le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [p.up, (p.support i j).2.mpr (gap j hj (by omega)), empty_v]
    exact ih (fun k hk lt => gap k hk (by omega))

theorem Evolves.free_v (p : Evolves r s t w) (j : Nat) {lo hi : Nat} (le : lo ≤ hi)
    (gap : ∀ i, lo ≤ i → i < hi → s i = 1) : w.v hi j = w.v lo j := by
  induction hi, le using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [p.across, (p.support i j).1.mpr (gap i hi (by omega)), empty_h]
    exact ih (fun k hk lt => gap k hk (by omega))

/-- The wake behind two finite inputs has no local relative reading at all,
even though outgoing fronts may still carry a record. -/
theorem blank_wake (p : Evolves r s t w) {f : Grid G} (q : Realizes w f)
    {m n : Nat} (hs : ∀ i ≥ m, s i = 1) (ht : ∀ j ≥ n, t j = 1)
    (i j : Nat) (hi : m ≤ i) (hj : n ≤ j) :
    f i j = f m n ∧ ¬Hit w i j := by
  constructor
  · induction i, hi using Nat.le_induction with
    | base =>
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => rw [q.2, (p.support m j).2.mpr (ht j hj), one_mul, ih]
    | succ i hi ih => rw [q.1, (p.support i j).1.mpr (hs i hi), one_mul, ih]
  · exact fun e => (p.where_hit e).1 (hs i hi)

/-- For the same geometry and arbitrary data, giving priority always to the
horizontal label forbids all influence back into that family of fronts. -/
theorem one_way (p : Evolves (fun _ => 0) s t w) (i j : Nat) :
    w.h i j = s i ∧ w.v i j = carry (product s 1 i) (t j) := by
  have h (k l : Nat) : w.h k l = s k := by
    induction l with
    | zero => exact p.bottom k
    | succ l ih => rw [p.up]; exact ih
  refine ⟨h i j, ?_⟩
  induction i with
  | zero => simp [product, p.left, carry]
  | succ i ih =>
    rw [p.across, product, compose, h, ih]
    rfl

/-- Multiplicative d'Alembert form in the commutative case. -/
theorem two_profiles {K : Type*} [CommGroup K] {rank : K → Nat}
    {a b : Nat → K} {net : Net K} (p : Evolves rank a b net)
    {f : Grid K} (q : Realizes net f) (i j : Nat) :
    f i j = product a 1 i * product b 1 j * f 0 0 ∧ ¬Hit net i j := by
  have rays (k l : Nat) : net.h k l = a k ∧ net.v k l = b l := by
    obtain ⟨⟨g, hg⟩, ⟨m, hm⟩⟩ := p.rays k l
    simp [hg, hm, carry, mul_assoc]
  refine ⟨?_, fun e => (p.hit i j).mp e (mul_comm _ _)⟩
  induction i with
  | zero =>
    induction j with
    | zero => simp [product]
    | succ j ih =>
      rw [q.2, (rays 0 j).2, ih]
      simp [product, mul_assoc]
  | succ i ih => rw [q.1, (rays i j).1, ih, product, mul_assoc, mul_assoc, mul_assoc]

end Contact.Square
