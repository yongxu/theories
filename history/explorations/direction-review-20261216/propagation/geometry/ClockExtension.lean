import Transit
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Abel

/-! A supporting additive clock on an abelian group. The argument works
before any spatial vector space, any real scalar multiplication on
displacements or any spatial dimension has been specified. -/
namespace Relay.Gauge
noncomputable section
open Set
variable {G : Type*} [AddCommGroup G] (p : Gauge G)

/-- A partially assigned clock, represented by its graph. -/
def Safe (H : AddSubgroup (G × ℝ)) := ∀ z ∈ H, z.2 ≤ p.time z.1

variable {p} {H : AddSubgroup (G × ℝ)}

theorem Safe.unique (h : p.Safe H) {x : G} {a b : ℝ}
    (u : (x,a) ∈ H) (v : (x,b) ∈ H) : a = b := by
  have e := h _ (H.sub_mem u v)
  have f := h _ (H.sub_mem v u)
  simp only [Prod.snd_sub,Prod.fst_sub,sub_self,p.zero] at e f
  linarith

/-- Cross-multiply lower and upper constraints on the new reading.
The unknown displacement cancels between the two bounds. -/
theorem Safe.interval (h : p.Safe H) (x : G) {z w : G × ℝ} (a : z ∈ H) (b : w ∈ H)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (z.2 - p.time (z.1 - n • x)) / n ≤ (p.time (w.1 + m • x) - w.2) / m := by
  have e := h _ (H.add_mem (H.nsmul_mem a m) (H.nsmul_mem b n))
  simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,nsmul_eq_mul] at e
  have g := p.triangle (m • (z.1 - n • x)) (n • (w.1 + m • x))
  have eq : m • (z.1 - n • x) + n • (w.1 + m • x) = m • z.1 + n • w.1 := by
    rw [nsmul_sub,nsmul_add,smul_comm m n x]; abel
  rw [eq,p.copies,p.copies] at g
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)).mpr
  linarith

/-- Add one more displacement with all its integer multiples. -/
theorem Safe.extend (h : p.Safe H) (x : G) :
    ∃ r : ℝ, p.Safe (H ⊔ AddSubgroup.zmultiples (x,r)) := by
  let A : Set ℝ := {u | ∃ z ∈ H, ∃ n : ℕ, 0 < n ∧ u = (z.2 - p.time (z.1 - n • x))/n}
  have alive : A.Nonempty := ⟨_,0,H.zero_mem,1,by decide,rfl⟩
  have up {w : G × ℝ} (b : w ∈ H) {m : ℕ} (hm : 0 < m) :
      ∀ u ∈ A, u ≤ (p.time (w.1 + m • x) - w.2)/m := by
    rintro _ ⟨z,a,n,hn,rfl⟩
    exact h.interval x a b hn hm
  have bounded : BddAbove A := ⟨_,up H.zero_mem (show 0 < 1 by decide)⟩
  refine ⟨sSup A,?_⟩
  intro u mem
  obtain ⟨z,a,y,b,rfl⟩ := AddSubgroup.mem_sup.mp mem
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp b
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg k
  · simp only [natCast_zsmul,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul]
    by_cases q : n = 0
    · simpa [q] using h _ a
    have hn := Nat.pos_of_ne_zero q
    have e := (le_div_iff₀' (Nat.cast_pos.mpr hn)).mp (csSup_le alive (up a hn))
    linarith
  · simp only [neg_zsmul,natCast_zsmul,Prod.snd_sub,Prod.fst_sub,
      Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul,← sub_eq_add_neg]
    by_cases q : n = 0
    · simpa [q] using h _ a
    have hn := Nat.pos_of_ne_zero q
    have e := (div_le_iff₀' (Nat.cast_pos.mpr hn)).mp
      (le_csSup bounded (show (z.2-p.time (z.1-n • x))/n ∈ A from ⟨z,a,n,hn,rfl⟩))
    linarith

theorem Safe.full (h : p.Safe H) :
    ∃ f : G →+ ℝ, (∀ z ∈ H, f z.1 = z.2) ∧ ∀ x, f x ≤ p.time x := by
  classical
  have inc : ∀ c ⊆ {K | p.Safe K}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ {K | p.Safe K}, ∀ z ∈ c, z ≤ ub := by
    intro c sub chain y mem
    haveI : Nonempty c := ⟨⟨y,mem⟩⟩
    let K := fun t : c => t.val
    have dir : Directed (· ≤ ·) K := directedOn_iff_directed.mp chain.directedOn
    refine ⟨iSup K,?_,fun z m => le_iSup K ⟨z,m⟩⟩
    intro u a
    obtain ⟨i,b⟩ := (AddSubgroup.mem_iSup_of_directed dir).mp a
    exact (sub i.property : p.Safe i.val) u b
  obtain ⟨K,sub,safe,top⟩ := zorn_le_nonempty₀ {U | p.Safe U} inc H h
  change p.Safe K at safe
  have full (x : G) : ∃ r, (x,r) ∈ K := by
    obtain ⟨r,e⟩ := safe.extend x
    have b : K ⊔ AddSubgroup.zmultiples (x,r) ≤ K := top e le_sup_left
    exact ⟨r,b (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))⟩
  choose f hf using full
  let g : G →+ ℝ :=
    { toFun := f
      map_zero' := safe.unique (hf _) K.zero_mem
      map_add' := fun a b => safe.unique (hf _) (K.add_mem (hf a) (hf b)) }
  exact ⟨g,fun z a => safe.unique (hf _) (sub a),fun x => safe _ (hf x)⟩

variable (p)
theorem support (x : G) : ∃ f : G →+ ℝ, (∀ y, f y ≤ p.time y) ∧ f x = p.time x := by
  have safe : p.Safe (AddSubgroup.zmultiples (x,p.time x)) := by
    intro z h
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg k
    · simp only [natCast_zsmul,Prod.smul_snd,Prod.smul_fst,nsmul_eq_mul,p.copies,le_refl]
    · simp only [neg_zsmul,natCast_zsmul,Prod.snd_neg,Prod.fst_neg,Prod.smul_snd,
        Prod.smul_fst,nsmul_eq_mul]
      exact (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (p.pos _))).trans (p.pos _)
  obtain ⟨f,h,b⟩ := safe.full
  exact ⟨f,b,h _ (AddSubgroup.mem_zmultiples _)⟩

end
end Relay.Gauge
