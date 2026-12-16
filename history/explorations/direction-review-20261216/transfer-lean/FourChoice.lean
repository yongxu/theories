import Hidden

/-!
# All pools and all order restrictions at the first nontrivial binary signal

For gcd (2m,n) = 4 an offered source can supply either 0 or 2. We
derive the criterion even when the only candidates were themselves
involved in the earlier changes. The admissible orders may be a
strict subset of the permutations of a single occurrence list.
-/

namespace FourChoice

open Contact Remaining Influence Signal Hidden
open JumpReading (modulus)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (m n : Nat) (e : Edge G)

def Several (pool : Word G) : Prop :=
  ∃ a ∈ pool, ∃ b ∈ pool, a.dst = e.dst ∧ b.dst = e.dst ∧ a.src ≠ b.src

instance (pool : Word G) : Decidable (Several e pool) := by
  unfold Several
  infer_instance

private theorem orient {pool : Word G} (many : Several e pool) (ne : e.src ≠ e.dst) :
    ∃ a ∈ pool, ∃ b ∈ pool, a.dst = e.dst ∧ b.dst = e.dst ∧ a.src ≠ b.src ∧
      a.src ≠ e.src ∧ b.src ≠ e.dst := by
  obtain ⟨a,ha,b,hb,da,db,diff⟩ := many
  by_cases eq : a.src = e.src
  · exact ⟨b,hb,a,ha,db,da,diff.symm,fun p => diff (eq.trans p.symm),
      fun p => ne (eq.symm.trans p)⟩
  by_cases h : b.src = e.dst
  · exact ⟨b,hb,a,ha,db,da,diff.symm,fun p => ne (p.symm.trans h),
      fun p => diff (p.trans h.symm)⟩
  exact ⟨a,ha,b,hb,da,db,diff,eq,h⟩

theorem noContest (pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (one : ¬ Several e pool) : Wins m n e pool mask allow := by
  cases h : Seed.search (fun b : Edge G => b.dst = e.dst) pool with
  | none =>
    refine ⟨fun _ => none,?_⟩
    rintro _ ⟨_,b,mem,solved⟩
    exact False.elim (Seed.missed h b mem solved.1)
  | some a =>
    obtain ⟨mem,dst⟩ := Seed.found h
    refine sole m n e pool mask allow a ?_
    intro b hb db
    have eq : a.src = b.src :=
      Decidable.of_not_not (fun ne => one ⟨a,mem,b,hb,dst,db,ne⟩)
    have d := dst.trans db.symm
    cases a
    cases b
    cases eq
    cases d
    rfl

private theorem covers (g : modulus m n = 4) (w pool : Word G) (a b : Edge G)
    (ha : a ∈ pool) (hb : b ∈ pool) (da : a.dst = e.dst) (db : b.dst = e.dst)
    (z : Field V) (even : z a.src % 2 = 0) (odd : z b.src % 2 = 1) :
    Possible m n e w pool z := by
  have par : back (e :: w) z e.dst % 2 = z e.dst % 2 := parity _ _ _
  have alt : ask m n e w z = 0 ∨ ask m n e w z = 2 := by
    rw [ask,query,Int.one_mul,g]
    omega
  rcases alt with h|h
  · refine ⟨a,ha,da,?_⟩
    rw [h,g]
    omega
  · refine ⟨b,hb,db,?_⟩
    rw [h,g]
    omega

/-- Necessity holds even if every other ordering is forbidden. -/
theorem necessary (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    {pool : Word G} (many : Several e pool) {mask : V → Int} {allow : Word G → Prop}
    {w : Word G} (present : allow w) (win : Wins m n e pool mask allow) :
    Enough m n e w pool mask := by
  obtain ⟨a,ha,b,hb,da,db,diff,na,nb⟩ := orient e many ne
  intro i
  apply Decidable.byContradiction
  intro bad
  obtain ⟨out,x,conflict,src,dst,off⟩ := collision m n e room ne w pool mask i bad (unit b.src)
  let z := run (e :: w) x
  have pa : z a.src % 2 = 0 := by
    rw [show z a.src % 2 = x a.src % 2 from parity _ _ _]
    by_cases eq : a.src = e.dst
    · rw [eq,dst]; rfl
    · rw [off _ na eq,unit,if_neg diff]; rfl
  have pb : z b.src % 2 = 1 := by
    rw [show z b.src % 2 = x b.src % 2 from parity _ _ _]
    by_cases eq : b.src = e.src
    · rwa [eq]
    · rw [off _ eq nb,unit,if_pos rfl]; rfl
  have same (c : Edge G) (h : c ∈ pool) : bump i (mask i) z c.src = z c.src :=
    away _ _ _ (fun eq => out (Seed.memMap.mpr ⟨c,h,eq⟩))
  have works := covers m n e g w pool a b ha hb da db
  exact cannot m n e present conflict (works z pa pb)
    (works (bump i (mask i) z) (by rw [same a ha,pa]) (by rw [same b hb,pb])) win

theorem ordersIff (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (present : allow w) (orders : ∀ v, allow v → v.Perm w) :
    Wins m n e pool mask allow ↔ (Several e pool → Enough m n e w pool mask) := by
  constructor
  · exact fun win many => necessary m n e g room ne many present win
  · intro ok
    by_cases many : Several e pool
    · refine winsOfOrder m n e (ok many) ?_
      intro v mem z
      have h := ContactOrder.forgetOrderFour ((orders v mem).symm.cons e) z e.dst
      rw [ask,ask,query,query,g,Int.add_emod (back _ _ _),h,← Int.add_emod]
    · exact noContest m n e pool mask allow many

#print axioms noContest
#print axioms necessary
#print axioms ordersIff

end FourChoice
