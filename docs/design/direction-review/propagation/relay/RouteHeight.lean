import Timetables

/-! A sharp dual bound. Ignore sites on no complete route. On the
rest a scalar lower bound on every port-to-port path is equivalent
to a height assignment increasing by at most one per direct link. -/
namespace Relay.Medium
noncomputable section
open Set
variable {G W I O T : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} (M : Medium L P) (φ : G →+ ℝ)

def Live (i : I) :=
  (∃ x n, S.Via L n (P x M.ref).site i) ∧ (∃ y n, S.Via L n i (P y M.ref).site)

def Height :=
  ∃ f : I → ℝ, (∀ x, f (P x M.ref).site = φ x) ∧
    ∀ i j, M.Live i → M.Live j → S.Direct L i j → f j - f i ≤ 1

theorem on_route (f : I → ℝ)
    (p : ∀ i j, M.Live i → M.Live j → S.Direct L i j → f j - f i ≤ 1)
    {x : G} {j : I} {m : ℕ} (h : S.Via L m (P x M.ref).site j)
    (tail : ∃ y n, S.Via L n j (P y M.ref).site) :
    f j - f (P x M.ref).site ≤ m := by
  generalize u : (P x M.ref).site = i at h
  induction h with
  | stay => simp
  | wait _ ih =>
    rw [Nat.cast_add,Nat.cast_one]
    linarith [ih tail u]
  | @next n i j k prev edge ih =>
    subst i
    have next : S.Via L 1 j k := .next (.stay _) edge
    have back : ∃ y n, S.Via L n j (P y M.ref).site := by
      obtain ⟨y,m,t⟩ := tail
      exact ⟨y,_,next.serial t⟩
    have le := p j k ⟨⟨x,n,prev⟩,back⟩ ⟨⟨x,_,.next prev edge⟩,tail⟩ edge
    rw [Nat.cast_add,Nat.cast_one]
    linarith [ih back rfl]

def remaining (i : I) := {z : ℝ | ∃ y n, S.Via L n i (P y M.ref).site ∧ z = φ y - n}

theorem height_iff : M.Height φ ↔ ∀ x y n,
    S.Via L n (P x M.ref).site (P y M.ref).site → φ y - φ x ≤ n := by
  constructor
  · rintro ⟨f,atSite,step⟩ x y n q
    have k := M.on_route f step q ⟨y,0,.stay _⟩
    rwa [atSite,atSite] at k
  · intro h
    have bound (i) (p : M.Live i) : BddAbove (M.remaining φ i) := by
      obtain ⟨x,n,t⟩ := p.1
      refine ⟨φ x + n,?_⟩
      rintro _ ⟨y,m,q,rfl⟩
      have b := h x y _ (t.serial q)
      rw [Nat.cast_add] at b
      linarith
    refine ⟨fun i => sSup (M.remaining φ i),fun x => ?_,fun i j li lj e => ?_⟩
    · apply IsGreatest.csSup_eq
      refine ⟨⟨x,0,.stay _,by simp⟩,?_⟩
      rintro _ ⟨y,m,t,rfl⟩
      linarith [h x y m t]
    · rw [sub_le_iff_le_add]
      obtain ⟨y,m,t⟩ := lj.2
      apply csSup_le (show (M.remaining φ j).Nonempty from ⟨_,y,m,t,rfl⟩)
      rintro _ ⟨x,n,q,rfl⟩
      have one : S.Via L 1 i j := .next (.stay _) e
      have b := le_csSup (bound i li)
        (show φ x - (↑(1+n:ℕ) : ℝ) ∈ M.remaining φ i from ⟨_,_,one.serial q,rfl⟩)
      rw [Nat.cast_add,Nat.cast_one] at b
      linarith

theorem dual (trace : S.Explained L) (start : (P 0 M.ref).isolated)
    (channel : ∀ x y n, S.Via L n (P x M.ref).site (P y M.ref).site →
      Delivers L n (P x M.ref) (P y M.ref)) :
    M.Height φ ↔ ∀ x, φ x ≤ M.clock.rate x := by
  rw [M.height_iff,M.clock.lower_iff φ (fun n x => by rw [map_nsmul,nsmul_eq_mul])]
  constructor
  · intro h x
    simpa using h 0 x _ ((fastest (M.reach x)).via trace start)
  · intro h x y n t
    have b := h (y-x)
    rw [map_sub] at b
    exact b.trans (Nat.cast_le.mpr ((M.sends x y n).mp (channel x y n t)))

end
end Relay.Medium
