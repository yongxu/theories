import Meeting

/-! Only rows at distance at most t from the receiver may arrive by time t.
    Public layout, unlimited parallel relays, no other clock information. -/
set_option autoImplicit false
namespace Meeting
variable {P J : Type} {v : P → J → Prop} {a b : P} {t : Nat}

def Near (v : P → J → Prop) (b : P) (t : Nat) (i : P) :=
  ∃ m, m ≤ t ∧ Route v b i m

def available (v : P → J → Prop) (b : P) (t : Nat) (i : P) (j : J) :=
  v i j ∧ Near v b t i

theorem Route.restrict {m : Nat} (r : Route v b a m) (h : m ≤ t) :
    Route (available v b t) b a m := by
  induction r with
  | here => exact .here
  | @forward i k j n r hi hk ih =>
    have hn : n ≤ t := Nat.le_trans (Nat.le_succ _) h
    exact (ih hn).forward (j := j) ⟨hi,n,hn,r⟩ ⟨hk,n+1,h,r.forward hi hk⟩

theorem swap (h : Can v b a) : Can v a b := by
  apply cuts.mpr
  exact fun c ne => cuts.mp h c (Ne.symm ne)

/-- Even supplying the receiver all the rows within range cannot improve on
    the propagation of a single relative bit per reached participant. -/
theorem deadline : Can (available v b t) a b ↔ Near v b t a := by
  classical
  constructor
  · intro yes
    by_cases e : b = a
    · subst a; exact ⟨0,Nat.zero_le _,.here⟩
    obtain ⟨_,i,k,⟨_,hi⟩,⟨_,hk⟩,ne⟩ :=
      cuts.mp yes (fun i => decide (i = a)) (by simp [e])
    by_cases ia : i = a
    · exact ia ▸ hi
    · by_cases ka : k = a
      · exact ka ▸ hk
      · simp [ia,ka] at ne
  · rintro ⟨m,ht,r⟩
    exact swap (viaRoute (r.restrict ht))

theorem oneTick (ne : a ≠ b) :
    Can (available v b 1) a b ↔ Direct v a b := by
  rw [deadline,directIff ne]
  constructor
  · rintro ⟨m,h,r⟩
    cases r with
    | here => exact (ne rfl).elim
    | @forward i _ j n r hi hk =>
      have hz : n = 0 := by omega
      subst n
      cases r
      exact ⟨j,hk,hi⟩
  · rintro ⟨j,ha,hb⟩
    exact ⟨1,by decide,Route.here.forward hb ha⟩

end Meeting
