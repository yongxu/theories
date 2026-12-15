import CommonWord

/-! Release the requirement that every register obey the same
instruction. Besides the original keys, permit at most
two disjoint swaps of neighboring registers in one step. All individual transport tests remain unchanged. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

def Edge (D : TrackPlan G) (i j : Site G) := ∃ d, D.swap d i = j

variable {i j a b : Site G}

theorem Edge.back (p : D.Edge i j) : D.Edge j i := by
  obtain ⟨d,rfl⟩ := p
  exact ⟨_,D.inverse d _⟩

theorem loop (D : TrackPlan G) (i : Site G) : D.Edge i i := by
  rcases i with ⟨x,k,j⟩
  by_cases h : j = 0
  · exact ⟨.spur 1,by simp [swap,h,pair]⟩
  · exact ⟨.row 0,by simp [swap,h]⟩

def localKeys (D : TrackPlan G) : Lab (State G) := fun f =>
  ∃ σ : Site G → Site G, Function.Involutive σ ∧ (∀ i, D.Edge i (σ i)) ∧
    (D.controls f ∨ ∃ i j a b, ∀ t, t ≠ i → t ≠ j → t ≠ a → t ≠ b → σ t = t) ∧
    f = fun z i => z (σ i)

theorem included (D : TrackPlan G) : ∀ f, D.controls f → D.localKeys f := by
  rintro f ⟨d,rfl⟩
  exact ⟨D.swap d,D.inverse d,fun _ => ⟨d,rfl⟩,.inl ⟨d,rfl⟩,rfl⟩

theorem local_undo {f : State G → State G} (h : D.localKeys f) : Function.Involutive f := by
  obtain ⟨σ,r,_,_,rfl⟩ := h
  intro z
  ext i
  exact congrArg z (r i)

theorem local_direct (D : TrackPlan G) (i j : Site G) :
    (survey G).Direct D.localKeys i j ↔ (survey G).Direct D.controls i j := by
  constructor
  · rintro ⟨_,⟨σ,inv,r,_,rfl⟩,x,y,q,k⟩
    have p : σ j = i := by
      by_contra n
      exact k (q.2 _ n)
    exact (D.adjacent _ _).mpr (show D.Edge i j from p ▸ (r j).back)
  · rintro ⟨f,t,h⟩
    exact ⟨f,D.included f t,h⟩

theorem solo (D : TrackPlan G) (n : ℕ) (i j : Site G) :
    Delivers D.localKeys n (port i) (port j) ↔ Delivers D.controls n (port i) (port j) := by
  constructor
  · intro r
    have trace : (survey G).Explained D.localKeys := by
      rintro _ ⟨σ,_,q,_,rfl⟩ x y k diff
      exact ⟨_,diff,(D.local_direct _ _).mpr ((D.adjacent _ _).mpr (q k).back)⟩
    have q : (survey G).Via D.localKeys n i j := r.via trace (writable i)
    apply D.direct_iff.mpr
    clear r
    induction q with
    | stay => exact .stay _
    | wait _ ih => exact .wait ih
    | next _ e ih => exact .next ih ((D.local_direct _ _).mp e)
  · rintro ⟨f,p,t⟩
    refine ⟨f,?_,t⟩
    clear t
    induction p with
    | empty => exact .empty
    | rest _ ih => exact .rest ih
    | next _ s ih => exact .next ih (D.included _ s)

theorem parallel_step (p : D.Edge i j) (q : D.Edge a b)
    (u : i ≠ a) (v : j ≠ b) (w : i ≠ b) (s : j ≠ a) :
    ∃ f, D.localKeys f ∧ Carries f i j ∧ Carries f a b := by
  classical
  let σ := fun t : Site G =>
    if t = i then j else if t = j then i else if t = a then b else if t = b then a else t
  have hi : σ i = j := by simp [σ]
  have hj : σ j = i := by by_cases k : i = j <;> simp [σ,k,Ne.symm]
  have ha : σ a = b := by simp [σ,u.symm,s.symm]
  have hb : σ b = a := by
    by_cases k : b = a <;> simp [σ,w.symm,v.symm,k,u.symm,s.symm]
  have part (t : Site G) : σ (σ t) = t ∧ D.Edge t (σ t) := by
    by_cases k : t = i
    · subst t; rw [hi,hj]; exact ⟨rfl,p⟩
    by_cases m : t = j
    · subst t; rw [hj,hi]; exact ⟨rfl,p.back⟩
    by_cases r : t = a
    · subst t; rw [ha,hb]; exact ⟨rfl,q⟩
    by_cases z : t = b
    · subst t; rw [hb,ha]; exact ⟨rfl,q.back⟩
    rw [show σ t = t by simp [σ,k,m,r,z],show σ t = t by simp [σ,k,m,r,z]]
    exact ⟨rfl,D.loop _⟩
  exact ⟨_,⟨σ,fun t => (part t).1,fun t => (part t).2,
    .inr ⟨i,j,a,b,fun t k m r z => by simp [σ,k,m,r,z]⟩,rfl⟩,
    fun z => congrArg z hj,fun z => congrArg z hb⟩

end
end Relay.TrackPlan
