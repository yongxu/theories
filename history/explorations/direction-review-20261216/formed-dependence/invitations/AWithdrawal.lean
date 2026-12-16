import TwoEndings

/-! An action from the surrounding world may itself create the terms
for a response. No finite or infinite supply of such actions is inferred. -/
namespace Composite.Invitation
open Finset Mark
variable {H : Type*} [Group H] [DecidableEq H]
  {s : World H} {x y i : H}

/-- A pair whose last products still coincide with its present product.
The rest of the scene need not remember a thing, but must have no request. -/
def Remember (s : World H) (x y : H) :=
  enabled s.here x y ∧ x*y ∈ s.here ∧ s.note x = made (x*y) ∧
  s.note y = made (x*y) ∧ s.pending = ∅

instance (s : World H) (x y : H) : Decidable (Remember s x y) := by
  unfold Remember; infer_instance

theorem reply_ready (m : Remember s x y) :
    let t := meet s x y
    t.here = s.here.erase (x*y) ∧
    t.note x = ask true y ∧ t.note y = ask false x ∧
    (∀ i, Open t i ↔ i = x ∨ i = y) ∧
    ∀ i, Open t i → t.pair i = (x,y) := by
  obtain ⟨e,p,a,b,z⟩ := m
  have n : y ≠ x := fun k => e.2.2 (by rw [k])
  have f : (meet s x y).here = s.here.erase (x*y) := by
    change step _ _ _ = _
    rw [step,if_pos e,flip,if_pos p]
  have w : (meet s x y).note x = ask true y ∧
      (meet s x y).note y = ask false x := by
    simp [meet,e,changed,p,n,onLoss,inheritAt,a,b]
  have o : ∀ i, Open (meet s x y) i ↔ i = x ∨ i = y := by
    have l : enabled (meet s x y).here x y := stay e
    intro i
    constructor
    · intro h
      obtain ⟨v,k⟩ := pending_iff.mp h.1
      rw [f,mem_erase] at v
      by_cases r : i = x
      · exact .inl r
      by_cases u : i = y
      · exact .inr u
      rw [off_site r u v.1] at k
      have live : i ∈ s.pending := pending_iff.mpr ⟨v.2,k⟩
      rw [z] at live
      exact (notMem_empty _ live).elim
    · rintro (rfl|rfl)
      · simp only [Open,pending_iff,World.partner,w.1]
        exact ⟨⟨l.1,rfl⟩,l.2⟩
      · simp only [Open,pending_iff,World.partner,w.2]
        exact ⟨⟨l.2.1,rfl⟩,l.1,Ne.symm l.2.2⟩
  refine ⟨f,w.1,w.2,o,?_⟩
  intro i h
  rcases (o i).mp h with rfl|rfl <;>
    simp only [World.pair,World.partner,w.1,w.2] <;> rfl

/-- The parents' information is renewed. The old product's own memory
is not. The next rest state is ready for this pair again. -/
theorem renewed (m : Remember s x y) :
    let r := meet (meet s x y) x y
    Remember r x y ∧ r.here = s.here ∧ r.note (x*y) = blank ∧
    ∀ i, i ≠ x*y → r.note i = s.note i := by
  obtain ⟨e,p,a,b,z⟩ := m
  rw [two_made e p]
  have off : ∀ i, i ≠ x*y → touch s.note x y i = s.note i := by
    intro i n
    simp only [touch,if_neg n]
    split
    next h =>
      rcases h with rfl|rfl
      · exact a.symm
      · exact b.symm
    rfl
  have q : touch s.note x y (x*y) = blank := by
    simp [touch,(different e.2.2).1.symm,(different e.2.2).2.symm]
  dsimp only
  refine ⟨⟨e,p,by simp [touch],by simp [touch],?_⟩,rfl,q,off⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro i h
  obtain ⟨v,k⟩ := pending_iff.mp h
  change waiting (touch s.note x y i) = true at k
  by_cases n : i = x*y
  · rw [n,q] at k; exact Bool.false_ne_true k
  rw [off i n] at k
  have live : i ∈ s.pending := pending_iff.mpr ⟨v,k⟩
  rw [z] at live
  exact notMem_empty _ live

theorem returns_once (m : Remember s x y) {l : List H}
    (a : Follows (meet s x y) l) (b : Stopped (follow (meet s x y) l)) :
    (l = [x] ∨ l = [y]) ∧ follow (meet s x y) l = meet (meet s x y) x y := by
  obtain ⟨_,_,_,o,t⟩ := reply_ready m
  cases l with
  | nil => exact (b x ((o x).mpr (.inl rfl))).elim
  | cons i l =>
    obtain ⟨h,c⟩ := a
    have e : advance (meet s x y) i = meet (meet s x y) x y := by
      rw [advance,t i h]
    rw [e] at c
    have q := (renewed m).1.2.2.2.2
    rw [idle_end (no_requests q) c,follow,e]
    exact ⟨((o i).mp h).imp (by rintro rfl; rfl) (by rintro rfl; rfl),rfl⟩

theorem ready_again (m : Remember s x y) :
    Stopped s ∧ (meet s x y).here ≠ s.here ∧
    (∀ l, Follows (meet s x y) l → Stopped (follow (meet s x y) l) →
      let r := follow (meet s x y) l
      l.length = 1 ∧ r.here = s.here ∧ Remember r x y ∧ r.note (x*y) = blank) := by
  refine ⟨no_requests m.2.2.2.2,((forced m.1).mp rfl).1,?_⟩
  intro l a b
  obtain ⟨u,v⟩ := returns_once m a b
  obtain ⟨e,h,k,_⟩ := renewed m
  rw [v]
  exact ⟨by rcases u with rfl|rfl <;> rfl,h,e,k⟩

end Composite.Invitation
