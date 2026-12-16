import Chain

namespace Contact.Square.Six
open Three Expense

/-- Same world, more permitted interventions. Even where a waiver has
no effect, the broader test can see an edge to the next crossing. -/
theorem wider (i j : Nat) :
    Affects step (dense turn⁻¹) (i+2,j+1) (i+2,j+2) ∧
      ¬Depends (dense turn⁻¹) (i+2,j+1) (i+2,j+2) := by
  obtain ⟨u,m,f⟩ := intervene (w := dense turn⁻¹) (op := step) (fun _ _ => rfl)
    (next_fits weight) (i+2,j+1) (fun a b => (1,b*a⁻¹)) (by
      intro a b; simpa using freedom a b 1)
  have h := independent i j (i+2,j+2)
  exact ⟨⟨h.1,u,m, fun e => (e.mp (independent i (j+1) (0,0)).1).1
    (congrArg Prod.fst f)⟩, h.2⟩

theorem exchange :
    step other z = (other,y) ∧ step y z = (y,other) ∧ step y y = (1,1) := by
  have wo : weight other = 2 := Equiv.Perm.card_support_swap (by decide : (0 : M) ≠ 3)
  have wy : weight y = 2 := Equiv.Perm.card_support_swap (by decide : (0 : M) ≠ 4)
  have wz : weight z = 2 := Equiv.Perm.card_support_swap (by decide : (3 : M) ≠ 4)
  rw [horizontal (by decide : other ≠ z) (by omega),
      horizontal (by decide : y ≠ z) (by omega)]
  exact ⟨congrArg (Prod.mk other) (Equiv.swap_apply_apply other 3 4).symm,
    congrArg (Prod.mk y) ((Equiv.swap_apply_apply y 3 4).symm.trans (Equiv.swap_comm _ _)), by simp [step,nextPair,wy]⟩

/-- Two actual, effective contacts, both lost in the same alternative
history. Neither can influence the other, even via a path of broader tests.
Only the first three labels on either boundary are constrained. -/
theorem fork {w : Net Op} (law : Law step w)
    (a : w.h 0 0 = z) (b : w.h 1 0 = other) (c : w.h 2 0 = y)
    (d : w.v 0 0 = z) (e : w.v 0 1 = y) (f : w.v 0 2 = z) :
    Depends w (0,0) (1,2) ∧ Depends w (0,0) (2,1) ∧
    Hit w 1 2 ∧ Hit w 2 1 ∧
    ¬Relation.TransGen (Affects step w) (1,2) (2,1) ∧
    ¬Relation.TransGen (Affects step w) (2,1) (1,2) ∧
    ∃ u, Modify step w u (0,0) ∧ out u 0 0 = solve weight z z ∧
      ¬Meet u 1 2 ∧ ¬Meet u 2 1 := by
  have tile (i j : Nat) {r s : Op} (h : step (w.h i j) (w.v i j) = (r,s)) :
      w.h i (j+1) = r ∧ w.v (i+1) j = s :=
    Prod.mk.inj ((law i j).trans h)
  obtain ⟨h01,v10⟩ := tile 0 0 (by rw [a,d]; exact on_z : step _ _ = (1,1))
  obtain ⟨h11,v20⟩ := tile 1 0 (by rw [b,v10]; exact next_v_empty _ _ : step _ _ = (other,1))
  obtain ⟨h02,v11⟩ := tile 0 1 (by rw [h01,e]; exact next_h_empty _ _ : step _ _ = (1,y))
  obtain ⟨h12,v21⟩ := tile 1 1 (by rw [h11,v11]; exact yz.1 : step _ _ = (other,z))
  have v12 : w.v 1 2 = z := congrArg Prod.snd ((law 0 2).trans
    (by rw [h02,f]; exact next_h_empty _ _ : step _ _ = (1,z)))
  have h21 : w.h 2 1 = y := congrArg Prod.fst ((law 2 0).trans
    (by rw [c,v20]; exact next_v_empty _ _ : step _ _ = (y,1)))
  obtain ⟨u,m,r⟩ := intervene law (next_fits weight) (0,0) (solve weight) (compatible weight)
  have main : out u 0 0 = solve weight z z := by simpa only [a,d] using r
  obtain ⟨x,g⟩ : u.h 0 1 = z ∧ u.v 1 0 = z := Prod.mk.inj (main.trans (self_solve _ _))
  have up := m.rest 0 1 (by decide)
  have across := m.rest 1 0 (by decide)
  rw [x, ← m.west, e, yz.2.2.1] at up
  rw [g, ← m.south, b, exchange.1] at across
  have left := m.rest 0 2 (by decide)
  have bottom := m.rest 2 0 (by decide)
  rw [show u.h 0 2 = z from congrArg Prod.fst up, ← m.west, f, on_z] at left
  rw [show u.v 2 0 = y from congrArg Prod.snd across, ← m.south, c, exchange.2.2] at bottom
  have off1 : ¬Meet u 1 2 := fun h => h.2 (congrArg Prod.snd left)
  have off2 : ¬Meet u 2 1 := fun h => h.1 (congrArg Prod.fst bottom)
  have start : Meet w 0 0 := by rw [Meet,a,d]; exact ⟨z_ne,z_ne⟩
  refine ⟨⟨start,?_,u,m,r,off1⟩,⟨start,?_,u,m,r,off2⟩,?_,?_,?_,?_,u,m,main,off1,off2⟩
  · change Meet w 1 2
    rw [Meet,h12,v12]; decide
  · change Meet w 2 1
    rw [Meet,h21,v21]; decide
  · change out w 1 2 ≠ _
    rw [law,h12,v12,exchange.1]; decide
  · change out w 2 1 ≠ _
    rw [law,h21,v21,exchange.2.1]; decide
  · exact fun path => absurd (ordered_path path) (by unfold Past; decide)
  · exact fun path => absurd (ordered_path path) (by unfold Past; decide)

/-- No need to postulate a history realizing these six boundary values. -/
theorem realized_fork (s t : Nat → Op) :
    let w := generate step (leading z (leading other (leading y s)))
      (leading z (leading y (leading z t)))
    Depends w (0,0) (1,2) ∧ Depends w (0,0) (2,1) ∧
      ¬Relation.TransGen (Affects step w) (1,2) (2,1) ∧
      ¬Relation.TransGen (Affects step w) (2,1) (1,2) := by
  intro w
  obtain ⟨a,b,_,_,c,d,_⟩ := fork (w := w) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
  exact ⟨a,b,c,d⟩

end Contact.Square.Six
