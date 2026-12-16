import Shortest

/-! Use the same two shortest paths. Moving the longer trip by
at most four ticks either gives distinct registers at the meeting
level or lets the signals cross by a single exchange of bits. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

variable {x y : G} {m n i j k t : ℕ} {p q : ℕ → Site G}

def outward (m t : ℕ) := min t (2*m-t)
def homeward (n k t : ℕ) := min n (k-t)

def Clear (A B : ℕ → Site G) (k : ℕ) :=
  ∀ t < k, A t ≠ B t ∧ A (t+1) ≠ B (t+1) ∧
    (A t = B (t+1) ↔ A (t+1) = B t)

theorem Short.near_meeting (r : D.Short x m p) (s : D.Short y n q)
    (mn : m < n) (km : k+1 < 2*m) (a : i ≤ k) (b : j ≤ k) (c : i ≤ j+1)
    (d : j ≤ i+1) (e : p (outward m i) = q (homeward n k j)) :
    i+j = k ∧ p i = q i := by
  unfold outward homeward at e
  have l := r.at_level s (i := min i (2*m-i)) (by omega) (min_le_left _ _) e
  have u : min i (2*m-i) = i := by omega
  rw [u,← l,u] at e
  exact ⟨by omega,e⟩

theorem Short.crossing (r : D.Short x m p) (s : D.Short y n q)
    (mn : m < n) (nm : n+5 < 2*m) :
    ∃ k, n ≤ k ∧ k ≤ n+4 ∧
      Clear (p ∘ outward m) (q ∘ homeward n k) k := by
  have even (l : ℕ) (z : n ≤ 2*l) (w : 2*l ≤ n+4) (v : p l ≠ q l) :
      Clear (p ∘ outward m) (q ∘ homeward n (2*l)) (2*l) := by
    intro t h
    have no (i j : ℕ) (a : i ≤ 2*l) (b : j ≤ 2*l) (c : i ≤ j+1) (d : j ≤ i+1) :
        p (outward m i) ≠ q (homeward n (2*l) j) := by
      intro e
      obtain ⟨u,f⟩ := r.near_meeting s mn (by omega) a b c d e
      exact v (by rwa [show l = i by omega])
    refine ⟨no _ _ (by omega) (by omega) (by omega) (by omega),
      no _ _ (by omega) (by omega) (by omega) (by omega),?_⟩
    exact iff_of_false (no _ _ (by omega) (by omega) (by omega) (by omega))
      (no _ _ (by omega) (by omega) (by omega) (by omega))
  let l := n/2 + 1
  by_cases a : p l = q l
  · by_cases b : p (l+1) = q (l+1)
    · let w := 2*l+1
      refine ⟨w,by omega,by omega,?_⟩
      intro t h
      have near {i j : ℕ} := @Short.near_meeting G _ D x y m n i j w p q r s mn (by omega)
      refine ⟨fun e => ?_,fun e => ?_,?_⟩
      · have z := (near (i := t) (j := t) (by omega) (by omega) (by omega) (by omega) e).1
        omega
      · have z := (near (i := t+1) (j := t+1) (by omega) (by omega) (by omega) (by omega) e).1
        omega
      constructor
      · intro e
        have z := (near (i := t) (j := t+1) (by omega) (by omega) (by omega) (by omega) e).1
        simp only [Function.comp_apply,outward,homeward]
        rw [show min (t+1) (2*m-(t+1)) = l+1 by omega,show min n (w-t) = l+1 by omega]
        exact b
      · intro e
        have z := (near (i := t+1) (j := t) (by omega) (by omega) (by omega) (by omega) e).1
        simp only [Function.comp_apply,outward,homeward]
        rw [show min t (2*m-t) = l by omega,show min n (w-(t+1)) = l by omega]
        exact a
    · exact ⟨2*(l+1),by omega,by omega,even (l+1) (by omega) (by omega) b⟩
  · exact ⟨2*l,by omega,by omega,even l (by omega) (by omega) a⟩

end
end Relay.TrackPlan
