import ContactTrace

/-! Require the last recipient, rather than a preassigned party, to
have the single opportunity. The tag here depends on the local row
size alone. It cannot read the value or the history of contacts. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division

variable {I K : Type} [Fintype K] [DecidableEq I] {V X : Type*}
  {s : Stock I K} {i j : I}

def localSize (r : K → ℤ) : ℤ := -gain r r

omit [DecidableEq I] in
theorem sizeOfOpposite {r t : K → ℤ} (opp : ∀ k, r k + t k = 0) :
    localSize r = gain r t := by
  have neg (k) : t k = -r k := by have := opp k; omega
  simp [localSize, gain, neg, Finset.sum_neg_distrib]

def localView (tag : ℤ → V) (s : Stock I K) (v : Values I) (L : Plan I) (k : I) :=
  (tag (localSize (rows s L k)), exchange s v L k)

/-- L is any previous internal path. Only its continuation (i,j) is
fixed by the specification. The policy sees neither L nor the endpoints. -/
def lastWord (window : ℕ → Prop) (tag : ℤ → V) (s : Stock I K) (v : Values I)
    (i j : I) (P : X → Prop) (l r : V × ℤ → Option X) :=
  ∀ L, internalTo i j L → window L.length →
    let M := L ++ [(i,j)]
    Allowed s M ∧ l (localView tag s v M i) = none ∧
      ∃ x, r (localView tag s v M j) = some x ∧ P x

/-- The record of a paid contact carries the total at one end and zero
at the other, modulo the strength *before* that contact minus one. -/
theorem terminalViews (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) (tag : ℤ → V) (v : Values I)
    (L : Plan I) (inside : internalTo i j L) :
    let M := L ++ [(i,j)]
    let g := gain (s i) (s j)
    let note := tag (level g (L.length+1))
    let u := exchange s v L i * (level g L.length - 1)
    Allowed s M ∧ localView tag s v M i = (note, -u) ∧
      localView tag s v M j = (note, v i + v j + u) := by
  obtain ⟨_, _, eq, sum⟩ := along ne opp big v L inside
  obtain ⟨_, last, _⟩ := atLast s v L i j
  have full : internalTo i j (L ++ [(i,j)]) := by
    intro p mem
    rcases List.mem_append.mp mem with h | h
    · exact inside p h
    · exact .inl (List.mem_singleton.mp h)
  obtain ⟨yes, both, e, _⟩ := along ne opp big v _ full
  have a := (sizeOfOpposite both).trans e
  have b := (sizeOfOpposite (r := rows s (L ++ [(i,j)]) j)
    (t := rows s (L ++ [(i,j)]) i) (fun k => (add_comm ..).trans (both k))).trans
      ((swap ..).trans e)
  refine ⟨yes, ?_, ?_⟩
  · simp only [localView, a, List.length_append, List.length_singleton, last,
      pass, if_pos, eq, Prod.mk.injEq, true_and]
    ring
  · simp only [localView, b, List.length_append, List.length_singleton, last,
      pass, ne.symm, if_false, effect, if_pos, eq, Prod.mk.injEq, true_and]
    rw [← sum]
    ring

def reassign (decode : V → ℤ) (a b : X) (z : V × ℤ) : Option X :=
  let m := decode z.1 - 1
  if m ∣ z.2 then none else if m ∣ z.2+1 then some a else some b

/-- Only ±1 are possible totals in the unshifted forward experiment. -/
theorem chooseSign {g t u : ℤ} (big : 4 ≤ g) (a b : X)
    (sign : t = -1 ∨ t = 1) {note : V} {decode : V → ℤ} (read : decode note = g) :
    reassign decode a b (note, -(u*(g-1))) = none ∧
    reassign decode a b (note, t + u*(g-1)) = some (if t = -1 then a else b) := by
  have small (n : ℤ) (hn : n = 1 ∨ n = 2) : ¬ g-1 ∣ n := by
    intro bad
    have := Int.le_of_dvd (by omega : 0 < n) bad
    omega
  have d : g - 1 ∣ u*(g-1) := dvd_mul_left ..
  have off : ¬ g-1 ∣ t + u*(g-1) := by
    intro hit
    have h := dvd_sub hit d
    rw [add_sub_cancel_right] at h
    rcases sign with rfl | rfl
    · exact small 1 (.inl rfl) (dvd_neg.mp h)
    · exact small 1 (.inl rfl) h
  simp only [reassign, read, if_pos (dvd_neg.mpr d), if_neg off, true_and]
  rcases sign with rfl | rfl
  · rw [show -1 + u*(g-1) + 1 = u*(g-1) by omega, if_pos d, if_pos rfl]
  · have no : ¬ g-1 ∣ 1 + u*(g-1) + 1 := by
      intro hit
      have h := dvd_sub hit d
      rw [show 1 + u*(g-1) + 1 - u*(g-1) = 2 by omega] at h
      exact small 2 (.inr rfl) h
    rw [if_neg no, if_neg (by decide : (1 : ℤ) ≠ -1)]

def recovers (window : ℕ → Prop) (g : ℤ) (tag : ℤ → V) (decode : V → ℤ) :=
  ∀ n : ℕ, window n → decode (tag (level g (n+1))) = level g n

theorem canReassign {window : ℕ → Prop} (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) {tag : ℤ → V} {decode : V → ℤ}
    (read : recovers window (gain (s i) (s j)) tag decode) (v : Values I)
    (a b : X) (P : X → Prop) (targets : (v i + v j = -1 ∧ P a) ∨ (v i + v j = 1 ∧ P b)) :
    lastWord window tag s v i j P (reassign decode a b) (reassign decode a b) := by
  intro L inside whenOK
  obtain ⟨ok, l, r⟩ := terminalViews ne opp big tag v L inside
  have sign := targets.imp And.left And.left
  have h := chooseSign (u := exchange s v L i) (levelLarge big L.length) a b sign (read L.length whenOK)
  refine ⟨ok, l.symm ▸ h.1, if v i + v j = -1 then a else b, ?_, ?_⟩
  · rw [r]; exact h.2
  · rcases targets with ⟨t, y⟩ | ⟨t, y⟩ <;> simp [t, y]

end InTime.WhoActs
