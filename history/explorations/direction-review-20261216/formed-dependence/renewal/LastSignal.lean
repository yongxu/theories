import PulseReturn

namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {m b a : I}

/-- Use the old sampling operation. This requires temporary access to
the field at the sampling cut. Applying the inverse restores the packet. -/
def inspect (p : Packet K) (z : Row K) := (sample z p).y

omit [DecidableEq I] in
theorem reset (p : Packet K) (z : Row K) : (sample z)⁻¹ (sample z p) = p :=
  (sample z).left_inv p

/-- Given access to the retained packet, the last receiver can test a
candidate. The old hub now contributes -1, whereas each previously
disjoint leaf contributes 1. No list of past meetings is consulted. -/
theorem Hub.signal (h : Hub s m) (bm : b ≠ m) (a : I) :
    New s (step s m b) b a ↔
      inspect (during (s m) (s b)) (step s m b a) = 2 := by
  rw [h.fresh bm]
  have r := h.forward bm
  have f := returns (h.unit _ bm) r.2.1
  have val (z : Row K) : inspect (during (s m) (s b)) z = 1 + gain (s m) z := by
    rw [(trace _ _).1,r.2.1]; rfl
  rw [val]
  by_cases e : a = b
  · subst a
    rw [target _ bm.symm,f.2,swap (s m),shift_gain,swap (s b),r.2.1]
    have g := h.large
    unfold size at g
    simp only [ne_eq,not_true_eq_false,false_and,and_false,false_iff]
    omega
  by_cases q : a = m
  · subst a
    rw [source,f.1,swap (s m),scale_gain,swap (s b),r.2.1]
    simp
  rw [outside _ q e,h.link _ q]
  simp [e,q]

theorem forward_spike {x : ℤ} (r : Ready s m b) :
    pass s (spike m x) m b = spike b x := by
  funext k
  by_cases a : k = m
  · subst k; rw [(passes_unit _ r.1 r.2.1).1]; simp [spike,r.1]
  by_cases e : k = b
  · subst k; rw [(passes_unit _ r.1 r.2.1).2]; simp [spike,r.1.symm]
  simp [pass,effect,spike,a,e]

/-- Same initial responses and same nonzero datum, two legal steps,
same final responses, same data, same final receiver. -/
def BackAt (s : Stock I K) (m : I) (v : Values I) (t : Stock I K) :=
  ∃ b, React s m b t ∧ t ≠ s ∧ React t b m s ∧
    pass t (pass s (spike m 1) m b) b m = v

theorem Hub.roundtrip (h : Hub s m) (bm : b ≠ m) :
    BackAt s m (spike m 1) (step s m b) := by
  have r := h.forward bm
  have ne := (h.changes r).mpr rfl
  have rev := (h.fire bm).reverse ne
  exact ⟨b,h.fire bm,ne,rev,by rw [forward_spike r,forward_spike rev.ready]⟩

end Division.Return

namespace Division.Demo
open Division.Return

/-- Even a global observer of the final stock and values cannot
always pick a fresh, effective partner of m on this reachable prefix
class. The length and final receiver are fixed throughout. -/
theorem no_present_selector :
    ¬∃ choose : Stock I K → Values I → I,
      ∀ t v, BackAt line m v t → New t line m (choose line v) := by
  rintro ⟨choose,works⟩
  have h : Hub line m := reaches.2.1
  have exclude (j : I) (ne : j ≠ m) : choose line (spike m 1) ≠ j := by
    intro eq
    have e := works _ _ (h.roundtrip ne)
    rw [eq] at e
    exact e.1 ((h.moves ne).forward ne.symm).on.rev
  have d := (works _ _ (h.roundtrip right.1.symm)).2
  obtain ⟨_,r,_⟩ := d
  have e := r.ready.1.symm
  have l := exclude a left.1
  have q := exclude b right.1.symm
  generalize choose line (spike m 1) = j at e l q
  rcases j with _|(_|⟨⟩)
  · exact l rfl
  · exact e rfl
  · exact q rfl

end Division.Demo
