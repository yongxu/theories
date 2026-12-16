import BeyondTwo

/-! A changing whole need not include every site. Check participation
using actual changes at which the site acquired the packet. -/
set_option autoImplicit false
namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I] {s : ℕ → I} {r : Relay I K} {m a : I}

def often (s : ℕ → I) (a : I) := ∀ n, ∃ t, n ≤ t ∧ s t = a

def takesOver (r : Relay I K) (s : ℕ → I) (a : I) :=
  ∀ n, ∃ t, n ≤ t ∧ r.run s (t+1) ≠ r.run s t ∧ (r.run s (t+1)).holder = a

theorem actualSite (h : History r m) (n : ℕ) (ne : r.run s (n+1) ≠ r.run s n) :
    (r.run s (n+1)).holder = s n := by
  obtain ⟨_,now⟩ := h.reached s n
  rw [Relay.run] at ne ⊢
  exact (now.moves ne).2.1

def openTo (r : Relay I K) (a : I) := r.offer a ≠ r

/-- Once open to a, a different offer cannot close this opportunity. -/
theorem remains (h : History r m) (on : openTo r a) (i : I) (away : i ≠ a) :
    openTo (r.offer i) a := by
  by_cases ne : r.offer i ≠ r
  · have e := h.moves ne
    exact (e.1.changes a).mpr ⟨by rw [e.2.1]; exact away.symm,((h.changes _).mp on).1⟩
  · rwa [not_ne_iff.mp ne]

theorem willTake (h : History r m) {n : ℕ} (on : openTo (r.run s n) a)
    (asked : often s a) :
    ∃ t, n ≤ t ∧ r.run s (t+1) ≠ r.run s t ∧ (r.run s (t+1)).holder = a := by
  classical
  have e := asked n
  have first := Nat.find_spec e
  have ready : ∀ t, n ≤ t → t ≤ Nat.find e → openTo (r.run s t) a := by
    intro t le
    induction t, le using Nat.le_induction with
    | base => exact fun _ => on
    | succ t ht ih =>
      intro upper
      obtain ⟨_,current⟩ := h.reached s t
      rw [Relay.run]
      exact remains current (ih (by omega)) _ (fun q => Nat.find_min e upper ⟨ht,q⟩)
  have changed : r.run s (Nat.find e + 1) ≠ r.run s (Nat.find e) := by
    rw [Relay.run,first.2]
    exact ready _ first.1 le_rfl
  exact ⟨_,first.1,changed,(actualSite h _ changed).trans first.2⟩

theorem History.personal (h : History r m) :
    takesOver r s a ↔ continues r s ∧ often s a := by
  constructor
  · intro hits
    constructor
    · intro n
      obtain ⟨t,nt,ne,_⟩ := hits n
      exact ⟨t,nt,ne⟩
    · intro n
      obtain ⟨t,nt,ne,eq⟩ := hits n
      exact ⟨t,nt,(actualSite h _ ne).symm.trans eq⟩
  · rintro ⟨live,asked⟩ n
    obtain ⟨i,ni,_,one⟩ := firstChange live n
    by_cases hi : (r.run s (i+1)).holder = a
    · exact ⟨i,ni,one,hi⟩
    obtain ⟨j,ij,eq,two⟩ := firstChange live (i+1)
    by_cases hj : (r.run s (j+1)).holder = a
    · exact ⟨j,by omega,two,hj⟩
    obtain ⟨_,now⟩ := h.reached s j
    have openNow : openTo (r.run s (j+1)) a := by
      rw [Relay.run] at two hj ⊢
      exact ((now.moves two).1.changes a).mpr ⟨Ne.symm hj,by rw [eq];exact Ne.symm hi⟩
    obtain ⟨t,jt,got⟩ := willTake h openNow asked
    exact ⟨t,by omega,got⟩

end Division.Return
