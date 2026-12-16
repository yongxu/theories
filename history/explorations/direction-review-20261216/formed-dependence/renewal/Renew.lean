import Window
import TransferStar

/-! A full event reads the original packet at a cut of the pulse. The
net response is taken from the paid state. No success of a later event
is a hypothesis. Each result can be checked even if attempted contacts
which leave the state unchanged are allowed. -/
namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I]

def ContactAt (s : Stock I K) (i j : I) (p : Phase) (t : Stock I K) :=
  i ≠ j ∧ gain (s i) (s j) = 1 ∧
  Exit (pay s i j j) (packet (s i) (s j) p) (t i) (t j) ∧
  (∀ k, k ≠ i → k ≠ j → t k = s k)

def React (s : Stock I K) (i j : I) (t : Stock I K) :=
  ∃ p, ContactAt s i j p t ∧ t i ≠ (fun _ => 0)

def New (s t : Stock I K) (i j : I) :=
  ¬Meets s i j ∧ ∃ v, React t i j v ∧ v ≠ t

variable {s t : Stock I K} {m i j b a : I}

theorem classified (r : Ready s i j) (p : Phase) :
    ContactAt s i j p t ∧ t i ≠ (fun _ => 0) ↔
      p = .sampled ∧ (size (s i) = 1 ∨ size (s j) = 1) ∧ t = step s i j := by
  have g := r.2.1
  have w := (payment r.on g).2
  constructor
  · rintro ⟨⟨_,_,e,f⟩,n⟩
    rw [w] at e
    obtain ⟨rfl,one⟩ := (pulse_window g p).mp ⟨_,_,e,n⟩
    obtain ⟨_,x,y⟩ := (exit_iff g).mp e
    refine ⟨rfl,one,?_⟩
    funext k
    by_cases h : k = i
    · subst k; rw [source,x]
    by_cases q : k = j
    · subst k; rw [target s r.1,y]
    rw [outside _ h q,f _ h q]
  · rintro ⟨rfl,one,rfl⟩
    refine ⟨⟨r.1,g,?_,fun k l q => outside s l q⟩,?_⟩
    · rw [w,source,target s r.1,packet]
      exact (exit_iff g).mpr ⟨one,rfl,rfl⟩
    intro z
    have h := (restored r).2.1
    rw [z] at h
    simp [size,gain] at h

theorem React.ready (h : React s i j t) : Ready s i j := by
  obtain ⟨p,⟨ne,g,e,_⟩,n⟩ := h
  have on : Meets s i j := ⟨ne,by rw [g]; decide⟩
  rw [(payment on g).2] at e
  obtain ⟨_,one⟩ := (pulse_window g p).mp ⟨_,_,e,n⟩
  rcases one with a|a
  · exact Ready.reverse ⟨ne.symm,(swap _ _).trans g,fit a ((swap _ _).trans g)⟩
  exact ⟨ne,g,fit a g⟩

theorem react_iff :
    React s i j t ↔ Ready s i j ∧ (size (s i) = 1 ∨ size (s j) = 1) ∧ t = step s i j := by
  constructor
  · intro h
    have r := h.ready
    obtain ⟨p,z⟩ := h
    exact ⟨r,((classified r p).mp z).2⟩
  · rintro ⟨r,e,f⟩
    exact ⟨.sampled,(classified r _).mpr ⟨rfl,e,f⟩⟩

theorem Hub.fire (h : Hub s m) (bm : b ≠ m) : React s m b (step s m b) :=
  react_iff.mpr ⟨h.forward bm,Or.inr (h.unit b bm),rfl⟩

theorem Hub.hold (h : Hub s m) (bm : b ≠ m) : React s b m s := by
  have r := (h.forward bm).reverse
  exact react_iff.mpr ⟨r,Or.inl (h.unit b bm),(still r (h.unit b bm)).symm⟩

theorem Hub.effective (h : Hub s m) :
    React s i j t ∧ t ≠ s ↔ i = m ∧ j ≠ m ∧ t = step s m j := by
  rw [react_iff]
  constructor
  · rintro ⟨⟨r,_,rfl⟩,ne⟩
    have e := (h.changes r).mp ne
    subst i; exact ⟨rfl,r.1.symm,rfl⟩
  · rintro ⟨rfl,ne,rfl⟩
    exact ⟨react_iff.mp (h.fire ne),(h.changes (h.forward ne)).mpr rfl⟩

theorem Hub.fresh (h : Hub s m) (bm : b ≠ m) :
    New s (step s m b) i j ↔ i = b ∧ j ≠ b ∧ j ≠ m := by
  constructor
  · rintro ⟨off,t,e⟩
    obtain ⟨rfl,ne,_⟩ := (h.moves bm).effective.mp e
    exact ⟨rfl,ne,by rintro rfl; exact off (h.forward bm).on.rev⟩
  · rintro ⟨rfl,ne,d⟩
    exact ⟨fun e => e.2 (h.apart _ _ bm d ne.symm),_,
      (h.moves bm).effective.mpr ⟨rfl,ne,rfl⟩⟩

end Division.Return
