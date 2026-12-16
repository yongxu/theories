import DistributedReasons

/-!
Two records of an unknown background and one binary input. A name
may be supported locally on any set of histories. Recombination, not
individual identifiability, tells us which positive cases need different
names. This part needs no linearity or finite state space.
-/
set_option autoImplicit false
namespace JointDecision.Reports

variable {V M K : Type}
abbrev Maps (V M : Type) := Bool → V → Int → M
def read (f : Maps V M) (i : Bool) (p : V × Bool) :=
  f i p.1 (if p.2 then 1 else 0)
def yes (p : V × Bool) := p.2 = true

/-- The left record from v, the right record from w, and a single
zero-input background explaining the two. -/
def cross (f : Maps V M) (v w : V) (x : Int) :=
  ∃ u, f false v x = f false u 0 ∧ f true w x = f true u 0

def colors (f : Maps V M) (name : V → K) :=
  ∀ v w, cross f v w 1 → name v ≠ name w

def consistent (f : Maps V M) (name : V → K) :=
  ∀ i v w, f i v 1 = f i w 1 → name v = name w

variable {f : Maps V M} {name : V → K}

theorem canName : coordinated (read f) yes K ↔ ∃ name : V → K, colors f name := by
  constructor
  · rintro ⟨vote,spec⟩
    have win (v : V) := (spec (v,true)).mpr rfl
    refine ⟨fun v => (win v).choose,?_⟩
    rintro v w ⟨u,left,right⟩ eq
    change (win v).choose = (win w).choose at eq
    have h := (spec (u,false)).mp ⟨(win v).choose,fun i => by
      cases i
      · change vote false (f false u 0) _
        rw [← left]
        exact (win v).choose_spec false
      · change vote true (f true u 0) _
        rw [← right,eq]
        exact (win w).choose_spec true⟩
    exact Bool.false_ne_true h
  · rintro ⟨n,good⟩
    refine ⟨fun i m k => ∃ v, f i v 1 = m ∧ n v = k,?_⟩
    rintro ⟨u,b⟩
    constructor
    · rintro ⟨k,votes⟩
      cases b
      · obtain ⟨v,left,e⟩ := votes false
        obtain ⟨w,right,d⟩ := votes true
        exact (good v w ⟨u,left,right⟩ (e.trans d.symm)).elim
      · rfl
    · intro h
      change b = true at h
      subst b
      exact ⟨n u,fun _ => ⟨u,rfl,rfl⟩⟩

theorem sendOne (good : colors f name) (same : consistent f name) :
    single (read f) yes K := by
  classical
  let vote (i : Bool) (m : M) :=
    if h : ∃ v, f i v 1 = m then some (name h.choose) else none
  have fromVote (i : Bool) (m : M) (k : K) (e : vote i m = some k) :
      ∃ v, f i v 1 = m ∧ name v = k := by
    unfold vote at e
    split at e
    · next h => exact ⟨_,h.choose_spec,Option.some.inj e⟩
    · contradiction
  refine ⟨vote,?_⟩
  rintro ⟨u,b⟩
  constructor
  · rintro ⟨k,votes⟩
    cases b
    · obtain ⟨v,left,e⟩ := fromVote _ _ _ (votes false)
      obtain ⟨w,right,d⟩ := fromVote _ _ _ (votes true)
      exact (good v w ⟨u,left,right⟩ (e.trans d.symm)).elim
    · rfl
  · intro h
    change b = true at h
    subst b
    refine ⟨name u,fun i => ?_⟩
    change vote i (f i u 1) = _
    have ex : ∃ v, f i v 1 = f i u 1 := ⟨u,rfl⟩
    rw [show vote i (f i u 1) = some (name ex.choose) from dif_pos ex,
      same i _ u ex.choose_spec]

theorem singleCan (ok : single (read f) yes K) :
    coordinated (read f) yes K := by
  obtain ⟨vote,h⟩ := ok
  exact ⟨fun i m k => vote i m = some k,h⟩

end JointDecision.Reports
