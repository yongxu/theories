import Dao.Core.Observation

/-! A joint appointment, from local clock readings alone.
    A schedule is fixed before the next cohort receives its clocks.
    No finiteness, random signs or graph library needed here. -/
set_option autoImplicit false
namespace Meeting
open Dao.Core.Observation

variable {P J : Type}

structure Clocks (P J : Type) where
  person : P → Bool
  site : J → Bool

def read (s : Clocks P J) (i : P) (j : J) := s.person i ^^ s.site j

/-- All and only surviving incidences. -/
def file (v : P → J → Prop) (s : Clocks P J) : (i : P) → (j : J) → v i j → Bool :=
  fun i j _ => read s i j

/-- Caller arrives at local zero. Receiver picks local bit b. -/
def meet (a b : P) (s : Clocks P J) (slot : Bool) :=
  s.person a = (slot ^^ s.person b)

def Can (v : P → J → Prop) (a b : P) :=
  Response.Shared (fun _ => True) (file v) (meet a b)

def Cross (v : P → J → Prop) (c : P → Bool) (j : J) :=
  ∃ i k, v i j ∧ v k j ∧ c i ≠ c k

/-- Exact local operations. A chain never consults the hidden clock settings. -/
inductive Route (v : P → J → Prop) (a : P) : P → Nat → Prop
  | here : Route v a a 0
  | forward {i k j n} : Route v a i n → v i j → v k j → Route v a k (n+1)

private theorem relayXor : ∀ x y z t : Bool,
    ((x ^^ y) ^^ (y ^^ t) ^^ (z ^^ t)) = (x ^^ z) := by decide
private theorem slotIff : ∀ x y z : Bool, (x = (z ^^ y)) ↔ z = (x ^^ y) := by decide

theorem viaRoute {v : P → J → Prop} {a b : P} {n : Nat} (r : Route v a b n) : Can v a b := by
  induction r with
  | here =>
    exact ⟨fun _ => false, fun s _ => by simp [meet]⟩
  | @forward i k j _ _ vi vk ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨fun packet => f packet ^^ packet i j vi ^^ packet k j vk, ?_⟩
    intro s _
    exact (slotIff _ _ _).mpr (by
      dsimp only
      rw [(slotIff _ _ _).mp (hf s trivial)]
      exact relayXor _ _ _ _)

/-- An explicit indistinguishable world behind every unbridged cut. -/
theorem split {v : P → J → Prop} {a b : P} (c : P → Bool) (diff : c a ≠ c b)
    (gap : ∀ j, ¬ Cross v c j) : ¬ Can v a b := by
  classical
  let z : Clocks P J := ⟨fun _ => false, fun _ => false⟩
  let s : Clocks P J := ⟨c, fun j => decide (∃ i, v i j ∧ c i = true)⟩
  have same : file v z = file v s := by
    funext i j hit
    have he : (∃ k, v k j ∧ c k = true) ↔ c i = true := by
      constructor
      · rintro ⟨k,hk,one⟩
        refine Classical.byContradiction fun no => ?_
        exact gap j ⟨i,k,hit,hk,fun eq => no (eq.trans one)⟩
      · exact fun hi => ⟨i,hit,hi⟩
    simp [file, read, z, s, he]
  apply Response.conflict (B := fun _ => True) (ok := meet a b) trivial trivial same
  intro slot hz hs
  have h0 : slot = false := (slotIff _ _ _).mp hz
  subst slot
  exact diff (by simpa [meet,s] using hs)

theorem routeOfCuts {v : P → J → Prop} {a b : P}
    (cover : ∀ c : P → Bool, c a ≠ c b → ∃ j, Cross v c j) :
    ∃ n, Route v a b n := by
  classical
  refine Classical.byContradiction fun no => ?_
  let side (i : P) := decide (∃ n, Route v a i n)
  have ha : side a = true := decide_eq_true (show ∃ n, Route v a a n from ⟨0,.here⟩)
  obtain ⟨j,i,k,hi,hk,d⟩ := cover side (fun eq => no (of_decide_eq_true (eq.symm.trans ha)))
  apply d
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨n,r⟩ := of_decide_eq_true h
    exact decide_eq_true (show ∃ m, Route v a k m from ⟨n+1,r.forward hi hk⟩)
  · intro h
    obtain ⟨n,r⟩ := of_decide_eq_true h
    exact decide_eq_true (show ∃ m, Route v a i m from ⟨n+1,r.forward hk hi⟩)

theorem cuts {v : P → J → Prop} {a b : P} :
    Can v a b ↔ ∀ c : P → Bool, c a ≠ c b → ∃ j, Cross v c j := by
  constructor
  · intro can c diff
    exact Classical.byContradiction fun no => split c diff (fun j h => no ⟨j,h⟩) can
  · intro cover
    obtain ⟨_,r⟩ := routeOfCuts cover
    exact viaRoute r

theorem transmission {v : P → J → Prop} {a b : P} :
    Can v a b ↔ ∃ n, Route v a b n :=
  ⟨fun can => routeOfCuts (cuts.mp can), fun ⟨_,r⟩ => viaRoute r⟩

def Direct (v : P → J → Prop) (a b : P) :=
  Can (fun i j => (i = a ∨ i = b) ∧ v i j) a b

theorem directIff {v : P → J → Prop} {a b : P} (ab : a ≠ b) :
    Direct v a b ↔ ∃ j, v a j ∧ v b j := by
  classical
  constructor
  · intro h
    obtain ⟨j,i,k,⟨hi,vi⟩,⟨hk,vk⟩,ne⟩ := cuts.mp h (fun i => decide (i = a))
      (by simp [Ne.symm ab])
    have dif : i ≠ k := fun e => ne (congrArg (fun t => decide (t = a)) e)
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
    · exact (dif rfl).elim
    · exact ⟨j,vi,vk⟩
    · exact ⟨j,vk,vi⟩
    · exact (dif rfl).elim
  · rintro ⟨j,ha,hb⟩
    exact viaRoute (Route.here.forward (j := j) ⟨Or.inl rfl,ha⟩ ⟨Or.inr rfl,hb⟩)

def lose (v : P → J → Prop) (lost : J) (i : P) (j : J) := v i j ∧ j ≠ lost

def Robust (v : P → J → Prop) := ∀ lost a b, Can (lose v lost) a b

/-- Two different sites on every cut. Many edges at one site count once. -/
theorem twoSites {v : P → J → Prop} [Nonempty J] :
    Robust v ↔ ∀ a b (c : P → Bool), c a ≠ c b →
      ∃ j k, j ≠ k ∧ Cross v c j ∧ Cross v c k := by
  have surviving (h : Robust v) (a b : P) (c : P → Bool) (diff : c a ≠ c b) (t : J) :
      ∃ j, j ≠ t ∧ Cross v c j := by
    obtain ⟨j,i,k,⟨vi,ne⟩,⟨vk,_⟩,d⟩ := cuts.mp (h t a b) c diff
    exact ⟨j,ne,i,k,vi,vk,d⟩
  constructor
  · intro h a b c diff
    obtain ⟨t⟩ := ‹Nonempty J›
    obtain ⟨j,_,hj⟩ := surviving h a b c diff t
    obtain ⟨k,ne,hk⟩ := surviving h a b c diff j
    exact ⟨j,k,Ne.symm ne,hj,hk⟩
  · intro h t a b
    apply cuts.mpr
    intro c diff
    obtain ⟨j,k,ne,⟨p,q,vp,vq,d⟩,⟨u,w,vu,vw,e⟩⟩ := h a b c diff
    by_cases x : j = t
    · have y : k ≠ t := fun eq => ne (x.trans eq.symm)
      exact ⟨k,u,w,⟨vu,y⟩,⟨vw,y⟩,e⟩
    · exact ⟨j,p,q,⟨vp,x⟩,⟨vq,x⟩,d⟩

end Meeting
