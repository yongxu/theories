import PrivateStop

/-! A private refusal after division, in the original two-history
experiment. No prescribed initiator, no assigned direction, no clock
at either successor. A window constrains the admissible prefixes. -/
set_option autoImplicit false
namespace InTime.WhoActs
open JointDecision.Attempts JointDecision.Raw.Four JointDecision.Field AtTheReceiver Composite

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h j : Past}
  {V : Type*} {c : ℤ} {window : ℕ → Prop} {tag : ℤ → V}

def revisable (d : Two G) (h j : Past) (c : ℤ)
    (window : ℕ → Prop) (tag : ℤ → V) (l r : Policy V G) :=
  let s := splitAt (lastStock true) middle c
  ∀ i, i = h ∨ i = j → ∀ (w : H → ℤ) (v : Division.Values (Option J)),
    inherits (lastValues d h j i true w) middle v →
    listens window tag s v none (some middle) d i l r ∧
    listens window tag s v (some middle) none d i r l

def proposal (d : Two G) (h j : Past) (decode : V → ℤ) : Policy V G :=
  quietOnStop (reassign decode (restoreOne d h) (restoreOne d j))

theorem usingRecord (fr : d.Free) (ne : h ≠ j) (big : 4 ≤ c^2)
    {decode : V → ℤ} (ok : recovers window (c^2) tag decode) :
    revisable d h j c window tag (proposal d h j decode) (proposal d h j decode) := by
  let s := splitAt (lastStock true) middle c
  obtain ⟨g, opp⟩ := fromZero (goneAtD true) (lawful (lastStock true) middle c)
  have strength : Division.gain (s none) (s (some middle)) = c^2 := g
  have reverse := (Division.swap (s (some middle)) (s none)).trans strength
  intro i past w v inherited
  have sum := inherited.1
  have target :
      (v none + v (some middle) = -1 ∧ restore d i (restoreOne d h)) ∨
      (v none + v (some middle) = 1 ∧ restore d i (restoreOne d j)) := by
    rcases past with rfl | rfl
    · rw [firstTotal fr ne] at sum
      exact .inl ⟨sum, restores fr _⟩
    · rw [secondTotal fr ne] at sum
      exact .inr ⟨sum, restores fr _⟩
  constructor
  · apply mayDecline
    exact canReassign (s := s) (by simp) opp (by rwa [strength]) (by rwa [strength]) v _ _ _ target
  · apply mayDecline
    apply canReassign (s := s) (by simp) (fun k => (add_comm ..).trans (opp k))
      (by rwa [reverse]) (by rwa [reverse])
    rwa [add_comm (v (some middle))]

/-- Necessity even for different policies. Sufficiency uses one common
policy. Each tag describes only the local row size, not the value. -/
theorem revisableIff (fr : d.Free) (ne : h ≠ j) (big : 4 ≤ c^2) :
    (∃ l r, revisable d h j c window tag l r) ↔ distinguishesDepth window (c^2) tag := by
  constructor
  · rintro ⟨l, r, ok⟩
    let s := splitAt (lastStock true) middle c
    obtain ⟨g, opp⟩ := fromZero (goneAtD true) (lawful (lastStock true) middle c)
    have strength : Division.gain (s none) (s (some middle)) = c^2 := g
    rw [← strength]
    apply labelsNeeded (l := fun x => l x false) (r := fun x => r x false)
      (P := restore d j) (by simp) opp (by rwa [strength])
    intro z
    let old := lastValues d h j j true (fun _ => 0)
    have share := anyShare old middle z
    obtain ⟨first, second⟩ := ok j (.inr rfl) (fun _ => 0) _ share
    exact ⟨_, rfl, share.1.trans (secondTotal fr ne true _), forcedByStop first, forcedByStop second⟩
  · intro enough
    obtain ⟨decode, read⟩ := labelsEnough enough
    exact ⟨_, _, usingRecord fr ne big read⟩

/-- With the full size the same executable selector works without
knowing even the initial c. Its local diagnostic is given by sameDecision. -/
theorem byLocalSize (fr : d.Free) (ne : h ≠ j) (big : 4 ≤ c^2) :
    revisable d h j c window id (proposal d h j priorGain) (proposal d h j priorGain) :=
  usingRecord fr ne big (fromSize big)

theorem finiteRecord {V : Type*} [Finite V] (fr : d.Free) (ne : h ≠ j) (big : 4 ≤ c^2)
    (report : ℤ → V) : ¬ ∃ l r, revisable d h j c (fun _ => True) report l r := by
  intro win
  have inj : Function.Injective (fun n : ℕ => report (level (c^2) (n+1))) :=
    fun n m => (revisableIff fr ne big).mp win (n := n) (m := m) trivial trivial
  exact Infinite.not_finite (Finite.of_injective _ inj)

/-- One publicly fixed length needs no extra signal. If even two lengths
are possible, the bare value cannot suffice. This also covers an empty window. -/
theorem noTag (fr : d.Free) (ne : h ≠ j) (big : 4 ≤ c^2) :
    (∃ l r, revisable d h j c window (fun _ => ()) l r) ↔
      ∀ n m, window n → window m → n = m := by
  rw [revisableIff fr ne big]
  exact ⟨fun ok _ _ a b => ok a b rfl, fun ok n m a b _ => ok n m a b⟩

end InTime.WhoActs
