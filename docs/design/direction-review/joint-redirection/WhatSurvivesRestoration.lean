import WhenSomeoneCanReturn

/-! What is lost by each of the eighteen ways to restore exactly the same material? Three short continuations decide whether *all* the original guarantees survive. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

def many (μ : Field M) := ∀ events, handlesAll complete μ events

/-- These are actual continuations of the old protocol. -/
def repeatQuestion := [(key 4,u),(key 4,u)]
def changeCaller := [(b,g),(b,g),startPair 4] ++ prep 0 1

theorem afterTwo {μ : Field M} {t : State M} {i : Bool} {events : List Event}
    (ok : handlesAll t μ (.toggle i :: .toggle i :: events)) :
    handlesAll (run t [pairOf i,pairOf i]) (written t μ [pairOf i,pairOf i]) events := by
  have two := ok.2.2.2.2
  generalize pairOf i = p at two ⊢
  obtain ⟨x,y⟩ := p
  exact two

theorem atChange {t : State M} {μ : Field M}
    (ok : handlesAll t μ [.replace 0 1])
    (oneKey : ∀ n, key n ∈ t → n = 4) :
    let L := startPair 4 :: prep 0 1
    ¬active (run t L) (written t μ L) g := by
  obtain ⟨n,act,_⟩ := ok.1
  obtain rfl := oneKey n act.1
  have change := (ok.2 4 act).2.2.2.2
  have one : ∃! x, active (run t (startPair 4 :: prep 0 1))
      (written t μ (startPair 4 :: prep 0 1)) x := change.2
  exact fun another => (by decide : key 0 ≠ g) (one.unique change.1 another)

theorem seesChange {μ : Field M}
    (ok : handlesAll complete μ [.toggle false,.toggle false,.replace 0 1]) :
    ¬active (run complete changeCaller) (written complete μ changeCaller) g := by
  have rotation := afterTwo ok
  have oneKey : ∀ n, key n ∈ run complete [pairOf false,pairOf false] → n = 4 := by decide
  have no := atChange rotation oneKey
  change ¬active (run complete ([pairOf false,pairOf false] ++ (startPair 4 :: prep 0 1)))
      (written complete μ ([pairOf false,pairOf false] ++ (startPair 4 :: prep 0 1))) g
  rw [Composite.append,sequence]
  exact no

theorem noClash {μ : Field M}
    (ok : handlesAll complete μ [.ask false]) (who : active complete μ (key 4))
    (same : active complete (written complete μ repeatQuestion) (key 4)) :
    ¬active complete (written complete μ repeatQuestion) u := by
  have done : ∃! x, active (finish complete 2 (talk false (key 4)))
      (written complete μ (path complete 2 (talk false (key 4)))) x :=
    (ok.2 (key 4) who).2.2
  have action : path complete 2 (talk false (key 4)) = repeatQuestion ∧
      finish complete 2 (talk false (key 4)) = complete := by decide
  rw [action.1,action.2] at done
  exact fun another => (by decide : key 4 ≠ u) (done.unique same another)

/-- Only the two contacts below can be freely used to remove and
restore the first operand without teaching a second site to answer. -/
def good : Finset (Call M) := {(f,key 4),(g,u)}

set_option maxHeartbeats 1400000 in
theorem stable :
    ∀ p ∈ good, ∀ q ∈ good, stays 4 complete (restored p q) := by
  unfold stays quiet fits between
  decide

set_option maxHeartbeats 1800000 in
theorem askAgain :
    ∀ p ∈ via false, ∀ q ∈ via false, ¬(p ∈ good ∧ q ∈ good) →
      let μ := restored p q
      active complete μ (key 4) ∧
      active complete (written complete μ repeatQuestion) (key 4) ∧
      active complete (written complete μ repeatQuestion) u := by
  unfold active
  decide

set_option maxHeartbeats 1800000 in
theorem goOn :
    ∀ p ∈ via true, ∀ q ∈ via true,
      active (run complete changeCaller) (written complete (restored p q) changeCaller) g := by
  unfold active
  decide

theorem fourOnly {p q : Call M} (allowed : ∃ i, p ∈ via i ∧ q ∈ via i) :
    many (restored p q) ↔ p ∈ good ∧ q ∈ good := by
  constructor
  · intro works
    obtain ⟨i,pm,qm⟩ := allowed
    cases i
    · by_contra bad
      obtain ⟨before,caller,other⟩ := askAgain p pm q qm bad
      exact noClash (works [.ask false]) before caller other
    exact (seesChange (works _) (goOn p pm q qm)).elim
  rintro ⟨pm,qm⟩
  exact beyond (stable p pm q qm)

/-- Losing the first responder is already visible right after
the two calls using c. With b instead, the next conflict takes longer. -/
theorem contrast :
    (∀ x ∈ complete, ¬live (restored (c,key 4) (c,key 4) x)) ∧
    active complete (restored (b,u) (b,u)) (key 4) ∧
    (∀ x ∈ complete, live (restored (b,u) (b,u) x) → x = key 4) := by
  unfold active
  decide

theorem released (p q : Call M) :
    (∀ j, let L := p :: (remaining j ++ [q])
          run complete L = complete ∧ many (written complete readyMark L)) ↔
    p ∈ good ∧ q ∈ good := by
  constructor
  · intro ok
    have cert := (exhaust p q).mp (fun j => (ok j).1)
    apply (fourOnly cert).mp
    rw [← (returned p q false cert).2]
    exact (ok false).2
  intro ok j
  have use : good ⊆ via false := by decide
  have cert : ∃ i, p ∈ via i ∧ q ∈ via i := ⟨false,use ok.1,use ok.2⟩
  obtain ⟨materialKnown,markKnown⟩ := returned p q j cert
  dsimp only
  rw [markKnown]
  exact ⟨materialKnown,(fourOnly cert).mpr ok⟩

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
