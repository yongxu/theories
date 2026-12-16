import Contact

/-!
Only edge transports are supplied. The two paths round a square must agree.
Among compatible completions keep as much of the incoming data as possible.
Rank is a local assumption. It may give equal incoming operations equal costs.
-/
namespace Contact.Square
variable {G : Type*} [Group G]

/-- h runs east on the south side, v north on the west side. The output
pair consists of the north and east edge labels, in that order. -/
def Fits (h v : G) (z : G × G) := z.2 * h = z.1 * v

def solve (r : G → Nat) (h v : G) : G × G :=
  if r v ≤ r h then (h, carry h v) else (carry v h, v)

theorem compatible (r : G → Nat) (h v : G) : Fits h v (solve r h v) := by
  unfold solve
  split
  · exact (carry_iff _ _ _).mp rfl
  · exact ((carry_iff _ _ _).mp rfl).symm

theorem event (r : G → Nat) (h v : G) :
    solve r h v ≠ (h, v) ↔ ¬Commute h v := by
  unfold solve
  split
  · simp [fixed]
  · apply not_congr
    constructor
    · intro e
      exact ((fixed _ _).mp (congrArg Prod.fst e)).symm
    · intro hvc
      rw [(fixed _ _).mpr hvc.symm]

theorem empty_h (r : G → Nat) (v : G) : solve r 1 v = (1, v) := by
  unfold solve
  split <;> simp [carry]

theorem empty_v (r : G → Nat) (h : G) : solve r h 1 = (h, 1) := by
  unfold solve
  split <;> simp [carry]

theorem transported (r : G → Nat) (h v : G) :
    (∃ g, (solve r h v).1 = carry g h) ∧ (∃ g, (solve r h v).2 = carry g v) := by
  unfold solve
  split
  · exact ⟨⟨1, by simp [carry]⟩, ⟨h, rfl⟩⟩
  · exact ⟨⟨v, rfl⟩, ⟨1, by simp [carry]⟩⟩

/-- Flatness alone permits arbitrary outgoing horizontal labels. -/
theorem freedom (h v k : G) : Fits h v (k, k * v * h⁻¹) := by
  simp [Fits]

section Cost
variable [DecidableEq G]

/-- Changing a link costs its positive weight. A single extra unit breaks a
tie in favor of keeping h. No identities of particular participants occur. -/
def cost (r : G → Nat) (h v : G) (z : G × G) : Nat :=
  (if z.1 = h then 0 else 2 * r h + 2) + (if z.2 = v then 0 else 2 * r v + 1)

theorem least (r : G → Nat) (h v : G) {z : G × G} (fit : Fits h v z) :
    cost r h v (solve r h v) ≤ cost r h v z ∧
    (cost r h v z = cost r h v (solve r h v) → z = solve r h v) := by
  obtain ⟨u,w⟩ := z
  change w * h = u * v at fit
  unfold solve
  split
  next priority =>
    by_cases e : u = h
    · subst u
      rw [(carry_iff _ _ _).mpr fit]
      exact ⟨le_rfl, fun _ => rfl⟩
    · have strict : cost r h v (h, carry h v) < cost r h v (u, w) := by
        simp only [cost, if_neg e]
        split_ifs <;> omega
      exact ⟨strict.le, fun eq => (strict.ne eq.symm).elim⟩
  next priority =>
    by_cases e : w = v
    · subst w
      rw [(carry_iff _ _ _).mpr fit.symm]
      exact ⟨le_rfl, fun _ => rfl⟩
    · have strict : cost r h v (carry v h, v) < cost r h v (u, w) := by
        simp only [cost, if_neg e]
        split_ifs <;> omega
      exact ⟨strict.le, fun eq => (strict.ne eq.symm).elim⟩

end Cost

/-- Uniform changes of reference preserve the evolution whenever the
weight is invariant under simultaneous relabelling. -/
theorem equivariant (r : G → Nat) (inv : ∀ g x, r (carry g x) = r x)
    (g h v : G) :
    solve r (carry g h) (carry g v) =
      (carry g (solve r h v).1, carry g (solve r h v).2) := by
  unfold solve
  rw [inv, inv]
  split <;> simp only [Prod.mk.injEq, true_and, and_true] <;> unfold carry <;> group

end Contact.Square
