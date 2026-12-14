import Reusable

/-! The receiver's later operations are fixed in its own frame. This
distinguishes an unknown relative alignment at handoff from a common
coordinate change of the past AND all future instructions. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Dao.Core.Observation Dao.Core.Continuation
abbrev End (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →ₗ[ℝ] V

/-- Store only the orbit of a possible net turn. Unreachable inputs
can be left untouched because the core theorem quantifies over all states. -/
def Related (e : V) (P Q : End V) :=
  P = Q ∨ (g.Reach e P ∧ g.Reach e Q ∧ ∃ R, g.Reach e R ∧ ∀ x, R (P x) = Q (R x))

def archive (e : V) (P : End V) : Set (End V) := {Q | g.Related e P Q}

def Complete (e : V) (ask : End V → Prop) :=
  ExactSummary (after (g.follow e) (fun _ : Unit => ask)) (g.archive e)

variable {g} {P Q R : End V} {e : V} {ask : End V → Prop}

theorem Related.symm (h : g.Related e P Q) : g.Related e Q P := by
  rcases h with eq|⟨p,q,S,s,k⟩
  · exact .inl eq.symm
  obtain ⟨U,r,left,right⟩ := s.turn.undo
  refine .inr ⟨q,p,_,r.reach,fun x => ?_⟩
  have d := congrArg U (k (U x))
  rw [left,right] at d
  exact d.symm

theorem Related.trans (h : g.Related e P Q) (d : g.Related e Q R) :
    g.Related e P R := by
  rcases h with rfl|⟨p,q₀,A,a,b⟩
  · exact d
  rcases d with rfl|⟨q,r,B,c,l⟩
  · exact .inr ⟨p,q₀,A,a,b⟩
  exact .inr ⟨p,r,_,(c.turn.product a.turn).reach,
    fun x => by simp only [LinearMap.comp_apply,b,l]⟩

theorem archive_iff : g.archive e P = g.archive e Q ↔ g.Related e P Q := by
  constructor
  · intro eq
    exact (show Q ∈ g.archive e P from eq.symm ▸
      (show Q ∈ g.archive e Q from Or.inl rfl))
  · intro h
    ext x
    exact ⟨fun t => h.symm.trans t,fun t => h.trans t⟩

theorem complete_iff : g.Complete e ask ↔ g.Forgets e ask := by
  unfold Complete
  rw [exactSummaryIffSame]
  constructor
  · intro k P Q p q R r t
    exact k P Q (archive_iff.mpr (.inr ⟨p,q,_,r,t⟩))
  · intro k P Q eq
    rcases archive_iff.mp eq with rfl|⟨p,q,_,r,t⟩
    · exact fun _ => Iff.rfl
    · exact k p q r t

/-- In this experiment every finite word has the effect of a single
reachable turn. Keeping arbitrarily long suffixes is equivalent to
allowing the receiver to choose one arbitrary net turn. -/
theorem one_more : g.Agrees e ask P Q ↔
    ∀ W, g.Reach e W → (ask (W.comp P) ↔ ask (W.comp Q)) := by
  constructor
  · intro h W r
    exact sameNow (sameStep h ⟨_,r⟩) ()
  · intro h
    refine sameOfClosed (step := g.follow e) (ask := fun _ : Unit => ask)
      (fun X Y => ∀ W, g.Reach e W → (ask (W.comp X) ↔ ask (W.comp Y))) ?_ ?_ P Q h
    · exact fun _ _ k _ => k _ Turn.still.reach
    · exact fun _ _ k u W w => k _ (w.turn.product u.property.turn).reach

/-- If the receiver also changes all its instructions in lockstep,
the test for returning to the initial setting is invariant in every
dimension. It is already nonconstant as soon as there is a moving turn. -/
theorem joint_change {S T : End V} (r : g.Reach e R)
    (h : ∀ x, R (P x) = Q (R x)) (k : ∀ x, R (S x) = T (R x)) :
    S.comp P = LinearMap.id ↔ T.comp Q = LinearMap.id := by
  obtain ⟨U,_,left,right⟩ := r.turn.undo
  have m (x : V) : R (S.comp P x) = T.comp Q (R x) := by
    simp only [LinearMap.comp_apply,k,h]
  constructor
  · intro eq
    ext x
    have d := m (U x)
    rw [eq,LinearMap.id_apply,right] at d
    exact d.symm
  · intro eq
    ext x
    have d := congrArg U (m x)
    rw [eq,LinearMap.id_apply,left,left] at d
    exact d

/-- With independent input/output labels even the empty future
identifies every reachable turn with rest. -/
theorem independent_ends
    (lost : ∀ P Q : End V, g.Reach e P → g.Reach e Q → (ask P ↔ ask (Q.comp P))) :
    ∀ P, g.Reach e P → (ask P ↔ ask LinearMap.id) :=
  fun _ p => (lost _ _ Turn.still.reach p).symm

end
end Radar.Metric
