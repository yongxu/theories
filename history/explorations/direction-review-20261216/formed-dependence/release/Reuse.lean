import Emission

/-! After release the next carrier must be the result of the common
preparation, not a row selected by the schedule. Recipients remain inputs. -/
namespace Release
open Matrix Equiv
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype V]
  {s : Net I V} {i j : I} {u : V → ℝ}

def Ready (s : Net I V) (u : V → ℝ) (i : I) :=
  table s *ᵥ u = Pi.single i 1 ∧ ∀ x, u (op s i x) = u x

omit [DecidableEq I] [Fintype V] in
theorem uniform (s : Net I V) (i : I) (eq : u (s i).1 = u (s i).2) :
    ∀ x, u (op s i x) = u x := by
  intro x
  simp only [op,swap_apply_def]
  split
  · next h => rw [h,eq]
  · split
    · next h => rw [h,eq]
    · rfl

/-- The controlling input is originally silent. Its invariance under the
operation it emits is derived, not imposed on the state after the meeting. -/
theorem reusable (v : Valid s) (h : More (table s) (table (meet s i j))) :
    ∃ w, table s *ᵥ w = 0 ∧ Ready (meet s i j) w i := by
  obtain ⟨⟨w,send⟩,no⟩ := (more_iff (only s i j)).mp h
  have rest (k : I) (ne : k ≠ i) : (table s *ᵥ w) k = 0 := by
    rw [only s i j w k ne,send,Pi.single_eq_of_ne ne]
  have silent : table s *ᵥ w = 0 := by
    funext k
    by_cases e : k = i
    · subst k; by_contra on; exact no (lone on rest)
    · exact rest k e
  have p (k : I) : w (s k).1 + w (s k).2 = 0 :=
    (read s v w k).symm.trans (congrFun silent k)
  have flips (x : V) : w (op s j x) = w x ∨ w (op s j x) = -w x := by
    simp only [op,swap_apply_def]
    split
    · next e => right; rw [e]; linarith [p j]
    · split
      · next e => right; rw [e]; linarith [p j]
      · exact .inl rfl
  refine ⟨w,silent,send,uniform _ _ ?_⟩
  have on : w (meet s i j i).1 + w (meet s i j i).2 = 1 :=
    (read _ (v.meet_valid i j) w i).symm.trans ((congrFun send i).trans (Pi.single_eq_same _ _))
  rw [here] at on ⊢
  dsimp only at on ⊢
  rcases flips (s i).1 with a|a <;> rcases flips (s i).2 with b|b <;> linarith [p i]

def carryTo (s : Net I V) (k : I) (g : Perm V) : Net I V :=
  Function.update s k (g (s k).1,g (s k).2)

theorem retained (v : Valid s) (p : Ready s u i) (k : I) (ne : k ≠ i) :
    Ready (meet s k i) u i := by
  constructor
  · rw [← p.1]
    funext l
    by_cases e : l = k
    · subst l
      rw [read _ (v.meet_valid _ _),read _ v,here]
      exact congrArg₂ (· + ·) (p.2 _) (p.2 _)
    · exact (only s k i u l e).symm
  · intro x
    rw [op,away s ne.symm]; exact p.2 x

variable [Fintype I]

/-- Only the recipient is named. The amplitude equality is over all
test inputs and outputs and need not generally have a solution. -/
inductive Pass (u : V → ℝ) : Net I V → List I → Net I V → Prop
  | stop (s : Net I V) : Pass u s [] s
  | next {s t : Net I V} {g : Perm V} {k : I} {L : List I} :
      Pure s (table s *ᵥ u) g → Pass u (carryTo s k g) L t → Pass u s (k :: L) t

theorem determined {L : List I} {t z : Net I V}
    (p : Pass u s L t) (q : Pass u s L z) : t = z := by
  induction p with
  | stop => cases q; rfl
  | next a _ ih =>
    cases q with
    | next b r =>
      cases unique a b
      exact ih r

theorem arbitrary_uses (v : Valid s) (p : Ready s u i) (L : List I) (awayFrom : i ∉ L) :
    ∃ t, Pass u s L t ∧ Run s L.length t ∧ Ready t u i ∧ t i = s i ∧
      Pure t (table t *ᵥ u) (op s i) := by
  induction L generalizing s with
  | nil => exact ⟨s,.stop _,.start,p,rfl,by rw [p.1]; exact emits s i⟩
  | cons k L ih =>
    have ne : i ≠ k := fun e => awayFrom (by simp [e])
    have wf := v.meet_valid k i
    obtain ⟨t,r,path,q,e,g⟩ := ih wf (retained v p k ne.symm)
      (fun m => awayFrom (List.mem_cons_of_mem _ m))
    have eq : meet s k i i = s i := away s ne i
    have chain : ∀ {n z}, Run (meet s k i) n z → Run s (n+1) z := by
      intro n z h
      induction h with
      | start => exact Run.start.step _ _
      | step _ _ _ prev => exact prev.step _ _
    refine ⟨t,.next (g := op s i) (by rw [p.1]; exact emits s i) r,chain path,q,e.trans eq,?_⟩
    have same : op (meet s k i) i = op s i := by rw [op,eq]; rfl
    rwa [same] at g

end
end Release
