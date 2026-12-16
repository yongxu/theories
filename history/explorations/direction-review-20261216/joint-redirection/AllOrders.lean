import ActualSigns

/-! Every finite prefix of a physical run preserves the common stock.
Count each unsuccessful attempt. Any maximal run completes and
releases all signs, provided someone actually entered the protocol. -/
set_option autoImplicit false
namespace JointDecision.Arrival.Layout
open Composite Finset
universe u v
variable {I : Type u} {G : Type v} [DecidableEq I] [Fintype I]
  [Group G] [DecidableEq G] {d : Layout I G} {z y : Field I G}
  {S : Finset I} {n : ℕ}

def start (d : Layout I G) (S : Finset I) : Field I G :=
  ⟨fun i => if i ∈ S then .outside else .finished,d.base⟩

def stopped (z : Field I G) := ∀ i a, ¬allowed (z.localStage i) a

def remaining (z : Field I G) := ∑ i, rank (z.localStage i)

inductive Run (d : Layout I G) (z : Field I G) : ℕ → Field I G → Prop where
  | here : Run d z 0 z
  | add {y n i a} (before : Run d z n y) (ok : allowed (y.localStage i) a) :
      Run d z (n+1) (d.attempt y i a)

theorem drops (d : Layout I G) {i : I} {a : Try I} (h : allowed (z.localStage i) a) :
    remaining (d.attempt z i a) < remaining z := by
  apply sum_lt_sum
  · intro j _
    by_cases e : j = i
    · subst j
      simp only [attempt,Function.update_self]
      exact (decrease _ h _).le
    simp [attempt,e]
  exact ⟨i,mem_univ _,by simp only [attempt,Function.update_self];exact decrease _ h _⟩

theorem budget (run : d.Run z n y) : remaining y + n ≤ remaining z := by
  induction run with
  | here => exact le_rfl
  | add before h ih =>
    have lt := drops d h
    omega

theorem chain {m : ℕ} {w : Field I G} (first : d.Run z n y) (last : d.Run y m w) :
    d.Run z (n+m) w := by
  induction last with
  | here => exact first
  | add _ h ih => exact ih.add h

/-- Extend this very prefix, including its private stages and
any temporary items still in use. -/
theorem complete (d : Layout I G) (y : Field I G) :
    ∃ m w, d.Run y m w ∧ stopped w := by
  by_cases h : stopped y
  · exact ⟨_,_,.here,h⟩
  unfold stopped at h
  push Not at h
  obtain ⟨i,a,ready⟩ := h
  obtain ⟨m,w,r,done⟩ := complete d (d.attempt y i a)
  exact ⟨_,w,chain (Run.add Run.here ready) r,done⟩
termination_by remaining y
decreasing_by exact drops d ready

omit [Fintype I] [DecidableEq G] in
theorem initial (fit : d.Fits) (has : S.Nonempty) :
    ∃ f, d.explains f (d.start S) := by
  let f : Frame I := ⟨(d.start S).localStage,false⟩
  have no (i : I) : up (f.atSite i) = false ∧ due (f.atSite i) = ∅ ∧
      (∀ b, f.atSite i ≠ .heard b) ∧ f.atSite i ≠ .leaving := by
    dsimp only [f,start]
    split <;> simp [up,due]
  refine ⟨f,⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · intro i;rw [(no i).2.1];exact notMem_empty _
  · intro i j _ h;rw [(no i).1] at h;contradiction
  · exact fun i b e => ((no i).2.2.1 b e).elim
  · exact fun i e => ((no i).2.2.2 e).elim
  · obtain ⟨i,h⟩ := has
    exact .inr ⟨i,by simp [f,start,h]⟩
  · intro x
    exact iff_of_false (fit.fresh x) (by
      cases x with
      | sign i => simp [Frame.visible,(no i).1]
      | extra => simp [Frame.visible,f]
      | temporary => exact fun ⟨i,e⟩ => (no i).2.2.1 _ e)
  exact fun _ _ => Iff.rfl

theorem explainsRun (fit : d.Fits) (has : S.Nonempty) (run : d.Run (d.start S) n z) :
    ∃ f, d.explains f z := by
  induction run with
  | here => exact initial fit has
  | add _ ready ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,follows fit h ready⟩

omit [Fintype I] [DecidableEq I] in
theorem final {f : Frame I} (fit : d.Fits) (h : d.explains f z) (done : stopped z) :
    z.stock = insert (d.item .extra) d.base := by
  obtain ⟨ok,same,shows⟩ := h
  have all (i : I) : f.atSite i = .finished := by
    by_contra p
    obtain ⟨a,h⟩ := next p
    exact done i a (same.symm ▸ h)
  have made := ok.opportunity.resolve_right (fun ⟨i,h⟩ => h (all i))
  apply Subset.antisymm
  · intro x mem
    by_cases given : ∃ w, x = d.item w
    · obtain ⟨w,rfl⟩ := given
      have vis := (shows.named w).mp mem
      cases w with
      | extra => exact mem_insert_self ..
      | sign i => simp [Frame.visible,all,up] at vis
      | temporary => simp [Frame.visible,all] at vis
    exact mem_insert_of_mem ((shows.other x (fun w eq => given ⟨w,eq⟩)).mp mem)
  exact insert_subset ((shows.named .extra).mpr made) (subset fit shows)

omit [Group G] [DecidableEq G] in
theorem count (d : Layout I G) (S : Finset I) :
    remaining (d.start S) = S.card * (Fintype.card I + 3) := by
  simp only [remaining,start]
  have indicator (i : I) :
      rank (if i ∈ S then Stage.outside else Stage.finished : Stage I) =
        if i ∈ S then Fintype.card I + 3 else 0 := by split <;> rfl
  simp_rw [indicator]
  rw [← sum_filter]
  simp

theorem everyOrder (fit : d.Fits) (has : S.Nonempty) (run : d.Run (d.start S) n z) :
    n ≤ S.card * (Fintype.card I + 3) ∧ d.base ⊆ z.stock ∧
    (∀ x, (∀ w, x ≠ d.item w) → (x ∈ z.stock ↔ x ∈ d.base)) ∧
    (stopped z → z.stock = insert (d.item .extra) d.base) := by
  obtain ⟨_,h⟩ := explainsRun fit has run
  have b := budget run
  rw [count] at b
  exact ⟨by omega,subset fit h.2.2,h.2.2.other,final fit h⟩

end JointDecision.Arrival.Layout
