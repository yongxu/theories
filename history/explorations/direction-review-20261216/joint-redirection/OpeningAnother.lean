import WhichCanAct
import SplitValues

/-! Grow more leaves by actual unit divisions, preserving the range
of attainable initial readings. A frozen two-candidate procedure can
then answer the second trial from a state which is already obsolete. -/
set_option autoImplicit false
namespace Division.Return
open JointDecision.Field
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {m b a c : I}

def branch (s : Stock I K) (m : I) := divide s m (fun _ => false) 1

omit [Fintype K] in
theorem grows (g : Grown s) (m : I) : Grown (branch s m) := .divide g (division _ _ _ _)

theorem readings [Fintype I] (e : Exact s) (m : I) : Exact (branch s m) :=
  expand e (division _ _ _ _).toBalance (dvd_refl 1)

theorem Hub.expands (h : Hub s m) : Hub (branch s m) (some m) := by
  have link (b : I) (n : b ≠ m) : -∑ k, s m k * s b k = 1 := h.link b n
  have sizeOne (b : I) (n : b ≠ m) : ∑ k, s b k * s b k = 1 := by
    simpa [size,gain] using h.unit b n
  have big : 1 < ∑ k, s m k * s m k := by simpa [size,gain] using h.large
  constructor
  · simp [branch,divide,size,gain,Fintype.sum_option];omega
  · rintro (_|i) n
    · simp [branch,divide,size,gain,Fintype.sum_option]
    · have u : i ≠ m := fun e => n (congrArg some e)
      simp [branch,divide,size,gain,Fintype.sum_option,u,sizeOne i u]
  · rintro (_|i) n
    · simp [branch,divide,gain,Fintype.sum_option]
    · have u : i ≠ m := fun e => n (congrArg some e)
      simpa [branch,divide,gain,Fintype.sum_option,u] using link i u
  · rintro (_|i) (_|j) l r ne
    · exact (ne rfl).elim
    · have u : j ≠ m := fun e => r (congrArg some e)
      simp [branch,divide,gain,Fintype.sum_option,u]
    · have u : i ≠ m := fun e => l (congrArg some e)
      simp [branch,divide,gain,Fintype.sum_option,u]
    · have u : i ≠ m := fun e => l (congrArg some e)
      have w : j ≠ m := fun e => r (congrArg some e)
      simpa [branch,divide,gain,Fintype.sum_option,u,w] using
        h.apart i j u w (fun e => ne (congrArg some e))

/-- Two distinct eligible candidates would each contribute one to
a sample taken against the old field. The first real event closes
the second route. In particular the batch cannot model two steps. -/
theorem Hub.stale (h : Hub s m) (bm : b ≠ m) (am : a ≠ m) (ab : a ≠ b)
    (cm : c ≠ m) (cb : c ≠ b) (ca : c ≠ a) :
    let t := step s m b
    (sample (t c) (sample (t a) (waiting s m b))).y = 2 ∧
    ¬Meets (step t b a) b c := by
  let t := step s m b
  let p := waiting s m b
  have empty : p.y = 0 := by rw [show p = _ from h.pause bm]
  constructor
  · change p.y + gain p.w (t a) + gain p.w (t c) = 2
    rw [empty,h.response bm ab,h.response bm cb,if_neg am,if_neg cm];decide
  · exact fun e => e.2 (((h.moves bm).moves ab).apart _ _ ab.symm ca cb.symm)

end Division.Return
