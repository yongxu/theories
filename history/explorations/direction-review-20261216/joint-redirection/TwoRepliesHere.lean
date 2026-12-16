import WhoCanBegin
import LeftUnheard

/-! Change the set of possible contacts with no chosen pair and
no named holder in the rules. State the test in pre-tie data too. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I]
  {r t : State I K} {m : I} {f : ℤ → Bool}

def changesLinks (f : ℤ → Bool) (r : State I K) :=
  ∃ t u, round f r t ∧ round f t u ∧ u.rows ≠ r.rows

theorem consent (p : round f r t) (changed : t ≠ r) : ∃ i j, agrees f r i j := by
  by_contra never
  exact changed (p.2 fun i j ok => never ⟨i,j,ok⟩)

theorem twoIff (h : Hub r.rows m) (z : r.data m = 0) :
    changesLinks f r ↔ ∃ i j, sole f r i ∧ oppositeAt r i j := by
  constructor
  · rintro ⟨t,u,a,b,diff⟩
    have first : t ≠ r := by
      rintro rfl
      obtain ⟨k,_,uniq⟩ := determined h f
      exact diff (congrArg State.rows ((uniq _ b).trans (uniq _ a).symm))
    obtain ⟨i,l,p⟩ := consent a first
    obtain ⟨rfl,only⟩ := (inbound h z).mp p
    have e := (matched h p).mp a
    subst t
    have go := (landedHere h z only).1
    have second : u ≠ meet r i l := fun eq => diff ((congrArg State.rows eq).trans go)
    obtain ⟨k,j,q⟩ := consent b second
    exact ⟨i,j,only,((outbound h z only).mp q).2⟩
  · rintro ⟨i,j,p,q⟩
    obtain ⟨first,second,_,diff,_⟩ := outcome h z p q
    exact ⟨_,_,first,second,diff⟩

/-- Recover the criterion from just what was left at the first tie,
without consulting the unit execution after that tie. -/
theorem afterTie {s : Stock I K} {v : Values I} {b : I}
    {tries : ℕ → I} {n : ℕ}
    (h : Hub s m) (bm : b ≠ m) (nz : v m ≠ 0) (stop : Amount.firstTie m b v tries n) :
    let endState := Amount.run (Amount.starts s m b v) tries n
    let r : State I K := ⟨endState.stock,endState.data⟩
    let left := fun i => i ∉ Amount.seen m b tries n
    changesLinks f r ↔
      ∃ i j, left i ∧ v i ≠ 0 ∧ f (v i) = true ∧
        (∀ k, left k → v k ≠ 0 → f (v k) = true → k = i) ∧
        left j ∧ v i * v j < 0 ∧ (∀ k, left k → v i * v k < 0 → k = j) := by
  obtain ⟨_,silent,_,_,hub⟩ := Amount.vanishes h bm nz stop
  intro q r left
  classical
  have data (k : I) : r.data k = if left k then v k else 0 := by
    dsimp only [r,q,left]
    rw [Amount.atTie h bm nz stop]
    simp only [ite_not]
  have quiet : r.data q.holder = 0 := silent
  rw [twoIff (show Hub r.rows q.holder from hub) quiet]
  constructor
  · rintro ⟨i,j,⟨live,ok,only⟩,neg,unique⟩
    have li : left i := Classical.byContradiction fun no => live ((data i).trans (if_neg no))
    have lj : left j := by
      apply Classical.byContradiction;intro no
      rw [data j,if_neg no,mul_zero] at neg
      exact (lt_irrefl _ neg)
    rw [data i,if_pos li] at live ok neg unique
    rw [data j,if_pos lj] at neg
    refine ⟨i,j,li,live,ok,fun k lk a c => ?_,lj,neg,fun k lk t => ?_⟩
    · apply only k <;> rwa [data k,if_pos lk]
    · apply unique k; rwa [data k,if_pos lk]
  · rintro ⟨i,j,li,live,ok,only,lj,neg,unique⟩
    have eq : r.data i = v i := (data i).trans (if_pos li)
    refine ⟨i,j,⟨eq.trans_ne live,by rwa [eq],?_⟩,by rwa [eq,data j,if_pos lj],?_⟩
    · intro k a c
      have lk : left k := Classical.byContradiction fun no => a ((data k).trans (if_neg no))
      rw [data k,if_pos lk] at a c
      exact only k lk a c
    · intro k t
      have lk : left k := by
        apply Classical.byContradiction;intro no
        rw [data k,if_neg no,mul_zero] at t
        exact (lt_irrefl _ t)
      apply unique k lk
      rwa [eq,data k,if_pos lk] at t

end Division.Return.Replies
