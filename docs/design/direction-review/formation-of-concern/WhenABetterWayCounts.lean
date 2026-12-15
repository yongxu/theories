import SameHarm

/- Undo the coverage assumption. What exactly could change an initial
   choice? One can recognize a way to do better without being able to
   command one's future response. Keep those two sets separate. -/
set_option autoImplicit false
namespace Concern.Account

variable {I X : Type} {cash : X → Int} {harm rate : X → Nat} {can : I → X → Prop}
  {reply : I → X} {i : I} {test : X → Prop}

def responses (reply : I → X) (x : X) := ∃ j, reply j = x

/-- Compare what each mode actually delivers. The witness of a less
    harmful option may come from a different, specified set, test. -/
def retains (cash : X → Int) (harm rate : X → Nat) (reply : I → X) (test : X → Prop) (i : I) :=
  ∀ j, basedOnHarm cash harm rate test (reply j) ≤ basedOnHarm cash harm rate test (reply i)

theorem originalStays (ok : dated cash (priced harm rate) can reply i)
    (none : ¬ avoidable cash (atRate harm (rate (reply i))) test (reply i)) :
    retains cash harm rate reply test i := by
  intro j
  have bound := (limits cash (atRate harm (rate (reply j))) test (reply j)).2
  unfold basedOnHarm
  calc
    _ ≤ cash (reply j) := bound
    _ ≤ cash (reply i) := ok.2.2 j
    _ = _ := by unfold standing; rw [if_neg none]

/-- A witness under a different mode j forces a change even when
    that mode would not itself take the witnessed option. -/
theorem beatsThroughReply (ok : dated cash (priced harm rate) can reply i)
    {j : I} {y : X} (seen : test y) (there : can j y)
    (bound : rate y ≤ rate (reply i))
    (lower : atRate harm (rate (reply i)) y < atRate harm (rate (reply i)) (reply i))
    (cheap : cash (reply i) - cash y <
      (atRate harm (rate (reply i)) (reply i) : Int) - atRate harm (rate (reply i)) y) :
    basedOnHarm cash harm rate test (reply i) < basedOnHarm cash harm rate test (reply j) := by
  have debit : avoidable cash (atRate harm (rate (reply i))) test (reply i) :=
    ⟨y,seen,lower,cheap⟩
  have le : priced harm rate y ≤ atRate harm (rate (reply i)) y :=
    Nat.mul_le_mul_right _ bound
  have initial : after cash (atRate harm (rate (reply i))) (reply i) <
      after cash (priced harm rate) y := by
    unfold after; omega
  have laterBest := (ok.2.1 j y there).1
  have floor : after cash (priced harm rate) (reply j) ≤
      basedOnHarm cash harm rate test (reply j) :=
    (limits cash (atRate harm (rate (reply j))) test (reply j)).1
  have eq : basedOnHarm cash harm rate test (reply i) =
      after cash (atRate harm (rate (reply i))) (reply i) := by
    unfold basedOnHarm standing; rw [if_pos debit]
  rw [eq]
  exact Int.lt_of_lt_of_le initial (Int.le_trans laterBest floor)

/-- The rate restriction holds in particular if all rates are 0 or
    one common positive rate, as in the historical game. -/
theorem retains_iff (ok : dated cash (priced harm rate) can reply i)
    (real : ∀ y, test y → pooled can y)
    (cap : 0 < rate (reply i) → ∀ y, test y → rate y ≤ rate (reply i)) :
    retains cash harm rate reply test i ↔
      ¬ avoidable cash (atRate harm (rate (reply i))) test (reply i) := by
  refine ⟨?_,originalStays ok⟩
  rintro still ⟨y,seen,lower,cheap⟩
  have pos : 0 < rate (reply i) := by
    cases eq : rate (reply i) with
    | zero => simp [atRate,eq] at lower
    | succ => omega
  obtain ⟨j,there⟩ := real y seen
  have strict := beatsThroughReply ok seen there (cap pos y seen) lower cheap
  exact Int.not_le_of_gt strict (still j)

/-- A separation between using only predicted replies and using all
    options, for the very same realized choice. -/
theorem optionsNotTaken (ok : dated cash (priced harm rate) can reply i)
    (cap : 0 < rate (reply i) → ∀ y, pooled can y → rate y ≤ rate (reply i)) :
    (retains cash harm rate reply (responses reply) i ∧
      ¬ retains cash harm rate reply (pooled can) i) ↔
    (¬ avoidable cash (atRate harm (rate (reply i))) (responses reply) (reply i) ∧
      avoidable cash (atRate harm (rate (reply i))) (pooled can) (reply i)) := by
  classical
  have incl : ∀ y, responses reply y → pooled can y := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j,ok.1 j⟩
  rw [retains_iff ok incl (fun h y a => cap h y (incl y a)),
    retains_iff ok (fun _ a => a) cap]
  exact ⟨fun h => ⟨h.1, Classical.byContradiction h.2⟩,
    fun h => ⟨h.1,fun neg => neg h.2⟩⟩

#print axioms beatsThroughReply
#print axioms retains_iff
#print axioms optionsNotTaken
end Concern.Account
