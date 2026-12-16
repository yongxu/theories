import ConservedReadings
import CurrentOnly

/-! One conserved total at the origin cuts out one equation on the
reachable readings. Compute how that equation changes at *each*
retaining contact. Its coefficients describe the set of possible
states; we do not give a running copy of them to any participant. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {s : Stock I K} {i j : I} {P L : Plan I}

def weigh (h v : Values I) := ∑ i, h i * v i
def total : Values I := fun _ => 1

omit [DecidableEq I] in
theorem initial (v : Values I) : balanced v ↔ weigh total v = 0 := by
  simp [balanced,weigh,total]

theorem rightChange (h v : Values I) (a : I) (x : ℤ) :
    weigh h (adjust v a x) = weigh h v + h a * x := by
  simp [weigh,adjust,spike,mul_add,Finset.sum_add_distrib]

theorem leftChange (h v : Values I) (a : I) (x : ℤ) :
    weigh (adjust h a x) v = weigh h v + x * v a := by
  simp [weigh,adjust,spike,add_mul,Finset.sum_add_distrib]

omit [Fintype I] in
theorem asChange (s : Stock I K) (v : Values I) (i j : I) :
    Division.send s v i j = adjust v j (v i * gain (s i) (s j)) := by
  funext k
  by_cases e : k = j <;> simp [effect,adjust,spike,e]

def update (s : Stock I K) (h : Values I) (i j : I) :=
  adjust h i (-h j * gain (s i) (s j))

theorem conserve (s : Stock I K) (ne : i ≠ j) (v h : Values I) :
    weigh (update s h i j) (Division.send s v i j) = weigh h v := by
  rw [update,leftChange,Raw.untouchedValue _ _ ne,asChange,rightChange]
  ring

def weights (s : Stock I K) (h : Values I) : Plan I → Values I
  | [] => h
  | (i,j)::P => weights (retain s i j) (update s h i j) P

theorem transport {live : I → Prop} (ok : Active s live P) (v h : Values I) :
    weigh (weights s h P) (play s v P) = weigh h v := by
  induction P generalizing s v h with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    rw [weights,play,ih ok.2,conserve _ ok.1.2.2.1]

def remains (s : Stock I K) (P L : Plan I) (a : I) (v : Values I) (x : ℤ) :=
  play (Raw.stock s P) (adjust (play s v P) a x) L

def finalWeights (s : Stock I K) (P L : Plan I) :=
  weights (Raw.stock s P) (weights s total P) L

variable {live : I → Prop}

theorem balanceAfter (pre : Active s live P) (post : Active (Raw.stock s P) live L)
    (a : I) (v : Values I) (x : ℤ) :
    weigh (finalWeights s P L) (remains s P L a v x) =
      weigh total v + weights s total P a * x := by
  rw [remains,finalWeights,transport post,rightChange,transport pre]

/-- Every solution of the transported equation actually comes from a
conservative initial state. No arbitrary alternative is inserted. -/
theorem reachable (pre : Active s live P) (post : Active (Raw.stock s P) live L)
    (a : I) (x : ℤ) (u : Values I) :
    (∃ v, balanced v ∧ remains s P L a v x = u) ↔
      weigh (finalWeights s P L) u = weights s total P a * x := by
  constructor
  · rintro ⟨v,good,rfl⟩
    rw [balanceAfter pre post,(initial v).mp good,zero_add]
  · intro eq
    obtain ⟨y,tail⟩ := (Raw.everyState post).2 u
    obtain ⟨v,start⟩ := (Raw.everyState pre).2 (adjust y a (-x))
    change play s v P = _ at start
    change play _ _ L = u at tail
    have act : remains s P L a v x = u := by
      have cancel : adjust (adjust y a (-x)) a x = y := by
        funext i;by_cases e : i = a <;> simp [adjust,spike,e]
      rw [remains,start,cancel,tail]
    rw [← act,balanceAfter pre post] at eq
    exact ⟨v,(initial v).mpr (by omega),act⟩

end JointDecision.Field
