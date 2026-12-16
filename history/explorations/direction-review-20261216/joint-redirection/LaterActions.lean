import StillActive
import SameLaw
import Dao.Core.Continuation

/-! Quotient the current state by what can still be transferred in
the same population. Questions only concern increments of possible
directed contacts. Inactive places are not given a side channel. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division Dao.Core.Continuation

variable {I K : Type} [Fintype K] [DecidableEq I]
    {s : Stock I K} {i j k : I} {u v : Values I}

omit [DecidableEq I] in
theorem isolated {s : Stock I K} (off : ¬active s k) (j : I) (e : k ≠ j) :
    gain (s k) (s j) = 0 :=
  Classical.byContradiction fun nz => off ⟨j,e,nz⟩

theorem staysOut (off : ¬ active s k) (hit : Meets s i j) :
    ¬ active (retain s i j) k ∧ ¬ active (pay s i j) k := by
  have ki : k ≠ i := by rintro rfl;exact off ⟨j,hit⟩
  have kj : k ≠ j := by rintro rfl;exact off ⟨i,hit.rev⟩
  have keep : ¬ active (retain s i j) k := by
    rintro ⟨b,h,nz⟩
    apply nz
    by_cases e : b = j
    · subst b
      rw [change s kj,isolated off _ ki,isolated off _ kj,zero_mul,zero_add]
    · rw [untouched s kj,untouched s e]
      exact isolated off _ h
  refine ⟨keep,?_⟩
  rintro ⟨b,h,nz⟩
  have back (r : I) (ne : r ≠ i) : pay s i j r = retain s i j r := by
    funext l;rw [pay,if_neg ne]
  rw [back k ki] at nz
  by_cases eq : b = i
  · subst b
    apply nz
    have f : pay s i j i = fun l => s i l + (-gain (s i) (s j))*s i l := by
      funext l; simp [pay,sub_eq_add_neg]
    rw [untouched _ kj,f,swap,add_gain,swap (s i),isolated off _ ki]
    ring
  · rw [back _ eq] at nz
    exact keep ⟨b,h,nz⟩

abbrev Scene (I K : Type) := Stock I K × Values I

def transfers (q : I × I × ℤ) (r : Scene I K) :=
  Meets r.1 q.1 q.2.1 ∧ r.2 q.1 * gain (r.1 q.1) (r.1 q.2.1) = q.2.2

open Classical in
noncomputable def step (r : Scene I K) : Move I → Scene I K
  | .keep i j => if Meets r.1 i j then (retain r.1 i j,Division.send r.1 r.2 i j) else r
  | .spend i j => if Meets r.1 i j then (pay r.1 i j,pass r.1 r.2 i j) else r
  | .input i x => (r.1,adjust r.2 i x)

def liveEq (r t : Scene I K) := r.1 = t.1 ∧ agreesOn (active r.1) r.2 t.2

theorem next (r t : Scene I K) (eq : liveEq r t) (m : Move I) :
    liveEq (step r m) (step t m) := by
  obtain ⟨s,v⟩ := r
  obtain ⟨s',u⟩ := t
  change s = s' ∧ agreesOn (active s) v u at eq
  obtain ⟨rfl,h⟩ := eq
  cases m with
  | input i x =>
    exact ⟨rfl,fun k on => by change adjust v i x k = adjust u i x k;rw [adjust,adjust,h _ on]⟩
  | keep i j =>
    by_cases hit : Meets s i j
    · simp only [step,hit,if_true]
      refine ⟨rfl,?_⟩
      change agreesOn (active (retain s i j)) (Division.send s v i j) (Division.send s u i j)
      intro k on
      have a : active s k := Classical.byContradiction fun z => (staysOut z hit).1 on
      rw [effect,effect,h _ a,h i ⟨j,hit⟩,h j ⟨i,hit.rev⟩]
    · simp only [step,hit,if_false]
      exact ⟨rfl,h⟩
  | spend i j =>
    by_cases hit : Meets s i j
    · simp only [step,hit,if_true]
      refine ⟨rfl,?_⟩
      change agreesOn (active (pay s i j)) (pass s v i j) (pass s u i j)
      intro k on
      have a : active s k := Classical.byContradiction fun z => (staysOut z hit).2 on
      rw [pass,pass,effect,effect,h _ a,h i ⟨j,hit⟩,h j ⟨i,hit.rev⟩]
    · simp only [step,hit,if_false]
      exact ⟨rfl,h⟩

/-- A changed amount at any active site can already be exposed in
one transfer. If all active readings coincide then every transfer in
every common finite continuation agrees, even across later inputs. -/
theorem later (s : Stock I K) (v u : Values I) :
    Same step transfers (s,v) (s,u) ↔ agreesOn (active s) v u := by
  constructor
  · intro same i on
    obtain ⟨j,hit⟩ := on
    have e := (sameNow same (i,j,v i * gain (s i) (s j))).mp ⟨hit,rfl⟩
    exact (mul_right_cancel₀ hit.2 e.2).symm
  · intro eq
    refine sameOfClosed liveEq ?_ next _ _ ⟨rfl,eq⟩
    rintro ⟨s,v⟩ ⟨r,u⟩ ⟨h,a⟩ ⟨i,j,z⟩
    change s = r at h
    subst r
    change agreesOn (active s) v u at a
    simp only [transfers]
    exact and_congr_right fun hit => by rw [a i ⟨j,hit⟩]

end JointDecision.Field
