import Shortcut

/-!
The distinction forced by two proposed continuations can disappear
for the very same physical task. Even on the same reached histories,
there can be a common working script outside the proposed menu.
-/
set_option autoImplicit false
namespace JointDecision.Forked
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}

def bypass (d : Two G) : Script G := [(d.a,d.b),(d.a*d.b,d.b)]

def achieves (d : Two G) (s : State G) (L : Script G) :=
  Live s L ∧ d.a ∉ run s L ∧ ¬ enabled (run s L) d.b d.a

theorem bypassWorks {s : State G} (ready : enabled s d.b d.a) (free : d.a*d.b ∉ s) :
    achieves d s (bypass d) := by
  have on : enabled s d.a d.b := ⟨ready.2.1,ready.1,ready.2.2.symm⟩
  have next' := (starts on free).2.2
  have gone : d.a ∉ step (step s d.a d.b) (d.a*d.b) d.b := by
    rw [step,if_pos next',mul_assoc,d.bb,mul_one,target]
    exact fun no => no (stay on).1
  exact ⟨⟨on,next',trivial⟩,gone,fun contact => gone contact.2.1⟩

variable (fr : d.Free)
include fr

/-- Nothing in this argument inspects the old scan. It works on every
finite old record and its interfered partner, even *before* preparation. -/
theorem outsideMenu (P : Finset Nat) :
    achieves d (d.home P) (bypass d) ∧
    achieves d (run (d.home P) d.interfere) (bypass d) := by
  have on : enabled (d.home P) d.b d.a := (fr.ready P 0).1.1
  have otherSide := different fr.wake.symm
  have no : d.a*d.b ∉ d.home P := by
    simp only [Two.home,Two.seed,mem_union,mem_insert,mem_singleton,mem_image]
    rintro ((a|b)|⟨i,_,eq⟩)
    · exact otherSide.1 a.symm
    · exact otherSide.2 b.symm
    · have impossible : d.r^(i+2+1) = d.r^0 := by
        rw [pow_succ,← Two.mark,eq,pow_zero,Two.r,mul_assoc,← mul_assoc d.b,d.bb,
          one_mul,d.aa]
      have := fr impossible
      omega
  refine ⟨bypassWorks on no,?_⟩
  rw [(Two.intervene on (fr.no_rotation P)).2]
  have a : d.a ≠ d.a*d.r := by simpa using (fr.outside 0).symm
  have b : d.b ≠ d.a*d.r := by simpa using (fr.outside 1).symm
  have prod : d.a*d.b ≠ d.a*d.r := fun eq => (different fr.wake).1 (mul_left_cancel eq)
  exact bypassWorks ⟨(other _ b).mpr on.1,(other _ a).mpr on.2.1,fr.wake⟩
    (fun mem => no ((other _ prod).mp mem))

omit fr in
/-- The common first move from the old two routes also has a single
unconditional continuation. It leaves the product R active. -/
theorem common {s : State G} (on : enabled s d.b d.a) (off : d.r ∉ s) :
    achieves d s [(d.b,d.a),(d.b,d.r)] ∧
    run s [(d.b,d.a),(d.b,d.r)] = insert d.r (s.erase d.a) := by
  have active : enabled (step s d.b d.a) d.b d.r := (starts on off).2.1
  have ne : d.a ≠ d.r := (different on.2.2).2
  have eq : d.b*d.r = d.a := by rw [Two.r,← mul_assoc,d.bb,one_mul]
  have path : run s [(d.b,d.a),(d.b,d.r)] = insert d.r (s.erase d.a) := by
    rw [run,run,run,step,if_pos active,eq,step,if_pos on,← Two.r]
    have flip' : Composite.flip d.r s = insert d.r s := if_neg off
    rw [flip',Composite.flip,if_pos (mem_insert_of_mem on.2.1),erase_insert_of_ne ne.symm]
  have gone : d.a ∉ run s [(d.b,d.a),(d.b,d.r)] := by rw [path];simp [ne]
  exact ⟨⟨⟨on,active,trivial⟩,gone,fun h => gone h.2.1⟩,path⟩

end JointDecision.Forked
