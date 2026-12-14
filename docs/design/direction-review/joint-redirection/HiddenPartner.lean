import Shortcut
import Residue

/-!
Start at the same home state. One further live encounter with one
of the recorded products leaves a new partner. The old scan never
reports which it was, even if we also give the length and the size.
-/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
  {P : Finset Nat} {i j : Nat}

def partner (d : Two G) (i : Nat) := d.a * d.mark i
def scene (d : Two G) (P : Finset Nat) (i : Nat) := insert (partner d i) (d.home P)

omit [DecidableEq G] in
theorem undo (d : Two G) (i : Nat) : d.mark i * partner d i = d.a := by
  rw [partner,← mul_assoc]
  exact d.back (i+2)

variable (fr : d.Free)
include fr

omit [DecidableEq G] in
theorem distinct : Function.Injective (partner d) :=
  fun _ _ eq => fr.mark_inj (mul_left_cancel eq)

omit [DecidableEq G] in
theorem notF (i k : Nat) : partner d i ≠ d.f k := by
  intro eq
  have h := undo d i
  rw [eq,Two.mark,Two.f,← mul_assoc,← pow_add,← Two.f] at h
  exact fr.diff (show i+2+k ≠ 0 by omega) (h.trans (d.zero.symm))

omit [DecidableEq G] in
theorem notR (i k : Nat) : partner d i ≠ d.r^k := by
  intro eq
  have h := undo d i
  rw [eq,Two.mark,← pow_add] at h
  exact fr.separate 0 _ (d.zero.trans h.symm)

theorem outside (i : Nat) (P : Finset Nat) : partner d i ∉ d.home P := by
  simp only [Two.home,Two.seed,mem_union,mem_insert,mem_singleton,mem_image]
  rintro ((ea|eb)|⟨j,_,eq⟩)
  · exact notF fr i 0 (ea.trans d.zero.symm)
  · exact notF fr i 1 (eb.trans d.one.symm)
  · exact notR fr i _ eq.symm

theorem contact (mem : i ∈ P) :
    enabled (d.home P) d.a (d.mark i) ∧
    step (d.home P) d.a (d.mark i) = scene d P i := by
  have on : enabled (d.home P) d.a (d.mark i) :=
    ⟨by simp [Two.home,Two.seed],(fr.read P i).mpr mem,notF fr i (i+2)⟩
  refine ⟨on,?_⟩
  rw [step,if_pos on]
  exact if_neg (outside fr i P)

theorem histories (P : Finset Nat) :
    ∃ L, Live d.seed L ∧ run d.seed L = d.home P ∧
      ∀ i ∈ P, let M := L ++ [(d.a,d.mark i)]
               Live d.seed M ∧ M.length = L.length+1 ∧ run d.seed M = scene d P i ∧
                 (scene d P i).card = P.card + 3 := by
  obtain ⟨L,_,live,eq⟩ := fr.write P (P.sup id + 1)
    (fun i m => Nat.lt_succ_of_le (Finset.le_sup (f := id) m))
  refine ⟨L,live,eq,?_⟩
  intro i mem M
  obtain ⟨on,new⟩ := contact fr mem
  refine ⟨?_,by simp [M],?_,?_⟩
  · rw [show M = _ from rfl,live_append,eq]
    exact ⟨live,on,trivial⟩
  · rw [show M = _ from rfl,append,eq,run,run,new]
  · rw [scene,card_insert_of_notMem (outside fr i P),fr.home_card]

theorem invisible (s : State G) (k i : Nat) :
    run (Composite.flip (partner d i) s) (d.build k) =
      Composite.flip (partner d i) (run s (d.build k)) := by
  induction k with
  | zero =>
    exact disjoint_flip _ (by simpa using (notF fr i 1).symm)
      (by simpa using (notF fr i 0).symm)
  | succ k ih =>
    rw [Two.build,append,append,ih]
    exact disjoint_flip _ (by simpa using (notR fr i 1).symm) (notF fr _ _).symm

theorem scan (P : Finset Nat) (i k : Nat) : d.reading (scene d P i) k ↔ k ∈ P := by
  let p := partner d i
  let u := d.stage P (k+1)
  have eq : scene d P i = Composite.flip p (d.home P) :=
    (if_neg (outside fr i P)).symm
  have old := fr.presence P (k+1)
  have start : enabled (Composite.flip p u) d.b d.a :=
    ⟨(other _ (by simpa [p] using (notF fr i 1).symm)).mpr old.1,
      (other _ (by simpa [p] using (notF fr i 0).symm)).mpr old.2.1,fr.wake⟩
  have on : enabled (Composite.flip p u) (d.f (k+2)) d.a :=
    ⟨(other _ (notF fr _ _).symm).mpr (((fr.ready P (k+1)).2.2.1 _).mpr le_rfl),
      start.2.1,fr.odd (by omega)⟩
  rw [eq,Two.reading,Two.position,invisible fr]
  exact (Two.echo on start (d.self _)).trans (by
    rw [Two.extract,other _ (notR fr _ _).symm]
    exact (fr.ready P (k+1)).2.2.2 k)

end JointDecision.Hidden
