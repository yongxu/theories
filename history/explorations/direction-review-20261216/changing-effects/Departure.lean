import Turn

/-! The direct local effect can survive after the last opportunity to
convey it to another site. No departure event, veto, verdict or learning
rule is built into hit. The words and permitted edges are controlled. -/
namespace Contact
open Dao.Core.Continuation EffectLevels

variable {V : Type} [DecidableEq V] {G H : V → V → Prop} {e : Edge G}
  {x : V → Int} {t : V} {m : Int}

/-- With a direct onward contact, an exact test even against all other
permitted later histories. Without that contact the sufficient direction
still holds. The target must really differ from the original destination. -/
theorem nextSite (ne : t ≠ e.dst) (direct : H e.dst t) :
    Same (hit (G:=H)) (see m t) (hit x e) x ↔
      m ∣ 4 * (x e.src - x e.dst) := by
  rw [forever]
  have eq : hit x e e.dst - x e.dst = 2 * (x e.src - x e.dst) := by
    simp only [hit, if_true]
    omega
  constructor
  · intro h
    have d := h e.dst 1 (.cons direct (.here t))
    rw [doubling,eq,Int.pow_one,← Int.mul_assoc] at d
    exact d
  · intro h i k p
    rw [doubling]
    by_cases b : i = e.dst
    · subst i
      rw [eq]
      cases k with
      | zero => cases p; exact False.elim (ne rfl)
      | succ k =>
        rw [Int.pow_succ, Int.mul_assoc, ← Int.mul_assoc 2 2]
        exact Int.dvd_mul_of_dvd_right h
    · simp only [hit, if_neg b, Int.sub_self, Int.mul_zero, Int.dvd_zero]

namespace Reply

/-- No assumptions about edges not used by the preparation. Sites A to E
are numbered 0 to 4. Use the full graph to name individual contacts. -/
def wire (i j : Nat) : Edge (fun _ _ : Nat => True) := ⟨i,j,trivial⟩

def seed (z : Int) (i : Nat) := if i = 0 then z else 0

def prepare (z : Int) := [wire 0 1, wire 0 3, wire 2 3].foldl hit (seed z)

def test := wire 1 3
def returned (z : Int) := hit (hit (prepare z) (wire 1 2)) (wire 2 1)
def control (z : Int) := hit (prepare z) (wire 2 1)

/-- If the earlier signal was omitted, the later B to D step changes no
coordinate at all, including the internal state and every future answer. -/
theorem without (z : Int) : hit (control z) test = control z := by
  funext i
  by_cases d : i = 3
  · subst i
    simp [test,control,prepare,wire,hit,seed]
    <;> omega
  · exact if_neg d

theorem values (z : Int) :
    prepare z 1 = 2*z ∧ prepare z 3 = -2*z ∧
    control z 1 = -2*z ∧ returned z 1 = 6*z ∧
    returned z 3 = -2*z ∧ hit (returned z) test 3 = 14*z := by
  simp [returned,control,prepare,test,wire,seed,hit]
  <;> omega

/-- D's own reading compared with the reading of anyone directly
reachable from D, allowing arbitrary further contacts in H. -/
theorem passing (z m : Int) {H : Nat → Nat → Prop} (de : H 3 4) :
    (hit (returned z) test 3 % m = returned z 3 % m ↔ m ∣ 16*z) ∧
    (Same (hit (G:=H)) (see m 4) (hit (returned z) test) (returned z) ↔
      m ∣ 32*z) := by
  obtain ⟨_,_,_,b,d,out⟩ := values z
  constructor
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, out,d,
      show 14*z - -2*z = 16*z by omega]
  · rw [nextSite (e:=test) (by decide) de]
    change m ∣ 4 * (returned z 1 - returned z 3) ↔ _
    rw [b,d,show 4*(6*z - -2*z) = 32*z by omega]

/-- E actually receives the change with one more contact. No one needs
to compute a summary of the past contacts. A, B and C have no later part. -/
theorem onward (z : Int) :
    hit (hit (returned z) test) (wire 3 4) 4 -
      hit (returned z) (wire 3 4) 4 = 32*z := by
  obtain ⟨_,_,_,_,d,out⟩ := values z
  change 2 * hit (returned z) test 3 - hit (returned z) test 4 -
    (2 * returned z 3 - returned z 4) = _
  rw [d,out, show hit (returned z) test 4 = returned z 4 from rfl]
  omega

/-- The anchoring lemma needs the option of stopping early. From one
asymmetry, either single preparation can break equality. At exactly two
preparations *every* permitted word restores equality at B and C. -/
def stroke (b : Bool) := wire 0 (if b then 1 else 2)

theorem exactTime (z : Int) :
    let g := wire 1 2
    let f := fun (b : Bool) (x : Nat → Int) => hit x (stroke b)
    hit (f true (seed z)) g 2 - f true (seed z) 2 = 4*z ∧
    (∀ a b, hit (f b (f a (seed z))) g = f b (f a (seed z))) := by
  dsimp only
  constructor
  · simp [hit, stroke, wire, seed]
    <;> omega
  · intro a b
    funext i
    by_cases e : i = 2
    · subst i
      cases a <;> cases b <;> simp [hit, stroke, wire, seed] <;> omega
    · exact if_neg e

#print axioms Contact.nextSite
#print axioms without
#print axioms values
#print axioms passing
#print axioms onward
#print axioms exactTime
end Reply
end Contact
