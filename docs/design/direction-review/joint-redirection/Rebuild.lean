import Spacing

/-!
The same criterion is sufficient. Translations can be used on either
side of each nonnegative reflection. The Euclidean algorithm uses only
these reflections, staying clear of every hidden partner.
-/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset
universe u
variable {G : Type u} [Group G] {d : Two G} {P : Finset Nat}

def stride (p : Nat → Prop) (m : Nat) := ∀ i, p i ↔ p (i+m)

theorem repeatStep {p : Nat → Prop} {m : Nat} (step : stride p m) (n : Nat) :
    stride p (m*n) := by
  induction n with
  | zero => simp [stride]
  | succ n ih =>
    intro i
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ih i).trans (step _)

theorem gcdStep {p : Nat → Prop} (m n : Nat) :
    stride p m → stride p n → stride p (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    apply ih _ hm
    intro i
    have h := repeatStep hm (n/m) (i+n%m)
    rw [Nat.add_assoc,Nat.mod_add_div] at h
    exact (hn i).trans h.symm

theorem spacingStep {p : Nat → Prop} (steps : ∀ i ∈ P, stride p (i+2)) :
    stride p (spacing P) := by
  induction P using Finset.induction_on with
  | empty => simp [stride,spacing]
  | @insert x S _ ih =>
    rw [spacing,gcd_insert]
    exact gcdStep _ _ (steps x (mem_insert_self ..)) (ih fun i h => steps i (mem_insert_of_mem h))

theorem shifts (d : Two G) (n k : Nat) :
    d.r^n * d.f k = d.f (k+n) ∧ d.f (k+n) * d.r^n = d.f k := by
  constructor
  · rw [Two.f,Two.f,← mul_assoc,← pow_add,Nat.add_comm n k]
  · rw [Two.f,pow_add,mul_assoc,mul_assoc,← mul_assoc (d.r^n) d.a,← Two.f,d.back]
    rfl

theorem clash (fr : d.Free) (m k : Nat) (pos : 0 < m) :
    d.r^m * d.f k ≠ d.f k * d.r^m := by
  intro eq
  have id : d.f (k+m+m) = d.f k := by
    apply mul_right_cancel (b := d.r^m)
    rw [(shifts d m (k+m)).2,← eq,(shifts d m k).1]
  exact fr.diff (by omega) id

variable [DecidableEq G]

/-- No extra partner, or any one of them, including a previously unseen
index. One script, no external reading and no inert attempts. -/
def variants (d : Two G) (P : Finset Nat) : Option Nat → State G
  | none => d.home P
  | some j => scene d P j

theorem unified (fr : d.Free) (one : spacing P = 1) :
    ∃ L, clean d (d.home P) L ∧ ∀ j, clean d (scene d P j) L := by
  let reduced := CommonAction.drop d.a (variants d P)
  have keep (x : G) (mem : x ∈ d.home P) : CommonAction.shared (variants d P) x := by
    rintro (_|j)
    · exact mem
    · exact mem_insert_of_mem mem
  have ready := keep d.a (atHome d P)
  have fixed (k : Nat) : CommonAction.agrees reduced (d.f k) := by
    have eq (h) : d.f k ∈ reduced h ↔ d.f k ∈ (d.home P).erase d.a := by
      cases h with
      | none => rfl
      | some j =>
        simp [reduced,CommonAction.drop,variants,scene,(notF fr j k).symm]
    exact fun h j => (eq h).trans (eq j).symm
  have made : CommonAction.derived reduced d.a := by
    intro Q base op
    have b : Q d.b := by
      have ne : d.b ≠ d.a := by simpa using fr.diff (by decide : 1 ≠ (0:Nat))
      exact base _ fun h => mem_erase.mpr
        ⟨ne,keep _ (by simp [Two.home,Two.seed]) h⟩
    have steps (i) (mem : i ∈ P) : stride (fun k => Q (d.f k)) (i+2) := by
      have ne : d.mark i ≠ d.a := by simpa [Two.mark] using (fr.separate 0 (i+2)).symm
      have m : Q (d.r^(i+2)) := base _ fun h =>
        mem_erase.mpr ⟨ne,keep _ ((fr.read P i).mpr mem) h⟩
      intro k
      obtain ⟨up,down⟩ := shifts d (i+2) k
      constructor
      · intro now
        have ok := op _ _ m now (clash fr _ _ (by omega)) (by rw [up];exact fixed _)
        rwa [up] at ok
      · intro now
        have ok := op _ _ now m (clash fr _ _ (by omega)).symm (by rw [down];exact fixed _)
        rwa [down] at ok
    have jump := spacingStep steps 0
    rw [one,zero_add,Two.zero,Two.one] at jump
    exact jump.mpr b
  obtain ⟨L,path⟩ := (CommonAction.remove ready).mpr made
  exact ⟨L,path none,fun j => path (some j)⟩

theorem recoverable (fr : d.Free) :
    Residue.generated ((d.home P).erase d.a) d.a ↔ spacing P = 1 := by
  refine ⟨blocks fr,fun one => ?_⟩
  obtain ⟨L,ok,_⟩ := unified fr one
  exact (Residue.alone (atHome d P)).mp ⟨L,ok⟩

theorem which (fr : d.Free) {O : Type*} (view : P → O) :
    request d P view ↔ spacing P = 1 ∨ Function.Injective view := by
  by_cases unit : spacing P = 1
  · obtain ⟨L,_,ok⟩ := unified fr unit
    exact iff_of_true ⟨fun _ => L,fun j => ok j⟩ (.inl unit)
  · rw [or_iff_right unit]
    exact information fr (mt (blocks fr) unit) view

end JointDecision.Hidden
