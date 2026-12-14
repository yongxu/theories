import LocalBalance

/-! Before the inverse operations in the original pulse, the field
contains the sender. Test the same return rule before and after erasure. -/
namespace Division.Return
variable {I K : Type} [Fintype K]

def input (K : Type) : Packet K := ⟨1,fun _ => 0,0⟩
def during (x y : Row K) := sample y (push x (input K))
def cleared (x y : Row K) := cycle x y (input K)

theorem trace (x y : Row K) :
    during x y = ⟨1,x,gain x y⟩ ∧ cleared x y = ⟨1,fun _ => 0,gain x y⟩ := by
  constructor
  · change Packet.mk 1 (fun k => 0 + 1 * x k)
      (0 + gain (fun k => 0 + 1 * x k) y) = _
    simp
  · rw [cleared,pulse]; simp [input]

/-- New local boundary condition. Uncancelled components continue to
the receiver. In a cancelled component the in-flight field returns.
The rule cannot query an old sender, receiver, neighbour or clock. -/
def resolve (w field : Row K) (k : K) : ℤ := if w k = 0 then field k else 0

def receive (w field : Row K) : Row K := fun k => w k - resolve w field k
def back (x y : Row K) := resolve (total x y) (during x y).w
def forth (x y : Row K) := receive (total x y) (during x y).w

theorem too_late (x y : Row K) :
    resolve (total x y) (cleared x y).w = (fun _ => 0) ∧
    receive (total x y) (cleared x y).w = total x y := by
  rw [(trace x y).2]
  constructor <;> funext k <;> simp [resolve,receive]

/-- This computes the actual incoming information for the second
phase from the *old* payment and the field in mid-contact. -/
theorem from_payment [DecidableEq I] {s : Stock I K} {i j : I}
    (on : Meets s i j) (g : gain (s i) (s j) = 1) :
    let w := pay s i j j
    let f := (during (s i) (s j)).w
    pay s i j i = (fun _ => 0) ∧ resolve w f = back (s i) (s j) ∧
      receive w f = forth (s i) (s j) := by
  obtain ⟨a,b⟩ := payment on g
  rw [b]
  exact ⟨a,rfl,rfl⟩

theorem compute (x y : Row K) (k : K) :
    back x y k = (if x k + y k = 0 then x k else 0) ∧
    forth x y k = x k + y k - back x y k := by
  simp [back,forth,receive,resolve,total,shift,(trace x y).1]

/-- Conditions in a component. Preserve sum and
squared magnitude, send all net output forward, do not reverse the
sender's polarity. There is no condition on a subsequent encounter. -/
def Boundary (x y u v : ℤ) :=
  u + v = x + y ∧ u^2 + v^2 = x^2 + y^2 ∧
  (x + y ≠ 0 → u = 0) ∧ 0 ≤ x*u

def Compatible (x y : Row K) := ∀ k, x k = 0 ∨ y k = 0 ∨ x k + y k = 0

theorem forced (x y u v : ℤ) :
    Boundary x y u v ↔
    (x = 0 ∨ y = 0 ∨ x+y = 0) ∧ u = (if x+y = 0 then x else 0) ∧ v = x+y-u := by
  constructor
  · rintro ⟨sum,sq,fw,sign⟩
    have e : (u-x)*(u-y) = 0 := by
      have v' : v = x+y-u := by omega
      rw [v'] at sq
      have p : 2*((u-x)*(u-y)) = 0 := by
        calc
          _ = u^2 + (x+y-u)^2 - (x^2+y^2) := by ring
          _ = 0 := sub_eq_zero.mpr sq
      omega
    rcases mul_eq_zero.mp e with l|r
    · by_cases z : x+y = 0
      · rw [if_pos z]; omega
      · rw [if_neg z]; have := fw z; omega
    · by_cases z : x+y = 0
      · rw [if_pos z]
        have q : u = -x := by omega
        rw [q,mul_neg] at sign
        have a : x = 0 := by
          by_contra h
          have := mul_self_pos.mpr h
          omega
        omega
      · rw [if_neg z]; have := fw z; omega
  · rintro ⟨h,rfl,rfl⟩
    unfold Boundary
    split
    · next e => simp [mul_self_nonneg,show y = -x by omega]
    · next n =>
      rcases h with h|h|h
      · simp [h]
      · simp [h]
      · contradiction

theorem unique (x y u v : Row K) :
    (∀ k, Boundary (x k) (y k) (u k) (v k)) ↔
    Compatible x y ∧ u = back x y ∧ v = forth x y := by
  simp only [forced,Compatible,funext_iff,(compute x y _).2,(compute x y _).1]
  constructor
  · intro h
    exact ⟨fun k => (h k).1,fun k => (h k).2.1,fun k => by rw [(h k).2.2,(h k).2.1]⟩
  · rintro ⟨c,a,b⟩ k
    exact ⟨c k,a k,by rw [b k,a k]⟩

end Division.Return
