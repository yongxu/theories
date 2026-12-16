import Init

/- A rival to the inference from a change of calculation to a change
   of ends. A comparison of two options uses only their own payoffs
   and attributed losses. There is no input naming a chosen option. -/
set_option autoImplicit false
namespace Concern.Account

variable {X : Type} (cash : X → Int) (loss : X → Nat)
variable {menu : X → Prop} {x y : X}

def after (x : X) : Int := cash x - loss x

/-- Among equal net scores prefer higher cash. Other ties are left open. -/
def later (menu : X → Prop) (x : X) : Prop :=
  ∀ y, menu y → after cash loss y ≤ after cash loss x ∧
    (after cash loss y = after cash loss x → cash y ≤ cash x)

/-- Could less be lost at a sacrifice smaller than the saving?
    An unchosen option can answer this question. -/
def avoidable (menu : X → Prop) (x : X) :=
  ∃ y, menu y ∧ loss y < loss x ∧ cash x - cash y < (loss x : Int) - loss y

noncomputable def standing (menu : X → Prop) (x : X) : Int := by
  classical
  exact if avoidable cash loss menu x then after cash loss x else cash x

def best (value : X → Int) (menu : X → Prop) (x : X) :=
  ∀ y, menu y → value y ≤ value x

theorem limits (menu : X → Prop) (x : X) :
    after cash loss x ≤ standing cash loss menu x ∧ standing cash loss menu x ≤ cash x := by
  unfold standing after
  split <;> omega

theorem noCharge (ok : later cash loss menu x) :
    standing cash loss menu x = cash x := by
  unfold standing
  apply if_neg
  rintro ⟨y,hy,_,h⟩
  have le := (ok y hy).1
  unfold after at le
  omega

theorem sameBest (hx : menu x) (ok : later cash loss menu x) :
    best (standing cash loss menu) menu x := by
  intro y hy
  rw [noCharge cash loss ok]
  obtain ⟨higher,tie⟩ := ok y hy
  by_cases ge : cash y ≤ cash x
  · exact Int.le_trans (limits cash loss menu y).2 ge
  have witness : avoidable cash loss menu y := by
    refine ⟨x,?_,?_,?_⟩
    · exact hx
    all_goals unfold after at higher tie; omega
  unfold standing
  rw [if_pos witness]
  unfold after at higher ⊢
  omega

theorem untouched (ok : best (standing cash loss menu) menu x) :
    ¬ avoidable cash loss menu x := by
  intro h
  obtain ⟨z,hz,hlt,lt⟩ := h
  have le := Int.le_trans (limits cash loss menu z).1 (ok z hz)
  have charged : avoidable cash loss menu x := ⟨z,hz,hlt,lt⟩
  unfold standing at le
  rw [if_pos charged] at le
  unfold after at le
  omega

/-- Even in an infinite menu, a sequence of cheaper reductions in
    loss must terminate: the loss is measured in nonnegative units. -/
theorem noHigher (ok : best (standing cash loss menu) menu x) (hy : menu y) :
    after cash loss y ≤ after cash loss x := by
  have clean := untouched cash loss ok
  have le := (limits cash loss menu x).2
  induction eq : loss y using Nat.strongRecOn generalizing y with
  | ind n ih =>
    by_cases charge : avoidable cash loss menu y
    · obtain ⟨z,hz,lt,better⟩ := charge
      have bound := ih _ (by omega : loss z < n) hz rfl
      unfold after at bound ⊢
      omega
    · have less := Int.le_trans (ok y hy) le
      have plain : standing cash loss menu y = cash y := by
        unfold standing; exact if_neg charge
      rw [plain] at less
      apply Int.le_of_not_gt
      intro net
      unfold after at net
      exact clean ⟨y,hy,by omega,by omega⟩

theorem later_iff (hx : menu x) :
    later cash loss menu x ↔ best (standing cash loss menu) menu x := by
  refine ⟨sameBest cash loss hx,?_⟩
  intro ok y hy
  refine ⟨noHigher cash loss ok hy,?_⟩
  intro tie
  have uncharged : ¬ avoidable cash loss menu y := by
    rintro ⟨z,hz,_,lt⟩
    have le := noHigher cash loss ok hz
    unfold after at le tie
    omega
  have le := Int.le_trans (ok y hy) (limits cash loss menu x).2
  unfold standing at le
  rwa [if_neg uncharged] at le

#print axioms later_iff
#print axioms noCharge
end Concern.Account
