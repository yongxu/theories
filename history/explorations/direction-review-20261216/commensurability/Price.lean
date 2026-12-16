import Dao.Core.Composition

/-!
An action leaves a position x and a wallet m. A later request c costs k x c.
All costs and wallets use natural units. Test every requested remaining
balance, including zero. No preference relation on requests is supplied.
-/
namespace CommonPrice

open Dao.Core.Composition Dao.Core.Observation

variable {X C : Type} (k : X → C → Nat)

def keeps (t : C × Nat) (s : X × Nat) : Prop :=
  k s.1 t.1 + t.2 ≤ s.2

def Rankable : Prop :=
  ∃ P : TotalPreorder (X × Nat), SafeOrder (keeps k) P.le

/-- A position has one price independent of the request. A common offset
can be moved from all prices into the thresholds. -/
def Common : Prop :=
  ∃ p : X → Int, ∃ base : C → Int, ∀ x c, (k x c : Int) = p x + base c

theorem spendable {p : X → Int} {base : C → Int}
    (h : ∀ x c, (k x c : Int) = p x + base c) (x : X) (m : Nat) (c : C) (r : Nat) :
    keeps k (c, r) (x, m) ↔ (m : Int) - p x ≥ base c + r := by
  change k x c + r ≤ m ↔ _
  have := h x c
  omega

/-- The common price per position is identified up to one constant.
No intrinsic common zero was obtained. -/
theorem sameDifferences {p q : X → Int} {b d : C → Int} (c : C)
    (h : ∀ x i, (k x i : Int) = p x + b i)
    (h' : ∀ x i, (k x i : Int) = q x + d i) (x y : X) :
    p x - p y = q x - q y := by
  have h₁ := h x c
  have h₂ := h y c
  have h₃ := h' x c
  have h₄ := h' y c
  omega

/-- A two-by-two test reconstructs prices by choosing one row and column. -/
theorem commonIff [Nonempty X] [Nonempty C] :
    Common k ↔ ∀ x y c d, k x c + k y d = k x d + k y c := by
  constructor
  · rintro ⟨p, b, h⟩ x y c d
    have h₁ := h x c
    have h₂ := h y c
    have h₃ := h x d
    have h₄ := h y d
    omega
  · intro h
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨i⟩ := ‹Nonempty C›
    refine ⟨fun x => (k x i : Int) - k a i, fun c => k a c, ?_⟩
    intro x c
    change (k x c : Int) = (k x i : Int) - k a i + k a c
    have := h x a c i
    omega

/-- Even when k is not separable, replacing one wallet by another is
governed by the differences for all individual requests. -/
theorem replace (x y : X) (m n : Nat) :
    ContextDominates (keeps k) (x, m) (y, n) ↔
    ∀ c, k x c ≤ m → m + k y c ≤ n + k x c := by
  constructor
  · intro h c paid
    have ok : keeps k (c, m - k x c) (x, m) := by
      change k x c + (m - k x c) ≤ m
      omega
    have h' := h _ ok
    change k y c + (m - k x c) ≤ n at h'
    omega
  · rintro h ⟨c,r⟩ ok
    change k x c + r ≤ m at ok
    change k y c + r ≤ n
    have := h c (by omega)
    omega

/-- Sharp granularity effect. When the cross sums differ by one, the
integer wallets cannot put a strict reversal between the two breakpoints.
If the gap reaches two, we exhibit two nonnegative wallets that do. -/
theorem rankableIff :
    Rankable k ↔ ∀ x y c d, k x c + k y d ≤ k x d + k y c + 1 := by
  unfold Rankable
  rw [totalSafeIffNested]
  constructor
  · intro h x y c d
    apply Nat.le_of_not_gt
    intro bad
    let m := k x d + k x c
    let n := k y d + k x c - 1
    rcases h (x,m) (y,n) with le | ge
    · have := (replace k x y m n).mp le d (by unfold m; omega)
      unfold m n at this
      omega
    · have := (replace k y x n m).mp ge c (by unfold n; omega)
      unfold m n at this
      omega
  · rintro h ⟨x,m⟩ ⟨y,n⟩
    rw [replace, replace]
    classical
    by_cases all : ∀ c, k x c ≤ m → m + k y c ≤ n + k x c
    · exact Or.inl all
    · right
      intro d _paid
      apply Nat.le_of_not_gt
      intro bad
      apply all
      intro c _ok
      have := h x y d c
      omega

/-- With unchanged charges, also admit wallets and reserves in half units.
In this enlarged experiment, a safe total ranking already forces the
existence of a common additive price, even for infinite X and C. -/
theorem halfUnit [Nonempty X] [Nonempty C] :
    Rankable (fun x c => 2 * k x c) ↔ Common k := by
  rw [rankableIff, commonIff]
  constructor
  · intro h x y c d
    have h₁ := h x y c d
    have h₂ := h x y d c
    omega
  · intro h x y c d
    have := h x y c d
    omega

end CommonPrice
