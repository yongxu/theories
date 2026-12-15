import PacketExtension
import AdditiveEffects

/-! The measured accepted exposure is given only on feasible
integer sends. Two positive extensions for acceptance and rejection
must sum to the weight coordinate. Thus every such counter extends
to the whole cone, including directions that no finite send attains. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

local notation "W" => (ℝ × V)

structure Counter (D : Travel G) (w f : ℕ → G → ℝ) : Prop where
  serial : D.Joins f
  valid : ∀ k x, D.ticks x ≤ k → 0 ≤ f k x ∧ f k x ≤ w k x

def Agrees (D : Travel G) (a : G →+ V) {E : Type*} (f : ℕ → G → E) (m : (ℝ × V) → E) :=
  ∀ k x, D.ticks x ≤ k → m (D.label a k x) = f k x

variable {f w : ℕ → G → ℝ} {m n : (ℝ × V) → ℝ}

theorem Counter.extend (c : D.Counter w f) (b : D.Fair w) (r : D.Coordinates a) :
    ∃ m, Counts m ∧ D.Agrees a f m := by
  obtain ⟨u,i,j⟩ := c.serial.nonnegative (fun k x p => (c.valid k x p).1) r
  obtain ⟨v,l,q⟩ := (b.serial.diff c.serial).nonnegative
    (fun k x p => sub_nonneg.mpr (c.valid k x p).2) r
  have s : u+v = LinearMap.fst ℝ ℝ V := by
    apply r.determine
    intro k x p
    rw [LinearMap.add_apply,j k x p,q k x p]
    change f k x + (w k x - f k x) = D.exposure k x
    rw [b.measured p]
    ring
  refine ⟨u,⟨fun z p => ⟨i z p,?_⟩,fun x y _ _ => map_add u x y⟩,j⟩
  have e : u z + v z = z.1 := DFunLike.congr_fun s z
  linarith only [e,l z p]

theorem Coordinates.unique_count (r : D.Coordinates a) (c : Counts m) (t : Counts n)
    (h : D.Agrees a f m) (q : D.Agrees a f n) (z : W) (p : Future z) : m z = n z := by
  obtain ⟨u,i⟩ := c.linear
  obtain ⟨v,j⟩ := t.linear
  have e : u = v := by
    apply r.determine
    intro k x b
    rw [i _ (r.label_future b),j _ (r.label_future b),h k x b,q k x b]
  rw [← i z p,← j z p,e]

theorem Coordinates.restrict (r : D.Coordinates a) (b : D.Fair w)
    (t : Counts m) (h : D.Agrees a f m) : D.Counter w f := by
  constructor
  · intro k x l y i j
    have p := (D.join x y).trans (Nat.add_le_add i j)
    rw [← h k x i,← h l y j,← h _ _ p,r.label_joins k x l y i j,
      t.together _ _ (r.label_future i) (r.label_future j)]
  intro k x i
  rw [← h k x i,b.measured i]
  exact t.bounds _ (r.label_future i)

end
end Relay.Travel
