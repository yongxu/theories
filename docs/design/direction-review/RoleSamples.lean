import RoleChance
import RolePointer
import Echo

/-!
# A second reading and a second preparation

The normal port is east, the tie port north. Report true for the positive
east outcome. Reusing the first carrier gives the projected first answer
a second time. Independent preparations multiply the exceptional mass
in the ordinary support, even though the decision concerns a single bit.
-/

namespace RoleSamples

open Dao.Analysis.Probability OneSidedReport RoleOptions RoleChannel RoleChance
open RolePointer Echo.Port
open scoped InnerProductSpace
noncomputable section

structure Channel where
  output : Type
  [finite : Fintype output]
  ordinary : FinDist output
  tie : FinDist output

attribute [instance] Channel.finite

def overlap (k : Channel) := forced k.ordinary k.tie
def usable (k : Channel) (d a : ℝ) := Through d a (fun _ => k.ordinary) (fun _ => k.tie)

def pair (k l : Channel) : Channel where
  output := k.output × l.output
  ordinary := prodDist k.ordinary l.ordinary
  tie := prodDist k.tie l.tie

theorem factor (k l : Channel) : overlap (pair k l) = overlap k * overlap l :=
  copies k.ordinary k.tie l.ordinary l.tie _ _ (fun _ _ => rfl) (fun _ _ => rfl)

def samples (k : Channel) : Nat → Channel
  | 0 => { output := Unit, ordinary := diracDist (), tie := diracDist () }
  | n+1 => pair k (samples k n)

theorem product (k : Channel) (n : Nat) :
    overlap (samples k n) = overlap k ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact full _ _ (fun _ => id)
  | succ n ih => rw [samples,factor,ih,pow_succ']

theorem threshold (k : Channel) (n : Nat) :
    usable (samples k n) (3/4) (4/21) ↔ overlap k ^ n ≤ 1/3 := by
  rw [← product,usable,ports]
  exact ⟨fun e => e.1, fun e => ⟨e,e.trans (by norm_num)⟩⟩

theorem fullSupport (k : Channel) (h : ∀ y, 0 < k.tie.w y → 0 < k.ordinary.w y)
    (n : Nat) : ¬ usable (samples k n) (3/4) (4/21) := by
  rw [threshold,overlap,full _ _ h,one_pow]
  norm_num

private theorem two : (Int.toNat 2 : Nat) = 2 := rfl

def single (p : Echo.Port) : FinDist Bool where
  w b := (Echo.spin (Echo.xy p) (.read east (!b))).1 / (2 : ℝ)
  nonneg _ := by positivity
  sumEqOne := by rw [Fintype.sum_bool]; cases p <;> norm_num [two,Echo.spin,Echo.xy,Echo.branch,Echo.turn,Echo.quarter]

def repeated (p : Echo.Port) : FinDist (Bool × Bool) where
  w z := (Echo.run Echo.spin (Echo.xy p)
    [.read east (!z.1), .read east (!z.2)]).1 / (4 : ℝ)
  nonneg _ := by positivity
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    cases p <;>
      norm_num [two,Fintype.sum_bool,Echo.run,Echo.spin,Echo.xy,Echo.branch,Echo.turn,Echo.quarter]

/-- The same calculation also applies to a physical four-port relay
restricted to Echo's operations. -/
theorem relay (p : Echo.Port) (x y : Bool) :
    (repeated p).w (x,y) =
    (Echo.run Echo.dial p [.read east (!x),.read east (!y)]).1 / (4 : ℝ) := by
  dsimp only [repeated]
  rw [Echo.samePath]

def fresh : Channel where
  output := Bool
  ordinary := single east
  tie := single north

def same : Channel where
  output := Bool × Bool
  ordinary := repeated east
  tie := repeated north

theorem once : overlap fresh = 1/2 := by
  change forced (single east) (single north) = _
  norm_num [two,forced,Fintype.sum_bool,single,Echo.spin,Echo.xy,Echo.branch,
    Echo.turn,Echo.quarter]

theorem reread : overlap same = 1/2 := by
  change forced (repeated east) (repeated north) = _
  norm_num [two,forced,Fintype.sum_prod_type,Fintype.sum_bool,repeated,Echo.run,Echo.spin,
    Echo.xy,Echo.branch,Echo.turn,Echo.quarter]

theorem differs :
    ¬ usable fresh (3/4) (4/21) ∧ ¬ usable same (3/4) (4/21) ∧
    usable (pair fresh fresh) (3/4) (4/21) := by
  have eq (k : Channel) : usable k (3/4) (4/21) ↔ overlap k ≤ 1/3 := by
    rw [usable,ports]
    exact ⟨fun e => e.1, fun e => ⟨e,e.trans (by norm_num)⟩⟩
  rw [eq,eq,eq,factor,once,reread]
  norm_num

/-- No other finite adaptive meter on a single pure carrier with
this overlap can rescue the paying side. -/
theorem oneCarrier {E F Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype Y] {x u : E}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (e : ‖⟪x,u⟫_ℂ‖^2 = 1/2)
    (M : Bool → Meter E F Y) :
    ¬ Through (3/4) (4/21) (fun b => read (M b) hx) (fun b => read (M b) hu) := by
  intro ok
  have e' := (ports _ _).mp ok
  linarith [lower (M false) hx hu,e'.1]

#print axioms factor
#print axioms product
#print axioms threshold
#print axioms fullSupport
#print axioms relay
#print axioms once
#print axioms reread
#print axioms differs
#print axioms oneCarrier

end
end RoleSamples
