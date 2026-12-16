import Extent
import Mathlib.Tactic.FinCases

/-! Six rows are precisely all two-item endpoints, with no omissions
and no repetitions at the start. The numbers only specify the probes. -/
namespace Release.Example
open Matrix Finset Return.Pairs
noncomputable section
abbrev V := Fin 4
abbrev I := Fin 6

def seed : Net I V
  | 0 => (0,1)
  | 1 => (1,2)
  | 2 => (2,3)
  | 3 => (3,0)
  | 4 => (0,2)
  | 5 => (1,3)

theorem valid : Valid seed := by unfold Valid; decide
theorem full : AllPairs seed := by unfold AllPairs Ends; decide

def label (i : I) : Cell V :=
  ⟨{(seed i).1,(seed i).2},by simp [valid i]⟩

theorem enumeration : Function.Bijective label := by
  have injective : Function.Injective label := by
    have h : ∀ i j : I, ({(seed i).1,(seed i).2} : Finset V) =
        {(seed j).1,(seed j).2} → i = j := by decide
    exact fun {i j} e => h i j (congrArg Subtype.val e)
  apply (Fintype.bijective_iff_injective_and_card label).mpr
  exact ⟨injective,by rw [Fintype.card_fin, Fintype.card_finset_len]; decide⟩

theorem from_step (i : I) (x : V) :
    table seed i x = initial V (label i) x ∧
    (table seed i x = 1 ↔ (history V).system.step (single x) (Return.Pairs.full (label i))) := by
  rw [from_single]
  simp only [table,initial,label,of_apply,mem_insert,mem_singleton]
  split_ifs <;> simp_all

def first := meet seed 4 1
def ready := meet first 5 2
def openRow := meet ready 0 1
def used := meet openRow 2 0
def closed := meet used 0 1
def skip := meet openRow 0 1

theorem prepare_run : Run seed 2 ready := (Run.start.step 4 1).step 5 2
theorem open_run : Run seed 3 openRow := prepare_run.step 0 1
theorem closed_run : Run seed 5 closed := (open_run.step 2 0).step 0 1

def w (x : V) : ℝ := if x = 0 ∨ x = 2 then 1 else -1

theorem pairs :
    ready 0 = (0,1) ∧ ready 1 = (1,2) ∧ ready 2 = (2,3) ∧ ready 3 = (3,0) ∧
    ready 4 = (0,1) ∧ ready 5 = (1,2) := by decide

theorem quiet_at : BalancedAt ready w := by
  intro i
  have g : ∀ k : I, ((ready k).1 = 0 ∨ (ready k).1 = 2) ↔
      ¬((ready k).2 = 0 ∨ (ready k).2 = 2) := by decide
  unfold w
  by_cases e : (ready i).2 = 0 ∨ (ready i).2 = 2 <;> norm_num [g i,e]

theorem two_needed : (needed seed w).card = 2 := by
  classical
  have l := minimum prepare_run quiet_at
  have b : ({4,5} : Finset I) ⊆ needed seed w := by
    intro k h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> norm_num [needed,Clean,seed,w, show (1:V) ≠ 2 by decide, show (3:V) ≠ 0 by decide, show (3:V) ≠ 2 by decide]
  exact le_antisymm l ((show ({4,5} : Finset I).card = 2 by decide) ▸ card_le_card b)

theorem bypass : Bypass ready 0 := by
  have a : Around ready 0 0 := Around.start
  have b : Around ready 0 3 := Around.left (j := 3) (by decide) a
  have c : Around ready 0 2 := Around.left (j := 2) (by decide) b
  exact Around.left (j := 1) (by decide) c

theorem live : w (openRow 0).1 + w (openRow 0).2 = 2 := by
  change w 0 + w 2 = 2
  norm_num [w]

theorem extra : More (table ready) (table openRow) :=
  (criterion (prepare_run.valid valid) 0 1).mpr
    ⟨bypass,w,quiet_at,by change w (openRow 0).1 + w (openRow 0).2 ≠ 0; rw [live]; norm_num⟩

theorem signal : table openRow *ᵥ w = Pi.single 0 2 :=
  (pulse (i := 0) (j := 1) (prepare_run.valid valid) quiet_at live).1

/-- No input, even after arbitrarily many old updates, could isolate
row 0 at the original full layer or either intermediate preparation. -/
theorem square_blocks (s : Net I V) (v : Valid s)
    (a : s 0 = (0,1)) (b : s 1 = (1,2)) (c : s 2 = (2,3)) (d : s 3 = (3,0)) (n : Nat) :
    ¬Single (Return.update^[n] (table s)) 0 := by
  intro h
  obtain ⟨u,e⟩ := original_only (table s) n _ h
  have step (k : I) := (read s v u k).symm.trans (congrFun e k)
  have p := step 0
  have q := step 1
  have r := step 2
  have t := step 3
  norm_num [a,b,c,d,Pi.single_apply,show (2:I) ≠ 0 by decide,show (3:I) ≠ 0 by decide] at p q r t
  linarith

theorem unavailable (n : Nat) :
    ¬Single (Return.update^[n] (table seed)) 0 ∧
    ¬Single (Return.update^[n] (table first)) 0 ∧
    ¬Single (Return.update^[n] (table ready)) 0 :=
  ⟨square_blocks seed valid rfl rfl rfl rfl n,
    square_blocks first (valid.meet_valid 4 1) rfl rfl rfl rfl n,
    square_blocks ready (prepare_run.valid valid) rfl rfl rfl rfl n⟩

end
end Release.Example
