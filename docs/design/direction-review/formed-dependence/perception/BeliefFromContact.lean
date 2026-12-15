import ContactSignals

/-! A deterministic two-hypothesis filter. Only traces observable through
the specified interface are used. Evidence weights are unnormalised. -/
namespace Composite.Possibility.Four.Echo

abbrev Record := List (Bool × Bool)

/-- The next move can use the entire record. A fixed random seed
could likewise be included in the choice function. -/
def tries (choose : Record → Bool) : ℕ → Scene → Record → Record
  | 0, _, r => r
  | n+1, s, r =>
    let a := choose r
    tries choose n (doAct s a) ((a,echo s a)::r)

theorem hidden (choose : Record → Bool) (n : ℕ) (k : Bool) (x y : Bits)
    (same : x.1 = y.1) (r : Record) :
    tries choose n (scene k x) r = tries choose n (scene k y) r := by
  induction n generalizing x y r with
  | zero => rfl
  | succ n ih =>
    simp only [tries,(transition _ _ _).1,(transition _ _ _).2,same]
    apply ih
    cases choose r <;> simp [delta,same]

/-- The same immediately successful command in both scenes can leave
opposite repair opportunities for T. Even without looking at probabilities
the return bit of the command is insufficient. -/
theorem intervention :
    let s := scene true full
    let t := scene true (true,false)
    echo s true = true ∧ echo t true = true ∧
    Repairs s T ∧ ¬Repairs (doAct s true) T ∧
    ¬Repairs t T ∧ Repairs (doAct t true) T := by
  simp only [(transition _ _ _).1,(transition _ _ _).2,← (meaning _ _).2,response]
  decide

def conditionOn {α : Type} [DecidableEq α] (w : Bool → ℕ) (predict : Bool → α)
    (data : α) (h : Bool) := if predict h = data then w h else 0

/-- A general condition for exact posterior collapse after a deterministic
observation. No information about the true state is passed to the update. -/
theorem resolves {α : Type} [DecidableEq α] (w : Bool → ℕ) (positive : ∀ i, 0 < w i)
    (f : Bool → α) (truth : Bool) :
    (∀ i, 0 < conditionOn w f (f truth) i ↔ i = truth) ↔ f true ≠ f false := by
  have p (i : Bool) : 0 < conditionOn w f (f truth) i ↔ f i = f truth := by
    unfold conditionOn
    split
    · exact iff_of_true (positive i) (by assumption)
    · simp [*]
  simp only [p]
  cases truth <;> simp [Bool.forall_bool,ne_comm]

theorem no_evidence (w : Bool → ℕ) (choose : Record → Bool) (n : ℕ) (k v truth : Bool) :
    let f := fun j => tries choose n (scene k (v,j)) []
    conditionOn w f (f truth) = w := by
  funext i
  exact if_pos (hidden choose n k (v,i) (v,truth) rfl [])

/-- Hold the question and weights fixed. Forming K changes whether the
new channel can separate the hypotheses. K is formed by U,T themselves. -/
theorem evidence (w : Bool → ℕ) (positive : ∀ i, 0 < w i) (k v truth : Bool) :
    let f := fun j => (sense (scene k (v,j))).1
    (∀ i, 0 < conditionOn w f (f truth) i ↔ i = truth) ↔ k = true := by
  dsimp only
  rw [resolves w positive]
  cases k <;> simp [response]

/-- A fixed command can hide the dependence even when the other sensor
can read it: at v=false the two policies 'try B' and 'do nothing' agree.
Doing A first separates their consequences. -/
theorem masked (j : Bool) :
    let s := scene true (false,j)
    doAct s true = s ∧
    (sense (doAct (doAct s false) true)).1.2 ≠ (sense (doAct s false)).1.2 := by
  simp only [(transition _ _ _).1,response]
  cases j <;> decide

end Composite.Possibility.Four.Echo
