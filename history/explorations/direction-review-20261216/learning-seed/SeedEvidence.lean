import SeedLoss

/-!
The new reading is necessary, but is it sufficient by itself? Here the
*same* proposal, current value and subsequent light require opposite
answers and different future predictions. An earlier observation matters.
-/
namespace Seed.Evidence

open Loss (bits)
inductive Place where
  | left | right | bright

def emit : Place → Bool
  | .left => false
  | .right => false
  | .bright => true

def step (key : Bool) : Place → Bool → Place
  | .left, false => .right
  | .right, false => .left
  | .left, true => if key then .left else .bright
  | .right, true => if key then .bright else .left
  | .bright, _ => .left

def source (key : Bool) (w : List Bool) := emit (w.foldl (step key) .left)
def plan : Offer Bool := ⟨[],[false],true⟩

theorem bounded (key : Bool) : Cap (source key) (2+1) := by
  let pool : List Place := [.left,.right,.bright]
  refine capMachine (step key) emit .left pool ?_
  intro x
  cases x
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

theorem available (key : Bool) :
    Returns (source key) [] [] [false] true := by
  refine ⟨⟨.refl _ _,.via _ [] [false],rfl,?_⟩,?_,?_⟩
  · cases key <;> decide
  · cases key
    · exact ⟨[false,false],fun _ => rfl⟩
    · exact ⟨[false],fun _ => rfl⟩
  · cases key
    · exact ⟨[],fun _ => rfl⟩
    · exact ⟨[false],fun _ => rfl⟩

/-- Any accurate book, independent of its layout or acquisition procedure. -/
theorem selected {key : Bool} {b : Book Bool Bool} (fit : Fits 2 (source key) b) :
    b.propose bits 2 = some plan := by
  have test := checkExact (s := []) bits (bounded key) fit
  let P (q : Offer Bool) := b.check bits 2 q = true
  have skip (a : Bool) : ¬ P ⟨[],[],a⟩ :=
    fun h => ((test ⟨[],[],a⟩).mp h).apart rfl
  have miss : ¬ P ⟨[],[false],false⟩ :=
    fun h => ((test ⟨[],[false],false⟩).mp h).apart rfl
  have hit : P plan := (test plan).mpr (available key)
  let rest := (candidates bits 2).drop 4
  change search (fun q => b.check bits 2 q = true)
    (⟨[],[],false⟩ :: ⟨[],[],true⟩ :: ⟨[],[false],false⟩ :: plan :: rest) = some plan
  unfold P at skip miss hit
  rw [search,if_neg (skip false),search,if_neg (skip true),search,if_neg miss,search,if_pos hit]

/-- The current value, message specifying the trial, and new measurement
alone cannot even determine a *single* later prediction. -/
theorem cannotForget :
    ¬ ∃ answer : Bool → Offer Bool → Bool → Bool, ∀ key,
      answer (source key []) plan (source key (nextHistory [] plan key)) =
        source key (nextHistory [] plan key ++ [false,true]) := by
  rintro ⟨answer,h⟩
  have e : true = false := (h false).symm.trans (h true)
  cases e

theorem canRemember (key : Bool) :
    let b := record bits 2 (source key)
    b.propose bits 2 = some plan ∧ source key (nextHistory [] plan key) = true ∧
    ∃ c, b.receive bits 2 plan true = some (key,c) ∧
      ∀ u, c.predict bits 2 u = source key (nextHistory [] plan key ++ u) := by
  have fit := recorded bits 2 (source key)
  have p := selected fit
  have lit : source key (nextHistory [] plan key) = true := by cases key <;> rfl
  obtain ⟨c,r,h,_⟩ := oneReading (s := []) (bounded key) fit p key
  rw [lit] at r
  exact ⟨p,lit,c,r,startRead bits (bounded key) h⟩

end Seed.Evidence
