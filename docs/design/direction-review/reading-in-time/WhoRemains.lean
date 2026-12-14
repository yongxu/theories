import AfterManyContacts
import NoFixedInitiator

/-! Apply the persistence result to both possible histories at D and
both directions, without installing any new local decision rule. -/
set_option autoImplicit false
namespace InTime.WhoActs
open JointDecision.Raw.Four JointDecision.Attempts JointDecision.Field AtTheReceiver Composite

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h j : Past}

/-- i sent first, k received first. These labels are only in the
specification; the two policies read nothing but their current numbers. -/
def delayed (t : Division.Stock (Option J) (Option H)) (v : Division.Values (Option J))
    (i k : Option J) (P : Plan G → Prop) (l r : ℤ → Option (Plan G)) :=
  ∀ L : Division.Plan (Option J), (∀ p ∈ L, p = (i,k) ∨ p = (k,i)) →
    let final := Division.exchange t v ((i,k) :: L)
    Division.Allowed t ((i,k) :: L) ∧
      l (final i) = none ∧ ∃ a, r (final k) = some a ∧ P a

omit [Group G] [DecidableEq G] in
private theorem bothDirections {c : ℤ} (large : 3 ≤ modulus c)
    {s : Division.Stock J H} (gone : s middle = 0)
    {a b : ℤ} {P Q : Plan G → Prop} (conflict : ∀ t, P t → Q t → False)
    {l r : ℤ → Option (Plan G)}
    (ok : covers P Q (source true c) (result c a) (result c b) l r)
    (v : Division.Values (Option J)) (sum : v none + v (some middle) = a) :
    let t := splitAt s middle c
    delayed t v none (some middle) P l r ∧ delayed t v (some middle) none P r l := by
  intro t
  obtain ⟨g, opp⟩ := fromZero gone (lawful s middle c)
  have rev : covers P Q (source true c) (result c a) (result c b) r l :=
    ⟨fun u => (ok.1 u).symm, fun u => (ok.2 u).symm⟩
  have contact : Division.gain (t none) (t (some middle)) = c^2 := g
  have back := (Division.swap (t (some middle)) (t none)).trans contact
  have opposite (k) : t (some middle) k + t none k = 0 := (add_comm ..).trans (opp k)
  constructor
  · intro L only
    exact ⟨(persistent (by simp) opp contact large v L only).1,
      firstRecipient conflict ok (by simp) opp contact large v sum L only⟩
  · intro L only
    exact ⟨(persistent (by simp) opposite back large v L only).1,
      firstRecipient conflict rev (by simp) opposite back large v
        ((add_comm ..).trans sum) L only⟩

/-- Same initial histories, same field, same arbitrary division and
policies as in the one-contact experiment. Additional contacts are paid
and internal. There is one terminal decision, not a vote at each step. -/
theorem stillActs (fr : d.Free) (ne : h ≠ j) {c b : ℤ} (large : 3 ≤ modulus c)
    {forward : Bool} {l r : ℤ → Option (Plan G)}
    (win : withBias d h j forward true c b l r) {i : Past} (past : i = h ∨ i = j)
    (w : H → ℤ) (v : Division.Values (Option J))
    (inheritance : inherits (Division.adjust (lastValues d h j i forward w) middle b)
      middle v) :
    let t := splitAt (lastStock forward) middle c
    delayed t v none (some middle) (restore d i) l r ∧
      delayed t v (some middle) none (restore d i) r l := by
  have ok := ((biasedPhysical fr ne forward true c b l r).mp win).2
  have sum := inheritance.1
  rw [Division.adjust, Division.spike, if_pos rfl] at sum
  rcases past with rfl | rfl
  · rw [firstTotal fr ne] at sum
    exact bothDirections large (goneAtD forward) (incompatible fr ne) ok v sum
  · rw [secondTotal fr ne] at sum
    exact bothDirections large (goneAtD forward) (incompatible fr ne.symm)
      ⟨ok.2,ok.1⟩ v sum

end InTime.WhoActs
