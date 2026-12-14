import Revisable

/-! Compare on the same state. One more contact can leave an old policy
perfectly capable of restoring the old scene and unable to honor a new
refusal. Neither the preference nor the right to refuse is a physical law. -/
set_option autoImplicit false
namespace InTime.WhoActs
open JointDecision.Attempts JointDecision.Raw.Four JointDecision.Field AtTheReceiver Composite

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h j : Past} {c : ℤ}

/-- First none → middle, then middle → none. Even letting the final
recipient replace its decision arbitrarily upon a private refusal will
not help. The first recipient still acts on the unchanged observation. -/
theorem stillRestoresButOverrides (fr : d.Free) (ne : h ≠ j) (big : 4 ≤ c^2)
    {l r : ℤ → Option (Plan G)} (old : worksFor d h j true true c l r)
    {i : Past} (past : i = h ∨ i = j) (w : H → ℤ) (v : Division.Values (Option J))
    (share : inherits (lastValues d h j i true w) middle v) :
    let s := splitAt (lastStock true) middle c
    let route := [(none, some middle), (some middle, none)]
    let u := Division.exchange s v route
    Division.Allowed s route ∧ l (u none) = none ∧
      (∃ t, r (u (some middle)) = some t ∧ restore d i t ∧ ¬ keepExit d i t) ∧
      ∀ stopped, ¬ honors d i (r (u (some middle))) (l (u none)) stopped := by
  have unchanged : Division.adjust (lastValues d h j i true w) middle 0 =
      lastValues d h j i true w := by
    funext k
    simp [Division.adjust, Division.spike]
  have inherited : inherits (Division.adjust (lastValues d h j i true w) middle 0) middle v :=
    unchanged.symm ▸ share
  have large : 3 ≤ modulus c := by unfold modulus; omega
  have kept := (stillActs fr ne large (b := 0) (forward := true) old past w v inherited).1
  obtain ⟨allowed, quiet, t, sent, done⟩ :=
    kept [(some middle, none)] (by simp)
  refine ⟨allowed, quiet, ⟨t, sent, done, changesScene done⟩, ?_⟩
  intro stopped honorsStop
  have off := (senderMustWait honorsStop).1
  cases off.symm.trans sent

/-- A serialized continuation of atTen. Nine slots have been used at D.
The budget must cover every promised history, even if the report is too
expensive. A late history may not be discarded to repair the guarantee. -/
def fitsAll (window : ℕ → Prop) (split : ℕ) (wait : ℕ → ℕ) (due : ℕ) :=
  ∀ n, window n → 9 + split + (n+1) + wait n + 1 ≤ due

def timely {V : Type*} (d : Two G) (h j : Past) (c : ℤ)
    (window : ℕ → Prop) (tag : ℤ → V) (split : ℕ) (wait : ℕ → ℕ) (due : ℕ) :=
  fitsAll window split wait due ∧ ∃ l r, revisable d h j c window tag l r

/-- For one or two contacts the two final sizes are 36 and 44100 at
c=2. One bit suffices. Even unlimited extra time on that same interface
cannot substitute for the missing distinction. -/
theorem twoLengths (fr : d.Free) (ne : h ≠ j) (split cost due : ℕ) :
    (timely d h j 2 (fun n => n ≤ 1) (fun q => decide (q = 36))
      split (fun _ => cost) due ↔ 12 + split + cost ≤ due) ∧
    ¬ timely d h j 2 (fun n => n ≤ 1) (fun _ => ()) split (fun _ => cost) due := by
  have big : (4 : ℤ) ≤ 2^2 := by decide
  constructor
  · rw [timely, revisableIff fr ne big]
    constructor
    · intro win
      have limit := win.1 1 le_rfl
      dsimp only at limit
      omega
    · intro room
      refine ⟨fun n hn => by dsimp only; omega, ?_⟩
      intro n m hn hm e
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
          first | rfl | exact absurd e (by decide)
  · intro yes
    exact Nat.zero_ne_one ((noTag fr ne big).mp yes.2 0 1 (by decide) le_rfl)

end InTime.WhoActs
