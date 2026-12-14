import OnlyOneRun
import HandOver
import LastCall

/-! Two possible histories after a public exclusion. Connect an actual
hit or miss to the field input. The coupling is supplied, the recipient's
final reading and the return budgets are derived. -/
set_option autoImplicit false
namespace InTime.AtTheReceiver
open JointDecision JointDecision.Hidden JointDecision.Attempts Composite Finset
open JointDecision.Raw.Four JointDecision.Field.Four
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

def tryBoth (d : Two G) (p q : Past) := fixed (Attempts.trials d [p, q])

theorem dispatch (fr : d.Free) (ne : p ≠ q) (h : Past) :
    reacts d powers 2 h (tryBoth d p q) ↔ h = p ∨ h = q := by
  rw [reacts, tryBoth, fixedPath _ _ _ (by simp [Attempts.trials]), selected fr (L := [p, q]) (by simp [ne]) h]
  simp

/-- No access to the hidden label. Inject one iff the first call happened. -/
def pulse (d : Two G) (p q h : Past) : ℤ :=
  if (heard (scene d powers h) 2 (tryBoth d p q)).head? = some true then 1 else 0

theorem pulseOn (fr : d.Free) (p q : Past) : pulse d p q p = 1 := by
  simp [pulse, tryBoth, Attempts.trials, Hidden.pair, fixed, heard, present fr p.property]

theorem pulseOff (fr : d.Free) (ne : p ≠ q) : pulse d p q q = 0 := by
  have off : ¬ enabled (scene d powers q) (d.mark p) (partner d p) := by
    intro hit
    have same := (mem_insert.mp hit.2.1).resolve_right (outside fr _ _)
    exact ne (Subtype.ext (distinct fr same))
  simp [pulse, tryBoth, Attempts.trials, Hidden.pair, fixed, heard, off]

/-- The last receiver is D in both routes. Only the direction of the
middle contact was chosen. The remaining sender is then forced.
D may receive a second, unreported input y. -/
def reading (forward : Bool) (x y : ℤ) (w : H → ℤ) : ℤ :=
  if forward then
    Division.send after (Division.adjust (now x w) middle y) fromA middle middle
  else
    Division.send other (Division.adjust (otherNow x w) middle y) last middle middle

theorem received (forward : Bool) (x y : ℤ) (w : H → ℤ) :
    reading forward x y w = y - (if forward then x else 0) := by
  cases forward
  · simpa [reading] using (atRecipient x y w).2.2.2
  · exact (atRecipient x y w).2.1

/-- The receiver gets just its own updated value. All allowed second
inputs are possible under each history, with arbitrary common field. -/
def message (d : Two G) (p q : Past) (forward : Bool) (allow : ℤ → Prop)
    (h : Past) (z : ℤ) :=
  reacts d powers 2 h (tryBoth d p q) ∧
    ∃ y w, allow y ∧ reading forward (pulse d p q h) y w = z

theorem messageIff (fr : d.Free) (ne : p ≠ q) (f : Bool) (allow : ℤ → Prop)
    (h : Past) (z : ℤ) :
    message d p q f allow h z ↔
      (h = p ∧ allow (z + if f then 1 else 0)) ∨ (h = q ∧ allow z) := by
  simp only [message, dispatch fr ne, received]
  constructor
  · rintro ⟨rfl | rfl, y, _, ok, rfl⟩
    · exact Or.inl ⟨rfl, by simpa [pulseOn fr] using ok⟩
    · exact Or.inr ⟨rfl, by simpa [pulseOff fr ne] using ok⟩
  · rintro (⟨rfl, ok⟩ | ⟨rfl, ok⟩)
    · exact ⟨Or.inl rfl, _, fun _ => 0, ok, by simp [pulseOn fr]⟩
    · exact ⟨Or.inr rfl, _, fun _ => 0, ok, by simp [pulseOff fr ne]⟩

/-- On the forward route a second step is necessary exactly when two
allowed inputs differ by one. On the reverse route there is always a
collision. Only the final local reading, not y itself, is delivered. -/
theorem recipientClock (fr : d.Free) (ne : p ≠ q) (f : Bool)
    {allow : ℤ → Prop} (someInput : ∃ y, allow y) (m : Nat) :
    canReturn d powers (message d p q f allow) (fun _ => m) ↔
      1 ≤ m ∧ ((∃ z, allow z ∧ allow (z + if f then 1 else 0)) → 2 ≤ m) := by
  classical
  rw [returnIff fr (mt (blocks fr) spaced)]
  let casesAt (z : ℤ) := univ.filter (fun h => message d p q f allow h z)
  have pairSize : ({p,q} : Finset Past).card = 2 := by simp [ne]
  have mem (z : ℤ) (i : Past) : i ∈ casesAt z ↔
      (i = p ∧ allow (z + if f then 1 else 0)) ∨ (i = q ∧ allow z) := by
    simp [casesAt, messageIff fr ne]
  change (∀ z, (casesAt z).card ≤ m) ↔ _
  constructor
  · intro bound
    obtain ⟨y, ok⟩ := someInput
    refine ⟨le_trans (card_pos.mpr ⟨q, (mem y q).mpr (.inr ⟨rfl, ok⟩)⟩) (bound y), ?_⟩
    rintro ⟨z, right, left⟩
    have eq : casesAt z = {p,q} := by
      ext h
      simp [mem, left, right]
    simpa only [eq, pairSize] using bound z
  · rintro ⟨one, two⟩ z
    by_cases both : allow z ∧ allow (z + if f then 1 else 0)
    · refine le_trans ?_ (two ⟨z, both⟩)
      rw [← pairSize]
      apply card_le_card
      intro h a
      simp only [mem_insert, mem_singleton]
      exact ((mem z h).mp a).imp And.left And.left
    · refine le_trans (card_le_one.mpr ?_) one
      intro h a i b
      rcases (mem z h).mp a with ⟨rfl, l⟩ | ⟨rfl, l⟩ <;>
        rcases (mem z i).mp b with ⟨rfl, r⟩ | ⟨rfl, r⟩
      · rfl
      · exact (both ⟨r, l⟩).elim
      · exact (both ⟨l, r⟩).elim
      · rfl

theorem quiet (fr : d.Free) (ne : p ≠ q) (f : Bool) (m : Nat) :
    canReturn d powers (message d p q f (fun y => y = 0)) (fun _ => m) ↔
      (if f then 1 else 2) ≤ m := by
  rw [recipientClock fr ne f (allow := fun y => y = 0) ⟨0, rfl⟩]
  cases f <;> simp
  omega

/-- Illustrative serialized schedule. The hearing, measurement, first
field contact, two trials and final two contacts are charged. Injecting
a bit or the other input has no separate cost in this comparison. -/
theorem atTen (fr : d.Free) (ne : p ≠ q) (f : Bool)
    {allow : ℤ → Prop} (someInput : ∃ y, allow y) :
    canReturn d powers (message d p q f allow) (fun _ => 10 - (3 + 1 + 1 + 2 + 2)) ↔
      f = true ∧ ∀ z, allow z → ¬ allow (z + 1) := by
  change canReturn d powers (message d p q f allow) (fun _ => 1) ↔ _
  rw [recipientClock fr ne f someInput]
  constructor
  · rintro ⟨_, b⟩
    cases f
    · obtain ⟨y, yes⟩ := someInput
      exact (by decide : ¬ (2 : Nat) ≤ 1) (b ⟨y, yes, by simpa using yes⟩) |>.elim
    · exact ⟨rfl, fun z a c => (by decide : ¬ (2 : Nat) ≤ 1) (b ⟨z, a, c⟩)⟩
  · rintro ⟨rfl, separate⟩
    exact ⟨le_rfl, fun ⟨z, a, c⟩ => (separate z a c).elim⟩

end
end InTime.AtTheReceiver
