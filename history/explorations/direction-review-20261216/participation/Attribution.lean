import Witness

/-! The former global score table need not be sent to participant 1.
    What can be inferred from this person's own scores and visitors?
    Consent, payment and timing are separate questions. -/
set_option autoImplicit false
namespace Participation.Attribution
open Meeting Meeting.Example30 Meeting.Example48 Dao.Core.Observation

def change (f : Person → Person) (i : Person) : Person := if i = 1 then 0 else f i

def role (f : Person → Person) :=
  ¬ Can (atLoss f 2) 0 3 ∧ Can (atLoss (change f) 2) 0 3

/-- Participant 1's own destination and the visitors to site 1. -/
def localFile (f : Person → Person) :=
  f 1 = 2 ∧ f 0 ≠ 1 ∧ f 2 = 1 ∧ f 3 = 1

theorem help {f : Person → Person} (visit : f 3 = 1) :
    Route (atLoss (change f) 2) 0 3 2 := by
  have first : Route (atLoss (change f) 2) 0 1 1 :=
    Route.here.forward (j := 0) ⟨.inl rfl,by decide⟩ ⟨.inr rfl,by decide⟩
  exact first.forward (j := 1) ⟨.inl rfl,by decide⟩
    ⟨.inr (by simpa [change,show (3:Person) ≠ 1 by decide] using visit),by decide⟩

theorem atTwo {f : Person → Person} (hf : localFile f) (go : f 0 = 2) :
    f = adopt := by
  obtain ⟨a,_,b,c⟩ := hf
  funext i
  have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (show ∀ j : Person, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
  rcases eq with rfl|rfl|rfl|rfl
  · exact go
  · exact a
  · exact b
  · exact c

/-- Exact condition over *all* global completions of the local file. -/
theorem pivotal {f : Person → Person} (hf : localFile f) (self : f 0 ≠ 0) :
    role f ↔ f 0 = 2 := by
  constructor
  · intro h
    by_contra other
    have avoid := hf.2.1
    have third : f 0 = 3 :=
      (show ∀ j : Person, j ≠ 0 → j ≠ 1 → j ≠ 2 → j = 3 by decide) _ self avoid other
    exact h.1 (viaRoute (Route.here.forward (j := 3)
      ⟨.inr third,by decide⟩ ⟨.inl rfl,by decide⟩))
  · intro go
    refine ⟨?_,viaRoute (help hf.2.2.2)⟩
    rw [atTwo hf go]
    exact separated adopt 2 0 3 (row false true true true) (by decide) (by decide)

/-- Visible 01 above 13 excludes 0 choosing 3. The choice of 3 to
    visit 1 would otherwise complete a strict chain 01 < 03 < 13. -/
theorem infer {V : Type} [LinearOrder V] {s : Person → Person → V}
    {f : Person → Person} (symm : ∀ i j, s i j = s j i)
    (top : Top s f) (seen : localFile f) (order : s 1 3 ≤ s 1 0) :
    role f := by
  have self := (top 0).1
  apply (pivotal seen self).mpr
  by_contra other
  have avoid := seen.2.1
  have third : f 0 = 3 :=
      (show ∀ j : Person, j ≠ 0 → j ≠ 1 → j ≠ 2 → j = 3 by decide) _ self avoid other
  have back := seen.2.2.2
  have a := (top 0).2 1 (by decide) (by rw [third]; decide)
  have b := (top 3).2 0 (by decide) (by rw [back]; decide)
  rw [third,symm 0 1,symm 0 3] at a
  rw [back,symm 3 1] at b
  exact (not_lt.mpr order) (lt_trans a b)

theorem known : role adopt :=
  infer (s := fresh) (by decide) recorded.1 (by unfold localFile; decide) (by decide)

def left := table 284811 342087 328693 477987 454745 140006
def right := table 284811 328693 342087 477987 454745 140006
def nearby : Person → Person := row 3 2 1 1

theorem twoExplanations :
    Top left adopt ∧ Top right nearby ∧ (∀ j, left 1 j = right 1 j) ∧
    localFile adopt ∧ localFile nearby ∧ role adopt ∧ ¬ role nearby := by
  have hx : localFile nearby := by unfold localFile; decide
  exact ⟨by unfold Meeting.Top; decide,by unfold Meeting.Top; decide,by decide,
    by unfold localFile; decide,hx,known,fun h =>
      (show nearby 0 ≠ 2 by decide) ((pivotal hx (by decide)).mp h)⟩

variable {S O : Type}

/-- A responding agent can still be ignorant of the cause of silence.
    A failed attempt, a faithful signal and a stable convention identify
    the duty. Neither the participants' private wishes nor even the
    structural diagnosis in every case are required. -/
theorem duty (caused invited : S → Prop) (word : S → O) (decode : O → Bool)
    (silent : ∀ s, invited s → caused s)
    (faithful : ∀ s, decode (word s) = true ↔ invited s) :
    Response.Shared (fun _ => True) word
      (fun s (act : Bool) => act = true ↔ caused s ∧ invited s) := by
  refine ⟨decode,fun s _ => ?_⟩
  change decode (word s) = true ↔ caused s ∧ invited s
  rw [faithful]
  exact ⟨fun h => ⟨silent s h,h⟩,fun h => h.2⟩

theorem withheld (likes : S → Prop) (word : S → O)
    {s t} (same : word s = word t) (yes : likes s) (no : ¬ likes t) :
    ¬ Response.Shared (fun _ => True) word
      (fun u (guess : Bool) => guess = true ↔ likes u) :=
  Response.conflict trivial trivial same (fun _ a b => no (b.mp (a.mpr yes)))

end Participation.Attribution
