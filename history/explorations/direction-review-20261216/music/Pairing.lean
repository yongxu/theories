import AfterSound

/-! A score can admit a one-part explanation. A different, constructed
set of four pairs distinguishes it. The frequency pairs alone are data,
not behavioural measurements. -/
namespace Music
open Real

def gap (p : ℕ × ℕ) : ℕ := (p.1 - p.2) + (p.2 - p.1)

/-- Frequency data only, transcribed from the first eleven single-note
positions of each of 1A and 1B, Mangifesta (2021), p. 13. -/
def partA : List (ℕ × ℕ) :=
  [(336,342), (664,670), (413,419), (664,670), (413,419), (444,450),
   (280,286), (300,306), (336,342), (300,306), (599,605)]

def partB : List (ℕ × ℕ) :=
  [(336,338), (664,668), (413,419), (664,674), (413,425), (444,446),
   (280,284), (300,306), (336,346), (300,312), (599,602)]

def excerpt := partA ++ partB

theorem scoreData :
    partA.map Prod.fst = partB.map Prod.fst ∧
    partA.map gap = List.replicate 11 6 ∧
    partB.map gap = [2,4,6,10,12,2,4,6,10,12,3] ∧
    excerpt.length = 22 ∧ excerpt.eraseDups.length = 16 := by decide

/-- A lookup built from the same material. No claim of extrapolation. -/
def lookup (e : ℕ) : ℕ :=
  match excerpt.find? (fun p => p.2 == e) with
  | some p => gap p
  | none => 0

theorem onePartFits : ∀ p ∈ excerpt, lookup p.2 = gap p := by decide

theorem otherPartFails : ¬ ∃ f : ℕ → ℕ, ∀ p ∈ excerpt, f p.1 = gap p := by
  rintro ⟨f,h⟩
  have a : f 336 = 6 := h (336,342) (by decide)
  have b : f 336 = 2 := h (336,338) (by decide)
  omega

/-- The second row is counterfactual. The two electronic tones are
reused from the first row, without providing a label to the receiver. -/
def key (i : Bool) : ℕ := if i then 344 else 336
def electronic (j : Bool) : ℕ := if j then 342 else 338
noncomputable def force (a b : ℝ) (i j : Bool) : ℝ → ℝ := fun t =>
  (wave (key i) a t + wave (electronic j) b t)^2

theorem fourGaps (i j : Bool) :
    gap (key i, electronic j) = if i = j then 2 else 6 := by
  cases i <;> cases j <;> decide

private theorem driven {n : ℕ} (hn : 6 < n) (d : ℕ) (a b : ℝ) :
    ∃ r k, Finish 6 (fun t => (wave n a t + wave (n+d) b t)^2) r k ∧
      energy2 6 r k = if d = 6 then π^2 else 0 := by
  have h := phasePair (by decide) hn d a b
  exact ⟨_, _, h, pairEnergy (by decide) hn d a b h⟩

theorem fourEnergies (a b : ℝ) (i j : Bool) :
    ∃ r k, Finish 6 (force a b i j) r k ∧ energy2 6 r k = if i = j then 0 else π^2 := by
  unfold force
  cases i <;> cases j
  · simpa using driven (n := 336) (by decide) 2 a b
  · simpa using driven (n := 336) (by decide) 6 a b
  · simpa [key, electronic, add_comm] using driven (n := 338) (by decide) 6 b a
  · simpa [key, electronic, add_comm] using driven (n := 342) (by decide) 2 b a

def Positive (a b : ℝ) (i j : Bool) :=
  ∃ r k, Finish 6 (force a b i j) r k ∧ 0 < energy2 6 r k

theorem positiveIff (a b : ℝ) (i j : Bool) : Positive a b i j ↔ i ≠ j := by
  obtain ⟨r,k,p,e⟩ := fourEnergies a b i j
  constructor
  · rintro ⟨u,z,h,pos⟩ rfl
    obtain ⟨rfl,rfl⟩ := h.unique p
    rw [e,if_pos rfl] at pos
    exact lt_irrefl _ pos
  · intro h
    exact ⟨_, _, p, by rw [e,if_neg h]; exact pow_pos pi_pos _⟩

/-- Even arbitrary real scores for the two isolated parts cannot pass
one common additive threshold on all four trials. -/
theorem noAdditiveThreshold (a b : ℝ) :
    ¬ ∃ (f g : ℕ → ℝ) (c : ℝ), ∀ i j,
      Positive a b i j ↔ c < f (key i) + g (electronic j) := by
  rintro ⟨f,g,c,h⟩
  have off₁ := (h false true).mp ((positiveIff a b _ _).mpr (by decide))
  have off₂ := (h true false).mp ((positiveIff a b _ _).mpr (by decide))
  have diag₁ := le_of_not_gt (mt (h false false).mpr
    (fun p => (positiveIff a b _ _).mp p rfl))
  have diag₂ := le_of_not_gt (mt (h true true).mpr
    (fun p => (positiveIff a b _ _).mp p rfl))
  linarith

end Music
