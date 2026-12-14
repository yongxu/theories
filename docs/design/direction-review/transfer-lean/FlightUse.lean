import GateReading
import UseTransfer

/-!
# Which fixed interpretations survive all attainable probe flights?

The split is fixed before training and must conserve every physical
count, at every memory. The old gate is live during formation. After
formation both placements are tested on the same frozen memory.
-/
set_option autoImplicit false
namespace FlightUse

open Concern.Reaction Concern.Reaction.OldUse GateReading
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w : Nat} {h : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

def probes (edge : S → S → Prop) (o x y : S) (w : Nat) (p : Pulses) :=
  ∃ q : Round edge x y, supply w o q = p

theorem reach (w : Nat) (one : FirstOnly o life r) (two : SecondOnly o life s) :
    Span (probes edge o x y w) (-(w : Int)) w := by
  refine ⟨⟨_,⟨s,rfl⟩,?_⟩,⟨_,⟨r,rfl⟩,?_⟩,?_⟩
  · simp [supply,two.1.1,two.2,diff]; omega
  · simp [supply,one.1.1,one.2,diff]
  · rintro _ ⟨q,rfl⟩
    exact live_bound _ _ _

def supported (edge : S → S → Prop) (o : S) (w : Nat)
    (f : Split x y) (h : Memory S) (code : Label) :=
  fits (wire f quiet h) (probes edge o x y w) code

theorem balance (f : Split x y) (h : Memory S) :
    diff (f.outside h) + diff (f.via h) = diff (read x y h) := by
  rw [← diff_mix,f.accounts]

theorem meansBound (f : Split x y) (one : FirstOnly o life r) (two : SecondOnly o life s) :
    supported edge o w f h means ↔
      (diff (f.via h)).natAbs + w ≤ (diff (f.outside h)).natAbs :=
  meansIff (z := quiet) (a := f.outside h) (m := f.via h) (k := 0)
    (reach w one two) rfl rfl

theorem polarityBound (f : Split x y) (one : FirstOnly o life r) (two : SecondOnly o life s) :
    supported edge o w f h polarity ↔
      (diff (f.outside h)).natAbs + w ≤ (diff (f.via h)).natAbs :=
  polarityIff (z := quiet) (a := f.outside h) (m := f.via h) (k := 0)
    (reach w one two) rfl rfl

/-- At unit delivery strength the total is determined by the flights.
The amount outside the common gate is a separate, unobserved input. -/
theorem byFlights (f : Split x y) (ne : x ≠ y) (one : FirstOnly o life r)
    (two : SecondOnly o life s) (done : HistoryWith (wiredTraining f o) o life rs [] h) :
    let a := diff (f.outside h)
    (supported edge o 1 f h means ↔ (net o life rs - a).natAbs + 1 ≤ a.natAbs) ∧
    (supported edge o 1 f h polarity ↔ a.natAbs + 1 ≤ (net o life rs - a).natAbs) := by
  intro a
  have formed := (balance f h).trans (from_flights ne ((histories_iff f).mp done))
  have eq : net o life rs - a = diff (f.via h) := by unfold a; omega
  rw [eq]
  exact ⟨meansBound f one two,polarityBound f one two⟩

def session (w : Nat) (r s t : Round edge x y) :=
  List.replicate w r ++ (List.replicate w s ++ [t])

/-- A single reachable memory is shared by every admissible wiring.
All live counts agree even if the delivery is changed between probes. -/
theorem prepared (ne : x ≠ y) (positive : 0 < w)
    (one : FirstOnly o life r) (two : SecondOnly o life s)
    (joint : timely o life t.first ∧ timely o life t.second) :
    ∃ h, diff (read x y h) = (w : Int) + 1 ∧
      (∀ f : Split x y, HistoryWith (wiredAt f w o) o life (session w r s t) [] h) ∧
      ∀ (f g : Split x y) p side, wire f quiet h p .live side = wire g quiet h p .live side := by
  obtain ⟨h,path⟩ := feasible_with (contest w o) o life (session w r s t) []
  refine ⟨h,blocks ne positive one two joint path,fun f => (hidden_series f).mpr path,?_⟩
  exact fun f g p side => (hidden f quiet h p side).trans (hidden g quiet h p side).symm

/-- Positive and negative trained totals are treated symmetrically.
At a threshold the opposite trial ties and supplies no contradiction. -/
def CanExplain (w : Nat) (n b : Int) :=
  ((w : Int) ≤ n ∧ (w : Int) ≤ b) ∨ (n ≤ -(w : Int) ∧ b ≤ -(w : Int))

theorem splitIff (one : FirstOnly o life r) (two : SecondOnly o life s)
    (w : Nat) (f : Split x y) (h : Memory S) :
    let n := diff (read x y h)
    let b := 2 * diff (f.outside h) - n
    (supported edge o w f h means ↔ CanExplain w n b) ∧
    (supported edge o w f h polarity ↔ CanExplain w n (-b)) := by
  have total := balance f h
  rw [meansBound f one two,polarityBound f one two]
  simp only [CanExplain]
  omega


/-- A positive lead of w+1 leaves an interval where neither
interpretation is consistent, even though both endpoint wirings exist. -/
theorem zones (f : Split x y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (lead : diff (read x y h) = (w : Int) + 1) :
    (supported edge o w f h means ↔ (w : Int) < diff (f.outside h)) ∧
    (supported edge o w f h polarity ↔ diff (f.outside h) ≤ 0) := by
  rw [(splitIff one two w f h).1,(splitIff one two w f h).2,lead]
  unfold CanExplain
  omega

/-- One extreme tests the means and the other the polarity.
The test flights are chosen without knowledge of the split. -/
theorem twoProbes (f : Split x y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (lead : diff (read x y h) = (w : Int) + 1) :
    (supported edge o w f h means ↔ Tracks (wire f quiet h (supply w o r)) .invert) ∧
    (supported edge o w f h polarity ↔ Other (wire f quiet h (supply w o s)) .invert) := by
  have eq := (balance f h).trans lead
  have lo : diff (supply w o s) = -(w : Int) := by simp [supply,two.1.1,two.2,diff]; omega
  have hi : diff (supply w o r) = w := by simp [supply,one.1.1,one.2,diff]
  have bias : (diff (quiet .invert)).natAbs = 0 := rfl
  have neg (p : Pulses) : diff (pass .invert p) = -diff p := by simp [diff,pass,swap]; omega
  rw [(zones f one two lead).1,(zones f one two lead).2,wire,wire,
    invert_iff,other_iff,bias,hi,neg,diff_mix,lo]
  omega

#print axioms reach
#print axioms balance
#print axioms meansBound
#print axioms polarityBound
#print axioms byFlights
#print axioms prepared
#print axioms splitIff
#print axioms zones
#print axioms twoProbes

end FlightUse
