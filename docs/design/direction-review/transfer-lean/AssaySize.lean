import FlightUse

/-!
# The observation budget after the same attainable training

One query fixes one flight and one gate and tests both placements.
Only the signs of the two settled responses are observed. The unknown
wiring is fixed and the probes do not update the trained memory.
-/
set_option autoImplicit false
namespace AssaySize

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w : Nat} {h : Memory S} {r s t : Round edge x y}

/-- Fixed in advance on all memories. A positive request diverts up to
that many units from the first stream, a negative one from the second.
All remaining pulses travel through the gate. -/
def divert (x y : S) (k : Int) : Split x y where
  outside h := ⟨min k.toNat (read x y h).l,min (-k).toNat (read x y h).r⟩
  via h := ⟨(read x y h).l - min k.toNat (read x y h).l,
    (read x y h).r - min (-k).toNat (read x y h).r⟩
  accounts h := by cases read x y h; simp [mix]; omega

/-- Every signed allocation between zero and the trained total can
be achieved. This need not exhaust the possible splits. -/
theorem attained {k : Int}
    (inside : (0 ≤ k ∧ k ≤ diff (read x y h)) ∨ (diff (read x y h) ≤ k ∧ k ≤ 0)) :
    diff ((divert x y k).outside h) = k := by
  simp [divert,diff] at *
  omega

def score (g : Gate) (n a d : Int) :=
  match g with
  | .live => n + d
  | .off => a
  | .invert => 2*a - n - d

theorem readout (f : Split x y) (h : Memory S) (p : Pulses) (g : Gate) (side : Bool) :
    let v := score g (diff (read x y h)) (diff (f.outside h)) (diff p)
    diff (wire f quiet h p g side) = if side then v else -v := by
  have eq := balance f h
  have back (q : Pulses) : diff (swap q) = -diff q := by simp [swap,diff]; omega
  have b : diff (quiet g) = 0 := rfl
  have z : diff zero = 0 := rfl
  intro v
  unfold v
  simp only [wire,assay,diff_mix,b,route]
  cases g <;> cases side <;> simp only [pass,back,diff_mix,z,score,Bool.false_eq_true,if_true,if_false] <;>
    omega

def Same (a b : Bool → Pulses) :=
  ∀ s, (Left (a s) ↔ Left (b s)) ∧ (Right (a s) ↔ Right (b s))

def Signs (a b : Int) := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

theorem sameIff (f j : Split x y) (h : Memory S) (p : Pulses) (g : Gate) :
    Same (wire f quiet h p g) (wire j quiet h p g) ↔
      Signs (score g (diff (read x y h)) (diff (f.outside h)) (diff p))
        (score g (diff (read x y h)) (diff (j.outside h)) (diff p)) := by
  unfold Same Signs
  simp only [left_iff,right_iff,readout]
  constructor
  · exact fun h => h true
  · intro e b
    cases b <;> simp <;> omega

def AgreesOn (edge : S → S → Prop) (o : S) (w : Nat)
    (h : Memory S) (f j : Split x y) :=
  (supported edge o w f h means ↔ supported edge o w j h means) ∧
  (supported edge o w f h polarity ↔ supported edge o w j h polarity)

def Decides (o : S) (w : Nat) (h : Memory S) (q : Round edge x y) (g : Gate) :=
  ∀ f j : Split x y, Same (wire f quiet h (supply w o q) g)
    (wire j quiet h (supply w o q) g) → AgreesOn edge o w h f j


theorem verdict (one : FirstOnly o life r) (two : SecondOnly o life s)
    (w : Nat) (h : Memory S) (f j : Split x y) :
    let n := diff (read x y h)
    let a := 2 * diff (f.outside h) - n
    let b := 2 * diff (j.outside h) - n
    AgreesOn edge o w h f j ↔
      ((CanExplain w n a ↔ CanExplain w n b) ∧
        (CanExplain w n (-a) ↔ CanExplain w n (-b))) := by
  unfold AgreesOn
  rw [(splitIff one two w f h).1,(splitIff one two w f h).2,
    (splitIff one two w j h).1,(splitIff one two w j h).2]

theorem noQuery (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) (h : Memory S) :
    (∀ f j : Split x y, AgreesOn edge o w h f j) ↔ (diff (read x y h)).natAbs < w := by
  constructor
  · intro all
    have p := (verdict one two w ..).mp (all (bypassAll x y) (predictAll x y))
    have q : diff (zero) = 0 := rfl
    simp only [bypassAll,predictAll,q,CanExplain] at p
    omega
  · intro size f j
    apply (verdict one two w ..).mpr
    simp only [CanExplain]
    omega

theorem twoEnough (one : FirstOnly o life r) (two : SecondOnly o life s)
    (f j : Split x y)
    (high : Same (wire f quiet h (supply w o r) .invert)
      (wire j quiet h (supply w o r) .invert))
    (low : Same (wire f quiet h (supply w o s) .invert)
      (wire j quiet h (supply w o s) .invert)) :
    AgreesOn edge o w h f j := by
  have lo : diff (supply w o s) = -(w : Int) := by simp [supply,two.1.1,two.2,diff]; omega
  have hi : diff (supply w o r) = w := by simp [supply,one.1.1,one.2,diff]
  simp only [sameIff,Signs,score,lo,hi] at high low
  apply (verdict one two w ..).mpr
  simp only [CanExplain]
  omega

theorem magnitude (one : FirstOnly o life r) (two : SecondOnly o life s)
    (w : Nat) (f j : Split x y) (h : Memory S) (p : Pulses)
    (e : diff (wire f quiet h p .invert true) = diff (wire j quiet h p .invert true)) :
    diff (f.outside h) = diff (j.outside h) ∧ AgreesOn edge o w h f j := by
  simp only [readout,score,if_true] at e
  have eq : diff (f.outside h) = diff (j.outside h) := by omega
  refine ⟨eq,(verdict one two w ..).mpr ?_⟩
  simp only [eq,iff_self, and_self]

/-- Either a small delivery or the parity of the trained margin
can make only one interior sign value possible. -/
def Narrow (w : Nat) (n : Int) := w = 1 ∨ (w = 2 ∧ n % 2 = 0)

theorem neutral (one : FirstOnly o life r) (two : SecondOnly o life s)
    (joint : timely o life t.first ∧ timely o life t.second)
    (narrow : Narrow w (diff (read x y h))) : Decides o w h t .invert := by
  have z : diff (supply w o t) = 0 := by simp [supply,joint.1.1,joint.2.1,diff]
  intro f j e
  simp only [sameIff,Signs,score,z] at e
  apply (verdict one two w ..).mpr
  simp only [CanExplain]
  unfold Narrow at narrow
  omega

/-- If the interval between the two thresholds contains two distinct
achievable scores, a single ternary answer confounds an interior and
an exterior arrangement. This holds even when silence is observed. -/
theorem obstruction (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) (large : w ≤ (diff (read x y h)).natAbs)
    (wide : ¬ Narrow w (diff (read x y h))) (q : Round edge x y) (g : Gate) :
    ¬ Decides o w h q g := by
  let n := diff (read x y h)
  let d := diff (supply w o q)
  change w ≤ n.natAbs at large
  change ¬ Narrow w n at wide
  unfold Narrow at wide
  have forbid (a b : Int) (endpt : a = 0 ∨ a = n) (middle : -(w : Int) < 2*b-n ∧ 2*b-n < w)
      (eq : Signs (score g n a d) (score g n b d)) : ¬ Decides o w h q g := by
    intro dec
    have f : diff ((divert x y a).outside h) = a := attained (by change (0 ≤ a ∧ a ≤ n) ∨ (n ≤ a ∧ a ≤ 0); omega)
    have j : diff ((divert x y b).outside h) = b := attained (by change (0 ≤ b ∧ b ≤ n) ∨ (n ≤ b ∧ b ≤ 0); omega)
    have same := (sameIff (divert x y a) (divert x y b) h (supply w o q) g).mpr
      (by rw [f,j]; exact eq)
    have v := (verdict one two w ..).mp (dec _ _ same)
    simp only [CanExplain,f,j] at v
    unfold n at *
    omega
  obtain ⟨l,r,li,ri⟩ : ∃ l r : Int,
      (-(w : Int) < 2*l-n ∧ 2*l-n < 0) ∧ (0 < 2*r-n ∧ 2*r-n < w) := by
    refine ⟨(n-1)/2,(n+2)/2,?_⟩
    omega
  cases g with
  | live => exact forbid 0 l (.inl rfl) (by omega) (by simp [Signs,score])
  | off => exact forbid n l (.inr rfl) (by omega) (by simp only [Signs,score]; omega)
  | invert =>
    by_cases neg : 2*l-n < d
    · by_cases pos : 0 ≤ n
      · exact forbid 0 l (.inl rfl) (by omega) (by simp only [Signs,score]; omega)
      · exact forbid n l (.inr rfl) (by omega) (by simp only [Signs,score]; omega)
    · by_cases pos : 0 ≤ n
      · exact forbid n r (.inr rfl) (by omega) (by simp only [Signs,score]; omega)
      · exact forbid 0 r (.inl rfl) (by omega) (by simp only [Signs,score]; omega)

#print axioms attained
#print axioms readout
#print axioms sameIff
#print axioms verdict
#print axioms noQuery
#print axioms twoEnough
#print axioms magnitude
#print axioms neutral
#print axioms obstruction

end AssaySize
