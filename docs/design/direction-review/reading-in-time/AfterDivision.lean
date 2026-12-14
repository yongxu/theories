import ShareReading
import WhatWasKept

/-! Let a site whose response has vanished divide. Both transmission
laws leave the same value at the recipient; they change the possible
local readings of the sender in different ways. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division JointDecision.Field

variable {I K : Type} [Fintype K] [DecidableEq I] {X : Type*}
  {s : Stock I K} {i : I} {t : Stock (Option I) (Option K)}

def changeBoth (paid : Bool) (s : Stock I K) (v : Values I) (i j : I) :=
  if paid then Division.pass s v i j else Division.send s v i j

theorem readings {v : Values I} {i j : I} (ne : i ≠ j)
    {c : ℤ} (contact : gain (s i) (s j) = c^2)
    {a : ℤ} (sum : v i + v j = a) (paid : Bool) :
    changeBoth paid s v i j i = source paid c (v i) ∧
    changeBoth paid s v i j j = result c a (v i) := by
  subst a
  cases paid <;> constructor <;>
    simp [changeBoth, pass, effect, ne, ne.symm, contact, source, result, modulus] <;> ring

/-- Neither site has access to the pre-contact allocation, direction,
or the other site's value. Both actual directions must work. -/
def afterSplit (ok : X → Prop) (paid : Bool) (t : Stock (Option I) (Option K))
    (v : Values I) (i : I) (f g : ℤ → Option X) :=
  ∀ u, inherits v i u →
    let left := changeBoth paid t u none (some i)
    let right := changeBoth paid t u (some i) none
    alone ok (f (left none)) (g (left (some i))) ∧
    alone ok (g (right (some i))) (f (right none))

theorem reduceSplit (zero : s i = 0) (e : Event s i t) (paid : Bool)
    (v : Values I) (ok : X → Prop) (f g : ℤ → Option X) :
    afterSplit ok paid t v i f g ↔
      handles ok (source paid (t none none)) (result (t none none) (v i)) f g := by
  have gainEq := (fromZero zero e).1
  have reverse := (swap (t (some i)) (t none)).trans gainEq
  have law (u : Values (Option I)) (h : inherits v i u) :
      let l := changeBoth paid t u none (some i)
      let r := changeBoth paid t u (some i) none
      (l none = source paid (t none none) (u none) ∧
       l (some i) = result (t none none) (v i) (u none)) ∧
      (r (some i) = source paid (t none none) (u (some i)) ∧
       r none = result (t none none) (v i) (u (some i))) :=
    ⟨readings (by simp) gainEq h.1 paid,
      readings (by simp) reverse ((add_comm ..).trans h.1) paid⟩
  constructor
  · intro both a
    have left := (both _ (anyShare v i a)).1
    have right := (both _ (anyShare v i (v i - a))).2
    obtain ⟨l, r⟩ := (law _ (anyShare v i a)).1
    rw [l, r] at left
    obtain ⟨l', r'⟩ := (law _ (anyShare v i (v i - a))).2
    rw [l', r'] at right
    exact ⟨left, by simpa [portion] using right⟩
  · intro rules u h
    obtain ⟨⟨a, b⟩, c, d⟩ := law u h
    dsimp only
    rw [a, b, c, d]
    exact ⟨(rules _).1, (rules _).2⟩

omit [DecidableEq I] in
/-- The declaration above is used only for real contacts. -/
theorem canMeet (zero : s i = 0) (e : Event s i t) :
    Meets t none (some i) ↔ t none none ≠ 0 := by
  simp [Meets, (fromZero zero e).1]

/-- An explicit stock is always realizable with either sign of c. -/
def splitAt (s : Stock I K) (i : I) (c : ℤ) := divide s i (fun _ => false) c

omit [Fintype K] in
theorem lawful (s : Stock I K) (i : I) (c : ℤ) :
    Event s i (splitAt s i c) := (division s i (fun _ => false) c).event

end InTime.WhoActs
