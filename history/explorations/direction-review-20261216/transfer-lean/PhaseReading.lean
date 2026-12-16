import PhaseEnds

/-!
# Exact minimum and explicit updates

The alternating partition is necessary on the reachable part by
ForcedPhase.recovered. Conversely, a two-coloring is sufficient, even
without a clock. The output distinction here need not be learnable
from selected actions alone.
-/
set_option autoImplicit false
namespace PhaseReading

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment Beforehand Prospective
open ReadingRoute OnlineReading ForcedPhase PhaseEnds

universe u v
variable {S : Type u} {D : System S} {s : Sequence D}
  {a : S} {color : S → Bool} {report : S → Bool}

def Flips (D : System S) (color : S → Bool) := ∀ ⦃x y⦄, D.step x y → color x ≠ color y

def pack (a b : Bool) : Fin 4 :=
  match a,b with
  | false,false => 0
  | false,true => 1
  | true,false => 2
  | true,true => 3

def phase : Bool → Fin 2 := fun b => if b then 1 else 0

def next (v : Fin 4) (b : Bool) : Fin 4 := pack (decide (v.val < 2)) b
def flip (v : Fin 2) (_ : Bool) : Fin 2 := phase (decide (v.val = 0))

theorem packed (a b c d : Bool) :
    pack a b = pack c d → a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem toggles (b d : Bool) (ne : b ≠ d) : d = !b := by
  cases b <;> cases d <;> simp_all

theorem fourSteps (alt : Flips D color) (report : S → Bool) :
    Updates D report (fun x => pack (color x) (report x)) := by
  refine ⟨next,?_⟩
  intro x y step
  dsimp only
  rw [toggles _ _ (alt step)]
  cases color x <;> cases report x <;> cases report y <;> decide

theorem twoSteps (alt : Flips D color) (report : S → Bool) :
    Updates D report (fun x => phase (color x)) := by
  refine ⟨flip,?_⟩
  intro x y step
  dsimp only
  rw [toggles _ _ (alt step)]
  cases color x <;> cases report y <;> decide

def Classes (D : System S) (color : S → Bool) (p : S → Prop) := ∃ b, p = EndAt D color b

theorem sufficient {V : Type v} {q : S → V} (bit : Signal D report)
    (alt : Flips D color) (obs : RecordsStops a s) (offer : CanEnd s)
    (same : ∀ x y, q x = q y ↔ color x = color y ∧ report x = report y) :
    Fits s q (Classes D color) := by
  apply (fitsIff (color := color) s (fun _ _ _ e => alt e) bit (fun x y _ _ => same x y) offer obs).mpr
  constructor
  · rintro _ ⟨b,rfl⟩
    constructor
    · intro x y r h
      exact (still h.1 r).symm ▸ h
    · rintro x ⟨d,m⟩ y e
      obtain ⟨eq,r⟩ := (same _ _).mp e
      exact ⟨fun h => d ((bit x).mp (r.trans ((bit y).mpr h))),eq.symm.trans m⟩
  · exact fun b => ⟨_,⟨b,rfl⟩,fun _ _ => Iff.rfl⟩

theorem fourEnough (bit : Signal D report) (alt : Flips D color)
    (obs : RecordsStops a s) (offer : CanEnd s) : States s report 4 := by
  refine ⟨_,fourSteps alt report,_,sufficient bit alt obs offer ?_⟩
  intro x y
  exact ⟨packed _ _ _ _,fun ⟨c,r⟩ => by rw [c,r]⟩

theorem twoEnough (bit : Signal D report) (alt : Flips D color)
    (obs : RecordsStops a s) (offer : CanEnd s) : WithInput s report 2 := by
  refine ⟨_,twoSteps alt report,_,sufficient bit alt obs offer ?_⟩
  intro x y
  have inj (a b : Bool) : phase a = phase b → a = b := by
    cases a <;> cases b <;> decide
  exact ⟨fun eq => ⟨inj _ _ (congrArg Prod.fst eq),congrArg Prod.snd eq⟩,
    fun ⟨c,r⟩ => Prod.ext (congrArg phase c) r⟩

/-- A two-state memory plus access to the input can be implemented
with four states and no additional output input. -/
theorem combine (h : WithInput s report 2) : States s report 4 := by
  obtain ⟨q,⟨step,law⟩,f,ok⟩ := h
  let tag := fun i : Fin 2 => decide (i.val = 1)
  let untag := fun a : Fin 4 => phase (decide (2 ≤ a.val))
  have back (a : Fin 2) (b : Bool) : untag (pack (tag a) b) = a := by
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> cases b <;> decide
  refine ⟨fun x => pack (tag (q x)) (report x),⟨fun a b => pack (tag (step (untag a) b)) b,?_⟩,
    f,ok.1,?_⟩
  · intro x y e
    dsimp only
    rw [back,law e]
  · intro p m x h y eq
    have same (x : S) : untag (pack (tag (q x)) (report x)) = q x := back ..
    exact ok.2 p m x h y (Prod.ext
      ((same x).symm.trans ((congrArg untag eq).trans (same y))) (packed _ _ _ _ eq).2)

/-- No clock or supplied goals in this criterion. Rootedness is
used to extend the forced coloring to the entire step relation. -/
theorem optimalIff (rooted : ∀ x, D.Reach (s.atTime 0) x) (bit : Signal D report)
    (obs : RecordsStops a s) (offer : CanEnd s) :
    (States s report 4 ↔ ∃ c, Flips D c) ∧
    (WithInput s report 2 ↔ ∃ c, Flips D c) := by
  have necessary : States s report 4 → ∃ c, Flips D c := by
    rintro ⟨q,law,f,h⟩
    obtain ⟨c,v,_⟩ := recovered s bit law obs offer h
    exact ⟨fun x => c (q x),fun x _ e => v (rooted x) e⟩
  exact ⟨⟨necessary,fun ⟨_,alt⟩ => fourEnough bit alt obs offer⟩,
    ⟨fun h => necessary (combine h),fun ⟨_,alt⟩ => twoEnough bit alt obs offer⟩⟩

#print axioms packed
#print axioms toggles
#print axioms fourSteps
#print axioms twoSteps
#print axioms sufficient
#print axioms fourEnough
#print axioms twoEnough
#print axioms combine
#print axioms optimalIff

end PhaseReading
