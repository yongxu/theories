import TransferTest

set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life : Nat} {h h' : Memory S} {rs : List (Round edge x y)}

/-- Two hypotheses may distribute the material differently, but neither
    may create extra units. The split is specified on all histories. -/
structure Split (x y : S) where
  outside : Memory S → Pulses
  via : Memory S → Pulses
  accounts : ∀ t, mix (outside t) (via t) = read x y t

def bypassAll (x y : S) : Split x y :=
  ⟨read x y, fun _ => zero, fun _ => rfl⟩

def predictAll (x y : S) : Split x y :=
  ⟨fun _ => zero, read x y, fun _ => by simp [mix,zero]⟩

def wire (f : Split x y) (z : Gate → Pulses) (h : Memory S) (p : Pulses) :=
  assay z (f.outside h) (f.via h) p

theorem hidden (f : Split x y) (z : Gate → Pulses) (h : Memory S) (p : Pulses)
    (s : Bool) :
    wire f z h p .live s = assay z (read x y h) zero p .live s := by
  rw [← f.accounts h]
  have eq : ∀ a b : Pulses, mix a (mix b p) = mix (mix a b) (mix zero p) := by
    intros
    simp [mix,zero,Nat.add_assoc]
  unfold wire assay
  simp only [pass,eq (f.outside h) (f.via h)]

def wiredTraining (f : Split x y) (o : S) (r : Round edge x y) (h : Memory S) :=
  wire f quiet h (delivered o r) .live

/-- All attainable training histories agree for each sequence
    of trials. The rule that supplies the trials is external. -/
theorem histories_iff (f : Split x y) :
    HistoryWith (wiredTraining f o) o life rs h h' ↔ History o life rs h h' := by
  have same : wiredTraining (edge := edge) f o = training (x := x) (y := y) o :=
    funext fun _ => funext fun _ => funext fun _ => hidden ..
  rw [same]

/-- Measured at the output, after eliminating a possibly polarity-specific
    side bias. No change of the actual opportunities is needed. -/
theorem external_test (f : Split x y) (ne : x ≠ y)
    (done : HistoryWith (wiredTraining f o) o life rs [] h)
    (z : Gate → Pulses) (p : Pulses) :
    let run := wire f z h p
    effect run .live + effect run .invert = 4 * diff (f.outside h) ∧
    effect run .live - effect run .invert =
      4 * (net o life rs - diff (f.outside h) + diff p) := by
  have formed := from_flights ne ((histories_iff f).1 done)
  rw [← f.accounts h,diff_mix] at formed
  intro run
  refine ⟨(recover ..).1,?_⟩
  unfold run wire
  rw [(recover ..).2]
  omega

/-- A single comparison, chosen before any split, history or intervention.
    Its inputs are the physical pre-collision supplies, not choice labels. -/
theorem uniform_rival (S : Type u) [DecidableEq S] :
    ∃ r : Nat → Nat → Prop, OrderLaw r ∧
      ∀ (x y : S) (f : Split x y) (z : Gate → Pulses) (h : Memory S)
        (p : Pulses) (g : Gate) (s : Bool),
        let q := wire f z h p g s
        (Left q → Agrees (amount q) r (strict true) (strict true).offered) ∧
        (Right q → Agrees (amount q) r (strict false) (strict false).offered) :=
  ⟨(· ≥ ·),⟨Nat.le_refl,fun i j => Nat.le_trans j i⟩,fun _ _ _ _ _ _ _ _ => fixed_amount _⟩

end Concern.Reaction.OldUse
