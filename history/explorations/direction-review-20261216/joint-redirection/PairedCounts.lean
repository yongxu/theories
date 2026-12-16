import JointCurrents

/-!
Changing representations. Counts are alternatives to storing a signed
net at every node. Corresponding input counts need not be normalized.
The reusable diagrams test feasibility, not physical fan-out in situ.
-/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Intrinsic.Formation Concern.Reaction

def counts (z : ℤ) : Pulses := ⟨z.toNat,(-z).toNat⟩

theorem netCount (z : ℤ) : diff (counts z) = z := by simp [counts,diff]; omega

theorem clears (z : ℤ) : (counts z).l = 0 ∨ (counts z).r = 0 := by
  simp [counts];omega

def balance (f : Bool → Pulses) := Concern.Reaction.mix (f true) (Concern.Reaction.swap (f false))
def nets (f : Bool → Pulses) : Bool → ℤ := fun i => diff (f i)
def realizeAll (f : Bool → ℤ) : Bool → Pulses := fun i => counts (f i)

def react : Law Port Pulses := fun r f z => Settles (balance f) z ∧ survives r (balance f)

theorem diffBalance (f : Bool → Pulses) : diff (balance f) = net (nets f) := oppose _ _

theorem project {r : Result} {f : Bool → Pulses} {z : Pulses} (e : react r f z) :
    rule r (nets f) (diff z) := by
  obtain ⟨ok,side⟩ := e
  have h := (invariant ok).1
  exact ⟨h.symm.trans (diffBalance f),by rw [← h];exact (outcome ..).mp side⟩

theorem realizeStep (r : Result) (f : Bool → Pulses) (z : ℤ) :
    react r f (counts z) ↔ rule r (nets f) z := by
  constructor
  · intro h;simpa only [netCount] using project h
  · rintro ⟨rfl,side⟩
    exact ⟨(terminal_iff ..).mpr
      ⟨by rw [netCount,diffBalance],clears _⟩,(outcome ..).mpr (by rwa [diffBalance])⟩

variable {M : Type} {D : Diagram (NamedPorts Port Bool) M}

theorem projectPins (a : Sum Bool Result) (w : Bool → Pulses)
    (f : NamedPorts Port Bool a → Pulses) (z : Pulses) (atNode : pins react w a f z) :
    pins rule (nets w) a (fun i => diff (f i)) (diff z) := by
  cases a with
  | inl i => exact congrArg diff (show z = w i from atNode)
  | inr r => exact project atNode

theorem liftPins (a : Sum Bool Result) (w : Bool → ℤ)
    (f : NamedPorts Port Bool a → ℤ) (z : ℤ) (atNode : pins rule w a f z) :
    pins react (realizeAll w) a (fun i => counts (f i)) (counts z) := by
  cases a with
  | inl i => exact congrArg counts (show z = w i from atNode)
  | inr r =>
    apply (realizeStep r _ z).mpr
    have eq : nets (fun i => counts (f i)) = f := funext fun _ => netCount _
    exact (congrArg (fun g => rule r g z) eq).mpr atNode

def packets (X : (Bool → ℤ) → Prop) (w : Bool → Pulses) := X (nets w)

theorem recovered (f : Bool → ℤ) : nets (realizeAll f) = f := funext fun _ => netCount _

/-- The two routes work on the same diagram, including shared inputs,
reused outputs and arbitrary numbers of tests. -/
theorem sameDiagram (X : (Bool → ℤ) → Prop) (D : Diagram (NamedPorts Port Bool) M) :
    MayFeed react (packets X) D ↔ MayFeed rule X D := by
  constructor
  · rintro ⟨w,h,v,ok⟩
    exact ⟨nets w,h,fun n => diff (v n),fun n => projectPins (D.op n) w _ _ (ok n)⟩
  · rintro ⟨w,h,v,ok⟩
    refine ⟨realizeAll w,?_,fun n => counts (v n),fun n => liftPins (D.op n) w _ _ (ok n)⟩
    rwa [packets,recovered]

theorem margins (X : (Bool → ℤ) → Prop) :
    recombine (packets X) = packets (recombine X) := by
  funext w;apply propext
  constructor
  · intro all i
    obtain ⟨v,good,eq⟩ := all i
    exact ⟨nets v,good,congrArg diff eq⟩
  · intro all i
    obtain ⟨v,good,eq⟩ := all i
    let p := fun j => if j = i then w j else counts (v j)
    have e : nets p = v := by
      funext j
      by_cases ne : j = i
      · subst j;simp [nets,p];exact eq.symm
      · simp [nets,p,ne,netCount]
    exact ⟨p,by rwa [packets,e],by simp [p]⟩

end JointDecision.Field.Currents
