import WhereBothBitsComeFrom
import AtTheReceiver

/-! Keeping a sign can matter. Two actual attempts feed two unit
inputs into the old four-site process. Only the resulting value
at the last recipient is available for recording. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

open InTime.AtTheReceiver
noncomputable section
abbrev Background := JointDecision.Raw.Four.H → ℤ

def pulseAt (r : Bool) : ℤ := if r then 1 else 0

def arrives (route : Bool) (field : History → Background) (k : History) :=
  reading route (pulseAt k.1) (pulseAt k.2) (field k)

def result (route : Bool) (k : History) : ℤ :=
  (if k.2 then 1 else 0) - (if route ∧ k.1 then 1 else 0)

theorem generated (route : Bool) (field : History → Background) (k : History) :
    arrives route field k = result route k := by
  rw [arrives,received]
  obtain ⟨i,j⟩ := k
  cases i <;> cases j <;> cases route <;> rfl

variable {B : Type*}

def written (route : Bool) (field : History → Background) (read : ℤ → B) :=
  fun k => read (arrives route field k)

theorem enoughForNow (route : Bool) (field : History → Background) (read : ℤ → B) :
    Several.informed stock goal (own stock goal) ∅ (written route field read) ↔
      route = true ∧ read 0 ≠ read 1 ∧ read 0 ≠ read (-1) := by
  rw [parityIff paired]
  simp only [tells,written,generated]
  constructor
  · intro good
    cases route
    · exact ((by decide : parity (false,false) ≠ parity (true,false))
        (good _ _ rfl)).elim
    exact ⟨rfl,fun eq => (by decide : parity (false,false) ≠ parity (false,true))
      (good _ _ eq),fun eq => (by decide : parity (false,false) ≠ parity (true,false))
        (good _ _ eq)⟩
  rintro ⟨rfl,h,k⟩ ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ he <;> first
    | rfl
    | exact (h he).elim
    | exact (h he.symm).elim
    | exact (k he).elim
    | exact (k he.symm).elim

theorem forBoth (route : Bool) (field : History → Background) (read : ℤ → B) :
    follow stock goal (written route field read) ↔
      route = true ∧ read 0 ≠ read 1 ∧ read 0 ≠ read (-1) ∧ read 1 ≠ read (-1) := by
  rw [consecutive paired]
  simp only [tells,written,generated]
  constructor
  · intro good
    cases route
    · exact ((by decide : telling (false,false) ≠ telling (true,false))
        (good _ _ rfl)).elim
    exact ⟨rfl,fun eq => (by decide : telling (false,false) ≠ telling (false,true))
      (good _ _ eq),fun eq => (by decide : telling (false,false) ≠ telling (true,false))
        (good _ _ eq),fun eq => (by decide : telling (false,true) ≠ telling (true,false))
          (good _ _ eq)⟩
  rintro ⟨rfl,h,k,w⟩ ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ he <;> first
    | rfl
    | exact (h he).elim
    | exact (h he.symm).elim
    | exact (k he).elim
    | exact (k he.symm).elim
    | exact (w he).elim
    | exact (w he.symm).elim

theorem stillHidden (route : Bool) (field : History → Background) (read : ℤ → B) :
    ¬Several.informed stock goal (fun _ => stock) ∅ (written route field read) := by
  rw [everyIff paired (empty_subset _)]
  intro inj
  have eq (h k : History) (same : result route h = result route k) : h = k := by
    apply inj
    simp only [written,generated,same]
  cases route
  · exact (by decide : ((false,false) : History) ≠ (true,false)) (eq _ _ rfl)
  exact (by decide : ((false,false) : History) ≠ (true,true)) (eq _ _ rfl)

theorem byMagnitude (field : History → Background) :
    Several.informed stock goal (own stock goal) ∅ (written true field Int.natAbs) ∧
    ¬follow stock goal (written true field Int.natAbs) ∧
    follow stock goal (written true field id) := by
  rw [enoughForNow,forBoth,forBoth]
  decide

end

end JointDecision.Attempts.Futures.Handoff.Four
