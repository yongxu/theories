import Retention

/-! What distinctions are necessary if the new listener takes part in
all corrections, including those that precede the visit? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Route

def Succeeds {S : Type} (step : S → Bool → S) (out : S → Bool) (x : S) :=
  ∀ h j d, size h % 2 = 0 → j ≤ size h → size h ≤ j+1 →
    out ((whole h j d).foldl (PulsesOnly.listen step) x) = wire d

theorem four_enough : Succeeds next Prod.snd (false,false) := by
  intro h j d even le low
  have e := output h j le low d
  rw [even] at e
  have f := congrArg Prod.snd (follows (whole h j d) ([],[]))
  exact f.symm.trans e

variable {S : Type} {step : S → Bool → S} {out : S → Bool} {x : S}

/-- Two pulses from old work give the prefix b,!b. With complete
service the visitor adds one live pulse. Moving one correction to
the end can give the alternating word b,!b,b,!b. -/
theorem words (ok : Succeeds step out x) (b : Bool) :
    let a := step x b
    let c := step a (!b)
    out a = b ∧ out (step c b) = b ∧
      out (step c (!b)) = !b ∧ out (step (step c b) (!b)) = b := by
  cases b
  · exact ⟨ok [] 0 [] (by decide) (by decide) (by decide),
      ok [single false,single false] 2 [] (by decide) (by decide) (by decide),
      ok [single false,single false] 2 [quiet] (by decide) (by decide) (by decide),
      ok [single false,single false] 1 [] (by decide) (by decide) (by decide)⟩
  · exact ⟨ok [] 0 [quiet] (by decide) (by decide) (by decide),
      ok [single true,single true] 2 [quiet] (by decide) (by decide) (by decide),
      ok [single true,single true] 2 [] (by decide) (by decide) (by decide),
      ok [single true,single true] 1 [quiet] (by decide) (by decide) (by decide)⟩

/-- For each output, two reached states displaying it have to differ
on the very next opposite pulse. Hence four states, even if histories
and any hidden features are represented quite differently. -/
theorem four_needed (ok : Succeeds step out x) (b : Bool) :
    ∃ u v : List Bool,
      out (u.foldl step x) = b ∧ out (v.foldl step x) = b ∧
      out (step (u.foldl step x) (!b)) = !b ∧ out (step (v.foldl step x) (!b)) = b := by
  obtain ⟨short,long,flip,stay⟩ := words ok b
  by_cases e : out (step (step x b) (!b)) = b
  · exact ⟨[b,!b],[b,!b,b],e,long,flip,stay⟩
  · have f : out (step (step x b) (!b)) = !b := by
      cases b <;> simp_all
    exact ⟨[b],[b,!b,b],short,long,f,stay⟩

end Organizing.Ports.Drafts.Feedback.Route
