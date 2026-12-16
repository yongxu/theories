import DirectionPairs

/-! A request is any finite joint use which was feasible in two
attempts in the original stock. No questionnaire listing marks.
Derive the two types of obstruction from the possible deliveries. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
abbrev Uses := {g : State M // within stock g 2}
abbrev Requests := Uses → Prop

def required (v : Requests) (s t : State M) :=
  ∀ g : Uses, v g → serves s t g.val 2

def blocked (v : Requests) (sign : Bool) :=
  ∃ g : Uses, v g ∧ disrupts sign g.val

def admits (v : Requests) (fast : Bool) := ∃ s t, complete s t ∧
  forgets s t (sr 6) (sr 4) (if fast then 2 else 3) ∧ required v s t

theorem slow : complete left right ∧ forgets left right (sr 6) (sr 4) 3 ∧
    ∀ v, required v left right := by
  refine ⟨⟨⟨prepare,stage true,stage false⟩,?_⟩,takesThree,?_⟩
  · exact fun g m _ old => (samePowers g m).mpr old
  exact fun _ g _ => (samePowers _ _).mpr g.property

theorem flexible (v : Requests) : admits v false :=
  ⟨left,right,slow.1,slow.2.1,slow.2.2 v⟩

theorem sideMeaning {s t : State M} {sign : Bool}
    (pos : side s t (direction sign)) (v : Requests) :
    required v s t ↔ ¬blocked v sign := by
  have valid (g : Uses) : serves s t g.val 2 ↔ ¬disrupts sign g.val := by
    rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact servesComm.trans (allUses sign g.property)
    exact allUses sign g.property
  constructor
  · rintro yes ⟨g,asked,no⟩;exact (valid g).mp (yes g asked) no
  intro none g asked
  exact (valid g).mpr (fun h => none ⟨g,asked,h⟩)

theorem quickIff (v : Requests) : admits v true ↔ ∃ sign, ¬blocked v sign := by
  constructor
  · rintro ⟨s,t,c,f,yes⟩
    obtain ⟨sign,e⟩ := onlyTwo c f
    exact ⟨sign,(sideMeaning e v).mp yes⟩
  rintro ⟨sign,no⟩
  exact ⟨_,_,(real sign).1,(real sign).2,
    (sideMeaning (s := larger sign) (t := enlarged) (sign := sign) (.inr ⟨rfl,rfl⟩) v).mpr no⟩

theorem separateUses (v : Requests) :
    ¬admits v true ↔ ∃ g h : Uses, g ≠ h ∧ v g ∧ v h ∧
      disrupts true g.val ∧ disrupts false h.val := by
  rw [quickIff]
  constructor
  · intro bad
    obtain ⟨g,m,x⟩ : blocked v true := Classical.byContradiction (fun no => bad ⟨true,no⟩)
    obtain ⟨h,n,y⟩ : blocked v false := Classical.byContradiction (fun no => bad ⟨false,no⟩)
    exact ⟨g,h,fun e => neverBoth g.val g.property x (e.symm ▸ y),m,n,x,y⟩
  rintro ⟨g,h,_,m,n,x,y⟩ ⟨s,no⟩
  cases s
  · exact no ⟨h,n,y⟩
  exact no ⟨g,m,x⟩

def exampleUse (plus : Bool) : Uses := ⟨wish plus,original plus⟩

theorem dangerous (sign : Bool) : disrupts sign (exampleUse sign).val :=
  Classical.byContradiction fun h => jointIssue sign ((allUses sign (original sign)).mpr h)

theorem cannotKeepAll : ¬∃ s t, builds s t ∧ short s t ∧ retainsUpTo stock s t 2 := by
  rintro ⟨s,t,can,f,keep⟩
  obtain ⟨sign,pos⟩ := onlyTwo ⟨can,keep.le (by decide)⟩ f
  apply (sideMeaning pos (fun _ => True)).mp (fun g _ => keep _ 2 le_rfl g.property)
  exact ⟨exampleUse sign,trivial,dangerous sign⟩

theorem keepEverySingle (sign : Bool) :
    complete (larger sign) enlarged ∧ short (larger sign) enlarged ∧
    ∀ x, within stock {x} 2 → serves (larger sign) enlarged {x} 2 :=
  ⟨(real sign).1,(real sign).2,alone sign⟩

end InTime.Arrivals.Remainder
