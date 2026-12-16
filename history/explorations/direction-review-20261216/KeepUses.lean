import LampRecords

/-!
# What is lost by reducing the available questions?

Suppose a deterministic two-test plan can be chosen anew for each
target. Afterwards only its two received bits can be recoded, with an
arbitrary stochastic kernel. Retaining all full experiments costs
one raw column beyond the four needed for the three optimal values.
-/

namespace KeepUses

open GapProbe ProbeReport LampOrder NoisyTrials TwoQuestions ProbeMenu
open BranchChoices LampRecords Method

def covers (m : Menu) (q : ℝ) :=
  ∀ p, permits ordered p → full p → ∃ r, permits m r ∧ Simulates q r p

def options (s : List Method) :=
  successful.filter (fun t => decide (record (plan t) = s))

def includes (m : Menu) := ∀ s ∈ classes, ∃ t ∈ options s, permits m (plan t)

variable {m : Menu} {q : ℝ} {s : List Method} {p : Plan}

private theorem available (e : allowed m) (k : permits m p) : permits ordered p :=
  ⟨e _ k.1,fun x => e _ (k.2 x)⟩

private theorem member :
    tree p ∈ options s ↔ (permits ordered p ∧ full p) ∧ record p = s := by
  rw [options,List.mem_filter,← LampRecords.list,enumeration,decide_eq_true_eq,readsBack]

private theorem bridge (e : allowed m) (lo : 0 < q) (hi : q < 1/2) :
    covers m q ↔ includes m := by
  constructor
  · intro k s z
    rw [classes,List.mem_eraseDups,List.mem_map] at z
    obtain ⟨t,i,rfl⟩ := z
    obtain ⟨v,f⟩ := (enumeration (plan t)).mp i
    obtain ⟨r,h,g⟩ := k _ v f
    have a := TwoErrors.necessary lo hi f g
    have eq := (LampRecords.compare a f lo hi).mp g
    exact ⟨tree r,member.mpr ⟨⟨available e h,a⟩,eq⟩,by rwa [readsBack]⟩
  · intro k p a b
    have z : record p ∈ classes := by
      rw [classes,List.mem_eraseDups,List.mem_map]
      exact ⟨tree p,(enumeration p).mpr ⟨a,b⟩,by rw [readsBack]⟩
    obtain ⟨t,i,j⟩ := k _ z
    obtain ⟨⟨_,f⟩,v⟩ := (member (p := plan t)).mp i
    exact ⟨plan t,j,(LampRecords.compare f b lo hi).mpr v⟩

private theorem required (a : includes m) : keeps m ∧ (m U ∨ m otherU) := by
  have options1 : options [pass,pass,reverse,reverse] = [(A,V,Z)] := by decide
  have options2 : options [delay,reverse,delay,reverse] = [(B,U,Z),(B,otherU,Z)] := by decide
  obtain ⟨t,i,j⟩ := a [pass,pass,reverse,reverse] (by unfold classes; rw [LampRecords.list]; decide)
  obtain ⟨v,k,w⟩ := a [delay,reverse,delay,reverse] (by unfold classes; rw [LampRecords.list]; decide)
  rw [options1,List.mem_singleton] at i
  subst t
  simp only [options2,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl
  · exact ⟨⟨j.1,w.1,j.2 true,j.2 false⟩,Or.inl (w.2 false)⟩
  · exact ⟨⟨j.1,w.1,j.2 true,j.2 false⟩,Or.inr (w.2 false)⟩

def contains (d a : Four) := decide (a ∈ [A,B,Z,V,d])
def spans (d : Four) := classes.all fun s =>
  (options s).any fun t => contains d t.1 && contains d t.2.1 && contains d t.2.2

private theorem enough (k : keeps m) (more : m U ∨ m otherU) : includes m := by
  have ok : ∃ d, m d ∧ spans d = true := by
    rcases more with y|y
    · exact ⟨U,y,by unfold spans classes; rw [LampRecords.list]; decide⟩
    · exact ⟨otherU,y,by unfold spans classes; rw [LampRecords.list]; decide⟩
  obtain ⟨d,x,z⟩ := ok
  have keep {a : Four} (v : contains d a = true) : m a := by
    simp only [contains,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at v
    obtain ⟨i,j,r,l⟩ := k
    rcases v with rfl|rfl|rfl|rfl|rfl <;> assumption
  intro s y
  obtain ⟨t,v,w⟩ := List.any_eq_true.mp (List.all_eq_true.mp z _ y)
  simp only [Bool.and_eq_true] at w
  refine ⟨t,v,keep w.1.1,fun b => ?_⟩
  cases b
  · exact keep w.1.2
  · exact keep w.2

theorem exact (e : allowed m) (lo : 0 < q) (hi : q < 1/2) :
    covers m q ↔ keeps m ∧ (m U ∨ m otherU) :=
  (bridge e lo hi).trans ⟨required,fun a => enough a.1 a.2⟩

theorem gap (lo : 0 < q) (hi : q < 1/2) :
    preserves minimal q ∧ ¬ covers minimal q := by
  refine ⟨(ProbeMenu.least lo hi).1,fun z => ?_⟩
  have e : allowed minimal := by
    rintro a (rfl|rfl|rfl|rfl) <;> decide
  have g := ((exact e lo hi).mp z).2
  exact (by unfold minimal; decide : ¬ (minimal U ∨ minimal otherU)) g

#print axioms exact
#print axioms gap

end KeepUses
