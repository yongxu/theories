/-!
# Completing finitely satisfiable tests

Elementary classical proof for arbitrary types, using no compactness or
maximality axiom. Start at the supplied family, extend by one test while
possible, and close under nonempty unions of stages. The first half
proves the stages of any such inflationary iteration are comparable.
-/
set_option autoImplicit false
namespace FiniteCharacter

universe u v
variable {X : Type u} {a b c : X → Prop}

def Sub (a b : X → Prop) := ∀ z, a z → b z
def join (U : (X → Prop) → Prop) (z : X) := ∃ a, U a ∧ a z

theorem identity (a : X → Prop) : Sub a a := fun _ h => h
theorem pass (ab : Sub a b) (bc : Sub b c) : Sub a c := fun z h => bc z (ab z h)

section Iteration
variable (start : X → Prop) (step : (X → Prop) → X → Prop)

inductive Stage : (X → Prop) → Prop where
  | base : Stage start
  | next {a : X → Prop} : Stage a → Stage (step a)
  | sup (U : (X → Prop) → Prop) : (∃ a, U a) → (∀ a, U a → Stage a) → Stage (join U)

def Initial (a : X → Prop) :=
  ∀ b, Stage start step b → Sub b a → ¬ Sub a b → Sub (step b) a

variable {start step}

theorem first (inc : ∀ a, Sub a (step a)) (h : Stage start step a) : Sub start a := by
  induction h with
  | base => exact identity _
  | next _ ih => exact pass ih (inc _)
  | sup U ne _ ih =>
    obtain ⟨b,hb⟩ := ne
    exact fun z h => ⟨b,hb,ih b hb z h⟩

theorem cut (inc : ∀ a, Sub a (step a)) (ha : Stage start step a)
    (before : Initial start step a) (hb : Stage start step b) :
    Sub b a ∨ Sub (step a) b := by
  induction hb with
  | base => exact .inl (first inc ha)
  | @next b st ih =>
    rcases ih with ba | ab
    · by_cases ab : Sub a b
      · have eq : a = b := funext fun z => propext ⟨ab z,ba z⟩
        right
        rw [eq]
        exact identity _
      · exact .inl (before b st ba ab)
    · exact .inr (pass ab (inc b))
  | sup U _ _ ih =>
    by_cases h : ∃ b, U b ∧ Sub (step a) b
    · obtain ⟨b,hb,ab⟩ := h
      exact .inr fun z p => ⟨b,hb,ab z p⟩
    · left
      rintro z ⟨b,hb,p⟩
      exact ((ih b hb).resolve_right fun ab => h ⟨b,hb,ab⟩) z p

theorem initial (inc : ∀ a, Sub a (step a)) (ha : Stage start step a) :
    Initial start step a := by
  induction ha with
  | base => exact fun b hb _ no => (no (first inc hb)).elim
  | @next a st ih =>
    intro b hb _ no
    have ba := (cut inc st ih hb).resolve_right no
    by_cases ab : Sub a b
    · have eq : a = b := funext fun z => propext ⟨ab z,ba z⟩
      rw [eq]
      exact identity _
    · exact pass (ih b hb ba ab) (inc a)
  | sup U _ st ih =>
    intro b hb _ no
    have h : ∃ a, U a ∧ ¬ Sub a b := by
      apply Classical.byContradiction
      intro all
      apply no
      rintro z ⟨a,ua,p⟩
      exact Classical.byContradiction fun nz => all ⟨a,ua,fun ab => nz (ab z p)⟩
    obtain ⟨a,ua,nab⟩ := h
    have ba := (cut inc (st a ua) (ih a ua) hb).resolve_right (fun t => nab (pass (inc a) t))
    exact fun z p => ⟨a,ua,ih a ua b hb ba nab z p⟩

theorem chain (inc : ∀ a, Sub a (step a)) (ha : Stage start step a)
    (hb : Stage start step b) : Sub b a ∨ Sub a b :=
  (cut inc ha (initial inc ha) hb).imp_right (pass (inc a))

end Iteration

def Admits (test : List X → Prop) (a : X → Prop) :=
  ∀ xs : List X, (∀ x ∈ xs, a x) → test xs

private theorem together {U : (X → Prop) → Prop} (ne : ∃ a, U a)
    (linear : ∀ a, U a → ∀ b, U b → Sub a b ∨ Sub b a)
    (xs : List X) (h : ∀ x ∈ xs, join U x) :
    ∃ a, U a ∧ ∀ x ∈ xs, a x := by
  induction xs with
  | nil =>
    obtain ⟨a,ha⟩ := ne
    exact ⟨a,ha,fun _ m => nomatch m⟩
  | cons x xs ih =>
    obtain ⟨a,ha,ax⟩ := h x (.head _)
    obtain ⟨b,hb,rest⟩ := ih fun y m => h y (.tail _ m)
    rcases linear a ha b hb with ab | ba
    · refine ⟨b,hb,?_⟩
      intro y m
      cases m with
      | head => exact ab x ax
      | tail _ k => exact rest _ k
    · refine ⟨a,ha,?_⟩
      intro y m
      cases m with
      | head => exact ax
      | tail _ k => exact ba _ (rest _ k)

theorem maximal {test : List X → Prop} (given : Admits test a) :
    ∃ b, Sub a b ∧ Admits test b ∧ ∀ c, Sub b c → Admits test c → Sub c b := by
  classical
  let more := fun b c => Sub b c ∧ Admits test c ∧ ¬ Sub c b
  let f := fun b => if h : ∃ c, more b c then Classical.choose h else b
  have inc : ∀ b, Sub b (f b) := by
    intro b
    unfold f
    split
    · next h => exact (Classical.choose_spec h).1
    · exact identity _
  let top := join (Stage a f)
  have stage : Stage a f top := .sup _ ⟨a,.base⟩ (fun _ s => s)
  have valid : ∀ b, Stage a f b → Admits test b := by
    intro b s
    induction s with
    | base => exact given
    | next _ ih =>
      unfold f
      split
      · next h => exact (Classical.choose_spec h).2.1
      · exact ih
    | sup U ne st ih =>
      intro xs h
      obtain ⟨b,hb,all⟩ := together ne (fun _ ha _ hb =>
        chain inc (st _ hb) (st _ ha)) xs h
      exact ih _ hb xs all
  refine ⟨top,first inc stage,valid top stage,?_⟩
  intro c bc good
  apply Classical.byContradiction
  intro no
  have h : ∃ c, more top c := ⟨c,bc,good,no⟩
  have bound : Sub (f top) top := fun z p => ⟨_,Stage.next stage,p⟩
  unfold f at bound
  rw [dif_pos h] at bound
  exact (Classical.choose_spec h).2.2 bound

variable {G : Type u} {A B : (G → Prop) → Prop} {p : G → Prop}

def Realizable (ps : List (G → Prop)) := ∃ g, ∀ q ∈ ps, q g
def Add (p : G → Prop) (A : (G → Prop) → Prop) (q : G → Prop) := q = p ∨ A q

theorem plus :
    Admits Realizable (Add p A) ↔
      ∀ ps : List (G → Prop), (∀ q ∈ ps, A q) → ∃ g, p g ∧ ∀ q ∈ ps, q g := by
  constructor
  · intro good ps all
    have membership : ∀ q ∈ p :: ps, Add p A q := by
      intro q m
      cases m with
      | head => exact .inl rfl
      | tail _ k => exact .inr (all _ k)
    obtain ⟨g,h⟩ := good _ membership
    exact ⟨g,h _ (.head _),fun _ m => h _ (.tail _ m)⟩
  · classical
    intro good ps all
    obtain ⟨g,h,yes⟩ := good (ps.filter fun q => decide (q ≠ p)) (by
      intro q m
      obtain ⟨mem,ne⟩ := List.mem_filter.mp m
      exact (all _ mem).resolve_left (of_decide_eq_true ne))
    refine ⟨g,?_⟩
    intro q m
    by_cases e : q = p
    · exact e.symm ▸ h
    · exact yes _ (List.mem_filter.mpr ⟨m,decide_eq_true e⟩)

/-- A completed family decides each possible question about one
candidate, retaining a joint witness for every finite list of answers. -/
theorem complete (given : Admits Realizable A) :
    ∃ B, Sub A B ∧ Admits Realizable B ∧ ∀ p, B p ∨ B (fun g => ¬ p g) := by
  obtain ⟨B,sub,good,last⟩ := maximal given
  refine ⟨B,sub,good,?_⟩
  intro p
  by_cases h : B p
  · exact .inl h
  right
  have blocked : ¬ Admits Realizable (Add p B) := fun v =>
    h (last _ (fun _ m => .inr m) v p (.inl rfl))
  apply last (Add (fun g => ¬ p g) B) (fun _ m => .inr m) _ _ (.inl rfl)
  apply plus.mpr
  intro ps all
  apply Classical.byContradiction
  intro no
  apply blocked
  apply plus.mpr
  intro qs rest
  obtain ⟨g,yes⟩ := good (ps ++ qs) fun q m =>
    (List.mem_append.mp m).elim (all q) (rest q)
  exact ⟨g,Classical.byContradiction fun n =>
    no ⟨g,n,fun _ m => yes _ (List.mem_append.mpr (.inl m))⟩,
    fun _ m => yes _ (List.mem_append.mpr (.inr m))⟩

variable {Y : Type v}

/-- A common assignment of answers, agreeing with a single candidate
on each finite sample, even with arbitrary finite extra tests from A. -/
theorem limit (given : Admits Realizable A) (ask : Y → G → Prop) :
    ∃ p : Y → Prop, ∀ qs : List (G → Prop), (∀ q ∈ qs, A q) →
      ∀ ys : List Y, ∃ g, (∀ q ∈ qs, q g) ∧ ∀ y ∈ ys, (ask y g ↔ p y) := by
  classical
  obtain ⟨B,sub,good,total⟩ := complete given
  let p := fun y => B (ask y)
  let answer := fun y => if p y then ask y else fun g => ¬ ask y g
  have mem (y : Y) : B (answer y) := by
    unfold answer
    split
    · assumption
    · next n => exact (total _).resolve_left n
  refine ⟨p,?_⟩
  intro qs hq ys
  have hm : ∀ q ∈ qs ++ ys.map answer, B q := by
    intro q m
    rcases List.mem_append.mp m with l | r
    · exact sub _ (hq _ l)
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp r
      exact mem y
  obtain ⟨g,all⟩ := good _ hm
  refine ⟨g,fun _ m => all _ (List.mem_append.mpr (.inl m)),?_⟩
  intro y m
  have r := all (answer y) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,m,rfl⟩)))
  unfold answer at r
  split at r
  · next yes => exact ⟨fun _ => yes,fun _ => r⟩
  · next no => exact ⟨fun h => (r h).elim,fun h => (no h).elim⟩

#print axioms identity
#print axioms pass
#print axioms first
#print axioms cut
#print axioms initial
#print axioms chain
#print axioms maximal
#print axioms plus
#print axioms complete
#print axioms limit

end FiniteCharacter
