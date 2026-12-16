import FiniteEvidence

/-!
# An executable closure for finite presentations

Start with the outcomes of the option x. Use an observed comparison
a ≥ b when all elementary outcomes of a are already covered. Add b's
outcomes and remove that comparison. No enumeration of possible goals,
of all options, or of all tests is needed.
-/
set_option autoImplicit false
namespace ComparisonTable

open EvidenceClosure FiniteEvidence
universe u v w
variable {X : Type u} {T : Type v} {G : Type w}
  [DecidableEq T] (out : X → List T)

def covers (r : List T) (a : X) : Bool :=
  (out a).all (fun t => decide (t ∈ r))

theorem coversIff (r : List T) (a : X) :
    covers out r a = true ↔ ∀ t ∈ out a, t ∈ r := by
  simp only [covers,List.all_eq_true,decide_eq_true_eq]

variable [DecidableEq X]

def run : Nat → List (X × X) → List T → List T
  | 0, _, r => r
  | n+1, es, r =>
    match es.find? (fun e => covers out r e.1) with
    | none => r
    | some e => run n (es.erase e) (out e.2 ++ r)

def close (es : List (X × X)) (seed : List T) : List T :=
  run out es.length es seed

/-- A semantic consequence of the evidence, restricted to outcomes. -/
def Saturated (es : List (X × X)) (V : T → Prop) :=
  ∀ e ∈ es, (∀ t ∈ out e.1, V t) → ∀ t ∈ out e.2, V t

structure Least (es : List (X × X)) (seed result : List T) : Prop where
  start : ∀ t ∈ seed, t ∈ result
  done : Saturated out es (fun t => t ∈ result)
  least : ∀ V : T → Prop, (∀ t ∈ seed, V t) → Saturated out es V → ∀ t ∈ result, V t

omit [DecidableEq X] in
private theorem stop (es : List (X × X)) (r : List T)
    (no : es.find? (fun e => covers out r e.1) = none) : Least out es r r := by
  refine ⟨(fun _ m => m),?_,fun _ h _ => h⟩
  intro e m onA
  exact ((List.find?_eq_none.mp no e m) ((coversIff out r _).mpr onA)).elim

private theorem grow (es : List (X × X)) (r result : List T) (e : X × X)
    (yes : es.find? (fun e => covers out r e.1) = some e)
    (h : Least out (es.erase e) (out e.2 ++ r) result) : Least out es r result := by
  have mem := List.mem_of_find?_eq_some yes
  have onA := (coversIff out r e.1).mp (List.find?_some (p := fun v : X × X => covers out r v.1) yes)
  refine ⟨(fun _ m => h.start _ (List.mem_append.mpr (.inr m))),?_,?_⟩
  · intro f m available
    by_cases eq : f = e
    · subst f
      exact fun _ q => h.start _ (List.mem_append.mpr (.inl q))
    · exact h.done f ((List.mem_erase_of_ne eq).mpr m) available
  · intro V initial inv
    refine h.least V ?_ (fun f q => inv f (List.mem_of_mem_erase q))
    intro t m
    exact (List.mem_append.mp m).elim
      (inv e mem (fun _ q => initial _ (onA _ q)) t) (initial t)

theorem correct (es : List (X × X)) (seed : List T) :
    Least out es seed (close out es seed) := by
  suffices ∀ n es r, (es : List (X × X)).length ≤ n →
      Least out es r (run out n es r) from this _ _ _ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l r le
    cases l with
    | nil => exact stop out [] r rfl
    | cons _ _ => exact (Nat.not_succ_le_zero _ le).elim
  | succ n ih =>
    intro l r le
    rw [run]
    cases h : l.find? (fun e => covers out r e.1) with
    | none => exact stop out l r h
    | some e =>
      apply grow out l r _ e h
      apply ih
      rw [List.length_erase_of_mem (List.mem_of_find?_eq_some h)]
      omega

def has (x : X) (t : T) := t ∈ out x

def compare (es : List (X × X)) (x y : X) : Bool :=
  covers out (close out es (out x)) y

/-- Every covered atom is supplied by a forced option, including
atoms added by intermediate comparisons. -/
theorem attributed (es : List (X × X)) (x : X) (t : T) :
    t ∈ close out es (out x) ↔ ∃ a, Forced (has out) (Listed es) x a ∧ has out a t := by
  let result := close out es (out x)
  have h := correct out es (out x)
  let reach := Forced (has out) (Listed es) x
  have c := closed (has out) (Listed es) x
  constructor
  · let V := fun t => ∃ a, reach a ∧ has out a t
    have inv : Saturated out es V := by
      rintro ⟨a,b⟩ m onA u ht
      exact ⟨b,c.follow a b m (c.cover a onA),ht⟩
    exact h.least V (fun _ p => ⟨x,refl _ _ _,p⟩) inv _
  · rintro ⟨a,forced,hit⟩
    refine forced (fun b => ∀ s ∈ out b, s ∈ result) ⟨?_,?_⟩ h.start t hit
    · exact fun u b m => h.done (u,b) m
    · intro b cov s mem
      obtain ⟨z,p,q⟩ := cov s mem
      exact p s q

theorem compareIff (es : List (X × X)) (x y : X) :
    compare out es x y = true ↔ Forced (has out) (Listed es) x y := by
  rw [compare,coversIff]
  exact ⟨fun all => (closed _ _ _).cover y fun t m => (attributed out es x t).mp (all t m),
    fun h t m => (attributed out es x t).mpr ⟨y,h,m⟩⟩

/-- First explicit denial contradicted by the positive record. -/
def conflict (es ns : List (X × X)) :=
  ns.find? (fun e => compare out es e.1 e.2)

theorem conflictIff {ok : G → Prop} {get : X → G → Prop}
    (basis : Generates (has out) ok get) (es ns : List (X × X)) :
    conflict out es ns = none ↔ Fits ok get (Listed es) (Listed ns) := by
  rw [conflict,List.find?_eq_none,fitsIff basis]
  exact ⟨fun h a b n forced => h (a,b) n ((compareIff out es a b).mpr forced),
    fun h e m hit => h _ _ m ((compareIff out es _ _).mp hit)⟩

theorem reports (es ns : List (X × X)) (e : X × X)
    (hit : conflict out es ns = some e) :
    e ∈ ns ∧ Forced (has out) (Listed es) e.1 e.2 :=
  ⟨List.mem_of_find?_eq_some hit,(compareIff out es _ _).mp
    (List.find?_some (p := fun v : X × X => compare out es v.1 v.2) hit)⟩

/-- An executable separating predicate. The complement of all covered
outcomes may be infinite; its membership test is still finite. -/
def test (es : List (X × X)) (x : X) (t : T) : Bool :=
  decide (t ∉ close out es (out x))

theorem separates (es : List (X × X)) (x y : X) :
    Hits (has out) y (fun t => test out es x t = true) ↔
      ¬ Forced (has out) (Listed es) x y := by
  rw [← compareIff,compare,coversIff]
  constructor
  · exact fun ⟨t,m,diff⟩ all => of_decide_eq_true diff (all t m)
  · intro no
    apply Classical.byContradiction
    intro absent
    exact no fun t m => Classical.byContradiction fun diff =>
      absent ⟨t,m,decide_eq_true diff⟩

#print axioms coversIff
#print axioms correct
#print axioms attributed
#print axioms compareIff
#print axioms conflictIff
#print axioms reports
#print axioms separates

end ComparisonTable
