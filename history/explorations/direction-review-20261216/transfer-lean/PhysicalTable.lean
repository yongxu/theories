import ComparisonTable
import DisclosedEnds

/-!
# Run the comparison test from actions, a reading and finite records

The physical input is the union of actual action edges. Options have
lists of possible initial outcomes. Follow physical edges forward.
Only then close backwards under both the edges and equal readings.
This uses the comparison routine itself for both closures.
-/
set_option autoImplicit false
namespace PhysicalTable

open ComparisonTable FiniteEvidence EvidenceClosure DisclosedEnds
open Dao.Core.Unfolding Dao.Core.JointKernel

universe u v w z
variable {S : Type u} {A : Type v} {O : Type w} {X : Type z}
  [DecidableEq S] (P : Process S A) (es : List (S × S))

def Exact := ∀ a b, (a,b) ∈ es ↔ stepRel P a b

def flood (initial : List S) := close (fun a : S => [a]) es initial

theorem forward (edges : Exact P es) (initial : List S) (y : S) :
    y ∈ flood es initial ↔ ∃ x ∈ initial, Reach P x y := by
  have h := correct (fun a : S => [a]) es initial
  constructor
  · apply h.least (fun z => ∃ x ∈ initial, Reach P x z)
    · exact fun s m => ⟨s,m,.refl _ _⟩
    · rintro ⟨a,b⟩ ab yes z mem
      have eq : z = b := List.mem_singleton.mp mem
      subst z
      obtain ⟨x,m,xa⟩ := yes a (.head _)
      obtain ⟨k,edge⟩ := (edges a b).mp ab
      exact ⟨x,m,xa.trans (.ofStep edge)⟩
  · rintro ⟨x,m,xy⟩
    have inv : Invariant P (fun z => z ∈ flood es initial) := by
      intro a k b step last
      refine h.done (a,b) ((edges a b).mpr ⟨k,step⟩) ?_ b (.head _)
      intro s p
      cases List.mem_singleton.mp p
      exact last
    exact inv.reach xy (h.start x m)

theorem backward (edges : ∀ a b, (a,b) ∈ es ↔ stepRel P b a) (goals : List S) (x : S) :
    x ∈ flood es goals ↔ ∃ y ∈ goals, Reach P x y := by
  have h := correct (fun a : S => [a]) es goals
  constructor
  · apply h.least (fun z => ∃ y ∈ goals, Reach P z y)
    · exact fun s m => ⟨s,m,.refl _ _⟩
    · rintro ⟨a,b⟩ ab yes z mem
      have eq : z = b := List.mem_singleton.mp mem
      subst z
      obtain ⟨y,m,ay⟩ := yes a (.head _)
      obtain ⟨k,edge⟩ := (edges a b).mp ab
      exact ⟨y,m,(Reach.ofStep edge).trans ay⟩
  · rintro ⟨y,m,l,trace⟩
    induction trace with
    | nil => exact h.start _ m
    | @cons a b y k ks step _ ih =>
      refine h.done (b,a) ((edges b a).mpr ⟨k,step⟩) ?_ a (.head _)
      intro t p
      cases List.mem_singleton.mp p
      exact ih m

variable [DecidableEq O] (q : S → O) (states : List S) (seed : X → List S)

def backwards :=
  es.map Prod.swap ++ states.flatMap fun s =>
    (states.filter (fun t => decide (q t = q s))).map fun t => (s,t)

omit [DecidableEq S] in
theorem reversed (edges : Exact P es) (all : ∀ s, s ∈ states) (a b : S) :
    (a,b) ∈ backwards es q states ↔ stepRel (withJumps P q) b a := by
  constructor
  · intro m
    rcases List.mem_append.mp m with e | jump
    · obtain ⟨⟨t,s⟩,p,eq⟩ := List.mem_map.mp e
      change (s,t) = (a,b) at eq
      cases eq
      obtain ⟨k,edge⟩ := (edges _ _).mp p
      exact ⟨some k,edge⟩
    · obtain ⟨s,_,more⟩ := List.mem_flatMap.mp jump
      obtain ⟨t,p,eq⟩ := List.mem_map.mp more
      cases eq
      refine ⟨none,?_⟩
      change q _ = q _
      exact of_decide_eq_true (List.mem_filter.mp p).2
  · rintro ⟨k,step⟩
    apply List.mem_append.mpr
    cases k with
    | some k => exact .inl (List.mem_map.mpr ⟨(b,a),(edges b a).mpr ⟨k,step⟩,rfl⟩)
    | none =>
      exact .inr (List.mem_flatMap.mpr ⟨a,all a,List.mem_map.mpr
        ⟨b,List.mem_filter.mpr ⟨all b,decide_eq_true (show q b = q a from step)⟩,rfl⟩⟩)

def outcome (x : X) (s : S) := ∃ a ∈ seed x, Reach P a s

def table (x : X) := flood (backwards es q states) (flood es (seed x))

theorem tableIff (edges : Exact P es) (all : ∀ s, s ∈ states) (x : X) (s : S) :
    s ∈ table es q states seed x ↔ Atom P q (outcome P seed) x s := by
  rw [table,backward (withJumps P q) _ (reversed P es q states edges all)]
  exact ⟨fun ⟨t,m,path⟩ => ⟨t,(forward P es edges (seed x) t).mp m,path⟩,
    fun ⟨t,m,path⟩ => ⟨t,(forward P es edges (seed x) t).mpr m,path⟩⟩

theorem tableEq (edges : Exact P es) (all : ∀ s, s ∈ states) :
    has (table es q states seed) = Atom P q (outcome P seed) := by
  funext x s
  exact propext (tableIff P es q states seed edges all x s)

variable [DecidableEq X] (positives negatives : List (X × X))

/-- A positive answer is a compatibility result, not an identification
of the actual goals. A negative answer gives an actual contradicted pair. -/
def complaint := conflict (table es q states seed) positives negatives

theorem complaintIff (edges : Exact P es) (all : ∀ s, s ∈ states) :
    complaint es q states seed positives negatives = none ↔
    Fits (Stable P q) (Hits (outcome P seed)) (Listed positives) (Listed negatives) := by
  apply conflictIff
  rw [tableEq P es q states seed edges all]
  exact basis P q _

/-- The reported pair was explicitly denied. Even keeping just that
one denial and the positive comparisons is already inconsistent. -/
theorem contradicted (edges : Exact P es) (all : ∀ s, s ∈ states)
    {e : X × X} (bad : complaint es q states seed positives negatives = some e) :
    e ∈ negatives ∧ ¬ Fits (Stable P q) (Hits (outcome P seed))
      (Listed positives) (Listed [e]) := by
  obtain ⟨mem,forced⟩ := reports (table es q states seed) positives negatives e bad
  rw [tableEq P es q states seed edges all] at forced
  exact ⟨mem,fun fit => (fitsIff (basis P q _)).mp fit _ _ (.head _) forced⟩

def answer (x : X) (s : S) : Bool := test (table es q states seed) positives x s

theorem answerIff (edges : Exact P es) (all : ∀ s, s ∈ states) (x : X) (s : S) :
    answer es q states seed positives x s = true ↔
      Distinction P q (outcome P seed) (Listed positives) x s := by
  rw [answer,test,decide_eq_true_eq]
  change (¬ s ∈ close (table es q states seed) positives (table es q states seed x)) ↔ _
  rw [attributed,
    tableEq P es q states seed edges all]
  exact ⟨fun no t path y forced hit => no ⟨y,forced,t,hit,path⟩,
    fun good ⟨y,forced,t,hit,path⟩ => good t path y forced hit⟩

/-- The entries indexed by negative comparisons are the recovered
explanation, evaluated as boolean predicates on the physical states. -/
def answers (p : S → Prop) :=
  ∃ x y, (x,y) ∈ negatives ∧
    p = fun s => answer es q states seed positives x s = true

theorem returned (edges : Exact P es) (all : ∀ s, s ∈ states) :
    complaint es q states seed positives negatives = none ↔
      Explains (Stable P q) (Hits (outcome P seed)) (Listed positives) (Listed negatives)
        (answers es q states seed positives negatives) := by
  have equal (x : X) :
      (fun s => answer es q states seed positives x s = true) =
      Distinction P q (outcome P seed) (Listed positives) x := by
    funext s
    exact propext (answerIff P es q states seed positives edges all x s)
  have eq : answers es q states seed positives negatives =
      Recovered P q (outcome P seed) (Listed positives) (Listed negatives) := by
    funext p
    exact propext ⟨fun ⟨x,y,n,e⟩ => ⟨x,y,n,e.trans (equal x)⟩,
      fun ⟨x,y,n,e⟩ => ⟨x,y,n,e.trans (equal x).symm⟩⟩
  rw [eq,complaintIff P es q states seed positives negatives edges all]
  exact recoveredIff P q _ _ _

#print axioms forward
#print axioms backward
#print axioms reversed
#print axioms tableIff
#print axioms tableEq
#print axioms complaintIff
#print axioms contradicted
#print axioms answerIff
#print axioms returned

end PhysicalTable
