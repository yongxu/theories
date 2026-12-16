import FastMenu
import TwoErrors

/-!
# From the attainable lamp readings to the complete list of comparable records

Count trees by their three raw columns, not by the contact times that
realize them. A tree must distinguish all four origins without errors.
Once its two-error destinations are known, comparison at every common
interior error rate is exact by TwoErrors.exact.
-/

namespace LampRecords

open GapProbe ProbeReport LampOrder WornPaths Restart AdaptiveTrials
open NoisyTrials BranchChoices ProbeMenu TwoErrors Method

abbrev Tree := Four × Four × Four

def plan (t : Tree) : Plan := ⟨t.1,fun b => if b then t.2.2 else t.2.1⟩
def tree (p : Plan) : Tree := (p.first,p.second false,p.second true)
def origins : List Method := [reverse,delay,hold,pass]
def record (p : Plan) := origins.map (wrong p)

theorem readsBack (p : Plan) : plan (tree p) = p := by
  rcases p with ⟨a,z⟩
  unfold plan tree
  rw [Plan.mk.injEq]
  refine ⟨rfl,?_⟩
  funext b
  cases b <;> rfl

theorem uses (t : Tree) : tree (plan t) = t := rfl

variable {p r : Plan} {u : Device} {q : ℝ}

theorem compare (f : full p) (g : full r) (lo : 0 < q) (hi : q < 1/2) :
    TwoQuestions.Simulates q p r ↔ record p = record r := by
  rw [TwoErrors.exact lo hi f g]
  constructor
  · intro e
    unfold record
    rw [e]
  · intro e
    simp only [record,origins,List.map_cons,List.map_nil,List.cons.injEq] at e
    funext i
    cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · exact e.2.2.2.1

def identifies (t : Tree) : Bool :=
  origins.all fun i => decide (TwoErrors.read (plan t) (raw (plan t) i) = i)

theorem names (t : Tree) : identifies t = true ↔ full (plan t) := by
  simp only [identifies,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro e
    have k : Function.LeftInverse (TwoErrors.read (plan t)) (raw (plan t)) :=
      fun i => e i (by cases i <;> decide)
    exact k.injective
  · exact fun f i _ => TwoErrors.reads f i

def lamps := [A,B,U,V,Z,otherU,lit,dark]
def candidates : List Tree := [A,B] ×ˢ (lamps ×ˢ lamps)
def allTrees := candidates.filter identifies
def classes := (allTrees.map fun t => record (plan t)).eraseDups

private theorem choices (a : Four) : a ∈ lamps ↔ ordered a := by
  simp [lamps,eight]

private theorem firstLamp (h : ordered p.first) (f : full p) :
    p.first = A ∨ p.first = B := by
  have i := halves f (notDirect (ProbePairs.close h))
  rcases p with ⟨a,d⟩
  change ordered a at h
  change mixed a at i
  change a = A ∨ a = B
  rcases (eight a).mp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact (i.1 rfl).elim | exact (i.2 rfl).elim

theorem enumeration (p : Plan) :
    tree p ∈ allTrees ↔ permits ordered p ∧ full p := by
  unfold allTrees candidates
  rw [List.mem_filter,names,readsBack]
  simp only [tree,List.mem_product,List.mem_cons,List.not_mem_nil,or_false,choices]
  constructor
  · rintro ⟨⟨l,i,j⟩,f⟩
    refine ⟨⟨?_,fun b => ?_⟩,f⟩
    · rcases l with e|e <;> rw [e] <;> decide
    · cases b
      · exact i
      · exact j
  · rintro ⟨⟨l,v⟩,f⟩
    exact ⟨⟨firstLamp l f,v false,v true⟩,f⟩

theorem physical (h : Ready u false) (p : Plan) :
    ThreeRecords.reach u p ↔ permits ordered p := by
  constructor
  · rintro ⟨x,y,v,k,rfl⟩
    exact ⟨chain h v _,fun i => chain h (k i) _⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,t,v,f⟩ := (LampOrder.exact h _).mpr x
    obtain ⟨b,j,w,e⟩ := (LampOrder.exact h _).mpr (y false)
    obtain ⟨c,k,r,d⟩ := (LampOrder.exact h _).mpr (y true)
    refine ⟨(a,t),fun i => if i then (c,k) else (b,j),v,fun i => ?_,?_⟩
    · cases i
      · exact w
      · exact r
    · conv_rhs => rw [← readsBack p]
      unfold prepare plan tree
      rw [Plan.mk.injEq]
      refine ⟨f,?_⟩
      funext i
      cases i
      · exact e
      · exact d

theorem exhaust (h : Ready u false) (s : List Method) :
    s ∈ classes ↔ ∃ p, ThreeRecords.reach u p ∧ full p ∧ record p = s := by
  rw [classes,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨t,x,rfl⟩
    have e := (enumeration (plan t)).mp x
    exact ⟨plan t,(physical h _).mpr e.1,e.2,rfl⟩
  · rintro ⟨p,v,f,rfl⟩
    exact ⟨tree p,(enumeration p).mpr ⟨(physical h _).mp v,f⟩,by rw [readsBack]⟩

def successful : List Tree :=
  [(A,B,B), (A,B,U), (A,B,Z), (A,B,otherU),
   (A,V,B), (A,V,U), (A,V,Z), (A,V,otherU),
   (B,A,A), (B,A,Z), (B,U,A), (B,U,Z),
   (B,V,A), (B,V,Z), (B,otherU,A), (B,otherU,Z)]

set_option maxRecDepth 4096 in
theorem list : allTrees = successful := by decide

theorem counts :
    allTrees.Nodup ∧ allTrees.length = 16 ∧ classes.Nodup ∧ classes.length = 11 := by
  unfold classes
  rw [list]
  decide

def distinct (s : List Method) := s.eraseDups.length

theorem split :
    (classes.filter fun s => distinct s == 4).length = 1 ∧
    (classes.filter fun s => distinct s == 3).length = 6 ∧
    (classes.filter fun s => distinct s == 2).length = 4 := by
  unfold classes
  rw [list]
  decide

theorem rank (h : Ready u false) (v : ThreeRecords.reach u p) (f : full p) :
    distinct (record p) + specialized p = 4 := by
  have ok : successful.all (fun t =>
      decide (distinct (record (plan t)) + specialized (plan t) = 4)) = true := by decide
  have mem := (enumeration p).mpr ⟨(physical h _).mp v,f⟩
  rw [list] at mem
  have k := List.all_eq_true.mp ok (tree p) mem
  rwa [decide_eq_true_eq,readsBack] at k

#print axioms compare
#print axioms enumeration
#print axioms physical
#print axioms exhaust
#print axioms list
#print axioms counts
#print axioms split
#print axioms rank

end LampRecords
