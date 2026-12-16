import ReadingRoute

/-!
# Compress a finite explanation on one route

The possibly overlapping goals are replaced by mutually exclusive
ones without increasing their number. Either a conjunction remains
possible after every finite prefix, or some prefix rules it out.
Different orders and different observations off the route are allowed.
-/
set_option autoImplicit false
namespace SeparateEnds

open Intrinsic Intrinsic.System Possibility RouteOpportunity CommonOrigin Ongoing
open Fulfillment ReadingRoute

universe u v
variable {S : Type u} {I : Type v} {D : System S} (s : Sequence D)
  {p : S → Prop} {ps qs : List (S → Prop)}

def Usable (p : S → Prop) := Persistent D p ∧ Ready s p

def Separate (ps : List (S → Prop)) :=
  ∀ p ∈ ps, ∀ q ∈ ps, ∀ t, p t → q t → p = q

def Refines (qs ps : List (S → Prop)) :=
  ∀ p ∈ ps, ∃ q ∈ qs, ∀ t, q t → p t

def Justifies (ps : List (S → Prop)) :=
  (∀ p ∈ ps, Usable s p) ∧
    ∀ x, Union (visit s) x → ∃ p ∈ ps, ¬ May D x p

/-- One time beyond which none of these finitely many alternatives
is attainable. The predicates themselves need not be persistent. -/
theorem cutoff (is : List I) (test : I → S → Prop)
    (none : ∀ i ∈ is, ¬ Ready s (test i)) :
    ∃ n, ∀ i ∈ is, ¬ May D (s.atTime n) (test i) := by
  induction is with
  | nil => exact ⟨0,fun _ m => nomatch m⟩
  | cons i is ih =>
    obtain ⟨n,r⟩ := ih fun j m => none j (.tail _ m)
    have ex : ∃ k, ¬ May D (s.atTime k) (test i) :=
      Classical.byContradiction fun no => none i (.head _)
        fun k => Classical.byContradiction fun miss => no ⟨k,miss⟩
    obtain ⟨k,u⟩ := ex
    refine ⟨max k n,?_⟩
    intro j m h
    cases m with
    | head => exact u (RouteOpportunity.earlier D (later s (Nat.le_max_left ..)) _ h)
    | tail _ p => exact r _ p (RouteOpportunity.earlier D (later s (Nat.le_max_right ..)) _ h)

private theorem merge (up : Usable s p) (valid : ∀ q ∈ qs, Usable s q)
    (sep : Separate qs) {r : S → Prop} (m : r ∈ qs)
    (joint : Ready s (fun t => p t ∧ r t)) :
    ∃ gs : List (S → Prop), gs.length ≤ qs.length ∧
      (∀ g ∈ gs, Usable s g) ∧ Separate gs ∧ Refines gs (p :: qs) := by
  classical
  let change := fun (q : S → Prop) t => q t ∧ (q = r → p t)
  have smaller : ∀ q t, change q t → q t := fun _ _ h => h.1
  refine ⟨qs.map change, Nat.le_of_eq (List.length_map _),?_,?_,?_⟩
  · intro g h
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp h
    refine ⟨fun _ _ e x => ⟨(valid q mq).1 e x.1,fun eq => up.1 e (x.2 eq)⟩,?_⟩
    intro n
    by_cases eq : q = r
    · obtain ⟨t,a,y,z⟩ := joint n
      exact ⟨t,a,eq.symm ▸ z,fun _ => y⟩
    · obtain ⟨t,a,y⟩ := (valid q mq).2 n
      exact ⟨t,a,y,fun k => (eq k).elim⟩
  · intro g mg h mh t a b
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mg
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mh
    exact congrArg change (sep u mu v mv t a.1 b.1)
  · intro q k
    cases k with
    | head => exact ⟨_,List.mem_map.mpr ⟨r,m,rfl⟩,fun _ h => h.2 rfl⟩
    | tail _ h => exact ⟨_,List.mem_map.mpr ⟨q,h,rfl⟩,smaller q⟩

private theorem isolate (up : Usable s p) (valid : ∀ q ∈ qs, Usable s q)
    (sep : Separate qs)
    (split : ∀ q ∈ qs, ¬ Ready s (fun t => p t ∧ q t)) :
    ∃ gs : List (S → Prop), gs.length = qs.length + 1 ∧
      (∀ g ∈ gs, Usable s g) ∧ Separate gs ∧ Refines gs (p :: qs) := by
  obtain ⟨n,no⟩ := cutoff s qs (fun q t => p t ∧ q t) split
  let g := fun t => p t ∧ D.Reach (s.atTime n) t
  have small : Usable s g := by
    refine ⟨fun _ _ r h => ⟨up.1 r h.1,h.2.trans r⟩,?_⟩
    intro i
    obtain ⟨t,r,h⟩ := up.2 (max n i)
    exact ⟨t,(later s (Nat.le_max_right ..)).trans r,h,(later s (Nat.le_max_left ..)).trans r⟩
  refine ⟨g::qs,rfl,?_,?_,?_⟩
  · intro q h
    cases h with
    | head => exact small
    | tail _ k => exact valid q k
  · intro a ma b mb t ha hb
    rcases List.mem_cons.mp ma with rfl | m
    · rcases List.mem_cons.mp mb with rfl | k
      · rfl
      · exact (no b k ⟨t,ha.2,ha.1,hb⟩).elim
    · rcases List.mem_cons.mp mb with rfl | k
      · exact (no a m ⟨t,hb.2,hb.1,ha⟩).elim
      · exact sep a m b k t ha hb
  · intro q k
    cases k with
    | head => exact ⟨_,.head _,fun _ h => h.1⟩
    | tail _ h => exact ⟨q,.tail _ h,fun _ a => a⟩

theorem compress (valid : ∀ p ∈ ps, Usable s p) :
    ∃ gs : List (S → Prop), gs.length ≤ ps.length ∧
      (∀ g ∈ gs, Usable s g) ∧ Separate gs ∧ Refines gs ps := by
  induction ps with
  | nil =>
    exact ⟨[],Nat.le_refl _,(fun _ h => nomatch h),(fun _ h => nomatch h),(fun _ h => nomatch h)⟩
  | cons p ps ih =>
    obtain ⟨qs,len,u,sep,sub⟩ := ih fun q m => valid q (.tail _ m)
    have up := valid p (.head _)
    have step : ∃ gs : List (S → Prop), gs.length ≤ qs.length + 1 ∧
        (∀ g ∈ gs, Usable s g) ∧ Separate gs ∧ Refines gs (p :: qs) := by
      by_cases joint : ∃ r ∈ qs, Ready s (fun t => p t ∧ r t)
      · obtain ⟨r,m,h⟩ := joint
        obtain ⟨gs,l,v,b⟩ := merge s up u sep m h
        exact ⟨gs,Nat.le_succ_of_le l,v,b⟩
      · obtain ⟨gs,l,v,b⟩ := isolate s up u sep fun r m h => joint ⟨r,m,h⟩
        exact ⟨gs,Nat.le_of_eq l,v,b⟩
    obtain ⟨gs,l,v,b,better⟩ := step
    refine ⟨gs,Nat.le_trans l (Nat.succ_le_succ len),v,b,?_⟩
    intro q h
    cases h with
    | head => exact better p (.head _)
    | tail _ m =>
      obtain ⟨r,k,h⟩ := sub q m
      obtain ⟨g,j,d⟩ := better r (.tail _ k)
      exact ⟨g,j,fun t e => h _ (d t e)⟩

theorem sound (ok : Justifies s ps) : ExplainsAll s (fun p => p ∈ ps) := by
  apply Unfinished.reconstruct s (fun p h => (ok.1 p h).1) (fun p h => (ok.1 p h).2)
  exact fun i x h => ok.2 x ((unionIff s _).mpr ⟨i,h⟩)

theorem reduce (ok : Justifies s ps) :
    ∃ gs : List (S → Prop), gs.length ≤ ps.length ∧ Separate gs ∧ Justifies s gs := by
  obtain ⟨gs,len,v,b,sub⟩ := compress s ok.1
  refine ⟨gs,len,b,v,?_⟩
  intro x m
  obtain ⟨p,k,miss⟩ := ok.2 x m
  obtain ⟨g,h,d⟩ := sub p k
  exact ⟨g,h,fun ⟨t,r,yes⟩ => miss ⟨t,r,d t yes⟩⟩

/-- Unlisted predicates are excluded. The original list may contain
duplicates and unreachable or unused entries, so its length is an
upper bound on the number of goals. -/
theorem trim {f : (S → Prop) → Prop} (fit : ExplainsAll s f)
    (listed : ∀ p, f p → p ∈ ps) :
    ∃ gs : List (S → Prop), gs.length ≤ ps.length ∧ Justifies s gs := by
  classical
  let test := fun p => decide (f p ∧ Ready s p)
  refine ⟨ps.filter test,List.length_filter_le ..,?_,?_⟩
  · intro p m
    have h : f p ∧ Ready s p := of_decide_eq_true (List.mem_filter.mp m).2
    exact ⟨(readIff.mp (fit 0)).1 _ h.1,h.2⟩
  · intro x m
    have reads : ∀ p, f p → Visible id p :=
      fun _ _ a h b eq => (show a = b from eq) ▸ h
    obtain ⟨p,k,_,_,l,miss⟩ := reason s id ⟨fit,reads⟩ m
    exact ⟨p,List.mem_filter.mpr ⟨listed p k,decide_eq_true ⟨k,l⟩⟩,miss⟩

#print axioms cutoff
#print axioms compress
#print axioms sound
#print axioms reduce
#print axioms trim

end SeparateEnds
