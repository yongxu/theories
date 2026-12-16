import CommonOrigin
import FutureRegions

/-!
# From failure of convergence to a decisive encounter

With one common origin, some coherent signed records can conflict
exactly when two futures can fail to rejoin. The conflict can already
be carried by two routes with the same prefix and a single differing
last step. We construct admissible records, not an agent who must
issue an exclusion.
-/
set_option autoImplicit false
namespace LocalChoice

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open RouteExtension LastingReasons CommonOrigin FutureRegions

universe u
variable {S : Type u} {D : System S} {a s x y : S}

/-- If two arbitrarily distant futures cannot meet, there is a first
reachable fork where one direct continuation has a possible consequence
the other cannot realize. The children need not themselves be disjoint. -/
theorem localIff :
    ¬ DirectedAt D a ↔ ∃ s x y, D.Reach a s ∧ D.step s x ∧ D.step s y ∧ ¬ Keeps D x y := by
  constructor
  · intro none
    apply Classical.byContradiction
    intro never
    apply none
    intro p q ap aq
    apply Classical.byContradiction
    intro split
    let U := fun t => t = q
    have prior : Open D U a := by
      intro x hx k
      have eq : x = q := hx
      subst x
      obtain ⟨t,qt,pt⟩ := k p ap
      exact split ⟨t,pt,qt⟩
    have bad : ¬ Open D U q := fun h => h _ rfl fun t qt => ⟨t,qt,.refl _⟩
    obtain ⟨s,y,_,r,e,_,_,_,_,v,sv,_,miss⟩ := first prior aq bad
    obtain ⟨x,h,t,xt,vt⟩ := Incompatible.dense.mp (full e) v sv
    obtain rfl | alt := h
    · exact miss ⟨t,xt,vt⟩
    · refine never ⟨s,x,y,r,alt,e,?_⟩
      intro k
      obtain ⟨u,yu,tu⟩ := k t xt
      exact miss ⟨u,yu,vt.trans tu⟩
  · rintro ⟨s,x,y,r,l,h,n⟩ dir
    exact n fun t xt => dir y t (r.tail h) ((r.tail l).trans xt)

def refuse (D : System S) (s x y : S) : Move S :=
  ⟨s,x,D.step s,fun t => t = y⟩

theorem rejected {ms : List (Move S)} (f : Forward D a ms s) (x y t : S) :
    excluded (refuse D s x y :: ms) t ↔ t = y := by
  constructor
  · rintro ⟨b,c,m,e,h⟩
    cases m with
    | head => exact h
    | tail _ k => exact (f.2.2 t ⟨b,c,k,e,h⟩).elim
  · exact fun eq => ⟨x,_,.head _,rfl,eq⟩

theorem fork {ms : List (Move S)} (f : Forward D a ms s)
    (sx : D.step s x) (sy : D.step s y) (loss : ¬ Keeps D x y) :
    ∃ h k : Visit D a, h.log = refuse D s x y :: ms ∧ k.log = observe D s y :: ms ∧
      h.last = x ∧ k.last = y ∧ Single D h.log ∧ Single D k.log ∧
      ¬ ∃ family, Reads h family ∧ Reads k family := by
  have run : Along D a (refuse D s x y :: ms) x :=
    .next f.1 ⟨sx,fun _ h => h,fun _ e => (show _ = y from e).symm ▸ sy⟩
  have seen : Seen D (refuse D s x y :: ms) := by
    intro m k
    cases k with
    | head => exact full sx
    | tail _ p => exact f.2.1 _ p
  have alt := observeNext f sy
  let h : Visit D a := ⟨_,x,run,seen⟩
  let k : Visit D a := ⟨_,y,alt.1,alt.2.1⟩
  refine ⟨h,k,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · obtain ⟨v,xv,n⟩ := available.mpr loss
    apply (singleIff run seen).mpr
    refine ⟨v,xv,?_⟩
    intro z m
    have eq := (rejected f x y z).mp m
    subst z
    exact n
  · exact (singleIff alt.1 alt.2.1).mpr ⟨y,.refl _,fun z m => (alt.2.2 _ m).elim⟩
  · rintro ⟨_,one,two⟩
    exact across two one ((rejected f x y y).mpr rfl) fun t r => ⟨t,r,.refl _⟩

/-- When every pair of futures can rejoin, even one explicit exclusion
is incompatible with this semantics of a fixed goal family. -/
theorem converging (dir : DirectedAt D a) (h : Visit D a) :
    Consistent D h.log ↔ ∀ x, ¬ excluded h.log x := by
  rw [consistentIff h.run h.seen]
  constructor
  · intro ok x m
    obtain ⟨y,n⟩ := m
    exact ok x ⟨y,n⟩ fun t r => dir x t (endpoints h.run n).1 ((reached h.run).trans r)
  · exact fun no x h => (no x h).elim

theorem witnessIff :
    ¬ DirectedAt D a ↔ ∃ h k : Visit D a, Single D h.log ∧ Single D k.log ∧
      ¬ ∃ family, Reads h family ∧ Reads k family := by
  constructor
  · intro bad
    obtain ⟨s,x,y,r,sx,sy,loss⟩ := localIff.mp bad
    obtain ⟨ms,f⟩ := realize r
    obtain ⟨h,k,_,_,_,_,one,two,split⟩ := fork f sx sy loss
    exact ⟨h,k,one,two,split⟩
  · rintro ⟨h,k,⟨_,p⟩,⟨_,q⟩,no⟩ dir
    have none (v : Visit D a) (fits : Consistent D v.log) : Reads v (fun _ => False) := by
      apply readIff.mpr
      exact ⟨fun _ e => e.elim,fun _ e => e.elim,fun x m => ((converging dir v).mp fits x m).elim⟩
    exact no ⟨_,none h ⟨_,p⟩,none k ⟨_,q⟩⟩

#print axioms localIff
#print axioms rejected
#print axioms fork
#print axioms converging
#print axioms witnessIff

end LocalChoice
