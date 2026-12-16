import ChoiceTests
import Material

/-!
# When a whole set of alternatives ceases to cover a pick

The schedule may restrict length, which contexts may be used, or both.
The witness is located on the given successful path. Replacing its suffix
by an old-material one preserves separation, not necessarily a proposed
goal. No finiteness or monotonicity of feasibility is required for the cut.
-/
set_option autoImplicit false
namespace MaterialCut

open Intrinsic.Formation EvidenceClosure ChoiceTests
universe u v
variable {S : Type u} {P : S → Type u} {X : Type v}
  {L A B : Tree P → Prop} {q : List (Frame P) → Prop}
  {s : X → Tree P} {U : X → Prop} {x : X}

def tests (L A : Tree P → Prop) (q : List (Frame P) → Prop)
    (s : X → Tree P) (x : X) (c : List (Frame P)) :=
  Uses A c ∧ q c ∧ L (plug c (s x))

def Isolates (L : Tree P → Prop) (q : List (Frame P) → Prop)
    (s : X → Tree P) (U : X → Prop) (x : X) (c : List (Frame P)) :=
  q c ∧ L (plug c (s x)) ∧ ∀ y, U y → ¬ L (plug c (s y))

/-- At the current prefix, any successful completion with old material
still has a rival. The rival may depend on the completion. -/
def Covered (L A : Tree P → Prop) (q : List (Frame P) → Prop)
    (s : X → Tree P) (U : X → Prop) (x : X) (p : List (Frame P)) :=
  ∀ d, Uses A d → ¬ Isolates L q s U x (p ++ d)

theorem start : Covers (tests L A q s) U x ↔ Covered L A q s U x [] := by
  constructor
  · rintro h d ad ⟨ok,live,miss⟩
    obtain ⟨y,m,_,_,v⟩ := h d ⟨ad,ok,live⟩
    exact miss y m v
  · rintro h d ⟨ad,ok,live⟩
    exact Classical.byContradiction fun no =>
      h d ad ⟨ok,live,fun y m v => no ⟨y,m,ad,ok,v⟩⟩

theorem twoIff {y : X} (hy : U y) :
    Accounts (tests L A q s) (two U hy x) ↔
      ∃ c, Uses A c ∧ Isolates L q s U x c := by
  rw [ChoiceTests.twoIff hy x,uncovered]
  constructor
  · rintro ⟨c,⟨ac,ok,live⟩,miss⟩
    exact ⟨c,ac,ok,live,fun y m p => miss y m ⟨ac,ok,p⟩⟩
  · rintro ⟨c,ac,ok,live,miss⟩
    exact ⟨c,⟨ac,ok,live⟩,fun y m h => miss y m h.2.2⟩

theorem sameIff {y : X} :
    SameWith L A (s x) (s y) ↔
      ¬ Accounts (tests L A (fun _ => True) s) (only (pair x y)) ∧
      ¬ Accounts (tests L A (fun _ => True) s) (only (pair y x)) := by
  rw [pairIff,pairIff]
  constructor
  · exact fun h =>
      ⟨fun ⟨c,⟨ac,_,v⟩,m⟩ => m ⟨ac,trivial,(h c ac).mp v⟩,
       fun ⟨c,⟨ac,_,v⟩,m⟩ => m ⟨ac,trivial,(h c ac).mpr v⟩⟩
  · rintro ⟨xy,yx⟩ c ac
    exact ⟨fun a => Classical.byContradiction fun b =>
      xy ⟨c,⟨ac,trivial,a⟩,fun h => b h.2.2⟩,
      fun b => Classical.byContradiction fun a =>
      yx ⟨c,⟨ac,trivial,b⟩,fun h => a h.2.2⟩⟩

/-- A break at e, with the whole preceding prefix still covered
at every cut. The supplied context c is retained, including its tail. -/
def First (L A B : Tree P → Prop) (q : List (Frame P) → Prop)
    (s : X → Tree P) (U : X → Prop) (x : X) (c : List (Frame P))
    (p : List (Frame P)) (e : Frame P) :=
  (∃ tail, c = p ++ e :: tail) ∧
  Uses B p ∧ Ready B e ∧
  (∃ j, j ≠ e.port ∧ B (e.rest j) ∧ ¬ A (e.rest j)) ∧
  (∀ a b, p = a ++ b → Covered L A q s U x a) ∧
  ∃ d, Uses A d ∧ Isolates L q s U x (p ++ e :: d)

theorem first {c : List (Frame P)}
    (old : Covers (tests L A q s) U x) (bc : Uses B c)
    (new : Isolates L q s U x c) :
    ∃ p e, First L A B q s U x c p e := by
  induction c generalizing q s with
  | nil => exact False.elim (start.mp old [] (uses_nil A) new)
  | cons e c ih =>
    obtain ⟨be,bc⟩ := uses_cons.mp bc
    let q' := fun d => q (e :: d)
    let s' := fun z => e.put (s z)
    by_cases keep : Covered L A q' s' U x []
    · obtain ⟨p,k,⟨t,eq⟩,bp,bk,fresh,before,⟨d,ad,win⟩⟩ :=
        ih (start.mpr keep) bc new
      refine ⟨e :: p,k,⟨t,congrArg (List.cons e) eq⟩,uses_cons.mpr ⟨be,bp⟩,
        bk,fresh,?_,d,ad,win⟩
      rintro (_ | ⟨h,r⟩) b same
      · exact start.mp old
      · obtain ⟨rfl,eqp⟩ := List.cons.inj same
        exact before r b eqp
    · have changed : ∃ d, Uses A d ∧ Isolates L q s U x (e :: d) :=
        Classical.byContradiction fun no =>
          keep fun d ad win => no ⟨d,ad,win⟩
      obtain ⟨d,ad,win⟩ := changed
      have na : ¬ Ready A e := fun h =>
        start.mp old _ (uses_cons.mpr ⟨h,ad⟩) win
      refine ⟨[],e,⟨c,rfl⟩,uses_nil B,be,exists_new_sibling_of_not_ready be na,
        ?_,d,ad,win⟩
      rintro (_ | ⟨_,_⟩) b eq
      · exact start.mp old
      · cases eq

/-- If stopping at this prefix is allowed, both the pick and at
least one (not necessarily every) competitor can still be formed. -/
theorem live (hL : Hereditary L) {p c : List (Frame P)} {e : Frame P}
    (cut : First L A B q s U x c p e) (ok : q p) :
    L (plug p (s x)) ∧ ∃ y, U y ∧ L (plug p (s y)) := by
  obtain ⟨_,_,_,_,before,d,_,_,alive,_⟩ := cut
  rw [plug_append] at alive
  have hx := live_plug hL _ alive
  refine ⟨hx,Classical.byContradiction fun none => ?_⟩
  have h := before p [] (List.append_nil _).symm [] (uses_nil A)
  rw [List.append_nil] at h
  exact h ⟨ok,hx,fun y m v => none ⟨y,m,v⟩⟩

/-- The causal location is needed on every successful path realising
this goal at z, not merely on a path chosen by the theorist. -/
theorem required {H : Concern.History X}
    (old : ¬ Accounts (tests L A q s) H) (new : Accounts (tests L B q s) H) :
    let Z := tests L B q s
    let explains := Explains (fun _ => True) (Hits Z) (yes H) (no H)
    (∃ f, explains f) ∧
    ∃ y x, no H y x ∧
      ∀ f, explains f →
        (∃ g, f g ∧ Hits Z x g ∧ ¬ Hits Z y g) ∧
        ∀ g, f g → Hits Z x g → ¬ Hits Z y g →
          let U := Block H y (fun b => Hits Z b g)
          ∃ z, Used H z ∧ Hits Z z g ∧ Covers (tests L A q s) U z ∧
            ∀ c, Z z c → g c → ∃ p e, First L A B q s U z c p e := by
  intro Z explains
  obtain ⟨y,x,n,all⟩ := necessary (Z := Z) old
  refine ⟨signsIff.mp new,y,x,n,fun f fit => ⟨(all f fit).1,?_⟩⟩
  intro g fg hx hy U
  obtain ⟨z,seen,covered,t,zt,gt,_⟩ := (all f fit).2 g fg hx hy
  refine ⟨z,seen,⟨t,zt,gt⟩,covered,?_⟩
  rintro c ⟨bc,ok,h⟩ gc
  refine first covered bc ⟨ok,h,?_⟩
  exact fun b m v =>
    misses (hit := fun a => Hits Z a g)
      (fun i j edge => fit.2.1 i j edge g fg) hy m ⟨c,⟨bc,ok,v⟩,gc⟩

/-- Keeping all old material makes every old explanation reproducible
(possibly with a restricted family). It need not preserve a fixed family. -/
theorem grows (incl : ∀ t, A t → B t) (H : Concern.History X) :
    Accounts (tests L A q s) H → Accounts (tests L B q s) H :=
  ChoiceTests.allIff.mpr
    (fun _ c ⟨ac,ok,h⟩ _ => ⟨c,⟨ac.mono incl,ok,h⟩,fun _ k => ⟨ac,ok,k.2.2⟩⟩) H

/-- A *local* test for equality of explanatory power on a class of
windows closed under taking a residual. Only old continuations occur
on the right. For example, take all deadlines up to k (including an
empty window) or the single unrestricted window. The source map varies. -/
theorem localIff (incl : ∀ t, A t → B t)
    (Q : (List (Frame P) → Prop) → Prop)
    (tail : ∀ w, Q w → ∀ e, Q (fun c => w (e :: c))) :
    (∀ w, Q w → ∀ (r : X → Tree P) H,
      Accounts (tests L B w r) H → Accounts (tests L A w r) H) ↔
    ∀ w, Q w → ∀ (r : X → Tree P) (V : X → Prop), (∃ a, V a) →
      ∀ z, Covers (tests L A w r) V z →
        ∀ e, Ready B e → Covers (tests L A (fun c => w (e :: c))
          (fun a => e.put (r a))) V z := by
  have rule (w) (r : X → Tree P) :
      (∀ H, Accounts (tests L B w r) H → Accounts (tests L A w r) H) ↔
      ∀ V : X → Prop, (∃ a, V a) →
        ∀ z, Covers (tests L A w r) V z → Covers (tests L B w r) V z :=
    ChoiceTests.allIff.trans (Coverage.transferIff.symm.trans Coverage.coverIff)
  constructor
  · intro h w qw r V nonempty z cov e ready
    rintro c ⟨ac,ok,alive⟩
    obtain ⟨y,m,_,_,live⟩ := (rule w r).mp (h w qw r) V nonempty z cov
      (e :: c) ⟨uses_cons.mpr ⟨ready,ac.mono incl⟩,ok,alive⟩
    exact ⟨y,m,ac,ok,live⟩
  · intro h w qw r
    apply (rule w r).mpr
    intro V nonempty z cov c
    induction c generalizing r w with
    | nil =>
      rintro ⟨_,ok,alive⟩
      obtain ⟨a,m,_,_,live⟩ := cov [] ⟨uses_nil A,ok,alive⟩
      exact ⟨a,m,uses_nil B,ok,live⟩
    | cons e c ih =>
      rintro ⟨bc,ok,alive⟩
      obtain ⟨ready,rest⟩ := uses_cons.mp bc
      obtain ⟨a,m,_,_,live⟩ := ih _ (tail w qw e) _ (h w qw r V nonempty z cov e ready)
        ⟨rest,ok,alive⟩
      exact ⟨a,m,bc,ok,live⟩

#print axioms start
#print axioms twoIff
#print axioms sameIff
#print axioms first
#print axioms live
#print axioms required
#print axioms grows
#print axioms localIff

end MaterialCut
