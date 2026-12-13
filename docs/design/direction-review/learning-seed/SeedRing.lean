import ReturnMap
import SeedTight
import SeedRetain
import SeedExtension
import SeedScale

/-!
Relate the original four-site experiment to the learner. Which claims
survive adding a new intervention? We keep the original forward and
reverse wirings, the actual mark, and the original observation at A.
-/
namespace Seed.Ring
open ReturnMap Interval Counter Coupling

abbrev Path := List Unit

def tickBy (turn : Site → Site) (x : Site) (_ : Unit) := turn x
def light (turn : Site → Site) (w : Path) := atA (w.foldl (tickBy turn) a)

theorem path (turn : Site → Site) (w : Path) (x : Site) :
    w.foldl (tickBy turn) x = ReturnMap.run turn x w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih =>
    change w.foldl _ (turn x) = ReturnMap.run turn x (w.length+1)
    rw [ih,ReturnMap.advance]

theorem passiveEqual (w : Path) : light across w = light reverseRing w := by
  unfold light
  rw [path,path,sameReturns]

theorem physicalBound (turn : Site → Site) : Cap (light turn) 4 := by
  apply capMachine (tickBy turn) atA a [a,c,(true,false),(false,false)]
  intro x
  match x with
  | (true,true) => exact .head _
  | (false,true) => exact .tail _ (.head _)
  | (true,false) => exact .tail _ (.tail _ (.head _))
  | (false,false) => exact .tail _ (.tail _ (.tail _ (.head _)))

theorem onlyA {x : Site} (e : atA x = true) : x = a := by
  match x with
  | (true,true) => rfl
  | (false,true) | (true,false) | (false,false) => cases e

theorem marked (turn : Site → Site) : Marked (light turn) := by
  intro x y l r u
  unfold light at *
  rw [fold,fold,onlyA l,onlyA r]

/-- The same verified handoff, from two distinct original wirings. This
coupling uses the received law at the real handoff time, not the initial
phase supplied by an external clock. All later generational states agree. -/
theorem inherited (order : Alphabet Switch) :
    ∃ g, (retain order.letters 2).run (light across) [] = (wait 8,some g) ∧
      (retain order.letters 2).run (light reverseRing) [] = (wait 8,some g) ∧
      Pattern g 15 ∧ Cap g 16 ∧ ¬ Cap g 15 ∧
      (∃ t, choose order.letters 3 = some t ∧
        ∀ x, g x = (wire t).join (fromWord (light across) (wait 8)) x ∧
             g x = (wire t).join (fromWord (light reverseRing) (wait 8)) x) ∧
      ∀ i, ∃ h, Interval.run order.letters ⟨1,g,none⟩ (time 15 i) = ⟨1+i,h,none⟩ ∧
        Cap h (rank 15 i+1) ∧ ¬ Cap h (rank 15 i) ∧ (∀ x, Opportunity h x) := by
  have gap : first (fromWord (light across) [()]) 3 = true := rfl
  obtain ⟨t,choice,ran,same,pat⟩ :=
    Interval.deliver order rfl gap (physicalBound across) (marked across)
  have other := Session.replay (c := retain order.letters 2) (s := [])
    (fun w _ => passiveEqual w)
  have release := afterRelease order rfl gap (physicalBound across)
    (Nat.le_succ 2) ran
  refine ⟨_,ran,other.symm.trans ran,pat,pat.cyclic.exact.1,pat.cyclic.exact.2,
    ⟨t,choice,?_⟩,release.2⟩
  intro x
  exact ⟨same x,(same x).trans ((wire t).sameSource (fun w => passiveEqual (wait 8 ++ w)) x)⟩

private theorem arrive (x : Site) : ∃ w : Path, w.foldl (tickBy across) x = a := by
  match x with
  | (true,true) => exact ⟨[],rfl⟩
  | (false,true) => exact ⟨wait 3,rfl⟩
  | (true,false) => exact ⟨wait 2,rfl⟩
  | (false,false) => exact ⟨wait 1,rfl⟩

private theorem leave (x : Site) : ∃ w : Path, w.foldl (tickBy across) a = x := by
  match x with
  | (true,true) => exact ⟨[],rfl⟩
  | (false,true) => exact ⟨wait 1,rfl⟩
  | (true,false) => exact ⟨wait 2,rfl⟩
  | (false,false) => exact ⟨wait 3,rfl⟩

private theorem injective (x y : Site) (e : across x = across y) : x = y := by
  have left (u : Site) : across (across (across (across u))) = u := by
    cases u with | mk b d => cases b <;> cases d <;> rfl
  exact (left x).symm.trans ((congrArg (fun v => across (across (across v))) e).trans (left y))

def circle : Base Site Unit where
  step := tickBy across
  see := atA
  go x y := by
    obtain ⟨u,l⟩ := arrive x
    obtain ⟨v,r⟩ := leave y
    exact ⟨u ++ v,by rw [fold,l,r]⟩
  tell x y ne := by
    obtain ⟨w,e⟩ := arrive x
    refine ⟨w,?_⟩
    intro same
    have other := onlyA (x := w.foldl (tickBy across) y) (same.symm.trans (congrArg atA e))
    have inj (u : Path) (l r : Site) (h : u.foldl (tickBy across) l = u.foldl (tickBy across) r) :
        l = r := by
      induction u generalizing l r with
      | nil => exact h
      | cons _ u ih => exact injective _ _ (ih (across l) (across r) h)
    exact ne (inj w _ _ (e.trans other.symm))
  blind := ⟨c,(false,false),(by intro e; cases e),rfl⟩

/-- The extra operation at C replaces a mark there by a mark at a chosen
destination or erases it. Other sites are untouched. -/
def edit (dest : Option Site) (x : Site) (_ : Unit) : Option Site :=
  if x = c then dest else some x

def reflected (dest : Option Site) (x : Site) (u : Unit) : Option Site :=
  (edit dest (swap x) u).map swap

abbrev Moves := Base.Word Unit Unit
def physical (dest : Option Site) (turn : Site → Site) : Option Site → Unit ⊕ Unit → Option Site
  | none,_ => none
  | some x,.inl _ => some (turn x)
  | some x,.inr u => edit dest x u

def observed (dest : Option Site) (turn : Site → Site) (w : Moves) :=
  (w.foldl (physical dest turn) (some (ReturnMap.run turn a 8))).any atA

theorem afterEight (w : Moves) (dest : Option Site) :
    observed dest across w = circle.read (edit dest) a w ∧
    observed dest reverseRing w = circle.read (reflected dest) a w := by
  have sw (x : Site) : swap (swap x) = x := by
    cases x with | mk b d => cases b <;> cases d <;> rfl
  have back (x : Option Site) (u : Unit ⊕ Unit) :
      physical dest reverseRing (x.map swap) u =
      (circle.act (reflected dest) x u).map swap := by
    cases x with
    | none => rfl
    | some x =>
      cases u with
      | inl _ =>
        change some (swap (across (swap (swap x)))) = some (swap (across x))
        rw [sw]
      | inr v =>
        change edit dest (swap x) v = ((edit dest (swap x) v).map swap).map swap
        cases edit dest (swap x) v with
        | none => rfl
        | some z => exact congrArg some (sw z).symm
  have runBack (u : Moves) (x : Option Site) :
      u.foldl (physical dest reverseRing) (x.map swap) =
      (u.foldl (circle.act (reflected dest)) x).map swap := by
    induction u generalizing x with
    | nil => rfl
    | cons op u ih =>
      rw [List.foldl_cons,List.foldl_cons,back]
      exact ih _
  have normal (u : Moves) (x : Option Site) :
      u.foldl (physical dest across) x = u.foldl (circle.act (edit dest)) x := by
    induction u generalizing x with
    | nil => rfl
    | cons op u ih =>
      cases x with
      | none => exact ih _
      | some x => cases op <;> exact ih _
  have see (x : Option Site) : (x.map swap).any atA = x.any atA := by
    cases x with
    | none => rfl
    | some x => cases x with | mk b d => cases b <;> cases d <;> rfl
  constructor
  · unfold observed
    rw [normal]
    rfl
  · change (w.foldl (physical dest reverseRing) ((some a).map swap)).any atA = _
    rw [runBack,see]
    rfl

private theorem solvesAlong {X R : Type} {f g : List X → Bool} {out : R → List X → Bool}
    {c : Session X Bool R} (eq : ∀ x, f x = g x) (ok : Solves out c f []) :
    Solves out c g [] := by
  have e : c.run f [] = c.run g [] := Session.replay (fun p _ => eq p)
  unfold Solves
  dsimp only
  rw [← e]
  exact ⟨fun u => (ok.1 u).trans (eq _),ok.2.transport eq⟩

def Possible (dest : Option Site) :=
  ∃ (R : Type) (out : R → Moves → Bool) (c : Session (Unit ⊕ Unit) Bool R),
    Solves out c (observed dest across) [] ∧ Solves out c (observed dest reverseRing) []

/-- The abstract test is applicable to the concrete, differently wired
worlds at the exact physical point of handoff. -/
theorem translated (dest : Option Site) :
    Possible dest ↔ circle.Learnable a (edit dest) (reflected dest) := by
  constructor
  · rintro ⟨R,out,c,l,r⟩
    exact ⟨R,out,c,solvesAlong (fun w => (afterEight w dest).1) l,
      solvesAlong (fun w => (afterEight w dest).2) r⟩
  · rintro ⟨R,out,c,l,r⟩
    exact ⟨R,out,c,solvesAlong (fun w => (afterEight w dest).1.symm) l,
      solvesAlong (fun w => (afterEight w dest).2.symm) r⟩

/-- All five effects at C. Leaving the marker at C is included. In
that case the two extended behaviours coincide, so the joint prediction
succeeds without learning the orientation. -/
theorem possibleIff (dest : Option Site) : Possible dest ↔ dest.isSome = true := by
  apply (translated dest).trans
  apply (circle.extensionIff a _ _).trans
  cases dest with
  | none =>
    constructor
    · rintro (same | ⟨x,op,y,z,l,r,ne⟩)
      · have eq : (none : Option Site) = some c := same c ()
        cases eq
      · cases op
        match x with
        | (false,true) => cases l
        | (false,false) => cases r
        | (true,true) | (true,false) => cases l; cases r; exact False.elim (ne rfl)
    · intro e; cases e
  | some x =>
    refine ⟨fun _ => rfl,?_⟩
    intro _
    by_cases e : x = c
    · left
      cases e
      intro y op
      cases y with | mk b d => cases b <;> cases d <;> cases op <;> rfl
    · right
      exact ⟨c,(),x,c,rfl,rfl,e⟩

def eraseTest : Moves := [.inl (),.inr (),.inl (),.inl (),.inl ()]
def moveTest : Moves := [.inl (),.inr ()]

/-- Both changes reveal the direction. Only the second one is compatible
with continuing inquiry in *both* worlds. -/
theorem direction :
    observed none across eraseTest = false ∧ observed none reverseRing eraseTest = true ∧
    ¬ Possible none ∧
    observed (some a) across moveTest = true ∧ observed (some a) reverseRing moveTest = false ∧
    Possible (some a) ∧ Opportunity (observed (some a) across) moveTest ∧
      Opportunity (observed (some a) reverseRing) moveTest := by
  refine ⟨rfl,rfl,fun h => Bool.false_ne_true ((possibleIff none).mp h),
    rfl,rfl,(possibleIff _).mpr rfl,?_,?_⟩
  · have point : circle.atEnd (edit (some a)) a moveTest = some a := rfl
    exact (Base.opportunity point).transport (fun w => (afterEight w (some a)).1.symm)
  · have point : circle.atEnd (reflected (some a)) a moveTest = some c := rfl
    exact (Base.opportunity point).transport (fun w => (afterEight w (some a)).2.symm)

theorem originalOperation (turn : Site → Site) (x : Option Site) :
    physical none turn x (.inr ()) = (eraseC (turn,x) ()).2 := by
  cases x with
  | none => rfl
  | some x => cases x with | mk b d => cases b <;> cases d <;> rfl

/-- With the original erasing operation, the marker is really lost on the
forward ring. It cannot come back. The descendants realize the old passive
law at another time scale, including new trials. This does not restore
the original or reproduce its current answer after erasure. -/
theorem remains (order : Alphabet Switch) :
    (∀ v, observed none across (eraseTest ++ v) = false) ∧
    ¬ Opportunity (observed none across) eraseTest ∧
    ∃ child, (retain order.letters 2).run (light across) [] = (wait 8,some child) ∧
      (retain order.letters 2).run (light reverseRing) [] = (wait 8,some child) ∧
      ∀ i, ∃ h, Interval.run order.letters ⟨1,child,none⟩ (time 15 i) = ⟨1+i,h,none⟩ ∧
        (∀ w, sample (stride 3 (i+1)) h w = light across (wait 8 ++ w)) ∧
        Pattern h (rank 3 (i+1)) ∧
        (∀ x, Opportunity (sample (stride 3 (i+1)) h) x) ∧
        Cap (sample (stride 3 (i+1)) h) 4 ∧ ¬ Cap (sample (stride 3 (i+1)) h) 3 ∧
        More (sample (stride 3 (i+1)) h) h := by
  have gone : circle.atEnd (edit none) a eraseTest = none := rfl
  have lost (v : Moves) : observed none across (eraseTest ++ v) = false := by
    rw [(afterEight _ _).1]
    unfold Base.read Base.atEnd
    unfold Base.atEnd at gone
    rw [fold,gone,Base.dead]
    rfl
  obtain ⟨child,l,r,_⟩ := inherited order
  refine ⟨lost,?_,child,l,r,?_⟩
  · intro h
    obtain ⟨x,y,u,q,_⟩ := h.all 1
    obtain ⟨i,j,_,_,ne⟩ := q.varies
    exact ne ((lost i).trans (lost j).symm)
  · have gap : Interval.first (fromWord (light across) [()]) 3 = true := rfl
    exact carries order rfl gap (physicalBound across) (Nat.le_succ 2) l

end Seed.Ring
