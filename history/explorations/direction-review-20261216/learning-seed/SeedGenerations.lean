import SeedChoice
import SeedStream

/-!
The recursive process. At each stage an initially uninformed learner gets the
current interface and capacity bound. It follows just one trajectory of the
actual device. The endpoint book alone is used to select and build. The next
learner encounters the output of that build. If the test refuses, there is
no child. Neither a period, a type of device, nor a winning wiring is an
argument of the learner.
-/
namespace Seed

variable {A O : Type} {f g : List A → O} {s : List A} {k : Nat}

theorem Opportunity.transport (h : Opportunity f s) (e : ∀ x, f x = g x) :
    Opportunity g s := by
  have keep {x y} (p : Reach f x y) : Reach g x y := by
    obtain ⟨w,u⟩ := p
    exact ⟨w,fun v => (e _).symm.trans ((u v).trans (e _))⟩
  obtain ⟨x,y,a,q⟩ := h
  exact ⟨x,y,a,⟨⟨keep q.left,keep q.right,(e x).symm.trans (q.hidden.trans (e y)),
    fun yes => q.apart ((e _).trans (yes.trans (e _).symm))⟩,
    keep q.across,keep q.back⟩⟩

theorem Opportunity.after {p : List A} (h : Opportunity f (s ++ p)) :
    Opportunity (fromWord f s) p := by
  obtain ⟨x,y,a,q⟩ := h
  obtain ⟨l,el⟩ := q.left
  obtain ⟨r,er⟩ := q.right
  have n := q.replace el er
  have back {l r : List A} (u : Reach f (s ++ p ++ l ++ [a]) (s ++ p ++ r)) :
      Reach (fromWord f s) (p ++ l ++ [a]) (p ++ r) := by
    obtain ⟨w,e⟩ := u
    refine ⟨w,(fromSame f s _ _).mpr ?_⟩
    rw [← assoc,← assoc,← assoc,← assoc]
    exact e
  refine ⟨p ++ l,p ++ r,a,⟨⟨Reach.via _ p l,Reach.via _ p r,?_,?_⟩,
    back n.across,back n.back⟩⟩
  · unfold fromWord
    rw [← assoc,← assoc]
    exact n.hidden
  · unfold fromWord
    rw [← assoc,← assoc,← assoc,← assoc]
    exact n.apart

structure Device (A O : Type) where
  depth : Nat
  law : List A → O

def Device.Valid (d : Device A O) := Cap d.law (d.depth+1)

variable [DecidableEq A] [DecidableEq O] {d c : Device A O} {abc : Alphabet A}
    {values : Alphabet O} {menu : List (Wiring A O)}

def Device.study (d : Device A O) (abc : Alphabet A) (values : Alphabet O) :=
  (learn abc values d.depth).run d.law []

def Device.reached (d : Device A O) (abc : Alphabet A) (values : Alphabet O) :=
  fromWord d.law (d.study abc values).1

def Device.replace (d : Device A O) (abc : Alphabet A) (values : Alphabet O)
    (menu : List (Wiring A O)) : Option (Device A O) :=
  let b := (d.study abc values).2
  (b.select abc d.depth menu).map fun chosen =>
    ⟨squareBound d.depth, b.build abc d.depth chosen⟩

/-- The menu is an exogenous resource, supplied anew at each generation. -/
def generationsOf (abc : Alphabet A) (values : Alphabet O)
    (menus : Nat → List (Wiring A O)) (d : Device A O) : Nat → Option (Device A O)
  | 0 => some d
  | i+1 => (generationsOf abc values menus d i).bind fun now =>
    now.replace abc values (menus i)

theorem Device.outcome (h : d.Valid) (abc : Alphabet A) (values : Alphabet O)
    (menu : List (Wiring A O)) :
    (d.replace abc values menu).isSome = true ↔
      ∃ w, w ∈ menu ∧ Eligible (d.reached abc values) w := by
  have q := (fromLife abc values h menu).1
  unfold Device.replace
  dsimp only
  change ((d.study abc values).2.select abc d.depth menu).isSome = true ↔ _ at q
  cases e : (d.study abc values).2.select abc d.depth menu <;> rw [e] at q <;> exact q

theorem Device.next (h : d.Valid) (e : d.replace abc values menu = some c) :
    c.Valid ∧ Opportunity c.law [] ∧ More (d.reached abc values) c.law ∧
      ∃ w, w ∈ menu ∧ ∀ x, c.law x = w.join (d.reached abc values) x := by
  let b := (d.study abc values).2
  let g := d.reached abc values
  have cap : Cap g (d.depth+1) := Cap.after h _
  have fit : Fits d.depth g b := learned abc values h
  unfold Device.replace at e
  dsimp only at e
  cases q : (d.study abc values).2.select abc d.depth menu with
  | none => rw [q] at e; cases e
  | some w =>
    rw [q] at e
    cases e
    obtain ⟨m,more,built,_⟩ := selected cap fit q
    have live := ((preferIff abc cap fit w).mp (found q).2).2
    obtain ⟨n,old,ne⟩ := more
    exact ⟨(w.bound abc cap).agreeWith built,live.transport (fun x => (built x).symm),
      ⟨n,old,fun smaller => ne ((capCongr built).mp smaller)⟩,w,m,built⟩

theorem validity (h : d.Valid) {menus : Nat → List (Wiring A O)} {i : Nat}
    (e : generationsOf abc values menus d i = some c) : c.Valid := by
  induction i generalizing c with
  | zero => cases e; exact h
  | succ n ih =>
    rw [generationsOf] at e
    cases q : generationsOf abc values menus d n with
    | none => rw [q] at e; cases e
    | some p =>
      rw [q] at e
      exact (Device.next (ih q) (abc := abc) (values := values) (menu := menus n) e).1

end Seed
