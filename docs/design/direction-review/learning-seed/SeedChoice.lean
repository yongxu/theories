import SeedWiring
import SeedOnline

/-!
Given a finite list of physically allowed wirings, does any produce more
distinguishable futures while retaining the ability to ask again? The
criterion is supplied. The answer and the next device use the learned book.
-/
namespace Seed

variable {A O : Type} {f g : List A → O} {k : Nat}
    {abc : Alphabet A} {b : Book A O} {menu : List (Wiring A O)} {w : Wiring A O}

def More (f g : List A → O) := ∃ n, Cap f n ∧ ¬ Cap g n
def Eligible (f : List A → O) (w : Wiring A O) :=
  More f (w.join f) ∧ Opportunity (w.join f) []

variable [DecidableEq A] [DecidableEq O]

/-- Two executed copies of the inherited predictor, not calls to the old world. -/
def Book.build (b : Book A O) (abc : Alphabet A) (k : Nat) (w : Wiring A O) :=
  w.join (b.predict abc k)

def Book.successor (b : Book A O) (abc : Alphabet A) (k : Nat) (w : Wiring A O) :=
  record abc (squareBound k) (b.build abc k w)

def Book.prefer (b : Book A O) (abc : Alphabet A) (k : Nat) (w : Wiring A O) : Bool :=
  decide (index abc k (b.predict abc k) < index abc (squareBound k) (b.build abc k w)) &&
    ((b.successor abc k w).propose abc (squareBound k)).isSome

def Book.select (b : Book A O) (abc : Alphabet A) (k : Nat) (menu : List (Wiring A O)) :=
  search (fun w => b.prefer abc k w = true) menu

theorem built (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (w : Wiring A O) (x : List A) : b.build abc k w x = w.join f x :=
  w.sameSource (predict abc cap fit) x

theorem successorFits (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (w : Wiring A O) : Fits (squareBound k) (w.join f) (b.successor abc k w) :=
  fun x h => (recorded _ _ _ x h).trans (built abc cap fit w x)

omit [DecidableEq A] in
private theorem withData (abc : Alphabet A) (cap : Cap f (k+1)) (e : ∀ w, g w = f w)
    (n : Nat) : Cap f n ↔ index abc k g ≤ n :=
  (capCongr e).symm.trans (measured abc (cap.agreeWith e) n)

theorem measuredGain (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (w : Wiring A O) :
    index abc k (b.predict abc k) < index abc (squareBound k) (b.build abc k w) ↔
      More f (w.join f) := by
  have old := withData abc cap (predict abc cap fit)
  have new := withData abc (w.bound abc cap) (built abc cap fit w)
  constructor
  · intro h
    exact ⟨_,(old _).mpr (Nat.le_refl _), fun e => Nat.not_le_of_lt h ((new _).mp e)⟩
  · rintro ⟨n,a,no⟩
    exact Nat.lt_of_le_of_lt ((old n).mp a)
      (Nat.lt_of_not_ge (fun small => no ((new n).mpr small)))

theorem preferIff (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (w : Wiring A O) : b.prefer abc k w = true ↔ Eligible f w := by
  have live := proposalExact (s := []) abc (w.bound abc cap) (successorFits abc cap fit w)
  have andOk {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
    cases x <;> cases y <;> decide
  unfold Book.prefer
  constructor
  · intro h
    obtain ⟨gain,pass⟩ := andOk.mp h
    exact ⟨(measuredGain abc cap fit w).mp (of_decide_eq_true gain), live.mp pass⟩
  · intro h
    exact andOk.mpr ⟨decide_eq_true ((measuredGain abc cap fit w).mpr h.1),live.mpr h.2⟩

/-- Completeness is relative to the supplied menu. -/
theorem selects (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (menu : List (Wiring A O)) :
    (b.select abc k menu).isSome = true ↔ ∃ w, w ∈ menu ∧ Eligible f w := by
  cases e : b.select abc k menu with
  | some w =>
    have a := found e
    exact ⟨fun _ => ⟨w,a.1,(preferIff abc cap fit w).mp a.2⟩,fun _ => rfl⟩
  | none =>
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨w,m,q⟩
    exact False.elim (missed e w m ((preferIff abc cap fit w).mpr q))

theorem selected (cap : Cap f (k+1)) (fit : Fits k f b) (e : b.select abc k menu = some w) :
    w ∈ menu ∧ More f (w.join f) ∧
      (∀ x, b.build abc k w x = w.join f x) ∧
      (∀ n, Works (squareBound k) (w.join f) [] (b.successor abc k w) n) := by
  obtain ⟨m,yes⟩ := found e
  obtain ⟨gain,live⟩ := (preferIff abc cap fit w).mp yes
  exact ⟨m,gain,built abc cap fit w,
    generations (s := []) (w.bound abc cap) (successorFits abc cap fit w) live⟩

/-- The assembled device can be designed after a single irreversible life.
The hypotheses refer to its *reached* condition. No period or counter model. -/
theorem fromLife (abc : Alphabet A) (colours : Alphabet O) (cap : Cap f (k+1))
    (menu : List (Wiring A O)) :
    let t := (learn abc colours k).run f []
    let g := fromWord f t.1
    ((t.2.select abc k menu).isSome = true ↔ ∃ w, w ∈ menu ∧ Eligible g w) ∧
    ∀ w, t.2.select abc k menu = some w →
      More g (w.join g) ∧ (∀ x, t.2.build abc k w x = w.join g x) ∧
        ∀ n, Works (squareBound k) (w.join g) [] (t.2.successor abc k w) n := by
  have fit := learned abc colours cap
  exact ⟨selects abc (cap.after _) fit menu,fun _ e => (selected (cap.after _) fit e).2⟩

end Seed
