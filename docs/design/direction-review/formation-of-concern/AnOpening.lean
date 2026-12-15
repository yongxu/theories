import OrdersOfUse

/- An observable implication of an instrumental explanation. Starting at
    the same date, the two histories differ only by a single use. Both
    can really follow the common prefix of the remaining choices. One
    then has a fresh offer that the side with *more* inventory lacks. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates
open Inquiry

variable {W X : Type}

def clockAfter (tick : W → W) : W → Nat → W
  | w,0 => w
  | w,n+1 => clockAfter tick (tick w) n

def additions : Plan X → List X
  | [] => []
  | a::p => additions p ++ a.toList

variable [DecidableEq X] {tick : W → W} {supply : W → List X → List X}
  {w : W} {more less : List X} {p : Plan X}

abbrev path (tick : W → W) (supply : W → List X → List X)
    (w : W) (h : List X) (p : Plan X) :=
  legal (byStock tick supply) (w,h) h p

/-- Contents of a witness are independently checkable given the supply
    mechanism. No utility or optimality claim in the test itself. -/
def opens (tick : W → W) (supply : W → List X → List X)
    (w : W) (more less : List X) (p : Plan X) :=
  ∃ pre : Plan X, ∃ y rest, p = pre ++ some y::rest ∧
    path tick supply w more pre ∧ path tick supply w less pre ∧
    y ∉ additions pre ++ more ∧ y ∉ additions pre ++ less ∧
    y ∈ supply (clockAfter tick w pre.length) (additions pre ++ more) ∧
    y ∉ supply (clockAfter tick w pre.length) (additions pre ++ less)

theorem firstDifference (incl : ∀ z ∈ less, z ∈ more)
    (ok : path tick supply w more p) (bad : ¬path tick supply w less p) :
    opens tick supply w more less p := by
  induction p generalizing w more less with
  | nil => exact False.elim (bad trivial)
  | cons a p ih =>
    obtain ⟨got,tail⟩ := legal_cons.mp ok
    by_cases smaller : available (free less (supply w less)) a
    · have h : ¬path tick supply (tick w) (a.toList ++ less) p :=
        fun possible => bad (legal_cons.mpr ⟨smaller,possible⟩)
      have keep : ∀ z ∈ (a.toList ++ less), z ∈ a.toList ++ more :=
        fun z e => List.mem_append.mpr ((List.mem_append.mp e).imp_right (incl z))
      obtain ⟨pre,y,rest,eq,big,small,fresh,fresh',off,miss⟩ := ih keep tail h
      refine ⟨a::pre,y,rest,by rw [eq]; rfl,legal_cons.mpr ⟨got,big⟩,
        legal_cons.mpr ⟨smaller,small⟩,?_⟩
      simp only [additions,List.append_assoc,clockAfter]
      exact ⟨fresh,fresh',off,miss⟩
    · cases a with
      | none => exact False.elim (smaller (by simp [available]))
      | some y =>
        have mem : y ∈ free more (supply w more) := got y rfl
        have fresh : y ∉ more := of_decide_eq_true (List.mem_filter.mp mem).2
        have also : y ∉ less := fun h => fresh (incl y h)
        refine ⟨[],y,p,rfl,trivial,trivial,fresh,also,(List.mem_filter.mp mem).1,?_⟩
        intro off
        apply smaller
        intro z e
        obtain rfl := Option.some.inj e
        exact List.mem_filter.mpr ⟨off,decide_eq_true also⟩

omit [DecidableEq X] in
theorem datesOnly (tick : W → W) (supply : W → List X → List X)
    (w : W) (h : List X) (n : Nat) :
    afterWaiting (byStock tick supply) (w,h) n = (clockAfter tick w n,h) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (tick w)

variable {d : Nat → Nat} {u : Option X → Nat} {h : List X} {x : X}

/-- A postponed next take cannot be defended as part of a uniquely
    optimal fixed plan on current stock and autonomous time unless an
    actual later opportunity depends positively on using the item. -/
theorem requiresOpening (early : earlierBetter d) (n : Nat)
    (ok : path tick supply w h (none::(List.replicate n none ++ some x::p)))
    (here : x ∈ free h (supply w h))
    (best : firstPlace d u (byStock tick supply) (w,h) h
      (none::(List.replicate n none ++ some x::p))) :
    u (some x) < u none ∧
      opens tick supply (tick (clockAfter tick w (n+1))) (x::h) h p := by
  have worse := nextIsCostly early (stockForgets tick supply) n p ok here best
  refine ⟨worse,?_⟩
  have e (q : Plan X) : none::(List.replicate n none ++ q) =
      List.replicate (n+1) none ++ q := by
    rw [List.replicate_succ,List.cons_append]
  have failed : ¬ path tick supply w h (none::(List.replicate n none ++ none::p)) := by
    intro works
    have shift := canAdvance (stockForgets tick supply) n p ok here
    have edit := shiftSlot n x p
    exact twoTests early ok here edit.present edit works shift ⟨u,best⟩
  rw [path,e,waitPlan,datesOnly,legal_cons] at ok failed
  apply firstDifference (more := x::h) (less := h) (fun _ e => List.mem_cons_of_mem _ e) ok.2
  exact fun possible => failed ⟨by simp [available],possible⟩

/-- A supply class can be excluded by its monotonicity, without knowing
    the value of any action or the detailed menus on untried branches. -/
theorem noOpening (onlyCloses : ∀ s (a b : List X), (∀ z ∈ b, z ∈ a) →
      ∀ y ∈ supply s a, y ∈ supply s b)
    (incl : ∀ z ∈ less, z ∈ more) :
    ¬opens tick supply w more less p := by
  rintro ⟨pre,y,_,_,_,_,_,_,got,lost⟩
  apply lost
  exact onlyCloses _ _ _ (fun z e =>
    List.mem_append.mpr ((List.mem_append.mp e).imp_right (incl z))) _ got

#print axioms firstDifference
#print axioms requiresOpening
#print axioms noOpening
end OrbitAudit.Stock.Dates
