import Reachable

/-!
# Loss of possibilities in a bare one-step relation

No action, scheduler, observer, utility, event label or acyclicity.
A persistent question is one whose truth survives every extension.
The possibility of satisfying it can disappear. Its desirability is
a different issue.
-/

namespace Possibility

open Intrinsic Intrinsic.System

universe u v
variable {S : Type u} {E : Type v} (D : System S)

def Persistent (p : S → Prop) := ∀ ⦃s t⦄, D.Reach s t → p s → p t

def May (x : S) (p : S → Prop) := ∃ t, D.Reach x t ∧ p t

/-- Every possible continuation of x can still be joined from y. -/
def Keeps (x y : S) := ∀ t, D.Reach x t → D.Bounded y t

theorem keepsIff (x y : S) :
    Keeps D x y ↔ ∀ p, Persistent D p → May D x p → May D y p := by
  constructor
  · rintro h p stable ⟨t,xt,pt⟩
    obtain ⟨u,yu,tu⟩ := h t xt
    exact ⟨u,yu,stable tu pt⟩
  · intro h t xt
    exact h (D.Reach t) (fun _ _ r tr => tr.trans r) ⟨t,xt,.refl _⟩

variable (a : E → S)

/-- Reach all listed conditions together. There is one common future,
not a separately chosen continuation per entry. -/
def Can (x : S) (xs : List E) :=
  ∃ t, D.Reach x t ∧ ∀ e ∈ xs, D.Reach (a e) t

def Checks (x : S) (xs : List E) (k : Nat) :=
  ∀ us : List E, us ⊆ xs → us.length ≤ k → Can D a x us

/-- A Helly bound for the sets of descendants of the given origins. -/
def Helly (k : Nat) := ∀ xs, Checks D a D.root xs k → Can D a D.root xs

/-- If a previously possible combination is lost across a step, is
checking combinations of size at most k sufficient to detect this? -/
def Detects (k : Nat) :=
  ∀ ⦃x y⦄, D.Reach D.root x → D.step x y → ∀ xs, Can D a x xs →
    Checks D a y xs k → Can D a y xs

/-- Every active state is specified up to future reachability by some
finite list of origins. Below we derive this basis twice. -/
structure Basis : Prop where
  active : ∀ e, D.Reach D.root (a e)
  describe : ∀ x, D.Reach D.root x → ∃ xs : List E, ∀ t,
    D.Reach x t ↔ ∀ e ∈ xs, D.Reach (a e) t

variable {D a} {k : Nat} {x y : S} {xs : List E}

theorem earlier (xy : D.Reach x y) (later : Can D a y xs) : Can D a x xs :=
  let ⟨t,yt,h⟩ := later
  ⟨t,xy.trans yt,h⟩

theorem along (det : Detects D a k) (start : D.Reach D.root x)
    (xy : D.Reach x y) (old : Can D a x xs) (small : Checks D a y xs k) :
    Can D a y xs := by
  induction xy with
  | refl => exact old
  | tail h step ih =>
    apply det (start.trans h) step _ _ small
    exact ih (fun us sub len => earlier (.ofStep step) (small us sub len))

/-- Any one-step detector already bounds the arity of *all* joint
incompatibilities at the root. No basis or order laws in this direction. -/
theorem fromDetection (det : Detects D a k) (active : ∀ e, D.Reach D.root (a e)) :
    Helly D a (k+1) := by
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨_,.refl _,fun _ h => nomatch h⟩
  | cons e xs ih =>
    intro all
    have rest := ih (fun us sub h => all us (fun _ mem => .tail _ (sub mem)) h)
    have small : Checks D a (a e) xs k := by
      intro us sub len
      have inc : e :: us ⊆ e :: xs := by
        intro f hf
        cases hf with
        | head => exact .head _
        | tail _ h => exact .tail _ (sub h)
      obtain ⟨t,_,yes⟩ := all (e::us) inc (Nat.succ_le_succ len)
      exact ⟨t,yes e (.head _),fun f mem => yes f (.tail _ mem)⟩
    obtain ⟨t,et,other⟩ := along det (.refl _) (active e) rest small
    refine ⟨t,(active e).trans et,?_⟩
    intro f mem
    cases mem with
    | head => exact et
    | tail _ h => exact other f h

/-- Split an arbitrary short list drawn from two lists. If some
entry comes from the first, its remaining demands on the second
can be covered with strictly fewer entries. No decidable equality. -/
private theorem piece (left right : List E) {e : E} (h : e ∈ left ++ right) :
    e ∈ left ∨ e ∈ right := by
  induction left with
  | nil => exact .inr h
  | cons f tail ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ mem => exact (ih mem).imp_left (fun h => .tail _ h)

private theorem splitList {left right us : List E} (h : us ⊆ left ++ right) :
    us ⊆ right ∨ ∃ vs : List E, vs ⊆ right ∧ vs.length < us.length ∧
      ∀ e ∈ us, e ∈ left ∨ e ∈ vs := by
  induction us with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons e us ih =>
    have head := piece left right (h (List.Mem.head us))
    rcases ih (fun _ m => h (.tail e m)) with sub | ⟨vs,inc,len,cover⟩
    · rcases head with l | r
      · refine .inr ⟨us,sub,Nat.lt_succ_self _,?_⟩
        intro f hf
        cases hf with
        | head => exact .inl l
        | tail _ m => exact .inr m
      · left
        intro f hf
        cases hf with
        | head => exact r
        | tail _ m => exact sub m
    · right
      rcases head with l | r
      · refine ⟨vs,inc,Nat.lt_succ_of_lt len,?_⟩
        intro f hf
        cases hf with
        | head => exact .inl l
        | tail _ m => exact cover f m
      · refine ⟨e::vs,?_,Nat.succ_lt_succ len,?_⟩
        · intro f hf
          cases hf with
          | head => exact r
          | tail _ m => exact inc m
        · intro f hf
          cases hf with
          | head => exact .inr (.head _)
          | tail _ m => exact (cover f m).imp_right (fun h => .tail _ h)

/-- The whole-state test costs exactly one extra place compared with
detecting a loss after a step. This is an equivalence at every k. -/
theorem detectsIff (basis : Basis D a) : Detects D a k ↔ Helly D a (k+1) := by
  refine ⟨fun det => fromDetection det basis.active,?_⟩
  intro helly x y start step xs old checks
  have ry := start.tail step
  obtain ⟨ys,describe⟩ := basis.describe y ry
  have small : Checks D a D.root (ys ++ xs) (k+1) := by
    intro us h len
    rcases splitList h with sub | ⟨vs,inc,lt,cover⟩
    · obtain ⟨t,xt,possible⟩ := old
      exact ⟨t,start.trans xt,fun e m => possible e (sub m)⟩
    · obtain ⟨t,yt,possible⟩ := checks vs inc (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt len))
      exact ⟨t,ry.trans yt,fun e m =>
        (cover e m).elim ((describe t).mp yt e) (possible e)⟩
  obtain ⟨t,_,all⟩ := helly _ small
  exact ⟨t,(describe t).mpr (fun e m => all e (List.mem_append_left xs m)),
    fun e m => all e (List.mem_append_right ys m)⟩

/-- No structural hypotheses on the original relation. Every actual
state can itself serve as an origin, including in systems with cycles. -/
theorem raw (D : System S) : Basis D (fun e : D.Active => e.val) := by
  refine ⟨fun e => e.property,?_⟩
  intro t start
  refine ⟨[⟨t,start⟩],fun u => ⟨?_,fun h => h _ (.head _)⟩⟩
  intro reach e mem
  cases mem with
  | head => exact reach
  | tail _ h => nomatch h

theorem rawIff (D : System S) (k : Nat) :
    Detects D (fun e : D.Active => e.val) k ↔ Helly D (fun e : D.Active => e.val) (k+1) :=
  detectsIff (raw D)

/-- The finite tests suffice for every persistent possibility, even
one not named in the original basis. -/
theorem keepsTests (basis : Basis D a) (start : D.Reach D.root x) :
    Keeps D x y ↔ ∀ us, Can D a x us → Can D a y us := by
  constructor
  · rintro h us ⟨t,xt,test⟩
    obtain ⟨u,yu,tu⟩ := h t xt
    exact ⟨u,yu,fun e m => (test e m).trans tu⟩
  · intro h t xt
    obtain ⟨us,describe⟩ := basis.describe t (start.trans xt)
    obtain ⟨u,yu,ok⟩ := h us ⟨t,xt,(describe _).mp (.refl t)⟩
    exact ⟨u,yu,(describe _).mpr ok⟩

theorem keepsShort (basis : Basis D a) (helly : Helly D a (k+1))
    (start : D.Reach D.root x) (xy : D.Reach x y) :
    Keeps D x y ↔ ∀ us : List E, us.length ≤ k → Can D a x us → Can D a y us := by
  apply (keepsTests basis start).trans
  refine ⟨fun all us _ => all us,?_⟩
  intro small us ok
  apply along ((detectsIff basis).mpr helly) start xy ok
  intro vs sub len
  obtain ⟨t,xt,hit⟩ := ok
  exact small vs len ⟨t,xt,fun e m => hit e (sub m)⟩

/-- A hidden cost in a loss test would be asking about the entire
old group. At any reachable source the original k+1 bound still
decides this premise. The post-step test of a known group needs k. -/
theorem atSource (det : Detects D a k) (active : ∀ e, D.Reach D.root (a e))
    (start : D.Reach D.root x) (xs : List E) :
    Can D a x xs ↔ Checks D a x xs (k+1) := by
  constructor
  · rintro ⟨t,xt,hit⟩ us sub _
    exact ⟨t,xt,fun e m => hit e (sub m)⟩
  · intro short
    have old := fromDetection det active xs
      (fun us sub len => earlier start (short us sub len))
    exact along det (.refl _) start old (fun us sub len =>
      short us sub (Nat.le_succ_of_le len))

#print axioms keepsIff
#print axioms earlier
#print axioms along
#print axioms fromDetection
#print axioms detectsIff
#print axioms raw
#print axioms rawIff
#print axioms keepsTests
#print axioms keepsShort
#print axioms atSource

end Possibility
