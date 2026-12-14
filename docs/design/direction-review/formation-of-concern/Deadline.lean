import Feedback

/-! Two physical return paths per origin on a common graph. The unobserved
    assignment is fixed through all trials. The test deadline belongs to
    the examiner and never enters the recording law or the policy input. -/
set_option autoImplicit false
namespace Concern.Reaction.Window.Feedback
open OldUse
universe u
variable {S : Type u} {edge : S → S → Prop} {o x y : S}
  {f s d life n lag w : Nat}

structure Routes (edge : S → S → Prop) (o x y : S) (f s : Nat) where
  away : S
  miss : away ≠ o
  xa : edge x away
  ya : edge y away
  xo : edge x o
  yo : edge y o
  xf : Walk edge x o f
  xs : Walk edge x o s
  yf : Walk edge y o f
  ys : Walk edge y o s

def returning {l : Nat} (out : edge x o) (way : Walk edge x o l) : Trip edge x :=
  ⟨o,1,.step (.stay _) out,fun i j => edge j i,l,retrace way⟩

/-- Choosing true sends the first probe to the outlet and the second
    elsewhere. Either choice can obtain the faster return. -/
def trial (p : Routes edge o x y f s) : Bool → Bool → Round edge x y
  | true, true   => ⟨returning p.xo p.xf,hop p.ya⟩
  | true, false  => ⟨hop p.xa,returning p.yo p.ys⟩
  | false, true  => ⟨returning p.xo p.xs,hop p.ya⟩
  | false, false => ⟨hop p.xa,returning p.yo p.yf⟩

def arrives (o : S) (d : Nat) (t : Trip edge x) :=
  t.stop = o ∧ ∃ j, Back t.back o d x t.ticks j ∧ 0 < j

def inTime (o : S) (d : Nat) (r : Round edge x y) :=
  arrives o d r.first ∨ arrives o d r.second

variable (p : Routes edge o x y f s)

theorem arrives_iff (t : Trip edge x) : arrives o d t ↔ t.stop = o ∧ t.ticks < d := by
  by_cases hit : t.stop = o
  · have walk := t.home
    rw [hit] at walk
    unfold arrives
    rw [contact_iff walk]
  · simp [arrives,hit]

theorem outcome (early : f < d) (late : d ≤ s) (b a : Bool) :
    inTime o d (trial p b a) ↔ a = b := by
  cases b <;> cases a <;>
    simp [inTime,arrives_iff,trial,returning,hop,p.miss,early,Nat.not_lt.mpr late]

variable [DecidableEq S]

/-- A common deterministic rule after k trials. No menu of candidate
    rules, memory bound or fixed action schedule is imposed. -/
def canMeet (p : Routes edge o x y f s) (n lag life w d k : Nat) :=
  ∃ choose : Policy Bool S, ∀ b,
    let hist := run n lag o life w (fun _ => trial p b) choose k
    inTime o d (trial p b (choose hist))

omit [DecidableEq S] in
theorem blind (same : f < life ↔ s < life) (a : Bool) :
    SameInput o life (trial p true a) (trial p false a) := by
  cases a <;> simp [SameInput,trial,returning,hop,timely,p.miss,same]

theorem necessary (early : f < d) (late : d ≤ s) {k : Nat}
    (works : canMeet p n lag life w d k) : f < life ∧ life ≤ s ∧ 0 < k := by
  obtain ⟨choose,ok⟩ := works
  have yes := (outcome p early late true _).mp (ok true)
  have no := (outcome p early late false _).mp (ok false)
  have apart : run n lag o life w (fun _ => trial p true) choose k ≠
               run n lag o life w (fun _ => trial p false) choose k := by
    intro eq
    rw [eq,no] at yes
    contradiction
  have split : ¬ (f < life ↔ s < life) := by
    intro same
    exact apart (indistinguishable (fun _ => blind p same _) k)
  have live : k ≠ 0 := by
    intro empty
    subst k
    exact apart rfl
  omega

def probe : Policy Bool S
  | [] => true
  | (_,st)::_ => !st.book.isEmpty

theorem one_suffices (gain : 0 < w) (early : f < d) (late : d ≤ s)
    (sees : f < life) (expires : life ≤ s) (n lag : Nat) :
    canMeet p n lag life w d 1 := by
  refine ⟨probe,?_⟩
  intro b
  apply (outcome p early late b _).2
  change (!(tick n lag o life w ⟨[],[]⟩ (trial p b true)).book.isEmpty) = b
  have hit : (trial p b true).first.stop = o := by cases b <;> rfl
  have miss : (trial p b true).second.stop ≠ o := by cases b <;> exact p.miss
  rw [first_book gain hit miss]
  cases b <;> simp [trial,returning,sees,Nat.not_lt.mpr expires]

/-- In the blind regime where both trips are on time, changing the
    action still changes the actual record in either world. -/
theorem responsive (ne : x ≠ y) (gain : 0 < w) (short : f < life) (long : s < life)
    (n lag : Nat) (b : Bool) :
    (tick n lag o life w ⟨[],[]⟩ (trial p b true)).book ≠
      (tick n lag o life w ⟨[],[]⟩ (trial p b false)).book := by
  have hit : (trial p b true).first.stop = o := by cases b <;> rfl
  have miss : (trial p b true).second.stop ≠ o := by cases b <;> exact p.miss
  have fast : (trial p b true).first.ticks < life := by cases b <;> assumption
  have other : (trial p b false).first.stop ≠ o := by cases b <;> exact p.miss
  rw [first_book gain hit miss,if_pos fast]
  simp only [tick,post,capture,save,timely,other,false_and,and_false,if_false]
  split <;> simp [ne]

/-- For any capacity or recovery delay, either a single trial gives
    enough information or no finite number of adaptive trials suffices. -/
theorem deadline_iff (gain : 0 < w) (early : f < d) (late : d ≤ s) (n lag life : Nat) :
    (∃ k, canMeet p n lag life w d k) ↔ f < life ∧ life ≤ s := by
  constructor
  · rintro ⟨k,works⟩
    have need := necessary p early late works
    exact ⟨need.1,need.2.1⟩
  · rintro ⟨one,two⟩
    exact ⟨1,one_suffices p gain early late one two n lag⟩

end Concern.Reaction.Window.Feedback
