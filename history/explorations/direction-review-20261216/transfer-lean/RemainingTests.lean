import Occupied

/-!
# An exact recurrence for all adaptive tests on one evolving record
-/
set_option autoImplicit false
namespace RemainingTests

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale AssayMarks LocalRivals SpareFlight BlindTrial Occupied

def ready (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat) :
    Nat → State S → Prop
  | 0,_ => False
  | 1,s => easy x y w s.book (free N lag s.busy)
  | j+2,s =>
    let k := free N lag s.busy
    easy x y w s.book k ∨ spare R o life ∨ low x y w s.book ≤ (k : Int) ∨
      ((read x y s.book).r < k ∧ ready R N lag o life w (j+1) (Occupied.delay s))

theorem achievable (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (yes : ready R N lag o life w j s) : within R N lag o life w s j := by
  induction j generalizing s with
  | zero => rw [ready] at yes; contradiction
  | succ j ih =>
    cases j with
    | zero => exact once hi lo both a c pos lead (by rwa [ready] at yes)
    | succ k =>
      rw [ready] at yes
      rcases yes with e|e|e|⟨room,more⟩
      · exact once hi lo both a c pos lead e
      · exact two hi lo a b pos lead (.inl e)
      · exact two hi lo a b pos lead (.inr e)
      · exact Occupied.extend hi lo b pos lead room (ih lead more)

abbrev Comparison (S : Type u) := List (Reply S) → List (Reply S) → Prop

def collide (view : Comparison S) (N lag : Nat) (o : S) (life w : Nat) (s : State S) (T : Test R j) :=
  ∃ a b, border x y w s.book a b ∧
    view (log N lag o life w (rival x y s.book a) T s)
      (log N lag o life w (rival x y s.book b) T s)

abbrev clash (N lag : Nat) (o : S) (life w : Nat) (s : State S) (T : Test R j) :=
  collide Eq N lag o life w s T

variable {view tailView : Comparison S}

theorem forget {T : Test R j} (refl : ∀ l, view l l) (c : clash N lag o life w s T) :
    collide view N lag o life w s T := by
  obtain ⟨a,b,p,e⟩ := c
  refine ⟨a,b,p,?_⟩
  rw [e]
  exact refl _

theorem spent {v : MovingAssay.Query R} {k : Reply S → Test R j} {a b : Int}
    (pair : border x y w s.book a b)
    (eq : shot N lag o life w s (rival x y s.book a) v.1.val v.2 =
      shot N lag o life w s (rival x y s.book b) v.1.val v.2)
    (gone : s.book.length <
      (shot N lag o life w s (rival x y s.book a) v.1.val v.2).2.book.length) :
    clash N lag o life w s (.ask v k) := by
  refine ⟨a,b,pair,?_⟩
  simp only [log,← eq,List.cons.injEq,true_and]
  exact lost gone

theorem small {v : MovingAssay.Query R} {k : Reply S → Test R j}
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (hard : ¬ easy x y w s.book (free N lag s.busy))
    (few : (free N lag s.busy : Int) < low x y w s.book)
    (contact : touch o life v.1.val)
    (tiny : free N lag s.busy ≤ (read x y s.book).r ∨ v.2 = .invert) :
    clash N lag o life w s (.ask v k) := by
  obtain ⟨a,b,p,e⟩ := collision (o := o) (life := life) pos lead hard v.1.val v.2
  apply spent p e
  have less : (free N lag s.busy : Int) < cut x y w s.book := by
    unfold low at few
    split at few <;> omega
  cases gate : v.2 with
  | invert => exact fullInvert contact less p
  | live => exact smallLive lead contact (tiny.resolve_right (by simp [gate]))
  | off => exact smallOff p.1 contact (tiny.resolve_right (by simp [gate]))

theorem copied {v : MovingAssay.Query R} {k : Reply S → Test R j}
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (hard : ¬ easy x y w s.book (free N lag s.busy))
    (few : (free N lag s.busy : Int) < low x y w s.book)
    (contact : touch o life v.1.val) (advance : (read x y s.book).r < free N lag s.busy)
    (kind : v.2 = .live ∨ v.2 = .off)
    (refl : ∀ l, view l l) (cons : ∀ e u v, tailView u v → view (e::u) (e::v))
    (later : ∀ e, collide tailView N lag o life w (Occupied.delay s) (k e)) :
    collide view N lag o life w s (.ask v k) := by
  have wide : ¬ Narrow w (gap x y s.book) := fun n => hard (.inl n)
  have bounds := room pos lead wide
  have big : 0 < level x y w s.book := by
    unfold low cut at few
    split at few <;> omega
  let a := level x y w s.book
  let e := shot N lag o life w s (rival x y s.book a) v.1.val v.2
  have p := bottom pos lead wide
  have common (b : Int) (val : valid x y s.book b) (good : 0 < b) :
      shot N lag o life w s (rival x y s.book b) v.1.val v.2 = e := by
    unfold e
    rcases kind with h|h
    · rw [h,live,live]
    · rw [h]
      exact off val p.1 good big _
  rcases active (w := w) (N := N) (lag := lag) p.1 big big contact kind with grows|⟨_,same⟩
  · exact forget refl (spent p (common _ p.2.1 (by omega)).symm grows)
  · obtain ⟨i,l,d,eq⟩ := later e
    change border x y w s.book i l at d
    have nz : 0 < i ∧ 0 < l := by rcases d.2.2 with y|y <;> omega
    refine ⟨i,l,d,?_⟩
    have z : e.2 = Occupied.delay s := same
    simp only [log,common i d.1 nz.1,common l d.2.1 nz.2,z]
    exact cons _ _ _ eq

/-- Only the tail comparison matters on the branch where the book
remains. This transports either full equality or a weaker final read. -/
theorem before {T : Test R (j+1)} (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (hard : ¬ easy x y w s.book (free N lag s.busy))
    (few : (free N lag s.busy : Int) < low x y w s.book)
    (closed : ¬ spare R o life)
    (refl : ∀ l, view l l) (cons : ∀ e u v, tailView u v → view (e::u) (e::v))
    (later : (read x y s.book).r < free N lag s.busy →
      ∀ k : Test R j, collide tailView N lag o life w (Occupied.delay s) k) :
    collide view N lag o life w s T := by
  have wide : ¬ Narrow w (gap x y s.book) := fun n => hard (.inl n)
  cases T with
  | stop => exact ⟨_,_,bottom pos lead wide,refl _⟩
  | ask v k =>
    have hit : touch o life v.1.val := by
      apply Classical.byContradiction
      exact fun m => closed ⟨_,v.1.property,m⟩
    by_cases quick : free N lag s.busy ≤ (read x y s.book).r ∨ v.2 = .invert
    · exact forget refl (small pos lead hard few hit quick)
    have good := Nat.lt_of_not_ge (fun e => quick (.inl e))
    have kind : v.2 = .live ∨ v.2 = .off := by
      cases e : v.2 with
      | invert => exact (quick (.inr e)).elim
      | live => exact .inl rfl
      | off => exact .inr rfl
    exact copied pos lead hard few hit good kind refl cons (fun e => later good (k e))

theorem indistinguishable (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (no : ¬ ready R N lag o life w (j+1) s) (T : Test R (j+1)) :
    clash N lag o life w s T := by
  induction j generalizing s with
  | zero =>
    rw [ready] at no
    have wide : ¬ Narrow w (gap x y s.book) := fun n => no (.inl n)
    cases T with
    | stop => exact ⟨_,_,bottom pos lead wide,rfl⟩
    | ask v k =>
      obtain ⟨a,b,p,e⟩ := collision (o := o) (life := life) pos lead no v.1.val v.2
      refine ⟨a,b,p,?_⟩
      simp only [log,e]
      cases k (shot N lag o life w s (rival x y s.book b) v.1.val v.2)
      rfl
  | succ j ih =>
    rw [ready] at no
    have hard : ¬ easy x y w s.book (free N lag s.busy) := fun e => no (.inl e)
    have few : (free N lag s.busy : Int) < low x y w s.book :=
      Int.lt_of_not_ge (fun h => no (.inr (.inr (.inl h))))
    exact before (tailView := Eq) pos lead hard few
      (fun a => no (.inr (.inl a))) (fun _ => rfl)
      (fun e _ _ h => congrArg (List.cons e) h)
      (fun good k => ih (s := Occupied.delay s) lead
        (fun yes => no (.inr (.inr (.inr ⟨good,yes⟩)))) k)

theorem exact (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book) :
    within R N lag o life w s j ↔ ready R N lag o life w j s := by
  refine ⟨?_,achievable hi lo both a b c pos lead⟩
  cases j with
  | zero =>
    rw [frozenZero hi lo pos]
    unfold gap at lead
    omega
  | succ j =>
    rintro ⟨T,ok⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,p,e⟩ := indistinguishable pos lead no T
    exact different hi lo pos lead p (ok _ _ e)

#print axioms achievable
#print axioms forget
#print axioms spent
#print axioms small
#print axioms copied
#print axioms before
#print axioms indistinguishable
#print axioms exact

end RemainingTests
