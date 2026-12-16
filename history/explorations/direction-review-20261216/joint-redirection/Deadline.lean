import Hearing
import Access

/-!
One clock, two uses of time. Up to the decision, a contact may pass
evidence. Once a quorum acts, the remaining time is used to change a
learned response. Each contact, re-pairing or addition costs one slot
in this serial model. The roster check is immediate and stable. A
fixed local rule sees its current messages only. The first authorization
is acted on, so there is no obligation to revoke the signal later.
-/
set_option autoImplicit false
namespace JointDecision.Deadline

universe u v w
variable {I : Type u} {E : Type v} {S : Type w} {D : Intrinsic.System S}
  {a : E → S} {x y : S}

abbrev Poll (I : Type u) (E : Type v) := I → (E → Prop) → Prop

def fires (v : I → E → Prop) (ms : List (I → Prop)) (g : Team I → Prop)
    (vote : Poll I E) (r : E → Prop) (t : Nat) :=
  g (fun i => vote i (pool (fun j => read v j r) (ms.take t) i))

def works (v : I → E → Prop) (ms : List (I → Prop)) (g : Team I → Prop)
    (issue : (E → Prop) → Prop) (can : Nat → Prop) (due : Nat) (vote : Poll I E) :=
  (∀ r t, t ≤ due → fires v ms g vote r t → issue r) ∧
  ∀ r, issue r → ∃ t, t ≤ due ∧ fires v ms g vote r t ∧ can (due-t)

def inTime (v : I → E → Prop) (ms : List (I → Prop)) (g : Team I → Prop)
    (issue : (E → Prop) → Prop) (can : Nat → Prop) (due : Nat) :=
  ∃ vote, works v ms g issue can due vote

def firstAt (signal : Nat → Prop) (t : Nat) := signal t ∧ ∀ a, signal a → t ≤ a

theorem firstHit {signal : Nat → Prop} {t : Nat} (h : signal t) :
    ∃ j, firstAt signal j := by
  by_cases first : ∀ a, signal a → t ≤ a
  · exact ⟨t,h,first⟩
  · have smaller : ∃ a, signal a ∧ a < t := Classical.byContradiction fun no =>
      first (fun a yes => Nat.le_of_not_gt (fun lt => no ⟨a,yes,lt⟩))
    obtain ⟨a,yes,lt⟩ := smaller
    exact firstHit yes
termination_by t

theorem firstLaunch {v : I → E → Prop} {ms : List (I → Prop)} {g : Team I → Prop}
    {issue : (E → Prop) → Prop} {can : Nat → Prop} {cost due : Nat} {vote : Poll I E}
    (price : ∀ k, can k ↔ cost ≤ k) (ok : works v ms g issue can due vote)
    {r : E → Prop} (yes : issue r) :
    ∃ t, firstAt (fires v ms g vote r) t ∧ t ≤ due ∧ can (due-t) := by
  obtain ⟨a,le,hit,time⟩ := ok.2 r yes
  obtain ⟨t,first⟩ := firstHit hit
  have ha := first.2 a hit
  exact ⟨t,first,Nat.le_trans ha le,(price _).mpr
    (Nat.le_trans ((price _).mp time) (Nat.sub_le_sub_left ha due))⟩

theorem persists (v : I → E → Prop) (ms : List (I → Prop)) (i : I) (e : E)
    {t d : Nat} (le : t ≤ d) (h : pool v (ms.take t) i e) : pool v (ms.take d) i e := by
  have aux (u : I → E → Prop) (ls : List (I → Prop)) :
      u i e → pool u ls i e := by
    induction ls generalizing u with
    | nil => exact id
    | cons m ls ih => exact fun here => ih (exchange u m) (.inl here)
  have eq := List.take_append_drop t (ms.take d)
  rw [List.take_take, Nat.min_eq_left le] at eq
  rw [← eq, pool, List.foldl_append]
  exact aux _ _ h

/-- No advantage from multiple attempts over one appropriately timed
attempt *for one minimal conflict*, a fixed increasing gate and records
which only grow. The lower bound uses the all-on case and each deletion. -/
theorem lastChance (h : Critical D a x y)
    (v : I → E → Prop) (ms : List (I → Prop)) {g : Team I → Prop}
    (mono : Increasing g)
    {can : Nat → Prop} {cost : Nat} (price : ∀ k, can k ↔ cost ≤ k) (due : Nat) :
    inTime v ms g (loss D a x y) can due ↔
      cost ≤ due ∧ ∃ C, Covers (pool v (ms.take (due-cost))) (fun _ : Unit => g) C := by
  rw [show loss D a x y = full from funext fun q => propext (h.lossIff q)]
  constructor
  · rintro ⟨vote, safe, complete⟩
    obtain ⟨t,le,yes,time⟩ := complete (fun _ => True) (fun _ => trivial)
    have enough := (price _).mp time
    have one : Exact (read (pool v (ms.take t))) (fun _ (_ : Unit) => g) full vote := by
      intro r _
      have eq (q : E → Prop) : fires v ms g vote q t ↔
          g (fun i => vote i (read (pool v (ms.take t)) i q)) := by
        rw [fires,actualRead]
      refine ⟨fun fire => safe _ t le ((eq _).mpr fire), fun all => ?_⟩
      have same : r = fun _ => True := funext fun i => propext ⟨fun _ => trivial,fun _ => all i⟩
      rw [same]
      exact (eq _).mp yes
    obtain ⟨C,cover⟩ := (coverIff (fun _ => mono)).mp ⟨_, one⟩
    exact ⟨by omega,C,moreEvidence (fun i e => persists v ms i e (by omega))
      (fun _ => mono) cover⟩
  · rintro ⟨le,C,cover⟩
    let vote := submit (pool v (ms.take (due-cost))) C
    have atTime (r : E → Prop) : fires v ms g vote r (due-cost) ↔ full r := by
      simp only [fires,vote,actualRead]
      exact implements (fun _ => mono) cover r ()
    refine ⟨vote,?_,fun r yes => ⟨due-cost, Nat.sub_le .., (atTime r).mpr yes,
      (price _).mpr (by omega)⟩⟩
    intro r t _ fire e
    apply Classical.byContradiction
    intro missing
    apply cover.2 e ()
    rw [fires,actualRead] at fire
    exact mono (fun _ yes => ⟨yes.1,fun seen => missing (yes.2 e seen).2⟩) fire

end JointDecision.Deadline
