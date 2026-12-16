import NextQuestion

/-! A rival always starts the next inscription on a fresh surface.
The public test includes every work-port reading, without a view
of the two surfaces or of the time between episodes. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts

def fresh (p : Pages) (h : H) : Pages :=
  let out := pass p h
  ⟨out.previous, []⟩

theorem fresh_counts (p : Pages) (h : H) :
    counts (fresh p h) = (size p.next + size h, 0) := by
  have e := congrArg Prod.fst (handoff p h)
  exact Prod.ext e (show size [] = 0 by rfl)

/-- Both policies respond to each input from their own current state.
The quantifier in agreeOn includes intermediate work readings. -/
def sameReports (d : Nat) (p q : Pages) : List H → Prop
  | [] => True
  | h :: tail => agreeOn p q h ∧ sameReports d (rest p h d) (fresh q h) tail

theorem rest_fields (p : Pages) (h : H) (d : Nat) :
    size (rest p h d).previous = size p.next + size h ∧
    size (rest p h d).next = size p.previous - (size h + d) :=
  Prod.mk.injEq .. ▸ rest_counts p h d

theorem new_fields (p : Pages) (h : H) :
    size (fresh p h).previous = size p.next + size h ∧
    size (fresh p h).next = 0 :=
  Prod.mk.injEq .. ▸ fresh_counts p h

/-- Two transitions are needed to bring residue into the reference,
and a further work episode to use it. The first three always agree. -/
theorem three (d : Nat) (u v x : H) : sameReports d blank blank [u,v,x] := by
  simp only [sameReports,legible,(rest_fields ..).1,(rest_fields ..).2,
    (new_fields ..).1,(new_fields ..).2,show size blank.previous = 0 by rfl]
  simp

/-- All four-input tests, including equal, zero and decreasing sizes. -/
theorem fourth (d : Nat) (u v x y : H) :
    sameReports d blank blank [u,v,x,y] ↔
      size u ≤ size v + d ∨ size y ≤ size x + 1 := by
  have pre := three d u v x
  simp only [sameReports] at pre ⊢
  simp only [pre.1,pre.2.1,pre.2.2.1,true_and,and_true]
  rw [legible]
  simp only [(rest_fields ..).1,(rest_fields ..).2,(new_fields ..).1,(new_fields ..).2,
    show size blank.next = 0 by rfl]
  omega

/-- The experimenter may choose an arbitrary set of inputs. If there
is any distinguishing word, two inputs used in order u,v,v,u suffice. -/
theorem menu_iff (d : Nat) (M : H → Prop) :
    (∀ w, (∀ h ∈ w, M h) → sameReports d blank blank w) ↔
      ∀ u v, M u → M v → size u ≤ size v + max 1 d := by
  constructor
  · intro all u v a b
    have e := (fourth d u v v u).mp (all _ (by
      intro z m; simp at m; rcases m with rfl|rfl|rfl <;> assumption))
    omega
  · intro width w
    -- When d ≥ 1 every admissible transition clears the old surface.
    -- When d = 0, an uncleared one may outlive every admissible test.
    have run (p q : Pages) (last : H) (hl : M last)
        (large : size last ≤ size p.previous)
        (ref : size q.previous = size last)
        (empty : size q.next = 0)
        (clean : d ≠ 0 → size p.previous = size last ∧ size p.next = 0)
        (us : List H) (ok : ∀ h ∈ us, M h) : sameReports d p q us := by
      induction us generalizing p q last with
      | nil => trivial
      | cons h tail ih =>
        have cur := ok h (by simp)
        have la := width last h hl cur
        have lb := width h last cur hl
        have a := rest_fields p h d
        have b := new_fields q h
        refine ⟨(legible ..).mpr ?_, ih _ _ h cur (by omega) (by omega) b.2 ?_
          (fun u m => ok _ (List.mem_cons_of_mem _ m))⟩
        · by_cases z : d = 0
          · omega
          · have := clean z; omega
        · intro z
          have := clean z
          omega
    intro ok
    cases w with
    | nil => trivial
    | cons h w =>
      have a := rest_fields blank h d
      have b := new_fields blank h
      have : size blank.next = 0 := rfl
      have : size blank.previous = 0 := rfl
      exact ⟨fun _ => rfl, run _ _ h (ok _ (by simp)) (by omega) (by omega) b.2
        (by intros; omega) _ (fun u m => ok _ (List.mem_cons_of_mem _ m))⟩

def inRange (a b : Nat) (h : H) := a ≤ size h ∧ size h ≤ b

theorem range_iff (a b d : Nat) :
    (∀ w, (∀ h ∈ w, inRange a b h) → sameReports d blank blank w) ↔ b ≤ a + max 1 d := by
  rw [menu_iff]
  unfold inRange
  constructor
  · intro e
    obtain ⟨u,hu⟩ := sizes b
    obtain ⟨v,hv⟩ := sizes a
    by_cases le : a ≤ b
    · have := e u v (by omega) (by omega)
      omega
    · omega
  · intros; omega

private theorem carry_pair (p : Pages) (h : H)
    (live : size h ≤ size p.previous) :
    counts (pass (pass p h) h) = counts p := by
  have e := handoff p h
  simp only [counts,Prod.mk.injEq] at e
  rw [handoff,e.1,e.2]
  unfold counts
  rw [Prod.mk.injEq]
  omega

private theorem pairs (p : Pages) (h : H) (k : Nat)
    (live : size h ≤ size p.previous) :
    counts ((List.replicate (2*k) h).foldl pass p) = counts p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, List.replicate_succ,List.replicate_succ,
      List.foldl_cons,List.foldl_cons]
    have e := carry_pair p h live
    have le : size h ≤ size (pass (pass p h) h).previous := by
      rw [show size (pass (pass p h) h).previous = size p.previous from congrArg Prod.fst e]
      exact live
    exact (ih _ le).trans e

private theorem fresh_run (q : Pages) (h : H) (k : Nat) (zero : size q.next = 0) :
    counts ((List.replicate (k+1) h).foldl fresh q) = (size h,0) := by
  induction k generalizing q with
  | zero => simp [fresh_counts,zero]
  | succ k ih =>
    rw [List.replicate_succ,List.foldl_cons]
    exact ih _ rfl

/-- A whole identical public record from blank. For any k the first
disagreement comes in the last episode. Only one unit of residue
was needed. The inputs witnessing the split can all be nonempty. -/
theorem delayed {u v z : H} {a : Nat} (hu : size u = a + 1)
    (hv : size v = a) (hz : size z = a + 2) (k : Nat) :
    let w := u :: List.replicate (2*(k+1)) v
    sameReports 0 blank blank w ∧
    view (w.foldl pass blank) z (a+1) ≠ view (w.foldl fresh blank) z (a+1) := by
  have l := handoff blank u
  have r := fresh_counts blank u
  simp only [counts, Prod.mk.injEq, show size blank.next = 0 by rfl,
    show size blank.previous = 0 by rfl] at l r
  constructor
  · apply (range_iff a (a+1) 0).mpr (by omega)
    intro h m
    simp only [List.mem_cons] at m
    rcases m with rfl | tail
    · unfold inRange; omega
    · have eq : h = v := (List.mem_replicate.mp tail).2
      unfold inRange; rw [eq,hv]; omega
  · have x := pairs (pass blank u) v (k+1) (by omega)
    have y : counts ((List.replicate (2*(k+1)) v).foldl fresh (fresh blank u)) =
        (size v,0) := by
      rw [Nat.mul_succ]
      exact fresh_run _ _ (2*k+1) r.2
    simp only [counts,Prod.mk.injEq] at x y
    simp only [List.foldl_cons]
    exact Ne.symm (exposes _ _ _ _ (by omega) (by omega) (by omega))

end Organizing.Ports.Drafts
