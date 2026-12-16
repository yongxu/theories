import TwoReports
import Translation

/-! A linear process turns recombination into an additive relation on
backgrounds. Its loops are exactly the input changes that the *joint*
record could mistake for an initial offset. -/
set_option autoImplicit false
namespace JointDecision.Reports

variable {V M K : Type} [AddCommGroup V] [AddCommGroup M]
  {f : Maps V M} {v w u : V} {x y : ℤ}

def linear (f : Maps V M) :=
  ∀ i v w x y, f i (v + w) (x + y) = f i v x + f i w y

def hidden (f : Maps V M) (x : ℤ) := ∃ v, cross f v v x

theorem linear.sub (h : linear f) (i : Bool) (v w : V) (x y : ℤ) :
    f i (v-w) (x-y) = f i v x - f i w y := by
  rw [eq_sub_iff_add_eq,← h,sub_add_cancel,sub_add_cancel]

omit [AddCommGroup V] [AddCommGroup M] in
theorem cross.refl (f : Maps V M) (v : V) : cross f v v 0 := ⟨v,rfl,rfl⟩

theorem cross.add (p : cross f v w x) (h : linear f) {r t : V} (q : cross f r t y) :
    cross f (v+r) (w+t) (x+y) := by
  obtain ⟨a,l,r⟩ := p
  obtain ⟨b,l',r'⟩ := q
  refine ⟨a+b,?_,?_⟩
  · rw [h,l,l',← h,zero_add]
  · rw [h,r,r',← h,zero_add]

theorem cross.sub (p : cross f v w x) (h : linear f) {r t : V} (q : cross f r t y) :
    cross f (v-r) (w-t) (x-y) := by
  obtain ⟨a,l,r⟩ := p
  obtain ⟨b,l',r'⟩ := q
  refine ⟨a-b,?_,?_⟩
  · rw [h.sub,l,l',← h.sub,sub_zero]
  · rw [h.sub,r,r',← h.sub,sub_zero]

theorem cross.follow (p : cross f v w x) (h : linear f) (q : cross f w u y) :
    cross f v u (x+y) := by
  simpa only [add_sub_cancel_right,add_sub_cancel_left,sub_zero] using
    (p.add h q).sub h (cross.refl f w)

theorem cross.back (p : cross f v w x) (h : linear f) :
    cross f w v (-x) := by
  simpa only [add_sub_cancel_left,add_sub_cancel_right,zero_sub] using
    (cross.refl f (v+w)).sub h p

theorem hidden.atAny (p : hidden f x) (h : linear f) (w : V) : cross f w w x := by
  obtain ⟨v,step⟩ := p
  simpa only [add_sub_cancel_right,zero_add,sub_zero] using
    ((cross.refl f w).add h step).sub h (cross.refl f v)

theorem linear.share (h : linear f) {i : Bool} (same : f i v 1 = f i w 1) :
    cross f v w 0 := by
  have zero : f i v 0 = f i w 0 := by
    have eq := congrArg (fun a => a - f i 0 1) same
    simpa only [← h.sub,sub_zero,sub_self] using eq
  cases i
  · exact ⟨w,zero,rfl⟩
  · exact ⟨v,rfl,zero.symm⟩

theorem linear.plain (h : linear f) :
    coordinated (read f) yes Unit ↔
      ∃ i, ∀ v w, f i v 1 ≠ f i w 0 := by
  rw [canName]
  constructor
  · rintro ⟨n,good⟩
    by_cases left : ∀ v w, f false v 1 ≠ f false w 0
    · exact ⟨false,left⟩
    have left := Classical.not_forall.mp left
    have left := left.elim fun v e => (Classical.not_forall.mp e).elim
      fun w p => (show ∃ v w, f false v 1 = f false w 0 from ⟨v,w,Classical.byContradiction p⟩)
    obtain ⟨v,w,eq⟩ := left
    refine ⟨true,fun r t e => ?_⟩
    have shift : f false ((v-w)+t) 1 = f false t 0 := by
      have z := h false (v-w) t 1 0
      have g := h.sub false v w 1 0
      rw [sub_zero,eq,sub_self] at g
      simpa [g] using z
    exact good _ _ ⟨t,shift,e⟩ (Subsingleton.elim _ _)
  · rintro ⟨i,sep⟩
    refine ⟨fun _ => (),?_⟩
    rintro v w ⟨u,l,r⟩ _
    cases i
    · exact sep v u l
    · exact sep w u r

open Division Raw

def watch (s : Stock V K) [Fintype K] [DecidableEq V]
    (a b c : V) (P L : Plan V) : Maps (Values V) Trace :=
  fun i => trace s a (if i then c else b) P L

omit [AddCommGroup V] in
theorem physical (s : Stock V K) [Fintype K] [DecidableEq V] (a b c : V) (P L : Plan V) :
    linear (watch s a b c P L) := by
  intro i v w x y
  have eq (p q : Values V) : Raw.add p q 1 = p+q := by funext j; simp [Raw.add]
  have obs (p q : Trace) : combine p q 1 = p+q := by
    apply Prod.ext <;> funext j <;> simp [combine,Raw.add]
  simpa only [one_mul,eq,obs] using linearTrace s a (if i then c else b) P L v w x y 1

end JointDecision.Reports
