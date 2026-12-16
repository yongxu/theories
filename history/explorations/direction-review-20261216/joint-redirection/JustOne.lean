import UseTheReply

/-! Release the requirement to remove K. The weak question only
asks which of the two partners is present at the end. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ} {L M : Script G}

def selected (d : Two G) (P : Finset ℕ) (i j : ℕ) (L M : Script G) :=
  let t := both d P i j
  let u := insert (extra d i j) t
  (partner d i ∈ run u L ∧ partner d j ∉ run u L) ∧
  (partner d j ∈ run t M ∧ partner d i ∉ run t M)

def upTo (s : State G) (k a : G) (t : State G) (L : Script G) :=
  retains s a t L ∧ (run t L = s ∨ run t L = insert k s)

def gently (d : Two G) (P : Finset ℕ) (i j : ℕ) (L M : Script G) :=
  let t := both d P i j
  let k := extra d i j
  upTo (leftWith d P i) k d.a (insert k t) L ∧ upTo (leftWith d P j) k d.a t M

def withReplies (d : Two G) (P : Finset ℕ) (i j n : ℕ) (a : Plan G)
    (ok : Script G → Script G → Prop) :=
  let t := both d P i j
  ok (path (insert (extra d i j) t) n a) (path t n a)

def enoughLoose (P : Finset ℕ) (i j n : ℕ) := 3 ≤ n ∨ 2 ≤ n ∧ gap P i j

def enoughLooseFeedback (P : Finset ℕ) (i j n : ℕ) :=
  3 ≤ n ∨ 2 ≤ n ∧ (i+1 ∈ P ∨ gap P i j)

theorem gone {x : G} {s : State G} (before : x ∈ s) (after : x ∉ run s L) :
    x ∈ products L := by
  by_contra h
  exact after ((unchangedElsewhere _ h).mpr before)

variable (fr : d.Free)
include fr

theorem oneLeft (ne : i ≠ j) (ok : gently d P i j L M) : selected d P i j L M := by
  have a (k : ℕ) : partner d k ∈ leftWith d P k := mem_insert_self ..
  have x : partner d i ≠ extra d i j := fun h =>
    notAmong fr P i j (h ▸ inBoth _ _ i j (a i))
  have y : partner d j ≠ extra d i j := fun h =>
    notAmong fr P i j (h ▸ show partner d j ∈ both d P i j from mem_insert_self ..)
  constructor
  · rcases ok.1.2 with e|e <;> rw [e] <;> simp [x,y,a,missingPartner fr P ne]
  rcases ok.2.2 with e|e <;> rw [e] <;> simp [x,y,a,missingPartner fr P ne.symm]

/-- In at most two common calls, K cannot have changed and both
partners have to be targeted. Appending one call then implements
the exact choice, allowing the sharper bound to be reused. -/
theorem shortLoose (mj : j ∈ P) (ne : i ≠ j) (ok : selected d P i j L L) (len : L.length ≤ 2) :
    2 ≤ L.length ∧ gap P i j := by
  let t := both d P i j
  let k := extra d i j
  let u := insert k t
  have hx : partner d i ∈ t := inBoth _ _ _ _ (mem_insert_self ..)
  have hy : partner d j ∈ t := mem_insert_self ..
  have x := gone hx ok.2.2
  have y := gone (s := u) (mem_insert_of_mem hy) ok.1.2
  have diff := (distinct fr).ne ne
  have within : 2 ≤ L.length ∧ ∀ z ∈ products L, z = partner d i ∨ z = partner d j := by
    match L with
    | [] => simp [products] at x
    | [c] => simp [products] at x y;exact (diff (x.trans y.symm)).elim
    | [c,b] =>
      refine ⟨le_rfl,?_⟩
      simp [products] at x y ⊢
      grind
    | _::_::_::_ => simp at len
  have out (z : G) (i' : z ≠ partner d i) (j' : z ≠ partner d j) :
      z ∉ products L := fun mem => (within.2 z mem).elim i' j'
  have notJ : partner d j ≠ k := fun e => notAmong fr P i j (show k ∈ t from e ▸ hy)
  have l : run u L = insert k (leftWith d P i) := by
    ext z
    by_cases i' : z = partner d i
    · subst z;exact iff_of_true ok.1.1 (mem_insert_of_mem (mem_insert_self ..))
    by_cases j' : z = partner d j
    · subst z;rw [mem_insert];simp [notJ,missingPartner fr P ne,show partner d j ∉ run u L from ok.1.2]
    rw [unchangedElsewhere u (out z i' j')]
    simp [u,t,both,j']
  have r : run t L = leftWith d P j := by
    ext z
    by_cases i' : z = partner d i
    · subst z;exact iff_of_false ok.2.2 (missingPartner fr P ne.symm)
    by_cases j' : z = partner d j
    · subst z;exact iff_of_true ok.2.1 (mem_insert_self ..)
    rw [unchangedElsewhere t (out z i' j')]
    unfold t;rw [eitherOrder];simp [both,i']
  let tailCall := (partner d i,d.mark j)
  let R := L ++ [tailCall]
  have a : run u R = leftWith d P i := by
    rw [show R = L ++ [tailCall] from rfl,Composite.append,l]
    change step (insert k (leftWith d P i)) (partner d i) (d.mark j) = _
    unfold k
    rw [← fromOne fr mj i,Composite.undo]
  have b : run t R = leftWith d P j := by
    rw [show R = L ++ [tailCall] from rfl,Composite.append,r]
    exact fromOther fr P ne
  have limit : R.length ≤ 3 := by simp [R];omega
  rcases noShortcut fr ne (P := P) (L := R) a b with h|⟨_,g⟩
  · omega
  exact ⟨within.1,g⟩

end JointDecision.Hidden
