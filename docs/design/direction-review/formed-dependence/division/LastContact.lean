import Expenditure

namespace Division
variable {I K : Type} [Fintype K]

structure Last (s : Stock I K) (a b : I) : Prop where
  ne : a ≠ b
  unit : gain (s a) (s b) = 1
  opposite : ∀ k, s a k + s b k = 0
  others : ∀ r, r ≠ a → r ≠ b → s r = fun _ => 0

variable {s : Stock I K} {a b i j : I}

theorem Last.rev (h : Last s a b) : Last s b a :=
  ⟨h.ne.symm,by rw [swap,h.unit],fun k => by rw [add_comm,h.opposite],
    fun r x y => h.others r y x⟩

theorem Last.on (h : Last s a b) : Meets s a b :=
  ⟨h.ne,by rw [h.unit]; decide⟩

theorem Last.only (h : Last s a b) (on : Meets s i j) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have ends {x y : I} (m : Meets s x y) : x = a ∨ x = b := by
    by_cases e : x = a
    · exact Or.inl e
    by_cases f : x = b
    · exact Or.inr f
    exact False.elim (no_meeting (h.others x e f) y m)
  rcases ends on with e|e <;> rcases ends on.rev with f|f
  · exact False.elim (on.1 (e.trans f.symm))
  · exact Or.inl ⟨e,f⟩
  · exact Or.inr ⟨e,f⟩
  · exact False.elim (on.1 (e.trans f.symm))

variable [DecidableEq I]

theorem Last.exhaust (h : Last s a b) : pay s a b = fun _ _ => 0 :=
  final_pair h.ne h.unit h.opposite h.others

theorem Last.plans (h : Last s a b) (L : Plan I) :
    Allowed s L ↔ L = [] ∨ L = [(a,b)] ∨ L = [(b,a)] := by
  have stop {t : Stock I K} (z : t = fun _ _ => 0) {M : Plan I} (ok : Allowed t M) :
      M = [] := by
    subst t
    cases M with
    | nil => rfl
    | cons pair M =>
      obtain ⟨x,y⟩ := pair
      exact False.elim (no_meeting (s := fun _ : I => fun _ : K => 0) (i := x) rfl y ok.1)
  constructor
  · intro ok
    cases L with
    | nil => exact Or.inl rfl
    | cons pair L =>
      obtain ⟨i,j⟩ := pair
      rw [Allowed] at ok
      rcases h.only ok.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [stop h.exhaust ok.2]; exact Or.inr (Or.inl rfl)
      · rw [stop h.rev.exhaust ok.2]; exact Or.inr (Or.inr rfl)
  · rintro (rfl|rfl|rfl)
    · trivial
    · exact ⟨h.on,trivial⟩
    · exact ⟨h.on.rev,trivial⟩

end Division

namespace Division.Demo

def post := pay line m b

theorem unit_mb : gain (line m) (line b) = 1 := by rw [line,mb]; decide

theorem last_pair : Last post a b := by
  have z : post m = fun _ => 0 := spent unit_mb
  refine ⟨by decide,?_,?_,?_⟩
  · rw [post,survives left.1 right.1,change line (by decide : a ≠ b),line,ab,am,mb]
    decide
  · intro k
    have p : post a = line a := by
      funext r; rw [post,pay,if_neg left.1,untouched line (by decide : a ≠ b)]
    have q : post m k + post b k = line m k + line b k := paid right.1 k
    rw [z,zero_add] at q
    rw [p,q]
    rcases k with _|(_|k)
    · decide
    · decide
    · nomatch k
  · rintro (_|(_|u)) x y
    · exact False.elim (x rfl)
    · exact z
    · cases u; exact False.elim (y rfl)

/-- Both alternatives are allowed, neither permits another event,
and the final stocks coincide. Data at b distinguish the two orders. -/
theorem remaining (L : Plan I) :
    Allowed line ((m,b)::L) ↔ L = [] ∨ L = [(a,b)] ∨ L = [(b,a)] := by
  rw [Allowed,and_iff_right right]; exact last_pair.plans L

theorem destination (v : Values I) (x : ℤ) :
    exchange line (adjust v a x) [(m,b),(a,b)] b = v b + v m + v a + x ∧
    exchange line (adjust v a x) [(m,b),(b,a)] b = 0 := by
  let w := pass line (adjust v a x) m b
  have y : w b = v b + v m := by
    unfold w
    rw [(passes_unit _ right.1 unit_mb).2]
    simp [adjust,spike,Ne.symm left.1,show b ≠ a by decide]
  have z : w a = v a + x := by
    simp [w,pass,effect,adjust,spike,left.1,show a ≠ b by decide]
  change pass post w a b b = _ ∧ pass post w b a b = _
  rw [(passes_unit w last_pair.ne last_pair.unit).2,y,z,add_assoc (v b + v m)]
  exact ⟨rfl,(passes_unit w last_pair.rev.ne last_pair.rev.unit).1⟩

end Division.Demo
