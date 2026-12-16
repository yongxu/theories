import Delivery

/-! A participant proposes a direction after each live sign. If
only one change is available, the first proposal can be forced by
two nested futures. No probability measure has been supplied. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

variable {w : Work}

def signs (q : Window w) (i : Nat) (d e : H) :=
  (stream q i d e).filterMap id

theorem supply (q : Window w) (i : Nat) (d e : H) :
    signs q i d e = live q.desk.ear (q.early i) d ++ List.replicate (count w) (wire e) := by
  rw [signs,stream,List.filterMap_append,echoes _ _ (q.resumed i d).1]
  rfl

def MayEnd (w : Work) (parity : Nat) (xs : List Bool) (a : Bool) :=
  ∃ (q : Window w) (i : Nat) (d e : H), size q.desk.ear%2 = parity ∧
    signs q i d e = xs ∧ wire e = a

def site (b : Bool) : H := if b then [quiet] else []

theorem site_wire (b : Bool) : wire (site b) = b := by cases b <;> rfl

/-- Both visits in each comparison are followed by an actual wire
change. For odd costs attach after one earlier correction. -/
def older (w : Work) (b : Bool) (n : Nat) (odd : Bool) : Window w :=
  if odd then
    let q := queue w (!b) (n+1)
    ⟨{q.desk with ear := spend q.desk.ear},q.prev,q.next⟩
  else queue w b n

theorem left_over (w : Work) (b : Bool) (n : Nat) (odd : Bool) :
    outside (older w b n odd).desk.ear =
      if b then 2*(n:Int)+odd.toNat else -(2*(n:Int)+odd.toNat) := by
  cases odd
  · simpa [older] using accumulated w b n
  · simp only [older,if_true,spend,inject_outside,read_outside,accumulated]
    have pos : value (Future.oppose [some true]) = -1 := rfl
    have neg : value (Future.oppose [some false]) = 1 := rfl
    cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_false,if_true,Bool.toNat_true,sign]
    · rw [if_pos (by omega),pos]; omega
    · rw [if_neg (by omega),if_pos (by omega),neg]; omega

theorem real_word (w : Work) (two : count w = 2) (b : Bool) (n : Nat) (odd : Bool)
    (h : H) (r : outside h = if b then 2*(n:Int)+odd.toNat else -(2*(n:Int)+odd.toNat))
    (d : Bool) :
    MayEnd w odd.toNat (live h (size h) (site d) ++ [!d,!d]) (!d) := by
  let q := older w b n odd
  have eq : outside q.desk.ear = outside h := (left_over ..).trans r.symm
  have amount : size q.desk.ear = size h := by rw [size,size,eq]
  have changeWire : wire (inject (site d) quiet) = !d := by
    rw [wire_append (inject _ quiet) (site d) 1 rfl,site_wire]; rfl
  refine ⟨q,size h,site d,inject (site d) quiet,?_,?_,changeWire⟩
  · rw [amount,size,r]; cases odd <;> cases b <;> simp <;> omega
  · rw [supply,changeWire,two,Window.early,amount,Nat.min_self,live,live,
      same_signals (d := site d) (e := site d) eq rfl]
    rfl

def firstChoice (b odd : Bool) := if odd then b else !b
def shortWord (b odd : Bool) := if odd then [b,!b,b,b] else [b,!b,!b]

theorem nested (w : Work) (two : count w = 2) (b odd : Bool) :
    let c := firstChoice b odd
    let xs := shortWord b odd
    MayEnd w odd.toNat xs c ∧ MayEnd w odd.toNat (xs++[!c,!c]) (!c) := by
  cases odd
  · have left := real_word w two b 0 false [] (by cases b <;> decide) b
    have right := real_word w two b 1 false [single b,single b] (by cases b <;> decide) (!b)
    cases b <;> exact ⟨left,right⟩
  · have left := real_word w two b 0 true [single (!b)] (by cases b <;> decide) (!b)
    have right := real_word w two b 1 true (List.replicate 3 (single (!b))) (by cases b <;> decide) b
    cases b <;> exact ⟨left,right⟩

/-- An announced direction after each live sign. It can be changed
at most once before use. Only nonempty prefixes make proposals. -/
abbrev Propose := List Bool → Bool

def Once (f : Propose) (xs : List Bool) :=
  ∀ l m r : List Bool, l ≠ [] → xs = l++m++r →
    f l = f (l++m) ∨ f (l++m) = f xs

def Handles (w : Work) (parity : Nat) (f : Propose) :=
  ∀ xs a, MayEnd w parity xs a → f xs = a ∧ Once f xs

theorem forced {f : Propose} (two : count w = 2) (b odd : Bool)
    (ok : Handles w odd.toNat f) : f [b] = firstChoice b odd := by
  obtain ⟨small,large⟩ := nested w two b odd
  have x := (ok _ _ small).1
  obtain ⟨y,once⟩ := ok _ _ large
  let c := firstChoice b odd
  let m := (shortWord b odd).tail
  have eq : [b]++m = shortWord b odd := by cases odd <;> rfl
  have e := once [b] m [!c,!c] (by simp) (by rw [eq])
  rw [eq,x,y] at e
  exact e.resolve_right (by cases b <;> cases odd <;> decide)

theorem parity_matters (w : Work) (two : count w = 2) (f : Propose) :
    ¬ (Handles w 0 f ∧ Handles w 1 f) := by
  rintro ⟨x,y⟩
  have left : f [false] = true := forced two false false x
  have right : f [false] = false := forced two false true y
  rw [left] at right
  contradiction

end Organizing.Ports.Drafts.Feedback.Arrival
