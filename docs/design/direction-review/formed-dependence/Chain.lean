import Impact
import Filter

namespace Contact.Square
open Expense

variable {G : Type*} [Group G] {w v : Net G} {op : G → G → G × G}

/-- A prescribed change of the law at one site always extends to the *whole*
quadrant. The two indices below are bookkeeping for the intervention only. -/
theorem intervene (base : Law op w) (ok : ∀ x y, Fits x y (op x y))
    (p : Point) (alt : G → G → G × G) (fits : ∀ x y, Fits x y (alt x y)) :
    ∃ v, Modify op w v p ∧ out v p.1 p.2 = alt (w.h p.1 p.2) (w.v p.1 p.2) := by
  let rule (a b : G × Nat) : (G × Nat) × (G × Nat) :=
    let z := (if (a.2,b.2) = p then alt else op) a.1 b.1
    ((z.1,a.2),(z.2,b.2))
  let n := generate rule (fun i => (w.h i 0,i)) (fun j => (w.v 0 j,j))
  let u : Net G := ⟨fun i j => (n.h i j).1, fun i j => (n.v i j).1⟩
  have h (i j : Nat) : (n.h i j).2 = i := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  have k (i j : Nat) : (n.v i j).2 = j := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  have follows (i j : Nat) :
      out u i j = (if (i,j) = p then alt else op) (u.h i j) (u.v i j) := by
    have e : out u i j =
        (if ((n.h i j).2,(n.v i j).2) = p then alt else op) (u.h i j) (u.v i j) := rfl
    rwa [h,k] at e
  have m : Modify op w u p := by
    refine ⟨base, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro i j
      change Fits _ _ (out u i j)
      rw [follows]
      split
      · exact fits _ _
      · exact ok _ _
    · intro i j ne
      rw [follows, if_neg ne]
  obtain ⟨a,b⟩ := unaffected m p.1 p.2 (by simp [Past])
  exact ⟨u,m,by rw [follows, if_pos Prod.mk.eta, a, b]⟩

theorem same_law (m : Modify op w v p) (e : out v p.1 p.2 = op (w.h p.1 p.2) (w.v p.1 p.2))
    (i j : Nat) : w.h i j = v.h i j ∧ w.v i j = v.v i j := by
  have law : Law op v := by
    intro a b
    by_cases eq : (a,b) = p
    · subst p
      obtain ⟨x,y⟩ := unaffected m a b (by simp [Past])
      exact e.trans (congrArg₂ op x y)
    · exact m.rest _ _ eq
  exact unaffected (p := (i,j)) ⟨m.base,m.south,m.west,m.flat,fun a b _ => law a b⟩
    i j (by simp [Past])

/-- A vacant input stays vacant all the way along that ray, even in the
model with annihilation. Valid after any starting site. -/
theorem vacant [DecidableEq G] {r : G → Nat} (law : Law (nextPair r) w) (i j n : Nat) :
    (w.h i j = 1 → w.h i (j+n) = 1) ∧ (w.v i j = 1 → w.v (i+n) j = 1) := by
  induction n with
  | zero => exact ⟨id,id⟩
  | succ n ih =>
    constructor
    · intro h
      have e := law i (j+n)
      rw [ih.1 h, next_h_empty] at e
      exact congrArg Prod.fst e
    · intro h
      have e := law (i+n) j
      rw [ih.2 h, next_v_empty] at e
      exact congrArg Prod.snd e

/-- The exact domain in which waiving one overhead changes *anything*.
The forward implication uses deterministic propagation, the reverse
implication already has a witness at the intervened tile. -/
theorem waiver_iff [DecidableEq G] {r : G → Nat} {p : Point}
    (m : Modify (nextPair r) w v p)
    (atSite : out v p.1 p.2 = solve r (w.h p.1 p.2) (w.v p.1 p.2)) :
    w ≠ v ↔ w.h p.1 p.2 = w.v p.1 p.2 ∧ w.h p.1 p.2 ≠ 1 ∧ r (w.h p.1 p.2) ≤ 2 := by
  constructor
  · intro ne
    by_contra no
    have e : out v p.1 p.2 = nextPair r (w.h p.1 p.2) (w.v p.1 p.2) := by
      rw [atSite, nextPair]
      split
      next yes =>
        have blank : w.h p.1 p.2 = 1 := by
          by_contra non
          exact no ⟨yes.1, non, yes.2⟩
        rw [← yes.1, self_solve, blank]
      · rfl
    have eq := same_law m e
    exact ne (congrArg₂ Net.mk (funext fun i => funext fun j => (eq i j).1)
      (funext fun i => funext fun j => (eq i j).2))
  · rintro ⟨eq,non,low⟩ rfl
    rw [m.base, nextPair, if_pos ⟨eq,low⟩, ← eq, self_solve] at atSite
    exact non (congrArg Prod.fst atSite.symm)

namespace Six
open Three

/-- Both endpoints must be meetings in the original world. Only waive the
overhead once. No freedom to choose a replacement output by hand. -/
def Depends (w : Net Op) (p q : Point) :=
  Meet w p.1 p.2 ∧ Meet w q.1 q.2 ∧ ∃ v, Modify step w v p ∧
    out v p.1 p.2 = solve weight (w.h p.1 p.2) (w.v p.1 p.2) ∧ ¬Meet v q.1 q.2

theorem affects_of_depends {w : Net Op} {p q : Point} (h : Depends w p q) :
    Affects step w p q := by
  obtain ⟨a,b,v,m,_,off⟩ := h
  exact ⟨a,v,m,fun e => off (e.mp b)⟩

theorem requires_equal {w : Net Op} {p q : Point} (h : Depends w p q) :
    w.h p.1 p.2 = w.v p.1 p.2 := by
  obtain ⟨_,b,v,m,e,off⟩ := h
  have ne : w ≠ v := by
    rintro rfl
    exact off b
  exact ((waiver_iff m e).mp ne).1

abbrev dense (x : Op) := world x (fun _ => z) (fun _ => d)
def site (n : Nat) : Point := (n+2,n+1)

theorem d_ne : d ≠ 1 := fun e =>
  (by decide : (5 : M) ≠ 0) (congrArg (fun f : Op => f 0) e)

theorem dense_match :
    tailNet (dense turn) = matched (fun _ => z) (fun _ => z) := by
  have h : Common z (fun _ => z) := fun _ => .inr rfl
  apply (matched_iff (by decide : 0 < 1) (by decide : 1 < 2) z_ne h h).mp
  simpa only [train, if_neg d_ne] using
    positive h (show Common d (fun _ => d) from fun _ => .inr rfl)

theorem segment (n : Nat) :
    (dense turn).h (n+2) (n+1) = z ∧ (dense turn).v (n+2) (n+1) = z ∧
    (dense turn).h ((n+2)+1) (n+1) = z := by
  change (tailNet (dense turn)).h n n = z ∧ (tailNet (dense turn)).v n n = z ∧
    (tailNet (dense turn)).h (n+1) n = z
  rw [dense_match]
  simp [matched, survivor, before, z_ne]

theorem meeting (n : Nat) : Meet (dense turn) (site n).1 (site n).2 := by
  have h := segment n
  simp only [Meet, site, h.1, h.2.1, z_ne, ne_eq, not_false_eq_true, and_self]

/-- Every next diagonal encounter is lost if just this one lets its equal
inputs pass. The graph of actual encounters thus contains an infinite chain. -/
theorem chain (n : Nat) : Depends (dense turn) (site n) (site (n+1)) := by
  obtain ⟨u,m,e⟩ := intervene (w := dense turn) (op := step) (fun _ _ => rfl)
    (next_fits weight) (site n) (solve weight) (compatible weight)
  refine ⟨meeting n, meeting (n+1), u, m, e, ?_⟩
  obtain ⟨a,b,c⟩ := segment n
  simp only [site, a, b, self_solve] at e
  have right : u.v ((n+2)+1) (n+1) = z := congrArg Prod.snd e
  have below : out (dense turn) ((n+2)+1) n = out u ((n+2)+1) n := by
    obtain ⟨x,y⟩ := unaffected m ((n+2)+1) n (by simp [Past,site])
    rw [m.base,m.rest _ _ (by simp [site]),x,y]
  have up : u.h ((n+2)+1) (n+1) = z := (congrArg Prod.fst below).symm.trans c
  have empty := m.rest ((n+2)+1) (n+1) (by simp [site])
  rw [up, right, on_z] at empty
  exact fun hit => hit.1 (congrArg Prod.fst empty)

/-- Reversing the initial cycle leaves all crossings occupied but removes
every edge of this particular intervention graph in the downstream region. -/
theorem independent (i j : Nat) (q : Point) :
    Meet (dense turn⁻¹) (i+2) (j+1) ∧ ¬Depends (dense turn⁻¹) (i+2,j+1) q := by
  have hs : Common z (fun _ => z) := fun _ => .inr rfl
  have ht : Common d (fun _ => d) := fun _ => .inr rfl
  have reg := downstream sizes.2.2.2.1 forward_clear.2 marks.2.2.1 yz.2.1 hs ht
  have low (k : Nat) : weight (train y (fun _ => d) k) ≤ 2 := by
    rw [train, if_neg d_ne]
    decide
  have diff : different (train y (fun _ => d) j) := by
    rw [train, if_neg d_ne]
    unfold different
    decide
  have ne := ((mixed reg hs low).2 i j).mpr diff
  have a := (negative hs ht i j).1
  refine ⟨⟨fun e => z_ne (a.symm.trans e), ne.1⟩, fun dep => ?_⟩
  exact ne.2 ((requires_equal dep).symm.trans a)

end Six
end Contact.Square
