import Balance

/-!
Four prices on this panel only. The transfer rule, subsequent question
and the two success criteria are fixed. The local comparisons are free.
-/
namespace PanelLimit

open Quote Balance
open ShortPaths (Tree fork)

def price : Nat → Nat
  | 0 => 54084
  | 1 => 277736
  | 2 => 348594
  | _+3 => 364843

def basic : Tree := .stop 28127
def one : Tree := fork 1890000 basic (.stop 260000)
def early : Tree := fork 1805000 (.stop 150000) basic
def two : Tree :=
  fork 1890000 early (fork 1920000 (.stop 301490) (.stop 322637))
def three : Tree :=
  fork 1890000 early
    (fork 1920000 (.stop 301490) (fork 1970000 (.stop 338886) (.stop 322637)))

/-- All computations on the bills are separate from the proof that
no other adaptive comparisons can raise these four prices. -/
structure Evidence (rs : List Row) where
  fixedFee : bounds rs 28127 25957 = true
  f0 : fits rs basic 0 54084 = true
  f1 : fits rs one 1 277736 = true
  f2 : fits rs two 2 348594 = true
  f3 : fits rs three 3 364843 = true
  a : Row
  b : Row
  c : Row
  d : Row
  e : Row
  ma : a ∈ rs
  mb : b ∈ rs
  mc : c ∈ rs
  md : d ∈ rs
  me : e ∈ rs
  ab : a.cash ≤ b.cash
  bc : b.cash ≤ c.cash
  cd : c.cash ≤ d.cash
  de : d.cash ≤ e.cash
  bd : left b + right d = 54084
  ba : left b + right a = 277736
  gap : left b + right c = 183569
  middle : left c + right d = 327447
  last : left e + right d = 348594
  tight : left d + right d = 364843

variable {rs : List Row}

theorem verified (ev : Evidence rs) : ∀ r ∈ rs, valid r = true := by
  have ok := ev.fixedFee
  simp only [bounds,Bool.and_eq_true,List.all_eq_true] at ok
  exact fun r m => (ok.1.1 r m).1

theorem upper (ev : Evidence rs) (steps p : Nat)
    (able : allowed rs steps p) : p ≤ price steps := by
  obtain ⟨t,w⟩ := able
  have v := verified ev
  have bad0 (eq : rank steps t ev.b.cash = rank steps t ev.d.cash) : p ≤ 54084 := by
    have h := cross w _ _ ev.mb ev.md (v _ ev.mb) (v _ ev.md) eq
    rw [ev.bd] at h
    omega
  have bad1 (eq : rank steps t ev.b.cash = rank steps t ev.a.cash) : p ≤ 277736 := by
    have h := cross w _ _ ev.mb ev.ma (v _ ev.mb) (v _ ev.ma) eq
    rw [ev.ba] at h
    omega
  have bad2 (eq : rank steps t ev.b.cash = rank steps t ev.c.cash) : p ≤ 183569 := by
    have h := cross w _ _ ev.mb ev.mc (v _ ev.mb) (v _ ev.mc) eq
    rw [ev.gap] at h
    omega
  have bad3 (eq : rank steps t ev.c.cash = rank steps t ev.d.cash) : p ≤ 327447 := by
    have h := cross w _ _ ev.mc ev.md (v _ ev.mc) (v _ ev.md) eq
    rw [ev.middle] at h
    omega
  have bad4 (eq : rank steps t ev.e.cash = rank steps t ev.d.cash) : p ≤ 348594 := by
    have h := cross w _ _ ev.me ev.md (v _ ev.me) (v _ ev.md) eq
    rw [ev.last] at h
    omega
  have all := cross w _ _ ev.md ev.md (v _ ev.md) (v _ ev.md) rfl
  rw [ev.tight] at all
  have h1 := ordered steps t _ _ ev.ab
  have h2 := ordered steps t _ _ ev.bc
  have h3 := ordered steps t _ _ ev.cd
  have h4 := ordered steps t _ _ ev.de
  have max := small steps t ev.e.cash
  match steps with
  | 0 => exact bad0 rfl
  | 1 =>
    by_cases h : rank 1 t ev.b.cash = rank 1 t ev.a.cash
    · exact bad1 h
    · change _ < 2 at max
      exact Nat.le_trans (bad2 (by omega)) (by decide : 183569 ≤ 277736)
  | 2 =>
    change _ < 4 at max
    change p ≤ 348594
    by_cases e : rank 2 t ev.b.cash = rank 2 t ev.a.cash
    · have := bad1 e; omega
    by_cases f : rank 2 t ev.b.cash = rank 2 t ev.c.cash
    · have := bad2 f; omega
    by_cases g : rank 2 t ev.c.cash = rank 2 t ev.d.cash
    · have := bad3 g; omega
    exact bad4 (by omega)
  | _+3 => change p ≤ 364843; omega

theorem frontier (ev : Evidence rs) (steps p : Nat) : allowed rs steps p ↔ p ≤ price steps := by
  refine ⟨upper ev steps p,?_⟩
  intro h
  have v := verified ev
  match steps with
  | 0 => exact attain v ev.f0 _ _ (by decide) h
  | 1 => exact attain v ev.f1 _ _ (by decide) h
  | 2 => exact attain v ev.f2 _ _ (by decide) h
  | k+3 => exact attain v ev.f3 _ _ (by omega) h

#print axioms upper
#print axioms frontier

end PanelLimit
