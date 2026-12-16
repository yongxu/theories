import Timetables
import Mathlib.Tactic.FinCases

/-! A station has an access line indexed by k. At k a side line
indexed by j leads to the paired junction at another station.
Five named, reversible operations, each a simultaneous set of swaps.
The program is the same for all inputs and the whole array. -/
namespace Relay
noncomputable section

structure TrackPlan (G : Type*) where
  jump : ℕ → G
  len : ℕ → ℕ
  positive : ∀ k, 0 < len k

namespace TrackPlan
variable {G : Type*} [AddCommGroup G] (D : TrackPlan G)
abbrev Site (G : Type*) := G × ℕ × ℕ
abbrev State (G : Type*) := Site G → Bool

def ground (x : G) : Site G := (x,0,0)

inductive Key
  | row (p : Fin 2)
  | spur (p : Fin 2)
  | gate
  deriving DecidableEq

def pair (p : Fin 2) (n : ℕ) := if n%2 = p.val then n+1 else n-1

theorem twice (p : Fin 2) (n : ℕ) : pair p (pair p n) = n := by
  unfold pair
  split_ifs <;> omega

theorem next_pair (n : ℕ) : ∃ p, pair p n = n+1 :=
  ⟨⟨n%2,by omega⟩,if_pos rfl⟩

def swap (d : Key) (i : Site G) : Site G :=
  let x := i.1
  let k := i.2.1
  let j := i.2.2
  match d with
  | .row p => if j = 0 then (x,pair p k,0) else i
  | .spur p => (x,k,pair p j)
  | .gate => if j = 0 then (x-D.jump k,k,D.len k)
    else if j = D.len k then (x+D.jump k,k,0) else i

theorem inverse (d : Key) (i : Site G) : D.swap d (D.swap d i) = i := by
  rcases i with ⟨x,k,j⟩
  cases d with
  | row p =>
    by_cases h : j = 0 <;> simp [swap,h,twice]
  | spur p => simp [swap,twice]
  | gate =>
    have nz := (D.positive k).ne'
    by_cases h : j = 0
    · simp [swap,h,nz]
    by_cases a : j = D.len k
    · simp [swap,a,nz]
    simp [swap,a,h]

def act (d : Key) (x : State G) : State G := fun i => x (D.swap d i)

theorem undo (d : Key) (x : State G) : D.act d (D.act d x) = x := by
  ext i
  simp [act,D.inverse]

def controls : Lab (State G) := fun f => ∃ d, f = D.act d

def survey (G : Type*) : Survey (State G) (Site G) Bool := ⟨id⟩

def port (i : Site G) : Port (survey G) where
  site := i
  holds b v := v = b
  possible b := ⟨fun _ => b,rfl⟩
  distinct _ h k := Bool.false_ne_true (h.symm.trans k)

def terminal (x : G) (_ : Unit) := port (ground x)

omit [AddCommGroup G] in
theorem writable (i : Site G) : (port i).isolated := by
  classical
  let y : State G := fun j => if j = i then true else false
  refine ⟨fun _ => false,y,⟨?_,fun j n => (if_neg n).symm⟩,rfl,?_⟩
  · change false ≠ y i
    simp [y]
  · exact if_pos rfl

theorem trace : (survey G).Explained D.controls := by
  apply Survey.local_trace Survey.array
  classical
  rintro _ ⟨d,rfl⟩ j
  exact ⟨{D.swap d j},fun _ _ h => h _ (Finset.mem_singleton_self _)⟩

theorem sends {i j : Site G} {d : Key} (h : D.swap d i = j) :
    Delivers D.controls 1 (port i) (port j) := by
  subst j
  refine ⟨_,Run.single ⟨d,rfl⟩,fun b x u => ?_⟩
  change x (D.swap d (D.swap d i)) = b
  rw [D.inverse]
  exact u

theorem adjacent (i j : Site G) :
    (survey G).Direct D.controls i j ↔ ∃ d, D.swap d i = j := by
  constructor
  · rintro ⟨_,⟨d,rfl⟩,x,y,e,z⟩
    have eq : D.swap d j = i := by
      by_contra n
      exact z (e.2 _ n)
    exact ⟨d,by rw [← eq,D.inverse]⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨x,y,e,u,v⟩ := writable i
    refine ⟨_,⟨d,rfl⟩,x,y,e,?_⟩
    change x (D.swap d (D.swap d i)) ≠ y (D.swap d (D.swap d i))
    rw [D.inverse]
    exact e.1

theorem direct_iff {i j : Site G} {n : ℕ} :
    Delivers D.controls n (port i) (port j) ↔ (survey G).Via D.controls n i j := by
  refine ⟨fun h => h.via D.trace (writable i),fun h => ?_⟩
  induction h with
  | stay => exact .stay _ _
  | wait _ ih => exact ih.mono (Nat.le_succ _)
  | next _ p ih =>
    obtain ⟨_,q⟩ := (D.adjacent _ _).mp p
    exact ih.serial (D.sends q)

theorem width (i : Site G) :
    ∃ t : Finset (Site G), t.card ≤ 5 ∧ ∀ j,
      ((survey G).Direct D.controls i j ∨ (survey G).Direct D.controls j i) → j ∈ t := by
  classical
  let names : Finset Key := {.row 0,.row 1,.spur 0,.spur 1,.gate}
  have all (d : Key) : d ∈ names := by
    cases d with
    | row p => fin_cases p <;> decide
    | spur p => fin_cases p <;> decide
    | gate => decide
  refine ⟨names.image (fun d => D.swap d i),Finset.card_image_le.trans (by decide),fun j h => ?_⟩
  rw [D.adjacent,D.adjacent] at h
  apply Finset.mem_image.mpr
  rcases h with ⟨d,q⟩|⟨d,q⟩
  · exact ⟨d,all _,q⟩
  · exact ⟨d,all _,by rw [← q,D.inverse]⟩

end TrackPlan
end
end Relay
