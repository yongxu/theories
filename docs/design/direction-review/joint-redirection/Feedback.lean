import TryAll

/-!
After each attempt, the chooser learns whether contact took place.
Either branch may stop or choose a new pair. For this hidden family
even adaptive choice cannot enlarge the set of successful histories
within the same number of attempts.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden

universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G} {z : G}

inductive Plan (G : Type u) : Type u where
  | stop
  | ask (x y : G) (yes no : Plan G)

def path (s : State G) : Nat → Plan G → Script G
  | 0, _ => []
  | _+1, .stop => []
  | k+1, .ask x y a b => (x,y) :: path (step s x y) k (if enabled s x y then a else b)

theorem size (s : State G) (k : Nat) (tree : Plan G) :
    (path s k tree).length ≤ k := by
  induction k generalizing tree s with
  | zero => exact le_rfl
  | succ k ih =>
    cases tree with
    | stop => exact Nat.zero_le _
    | ask => exact Nat.succ_le_succ (ih ..)

theorem samePath (tree : Plan G) (k : Nat) (absent : z ∉ s)
    (free : z ∉ track s (path s k tree)) :
    path (Composite.flip z s) k tree = path s k tree := by
  induction k generalizing s tree with
  | zero => rfl
  | succ k ih =>
    cases tree with
    | stop => rfl
    | ask x y a b =>
      rw [path,track,List.mem_cons,not_or] at free
      obtain ⟨none,eq,same⟩ := skip absent free.1
      rw [path,path,if_congr same rfl rfl,eq,ih _ none free.2]

def fixed : Script G → Plan G
  | [] => .stop
  | (x,y) :: L => .ask x y (fixed L) (fixed L)

theorem fixedPath (L : Script G) (s : State G) (k : Nat) (fits : L.length ≤ k) :
    path s k (fixed L) = L := by
  induction L generalizing s k with
  | nil => cases k <;> rfl
  | cons pair L ih =>
    obtain ⟨x,y⟩ := pair
    cases k with
    | zero => cases fits
    | succ k =>
      rw [fixed,path,ite_self,ih _ _ (Nat.le_of_succ_le_succ fits)]

variable {d : Two G} {P : Finset Nat}

def reacts (d : Two G) (P : Finset Nat) (k : Nat) (h : P) (tree : Plan G) :=
  solvesAt d P h (path (scene d P h) k tree)

theorem adapt (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (k : Nat) (tree : Plan G) : SmallCover.Small k (fun h : P => reacts d P k h tree) := by
  let L := path (d.home P) k tree
  have cov (h : P) (ok : reacts d P k h tree) :
      partner d h ∈ track (d.home P) L := by
    by_contra miss
    have same := samePath tree k (outside fr h P) miss
    have eq : Composite.flip (partner d h) (d.home P) = scene d P h := if_neg (outside fr _ _)
    rw [eq] at same
    rw [reacts,same] at ok
    exact miss (necessary fr missing ok)
  obtain ⟨names,le,cover⟩ := tracked fr L _ cov
  exact ⟨names,le.trans (size ..),cover⟩

/-- Only terminal success is preserved. A fixed replacement need not
match intermediate states, early stopping times or other consequences. -/
theorem replace (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (k : Nat) (tree : Plan G) :
    ∃ L, L.length ≤ k ∧ ∀ h, solvesAt d P h L ↔ reacts d P k h tree :=
  (exactly fr missing _ _).mpr (adapt fr missing k tree)

end JointDecision.Attempts
