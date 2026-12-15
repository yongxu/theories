import WhoseOfferWorks

/-! All eight single partners are generated from the same source. Vary only the contact inside the stock and the interleaving. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

def startPair : Fin 8 → Call M
  | 0 => (g,f) | 1 => (f,g) | 2 => (g,h) | 3 => (h,g)
  | 4 => (f,d) | 5 => (d,f) | 6 => (d,h) | 7 => (h,d)

def key (n : Fin 8) := (startPair n).1 * (startPair n).2
def lCall (n : Fin 8) : Call M := (key n,(startPair n).2)
def rCall (n : Fin 8) : Call M := ((startPair n).1,key n)
def resultOf (p : Call M) := p.1 * p.2
def makeFrom (x : M) : Call M :=
  (x,x * if x*u ≠ u*x then u else v)
def askL (n : Fin 8) := makeFrom (resultOf (lCall n))
def askR (n : Fin 8) := makeFrom (resultOf (rCall n))

def basic (n : Fin 8) := [startPair n,lCall n,rCall n,lCall n,rCall n]
def addTwo (L : Script M) (l r : Call M) (i j : Fin 6) :=
  L.take i.val ++ [l] ++ (L.drop i.val).take (j.val-i.val) ++ [r] ++ L.drop j.val
def trials (n : Fin 8) (i j : Fin 6) :=
  addTwo (basic n) (askL n) (askR n) i j

theorem allKeys : univ.image key = outcomes := by decide

theorem theOldCase : ∀ i j : Fin 6, i ≤ j →
    trials 0 i j ++ [(g,f)] = shuffle (i.castSucc) (j.castSucc) := by decide

def actualStock (n : Fin 8) (i j : Fin 6) := run stock (trials n i j)
def remain (n : Fin 8) (i j : Fin 6) :=
  actualStock n i j |>.erase (key n)

theorem goodKey (n : Fin 8) : key n ∉ stock ∪ costlyGoals ∧
    ∀ z ∈ costlyGoals, key n*z ≠ z*key n := by
  apply allEightPartners.2.2.2.2.2.2
  rw [← allKeys]
  exact mem_image_of_mem _ (mem_univ _)

set_option maxHeartbeats 2500000 in
theorem reaches : ∀ n : Fin 8, ∀ i j : Fin 6, i ≤ j →
    key n ∈ actualStock n i j ∧ between stock (options goal) (remain n i j) := by
  unfold between
  decide

theorem everyStart (n : Fin 8) :
    ∀ h : History, ∃ i j : Fin 6, i ≤ j ∧
      run source (making ++ trials n i j) = insert (key n) (delivered stock goal h) := by
  simp only [Composite.append,encountered.2.1]
  revert n
  decide

end Local

end JointDecision.Attempts.Futures.Handoff.Four
