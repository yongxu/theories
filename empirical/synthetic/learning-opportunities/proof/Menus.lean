import Questions

/-! Bounds conditional on the archived first-letter groups. The values below
are empirical premises, checked independently of the proof by certificate.py.
No stochastic model or population conclusion follows from these finite data. -/
set_option autoImplicit false
namespace Asked.Menus

structure Menu where
  missing : Nat
  zero : List Nat
  one : List Nat

def largest (xs : List Nat) := xs.foldr max 0

theorem bound {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ largest xs := by
  induction xs with
  | nil => cases h
  | cons a tail ih =>
    rcases List.mem_cons.mp h with eq|m
    · exact eq ▸ Nat.le_max_left a (largest tail)
    · exact Nat.le_trans (ih m) (Nat.le_max_right a (largest tail))

def Menu.best (m : Menu) := m.missing + largest m.zero + largest m.one

def Menu.possible (m : Menu) (n : Nat) :=
  ∃ a ∈ m.zero, ∃ b ∈ m.one, n = m.missing + a + b

theorem upper {m : Menu} {n : Nat} (h : m.possible n) : n ≤ m.best := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  exact Nat.add_le_add (Nat.add_le_add_left (bound ha) _) (bound hb)

structure Run where
  seed : Nat
  trial : Nat
  ordinary : Nat
  reference : Nat
  beyond : Nat
  x : Menu
  y : Menu

def rows : List Run := [
  ⟨615101, 24031, 24131, 13100, 13325,
    ⟨1555, [2727, 2766, 2678, 2722, 2726], [2425, 2382, 2466, 2421, 2421]⟩,
    ⟨1461, [2667, 2668, 2663, 2697, 2635], [2168, 2170, 2178, 2156, 2195]⟩⟩,
  ⟨615102, 24946, 25091, 11191, 11437,
    ⟨1299, [2609, 2634, 2592, 2615, 2610], [1854, 1822, 1860, 1844, 1844]⟩,
    ⟨1286, [2530, 2534, 2529, 2550, 2517], [1635, 1623, 1639, 1610, 1650]⟩⟩,
  ⟨615103, 25454, 25594, 12626, 12916,
    ⟨1473, [2648, 2695, 2619, 2654, 2665], [2260, 2234, 2284, 2255, 2266]⟩,
    ⟨1433, [2661, 2662, 2656, 2682, 2630], [2134, 2132, 2146, 2118, 2159]⟩⟩,
  ⟨615104, 24714, 24880, 12398, 12605,
    ⟨1375, [2671, 2694, 2653, 2675, 2672], [2015, 2009, 2047, 2019, 2036]⟩,
    ⟨1456, [2675, 2662, 2683, 2698, 2648], [2128, 2132, 2128, 2100, 2160]⟩⟩,
  ⟨615105, 24994, 25190, 12970, 13245,
    ⟨1515, [2697, 2736, 2659, 2704, 2690], [2281, 2258, 2315, 2285, 2287]⟩,
    ⟨1460, [2772, 2770, 2774, 2807, 2737], [2214, 2191, 2224, 2181, 2231]⟩⟩,
  ⟨615106, 25023, 25223, 12526, 12722,
    ⟨1331, [2598, 2614, 2583, 2595, 2602], [1961, 1941, 1970, 1951, 1962]⟩,
    ⟨1523, [2799, 2794, 2792, 2829, 2761], [2259, 2255, 2260, 2227, 2289]⟩⟩
]

def cost (r : Run) := r.ordinary + r.reference
def cap (r : Run) := r.trial + r.x.best + r.y.best

theorem noWin (r : Run) (member : r ∈ rows) (x y : Nat)
    (left : r.x.possible x) (right : r.y.possible y) :
    r.trial + x + y < cost r := by
  have checked : ∀ z ∈ rows, cap z < cost z := by decide
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add_left (upper left) _) (upper right))
    (checked r member)

theorem deficit :
    (rows.map cap).sum + 563 = (rows.map cost).sum ∧
    ∀ z ∈ rows, z.seed = 615106 → z.trial + z.beyond + 4 = cost z := by decide

end Asked.Menus
