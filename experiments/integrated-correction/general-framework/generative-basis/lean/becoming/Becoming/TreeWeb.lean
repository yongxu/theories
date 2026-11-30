import Becoming.TreeThreshold
import Becoming.WebEnsembles
import Becoming.WebSubcritical

/-!
# The binary tree as a web of kept links

The web `treeUps` directs each link from child to parent and starts at the leaves. Each
vertex has at most two incoming links. Each listed link has its own course position,
which determines both endpoints. For every full depth-n configuration, `joined_root`
identifies its joined test with root reach at step n. On every course, `root_before`
excludes root reach at every step m < n.

This codes the configurations of `TreeThreshold` as courses. Each course of length `len n` occurs once among the depth-n codes. For common natural weights p on kept
links and q on dropped links, `reached_web` identifies the joined mass with the mass of
root reach on courses, and `whole_closed` gives total mass `(p + q) ^ len n`. Thus for
all natural p, q and n, the tree’s first-moment bound is the in-degree-two case of
`WebSubcritical.target_bound`: its first-arrival event at distance n is root reach at step n
(`exactly_root`), and `treeUps_degree` and `treeUps_oneLink` give its two premises. The module
ends by declaring that bound as `Becoming.TreeThreshold.share_le_first_moment`, in that
namespace, reopened.

At fixed depth, when `p * q' ≤ p' * q`, `reached_share_mono` transfers
`WebEnsembles.kept_share_mono` to the joined share. Under common natural link weights,
`forward_reach_correlate` transfers both halves of `WebEnsembles.ensemble_correlate` to
outward reach from the root at any two vertices and times. On every full configuration
a vertex is reached by step m exactly when its path has length at most m and all its
links are kept. Thus on depth-n configurations with those weights, the all-kept path
events to any two vertices are positively correlated, and so are their complements.

The module does not prove a coding theorem with separate weights for each link, a floor
for other webs containing a tree, or a `List.Perm` statement for the two listings.
-/

namespace Becoming.TreeWeb

open TreeThreshold ConditionalWeights WebEnsembles Correlation

/-- Number of link positions in a full binary tree of the given depth. -/
def len : Nat → Nat
  | 0 => 0
  | n + 1 => (len n + 1) + (len n + 1)

/-- List the link bits in preorder, with the entire left branch before the right branch. -/
def code : Tree → List Bool
  | .leaf => []
  | .node a l b r => (a :: code l) ++ (b :: code r)

/-- Prefix the subtree's code with the bit on the link into that subtree. -/
def branchCode (x : Bool × Tree) : List Bool := x.1 :: code x.2

/-- A full depth-n configuration uses exactly the prescribed number of course positions. -/
theorem code_length : ∀ n t, Full n t → (code t).length = len n
  | 0, .leaf, _ => rfl
  | 0, .node _ _ _ _, h => False.elim h
  | _ + 1, .leaf, h => False.elim h
  | n + 1, .node a l b r, h => by
    change ((a :: code l) ++ (b :: code r)).length = _
    rw [ListTests.length_append]
    change ((code l).length + 1) + ((code r).length + 1) = _
    rw [code_length n l h.1, code_length n r h.2]
    rfl

/-- For any configuration and common natural weights on kept and dropped links, its code has its tree weight. -/
theorem code_weight (p q : Nat) : ∀ t, Typicality.weight p q (code t) = weight p q t
  | .leaf => rfl
  | .node a l b r => by
    change Typicality.weight p q ((a :: code l) ++ (b :: code r)) = _
    rw [weight_append]
    cases a <;> cases b <;>
      exact TreeThreshold.mul_congr (congrArg (_ * ·) (code_weight p q l))
        (congrArg (_ * ·) (code_weight p q r))

/-- Sum an observation over a listing which groups the right choices under each left choice. -/
theorem total_blocks {A B C : Type} (xs : List A) (ys : List B) (g : A → B → C) (f : C → Nat) :
    total (joinMap (fun x => ys.map (g x)) xs) f =
      total xs (fun x => total ys (fun y => f (g x y))) := by
  let blocks := fun x => ys.map (g x)
  calc
    _ = mass (joinMap blocks xs) f (fun _ => true) := (mass_eq_total ..).symm
    _ = mass xs (fun x => mass (blocks x) f (fun _ => true)) (fun _ => true) :=
      mass_joinMap ..
    _ = _ := (mass_eq_total ..).trans (total_congr (fun x =>
      (mass_map (g x) f (fun _ => true) ys).trans (mass_eq_total ..)) xs)

/-- Every natural-valued observation has the same total on the two listings. -/
theorem code_total : ∀ n (f : List Bool → Nat),
    total (Typicality.courses (len n)) f = total (confs n) (fun t => f (code t))
  | 0, _ => rfl
  | n + 1, f => by
    let bs := branches (confs n)
    let ws := Typicality.courses (len n + 1)
    have branch (g : List Bool → Nat) :
        total ws g = total bs (fun x => g (branchCode x)) := by
      calc
        _ = total (Typicality.courses (len n)) (fun w => g (true :: w) + g (false :: w)) :=
          Typicality.total_extend g _
        _ = _ := code_total n _
        _ = total (confs n) (fun t => g (true :: code t)) +
              total (confs n) (fun t => g (false :: code t)) := total_add _ _ _
        _ = total [true, false] (fun a => total (confs n) (fun t => g (a :: code t))) := rfl
        _ = _ := (total_blocks [true, false] (confs n) Prod.mk (fun x => g (branchCode x))).symm
    change total (Typicality.courses ((len n + 1) + (len n + 1))) f = _
    rw [courses_add]
    calc
      _ = total ws (fun r => total ws (fun l => f (l ++ r))) :=
        total_blocks ws ws (fun r l => l ++ r) f
      _ = total ws (fun l => total ws (fun r => f (l ++ r))) := total_swap _ ws ws
      _ = total bs (fun x => total ws (fun r => f (branchCode x ++ r))) := branch _
      _ = total bs (fun x => total bs (fun y => f (branchCode x ++ branchCode y))) :=
        total_congr (fun x => branch (fun r => f (branchCode x ++ r))) bs
      _ = total (openSteps bs bs) (fun x => f (code (graft x))) :=
        (total_blocks bs bs Prod.mk (fun x => f (code (graft x)))).symm
      _ = _ := (total_map graft (fun t => f (code t)) _).symm

/-- For uniform weights on kept and dropped links, coding preserves every event's mass. -/
theorem code_mass (p q n : Nat) (E : List Bool → Bool) :
    mass (Typicality.courses (len n)) (Typicality.weight p q) E =
      mass (confs n) (weight p q) (fun t => E (code t)) := by
  rw [mass_eq_total, code_total, mass_eq_total]
  exact total_congr (fun t => congrArg (fun k => if E (code t) = true then k else 0)
    (code_weight p q t)) _

/-- A vertex is the root or a vertex in one of the two smaller trees. -/
def Vertex : Nat → Type
  | 0 => Unit
  | n + 1 => Option (Bool × Vertex n)

/-- The vertex at the empty path, at any tree depth. -/
def root : (n : Nat) → Vertex n
  | 0 => ()
  | _ + 1 => none

/-- Prefix a subtree path with one branch choice in the tree one level deeper. -/
def inside (n : Nat) (side : Bool) (v : Vertex n) : Vertex (n + 1) := some (side, v)

/-- The left block starts at zero and the right block follows the entire left block. -/
def offset (n : Nat) : Bool → Nat
  | false => 0
  | true => len n + 1

/-- Embed a subtree's child in its branch and shift its course position past the leading link. -/
def liftEdge (n : Nat) (side : Bool) (e : Vertex n × Nat) : Vertex (n + 1) × Nat :=
  (inside n side e.1, offset n side + (e.2 + 1))

/-- An entry `(a, i) ∈ treeUps n b` lists a link from child `a` into parent `b` at course position `i`.
At the root of the depth-`n + 1` tree the left and right links occupy positions `0` and `len n + 1`.
Inside branch `d`, local positions shift by `offset n d + 1`. -/
def treeUps : (n : Nat) → Vertex n → List (Vertex n × Nat)
  | 0, _ => []
  | n + 1, none => [(inside n false (root n), 0), (inside n true (root n), len n + 1)]
  | n + 1, some (d, v) => (treeUps n v).map (liftEdge n d)

/-- The inward web starts at the leaves, the vertices whose paths exhaust the given depth. -/
def leaves : (n : Nat) → Vertex n → Bool
  | 0, _ => true
  | _ + 1, none => false
  | n + 1, some (_, v) => leaves n v

/-- At every depth, each vertex has at most two links into it. -/
theorem treeUps_degree : ∀ n (a : Vertex n), (treeUps n a).length ≤ 2
  | 0, _ => Nat.zero_le _
  | _ + 1, none => Nat.le_refl _
  | n + 1, some (d, v) => by
    change ((treeUps n v).map (liftEdge n d)).length ≤ 2
    rw [Becoming.length_map]
    exact treeUps_degree n v

/-- Extend the edge read in a subtree. The block's first position joins its root to the parent. -/
def blockEdge (n : Nat) (read : Nat → Vertex n × Vertex n) (d : Bool) :
    Nat → Vertex (n + 1) × Vertex (n + 1)
  | 0 => (inside n d (root n), root (n + 1))
  | i + 1 => (inside n d (read i).1, inside n d (read i).2)

/-- Read the child and parent at a course position. Only positions below the length are used. -/
def edgeAt : (n : Nat) → Nat → Vertex n × Vertex n
  | 0, _ => ((), ())
  | n + 1, i =>
    if i < len n + 1 then blockEdge n (edgeAt n) false i
    else blockEdge n (edgeAt n) true (i - (len n + 1))

/-- For either branch and `j < len n + 1`, decoding position `offset n d + j` gives the endpoints read at `j` in its block. -/
theorem edgeAt_block (n : Nat) (d : Bool) {j : Nat} (h : j < len n + 1) :
    edgeAt (n + 1) (offset n d + j) = blockEdge n (edgeAt n) d j := by
  cases d
  · change edgeAt (n + 1) (0 + j) = _
    rw [Nat.zero_add, edgeAt, if_pos h]
  · change edgeAt (n + 1) ((len n + 1) + j) = _
    rw [edgeAt, if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Naturals.add_sub_cancel_left]

/-- Every local position below `len n + 1` lies within the depth-`n + 1` code after adding either branch offset. -/
theorem block_lt (n : Nat) (d : Bool) {j : Nat} (h : j < len n + 1) :
    offset n d + j < len (n + 1) := by
  cases d
  · change 0 + j < (len n + 1) + (len n + 1)
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left h _

/-- Each listed link has a position within the course, which reads back both endpoints. -/
theorem treeUps_edge : ∀ n (b : Vertex n) (e : Vertex n × Nat), e ∈ treeUps n b →
    e.2 < len n ∧ edgeAt n e.2 = (e.1, b)
  | 0, _, _, h => nomatch h
  | n + 1, none, e, h => by
    have top (d : Bool) : offset n d < len (n + 1) ∧
        edgeAt (n + 1) (offset n d) = (inside n d (root n), root (n + 1)) :=
      ⟨block_lt n d (Nat.zero_lt_succ _), edgeAt_block n d (Nat.zero_lt_succ _)⟩
    cases mem_cons_cases h with
    | inl eq => cases eq; exact top false
    | inr rest => cases mem_cons_cases rest with
      | inl eq => cases eq; exact top true
      | inr empty => exact nomatch empty
  | n + 1, some (d, v), e, h => by
    obtain ⟨f, mem, eq⟩ := preimage_of_mem_map (g := liftEdge n d) h
    cases eq
    obtain ⟨bound, read⟩ := treeUps_edge n v f mem
    have j := Nat.succ_lt_succ bound
    refine ⟨block_lt n d j, (edgeAt_block n d j).trans ?_⟩
    change (inside n d (edgeAt n f.2).1, inside n d (edgeAt n f.2).2) = _
    rw [read]
    rfl

/-- Two listings at the same position have the same child and parent. -/
theorem treeUps_oneLink (n : Nat) : ∀ a b a' b' i,
    (a, i) ∈ treeUps n b → (a', i) ∈ treeUps n b' →
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  intro a b a' b' i h h'
  have eq := (treeUps_edge n b (a, i) h).2.symm.trans (treeUps_edge n b' (a', i) h').2
  exact Or.inl ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-- Reach from the leaves within the given number of steps. -/
abbrev reach (n : Nat) (w : List Bool) :=
  Law.orbit (keptThreshold (fun _ => 1) (treeUps n) w) (leaves n)

/-- If the tests agree after mapping at every listed member, the two lists have equal passing counts. -/
theorem count_mapped {A B : Type} (g : A → B) (p : B → Bool) (q : A → Bool) :
    ∀ xs : List A, (∀ x, x ∈ xs → p (g x) = q x) →
      Tolerance.countTrue p (xs.map g) = Tolerance.countTrue q xs
  | [], _ => rfl
  | x :: xs, h => by
    change (bif p (g x) then _ + 1 else _) = (bif q x then _ + 1 else _)
    rw [h x (.head _), count_mapped g p q xs (fun y m => h y (.tail _ m))]

/-- If the course agrees with a local course on the subtree's link positions, the orbit
inside that subtree agrees with its own leaf-started orbit at every step. -/
theorem reach_inside (n : Nat) (d : Bool) (w u : List Bool)
    (agree : ∀ i, i < len n → entry w (offset n d + (i + 1)) = entry u i) :
    ∀ m v, reach (n + 1) w m (inside n d v) = reach n u m v
  | 0, _ => rfl
  | m + 1, v => by
    change (reach (n + 1) w m (inside n d v) || Nat.ble 1 (Tolerance.countTrue _
      ((treeUps n v).map (liftEdge n d)))) =
      (reach n u m v || Nat.ble 1 (Tolerance.countTrue _ (treeUps n v)))
    rw [reach_inside n d w u agree m v]
    apply congrArg (fun k => reach n u m v || Nat.ble 1 k)
    apply count_mapped
    intro e mem
    change (entry w (offset n d + (e.2 + 1)) && reach (n + 1) w m (inside n d e.1)) = _
    rw [agree _ (treeUps_edge n v e mem).1, reach_inside n d w u agree m e.1]

/-- A two-entry list meets threshold one exactly when at least one entry passes the Boolean test. -/
theorem threshold_pair {A : Type} (p : A → Bool) (a b : A) :
    Nat.ble 1 (Tolerance.countTrue p [a, b]) = (p a || p b) := by
  change Nat.ble 1 (bif p a then (bif p b then 1 else 0) + 1 else
    (bif p b then 1 else 0)) = _
  cases h : p a <;> cases h' : p b <;> rfl

/-- On any course at depth `n + 1`, the root is reached one step later exactly when it was already reached
or a child was reached and its link into the root is kept. -/
theorem reach_root_step (n : Nat) (w : List Bool) (m : Nat) :
    reach (n + 1) w (m + 1) (root (n + 1)) =
      (reach (n + 1) w m (root (n + 1)) ||
       ((entry w 0 && reach (n + 1) w m (inside n false (root n))) ||
        (entry w (len n + 1) && reach (n + 1) w m (inside n true (root n))))) :=
  congrArg (reach (n + 1) w m (root (n + 1)) || ·) (threshold_pair _ _ _)

/-- Reading position `k + i` on any course reads position `i` after dropping its first `k` entries. -/
theorem entry_drop : ∀ k (w : List Bool) i, entry w (k + i) = entry (w.drop k) i
  | 0, w, i => by rw [Nat.zero_add]; rfl
  | _ + 1, [], _ => rfl
  | k + 1, _ :: w, i => by rw [Nat.succ_add]; exact entry_drop k w i

/-- On any course and at any step, the inward subtree orbit agrees with the local orbit after dropping
the branch offset and the leading link. -/
theorem reach_inside_drop (n : Nat) (d : Bool) (w : List Bool) (m : Nat) (v : Vertex n) :
    reach (n + 1) w m (inside n d v) = reach n (w.drop (offset n d + 1)) m v :=
  reach_inside n d w _ (fun i _ => by
    rw [← entry_drop, Nat.succ_add (offset n d) i]
    rfl) m v

/-- On every course the root of the depth-n web is unreached at every earlier step. -/
theorem root_before : ∀ m n (w : List Bool), m < n → reach n w m (root n) = false
  | _, 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _, _ => rfl
  | m + 1, n + 1, w, h => by
    rw [reach_root_step, root_before m (n + 1) w (Nat.lt_trans (Nat.lt_succ_self _) h),
      reach_inside_drop, reach_inside_drop, root_before m n _ (Nat.lt_of_succ_lt_succ h),
      root_before m n _ (Nat.lt_of_succ_lt_succ h)]
    cases entry w 0 <;> cases entry w (len n + 1) <;> rfl

/-- On every course in the depth-n tree, first arrival of the root at distance n equals
reach from the leaves by step n. At depth zero the root itself is a leaf. -/
theorem exactly_root (n : Nat) (w : List Bool) :
    WebSubcritical.exactly (treeUps n) w (leaves n) n (root n) = reach n w n (root n) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (reach (n + 1) w (n + 1) (root (n + 1)) && !reach (n + 1) w n (root (n + 1))) = _
    rw [root_before n (n + 1) w (Nat.lt_succ_self n)]
    exact Bool.and_true _

/-- Reading below the length of the first course gives the same bit after a second course is appended. -/
theorem entry_append_left : ∀ (l r : List Bool) i, i < l.length → entry (l ++ r) i = entry l i
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => entry_append_left l r i (Nat.lt_of_succ_lt_succ h)

/-- Reading beyond the first course by offset `i` in a concatenation gives position `i` in the second course. -/
theorem entry_append_right (l r : List Bool) (i : Nat) :
    entry (l ++ r) (l.length + i) = entry r i := by
  rw [entry_drop, drop_append_length]

/-- The link bit and subtree selected by one path direction, left for false and right for true. -/
def branchAt (a : Bool) (l : Tree) (b : Bool) (r : Tree) : Bool → Bool × Tree
  | false => (a, l)
  | true => (b, r)

/-- If the left subtree is full at depth n, reading an in-block position on either side
of the node reads the corresponding link or subtree bit in that branch's code. -/
theorem branch_entry (n : Nat) (a : Bool) (l : Tree) (b : Bool) (r : Tree) (hl : Full n l)
    (d : Bool) (j : Nat) (hj : j < len n + 1) :
    entry (code (.node a l b r)) (offset n d + j) = entry (branchCode (branchAt a l b r d)) j := by
  have lengthLeft : (a :: code l).length = len n + 1 := congrArg Nat.succ (code_length n l hl)
  cases d
  · change entry ((a :: code l) ++ (b :: code r)) (0 + j) = _
    rw [Nat.zero_add]
    exact entry_append_left _ _ j (lengthLeft.symm ▸ hj)
  · change entry ((a :: code l) ++ (b :: code r)) ((len n + 1) + j) = _
    rw [← lengthLeft]
    exact entry_append_right _ _ _

/-- On every full configuration, being joined is the root's reach from the leaves at its depth. -/
theorem joined_root : ∀ n t, Full n t → joined t = reach n (code t) n (root n)
  | 0, .leaf, _ => rfl
  | 0, .node _ _ _ _, h => False.elim h
  | _ + 1, .leaf, h => False.elim h
  | n + 1, .node a l b r, h => by
    let w := code (.node a l b r)
    have read := branch_entry n a l b r h.1
    change (a && joined l || b && joined r) = reach (n + 1) w (n + 1) (root (n + 1))
    rw [reach_root_step, root_before n (n + 1) w (Nat.lt_succ_self n),
      reach_inside n false w (code l) (fun i hi => read false (i + 1) (Nat.succ_lt_succ hi)),
      reach_inside n true w (code r) (fun i hi => read true (i + 1) (Nat.succ_lt_succ hi)),
      ← joined_root n l h.1, ← joined_root n r h.2]
    have hb : entry w (len n + 1) = b := read true 0 (Nat.zero_lt_succ _)
    rw [hb]
    rfl

/-- For common natural link weights, the joined mass at depth n is the course mass of inward root reach at step n. -/
theorem reached_web (p q n : Nat) :
    reached p q n = mass (Typicality.courses (len n)) (Typicality.weight p q)
      (fun w => reach n w n (root n)) := by
  rw [code_mass]
  apply mass_congr_mem
  intro t mem
  change (if joined t = true then weight p q t else 0) = _
  rw [joined_root n t (full_of_mem n t mem)]

/-- Under common natural link weights `p, q`, the full ensemble at depth n has mass `(p + q) ^ len n`. -/
theorem whole_closed (p q n : Nat) : whole p q n = (p + q) ^ len n :=
  (code_mass p q n (fun _ => true)).symm.trans (whole_typical p q (len n))

/-- At fixed depth and natural weights satisfying `p * q' ≤ p' * q`, the joined share
under `p' : q'` is at least the joined share under `p : q`, expressed by cross-multiplication. -/
theorem reached_share_mono {p q p' q' : Nat} (order : p * q' ≤ p' * q) (n : Nat) :
    reached p q n * whole p' q' n ≤ reached p' q' n * whole p q n := by
  rw [reached_web, reached_web, whole_closed, whole_closed,
    ← whole_typical p' q', ← whole_typical p q]
  exact kept_share_mono (fun _ => 1) (treeUps n) (leaves n) (root n) n order (len n)

/-! ## Reach from the root on the same links facing outward -/

/-- Enumerate the root and all vertices in its two subtrees down to the given depth. -/
def vertices : (n : Nat) → List (Vertex n)
  | 0 => [()]
  | n + 1 => none :: (openSteps [true, false] (vertices n)).map some

/-- Every vertex at the given tree depth occurs in the enumeration. -/
theorem mem_vertices : ∀ n (v : Vertex n), v ∈ vertices n
  | 0, () => .head _
  | _ + 1, none => .head _
  | n + 1, some (d, v) => .tail _ (ListTests.mem_map_of
      (mem_openSteps (ListTests.mem_bools d) (mem_vertices n v)))

/-- Decide vertex equality by comparing the successive branch choices at the given depth. -/
def vertexDecEq : (n : Nat) → DecidableEq (Vertex n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    letI := vertexDecEq n
    inferInstanceAs (DecidableEq (Option (Bool × Vertex n)))

/-- The same positions now carry links from a parent into its children. -/
def forwardUps (n : Nat) (v : Vertex n) : List (Vertex n × Nat) :=
  letI := vertexDecEq n
  joinMap (fun b => ((treeUps n b).filter (fun e => decide (e.1 = v))).map
    (fun e => (b, e.2))) (vertices n)

/-- A link is listed in the outward web exactly when the inward web lists its reverse at the same position. -/
theorem forwardUps_iff (n : Nat) (a b : Vertex n) (i : Nat) :
    (b, i) ∈ forwardUps n a ↔ (a, i) ∈ treeUps n b := by
  letI := vertexDecEq n
  let group := fun (v : Vertex n) => ((treeUps n v).filter (fun e => decide (e.1 = a))).map
    (fun e => (v, e.2))
  change (b, i) ∈ joinMap group (vertices n) ↔ _
  constructor
  · intro h
    obtain ⟨v, _, member⟩ := FinerTraces.of_mem_joinMap h
    obtain ⟨⟨x, j⟩, kept, same⟩ := preimage_of_mem_map (g := fun e : Vertex n × Nat => (v, e.2)) member
    obtain ⟨listed, eq⟩ := ListTests.mem_filter_iff.mp kept
    have hx : x = a := of_decide_eq_true eq
    cases hx
    cases same
    exact listed
  · intro listed
    apply mem_joinMap group _ (mem_vertices n b)
    apply ListTests.mem_map_of (x := (a, i))
    exact ListTests.mem_filter_iff.mpr ⟨listed, decide_eq_true rfl⟩

/-- The outward web's initial state, true exactly at the root. -/
def atRoot (n : Nat) (v : Vertex n) : Bool :=
  @decide (v = root n) (vertexDecEq n v (root n))

/-- Threshold-one outward reach from the root to the given vertex by step m on course w. -/
abbrev forwardReach (n : Nat) (v : Vertex n) (m : Nat) (w : List Bool) :=
  Law.orbit (keptThreshold (fun _ => 1) (forwardUps n) w) (atRoot n) m v

/-- Number of links on the path from the root to the vertex. -/
def pathLength : (n : Nat) → Vertex n → Nat
  | 0, _ => 0
  | _ + 1, none => 0
  | n + 1, some (_, v) => pathLength n v + 1

/-- Test the configuration's link bits along the path to the vertex. The empty path passes,
and attempting to descend past a configuration leaf fails. -/
def keptPathTo : (n : Nat) → Tree → Vertex n → Bool
  | 0, _, _ => true
  | _ + 1, _, none => true
  | _ + 1, .leaf, some _ => false
  | n + 1, .node a l b r, some (d, v) =>
    let side := branchAt a l b r d
    side.1 && keptPathTo n side.2 v

/-- The empty path has length zero and passes the link test in every configuration. -/
theorem root_path (n : Nat) (t : Tree) :
    pathLength n (root n) = 0 ∧ keptPathTo n t (root n) = true := by
  cases n <;> cases t <;> exact ⟨rfl, rfl⟩

/-- Each vertex is the root or is listed as a child of some parent at a link position. -/
theorem root_or_parent : ∀ n (u : Vertex n), u = root n ∨ ∃ b i, (u, i) ∈ treeUps n b
  | 0, () => .inl rfl
  | _ + 1, none => .inl rfl
  | n + 1, some (d, v) => by
    apply Or.inr
    cases root_or_parent n v with
    | inl eq =>
      cases eq
      refine ⟨root (n + 1), offset n d, ?_⟩
      cases d
      · exact .head _
      · exact .tail _ (.head _)
    | inr h =>
      obtain ⟨b, i, mem⟩ := h
      exact ⟨inside n d b, offset n d + (i + 1), ListTests.mem_map_of (f := liftEdge n d) mem⟩

/-- On a full configuration, a listed child is one link deeper than its parent. Its path
passes exactly when the parent's path passes and the child's link bit is kept. -/
theorem path_at_edge : ∀ n (t : Tree) (b : Vertex n) (e : Vertex n × Nat),
    Full n t → e ∈ treeUps n b →
    pathLength n e.1 = pathLength n b + 1 ∧
    keptPathTo n t e.1 = (keptPathTo n t b && entry (code t) e.2)
  | 0, _, _, _, _, mem => nomatch mem
  | _ + 1, .leaf, _, _, h, _ => False.elim h
  | n + 1, .node a l b r, none, e, full, mem => by
    let t := Tree.node a l b r
    have top (d : Bool) : pathLength (n + 1) (inside n d (root n)) = 1 ∧
        keptPathTo (n + 1) t (inside n d (root n)) = entry (code t) (offset n d) := by
      let side := branchAt a l b r d
      refine ⟨congrArg Nat.succ (root_path n side.2).1, ?_⟩
      change (side.1 && keptPathTo n side.2 (root n)) = _
      rw [(root_path n side.2).2, Bool.and_true]
      exact (branch_entry n a l b r full.1 d 0 (Nat.zero_lt_succ _)).symm
    cases mem_cons_cases mem with
    | inl eq => cases eq; exact top false
    | inr rest => cases mem_cons_cases rest with
      | inl eq => cases eq; exact top true
      | inr empty => exact nomatch empty
  | n + 1, .node a l b r, some (d, v), e, full, mem => by
    let side := branchAt a l b r d
    have fullSide : Full n side.2 := by
      cases d
      · exact full.1
      · exact full.2
    obtain ⟨f, listed, eq⟩ := preimage_of_mem_map (g := liftEdge n d) mem
    cases eq
    obtain ⟨depth, path⟩ := path_at_edge n side.2 v f fullSide listed
    refine ⟨congrArg Nat.succ depth, ?_⟩
    change (side.1 && keptPathTo n side.2 f.1) = ((side.1 && keptPathTo n side.2 v) &&
      entry (code (.node a l b r)) (offset n d + (f.2 + 1)))
    rw [path, branch_entry n a l b r full.1 d (f.2 + 1)
      (Nat.succ_lt_succ (treeUps_edge n v f listed).1)]
    change (side.1 && (_ && entry (code side.2) f.2)) = ((side.1 && _) && entry (code side.2) f.2)
    cases side.1 <;> rfl

/-- On a full configuration the outward web reaches a vertex by step m exactly when its path
has length at most m and every link on that path is kept. -/
theorem forwardReach_iff {n : Nat} {t : Tree} (full : Full n t) (u : Vertex n) (m : Nat) :
    forwardReach n u m (code t) = true ↔ pathLength n u ≤ m ∧ keptPathTo n t u = true := by
  letI := vertexDecEq n
  refine (kept_reach (forwardUps n) (code t) (atRoot n) m u).trans ?_
  constructor
  · intro h
    induction h with
    | start start =>
      have eq := of_decide_eq_true (show decide (_ = root n) = true from start)
      cases eq
      exact ⟨Nat.le_of_eq (root_path n t).1, (root_path n t).2⟩
    | stay _ ih => exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
    | @link j a b i _ mem on ih =>
      obtain ⟨dist, pass⟩ := path_at_edge n t a (b, i) full ((forwardUps_iff n b a i).mp mem)
      exact ⟨dist.symm ▸ Nat.succ_le_succ ih.1, pass.trans (bool_and_true ih.2 on)⟩
  · induction m generalizing u with
    | zero =>
      intro ⟨le, _⟩
      cases root_or_parent n u with
      | inl eq => cases eq; exact .start (decide_eq_true rfl)
      | inr h =>
        obtain ⟨b, i, mem⟩ := h
        have dist := (path_at_edge n t b (u, i) full mem).1
        exact False.elim (Nat.not_succ_le_zero _ (dist ▸ le))
    | succ m ih =>
      intro ⟨le, pass⟩
      cases root_or_parent n u with
      | inl eq =>
        cases eq
        exact .stay (ih _ ⟨(root_path n t).1.symm ▸ Nat.zero_le _, pass⟩)
      | inr h =>
        obtain ⟨b, i, mem⟩ := h
        obtain ⟨dist, test⟩ := path_at_edge n t b (u, i) full mem
        have both := bool_of_and_true (test.symm.trans pass)
        exact .link (ih b ⟨Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq dist.symm) le), both.1⟩)
          ((forwardUps_iff n u b i).mpr mem) both.2

/-- On a full configuration the tree's path test equals outward reach at the path's length. -/
theorem keptPathTo_forwardReach {n : Nat} {t : Tree} (full : Full n t) (u : Vertex n) :
    keptPathTo n t u = forwardReach n u (pathLength n u) (code t) :=
  bool_eq_of_iff ⟨fun pass => (forwardReach_iff full u _).mpr ⟨Nat.le_refl _, pass⟩,
    fun reached => ((forwardReach_iff full u _).mp reached).2⟩

/-- For any two vertices of the depth-n tree and any two step counts, under common natural
weights on kept and dropped links, the two outward reach events from the root are positively
correlated on the configuration ensemble, and so are their complements. -/
theorem forward_reach_correlate (p q n : Nat) (u v : Vertex n) (j k : Nat) :
    mass (confs n) (weight p q) (fun t => forwardReach n u j (code t)) *
      mass (confs n) (weight p q) (fun t => forwardReach n v k (code t)) ≤
    mass (confs n) (weight p q)
      (fun t => forwardReach n u j (code t) && forwardReach n v k (code t)) * whole p q n ∧
    mass (confs n) (weight p q) (fun t => !forwardReach n u j (code t)) *
      mass (confs n) (weight p q) (fun t => !forwardReach n v k (code t)) ≤
    mass (confs n) (weight p q)
      (fun t => !forwardReach n u j (code t) && !forwardReach n v k (code t)) * whole p q n := by
  let ups := forwardUps n
  let threshold := fun _ : Vertex n => 1
  have h := (ensemble_correlate (rel := fun s s' : Vertex n → Bool => ∀ a, s a = true → s' a = true)
    (g := keptThreshold threshold ups) (start := fun _ => atRoot n)
    (read₁ := fun s => s u) (read₂ := fun s => s v)
    (fun _ _ _ ab bc a h => bc a (ab a h))
    (fun w s s' sub a => keptThreshold_mono threshold ups w s s' sub a)
    (fun _ _ below s a => keptThreshold_more threshold ups below s a)
    (fun _ _ _ _ h => h) (fun _ _ sub => sub u) (fun _ _ sub => sub v)
    (weight_product p q) j k (len n))
  rw [← code_mass p q n (forwardReach n u j), ← code_mass p q n (forwardReach n v k),
    ← code_mass p q n (fun w => forwardReach n u j w && forwardReach n v k w),
    ← code_mass p q n (fun w => !forwardReach n u j w),
    ← code_mass p q n (fun w => !forwardReach n v k w),
    ← code_mass p q n (fun w => !forwardReach n u j w && !forwardReach n v k w), whole_closed]
  exact h

/-- Under common natural weights for kept and dropped links on depth-n configurations,
the all-kept path events at any two vertices are positively correlated, as are their failures. -/
theorem keptPaths_correlate (p q n : Nat) (u v : Vertex n) :
    let M := mass (confs n) (weight p q)
    let A := fun t => keptPathTo n t u
    let B := fun t => keptPathTo n t v
    M A * M B ≤ M (fun t => A t && B t) * whole p q n ∧
    M (fun t => !A t) * M (fun t => !B t) ≤ M (fun t => !A t && !B t) * whole p q n := by
  dsimp only
  have transfer (f : Bool → Bool → Bool) :
      mass (confs n) (weight p q) (fun t => f (keptPathTo n t u) (keptPathTo n t v)) =
      mass (confs n) (weight p q) (fun t =>
        f (forwardReach n u (pathLength n u) (code t)) (forwardReach n v (pathLength n v) (code t))) := by
    apply mass_congr_mem
    intro t mem
    have full := full_of_mem n t mem
    change (if f (keptPathTo n t u) (keptPathTo n t v) = true then _ else _) = _
    rw [keptPathTo_forwardReach full u, keptPathTo_forwardReach full v]
  rw [transfer (fun x _ => x), transfer (fun _ y => y), transfer Bool.and,
    transfer (fun x _ => !x), transfer (fun _ y => !y), transfer (fun x y => !x && !y)]
  exact forward_reach_correlate p q n u v (pathLength n u) (pathLength n v)

/-- The coded configurations are a repetition-free listing of exactly the prescribed courses. -/
theorem code_listing (n : Nat) :
    TypicalRuns.Listing (fun w => w ∈ Typicality.courses (len n)) ((confs n).map code) := by
  let codes := (confs n).map code
  let words := Typicality.courses (len n)
  have copy (w : List Bool) :
      mass codes (dirac w) (fun _ => true) = mass words (dirac w) (fun _ => true) :=
    (mass_eq_total (dirac w) (fun _ => true) codes).trans ((total_map code (dirac w) _).trans
      ((code_total n (dirac w)).symm.trans (mass_eq_total (dirac w) (fun _ => true) words).symm))
  constructor
  · apply SituationTraces.distinct_of_occ
    intro w
    have eq : Situations.occ codes w = mass words (dirac w) (fun _ => true) :=
      (mass_eq_sum (dirac w) (fun _ => true) codes).symm.trans (copy w)
    rw [eq]
    apply Nat.le_of_not_lt
    intro two
    have mem := (mem_of_mass_dirac_pos (Nat.lt_trans Nat.zero_lt_one two)).1
    have one : mass words (dirac w) (fun _ => true) = 1 :=
      SurvivingDraws.mass_dirac_at (TypicalRuns.distinct_courses (len n)) mem (fun _ => true)
    exact Nat.not_lt_of_ge (Nat.le_of_eq one) two
  · intro w
    exact ⟨fun h => (mem_of_mass_dirac_pos ((copy w) ▸ mass_dirac_pos rfl h)).1,
      fun h => (mem_of_mass_dirac_pos ((copy w).symm ▸ mass_dirac_pos rfl h)).1⟩

/-- Each listed course of the prescribed length occurs once among the coded configurations.
The conversion to the library's numerical count unfolds `List.countP.go`. -/
theorem code_count_once (n : Nat) (w : List Bool) (mem : w ∈ Typicality.courses (len n)) :
    ((confs n).map code).count w = 1 := by
  let hit := fun x : List Bool => if decide (x = w) = true then 1 else 0
  have same : ∀ x y : List Bool, (x == y) = true ↔ x = y := by
    intro x
    induction x with
    | nil =>
      intro y
      cases y with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | cons a x ih =>
      intro y
      cases y with
      | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      | cons b y =>
        cases a <;> cases b <;> first
        | exact ⟨fun h => congrArg (List.cons _) ((ih y).mp h),
            fun h => (ih y).mpr (List.cons.inj h).2⟩
        | exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  have count (xs : List (List Bool)) (k : Nat) :
      List.countP.go (fun x => x == w) xs k = k + total xs hit := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      change (bif x == w then List.countP.go _ xs (k + 1) else List.countP.go _ xs k) =
        k + (hit x + total xs hit)
      have compare := bool_eq_of_iff ((same x w).trans ⟨decide_eq_true, of_decide_eq_true⟩)
      change _ = k + ((if decide (x = w) = true then 1 else 0) + _)
      rw [show (x == w) = decide (x = w) from compare]
      cases decide (x = w)
      · exact (ih k).trans (congrArg (k + ·) (Nat.zero_add _).symm)
      · exact (ih (k + 1)).trans (Nat.add_assoc _ _ _)
  calc
    _ = total ((confs n).map code) hit := (count _ 0).trans (Nat.zero_add _)
    _ = mass ((confs n).map code) (fun _ => 1) (fun x => decide (x = w)) :=
      (mass_eq_total ..).symm
    _ = 1 := mass_single (fun _ => 1) w (code_listing n).1 (((code_listing n).2 w).mpr mem)

/-- Test whether every course of the prescribed length occurs once among the codes. -/
def codesOnce (n : Nat) : Bool :=
  let codes := (confs n).map code
  (Typicality.courses (len n)).all (fun w => codes.count w == 1)

/-- Every course of the prescribed length occurs once among the codes in the enumerations at depths 0, 1, and 2. -/
theorem coding_small : codesOnce 0 = true ∧ codesOnce 1 = true ∧ codesOnce 2 = true := by decide

end Becoming.TreeWeb

namespace Becoming.TreeThreshold

open TreeWeb

/-- For all natural link weights p, q and depths n, the tree's first-moment bound is the
in-degree-two case of the web bound on the tree's own child-to-parent web. -/
theorem share_le_first_moment (p q n : Nat) :
    reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n :=
  by
    rw [reached_web, whole_closed, ← WebSubcritical.event_mass_congr p q (len n) (exactly_root n)]
    exact WebSubcritical.target_bound p q (len n) n 2 (root n)
      (treeUps_degree n) (treeUps_oneLink n) (leaves n)

end Becoming.TreeThreshold
