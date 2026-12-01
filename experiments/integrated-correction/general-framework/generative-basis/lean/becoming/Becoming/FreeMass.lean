import Becoming.SurvivingDraws
import Becoming.UnseenOnAverage
import Becoming.Population
import Becoming.FinerTraces

/-!
# What an independent sample leaves unread
AI-written (row PL, 29 November 2026; `half_given_blind` and its two helpers by row MP,
30 November 2026).

The record fixes a lumped fit at the lumps it reaches. In the full Boolean lumped
class, a fit can miss on every unread lump at once. This identifies the largest
error compatible with the record and gives its exact mean under independent draws.

* `free_iff_undetermined` identifies an unread lump with a value left undetermined
  in the full lumped class, using `Learning.determines_lumped_iff` and two distinct
  outputs. `errs_only_where_free` uses `Learning.lumped_world_right` for the seen
  lumps. `fit_error_le_free` bounds a fit's miss mass, and `free_twin_error_eq`
  attains it. A selector through agreement on the record that selects the world
  also selects its twin (`free_all_wrong`). The three Boolean tables
  of `separate_twins` allow either unread bit to flip singly and forbid flipping both.
* For independent draws from one source of positive total weight W, let pₖ be the
  probability of lump k and M_m the unread probability after m draws.
  `expected_free_mass` gives E[M_m] = Σₖ pₖ(1−pₖ)^m by `SurvivingDraws.mass_all`
  and `SurvivingDraws.sum_swap`. `worst_fit_expected` shows this is attained by
  choosing the twin separately for each record of the fixed world.
* `good_turing` gives E[N₁(m+1)] = (m+1)·E[M_m], where N₁ counts lumps seen
  exactly once. This identity compares means across records and gives no bound on
  one record's spread. For m > 0, N₁(m)/m targets E[M_(m−1)]. Dividing the free
  and singleton counting identities by W^(m+1) and (m+1)W^(m+1), respectively,
  gives the same mean missing mass. `good_turing_closed` gives its singleton
  numerator. `grouped_example` computes both numerators and shows what fails
  when later draws copy the first. Good (1953) credited Turing for the estimator.
* With independent fair lump labels, the mean mass of misses on unread lumps is
  half the mean unread mass. `record_half` fixes the raw record, `fair_unread_error`
  averages over independent draws and coins, and `record_half` calls `unread_bit` at the
  queried lump. `unread_bit` is a case of `half_given_blind`: at a listed key, an event
  that takes the same value on tables agreeing off that key holds with each label on
  exactly half of its tables. `shared_label_example`
  gives zero misses when two lumps share one fair label. The no-free-lunch
  lineage is Wolpert (1996) and Schaffer (1994).
* `shattering_wall` fixes one realizable target on 2m distinct shattered questions.
  For m > 0, after m independent uniform draws and independent private coins of
  positive total weight, its mean risk is at least 1/4, and its risk reaches 1/8 on
  at least 1/7 of trial weight. The proof uses `SurvivingDraws.mass_any_le` to
  count seen questions, `record_half` to average labels, and
  `SurvivingDraws.eighth_tail` for the tail. These constants are from Shalev-Shwartz
  and Ben-David (2014, Theorem 5.1), following Ehrenfeucht, Haussler, Kearns and
  Valiant (1989). The VC upper side is not proved here.
-/

namespace Becoming.FreeMass

open ConditionalWeights SurvivingDraws Learning Learning.Training

variable {X K V R : Type}

/-- True exactly when every recorded question belongs to a different lump from x. -/
def freeAt [DecidableEq K] (π : X → K) (x : X) (c : List (X × Unit)) : Bool :=
  c.all (fun p => !decide (π p.1 = π x))

/-- Two possible output values suffice to identify absence of a lump with failure
of determination in the full class of functions respecting that lumping. -/
theorem free_iff_undetermined [DecidableEq K] (π : X → K) (x : X) (c : List (X × Unit))
    {y z : V} (two : y ≠ z) :
    freeAt π x c = true ↔ ¬ Determines (Lumped (V := V) π) (fun i => (i, ()) ∈ c) x := by
  have raw (i : X) : i ∈ c.map Prod.fst ↔ (i, ()) ∈ c := by
    constructor
    · intro mem
      obtain ⟨⟨d, _⟩, dm, rfl⟩ := ListTests.mem_map_iff.mp mem
      exact dm
    · exact fun mem => ListTests.mem_map_of (f := Prod.fst) mem
  constructor
  · intro free fixed
    have projected : Determines (Lumped (V := V) π) (· ∈ c.map Prod.fst) x :=
      fun f g hf hg agree => fixed f g hf hg (fun i mem => agree i ((raw i).mpr mem))
    obtain ⟨d, dm, tie⟩ := (determines_lumped_iff two).mp projected
    exact not_decide_iff.mp (ListTests.all_sound _ free (d, ()) ((raw d).mp dm)) tie
  · intro unfixed
    exact ListTests.all_complete _ fun p mem => not_decide_iff.mpr fun tie =>
      unfixed (lumped_determines ⟨p.1, mem, tie⟩)

/-- For a lumped world and a lumped fit agreeing on the record, each miss
is at an unread lump. -/
theorem errs_only_where_free [DecidableEq K] {π : X → K} {f g : X → V} {c : List (X × Unit)}
    (world : Lumped π f) (lumped : Lumped π g) (fits : AgreeOn (fun i => (i, ()) ∈ c) g f)
    {x : X} (miss : g x ≠ f x) : freeAt π x c = true := by
  apply ListTests.all_complete
  intro ⟨d, _⟩ mem
  exact not_decide_iff.mpr fun same => miss (lumped_world_right world lumped fits mem same)

/-- Reverse the given Boolean rule on every unread lump, keeping it elsewhere. -/
def freeTwin [DecidableEq K] (π : X → K) (g : X → Bool) (c : List (X × Unit)) (x : X) :=
  bif freeAt π x c then !(g x) else g x

/-- In the full Boolean lumped class, the twin flips the given fit on every
unread lump. Taking g as the world makes this twin selected and wrong there.
This simultaneous, lump-respecting construction is told beside `Learning.every_free`,
`Unread.twin_selected` and `Learning.Training.unselected_beyond_data`: their
freedom premise concerns one input. Also told beside `SeekingOffSupport.off_support_twin`,
which prescribes labels at all questions of zero source weight. -/
theorem free_all_wrong [DecidableEq K] {π : X → K} {c : List (X × Unit)} {g : X → Bool}
    {select : (X → Bool) → Prop} (lumped : Lumped π g) (chosen : select g)
    (through : Through (AgreeOn (fun i => (i, ()) ∈ c)) select) :
    let h := freeTwin π g c
    Lumped π h ∧ select h ∧ AgreeOn (fun i => (i, ()) ∈ c) h g ∧
      ∀ x, freeAt π x c = true → h x = !(g x) := by
  let h := freeTwin π g c
  have agree : AgreeOn (fun i => (i, ()) ∈ c) h g := by
    intro x mem
    cases e : freeAt π x c with
    | false => unfold h freeTwin; rw [e]; rfl
    | true => exact absurd rfl (not_decide_iff.mp (ListTests.all_sound _ e (x, ()) mem))
  refine ⟨?_, (through h g agree).mpr chosen, agree, ?_⟩
  · intro x y tie
    have eq := congrArg (fun k => c.all (fun p => !decide (π p.1 = k))) tie
    change freeAt π x c = freeAt π y c at eq
    unfold freeTwin
    rw [eq, lumped x y tie]
  · intro x free
    unfold freeTwin
    rw [free]
    rfl

/-- The class {00, 10, 01} on two separate, unread lumps contains the zero
world and a twin flipping either bit alone. It contains no simultaneous twin. -/
theorem separate_twins :
    let C := fun h : Bool → Bool => h false = false ∨ h true = false
    C (fun _ => false) ∧
    (∀ x : Bool, freeAt id x [] = true ∧ ∃ h, C h ∧ h x = true ∧ h (!x) = false) ∧
    ¬ ∃ h, C h ∧ ∀ x, h x = true := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro x
    cases x with
    | false => exact ⟨rfl, Bool.not, Or.inr rfl, rfl, rfl⟩
    | true => exact ⟨rfl, id, Or.inl rfl, rfl, rfl⟩
  · intro ⟨h, member, both⟩
    exact member.elim (fun off => Bool.noConfusion (off.symm.trans (both false)))
      (fun off => Bool.noConfusion (off.symm.trans (both true)))

/-- The mass of all misses of a consistent lumped fit is bounded by the source
mass of the unread lumps. -/
theorem fit_error_le_free [DecidableEq K] {π : X → K} {f g : X → Bool} {c : List (X × Unit)}
    (world : Lumped π f) (lumped : Lumped π g) (fits : AgreeOn (fun i => (i, ()) ∈ c) g f)
    (xs : List X) (w : X → Nat) :
    mass xs w (fun x => g x != f x) ≤ mass xs w (fun x => freeAt π x c) := by
  apply mass_mono
  intro x _ miss
  apply errs_only_where_free world lumped fits
  intro eq
  exact Bool.noConfusion ((ListTests.false_of_not miss).symm.trans ((Narrowing.beq_true_iff _ _).mpr eq))

/-- The explicit twin is a consistent lumped fit attaining the entire unread mass. -/
theorem free_twin_error_eq [DecidableEq K] (π : X → K) (f : X → Bool) (world : Lumped π f)
    (c : List (X × Unit)) (xs : List X) (w : X → Nat) :
    let h := freeTwin π f c
    Lumped π h ∧ AgreeOn (fun i => (i, ()) ∈ c) h f ∧
      mass xs w (fun x => h x != f x) = mass xs w (fun x => freeAt π x c) := by
  obtain ⟨lumped, _, fits, flip⟩ := free_all_wrong (c := c) (select := fun _ => True)
    world True.intro (fun _ _ _ => Iff.rfl)
  refine ⟨lumped, fits, Nat.le_antisymm (fit_error_le_free world lumped fits xs w) ?_⟩
  apply mass_mono
  intro x _ free
  change (freeTwin π f c x != f x) = true
  rw [flip x free]
  cases f x <;> rfl

/-- Swapping the query and record totals counts the chance that every one
of m independent draws avoids the query's lump. -/
theorem expected_free_mass [DecidableEq K] (π : X → K) (xs : List X) (w : X → Nat) (m : Nat) :
    total (draws xs m) (fun c => drawWeight w c * mass xs w (fun x => freeAt π x c)) =
      total xs (fun x => w x * mass xs w (fun y => !decide (π y = π x)) ^ m) := by
  calc
    _ = weightedSum (draws xs m) (drawWeight w) (fun c =>
        weightedSum xs w (fun x => (freeAt π x c).toNat)) :=
      sum_congr fun c => (sum_indicator xs w _).symm
    _ = _ := sum_swap _ _ _ _ _
    _ = _ := sum_congr fun x => (sum_indicator _ _ _).trans (mass_all w xs (fun y => !decide (π y = π x)) m)

/-- Over fits chosen separately for each record of one fixed world, the mean
miss mass is bounded by the occupancy sum. The explicit twin attains it for
that world and may use its labels on the unread lumps. -/
theorem worst_fit_expected [DecidableEq K] (π : X → K) (xs : List X) (w : X → Nat) (m : Nat)
    (f : X → Bool) (world : Lumped π f) :
    let Fits := fun (g : List (X × Unit) → X → Bool) =>
      ∀ c, Lumped π (g c) ∧ AgreeOn (fun i => (i, ()) ∈ c) (g c) f
    let error := fun (g : List (X × Unit) → X → Bool) =>
      weightedSum (draws xs m) (drawWeight w) (fun c => mass xs w (fun x => g c x != f x))
    let bound := total xs (fun x => w x * mass xs w (fun y => !decide (π y = π x)) ^ m)
    (∀ g, Fits g → error g ≤ bound) ∧ Fits (freeTwin π f) ∧ error (freeTwin π f) = bound := by
  have twin := free_twin_error_eq π f world
  refine ⟨?_, fun c => ⟨(twin c xs w).1, (twin c xs w).2.1⟩, ?_⟩
  · intro g fits
    apply Nat.le_trans _ (Nat.le_of_eq (expected_free_mass π xs w m))
    exact total_le _ fun c _ => Nat.mul_le_mul_left _ (fit_error_le_free world (fits c).1 (fits c).2 xs w)
  · exact (sum_congr fun c => (twin c xs w).2.2).trans (expected_free_mass π xs w m)

/-- Sum over choices of a marked position. The second argument to the score
is the original record with just the marked position removed, in order. -/
def markedSum {A : Type} (f : A → List A → Nat) : List A → Nat
  | [] => 0
  | a :: c => f a c + markedSum (fun b r => f b (a :: r)) c

/-- Count positions whose lump is absent after deleting that position. Each
lump occurring exactly once contributes one, regardless of its raw representative. -/
def singletonLumps [DecidableEq K] (π : X → K) (c : List (X × Unit)) : Nat :=
  markedSum (fun p r => (freeAt π p.1 r).toNat) c

/-- Each of the m+1 choices of marked position has the same joint law of
the marked draw and the ordered remaining draws. -/
theorem marked_draws (xs : List X) (w : X → Nat) (m : Nat)
    (f : X × Unit → List (X × Unit) → Nat) :
    weightedSum (draws xs (m+1)) (drawWeight w) (markedSum f) =
      (m+1) * weightedSum xs w (fun x => weightedSum (draws xs m) (drawWeight w) (f (x, ()))) := by
  induction m generalizing f with
  | zero =>
    rw [draw_sum_succ, Nat.one_mul]
    exact sum_congr fun _ => rfl
  | succ m ih =>
    let S := fun (n : Nat) => weightedSum (draws xs n) (drawWeight w)
    let H := weightedSum xs w
    let first := H (fun x => S (m+1) (f (x, ())))
    let rest := fun x => markedSum (fun p r => f p ((x, ()) :: r))
    rw [draw_sum_succ]
    change H (fun x => S (m+1) (fun c => f (x, ()) c + rest x c)) = (m+1+1) * first
    calc
      _ = first + H (fun x => S (m+1) (rest x)) :=
        (sum_congr fun x => sum_add _ _ _ _).trans (sum_add _ _ _ _)
      _ = first + (m+1) * H (fun x => H (fun y => S m (fun c => f (y, ()) ((x, ()) :: c)))) :=
        congrArg (first + ·) ((sum_congr fun x => ih (fun p r => f p ((x, ()) :: r))).trans
          (sum_scale xs w _ _))
      _ = first + (m+1) * first := by
        apply congrArg (fun z => first + (m+1) * z)
        exact (sum_swap xs xs w w _).trans (sum_congr fun y => (draw_sum_succ xs w m (f (y, ()))).symm)
      _ = _ := (Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm

/-- Good–Turing in counting units. Marking each possible singleton position
in m+1 independent draws gives m+1 times the free-mass numerator at m. -/
theorem good_turing [DecidableEq K] (π : X → K) (xs : List X) (w : X → Nat) (m : Nat) :
    (m+1) * total (draws xs m) (fun c => drawWeight w c * mass xs w (fun x => freeAt π x c)) =
      total (draws xs (m+1)) (fun c => drawWeight w c * singletonLumps π c) := by
  apply Eq.trans _ (marked_draws xs w m (fun p r => (freeAt π p.1 r).toNat)).symm
  apply congrArg ((m+1) * ·)
  exact (sum_congr fun c => (sum_indicator xs w (fun x => freeAt π x c)).symm).trans (sum_swap _ _ _ _ _)

/-- Substituting the occupancy formula gives the singleton numerator in closed form. -/
theorem good_turing_closed [DecidableEq K] (π : X → K) (xs : List X) (w : X → Nat) (m : Nat) :
    total (draws xs (m+1)) (fun c => drawWeight w c * singletonLumps π c) =
      (m+1) * total xs (fun x => w x * mass xs w (fun y => !decide (π y = π x)) ^ m) :=
  (good_turing π xs w m).symm.trans (congrArg ((m+1) * ·) (expected_free_mass π xs w m))

/-- Inputs 0 and 1 share a lump. Only the lump of input 2 occurs once. -/
theorem singleton_grouped :
    singletonLumps (fun x : Nat => decide (x = 2)) [(0, ()), (1, ()), (2, ())] = 1 := rfl

theorem grouped_example :
    let xs := [0, 1, 2]
    let π := fun x : Nat => decide (x = 2)
    let w := fun x : Nat => if x = 1 then 2 else 1
    total (draws xs 2) (fun c => drawWeight w c * mass xs w (fun x => freeAt π x c)) = 12 ∧
    total (draws xs 3) (fun c => drawWeight w c * singletonLumps π c) = 36 ∧
    total (draws xs 2) (fun c => copyWeight w c * mass xs w (fun x => freeAt π x c)) = 6 ∧
    total (draws xs 3) (fun c => copyWeight w c * singletonLumps π c) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

section Labels

variable [DecidableEq K]

/-- Assign the bit b at k, retaining the table on every other key. -/
def setLabel (h : K → Bool) (k : K) (b : Bool) (i : K) := if i = k then b else h i

/-- Enumerate the two equally weighted choices at every listed key. Distinct keys
get independent fair labels. Keys outside the list keep the default false. -/
def labelTables : List K → List (K → Bool)
  | [] => [fun _ => false]
  | j :: js => (openSteps (labelTables js) [true, false]).map (fun z => setLabel z.1 j z.2)

theorem tables_cons (j : K) (js : List K) (f : (K → Bool) → Nat) :
    total (labelTables (j :: js)) f =
      total (labelTables js) (fun h => f (setLabel h j true) + f (setLabel h j false)) :=
  (total_map _ f _).trans (Routes.total_joinMap _ _ _)

theorem tables_length (ks : List K) : (labelTables ks).length = 2 ^ ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [← total_ones, tables_cons, total_const, ih, List.length_cons, Nat.pow_succ]

/-- Blindness at `k` gives the other form of "does not read `k`": setting the label at `k`
does not change `E`. -/
theorem unread_of_blind {k : K} {E : (K → Bool) → Bool}
    (blind : ∀ h h', (∀ i, i ≠ k → h i = h' i) → E h = E h') :
    ∀ h b, E (setLabel h k b) = E h :=
  fun h b => blind (setLabel h k b) h fun _ ne => if_neg ne

/-- **At the first listed key, the setLabel form suffices.** Let `E` satisfy
`∀ h b, E (setLabel h k b) = E h`. For either label `b`, twice the number of tables of
`labelTables (k :: js)` with `E` and label `b` at `k` is the number of tables with `E`.
No extensionality is needed: these tables are `setLabel h k true` and `setLabel h k false`, to
which the premise applies. `half_given_blind` calls this at its first listed key. -/
theorem half_given_unread_head (k : K) (js : List K) (E : (K → Bool) → Bool)
    (unread : ∀ h b, E (setLabel h k b) = E h) (b : Bool) :
    2 * total (labelTables (k :: js)) (fun h => (E h && (h k == b)).toNat) =
      total (labelTables (k :: js)) (fun h => (E h).toNat) := by
  have both (h : K → Bool) : E (setLabel h k true) = E (setLabel h k false) :=
    (unread h true).trans (unread h false).symm
  have pair (h : K → Bool) :
      (E (setLabel h k true) && (setLabel h k true k == b)).toNat +
          (E (setLabel h k false) && (setLabel h k false k == b)).toNat =
        (E (setLabel h k false)).toNat := by
    rw [both h, show setLabel h k true k = true from if_pos rfl,
      show setLabel h k false k = false from if_pos rfl]
    cases E (setLabel h k false) <;> cases b <;> rfl
  have whole (h : K → Bool) :
      (E (setLabel h k true)).toNat + (E (setLabel h k false)).toNat =
        2 * (E (setLabel h k false)).toNat := by
    rw [both h, Nat.two_mul]
  rw [tables_cons, tables_cons, total_congr pair, total_congr whole, total_mul]

/-- **Half the tables with a blind event carry each label at an unread key.** Let `k` be
listed in `ks`, and let `E` take the same value on any two tables that agree off `k`. For
either label `b`, twice the number of tables of `labelTables ks` with `E` and label `b` at `k`
is the number of tables with `E`. -/
theorem half_given_blind (ks : List K) (k : K) (listed : k ∈ ks) (E : (K → Bool) → Bool)
    (blind : ∀ h h', (∀ i, i ≠ k → h i = h' i) → E h = E h') (b : Bool) :
    2 * total (labelTables ks) (fun h => (E h && (h k == b)).toNat) =
      total (labelTables ks) (fun h => (E h).toNat) := by
  induction ks generalizing E with
  | nil => cases listed
  | cons j js ih =>
    cases decEq k j with
    | isTrue same =>
      subst j
      exact half_given_unread_head k js E (unread_of_blind blind) b
    | isFalse ne =>
      have mem : k ∈ js := (mem_cons_cases listed).resolve_left ne
      have child (c : Bool) :
          2 * total (labelTables js)
              (fun h => (E (setLabel h j c) && (setLabel h j c k == b)).toNat) =
            total (labelTables js) (fun h => (E (setLabel h j c)).toNat) := by
        rw [total_congr (fun h => congrArg (fun v => (E (setLabel h j c) && (v == b)).toNat)
          (show setLabel h j c k = h k from if_neg ne)) (labelTables js)]
        apply ih mem
        intro h h' agree
        apply blind
        intro i other
        unfold setLabel
        cases decEq i j with
        | isTrue eq => rw [if_pos eq, if_pos eq]
        | isFalse diff => rw [if_neg diff, if_neg diff, agree i other]
      rw [tables_cons, tables_cons, total_add, total_add, Nat.mul_add, child true, child false]

/-- Every guess invariant under changes at k misses half the label tables
at k. It is the case of `half_given_blind` at the events `g` and `!g`: the misses are the
tables where `g` holds with label `false` at `k`, and those where `!g` holds with `true`. -/
theorem unread_bit (ks : List K) (k : K) (listed : k ∈ ks) (g : (K → Bool) → Bool)
    (blind : ∀ h h', (∀ i, i ≠ k → h i = h' i) → g h = g h') :
    2 * total (labelTables ks) (fun h => (g h != h k).toNat) = 2 ^ ks.length := by
  have split (h : K → Bool) : (g h != h k).toNat =
      (g h && (h k == false)).toNat + ((!g h) && (h k == true)).toNat := by
    cases g h <;> cases h k <;> rfl
  have flipped : ∀ h h', (∀ i, i ≠ k → h i = h' i) → (!g h) = (!g h') :=
    fun h h' agree => congrArg (fun v => !v) (blind h h' agree)
  have one (h : K → Bool) : (g h).toNat + (!g h).toNat = 1 := by
    cases g h <;> rfl
  rw [total_congr split, total_add, Nat.mul_add, half_given_blind ks k listed g blind false,
    half_given_blind ks k listed (fun h => !g h) flipped true, ← total_add, total_congr one,
    total_ones, tables_length]

end Labels

/-- Error = the mass of misses on unread lumps. The same lump labeling supplies
the training labels and the answers used to score the raw-input learner. -/
def unreadError [DecidableEq K] (π : X → K) (xs : List X) (w : X → Nat)
    (c : List (X × Unit)) (learn : List (X × Bool) → X → Bool) (h : K → Bool) :=
  mass xs w (fun x => freeAt π x c && (learn (record (fun y => h (π y)) c) x != h (π x)))

/-- Conditional on any fixed record of questions, twice the miss mass summed over
fair label tables equals the number of tables times the mass of the unread lumps. -/
theorem record_half [DecidableEq K] (π : X → K) (xs : List X) (w : X → Nat)
    (ks : List K) (cover : ∀ x ∈ xs, π x ∈ ks) (c : List (X × Unit))
    (learn : List (X × Bool) → X → Bool) :
    2 * total (labelTables ks) (unreadError π xs w c learn) =
      2 ^ ks.length * mass xs w (fun x => freeAt π x c) := by
  let ts := labelTables ks
  let miss := fun x (h : K → Bool) => learn (record (fun y => h (π y)) c) x != h (π x)
  have expand (h : K → Bool) : unreadError π xs w c learn h =
      total xs (fun x => (if freeAt π x c then w x else 0) * (miss x h).toNat) := by
    unfold unreadError
    rw [mass_eq_total]
    apply total_congr _ xs
    intro x
    change (if (freeAt π x c && miss x h) = true then w x else 0) = _
    cases freeAt π x c <;> cases miss x h <;> first | rfl | exact (Nat.mul_one _).symm
  rw [total_congr expand ts, total_swap, ← total_mul, mass_eq_total, ← total_mul]
  apply total_congr_on
  intro x mem
  change 2 * total ts (fun h => (if freeAt π x c then w x else 0) * (miss x h).toNat) =
    2 ^ ks.length * (if freeAt π x c then w x else 0)
  rw [total_mul]
  cases free : freeAt π x c with
  | false => rw [if_neg (fun bad => Bool.noConfusion bad), Nat.zero_mul, Nat.mul_zero, Nat.mul_zero]
  | true =>
    have half := unread_bit ks (π x) (cover x mem) (fun h => learn (record (fun y => h (π y)) c) x)
      (fun h h' agree => congrArg (fun r => learn r x) (record_agrees (fun p m =>
        agree (π p.1) (not_decide_iff.mp (ListTests.all_sound _ free p m)))))
    change 2 * total ts (fun h => (miss x h).toNat) = _ at half
    rw [if_pos rfl, ← mul_assoc_nat, Loops.mul_swap, half, Nat.mul_comm]

/-- Pair each record with a private coin, with the sample first. -/
def trials (xs : List X) (m : Nat) (coins : List R) := openSteps (draws xs m) coins

/-- Sum the fixed-record result over draws with the product coin convention of
`UnseenOnAverage.independent_coins`. The learner gets the labeled raw record and
its own coin. Its expected error on unread lumps equals half the expected free mass. -/
theorem fair_unread_error [DecidableEq K] (π : X → K) (xs : List X) (w : X → Nat)
    (ks : List K) (cover : ∀ x ∈ xs, π x ∈ ks) (m : Nat) (coins : List R) (v : R → Nat)
    (learn : R → List (X × Bool) → X → Bool) :
    2 * weightedSum (trials xs m coins) (fun z => drawWeight w z.1 * v z.2)
      (fun z => total (labelTables ks) (unreadError π xs w z.1 (learn z.2))) =
      (2 ^ ks.length * total coins v) *
        total xs (fun x => w x * mass xs w (fun y => !decide (π y = π x)) ^ m) := by
  rw [← expected_free_mass π xs w m, ← sum_scale]
  apply Eq.trans (sum_congr (fun z : List (X × Unit) × R => record_half π xs w ks cover z.1 (learn z.2)))
  unfold weightedSum trials openSteps
  rw [Routes.total_joinMap, ← total_mul]
  apply total_congr _ (draws xs m)
  intro c
  let M := mass xs w (fun x => freeAt π x c)
  rw [total_map]
  change total coins (fun r => drawWeight w c * v r * (2 ^ ks.length * M)) =
    2 ^ ks.length * total coins v * (drawWeight w c * M)
  rw [Loops.total_mul_const, total_mul]
  calc
    _ = (drawWeight w c * 2 ^ ks.length) * (total coins v * M) := Naturals.mul_mul_mul_comm _ _ _ _
    _ = (2 ^ ks.length * drawWeight w c) * (total coins v * M) := congrArg (· * _) (Nat.mul_comm _ _)
    _ = _ := Naturals.mul_mul_mul_comm _ _ _ _

/-- Both constant worlds have a fair marginal label at each point. Copying the
first observed label predicts every unread point in those two worlds. -/
theorem shared_label_example :
    let xs := [false, true]
    let c := [(false, ())]
    let copy := fun (obs : List (Bool × Bool)) (_ : Bool) => (obs.head?.map Prod.snd).getD false
    let err := unreadError id xs (fun _ => 1) c copy
    mass xs (fun _ => 1) (fun x => freeAt id x c) = 1 ∧
      total (labelTables xs) err = 2 ∧ total [fun _ => false, fun _ => true] err = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- A record marks at most one new support point per entry. -/
theorem free_plus_length [DecidableEq X] (xs : List X) (distinct : Distinct xs)
    (c : List (X × Unit)) (support : ∀ p ∈ c, p.1 ∈ xs) :
    xs.length ≤ mass xs (fun _ => 1) (fun x => freeAt id x c) + c.length := by
  let event := fun (p : X × Unit) (x : X) => decide (x = p.1)
  let seen := fun x => c.any (fun p => event p x)
  have hits := mass_any_le xs (fun _ => 1) c event
  rw [total_congr_on (fun p mem => mass_single (fun _ => 1) p.1 distinct (support p mem)), total_ones] at hits
  apply Nat.le_trans _ (Nat.add_le_add_left hits _)
  rw [← total_ones xs, mass_eq_total, mass_eq_total, ← total_add]
  apply total_le xs
  intro x _
  change 1 ≤ (if freeAt id x c then 1 else 0) + (if seen x then 1 else 0)
  cases s : seen x with
  | true => exact Nat.le_add_left 1 _
  | false =>
    have free : freeAt id x c = true := ListTests.all_complete _ fun p mem =>
      not_decide_iff.mpr fun same =>
        Bool.noConfusion (s.symm.trans (ListTests.any_true_iff.mpr ⟨p, mem, decide_eq_true same.symm⟩))
    rw [free]
    exact Nat.le_refl 1

theorem trials_weight (xs : List X) (m : Nat) (coins : List R) (v : R → Nat) :
    total (trials xs m coins) (fun z => v z.2) = xs.length ^ m * total coins v := by
  have whole := whole_draws (fun _ : X => 1) xs m
  rw [mass_eq_total, mass_eq_total] at whole
  change total (draws xs m) (drawWeight (fun _ => 1)) = total xs (fun _ => 1) ^ m at whole
  rw [total_congr draw_unit, total_ones, total_ones] at whole
  unfold trials openSteps
  rw [Routes.total_joinMap, total_congr (fun c => total_map (fun r => (c, r)) (fun z => v z.2) coins)]
  change total (draws xs m) (fun _ => total coins v) = _
  rw [total_const, whole]

def missCount (xs : List X) (learn : List (X × Bool) → X → Bool) (f : X → Bool)
    (c : List (X × Unit)) :=
  mass xs (fun _ => 1) (fun x => learn (record f c) x != f x)

/-- The mean over all label tables gives a single hard table before a trial
is drawn. The learner, including the value of its coin, is fixed per row. -/
theorem hard_table [DecidableEq X] (xs : List X) (distinct : Distinct xs) (m : Nat)
    (size : xs.length = 2*m) (rows : List R) (v : R → Nat) (sample : R → List (X × Unit))
    (valid : ∀ r ∈ rows, (sample r).length = m ∧ ∀ p ∈ sample r, p.1 ∈ xs)
    (learn : R → List (X × Bool) → X → Bool) :
    ∃ h : X → Bool, xs.length * total rows v ≤
      4 * weightedSum rows v (fun r => missCount xs (learn r) h (sample r)) := by
  let ts := labelTables xs
  let risk := fun h r => missCount xs (learn r) h (sample r)
  have each (r : R) (mem : r ∈ rows) : ts.length * xs.length ≤ 4 * total ts (fun h => risk h r) := by
    let c := sample r
    let U := mass xs (fun _ => 1) (fun x => freeAt id x c)
    let err := unreadError id xs (fun _ => 1) c (learn r)
    obtain ⟨len, support⟩ := valid r mem
    have cover := free_plus_length xs distinct c support
    change xs.length ≤ U + (sample r).length at cover
    rw [len, size, Nat.two_mul] at cover
    have floor := le_of_add_le_add_right m cover
    have half := record_half id xs (fun _ => 1) xs (fun _ mem => mem) c (learn r)
    change 2 * total ts err = 2 ^ xs.length * U at half
    rw [← tables_length] at half
    have part (h : X → Bool) : err h ≤ risk h r :=
      mass_mono _ (fun _ _ yes => (ListTests.and_true_iff.mp yes).2)
    calc
      _ = 2 * (ts.length * m) := (congrArg (ts.length * ·) size).trans (mul_turn _ _ _)
      _ ≤ 2 * (ts.length * U) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ floor)
      _ = 4 * total ts err := (congrArg (2 * ·) half.symm).trans (mul_assoc_nat 2 2 _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (total_le ts fun h _ => part h)
  have all : total ts (fun _ => xs.length * total rows v) ≤
      total ts (fun h => 4 * weightedSum rows v (risk h)) := calc
    _ = total rows (fun r => v r * (ts.length * xs.length)) := by
      rw [total_const, Loops.total_mul_const, ← mul_assoc_nat, Nat.mul_comm (total rows v)]
    _ ≤ total rows (fun r => v r * (4 * total ts (fun h => risk h r))) :=
      total_le rows (fun r mem => Nat.mul_le_mul_left _ (each r mem))
    _ = 4 * total rows (fun r => v r * total ts (fun h => risk h r)) := sum_scale rows v _ 4
    _ = 4 * total ts (fun h => weightedSum rows v (risk h)) :=
      congrArg (4 * ·) ((total_congr (fun r => (total_mul (v r) _ ts).symm) rows).trans (total_swap _ ts rows))
    _ = _ := (total_mul _ _ ts).symm
  have pos : 0 < ts.length := (tables_length xs).symm ▸ Naturals.two_pow_pos _
  obtain ⟨h, _, lower⟩ := some_entry_ge pos all
  exact ⟨h, lower⟩

/-- A class shattering 2m distinct questions contains one target attaining both
the quarter mean-risk bound and the one-seventh tail bound at risk one-eighth.
The probability reading uses m > 0 for a nonempty uniform question source.
For m = 0 the cross-multiplied counting statements still hold. -/
theorem shattering_wall [DecidableEq X] (xs : List X) (distinct : Distinct xs) (m : Nat)
    (size : xs.length = 2*m) (C : (X → Bool) → Prop)
    (shatters : ∀ h : X → Bool, ∃ f, C f ∧ ∀ x ∈ xs, f x = h x)
    (coins : List R) (v : R → Nat) (coin_pos : 0 < total coins v)
    (learn : R → List (X × Bool) → X → Bool) :
    ∃ f, C f ∧
      let rows := trials xs m coins
      let risk := fun z : List (X × Unit) × R => missCount xs (learn z.2) f z.1
      let W := xs.length ^ m * total coins v
      0 < W ∧ xs.length * W ≤ 4 * weightedSum rows (fun z => v z.2) risk ∧
      W ≤ 7 * mass rows (fun z => v z.2) (fun z => decide (xs.length ≤ 8 * risk z)) := by
  let rows := trials xs m coins
  let μ := fun z : List (X × Unit) × R => v z.2
  have valid (z : List (X × Unit) × R) (mem : z ∈ rows) :
      z.1.length = m ∧ ∀ p ∈ z.1, p.1 ∈ xs := by
    obtain ⟨c, cm, inner⟩ := FinerTraces.of_mem_joinMap mem
    obtain ⟨_, _, rfl⟩ := ListTests.mem_map_iff.mp inner
    exact draw_support xs m cm
  obtain ⟨h, lower⟩ := hard_table xs distinct m size rows μ Prod.fst valid (fun z => learn z.2)
  obtain ⟨f, member, same⟩ := shatters h
  let risk := fun z : List (X × Unit) × R => missCount xs (learn z.2) f z.1
  have transplant (z) (mem : z ∈ rows) : missCount xs (learn z.2) h z.1 = risk z := by
    have recEq : record h z.1 = record f z.1 := record_agrees (fun p pm => (same _ ((valid z mem).2 p pm)).symm)
    unfold risk missCount
    rw [recEq]
    apply mass_congr_mem
    intro x xm
    rw [same x xm]
  have quarter : xs.length * total rows μ ≤ 4 * weightedSum rows μ risk := by
    exact Nat.le_trans lower (Nat.le_of_eq (congrArg (4 * ·)
      (total_congr_on (fun z mem => congrArg (μ z * ·) (transplant z mem)))))
  have bound (z) (_ : z ∈ rows) : risk z ≤ xs.length := calc
    _ ≤ mass xs (fun _ => 1) (fun _ => true) := mass_mono _ (fun _ _ _ => rfl)
    _ = _ := (mass_eq_total _ _ _).trans (total_ones xs)
  have tail : total rows μ ≤ 7 * mass rows μ (fun z => decide (xs.length ≤ 8 * risk z)) := by
    cases Loops.zero_or_pos xs.length with
    | inr npos => exact eighth_tail rows μ risk xs.length npos bound quarter
    | inl empty =>
      have certain (z) : decide (xs.length ≤ 8 * risk z) = true :=
        decide_eq_true (empty ▸ Nat.zero_le _)
      rw [mass_eq_total, total_congr (fun z => if_pos (certain z)) rows]
      exact Loops.le_mul_of_pos (Nat.succ_pos 6) _
  have whole := trials_weight xs m coins v
  change total rows μ = _ at whole
  have power : 0 < xs.length ^ m := by
    cases m with
    | zero => exact Nat.zero_lt_one
    | succ k => exact Nat.pow_pos (size ▸ Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos k))
  have positive_weight : 0 < xs.length ^ m * total coins v := Nat.mul_pos power coin_pos
  exact ⟨f, member, positive_weight, whole ▸ quarter, whole ▸ tail⟩

end Becoming.FreeMass
