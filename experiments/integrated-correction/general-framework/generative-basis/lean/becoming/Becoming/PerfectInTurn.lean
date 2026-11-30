import Becoming.Optimum

/-!
# Drawers in turn: perfect profiles exist exactly where every floor is at most what is given

In `Optimum.InTurn`, `k` drawers draw in turn at each of `N` steps, each leaving between its floor and
what it is given, and a profile is perfect where every drawer is at a best response at every step
from every level over the steps that remain (`Perfect`). The stock shows a perfect profile only
where two drawers have no floor (`floors_perfect`, `revised_at_floors`). Here:

* **Revision reads only what comes later.** The revision at drawer `d < k` and step `t < N` reads the
  rules of drawers after `d` at `t` and of the `k` drawers at later steps before the horizon, and
  nothing else (`pass_congr`, `drawn_congr`, `later_congr`, `revise_congr`, on `bestUpTo_congr`).
  The premise `d < k` of `later_congr` is exact: the locality holds exactly where `d < k` or no step
  remains (`later_congr_iff`), so the form without it fails (`later_congr_needs_drawer`).
* **Revision forgets where it started (constructive).** So revision from any two profiles agrees at
  `(d, t)` from round `(N - 1 - t) * k + (k - 1 - d) + 1` on (`revised_forgets_start`), and from
  round `N * k` on revision from every profile is one profile at the `k` drawers before the horizon
  (`revised_one_profile`): the backward-induction profile. That successive rounds settle
  (`revised_settles`) is its case with the second start one round on (`revised_shift`).
* **Existence, exactly.** From every start, every round `m ≥ N * k` with `m > 0` is perfect, for every
  law `G`, every floor at most what is given, every number of drawers `k` and every horizon `N`
  (`revised_perfect`, which calls `revise_revises`). The start's bounds matter only at round `0`,
  reached from `N * k` only where `N = 0` or `k = 0`, and there `Perfect` asks for them. A perfect
  profile exists exactly where every floor is at most what is given (`perfect_exists_iff`).
* **Where the floor is perfect, revision reaches it.** For every law under which leaving the floor
  is perfect, revision from every profile comes to the floor from round `N * k` on
  (`revised_reaches_perfect_floor`; `revise` keeps the first greatest, `bestUpTo_first`). The
  stock's `floors_perfect` meets that premise where two drawers have no floor; the case it gives
  re-derives the first conjunct of the stock's `revised_at_floors`, whose bound `p * N`, for the
  least `p` it admits, is never larger than `N * k` under those premises, and which reaches any
  start one round later (applied to `revise G low start k N`, with `revised_shift`). That case is
  therefore not written here.
* **One-step and whole-rule checks agree.** A profile is perfect exactly where it keeps every rule
  within its bounds and no drawer, at any step and any amount given there (reached or not), draws
  more over the steps that remain by changing its whole rule to another within its bounds, the
  others keeping theirs
  (`perfect_iff_no_rule_change`, through `perfect_resists_rule_change` and
  `later_resists_rule_change`). This is the finite-horizon one-shot deviation principle of this
  model, both directions; it is the zero-axiom natural-number counterpart of the Mathlib side's
  discounted `ConstructiveSynthesis.APS.one_shot_deviation_principle`
  (`ConstructiveSynthesis.APSSelfGeneration`), joined by telling, not by proof term. That it reads
  `Perfect` as subgame perfection is a reading of the iff.

This is backward induction on the stock's own sequential model. Its strategies are Markov in the
level, not indexed by histories, so it is not a case of `OpenGames.PITerm.perfect_exists`, and the
two are joined only by telling. Other perfect notions in the stock stand beside these and are not
reached here: drawers at once (`Optimum.AtOnce.Perfect`), coupled drawers (`Optimum.Coupled.Perfect`
in `Becoming.CoupledDrawers`, whose `Optimum.Coupled.perfect_uncoupled` reduces it to `Perfect` with no
coupling), and the race for position (`PerfectPosition`). Proving existence for coupled drawers
would make `perfect_exists_iff` its case; that is not done here.
-/

namespace Becoming.Optimum.InTurn

variable {G : Nat → Nat → Nat} {low : Nat → Nat → Nat → Nat} {k N : Nat}

/-- The first greatest of `0, …, z` depends only on the values there. -/
theorem bestUpTo_congr {f g : Nat → Nat} :
    ∀ z, (∀ i, i ≤ z → f i = g i) → bestUpTo f z = bestUpTo g z
  | 0, _ => rfl
  | z + 1, same => by
    have ih : bestUpTo f z = bestUpTo g z := bestUpTo_congr z fun i le => same i (Nat.le_succ_of_le le)
    show (if f (bestUpTo f z) < f (z + 1) then z + 1 else bestUpTo f z) =
      (if g (bestUpTo g z) < g (z + 1) then z + 1 else bestUpTo g z)
    rw [ih, same (bestUpTo g z) (Nat.le_succ_of_le (bestUpTo_le g z)), same (z + 1) (Nat.le_refl _)]

/-- What drawers `d, …, d + c - 1` leave at `t` depends only on their rules at `t`. -/
theorem pass_congr {rules rules' : Nat → Nat → Nat → Nat} {t : Nat} :
    ∀ c d b, (∀ e a, d ≤ e → e < d + c → rules e t a = rules' e t a) →
      pass rules t d c b = pass rules' t d c b
  | 0, _, _, _ => rfl
  | c + 1, d, b, agree => by
    show pass rules t (d + 1) c (rules d t b) = pass rules' t (d + 1) c (rules' d t b)
    rw [agree d b (Nat.le_refl d) (Nat.lt_add_of_pos_right (Nat.succ_pos c))]
    exact pass_congr c (d + 1) (rules' d t b) fun e a le lt =>
      agree e a (Nat.le_of_succ_le le) (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.add_right_comm d 1 c)))

/-- What drawer `d < k` draws over `j` steps from `s` depends only on the rules of the `k` drawers at
those steps. -/
theorem drawn_congr {rules rules' : Nat → Nat → Nat → Nat} {d : Nat} (dk : d < k) :
    ∀ j s z, (∀ e s' a, e < k → s ≤ s' → s' < s + j → rules e s' a = rules' e s' a) →
      drawn G rules k d j s z = drawn G rules' k d j s z
  | 0, _, _, _ => rfl
  | j + 1, s, z, agree => by
    have now : ∀ e a, e < k → rules e s a = rules' e s a := fun e a ek =>
      agree e s a ek (Nat.le_refl s) (Nat.lt_add_of_pos_right (Nat.succ_pos j))
    have before : pass rules s 0 d z = pass rules' s 0 d z :=
      pass_congr d 0 z fun e a _ lt =>
        now e a (Nat.lt_trans (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.zero_add d))) dk)
    have all : pass rules s 0 k z = pass rules' s 0 k z :=
      pass_congr k 0 z fun e a _ lt => now e a (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.zero_add k)))
    have rest : drawn G rules k d j (s + 1) (G s (pass rules' s 0 k z)) =
        drawn G rules' k d j (s + 1) (G s (pass rules' s 0 k z)) :=
      drawn_congr dk j (s + 1) _ fun e s' a ek le lt =>
        agree e s' a ek (Nat.le_of_succ_le le)
          (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.add_right_comm s 1 j)))
    show pass rules s 0 d z - rules d s (pass rules s 0 d z) +
        drawn G rules k d j (s + 1) (G s (pass rules s 0 k z)) =
      pass rules' s 0 d z - rules' d s (pass rules' s 0 d z) +
        drawn G rules' k d j (s + 1) (G s (pass rules' s 0 k z))
    rw [before, all, now d _ dk, rest]

/-- **What drawer `d < k` draws after leaving `b` at `t` reads only later coordinates**: the rules of
the drawers after `d` at `t` and of the `k` drawers at later steps before the horizon. -/
theorem later_congr {rules rules' : Nat → Nat → Nat → Nat} {d t j : Nat} (dk : d < k)
    (hj : t + j + 1 = N)
    (agree : ∀ d' t' a', (t < t' ∨ (t' = t ∧ d < d')) → t' < N → d' < k → rules d' t' a' = rules' d' t' a')
    (b : Nat) : later G rules k d j t b = later G rules' k d j t b :=
  have tN : t < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right t j)) (Nat.le_of_eq hj)
  have here : pass rules t (d + 1) (k - (d + 1)) b = pass rules' t (d + 1) (k - (d + 1)) b :=
    pass_congr (k - (d + 1)) (d + 1) b fun e a le lt =>
      agree e t a (.inr ⟨rfl, le⟩) tN
        (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Becoming.add_sub_of_le (m := d + 1) dk)))
  (congrArg (fun w => drawn G rules k d j (t + 1) (G t w)) here).trans
    (drawn_congr dk j (t + 1) _ fun e s' a ek le lt =>
      agree e s' a (.inl le) (Nat.lt_of_lt_of_le lt (Nat.le_of_eq ((Nat.add_right_comm t 1 j).trans hj))) ek)

/-- Where every drawer leaves all it is given, what drawers pass on is what they are given. -/
theorem pass_leave_all {t : Nat} : ∀ c e b, pass (fun _ _ a => a) t e c b = b
  | 0, _, _ => rfl
  | c + 1, e, b => pass_leave_all c (e + 1) b

/-- Where every drawer leaves all it is given, no drawer draws anything. -/
theorem drawn_leave_all {d : Nat} : ∀ j s z, drawn G (fun _ _ a => a) k d j s z = 0
  | 0, _, _ => rfl
  | j + 1, s, z =>
    (congrArg (· + drawn G (fun _ _ a => a) k d j (s + 1) (next G (fun _ _ a => a) k s z))
      (Nat.sub_self (pass (fun _ _ a => a) s 0 d z))).trans
      ((Nat.zero_add _).trans (drawn_leave_all j (s + 1) _))

/-- The profile `rules` changed at one node: drawer `d`, given `a` at step `t`, leaves `b`. -/
def changedAt (rules : Nat → Nat → Nat → Nat) (d t a b : Nat) : Nat → Nat → Nat → Nat :=
  fun e s x => if e = d ∧ s = t ∧ x = a then b else rules e s x

/-- Under the identity law `G = fun _ x => x`, from level `1` at step `0`: where every drawer leaves all
it is given, drawer `d` draws nothing over the `j + 1` steps after step `0`; where instead drawer `d`
alone, given `1` at step `1`, leaves `0` (`changedAt … d 1 1 0`), it draws at least `1`. -/
theorem later_changed_differs {d : Nat} (j : Nat) :
    later (fun _ x => x) (fun _ _ a => a) k d (j + 1) 0 1 ≠
      later (fun _ x => x) (changedAt (fun _ _ a => a) d 1 1 0) k d (j + 1) 0 1 := by
  have z1 : pass (changedAt (fun _ _ a => a) d 1 1 0) 0 (d + 1) (k - (d + 1)) 1 = 1 :=
    (pass_congr (rules := changedAt (fun _ _ a => a) d 1 1 0) (rules' := fun _ _ a => a) (t := 0)
      (k - (d + 1)) (d + 1) 1 fun e _ le _ => if_neg fun h => Nat.ne_of_gt le h.1).trans
      (pass_leave_all (k - (d + 1)) (d + 1) 1)
  have below : pass (changedAt (fun _ _ a => a) d 1 1 0) 1 0 d 1 = 1 :=
    (pass_congr (rules := changedAt (fun _ _ a => a) d 1 1 0) (rules' := fun _ _ a => a) (t := 1)
      d 0 1 fun e _ _ lt => if_neg fun h =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.zero_add d))) h.1).trans
      (pass_leave_all d 0 1)
  have atD : changedAt (fun _ _ a => a) d 1 1 0 d 1 1 = 0 := if_pos ⟨rfl, rfl, rfl⟩
  have one : 1 ≤ later (fun _ x => x) (changedAt (fun _ _ a => a) d 1 1 0) k d (j + 1) 0 1 := by
    show 1 ≤ pass (changedAt (fun _ _ a => a) d 1 1 0) 1 0 d
          (pass (changedAt (fun _ _ a => a) d 1 1 0) 0 (d + 1) (k - (d + 1)) 1) -
        changedAt (fun _ _ a => a) d 1 1 0 d 1 (pass (changedAt (fun _ _ a => a) d 1 1 0) 1 0 d
          (pass (changedAt (fun _ _ a => a) d 1 1 0) 0 (d + 1) (k - (d + 1)) 1)) +
      drawn (fun _ x => x) (changedAt (fun _ _ a => a) d 1 1 0) k d j 2
        (next (fun _ x => x) (changedAt (fun _ _ a => a) d 1 1 0) k 1
          (pass (changedAt (fun _ _ a => a) d 1 1 0) 0 (d + 1) (k - (d + 1)) 1))
    rw [z1, below, atD]
    exact Nat.le_add_right 1 _
  intro same
  exact Nat.not_succ_le_zero 0
    (Nat.le_trans one (Nat.le_of_eq (same.symm.trans (drawn_leave_all (j + 1) 1 _))))

/-- **The locality of `later` holds exactly for the `k` drawers, or where no step remains.** For a
drawer `d` and a number `j` of steps, what `d` draws over the `j` steps after `t` agrees under every
two profiles that agree at the later coordinates of the `k` drawers before the horizon, for every
law, horizon and step, exactly where `d < k` or `j = 0`. A drawer `d ≥ k` draws later by its own
rule, which that agreement does not cover (`later_changed_differs`). -/
theorem later_congr_iff {d j : Nat} :
    (∀ (G : Nat → Nat → Nat) (rules rules' : Nat → Nat → Nat → Nat) (N t : Nat), t + j + 1 = N →
      (∀ d' t' a', (t < t' ∨ (t' = t ∧ d < d')) → t' < N → d' < k → rules d' t' a' = rules' d' t' a') →
      ∀ b, later G rules k d j t b = later G rules' k d j t b) ↔ d < k ∨ j = 0 :=
  ⟨fun all => match Nat.lt_or_ge d k, j, all with
    | .inl dk, _, _ => .inl dk
    | .inr _, 0, _ => .inr rfl
    | .inr kd, j + 1, all => absurd
        (all (fun _ x => x) (fun _ _ a => a) (changedAt (fun _ _ a => a) d 1 1 0) (0 + (j + 1) + 1) 0 rfl
          (fun _ _ _ _ _ d'k => Eq.symm (if_neg fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le d'k kd) h.1)) 1)
        (later_changed_differs j),
   fun h G rules rules' _ t hj agree b => match h with
    | .inl dk => later_congr dk hj agree b
    | .inr zero =>
      Eq.subst (motive := fun i => later G rules k d i t b = later G rules' k d i t b) zero.symm rfl⟩

/-- **`later_congr` fails without `d < k`**: the frozen form with no premise on the drawer, refuted at
`k = 0`, `d = 0`, `j = 1` by `later_congr_iff`. -/
theorem later_congr_needs_drawer : ¬ ∀ (G : Nat → Nat → Nat) (rules rules' : Nat → Nat → Nat → Nat)
    (k N d t j : Nat), t + j + 1 = N →
    (∀ d' t' a', (t < t' ∨ (t' = t ∧ d < d')) → t' < N → d' < k → rules d' t' a' = rules' d' t' a') →
    ∀ b, later G rules k d j t b = later G rules' k d j t b :=
  fun all => match (later_congr_iff (k := 0) (d := 0) (j := 1)).mp
      (fun G rules rules' N t => all G rules rules' 0 N 0 t 1) with
    | .inl lt => Nat.lt_irrefl 0 lt
    | .inr eq => absurd eq (by decide)

/-- **The revision at `(d, t)` reads only later coordinates.** -/
theorem revise_congr {rules rules' : Nat → Nat → Nat → Nat} {d t : Nat} (dk : d < k) (tN : t < N)
    (agree : ∀ d' t' a', (t < t' ∨ (t' = t ∧ d < d')) → t' < N → d' < k → rules d' t' a' = rules' d' t' a')
    (a : Nat) : revise G low rules k N d t a = revise G low rules' k N d t a := by
  have hj : t + (N - t - 1) + 1 = N :=
    (Nat.add_right_comm t (N - t - 1) 1).trans
      ((congrArg (t + 1 + ·) (Naturals.sub_sub N t 1)).trans (Becoming.add_sub_of_le (m := t + 1) tN))
  show low d t a + bestUpTo (fun i => a - (low d t a + i) + later G rules k d (N - t - 1) t (low d t a + i))
      (a - low d t a) =
    low d t a + bestUpTo (fun i => a - (low d t a + i) + later G rules' k d (N - t - 1) t (low d t a + i))
      (a - low d t a)
  exact congrArg (low d t a + ·) (bestUpTo_congr (a - low d t a) fun i _ =>
    congrArg (a - (low d t a + i) + ·) (later_congr dk hj agree (low d t a + i)))

/-- **One step forgets drawer by drawer.** Where revision from `start` and from `start'` agrees at every
coordinate after step `t` from round `c * k` on, and `t + c + 1 = N`, it agrees at the coordinates of
drawers `d` with `k ≤ d + e` at `t` from round `c * k + e` on. -/
theorem forgets_step {start start' : Nat → Nat → Nat → Nat} {c t : Nat} (at_ : t + c + 1 = N)
    (after : ∀ m, c * k ≤ m → ∀ d s a, d < k → t < s → s < N →
      revised G low k N start m d s a = revised G low k N start' m d s a) :
    ∀ e m, c * k + e ≤ m → ∀ d a, d < k → k ≤ d + e →
      revised G low k N start m d t a = revised G low k N start' m d t a
  | 0, _, _, _, _, dk, ke => absurd (Nat.lt_of_lt_of_le dk ke) (Nat.lt_irrefl _)
  | _ + 1, 0, enough, _, _, _, _ => absurd enough (Nat.not_succ_le_zero _)
  | e + 1, m + 1, enough, d, a, dk, ke =>
    have tN : t < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right t c)) (Nat.le_of_eq at_)
    have enough' : c * k + e ≤ m := Nat.le_of_succ_le_succ enough
    revise_congr dk tN (fun d' t' a' order t'N d'k => match order with
      | .inl lt => after m (Nat.le_trans (Nat.le_add_right _ e) enough') d' t' a' d'k lt t'N
      | .inr ⟨same, dd'⟩ =>
        Eq.subst (motive := fun x => revised G low k N start m d' x a' = revised G low k N start' m d' x a')
          same.symm
          (forgets_step at_ after e m enough' d' a' d'k
            (Nat.le_trans ke (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm d e 1))
              (Nat.add_le_add_right (Nat.succ_le_of_lt dd') e))))) a

/-- **Revision forgets its start from the horizon back.** From round `c * k` on, revision from any two
profiles agrees at every coordinate of the `k` drawers in the last `c` steps. -/
theorem forgets_from_end {start start' : Nat → Nat → Nat → Nat} :
    ∀ c m, c * k ≤ m → ∀ d t a, d < k → N ≤ t + c → t < N →
      revised G low k N start m d t a = revised G low k N start' m d t a
  | 0, _, _, _, _, _, _, le, lt => absurd (Nat.lt_of_lt_of_le lt le) (Nat.lt_irrefl _)
  | c + 1, m, enough, d, t, a, dk, le, lt =>
    have big : c * k + k ≤ m := Nat.le_trans (Nat.le_of_eq (Nat.succ_mul c k).symm) enough
    have prev : ∀ m', c * k ≤ m' → ∀ d s a, d < k → N ≤ s + c → s < N →
        revised G low k N start m' d s a = revised G low k N start' m' d s a :=
      forgets_from_end c
    match Nat.lt_or_ge (t + c) N with
    | .inr ge => prev m (Nat.le_trans (Nat.le_add_right _ k) big) d t a dk ge lt
    | .inl lt' =>
      have at_ : t + c + 1 = N := Nat.le_antisymm (Nat.succ_le_of_lt lt') le
      forgets_step at_ (fun m' big' d' s a' d'k ts sN => prev m' big' d' s a' d'k
          (Nat.le_trans (Nat.le_of_eq (at_.symm.trans (Nat.add_right_comm t c 1)))
            (Nat.add_le_add_right (Nat.succ_le_of_lt ts) c)) sN)
        k m big d a dk (Nat.le_add_left k d)

/-- **Revision from any two profiles agrees at `(d, t)` after round `(N - 1 - t) * k + (k - 1 - d)`**:
one coordinate a round, from the last drawer at the last step back. -/
theorem revised_forgets_start (start start' : Nat → Nat → Nat → Nat) : ∀ m d t a, t < N → d < k →
    (N - 1 - t) * k + (k - 1 - d) < m →
    revised G low k N start m d t a = revised G low k N start' m d t a :=
  fun m d t a tN dk ranked =>
    have at_ : t + (N - 1 - t) + 1 = N :=
      (Nat.add_right_comm t (N - 1 - t) 1).trans
        ((congrArg (t + 1 + ·) ((Naturals.sub_sub N 1 t).trans (congrArg (N - ·) (Nat.add_comm 1 t)))).trans
          (Becoming.add_sub_of_le (m := t + 1) tN))
    have tail : k - 1 - d + 1 = k - d :=
      (congrArg (· + 1) ((Naturals.sub_sub k 1 d).trans (congrArg (k - ·) (Nat.add_comm 1 d)))).trans
        (Naturals.add_left_cancel (a := k - (d + 1) + 1) (b := k - d) (k := d)
          ((Nat.add_right_comm d (k - (d + 1)) 1).trans
            ((Becoming.add_sub_of_le (m := d + 1) dk).trans (Becoming.add_sub_of_le (Nat.le_of_lt dk)).symm)))
    have enough : (N - 1 - t) * k + (k - d) ≤ m :=
      Nat.le_trans (Nat.le_of_eq (congrArg ((N - 1 - t) * k + ·) tail).symm) (Nat.succ_le_of_lt ranked)
    forgets_step at_ (fun m' big d' s a' d'k ts sN => forgets_from_end (N - 1 - t) m' big d' s a' d'k
        (Nat.le_trans (Nat.le_of_eq (at_.symm.trans (Nat.add_right_comm t (N - 1 - t) 1)))
          (Nat.add_le_add_right (Nat.succ_le_of_lt ts) (N - 1 - t))) sN)
      (k - d) m enough d a dk (Nat.le_of_eq (Becoming.add_sub_of_le (Nat.le_of_lt dk)).symm)

/-- Revising from the revision of `start` is revising from `start` one round on. -/
theorem revised_shift (start : Nat → Nat → Nat → Nat) :
    ∀ m, revised G low k N (revise G low start k N) m = revised G low k N start (m + 1)
  | 0 => rfl
  | m + 1 => congrArg (fun r => revise G low r k N) (revised_shift start m)

/-- **The revision at `(d, t)` is settled after round `(N - 1 - t) * k + (k - 1 - d)`**, from every
start: the case of `revised_forgets_start` with the second start the first one round on. -/
theorem revised_settles (start : Nat → Nat → Nat → Nat) : ∀ m d t a, t < N → d < k →
    (N - 1 - t) * k + (k - 1 - d) < m →
    revised G low k N start (m + 1) d t a = revised G low k N start m d t a :=
  fun m d t a tN dk ranked =>
    ((revised_forgets_start start (revise G low start k N) m d t a tN dk ranked).trans
      (congrFun (congrFun (congrFun (revised_shift start m) d) t) a)).symm

/-- **From round `N * k` on, revision from every profile is one profile** at the `k` drawers before the
horizon. -/
theorem revised_one_profile (start start' : Nat → Nat → Nat → Nat) {m : Nat} (enough : N * k ≤ m) :
    ∀ d t a, d < k → t < N → revised G low k N start m d t a = revised G low k N start' m d t a :=
  fun d t a dk tN => forgets_from_end N m enough d t a dk (Nat.le_add_left N t) tN

/-- Every round of revision after the first, and the start where it does, leaves between the floor and
what is given. -/
theorem revised_within (floors : ∀ d t a, low d t a ≤ a) (start : Nat → Nat → Nat → Nat) :
    ∀ m, (0 < m ∨ ∀ d t a, low d t a ≤ start d t a ∧ start d t a ≤ a) →
      ∀ d t a, low d t a ≤ revised G low k N start m d t a ∧ revised G low k N start m d t a ≤ a
  | 0, .inl zero => absurd zero (Nat.lt_irrefl 0)
  | 0, .inr starts => starts
  | m + 1, _ => (revise_revises (G := G) (k := k) (N := N) floors (revised G low k N start m)).1

/-- **From every profile, every round `m ≥ N * k` of revision is perfect**, for every law `G`, every
floor at most what is given, every number of drawers `k` and every horizon `N`, given `m > 0` or a
start within its bounds. Round `0` is the start itself, so there the bounds are what `Perfect`
asks; it is at least `N * k` only where `N * k = 0`. -/
theorem revised_perfect (floors : ∀ d t a, low d t a ≤ a) (start : Nat → Nat → Nat → Nat) {m : Nat}
    (enough : N * k ≤ m) (leaves : 0 < m ∨ ∀ d t a, low d t a ≤ start d t a ∧ start d t a ≤ a) :
    Perfect G low (revised G low k N start m) k N :=
  have rev := revise_revises (G := G) (k := k) (N := N) floors (revised G low k N start m)
  ⟨revised_within floors start m leaves, fun t j at_ d dk a b floor le =>
    have tN : t < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right t j)) (Nat.le_of_eq at_)
    have settled : revised G low k N start (m + 1) d t a = revised G low k N start m d t a :=
      ((revised_one_profile start (revise G low start k N) enough d t a dk tN).trans
        (congrFun (congrFun (congrFun (revised_shift start m) d) t) a)).symm
    Nat.le_trans (rev.2 t j at_ d dk a b floor le)
      (Nat.le_of_eq (congrArg (fun r => a - r + later G (revised G low k N start m) k d j t r) settled))⟩

/-- **A perfect profile of drawers in turn exists exactly where every floor is at most what is given**,
for every law, number of drawers and horizon: a perfect profile keeps each rule between its floor
and what is given, and where every floor is at most what is given, `N * k` rounds of revision from
the floor profile give one (`revised_perfect`). -/
theorem perfect_exists_iff : (∃ rules, Perfect G low rules k N) ↔ ∀ d t a, low d t a ≤ a :=
  ⟨fun ⟨_, p⟩ d t a => Nat.le_trans (p.1 d t a).1 (p.1 d t a).2,
   fun floors => ⟨_, revised_perfect floors low (Nat.le_refl (N * k))
     (.inr fun d t a => ⟨Nat.le_refl _, floors d t a⟩)⟩⟩

/-- **`bestUpTo` keeps the first greatest**: where no value at `0, …, z` exceeds the value at `0`, it
is `0`. -/
theorem bestUpTo_first {f : Nat → Nat} : ∀ z, (∀ i, i ≤ z → f i ≤ f 0) → bestUpTo f z = 0
  | 0, _ => rfl
  | z + 1, top => by
    have ih : bestUpTo f z = 0 := bestUpTo_first z fun i le => top i (Nat.le_succ_of_le le)
    show (if f (bestUpTo f z) < f (z + 1) then z + 1 else bestUpTo f z) = 0
    rw [ih, if_neg (Nat.not_lt_of_le (top (z + 1) (Nat.le_refl _)))]

/-- **Where leaving the floor is perfect, revising it leaves the floor**, at the `k` drawers before the
horizon. -/
theorem revise_at_perfect_floor (perfect : Perfect G low low k N) {d t : Nat} (dk : d < k) (tN : t < N)
    (a : Nat) : revise G low low k N d t a = low d t a :=
  have hj : t + (N - t - 1) + 1 = N :=
    (Nat.add_right_comm t (N - t - 1) 1).trans
      ((congrArg (t + 1 + ·) (Naturals.sub_sub N t 1)).trans (Becoming.add_sub_of_le (m := t + 1) tN))
  congrArg (low d t a + ·)
    (bestUpTo_first (f := fun i => a - (low d t a + i) + later G low k d (N - t - 1) t (low d t a + i))
      (a - low d t a) fun i le =>
        perfect.2 t (N - t - 1) hj d dk a (low d t a + i) (Nat.le_add_right _ i)
          (Nat.le_trans (Nat.add_le_add_left le (low d t a))
            (Nat.le_of_eq (Becoming.add_sub_of_le (perfect.1 d t a).2))))

/-- Where leaving the floor is perfect, every round of revision from the floor profile leaves the floor
at the `k` drawers before the horizon. -/
theorem revised_stays_at_floor (perfect : Perfect G low low k N) :
    ∀ m d t a, d < k → t < N → revised G low k N low m d t a = low d t a
  | 0, _, _, _, _, _ => rfl
  | m + 1, _, _, a, dk, tN =>
    (revise_congr (rules := revised G low k N low m) (rules' := low) dk tN
      (fun d' t' a' _ t'N d'k => revised_stays_at_floor perfect m d' t' a' d'k t'N) a).trans
      (revise_at_perfect_floor perfect dk tN a)

/-- **Where leaving the floor is perfect, revision from every profile comes to the floor** from round
`N * k` on, at the `k` drawers before the horizon, for every law. With the stock's `floors_perfect`
as the premise this re-derives the first conjunct of the stock's `revised_at_floors`, which for the
least `p` it admits already covers every start from round `p * N + 1`, with `p * N ≤ N * k`; that
case is not restated. -/
theorem revised_reaches_perfect_floor (perfect : Perfect G low low k N) (start : Nat → Nat → Nat → Nat)
    {m : Nat} (enough : N * k ≤ m) :
    ∀ d t a, d < k → t < N → revised G low k N start m d t a = low d t a :=
  fun d t a dk tN =>
    (revised_one_profile start low enough d t a dk tN).trans (revised_stays_at_floor perfect m d t a dk tN)

/-- What drawers `d, …, d + c + c' - 1` leave is what the last `c'` leave of what the first `c` leave. -/
theorem pass_add {rules : Nat → Nat → Nat → Nat} {t : Nat} (c' : Nat) :
    ∀ c d b, pass rules t d (c + c') b = pass rules t (d + c) c' (pass rules t d c b)
  | 0, d, b => congrArg (fun n => pass rules t d n b) (Nat.zero_add c')
  | c + 1, d, b => by
    rw [Nat.add_right_comm c 1 c']
    show pass rules t (d + 1) (c + c') (rules d t b) =
      pass rules t (d + (c + 1)) c' (pass rules t (d + 1) c (rules d t b))
    rw [pass_add c' c (d + 1) (rules d t b)]
    exact congrArg (fun e => pass rules t e c' (pass rules t (d + 1) c (rules d t b))) (Nat.add_right_comm d 1 c)

/-- What all `k` drawers leave at `t` is what the drawers after `d` leave of what `d` leaves. -/
theorem pass_split {rules : Nat → Nat → Nat → Nat} {t d : Nat} (dk : d < k) (z : Nat) :
    pass rules t 0 k z = pass rules t (d + 1) (k - (d + 1)) (rules d t (pass rules t 0 d z)) := by
  have whole : d + (k - (d + 1) + 1) = k :=
    (Nat.add_right_comm d (k - (d + 1)) 1).trans (Becoming.add_sub_of_le (m := d + 1) dk)
  have h := pass_add (rules := rules) (t := t) (k - (d + 1) + 1) d 0 z
  rw [whole, Nat.zero_add] at h
  exact h

/-- **Against a perfect profile, no drawer gains by changing its whole rule, from the start of a step.**
Where `rules` is perfect over `N` steps, `dev` keeps every other drawer's rule and gives drawer
`d < k` any rule between its floor and what it is given, drawer `d` draws under `dev` at most what
it draws under `rules` over the steps that remain, from every step and level. -/
theorem perfect_resists_rule_change {rules : Nat → Nat → Nat → Nat} (perfect : Perfect G low rules k N)
    {d : Nat} (dk : d < k) {dev : Nat → Nat → Nat → Nat}
    (others : ∀ e, e ≠ d → ∀ t a, dev e t a = rules e t a)
    (within : ∀ t a, low d t a ≤ dev d t a ∧ dev d t a ≤ a) :
    ∀ j t z, t + j = N → drawn G dev k d j t z ≤ drawn G rules k d j t z
  | 0, _, _, _ => Nat.le_refl 0
  | j + 1, t, z, at_ => by
    have at' : t + j + 1 = N := at_
    have before : pass dev t 0 d z = pass rules t 0 d z :=
      pass_congr d 0 z fun e a _ lt =>
        others e (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.zero_add d)))) t a
    have afterD : ∀ b, pass dev t (d + 1) (k - (d + 1)) b = pass rules t (d + 1) (k - (d + 1)) b :=
      fun b => pass_congr (k - (d + 1)) (d + 1) b fun e a le _ => others e (Nat.ne_of_gt le) t a
    have ih := perfect_resists_rule_change perfect dk others within j (t + 1)
      (G t (pass rules t (d + 1) (k - (d + 1)) (dev d t (pass rules t 0 d z))))
      ((Nat.add_right_comm t 1 j).trans at')
    have best := perfect.2 t j at' d dk (pass rules t 0 d z) (dev d t (pass rules t 0 d z))
      (within t _).1 (within t _).2
    show pass dev t 0 d z - dev d t (pass dev t 0 d z) + drawn G dev k d j (t + 1) (G t (pass dev t 0 k z)) ≤
      pass rules t 0 d z - rules d t (pass rules t 0 d z) + drawn G rules k d j (t + 1) (G t (pass rules t 0 k z))
    rw [pass_split (rules := dev) dk z, pass_split (rules := rules) dk z, before, afterD]
    exact Nat.le_trans (Nat.add_le_add_left ih _) best

/-- Against a perfect profile, what drawer `d < k` draws after leaving `b` at `t` is no more where it
changes its whole rule within its bounds, the others keeping theirs. -/
theorem later_resists_rule_change {rules : Nat → Nat → Nat → Nat} (perfect : Perfect G low rules k N)
    {d : Nat} (dk : d < k) {dev : Nat → Nat → Nat → Nat}
    (others : ∀ e, e ≠ d → ∀ t a, dev e t a = rules e t a)
    (within : ∀ t a, low d t a ≤ dev d t a ∧ dev d t a ≤ a) {t j : Nat} (at_ : t + j + 1 = N) (b : Nat) :
    later G dev k d j t b ≤ later G rules k d j t b := by
  have afterD : pass dev t (d + 1) (k - (d + 1)) b = pass rules t (d + 1) (k - (d + 1)) b :=
    pass_congr (k - (d + 1)) (d + 1) b fun e a le _ => others e (Nat.ne_of_gt le) t a
  show drawn G dev k d j (t + 1) (G t (pass dev t (d + 1) (k - (d + 1)) b)) ≤
    drawn G rules k d j (t + 1) (G t (pass rules t (d + 1) (k - (d + 1)) b))
  rw [afterD]
  exact perfect_resists_rule_change perfect dk others within j (t + 1) _ ((Nat.add_right_comm t 1 j).trans at_)

/-- **Perfect is exactly: no drawer gains at any node by changing its whole rule.** A profile is perfect
over `N` steps iff each of its rules leaves between its floor and what is given and, for every
drawer `d < k`, every rule `dev` that keeps the others' rules and gives `d` any rule within its
bounds, at every step `t` before the horizon and every amount `a` given to `d` there (reached by
the play or not), what `d` draws there and over the steps that remain under `dev` is at most what
it draws under the profile. The one-step condition `Perfect` and the whole-rule condition agree:
the finite-horizon one-shot deviation principle of this model, both directions. -/
theorem perfect_iff_no_rule_change {rules : Nat → Nat → Nat → Nat} :
    Perfect G low rules k N ↔
      (∀ d t a, low d t a ≤ rules d t a ∧ rules d t a ≤ a) ∧
      ∀ d, d < k → ∀ dev : Nat → Nat → Nat → Nat, (∀ e, e ≠ d → ∀ t a, dev e t a = rules e t a) →
        (∀ t a, low d t a ≤ dev d t a ∧ dev d t a ≤ a) → ∀ t j a, t + j + 1 = N →
          a - dev d t a + later G dev k d j t (dev d t a) ≤
            a - rules d t a + later G rules k d j t (rules d t a) :=
  ⟨fun perfect => ⟨perfect.1, fun d dk dev others within t j a at_ =>
      Nat.le_trans
        (Nat.add_le_add_left (later_resists_rule_change perfect dk others within at_ (dev d t a)) _)
        (perfect.2 t j at_ d dk a (dev d t a) (within t a).1 (within t a).2)⟩,
   fun ⟨leaves, noGain⟩ => ⟨leaves, fun t j at_ d dk a b floor le => by
      have here : changedAt rules d t a b d t a = b := if_pos ⟨rfl, rfl, rfl⟩
      have others : ∀ e, e ≠ d → ∀ s x, changedAt rules d t a b e s x = rules e s x :=
        fun e ne _ _ => if_neg fun h => ne h.1
      have within : ∀ s x, low d s x ≤ changedAt rules d t a b d s x ∧ changedAt rules d t a b d s x ≤ x :=
        fun s x => if h : d = d ∧ s = t ∧ x = a then by
            rw [show changedAt rules d t a b d s x = b from if_pos h]
            obtain ⟨_, rfl, rfl⟩ := h
            exact ⟨floor, le⟩
          else by
            rw [show changedAt rules d t a b d s x = rules d s x from if_neg h]
            exact leaves d s x
      have lat : ∀ b', later G (changedAt rules d t a b) k d j t b' = later G rules k d j t b' :=
        later_congr dk at_ fun d' t' a' order _ _ => if_neg fun h => match order with
          | .inl lt => Nat.lt_irrefl t (Eq.subst (motive := fun x => t < x) h.2.1 lt)
          | .inr ⟨_, dd'⟩ => Nat.lt_irrefl d (Eq.subst (motive := fun x => d < x) h.1 dd')
      have key := noGain d dk (changedAt rules d t a b) others within t j a at_
      rw [here, lat] at key
      exact key⟩⟩

end Becoming.Optimum.InTurn
