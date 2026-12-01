import Becoming.RunTurns
import Becoming.LoopReturn

/-!
# A ring answers itself through its loop: the sign of a loop bounds its return (row FW1)

A ring of `m + 1` conditions on whole-number levels: condition `0` answers condition `m`, and
condition `i + 1` answers condition `i`, each through its own link `f c : Nat → Nat`
(`RingTurns.step`). One condition's level comes back to it after one circuit of `m + 1` steps
through the loop's return map (`LoopReturn.returnMap`) of the links in ring order
(`RingTurns.ring_return`), so it is had again one circuit later exactly where its level is a rest
of that return map (`RingTurns.ring_rest_iff`). The return map reverses the order where the loop is
odd; the level itself comes back as its reflection only for reflecting rings (below). On a band of levels up to `hi`, where each link keeps the band and
either keeps or reverses the order there:

* **The sign of the loop is the parity of its reversing links.** The return map keeps the band,
  and keeps the order where the number of reversing links is even and reverses it where it is odd
  (`RingTurns.around_link`), one composition law of signs (`RingTurns.Link.comp`).
* **An even loop comes back as itself.** From step `(m + 1) * hi` on, every condition of the ring
  is had again `m + 1` steps later (`RingTurns.even_returns`, by `BandRest.rests_on_band` on the
  return map).
* **An odd loop comes back within two circuits.** From step `(m + 1) * (hi + hi)` on, every
  condition is had again `2 (m + 1)` steps later (`RingTurns.odd_returns`, by
  `RunTurns.reversing_period_two` on the return map).
* **Where every link is the identity or the reflection `hi - y`, an odd loop returns each level as
  its reflection after one circuit, from the start**, and as itself after two; with `hi` odd no
  level is ever had again one circuit later (`RingTurns.reflecting_returns`,
  `RingTurns.reflecting_never_one_circuit`).
* **The bounds are attained.** A single unit carried round an untwisted ring of `m + 1` returns
  first at step `m + 1` (`RingTurns.shift_exact`); the twisted ring on two values from all zeros
  returns first at step `2 (m + 1)` (`RingTurns.twisted_exact`). Both meet the band, start and
  sign premises of `even_returns` and `odd_returns`, checked through `RingTurns.Reflects.link`
  (`RingTurns.shift_meets`, `RingTurns.twisted_meets`); the twisted ring, meeting all of
  `even_returns`' premises but the parity, is also its parity wall.
* **One link is the old law, by specialisation.** The one-condition ring is the run of its link
  (`RingTurns.one_link`); its odd case is `RunTurns.reversing_period_two` with the same threshold
  `hi + hi` (`RingTurns.one_link_reversing`), and its even case is `BandRest.rests_on_band`'s rest
  within `hi` steps (`RingTurns.one_link_keeping`). The ring laws are proved through these two
  laws, so this recovers them and retires no proof.
* **Walls.** A link that neither keeps nor reverses the order (`RunTurns.ThreeCycle`) gives a
  one-link ring that is had again neither one nor two steps later from any step on
  (`RingTurns.wall_neither`, which states that its link keeps the band and is of neither sign); a
  link keeping the order but no band never returns (`RingTurns.wall_unbounded`); an odd loop on a
  band with a reflection's rest can come back as itself after one circuit
  (`RingTurns.wall_rest_of_odd_loop`, which states that its link reflects with `hi = 2` even).

Nothing here is new as mathematics: an antitone map's square is monotone, compositions of
monotone and antitone maps multiply their signs, and a bounded monotone run of whole numbers comes
to rest. For two values this agrees with the rule for Boolean automata circuits as the reader
recalled it (Demongeot, Noual and Sené 2012; not checked here): positive loops of length `k` have
periods dividing `k`, negative ones periods dividing `2 k`.
-/

namespace Becoming

namespace RingTurns

/-! ## Signs and counts -/

/-- `b` flipped where `a` is `true`: the sum of two signs. -/
def flips : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- Whether a count is odd. -/
def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n

/-- `flips` is Init's `Bool.xor`. -/
theorem flips_xor (a b : Bool) : flips a b = Bool.xor a b := by
  cases a <;> cases b <;> rfl

theorem flips_not (a b : Bool) : flips (!a) b = !(flips a b) := by
  cases a <;> cases b <;> rfl

theorem flips_three (a b c : Bool) : flips a (flips b c) = flips b (flips c a) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem odd_add (p : Nat) : ∀ q, odd (p + q) = flips (odd q) (odd p)
  | 0 => by cases odd p <;> rfl
  | q + 1 => (congrArg (!·) (odd_add p q)).trans (flips_not (odd q) (odd p)).symm

theorem odd_add_cond (r : Nat) : ∀ b, odd (r + cond b 1 0) = flips b (odd r)
  | false => rfl
  | true => rfl

theorem odd_double : ∀ y, odd (y + y) = false
  | 0 => rfl
  | y + 1 =>
    have e : y + 1 + (y + 1) = y + y + 1 + 1 :=
      congrArg (· + 1) (Nat.succ_add y y)
    (congrArg odd e).trans ((congrArg (fun b => !(!b)) (odd_double y)))

/-! ## The ring -/

/-- **One step of a ring of `m + 1` conditions.** Condition `0` answers condition `m` through the
link `f 0`; condition `i + 1` answers condition `i` through the link `f (i + 1)`. Levels at indices
above `m` are outside the ring. -/
def step (m : Nat) (f : Nat → Nat → Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => f 0 (x m)
  | i + 1 => f (i + 1) (x i)

/-- The links `f (a + 1)`, …, `f (a + j)`, in the order a level passes through them. -/
def links (f : Nat → Nat → Nat) : Nat → Nat → List (Nat → Nat)
  | _, 0 => []
  | a, j + 1 => f (a + 1) :: links f (a + 1) j

/-- The links of the ring whose last index is `i + j`, from `i + 1` round to `i`. -/
def around (f : Nat → Nat → Nat) (i j : Nat) : List (Nat → Nat) :=
  links f i j ++ f 0 :: links f 0 i

/-- The number of reversing links among `a + 1`, …, `a + j`, where `rev c` says link `c`
reverses. -/
def reversals (rev : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | a, j + 1 => reversals rev (a + 1) j + cond (rev (a + 1)) 1 0

/-- The number of reversing links of the ring `0`, …, `m`. -/
def ringReversals (rev : Nat → Bool) (m : Nat) : Nat :=
  reversals rev 0 m + cond (rev 0) 1 0

theorem returnMap_append : ∀ (l₁ l₂ : List (Nat → Nat)) (y : Nat),
    LoopReturn.returnMap (l₁ ++ l₂) y = LoopReturn.returnMap l₂ (LoopReturn.returnMap l₁ y)
  | [], _, _ => rfl
  | g :: gs, l₂, y => returnMap_append gs l₂ (g y)

theorem reversals_add (rev : Nat → Bool) : ∀ (i j a : Nat),
    reversals rev a (i + j) = reversals rev (a + i) j + reversals rev a i
  | 0, j, a => congrArg (reversals rev a) (Nat.zero_add j)
  | i + 1, j, a =>
    have e : i + 1 + j = i + j + 1 := Nat.succ_add i j
    have ea : a + 1 + i = a + (i + 1) := Nat.succ_add a i
    (congrArg (reversals rev a) e).trans
      ((congrArg (· + cond (rev (a + 1)) 1 0) (reversals_add rev i j (a + 1))).trans
        ((Nat.add_assoc _ _ _).trans
          (congrArg (fun c => reversals rev c j + reversals rev a (i + 1)) ea)))

/-! ## Where a level goes -/

section Run

variable {m : Nat} {f : Nat → Nat → Nat} {x : Nat → Nat}

/-- **A level passes along the ring.** `j` steps after step `t`, condition `a + j` holds the level
of condition `a` at `t` carried through the links `f (a + 1)`, …, `f (a + j)`. -/
theorem pass (m : Nat) (f : Nat → Nat → Nat) (x : Nat → Nat) : ∀ (j a t : Nat),
    Law.orbit (step m f) x (t + j) (a + j) =
      LoopReturn.returnMap (links f a j) (Law.orbit (step m f) x t a)
  | 0, _, _ => rfl
  | j + 1, a, t =>
    have e1 : t + 1 + j = t + (j + 1) := Nat.succ_add t j
    have e2 : a + 1 + j = a + (j + 1) := Nat.succ_add a j
    have h := pass m f x j (a + 1) (t + 1)
    by rw [e1, e2] at h; exact h

/-- **A ring answers itself after one circuit.** In the ring whose last index is `i + j`, the level
of condition `i` at step `t + (i + j + 1)` is its level at `t` carried once round the loop, through
the return map (`LoopReturn.returnMap`) of the links from `i + 1` round to `i`. -/
theorem ring_return (f : Nat → Nat → Nat) (x : Nat → Nat) (i j t : Nat) :
    Law.orbit (step (i + j) f) x (t + (i + j + 1)) i =
      LoopReturn.returnMap (around f i j) (Law.orbit (step (i + j) f) x t i) :=
  have first := pass (i + j) f x j i t
  have wrap : Law.orbit (step (i + j) f) x (t + j + 1) 0 =
      f 0 (Law.orbit (step (i + j) f) x (t + j) (i + j)) := rfl
  have second := pass (i + j) f x i 0 (t + j + 1)
  have et : t + j + 1 + i = t + (i + j + 1) :=
    (Nat.add_assoc t (j + 1) i).trans
      (congrArg (t + ·) ((Nat.add_comm (j + 1) i).trans (Nat.add_assoc i j 1).symm))
  have ei : 0 + i = i := Nat.zero_add i
  by
    rw [et, ei, wrap, first] at second
    exact second.trans (returnMap_append (links f i j) (f 0 :: links f 0 i) _).symm

/-- **Sampled once a circuit, a condition runs the return map.** The level of condition `i` at step
`r + (i + j + 1) * n` is the `n`-th step of the return map from its level at `r`. -/
theorem sampled (f : Nat → Nat → Nat) (x : Nat → Nat) (i j r : Nat) : ∀ n,
    Law.orbit (step (i + j) f) x (r + (i + j + 1) * n) i =
      Law.orbit (LoopReturn.returnMap (around f i j)) (Law.orbit (step (i + j) f) x r i) n
  | 0 => rfl
  | n + 1 =>
    have e : r + (i + j + 1) * (n + 1) = r + (i + j + 1) * n + (i + j + 1) :=
      (Nat.add_assoc r _ _).symm
    (congrArg (fun t => Law.orbit (step (i + j) f) x t i) e).trans
      ((ring_return f x i j _).trans
        (congrArg (LoopReturn.returnMap (around f i j)) (sampled f x i j r n)))

/-- **Had again one circuit later exactly where a rest of the return map.** At every step `t`, in
the ring whose last index is `i + j`, condition `i` is had again `i + j + 1` steps later if and only
if its level at `t` is a rest of the return map of the links from `i + 1` round to `i`. -/
theorem ring_rest_iff (f : Nat → Nat → Nat) (x : Nat → Nat) (i j t : Nat) :
    Law.orbit (step (i + j) f) x (t + (i + j + 1)) i = Law.orbit (step (i + j) f) x t i ↔
      LoopReturn.returnMap (around f i j) (Law.orbit (step (i + j) f) x t i) =
        Law.orbit (step (i + j) f) x t i :=
  ⟨fun h => (ring_return f x i j t).symm.trans h, fun h => (ring_return f x i j t).trans h⟩

theorem le_of_eq_of_le {a b c : Nat} (e : a = b) (le : b ≤ c) : a ≤ c := e ▸ le

/-- Every step is a circuit count and a remainder below the circuit length. -/
theorem divide (k : Nat) (pos : 0 < k) : ∀ t, ∃ n r, r < k ∧ t = r + k * n
  | 0 => ⟨0, 0, pos, rfl⟩
  | t + 1 =>
    match divide k pos t with
    | ⟨n, r, lt, e⟩ =>
      match Nat.decLt (r + 1) k with
      | isTrue more => ⟨n, r + 1, more, (congrArg (· + 1) e).trans (Nat.add_right_comm r _ 1)⟩
      | isFalse full =>
        have same : r + 1 = k := Nat.le_antisymm lt (Nat.ge_of_not_lt full)
        ⟨n + 1, 0, pos,
          (congrArg (· + 1) e).trans ((Nat.add_right_comm r _ 1).trans
            ((congrArg (· + k * n) same).trans ((Nat.add_comm k (k * n)).trans
              (Nat.zero_add _).symm)))⟩

/-- Where the step is at least `k * hi`, its circuit count is at least `hi`. -/
theorem count_late {k hi n r : Nat} (lt : r < k) (late : k * hi ≤ r + k * n) : hi ≤ n :=
  Nat.ge_of_not_lt fun early =>
    Nat.not_le_of_gt
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt (k * n))
        (le_of_eq_of_le (Nat.add_comm k (k * n)) (Nat.mul_le_mul_left k early)))
      late

end Run

/-! ## The sign of a loop -/

/-- A link on the band up to `hi` with sign `b`: it keeps the band, and keeps the order there
(`false`) or reverses it (`true`). -/
def Link (hi : Nat) (g : Nat → Nat) : Bool → Prop
  | false => (∀ y, y ≤ hi → g y ≤ hi) ∧ ∀ a b, a ≤ b → b ≤ hi → g a ≤ g b
  | true => (∀ y, y ≤ hi → g y ≤ hi) ∧ ∀ a b, a ≤ b → b ≤ hi → g b ≤ g a

theorem Link.keeps {hi : Nat} {g : Nat → Nat} : ∀ {b : Bool}, Link hi g b → ∀ y, y ≤ hi → g y ≤ hi
  | false, l => l.1
  | true, l => l.1

/-- **Signs compose.** A link of sign `a` followed by one of sign `b` is a link of sign
`flips a b`: two reversals keep the order. -/
theorem Link.comp {hi : Nat} {g h : Nat → Nat} :
    ∀ {a b : Bool}, Link hi g a → Link hi h b → Link hi (fun y => h (g y)) (flips a b)
  | false, false, lg, lh => ⟨fun y w => lh.1 _ (lg.1 y w),
      fun a b le top => lh.2 _ _ (lg.2 a b le top) (lg.1 b top)⟩
  | false, true, lg, lh => ⟨fun y w => lh.1 _ (lg.1 y w),
      fun a b le top => lh.2 _ _ (lg.2 a b le top) (lg.1 b top)⟩
  | true, false, lg, lh => ⟨fun y w => lh.1 _ (lg.1 y w),
      fun a b le top => lh.2 _ _ (lg.2 a b le top) (lg.1 a (Nat.le_trans le top))⟩
  | true, true, lg, lh => ⟨fun y w => lh.1 _ (lg.1 y w),
      fun a b le top => lh.2 _ _ (lg.2 a b le top) (lg.1 a (Nat.le_trans le top))⟩

/-- **Any property of links that composes by signs passes to segments of the ring.** Where `Q`
holds of the identity with sign `false`, is kept by composition with signs adding
(`flips`), does not depend on more than the values, and holds of every link `c ≤ m` with its sign
`rev c`, it holds of the links `a + 1`, …, `a + j` taken together, with the parity of their
reversing links, while `a + j ≤ m`. -/
theorem segment {Q : (Nat → Nat) → Bool → Prop} {m : Nat} {f : Nat → Nat → Nat} {rev : Nat → Bool}
    (qid : Q (fun y => y) false)
    (qcomp : ∀ {g h a b}, Q g a → Q h b → Q (fun y => h (g y)) (flips a b))
    (qext : ∀ {g g' b}, (∀ y, g y = g' y) → Q g b → Q g' b)
    (qlink : ∀ c, c ≤ m → Q (f c) (rev c)) :
    ∀ j a, a + j ≤ m → Q (LoopReturn.returnMap (links f a j)) (odd (reversals rev a j))
  | 0, _, _ => qext (fun _ => rfl) qid
  | j + 1, a, within =>
    have here : a + 1 ≤ m := Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) a) within
    have rest : a + 1 + j ≤ m := le_of_eq_of_le (Nat.succ_add a j) within
    have q := qcomp (qlink (a + 1) here) (segment qid qcomp qext qlink j (a + 1) rest)
    have sign : flips (rev (a + 1)) (odd (reversals rev (a + 1) j)) =
        odd (reversals rev a (j + 1)) := (odd_add_cond _ _).symm
    qext (fun _ => rfl) (sign ▸ q)

/-- **The whole loop carries the parity of the ring's reversing links.** Under the premises of
`segment` for the ring whose last index is `i + j`, the return map round the loop from `i + 1` to
`i` has the property with the sign `odd (ringReversals rev (i + j))`. -/
theorem around_q {Q : (Nat → Nat) → Bool → Prop} {f : Nat → Nat → Nat} {rev : Nat → Bool}
    {i j : Nat}
    (qid : Q (fun y => y) false)
    (qcomp : ∀ {g h a b}, Q g a → Q h b → Q (fun y => h (g y)) (flips a b))
    (qext : ∀ {g g' b}, (∀ y, g y = g' y) → Q g b → Q g' b)
    (qlink : ∀ c, c ≤ i + j → Q (f c) (rev c)) :
    Q (LoopReturn.returnMap (around f i j)) (odd (ringReversals rev (i + j))) :=
  have s1 := segment qid qcomp qext qlink j i (Nat.le_refl _)
  have s0 := segment qid qcomp qext qlink i 0
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add i)) (Nat.le_add_right i j))
  have q := qcomp s1 (qcomp (qlink 0 (Nat.zero_le _)) s0)
  have sign : flips (odd (reversals rev i j)) (flips (rev 0) (odd (reversals rev 0 i))) =
      odd (ringReversals rev (i + j)) :=
    have add : reversals rev 0 (i + j) = reversals rev i j + reversals rev 0 i :=
      (reversals_add rev i j 0).trans (congrArg (fun c => reversals rev c j + reversals rev 0 i)
        (Nat.zero_add i))
    (flips_three _ _ _).trans
      ((congrArg (flips (rev 0)) (odd_add _ _).symm).trans
        ((congrArg (fun n => flips (rev 0) (odd n)) add.symm).trans (odd_add_cond _ _).symm))
  qext (fun y => (returnMap_append (links f i j) (f 0 :: links f 0 i) y).symm) (sign ▸ q)

/-- **The sign of a loop is the parity of its reversing links.** Where every link `c ≤ i + j`
keeps the band up to `hi` and keeps (`rev c = false`) or reverses (`rev c = true`) the order
there, the return map of the ring from `i + 1` round to `i` keeps the band, keeps the order where
the number of reversing links is even, and reverses it where it is odd. -/
theorem around_link {hi : Nat} {f : Nat → Nat → Nat} {rev : Nat → Bool} {i j : Nat}
    (signed : ∀ c, c ≤ i + j → Link hi (f c) (rev c)) :
    Link hi (LoopReturn.returnMap (around f i j)) (odd (ringReversals rev (i + j))) :=
  around_q (Q := Link hi)
    ⟨fun _ w => w, fun _ _ le _ => le⟩
    (fun lg lh => Link.comp lg lh)
    (fun {_ _ b} same l => match b, l with
      | false, l => ⟨fun y w => (same y) ▸ l.1 y w,
          fun a c le top => (same a) ▸ (same c) ▸ l.2 a c le top⟩
      | true, l => ⟨fun y w => (same y) ▸ l.1 y w,
          fun a c le top => (same a) ▸ (same c) ▸ l.2 a c le top⟩)
    signed

/-! ## Return as itself, or within two circuits -/

/-- The ring keeps every condition within the band. -/
theorem within {hi m : Nat} {f : Nat → Nat → Nat} {x : Nat → Nat}
    (keeps : ∀ c, c ≤ m → ∀ y, y ≤ hi → f c y ≤ hi) (start : ∀ i, i ≤ m → x i ≤ hi) :
    ∀ t i, i ≤ m → Law.orbit (step m f) x t i ≤ hi
  | 0, i, le => start i le
  | t + 1, 0, _ => keeps 0 (Nat.zero_le m) _ (within keeps start t m (Nat.le_refl m))
  | t + 1, i + 1, le => keeps (i + 1) le _ (within keeps start t i (Nat.le_of_succ_le le))

/-- **An even loop comes back as itself.** In a ring of `m + 1` conditions on the band up to `hi`,
each link keeping the band and keeping or reversing the order there, with an even number of
reversing links, from a start within the band: from step `(m + 1) * hi` on, every condition is had
again `m + 1` steps later. Proved by `BandRest.rests_on_band` on each condition's return map
(`around_link`), sampled once a circuit (`sampled`). -/
theorem even_returns {hi m : Nat} {f : Nat → Nat → Nat} {rev : Nat → Bool} {x : Nat → Nat}
    (signed : ∀ c, c ≤ m → Link hi (f c) (rev c)) (start : ∀ i, i ≤ m → x i ≤ hi)
    (even : odd (ringReversals rev m) = false) :
    ∀ t, (m + 1) * hi ≤ t → ∀ i, i ≤ m →
      Law.orbit (step m f) x (t + (m + 1)) i = Law.orbit (step m f) x t i := by
  intro t late i le
  obtain ⟨j, rfl⟩ := le_dest le
  obtain ⟨n, r, lt, rfl⟩ := divide (i + j + 1) (Nat.succ_pos _) t
  have far : hi ≤ n := count_late lt late
  have l : Link hi (LoopReturn.returnMap (around f i j)) false := even ▸ around_link signed
  have y_in : Law.orbit (step (i + j) f) x r i ≤ hi :=
    within (fun c w => (signed c w).keeps) start r i le
  obtain ⟨N, le_N, still⟩ := BandRest.rests_on_band l.2 l.1 y_in
  obtain ⟨d, e⟩ := le_dest (Nat.le_trans le_N far)
  have rest : Law.orbit (LoopReturn.returnMap (around f i j))
      (Law.orbit (step (i + j) f) x r i) (n + 1) =
      Law.orbit (LoopReturn.returnMap (around f i j)) (Law.orbit (step (i + j) f) x r i) n := by
    rw [e]; exact still d
  have shift : r + (i + j + 1) * n + (i + j + 1) = r + (i + j + 1) * (n + 1) :=
    Nat.add_assoc r _ _
  rw [shift, sampled f x i j r (n + 1), sampled f x i j r n]
  exact rest

/-- **An odd loop comes back within two circuits.** In a ring of `m + 1` conditions on the band up
to `hi`, each link keeping the band and keeping or reversing the order there, with an odd number of
reversing links, from a start within the band: from step `(m + 1) * (hi + hi)` on, every condition
is had again `2 (m + 1)` steps later. Proved by `RunTurns.reversing_period_two` on each condition's
return map (`around_link`), sampled once a circuit (`sampled`). -/
theorem odd_returns {hi m : Nat} {f : Nat → Nat → Nat} {rev : Nat → Bool} {x : Nat → Nat}
    (signed : ∀ c, c ≤ m → Link hi (f c) (rev c)) (start : ∀ i, i ≤ m → x i ≤ hi)
    (oddLoop : odd (ringReversals rev m) = true) :
    ∀ t, (m + 1) * (hi + hi) ≤ t → ∀ i, i ≤ m →
      Law.orbit (step m f) x (t + (m + 1) + (m + 1)) i = Law.orbit (step m f) x t i := by
  intro t late i le
  obtain ⟨j, rfl⟩ := le_dest le
  obtain ⟨n, r, lt, rfl⟩ := divide (i + j + 1) (Nat.succ_pos _) t
  have far : hi + hi ≤ n := count_late lt late
  have l : Link hi (LoopReturn.returnMap (around f i j)) true := oddLoop ▸ around_link signed
  have y_in : Law.orbit (step (i + j) f) x r i ≤ hi :=
    within (fun c w => (signed c w).keeps) start r i le
  have back := RunTurns.reversing_period_two l.2 l.1 y_in n far
  have shift : r + (i + j + 1) * n + (i + j + 1) + (i + j + 1) = r + (i + j + 1) * (n + 1 + 1) :=
    (congrArg (· + (i + j + 1)) (Nat.add_assoc r _ _)).trans (Nat.add_assoc r _ _)
  rw [shift, sampled f x i j r (n + 1 + 1), sampled f x i j r n]
  exact back

/-! ## Reflecting rings: the return is the reflection, from the start -/

/-- `hi - (hi - y) = y` on the band. -/
theorem reflect_twice {hi y : Nat} (w : y ≤ hi) : hi - (hi - y) = y :=
  (congrArg (· - (hi - y)) (Naturals.sub_add_cancel w).symm).trans
    ((congrArg (· - (hi - y)) (Nat.add_comm (hi - y) y)).trans (Naturals.add_sub_cancel y (hi - y)))

/-- A link that is the identity (`false`) or the reflection `hi - y` (`true`) on the band. -/
def Reflects (hi : Nat) (g : Nat → Nat) (b : Bool) : Prop :=
  ∀ y, y ≤ hi → g y = cond b (hi - y) y

theorem Reflects.keeps {hi : Nat} {g : Nat → Nat} {b : Bool} (r : Reflects hi g b) :
    ∀ y, y ≤ hi → g y ≤ hi := fun y w =>
  (r y w) ▸ (match b with
    | false => w
    | true => Nat.sub_le hi y)

/-- Taking away more leaves less. -/
theorem sub_le_sub_left' (hi : Nat) {a c : Nat} (le : a ≤ c) : hi - c ≤ hi - a := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (Nat.pred_le _) ih

/-- **A reflecting link is a signed link.** The identity keeps the order on the band, and the
reflection `hi - y` reverses it; both keep the band. -/
theorem Reflects.link {hi : Nat} {g : Nat → Nat} : ∀ {b : Bool}, Reflects hi g b → Link hi g b
  | false, r => ⟨r.keeps, fun a c le top =>
      le_of_eq_of_le (r a (Nat.le_trans le top)) (Nat.le_trans le (Nat.le_of_eq (r c top).symm))⟩
  | true, r => ⟨r.keeps, fun a c le top =>
      le_of_eq_of_le (r c top)
        (Nat.le_trans (sub_le_sub_left' hi le) (Nat.le_of_eq (r a (Nat.le_trans le top)).symm))⟩

theorem Reflects.comp {hi : Nat} {g h : Nat → Nat} {a b : Bool} (rg : Reflects hi g a)
    (rh : Reflects hi h b) : Reflects hi (fun y => h (g y)) (flips a b) := fun y w =>
  (rh (g y) (rg.keeps y w)).trans (by
    rw [rg y w]
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · exact reflect_twice w)

/-- **A reflecting ring returns each level as its reflection after one circuit, from the start.**
Where every link `c ≤ m` is on the band up to `hi` the identity (`rev c = false`) or the reflection
`hi - y` (`rev c = true`), from a start within the band: at every step `t`, every condition is had
`m + 1` steps later as its reflection where the number of reflecting links is odd, and as itself
where it is even. -/
theorem reflecting_returns {hi m : Nat} {f : Nat → Nat → Nat} {rev : Nat → Bool} {x : Nat → Nat}
    (reflects : ∀ c, c ≤ m → Reflects hi (f c) (rev c)) (start : ∀ i, i ≤ m → x i ≤ hi) :
    ∀ t i, i ≤ m → Law.orbit (step m f) x (t + (m + 1)) i =
      cond (odd (ringReversals rev m)) (hi - Law.orbit (step m f) x t i) (Law.orbit (step m f) x t i) := by
  intro t i le
  obtain ⟨j, rfl⟩ := le_dest le
  have r : Reflects hi (LoopReturn.returnMap (around f i j)) (odd (ringReversals rev (i + j))) :=
    around_q (Q := Reflects hi) (fun _ _ => rfl) (fun rg rh => Reflects.comp rg rh)
      (fun same r y w => (same y).symm.trans (r y w)) reflects
  exact (ring_return f x i j t).trans
    (r _ (within (fun c w => (reflects c w).keeps) start t i le))

/-- **With `hi` odd and an odd number of reflections, no level is ever had again one circuit
later**, and every level is had again two circuits later, from every step. -/
theorem reflecting_never_one_circuit {hi m : Nat} {f : Nat → Nat → Nat} {rev : Nat → Bool}
    {x : Nat → Nat}
    (reflects : ∀ c, c ≤ m → Reflects hi (f c) (rev c)) (start : ∀ i, i ≤ m → x i ≤ hi)
    (oddLoop : odd (ringReversals rev m) = true) (oddHi : odd hi = true) :
    ∀ t i, i ≤ m →
      Law.orbit (step m f) x (t + (m + 1)) i ≠ Law.orbit (step m f) x t i ∧
      Law.orbit (step m f) x (t + (m + 1) + (m + 1)) i = Law.orbit (step m f) x t i := by
  intro t i le
  have once := reflecting_returns reflects start t i le
  have twice := reflecting_returns reflects start (t + (m + 1)) i le
  rw [oddLoop] at once twice
  have w := within (fun c w => (reflects c w).keeps) start t i le
  refine ⟨fun same => ?_, ?_⟩
  · have e : hi = Law.orbit (step m f) x t i + Law.orbit (step m f) x t i :=
      (Naturals.sub_add_cancel w).symm.trans
        (congrArg (· + Law.orbit (step m f) x t i) (once.symm.trans same))
    have h := congrArg odd e
    rw [oddHi, odd_double] at h
    exact Bool.noConfusion h
  · exact twice.trans ((congrArg (hi - ·) once).trans (reflect_twice w))

/-! ## The bounds attained -/

/-- A single unit at condition `0`, nothing elsewhere. -/
def unit : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

/-- The identity links of an untwisted ring. -/
def same (_ : Nat) (y : Nat) : Nat := y

theorem returnMap_same : ∀ (j a y : Nat), LoopReturn.returnMap (links same a j) y = y
  | 0, _, _ => rfl
  | j + 1, a, y => returnMap_same j (a + 1) y

theorem reversals_none : ∀ (j a : Nat), reversals (fun _ => false) a j = 0
  | 0, _ => rfl
  | j + 1, a => reversals_none j (a + 1)

theorem none_even (m : Nat) : odd (ringReversals (fun _ => false) m) = false := by
  show odd (reversals (fun _ => false) 0 m + 0) = false
  rw [reversals_none]; rfl

/-- **The untwisted ring meets `even_returns`' premises.** Its links keep the band up to one and
keep the order there (through `Reflects.link`), its start is within the band, and it has no
reversing link. -/
theorem shift_meets (m : Nat) :
    (∀ c, c ≤ m → Link 1 (same c) false) ∧ (∀ i, i ≤ m → unit i ≤ 1) ∧
      odd (ringReversals (fun _ => false) m) = false :=
  ⟨fun c _ => Reflects.link (show Reflects 1 (same c) false from fun _ _ => rfl),
   fun i _ => match i with | 0 => Nat.le_refl 1 | _ + 1 => Nat.zero_le 1,
   none_even m⟩

/-- **A single unit carried round an untwisted ring of `m + 1` returns first at step `m + 1`.**
Every condition is had again `m + 1` steps later from every step, and at each step `t` with
`0 < t ≤ m` condition `t` holds the unit, which it did not hold at the start. Its premises are
checked in `shift_meets`. -/
theorem shift_exact (m : Nat) :
    (∀ t i, i ≤ m → Law.orbit (step m same) unit (t + (m + 1)) i = Law.orbit (step m same) unit t i) ∧
    ∀ t, 0 < t → t ≤ m → Law.orbit (step m same) unit t t ≠ unit t := by
  refine ⟨fun t i le => ?_, fun t pos _ => ?_⟩
  · have r := reflecting_returns (hi := 1) (f := same) (rev := fun _ => false) (x := unit)
      (fun _ _ _ _ => rfl) (fun i _ => match i with | 0 => Nat.le_refl 1 | _ + 1 => Nat.zero_le 1)
      t i le
    rw [none_even m] at r
    exact r
  · have p := pass m same unit t 0 0
    rw [returnMap_same] at p
    have p' : Law.orbit (step m same) unit t t = unit 0 :=
      (congrArg (fun n => Law.orbit (step m same) unit n n) (Nat.zero_add t)).symm.trans p
    rw [p']
    match t, pos with
    | _ + 1, _ => exact Naturals.succ_ne_zero 0

/-- The twisted links: the first reflects `1 - y`, the others are the identity. -/
def twist : Nat → Nat → Nat
  | 0, y => 1 - y
  | _ + 1, y => y

/-- All zeros. -/
def zeros (_ : Nat) : Nat := 0

theorem returnMap_twist : ∀ (j a y : Nat), LoopReturn.returnMap (links twist a j) y = y
  | 0, _, _ => rfl
  | j + 1, a, y => returnMap_twist j (a + 1) y

/-- The twisted ring's reversing link is its first alone. -/
def twistRev : Nat → Bool
  | 0 => true
  | _ + 1 => false

theorem reversals_twist : ∀ (j a : Nat), reversals twistRev a j = 0
  | 0, _ => rfl
  | j + 1, a => reversals_twist j (a + 1)

theorem twist_reflects (m : Nat) : ∀ c, c ≤ m → Reflects 1 (twist c) (twistRev c)
  | 0, _ => fun _ _ => rfl
  | _ + 1, _ => fun _ _ => rfl

theorem twist_odd (m : Nat) : odd (ringReversals twistRev m) = true := by
  show odd (reversals twistRev 0 m + 1) = true
  rw [reversals_twist]; rfl

/-- **The twisted ring meets `odd_returns`' premises, and `even_returns`' but the parity.** Its
links keep the band up to one, the first reversing the order there and the others keeping it
(through `Reflects.link`), its start is within the band, and it has one reversing link. -/
theorem twisted_meets (m : Nat) :
    (∀ c, c ≤ m → Link 1 (twist c) (twistRev c)) ∧ (∀ i, i ≤ m → zeros i ≤ 1) ∧
      odd (ringReversals twistRev m) = true :=
  ⟨fun c w => Reflects.link (twist_reflects m c w), fun _ _ => Nat.zero_le 1, twist_odd m⟩

/-- **The twisted ring on two values from all zeros returns first at step `2 (m + 1)`.** Every
condition is had again `2 (m + 1)` steps later from every step and never `m + 1` steps later, and
at each step `t` with `0 < t < 2 (m + 1)` some condition of the ring is not zero. Its premises are
checked in `twisted_meets`: it meets every premise of `even_returns` but the parity, and fails that
law's conclusion at every step. -/
theorem twisted_exact (m : Nat) :
    (∀ t i, i ≤ m →
      Law.orbit (step m twist) zeros (t + (m + 1)) i ≠ Law.orbit (step m twist) zeros t i ∧
      Law.orbit (step m twist) zeros (t + (m + 1) + (m + 1)) i = Law.orbit (step m twist) zeros t i) ∧
    ∀ t, 0 < t → t < (m + 1) + (m + 1) → ∃ i, i ≤ m ∧ Law.orbit (step m twist) zeros t i ≠ 0 := by
  have oddLoop : odd (ringReversals twistRev m) = true := twist_odd m
  have start : ∀ i, i ≤ m → zeros i ≤ 1 := fun _ _ => Nat.zero_le 1
  refine ⟨reflecting_never_one_circuit (twist_reflects m) start oddLoop rfl, fun t pos lt => ?_⟩
  -- Before one circuit, the last condition is still zero.
  have early : ∀ u, u ≤ m → Law.orbit (step m twist) zeros u m = 0 := by
    intro u le
    obtain ⟨d, e⟩ := le_dest le
    have p := pass m twist zeros u d 0
    rw [Nat.zero_add, Nat.add_comm d u, ← e, returnMap_twist] at p
    exact p
  match Nat.decLe t (m + 1) with
  | isTrue le =>
    match t, pos with
    | u + 1, _ =>
      refine ⟨0, Nat.zero_le m, ?_⟩
      show 1 - Law.orbit (step m twist) zeros u m ≠ 0
      rw [early u (Nat.le_of_succ_le_succ le)]
      decide
  | isFalse more =>
    obtain ⟨u, e⟩ := le_dest (Nat.le_of_lt (Nat.lt_of_not_le more))
    have u_le : u ≤ m := Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left (e ▸ lt))
    refine ⟨m, Nat.le_refl m, ?_⟩
    have r := reflecting_returns (twist_reflects m) start u m (Nat.le_refl m)
    rw [oddLoop, early u u_le, Nat.add_comm u (m + 1), ← e] at r
    rw [r]
    decide

/-- **Two conditions, one reversing link.** `s' = a`, `a' = 1 - s`, from `(0, 1)`, goes
`(1, 1)`, `(1, 0)`, `(0, 0)` and back to `(0, 1)` at step four (the reader's example). -/
def pairLinks : Nat → Nat → Nat
  | 0, y => y
  | _ + 1, y => 1 - y

def pairStart : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

theorem pair_four :
    (Law.orbit (step 1 pairLinks) pairStart 1 0, Law.orbit (step 1 pairLinks) pairStart 1 1) = (1, 1) ∧
    (Law.orbit (step 1 pairLinks) pairStart 2 0, Law.orbit (step 1 pairLinks) pairStart 2 1) = (1, 0) ∧
    (Law.orbit (step 1 pairLinks) pairStart 3 0, Law.orbit (step 1 pairLinks) pairStart 3 1) = (0, 0) ∧
    (Law.orbit (step 1 pairLinks) pairStart 4 0, Law.orbit (step 1 pairLinks) pairStart 4 1) = (0, 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## One link is the old law -/

/-- **The one-condition ring is the run of its link.** -/
theorem one_link (f : Nat → Nat → Nat) (x : Nat → Nat) :
    ∀ t, Law.orbit (step 0 f) x t 0 = Law.orbit (f 0) (x 0) t
  | 0 => rfl
  | t + 1 => congrArg (f 0) (one_link f x t)

/-- **The odd one-link case is `RunTurns.reversing_period_two`, with its threshold.** For a step
`g` reversing the order on the band up to `hi` and keeping it, from `x ≤ hi`: from step `hi + hi`
on the run is had again two steps later, read off `odd_returns` at `m = 0`. This is a
specialisation: `odd_returns` is proved through `RunTurns.reversing_period_two`, so it recovers that
law and retires no proof. -/
theorem one_link_reversing {g : Nat → Nat} {hi : Nat}
    (anti : ∀ a b, a ≤ b → b ≤ hi → g b ≤ g a) (keeps : ∀ y, y ≤ hi → g y ≤ hi)
    {x : Nat} (high : x ≤ hi) :
    ∀ n, hi + hi ≤ n → Law.orbit g x (n + 1 + 1) = Law.orbit g x n := fun n late =>
  have r := odd_returns (m := 0) (f := fun _ => g) (rev := fun _ => true) (x := fun _ => x)
    (fun _ _ => ⟨keeps, anti⟩) (fun _ _ => high) rfl n
    (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) late) 0 (Nat.le_refl 0)
  (one_link (fun _ => g) (fun _ => x) _).symm.trans (r.trans (one_link (fun _ => g) (fun _ => x) n))

/-- **The even one-link case: from step `hi` on the run is still** (`BandRest.rests_on_band`'s
rest within `hi` steps), read off `even_returns` at `m = 0`. This is a specialisation:
`even_returns` is proved through `BandRest.rests_on_band`, so it recovers that law and retires no
proof. -/
theorem one_link_keeping {g : Nat → Nat} {hi : Nat}
    (mono : ∀ a b, a ≤ b → b ≤ hi → g a ≤ g b) (keeps : ∀ y, y ≤ hi → g y ≤ hi)
    {x : Nat} (high : x ≤ hi) :
    ∀ n, hi ≤ n → Law.orbit g x (n + 1) = Law.orbit g x n := fun n late =>
  have r := even_returns (m := 0) (f := fun _ => g) (rev := fun _ => false) (x := fun _ => x)
    (fun _ _ => ⟨keeps, mono⟩) (fun _ _ => high) rfl n
    (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) late) 0 (Nat.le_refl 0)
  (one_link (fun _ => g) (fun _ => x) _).symm.trans (r.trans (one_link (fun _ => g) (fun _ => x) n))

/-! ## Walls -/

/-- **Wall: a link that neither keeps nor reverses the order.** The one-link ring whose link is the
period-three regime step of `RunTurns.ThreeCycle`, from one. Its link keeps the band up to three
(`RunTurns.ThreeCycle.keeps`) and the start one is within it, but the link is a signed link of
neither sign there (`RunTurns.ThreeCycle.neither`); from no step on is the ring had again one step
later, nor two steps later. -/
theorem wall_neither :
    ((∀ y, y ≤ 3 → RegimeMargin.step RunTurns.ThreeCycle.giving 1 y ≤ 3) ∧
      ¬ Link 3 (RegimeMargin.step RunTurns.ThreeCycle.giving 1) false ∧
      ¬ Link 3 (RegimeMargin.step RunTurns.ThreeCycle.giving 1) true ∧ 1 ≤ 3) ∧
    (¬ ∃ N, ∀ t, N ≤ t →
      Law.orbit (step 0 fun _ => RegimeMargin.step RunTurns.ThreeCycle.giving 1) (fun _ => 1) (t + 1) 0 =
        Law.orbit (step 0 fun _ => RegimeMargin.step RunTurns.ThreeCycle.giving 1) (fun _ => 1) t 0) ∧
    (¬ ∃ N, ∀ t, N ≤ t →
      Law.orbit (step 0 fun _ => RegimeMargin.step RunTurns.ThreeCycle.giving 1) (fun _ => 1) (t + 2) 0 =
        Law.orbit (step 0 fun _ => RegimeMargin.step RunTurns.ThreeCycle.giving 1) (fun _ => 1) t 0) :=
  have at3 : ∀ N d, Law.orbit (RegimeMargin.step RunTurns.ThreeCycle.giving 1) 1 (3 * N + d) =
      Law.orbit (RegimeMargin.step RunTurns.ThreeCycle.giving 1) 1 d := fun N d =>
    (Law.orbit_add _ 1 (3 * N) d).trans
      (congrArg (fun s => Law.orbit (RegimeMargin.step RunTurns.ThreeCycle.giving 1) s d)
        (RunTurns.ThreeCycle.returns.1 N))
  have late : ∀ N, N ≤ 3 * N := fun N =>
    Nat.le_trans (Nat.le_add_left N (N * 2)) (Nat.le_of_eq (Nat.mul_comm N 3))
  ⟨⟨RunTurns.ThreeCycle.keeps, fun l => RunTurns.ThreeCycle.neither.1 l.2,
     fun l => RunTurns.ThreeCycle.neither.2 l.2, by decide⟩,
   fun ⟨N, after⟩ =>
    RunTurns.ThreeCycle.returns.2.1
      (((at3 N 1).symm.trans ((one_link _ _ _).symm.trans
        ((after (3 * N) (late N)).trans (one_link _ _ _)))).trans (at3 N 0)),
   fun ⟨N, after⟩ =>
    RunTurns.ThreeCycle.returns.2.2
      (((at3 N 2).symm.trans ((one_link _ _ _).symm.trans
        ((after (3 * N) (late N)).trans (one_link _ _ _)))).trans (at3 N 0))⟩

/-- **Wall: a link keeping the order but no band.** The one-link ring whose link adds one is never
had again: at every step `t` and every `p > 0`, its level at `t + p` is not its level at `t`. -/
theorem wall_unbounded (x : Nat → Nat) :
    ∀ t p, 0 < p → Law.orbit (step 0 fun _ y => y + 1) x (t + p) 0 ≠ Law.orbit (step 0 fun _ y => y + 1) x t 0 :=
  have level : ∀ t, Law.orbit (step 0 fun _ y => y + 1) x t 0 = x 0 + t := fun t =>
    (one_link _ x t).trans (by
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg (· + 1) ih)
  fun t p pos same =>
    Naturals.ne_of_lt (Nat.lt_add_of_pos_right (n := x 0 + t) pos)
      ((level t).symm.trans (same.symm.trans ((level (t + p)).trans (Nat.add_assoc (x 0) t p).symm)))

theorem rest_of_reflection : ∀ t, Law.orbit (step 0 fun _ y => 2 - y) (fun _ => 1) t 0 = 1
  | 0 => rfl
  | t + 1 => congrArg (fun y => 2 - y) (rest_of_reflection t)

/-- **Wall: an odd loop can come back as itself.** The one-link ring reflecting `2 - y` on the band
up to two, from one. Its link is the reflection on that band, so a signed link reversing the order
(`Reflects.link`); its one reversing link makes the loop odd; its start is within the band; and
`hi = 2` is even. It holds one at every step: the level is the reflection's rest. So an odd number
of reversing links alone does not keep a level from being had again one circuit later;
`reflecting_never_one_circuit` needs `hi` odd, and this ring fails only that premise. -/
theorem wall_rest_of_odd_loop :
    (Reflects 2 (fun y => 2 - y) true ∧ Link 2 (fun y => 2 - y) true ∧
      odd (ringReversals (fun _ => true) 0) = true ∧ 1 ≤ 2 ∧ odd 2 = false) ∧
    ∀ t, Law.orbit (step 0 fun _ y => 2 - y) (fun _ => 1) t 0 = 1 :=
  have r : Reflects 2 (fun y => 2 - y) true := fun _ _ => rfl
  ⟨⟨r, Reflects.link r, rfl, by decide, rfl⟩, rest_of_reflection⟩

end RingTurns

end Becoming
