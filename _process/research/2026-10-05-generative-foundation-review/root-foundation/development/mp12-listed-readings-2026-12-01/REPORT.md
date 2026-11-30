*The implementer's report on its first draft, as returned (GPT Astra through `cx`), links into the working folder replaced by plain text. The coordinator then removed three of its six theorems, which restated laws already in the core's `Identification` (see the page).*

# MP12 · Finite records for autonomous machines

**L1–L4 are proved as stated.** For two orbits covered by lists of lengths `m` and `n`, agreement on
the first `m + n − 1` readings implies agreement forever. The proof uses the core’s
eventual-periodicity argument and needs no decidable equality on readings or states.
[Lean module][lean] · [Report][report]

- **L1** uses the requested strict inequality `t + 1 < la.length + lb.length`.
- **L2** attains the bound with a constantly false one-state machine and an `n`-state path.
  The optional theorem also attains it for every pair of positive state counts.
- **L3** gives a pair for every record length `N`. The second machine has `N + 1` states,
  one for each of the `N` false positions and one for the true endpoint.
- **L4** compares arbitrary readings of the internal–active pair. Holding makes that pair
  autonomous from step one, even when the two courses have different laws and held values.
  Each component listing is required only on its regulator’s finite return window.

**Last build.** `./build.sh` exited 0. The checker reported 115 modules, 114 reused steps,
`unclean: []`, and the following audit for `Becoming.ListedReadings`.

```json
{"theorems": 6, "declarations": 6, "with_axioms": {}}
```

**Doubts and scope.** No unresolved proof or build issues. The conclusion concerns the two
specified entries under autonomous steps and supplied bounds. It gives no robustness claim
over a family of entries or inputs.

## Declarations

All six declarations are in `Becoming.ListedReadings`. The signatures use the source’s
universe parameters `u v w` and its open core namespaces.

### L1 · Agreement on listed orbits

```lean
theorem agree_of_listed {A : Type u} {B : Type v} {O : Type w}
    {f : A → A} {g : B → B} {a : A} {b : B} (r : A → O) (s : B → O)
    {la : List A} {lb : List B}
    (ha : ∀ t, Law.orbit f a t ∈ la) (hb : ∀ t, Law.orbit g b t ∈ lb)
    (agree : ∀ t, t + 1 < la.length + lb.length → r (Law.orbit f a t) = s (Law.orbit g b t)) :
    ∀ t, r (Law.orbit f a t) = s (Law.orbit g b t)
```

Each listing gives a bounded lasso by `Learning.lasso_of_held`.
`Identification.bounded_agree` compares them at the stated cutoff.

### L2 · The one-state wall

```lean
theorem sharp_at_one (n : Nat) (pos : 0 < n) :
    ∃ (lb : List (Fin n)) (g : Fin n → Fin n) (b : Fin n) (s : Fin n → Bool),
      lb.length = n ∧ (∀ p, p ∈ lb) ∧
      (∀ t, t < n - 1 → (fun _ : Unit => false) (Law.orbit id () t) = s (Law.orbit g b t)) ∧
      s (Law.orbit g b (n - 1)) = true ∧ g (Law.orbit g b (n - 1)) = Law.orbit g b (n - 1)
```

The witness lists `Fin n` with `finBelow`. Induction places the path at position `t` through
the last position, where the reading turns true and the step fixes the state.

### L3 · The unbounded wall

```lean
theorem no_uniform_record (N : Nat) :
    ∃ (A B : Type) (la : List A) (lb : List B) (f : A → A) (g : B → B)
      (a : A) (b : B) (r : A → Bool) (s : B → Bool),
      (∀ x, x ∈ la) ∧ (∀ y, y ∈ lb) ∧
      (∀ t, t < N → r (Law.orbit f a t) = s (Law.orbit g b t)) ∧
      r (Law.orbit f a N) ≠ s (Law.orbit g b N)
```

Use L2 at `n = N + 1`, with `[()]` and `finBelow (N + 1) (N + 1) (Nat.le_refl _)`
covering the two state types. This includes disagreement at time zero for the empty record.

### Sharpness for every pair of sizes

```lean
theorem sharp_for_sizes (M N : Nat) :
    ∃ (f : Fin (M + 1) → Fin (M + 1)) (g : Fin (N + 1) → Fin (N + 1))
      (a : Fin (M + 1)) (b : Fin (N + 1)) (r : Fin (M + 1) → Bool) (s : Fin (N + 1) → Bool),
      (∀ t, t < M + N → r (Law.orbit f a t) = s (Law.orbit g b t)) ∧
      r (Law.orbit f a (M + N)) ≠ s (Law.orbit g b (M + N))
```

Realize both histories from `Identification.bounded_agree_exact` using `Law.realized_within`,
which preserves each reading at each time.

### Listing the frozen orbit

```lean
theorem frozen_orbit_listed {I S A E : Type} (b : Blanketed I S A E)
    {o : S} {x : Parts I S A E} (held : HeldAt b o x) (is : List I) (as : List A)
    (listed : ∀ k, k ≤ is.length * as.length →
      (b.course x (1 + k)).internal ∈ is ∧ (b.course x (1 + k)).active ∈ as) :
    ∀ t, Law.orbit (frozen b o) (agentParts (b.course x 1)) t ∈ pairsOf is as
```

`listed_orbit_returns` supplies a return within the product bound. `orbit_below` moves each
iterate back into the listed window, where `held_runs_frozen` identifies its pair of parts.

### L4 · Agreement from regulator step one

```lean
theorem held_readings_agree {I S A E J T B F : Type} {O : Type w}
    (b : Blanketed I S A E) (c : Blanketed J T B F)
    {o : S} {v : T} {x : Parts I S A E} {y : Parts J T B F}
    (hx : HeldAt b o x) (hy : HeldAt c v y)
    (is : List I) (as : List A) (js : List J) (bs : List B)
    (lx : ∀ k, k ≤ is.length * as.length →
      (b.course x (1 + k)).internal ∈ is ∧ (b.course x (1 + k)).active ∈ as)
    (ly : ∀ k, k ≤ js.length * bs.length →
      (c.course y (1 + k)).internal ∈ js ∧ (c.course y (1 + k)).active ∈ bs)
    (r : I × A → O) (s : J × B → O)
    (agree : ∀ k, k + 1 < is.length * as.length + js.length * bs.length →
      r (agentParts (b.course x (1 + k))) = s (agentParts (c.course y (1 + k)))) :
    ∀ k, r (agentParts (b.course x (1 + k))) = s (agentParts (c.course y (1 + k)))
```

Apply L1 to the two listed frozen orbits, use `length_pairsOf` for their sizes, and transport
the readings in both directions with `held_runs_frozen`.

[lean]: /Users/ren/theories/tmp/mp12-2026-12-01/overlay/Becoming/ListedReadings.lean
[report]: /Users/ren/theories/tmp/mp12-2026-12-01/REPORT.md
