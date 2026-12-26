# Round 4 (build): "optimising on a window hollows out what the window cannot see", as mathematics

Scratch Lean: `lean/build-Blind.lean`
(751 lines, one file, imports `Dao.Core.Witnesses` only; 49 theorems; `#print axioms` on 48 of them,
each reported `does not depend on any axioms`, and the 49th, `sharedOr`, is used by `fisheryVarRoom`,
which is among the 48; log in `Blind.log` beside it; run through `leanrun.sh lean`, last run exit 0). No `simp`, `omega`, `decide`, `funext`, `propext`. Nothing in `theories` was touched.

Status words: **checked** = checked in scratch, zero axioms. **library** = already in `formal/Dao`.
**argued** = not checked in Lean. Literature is from memory and marked so.

---

## 0. The result in one paragraph

The sentence is two theorems that share one premise, not one.

- **The drain** (the library has it: `leastOfRoom`, `optimumEndsBeyond`). If score can always be bought
  with something the score does not count, optima of the score have that thing at its least. It needs
  no blindness, and the fixed-total fishery is its honest instance: there the margin is readable and
  the optimiser breaches anyway, because its order does not care.
- **The price of blindness** (new here, checked). If the loop is closed on the window (the window never
  learns: `ReachLift`) and the score is paid one-for-one from a hidden margin, then for two states with
  the same reading whose margins differ by `δ`, *anything that is safe in the thin one leaves `δ` unused
  in the fat one*; in positive form, *if the fat world ever uses any of the offset, the thin world
  reaches a breach*, and that breach is silent: its reading is the reading of a state that persists.

The second is what "where it cannot see" adds to the first: with a readable margin the drain can be
repaired by a better objective on the same window at no cost (`fixedTotalRulePaysNothing`); with an
unreadable one, no objective, stopping rule or policy on that window can repair it without giving up
exactly the width of what the window cannot tell apart (`everyWindowRuleStopsAtOne` against
`fatWorldSafeUpToTwo`).

Held to the dossier's sieve: the new theorem is **not an unfolding, and it is small**. It is the easy
half of the centre's own criterion (`ReachLift` ⇒ readable kernels are closed on fibres) applied to a
readable guard that the coupling manufactures, plus bookkeeping of a conserved quantity
(`blindSafetyViaReadableGuard` shows this decomposition literally). It is an application of the
standard theory to the project's opening sentence, with every premise necessary. It is not new
mathematics. Three things in the brief turned out different from expected and are argued below:
`ReachLift` is a **premise** of the theorem, not something that refutes it (§5); the literal form (b)
"driven into the blindness gap" is false (§1b); the literal form (c) is a tautology until it is made
quantitative (§1c).

---

## 1. Candidate statements

Vocabulary. A unit is `P : Process S A`, `q : S → O`, `G : S → Prop`. `V := ViabilityKernel P G`
(library). From rounds 2–3, repeated verbatim in the scratch file:

```lean
def KnowsAlways (P) (q) (G) (s : S) : Prop := ∀ t, q s = q t → ViabilityKernel P G t
def ReachLift (P) (q) : Prop := ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'
def FiberLift (P) (q) : Prop := ∀ s t, q s = q t → ∀ a t', P.step t a t' → ∃ s', P.step s a s' ∧ q s' = q t'
```

New words (all in the scratch file):

```lean
-- KnowsAlways relative to a feasible set E (the fishery lesson built in)
def KnowsOn (E : S → Prop) (P) (q) (G) (s : S) : Prop := ∀ t, E t → q s = q t → ViabilityKernel P G t
-- the reading is consistent with persistence (fibre-saturation of the kernel; the dual ¬K¬ of KnowsAlways)
def LooksAlive (P) (q) (G) (s : S) : Prop := ∃ t, q s = q t ∧ ViabilityKernel P G t
-- coupling: inside the guard, what the window-measurable score u∘q gains, the hidden margin m loses
def PaidFromMargin (P) (q) (u : O → Nat) (m : S → Nat) (need : Nat) : Prop :=
  ∀ x a y, P.step x a y → need ≤ m x → u (q y) + m y = u (q x) + m x
-- a plant driven by a policy that reads only the window
def restrict (P) (q) (π : O → A → Prop) : Process S A := ⟨fun s a t => π (q s) a ∧ P.step s a t⟩
```

"The region the window cannot see" has to be split in two before anything can be stated (§5):
(α) *coordinates the window does not carry* (`rest` in `leastOfRoom`, `m` here);
(β) *fibres on which the kernel splits*, i.e. `LooksAlive ∧ ¬ KnowsAlways`, whose two halves are the
blindness gap `V ∧ ¬ KnowsAlways` and its mirror `LooksAlive ∧ ¬ V` ("doomed, and looks alive").

### (a) Static

What the library gives (**library**, `Observation.lean:454`, `:544`):

```lean
theorem leastOfRoom (rising : Rising ds better) (room : Room ds rest eligible)
    (optimum : Frontier eligible better o) : Least rest eligible o
```

Exactly: for outcomes `o : C → Nat`, any order that ranks "more on `ds`" strictly higher, and a feasible
set in which whoever is above the feasible minimum at some `c ∈ rest` can be exceeded on `ds`, every
optimum is at the feasible minimum at every `c ∈ rest`. `optimaLackOfBound`/`optimumEndsBeyond` add: if
some feasible outcome is below `need` at `c`, no optimum is acceptable.

What it does not give, each point checked or read off the source:

1. **`leastOfRoom` is the contrapositive of its own premise.** `leastIff` (library, `:440`) proves
   `(∀ rising better, optima are least) ↔ ¬¬Room`-pointwise. So by the dossier's sieve it is
   "conclusion in the premises"; the work is in `Shared.room` (a feasible set closed under moving a
   unit from `rest` into `ds` has room). That is fine — it is the right exact criterion for the drain —
   but it should be told as "`Room` *is* the drain", not as a derivation.
2. **No window.** `Rising ds better` does not say `better` factors through the restriction to `ds`;
   `better` may read `rest` as a tie-break. Nothing in the statement is an observation map, a fibre,
   or a kernel.
3. **No blindness, and in fact the opposite at the optimum** (**checked**):

   ```lean
   theorem optimumFibreThin (rising : Rising ds better) (room : Room ds rest eligible)
       (optimum : Frontier eligible better o) (el : eligible o')
       (ag : ∀ c, c ∈ ds → o c = o' c) : ∀ c, c ∈ rest → o' c = o c
   ```

   With `Room`, the fibre of an optimum inside the feasible set is a single point as far as `rest` is
   concerned. A reader of the window who knows the feasible set knows the hidden stock exactly at the
   optimum. **The static optimum lies beyond the band where the window is blind, not in it.** So the
   round-two slogan "optimising on a window drives the state into the region the window cannot see" is
   true in sense (α) (the unwatched coordinates are minimised) and false in sense (β) at the optimum:
   the blind band is something the climb passes *through* on the way.
4. **No dynamics.** Checked bridge to `Process`: with
   `climb ds eligible := ⟨fun o _ o' => eligible o' ∧ Exceeds ds o' o⟩`,

   ```lean
   theorem climbStuckIffOptimum :
       (eligible o ∧ ∀ o', ¬ (climb ds eligible).step o () o') ↔ ∃ better, Rising ds better ∧ Frontier eligible better o
   theorem climbEndsBelow (room : Room ds rest eligible) (mem : c ∈ rest) (eligibleLow : eligible low)
       (below : low c < need) (reach : Reach (climb ds eligible) o oEnd) (el : eligible oEnd)
       (stuck : ∀ o', ¬ (climb ds eligible).step oEnd () o') :
       ¬ ViabilityKernel (climb ds eligible) (fun z => need ≤ z c) o
   ```

   The first is an unfolding (through the library's `risingOptimumIff`); the second is
   `optimaLackOfBound` read at a terminal state. They only say that (a) is the terminal reading of a
   greedy climb; termination is assumed, not proved.

The one static fact that does involve the window (**checked**; an unfolding, two lines, no coupling):

```lean
theorem frontierFibreClosed (measurable : ∀ a a' b, Agree a a' → better b a' → better b a)
    (opt : Frontier eligible better a) (el : eligible a') (ag : Agree a a') : Frontier eligible better a'
```

Optima of a window-measurable order are a union of fibres of the feasible set. Hence an objective on
the window whose optima are all acceptable has its optima inside the *knowably* acceptable part. This
is the static shadow of (c) and is `readsOffIffFibers` said about an argmax.

### (b) Dynamic

**The literal form is false.** "A process … is driven into the blindness gap `ViabilityKernel \ KnowsAlways`,
or out of the kernel through it": the kernel is invariant (`kernelCert … .closed`, library), so a run
that ends outside `V` was never in `V`, hence never in the gap `V ∧ ¬K`; and a run that starts in `V`
never leaves. What can happen is one of two different things: a run goes from `K` into `V ∧ ¬K` — that
is the *forgetting* gap of §9.2, and has nothing to do with optimising — or a run is outside `V` all
along while its reading stays the reading of a state in `V`. The second is the true content. Corrected
statements (**checked**):

```lean
-- the drain, dynamic, no blindness: a reachable score above budget − need forces a breach
theorem overdrawBreaches (hPay : PaidFromMargin P q u m need)
    (hr : Reach P s s') (over : u (q s) + m s < u (q s') + need) : ∃ x, Reach P s x ∧ m x < need

-- under ReachLift the window never refutes persistence — for EVERY guard, readable or not
theorem looksAliveInvariant (hL : ReachLift P q) (G : S → Prop) : Invariant P (LooksAlive P q G)

-- the two together, at one state
theorem silentBreach (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    (hq : q s = q t) (hδ : m s + δ = m t)
    (hFat : ViabilityKernel P (fun x => need ≤ m x) t)
    (hr : Reach P t t') (uses : m t' < need + δ) :
    ∃ x, Reach P s x ∧ m x < need ∧ LooksAlive P q (fun z => need ≤ m z) x
```

"Each step weakly improves the score" is not a premise of any of these. What optimising contributes is
the hypothesis `uses`/`over`: the process gets, in some world of the fibre, a score above what the
thinnest world can bear. A monotone climb is one way to satisfy it.

### (c) Dichotomy

**The literal form is a tautology or a different, known theorem.** "For any policy that is a function of
the window: either it never does better than the best policy confined to the knowably-safe region, or
some run of it leaves the kernel." If "knowably safe" means "safe from every state with the initial
reading", the statement is `X ∨ ¬X` with `X := the policy is safe from the whole fibre` (then the policy
*is* a knowably-safe policy and is trivially no better than the best one). That is not provable with
zero axioms in general and has no content classically. If "the knowably-safe region" is to be a region
of states defined independently of policies, one needs the largest observation-controllable invariant;
for memoryless window policies that object does not exist in general (unions of invariants that choose
different actions at the same reading are not invariants), and with memory it is the winning region of
a safety game with imperfect information, computed on information sets — a standard construction
(§4) that the library does not have. **[argued]**

What makes it a theorem is to say *how much* is forgone, and for that the two indistinguishable states
have to be compared through something conserved. **Checked**:

```lean
-- positive core: if the fat world ever uses any of the offset, the thin world reaches a breach
theorem offsetUsedBreaches (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t t' : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hr : Reach P t t') (uses : m t' < need + δ) : ∃ x, Reach P s x ∧ m x < need

-- kernel form: safe in the thin world for `need` ⇒ safe in the fat world for `need + δ`
theorem blindSafetyLeavesOffset (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hThin : ViabilityKernel P (fun x => need ≤ m x) s) :
    ViabilityKernel P (fun x => need + δ ≤ m x) t

-- read at the reader, relative to a feasible set
theorem knownSafetyLeavesOffset (E : S → Prop) (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    (hE : E s) (hq : q t = q s) (hδ : m s + δ = m t)
    (hK : KnowsOn E P q (fun x => need ≤ m x) t) : ViabilityKernel P (fun x => need + δ ≤ m x) t

-- in score: the score in the fat world stays δ below that world's own cap
theorem scoreStaysShort (hPay : PaidFromMargin P q u m need)
    (hOver : ViabilityKernel P (fun x => need + δ ≤ m x) t) (hr : Reach P t t') :
    u (q t') + (need + δ) ≤ u (q t) + m t

-- quantified over policies that read the window, on a plant whose window dynamics is closed
theorem windowPolicyLeavesOffset (hL : FiberLift P q) (hPay : PaidFromMargin P q u m need)
    (π : O → A → Prop) (hq : q s = q t) (hδ : m s + δ = m t)
    (hThin : ViabilityKernel (restrict P q π) (fun x => need ≤ m x) s) :
    ViabilityKernel (restrict P q π) (fun x => need + δ ≤ m x) t
```

### Which is the theorem

`offsetUsedBreaches` (equivalently its kernel form `blindSafetyLeavesOffset`; the second is derived from
the first with `Nat.lt_or_ge`, no classical step). Everything else in (b) and (c) is a corollary:

- `silentBreach` = `offsetUsedBreaches` + `looksAliveInvariant`;
- `windowPolicyLeavesOffset` = the kernel form + `fiberLiftRestrict` (a window policy on a
  `FiberLift` plant is `FiberLift`) + `reachLiftOfFiberLift` (round 3);
- `knownSafetyLeavesOffset`, `scoreStaysShort` are readings.

(a) is **not** a corollary and not a reformulation: it is the companion theorem (the drain), it holds
without blindness, and it shares only the coupling. The sentence of `AGENTS.md` is the conjunction:

| phrase | formal premise | where |
|---|---|---|
| 摘要切断贯通 / the summary cuts the through-connection | `ReachLift P q` (from `FiberLift` of the plant): what the window shows next depends only on what it shows | premise of the new theorem |
| 只在自身偏好的闭环里自锁 / closes its loop on its own preferences | the policy is `π : O → A → Prop`; the score is `u ∘ q` | `restrict`, `windowPolicyLeavesOffset` |
| 掏空支撑自己的底座 / hollows out the base | `PaidFromMargin`; guard `need ≤ m`; `overdrawBreaches`; statically `Room` and `leastOfRoom` | the drain |
| 在看不见处 / where it cannot see | `q s = q t`, `m s + δ = m t`, both feasible; the breach is `LooksAlive` | `silentBreach`; the offset |

---

## 2. Premises that cannot be dropped

For `blindSafetyLeavesOffset` (conclusion: thin-safe ⇒ offset unused in the fat world). Each
countermodel is on the library's carrier `FisheryPlace → Nat`, window `store`, margin `source`, guard
`2 ≤ source`, and satisfies the other premises.

| premise | what happens without it | countermodel | status |
|---|---|---|---|
| **The optimiser reads only the window** (`ReachLift` of the closed loop) | a rule that reads the source — "harvest while `3 ≤ source`" — is safe on the lake of 3 and takes the lake of 4 down to exactly `source = 2`: no offset left | `hiddenReaderPaysNothing : V harvestHidden (2 ≤ source) thin0 ∧ ¬ V harvestHidden (3 ≤ source) fat0 ∧ PaidFromMargin harvestHidden … ∧ ¬ ReachLift harvestHidden storeOf` — the last conjunct is obtained *from the theorem* | checked |
| **The coupling** (`PaidFromMargin`), half 1: the hidden write is what the score pays, the same in every world | a hidden loss the score does not account for: the source evaporates while it is `≥ 3`, the window never moves. `ReachLift` holds, the dry world `(2,0)` is safe, the wet world `(3,0)` drops to 2 | `evaporationBreaksTransfer : ReachLift evaporate storeOf ∧ V evaporate (2 ≤ source) dry2 ∧ ¬ V evaporate (3 ≤ source) wet3 ∧ ¬ PaidFromMargin evaporate …` | checked |
| The coupling, half 2: score gain *costs* margin | if score is free (`m` constant along steps, `u` rising), the conclusion "margin stays `≥ need + δ`" is still true and is no price at all; `scoreStaysShort` fails and so does the drain | a plant with `store' = store + 1`, `source' = source` | argued |
| **The margin is unreadable on the feasible set** (`δ > 0` with both states feasible) | with `δ = 0` the conclusion is the hypothesis. On the library's `fisherySplit` (total fixed at 3) the window determines the margin, so `δ = 0` is forced, the window reads the guard exactly, and a window rule is safe and books the whole safe score | `fixedTotalMarginReadable : fisherySplit o → sourceOf o = 3 - storeOf o`; `fixedTotalNoOffset : fisherySplit a → fisherySplit b → storeOf a = storeOf b → sourceOf a + δ = sourceOf b → δ = 0` (by the general `readableMarginNoOffset`); `fixedTotalWindowExact : fisherySplit o → (2 ≤ o .source ↔ o .store ≤ 1)`; `fixedTotalRulePaysNothing` | checked |
| **The guard depends on the hidden margin** | for a guard that is a function of the reading, `ReachLift` makes the kernel closed on fibres: same reading, same fate; there is no gap and nothing to pay | `readableGuardNoGap : ReachLift P q → q s = q t → V P (g ∘ q) s → V P (g ∘ q) t` (this is round 3's `kernelClosedOfReachLift` at a pair) | checked (theorem, not a model) |

Only sufficient, not necessary:

- **Exactness of the coupling.** One-for-one is a normalisation; any window-measurable potential `w`
  with `w ∘ q + m` conserved gives the same theorem with `w` for `u` (the statement never uses that `u`
  is "the score"; it is the instance that makes it one). An inequality `u(q y) + m y ≤ u(q x) + m x`
  suffices for `overdrawBreaches` (the drain) but not for the transfer: one needs the fat world to
  lose no more than the thin one. **[argued]**
- **`ReachLift` in full.** The proof uses it once, at the pair, in one direction ("every reading the
  fat world reaches, the thin world reaches"). Global `ReachLift` is what a window policy on a
  `FiberLift` plant gives for free.
- **The guard condition inside `PaidFromMargin`** (`need ≤ m x →`) is a weakening on purpose: after a
  breach the books need not balance (the instance truncates at an empty source). `budgetOrDip` handles
  it by finding the first dip.

For the drain the exact criterion already exists: `leastIff` (library) says `Room` is necessary up to
`¬¬`, and `optimaLackIffBounded` says which acceptability predicates are doomed on every roomy feasible
set. Neither mentions a window.

---

## 3. What was proved, the instance, and the sieve

### The proof in words

`budgetOrDip`: along any trace, either `u ∘ q + m` is the same at both ends, or the trace passes a
state below `need` at which it is still the same (induction on the trace, `Nat.lt_or_ge` at the head).
`offsetCarried`: if the budgets are intact at `y` (reached from `t`) and at `s'` (reached from `s`) and
`q s' = q y`, then `m y = m s' + δ` (one cancellation, the library's `addLeftCancel`).
`offsetUsedBreaches`: take the first state from `t` below `need + δ` with budget intact; `ReachLift`
gives a state from `s` with the same reading; either the thin trace dipped on the way, or its budget is
intact and `offsetCarried` puts it below `need`.

Library facts reused, not re-proved: `Trace`, `Reach.{refl, ofStep, trans}`, `Invariant.reach`,
`kernelCert`, `ViabilityCert.kernel`, `leastOfRoom`, `optimaLackOfBound`, `risingOptimumIff`,
`Shared.room`, `fisherySplitShared`, `fisherySourceApart`, `fisheryLow`, `storeProxyOrder`,
`turnUnread`, and the arithmetic `addLeftCancel`, `leOfAddLeAddLeft/Right`, `subAddCancel`,
`addSubCancel`. Round 3's `fiberLiftTrace` and `reachLiftOfFiberLift` are copied (they are not in the
library).

### The instance: the fishery with a variable total (all **checked**)

```lean
abbrev Lake := FisheryPlace → Nat            -- the library's carrier
def plant : Process Lake Unit := ⟨fun o _ o' => o' .store = o .store + 1 ∧ o' .source = o .source - 1⟩
def harvest (go : Nat → Prop) : Process Lake Unit := restrict plant storeOf (fun z _ => go z)
def thin0 : Lake | .source => 3 | .store => 0     -- the lake held 3
def fat0  : Lake | .source => 4 | .store => 0     -- or it held 4; same reading

theorem plantFiberLift : FiberLift plant storeOf
theorem plantPaid : PaidFromMargin plant storeOf (fun z => z) sourceOf 2

-- (c) for EVERY stopping rule that reads only `store`
theorem everyWindowRuleLeavesOne (go : Nat → Prop)
    (hThin : ViabilityKernel (harvest go) (fun o => 2 ≤ o .source) thin0) :
    ViabilityKernel (harvest go) (fun o => 3 ≤ o .source) fat0
theorem everyWindowRuleStopsAtOne (go : Nat → Prop)
    (hThin : ViabilityKernel (harvest go) (fun o => 2 ≤ o .source) thin0) :
    ∀ o, Reach (harvest go) fat0 o → o .store ≤ 1

-- the forgone unit was there: on the lake of 4, "stop at 2" persists and books 2
theorem fatWorldSafeUpToTwo : ViabilityKernel (harvest (· < 2)) (fun o => 2 ≤ o .source) fat0
theorem fatReachesTwo : Reach (harvest (· < 2)) fat0 fat2          -- fat2 = (source 2, store 2)

-- (b): the rule tuned to the lake of 4, run on the lake of 3
theorem thinWorldBreachesSilently :
    ∃ x, Reach (harvest (· < 2)) thin0 x ∧ x .source < 2 ∧
      LooksAlive (harvest (· < 2)) storeOf (fun o => 2 ≤ o .source) x

-- the split pair is inside the feasible set (the library's fishery has it outside)
def fisheryVar (o : Lake) : Prop := fisherySplit o ∨ o .source + o .store = 4
theorem varTotalSplitInside :
    fisheryVar fat2 ∧ fisheryVar fisheryLow ∧ fat2 .store = fisheryLow .store ∧
      2 ≤ fat2 .source ∧ ¬ 2 ≤ fisheryLow .source
theorem knownSafeRuleLeavesOne (go : Nat → Prop)
    (hK : KnowsOn fisheryVar (harvest go) storeOf (fun o => 2 ≤ o .source) fat0) :
    ViabilityKernel (harvest go) (fun o => 3 ≤ o .source) fat0

-- (a) on the same feasible set, by the library's theorems
theorem fisheryVarRoom : Room [FisheryPlace.store] [FisheryPlace.source] fisheryVar
theorem varTotalRisingOptimaBreach :
    ∀ better, Rising [FisheryPlace.store] better → ∀ o, Frontier fisheryVar better o → ¬ 2 ≤ o .source
theorem drained4Optimum : Frontier fisheryVar storeProxyOrder drained4      -- (source 0, store 4)
```

Every premise holds and the conclusion is applied: `ReachLift` (from `plantFiberLift`), the coupling
(`plantPaid`), the unreadable margin inside the feasible set (`varTotalSplitInside`; `thin0`, `fat0`
are feasible and share a reading), the guard on the margin. The price is exactly the offset: a rule
safe on the lake of 3 books at most 1 on the lake of 4 (`everyWindowRuleStopsAtOne`), "stop at 1" does
book 1 safely (`fixedTotalRulePaysNothing`), and 2 was safely available on the lake of 4
(`fatWorldSafeUpToTwo`, `fatReachesTwo`). On the same carrier with the total fixed, the price is zero
(§2). The plant keeps booking at an empty source (`source - 1` truncates): that is what makes the
window's dynamics closed, and it is why `PaidFromMargin` is conditional on the guard.

### The sieve, applied to my own statements

- **Conclusion in the premises?** `blindSafetyLeavesOffset`: no. The premises are a one-step
  conservation law, a lifting property of the window, and an equation between two margins; the
  conclusion relates the kernels of two different guards at two different states. But it is short,
  and it decomposes (**checked**, for the unconditional coupling):

  ```lean
  theorem blindSafetyViaReadableGuard (hL : ReachLift P q) (hPay : PaidFromMargin P q u m 0)
      (hq : q s = q t) (hδ : m s + δ = m t)
      (hThin : ViabilityKernel P (fun x => need ≤ m x) s) : ViabilityKernel P (fun x => need + δ ≤ m x) t
  ```

  proved by: the conserved budget rewrites the hidden guard `need ≤ m`, on the cone of `s`, as the
  *readable* guard `u z + need ≤ u (q s) + m s`; `readableGuardNoGap` (the easy half of U2) carries it
  to `t`; on the cone of `t` the same readable guard reads `need + δ ≤ m`. So the theorem is **the
  centre's criterion applied once**, with the coupling supplying the readable guard. The hidden guard
  is, in each world, a readable guard — a different one in each world — and the reader does not know
  which. That is the whole mechanism.
- `leastOfRoom` (library): conclusion in the premises, by the library's own `leastIff`. Keep it, tell
  it as the exact criterion.
- `frontierFibreClosed`, `climbStuckIffOptimum`, `readableMarginNoOffset`, `shadowTransfer`: unfoldings.
  They are in the file as lemmas and should never carry a name wider than that.
- **Stapled conjunction?** `silentBreach` has three conjuncts about one state `x`: reached from `s`,
  below `need`, looks alive. The second and third come from the same `ReachLift`, used in opposite
  directions (thin shadows fat for the breach; fat shadows thin for the silence). Not stapled, but it
  is two lemmas side by side; the atom is `offsetUsedBreaches`.
- **Toy as law?** The general theorem is over arbitrary `S`, `A`, `O`; the fishery is its instance and
  the home of the countermodels. What is only at the level of the instance: that the forgone offset
  *was* usable (`fatWorldSafeUpToTwo`). In general that needs a convertibility premise on the plant
  (a `Room`-like "while `need < m`, a step that raises the score exists"), not stated.
- **Name wider than statement?** "Price of blindness" would be: the general statement says the offset
  is *unused*; it is a *price in score* only together with `scoreStaysShort` and convertibility. The
  scratch name is therefore `blindSafetyLeavesOffset`. "Optimising" is not in any hypothesis; it enters
  as "the process uses the offset in some world".

### What blocks anything stronger

1. **"Driven into the blindness gap"**: false as stated (§1b), by invariance of the kernel.
2. **An exact criterion at the level of the arithmetic theorem.** There is none to be had: the iff
   lives one level down, and it is the known one. Checked:

   ```lean
   theorem reachLiftIffLooksAliveInvariant (P) (q) :
       ReachLift P q ↔ ∀ G : S → Prop, Invariant P (LooksAlive P q G)
   ```

   This is the no-learning axiom in its dual form (`¬K¬` is kept by steps), the mirror reading of U2.
   It is standard (§4). The offset theorem is an instance of the forward direction.
3. **"Zero price iff the margin is readable on the reachable set"** as a general iff. The forward
   direction is the theorem (`δ = 0` is forced). The converse needs, for each world, a best safe window
   policy to exist — a supremum over reachable scores — which in zero-axiom Core needs a decidable,
   bounded search that the general statement does not supply. Done by hand in the instance. **[open]**
4. **Windows that learn.** When `ReachLift` fails the reader can narrow the fibre as the run proceeds,
   and the price should be the width of what is *still* indistinguishable given the readings so far.
   The dossier's `KnowsAlways` is a one-shot, memoryless reader; there is no object in the library for
   "what the readings so far leave possible" (the information-set construction). Without it the
   general statement cannot be written over existing objects. **[open]**
5. **Inexact or stochastic coupling** (bounds on the exchange rate, noise): one-sided results only
   (the drain survives, the transfer needs order-preservation of the hidden dynamics); the stochastic
   form is Rank 1 material. **[argued]**
6. **Termination of the climb** is assumed where used (`climbEndsBelow`), not derived.

---

## 4. Relation to what is known (from memory; verify before any outward use)

| known result | what it states (recollection) | relation | confidence |
|---|---|---|---|
| **Goodhart's law**; Manheim & Garrabrant, "Categorizing Variants of Goodhart's Law" (2018) | informal law; four mechanisms (regressional, extremal, causal, adversarial) | the drain is closest to "extremal/causal" in a deterministic resource model; the offset theorem is none of the four — it is about a *careful* optimiser | high on the taxonomy |
| **Zhuang & Hadfield-Menell, "Consequences of Misaligned AI" (NeurIPS 2020)** | world state = `L` attributes; true utility depends on all; proxy on `J < L`; a resource constraint ties them. Main result as I recall it: optimising the incomplete proxy drives the unmentioned attributes to their minimum, and utility ends arbitrarily low ("overoptimisation": utility first rises, then falls). Later sections: impact-limiting and interactive updating of the proxy as remedies | **`leastOfRoom` is the order-theoretic, discrete core of that result**: `Rising ds` = proxy increasing in the mentioned attributes; `Room`/`Shared` = the shared constraint; conclusion = unmentioned at their feasible minimum. ZHM has more (continuous dynamics, the utility conclusion, remedies). The library may have something ZHM does not: the exact criteria `leastIff`, `optimaLackIffBounded` — I do not remember iff statements there. ZHM has **no observation component**: the principal knows the utility and cannot or does not specify it. That is the fixed-total fishery. The offset theorem is not in ZHM | gist: fairly high (≈80%). Theorem numbering, exact hypotheses, whether iff forms appear: low — must be checked against the paper |
| Skalse et al., "Defining and Characterizing Reward Hacking" (2022); Karwowski et al., "Goodhart's Law in Reinforcement Learning" (2023/24) | (i) over all policies, an "unhackable" proxy is essentially equivalent to the true reward; (ii) geometric account of proxy optimisation in MDPs and a pessimistic early-stopping rule that provably avoids the downturn at some cost in reward | (ii) is the same shape as the dichotomy — stop early and lose, or continue and risk — in a different model (uncertainty over the reward vector, not over a hidden state). Mine is not a special case of it nor it of mine | moderate on (ii)'s statement; low on details |
| **Specification gaming** (Krakovna et al. 2020 catalogue; Amodei et al. 2016) | empirical catalogue and problem statement | no theorem to compare; the two-world instance is a minimal formal example of "the objective was satisfied, the intent was not, and the difference was not observable" | high |
| **Holmström & Milgrom, "Multitask Principal–Agent Analyses" (1991)** | when the agent's efforts on a measured and an unmeasured task are substitutes, raising the incentive on the measured task draws effort from the unmeasured one; the optimal incentive is weaker than in the one-task case and can be zero | the same two horns (pay in output, or lose the unmeasured task) and the same two premises (substitution = coupling; unmeasurable = unreadable). Different mathematics: theirs is an equilibrium of a contracting problem with risk and linear contracts; mine is a worst-case statement about one process. Analogy with a shared skeleton, neither a special case of the other | high on the gist |
| **Supervisory control under partial observation** (Ramadge–Wonham 1987; Lin–Wonham 1988; Cieslak et al. 1988) | a supervisor that sees only a projection can enforce a specification iff it is controllable and observable; observability is not closed under union; *normality* is, so the supremal controllable normal sub-specification exists and is the canonical "enforceable by what can be seen" | `blindSafetyLeavesOffset` is the state-based statement that a window supervisor enforces a guard only on whole fibres, made quantitative in a one-parameter model: the gap between the supremal controllable and the supremal controllable-and-normal behaviour is exactly `δ`. A special case with a number | high on the structure; moderate on attributions |
| **Safety games with imperfect information; belief-space safety; shielding for POMDPs** (Reif 1984; Chatterjee–Doyen–Henzinger–Raskin 2006/07; Junges–Jansen–Seshia 2021; Carr et al. 2023) | observation-based strategies; winning regions computed on information sets (knowledge-based subset construction); a shield permits an action only if it is safe for every state in the belief support | the literal dichotomy (c), done properly, *is* this. Under `ReachLift` the belief support never shrinks, and the offset theorem is what the shield costs. Special case | moderate-high on the structure |
| **Robust (minimax) control; value of information** | under an unobserved parameter, a controller that must be safe for all values consistent with its observations acts for the worst one; the loss against the informed controller is the value of the information | `δ` is the worst-case value, in score, of knowing the hidden budget. Standard reasoning; this is its simplest exact instance | high |
| **"No learning" in interpreted systems** (Halpern–Vardi) | frame condition for the commutation of knowledge and time | `reachLiftIffLooksAliveInvariant` is its dual form; U2 is the other reading (§9.3 already says so) | as in the dossier |

No novelty is claimed for any statement here. What the scratch file adds is the composition: the drain
and the price of blindness stated over the same objects as the centre, the join between them made
exact, a zero-axiom proof, and countermodels for each premise on the library's own example.

---

## 5. The join with the centre

1. **Which region.** Not the complement of `JointKernel` (that includes states the reader *knows* are
   doomed). The region is the band of fibres on which the kernel splits, `LooksAlive ∧ ¬ KnowsAlways`.
   The theorem puts the fat state in the blindness gap proper and the thin state in its mirror
   (**checked**):

   ```lean
   theorem silentBreachIsBlindnessGap (… premises of silentBreach …) :
       (ViabilityKernel P (need ≤ m ·) t ∧ ¬ KnowsAlways P q (need ≤ m ·) t) ∧
       (¬ ViabilityKernel P (need ≤ m ·) s ∧ LooksAlive P q (need ≤ m ·) s)
   ```

   The mirror half has no name in §9.2 and needs one; the breaching run lives there, and by
   `looksAliveInvariant` it stays there.
2. **The forgetting gap plays no part.** In the fishery plant `RecallLift` also holds (**argued**: a
   state at `store = h + k` came from one at `store = h` with the same total), so `KnowsAlways` is the
   joint kernel and the only gap is blindness about an unreadable guard.
3. **`ReachLift` does not make the premises unsatisfiable — it is one of them.** The brief expected the
   opposite ("`ReachLift` (no blindness) … as it should"). The reason it does not: U2 says `ReachLift`
   closes the gap for every *readable* guard. The guard here is not readable. For unreadable guards
   `ReachLift` says something else, and it is exactly what the theorem needs: the window never refutes
   persistence (`reachLiftIffLooksAliveInvariant`, checked, an iff over **all** guards). One condition,
   two faces: *what can be said in the window can be known in it* (U2), and *nothing else will ever
   come to be known through it*. A loop closed on its summary has both. In the words of `AGENTS.md`,
   `ReachLift` **is** "the summary cuts the through-connection"; its failure for the pair — the hidden
   margin showing up in later readings — is the through-connection, and is what cures the price
   (`hiddenReaderPaysNothing`: a rule that is safe and leaves no offset exists only where `ReachLift`
   fails). This is also what `monitorPlantEarlySavesVsBlindCollapse` contrasts: channel 1 is a window
   that learns, channel 2 one that does not; its premise `hAgree` (the draining run's readings equal an
   honest run's) is `LooksAlive` along a run, assumed there and derived here from `ReachLift`, and its
   `hRawDead` is `overdrawBreaches`, assumed there and derived here from the coupling. **[argued; not
   instantiated]**
4. **What does make the premises unsatisfiable** (with `δ > 0`), as it should:
   - a margin readable on the feasible set: `readableMarginNoOffset` forces `δ = 0` (checked); this is
     the fixed-total fishery;
   - a readable guard: `readableGuardNoGap` (checked);
   - the kernel closed on the fibre (no blindness for *this* guard): `silentBreachIsBlindnessGap` shows
     the premises of `silentBreach` produce a point of the gap, so they cannot hold where
     `StaticXiang q (ViabilityKernel P G)` does.
5. **How the theorem uses U2.** Literally (`blindSafetyViaReadableGuard`, checked): the forward half of
   U2 at the readable guard that the conserved budget defines. And in general, without arithmetic
   (checked):

   ```lean
   theorem shadowTransfer (hL : ReachLift P q) (G) (hq : q s = q t) (hs : ViabilityKernel P G s) :
       ViabilityKernel P (fun x => ∃ s', Reach P s s' ∧ q s' = q x ∧ G s') t
   theorem interiorKernelKnown (hL : ReachLift P q) (G)
       (hs : ViabilityKernel P (fun x => ∀ y, q x = q y → G y) s) : KnowsAlways P q G s
   theorem knownIsInteriorKernel (hR : RecallLift P q) (G) (hK : KnowsAlways P q G s) :
       ViabilityKernel P (fun x => ∀ y, q x = q y → G y) s
   ```

   So in a loop closed on its window (`ReachLift` and `RecallLift`), what the reader can count on is
   persistence inside the *readable interior* of the guard, and nothing more. The offset theorem
   computes that interior for a margin guard: `need + δ ≤ m` at the fat end of the fibre.
6. **The closed-capture lock is the same premise.** `Unread f h` is `FiberLift` for the window
   (share, rule) (**checked**):

   ```lean
   theorem unreadFiberLift (unread : Unread f h) (r : Bool) :
       FiberLift (detProcess (turn f h r)) (fun c : (A × B) × R => (c.1.1, c.2))
   ```

   `lockedStays`/`lockedNotBelow` are then the statement that the score is never lowered once the rule
   favours it — a way of satisfying "the process uses the offset". The lock section has the closed
   loop and the ratchet; it has no guard on `B` and no coupling. Adding `PaidFromMargin` between the
   share and a margin on `B` puts it under `silentBreach`. **[argued; the composite is not stated]**

### Suggested sentence for §10.2, if this lands

> 对一条不能经窗说出的线，"不学习"的那一面是：窗永远否证不了存续。于是，凡以窗为据的求优，若分数是从
> 一份看不见的余量里一对一支出的，则在两个读数相同、余量相差 δ 的状态之间：在薄的一边守得住的，在厚的
> 一边必留下 δ 不用；在厚的一边动用了这 δ 的，在薄的一边必破线，而且破线时读数与一个存续的状态相同。
> 余量可由窗读出时（库里的两湖渔场），δ 只能是零，此时耗竭仍会发生，但它是目标的错，不是窗的盲。
> 〔草稿已核：`offsetUsedBreaches`、`silentBreach`、`fixedTotalNoOffset`；耗竭一半已证：`leastOfRoom`；
> 这是标准理论的一次应用，不是新数学〕

### If it is to land (subtractions first, per §9.7)

- The library's `twoLakeFishery` stays as the witness for the drain; its `FiberSplit` conjunct, which
  §3.1 found to be off the feasible set, is replaced by `fixedTotalWindowExact` (the window reads the
  guard exactly there) — a correction, not an addition. The variable-total lake becomes the witness
  for blindness, with the split inside the feasible set.
- `LooksAlive` and the mirror half of the gap go beside `KnowsAlways` when the centre lands;
  `reachLiftIffLooksAliveInvariant` beside U2 as its second reading.
- `PaidFromMargin`, `budgetOrDip`, `offsetUsedBreaches`, `blindSafetyLeavesOffset`, `silentBreach` are
  one short section of `Observation.lean` §4 (after `optimumEndsBeyond`) or of `Persistence.lean`
  beside the kernel; `restrict`/`fiberLiftRestrict` wherever `FiberLift` lands.
- `optimumFibreThin` is worth one line under `leastOfRoom`: it is the reason the static result should
  not be told as "blindness".
