# 见道 (`SeeingTheWay`, Row `JD1`)

Strictly `0`-axiom on every authored declaration (`authored_axioms: []`, zero Mathlib, zero L2/L3;
depends only on `Init`, `Becoming.*`, `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`, and
inherited `Std` strictly in `GenerativeCore`; 6 Lean-compiler-generated `*.mk.injEq` lemmas use
`propext` and are enumerated explicitly in `seeing-the-way-verification.json`) Lean 4 formalization
in Chinese single-character glyphs (`字`) and mathematical notation:

- **`SeeingTheWay.Glyphs`:** Objective world-invariant `«道»` (`Gfp`), grammar closure join (`«道贯文法»`), cyclic dissipative entry (`«耗散入道»` with Rule 2 premise gate `前[...] ⊩ ...`), and label-independence hygiene (`«道不因名变»`).
- **`SeeingTheWay.MindAndContext`:** Non-scalar situational viability specialized on `«道场»` (`«道场随境不可单标量»`), 4-state 2-context world `«四态场»` genuinely separating present viability (`«齐活»`) from coinductive `«道»` (`«危活而非道»`), operational finite code-space capacity separation (`«容阶与见道双分离»`: `Fin 1` impossible, `Fin 2` sees, surjective `Fin (k + 3)` blind via `«截码»`/`«截码满射»`), exact ToM characterization (`«共见当且仅当全阶重测»`), derived common sight (`«齐识则共见»`), and symmetric two-agent observation-partition ToM separation (`«有限重测不足共见»` via structural floor-half `«半» s` vs. `«半» (s + 1)`).
- **`SeeingTheWay.SelectionAndShift`:** Reward-coupled selection `«择所生»` (`∀ x, «见域» M x ↔ Z.«奖» (Z.«偶» x)`), interface and reward blindness (`«择盲不生见道»`, `«奖偏亦不生见道»`), self-blinding loop joined to `«自蔽场»` with exact `activeSelfBlindingLoop.stepX` dynamics and `∀ k` post-rewrite blindness (`«自蔽重写永失见道»`), fixed-rule context-coupled mind `«随境心»` (`«对境则见失境则盲»`), anti-slogan wall (`«不改界面仅换口号无效»`), constructive `fiberDecode` selection shift (`«迁择开明定理»`), and external witness-port upgrade (`«见证端口升阶»`).
- **`SeeingTheWay.NonDualityAndWay`:** World-automorphism non-duality (`«易名道不变»`, `«易名转识道»`), selection-using `«共世同源»`, `«立场不变即无彼我»`, local significance extension characterization `«关切之源»` (strictly aligned with `Becoming/Boundaries.lean`), the **single-world coupled flagship theorem `«同见即道»` (*"We see the way, this is the way"*)** unifying `«道»`/ToM/actions, `Boundaries`/`StandpointInvariant`, base-process safety, handoff-process safety (`Reach Q c₀ c → «道» «场» (π c)`), and `OpenFuture` on ONE shared world carrier `«世»` and ONE causal relation `«场».«缘»`, plus **`«痛痒穿透»`** (static selection-to-`«道»` pass-through, equivalent to `(M ⊨道[F]) ∧ «择所生» Z M`) and **`«跨种同道收敛»`** (static cross-radius agreement across heterogeneous observation alphabets `«象» i`; dynamic selection shift lives in `«迁择开明定理»`).
- **`SeeingTheWay.FirewallsAndWitnesses`:** Inhabited 4-state single-world witness `«人机正见证»`, multi-radius static compatibility witness **`«异径同道见证»`** (`Fin 2` and `Fin 4` minds with distinct partitions agreeing on `«道» «四态场»`), 3-obstruction theorem **`«单拉智轴不生良知»`** against assuming capacity scaling alone yields `«识道»`/universal care (arbitrarily many surjective codes `Fin (k + 3)` can miss `«道»`; full `Fin 4` sight in a causally non-total pocket still permits rival care `«偏私关切»`, alongside Firewall 2 non-entailment; initially lossless observation `fullObs` can be permanently lost after a self-blinding rewrite), Firewall 1 (`«火墙一_有限不封永道»`), Firewall 2 (`«火墙二_裸力学不推无彼我»` + same-relation `«去无偏则失普遍关切»`), and unweakened master synthesis `«见道总纲»`.

## Glyph × Math Quick Reference

| Glyph / Notation | Lean Definition | Meaning |
|---|---|---|
| `«道场» «世» «境»` | `(«缘», «活»)` | Shared causal unfolding & situational viability |
| `«道» F` | `核[«保道» F]` | Greatest self-sustaining world invariant (`Gfp`) |
| `闭[R] P`, `承[R] P x`, `核[F]` | `Closed`, `Box`, `Gfp` | Relational modal closure, box, Knaster–Tarski `Gfp` |
| `同[L] x y`, `独[L]`, `通[q, L]` | `ContextEq`, `ParamIndep`, `ExactSummary` | Context equivalence, Firewall 2 invariance, pass-through |
| `前[H] ⊩ C` | `H → C` | Explicit Rule 2 premise gate |
| `M ⊨道[F]` | `«识道» F M` | Mind `M` recognizes `«道» F` and takes legal causal edges inside `«道» F` |
| `«重测» obs k P`, `«共见» obs P` | Recursive ToM / `Gfp` | $k$-order Theory of Mind vs. common sight (`«共见» ↔ ∀ k, «重测» k`) |
| `«择压»`, `«择所生»` | `(«偶», «奖»)` | Reward-coupled environmental selection pressure |
| `«同见即道»` | Flagship theorem | *"We see the way, this is the way"* (single-world 4-premise join + handoff safety) |
| `«痛痒穿透»`, `«跨种同道收敛»` | Static pass-through & cross-radius agreement | Heterogeneous observation alphabets (`Fin 2`, `Fin 4`, ...) agreeing on one `«道»` under coupled pass-through |
| `«单拉智轴不生良知»` | 3 formal obstructions vs. pure capacity scaling | Arbitrarily many surjective codes can miss `«道»`, full sight permits rival care (+ Firewall 2), lossless sight can self-blind |
| `«关切之源»` | Local-to-universal care | Exact conditions extending local `SubTrue` along `rel` to `Unrestricted` (respecting Firewall 2) |

## Verification

```bash
cd experiments/integrated-correction/general-framework/generative-basis/lean
lake +leanprover/lean4:v4.30.0-rc2 build SeeingTheWay
python3 -B -O seeing-the-way/test_seeing_the_way_tampers.py
python3 -B -O seeing-the-way/check_seeing_the_way.py
```
