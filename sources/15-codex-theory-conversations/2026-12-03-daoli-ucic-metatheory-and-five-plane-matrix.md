# `PRC5` Authorization: Lean 4 `Daoli-μCIC` Soundness & Non-Interference Metatheory, 5-Plane Complete Invariant Matrix, and Differential/Property Fuzzing

3 December 2026, ~16:43–17:08 WIB, Antigravity Desktop chat in `/Users/ren/theories` (conversation `168e8c7d-df60-4905-b721-8cb1aef6b67d`). Ren's Chinese messages are verbatim; AI reading is separated below.

## Verbatim messages from Ren

### Message 1 (~16:43 WIB) — Seeking the complete universe of kernel invariants instead of ad-hoc attack accumulation (Aristotle's problem)

> 4.3 扩展至 15 项 daoli-kernel.wasm 专项核安全攻击套件（K-ATK-1..15）
> K-ATK-1：宇宙自指环 / max u 1 == 1 幅值伪等式 / u = succ u 环约束 → 必拒；
> K-ATK-2：经透明别名隐藏的负出现归纳型 & v1 未支持相互/嵌套归纳 → 必拒；
> K-ATK-3：Or : Prop 大消去 & mk (b : Bool) : I (f b) 包装索引大消去 & 可特化至 Sort 0 的多态归纳大消去 → 必拒；
> K-ATK-4：partial 常量进入逻辑环境 / partial def boom : Unit → {n : Nat // False} 偷渡 False → 必拒；
> K-ATK-5：闭包捕获 / 死 let / 被擦除 Prop 实参 / 回调域擦除 [S2@V] 污点 → 必拒 E-FW2-TAINT-DROP；
> K-ATK-6：不具子集关系的可比字典序污点集（{A} vs {B}）与无 [S3] 偷渡 [S3] → 必拒；
> K-ATK-7：[U]（读）经声明签名/绑定器类型/不透明定义传递导入 [S1]/[S2] → 必拒 E-READ-IMPORT；
> K-ATK-8：[S3] 无体 愿 尝试分配逻辑 ConstId 或挂载 lean_anchors → 必拒；
> K-ATK-9：越界 Fin n（k ≥ n）与 Acc.rec 递归回调真实调用检验；
> K-ATK-10：零项规约的大宇宙分支爆炸、5,000 层偏斜树非尾递归遍历、以及深嵌套 .dcert 解码 → 必在共享预算内优雅报 E-LIMIT 零崩溃；
> K-ATK-11：有效校验和但错配根命题目标（Wrong-Goal Cert）、重复 ConstId、前向引用、尾随垃圾字节 → 必拒；
> K-ATK-12：导出 .lean 中经包装器偷偷引入 funext / propext / Classical.choice（验证工装不得仅信 lean 退出码 0，必须断言 axioms == [] + 预期根类型）；
> K-ATK-13：向 PRC1 喂入未分派 decls 键或未归约 2/4 / 1,024 位大数 Rat → 必拒静默丢声明并逐字节一致；
> K-ATK-14：构造并丢弃 fun h : False => False.elim h + 偏应用擦除边界 f x（不提前触发 worker）；
> K-ATK-15：编译器源码可观测变异测试（防止 stage2 == stage3 掩盖共享误编译或重放旧二进制）。
>
>
> 这个的全集能不能找出来？而不是一条一条的加。我知道亚里士多德尝试过做同样的事情。不知道你可以理解我在说什么不？

### Message 2 (~17:08 WIB) — Go-ahead on Lean 4 `Daoli-μCIC` Soundness & Non-Interference metatheory first, then 5-Plane Matrix and differential/property fuzzing

> 逻辑与类型规范内部（平面 1 + 平面 2）：原则上「能」封成真正闭环的全集。 方法不是把 K-ATK 写到 100 条，而是像 MetaCoq / Lean4Lean 那样：把极小的 Daoli-μCIC 规格直接写进 Lean 4，正面证明两条元定理——
> Soundness（微核接受的任意项都有集合论模型解释，故永不出 False）；
> NonInterference（污点传递对全部语法构造完备）。 一旦正面证完，平面 1 和平面 2 下的无限条潜在攻击（包括今天还没想到的 K-ATK-999）就在规范层一次性全体出局。
>
> 对对 这个先做完
>
> 然后：
> 用「5 平面完备不变量矩阵」取代扁平的 K-ATK-1..15 列表 每一条规则/槽位占一个固定格子（像元素周期表），上面立刻就能看出哪里有空位；每个格子只放 1–2 个最小回归探针，用来验证代码没有忘写这条检查，而不是把黑名单当安全本身。
> 用“差分 + 性质模糊测试”取代人脑编攻击 平面 1–2 直接拿本机 Lean 4 做差分预言机，自动生成数万个随机良型/畸形项、随机宇宙与诱导污点图去撞微核；平面 3–4 对擦除、Arena、大数算术跑随机 AST 语义等价测试。把“搜反例”交给机器，人只守住正面不变量。
> （终极一步）用小核换可证性 daoli-kernel 之所以故意压到 7 个构造子、永久不进入自举环，核心价值就是让它小到足以在 Lean 4 里被证明健全性——就像亚里士多德的三段论，正因为规则极小极封闭，全集才真正成立。
>
> 请开始吧，具体的活可以都给一群astra来做，你把握方向和理解

## AI reading (not Ren's words)

- Authorizes board row `PRC5` (`_process/board/rows/PRC5.md`, `order: 135`, isolated APFS CoW worktree `.claude/worktrees/prc5-daoli-ucic-metatheory`, branch `antigravity/prc5-daoli-ucic-metatheory-20261203`, strictly local per `AGENTS.md` Rule 7, strictly file-disjoint from `PRC1–PRC4`, `SH1`, `LR0–LR2`, `FB1–FB4`, `CFP1`, and `EA2`):
  1. **Priority 1 — Machine-Checked Lean 4 `Daoli-μCIC` Metatheory (`0` axioms `[]`, `Init`-only, `v4.30.0-rc2`):** Formalizes the minimal `Daoli-μCIC` kernel specification (`Level`, `TaintEffect`, 7-constructor de Bruijn `Term`, `EnvWF`, `Inductive` + `Rec`, `DefEq`, `HasType`) in `experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/` and positively proves:
     - **Universe algebra soundness & completeness** (`level_leq`, `level_eq`, `level_can_be_zero`, acyclic constraints);
     - **Taint lattice laws & Firewall 2 `NonInterference`** across all 7 `Term` constructors, signatures, erased `Prop`s, dead `let`s, closure capture, inductive indices, recursor motives, `eff_vars`, and `MetadataTable` isolation;
     - **Semantic `Soundness` & unconditional `0`-axiom `Consistency`** (empty context never derives `False`, verified both parametrically over a `UCICModel` and concretely via a 0-axiom stratified PER/setoid model inside Lean 4, plus verified soundness of an executable spec checker and sharp obstruction witnesses showing failure when any Plane-1 pillar is dropped);
     - Verified with `-O`-safe `Lean.collectAxioms == []` and negative tamper checks.
  2. **Priority 2 — 5-Plane Complete Invariant Matrix & `PRC4` Read-Only Audit Handoff:** Replaces flat ad-hoc attack lists (`K-ATK-1..15`) with a structured 5-Plane Periodic Table (`experiments/daoli-kernel-verification/FIVE-PLANE-INVARIANT-MATRIX.md` + `matrix.json`) closing all structural blind spots (including constructor universe predicativity, `IMax` order, de Bruijn capture, distinct-`Prop` proof irrelevance, inductive/`Rec`/`eff_var` taint, DAG sharing/Arena escape, and arithmetic bounds) and handing off concrete read-only audit findings on `PRC4`'s `daoli-kernel` without editing `PRC4`'s worktree.
  3. **Priority 3 — Differential & Property-Based Fuzzing Harness:** Automated Lean 4 (`v4.30.0-rc2`, `axioms == []`) differential oracle fuzzer for Planes 1–2 (random levels, taint lattices, well-typed & adversarial `Daoli-μCIC` terms/inductives tested against `daoli-kernel` read-only) and randomized semantic-equivalence / erasure / Arena / base-$2^{30}$ `BigNat` & `Rat` / `.dcert` budget property fuzzers for Planes 3–4.
  4. **Delegation & orchestration:** Orchestrated by Antigravity (Gemini 4 Neon) holding architecture, metatheory design, and verification integrity, delegating concrete Lean formalization, matrix/fuzzer implementation, and independent cross-audits to parallel `cx -m astra` workers.
