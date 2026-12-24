# 治理状态机还缺哪几步：决定、缺口与日后的设计

写于 2026 年 12 月 24 日，基线 `b3ef446ee9`。

**已定（Ren，2026 年 12 月 24 日）：这台机器只到期、不续期，眼下不添新构造。** 时钟走到 `validUntil`，这份状态就永久停止放行。下文的甲、乙两案都不做：没有找到真正使用这份治理 WASM 的地方，等有实际动作依赖它时再说。

选用前要知道：

- 有效期若设了有限值，时钟走到就停，不能续；`workspace init` 不设实际期限。
- 这台机器不验签，也不计票。票数、签名、授权、同意和证明都照调用方说的收，宿主须先自行核对。
- 已证明的动作里，没有一个能提出或了结异议，也没有一个能解除义务。
- 修订义务会覆盖旧条款，不留底。
- 编译出的 WASM 表满时拒收撤回，调用方必须就此停止放行。Rust 与 Python 的表不定长，没有这一条。

## 日后有真实使用者时的设计

从 [`GovV5Contract.lean`](GovV5Contract.lean) 起步，并补回这台机器已有、V5 没有的两样：依赖登记，以及用过的收据不能再用。V5 的 `confirmAttempt` 只收一个布尔值 `receiptOk`，不认收据是哪一张。再加四条：

1. **默认到期。** 续期要有明示的同意，每次有上限，执行者不能自己批准。
2. **有未决异议时不能续期。** 今天的 V5 拦不住：`migrateCommit` 的条件不看 `contestations`，`v5NormsConserved` 只保住编号、资源、范围、授权名单和暂停标记，不管 `validUntil`。所以异议未决时，只要 `govAuth` 为真且其余条件满足，就能把有效期延长。这是读源码确认的，没有另写定理。
3. **异议有答复期限。** 逾期没有答复，失效的是授权，不是异议。
4. **停止和补救不受异议阻挡。**

第 3 条是价值取舍，不是定理。它偏向承受后果的一方，代价是有人可以反复提出异议，拖住正当的行动。到时可以重新讨论。

下面是作出决定时依据的分析，留作参考。缺口的缺口是读源码得到的；行数是现有证明的长度，用来估量，不是承诺。

## 缺口

[`GovState.lean`](GovState.lean) 的 21 个动作里：

1. **没有动作写 `validUntil`。** 时钟走到那一刻，`v5FenceEnabled` 和 `dispatchAuthorized` 从此恒为假，这份状态再也不能放行，只能在机器外面重建。
2. **没有动作写 `openContestations`。** 初态若带着一条异议，`humanReauthorize` 永远不可用；初态若没有，运行中也提不出来。
3. **没有动作把 `discharged` 改为真。** 也没有动作读取义务是否到期：fence、dispatch 和 migrate 都不看 `obligations`。
4. **`amendObligation` 原地覆盖。** 旧的摘要和期限不留痕迹，`consent` 只是调用者给的一个布尔值；编号不存在时也算成功，只让 `seq` 加一。[`GovV5Contract.lean`](GovV5Contract.lean) 的 `amendObligationAppendOnly` 证明了追加式的版本，但它的状态不同，结论不能直接搬过来。它的 `consent` 同样是布尔值，追加解决的是留痕，不是授权。
5. **`lateRefute` 接受任何编号，重复的也收。** 每次都让 `taintSet` 非空，从而停掉放行，直到有独立授权的 `reconciliationCut`。

编译出的 WASM 用定长表，第 5 条在那里更重：`maxTaints = 16`，`maxAudits = 32`，`maxCleared = 32`。`auditDebts` 在任何动作下都不缩短。表满以后 `lateRefute` 返回 0，状态不变，**一条真的撤回会因此没有记上**，被撤回的依赖仍可能被当作有效。

## 登记过的才收，行不行？

不行。撤回可以先于登记到达：现在的机器记下它，之后同一编号就登记不了（`registerEligible` 查 `isTaintedDep`）。若把未登记的编号当垃圾丢掉，它随后就能登记成有效依赖。

能丢的只有 `useId` 已在当前 `taintSet` 中的重复撤回：关于撤回与依赖的判断只问一个编号在不在表里、表空不空，再记一次不改变任何一个答案。但状态并不相同：少加一次 `seq`，后来的 `fenceSeq` 随之改变，收据要按实际的号签发；第二个 `receiptId` 也不进 `taintSet`、`auditDebts` 以及后来的 `clearedTaints`，需要另外留存。编号只在 `clearedTaints` 中时，再撤回会重新停掉放行，丢弃就改变了行为，不能算同一回事。

## 三种做法

### 甲、在机器外面加一层

像 [`VoteHandoff.lean`](VoteHandoff.lean) 那样，另写一个状态，内含原来的 `GovRuntimeState`，21 个动作照旧交给 `govStep`。

- 异议：外层记开、撤、裁决；有未决异议时，外层不转交 `humanReauthorize`。
- 义务：外层保留追加式账本，每次修订记下前一版；解除义务也记在这里。
- 撤回：过滤上面那种重复；内层返回「满」时，外层停止一切放行，不当作普通拒绝。

只少转交动作，内层的每条轨迹仍是原机器的轨迹，所以对一切可达状态成立的定理（审计只增、暂停只能由人解除等）直接适用。关于「能够到达」或公平性的定理不会自动保留，要重看。WASM 不动，它的证明不重做。

代价：一个新 Lean 文件，约 200 到 400 行，加上 Rust 与 Python 的对应层和对照场景。

**外层做不到续期。** `validUntil` 在内层，外层只能拒绝，不能放宽。

### 乙、在 21 个动作上添加新动作

`renewNorm`、`openContestation`、`closeContestation`、`dischargeObligation`。前一个是真正的新权力，后三个也可由甲代替。

- `GovState`、`GovExec`、`GovInvariants`、`GovRegistry`、`GovFairness` 里逐一列举动作的地方都要加分支；`govStepExec` 的可靠与完备证明各加一支。
- WASM 要加标签、处理段、编码和 `execAct` 证明，再重新生成。现有的单个动作证明，短的几十行，长的几百行（`execAct10Ok` 从第 8004 行起，到 `execAct11Ok` 的第 8441 行之前）。整个 `GovExecWasmModule.lean` 近一万行，每改一次都要重新检查。
- Rust、Python 和 [`governance-actions.json`](../../../../wen/crates/daoli-wen-m0/governance-actions.json) 同步，对照检查会强制这一点。

只加 `renewNorm` 最省，但要先答：谁能续、每次续多久、刹车生效或已经过期时能不能续。若只凭调用者给的布尔值，就把「到期即停」变成了「谁都能续」。

### 丙、改原有动作的含义

让 `amendObligation` 追加、让 `lateRefute` 拒绝重复。`ObligationItem` 要加字段，内存布局随之改变，几乎每个 `execAct` 证明都依赖布局。`maxObls = 16` 时，追加还会更早填满。**不建议。**
