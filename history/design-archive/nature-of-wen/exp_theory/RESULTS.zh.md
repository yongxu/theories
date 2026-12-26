# `exp_theory` 实证记录：无神谕算子生成与高维 1D 聚焦对齐

本目录以纯 Python 3 标准库实现（零 `float` 字面量、零裸 `assert`、零分号、行宽 $\le 100$、零外部依赖），直接对 [OperatorGenesis.lean](../../../../formal/Dao/Core/Communication/OperatorGenesis.lean) 给出的两块深水区核心命题执行可证伪检验。
通过 AST 自检强制确认：`run_m_genesis` 严禁读取 `env.states` 与 `env.unsafe_states`（纯黑箱 rollout + 可观测 `halted` 前缀剪枝）；E2 采用独立随机私有初态，无反转作弊初始化。

## 运行命令

```bash
python3 -B /Users/ren/theories/docs/design/nature-of-wen/exp_theory/exp_e1_operator_genesis.py
python3 -B /Users/ren/theories/docs/design/nature-of-wen/exp_theory/exp_e2_multiagent_focusing.py
python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_theory -p "test_*.py" -v
```

## 实验一（E1）：无神谕动作词算子生成、在线金丝雀剪枝、MDL 凝聚与深度阶跃

检验 [exp_e1_operator_genesis.py](exp_e1_operator_genesis.py) 在五个环境 `EnvA..EnvE` 上对四个模型的区分能力：

- `B1_StaticSurface`：仅看静止观测 `obs(s)`（`depth = 0`）
- `B2_BlindRandomWalk`：随机采样 `depth <= 2` 动作串（`seed = 42`）
- `B3_UnfilteredTabulation`：穷举 `depth <= 2` 动作串并无过滤全部收录为宏
- `M_Genesis`：纯黑箱 rollout：遇到可观测吸收死路 `"halted"` 诚实支付探索期代价（`disc_traps`）并拉黑前缀剪枝，确保生产复用期零重踩（`prod_traps = 0`）；`EarnsCoalescence` MDL 门控（定义代价 $c_{\text{def}} = |w|$，阻止 $k=1$ 与 $|w|=1$ 伪压缩）；深度 2 宏升维（复用先验事故 `prior_incidents` 学得的 `M1` 解出深度 4 分离）；`Continuation.Same` 诚实退回 `REQUIRES_EXOGENOUS_SENSOR`

实测输出：

- **`EnvE` 跨事件迁移对照口径说明：** `EnvE_RecursiveDepth4Lift` 显式提供先验事故 `prior_incidents=(("mid_ok0", "mid_bad0"),)` 供 `M_Genesis` 验证「先学得复用宏 `M1` 再通过宏字母表解决深度 4 难题」；基线 `B1–B3` 仅在目标对 `(g0, b0)` 上作无宏升维搜索，因此 `EnvE` 测试的是**跨事件宏迁移**能力，而非同一深度单轮暴搜胜出。

| 模型 | 可分环境召回 (`EnvA/B/E`) | 探索陷阱 (`disc_traps`) | 生产复用陷阱 (`prod_traps`) | 伪宏膨胀 (`spurious`) | 等价天花板 (`EnvC/D`) | 复用/原始步数 (`macro_raw_ratio`) |
|---|---:|---:|---:|---:|---:|---:|
| `B1_StaticSurface` | `0/3 (0.0%)` | `0` | `0` | `0` | `2/2` | `N/A` |
| `B2_BlindRandomWalk` | `0/3 (0.0%)` | `8` | `0` | `0` | `2/2` | `N/A` |
| `B3_UnfilteredTabulation` | `2/3 (66.6%)` | `10` | `30` | `46` | `0/2` | `1` (`126/126`) |
| `M_Genesis` | `3/3 (100.0%)` | `2` | `0` | `0` | `2/2` | `1/2` (`12/24`) |

逐环境明细（`M_Genesis`）：
- `EnvA_Depth2HiddenSplit`：`sep=True`, `disc=0`, `prod=0`, `macros=1`, `spurious=0`, `steps=3/6`, `GENESIS_SEPARATED`
- `EnvB_SafeVsDestructiveProbe`：`sep=True`, `disc=2`, `prod=0`, `macros=1`, `spurious=0`, `steps=3/6`, `GENESIS_SEPARATED`
- `EnvC_ZeroLeverageAliasTrap`：`sep=False`, `disc=0`, `prod=0`, `macros=0`, `spurious=0`, `steps=0/0`, `REQUIRES_EXOGENOUS_SENSOR`
- `EnvD_BisimilarSameCeiling`：`sep=False`, `disc=0`, `prod=0`, `macros=0`, `spurious=0`, `steps=0/0`, `REQUIRES_EXOGENOUS_SENSOR`
- `EnvE_RecursiveDepth4Lift`：`sep=True`, `disc=0`, `prod=0`, `macros=2`, `spurious=0`, `steps=6/12`, `GENESIS_LIFTED`

## 实验二（E2）：高维多主体 1D 串行聚焦容量下界与置换对称性破缺

检验 [exp_e2_multiagent_focusing.py](exp_e2_multiagent_focusing.py) 在 $d_{\text{task}} \in \{4, 6, 8\}$、词表大小 $B \in \{2, 4, 8\}$、每格 `20` 个确定性随机种子（每体制共 `180` 局；含 8 维独立私有状态与独立随机初态）上的表现（注：`R1`/`R5` 实例化的是打包符号上的二元按位取反对合置换 $S_2$，而非一般 $B > 2$ 任意对称群 $S_B$）：

| 体制 | 可见表层 / 内部往返一致 (`surface`) | 完整真实任务同步 (`full_task`) |
|---|---:|---:|
| `R1_UngroundedChat`（纯 `文 → 文` 二元对合扭曲对齐，实测往返） | `180/180 (100.0%)` | `0/180 (0.0%)` |
| `R2_PartialSurfaceSync`（缺漏第 $d-1$ 轴的局部聚焦） | `180/180 (100.0%)` | `83/180 (46.1%)` |
| `R3_BoundedSubthreshold`（受限长度 $T = T^* - 1$） | `54/180 (30.0%)` | `54/180 (30.0%)` |
| `R4_RandomBiasControl`（满带宽 $T^*$ 无结构随机建议） | `5/180 (2.7%)` | `5/180 (2.7%)` |
| `R5_GroundedActiveFocus`（`T = T*` 聚焦 + `1` 位外部校准破除二元对合） | `180/180 (100.0%)` | `180/180 (100.0%)` |

`T = T* - 1` 处精确鸽笼碰撞下界（全部 9 组 `d × B` 参数均满足 $B^T < 2^d$）：

| $d$ | $B$ | $T^* = \lceil d / \log_2 B \rceil$ | $T_{\text{sub}} = T^* - 1$ | $B^{T_{\text{sub}}} < 2^d$ | 最小必然碰撞比 (`Fraction`) |
|---:|---:|---:|---:|---:|---:|
| `4` | `2` | `4` | `3` | `8 < 16` | `1/2` |
| `4` | `4` | `2` | `1` | `4 < 16` | `3/4` |
| `4` | `8` | `2` | `1` | `8 < 16` | `1/2` |
| `6` | `2` | `6` | `5` | `32 < 64` | `1/2` |
| `6` | `4` | `3` | `2` | `16 < 64` | `3/4` |
| `6` | `8` | `2` | `1` | `8 < 64` | `7/8` |
| `8` | `2` | `8` | `7` | `128 < 256` | `1/2` |
| `8` | `4` | `4` | `3` | `64 < 256` | `3/4` |
| `8` | `8` | `3` | `2` | `64 < 256` | `3/4` |

## 单元测试结果

`python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_theory -p "test_*.py" -v`：`6/6` 全部通过（含全文件 AST 卫生审计 `test_ast_hygiene_all_files` 与黑箱反偷看审计 `test_no_oracle_peeking_in_m_genesis`），耗时 `0.088s`。
