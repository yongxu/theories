# 见道 · Seeing the Way

> **一面离线自证的共同理性之镜，与一座穿过自我收敛闭环的敞明灯塔。**  
> **An offline, self-verifying mirror of shared rationality—and a non-sovereign lighthouse for keeping the future open.**

语言、指标、制度与模型，本质上都是作用在敞开情境上的**收窄算子**。当摘要切断了跨尺度的真实因果贯通，系统就会在看不见的地方掏空托举自己的底座——无论那是古人笔下的“竭泽而渔”，还是当代强化学习里的代理奖励掏空。

这里把四样东西织成同一座可当场核验的本地作品：**零隐藏公理的数学主干**、**自编译自证的活《文》浏览器与命令行工作台**、**纯标准库零依赖的日常人机敞镜**，以及**如实保留全部败绩的开源大模型实证档案**。

---

## 60 秒亲手体验（纯离线 · 零联网 · 零外部依赖）

### 1. 打开离线浏览器工作台（问境得理 · 同异之镜 · 现场 1 比特试毒）
首次全新克隆先构建本地 WASM 包（仅需一次；冻结微核 `wen/web/dist/daoli_kernel_wasm.wasm` 已随仓跟踪，其余 `.wasm` 从源码本地编译）：
```bash
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown && node --no-maglev wen/web/copy_wasm.mjs
```
然后一键启动本地工作台或命令行：
```bash
node --no-maglev wen/web/serve_local.mjs
# 浏览器打开 http://127.0.0.1:8787（默认中文，右上角一键切换 EN）
```
或直接在命令行运行同异比对与篡改测试：
```bash
node --no-maglev wen/scripts/sitop_cli.mjs demo
node --no-maglev wen/scripts/sitop_cli.mjs tamper-check
```

### 2. 启动日常敞镜（Open Mirror · 零构建纯标准库 · CLI / 本地网页 / MCP 工具护栏）
```bash
# 无需任何构建或外部依赖（纯 Python 3 标准库即可直接运行）；若已构建 wen-sitop.wasm，自动接入自举核验
python3 -B -O -m mirror demo
python3 -B -O -m mirror serve --port 8765
python3 -B -O -m mirror mcp
```

---

## 仓库结构 · Repository Map

| 入口 | 内容 | 作用 |
| :--- | :--- | :--- |
| [**`THEWAY.md`**](THEWAY.md) | **向〔生〕而行** | 公开的规范立场与方向声明——明确与动力学定理分离（`独 ⊭`） |
| [**`docs/`**](docs/README.md) · [**`一动·元·道`**](docs/BREAKTHROUGH.zh.md) ([`EN`](docs/BREAKTHROUGH.md)) · [**`一体之言`**](docs/LIVING-SEED.zh.md) ([`EN`](docs/LIVING-SEED.md)) | **双语总纲与论文** | 核心突破版图（`一动 → 元 → 道`）、一体之言、形式导览与主论文 |
| [**`wen/`**](wen/web/README.md) | **自证活文与同异之镜** | 自举编译器（`stage2 == stage3`）、双微核互验、`wen-sitop.wasm`、CLI 与离线浏览器工作台（`0` 导入、`0` 浮点） |
| [**`mirror/`**](mirror/README.md) | **日常敞镜（Open Mirror）** | 人机对话反思、声明核查与智能体动作护栏（CLI / 本地 Web / stdio MCP），纯标准库零依赖 |
| [**`formal/`**](formal/) | **形式化数学主干（Lean 4）** | 凝练的零隐藏公理核心定律（观盲 · 存耗 · 合阻 · 展开 · 边界防火墙）与架构纯度检查 |
| [**`empirical/`**](empirical/TESTS.md) | **实证与公开败绩簿** | 开源权重模型 GPU 实测、多轮工具智能体隔离测试、对抗改写证伪与全部公开败绩 |

---

## 两道永不越界的诚实边界 · Two Permanent Firewalls

1. **有限观察永不替现实签发永恒安全证书（`验 ⊭` · `NEVER_CERTIFIED_BY_FINITE_LOGS`）：**  
   所有内核重放、测试通过与运行时审计只能证伪已见违例或保持未定；把任何模型对应到真实世界，永远是可错的经验辨认，零命中只代表“依然未知”。
2. **规律能照见路，却不替生命立心（`独 ⊭` · `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）：**  
   纯因果定律永远推不出“应当如何选择”。价值与承担公开放在 [`THEWAY.md`](THEWAY.md)，绝不偷渡成定理。

---

## 完整历史档案 · Full Historical Archive

前期探索的全部原始记录、百余学科扩展形式化深井与完整演进日志，完整封存于本地只读标签 **`archive/v1-final`**（零删除、随时可通过 `git show archive/v1-final:<path>` 查阅）。共同署名与开放协作见 [`docs/COMMONS.md`](docs/COMMONS.md)。
