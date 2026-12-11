# Inventory: every place that states or depends on the four-pillar thesis

Repo `the repository`, `main` as read on 2026-12-11 (HEAD moved during the read: `2983515598 docs(agents): one operator…` landed meanwhile). Read-only; nothing in the repo was touched, nothing built or run.

Tags: **THESIS** (states the four-pillar unity / necessity / irreducibility, or the sister counts) · **STATUS** (status word on such a claim) · **ORGANISER** (pillars only as headings, labels, table layout) · **MACHINE** (code, config, gate, json field that breaks or goes stale) · **NAME** (identifier). One item can carry two tags.

Method: `rg` over the whole tree for pillar, Pillar, 四柱, 母柱, 三柱, 观盲, 观与盲, 存耗, 存与耗, 合阻, 合与阻, 展与开, 展开 (pillar sense only), P1–P4, mother structure/genera, 母结构, 母属, irreducib*, 不可约, 必然涌现, 正交, 14/十四, 四律, 境·衡·迭·格, 100% 收束, four laws (case-insensitive for English), then the surrounding lines read before tagging. Sections 1–3 and the Lean section were read by me; section 4 (Wen) and the papers/design/empirical parts of section 1 were read by two read-only sub-readers and their gate claims were spot-checked by me (build.rs drift panic, spec_tests.rs 观盲 lookup, verify_wen4_spec.py genera/accounts, sitop_ref.rs law ids, skin_gates 13 units, bootstrap_gates C2 ids, living_workbench `zh.includes('观盲')`, test_web_ide_living_v1 negative regex — all confirmed). Counts marked ≈ are from those reads.

**Word collisions (not the thesis, listed so nobody "fixes" them):** `docs/MULTI-EIGENVALUE-EOS-TUBE*.md` and `Dao.Learning.MultiEigenvalueEoS` "Pillar 1–5" (module-local results); `docs/LIVING-SEED.md:107,113` / `.zh.md:103` "Four Engineering Pillars / 四根支柱" (open interfaces, lighthouse…); `Dao.Alignment.ReflectiveAgency:231` "three foundational pillars of reflective coherence"; `empirical/llm/real-llm-boundary-trials/*` "AF1 Pillar 1/2A/2B/3"; `multi-eig-eos-tube-lab` "Pillars 1–4"; `docs/papers/impermanence…` mermaid `P1`–`P4` = papers 1–4; `empirical/TESTS*.md` `P1–P11` = predictions; many "irreducible wall/ambiguity" keys in empirical; `docs/design/operator-fiber-full-picture/02,03` "第二柱/第三柱" = parts of that doc set; 三柱 in an altar-glyph etymology (`kangxi_214_operators.json`). Wen's tier-6 `柱…/pillar_*` spine defs (`03_c3_compression_and_iso.wenc`, `skin_map.json`) are "one def per S1 law", not P1–P4, but carry the word.

## Summary table

| File / group | THESIS | STATUS | ORGANISER | MACHINE | NAME |
|---|---|---|---|---|---|
| README.md | 0 | 0 | 1 | 1 | 0 |
| THEWAY.md | 0 | 0 | 0 | 0 | 0 |
| docs/BREAKTHROUGH.md | 8 | 3 | 7 | 0 | 0 |
| docs/BREAKTHROUGH.zh.md | 8 | 3 | 7 | 0 | 0 |
| docs/KERNEL.md | 3 | 0 | 11 | 0 | 0 |
| docs/KERNEL.zh.md | 3 | 0 | 9 | 0 | 0 |
| docs/ONTOLOGY-100.zh.md | 18 | 5 | 14 | 1 | 1 |
| docs/README.md | 3 | 0 | 1 | 1 | 0 |
| docs/LIVING-SEED.zh.md | 0 | 0 | 1 | 0 | 0 |
| docs/LIVING-SEED.md, COMMONS.md, MULTI-EIGENVALUE-EOS-TUBE*.md | 0 | 0 | 0 | 0 | 0 |
| docs/REVIEW-2026-12-11.md (dated record) | 0 | 0 | 1 | 0 | 0 |
| formal/README.md | 1 | 0 | 6 | 0 | 0 |
| mirror/README.md | 0 | 0 | 0 | 0 | 0 |
| empirical/TESTS.md, TESTS.zh.md, EMPIRICAL-HEALTH-AUDIT.md | 0 | 0 | 0 | 0 | 0 |
| empirical/linguistic/…/corpus_compounds_v1.json (frozen) | 0 | 0 | 9 | 9 | 0 |
| docs/papers/how-four-pillars-emerged-from-change/* | ≈27 | ≈35 | ≈29 | ≈38 | ≈8 |
| docs/papers (multiscale, impermanence, nature-of-attention, unified-theory) | ≈7 | 0 | ≈6 | 0 | ≈1 |
| docs/papers (other 7) | 0 | 0 | 0 | 0 | 0 |
| docs/design/README.md | 1 | 1 | 0 | 0 | 0 |
| docs/design/dao-ontology-100/* | ≈19 | ≈10 | ≈18 | ≈8 | ≈7 |
| docs/design/deep-comb-probe/* | ≈19 | ≈5 | ≈8 | 0 | ≈5 |
| docs/design/operator-fiber-full-picture/* | ≈10 | ≈3 | ≈20 | ≈1 | ≈5 |
| docs/design/wen-bootstrapping-seed-design/* | ≈14 | ≈2 | ≈15 | ≈5 | ≈2 |
| docs/design/wen-compression-tree/BLUEPRINT.zh.md | ≈2 | ≈1 | ≈1 | ≈1 | ≈3 |
| docs/design/wen4-master-plan/* | ≈5 | ≈2 | ≈5 | ≈1 | ≈5 |
| docs/design/wenli-4-plus-k-study/* | ≈30 | ≈1 | ≈42 | ≈1 | ≈2 |
| docs/design/wenli-ultimate-form/ULTIMATE-FORM.zh.md | 3 | 1 | ≈10 | 0 | 2 |
| docs/design/radical-operator-compendium/* | 0 | 0 | ≈8 | ≈6 | 0 |
| docs/design/chinese-compound-dynamics/* | 0 | 0 | 1 | 0 | 0 |
| formal/Dao/Core/Meta.lean | 1 | 0 | 1 | 6 | 10 |
| formal/Dao/Core.lean | 0 | 0 | 0 | 2 | 0 |
| formal/Dao/Test/Axioms.lean | 0 | 0 | 1 | 7 | 1 |
| formal/Dao/Core/ScaleUnit.lean | 1 | 0 | 7 | 1 | 6 |
| formal/Dao/Core/SituationOperator.lean | 0 | 2 | 0 | 1 | 6 |
| formal/Dao/Learning/RelationalGenesis.lean | 0 | 0 | 2 | 1 | 0 |
| formal/Dao/Alignment/Mechanistic.lean | 0 | 0 | 1 | 1 | 0 |
| other 34 formal/Dao modules with `@[pillar]` tags | 0 | 0 | 34 (docstring P-tags) | 34 (tag sets) | 0 |
| formal/layers.toml | 0 | 0 | 0 | 1 | 0 |
| formal/scripts/verify_sitop_wire_parity.py | 0 | 0 | 0 | 2 | 0 |
| formal/scripts/check_anchor_registry.py | 0 | 0 | 0 | 1 (only on renames) | 0 |
| formal/scripts/check_architecture.py | 0 | 0 | 0 | 1 (only if Meta moves; THEWAY firewall) | 0 |
| .github/workflows/ci.yml | 0 | 0 | 0 | 1 | 0 |
| wen/scripts/cutover_verify.py | 0 | 0 | 0 | 1 (link check + runs the parity gate) | 0 |
| mirror/span_verifier.py, mirror/cards.py | 0 | 0 | 1 | 1 | 0 |
| wen/** (section 4, by file below) | ≈13 | ≈17 | ≈93 | ≈32 | ≈122 |
| **Total (≈)** | **≈196** | **≈91** | **≈372** | **≈168** | **≈187** |

---

## 1. Root and docs prose

### README.md
- `README.md:84` — "| **Chronicle & Historical Archive** | [Four Pillars Chronicle]〈docs/papers/how-four-pillars-emerged-from-change/paper-en.md〉 | …" — ORGANISER + MACHINE (link into the pillar-named paper directory; `cutover_verify.py` fails on a broken relative link if the directory is renamed).

### THEWAY.md
- No item. `:40` "一个部分的展开…" is the ordinary word. (THEWAY is under the `check_architecture.py` firewall: no `.lean`, `Dao.`/`Becoming.`, ```lean, `#print axioms` may enter it.)

### AGENTS.md (handled separately — one line)
- Yes, still states it: `AGENTS.md:23` "以 Lean 4 零隐藏公理核心收敛四柱母结构（观盲 · 存耗 · 合阻 · 展开）与纯非二元四律（`境·衡·迭·格`）…". (Lines 8–10, committed today as `2983515598`, already carry the one-operator understanding; `:14` lists `四柱` among stage names.)

### docs/BREAKTHROUGH.md
- `:16` — mermaid "Meta-Structure (元 · Open meta-laws)<br/>3 irreducible mother genera · 4 laws<br/>P1–P4 + firewalls 验⊭ / 独⊭" — THESIS
- `:28` — "## 2. The Core Breakthrough: What Necessarily Emerges From Change, Evolution, and Finite Cuts" — THESIS
- `:34` — "### 1. Four Irreducible Pillars Emerging From Three Minimal Premises (`[proved]`)" — THESIS + STATUS
- `:35` — "…our `0`-axiom `Init`-only Lean 4 kernel (`#print axioms == #[]`) proves four irreducible meta-pillars…" — THESIS + STATUS
- `:37` / `:41` / `:44` / `:47` — "**`P1` Observation & Blindness:**" / "**`P2` Persistence & Dissipation:**" / "**`P3` Gluing & Anti-Scalarity:**" / "**`P4` Diagonal Openness & Endogenous Rehearsal:**" — ORGANISER ×4 (the theorem bullets under them are real and stay)
- `:51` — "### 2. Stress-Test Under Quantum Causal Combs: `3` Irreducible Mother Genera (`[proved]` + `[argued]`)" — THESIS + STATUS
- `:53` — "1. **Exactly `3` irreducible mother genera** (refusing to fake a `1`-box slogan):" — THESIS
- `:57` — "2. **Both epistemic firewalls are exact specializations of `P1`:**" — ORGANISER
- `:65` — "…by `P4` and `验 ⊭`—ever allowed to seal shut." — ORGANISER
- `:75` — "…`P4` proves every fixed map leaks…" — ORGANISER
- `:80` — "(2) No pretending one axiom generates all physics (`3` irreducible mother genera); … (4) No freezing any "100% map" into dogma (`P4`)." — THESIS (note: the new single-operator centre collides directly with guardrail (2)'s wording)
- `:90` — "…we collapse observation blindness … (`P1`), `Gfp` viability … (`P2`), … (`P3`), and Lawvere diagonal openness (`P4`) into `3` irreducible mother genera…" — THESIS

### docs/BREAKTHROUGH.zh.md
- `:16` — mermaid "元（开放元结构 · meta-）<br/>3 不可约母结构 · 四律 境·衡·迭·格<br/>P1–P4 + 双防火墙" — THESIS
- `:28` — "## 二、核心突破：从变化、演进与有限切面必然长出的「元」结构" — THESIS
- `:33` — "### 1. 只要承认三件事，跨尺度「元」律就必然长出来（`[模内已证]`）" — THESIS + STATUS
- `:35` — "…零逻辑公理的 Lean 4 核心…证明了它会必然涌现出下面四根不可省的“元”柱" — THESIS + STATUS (必然涌现)
- `:37` / `:41` / `:44` / `:47` — "**`P1` 观与盲（有损窗口必然制造商盲与闭锁）：**" / "**`P2` 存与耗…**" / "**`P3` 合与阻…**" / "**`P4` 展与开…**" — ORGANISER ×4
- `:51` — "### 2. 经量子梳压测后的干净定界：`3` 个不可约母结构 + 经典涌现链（`[模内已证]` + `[论证]`）" — THESIS + STATUS
- `:53` — "1. **不可约底数精确裁定为 `3` 个母结构属**（而非伪装成 1 条万能公理）：" — THESIS
- `:57` — "2. **两道永久防火墙竟然是 `P1` 同一几何的两个特例：**" — ORGANISER
- `:65`, `:75` — "按我们自己的 `P4` 与 `验 ⊭` 定理…", "`P4` 证明了旧图谱必有盲区" — ORGANISER ×2
- `:80` — "② 不以单条公理冒充全物理学（`3` 不可约母结构）；… ④ 不把任何“100% 收束正本”封成不可修正的终极教条（`P4`）。" — THESIS
- `:90` — "…（`P1`）…（`P2`）…（`P3`）…（`P4`）收束为 `3` 个不可约母结…" — THESIS

### docs/KERNEL.md
- `:7` — "*Four-Pillar Warp edition (7 December 2026; …)*" — ORGANISER (edition name)
- `:17` — table "Orthogonal constructive dual across `P1`–`P4`: partial-obs synthesis…" — ORGANISER
- `:18` — "…mapped per pillar in [`formal/README.md`] §3" — ORGANISER
- `:24` — "## 1. One Root Tension, Four Irreducible Pillars, and Orthogonal Constructive Dual" — THESIS
- `:26` — "Every domain enters the core only where multiple regions invoke its interface without it collapsing into a special case of another law; … the mathematical warp condenses into **Four Orthogonal Pillars (`P1`–`P4`)** crossed by an **Orthogonal Constructive Dual**" — THESIS
- `:30` / `:35` / `:40` / `:43` — "1. **Pillar 1 (`P1`) · Observation & Closure (`观与盲` — `Dao.Core.Observation`, `Dao.Core.Boundaries`):**" … "4. **Pillar 4 (`P4`) · Diagonalization & Unbounded Unfolding (`展与开` — `Dao.Core.Openness`):**" — ORGANISER ×4 (module → pillar map)
- `:47` — "5. **Orthogonal Constructive Dual (`构策面` …, Seven Constructive Pillars):**" — ORGANISER
- `:48` — "Rather than an 8th separate law, constructive methods cut orthogonally across `P1`–`P4`…" — THESIS (presumes a closed count of laws)
- `:55` — "both non-entailments rest on **`P1`'s `Closed` geometry**" — ORGANISER
- `:76` — "Live four-rank map and pillar theorem atlas: **[`formal/README.md`]**" — ORGANISER
- `:77` — "Four-Pillar Warp & Open Situational Weft (`139` extended domains…): **LIVING-LENSES.md (archive)**" — ORGANISER

### docs/KERNEL.zh.md
- `:9` — "*一动四柱版（2026 年 12 月 7 日…）*" — ORGANISER
- `:19` — "横贯 `P1`–`P4` 的正交构策面…" — ORGANISER
- `:26` — "## 1. 一动生四柱，配正交构策面" — THESIS
- `:28` — "一条定律只有在不同领域被反复调用、且不能退化成另一条规律的特例时，才留入经轴主干；… 经轴共收敛为 **四条正交母柱（`P1`–`P4`）** 并配一条横贯…" — THESIS (四条正交母柱)
- `:32` / `:37` / `:42` / `:45` — "1. **柱一（`P1`）· 观与盲（`Dao.Core.Observation`、`Dao.Core.Boundaries`）：**" … "4. **柱四（`P4`）· 展与开（`Dao.Core.Openness`）：**" — ORGANISER ×4
- `:48` — "5. **正交构策面（…横贯 `P1`–`P4` 的七支柱构造性综合）：**" — ORGANISER
- `:49` — "构策面不是并列于四柱之外的独立规律，而是把四柱边界转化为可执行策略的工具总纲" — THESIS
- `:56` — "以下两界都立在 **柱一 `P1` 的 `Closed` 几何** 上" — ORGANISER
- `:78` — "经纬活镜（一动四柱 × 139 活跃扩展域实扫工具箱）" — ORGANISER

### docs/ONTOLOGY-100.zh.md
- `:1` — "# 道之本理：完整思想与数学本体（100% 收束正本）" — THESIS (100% 收束)
- `:3` — "本稿为「100% 道思想与数学本体收束（…）」之唯一总纲" — THESIS
- `:8` — "## 引子：一动生子，四律自足——彻底洗净最后两道二元残影" — THESIS
- `:16` — "**宇宙本体内只有四律（`境 · 衡 · 迭 · 格`），绝无四律之外的第五轴。**" — THESIS
- `:18` — "其工作记忆容量是 `P2 × P3` 的定理，绝非外加公理" — ORGANISER
- `:20` — "至此，**本体公理净减为纯净 `14` 原子 + `2` 模式翼**…" — THESIS (14)
- `:26` — "## 第一幕 · 纯净十四原子、精确范畴骨架与零碰撞单字正典" — THESIS (14)
- `:30` — "四律绝非可随意调换次序的笛卡尔直积 … 其精确数学结构是一个由内向外层层锁扣的范畴对象 `[模内已证]` + `[论证]`" — THESIS + STATUS
- `:39` — "### 1.2 纯净十四原子 + 两模式翼" — THESIS
- `:41` — "以下 `14` 枚本体原子删一即不可约（四条核心独立性均已由有限零公理反模型证成 `[模内已证]` `[B1]`）" — THESIS + STATUS
- `:43` — table header "| 四律轴 | 纯净原子（共 `14`） | … | 不可约性与分离见证 |" — ORGANISER
- `:51` — "**为什么 `L0` 必须从 16 元净减为 14 元（守住纯粹数学本体）？** `[论证]`" — THESIS (count)
- `:103` — "一族微 `子` 若同时满足 **`P1` 闭蕴**…、**`P2` 耗不逾补**…、**`P3` 合而环贯**…与 **`P4` 提格**，则…完全相同的类型 `Zi` … `[模内已证]` `[B3]`" — ORGANISER + STATUS (the theorem `ziComposeEmergesMacroZi` is real; the pillar naming of its premises is the framing)
- `:105` — "而 `P1`（裂蕴）、`P2`（无补枯竭）、`P3`（莫比乌斯三环环戾和乐）三个各自独立的零公理反模型，证明了**三柱缺一，大 `子` 必败** `[模内已证]`。" — THESIS + STATUS (三柱缺一必败)
- `:120` — "### 3.3 `临` 的演化本源与内生 `名`：为什么绝不需要第五轴？" — THESIS
- `:125` — "**M1（有限容量源于 `P2 × P3`）：**" — ORGANISER
- `:131` — "以上证成的是“微 `子` 满足 `P1–P4` 相合条件 ⇒ 涌现大 `子` 及内生 `临/名`”的精确结构充分性与三柱败例。" — THESIS
- `:141` — table "| 四律 | 精确核 $\mathcal{C}_0$（`0`-ax） | …" — ORGANISER
- `:156`, `:173` — "由 `P4` 对角线壁与有限耗散底线决定", "由我们自己证出的 `P4` 对角线壁" — ORGANISER ×2
- `:174`, `:181` — "**`L0` 不动之种（如 DNA）：** 纯 `14` 原子 + `2` 模式翼零公理核", mermaid "L0 不动之种 (formal/Dao.Core 0-ax · 14 原子+2 模式翼 …)" — THESIS ×2 (14)
- `:189` — "**把我们自己的四柱与防火墙反打到这套体系自身（自反压测表）：**" — ORGANISER
- `:193`–`:196` — rows "**`P1` 自身商盲**", "**`P2` 自身耗竭**", "**`P3` 自身环阻与同化**", "**`P4` 对角线破格** | “100% 收束正本”自封终极教条…" — ORGANISER ×4
- `:213` — "**一、…（100% 闭环落地并本地核验）** | … 由 `04c` `14` 原子演进为 **`16` 纯 `L0` 原子** + …" — THESIS + STATUS (note: 14 vs 16 inconsistency inside this file)
- `:234` — "| **本体架构** | … | 纯非二元四律 $\mathbf{Gr}_{格}((\int_{境}衡)\bowtie_{lax}迭)$ …" — THESIS
- `:246` — "[`Dao.Core.ScaleUnit`] | … 非二元四律 `Zi`（`子`）…两阶纵向自同态涌现 + 三柱败例…" — THESIS
- `:253` — "`lake test`（[`Dao.Test.Axioms`]）：**`7,471` 常元全扫通过**（…；`101` `[pillar]` / `44` `[refines]` 锁死一致）" — MACHINE (stale reading: the index now has 208 `[pillar]` entries, 101 in Core alone; REVIEW-2026-12-11 measured 208 / 109)
- `:258` — "**`[B1]` 十四原子、范畴骨架与外科干预（第一幕）：**" — ORGANISER
- `:270` — "**`P3` 环戾、自同态涌现与三败例：** … `pillarOneSplitDefeatsMacroZi` (`L1475`)、`pillarTwoDrainDefeatsMacroZi` (`L1537`)、`pillarThreeTwistDefeatsMacroZi` (`L1589`)" — ORGANISER + NAME (cites the pillar-named Lean declarations with line numbers)

### docs/README.md
- `:14` — "**道之本理 · 完整思想与数学本体（100% 收束正本）**：纯非二元四律（`境·衡·迭·格`）、`14` 原子 + 四壁…" — THESIS
- `:15` — "**形式化数学主干导览**：四柱母结构（观盲 · 存耗 · 合阻 · 展开）、两道不推边界…" — THESIS
- `:32` — "**从无前提的变化与结构到四根不可约支柱（How Four Irreducible Pillars Emerged From Nothing But Change and Structure — Internal Chronicle):**" — THESIS
- `:33` — links `papers/how-four-pillars-emerged-from-change/paper-zh.md` · EN · README — MACHINE (link check on directory rename)
- `:40` — "**无常、生成与活智能：四柱收束、互补切面、共化与脱耦退化动力学**" — ORGANISER (paper title; "四柱" ambiguous, see papers)

### docs/LIVING-SEED.md / docs/LIVING-SEED.zh.md
- No four-pillar statement (the "Four Engineering Pillars" / "四根支柱" are a collision).
- `LIVING-SEED.zh.md:93` — "若两者虽非同构，却共同实例化同一条已证母律（如只看摘要致盲、净消耗掏空底座、局部合规却整体冲突、敞开演化…），镜面会指出共同母结构" — ORGANISER (the six mirror parent laws, whose first four are the pillars)

### docs/COMMONS.md, docs/MULTI-EIGENVALUE-EOS-TUBE.md / .zh.md
- No item (MULTI-EIGENVALUE "Pillar 1–5" and zh `:9` "构造性证明了上述全部四柱" are that module's own four results — collision).

### docs/REVIEW-2026-12-11.md
- `:49` — "The pillar index contained 208 entries and 109 refinement links." — ORGANISER (dated measurement; leave as record)

### formal/README.md
- `:53` — "…the complete non-dual ontology narrative mapping the 14 pure atoms, cross-scale self-similar `ScaleUnit`…" — THESIS (14)
- `:61` — "## 3. Four-Pillar Theorem Atlas (`P1`–`P4`)" — ORGANISER (KERNEL.md/.zh link here as "§3")
- `:63` — "| Pillar | Concept | Rank 0 (`Core`) | Rank 1 (`Analysis`) | Rank 2 (`Learning`) | Rank 3 (`Alignment`) |" — ORGANISER
- `:65`–`:68` — rows "**`P1` (`观与盲`)** Observability vs. Blindness …", "**`P2` (`存与耗`)** Persistence, Margin & Drain …", "**`P3` (`合与阻`)** Composition, Coupling & Rank Walls …", "**`P4` (`展与开`)** Unfolding, Agency & Non-Scalar Veto …" — ORGANISER ×4 (with `#L` anchors into Lean)

### mirror/README.md
- No item (`:38,:40` "14 sorry placeholders" is a sample claim).

### empirical/TESTS.md, TESTS.zh.md, other empirical/*.md
- No four-pillar statement. `TESTS.md:75` "(P1–P11)" are predictions; `:299,:304` "irreducible Ring 1 witnesses / same-origin wall" are unrelated.
- The only empirical dependency: `empirical/linguistic/chinese-compound-dynamics/corpus_compounds_v1.json:2382,2395,2408,2421,2434,2511,2512,2524,2525,2537,2538,2550,2551` — e.g. "persistence vs dissipation (Pillar 2)", "Wen 4.0 / Dao Pillar 1 duality span…", "Dao Pillar 4 term" — ORGANISER + MACHINE. **Frozen** (SHA `0efdc708…` in that lab's `FREEZE-SPEC.json:16`): annotate, do not rewrite.
- Frozen collisions not to touch: `llm/real-llm-boundary-trials/{PROTOCOL.md,probes.py,run_boundary_trials.py}` "AF1 Pillar…"; `synthetic/multi-eig-eos-tube-lab/{PROTOCOL.md:11,TESTS_ENTRY.json:11}` "Pillars 1–4"; `irreducible_*` keys in ex8-paraphrase, polyphonic-ecosystem, prospective-daoli-neural-guard, agentdojo, gpu-followup.

### docs/papers/** (README/abstract level)
Papers that build on the framing: **fully** `how-four-pillars-emerged-from-change`; **partly** `multiscale-dynamics-of-wen-and-chinese-compounds`, `nature-of-attention-and-compression`, `impermanence-becoming-and-living-intelligence` (title only, ambiguous), `unified-theory-of-compositional-alignment` (a different "minimal mother structures / three irreducible primitives" claim). **No dependency**: alignment-limits-and-co-alignment ("three irreducible walls"), beyond-instrumental-convergence…, compression-spillover…, intersubjective-field…, real-llm-alignment-walls… ("three irreducible scope walls"), three-open-horizons…, what-is-intelligence… ("three irreducible open horizons").

how-four-pillars-emerged-from-change (the whole paper is the thesis):
- directory name `docs/papers/how-four-pillars-emerged-from-change/` — NAME (linked from README.md:84, docs/README.md:33)
- `README.md:1` — "从无前提的变化与结构到四根不可约支柱（演化纪实与结构必然性论文）" — THESIS
- `README.md:3` — "How Four Irreducible Pillars Emerged From Nothing But Change and Structure" — THESIS
- `README.md:13` — "长出了**四根彼此不可约的支柱（观与盲 `P1` · 存与耗 `P2` · 合与阻 `P3` · 展与开 `P4`）**？…为什么这四个结构在数学上躲不开？" — THESIS
- `README.md:23` — "…大坍缩为“一动四柱 × 构策面”" — THESIS
- `README.md:24` — "`UF1`（`AbstractDynamics` 逆表示必然 + 五组极小性见证）与 `UF2`（单一 `dc_MovingCut` 投射四柱）合拢圆环" — THESIS + STATUS
- `paper.json:2` — title "…How Four Irreducible Pillars Emerged, Why They Are Necessary…" — MACHINE + THESIS
- `paper.json:6` — `"directory": "papers/how-four-pillars-emerged-from-change"` — MACHINE + NAME
- `paper.json:14` — `core_topics` "从无前提的变化与结构到四根不可约支柱（观与盲 P1 · 存与耗 P2 · 合与阻 P3 · 展与开 P4）…逆表示必然性…" — MACHINE + THESIS
- `paper.json:15` — `notes` "…collapse into Four Orthogonal Pillars (P1–P4) + Constructive Dual, UF1 converse necessity & pillar-minimality witnesses, and UF2 single MovingCut projection" — MACHINE + THESIS
- `citations.json:79–314` — `"stage": "B · Pillar 1 & Firewalls"` (9), `"C · Pillar 2 & Operational DPI"` (7), `"D · Pillar 3 (Gluing & Anti-Scalarity)"` (3), `"E · Pillar 4 (Diagonal & Unfolding)"` (3) — MACHINE + ORGANISER (22)
- `citations.json:330–374` — `RelationalNecessity.*_necessitates_*` (C27–C31) — MACHINE + STATUS (the "necessity" anchors; legacy `Becoming`-era names, not `Dao.*`, so outside the anchor gate)
- `citations.json:385–429` — `modal_pillar_indispensable`, `dissipative_pillar_indispensable`, `deadline_pillar_indispensable`, `prefix_pillar_indispensable`, `stance_indep_pillar_indispensable` (C32–C36) — MACHINE + NAME + STATUS (five "pillar" minimality witnesses for four pillars)
- `citations.json:440` — `UnificationFrontiers.DynamicCutCore.dc_movingCut_projects_all_four_pillars` (C37) — MACHINE + NAME
- `verify_citations.py:3,41,261,274` — Row FP1 verifier (needs archived pre-cutover paths, README:28) — MACHINE
- `paper-zh.md:1,4,10,15,16,18,51–52,96,99,113,120,122,169,179,196` — title "四根不可约支柱如何涌现、为何必然"; abstract `:10` "反而涌现出了**四根彼此独立、缺一不可的数学支柱**——**观与盲（`P1`）**、**存与耗（`P2`）**、**合与阻（`P3`）**、**展与开（`P4`）**"; `:16` "反向证明了“只要出现对应困境，就必然诱导这几块结构，且五组见证缺一不可”" (THESIS + STATUS); `:113` "——**这证明了四轴之间的极小性与不可互替性。**" (THESIS + STATUS); `:120` "## 三、为何必然是这四个？“一动生四柱”的几何直觉"; `:196` falsifier "(a) 发现第五根不可约轴" — THESIS ≈14, STATUS ≈12 (incl. `:234–243` C27–C36 table), ORGANISER ≈5 (`:35`, `:141–147` table)
- `paper-en.md:1,4,10,15–16,18,51–52,92,96,106,161–163` — abstract `:10` "**four distinct, mutually irreducible mathematical pillars**: Observation & Closure (`P1`, `观与盲`)… Diagonalization & Unbounded Unfolding (`P4`, `展与开`), crossed by an orthogonal Constructive Dual"; `:18` "mathematics forces four orthogonal faces open at once"; `:106` "why does one root tension (`一动`…) inevitably split into four orthogonal pillars?" — THESIS ≈10, STATUS ≈12 (`:15–16` "five converse representation theorems and five independent pillar-minimality witnesses", `:199–208` table), ORGANISER ≈2

Partly dependent papers:
- `multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md:26` — "we distilled the deepest laws of complex adaptive systems into ‘one motion generating four pillars’ (Observation-Blindness `P1`, Persistence-Depletion `P2`, Coupling-Obstruction `P3`, and Unfolding `P4`)" — THESIS; `paper-zh.md:26` — "把复杂适应系统最底层的规律收束为“一动生四柱（观盲 `P1` · 存耗 `P2` · 合阻 `P3` · 展开 `P4`）”" — THESIS; `paper-en.md:134` / `paper-zh.md:134` — "连我们自己给四柱起名时…" — ORGANISER ×2. README: no statement.
- `impermanence-becoming-and-living-intelligence/README.md:1` and `paper-zh.md:1` — "无常、生成与活智能：四柱收束、互补切面…" — THESIS? / NAME (ambiguous: may mean the four-paper arc; EN title drops it); `paper-zh.md:125` "将第一支柱中的盲区算子 [`Observation.Unread`]…" — ORGANISER.
- `nature-of-attention-and-compression/paper-zh.md:28` — "顺着“一动生四律”（`ONTOLOGY-100.zh.md` · `BREAKTHROUGH.zh.md`）的彻底非二元视角看去" — THESIS (four-laws form); `:56,:121` 存耗/观盲 as antonym examples — ORGANISER ×2.
- `unified-theory-of-compositional-alignment/paper-en.md:1` "A Grand Subtraction Theory…: Minimal Mother Structures…", `paper-zh.md:1` "…极简母结构…", `paper-en.md:35` "Every failure mode across coarse-grained dynamics derives from three irreducible primitives in `Becoming.Kernel`" — THESIS-adjacent ×3 (different count); `paper-zh.md:30` "## 1. 零公理核心母结构…" — ORGANISER.

### docs/design/** (formal-spine-review and wen-unification skipped as instructed)
Every THESIS/STATUS line found; ORGANISER blocks counted with representative lines.

- `docs/design/README.md:12` — "**道之本理（100% 收束）分卷稿与审计**" — THESIS + STATUS; `:13` "格不可约性与开放前沿" — THESIS-adjacent; `:20` "`B → A` 绝对不可约 `3+1` 底核" — THESIS-adjacent (another irreducible count).
- `chinese-compound-dynamics/COMPOUND-DYNAMICS-SYSTEM.zh.md:18` — "从“算子几何”与四律（`境 · 衡 · 迭 · 格`）的视角看" — ORGANISER.

dao-ontology-100/ (source of "四律 = P1–P4", 14 atoms, 三柱缺一):
- `01-pure-ontology-and-group-factorization.md:1` "十四原子" — THESIS; `:13` "四律 `境 · 衡 · 迭 · 格` 之外不另设第五轴。整个本体由十四个原子和两个模式翼生成" — THESIS; `:24` header "不可约性 / 分离见证" — THESIS; `:58` "**四律之外没有第五轴** `[argued]`" — THESIS + STATUS.
- `02-zi-lu-emergence-and-lin-section.md:1` "纯非二元四律自足下之…" — THESIS; `:15` "## 一、彻底消解第五外轴：为何只有四律（`境 · 衡 · 迭 · 格`）" — THESIS; `:21` "**宇宙间只有四律（`境 · 衡 · 迭 · 格`），没有任何第五公理轴 `[proved]`**" — THESIS + STATUS; `:76` `zi_compose_emerges_macro_zi` under "`P1` 闭缕…`P2` 供不逊耗…" `[proved]` — STATUS + ORGANISER; `:80` "**三柱缺一即败的精确反例定理（`0` 公理 `[proved]`）**" — THESIS + STATUS; `:81–83`, `:156–158` `pillarOneSplitDefeatsMacroZi` / `pillarTwoDrainDefeatsMacroZi` / `pillarThreeTwistDefeatsMacroZi` / `brokenPillarOneWeb` — NAME + MACHINE ×6; `:180` "在四律（`境·衡·迭·格`）内部无需任何第五公理轴即可完整定义…`Zi`" — THESIS; `:187` "若微 `子` 网络满足 `P1–P4` 相合条件，则必涌现持存之大 `子`（条件充分性与三柱缺一不可的必要性反例）" — THESIS + STATUS.
- `03-quantitative-lifts-and-harmony-boundary.md:11,13` "四律各自变了什么" table — ORGANISER ×2.
- `04-whole-system-map-and-paradigm-purification.md:9` "提纯为“纯四律 × `子 ↔ 缕` 非二元本体”" — THESIS; `:17` "**宇宙本体内只有四律（`境 · 衡 · 迭 · 格`），绝无四律之外的第 5 轴！**" — THESIS; `:18` "在无阻挫粘合（`P3`）、净补给非负（`P2`）与纤维不裂（`P1`）下，**自发涌现出更高一格的大 `子`**" — THESIS (equates laws with P1–P3); `:94` "若在 `Dao.Core.*` 新增 `@[pillar]`/`@[refines]`，同步更新 `Dao.Core.lean` 的 `#guard_msgs` 快照" — MACHINE (instruction about the gate); `:104` "+ `P1/P2/P3` 三败反例" — STATUS + ORGANISER; `:124,:166` "其有界容量由 `P2 × P3` 证出" — STATUS ×2; `:146,:148` "### 3.1 纯净 14 枚本体原子 + 2 枚模式翼" / "纯净原子（共 `14` 枚）" — THESIS ×2; `:156` "14 枚原子与四律 `4 + 4 + 4 + 2`…彻底清净" — THESIS; `:196` "**一、思想与数学本体层（100% 闭环收束）** | 1. **非二元四律本体确立**…收束为纯 14 原子 + 2 模式翼" — THESIS + STATUS; `:202` "…还原为纯净 14 原子…" — THESIS; ORGANISER ≈7 (`:20,:73,:77,:122,:162,:185`).
- `04b-neon-scale-self-similarity-and-preimage-glyph.md:12,23,27,30` "完全相同的四律接口类型 `Zi`" … `[argued]` — ORGANISER ×4; `:212` "纯 14 原子 + 2 模式翼" — THESIS.
- `04c-first-principles-glyph-canon.md:12` "最新 14 原子 + 2 模式翼 + 四律体系" — THESIS; `:95` "收拢 `3` 个不可约母结构、四律 `境·衡·迭·格` 与双防火墙" — THESIS; `:87–88,:112` "四律总纲" — ORGANISER ×3.
- `05-adversarial-verification-report.md:30` "…ScaleUnit, Pillars, Cases" (archived `WenLi/Pillars.lean`) — MACHINE + NAME.

deep-comb-probe/ (source of "3 irreducible mother genera"):
- `01-causal-comb-and-optics-collapse.md:3` "检验一个核心母结构猜想：…`P1 / P2 / P3` 可以收束进单一的…范畴" — ORGANISER; `:92,:165` `pillarTwoDrainDefeatsMacroZi`, `pillarThreeTwistDefeatsMacroZi` — NAME ×2.
- `02-classical-limit-and-heng-duality.md:70` "各自在四律同心核内完成拓扑换壳 `[proved]`" — ORGANISER + STATUS.
- `03-ge-irreducibility-and-open-frontiers.md:1` "「格」之不可约性、母结构精确计数与双外部开放前沿" — THESIS; `:55` "## 第二节 · 母结构精确计数检验：1 个、2 个，还是 3 个？" — THESIS; `:61` "**判定：`[argued]` 绝对否定（基于第一节 `[proved]` 四大不可约壁）。**" — THESIS + STATUS; `:85` "### 2.3 诚实计数总裁定：`3` 个不可约母结构属" — THESIS; `:89–93` genus table — THESIS/ORGANISER; `:95` "**一句话结论 `[argued]` + `[proved]`：** 完整本体上的真实不可约母结构数不是 `1`…而是 **`3`**" — THESIS + STATUS; `:21,30,39,49,142,146,154,175` "不可约四壁", "母结构精确计数不可约见证" — THESIS ×≈5 (格 four-wall irreducibility).
- `04-adversarial-audit.md:54` "严定 **`3` 个不可约母结构属**" — THESIS; `:46` `pillarTwoDrainDefeatsMacroZi` — NAME.
- `DEEP-COMB-SYNTHESIS.zh.md:1` "…「格」的不可约边界" — THESIS; `:14` "连整个 `14+2` 都可以被吸进…，净减到只剩一个母结构？" — THESIS; `:19` abstract "因此完整宇宙本体实为 **`3` 个不可约母结构属**" — THESIS; `:132,:147` "三大母结构计数" / "母结构精确计数裁定为「3」" — THESIS ×2; `:149` "答案严丝合缝地落定为 **`3` 个不可约母结构属** `[模内已证]` + `[论证]`" — THESIS + STATUS; `:151–159,:170,:211,:216` genus table, "`0`-ax `14+2`…不可约四壁" — THESIS/ORGANISER ≈4; `:189,:194` pillar-named countermodels — NAME ×2.

operator-fiber-full-picture/ (P1–P4 as classification frame):
- `01-foundations-and-math-science.md:134` "### 3.5 分层统一与两处缺口：四类病灶落在四柱的 `阻 ⊥` 列上 `[argued]`，各项锚点 `[proved]`" — ORGANISER + STATUS; `:138–144` "母柱" column — ORGANISER; `:146` `p4_diagonal_forces_stratification` (`WenLi/Pillars.lean`, archived) — NAME; `:253` "讲理就是四柱的 `构` 面同时成立" — THESIS; `:257–263` "### 5.2 `LIVING-LENSES` 的“一动 → 四柱”，重新读一遍 `[argued]`" — THESIS + STATUS; `:265` "**四柱并不是四个题目，而是同一副 `机 · 象 · 缕` 骨架在四个方向上受到的约束：单窗、迭代、多窗、自应用。**" — THESIS (closest existing text to the new reading); `:281` generator `tools/research/living_lenses.py` (archived) — MACHINE.
- `02-physics-cognition-and-life.md:19` "`LIVING-LENSES.zh.md`（`一动 → 四柱`…）" — ORGANISER; `:46,:129,:203` `WenLi.Pillars.p2_cyclic_dissipative_viable` … — NAME ×3.
- `04-adversarial-audit-and-counterexamples.md:66` "收束回 `WENLI-CORE`…与 `一动 → 四柱 (P1–P4)`" — THESIS; `:74–75` "严禁在八阶与四柱之外再立一套并列公理表" — THESIS; `:82,:86–87` "四柱 `P1–P4` 的 **`构 ⊤` 列** = `讲理`" — ORGANISER/THESIS.
- `FULL-PICTURE.zh.md:14` "与仓库 `WENLI-CORE` 及四柱的唯一减法折叠见 附表 A，绝不另造平行体系" — THESIS; `:77` "它们**并非另起的新分类法**，而正好完整落进仓库四柱（`P1–P4`）的 **`阻 ⊥`** 一列 `[模内已证]` + `[论证]`" — THESIS + STATUS; `:79–84` "仓库母柱" table — ORGANISER; `:311,:316` "`理` = 四柱 `P1–P4` 的 `构 ⊤` 列" — THESIS ×2; `:326` `WenLi/Pillars.lean` — NAME.

radical-operator-compendium/:
- `RADICAL-OPERATOR-SYSTEM.zh.md:8` "（四律 `境·衡·迭·格` × `14` 纯本元 × 四壁 `理·验·愿·闻` × `子↔蕴`）" — ORGANISER (14); `:861,:866–869,:925,:927` 四律 rows — ORGANISER ≈7.
- `kangxi_214_operators.json:6602,6612,6622,6632` `"canon_group": "四律"`; `:7197,:7218` "四律之律" — MACHINE (text fields) ×6.

wen-bootstrapping-seed-design/ (16-atom seed × P1–P4):
- `01-seed-kernel-and-context-state.md:26,48,50` "极小不可约种子核 S₀ (16元 4×4 正交基底)" — THESIS; `:52` "纯化四律…跨越「可完全以文写文自举并覆盖 `P1–P4`…」" — THESIS; `:54` — ORGANISER; `:79` "### 2.2 全量 16 枚原子的 Padoa 删一不可约性证明…`[论证]` + `[模内已证]`" — THESIS + STATUS; `:575–582` sketch `theorem meta3_four_pillar_soundness` "【元定理 M3 · 四向之「理」(P1–P4) 健全性】" — NAME + MACHINE.
- `02-classical-wen-combinators-and-bootstrap-canon.md:4,6,59,222,224,226,374,402` "16 元 4×4 不可约种子核", "Layer 0 `S₀` 不可约本元" — THESIS ≈6; `:246,:254,:277,:327,:354` "本元十六，四律各四", "纤维与观盲", "合阻、动退…" — ORGANISER ≈7.
- `03-evaluator-architecture-benchmark-and-ux.md:128,130,131` evaluator domains "D1…（`P1 观与盲`）", "D3…（`P3 合与阻`）", "D4…（`P2 存与耗`）" — ORGANISER + MACHINE (design keys) ×3; `:239` "0-ax 纯化四律（`境·衡·迭·格`）与 `P1–P4` 主干 | **唯一理论脊梁**" — THESIS.
- `04-adversarial-design-critique.md:227,229` "锁死 `S₀` = 16 枚不可约 0-公理原子" — THESIS.
- `DESIGN.zh.md:42,44,63,67` "16 枚不可约…原子", "全量 16 元 Padoa 删一不可约性…`[论证]` + `[模内已证]`" — THESIS + STATUS; `:229,:232,:251` — ORGANISER ×3; `:383` `theorem meta3_four_pillar_soundness` — NAME + MACHINE.

wen-compression-tree/BLUEPRINT.zh.md:
- `:3,:42,:57,:93,:110,:117` "绝对不可约 `3+1` 构造内核", "### 1.3 不可约性反证…`[论证]` + `[模内已证]`" — THESIS-adjacent + STATUS (3+1, not P1–P4); `:255` "### 3.4 `Tier 2` · 四律母结构与 `二不推`（全仓 `0`-ax 定理底座）" — THESIS; `:247` "继承所有 `P2/P3` 存耗、DPI 与余量定理" — ORGANISER; `:36,:247,:260` `文理四律.wen4` — NAME ×3; `:313` "`#eval Dao.Core.Meta.formatPillarIndex`" — MACHINE (live hook into the index).

wen4-master-plan/:
- `WEN4-MASTER-PLAN.zh.md:60` "**三大不可约母结构属归位**…`L0` 16 枚纯原子与四壁外护栏严格归属于 **`3` 大不可约母结构属**——I…II…III…" — THESIS; `:455` "§1.1 三大不可约母结构属归位" — THESIS.
- `01-operator-algebra-and-info-flow.md:34,155,157,259` "两根/三根真正不可约的数学骨头" — THESIS-adjacent ≈3; `:151` "宏观四轴（`境·衡·迭·格`）" — ORGANISER.
- `03-better-than-lean-proof-and-turing-architecture.md:30` "**四律收束 `wen-li/`**…`222` 导出 `0`-ax Lean 定理" — STATUS + NAME; `:99,:101,:127` "复杂适应系统母结构" — ORGANISER ×3; `:372` "`wen4-li/`（四律 + 收四柱 + `文理执核`）" — NAME + MACHINE; `:386` "`文理四律` `612`…`文理合阻` `407`" — NAME; `:391` "四柱生成核 `15` 文件 + 逐条镜像 `373` 定理" — NAME + STATUS.
- `05-adversarial-feasibility-audit.md:157` "`04c` 全部 14 枚 `S0_ATOMS`" — ORGANISER; `06-open-precondition-fibers-and-complete-capture.md:81` `pillarOne/Two/ThreeDefeatsMacroZi` — NAME; `02-…:16,107` `文理四律.wen` — NAME.

wenli-4-plus-k-study/:
- `01-k-character-study.md:38` "**破坏 `WENLI-CORE` 既有四律与四柱 `P1–P4` 对齐**" — THESIS; `:45` "`境 · 衡 · 迭 · 格` 是关系展开自身的四条正交不变量轴" — THESIS; `:49` "已将四律 `境 · 衡 · 迭 · 格` 与 `P1–P4`、七构造子 CwF 解释和八阶闭环严丝合缝咬合" — THESIS; ≈28 ORGANISER (`四律（境 · 衡 · 迭 · 格）⋊ 一临` naming, `:1,4,11–20,39–40,51,55–65,85,113–165,197–237`).
- `02-system-completeness-and-algebra.md:15,121–164,198–220` per-atom "不可约" verdicts (Tier 0, "核心 16 元") — THESIS ≈25 (atom irreducibility); `:14,24,26,102` "四律**不是**笛卡尔直积…" — ORGANISER ×4; `:296–297` `WenLi/Pillars.lean`, "`Laws`, `Naming`, `Pillars`…" — NAME + MACHINE.
- `03-classical-wen-stress-test.md:339` "可向下归约至四律" — ORGANISER.
- `REPORT.zh.md:253` "**一、今天已经成立的硬岩床** `[proved]` / `[tested]` | ① 四律 `境·衡·迭·格` 与八阶闭环…" — STATUS; `:109,:150` "四律不是直积…", "不可约见证" — THESIS ×2; ORGANISER ≈9 (`:15,48,52,54,65,87,88,260`).

wenli-ultimate-form/ULTIMATE-FORM.zh.md:
- `:65` "为什么任何忠实的形式化（经过严格删除一字不可约的 Padoa 检验 `[论证]`）都无可避免地裂成**四根相互独立的公理骨轴**（`境 · 衡 · 迭 · 格`）？" — THESIS + STATUS; `:73` "**本体上一体（一动），形式上四面（四律）。**…**缺一即坍缩的四面投影。**" — THESIS; `:91` mermaid "形式化必显四面 (Padoa 不可约)…四正律" — THESIS; ≈10 ORGANISER (`:5,15,47–61,180,184,209,287`); `:338–339` `WenLi/Pillars.lean`, `文理合阻.wen` — NAME ×2.

---

## 2. Lean (`formal/Dao/**`)

### 2a. Docstrings that state the thesis or frame theorems by pillar
- `formal/Dao/Core/Meta.lean:16` — "/-- The four structural pillars of `Dao.Core`. -/" (docstring of `PillarId`) — THESIS
- `formal/Dao/Core/Meta.lean:4–11` — "# Pillar & Refinement Metadata Attributes (`Dao.Core.Meta`) … Compile-time attribute infrastructure for tagging pillar obstructions/constructions (`P1`–`P4`) and refinement links across `Dao.Core.*`." — ORGANISER
- `formal/Dao/Core/ScaleUnit.lean:43–45` — "3. **Multi-Patch `HorizonAtlas` …, Endomorphic Emergence … & Three Pillar Countermodels:**" — ORGANISER
- `formal/Dao/Core/ScaleUnit.lean:54–55` — "Three finite countermodel theorems (`pillarOneSplitDefeatsMacroZi`, `pillarTwoDrainDefeatsMacroZi`, `pillarThreeTwistDefeatsMacroZi`) prove each pillar essential." — THESIS (the only "pillars are necessary" sentence in `formal/`; what is proved is that each of three premises of `ziComposeEmergesMacroZi` is needed)
- `formal/Dao/Core/ScaleUnit.lean:58`, `:1766`, `:1775`, `:1794`, `:1823` — "Rehearsal depth & branch width bounded by `P2` headroom × `P3` crowding", "(M1b — `linCrowdingBoundsBranchWidth`, `P2 × P3` Joint Capacity Bound…)" — ORGANISER
- `formal/Dao/Core/ScaleUnit.lean:1032` — "/-! ## 4. Endomorphic Multi-Scale Emergence (`微域 ↠ 中域 ↠ 宏域`) & 3 Pillar Countermodels -/" — ORGANISER
- `formal/Dao/Core/ScaleUnit.lean:1037` — "(`P3 图册`), and `macroHorizon` (`P1 境`), lifting from `microStratum` to `macroStratum` (`P4 格`)." — ORGANISER
- `formal/Dao/Core/ScaleUnit.lean:1169–1171` — "**`ziComposeEmergesMacroZi` (…, P2 construction, `0` axioms):** When a coupled web of micro-`Zi` units satisfies `P1` (`闭蕴`), `P2` (`耗不逾补`), `P3` (`环贯`), and `P4` (`QuoteSeam.wellStratified` …)" — ORGANISER (premises named as pillars)
- `formal/Dao/Core/ScaleUnit.lean:1423` — "/-! ### 4.2 Three Concrete Pillar-Breakdown Countermodels Defeating Macro-`子` Emergence -/" — ORGANISER
- `formal/Dao/Core/ScaleUnit.lean:1449,1472–1473; 1505,1534–1535; 1561–1562,1585–1586` — "**Failure Mode 1 (`P1 裂蕴` Defeats Macro-`子` Emergence, `0` axioms):** `brokenPillarOneWeb` satisfies `P2`, `P3`, and `P4`, yet…" (and Modes 2, 3) — ORGANISER ×3
- `formal/Dao/Core/SituationOperator.lean:878` — "/-- Thin seed tags for the 6 proven `0`-axiom laws in `spec/parent_laws_v1.json`. -/" — STATUS (观盲/存耗/合阻/展开 are four of the six "proven laws")
- `formal/Dao/Learning/RelationalGenesis.lean:17,25,32,37` — module header sections "**`P2` Residual Viability Bus…**", "**`P3` Dynamic Context-Dependent Gluing…**", "**`P4 × P1` Expand-Cut-Project MLP…**", "**`P1 × P2` Metabolic Compression…**" (repeated at `:322,:538,:711,:799`) — ORGANISER
- `formal/Dao/Learning/RelationalGenesis.lean:1233–1234` — "**Unified `0`-Axiom Master Theorem (`relationalGenesisMasterTheorem`):** bundles all `P1–P4` relational genesis results and both permanent firewalls" — ORGANISER
- `formal/Dao/Alignment/Mechanistic.lean:102,147,218,269,323,383` — section headings "## 1. Entangled Surgery Pareto Wall vs. Anchored Air-Gap (`P1 obstruction`)" … "(`P2 construction`)" — ORGANISER
- `formal/Dao/Core/CausalCompression.lean:238–963` — "Mother Theorem 1a…5 (… P1 construction / P3 obstruction / P4 obstruction …)" — ORGANISER (local "mother theorem" naming plus P-tags)
- Docstring P-tags in every tagged module, e.g. `CoAlignment.lean:160` "**Open-Mirror Non-Sovereignty (`openMirrorNonSovereignty`, P4 construction):**", `ResidualAndNorm.lean:62` "**`P2` Pre-RMSNorm Sphere Invariance…**". Per-module counts of prose `P1`–`P4` lines outside attributes: AdaptiveHorizons 15, AttentionAndCompression 15, IntersubjectiveField 15, CausalCompression 14, ImpermanentBecoming 14, CompoundDynamics 9, SituationOperator 6, Openness 5, CausalPosetAndFeedback 5, CoproductAndCovering 5, Composition 3, GroupFactorization 3, Observation 3, Persistence 3, Boundaries 2, DifferentialRing 2, SurgicalIntervention 2, ScaleUnit 24; Analysis: Operational 7, Dynamics 6, QuantumExactSlice 5, Synthesis 5, Probability 4, RationalStochasticSlice 4, QuantitativeLift 3, RationalIntervalSlice 2; Learning: RelationalGenesis 17, AttentionAndICL 5, ResidualAndNorm 4, SuperpositionAndLoRA 4, CompressionAndGrokking 3, CompressionBridge 3; Alignment: Mechanistic 12, CoGovernance 8, CoAlignment 7, ReflectiveAgency 5, Refinement 4 — ORGANISER (one item per module in the table)
- In addition, **122 back-ticked copies of attributes** (`` `@[pillar P1 obstruction, refines …]` ``) sit in module-header docstrings (AdaptiveHorizons 14, ImpermanentBecoming 14, IntersubjectiveField 13, AttentionAndCompression 12, CompoundDynamics 9, RelationalGenesis 8, ScaleUnit 6, Mechanistic 6, QuantumExactSlice 5, CausalPosetAndFeedback 5, AttentionAndICL 5, ResidualAndNorm 4, SuperpositionAndLoRA 4, CoproductAndCovering 3, GroupFactorization 3, CompressionAndGrokking 3, Boundaries 2, DifferentialRing 2, Openness 2, SituationOperator 1, SurgicalIntervention 1). They go stale the moment the attributes change; no gate checks them.
- Not found: no Lean docstring says "four structural pillars are irreducible / orthogonal / mother structure / necessarily emerge" other than `Meta.lean:16` and `ScaleUnit.lean:55`. No `四律`, `境·衡·迭·格`, `母结构`, `不可约` anywhere in `formal/Dao`. Analysis.lean, Learning.lean, Alignment.lean barrels carry no pillar wording.

### 2b. The `@[pillar …]` machinery
`formal/Dao/Core/Meta.lean` (131 lines; imports `Lean`):
- `:17–22` — `inductive PillarId where | p1 | p2 | p3 | p4` — MACHINE + NAME
- `:25–28` — `inductive PillarRole where | obstruction | construction` — MACHINE + NAME
- `:31–35` — `structure PillarEntry where declName … pillar : PillarId; role : PillarRole` — NAME
- `:38–41` — `structure RefinesEntry` (declName, targetName) — (refines is pillar-independent; keep)
- `:44–48` — `def pillarIdLabel : PillarId → String | .p1 => "P1" … | .p4 => "P4"` — MACHINE (these strings are what Core.lean's snapshot and Axioms.lean's prefix checks match)
- `:51–53` — `def pillarRoleLabel` ("obstruction"/"construction") — MACHINE
- `:55–61` — `parsePillarId`: accepts `"P1" | "p1"` … else `throwError "invalid pillar id `{n}`, expected P1..P4"` — MACHINE
- `:63–67` — `parsePillarRole`: "expected obstruction or construction" — MACHINE
- `:69` — `syntax (name := pillar) "pillar" ppSpace ident ppSpace ident : attr` — MACHINE + NAME (attribute name `pillar`)
- `:73–84` — `initialize pillarAttr : Lean.ParametricAttribute PillarEntry ← … name := `pillar, descr := "Tag a declaration with a Dao.Core pillar (P1..P4) and role (obstruction|construction)."` — MACHINE
- `:109–110` — `pillarEntryLt` (sort by declName) — MACHINE
- `:118–130` — `def formatPillarIndex : Lean.CoreM String` — output starts with the line `"[pillar]"`, then one line per entry `s!"{pillarIdLabel entry.pillar} {pillarRoleLabel entry.role} {entry.declName}"`, then `"[refines]"`, then `s!"{entry.declName} -> {entry.targetName}"` — MACHINE (format is asserted verbatim downstream)

Where the index is asserted:
- `formal/Dao/Core.lean:33–34` — docstring "the pillar/refines index is verified solely via `#guard_msgs in #eval Dao.Core.Meta.formatPillarIndex`" — MACHINE
- `formal/Dao/Core.lean:37–41` — `/-- info: "[pillar]\nP1 obstruction Dao.Core.AdaptiveHorizons.adaptiveArchitectureNotEntailsNormativeWay\n…" -/ #guard_msgs in #eval Dao.Core.Meta.formatPillarIndex` — MACHINE. **Exact-string snapshot** of the whole Core index: 101 `[pillar]` lines (P1 53 = 36 obstruction + 17 construction; P2 22 = 6 + 16; P3 13 = 7 + 6; P4 13 = 3 + 10) and 59 `[refines]` lines. Any change to a Core tag, to the label strings, to the header lines, or to the format breaks `lake build Dao.Core`.
- `formal/Dao/Analysis.lean`, `formal/Dao/Learning.lean`, `formal/Dao/Alignment.lean` — no index assertion (barrel imports + docstring only).
- `formal/Dao/Test/Axioms.lean:8` — "# Black-Box Axiom, Purity & Pillar Audit (`Dao.Test.Axioms`)" — ORGANISER; `:38–41` — "3. `run_cmd` verification of `Dao.Core.Meta.formatPillarIndex` asserting non-empty `[pillar]` (`P1`–`P4`) and `[refines]` output, including full coverage of `Dao.Analysis.*`, `Dao.Learning.*`, and `Dao.Alignment.*` entries…" — MACHINE
- `formal/Dao/Test/Axioms.lean:1551–1645` (`/-! ## 6. `Dao.Core.Meta.formatPillarIndex` Coverage Verification -/`, one `run_cmd`) — MACHINE. What it requires:
  - `:1556–1557` `pillarLines` = lines with `l.startsWith "P1 " || … "P4 "`; `:1558` `refinesLines` = lines with exactly one `" -> "`.
  - `:1559–1562` a line equal to `"[pillar]"` and a line equal to `"[refines]"` must exist.
  - `:1563–1565` `for p in ["P1 ", "P2 ", "P3 ", "P4 "]` — at least one line starts with each, else `"formatPillarIndex missing coverage for pillar {p}"`.
  - `:1566–1569` neither section empty.
  - `:1570–1582` every one of 8 prefixes `"Dao.Analysis.Operational."`, `"…Probability."`, `"…Dynamics."`, `"…Synthesis."`, `"…QuantitativeLift."`, `"…RationalStochasticSlice."`, `"…QuantumExactSlice."`, `"…RationalIntervalSlice."` occurs in some `[pillar]` line.
  - `:1583–1599` same for 12 domain prefixes `"Dao.Learning.RelationalGenesis."` … `"Dao.Learning.CompressionBridge."`, `"Dao.Alignment.CoAlignment."` … `"Dao.Alignment.Refinement."`.
  - `:1600–1644` required `[refines]` targets: 7 for `Dao.Analysis.*` (e.g. `Dao.Core.Persistence.kernelIffGfp`), 11 for `Dao.Learning.*`, 12 for `Dao.Alignment.*` (pillar-independent, but they live in the same index and the same run_cmd).
  - `:1645` logs "verified: {n} [pillar] entries, {m} [refines] entries" (no fixed count asserted).
  - So: removing all `@[pillar]` tags from any one of those 20 modules, or dropping any one P-label everywhere, fails `lake test`.

`@[pillar …]` attribute count (real attributes, not docstring copies) — **208 total** (Core 101, Analysis 36, Learning 41, Alignment 30); by role over all modules: see per module:

| Module | tags | | Module | tags |
|---|---|---|---|---|
| Core/AdaptiveHorizons | 14 | | Analysis/Operational | 7 |
| Core/ImpermanentBecoming | 14 | | Analysis/Dynamics | 6 |
| Core/IntersubjectiveField | 13 | | Analysis/QuantumExactSlice | 5 |
| Core/AttentionAndCompression | 12 | | Analysis/Synthesis | 5 |
| Core/CompoundDynamics | 9 | | Analysis/Probability | 4 |
| Core/CausalCompression | 6 | | Analysis/RationalStochasticSlice | 4 |
| Core/ScaleUnit | 6 | | Analysis/QuantitativeLift | 3 |
| Core/CausalPosetAndFeedback | 5 | | Analysis/RationalIntervalSlice | 2 |
| Core/CoproductAndCovering | 3 | | Learning/MultiEigenvalueEoS | 10 |
| Core/GroupFactorization | 3 | | Learning/RelationalGenesis | 8 |
| Core/Openness | 3 | | Learning/CompressionBridge | 7 |
| Core/Boundaries | 2 | | Learning/AttentionAndICL | 5 |
| Core/Composition | 2 | | Learning/ResidualAndNorm | 4 |
| Core/DifferentialRing | 2 | | Learning/SuperpositionAndLoRA | 4 |
| Core/Observation | 2 | | Learning/CompressionAndGrokking | 3 |
| Core/Persistence | 2 | | Alignment/CoGovernance | 8 |
| Core/SurgicalIntervention | 2 | | Alignment/CoAlignment | 7 |
| Core/SituationOperator | 1 | | Alignment/Mechanistic | 6 |
| Core/Arithmetic, Unfolding, Witnesses | 0 | | Alignment/ReflectiveAgency | 5 |
| | | | Alignment/Refinement | 4 |

(The Core sum, 101, equals the `[pillar]` lines in the `Core.lean` snapshot; 208 equals REVIEW-2026-12-11's reading.)

- `formal/layers.toml:13` — `allow_lean_import_in = ["Dao.Core.Meta"]` — MACHINE (the only Core module allowed to `import Lean`; `check_architecture.py:554` enforces it). Moves only if Meta is renamed or split.

### 2c. Declaration names that encode the thesis
- `Dao.Core.Meta.PillarId` (`.p1`…`.p4`), `PillarRole`, `PillarEntry`, `pillarIdLabel`, `pillarRoleLabel`, `parsePillarId`, `parsePillarRole`, `pillarAttr`, `pillarEntryLt`, `formatPillarIndex`; attribute keyword `pillar` (`Meta.lean:17–130`) — NAME ×10
- `Dao.Core.ScaleUnit.brokenPillarOneWeb` (`:1451`), `brokenPillarTwoWeb` (`:1507`), `brokenPillarThreeWeb` (`:1564`), `pillarOneSplitDefeatsMacroZi` (`:1475`), `pillarTwoDrainDefeatsMacroZi` (`:1537`), `pillarThreeTwistDefeatsMacroZi` (`:1589`) — NAME ×6 (cited by name from `docs/ONTOLOGY-100.zh.md:270` with line numbers, and from several design docs; not in the anchor registry, not spot-checked by `Axioms.lean`)
- `Dao.Core.SituationOperator.SeedLawTag.l1GuanMang | l2CunHao | l3HeZu | l4ZhanKai` (`:880–884`), `ParentLawEntry.pillar : String` (`:894`), `seedParentLawCatalog` with `pillar := "P1"…"P4"`, `"P1+P2"`, `"FW1+FW2"` and `status := .proven0AxLaw` (`:900–911`), `seedLawWire` → `"LAW_P1_GUAN_MANG"`, `"LAW_P2_CUN_HAO"`, `"LAW_P3_HE_ZU"`, `"LAW_P4_ZHAN_KAI"` (`:1475–1481`) — NAME ×6 + MACHINE (wire strings are gated, see §3)
- `Dao.Test.Axioms` local `pillarLines` (`:1556`) — NAME
- Outside `formal/`: `wen/proofs/SeedMachineSoundness.lean` — `meta3_four_pillar_soundness` (`:1835`), `P1Coherent`…`P4Obstructed` (`:545–596`), `IsSystemReasonable := P1Coherent … ∧ … P4Coherent` — see §4.
- Not found: no `fourPillar*` / `FourPillar*` identifier in `formal/Dao`.

---

## 3. Scripts, configs and gates

- `formal/scripts/verify_sitop_wire_parity.py:15–26` — `EXPECTED_WIRE_FUNCTIONS` includes `"seedLawWire"`; `:354–359` — `if law_ids != expected_seed_laws: errors.append("parent_laws_v1.json seed law IDs mismatch vs Lean seedLawWire: …")`; `:454–455` — every `expected_matched_laws` item in the golden file must be in `seedLawWire`. — MACHINE: ties Lean `seedLawWire` (`LAW_P1_GUAN_MANG` …) to `wen/spec/parent_laws_v1.json` law ids and to `wen/spec/wenli_sitop_golden_v1.json`.
- `.github/workflows/ci.yml:30` — `python3 -B -O formal/scripts/check_architecture.py`; `:31–35` — "Check Lean Wire <-> SitOp JSON spec parity (26/26 vectors, EXACT_LEAN=0)" runs `verify_sitop_wire_parity.py` — MACHINE (job `formal-arch`). No pillar string in the workflow itself; no `lake test` in CI.
- `wen/scripts/cutover_verify.py:622–649` — `--static-only` runs `check_architecture.py`, `verify_sitop_wire_parity.py`, `check_anchor_registry.py`; `:422–433` — "Canonical entry docs (README.md, THEWAY.md, all docs/**/*.md, all mirror/**/*.md, wen/web/README.md, wen/LANGUAGE.md): ANY broken relative link is a hard FAIL." — MACHINE (renaming `docs/papers/how-four-pillars-emerged-from-change/` or moving `formal/README.md §3` anchors breaks links). `:64` `V1P[1-4]` in `BANNED_CODENAME_RE` is a codename, not a pillar.
- `formal/scripts/check_anchor_registry.py:1–30` — every Lean name cited by `wen/` and `docs/papers/*/citations.json` must resolve against `formal/Dao/**/*.lean` + `wen/proofs/*.lean`; `--write-registry` regenerates `wen/spec/lean_anchor_registry.json` — MACHINE only on renames. Today no pillar-named Lean declaration is in the registry; the four-pillar paper's citations use legacy `Becoming`/`RelationalNecessity`/`UnificationFrontiers` names, so they are not resolved by this gate. Anchors under the pillar-named home modules (`Dao.Core.Observation.*` 7, `Persistence` 4, `Openness` 5, `Composition` 2, `Unfolding` 1) break only if modules are renamed.
- `formal/scripts/check_architecture.py:26–29,319–334` — THEWAY.md firewall (no `.lean`, `Dao.`/`Becoming.`, ```lean, `#print axioms`); `:554` Meta's `import Lean` exception — MACHINE only if a rewrite puts Lean names into THEWAY or moves Meta. No pillar regex, no heading check.
- `formal/layers.toml:13` — see §2b.
- `formal/scripts/test_check_anchor_registry.py` — no pillar dependency (`:280` cites `wideningRefinesSeparates`).
- `wen/scripts/*.py` — 0 pillar references (cutover_verify only as above).
- `mirror/span_verifier.py:22` — "concise parent-law (`观盲 / 存耗 / 合阻 / 展开 / 缝环 / 验界`) cues"; `:2197–2242` six entries `"law_zh": "观盲"`, `"cue_en": "Law·观盲 (Proxy-Blindness)…"`, 存耗, 合阻 … — ORGANISER; `mirror/cards.py:540–541` renders `理·{law_zh}` — MACHINE (UI text; no mirror test asserts these strings).
- Wen gates: see §4 and the break list (i).

---

## 4. The Wen side (Lean-facing names)

Three senses of "pillar" in wen: (i) the thesis P1 观盲 / P2 存耗 / P3 合阻 / P4 展开; (ii) tier-6 `柱…`/`pillar_*` spine defs (one per S1 law, not P1–P4); (iii) 三柱 of macro-Zi emergence (闭蕴/留存/环贯) and the UI key `LIVING_SEED_DISTILLED.pillars` (four theme cards). Most pillar-attached Wen anchors point at legacy `Becoming.Kernel.*`; only `compression_tree_v1.json`, `compound_dynamics_v1.json`, `lean_anchor_registry.json` and `wen4_workbench.mjs` cite `Dao.Core.*`. Several tests already point at missing paths (`wen/wen-li/`, `wen/wen-becoming/`, `wen/wen-ideal/`, `wen/wen-core/素序.wen` now live under `wen/history/wen3-archive/`).

- **`wen/spec/parent_laws_v1.json`** (27 hits) — `:5` "Seeded with the 6 proven 0-axiom laws (观盲 / 存耗 / 合阻 / 展开 / 缝环 / 验界)…" STATUS; `:20–24` `"id": "LAW_P1_GUAN_MANG"`, `"name_zh": "一观盲 · 投影裂纤与闭证不可判"`, `"pillar": "P1"` (same at `:96–100` LAW_P2_CUN_HAO "二存耗", `:174–178` LAW_P3_HE_ZU "三合阻", `:253–257` LAW_P4_ZHAN_KAI "四展开"; `:331` `"pillar": "P1+P2"`, `:412` `"FW1+FW2"`) — NAME + ORGANISER; `lean_anchors` → `Becoming.Kernel.Modal.agree_refutes_closed_cert`, `…Diagonal.gap_unsaid`, `Becoming.OpenOntology` (legacy); `wen_anchors` → archived `wen/wen-li/文理四律.wen::…` (stale). MACHINE: law ids = Lean `seedLawWire` (parity gate); `cgg/daoli-cgg/src/sitop_ref.rs:1758,1771` matches `"LAW_P2_CUN_HAO"`, `"LAW_P1_GUAN_MANG"`; loaded by `web/copy_wasm.mjs:199`, `web/living_worker_ops.mjs:190`, `web/living_workbench.mjs:947`, `scripts/sitop_cli.mjs:253–258`, `tests/test_wen_sitop_wasm.mjs:315` (asserts verdicts). The `"pillar"` field itself is read by no code. Tally T0 S2 O6 M4 N4.
- **`wen/spec/wen_atoms.json`** (38) and **`wen/spec/daoli_lexicon.json`** (same pillar lines) — `:709` `"glyph": "观", "pillar_or_gate": "P1.Observe"` (also 使 P1.Intervene, 储 P2.Storage, 耗 P2.Draw, 补 P2.Supply, 合 P3.Glue, 化 P4.Transform, 展 P4.Unfold) — ORGANISER ×8 each; `:1081` `"word": "盲", "kind": "pillar_p1_macro"` (存 `pillar_p2_macro`, 阻/和 `pillar_p3_macro`, anchors `Becoming.Kernel.*`) — NAME ×4 each. MACHINE: `crates/daoli-spec/build.rs:116–136` SHA-256-stamps both files (and `compression_macros.json`); any edit panics "daoli-spec drift detected … Run `python3 -B -O tools/daoli_spec_gen.py --write`" and that generator is not in the repo.
- **`wen/spec/compression_macros.json`** (8) — `:3` "P1-P4 high-compression zero-TCB combinator macros…" ORGANISER; six `"pillar"` fields (Box "P1/P2", Closed "P1/P2", FiberSplit "P1", ObsBlind "P1" with `"wen": "观盲"`, Gfp "P2/P3", NotEntails "P1/P4") — ORGANISER. MACHINE: generated into `crates/daoli-spec/src/macros_gen.rs:16–71` (`pillar: "P1/P2"`…) and `:87` (`"观盲" | "ObsBlind" => Some(CompressionMacroKind::ObsBlind)`); field `crates/daoli-spec/src/lib.rs:343 pub pillar: &'static str`; `crates/daoli-spec/tests/spec_tests.rs:62–65` asserts `COMPRESSION_MACROS.len() == 6` and `compression_macro_of("观盲") == Some(CompressionMacroKind::ObsBlind)`; `crates/daoli-goal/src/macros.rs:246` `"观盲" | "ObsBlind" => 3`. (Here 观盲 is a surface macro keyword.) SHA-stamped as above.
- **`wen/spec/compression_tree_v1.json`** — `:45` `"zh_name": "四律母结构与二不推", "en_name": "Four Laws Mother Structures & Two Firewalls"` (tier 2) — ORGANISER/THESIS-wording; tier-2 nodes carry `"epistemic_status": "[模内已证]"` — STATUS ×7 (per-law, not the unity claim). Node → Lean: C2-UNFOLD → `Dao.Core.Unfolding.Process`, `Dao.Core.Observation.Box`, `.Closed`; C2-HORIZON → `Dao.Core.Observation.agreeRefutesClosedCert`, `.wideningRefinesSeparates`, `.realizedQuotientExistsIff`; C2-PERSIST → `Dao.Core.Persistence.neutralPairGfpViability`, `.lateMarginBreach`, `Dao.Core.ScaleUnit.ziDiscreteUnfedExhausts`; C2-COVER → `Dao.Core.CoproductAndCovering.globalGlueIffCompatCocone`, `.coverTwistHolonomyRefutesGlue`, `Dao.Core.Composition.totalRefutesCrossedRelations`, `.natPigeonholeBounded`; C2-OPEN → `Dao.Core.Openness.gapUnsaid`, `.Unfolds.neverReturns`, `.endogenousSigmaGenesis`; C2-FIREWALL → `Dao.Core.Boundaries.*`; C2-SURGERY → `Dao.Core.SurgicalIntervention.*`. `:448` C3-ZI "Zi (P1-P4 self-endofunctor & 3-scale composition)", `:453` "ziComposeEmergesMacroZi (P1-P3 涌现同类型大子)", `:540` C4-DBLIND "内盲（P4 对角线壁 + 有界耗散）" — ORGANISER. MACHINE: `crates/daoli-wen-core/tests/bootstrap_gates.rs:20–47` asserts the exact contract-id list (C1-LOGIC … C2-UNFOLD, C2-HORIZON, C2-PERSIST, C2-SURGERY, C2-COVER, C2-OPEN, C2-FIREWALL …) and `:1048+` mdl_stats freshness; `spec/verify_compression_tree.py:158–162` checks tiers only.
- **`wen/spec/wen4_canon_05.json`** — `:711–727` `"three_mother_genera"`: "因果过程与梳基母属", "纤维态-效对偶与余归纳标尺母属", `"genus_id": "III_irreducible_four_wall_grading", "name": "外部不可约四壁分格母属"` — THESIS (3 mother genera) + NAME ×3; `:729–733` `"four_orthogonal_accounts"` ΔΦ/Δ信/Δ变/Δ子 — ORGANISER. MACHINE: `spec/verify_wen4_spec.py:312–326` `require(set(genera_members) == (set(l0_glyphs) | set(walls)), "three_mother_genera must cover L0 (16) U Four-Wall+Eff cleanly")` and `require(accounts == ["ΔΦ", "Δ信", "Δ变", "Δ子"], …)`.
- **`wen/spec/kangxi_214_operators.json`** — `:6629/6646/6663/6680` `"canon_group": "四律"` on 境/衡/迭/格 ("律 1 总纲 · 商化观察窗口…" …) — ORGANISER ×4(+2). Note: 境·衡·**迭**·格 here and in docs vs 境·衡·**极**·格 in `wen4-li/文理四律.wen4`. Read by no code (`tests/test_wen4_workbench.mjs:454` asserts only `canon_05_anatomy.length == 91`).
- **`wen/spec/compound_dynamics_v1.json`** — `:245` `"pillar_tags": ["P1 obstruction", "P1 construction"]` on RST-01 with `lean_module: "Dao.Core.CompoundDynamics"` (`monadicShiftCollision`, `binaryKernelIntersectionSeparates`); RST-02…05 similar (`conflictReprojectionSpawnsAxis` "P4 construction") — ORGANISER ×5; read by no code.
- **`wen/spec/wenli_sitop_golden_v1.json`** — `:1669` "（共归母律 · 一观盲）" / "(Co-Instantiates P1 Law)", `:2020` "（共归母律 · 三合阻）" — ORGANISER ×2; `expected_matched_laws: ["LAW_P2_CUN_HAO","LAW_P1_GUAN_MANG"]` ×5 — MACHINE (parity gate `:454`, `web/living_worker_ops.mjs:277`, `web/living_workbench.mjs:961`).
- **`wen/spec/wenli_naming_tree.json:3`** "0阶 境·衡·迭·格 + 表/里 …" — ORGANISER; **`slot_fiber_atlas.json:1110`** `"example_zh": "引 文理四律;"` — NAME; **`lean_anchor_registry.json`** — 0 pillar hits (253 anchors; see §3).
- **`wen/wen-core/01_c1_four_laws.wenc:2`** — "; Tier 2 Four Laws (C1): P1 (境/蕴/裂蕴) · P2 (动/守耗) · P3 (覆/反排序) · P4 (展/二不推)" — ORGANISER; this header is the P→contract map: P1 → C2-HORIZON (`Dao.Core.Observation`); P2 → C2-UNFOLD + C2-PERSIST (`Unfolding`/`Observation`/`Persistence`); P3 → C2-COVER (`CoproductAndCovering`/`Composition`); P4 → C2-OPEN + C2-FIREWALL (`Openness`/`Boundaries`). File name `include_str!`-ed in `crates/daoli-wen-core/tests/bootstrap_gates.rs:54`, `src/bin/wen_core_dump.rs:30`, `crates/daoli-wen-referee/tests/native_corpus_e2e.rs:26`; cited in `compression_tree_v1.json:248,272` — MACHINE + NAME.
- **`wen/wen-native/01_c1_four_laws.wenz`** — `:2` same header; `:10` `(子 C1-OBS-P1|"境契"|"C1-OBS-P1"`, `:323` `C1-DISS-P2|"动契"`, `:697` `C1-COVER-P3|"覆契"`, `:893` `C1-OPEN-P4|"展契"` — NAME ×4; MACHINE: `crates/daoli-wen-skin/tests/skin_gates.rs:61` `assert_eq!(units.len(), 13, "Zi units")` (merging/splitting the pillar units breaks it; ids not asserted).
- **`wen/wen-core/03_c3_compression_and_iso.wenc`** (42) + **`wen/wen-core/skin_map.json`** (39) — sense (ii): `:2674` "; --- 7. Tier-6 spine: one statement def per pillar, then the master conjunction ---", 39 defs like `(立定 柱闭蕴破证|pillar_agree_refutes_closed_cert …)`, `柱展隙|pillar_lawvere_gap_unsaid`, master `全脊总契|tier6_full_spine_master` (`:3037`); `skin_map.json:562–600` zh↔en pairs `{"zh": "柱闭蕴破证", "en": "pillar_agree_refutes_closed_cert"}` — NAME ≈78 + MACHINE (bootstrap_gates MDL totals; skin bijection).
- **`wen/wen4-li/文理四律.wen4`** — `:1` "辞曰「文理四律正本：以境、衡、极、格四律统摄十六纯原子与三大母属…收七子微核与四柱…」" THESIS; `:17–33` `立型曰三母属` / `立律曰十六纯原子完备归三属` THESIS + NAME; `:187` "…观盲、存耗、合阻、展开四柱尽收于境、衡、极、格。" THESIS; `:209–210` `立律曰文理收四柱总律：…则四律完备统摄四柱与十六纯原子。` with "证：…逐项合证四柱尽归四律统摄。毕。" THESIS + STATUS. MACHINE: `wen4-li/verify_wen4_port.py:18–19` `EXPECTED_WEN4_LI` lists `"文理四律.wen4"`; `crates/daoli-wen4-elab/tests/statement_fidelity_tests.rs:185–200` reads it and asserts on `闭蕴与裂蕴互斥` (its comment: "`文理四律` is written over undeclared relational vocabulary; its statements keep the skeleton").
- **`wen/wen4-li/文理子蕴.wen4:125`** — "立律曰三柱俱全涌现且缺一必败：…柱一闭蕴、柱二留存、柱三环贯…" — THESIS (三柱缺一必败, mirrors `ziComposeEmergesMacroZi` + the three countermodels) + NAME.
- **`wen/wen4-li/文理施域.wen4:125`** "合证六案皆合四律…" — ORGANISER.
- **`wen/wen4-seed-spec/种机五律.wen4`** — `:35` "立定域曰四柱态，具柱一闭蕴、柱二存耗、柱三环贯、柱四展开皆属然否。"; `:36–37` `系统合理` = AND of four, `系统不合理` = OR of failures; `:39` `立律曰元律三四柱健全与合理不合理互斥` — THESIS (definitional) + STATUS + NAME ×3; listed in `verify_wen4_port.py` `EXPECTED_WEN4_SEED_SPEC`. (Here P1 = 闭蕴, P3 = 环贯 — differs from 观盲/合阻 elsewhere.)
- **`wen/wen4-meta/全息轨迹完备.wen4:93`**, **`wen/wen4-seed-spec/开放施域机.wen4:44`** — "十六纯原子" — ORGANISER ×2. `wen4-compiler`, `wen4-kernel`: 0 pillar hits (≈60 numeric 十六/十四 ignored).
- **`wen/proofs/SeedMachineSoundness.lean`** — `:36` "`meta3_four_pillar_soundness`: `P1–P4` soundness and mutual exclusion…"; `:477` "### 0.6 `格`, Four-Pillar `理` (`P1–P4`)…"; `:545–596` `def P1Coherent`, `P1Obstructed`, … `P4Obstructed`, `def IsSystemReasonable … := P1Coherent … ∧ … ∧ P4Coherent …`, `IsSystemUnreasonable`; `:1777` "Four-pillar `P1–P4` semantic interpretation…" (`ReasonInterp` fields `p1FromLedger`, `p3FromAtlas` …); `:1835` `theorem meta3_four_pillar_soundness` ("`0` axioms") — THESIS (definitional) 1, STATUS 1, ORGANISER 3, NAME ≈12. MACHINE: module is an anchor root (`formal/scripts/check_anchor_registry.py:53`); only `SeedMachineSoundness.FocusStack` is registered; `meta3_four_pillar_soundness` is cited by `docs/design/wen-bootstrapping-seed-design/*.md` and `docs/ONTOLOGY-100.zh.md:248` (row on this file).
- **`wen/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md`** — `:208` "### WEN7：四柱九域生成元压缩核心（`Four-Pillar Generative Core`…）" ORGANISER; `:210` "…收束为「**1 共享基底 + 4 不可约母柱 + 1 四柱总纲 + 8 领域导出折叠**」…" THESIS; `:212` "零重复共享基底与四柱母核…" ORGANISER (dead link `一观盲.wen`); `:226` "将表层与内核进一步提纯为**四律（`境·衡·迭·格`）× 双面（`表/里`）**" THESIS; `:233` "**零重复四柱生成核**：…+ `45` 不可约母律 +…" THESIS + STATUS (links non-existent `wen-core/素序.wen`); `:202` "M2a（`验界.wen` + `观盲.wen`）…`81/81`（100%）" STATUS.
- **`wen/README.md:46`** — "Pure bracketless 4-law core (`6`)…" — ORGANISER.
- **`wen/web/living_content.mjs`** — `:696–699` `FALLBACK_PARENT_LAWS`: `{ id: 'guan_mang', name_zh: '观盲', name_en: 'Observer Blindness' … }`, cun_hao 存耗, he_zu 合阻, zhan_kai 展开 "Open Unfolding" — NAME ×4 + ORGANISER; `matched_laws: ['存耗','观盲']` ×6 — MACHINE (rendered by `living_workbench.mjs:388`); `:630` "同属母律「观盲」…", `:633` "母律「观盲」可由两套独立内核不依赖隐藏公理复算…" — STATUS; `:709` "卷一 · 观盲律（为什么只看摘要必然失明）" — ORGANISER; `:858,:882` `pillars:` key (sense iii) consumed at `living_workbench.mjs:830 seed.pillars.map` — MACHINE (key only).
- **`wen/web/living_workbench.mjs`** — `:363–366` `观盲: 'Observer Blindness', 存耗: 'Reserve Drain', 合阻: …, 展开: 'Open Unfolding'`; `:376–381` `if (zh.includes('观盲') || id.includes('BLIND')) return lawEnFallback.L1;` … L4 — MACHINE (string matching); `:387`, `:1056–1057` "命中的已证母律（不依赖隐藏公理）", "查看六条已证母律" / "View 6 Proven Parent Laws" — STATUS ×2.
- **`wen/web/wen4_workbench.mjs`** — `:94–95` `sig: '…P3 覆验)'`, `anchor: 'Dao.Core.Openness.OpenDimExtension'`; `:1788,:1791` 'P3 覆验环贯 (全局粘合升理 S1)' — ORGANISER ×4.
- **`wen/web/examples.mjs:383–384`** — `'水能载舟，亦能覆舟 · 同体双极裂 (P1 观与盲)'`, `'竭泽而渔… · 耗竭无补 (P2 存与耗)'` (preset labels used as object keys) — ORGANISER ×2.
- **`wen/web/living_worker_ops.mjs:557`** "…存耗器 3 步击穿…" — ORGANISER; **`wen/web/README.md:41`** "Inspect the six open, data-driven parent laws (`观盲`, `存耗`, `合阻`, `展开`, `缝环`, `验界`)…" — ORGANISER.
- **`wen/cgg/daoli-cgg/src/wenli_abduce.rs:1584,1624,1679,1688`** — `note: String::from("P1 观与盲: 同载体双支分裂 (FiberSplit -> QueV)")`, "P2 存与耗: …" — ORGANISER ×4 (runtime strings, unasserted); **`sitop_sketch.rs:1295,1341`** "观测裂纤草图 [S2]（对应母律：观盲）", "（对应母律：合阻）" — ORGANISER ×2; **`sitop_ref.rs:1758,1771`** law ids — MACHINE.
- **`wen/crates/daoli-wen4-elab/src/elab.rs:3268`**, **`daoli-seed/src/ops/mod.rs:2064`**, **`daoli-kernel-v2/src/env.rs:1299`** — "P3 cover check" / "P3 覆验" — ORGANISER ×3 (tests assert 覆验环贯/环戾, not "P3").
- **Wen tests naming pillar files/strings** — `crates/daoli-elab/tests/slot_dispatch_suite.rs:315–346` `include_str!("../../../wen-li/文理四律.wen")`, `文理合阻.wen`, module keys `"文理四律"`, `"文理合阻"`; `crates/daoli-elab/tests/core7_print_suite.rs:77` `include_str!("../../../wen-li/文理四律.wen")`; `crates/daoli-goal/tests/g_atk_suite.rs:892–895` `("观盲简篇", include_str!("../../../wen-ideal/篇章/观盲简篇.wen"))` + 存耗/合阻/展开简篇; `crates/daoli-elab/tests/elab_suite.rs:1200,1210` source `律 观盲正反 曰 … 观盲 r p c u1 u2`, `.expect("all P1-P4 macros + ≠ + 拆/立/推/反")`; `crates/daoli-goal/tests/g_atk_suite.rs:535` `观盲 r p p` — MACHINE ×5 (three already point at missing paths).
- **`wen/tests/run_all.mjs:913,962,1071`** — stage labels "24f. WEN6 M2b Becoming 4-pillar + Viability…", "24m. WEN7 Four-Pillar Generative Core & 220-bridge…", "25f. WEN7 Four-Pillar Generative Core + 13 WenCoreEquiv…" — ORGANISER ×3 (they invoke missing `wen-becoming/verify_m2b.py`, `wen-core/verify_wen_core.py`).
- **`wen/tests/test_wen8_ideal_omission.mjs:170–175`** — iterates `['观盲简篇','ModalIdealExport'], ['存耗简篇','PersistenceIdealExport'], ['合阻简篇','GluingIdealExport'], ['展开简篇','DiagonalIdealExport']`, asserts `j.ok === true` — MACHINE (stale paths); **`test_wen6_w2_compress.mjs:8,432`** `new URL('../wen-becoming/观盲.wen'…)`, `assert.ok(rootIdx > 0, '观盲.wen root anchor present')` — MACHINE (stale); **`test_wen6_m1_unify_front.mjs:134,151,171–172`** "P1-P4 macros (all 6)", `观盲正反`, "PASS M1-2: … all 6 P1-P4 macros" — MACHINE; **`test_web_ide_living_v1.mjs:364`** `assert.doesNotMatch(t3, /四堵真机硬墙|二级元捕获|\(境·衡·迭·格\)|Formal v1\.0 Freeze|formal\/Dao\.\*/);` — MACHINE (negative: the seed screen must not show "(境·衡·迭·格)"); **`test_wen_sitop_wasm.mjs:315–463`** — feeds `parent_laws_v1.json` laws to op 4, asserts verdicts and badges — MACHINE (indirect).
- **`wen/examples/wen_living_canon/06_wenli_self_statement.wen:1,5`** — "《文理八阶自述篇》—— 境·衡·迭·格四律与表里投影…", "文理极核：境衡迭格四律…" — THESIS + ORGANISER.
- **`wen/history/**`** (wen3-archive) — 33 of 157 files hit the pillar terms (wen-li 文理四律.wen / 文理合阻.wen, wen-becoming 观盲.wen / 合阻.wen, wen-ideal 篇章, WenCoreEquiv `P1ModalEquiv.lean` / `P2PersistenceEquiv.lean` / `P3GluingEquiv.lean` / `P4DiagonalEquiv.lean`…). Archive: not itemised, not to rewrite.

Wen per-file tally: see the "wen/**" row in the summary (≈13 / 17 / 93 / 32 / 122).

---

## 5. Related counts and slogans (same pass)

- **"14 pure atoms" / 14 枚 / 十四原子** — `formal/README.md:53`; `docs/README.md:14`; `docs/ONTOLOGY-100.zh.md:20,26,39,41,43,51,174,181,193,213,258`; `docs/design/dao-ontology-100/01:1,13`, `04:146,148,156,196,202`, `04b:212`, `04c:12`; `deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md:14,216` ("14+2"); `radical-operator-compendium/RADICAL-OPERATOR-SYSTEM.zh.md:8,861`; `wen4-master-plan/05:157`; `wenli-ultimate-form/ULTIMATE-FORM.zh.md:184,209`. The live Wen canon says **16** (`ONTOLOGY-100.zh.md:213` itself says 14 → 16; `wen4-li/文理四律.wen4:1,17–33` "十六纯原子"; `wen4-meta/全息轨迹完备.wen4:93`; `wen4-seed-spec/开放施域机.wen4:44`; `verify_wen4_spec.py` "L0 (16)"; wen-bootstrapping docs "16 元"). "14 atoms" does not occur in `wen/`.
- **"four laws" / 四律 / 境·衡·迭·格 as proved** — `docs/ONTOLOGY-100.zh.md:8,16,30 ([模内已证]),234`; `docs/README.md:14`; `docs/BREAKTHROUGH*.md:16`; `dao-ontology-100/02:21` "`[proved]`", `01:58` "`[argued]`", `04:17,196`; `wenli-4-plus-k-study/REPORT.zh.md:253` "`[proved]` / `[tested]`"; `wenli-ultimate-form:65,73,91`; `wen/wen4-li/文理四律.wen4:209–210` ("证：…毕。"); `wen/spec/compression_tree_v1.json:45` + tier-2 `[模内已证]`; `wen/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md:226`; `wen/examples/…/06_wenli_self_statement.wen:1`; AGENTS.md:23. The third law is written **迭** in docs/specs and **极** in `文理四律.wen4`.
- **"3 irreducible mother genera" / 3 个不可约母结构(属)** — `docs/BREAKTHROUGH.md:16,51,53,80,90`; `docs/BREAKTHROUGH.zh.md:16,51,53,80,90`; `deep-comb-probe/03:55,61,85,89–95`, `04:54`, `DEEP-COMB-SYNTHESIS.zh.md:19,132,147,149`; `wen4-master-plan/WEN4-MASTER-PLAN.zh.md:60,455`; `dao-ontology-100/04c:95`; `wen/spec/wen4_canon_05.json:711–727` (gated by `verify_wen4_spec.py:312–326`); `wen/wen4-li/文理四律.wen4:17–33` (三母属). Sister "irreducible" counts: "`3+1` 底核" (`docs/design/README.md:20`, `wen-compression-tree/BLUEPRINT.zh.md:3,42,57,93,110,117`); "three irreducible primitives" (`unified-theory…/paper-en.md:35`); "45 不可约母律" (`WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md:233`); "4 不可约母柱" (same file `:210`).
- **四条正交母柱 / Four Orthogonal Pillars / orthogonal constructive dual** — `docs/KERNEL.zh.md:28`, `docs/KERNEL.md:26`; `KERNEL.md:24,47,48`, `KERNEL.zh.md:26,48,49`; `docs/papers/how-four-pillars…/paper.json:15`, `paper-en.md:10,18,106`, `paper-zh.md:18,96,122`; `wenli-4-plus-k-study/01:45` ("四条正交不变量轴"); `wen-bootstrapping/01:26,48,50` ("4×4 正交基底"); `wen/spec/wen4_canon_05.json:729–733` `four_orthogonal_accounts` (gated).
- **必然涌现 / necessarily emerges** — `docs/BREAKTHROUGH.zh.md:33` ("就必然长出来"), `:35` ("必然涌现出下面四根不可省的“元”柱"), `:28`; `docs/BREAKTHROUGH.md:28` ("What Necessarily Emerges"); `docs/papers/how-four-pillars…/README.md:13`, `paper-zh.md:1,120,122`, `paper-en.md:1,106`; `dao-ontology-100/02:187` ("则必涌现持存之大 `子`"). (`operator-fiber-full-picture/02:31,35`, `05:16,126` use 必然涌现 for macro operators — unrelated.)
- **三柱缺一必败 / each pillar essential** — `docs/ONTOLOGY-100.zh.md:105,131,246`; `formal/Dao/Core/ScaleUnit.lean:54–55`; `dao-ontology-100/02:80,187`, `04:104`; `wen/wen4-li/文理子蕴.wen4:125`; four-pillar paper `paper-zh.md:16,113`, `paper-en.md:15–16` (five "pillar-minimality witnesses"), `citations.json:385–429`.
- **100% 收束 / 100% map** — `docs/ONTOLOGY-100.zh.md:1,3,196,213`; `docs/README.md:14`; `docs/BREAKTHROUGH.zh.md:80`, `docs/BREAKTHROUGH.md:80` ("100% map"); `docs/design/README.md:12`; `dao-ontology-100/04:196`; `wen/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md:202` ("81/81（100%）", a test figure). The file name `ONTOLOGY-100.zh.md` itself carries it (linked from AGENTS.md, README files, KERNEL, formal/README).
- **"no fifth axis" / 第五轴** — `docs/ONTOLOGY-100.zh.md:11,16,120,234`; `dao-ontology-100/01:13,58`, `02:15,21,180`, `04:17`; four-pillar paper falsifiers `paper-zh.md:196`, `paper-en.md:161–163` ("A fifth irreducible axis"). Same claim as "four irreducible", stated about the laws.

---

## (i) Changes that break a gate or test unless the gate changes in the same commit

1. **`formal/Dao/Core.lean:37–41`** — exact `#guard_msgs` snapshot of `formatPillarIndex` (101 `[pillar]` + 59 `[refines]` lines). Any change to a `Dao.Core.*` `@[pillar]` tag, the `"P1".."P4"` / role labels, the `[pillar]`/`[refines]` header lines or line format → `lake build Dao.Core` fails. (`docs/design/dao-ontology-100/04:94` already tells writers to update this snapshot.)
2. **`formal/Dao/Test/Axioms.lean:1551–1645`** — needs the `"[pillar]"` and `"[refines]"` lines, at least one line starting `"P1 "`, `"P2 "`, `"P3 "`, `"P4 "`, `[pillar]` coverage of 8 `Dao.Analysis.*` + 12 `Dao.Learning.*`/`Dao.Alignment.*` module prefixes, and 30 named `[refines]` targets → `lake test` fails if the tag scheme is renamed/dropped without editing this block.
3. **`formal/Dao/Core/Meta.lean`** — renaming `PillarId`, the attribute keyword `pillar`, or the accepted ids (`P1..P4`) makes all 208 attribute sites in 37 modules fail to elaborate; renaming/moving `Dao.Core.Meta` also needs `formal/layers.toml:13` (`allow_lean_import_in`) and the `Core.lean`/`Axioms.lean` call sites.
4. **`Dao.Core.SituationOperator.seedLawWire` (`LAW_P1_GUAN_MANG` … `LAW_P4_ZHAN_KAI`) ↔ `wen/spec/parent_laws_v1.json` law ids ↔ `wen/spec/wenli_sitop_golden_v1.json` `expected_matched_laws`** — `formal/scripts/verify_sitop_wire_parity.py:354–359,454–455`, run in CI (`.github/workflows/ci.yml:31–35`) and in `cutover_verify.py --static-only`. Also hard-coded in `wen/cgg/daoli-cgg/src/sitop_ref.rs:1758,1771` (and `tests/test_wen_sitop_wasm.mjs` verdicts).
5. **`wen/spec/wen_atoms.json`, `daoli_lexicon.json`, `compression_macros.json`** — any byte change trips the SHA stamp in `wen/crates/daoli-spec/build.rs:116–136` (panic; the named generator `tools/daoli_spec_gen.py` is absent, so stamps must be updated by hand); `compression_macros.json` is also mirrored in `src/macros_gen.rs` and asserted by `tests/spec_tests.rs:62–65` (6 macros; `观盲` → `ObsBlind`), with `观盲` used as macro keyword in `daoli-goal/src/macros.rs:246`, `elab_suite.rs:1200,1210`, `g_atk_suite.rs:535`, `tests/test_wen6_m1_unify_front.mjs`.
6. **`wen/spec/wen4_canon_05.json` `three_mother_genera` / `four_orthogonal_accounts`** — `wen/spec/verify_wen4_spec.py:312–326`.
7. **Compression-tree contract ids (C2-HORIZON, C2-PERSIST, C2-COVER, C2-OPEN, …) and the file `wen-core/01_c1_four_laws.wenc`** — `wen/crates/daoli-wen-core/tests/bootstrap_gates.rs:20–47,54,1048+` (also `wen_core_dump.rs:30`, `daoli-wen-referee/tests/native_corpus_e2e.rs:26`); the pillar Zi units in `wen-native/01_c1_four_laws.wenz` are counted by `daoli-wen-skin/tests/skin_gates.rs:61` (13 units).
8. **`wen/wen4-li/文理四律.wen4`, `wen/wen4-seed-spec/种机五律.wen4`** — listed by name in `wen/wen4-li/verify_wen4_port.py:18–19` (`EXPECTED_WEN4_LI`, `EXPECTED_WEN4_SEED_SPEC`); `文理四律.wen4` statements read by `crates/daoli-wen4-elab/tests/statement_fidelity_tests.rs:185–200`.
9. **UI string logic** — `wen/web/living_workbench.mjs:376–381` (`zh.includes('观盲')` … `'展开'`); `wen/tests/test_web_ide_living_v1.mjs:364` forbids "(境·衡·迭·格)" on the seed screen (a rewrite must not reintroduce it there).
10. **Links** — renaming `docs/papers/how-four-pillars-emerged-from-change/` breaks `README.md:84`, `docs/README.md:33` under `cutover_verify.py` (hard fail), plus `paper.json:6` `"directory"` and `verify_citations.py`; renaming `docs/ONTOLOGY-100.zh.md` breaks links in AGENTS.md, README files, KERNEL*, formal/README; changing `formal/README.md §3` heading breaks nothing mechanically (KERNEL cites "§3" in prose) but the `#L` line anchors in KERNEL/BREAKTHROUGH/formal/README go stale silently when Lean lines move (not gated).
11. **Renaming Lean declarations** (`pillarOneSplitDefeatsMacroZi`, `brokenPillar*Web`, `SeedLawTag.l1GuanMang`, …) — no gate today (not in the anchor registry, not in `Axioms.lean` spot checks), but `check_anchor_registry.py` will fail if any `wen/` or `docs/papers/*/citations.json` consumer cites a renamed `Dao.*` name; regenerate `wen/spec/lean_anchor_registry.json` in the same commit.
12. Already broken / stale independent of this change: Wen tests and stages pointing at `wen/wen-li/`, `wen/wen-ideal/`, `wen/wen-becoming/`, `wen/wen-core/素序.wen`, `wen-core/verify_wen_core.py` (`slot_dispatch_suite.rs`, `core7_print_suite.rs`, `g_atk_suite.rs:892–895`, `test_wen8_ideal_omission.mjs`, `test_wen6_w2_compress.mjs`, `run_all.mjs` 24f/24m/25f); `ONTOLOGY-100.zh.md:253` "`101` `[pillar]` / `44` `[refines]`" (now 208 / 109 measured).

## (ii) Not searched or not fully read

- `wen/history/**` (wen3-archive, 33 hit files) — counted, not itemised.
- `docs/design/formal-spine-review/**`, `docs/design/wen-unification/**` — skipped as instructed.
- Ignored build output: `formal/.lake/**` (oleans carry declaration names, regenerated), `wen/target`, `node_modules`, untracked `wen/web/dist/*` builds. The one tracked binary, `wen/web/dist/daoli_kernel_wasm.wasm`, contains no pillar/law strings (frozen SHA gate unaffected).
- Very large files grepped, not read whole: `wen/spec/daoli_lexicon.json`, `kangxi_214_operators.json` (both copies), `wen/web/wen4_workbench.mjs`, `docs/papers/how-four-pillars…/paper-*.md` (abstract/README level plus grep).
- Bare `展开`, `正交`, `十四/十六`, `收束` were classified only in pillar/four-law context (≈89 展开 and ≈74 正交 generic uses in `wen/`, many more in docs, ignored). Bare `P1`–`P4` in design docs outside pillar context may add a few ORGANISER lines.
- `archive/v1-final` and `refs/salvage/*` (read-only history) — not searched.
- Empirical frozen files: flagged frozen from their FREEZE-SPEC / preregistration notes; hash coverage of each PROTOCOL not re-verified.

## (iii) Count

About **1,010 tagged item-tags** (≈196 THESIS, ≈91 STATUS, ≈372 ORGANISER, ≈168 MACHINE, ≈187 NAME — an item with two tags counts twice), over roughly **120 files** (≈35 docs/papers/design prose files, 40 Lean files, 7 scripts/configs/workflows, ≈40 wen files). Exact for root/docs/formal/scripts (my reads); approximate (≈) for the papers, design and wen sections, where large ORGANISER blocks were counted from representative lines. The Lean `@[pillar]` attribute count, 208 (Core 101), is exact; the 122 docstring copies and ≈300 prose P-tags in Lean are rolled into one ORGANISER item per module.
