//! Live WASM32 behavioral trace tests and self-contained compiler bootstrap checks.
//!
//! 1. **Live 6-file `wen4-kernel/` behavioral witnesses**
//!    (`kernel_dropped_budget_and_depth_clauses_now_execute_in_live_wasm` and
//!    `kernel_universe_algebra_and_fiber_tightening_execute_live_in_wasm`): executes the
//!    unmodified 6-file `wen/wen4-kernel/` WASM freshly compiled from source in Node:
//!    - `核层阶.wen4`: full universe-level algebra (`核阶参作用域`, `阶参代换`, `采阶参集`, `采右阶极参`,
//!      `规整阶继`, `规整阶大`, `规整阶不逾`, `枝上求规整阶`, `判阶不逾` L125 live, `判阶相等`, `判阶常零`, `判阶可零`)
//!    - `核施域.wen4`: explicit-stack fiber tree budget check (`验纤树深度与遍访`), structural UTF-8
//!      equality (`判纤式逐字相等`), constructive tightening (`判纤式收紧` / `判纤式收紧内层`), and
//!      scope-header target matching (`核施域头吻合目标`)
//!    - `核项归约.wen4` (`弱首正规归约`, `推项之型`): step-budget enforcement (`已用步数 0 -> 1 -> 2` + `步数逾限错`)
//! 2. **Controlled isolated micro-repro** (`isolated_micro_repro_qiu_binding_and_budget_guard_lowering_ab`):
//!    synthetic `核常偏序` / `建阶形` A/B test isolating the `求…为…` binding + `扣遍访数/若败即返`
//!    lowering pattern against a dropped-clause baseline.
//! 3. **Clean-checkout self-contained compiler fixed-point verification**
//!    (`compiler_stage1_wasm_stays_byte_identical_to_bootstrap_fixed_point`): compiles the 6
//!    git-tracked `wen/wen4-compiler/` sources deterministically, audits zero-import/zero-float
//!    `WebAssembly.validate`, proves live `stage1 == stage2 == stage3` in memory without requiring
//!    gitignored `wen/web/dist/` artifacts, and additionally checks `wen/web/dist/wen4_compiler_stage1.wasm`
//!    byte-for-byte when present on disk.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use daoli_wen4_exec::{
    compile_wen4_to_wasm, compile_wen4_to_wasm_strict, compile_wen4_to_wasm_with_diagnostics,
    verify_zero_import_zero_float,
};

const KERNEL_FILES: [&str; 6] = [
    "核格壁.wen4",
    "核施域.wen4",
    "核层阶.wen4",
    "核项归约.wen4",
    "核境校验.wen4",
    "核证解码.wen4",
];

const COMPILER_FILES: [&str; 6] = [
    "编词法.wen4",
    "编句法.wen4",
    "编一动擦除.wen4",
    "编规范形.wen4",
    "编机码发射.wen4",
    "编主入口.wen4",
];

fn wen_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .canonicalize()
        .expect("canonical wen root")
}

fn load_dir_sources(subdir: &str, files: &[&str]) -> Vec<(String, String)> {
    let dir = wen_root().join(subdir);
    files
        .iter()
        .map(|f| {
            let content = fs::read_to_string(dir.join(f))
                .unwrap_or_else(|e| panic!("failed to read {}/{}: {}", subdir, f, e));
            ((*f).to_string(), content)
        })
        .collect()
}

fn run_node_with_wasm(label: &str, wasm_bytes: &[u8], js: &str) {
    let path = std::env::temp_dir().join(format!(
        "wen4_trace_{}_{}.wasm",
        label,
        std::process::id()
    ));
    fs::write(&path, wasm_bytes).expect("write temp wasm");
    let out = Command::new("node")
        .arg("--no-maglev")
        .arg("-e")
        .arg(js)
        .arg(&path)
        .output();
    let _ = fs::remove_file(&path);
    let out = out.expect("Node required to execute freshly compiled WebAssembly");
    assert!(
        out.status.success(),
        "{label} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn kernel_dropped_budget_and_depth_clauses_now_execute_in_live_wasm() {
    let loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let (art, diags) =
        compile_wen4_to_wasm_with_diagnostics(&refs).expect("compile wen4-kernel with diagnostics");

    // 1. Diagnostics confirm previously dropped clauses in 核层阶.wen4, 核施域.wen4, 核项归约.wen4
    //    are no longer NoOp and their dependent fallback reads are gone.
    let scope_diag = diags
        .routines
        .iter()
        .find(|r| r.name == "核阶参作用域")
        .expect("核阶参作用域");
    assert!(
        !scope_diag.noop_clauses.iter().any(|c| c == "扣遍访数以算"),
        "核阶参作用域 must execute 扣遍访数以算"
    );
    assert!(
        !scope_diag
            .noop_clauses
            .iter()
            .any(|c| c == "若败即返遍访逾限错"),
        "核阶参作用域 must execute 若败即返遍访逾限错"
    );

    // Diagnostic check for `核层阶.wen4:117-128` (`判阶不逾`): strict-clean (zero NoOp, zero skipped,
    // zero fallbacks), with live end-to-end L125 execution verified below and in
    // `kernel_universe_algebra_and_fiber_tightening_execute_live_in_wasm`.
    let leq_diag = diags
        .routines
        .iter()
        .find(|r| r.name == "判阶不逾")
        .expect("判阶不逾");
    assert!(
        leq_diag.is_clean(),
        "判阶不逾 must be 100% clean (got noop={:?}, skipped={:?}, fallbacks={:?})",
        leq_diag.noop_clauses,
        leq_diag.skipped_clauses,
        leq_diag.fallbacks
    );

    let tight_diag = diags
        .routines
        .iter()
        .find(|r| r.name == "判纤式收紧内层")
        .expect("判纤式收紧内层");
    assert!(
        !tight_diag
            .noop_clauses
            .iter()
            .any(|c| c == "核深度界以算与现深" || c == "扣遍访数以算"),
        "判纤式收紧内层 must execute depth & visit guards"
    );
    assert!(
        !tight_diag.fallbacks.iter().any(|f| f.text == "败"),
        "判纤式收紧内层 must no longer fall back to zeroed local 败"
    );

    // 2. Execute the freshly compiled 6-file `wen4-kernel/` WASM live in Node.
    //    Actual live 6-file witnesses verified here:
    //      (A) `核层阶.wen4:22` `核阶参作用域`: visit-budget enforcement `0 -> 3` + `遍访逾限错`
    //      (B) `核施域.wen4::判纤式收紧内层`: depth limit + visit-budget enforcement `0 -> 4` + `遍访逾限错`
    //      (C) `核项归约.wen4` (`弱首正规归约`, `推项之型`): step-budget enforcement `0 -> 1 -> 2` + `步数逾限错`
    run_node_with_wasm(
        "wen4_kernel_live",
        &art.wasm_bytes,
        r#"
        const assert = require('node:assert/strict');
        const fs = require('node:fs');
        const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
        const ex = new WebAssembly.Instance(mod, {}).exports;
        const mem64 = new BigInt64Array(ex.memory.buffer);

        // Allocate a 核预算 record at a safe aligned address (1 MiB, well above HEAP_BASE=4096).
        // Fields: [最大步数, 已用步数, 最大遍数, 已用遍数, 最大阶枝, 已用阶枝, 最大深度]
        function writeBudget(byteAddr, { maxStep, usedStep, maxVisit, usedVisit, maxBranch, usedBranch, maxDepth }) {
          const base = Number(byteAddr) / 8;
          mem64[base + 0] = BigInt(maxStep);
          mem64[base + 1] = BigInt(usedStep);
          mem64[base + 2] = BigInt(maxVisit);
          mem64[base + 3] = BigInt(usedVisit);
          mem64[base + 4] = BigInt(maxBranch);
          mem64[base + 5] = BigInt(usedBranch);
          mem64[base + 6] = BigInt(maxDepth);
        }
        function readField(byteAddr, fieldIdx) {
          return mem64[Number(byteAddr) / 8 + fieldIdx];
        }

        // Probe canonical error tags directly from 核格壁 routines.
        const probeBudget = 1048576n;
        writeBudget(probeBudget, { maxStep: 0, usedStep: 0, maxVisit: 0, usedVisit: 0, maxBranch: 0, usedBranch: 0, maxDepth: 0 });
        const errDepth = ex['核深度界'](probeBudget, 1n);
        const errVisit = ex['扣遍访数'](probeBudget);
        const errStep = ex['扣预算步'](probeBudget);
        assert.notEqual(errDepth, 1n);
        assert.notEqual(errVisit, 1n);
        assert.notEqual(errStep, 1n);
        assert.equal(new Set([errDepth, errVisit, errStep]).size, 3);

        // Heap allocator above our manual scratch area (scratch = 1 MiB, cells = 1.5 MiB) for ADT inputs.
        let scratchTop = 1572864n;
        function allocWords(words) {
          const ptr = scratchTop;
          const base = Number(ptr) / 8;
          for (let i = 0; i < words.length; i++) {
            mem64[base + i] = BigInt(words[i]);
          }
          scratchTop += BigInt(words.length * 8);
          return ptr;
        }
        // Probe canonical tags from exported 0-arg/constructor helpers:
        // 宇宙阶 tags follow 核格壁(40 ctors: 10..49) + 核施域(13 ctors: 50..62) -> 阶零=63, 阶继=64, 阶大=65, 阶极=66, 阶参=67.
        // Verify dynamically using 顶施域头 (field 0 = 顶纤 = 50)!
        const topHdr = ex['顶施域头']();
        const tagDingQian = mem64[Number(topHdr) / 8];
        const tagXiHuaQian = tagDingQian + 9n; // 顶纤(+0)..细化纤(+9)
        const tagYuanXuQian = tagDingQian + 6n;
        const tagJieLing = tagDingQian + 13n; // 10 ctors in 条件纤维式 + 3 in 施域判果 = +13
        const tagJieJi = tagJieLing + 1n;
        const tagJieDa = tagJieLing + 2n;

        // (A) 核层阶.wen4::核阶参作用域 — on a 4-node universe tree `阶大(阶继(阶零), 阶继(阶零))`
        //     with maxVisit=3, charges 已用遍数 0 -> 1 -> 2 -> 3 and terminates with 遍访逾限错.
        const uSucc0 = allocWords([tagJieJi, tagJieLing]);
        const uFourNodes = allocWords([tagJieDa, uSucc0, uSucc0]);
        const scopeBudget = 1048704n;
        writeBudget(scopeBudget, { maxStep: 10, usedStep: 0, maxVisit: 3, usedVisit: 0, maxBranch: 10, usedBranch: 0, maxDepth: 10 });
        const scopeRes = ex['核阶参作用域'](uFourNodes, 0n, scopeBudget);
        assert.equal(scopeRes, errVisit, '核阶参作用域 must terminate with 遍访逾限错 when visit budget is exhausted');
        assert.equal(readField(scopeBudget, 3), 3n, '核阶参作用域 must mutate 算之已用遍数 from 0 to 3');

        // (B) 核施域.wen4::判纤式收紧内层 — depth limit + visit-budget enforcement across 判纤式逐字相等.
        const fLeafA = allocWords([tagYuanXuQian, 101n]);
        const fLeafB = allocWords([tagYuanXuQian, 102n]);
        const fSub = allocWords([tagXiHuaQian, fLeafA, fLeafB]);
        const fFourNodes = allocWords([tagXiHuaQian, fSub, fLeafA]);
        const tightBudget = 1048832n;
        writeBudget(tightBudget, { maxStep: 10, usedStep: 0, maxVisit: 4, usedVisit: 0, maxBranch: 10, usedBranch: 0, maxDepth: 5 });

        // Depth overflow: 现深=6 > 最大深度=5 -> must return 判误(深度逾限错) and NOT charge 已用遍数.
        const depthRes = ex['判纤式收紧内层'](fFourNodes, fFourNodes, 6n, tightBudget);
        assert.ok(depthRes >= 4096n, 'expected heap-allocated 判误(深度逾限错) ADT cell');
        const panWuTag = mem64[Number(depthRes) / 8];
        assert.equal(mem64[Number(depthRes) / 8 + 1], errDepth, 'payload must be 深度逾限错');
        assert.equal(readField(tightBudget, 3), 0n, 'depth short-circuit must happen before 扣遍访数');

        // Within depth (现深=2 <= 5, maxVisit=4): charges 已用遍数 0 -> 1 in 判纤式收紧内层:57,
        // enters 判纤式逐字相等:45 on the 4-node 细化纤 tree which charges 1 -> 2 -> 3 -> 4,
        // then terminates with 判误(遍访逾限错) and propagates it back through `或属判误，返同果`!
        const visitRes = ex['判纤式收紧内层'](fFourNodes, fFourNodes, 2n, tightBudget);
        assert.ok(visitRes >= 4096n, 'must return heap-allocated 判误(遍访逾限错)');
        assert.equal(mem64[Number(visitRes) / 8], panWuTag);
        assert.equal(mem64[Number(visitRes) / 8 + 1], errVisit, 'payload must be 遍访逾限错');
        assert.equal(readField(tightBudget, 3), 4n, 'must charge 算之已用遍数 up to 最大遍数 = 4');

        // Subsequent call on already-exhausted budget fails immediately at 判纤式收紧内层:57 without overflowing 已用遍数.
        const visitRes2 = ex['判纤式收紧内层'](fFourNodes, fFourNodes, 2n, tightBudget);
        assert.equal(mem64[Number(visitRes2) / 8], panWuTag);
        assert.equal(mem64[Number(visitRes2) / 8 + 1], errVisit);
        assert.equal(readField(tightBudget, 3), 4n);

        // (C) 核项归约.wen4::弱首正规归约 & 推项之型 — previously dropped `扣预算步以算` and `若败即返步数逾限错`,
        //     leaving 已用步数 at 0 and never enforcing 最大步数!
        const whnfBudget = 1048960n;
        writeBudget(whnfBudget, { maxStep: 2, usedStep: 0, maxVisit: 5, usedVisit: 0, maxBranch: 5, usedBranch: 0, maxDepth: 10 });
        assert.equal(ex['弱首正规归约'](0n, 0n, 0n, whnfBudget), 0n);
        assert.equal(readField(whnfBudget, 1), 1n, '弱首正规归约 call 1 must charge 已用步数 = 1');
        assert.equal(ex['弱首正规归约'](0n, 0n, 0n, whnfBudget), 0n);
        assert.equal(readField(whnfBudget, 1), 2n, '弱首正规归约 call 2 must charge 已用步数 = 2');
        const whnfOverflow = ex['弱首正规归约'](0n, 0n, 0n, whnfBudget);
        assert.equal(whnfOverflow, errStep, '弱首正规归约 call 3 must return 步数逾限错 when step budget is exhausted');
        assert.equal(readField(whnfBudget, 1), 2n, 'exhausted step budget must not increment past 最大步数');

        const inferBudget = 1049088n;
        writeBudget(inferBudget, { maxStep: 5, usedStep: 0, maxVisit: 5, usedVisit: 0, maxBranch: 5, usedBranch: 0, maxDepth: 10 });
        ex['推项之型'](0n, 0n, 0n, 0n, inferBudget);
        assert.equal(readField(inferBudget, 1), 1n, '推项之型 call 1 must charge 已用步数 = 1');
        ex['推项之型'](0n, 0n, 0n, 0n, inferBudget);
        assert.equal(readField(inferBudget, 1), 2n, '推项之型 call 2 must charge 已用步数 = 2');
        "#,
    );
}

#[test]
fn kernel_universe_algebra_and_fiber_tightening_execute_live_in_wasm() {
    let loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let (art, diags) =
        compile_wen4_to_wasm_with_diagnostics(&refs).expect("compile wen4-kernel with diagnostics");
    verify_zero_import_zero_float(&art.wasm_bytes)
        .expect("wen4-kernel wasm must satisfy zero-import & zero-float gate");

    // 1. Structural diagnostic proof: all 12 universe-level routines in `核层阶.wen4` plus
    //    `验纤树深度与遍访`, `判纤式逐字相等`, `判纤式收紧`, and `核施域头吻合目标` in `核施域.wen4`
    //    compile with ZERO dropped clauses (`noop` / `skipped`) and ZERO fallback reads!
    for clean_name in [
        "核阶参作用域",
        "阶参代换",
        "采阶参集",
        "采右阶极参",
        "规整阶继",
        "规整阶大",
        "规整阶不逾",
        "枝上求规整阶",
        "判阶不逾",
        "判阶相等",
        "判阶常零",
        "判阶可零",
        "验纤树深度与遍访",
        "判纤式逐字相等",
        "判纤式收紧",
        "核施域头吻合目标",
    ] {
        let r = diags
            .routines
            .iter()
            .find(|r| r.name == clean_name)
            .unwrap_or_else(|| panic!("missing routine {clean_name}"));
        assert!(
            r.is_clean(),
            "{clean_name} must have 0 drops & 0 fallbacks, got noop={:?}, skipped={:?}, fallbacks={:?}",
            r.noop_clauses,
            r.skipped_clauses,
            r.fallbacks
        );
    }
    let tight_inner = diags
        .routines
        .iter()
        .find(|r| r.name == "判纤式收紧内层")
        .expect("判纤式收紧内层");
    assert!(
        tight_inner.fallbacks.is_empty() && tight_inner.skipped_clauses.is_empty(),
        "判纤式收紧内层 must have 0 fallbacks and 0 skipped clauses, got {:?}",
        tight_inner
    );

    // 2. End-to-end live WASM32 behavioral trace exercising both happy-path AND boundary/failure-path
    //    execution across every newly lowered routine in `核层阶.wen4` and `核施域.wen4`.
    run_node_with_wasm(
        "wen4_kernel_universe_and_fiber_live",
        &art.wasm_bytes,
        r#"
        const assert = require('node:assert/strict');
        const fs = require('node:fs');
        const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
        const ex = new WebAssembly.Instance(mod, {}).exports;
        const enc = new TextEncoder();

        // Use a dedicated high region (2 MiB .. 3.5 MiB) for test fixtures so WASM bump allocations
        // starting at HEAP_BASE = 4096 never collide with test fixtures.
        let cursor = 2097152;
        function mem64() { return new BigInt64Array(ex.memory.buffer); }
        function mem8() { return new Uint8Array(ex.memory.buffer); }

        function allocWords(words) {
          const ptr = cursor;
          const m = mem64();
          const base = ptr / 8;
          for (let i = 0; i < words.length; i++) {
            m[base + i] = BigInt(words[i]);
          }
          cursor += words.length * 8;
          return BigInt(ptr);
        }

        function allocArray(elems) {
          const cap = Math.max(elems.length, 4);
          const dataPtr = allocWords(
            elems.concat(Array(cap - elems.length).fill(0n))
          );
          return allocWords([BigInt(elems.length), BigInt(cap), dataPtr]);
        }

        function readArray(arrPtr) {
          const m = mem64();
          const base = Number(arrPtr) / 8;
          const len = Number(m[base]);
          const dataBase = Number(m[base + 2]) / 8;
          const out = [];
          for (let i = 0; i < len; i++) out.push(m[dataBase + i]);
          return out;
        }

        // Allocate a fresh `[len, data_ptr]` UTF-8 string slice at a distinct linear-memory address.
        function allocStr(s) {
          const bytes = enc.encode(s);
          const dataPtr = cursor;
          mem8().set(bytes, dataPtr);
          cursor += Math.ceil(Math.max(bytes.length, 1) / 8) * 8;
          return allocWords([BigInt(bytes.length), BigInt(dataPtr)]);
        }

        function freshBudget({ maxStep = 64, maxVisit = 256, maxBranch = 64, maxDepth = 32 } = {}) {
          return allocWords([maxStep, 0, maxVisit, 0, maxBranch, 0, maxDepth]);
        }
        function budgetUsedVisit(b) { return mem64()[Number(b) / 8 + 3]; }
        function budgetUsedBranch(b) { return mem64()[Number(b) / 8 + 5]; }

        // Probe canonical constructor tags from exported routines (zero hardcoded magic numbers):
        const probeB = freshBudget({ maxStep: 0, maxVisit: 0, maxBranch: 0, maxDepth: 0 });
        const errDepth = ex['核深度界'](probeB, 1n);
        const errVisit = ex['扣遍访数'](probeB);

        const topHdr = ex['顶施域头']();
        const tagDingQian = mem64()[Number(topHdr) / 8];
        // `条件纤维式` constructor sequence in `核施域.wen4:3-13`:
        const tagYuShu = tagDingQian + 1n;
        const tagBiYun = tagDingQian + 2n;
        const tagFuZhan = tagDingQian + 5n;
        const tagYuanXu = tagDingQian + 6n;
        const tagQuanHe = tagDingQian + 7n;
        const tagRenFen = tagDingQian + 8n;
        const tagXiHua = tagDingQian + 9n;
        // `施域判果` (`判然`, `判否`, `判误`) = +10, +11, +12; then `宇宙阶` (`核层阶.wen4:3-8`):
        const tagPanWu = tagDingQian + 12n;
        const tagJieLing = tagDingQian + 13n;
        const tagJieJi = tagJieLing + 1n;
        const tagJieDa = tagJieLing + 2n;
        const tagJieJiMax = tagJieLing + 3n; // 阶极 (imax)
        const tagJieCan = tagJieLing + 4n;   // 阶参

        const U0 = () => tagJieLing;
        const USucc = (x) => allocWords([tagJieJi, x]);
        const UMax = (a, b) => allocWords([tagJieDa, a, b]);
        const UIMax = (a, b) => allocWords([tagJieJiMax, a, b]);
        const UParam = (id) => allocWords([tagJieCan, BigInt(id)]);
        const U1 = USucc(U0());
        const U2 = USucc(U1);

        // =========================================================================
        // PART 1: `核层阶.wen4::核阶参作用域` & `阶参代换` (happy + boundary/failure)
        // =========================================================================
        const uTree = UMax(USucc(UParam(0)), UIMax(U0(), UParam(1))); // 6 nodes, params {0, 1}

        // Happy path: 阶参量 = 2 accepts uTree and charges exact 6 node visits.
        const bScopeOk = freshBudget({ maxVisit: 20, maxDepth: 10 });
        assert.equal(ex['核阶参作用域'](uTree, 2n, bScopeOk), 1n);
        assert.equal(budgetUsedVisit(bScopeOk), 6n);

        // Failure path 1 (out-of-bounds parameter): 阶参量 = 1 rejects u_1 with 阶参越界错.
        const bScopeOob = freshBudget({ maxVisit: 20, maxDepth: 10 });
        const errParamOob = ex['核阶参作用域'](uTree, 1n, bScopeOob);
        assert.notEqual(errParamOob, 1n);
        assert.notEqual(errParamOob, errDepth);
        assert.notEqual(errParamOob, errVisit);

        // Failure path 2 (depth bound): uTree has depth 2 -> maxDepth = 1 fails with 深度逾限错.
        const bScopeDepth = freshBudget({ maxVisit: 20, maxDepth: 1 });
        assert.equal(ex['核阶参作用域'](uTree, 2n, bScopeDepth), errDepth);

        // `阶参代换`: substitute [u_0 ↦ 1, u_1 ↦ u_2] into max(u_0, imax(u_0, u_1)).
        const substArr2 = allocArray([U1, UParam(2)]);
        const uBeforeSubst = UMax(UParam(0), UIMax(UParam(0), UParam(1)));
        const bSubstOk = freshBudget();
        const uSubstituted = ex['阶参代换'](uBeforeSubst, substArr2, bSubstOk);
        // Under Lean 4 universe algebra, max(1, imax(1, u_2)) == max(1, u_2)!
        assert.equal(
          ex['判阶相等'](uSubstituted, UMax(U1, UParam(2)), freshBudget()),
          1n,
          '阶参代换 result max(1, imax(1, u_2)) must be algebraically equal to max(1, u_2)'
        );

        // `阶参代换` failure paths: out-of-bounds parameter u_1 on 1-element array, depth overflow, visit overflow.
        const substArr1 = allocArray([U1]);
        assert.equal(ex['阶参代换'](uBeforeSubst, substArr1, freshBudget()), errParamOob);
        assert.equal(ex['阶参代换'](uBeforeSubst, substArr2, freshBudget({ maxDepth: 1 })), errDepth);
        assert.equal(ex['阶参代换'](uBeforeSubst, substArr2, freshBudget({ maxVisit: 2 })), errVisit);

        // =========================================================================
        // PART 2: `核层阶.wen4::采阶参集`, `采右阶极参`, `判阶不逾` (REAL LIVE L125!),
        //         `判阶相等`, `判阶常零`, `判阶可零` (happy + boundary/failure)
        // =========================================================================
        // `采阶参集` vs `采右阶极参`: in `imax(u_0, max(u_1, u_0))`, `采阶参集` collects [0, 1] deduplicated,
        // while `采右阶极参` collects ONLY rhs-of-imax parameters [1, 0] (and for `max(u_0, u_1)` collects []!).
        const allParams = allocArray([]);
        ex['采阶参集'](UIMax(UParam(0), UMax(UParam(1), UParam(0))), allParams, freshBudget());
        assert.deepEqual(readArray(allParams).sort(), [0n, 1n]);

        const noImaxParams = allocArray([]);
        ex['采右阶极参'](UMax(UParam(0), USucc(UParam(1))), noImaxParams, freshBudget());
        assert.deepEqual(readArray(noImaxParams), []);

        const rhsImaxParams = allocArray([]);
        ex['采右阶极参'](UIMax(UParam(2), UParam(0)), rhsImaxParams, freshBudget());
        assert.deepEqual(readArray(rhsImaxParams), [0n], '采右阶极参 must collect ONLY parameters in the RHS of 阶极');
        assert.equal(ex['采右阶极参'](UIMax(UParam(2), UParam(0)), allocArray([]), freshBudget({ maxDepth: 0 })), errDepth);

        // Live L125 (`判阶不逾`) happy paths:
        // (1) u_0 <= succ(u_0) -> 1n (然), 0 imax params -> charges 2^0 = 1 branch at L125!
        const bLeq1 = freshBudget();
        assert.equal(ex['判阶不逾'](UParam(0), USucc(UParam(0)), bLeq1), 1n);
        assert.equal(budgetUsedBranch(bLeq1), 1n);

        // (2) Lean 4 imax identity `imax(1, u) == u`:
        //     - u = 0 branch: imax(1, 0) = 0 <= 0 and 0 <= 0
        //     - u > 0 branch (`参取正` has min offset 1!): imax(1, u) = max(1, u) = u <= u and u <= u
        //     Charges 2^1 = 2 branches in `判阶不逾` L125!
        const bImax1 = freshBudget();
        assert.equal(ex['判阶不逾'](UIMax(U1, UParam(0)), UParam(0), bImax1), 1n);
        assert.equal(budgetUsedBranch(bImax1), 2n, 'L125 must charge 2^1 = 2 branches for 1 imax parameter');
        assert.equal(ex['判阶相等'](UIMax(U1, UParam(0)), UParam(0), freshBudget()), 1n);

        // (3a) `imax(u_0, u_1) <= max(u_0, u_1)` -> 1n, charging ONLY 2^1 = 2 branches (not 4!)
        //      because `采右阶极参` collects ONLY RHS-of-imax parameter `u_1`, skipping LHS `u_0`!
        const bImaxRhsOnly = freshBudget();
        assert.equal(
          ex['判阶不逾'](UIMax(UParam(0), UParam(1)), UMax(UParam(0), UParam(1)), bImaxRhsOnly),
          1n
        );
        assert.equal(budgetUsedBranch(bImaxRhsOnly), 2n, '采右阶极参 optimization must branch only on RHS u_1 (2^1 = 2)');

        // (3b) 2-parameter RHS-of-imax law `max(imax(1, u_0), imax(1, u_1)) <= max(u_0, u_1)` -> 1n,
        //      charging 2^2 = 4 branches at L125!
        const bImax2 = freshBudget();
        assert.equal(
          ex['判阶不逾'](
            UMax(UIMax(U1, UParam(0)), UIMax(U1, UParam(1))),
            UMax(UParam(0), UParam(1)),
            bImax2
          ),
          1n
        );
        assert.equal(budgetUsedBranch(bImax2), 4n, 'L125 must charge 2^2 = 4 branches for 2 RHS-of-imax parameters');

        // Live L125 (`判阶不逾`) boundary & failure paths:
        // (F1) succ(u_0) <= u_0 -> 0n (否)
        assert.equal(ex['判阶不逾'](USucc(UParam(0)), UParam(0), freshBudget()), 0n);
        // (F2) 1 <= imax(1, u_0) -> 0n (holds for u_0 > 0, FAILS on u_0 = 0 branch!)
        assert.equal(ex['判阶不逾'](U1, UIMax(U1, UParam(0)), freshBudget()), 0n);
        // (F3) imax(2, u_0) <= u_0 -> 0n (holds for u_0 = 0, FAILS on u_0 > 0 branch because 2 > 1!)
        assert.equal(ex['判阶不逾'](UIMax(U2, UParam(0)), UParam(0), freshBudget()), 0n);
        // (F4) u_0 <= u_1 -> 0n (exercises `规整阶不逾:95` missing-parameter `缺或...` rejection!)
        assert.equal(ex['判阶不逾'](UParam(0), UParam(1), freshBudget()), 0n);
        // (F5) max(u_0, u_1) <= imax(u_0, u_1) -> 0n (fails when u_0 > 0 and u_1 = 0!)
        assert.equal(
          ex['判阶不逾'](UMax(UParam(0), UParam(1)), UIMax(UParam(0), UParam(1)), freshBudget()),
          0n
        );

        // `判阶常零` & `判阶可零` happy + failure paths:
        assert.equal(ex['判阶常零'](UIMax(UParam(0), U0()), freshBudget()), 1n, 'imax(u, 0) is identically 0');
        assert.equal(ex['判阶常零'](UIMax(U0(), UParam(0)), freshBudget()), 0n, 'imax(0, u) is not identically 0');
        assert.equal(ex['判阶可零'](UIMax(U1, UParam(0)), freshBudget()), 1n, 'imax(1, u) can be 0 (at u=0)');
        assert.equal(ex['判阶可零'](USucc(UParam(0)), freshBudget()), 0n, 'succ(u) can never be 0');

        // =========================================================================
        // PART 3: `核施域.wen4::验纤树深度与遍访`, `判纤式逐字相等`, `判纤式收紧`, `核施域头吻合目标`
        // =========================================================================
        const FTop = () => tagDingQian;
        const FClosed = (w, p) => allocWords([tagBiYun, allocStr(w), allocStr(p)]);
        const FCov = (a) => allocWords([tagFuZhan, allocStr(a)]);
        const FWish = (w) => allocWords([tagYuanXu, allocStr(w)]);
        const FAll = (items) => allocWords([tagQuanHe, allocArray(items)]);
        const FAny = (items) => allocWords([tagRenFen, allocArray(items)]);
        const FRefine = (base, extra) => allocWords([tagXiHua, base, extra]);

        const fA1 = FClosed('商窗甲', '命题甲');
        const fA2 = FClosed('商窗甲', '命题甲'); // distinct heap & UTF-8 buffer addresses, identical content!
        const fAdiff = FClosed('商窗甲', '命题乙');
        const fB1 = FWish('立向仁');
        const fB2 = FWish('立向仁');
        const fC = FCov('图册一');

        // `验纤树深度与遍访` happy + depth/visit failure paths:
        const fNested = FRefine(FTop(), FAll([fA1, fB1])); // 5 nodes, max depth 2
        const bFibOk = freshBudget({ maxVisit: 20, maxDepth: 2 });
        assert.equal(ex['验纤树深度与遍访'](fNested, bFibOk), 1n);
        assert.equal(budgetUsedVisit(bFibOk), 5n);

        const fibDepthErr = ex['验纤树深度与遍访'](fNested, freshBudget({ maxVisit: 20, maxDepth: 1 }));
        assert.equal(mem64()[Number(fibDepthErr) / 8], tagPanWu);
        assert.equal(mem64()[Number(fibDepthErr) / 8 + 1], errDepth);

        const fibVisitErr = ex['验纤树深度与遍访'](fNested, freshBudget({ maxVisit: 3, maxDepth: 5 }));
        assert.equal(mem64()[Number(fibVisitErr) / 8], tagPanWu);
        assert.equal(mem64()[Number(fibVisitErr) / 8 + 1], errVisit);

        // `判纤式逐字相等` & `核施域头吻合目标`: byte-exact UTF-8 equality across distinct buffers!
        assert.notEqual(fA1, fA2);
        assert.equal(ex['判纤式逐字相等'](FRefine(fA1, FAll([fB1])), FRefine(fA2, FAll([fB2])), freshBudget()), 1n);
        assert.equal(ex['判纤式逐字相等'](FRefine(fA1, FAll([fB1])), FRefine(fAdiff, FAll([fB2])), freshBudget()), 0n);
        assert.equal(ex['判纤式逐字相等'](FAll([fA1]), FAll([fA2, fB2]), freshBudget()), 0n);

        const hdr1 = ex['建细化施域头'](7n, fA1);
        const hdr2 = ex['建细化施域头'](7n, fA2);
        const hdrWrongParent = ex['建细化施域头'](8n, fA2);
        assert.equal(ex['核施域头吻合目标'](hdr1, hdr2, freshBudget()), 1n);
        assert.equal(ex['核施域头吻合目标'](hdr1, hdrWrongParent, freshBudget()), 0n, 'must reject mismatched 父声明号 via 同然而');
        assert.equal(ex['核施域头吻合目标'](hdr1, topHdr, freshBudget()), 0n);

        // `判纤式收紧` constructive tightening happy paths:
        assert.equal(ex['判纤式收紧'](FRefine(fA1, fB1), FTop(), freshBudget()), 1n);
        assert.equal(ex['判纤式收紧'](FRefine(fA1, fB1), FAll([fA2, fB2]), freshBudget()), 1n, '细化(A,B) ⊑ 全合([A,B])');
        assert.equal(
          ex['判纤式收紧'](FAny([FRefine(fA1, fB1), FAll([fC, fA2])]), fA1, freshBudget()),
          1n,
          '任分([细化(A,B), 全合([C,A])]) ⊑ A'
        );
        assert.equal(ex['判纤式收紧'](fA1, FAny([fC, fA2]), freshBudget()), 1n, 'A ⊑ 任分([C, A])');

        // `判纤式收紧` boundary & failure paths:
        assert.equal(ex['判纤式收紧'](FTop(), fB1, freshBudget()), 0n, '顶纤 must not tighten to 愿许纤');
        assert.equal(
          ex['判纤式收紧'](FRefine(fA1, fB1), FAll([fA2, fC]), freshBudget()),
          0n,
          '细化(A,B) ⊑ 全合([A,C]) must break out with 判否 via 止循环'
        );
        assert.equal(ex['判纤式收紧'](FAny([]), fA1, freshBudget()), 0n, 'empty 任分纤 must return 判否');
        assert.equal(ex['判纤式收紧'](FAny([fA1, fC]), fA2, freshBudget()), 0n, '任分([A, C]) ⊑ A must fail on second branch');
        const tightDepthErr = ex['判纤式收紧'](FRefine(fA1, fB1), FAll([fA2, fB2]), freshBudget({ maxDepth: 0 }));
        assert.equal(mem64()[Number(tightDepthErr) / 8], tagPanWu);
        assert.equal(mem64()[Number(tightDepthErr) / 8 + 1], errDepth);
        "#,
    );
}

fn load_kernel_refs(loaded: &[(String, String)]) -> Vec<(&str, &str)> {
    loaded
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect()
}

/// Shared Node prelude for the live kernel tests below: fixture allocators in a high region
/// (2 MiB ..) that the wasm bump heap (from `HEAP_BASE = 4096`) never reaches in these runs,
/// budgets, and constructor tags probed from exported routines (no hard-coded tag numbers).
const KERNEL_JS_PRELUDE: &str = r#"
        const assert = require('node:assert/strict');
        const fs = require('node:fs');
        const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
        const ex = new WebAssembly.Instance(mod, {}).exports;
        const enc = new TextEncoder();
        let cursor = 2097152;
        function mem64() { return new BigInt64Array(ex.memory.buffer); }
        function mem8() { return new Uint8Array(ex.memory.buffer); }
        function allocWords(words) {
          const ptr = cursor;
          const m = mem64();
          for (let i = 0; i < words.length; i++) m[ptr / 8 + i] = BigInt(words[i]);
          cursor += words.length * 8;
          return BigInt(ptr);
        }
        function allocArray(elems) {
          const cap = Math.max(elems.length, 4);
          const dataPtr = allocWords(elems.concat(Array(cap - elems.length).fill(0n)));
          return allocWords([BigInt(elems.length), BigInt(cap), dataPtr]);
        }
        // Raw UTF-8 bytes; returns { ptr, len } (8-byte aligned, distinct buffer per call).
        function allocBytes(s) {
          const bytes = enc.encode(s);
          const ptr = cursor;
          mem8().set(bytes, ptr);
          cursor += Math.ceil(Math.max(bytes.length, 1) / 8) * 8;
          return { ptr: BigInt(ptr), len: BigInt(bytes.length) };
        }
        // `字列` as a heap `[len, data_ptr]` header.
        function strHeader(s) { const b = allocBytes(s); return allocWords([b.len, b.ptr]); }
        // `字列` as a packed `(ptr << 32) | len` handle.
        function strPacked(s) { const b = allocBytes(s); return (b.ptr << 32n) | b.len; }
        function freshBudget({ maxStep = 64, maxVisit = 256, maxBranch = 64, maxDepth = 32 } = {}) {
          return allocWords([maxStep, 0, maxVisit, 0, maxBranch, 0, maxDepth]);
        }
        const probeB = () => freshBudget({ maxStep: 0, maxVisit: 0, maxBranch: 0, maxDepth: 0 });
        const errDepth = ex['核深度界'](probeB(), 1n);
        const errVisit = ex['扣遍访数'](probeB());
        const errBranch = ex['扣阶枝数'](probeB());
        assert.equal(new Set([errDepth, errVisit, errBranch, 1n, 0n]).size, 5);

        const topHdr = ex['顶施域头']();
        const tagDingQian = mem64()[Number(topHdr) / 8];
        const tagBiYun = tagDingQian + 2n;
        const tagYuanXu = tagDingQian + 6n;
        const tagQuanHe = tagDingQian + 7n;
        const tagXiHua = tagDingQian + 9n;
        const tagJieLing = tagDingQian + 13n;
        const tagJieJi = tagJieLing + 1n;
        const tagJieDa = tagJieLing + 2n;
        const tagJieJiMax = tagJieLing + 3n;
        const tagJieCan = tagJieLing + 4n;
        const U0 = () => tagJieLing;
        const USucc = (x) => allocWords([tagJieJi, x]);
        const UMax = (a, b) => allocWords([tagJieDa, a, b]);
        const UIMax = (a, b) => allocWords([tagJieJiMax, a, b]);
        const UParam = (id) => allocWords([tagJieCan, BigInt(id)]);
"#;

fn run_kernel_js(label: &str, wasm: &[u8], body: &str) {
    run_node_with_wasm(label, wasm, &format!("{KERNEL_JS_PRELUDE}\n{body}"));
}

/// `核层阶.wen4:117-128` (`判阶不逾`) under an exhausted visit, branch or depth budget must hand
/// the budget error back, never `然` (`1`). Before the fix, the `核误码` returned by
/// `采右阶极参` / `扣阶枝数` / `枝上求规整阶` was ignored or read as a `规整阶形` pointer below
/// `HEAP_BASE`, both shapes collapsed to the zero shape, and `阶继(阶零) <= 阶零` came back `1`.
#[test]
fn kernel_level_leq_budget_exhaustion_never_accepts_in_live_wasm() {
    let loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let (art, diags) = compile_wen4_to_wasm_with_diagnostics(&load_kernel_refs(&loaded))
        .expect("compile wen4-kernel with diagnostics");
    for name in ["判阶不逾", "采右阶极参", "枝上求规整阶", "判阶相等", "判阶可零"] {
        let r = diags.routines.iter().find(|r| r.name == name).expect(name);
        assert!(r.is_clean(), "{name} must stay clean, got {r:?}");
    }
    run_kernel_js(
        "wen4_kernel_level_budget",
        &art.wasm_bytes,
        r#"
        const one = USucc(U0());
        // (1) maxVisit = 0: the first `采右阶极参` fails at its first visit.
        const vRes = ex['判阶不逾'](one, U0(), freshBudget({ maxVisit: 0 }));
        assert.notEqual(vRes, 1n, '1 <= 0 must never be accepted under maxVisit = 0');
        assert.equal(vRes, errVisit, 'maxVisit = 0 must propagate 遍访逾限错');
        // The same budget error also blocks a TRUE inequality (0 <= 1): no verdict without budget.
        assert.equal(ex['判阶不逾'](U0(), one, freshBudget({ maxVisit: 0 })), errVisit);

        // (2) maxBranch = 0: collection succeeds, `扣阶枝数` at L125 fails.
        const bRes = ex['判阶不逾'](one, U0(), freshBudget({ maxBranch: 0 }));
        assert.notEqual(bRes, 1n, '1 <= 0 must never be accepted under an exhausted branch budget');
        assert.equal(bRes, errBranch, 'exhausted branch budget must propagate 阶枝逾限错');
        assert.equal(ex['判阶不逾'](U0(), one, freshBudget({ maxBranch: 0 })), errBranch,
          'a true 0 <= 1 must not be accepted without a branch to check it on');

        // (3) maxDepth = 0: `阶继(阶零)` has depth 1, so collection AND normalisation exceed it.
        const dRes = ex['判阶不逾'](one, U0(), freshBudget({ maxDepth: 0 }));
        assert.notEqual(dRes, 1n, '1 <= 0 must never be accepted under an exhausted depth budget');
        assert.equal(dRes, errDepth, 'exhausted depth budget must propagate 深度逾限错');
        // Only the right operand is deep enough to exceed maxDepth = 0 (its collection fails).
        assert.equal(ex['判阶不逾'](U0(), one, freshBudget({ maxDepth: 0 })), errDepth);

        // (4) Nested `施采阶参集` inside `采右阶极参`'s `阶极` arm (`核层阶.wen4:71`): with
        //     maxVisit = 1 the nested collection exhausts the budget and its error propagates.
        const imaxRes = ex['判阶不逾'](UIMax(one, UParam(0)), U0(), freshBudget({ maxVisit: 1 }));
        assert.equal(imaxRes, errVisit);

        // (5) Callers built on 判阶不逾 inherit the fail-closed result.
        assert.notEqual(ex['判阶相等'](one, U0(), freshBudget({ maxVisit: 0 })), 1n);
        assert.notEqual(ex['判阶常零'](one, freshBudget({ maxDepth: 0 })), 1n);
        // `判阶可零` (`核层阶.wen4:138-143`): before the fix an error tag read as `终形` gave
        // 常偏置 0 and an empty 参偏置序阵, so `阶继(阶零)` "could be zero".
        assert.equal(ex['判阶可零'](one, freshBudget({ maxVisit: 0 })), errVisit);
        assert.equal(ex['判阶可零'](one, freshBudget({ maxDepth: 0 })), errDepth);

        // Sanity: ample budgets keep the verdicts.
        assert.equal(ex['判阶不逾'](one, U0(), freshBudget()), 0n);
        assert.equal(ex['判阶不逾'](U0(), one, freshBudget()), 1n);
        assert.equal(ex['判阶可零'](one, freshBudget()), 0n);
        "#,
    );
}

/// `核施域.wen4:46-52` arms are lowered from their own text: mutating an arm body changes the
/// live verdict. (The former lowering consumed every token through `合归` and emitted a fixed
/// comparison, so these mutations produced the same AST and the same `0`.)
#[test]
fn kernel_fiber_equality_arm_mutation_flips_live_verdict() {
    let loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let original = loaded
        .iter()
        .find(|(n, _)| n == "核施域.wen4")
        .map(|(_, s)| s.clone())
        .expect("核施域.wen4");
    let mutate = |from: &str, to: &str| -> Vec<(String, String)> {
        assert_eq!(original.matches(from).count(), 1, "mutation site {from:?} must be unique");
        loaded
            .iter()
            .map(|(n, s)| {
                if n == "核施域.wen4" {
                    (n.clone(), s.replace(from, to))
                } else {
                    (n.clone(), s.clone())
                }
            })
            .collect()
    };
    // L47 `或属异类，返判否` -> `返判然`; L49 leaf mismatch `异则返判否` -> `异则返判然`.
    let cross = mutate("      或属异类，返判否；", "      或属异类，返判然；");
    let leaf = mutate("逐字列比对全等，异则返判否；", "逐字列比对全等，异则返判然；");

    let body_of = |srcs: &[(String, String)]| {
        let m = daoli_wen4_exec::parse_wen4_sources(&load_kernel_refs(srcs)).expect("parse");
        m.exec_fns
            .into_iter()
            .find(|f| f.name == "判纤式逐字相等")
            .expect("判纤式逐字相等")
            .body
    };
    let base_body = body_of(&loaded);
    assert_ne!(base_body, body_of(&cross), "L47 mutation must change the parsed AST");
    assert_ne!(base_body, body_of(&leaf), "L49 mutation must change the parsed AST");

    let compile = |srcs: &[(String, String)]| {
        let (art, diags) = compile_wen4_to_wasm_with_diagnostics(&load_kernel_refs(srcs))
            .expect("compile wen4-kernel");
        let r = diags
            .routines
            .iter()
            .find(|r| r.name == "判纤式逐字相等")
            .expect("判纤式逐字相等");
        assert!(r.is_clean(), "判纤式逐字相等 must stay clean, got {r:?}");
        art.wasm_bytes
    };
    let verdicts_js = |cross_type: u8, leaf_diff: u8| {
        format!(
            r#"
        const fClosed = allocWords([tagBiYun, strHeader('商窗甲'), strHeader('命题甲')]);
        const fWishA = allocWords([tagYuanXu, strHeader('立向仁')]);
        const fWishA2 = allocWords([tagYuanXu, strHeader('立向仁')]);
        const fWishB = allocWords([tagYuanXu, strHeader('立向义')]);
        const eq = (a, b) => ex['判纤式逐字相等'](a, b, freshBudget());
        assert.equal(eq(fClosed, fWishA), {cross_type}n, 'cross-type (异类) verdict');
        assert.equal(eq(fWishA, fWishB), {leaf_diff}n, 'same-type leaf mismatch verdict');
        // Unmutated arms keep their written behaviour in every variant.
        assert.equal(eq(fWishA, fWishA2), 1n);
        assert.equal(eq(allocWords([tagQuanHe, allocArray([fWishA])]), allocWords([tagQuanHe, allocArray([fWishA2, fWishB])])), 0n);
        assert.equal(eq(allocWords([tagXiHua, fWishA, fClosed]), allocWords([tagXiHua, fWishA2, fClosed])), 1n);
        "#
        )
    };
    run_kernel_js("wen4_fiber_arm_base", &compile(&loaded), &verdicts_js(0, 0));
    run_kernel_js("wen4_fiber_arm_cross", &compile(&cross), &verdicts_js(1, 0));
    run_kernel_js("wen4_fiber_arm_leaf", &compile(&leaf), &verdicts_js(0, 1));
}

/// `逐字列比对全等` compares bytes, whatever representation each operand uses: a heap
/// `[len, data_ptr]` header and a packed `(ptr << 32) | len` handle naming the same bytes are
/// equal; different bytes are not. (The former check required both operands to share one
/// representation, so a header vs. a packed handle of the same bytes compared unequal.)
#[test]
fn kernel_fiber_byte_equality_is_representation_independent() {
    let loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let art = compile_wen4_to_wasm(&load_kernel_refs(&loaded)).expect("compile wen4-kernel");
    run_kernel_js(
        "wen4_fiber_byte_eq_repr",
        &art.wasm_bytes,
        r#"
        const eq = (a, b) => ex['判纤式逐字相等'](a, b, freshBudget());
        const wish = (s) => allocWords([tagYuanXu, s]);
        const closed = (w, p) => allocWords([tagBiYun, w, p]);

        // Same bytes, one header and one packed handle (each operand decoded on its own).
        assert.equal(eq(wish(strHeader('立向仁')), wish(strPacked('立向仁'))), 1n);
        assert.equal(eq(wish(strPacked('立向仁')), wish(strHeader('立向仁'))), 1n);
        // The SAME buffer addressed both ways.
        const b = allocBytes('x');
        const hdr = allocWords([b.len, b.ptr]);
        const packed = (b.ptr << 32n) | b.len;
        assert.equal(eq(wish(hdr), wish(packed)), 1n);
        // Mixed representations inside a 2-field leaf.
        assert.equal(eq(closed(strHeader('商窗'), strPacked('命题')), closed(strPacked('商窗'), strHeader('命题'))), 1n);

        // Different bytes (same length) and different lengths stay unequal across representations.
        assert.equal(eq(wish(strHeader('立向仁')), wish(strPacked('立向义'))), 0n);
        assert.equal(eq(wish(strPacked('ab')), wish(strHeader('abc'))), 0n);
        assert.equal(eq(closed(strHeader('商窗'), strPacked('命题')), closed(strPacked('商窗'), strHeader('命乙'))), 0n);
        // Same representation on both sides still works.
        assert.equal(eq(wish(strPacked('同')), wish(strPacked('同'))), 1n);
        assert.equal(eq(wish(strHeader('同')), wish(strHeader('异'))), 0n);

        // (a) `空字列` (`0`) decodes as empty slice `(ptr = 0, len = 0)` and compares equal (`1`)
        //     to any valid zero-length `[0, ptr]` header or packed `(ptr << 32) | 0` handle,
        //     while staying unequal (`0`) to non-empty slices and invalid non-zero handles.
        const emptyHdr = strHeader('');
        const emptyHdrZeroPtr = allocWords([0n, 0n]);
        const emptyPacked = strPacked('');
        assert.equal(eq(wish(0n), wish(emptyHdr)), 1n, '空字列 (0) == zero-length [0, ptr] header');
        assert.equal(eq(wish(emptyHdr), wish(0n)), 1n, 'zero-length [0, ptr] header == 空字列 (0)');
        assert.equal(eq(wish(0n), wish(emptyHdrZeroPtr)), 1n, '空字列 (0) == [0, 0] header');
        assert.equal(eq(wish(0n), wish(emptyPacked)), 1n, '空字列 (0) == zero-length packed handle');
        assert.equal(eq(wish(0n), wish(strHeader('a'))), 0n, '空字列 (0) != non-empty header');
        assert.equal(eq(wish(0n), wish(5n)), 0n, '空字列 (0) != invalid small integer handle');

        // (b) High-bit 32-bit pointer `0x80000000` (`>= 2^31`, permitted by min-only memory limits):
        //     packed `(0x80000000 << 32) | len` has bit 63 set (negative as signed `i64`), so
        //     `emit_str_decode` MUST compare against `HEAP_BASE << 32` with unsigned `i64.ge_u`.
        const curPages = ex.memory.buffer.byteLength / 65536;
        const targetPages = 32769; // 0x8001_0000 bytes (> 0x8000_0000)
        if (curPages < targetPages) {
          const grown = ex.memory.grow(targetPages - curPages);
          assert.notEqual(grown, -1, 'grow WASM linear memory past 0x80000000');
        }
        const hiPtr = 0x80000000n;
        const hiBytes = enc.encode('高址字列');
        mem8().set(hiBytes, Number(hiPtr));
        const hiPacked = (hiPtr << 32n) | BigInt(hiBytes.length);
        assert.ok(BigInt.asIntN(64, hiPacked) < 0n, 'packed 0x80000000 handle must have sign bit 63 set');
        assert.equal(eq(wish(hiPacked), wish(strHeader('高址字列'))), 1n, 'high-bit packed handle == matching header');
        assert.equal(eq(wish(strHeader('高址字列')), wish(hiPacked)), 1n, 'matching header == high-bit packed handle');
        assert.equal(eq(wish(hiPacked), wish(strHeader('异址字列'))), 0n, 'high-bit packed handle != distinct bytes');
        const hiEmptyPacked = hiPtr << 32n;
        assert.equal(eq(wish(hiEmptyPacked), wish(0n)), 1n, 'zero-length high-bit packed handle == 空字列');
        "#,
    );
}

/// Out-of-band `g_kernel_err` WASM global (initialized to `0`, set non-zero only on explicit
/// `核误码` / budget-exhaustion failure paths) cleanly separates genuine kernel errors (`[12..47]`)
/// from ordinary `自然数` returns such as `十二` (`12`, same raw integer as `停机漏错`), without
/// heuristic return-domain inference.
#[test]
fn budgeted_numeric_helper_returning_twelve_does_not_misfire_as_kernel_err() {
    let mut loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let probe_src = r#"
立运曰读数，入算属核预算：
  返十二。乃止。

立运曰调读数加一，入算属核预算：
  令值为读数以算；
  返继值。乃止。

立运曰计步读十二，入算属核预算：
  扣预算步以算；
  返十二。乃止。

立运曰调计步加一，入算属核预算：
  令值为计步读十二以算；
  返继值。乃止。

立运曰读已用步，入算属核预算：
  返算之已用步数。乃止。

立运曰调已用步加一，入算属核预算：
  令值为读已用步以算；
  返继值。乃止。

立运曰建空愿纤：
  返愿许纤以空字列。乃止。
"#;
    loaded.push((String::from("探针.wen4"), String::from(probe_src)));
    let (art, diags) = compile_wen4_to_wasm_with_diagnostics(&load_kernel_refs(&loaded))
        .expect("compile wen4-kernel + numeric probe helpers");
    for name in [
        "读数",
        "调读数加一",
        "计步读十二",
        "调计步加一",
        "读已用步",
        "调已用步加一",
        "建空愿纤",
    ] {
        let r = diags.routines.iter().find(|r| r.name == name).expect(name);
        assert!(r.is_clean(), "{name} must compile with 0 drops & 0 fallbacks, got {r:?}");
    }

    run_kernel_js(
        "wen4_budgeted_numeric_vs_err",
        &art.wasm_bytes,
        r#"
        // 1. Plain `自然数` helper `读数(算)` returns `十二` (`12`, same raw integer as `停机漏错`!):
        //    `令值为读数以算；返继值` MUST compute `12 + 1 = 13` (NOT short-circuit with `12`!).
        assert.equal(ex['读数'](freshBudget()), 12n);
        assert.equal(ex['调读数加一'](freshBudget()), 13n, '令值为读数以算；返继值 must return 13, not 12');

        // 2. Budget-charging `自然数` helper `计步读十二(算)` charges 1 step and returns `12`:
        //    with ample budget caller returns `13`; with exhausted step budget `计步读十二` itself
        //    propagates `步数逾限错` (`44`).
        const bStepOk = freshBudget({ maxStep: 5 });
        assert.equal(ex['调计步加一'](bStepOk), 13n, 'budget-charging numeric helper must still return 13 to caller');
        assert.equal(mem64()[Number(bStepOk) / 8 + 1], 1n, '计步读十二 must charge 已用步数 = 1');

        // 3. Field-reading `自然数` helper `读已用步(算)` when `已用步数 == 12` returns `12`,
        //    and caller `调已用步加一` returns `13`!
        const bTwelve = freshBudget({ maxStep: 64 });
        mem64()[Number(bTwelve) / 8 + 1] = 12n;
        assert.equal(ex['调已用步加一'](bTwelve), 13n, 'field-reading numeric helper returning 12 must yield 13 after 返继值');

        // 4. Source-level `空字列` inside `愿许纤以空字列` compares equal (`1`) to zero-length `[0, ptr]` header!
        const srcEmptyWish = ex['建空愿纤']();
        const hdrEmptyWish = allocWords([tagYuanXu, strHeader('')]);
        assert.equal(ex['判纤式逐字相等'](srcEmptyWish, hdrEmptyWish, freshBudget()), 1n);

        // 5. All `判阶不逾` budget-exhaustion error tags (`45`, `47`, `46`) still propagate cleanly!
        const one = USucc(U0());
        assert.equal(errVisit, 45n);
        assert.equal(errDepth, 46n);
        assert.equal(errBranch, 47n);
        assert.equal(ex['判阶不逾'](one, U0(), freshBudget({ maxVisit: 0 })), 45n);
        assert.equal(ex['判阶不逾'](one, U0(), freshBudget({ maxBranch: 0 })), 47n);
        assert.equal(ex['判阶不逾'](one, U0(), freshBudget({ maxDepth: 0 })), 46n);
        "#,
    );
}

/// Regression tests for both Astra Round-2 re-audit counterexamples against heuristic
/// return-domain inference, verified live via out-of-band mutable WASM `i32` global `g_kernel_err`:
///   (a) `计步读十二` (`扣预算步以算；返十二。`) with `maxStep = 0`: `调计步加一` MUST propagate
///       `步数逾限错` (`44`, NEVER `44 + 1 = 45`!), while with ample `maxStep` it returns `13`
///       with `g_kernel_err == 0`.
///   (b) A purely numeric `核预算`-taking helper with two branches returning `十二` (`12`) and `零`
///       (`0`): caller `令值为…以算；返继值` MUST return `13` (when branch returns `12`, NEVER
///       `12`!) and `1` (when branch returns `0`), while `判阶不逾(阶继(阶零), 阶零)` under
///       `maxVisit = 0` / `maxBranch = 0` / `maxDepth = 0` still returns `45` / `47` / `46`.
#[test]
fn out_of_band_g_kernel_err_global_closes_both_numeric_vs_error_counterexamples() {
    let mut loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let probe_src = r#"
立运曰计步读十二，入算属核预算：
  扣预算步以算；
  返十二。乃止。

立运曰调计步加一，入算属核预算：
  令值为计步读十二以算；
  返继值。乃止。

立运曰择枝读十二或零，入择属然否、算属核预算：
  分择为枝：
    或属然，返十二；
    或属否，返零；
    合归。乃止。

立运曰调择枝加一，入择属然否、算属核预算：
  令值为择枝读十二或零以择与算；
  返继值。乃止。
"#;
    loaded.push((String::from("二反例探针.wen4"), String::from(probe_src)));
    let (art, diags) = compile_wen4_to_wasm_with_diagnostics(&load_kernel_refs(&loaded))
        .expect("compile wen4-kernel + out-of-band g_kernel_err counterexample probes");
    for name in ["计步读十二", "调计步加一", "择枝读十二或零", "调择枝加一", "判阶不逾"] {
        let r = diags.routines.iter().find(|r| r.name == name).expect(name);
        assert!(r.is_clean(), "{name} must compile with 0 drops & 0 fallbacks, got {r:?}");
    }

    run_kernel_js(
        "wen4_out_of_band_g_kernel_err",
        &art.wasm_bytes,
        r#"
        assert.ok(ex.g_kernel_err instanceof WebAssembly.Global, 'g_kernel_err WASM global must be exported');

        // Counterexample (a): `计步读十二` with `maxStep = 0` vs ample `maxStep`:
        // Exhausted `maxStep = 0` MUST set `g_kernel_err = 44` (`步数逾限错`) and `调计步加一` MUST
        // short-circuit immediately with `44n` (NEVER executing `返继值` to produce `45n`!).
        const errStep = ex['扣预算步'](probeB());
        assert.equal(errStep, 44n);
        const bStepZero = freshBudget({ maxStep: 0 });
        assert.equal(ex['调计步加一'](bStepZero), 44n, '调计步加一 at maxStep=0 must return 44 (步数逾限错), never 45');
        assert.equal(ex.g_kernel_err.value, 44, 'g_kernel_err must record 44 on maxStep exhaustion');
        assert.equal(mem64()[Number(bStepZero) / 8 + 1], 0n, 'exhausted 扣预算步 must not advance 已用步数');

        // Immediately following call with ample `maxStep` resets `g_kernel_err = 0` and returns `13n`!
        const bStepAmple = freshBudget({ maxStep: 5 });
        assert.equal(ex['调计步加一'](bStepAmple), 13n, '调计步加一 with ample maxStep must return 13');
        assert.equal(ex.g_kernel_err.value, 0, 'g_kernel_err must be 0 on normal numeric return 12 -> 13');
        assert.equal(mem64()[Number(bStepAmple) / 8 + 1], 1n);

        // Counterexample (b): Purely numeric `核预算`-taking helper with two branches returning `12` and `0`:
        assert.equal(ex['择枝读十二或零'](1n, freshBudget()), 12n);
        assert.equal(ex.g_kernel_err.value, 0);
        assert.equal(ex['调择枝加一'](1n, freshBudget()), 13n, 'branch returning 12 must yield 13 after 返继值, never 12');
        assert.equal(ex.g_kernel_err.value, 0);
        assert.equal(ex['择枝读十二或零'](0n, freshBudget()), 0n);
        assert.equal(ex['调择枝加一'](0n, freshBudget()), 1n, 'branch returning 0 must yield 1 after 返继值');
        assert.equal(ex.g_kernel_err.value, 0);

        // Kernel budget-exhaustion errors on `判阶不逾(阶继(阶零), 阶零)` still propagate `45 / 47 / 46`:
        const one = USucc(U0());
        assert.equal(ex['判阶不逾'](one, U0(), freshBudget({ maxVisit: 0 })), 45n);
        assert.equal(ex.g_kernel_err.value, 45);
        assert.equal(ex['判阶不逾'](one, U0(), freshBudget({ maxBranch: 0 })), 47n);
        assert.equal(ex.g_kernel_err.value, 47);
        assert.equal(ex['判阶不逾'](one, U0(), freshBudget({ maxDepth: 0 })), 46n);
        assert.equal(ex.g_kernel_err.value, 46);

        // Subsequent numeric helper call still resets `g_kernel_err = 0` cleanly:
        assert.equal(ex['调择枝加一'](1n, freshBudget()), 13n);
        assert.equal(ex.g_kernel_err.value, 0);
        "#,
    );
}

/// Controlled isolated micro-repro of the `求…为…` binding + `扣遍访数/若败即返` lowering
/// pattern (A/B comparing repaired execution vs a dropped-clause baseline on synthetic
/// `核常偏序` / `建阶形` routines).
///
/// Attribution note: this synthetic A/B isolates the two lowering patterns; it is not the live
/// kernel. The real `核层阶.wen4:117-128` (`判阶不逾` L125), including its `采右阶极参`
/// (`核层阶.wen4:62-73`) collection, now compiles clean and runs live in
/// `kernel_universe_algebra_and_fiber_tightening_execute_live_in_wasm` and, under exhausted
/// budgets, in `kernel_level_leq_budget_exhaustion_never_accepts_in_live_wasm`.
#[test]
fn isolated_micro_repro_qiu_binding_and_budget_guard_lowering_ab() {
    // Controlled isolated A/B micro-repro of two clause-lowering patterns:
    //   1. `求<var>为<expr>` binding feeding `规整阶不逾` (same syntactic pattern as L125, isolated
    //      here via synthetic `建阶形` / `核常偏序`; the live `采右阶极参` + L125 pipeline runs above)
    //   2. `扣遍访数以算，若败即返遍访逾限错` budget-guard short-circuit (same pattern as L22)
    let executed_src = r#"
立定域曰规整阶形，具常偏置属自然数、参偏置序阵属序阵。
立定域曰核预算，具最大遍数属自然数、已用遍数属自然数。
立型曰核误码：
  或曰遍访逾限错。

立运曰建阶形，入常值属自然数：
  返规整阶形以常值与零。乃止。

立运曰规整阶不逾，入甲形、乙形皆属规整阶形：
  若甲形之常偏置逾乙形之常偏置则返否；
  返然。乃止。

立运曰扣遍访数，入算属核预算：
  令新遍为算之已用遍数益一；
  分新遍逾算之最大遍数与否为枝：
    或属然，返遍访逾限错；
    或属否，易算之已用遍数为新遍，返通；
    合归。乃止。

立运曰核常偏序，入甲常、乙常皆属自然数、算属核预算：
  扣遍访数以算，若败即返遍访逾限错；
  求甲形为建阶形以甲常；
  求乙形为建阶形以乙常；
  若非规整阶不逾以甲形与乙形则立返否；
  返然。乃止。
"#;

    // Strict compilation proves ZERO silent drops and ZERO fallback reads on the repaired clauses!
    let exec_art = compile_wen4_to_wasm_strict(&[("executed.wen4", executed_src)])
        .expect("repaired 求…为… + 扣遍访数以算 + 若败即返… must pass strict compilation cleanly");

    // Pre-fix baseline: the exact same routine when those three clauses are silently dropped as NoOp
    // (leaving `算之已用遍数` untouched and `甲形`/`乙形` falling back to zeroed locals).
    let dropped_src = executed_src
        .replace(
            "  扣遍访数以算，若败即返遍访逾限错；",
            "  默记预算未执行；",
        )
        .replace("  求甲形为建阶形以甲常；", "  默记甲形未求；")
        .replace("  求乙形为建阶形以乙常；", "  默记乙形未求；");
    let (drop_art, drop_diags) =
        compile_wen4_to_wasm_with_diagnostics(&[("dropped.wen4", &dropped_src)])
            .expect("plain compile accepts dropped baseline");
    let drop_fn = drop_diags
        .routines
        .iter()
        .find(|r| r.name == "核常偏序")
        .expect("核常偏序");
    assert_eq!(drop_fn.noop_clauses.len(), 3, "baseline must drop all 3 clauses");
    assert!(
        drop_fn.fallbacks.iter().any(|f| f.text == "甲形")
            && drop_fn.fallbacks.iter().any(|f| f.text == "乙形"),
        "baseline must exhibit zero-fallback reads on 甲形 and 乙形"
    );

    let exec_path = std::env::temp_dir().join(format!("wen4_ab_exec_{}.wasm", std::process::id()));
    let drop_path = std::env::temp_dir().join(format!("wen4_ab_drop_{}.wasm", std::process::id()));
    fs::write(&exec_path, &exec_art.wasm_bytes).unwrap();
    fs::write(&drop_path, &drop_art.wasm_bytes).unwrap();
    let out = Command::new("node")
        .arg("--no-maglev")
        .arg("-e")
        .arg(
            r#"
        const assert = require('node:assert/strict');
        const fs = require('node:fs');
        const exExec = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1])), {}).exports;
        const exDrop = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[2])), {}).exports;

        function setupBudget(ex, maxVisit) {
          const mem64 = new BigInt64Array(ex.memory.buffer);
          const ptr = 65536n;
          mem64[Number(ptr) / 8 + 0] = BigInt(maxVisit);
          mem64[Number(ptr) / 8 + 1] = 0n;
          return { ptr, used: () => mem64[Number(ptr) / 8 + 1] };
        }

        // Case 1: 甲常=5 > 乙常=2 (MUST be rejected: 0 = 否).
        // Executed: 求甲形/求乙形 bind real records -> returns 0 (否), charges 已用遍数 = 1.
        // Dropped:  甲形=0, 乙形=0 -> 规整阶不逾(0,0) FALSELY returns 1 (然), 已用遍数 stays 0!
        const bExec1 = setupBudget(exExec, 1);
        const bDrop1 = setupBudget(exDrop, 1);
        assert.equal(exExec['核常偏序'](5n, 2n, bExec1.ptr), 0n, 'executed must reject 5 <= 2');
        assert.equal(bExec1.used(), 1n, 'executed must charge 已用遍数 = 1');
        assert.equal(exDrop['核常偏序'](5n, 2n, bDrop1.ptr), 1n, 'dropped baseline falsely accepts 5 <= 2');
        assert.equal(bDrop1.used(), 0n, 'dropped baseline leaves 已用遍数 = 0');

        // Case 2: Valid order 2 <= 5 with budget exhausted (maxVisit=1, already used 1):
        // Executed: returns 遍访逾限错 (tag 10), leaves 已用遍数 = 1.
        // Dropped:  ignores budget completely and still returns 1 (然)!
        assert.equal(exExec['核常偏序'](2n, 5n, bExec1.ptr), 10n, 'executed must fail with 遍访逾限错');
        assert.equal(bExec1.used(), 1n);
        assert.equal(exDrop['核常偏序'](2n, 5n, bDrop1.ptr), 1n, 'dropped baseline ignores budget exhaustion');

        // Case 3: Valid order 2 <= 5 with fresh budget: executed accepts (1 = 然) and charges 已用遍数 = 1.
        const bExec2 = setupBudget(exExec, 2);
        assert.equal(exExec['核常偏序'](2n, 5n, bExec2.ptr), 1n, 'executed accepts valid 2 <= 5');
        assert.equal(bExec2.used(), 1n);
        "#,
        )
        .arg(&exec_path)
        .arg(&drop_path)
        .output();
    let _ = fs::remove_file(&exec_path);
    let _ = fs::remove_file(&drop_path);
    let out = out.expect("Node required to execute A/B behavioral trace");
    assert!(
        out.status.success(),
        "A/B trace failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn compiler_stage1_wasm_stays_byte_identical_to_bootstrap_fixed_point() {
    let loaded = load_dir_sources("wen4-compiler", &COMPILER_FILES);
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();

    // 1. Unconditional clean-checkout check: deterministic Rust compilation + zero-import/zero-float.
    let stage1 = compile_wen4_to_wasm(&refs).expect("compile wen4-compiler (round 1)");
    let stage1_again = compile_wen4_to_wasm(&refs).expect("compile wen4-compiler (round 2)");
    assert_eq!(
        stage1.wasm_bytes, stage1_again.wasm_bytes,
        "daoli-wen4-exec compiler output must be deterministic across repeated compilations"
    );
    verify_zero_import_zero_float(&stage1.wasm_bytes)
        .expect("stage1 compiler wasm must satisfy zero-import & zero-float gate");

    // 2. Unconditional clean-checkout self-hosting fixed-point check in Node (using only
    //    git-tracked `wen4-compiler/*.wen4` and `runtime/daoli_host.mjs`; never depends on
    //    gitignored `wen/web/dist/`): proves `WebAssembly.validate`, zero-import, zero-float,
    //    and bit-for-bit `stage1 == stage2 == stage3` in memory.
    let tmp_stage1 = std::env::temp_dir().join(format!(
        "wen4_bootstrap_stage1_{}.wasm",
        std::process::id()
    ));
    fs::write(&tmp_stage1, &stage1.wasm_bytes).expect("write temp stage1 wasm");
    let root = wen_root();
    let out = Command::new("node")
        .arg("--no-maglev")
        .arg("--input-type=module")
        .arg("-e")
        .arg(
            r#"
        import assert from 'node:assert/strict';
        import fs from 'node:fs';
        import path from 'node:path';
        import { pathToFileURL } from 'node:url';

        const stage1Path = process.argv[1];
        const wenRoot = process.argv[2];
        const { scanZeroFloatWasm } = await import(
          pathToFileURL(path.join(wenRoot, 'runtime', 'daoli_host.mjs')).href
        );

        const COMPILER_FILES = [
          '编词法.wen4',
          '编句法.wen4',
          '编一动擦除.wen4',
          '编规范形.wen4',
          '编机码发射.wen4',
          '编主入口.wen4',
        ];
        const compSource = COMPILER_FILES
          .map((f) => fs.readFileSync(path.join(wenRoot, 'wen4-compiler', f), 'utf8'))
          .join('\n');

        function auditWasm(bytes, label) {
          assert.equal(WebAssembly.validate(bytes), true, `${label}: WebAssembly.validate failed`);
          scanZeroFloatWasm(bytes, label);
          const mod = new WebAssembly.Module(bytes);
          assert.equal(WebAssembly.Module.imports(mod).length, 0, `${label}: expected 0 imports`);
          return mod;
        }

        function selfCompile(compilerBytes, label) {
          const mod = auditWasm(compilerBytes, `${label} (host)`);
          const ex = new WebAssembly.Instance(mod, {}).exports;
          const srcBytes = new TextEncoder().encode(compSource);
          const srcPtr = ex.wen4_alloc(srcBytes.length);
          assert.ok(srcPtr >= 4096, `${label}: invalid alloc ptr ${srcPtr}`);
          new Uint8Array(ex.memory.buffer, srcPtr, srcBytes.length).set(srcBytes);
          const packed = ex.wen4_compile(srcPtr, srcBytes.length);
          const outPtr = Number(packed >> 32n);
          const outLen = Number(packed & 0xffffffffn);
          assert.ok(outLen > 0, `${label}: wen4_compile returned empty output`);
          return new Uint8Array(ex.memory.buffer, outPtr, outLen).slice();
        }

        const stage1Bytes = new Uint8Array(fs.readFileSync(stage1Path));
        auditWasm(stage1Bytes, 'stage1');
        const stage2Bytes = selfCompile(stage1Bytes, 'stage1->stage2');
        auditWasm(stage2Bytes, 'stage2');
        const stage3Bytes = selfCompile(stage2Bytes, 'stage2->stage3');
        auditWasm(stage3Bytes, 'stage3');

        assert.equal(
          Buffer.compare(Buffer.from(stage1Bytes), Buffer.from(stage2Bytes)),
          0,
          'stage1 != stage2'
        );
        assert.equal(
          Buffer.compare(Buffer.from(stage2Bytes), Buffer.from(stage3Bytes)),
          0,
          'stage2 != stage3'
        );
        "#,
        )
        .arg(&tmp_stage1)
        .arg(&root)
        .output();
    let _ = fs::remove_file(&tmp_stage1);
    let out = out.expect("Node required for self-contained Stage 1/2/3 bootstrap fixed-point check");
    assert!(
        out.status.success(),
        "self-contained bootstrap fixed-point check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // 3. Optional dist sync check: when gitignored `wen/web/dist/wen4_compiler_stage1.wasm`
    //    exists locally, verify it has not drifted from the freshly compiled Stage 1 bytes.
    let dist_stage1 = root
        .join("web")
        .join("dist")
        .join("wen4_compiler_stage1.wasm");
    if dist_stage1.exists() {
        let on_disk = fs::read(&dist_stage1).expect("read existing wen4_compiler_stage1.wasm");
        assert_eq!(
            stage1.wasm_bytes, on_disk,
            "on-disk wen/web/dist/wen4_compiler_stage1.wasm drifted from freshly compiled Stage 1 output"
        );
    }
}
