//! Live WASM32 behavioral trace tests and self-contained compiler bootstrap checks.
//!
//! 1. **Live 6-file `wen4-kernel/` behavioral witnesses**
//!    (`kernel_dropped_budget_and_depth_clauses_now_execute_in_live_wasm`): executes the
//!    unmodified 6-file `wen/wen4-kernel/` WASM freshly compiled from source in Node:
//!    - `核层阶.wen4:22` (`核阶参作用域`): visit-budget enforcement (`已用遍数 0 -> 3` + `遍访逾限错`)
//!    - `核施域.wen4::判纤式收紧内层`: depth short-circuit (`深度逾限错`) and visit-budget enforcement (`0 -> 4` + `遍访逾限错`)
//!    - `核项归约.wen4` (`弱首正规归约`, `推项之型`): step-budget enforcement (`已用步数 0 -> 1 -> 2` + `步数逾限错`)
//! 2. **Controlled isolated micro-repro** (`isolated_micro_repro_qiu_binding_and_budget_guard_lowering_ab`):
//!    synthetic `核常偏序` / `建阶形` A/B test isolating the `求…为…` binding + `扣遍访数/若败即返`
//!    lowering pattern. Real `核层阶.wen4:117-128` `判阶不逾` (L125) is NOT executed live because
//!    upstream `采右阶极参` (`核层阶.wen4:62-73`) still has dropped stack operations tracked in
//!    `wen/spec/exec_noop_ledger.json`.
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

    // Lowering-only diagnostic check for `核层阶.wen4:117-128` (`判阶不逾`): the recovered
    // `扣阶枝数`/`施采右阶极参`/`求甲形`/`求乙形` clauses are no longer NoOp, and `甲形`/`乙形`
    // no longer emit zero-fallback reads. Real `判阶不逾` L125 is NOT invoked live below because
    // upstream `采右阶极参` (`核层阶.wen4:62-73`) still has dropped stack ops in
    // `wen/spec/exec_noop_ledger.json` (blocking end-to-end live L125 execution).
    let leq_diag = diags
        .routines
        .iter()
        .find(|r| r.name == "判阶不逾")
        .expect("判阶不逾");
    for recovered in [
        "扣阶枝数以算",
        "施采右阶极参以甲阶、枝参序阵与算",
        "施采右阶极参以乙阶、枝参序阵与算",
        "求甲形为枝上求规整阶以甲阶、枝赋表与算",
        "求乙形为枝上求规整阶以乙阶、枝赋表与算",
    ] {
        assert!(
            !leq_diag.noop_clauses.iter().any(|c| c == recovered),
            "判阶不逾 must no longer drop `{recovered}`"
        );
    }
    assert!(
        !leq_diag
            .fallbacks
            .iter()
            .any(|f| f.text == "甲形" || f.text == "乙形"),
        "判阶不逾 must bind 甲形/乙形 via 求…为… instead of zero fallback reads"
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

        // (A) 核层阶.wen4::核阶参作用域 — previously dropped `扣遍访数以算` and `若败即返遍访逾限错`!
        // With maxVisit=3, the loop now charges 已用遍数 0 -> 1 -> 2 -> 3 and terminates with 遍访逾限错.
        const scopeBudget = 1048704n;
        writeBudget(scopeBudget, { maxStep: 10, usedStep: 0, maxVisit: 3, usedVisit: 0, maxBranch: 10, usedBranch: 0, maxDepth: 10 });
        const scopeRes = ex['核阶参作用域'](0n, 0n, scopeBudget);
        assert.equal(scopeRes, errVisit, '核阶参作用域 must terminate with 遍访逾限错 when visit budget is exhausted');
        assert.equal(readField(scopeBudget, 3), 3n, '核阶参作用域 must mutate 算之已用遍数 from 0 to 3');

        // (B) 核施域.wen4::判纤式收紧内层 — previously dropped both `核深度界以算与现深` and `扣遍访数以算`
        //     and read undefined zeroed local `败`, ignoring depth limits and looping forever inside
        //     `判纤式逐字相等` because visit-budget exhaustion was never checked!
        const tightBudget = 1048832n;
        writeBudget(tightBudget, { maxStep: 10, usedStep: 0, maxVisit: 4, usedVisit: 0, maxBranch: 10, usedBranch: 0, maxDepth: 5 });

        // Depth overflow: 现深=6 > 最大深度=5 -> must return 判误(深度逾限错) and NOT charge 已用遍数.
        const depthRes = ex['判纤式收紧内层'](0n, 0n, 6n, tightBudget);
        assert.ok(depthRes >= 4096n, 'expected heap-allocated 判误(深度逾限错) ADT cell');
        const panWuTag = mem64[Number(depthRes) / 8];
        assert.equal(mem64[Number(depthRes) / 8 + 1], errDepth, 'payload must be 深度逾限错');
        assert.equal(readField(tightBudget, 3), 0n, 'depth short-circuit must happen before 扣遍访数');

        // Within depth (现深=2 <= 5, maxVisit=4): charges 已用遍数 0 -> 1 in 判纤式收紧内层:57,
        // enters 判纤式逐字相等:45 which charges 1 -> 2 -> 3 -> 4, then terminates with 判误(遍访逾限错)
        // and propagates it back through `或属判误，返同果`!
        const visitRes = ex['判纤式收紧内层'](0n, 0n, 2n, tightBudget);
        assert.ok(visitRes >= 4096n, 'must return heap-allocated 判误(遍访逾限错)');
        assert.equal(mem64[Number(visitRes) / 8], panWuTag);
        assert.equal(mem64[Number(visitRes) / 8 + 1], errVisit, 'payload must be 遍访逾限错');
        assert.equal(readField(tightBudget, 3), 4n, 'must charge 算之已用遍数 up to 最大遍数 = 4');

        // Subsequent call on already-exhausted budget fails immediately at 判纤式收紧内层:57 without overflowing 已用遍数.
        const visitRes2 = ex['判纤式收紧内层'](0n, 0n, 2n, tightBudget);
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

/// Controlled isolated micro-repro of the `求…为…` binding + `扣遍访数/若败即返` lowering
/// pattern (A/B comparing repaired execution vs a dropped-clause baseline on synthetic
/// `核常偏序` / `建阶形` routines).
///
/// Attribution note: this is NOT live execution of real `核层阶.wen4:117-128` (`判阶不逾` L125).
/// In the real 6-file `wen4-kernel/`, `判阶不逾` calls `采右阶极参` (`核层阶.wen4:62-73`) first,
/// whose explicit-stack operations and loop condition remain dropped/fallback in
/// `wen/spec/exec_noop_ledger.json`. The live 6-file `wen4-kernel/` witnesses are in
/// `kernel_dropped_budget_and_depth_clauses_now_execute_in_live_wasm` (`核层阶.wen4:22`
/// `核阶参作用域`, `核施域.wen4::判纤式收紧内层`, and `核项归约.wen4`).
#[test]
fn isolated_micro_repro_qiu_binding_and_budget_guard_lowering_ab() {
    // Controlled isolated A/B micro-repro of two clause-lowering patterns:
    //   1. `求<var>为<expr>` binding feeding `规整阶不逾` (same syntactic pattern as L125, isolated
    //      from upstream `采右阶极参` dropped stack ops via synthetic `建阶形` / `核常偏序`)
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
