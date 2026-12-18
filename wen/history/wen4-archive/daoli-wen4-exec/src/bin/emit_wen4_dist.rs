//! Emit deterministic zero-import, zero-float `wasm32` artifacts for Wen 4.0 M5:
//! - `wen/web/dist/wen4_kernel.wasm` (compiled from all 6 files in `wen/wen4-kernel/`)
//! - `wen/web/dist/wen4_compiler_stage1.wasm` (compiled from all 6 files in `wen/wen4-compiler/`)
//! - `target/wen4_08_gcd.wasm` and `target/wen4_09_promote.wasm` (for live Node 23 execution tests)

use std::fs;
use std::path::PathBuf;

use daoli_wen4_exec::compile_wen4_to_wasm;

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
}

fn load_dir(subdir: &str, files: &[&str]) -> Vec<(String, String)> {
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

fn main() {
    let root = wen_root();
    let dist_dir = root.join("web").join("dist");
    let target_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target");
    fs::create_dir_all(&dist_dir).expect("create dist dir");
    fs::create_dir_all(&target_dir).expect("create target dir");

    // 1. Compile wen/wen4-kernel/ -> wen/web/dist/wen4_kernel.wasm
    let k_src = load_dir("wen4-kernel", &KERNEL_FILES);
    let k_refs: Vec<(&str, &str)> = k_src.iter().map(|(n, s)| (n.as_str(), s.as_str())).collect();
    let k_art = compile_wen4_to_wasm(&k_refs).expect("compile wen4-kernel");
    let k_out = dist_dir.join("wen4_kernel.wasm");
    fs::write(&k_out, &k_art.wasm_bytes).expect("write wen4_kernel.wasm");
    println!(
        "EMITTED wen4_kernel.wasm: {} bytes, {} fns, records={}, adts={}",
        k_art.wasm_bytes.len(),
        k_art.exported_fn_names.len(),
        k_art.sidecar.record_count,
        k_art.sidecar.adt_count
    );

    // 2. Compile wen/wen4-compiler/ -> wen/web/dist/wen4_compiler_stage1.wasm
    let c_src = load_dir("wen4-compiler", &COMPILER_FILES);
    let c_refs: Vec<(&str, &str)> = c_src.iter().map(|(n, s)| (n.as_str(), s.as_str())).collect();
    let c_art = compile_wen4_to_wasm(&c_refs).expect("compile wen4-compiler");
    let c_out = dist_dir.join("wen4_compiler_stage1.wasm");
    fs::write(&c_out, &c_art.wasm_bytes).expect("write wen4_compiler_stage1.wasm");
    println!(
        "EMITTED wen4_compiler_stage1.wasm: {} bytes, {} fns, records={}, adts={}",
        c_art.wasm_bytes.len(),
        c_art.exported_fn_names.len(),
        c_art.sidecar.record_count,
        c_art.sidecar.adt_count
    );

    // 3. Compile 08_turing_gcd_subtractive.wen4 & 09_ranked_exec_promote_yong.wen4 -> target/
    let src08 = fs::read_to_string(
        root.join("tests")
            .join("wen4_corpus")
            .join("08_turing_gcd_subtractive.wen4"),
    )
    .expect("read 08");
    let art08 = compile_wen4_to_wasm(&[("08_turing_gcd_subtractive.wen4", &src08)])
        .expect("compile 08");
    fs::write(target_dir.join("wen4_08_gcd.wasm"), &art08.wasm_bytes).expect("write 08 wasm");
    println!(
        "EMITTED target/wen4_08_gcd.wasm: {} bytes, fns={:?}",
        art08.wasm_bytes.len(),
        art08.exported_fn_names
    );

    let src09 = fs::read_to_string(
        root.join("tests")
            .join("wen4_corpus")
            .join("09_ranked_exec_promote_yong.wen4"),
    )
    .expect("read 09");
    let art09 = compile_wen4_to_wasm(&[("09_ranked_exec_promote_yong.wen4", &src09)])
        .expect("compile 09");
    fs::write(target_dir.join("wen4_09_promote.wasm"), &art09.wasm_bytes).expect("write 09 wasm");
    println!(
        "EMITTED target/wen4_09_promote.wasm: {} bytes, fns={:?}, has_eff={}",
        art09.wasm_bytes.len(),
        art09.exported_fn_names,
        art09.sidecar.wall_taint.has_eff
    );
}
