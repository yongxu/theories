//! Execute the exact bytes produced by this test, never a cached distribution.
use daoli_wen4_exec::{compile_wen4_to_wasm, erase_module, parse_wen4_sources};
use std::{fs, process::Command};
const SOURCE: &str = include_str!("../../../tests/wen4_corpus/09_ranked_exec_promote_yong.wen4");

#[test]
fn only_the_named_loop_may_be_promoted() {
    for row in include_str!("../../../tests/fixtures/countdown_edits.tsv").lines() {
        let (a, b) = row.split_once('\t').unwrap();
        let src = SOURCE.replace(a, b);
        assert_ne!(src, SOURCE);
        assert!(compile_wen4_to_wasm(&[("changed", &src)]).is_err(), "{b}");
    }
    let changed = SOURCE.replace("不逾初储", "不逾零");
    assert!(compile_wen4_to_wasm(&[("zero", &changed)]).is_err());
    let renamed = SOURCE.replace("现储", "余量").replace("步数", "次数");
    assert_eq!(
        compile_wen4_to_wasm(&[("rename", &renamed)])
            .unwrap()
            .sidecar
            .promoted_yong_fns,
        vec!["算器历步"]
    );
    let mut parsed = parse_wen4_sources(&[("positive", SOURCE)]).unwrap();
    parsed.exec_fns[0].body.pop();
    assert!(erase_module(parsed).is_err());
    let mixed = format!("立运曰算器，入甲属自然数：返甲。乃止。\n{SOURCE}");
    let art = compile_wen4_to_wasm(&[("mixed", &mixed)]).unwrap();
    assert_eq!(art.sidecar.promoted_yong_fns, vec!["算器历步"]);
    assert!(art.sidecar.wall_taint.has_eff);
}

#[test]
fn execute_at_the_signed_integer_boundary() {
    let art = compile_wen4_to_wasm(&[("count", SOURCE)]).unwrap();
    let path = std::env::temp_dir().join(format!("WenSteps_{}.wasm", std::process::id()));
    fs::write(&path, art.wasm_bytes).unwrap();
    let out = Command::new("node")
        .arg("-e")
        .arg(
            r#"
        const assert=require('node:assert/strict')
        const mod=new WebAssembly.Module(require('node:fs').readFileSync(process.argv[1]))
        const x=new WebAssembly.Instance(mod).exports
        const run=x['算器历步']
        assert.equal(x.wen4_meta_has_eff(),0)
        assert.equal(run(10n,2n),4n)
        for (let n=0n;n<=64n;n++) for (let c=1n;c<=16n;c++)
            assert.equal(run(n,c),n===0n ? 0n : (n-1n)/c)
        assert.equal(run(0x7fffffffffffffffn,0x7ffffffffffffffen),1n)
        // Do not exercise a nonterminating unguarded input before checking
        // the zero-cost guard on an input that would return immediately.
        assert.throws(()=>run(0n,0n),WebAssembly.RuntimeError)
        assert.throws(()=>run(-1n,1n),WebAssembly.RuntimeError)
        assert.throws(()=>run(-2n,-1n),WebAssembly.RuntimeError)
    "#,
        )
        .arg(&path)
        .output();
    fs::remove_file(path).unwrap();
    let out = out.expect("Node required to execute the emitted WebAssembly");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
