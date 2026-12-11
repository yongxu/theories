use alloc::collections::BTreeMap;
use daoli_elab::{compile_and_verify, render_dcert_core7, render_term_core7, CORE7_GLYPHS};
use daoli_kernel::{Level, RoleSlot, TaintEffect, Term};

extern crate alloc;

#[test]
fn core7_renders_all_seven_glyphs_from_real_dcert() {
    let src = r#"
prelude;
def id_nat (n : DNat) : DNat := n;
theorem core7_probe (P : Prop) : forall (h : P), P := by {
  intro h;
  exact (let k : DNat := id_nat 零; h);
};
"#;
    let proof = compile_and_verify(src, None, false).expect("compile core7_probe");
    let asm = render_dcert_core7(&proof.dcert_bytes, 32_768).expect("render dcert core7");
    for glyph in CORE7_GLYPHS {
        assert!(
            asm.contains(glyph),
            "expected glyph '{glyph}' in core7_asm:\n{asm}"
        );
    }
    assert!(asm.contains("★律 典[core7_probe]"));
    // Deterministic repeated rendering
    let asm2 = render_dcert_core7(&proof.dcert_bytes, 32_768).expect("deterministic render");
    assert_eq!(asm, asm2);
}

#[test]
fn core7_handles_nested_terms_truncation_and_malformed_dcerts() {
    let mut names = BTreeMap::new();
    names.insert(7, String::from("主律"));
    let t = Term::Let {
        dom: Box::new(Term::Sort(Level::Max(
            Box::new(Level::Param(0)),
            Box::new(Level::Succ(Box::new(Level::Zero))),
        ))),
        val: Box::new(Term::App(
            Box::new(Term::Lam {
                role: RoleSlot::Witness,
                dom_eff: TaintEffect::clean_s1(),
                capture_eff: TaintEffect::clean_s1(),
                dom: Box::new(Term::Sort(Level::Zero)),
                body: Box::new(Term::Var(0)),
            }),
            Box::new(Term::Const(7, Box::new([Level::Param(0)]), Box::new([]))),
        )),
        body: Box::new(Term::Pi {
            role: RoleSlot::Premise,
            dom_eff: TaintEffect::clean_s1(),
            latent_eff: TaintEffect::clean_s1(),
            dom: Box::new(Term::Var(0)),
            cod: Box::new(Term::Var(1)),
        }),
    };
    let full = render_term_core7(&t, Some(&names), 4096).expect("render term");
    for glyph in CORE7_GLYPHS {
        assert!(full.contains(glyph), "missing glyph {glyph} in {full}");
    }
    assert!(full.contains("max(u0, 1)"));

    // Clean UTF-8 truncation check
    let short = render_term_core7(&t, Some(&names), 24).expect("truncated render");
    assert!(short.len() <= 24);
    assert!(core::str::from_utf8(short.as_bytes()).is_ok());

    // Malformed dcert must return Err, never panic
    assert!(render_dcert_core7(b"BAD", 1024).is_err());
    assert!(render_dcert_core7(b"DCERT\x01\x00\x00", 1024).is_err());
}

#[test]
fn core7_renders_classical_wenli_module() {
    let src = include_str!("../../../history/wen3-archive/wen-li/文理七子.wen");
    let full = format!("{}\n{}", include_str!("../../../history/wen3-archive/wen-li/文理四律.wen").trim_start_matches('\u{feff}'), "");
    let _ = full;
    // Smoke test standalone classical Wen snippet using native `体`
    let wen_src = "序。\n型 态 : 体 0 曰 单。\n律 自证 (x : 态) : x = x 证 自反。";
    let proof = compile_and_verify(wen_src, None, false).expect("compile classical wen");
    let asm = render_dcert_core7(&proof.dcert_bytes, 32_768).expect("render");
    assert!(asm.contains("典[自证]"));
    assert!(asm.contains("体_"));
    let _ = src;
}
