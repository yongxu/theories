use super::*;
use crate::classical::general::notation::fmt_gen_term;

fn parse_one(src: &str) -> R<Stmt> {
    let notations = NotationTable::new();
    let prec = PrecTable::new();
    let known = BTreeSet::new();
    parse_statement(src, 0, &notations, &prec, &known)
}

#[test]
fn parses_import_variants() {
    assert_eq!(parse_one("引 通用记法。").unwrap(), Stmt::Import("通用记法".into()));
    assert_eq!(parse_one("引 「通用记法」。").unwrap(), Stmt::Import("通用记法".into()));
    assert_eq!(parse_one("引 \"a/b.gwen\"。").unwrap(), Stmt::Import("a/b.gwen".into()));
    assert_eq!(parse_one("引 foo/bar-1。").unwrap(), Stmt::Import("foo/bar-1".into()));
    assert_eq!(parse_one("引。").unwrap_err().code, "E-GEN-SYNTAX");
    assert_eq!(parse_one("引 \"\"。").unwrap_err().code, "E-GEN-SYNTAX");
}

#[test]
fn parses_implicit_and_multi_name_binders_and_rejects_malformed() {
    let s = parse_one("定义 f {α : Type} {a, b : α} (c d : α) (e, f' : α) : α := a。").unwrap();
    let Stmt::Def { params, .. } = s else { panic!("expected Def") };
    assert_eq!(params.len(), 7);
    assert!(params[0].implicit && params[0].name == "α");
    assert!(params[1].implicit && params[1].name == "a");
    assert!(params[2].implicit && params[2].name == "b");
    assert!(!params[3].implicit && params[3].name == "c");
    assert!(!params[4].implicit && params[4].name == "d");
    assert!(!params[5].implicit && params[5].name == "e");
    assert!(!params[6].implicit && params[6].name == "f'");

    // Duplicate non-wildcard binder inside one group rejected
    assert_eq!(parse_one("定义 g (a a : 数) : 数 := a。").unwrap_err().code, "E-GEN-SYNTAX");
    assert_eq!(parse_one("定义 g {a, a : 数} : 数 := a。").unwrap_err().code, "E-GEN-SYNTAX");
    // Trailing comma before colon rejected
    assert_eq!(parse_one("定义 g (a, : 数) : 数 := a。").unwrap_err().code, "E-GEN-SYNTAX");
    // Wildcard repetition allowed
    assert!(parse_one("定义 g (_ _ : 数) : 数 := 0。").is_ok());
    // Implicit dependent arrow in term position
    let s2 = parse_one("定义 id_ty : 型 := {α : 型} → α → α。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s2 else { panic!("expected value") };
    assert_eq!(fmt_gen_term(&v), "(∀ {α : (Type 0)}, (α → α))");
}

#[test]
fn parses_untyped_lambda_and_quantifier_binders() {
    let s = parse_one("定义 f : T := λ x y => x。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert_eq!(fmt_gen_term(&v), "(λ (x : _) (y : _) => x)");

    let s = parse_one("定义 g : T := 函 x => x。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert_eq!(fmt_gen_term(&v), "(λ (x : _) => x)");

    let s = parse_one("定义 p : T := ∀ x y, P x y。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert_eq!(fmt_gen_term(&v), "(∀ (x : _) (y : _), (P x y))");

    let s = parse_one("定义 q : T := ∃ x, P x。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert!(matches!(v, GenTerm::App { .. }));
    assert!(fmt_gen_term(&v).contains("(λ (x : _) => (P x))"));

    // Mixed implicit + untyped
    let s = parse_one("定义 r : T := ∀ {α : Type} x, P α x。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert_eq!(fmt_gen_term(&v), "(∀ {α : (Type 0)} (x : _), (P α x))");
}

#[test]
fn parses_construct_hole_refl_rewrite_and_explicit_at() {
    let s = parse_one("定义 c1 : T := 成(a, b, c)。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert_eq!(
        v,
        GenTerm::Construct(vec![
            GenTerm::Ident("a".into()),
            GenTerm::Ident("b".into()),
            GenTerm::Ident("c".into()),
        ])
    );
    assert_eq!(fmt_gen_term(&v), "成(a, b, c)");

    let s = parse_one("定义 c2 : T := ⟨a, b⟩。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert_eq!(
        v,
        GenTerm::Construct(vec![GenTerm::Ident("a".into()), GenTerm::Ident("b".into())])
    );

    // Application with angle-bracket construct arg
    let s = parse_one("定义 c3 : T := f ⟨a, b⟩。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert!(matches!(v, GenTerm::App { .. }));

    // Standalone 成 not followed by `(` remains an ordinary identifier
    let s = parse_one("定义 c4 : T := 成 x。").unwrap();
    let Stmt::Def { value: Some(v), .. } = s else { panic!() };
    assert!(matches!(v, GenTerm::App { head, .. } if matches!(&*head, GenTerm::Ident(n) if n == "成")));

    // Empty constructs rejected
    assert_eq!(parse_one("定义 e1 : T := 成()。").unwrap_err().code, "E-GEN-SYNTAX");
    assert_eq!(parse_one("定义 e2 : T := ⟨⟩。").unwrap_err().code, "E-GEN-SYNTAX");

    // Hole & _x identifier distinction
    let s = parse_one("定义 h : T := f _ _x。").unwrap();
    let Stmt::Def { value: Some(GenTerm::App { args, .. }), .. } = s else { panic!() };
    assert_eq!(args, vec![GenTerm::Hole, GenTerm::Ident("_x".into())]);

    // Refl
    let s = parse_one("律曰 r : T := 展。").unwrap();
    let Stmt::Theorem { proof, .. } = s else { panic!() };
    assert_eq!(proof, GenTerm::Refl);

    // Rewrite / reverse rewrite
    let s = parse_one("律曰 rw1 : P := 换 h x 得 pf。").unwrap();
    let Stmt::Theorem { proof, .. } = s else { panic!() };
    assert!(matches!(proof, GenTerm::Rewrite { reverse: false, .. }));
    assert_eq!(fmt_gen_term(&proof), "换 (h x) 得 pf");

    let s = parse_one("律曰 rw2 : P := 逆换 h 得 pf。").unwrap();
    let Stmt::Theorem { proof, .. } = s else { panic!() };
    assert!(matches!(proof, GenTerm::Rewrite { reverse: true, .. }));
    assert_eq!(fmt_gen_term(&proof), "逆换 h 得 pf");

    // Missing 得 rejected
    assert_eq!(parse_one("律曰 rw3 : P := 换 h。").unwrap_err().code, "E-GEN-SYNTAX");

    // Bare `@name` explicit escape
    let s = parse_one("定义 ex : T := @foo a b。").unwrap();
    let Stmt::Def { value: Some(GenTerm::App { head, args }), .. } = s else { panic!() };
    assert_eq!(*head, GenTerm::Inst { name: "foo".into(), levels: vec![] });
    assert_eq!(args.len(), 2);

    let s = parse_one("定义 ex2 : T := g @foo。").unwrap();
    let Stmt::Def { value: Some(GenTerm::App { args, .. }), .. } = s else { panic!() };
    assert_eq!(args, vec![GenTerm::Inst { name: "foo".into(), levels: vec![] }]);
}

#[test]
fn parses_match_without_motive_and_eq_chain_forms() {
    // Match omitting `归 <motive>`
    let s = parse_one("定义 m : T := 析 x { | C (a) => a | D => b }。").unwrap();
    let Stmt::Def { value: Some(GenTerm::Match { motive, arms, .. }), .. } = s else { panic!() };
    assert_eq!(*motive, GenTerm::Omitted);
    assert_eq!(arms.len(), 2);

    // Unpack with 1 binder or 0 binders accepted at surface parse layer
    let s = parse_one("定义 u1 : T := 拆 x 得 (a); a。").unwrap();
    let Stmt::Def { value: Some(GenTerm::Unpack { binders, .. }), .. } = s else { panic!() };
    assert_eq!(binders, vec!["a"]);
    let s0 = parse_one("定义 u0 : T := 拆 x 得 (); a。").unwrap();
    let Stmt::Def { value: Some(GenTerm::Unpack { binders: b0, .. }), .. } = s0 else { panic!() };
    assert!(b0.is_empty());

    // Direct `起 ... 止` without `步证`, plus every EqJustification form
    let src = "律曰 ch : T := 起 a = b = c 由 展 = d 由 逆 h1 = e 由 换 h2 = f 由 逆换 h3 = g 由 pf 止。";
    let s = parse_one(src).unwrap();
    let Stmt::Theorem { proof: GenTerm::EqChain { steps, .. }, .. } = s else { panic!() };
    assert_eq!(steps.len(), 6);
    assert_eq!(steps[0].justification, EqJustification::DefEq);
    assert_eq!(steps[1].justification, EqJustification::DefEq);
    assert_eq!(steps[2].justification, EqJustification::SymProof(GenTerm::Ident("h1".into())));
    assert_eq!(
        steps[3].justification,
        EqJustification::Rewrite { eq: GenTerm::Ident("h2".into()), reverse: false, ctx: None }
    );
    assert_eq!(
        steps[4].justification,
        EqJustification::Rewrite { eq: GenTerm::Ident("h3".into()), reverse: true, ctx: None }
    );
    assert_eq!(steps[5].justification, EqJustification::Proof(GenTerm::Ident("pf".into())));

    // Contextual rewrite & sequential rewrite chains
    let src2 = "律曰 ch2 : T := 起 a = b 由 换 h1 于 (λ z => z) = c 由 换 [h2, 逆 h3 于 f] 止。";
    let s2 = parse_one(src2).unwrap();
    let Stmt::Theorem { proof: GenTerm::EqChain { steps: steps2, .. }, .. } = s2 else { panic!() };
    assert_eq!(steps2.len(), 2);
    assert!(matches!(steps2[0].justification, EqJustification::Rewrite { reverse: false, ctx: Some(_), .. }));
    assert!(matches!(steps2[1].justification, EqJustification::RewriteChain(ref items) if items.len() == 2 && !items[0].reverse && items[1].reverse && items[1].ctx.is_some()));

    // Transport with ctx & chain, plus syntax rejections
    let s3 = parse_one("律曰 tr1 : P := 换 h 于 (λ z => Q z) 得 pf。").unwrap();
    let Stmt::Theorem { proof: p3, .. } = s3 else { panic!() };
    assert!(matches!(p3, GenTerm::Rewrite { reverse: false, ctx: Some(_), .. }));

    let s4 = parse_one("律曰 tr2 : P := 换 [h1, 逆 h2] 得 pf。").unwrap();
    let Stmt::Theorem { proof: p4, .. } = s4 else { panic!() };
    assert!(matches!(p4, GenTerm::RewriteChain { ref steps, .. } if steps.len() == 2));

    assert_eq!(parse_one("律曰 bad1 : T := 起 a = b 由 换 [] 止。").unwrap_err().code, "E-GEN-SYNTAX");
    assert_eq!(parse_one("律曰 bad2 : T := 起 a = b 由 逆换 [h1] 止。").unwrap_err().code, "E-GEN-SYNTAX");
    assert_eq!(parse_one("律曰 bad3 : P := 换 [] 得 pf。").unwrap_err().code, "E-GEN-SYNTAX");
    assert_eq!(parse_one("律曰 bad4 : P := 逆换 [h1] 得 pf。").unwrap_err().code, "E-GEN-SYNTAX");
}
