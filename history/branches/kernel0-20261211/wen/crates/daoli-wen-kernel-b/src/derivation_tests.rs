// Hand-written expected terms use named binders. This test reader translates
// names to de Bruijn indices without using the derivation or substitution code.
use super::*;
use crate::expr::Form;
use crate::syntax::{Access, Constructor, Field, Term};

const FACE: Digest = [42; 32];
type Names = BTreeMap<String, E>;

fn succ(l: Level) -> Level { Level::Succ(Box::new(l)) }
fn atoms() -> Names {
    [("Prop", Level::Zero), ("Type", succ(Level::Zero)), ("Su", Level::Param(0)),
     ("Sv", Level::Param(1)), ("Su1", succ(Level::Param(0)))]
        .into_iter().map(|(n,l)| (n.to_owned(), expression(Form::Sort(l)).unwrap())).collect()
}
fn reference(map: &mut Names, name: &str, f: Digest, s: Selector, us: &[Level]) {
    map.insert(name.into(), expression(Form::Ref(f,s,us.to_vec())).unwrap());
}
fn names_at(map: &mut Names, names: [&str;3], us: &[Level]) {
    reference(map,names[0],FACE,Selector::Item,us);
    reference(map,names[1],FACE,Selector::Constructor(0),us);
    reference(map,names[2],FACE,Selector::Constructor(1),us);
}
fn read(map: &Names, locals: &[String], text: &str) -> E {
    fn term(tokens: &mut &[&str], names: &Names, ctx: &mut Vec<String>) -> E {
        fn pop<'s>(ts: &mut &[&'s str]) -> &'s str {
            let (t, tail) = ts.split_first().unwrap();
            *ts = tail;
            t
        }
        if tokens[0] == "(" {
            pop(tokens);
            let out = match tokens[0] {
                "pi" | "lam" => {
                    let op = pop(tokens);
                    let name = pop(tokens);
                    let dom = term(tokens, names, ctx);
                    ctx.push(name.into());
                    let body = term(tokens, names, ctx);
                    ctx.pop();
                    expression(if op == "pi" { Form::Pi(dom,body) } else { Form::Lam(dom,body) }).unwrap()
                }
                _ => {
                    let mut head = term(tokens, names, ctx);
                    while tokens[0] != ")" { head = expression(Form::App(head, term(tokens, names, ctx))).unwrap(); }
                    head
                }
            };
            assert_eq!(pop(tokens), ")");
            out
        } else {
            let name = pop(tokens);
            if let Some(i) = ctx.iter().rev().position(|s| s == name) { var(i) } else { names[name].clone() }
        }
    }
    let tokenized = text.replace('(', " ( ").replace(')', " ) ");
    let tokens: Vec<_> = tokenized.split_whitespace().collect();
    let mut remaining = tokens.as_slice();
    let result = term(&mut remaining, map, &mut locals.to_vec());
    assert!(remaining.is_empty());
    result
}

fn identical(a: &E, b: &E) -> bool {
    use Form::*;
    match (a.kind(),b.kind()) {
        (Sort(u),Sort(v)) => u == v,
        (Var(i),Var(j)) => i == j,
        (Ref(f,s,u),Ref(g,t,v)) => (f,s,u) == (g,t,v),
        (Pi(a,b),Pi(c,d)) | (Lam(a,b),Lam(c,d)) | (App(a,b),App(c,d)) => identical(a,c) && identical(b,d),
        (Let(a,b,c),Let(x,y,z)) => identical(a,x) && identical(b,y) && identical(c,z),
        _ => false,
    }
}

fn family(n: u8, nodes: Vec<Term>, params: Vec<u32>, indices: Vec<u32>, sort: Level,
          constructors: Vec<Constructor>) -> Item {
    Item { universes: n, posits: vec![], nodes, kind: Kind::Family {
        access: Access { visibility: Visibility::Shown, discriminator: None },
        params, indices, sort, constructors,
    }}
}
fn ctor(fields: Vec<Field>, indices: Vec<u32>) -> Constructor { Constructor { fields, indices } }
fn recursive(binders: Vec<u32>, indices: Vec<u32>) -> Field { Field::Recursive { binders, indices } }

fn derive(env: &mut Env, item: &Item) -> Arc<Decl> {
    let mut fuel = Fuel(u64::MAX);
    let mut checker = Checker::new(env, &mut fuel);
    let d = Arc::new(checker.item(FACE,item).unwrap());
    assert_eq!(checker.recursor_checks, 1);
    env.insert(FACE, d.clone());
    d
}
fn expect(t: &E, map: &Names, text: &str) {
    assert!(identical(t, &read(map, &[], text)), "expected {text}");
}

fn reduction(env: &Env, names: &Names, bindings: &[(&str,&str)], redex: &str, result: &str) {
    let mut fuel = Fuel(u64::MAX);
    let mut ck = Checker::new(env,&mut fuel);
    let mut locals = Vec::new();
    let mut ctx = Vec::new();
    for (name, ty) in bindings {
        let ty = read(names,&locals,ty);
        ck.sort_of(&ctx,&ty,0).unwrap();
        locals.push((*name).to_string());
        ctx.push(Binding { ty, value: None });
    }
    let before = read(names,&locals,redex);
    let after = read(names,&locals,result);
    let a = ck.infer(&ctx,&before,0).unwrap();
    let b = ck.infer(&ctx,&after,0).unwrap();
    assert!(ck.convert(&ctx,&a,&b,0).unwrap());
    // The branch is a variable. WHNF stops immediately after one iota step.
    assert!(identical(&ck.whnf(&ctx,&before,0).unwrap(), &after), "expected {result}");
}

#[test]
fn polymorphic_list_large_elimination() {
    let mut map = atoms();
    let u = Level::Param(0);
    let v = Level::Param(1);
    names_at(&mut map,["Iu","Zu","Cu"],std::slice::from_ref(&u));
    names_at(&mut map,["Iv","Zv","Cv"],std::slice::from_ref(&v));
    reference(&mut map,"Rdata",FACE,Selector::Recursor,&[succ(Level::Zero),v.clone()]);
    reference(&mut map,"R",FACE,Selector::Recursor,&[u.clone(),v]);
    let item = family(1,vec![Term::Sort(u.clone()),Term::Var(0)],vec![0],vec![],succ(u),
        vec![ctor(vec![],vec![]), ctor(vec![Field::Ordinary(1),recursive(vec![],vec![])],vec![])]);
    let mut env = Env::new();
    let d = derive(&mut env,&item);
    expect(&d.ty,&map,"(pi A Su Su1)");
    expect(&d.ctors[0],&map,"(pi A Su (Iu A))");
    expect(&d.ctors[1],&map,"(pi A Su (pi a A (pi t (Iu A) (Iu A))))");
    let motive = "(pi x (Iv A) Su)";
    let step = "(pi a A (pi t (Iv A) (pi h (M t) (M (Cv A a t)))))";
    let rec = d.rec.as_ref().unwrap();
    assert!(rec.large);
    expect(&rec.ty,&map,&format!("(pi A Sv (pi M {motive} (pi z (M (Zv A)) (pi s {step} (pi x (Iv A) (M x))))))"));
    let ctx = [("A","Sv"),("M",motive),("z","(M (Zv A))"),("s",step),("a","A"),("t","(Iv A)")];
    reduction(&env,&map,&ctx,"(R A M z s (Zv A))","z");
    reduction(&env,&map,&ctx,"(R A M z s (Cv A a t))","(s a t (R A M z s t))");
    // Beta-reducing the major exposes a neutral. Section 12.3 preserves the
    // original major in this blocked WHNF, including its beta redex.
    let blocked = "(R A M z s ((lam q (Iv A) q) t))";
    reduction(&env,&map,&ctx,blocked,blocked);
    let returns_function = "(lam q (Iv A) (pi X Prop Prop))";
    let fn_step = "(pi a A (pi t (Iv A) (pi h (pi X Prop Prop) (pi X Prop Prop))))";
    let extra = [("A","Sv"),("z","(pi X Prop Prop)"),("s",fn_step),("P","Prop")];
    reduction(&env,&map,&extra,&format!("(Rdata A {returns_function} z s (Zv A) P)"),"(z P)");
}

#[test]
fn dependent_indices_and_two_recursive_fields() {
    let mut map = atoms();
    let mut env = Env::new();
    let mut external = |name: &str, f: u8, ty: &str| {
        env.insert([f;32],Arc::new(Decl::new(0,read(&map,&[],ty))));
        reference(&mut map,name,[f;32],Selector::Item,&[]);
    };
    external("N",1,"Type");
    external("V",2,"(pi i N Type)");
    external("o",3,"N");
    external("w0",4,"(V o)");
    names_at(&mut map,["F","Z","C"],&[]);
    reference(&mut map,"R",FACE,Selector::Recursor,&[Level::Param(0)]);
    let ext = |f| Term::Ref { face: [f;32], selector: Selector::Item, levels: vec![] };
    let item = family(0,vec![ext(1),ext(2),Term::Var(0),Term::App([1,2]),ext(3),ext(4),
                             Term::Var(1),Term::Var(2),Term::Var(3),Term::App([1,6])],
        vec![],vec![0,3],succ(Level::Zero),vec![
            ctor(vec![],vec![4,5]),
            ctor(vec![Field::Ordinary(0),Field::Ordinary(3),recursive(vec![9],vec![7,2]),
                      recursive(vec![],vec![7,6])],vec![8,7]),
        ]);
    let d = derive(&mut env,&item);
    expect(&d.ty,&map,"(pi i N (pi j (V i) Type))");
    expect(&d.ctors[0],&map,"(F o w0)");
    let child = "(pi b (V a) (F a b))";
    let fields = |last: &str| format!("(pi a N (pi w (V a) (pi f {child} (pi g (F a w) {last}))))");
    expect(&d.ctors[1],&map,&fields("(F a w)"));
    let ih = "(pi b (V a) (M a b (f b)))";
    let step = fields(&format!("(pi h {ih} (pi l (M a w g) (M a w (C a w f g))))"));
    let motive = "(pi i N (pi j (V i) (pi x (F i j) Su)))";
    let end = "(pi i N (pi j (V i) (pi x (F i j) (M i j x))))";
    expect(&d.rec.as_ref().unwrap().ty,&map,&format!("(pi M {motive} (pi z (M o w0 Z) (pi s {step} {end})))"));
    let ctx = [("M",motive),("z","(M o w0 Z)"),("s",&step),("a","N"),("w","(V a)"),("f",child),("g","(F a w)")];
    reduction(&env,&map,&ctx,"(R M z s o w0 Z)","z");
    reduction(&env,&map,&ctx,"(R M z s a w (C a w f g))",
        "(s a w f g (lam b (V a) (R M z s a b (f b))) (R M z s a w g))");
}

#[test]
fn small_elimination_instantiates_inner_domain_once() {
    let mut map = atoms();
    let u = Level::Param(0);
    names_at(&mut map,["P","Z","C"],std::slice::from_ref(&u));
    names_at(&mut map,["P1","Z1","C1"],&[succ(Level::Zero)]);
    reference(&mut map,"R1",FACE,Selector::Recursor,&[succ(Level::Zero)]);
    let item = family(1,vec![Term::Sort(u)],vec![],vec![],Level::Zero,
        vec![ctor(vec![],vec![]),ctor(vec![recursive(vec![0],vec![])],vec![])]);
    let mut env = Env::new();
    let d = derive(&mut env,&item);
    expect(&d.ty,&map,"Prop");
    expect(&d.ctors[0],&map,"P");
    expect(&d.ctors[1],&map,"(pi f (pi X Su P) P)");
    let rec = d.rec.as_ref().unwrap();
    assert!(!rec.large);
    expect(&rec.ty,&map,"(pi M (pi x P Prop) (pi z (M Z)
        (pi s (pi f (pi X Su P) (pi h (pi X Su (M (f X))) (M (C f)))) (pi x P (M x)))))");
    let ctx = [("M","(pi x P1 Prop)"),("z","(M Z1)"),
        ("s","(pi f (pi X Type P1) (pi h (pi X Type (M (f X))) (M (C1 f))))"),("f","(pi X Type P1)")];
    reduction(&env,&map,&ctx,"(R1 M z s Z1)","z");
    reduction(&env,&map,&ctx,"(R1 M z s (C1 f))","(s f (lam X Type (R1 M z s (f X))))");
}

#[test]
fn elimination_depends_on_all_fields_and_valuations() {
    // F.{u} : Sort u has an inhabited Prop instance at u=0 for some
    // descriptions. Test the empty and singleton exceptions individually.
    let u = Level::Param(0);
    let empty = family(1,vec![],vec![],vec![],u.clone(),vec![]);
    let mut env = Env::new();
    assert!(derive(&mut env,&empty).rec.as_ref().unwrap().large);
    let unit = family(1,vec![],vec![],vec![],u.clone(),vec![ctor(vec![],vec![])]);
    assert!(derive(&mut env,&unit).rec.as_ref().unwrap().large);
    let singleton = family(1,vec![],vec![],vec![],u,vec![ctor(vec![recursive(vec![],vec![])],vec![])]);
    assert!(!derive(&mut env,&singleton).rec.as_ref().unwrap().large);
    let data_field = family(0,vec![Term::Sort(Level::Zero)],vec![],vec![],Level::Zero,
        vec![ctor(vec![Field::Ordinary(0)],vec![])]);
    assert!(!derive(&mut env,&data_field).rec.as_ref().unwrap().large);
    let mut proof_field = family(0,vec![Term::Sort(Level::Zero),Term::Var(0)],vec![0],vec![],Level::Zero,
        vec![ctor(vec![Field::Ordinary(1)],vec![])]);
    assert!(derive(&mut env,&proof_field).rec.as_ref().unwrap().large);
    // Exactly the same private checks run before hiding both selectors.
    let Kind::Family { access,.. } = &mut proof_field.kind else { unreachable!() };
    access.visibility = Visibility::Hidden;
    access.discriminator = Some([9;32]);
    let hidden = derive(&mut env,&proof_field);
    assert!(hidden.rec.is_none() && hidden.ctors.is_empty());
}

#[test]
fn ill_typed_description_slots_and_universe_order() {
    let env = Env::new();
    let mut fuel = Fuel(u64::MAX);
    let sort0 = Term::Sort(Level::Zero);
    let bad = Term::App([0,0]);
    let domains = vec![sort0.clone(),bad];
    let attempt = |item: Item, fuel: &mut Fuel| Checker::new(&env,fuel).item(FACE,&item).unwrap_err();
    for item in [
        family(0,domains.clone(),vec![1],vec![],Level::Zero,vec![]),
        family(0,domains.clone(),vec![],vec![1],Level::Zero,vec![]),
        family(0,domains.clone(),vec![],vec![],Level::Zero,vec![ctor(vec![Field::Ordinary(1)],vec![])]),
        family(0,domains.clone(),vec![],vec![],Level::Zero,vec![ctor(vec![recursive(vec![1],vec![])],vec![])]),
        // Both indices below expect a term of Sort 0. Sort 0 itself lives in Sort 1.
        family(0,domains.clone(),vec![],vec![0],Level::Zero,vec![ctor(vec![],vec![0])]),
        family(0,domains,vec![],vec![0],Level::Zero,vec![ctor(vec![recursive(vec![],vec![0])],vec![0])]),
    ] {
        assert_eq!(attempt(item,&mut fuel),Reason::Type);
    }
    let bad_field = Term::Sort(succ(Level::Zero)); // Its type is Sort 2.
    let item = family(0,vec![bad_field],vec![],vec![],succ(Level::Zero),vec![ctor(vec![Field::Ordinary(0)],vec![])]);
    assert_eq!(attempt(item,&mut fuel),Reason::Universe);
}

#[test]
fn equal_product_universes_can_hide_unequal_domain_universes() {
    let mut map = atoms();
    reference(&mut map, "P", [1;32], Selector::Item, &[]);
    let mut env = Env::new();
    env.insert([1;32], Arc::new(Decl::new(0,read(&map,&[],"Prop"))));
    let mut fuel = Fuel(1000);
    let mut ck = Checker::new(&env,&mut fuel);
    let a = read(&map,&[],"(pi x Prop P)");
    let b = read(&map,&[],"(pi x Type P)");
    assert!(universe::always_zero(&ck.sort_of(&[],&a,0).unwrap(),ck.fuel).unwrap());
    assert!(universe::always_zero(&ck.sort_of(&[],&b,0).unwrap(),ck.fuel).unwrap());
    assert!(!ck.same_type(&[],&a,&b,0).unwrap());
}

#[test]
fn review_invalid_internal_reductions_fail_closed() {
    let mut env = Env::new();
    derive(&mut env,&family(0,vec![],vec![],vec![],succ(Level::Zero),vec![ctor(vec![],vec![])]));
    let mut fuel = Fuel(u64::MAX);
    let mut ck = Checker::new(&env,&mut fuel);
    let rec = expression(Form::Ref(FACE,Selector::Recursor,vec![])).unwrap();
    let major = expression(Form::Ref(FACE,Selector::Constructor(0),vec![])).unwrap();
    let call = apps(rec,[major.clone(),major.clone(),major.clone()]).unwrap();
    assert_eq!(ck.whnf(&[],&call,0).unwrap_err(),Reason::LevelCount);
    assert_eq!(ck.infer(&[],&var(7),0).unwrap_err(),Reason::Limit);
    let rec = expression(Form::Ref(FACE,Selector::Recursor,vec![Level::Zero])).unwrap();
    let unknown = expression(Form::Ref(FACE,Selector::Constructor(9),vec![])).unwrap();
    let stuck = apps(rec,[major.clone(),major,unknown]).unwrap();
    assert!(ck.whnf(&[],&stuck,0).unwrap().same(&stuck));
}

fn expression(kind: Form) -> Result<E> { E::new(kind, &mut Fuel(u64::MAX)) }
