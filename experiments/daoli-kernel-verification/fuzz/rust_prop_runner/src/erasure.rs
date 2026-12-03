//! Operational oracle on actual kernel Term values, with independently executed ANF.
use super::*;
use daoli_kernel::check::LocalEntry;
#[derive(Clone,Debug)]
enum Value {Nat(u32),Bool(bool),Proof,Unit,Source(Term,Vec<Value>),Target(Program,Vec<Value>,bool),Primitive(u32,Vec<Value>)}
#[derive(Clone,Debug)]
enum Atom {Local(u32),Temp(usize),Constant(u32)}
#[derive(Clone,Debug)]
enum Op {Closure(Program,bool),Call(Atom,Option<Atom>),Let(Program,Program)}
#[derive(Clone,Debug)]
struct Program {ops:Vec<Op>,value:Atom,eff:TaintEffect}
fn value(id:u32)->Value {match id {2=>Value::Bool(false),3=>Value::Bool(true),21|300=>Value::Proof,41=>Value::Nat(0),42|49|129=>Value::Primitive(id,vec![]),_=>Value::Unit}}
fn source(t:&Term,locals:&[Value])->Value {
    match t {
        Term::Sort(_)|Term::Pi{..}=>Value::Unit,
        Term::Const(id,_,_)=>value(*id),Term::Var(i)=>locals[locals.len()-1-*i as usize].clone(),
        Term::Lam{body,..}=>Value::Source((**body).clone(),locals.to_vec()),
        Term::App(f,a)=>source_apply(source(f,locals),source(a,locals)),
        Term::Let{val,body,..}=>{let mut env=locals.to_vec();env.push(source(val,locals));source(body,&env)}
    }
}
fn source_apply(f:Value,a:Value)->Value {
    match f {
        Value::Source(body,mut env)=>{env.push(a);source(&body,&env)},
        Value::Primitive(id,mut args)=>{
            args.push(a);
            match (id,args.len()) {
                (42,1)=>{let Value::Nat(n)=args[0] else{panic!("successor domain")};Value::Nat(n+1)},
                (49,4)=>{let Value::Nat(n)=args[3] else{panic!("recursor major")};
                    fn rec(n:u32,base:&Value,step:&Value)->Value {
                        if n==0 {base.clone()} else {
                            let ih=rec(n-1,base,step);
                            source_apply(source_apply(step.clone(),Value::Nat(n-1)),ih)
                        }
                    }rec(n,&args[1],&args[2])
                },
                (129,2)=>panic!("False.elim must never run on closure creation"),
                _=>Value::Primitive(id,args)
            }
        },_=>panic!("source application of nonfunction")
    }
}
fn is_proof(env:&Env,ctx:&mut Vec<LocalEntry>,t:&Term)->bool {
    let (ty,_)=infer_type_with_ctx(env,ctx,t,&mut b()).unwrap();
    let (sort,_)=infer_type_with_ctx(env,ctx,&ty,&mut b()).unwrap();
    matches!(whnf_with_ctx(env,ctx,&sort,&mut b()).unwrap(),Term::Sort(Level::Zero))
}
fn join(a:TaintEffect,z:TaintEffect)->TaintEffect {a.join(&z).unwrap()}
fn effects(env:&Env,t:&Term,ctx:&mut Vec<TaintEffect>)->TaintEffect {
    match t {
        Term::Sort(_)=>clean(),Term::Var(i)=>ctx[ctx.len()-1-*i as usize].clone(),
        Term::Const(id,_,args)=>env.get(*id).unwrap().declared_eff.subst_eff_vars(args).unwrap(),
        Term::Pi{dom_eff,latent_eff,dom,cod,..}=>{
            let a=join(join(effects(env,dom,ctx),dom_eff.clone()),latent_eff.clone());
            ctx.push(dom_eff.clone());let z=effects(env,cod,ctx);ctx.pop();join(a,z)
        },
        Term::Lam{dom_eff,capture_eff,dom,body,..}=>{
            let a=join(join(effects(env,dom,ctx),dom_eff.clone()),capture_eff.clone());
            ctx.push(dom_eff.clone());let z=effects(env,body,ctx);ctx.pop();join(a,z)
        },
        Term::App(f,a)=>join(effects(env,f,ctx),effects(env,a,ctx)),
        Term::Let{dom,val,body}=>{
            let a=join(effects(env,dom,ctx),effects(env,val,ctx));ctx.push(a.clone());let z=effects(env,body,ctx);ctx.pop();join(a,z)
        }
    }
}
fn lower(env:&Env,t:&Term,ctx:&mut Vec<LocalEntry>)->Program {
    fn emit(ops:&mut Vec<Op>,op:Op)->Atom {ops.push(op);Atom::Temp(ops.len()-1)}
    fn go(env:&Env,t:&Term,ctx:&mut Vec<LocalEntry>,ops:&mut Vec<Op>)->Atom {
        match t {
            Term::Var(i)=>Atom::Local(*i),Term::Const(id,_,_)=>Atom::Constant(*id),
            Term::Sort(_)|Term::Pi{..}=>Atom::Constant(0),
            Term::Lam{dom,body,dom_eff,..}=>{
                let (domain_sort,_)=infer_type_with_ctx(env,ctx,dom,&mut b()).unwrap();
                let erased=matches!(whnf_with_ctx(env,ctx,&domain_sort,&mut b()).unwrap(),Term::Sort(Level::Zero));
                ctx.push(LocalEntry{ty:(**dom).clone(),eff:dom_eff.clone(),val:None});
                let code=lower(env,body,ctx);ctx.pop();emit(ops,Op::Closure(code,erased))
            },
            Term::App(f,a)=>{
                let fa=go(env,f,ctx,ops);
                let aa=if is_proof(env,ctx,a){None}else{Some(go(env,a,ctx,ops))};
                emit(ops,Op::Call(fa,aa))
            },
            Term::Let{dom,val,body}=>{
                let (_,eff)=infer_type_with_ctx(env,ctx,val,&mut b()).unwrap();
                let code=if is_proof(env,ctx,val) {Program{ops:vec![],value:Atom::Constant(21),eff:eff.clone()}} else {lower(env,val,ctx)};
                ctx.push(LocalEntry{ty:(**dom).clone(),eff,val:None});let body=lower(env,body,ctx);ctx.pop();
                emit(ops,Op::Let(code,body))
            }
        }
    }
    let eff=effects(env,t,&mut ctx.iter().map(|e|e.eff.clone()).collect());
    let mut ops=vec![];let value=go(env,t,ctx,&mut ops);Program{ops,value,eff}
}
fn target(code:&Program,env:&[Value])->Value {
    fn get(a:&Atom,env:&[Value],temps:&[Value])->Value {match a {Atom::Constant(id)=>value(*id),Atom::Local(i)=>env[env.len()-1-*i as usize].clone(),Atom::Temp(i)=>temps[*i].clone()}}
    let mut temps=vec![];
    for op in &code.ops {
        let v=match op {
            Op::Closure(body,erased)=>Value::Target(body.clone(),env.to_vec(),*erased),
            Op::Call(f,a)=>target_apply(get(f,env,&temps),a.as_ref().map(|a|get(a,env,&temps))),
            Op::Let(val,body)=>{let mut locals=env.to_vec();locals.push(target(val,env));target(body,&locals)}
        };temps.push(v);
    }get(&code.value,env,&temps)
}
fn target_apply(f:Value,a:Option<Value>)->Value {
    match f {
        Value::Target(code,mut env,erased)=>{assert_eq!(erased,a.is_none());env.push(a.unwrap_or(Value::Proof));target(&code,&env)},
        Value::Primitive(id,mut args)=>{
            args.push(a.unwrap_or(Value::Proof));
            match (id,args.len()) {
                (42,1)=>{let Value::Nat(n)=args[0] else{panic!("ANF successor")};Value::Nat(n+1)},
                (49,4)=>{
                    let Value::Nat(n)=args[3] else{panic!("ANF major")};let mut result=args[1].clone();
                    // Deliberately iterative, independent of source's recursion.
                    for k in 0..n {let step=target_apply(args[2].clone(),Some(Value::Nat(k)));result=target_apply(step,Some(result));}result
                },
                (129,2)=>panic!("ANF forced False.elim while creating a value"),
                _=>Value::Primitive(id,args)
            }
        },_=>panic!("ANF application of nonfunction")
    }
}
fn same(a:&Value,z:&Value)->bool {match (a,z) {(Value::Bool(a),Value::Bool(z))=>a==z,(Value::Nat(a),Value::Nat(z))=>a==z,(Value::Proof,Value::Proof)|(Value::Unit,Value::Unit)=>true,(Value::Source(..),Value::Target(..))=>true,_=>false}}
pub fn run(seed:u64) {
    let (mut env,_)=base();
    let mut marked=def(300,c(20),c(21));let DeclInput::Def{declared_eff,..}=&mut marked else{unreachable!()};*declared_eff=TaintEffect::s2([7].into());accepted(&mut env,marked);
    accepted(&mut env,family(120,Term::prop(),vec![]));
    let mut passed=0;
    for i in 0..2000 {passed+=u64::from(trial("4A.kernel_terms_erasure",i,|| {
        let mut r=Rng(seed+i);let mut t=super::checker::bool_term(&mut r,3);
        if i%4==0 {t=Term::let_in(c(20),c(300),t);}
        let (ty,eff)=infer_type_with_ctx(&env,&mut vec![],&t,&mut b()).unwrap();
        check_closed_term(&env,&t,&ty,&eff,&mut b()).unwrap();
        let anf=lower(&env,&t,&mut vec![]);
        assert!(same(&source(&t,&[]),&target(&anf,&[])),"kernel-typed operational equivalence trial {i}");
        assert!(eff.le_taint(&anf.eff));if eff.is_clean_s1(){assert!(anf.eff.is_clean_s1());}
        // f x : False -> Bool is a value, despite an impossible body after saturation.
        let false_body=apps(Term::const_with(129,vec![Level::one()],vec![]),vec![lam(c(120),c(1)),v(0)]);
        let partial=Term::app(lam(c(1),lam(c(120),false_body.clone())),c(2));
        let false_lam=lam(c(120),false_body);
        for term in [&partial,&false_lam] {
            let (ty,eff)=infer_type_with_ctx(&env,&mut vec![],term,&mut b()).unwrap();check_closed_term(&env,term,&ty,&eff,&mut b()).unwrap();
            assert!(matches!(source(term,&[]),Value::Source(..)));
            assert!(matches!(target(&lower(&env,term,&mut vec![]),&[]),Value::Target(_,_,true)));
        }
    }));}summary("4A.kernel_terms_erasure",2000,passed);
}
