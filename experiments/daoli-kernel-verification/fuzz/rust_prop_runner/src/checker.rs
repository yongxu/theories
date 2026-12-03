use super::*;
use daoli_kernel::lean_export::export_env_to_lean4_with_budget;

fn eq_family()->DeclInput {
    let mut d=family(60,pi(Term::sort(Level::param(0)),pi(v(0),pi(v(1),Term::prop()))),vec![pi(Term::sort(Level::param(0)),pi(v(0),apps(Term::const_with(60,vec![Level::param(0)],vec![]),vec![v(1),v(0),v(0)])))]);
    let DeclInput::Inductive(x)=&mut d else{unreachable!()}; x.level_params=1;x.num_params=2;d
}
fn wrapped()->DeclInput {
    let mut d=family(80,pi(pi(c(1),c(1)),pi(c(1),Term::prop())),vec![pi(pi(c(1),c(1)),pi(c(1),apps(c(80),vec![v(1),Term::app(v(1),v(0))])))]);
    let DeclInput::Inductive(x)=&mut d else{unreachable!()};x.num_params=1;d
}
fn or_family()->DeclInput {
    let mut d=family(90,pi(Term::prop(),pi(Term::prop(),Term::prop())),vec![pi(Term::prop(),pi(Term::prop(),pi(v(1),apps(c(90),vec![v(2),v(1)])))),pi(Term::prop(),pi(Term::prop(),pi(v(0),apps(c(90),vec![v(2),v(1)]))))]);
    let DeclInput::Inductive(x)=&mut d else{unreachable!()};x.num_params=2;d
}
fn nat(n:u64)->Term {(0..n).fold(c(41),|x,_|Term::app(c(42),x))}
pub(crate) fn bool_term(r:&mut Rng,depth:u32)->Term {
    if depth==0 {return c(2+r.n(2) as u32)}
    match r.n(7) {
        0=>Term::app(lam(c(1),v(0)),bool_term(r,depth-1)),
        1=>Term::let_in(c(1),bool_term(r,depth-1),if r.n(2)==0{v(0)}else{c(2)}),
        2=>Term::app(lam(c(20),bool_term(r,depth-1)),c(21)),
        3=>apps(Term::const_with(49,vec![Level::one()],vec![]),vec![lam(c(40),c(1)),bool_term(r,depth-1),lam(c(40),lam(c(1),v(0))),nat(r.n(6))]),
        4=>apps(lam(c(1),lam(c(1),v(1))),vec![bool_term(r,depth-1),bool_term(r,depth-1)]),
        5=>Term::let_in(pi(c(1),c(1)),lam(c(1),v(0)),Term::app(v(0),bool_term(r,depth-1))),
        _=>c(2+r.n(2) as u32)
    }
}
fn write_export(out:&Path,label:&str,env:&Env,root:u32) {
    let source=export_env_to_lean4_with_budget(env,root,&mut b()).expect("export accepted environment");
    // Audit every authored declaration, not only the root's dependency cone.
    let mut audit=String::new(); let mut count=0;
    for &id in env.decl_order() {let d=env.get(id).unwrap();if matches!(d.kind,DeclKind::Def{..}|DeclKind::Thm{..}|DeclKind::Inductive(_)) {
        audit.push_str(&format!("run_cmd do\n  let ax ← Lean.collectAxioms `DaoliKernelExport.{}\n  unless ax.isEmpty do throwError \"nonempty axioms: {{ax}}\"\n",d.name));count+=1;
    }}
    audit.push_str(&format!("run_cmd Lean.logInfo \"AXIOMS_OK {label} declarations={count}\"\n"));
    fs::write(out.join(format!("{label}.lean")),format!("import Lean\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\n{source}\n{audit}")).unwrap();
}
fn cert(env:&Env,decls:&[DeclInput],root:u32,r:&mut Rng) {
    let d=env.get(root).unwrap();
    let bundle=CertBundle{root_id:root,decls:decls.to_vec()};
    let bytes=encode_dcert(&bundle,&mut b()).unwrap();
    let (decoded,_)=decode_dcert(&bytes,&mut b()).unwrap();assert_eq!(decoded,bundle);
    assert_eq!(encode_dcert(&decoded,&mut b()).unwrap(),bytes);
    verify_dcert(&bytes,&d.ty,&d.declared_eff,&mut b()).unwrap();
    let mut mutant=bytes.clone();let at=r.n(bytes.len() as u64) as usize;mutant[at]^=1<<(r.n(8));
    expect_err(decode_dcert(&mutant,&mut b()));expect_err(verify_dcert(&mutant,&d.ty,&d.declared_eff,&mut b()));
    let at=r.n(bytes.len() as u64) as usize;expect_err(decode_dcert(&bytes[..at],&mut b()));expect_err(verify_dcert(&bytes[..at],&d.ty,&d.declared_eff,&mut b()));
    let mut trailing=bytes.clone();trailing.push(0);expect_err(decode_dcert(&trailing,&mut b()));expect_err(verify_dcert(&trailing,&d.ty,&d.declared_eff,&mut b()));
    expect_err(verify_dcert(&bytes,&Term::sort(Level::succ(Level::succ(Level::one()))),&d.declared_eff,&mut b()));
}
fn ni(env:&Env,i:u64,root:u32,r:&mut Rng) {
    let declaration=env.get(root).unwrap();
    let DeclKind::Def{val,..}=&declaration.kind else{unreachable!()};
    let mut closure=lam(c(1),c(root));
    if let Term::Lam{capture_eff,..}=&mut closure {*capture_eff=declaration.declared_eff.clone();}
    let terms=vec![val.clone(),closure,Term::let_in(declaration.ty.clone(),c(root),c(2))];
    let judgments:Vec<_>=terms.iter().map(|term| {
        let inferred=infer_type_with_ctx(env,&mut vec![],term,&mut b()).unwrap();
        let checked=check_closed_term(env,term,&inferred.0,&declaration.declared_eff,&mut b()).unwrap();
        (inferred,checked)
    }).collect();
    let original=infer_type_with_ctx(env,&mut vec![],&c(root),&mut b()).unwrap();
    let original_check=check_closed_term(env,&c(root),&original.0,&original.1,&mut b()).unwrap();
    let mut changed=env.clone();
    for k in 0..1+r.n(8) {changed.metadata.register_offer(k as u32,format!("offer{k}"),format!("changed {}",r.next()),false).unwrap();changed.metadata.register_reading(k as u32,format!("reading{k}"),format!("new {}",r.next()));}
    // Add declarations with offers outside L, then replace metadata again.
    let mut other=def(400,c(1),c(2+r.n(2) as u32));let DeclInput::Def{declared_eff,..}=&mut other else{unreachable!()};*declared_eff=TaintEffect::s2([100+(i%8) as u32].into());accepted(&mut changed,other);
    changed.metadata.register_offer(0,"replacement".into(),format!("replacement {}",r.next()),false).unwrap();changed.metadata.register_reading(0,"replacement".into(),format!("replacement {}",r.next()));
    let after=infer_type_with_ctx(&changed,&mut vec![],&c(root),&mut b()).unwrap();assert_eq!(original,after,"non-interference seed trial {i}");
    for (term,(inferred,checked)) in terms.iter().zip(judgments) {
        assert_eq!(infer_type_with_ctx(&changed,&mut vec![],term,&mut b()).unwrap(),inferred);
        assert_eq!(check_closed_term(&changed,term,&inferred.0,&declaration.declared_eff,&mut b()).unwrap(),checked);
    }
    assert_eq!(check_closed_term(&changed,&c(root),&original.0,&original.1,&mut b()).unwrap(),original_check);
    // Each negative reaches a checked boundary rather than comparing taint sets alone.
    expect_err(check_closed_term(&changed,&c(400),&c(1),&clean(),&mut b()));
    expect_err(check_closed_term(&changed,&Term::let_in(c(1),c(400),c(2)),&c(1),&clean(),&mut b()));
    let mut l=lam(c(1),c(2));if let Term::Lam{dom_eff,..}=&mut l {*dom_eff=TaintEffect::s2([7].into());}
    let (ty,_)=infer_type_with_ctx(&changed,&mut vec![],&l,&mut b()).unwrap();expect_err(check_closed_term(&changed,&l,&ty,&clean(),&mut b()));
    if let Term::Lam{dom_eff,..}=&mut l {*dom_eff=TaintEffect::reading_u();}expect_err(check_closed_term(&changed,&l,&ty,&clean(),&mut b()));
    let mut signature=pi(c(1),c(1));if let Term::Pi{dom_eff,..}=&mut signature {*dom_eff=TaintEffect::reading_u();}expect_err(check_closed_term(&changed,&lam(c(1),v(0)),&signature,&clean(),&mut b()));
    // Prop arguments retain taint even when runtime erasure can discard them.
    let mut proof=def(401,c(20),c(21));let DeclInput::Def{declared_eff,..}=&mut proof else{unreachable!()};*declared_eff=TaintEffect::s2([7].into());accepted(&mut changed,proof);
    expect_err(check_closed_term(&changed,&Term::app(lam(c(20),c(2)),c(401)),&c(1),&clean(),&mut b()));
}
fn negative(env:&Env,k:u64) {
    let mut e=env.clone();
    match k%10 {
        0=>expect_err(e.add_decl(family(300,Term::type0(),vec![pi(Term::type0(),c(300))]),&mut b())),
        1=>{let mut d=def(300,c(1),c(2));let DeclInput::Def{totality,..}=&mut d else{unreachable!()};*totality=Totality::Partial;expect_err(e.add_decl(d,&mut b()));},
        2=>{accepted(&mut e,def(300,pi(Term::type0(),Term::type0()),lam(Term::type0(),pi(v(0),c(1)))));expect_err(e.add_decl(family(320,Term::type0(),vec![pi(Term::app(c(300),c(320)),c(320))]),&mut b()));},
        3=>{let mut d=family(300,Term::type0(),vec![Term::const_with(300,vec![],vec![clean()])]);let DeclInput::Inductive(x)=&mut d else{unreachable!()};x.eff_params=1;x.declared_eff=TaintEffect::eff_var(Stratum::S1,0);expect_err(e.add_decl(d,&mut b()));},
        4=>{
            expect_err(infer_type_with_ctx(&e,&mut vec![],&Term::const_with(99,vec![Level::one()],vec![]),&mut b()));
            let proposition=apps(c(90),vec![c(20),c(20)]);
            let illegal=apps(c(99),vec![c(20),c(20),lam(proposition,c(1)),lam(c(20),c(2)),lam(c(20),c(3)),apps(c(91),vec![c(20),c(20),c(21)])]);
            expect_err(check_closed_term(&e,&illegal,&c(1),&clean(),&mut b()));
        },
        5=>{
            expect_err(infer_type_with_ctx(&e,&mut vec![],&Term::const_with(89,vec![Level::one()],vec![]),&mut b()));
            let identity=lam(c(1),v(0));
            let motive=lam(c(1),lam(apps(c(80),vec![identity.clone(),v(0)]),c(1)));
            let illegal=apps(c(89),vec![identity.clone(),motive,lam(c(1),c(2)),c(2),apps(c(81),vec![identity,c(2)])]);
            expect_err(check_closed_term(&e,&illegal,&c(1),&clean(),&mut b()));
        },
        6=>{accepted(&mut e,family(300,Term::prop(),vec![c(300)]));expect_err(check_closed_term(&e,&c(301),&c(20),&clean(),&mut b()));assert!(!is_def_eq_with_ctx(&e,&mut vec![],&c(301),&c(21),&mut b()).unwrap());},
        7=>expect_err(check_closed_term(&e,&Term::app(c(2),c(3)),&c(1),&clean(),&mut b())),
        8=>expect_err(check_closed_term(&e,&v(0),&c(1),&clean(),&mut b())),
        _=>expect_err(e.add_decl(DeclInput::Reading{id:300,name:"U".into(),summary:"reading cannot be a declaration".into()},&mut b()))
    }
}
fn unsorted() {
    let mut d=def(20,Term::type0(),Term::prop());let DeclInput::Def{name,declared_eff,eff_params,..}=&mut d else{unreachable!()};*name="root".into();*eff_params=2;*declared_eff=TaintEffect{stratum:Stratum::S2,offers:[7,11].into(),eff_vars:[0,1].into()};
    let bytes=encode_dcert(&CertBundle{root_id:20,decls:vec![d]},&mut b()).unwrap();
    let taint=18+1+4+4+4+4+4;
    assert_eq!(bytes[taint],2);
    for offset in [taint+5,taint+5+8+4] {for dup in [false,true] {
        let mut bad=bytes.clone();let a=bad[offset..offset+4].to_vec();let z=bad[offset+4..offset+8].to_vec();bad[offset..offset+4].copy_from_slice(&z);bad[offset+4..offset+8].copy_from_slice(if dup{&z}else{&a});let end=bad.len()-32;let hash=Sha256::digest(&bad[..end]);bad[end..].copy_from_slice(&hash);
        expect_err(decode_dcert(&bad,&mut b()));
    }}
}
pub fn run(out:&Path,seed:u64) {
    let mut passed=0;let mut ni_passed=0;let mut neg_passed=0;let mut cert_passed=0;
    for i in 0..500 {
        let mut r=Rng(seed.wrapping_add(i));
        let ok=trial("3.environment",i,|| {
            let (mut env,mut decls)=base();
            for d in [eq_family(),wrapped(),or_family(),def(110,Term::type0(),c(1))] {accepted(&mut env,d.clone());decls.push(d);}
            let mut opaque=def(111,c(1),c(2));if let DeclInput::Def{transparent,..}=&mut opaque {*transparent=false;}accepted(&mut env,opaque.clone());decls.push(opaque);
            let val=match i%8 {
                0=>bool_term(&mut r,3),1=>lam(c(1),v(0)),2=>Term::prop(),3=>Term::type0(),
                4=>pi(c(1),c(1)),5=>lam(c(20),c(111)),6=>Term::let_in(Term::type0(),c(1),c(2)),
                _=>Term::app(lam(c(110),v(0)),bool_term(&mut r,3))
            };
            let (ty,eff)=infer_type_with_ctx(&env,&mut vec![],&val,&mut b()).unwrap();
            let mut d=def(200,ty,val);if let DeclInput::Def{declared_eff,..}=&mut d {*declared_eff=if i%2==0{TaintEffect::s2([r.n(8) as u32].into())}else{eff};}
            accepted(&mut env,d.clone());decls.push(d);
            // Random theorem over an indexed, universe-polymorphic equality. Iota reduces its term.
            let bt=bool_term(&mut r,3);
            let proposition=apps(Term::const_with(60,vec![Level::one()],vec![]),vec![c(1),bt.clone(),bt.clone()]);
            let proof=apps(Term::const_with(61,vec![Level::one()],vec![]),vec![c(1),bt]);
            let theorem=DeclInput::Thm{id:201,name:"theorem201".into(),level_params:0,eff_params:0,declared_eff:clean(),totality:Totality::Total,ty:proposition,proof,level_constraints:vec![]};accepted(&mut env,theorem.clone());decls.push(theorem);
            write_export(out,&format!("Env{i:04}"),&env,201);
            cert_passed+=u64::from(trial("3.certificate",i,||cert(&env,&decls,201,&mut r)));
            for j in 0..20 {ni_passed+=u64::from(trial("2.non_interference",i*20+j,||ni(&env,i*20+j,200,&mut r)));}
            for j in 0..10 {neg_passed+=u64::from(trial("3.negative",i*10+j,||negative(&env,j)));}
        });passed+=u64::from(ok);
    }
    summary("3.environment",500,passed);summary("3.certificate",500,cert_passed);summary("2.non_interference",10000,ni_passed);summary("3.negative",5000,neg_passed);
    summary("3.unsorted_dcert",1,u64::from(trial("3.unsorted_dcert",0,unsorted)));
}
fn large()->KernelBudget {let mut z=b();z.max_depth=10000;z.max_traversals=200_000_000;z.max_alloc_bytes=512*1024*1024;z}
pub fn resource(out:&Path,seed:u64) {
    // Run in its own OS process: a native abort cannot erase other campaign receipts.
    let (mut env,mut decls)=base();let identity=def(110,pi(c(1),c(1)),lam(c(1),v(0)));accepted(&mut env,identity.clone());decls.push(identity);
    let mut deep=c(2);for _ in 0..5000{deep=Term::app(c(110),deep);}
    let mut passed=0;
    for i in 0..1000 {passed+=u64::from(trial("4C.kernel_budget",i,|| {
        let mut r=Rng(seed+i);
        let mut z=match i%3 {
            0=>KernelBudget::tight(200_000,4096,r.n(100)+1,6000),
            1=>KernelBudget::tight(200_000,4096,1_000_000,32+r.n(64) as u32),
            _=>KernelBudget::tight(0,0,1_000_000,6000),
        };
        if i%6==5 {z.max_alloc_bytes=0;}
        expect_limit(check_closed_term(&env,&deep,&c(1),&clean(),&mut z.clone()));
        expect_limit(whnf_with_ctx(&env,&[],&deep,&mut z.clone()));
        expect_limit(is_def_eq_with_ctx(&env,&mut vec![],&deep,&deep,&mut z.clone()));
    }));}summary("4C.kernel_budget",1000,passed);
    // Clone iteratively: do not put an unbounded derived Clone in the harness.
    let d=def(200,c(1),deep.clone_budgeted(&mut large()).unwrap());env.add_decl(d,&mut large()).unwrap();
    decls.push(def(200,c(1),deep));
    let bytes=encode_dcert(&CertBundle{root_id:200,decls},&mut large()).unwrap();
    let mut passed=0;
    for i in 0..1000 {passed+=u64::from(trial("4C.codec_export_budget",i,|| {
        let mut z=KernelBudget::tight(200_000,4096,1000000,32+(i%64) as u32);
        expect_limit(decode_dcert(&bytes,&mut z.clone()));expect_limit(export_env_to_lean4_with_budget(&env,200,&mut z));
    }));} summary("4C.codec_export_budget",1000,passed);
    // Normal-budget export with 5,000 nested applications is retained as a stress artifact.
    fs::write(out.join("DeepExport.txt"),export_env_to_lean4_with_budget(&env,200,&mut large()).unwrap()).unwrap();
}
