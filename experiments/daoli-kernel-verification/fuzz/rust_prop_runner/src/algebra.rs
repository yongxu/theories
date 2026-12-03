use super::*;
fn level(r:&mut Rng,d:u32)->Level { if d==0 {return if r.n(5)==0 {Level::Zero} else {Level::param(r.n(4) as u32)}} match r.n(7) {0=>Level::Zero,1=>Level::param(r.n(4) as u32),2=>Level::succ(level(r,d-1)),3|4=>Level::max(level(r,d-1),level(r,d-1)),_=>Level::imax(level(r,d-1),level(r,d-1))} }
fn eval(l:&Level,v:&[u64;4])->u64 {match l {Level::Zero=>0,Level::Param(i)=>v[*i as usize],Level::Succ(a)=>1+eval(a,v),Level::Max(a,b)=>eval(a,v).max(eval(b,v)),Level::IMax(a,b)=>{let z=eval(b,v);if z==0 {0}else{z.max(eval(a,v))}}}}
fn lean(l:&Level)->String {match l {Level::Zero=>"0".into(),Level::Param(i)=>format!("u{i}"),Level::Succ(a)=>format!("({} + 1)",lean(a)),Level::Max(a,b)=>format!("(max {} {})",lean(a),lean(b)),Level::IMax(a,b)=>format!("(imax {} {})",lean(a),lean(b))}}
fn taint(r:&mut Rng)->TaintEffect {
    let s=[Stratum::S1,Stratum::S2,Stratum::S3,Stratum::U][r.n(4) as usize];
    let offers=(0..8).filter(|_|r.n(2)==0).collect(); let eff_vars=(0..4).filter(|_|r.n(2)==0).collect();
    TaintEffect{stratum:s,offers:if matches!(s,Stratum::S1|Stratum::U){Default::default()}else{offers},eff_vars:if s==Stratum::U{Default::default()}else{eff_vars}}
}
pub fn run(out:&Path,seed:u64) {
    let mut passed=0; let mut ids=0; let mut eq_true=0; let mut le_true=0;
    let mut src=String::from("import Lean\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\n");
    let mut manifest=String::new();
    for i in 0..10_000 {
        let case_seed=seed.wrapping_add(i); let mut r=Rng(case_seed);
        let a=level(&mut r,6); let z=level(&mut r,6);
        // Mix independent pairs and metamorphic identities; the latter never replace random pairs.
        let ok=trial("1.level_grid",i,|| {
            let le=level_leq(&a,&z,&mut b()).unwrap(); let eq=level_eq(&a,&z,&mut b()).unwrap();
            let zero=level_can_be_zero(&a,&mut b()).unwrap(); let mut any_zero=false;
            for x0 in [0,1,2,3,5] {for x1 in [0,1,2,3,5] {for x2 in [0,1,2,3,5] {for x3 in [0,1,2,3,5] {
                let valuation=[x0,x1,x2,x3]; let x=eval(&a,&valuation);let y=eval(&z,&valuation);
                assert!(!le||x<=y,"seed={case_seed} a={a:?} b={z:?} valuation={valuation:?}");
                assert!(!eq||x==y,"seed={case_seed} a={a:?} b={z:?} valuation={valuation:?}"); any_zero|=x==0;
            }}}}
            assert_eq!(zero,any_zero,"seed={case_seed} a={a:?}");
            assert_eq!(eq,le&&level_leq(&z,&a,&mut b()).unwrap());
            le_true+=u64::from(le);eq_true+=u64::from(eq);
            let rhs=match i%4 {0=>Level::max(a.clone(),a.clone()),1=>Level::max(Level::Zero,a.clone()),2=>Level::imax(a.clone(),Level::Zero),_=>Level::max(a.clone(),z.clone())};
            let lhs=match i%4 {2=>Level::Zero,3=>Level::max(z.clone(),a.clone()),_=>a.clone()};
            assert!(level_eq(&lhs,&rhs,&mut b()).unwrap());
            // Lean forbids explicit universe parameters that normalization erases.
            // Select identities that genuinely depend on all four parameters;
            // do not alter either side or suppress any compiler diagnostic.
            let all_used=(0..4).all(|p| {let mut vs=[1;4];vs[p]=100;eval(&lhs,&vs)!=eval(&lhs,&[1;4])});
            if ids<256 && all_used {
                src.push_str(&format!("def id_{ids}.{{u0,u1,u2,u3}} : Sort {} = Sort {} := rfl\n",lean(&lhs),lean(&rhs)));
                manifest.push_str(&format!("{{\"id\":\"id_{ids}\",\"trial\":{i},\"seed\":{case_seed},\"left\":{},\"right\":{}}}\n",quoted(&lean(&lhs)),quoted(&lean(&rhs))));
                ids+=1;
            }
        });passed+=u64::from(ok);
    }
    summary("1.level_grid",10_000,passed);
    println!("{{\"kind\":\"coverage\",\"level_leq_true\":{le_true},\"level_eq_true\":{eq_true},\"grid_valuations\":6250000,\"lean_identities\":{ids}}}");
    for i in 0..ids {src.push_str(&format!("run_cmd do\n  let ax ← Lean.collectAxioms `id_{i}\n  unless ax.isEmpty do throwError \"nonempty axioms: {{ax}}\"\n  Lean.logInfo \"AXIOMS_OK id_{i}\"\n"));}
    fs::write(out.join("Levels.lean"),src).unwrap();
    fs::write(out.join("level-identities.jsonl"),manifest).unwrap();
    let mut passed=0;
    for i in 0..2000 {passed+=u64::from(trial("1.constraint_graph",i,|| {
        let mut r=Rng(seed^i); let n=2+r.n(30) as u32; let mut g=vec![];
        for a in 0..n { let mut l=Level::Zero;for z in a+1..n {if r.n(3)==0 {l=Level::max(l,Level::param(z));}}g.push((a,l)); }
        check_constraints_acyclic(&g,&mut b()).unwrap();
        // A random length cycle plus arbitrary forward edges.
        for a in 0..n-1 {g.push((a,Level::param(a+1)));}g.push((n-1,Level::param(0)));
        assert_eq!(check_constraints_acyclic(&g,&mut b()),Err(KernelError::LevelCycle));
    }));} summary("1.constraint_graph",2000,passed);
    let mut passed=0;
    for i in 0..10_000 {passed+=u64::from(trial("2.taint_poset",i,|| {
        let mut r=Rng(seed^0x77^i);let a=taint(&mut r);let z=taint(&mut r);let t=taint(&mut r);
        for x in [&a,&z,&t] {x.validate(4).unwrap();assert!(x.le_taint(x));}
        assert!(!(a.le_taint(&z)&&z.le_taint(&a))||a==z);
        assert!(!(a.le_taint(&z)&&z.le_taint(&t))||a.le_taint(&t));
        match a.join(&z) {Ok(j)=>{j.validate(4).unwrap();assert!(a.le_taint(&j)&&z.le_taint(&j));assert!(!(a.le_taint(&t)&&z.le_taint(&t))||j.le_taint(&t));assert_eq!(z.join(&a).unwrap(),j);
            if !j.is_reading_u() { let top=j.join(&t);if let Ok(top)=top {assert_eq!(a.join(&z.join(&t).unwrap()).unwrap(),top);} }
        },Err(e)=>{assert_eq!(e,KernelError::ReadImport);assert_ne!(a.is_reading_u(),z.is_reading_u());}}
        let args:Vec<_>=(0..4).map(|_| {let mut x=taint(&mut r);if x.is_reading_u(){x=clean();}x.eff_vars.clear();x}).collect();
        let uppers:Vec<_>=args.iter().map(|x|x.join(&TaintEffect::s3((0..8).collect())).unwrap()).collect();
        if !a.is_reading_u() {
            let sa=a.subst_eff_vars(&args).unwrap();sa.validate(0).unwrap();let sz=a.subst_eff_vars(&uppers).unwrap();assert!(sa.le_taint(&sz));
            if a.le_taint(&z) {assert!(sa.le_taint(&z.subst_eff_vars(&args).unwrap()));}
            if let Some(&v)=a.eff_vars.first(){let mut bad=args.clone();bad[v as usize]=TaintEffect::reading_u();expect_err(a.subst_eff_vars(&bad));}
        }else {expect_err(a.subst_eff_vars(&args));}
        let x=TaintEffect::s2([1].into());let y=TaintEffect::s2([2].into());assert!(!x.le_taint(&y)&&!y.le_taint(&x));
        // Invalid raw annotations are tested at validate, outside the well-formed poset.
        expect_err(TaintEffect{stratum:Stratum::S1,offers:[1].into(),eff_vars:Default::default()}.validate(4));
        expect_err(TaintEffect{stratum:Stratum::U,offers:[1].into(),eff_vars:Default::default()}.validate(4));
        expect_err(TaintEffect::eff_var(Stratum::S2,4).validate(4));
    }));} summary("2.taint_poset",10_000,passed);
}
