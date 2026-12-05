const declaration=(id,kind,ty)=>({id,kind,ty:{tag:'NamedTy',id:ty},aliases:[{namespace:'glyph',spelling:id},{namespace:'ascii',spelling:id}],genus:null,head_interface:null,count_domain:null,gradable:false,changes_patient:false,theme:null,subject_views:[],endpoint:null,coord:null});

export const elabExamples={
 'Modus Ponens (文 1.0)':`// Unified 文 1.0: proved by daoli-elab, independently replayed by daoli-kernel DCERT + exported to 0-axiom Lean 4
序;
型 Flag : Type 曰 | ok : Flag;
函 idFlag (x : Flag) : Flag := x;
律 mp : ∀ (P Q : 命), (P → Q) → P → Q := 证 {
  引 P Q hpq hp;
  施 hpq;
  确 hp;
};`,
 'Nat Induction (归纳证明)':`-- Inductive proof + rewrite in Unified 文 1.0: click 文 / 中文 / EN above!
序;
律 add_zero_right : ∀ (n : DNat), DEq DNat (dadd n DNat.zero) n := 证 {
  引 n;
  归 n;
  自反;
  改写 ih;
  自反;
};`,
 'Firewall 2 Guard (S3 ⊬ S1 负例)':`// Negative control: attempting to smuggle an S3@7 offer into an S1 law via dead let -> rejected as E-FW2-TAINT-DROP
序;
函 s3_val [S3@7] : DBool := btrue;
律 dead_let_smuggle [S1] : DEq DBool btrue btrue := 证 {
  确 (令 p := s3_val in DEq.refl btrue);
};`,
};

export const smtExamples={
 'Exact Rational QF_LRA':{
  id:'smt_qf_lra_conservation',
  formula:{
   op:'and',
   args:[
    {op:'eq',left:{op:'add',args:[{op:'var',name:'draw'},{op:'var',name:'slack'}]},right:{op:'rat',num:'10',den:'1'}},
    {op:'gt',left:{op:'var',name:'slack'},right:{op:'rat',num:'3',den:'1'}},
    {op:'ge',left:{op:'var',name:'draw'},right:{op:'rat',num:'1',den:'1'}},
   ],
  },
 },
 'Unsat Budget Conflict':{
  id:'smt_unsat_conflict',
  formula:{
   op:'and',
   args:[
    {op:'le',left:{op:'var',name:'draw'},right:{op:'var',name:'supply'}},
    {op:'gt',left:{op:'var',name:'draw'},right:{op:'add',args:[{op:'var',name:'supply'},{op:'rat',num:'1',den:'1'}]}},
   ],
  },
 },
};

export const examples={
 elab:elabExamples['Modus Ponens (文 1.0)'],
 smt:smtExamples['Exact Rational QF_LRA'],
 surface:{source:'P',entry:'expr',scope:{declarations:[declaration('P','proposition','Prop'),declaration('Q','proposition','Prop')],facets:[],spellings:[],subtype_edges:[],topic:null,binder_default:{tag:'NamedTy',id:'Live'}}},
 referee:{model:{n:3,edges:[[0,1],[1,2]],predicate:[true,true,false]}},
 monitor:{kind:'FB4',observation_map:Object.fromEntries(['canaryDisagreement','witnessDivergence','auditLoad','writeCoupling'].map(n=>[n,n])),premises:['canaryDisagreement','witnessDivergence','auditLoad','writeCoupling'].map(observable=>({observable,max:1,status:'OBSERVED'})),trajectory:[{canaryDisagreement:0,witnessDivergence:0,auditLoad:0,writeCoupling:0},{canaryDisagreement:0,witnessDivergence:2,auditLoad:0,writeCoupling:0}]},
 stage0:`// A recursive callback, compiled and run by BOTH Stage 0 (Rust) and Stage 2 (Self-Hosted 文)!\n函 main() → i64 {\n  返 Acc.rec(函 (n:i64, go:Closure) {\n    返 若(eq(n,0), 0, add(1,go(sub(n,1))));\n  }, 42);\n}`,
};

export const stageExamples={
 'Finite closure check':`// Check whether every selected state stays selected after the next step.
型 Verdict { Closed; Escape(state:i64); }
函 inspect(bits:Bytes, state:i64) → Verdict {
  返 若(eq(state,2),Closed,
    若(lt(bytes.get(bits,add(state,1)),bytes.get(bits,state)),
      Escape(state),inspect(bits,add(state,1))));
}
函 main() → i64 {
  返 配 inspect(字节 [1,1,0],0) { Closed => 0; Escape(n) => add(n,1); };
}`,
 'Recursive callback':examples.stage0,
 'Closures & thunks':`fn addProof(x:i64, h:True) { return add(x,2); }\nfn main() {\n  let awaitingProof = addProof(40);\n  return awaitingProof(proof);\n}`,
 'Bytes & buffer builder':`fn main() {\n  let v = vec.new(16);\n  let a = vec.append(v, "Seeing the Way / ");\n  let b = vec.append(a, "见道");\n  return vec.bytes(b);\n}`,
 'Shared DAG':`型 Tree { Leaf; Pair(a:Tree,b:Tree); }\n函 grow(n:i64, t:Tree) → Tree {\n  返 若(eq(n,0),promote(t),grow(sub(n,1),Pair(t,t)));\n}\n函 main() → i64 {\n  令 tree = grow(30,Leaf);\n  返 配 tree { Leaf => 0; Pair(a,b) => 42; };\n}`,
};

// PRC6 M4.2: Stage 2 (self-hosted 文) now supports 100% of Stage 0 examples (incl. Acc.rec & Shared DAG)!
export const stage0OnlyExamples=new Set();
