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
 'M5.3 算 SMT Proof':`// PRC8 v5 M5.3: 算 delegates a closed DNat goal to the untrusted daoli-smt; the result is replayed in daoli-kernel
序;
律 二加三 [理] : dadd 2 3 同于 5 := 证 { 算 };`,
 'M5.3 构/类/例 Struct+Class':`// PRC8 v5 M5.3: struct (构) + class (类) + instance (例) resolution; click 文 to see the 文 surface
prelude;
class Pointed (A : Type) where { pt : A };
struct Box (A : Type) where { unbox : A };
instance natPointed : Pointed DNat := Pointed.mk 5;
instance boxPointed {A : Type} [Pointed A] : Pointed (Box A) := Pointed.mk (Box.mk Pointed.pt);
theorem boxed : DEq DNat (Box.unbox (Pointed.pt : Box DNat)) 5 := by { rfl };`,
 // A multi-module envelope: daoli-elab compiles the 引 DAG in topological order (A, then B and C, then D).
 'M5.3 Multi-Module 引 DAG':{
  entry:'D',
  modules:{
   A:'prelude; def a : DNat := 1;',
   B:'引 A; def b : DNat := DNat.succ a;',
   C:'import A; def c : DNat := dadd a a;',
   D:'引 B; 引 C; theorem b_eq_c : DEq DNat b c := by { rfl };',
  },
 },
 '中文骨架 · 型类与机算 (Class+Struct+SMT)':`// 中文骨架 (daoli-elab/src/surface.rs): 引入序 / 型类 / 其中 / 结构 / 实例 / 定理 / 以证 / 机算
引入序;
型类 Pointed (A : Type) 其中 { pt : A };
结构 Box (A : Type) 其中 { unbox : A };
实例 natPointed : Pointed DNat := Pointed.mk 5;
定理 box_smt [理] : dadd 2 3 同于 5 := 以证 { 机算 };`,
 '中文骨架 · 统一与等链 (Unify+Calc+Have+Rfl)':`// 中文骨架: 凡 / 引入 / 既得 / 统一 / 同反 / 等链
引入序;
定理 unify_calc (a b c : DNat) (hab : a 同于 b) (hbc : b 同于 c) : DAnd (a 同于 c) (DEq DNat a a) := 以证 {
  既得 h_ac : a 同于 c := 以证 { 等链 [ a 同于 b := hab; _ 同于 c := hbc ] };
  既得 h_aa : DEq DNat a a := 以证 { 统一 a 与 a; 同反 };
  确证 (DAnd.conj h_ac h_aa);
};`,
 '中文骨架 · 愿景与S2 (Offer+Let+Exact)':`// 中文骨架: 愿景 (S3, 无形式锚) / 定义 / 设 / 确证
引入序;
愿景 shengsheng (id := 1) : "keep future open";
定义 s2v [S2@1] : DBool := btrue;
定理 s2_zh [S2@1] : DEq DBool btrue btrue := 以证 {
  既得 h : DEq DBool btrue btrue := (设 _ := s2v in DEq.refl btrue);
  确证 h;
};`,
};

// --- `daoli-cgg` Op 12 (`cgg-wall3-v1` SemExpr wire) and Op 13 (`VerbSchema` spec) ---
// Node shape of `bridge_cgg.py::_lower_node` (mirrors `cgg_suite.rs::op12_node`).
const wireNode=(op,label,constId,stratum,{offers=[],anchors=[],args=[],meta={}}={})=>({
 operator_kind:op,label,const_id:constId,stratum,
 taint:{stratum,offers,eff_vars:[]},
 lean_anchors:anchors,
 unmapped_yet:op==='UNMAPPED_YET',
 epistemic_status:op==='UNMAPPED_YET'?'依然未知':'mapped',
 meta,args,roles:{},
});
const carrier=(label,stratum='S1',offers=[])=>wireNode('CARRIER',label,1,stratum,{offers});
const wire=(ast)=>({kind:'cgg-wall3-v1',schema_version:'cgg-wall3-v1',stratum:ast.stratum,ast});
const verbSpec=(name,stratum,roles,effects,anchors=[],extra={})=>({
 kind:'cgg-verb-schema-v1',schema_version:'cgg-wall3-v1',name,verb:name,source:'builtin',stratum,
 roles,preconditions:[],effects,summary_zh:'',lean_anchors:anchors,kernel_admissible:stratum!=='U',...extra,
});
const ZHUA_EFFECTS=[
 {op:'add_edge',rel:'held_by',src:'$target',dst:'$agent'},
 {op:'restrict_transitions',entity:'$target',blocked_actions:['free_move']},
];
const ZHI_EFFECTS=[
 {op:'add_edge',rel:'observed_by',src:'$target',dst:'$agent'},
 {op:'set_view',viewer:'$agent',target:'$target',key:'observed',value:true},
];

export const cggExamples={
 // 若开，则流: unary K1.App (DO_INTERVENE 开) implies 流 — passes cgg_checker and daoli-kernel.
 'Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)':wire(
  wireNode('IMPLIES','若',4,'S1',{args:[wireNode('DO_INTERVENE','开',4,'S1'),carrier('流')]}),
 ),
 // 律 ⊢ 义 as a positive S1 -> S3 entailment: Firewall 2 (独 ⊭) rejects it before any kernel call.
 'Op 12 · FW2 S1→S3 smuggle (REJECTED_FW2)':wire(
  wireNode('IMPLIES','implies',4,'S3',{offers:['ought'],args:[carrier('律'),carrier('义','S3',['ought'])]}),
 ),
 // 鲲游于溟: 鲲 is still unknown (依然未知) — kept open, never certified, never erased (Rule 2).
 'Op 12 · Rule 2 鲲 依然未知 (UNDECIDED_UNMAPPED_YET)':wire(
  wireNode('VERB_ACTION','游',4,'S1',{args:[
   wireNode('UNMAPPED_YET','鲲',1,'S1',{meta:{glyph:'鲲',epistemic_status:'unmapped_yet'}}),
   carrier('溟'),
  ]}),
 ),
 // Neutral builtin 抓: same verb grips a handrail or a bird; the schema carries no praise or blame.
 'Op 13 · VerbSchema 抓 neutral S1 (SHAPE_AND_TAINT_CHECKED)':verbSpec('抓','S1',['agent','target'],ZHUA_EFFECTS,[],{
  operator_kind:'VERB_ACTION',combinator_symbol:'K1.App',const_id:4,
 }),
 // The same observation schema 指 at S3 may not carry lean_anchors (E-FW2-SMUGGLE).
 'Op 13 · VerbSchema 指 S3 + lean_anchors (REJECTED_FW2)':{
  op:13,
  payload:verbSpec('指','S3',['agent','target'],ZHI_EFFECTS,['Becoming.Kernel.Modal.fiberDecode_exact_iff']),
 },
 // Op 14 (`execute_verb_transition_cert_op`): 4 Seeing the Way unfolding theorems + AG EF + 0-axiom Lean 4 export.
 'Op 14 · 见道 Open Future AG EF + Lean 4 (FINITE_MODEL_PROPERTY_PROVED)':{
  export_lean:true,
  bundle:{
   schema_version:'cgg-wall3-v1',
   stratum:'S1',
   lean_anchors:[],
   unmapped_slots:[],
   claim_non_disturbance:false,
   theorem_targets:[
    'thm_unfolding_step',
    'thm_uncoupled_invariance',
    'thm_conditional_non_disturbance',
    'thm_open_future_or_capture',
   ],
   loci:[
    {id:'obs',attrs:{ready:true},allowed:['observe'],blocked:[]},
    {id:'tgt',attrs:{open:true},allowed:['act'],blocked:[]},
    {id:'unrelated',attrs:{stable:true},allowed:['persist'],blocked:[]},
   ],
   couplings:[
    {observer:'obs',observed:'tgt',fiber_map:[['open',true]],disturbance:[]},
   ],
   verb_schema:verbSpec('开','S1',['agent','target'],[{op:'allow_transitions',entity:'$target',allowed_actions:['flow']}]),
   unfolding_step:{
    preconditions_hold:true,
    mutated_loci:['tgt'],
    observed_locus:'unrelated',
    expected_step_admissible:true,
   },
   trajectory:{
    nodes:['q0','q1','q2'],
    initial:'q0',
    transitions:[['q0','q1'],['q1','q2'],['q2','q2']],
    viable_nodes:['q2'],
    captured_basin:[],
   },
  },
 },
 // Op 14: Post-fixed self-sealing capture basin (自盲吸锁) verified via CONST_CLOSED / CGGClosed.
 'Op 14 · 自盲吸锁 Capture Basin (FINITE_MODEL_PROPERTY_PROVED)':{
  schema_version:'cgg-wall3-v1',
  stratum:'S1',
  lean_anchors:[],
  unmapped_slots:[],
  export_lean:false,
  claim_non_disturbance:false,
  theorem_targets:[
   'thm_unfolding_step',
   'thm_uncoupled_invariance',
   'thm_conditional_non_disturbance',
   'thm_open_future_or_capture',
  ],
  loci:[
   {id:'selector',attrs:{locked:true},allowed:[],blocked:['escape']},
   {id:'frame',attrs:{drained:true},allowed:[],blocked:['renew']},
   {id:'unrelated',attrs:{intact:true},allowed:['persist'],blocked:[]},
  ],
  couplings:[
   {observer:'selector',observed:'frame',fiber_map:[['locked',true]],disturbance:[]},
  ],
  unfolding_step:{
   preconditions_hold:true,
   mutated_loci:['frame'],
   observed_locus:'unrelated',
   expected_step_admissible:true,
  },
  trajectory:{
   nodes:['q0','q1','q2'],
   initial:'q0',
   transitions:[['q0','q1'],['q1','q1'],['q2','q2']],
   viable_nodes:['q2'],
   captured_basin:['q0','q1'],
  },
 },
 // Op 14: Claiming non-disturbance when immanent Coupling carries performative backaction -> REJECTED_BACKACTION_PRESENT.
 'Op 14 · Performative Backaction Claim (REJECTED_BACKACTION_PRESENT)':{
  schema_version:'cgg-wall3-v1',
  stratum:'S1',
  lean_anchors:[],
  unmapped_slots:[],
  export_lean:false,
  claim_non_disturbance:true,
  theorem_targets:['thm_conditional_non_disturbance'],
  loci:[
   {id:'obs',attrs:{probing:true},allowed:['probe'],blocked:[]},
   {id:'tgt',attrs:{perturbed:true},allowed:['react'],blocked:[]},
  ],
  couplings:[
   {observer:'obs',observed:'tgt',fiber_map:[['observed',true]],disturbance:[['perturbed',true]]},
  ],
  unfolding_step:{
   preconditions_hold:true,
   mutated_loci:['tgt'],
   observed_locus:'obs',
   expected_step_admissible:true,
  },
  trajectory:{
   nodes:['q0','q1'],
   initial:'q0',
   transitions:[['q0','q1'],['q1','q1']],
   viable_nodes:['q1'],
   captured_basin:[],
  },
 },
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
 cgg:cggExamples['Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)'],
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
