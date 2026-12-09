const declaration=(id,kind,ty)=>({id,kind,ty:{tag:'NamedTy',id:ty},aliases:[{namespace:'glyph',spelling:id},{namespace:'ascii',spelling:id}],genus:null,head_interface:null,count_domain:null,gradable:false,changes_patient:false,theme:null,subject_views:[],endpoint:null,coord:null});

export const wen3PresetNames=[
 '文 3.0 · 域闭与对偶 (compress-v2 域.{u} + ⟨a,b⟩)',
 '文 3.0 · 验界盲区律 (wen-becoming Modal/Firewall)',
 '文 3.0 · 层间规约律 (wen-meta Wall-4 阶层自证)',
];

export const elabExamples={
 '文 3.0 · 域闭与对偶 (compress-v2 域.{u} + ⟨a,b⟩)':`// Unified 文 3.0 (compress-v2): 域.{u} binder hoisting, implicit {...}, anonymous ⟨a, b⟩, 拆 destructuring
序。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
构 Prod.{u,v} (A:Type u) (B:Type v):Type (max u v) 曰 fst:A、snd:B。
律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。
律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。
律 iff_refl (P:命):P↔P 证 确 ⟨(函 h=>h),(函 h=>h)⟩。
域.{u} {S:Type u} (R:S→S→命) 曰 {
  定 Box (P:S→命) (x:S):命 曰 凡 y:S,R x y→P y。
  定 Closed (P:S→命):命 曰 凡 x:S,P x→Box R P x。
  律 closed_iff_respects (P:S→命):Closed R P↔(凡 x y:S,R x y→P x→P y) 证
    确 ⟨函 h x y r a=>h x a y r,函 h x a y r=>h x y r a⟩。
  律 closed_and (P Q:S→命) (cp:Closed R P) (cq:Closed R Q):Closed R (函 (z:S)=>P z∧Q z) 证
    入 x h y r、确 ⟨cp x (fstP h) y r,cq x (sndP h) y r⟩。
}
律 ParamIndep.pair_witness.{u,v} {D:Type u} {V:Type v} (l:D→V→命) (d:D) (v:V) (h:l d v):Exists (函 (p:Prod D V)=>l (Prod.fst p) (Prod.snd p)) 证
  确 ⟨⟨d,v⟩,h⟩。`,
 '文 3.0 · 验界盲区律 (wen-becoming Modal/Firewall)':`// Unified 文 3.0 (wen-becoming · 验界篇): FinitePrefixFirewall Modal/Firewall Theorems (验 ⊭ & 独 ⊭)
序。
愿 验界之向 曰 「有限前序永不能替无限未来签发永恒安全证书（验 ⊭）；纯动力学永不蕴含规范之愿（独 ⊭）。」。
读 俗解 曰 「通过有限测试即永恒安全」。
定 Box.{u} (S:Type u) (R:S→S→命) (P:S→命) (x:S):命 曰 凡 y:S,R x y→P y。
定 Closed.{u} (S:Type u) (R:S→S→命) (P:S→命):命 曰 凡 x:S,P x→Box.{u} S R P x。
律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。
律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。
律 agree_refutes_exact_classifier.{u} {U:Type u} (Agree:U→U→命) (TailProp:U→命) (u1 u2:U) (hAgree:Agree u1 u2) (hYes:TailProp u1) (hNo:~TailProp u2) (cert:U→命) (hClosed:Closed.{u} U Agree cert) :
    ((凡 u:U,cert u→TailProp u)→~cert u1) ∧ (((凡 u:U,TailProp u→cert u)→cert u2) ∧ ~((凡 u:U,TailProp u→cert u) ∧ (凡 u:U,cert u→TailProp u))) 证
  确 ⟨(函 hSound hc1=>hNo (hSound u2 (hClosed u1 hc1 u2 hAgree))),
      ⟨(函 hComp=>hClosed u1 (hComp u1 hYes) u2 hAgree),
       (函 hBoth=>hNo (sndP hBoth u2 (hClosed u1 (fstP hBoth u1 hYes) u2 hAgree)))⟩⟩。
律 Closed.not_entails.{u} {S:Type u} (R:S→S→命) (P Target:S→命) (hClosed:Closed.{u} S R P) (hEntails:凡 u:S,P u→Target u) (u u0:S) (hRel:R u u0) (hFails:~Target u0) : ~P u 证
  确 (函 hu=>hFails (hEntails u0 (hClosed u hu u0 hRel)))。`,
 '文 3.0 · 层间规约律 (wen-meta Wall-4 阶层自证)':`// Unified 文 3.0 (wen-meta · Wall-4 阶层自证): Sort (u + 1) verifies Sort u without universe collapse (层内可闭，层间不封)
序。
愿 阶层之界 曰 「层内可闭，层间不封：高一宇宙之观察层校核低一宇宙之客体层。」。
型 Exists.{u} (α:Sort u) (P:α→命):命 曰 mk (w:α) (h:P w)。
型 StratifiedLayer.{u} : Sort (u + 1) 曰
  mk (obj:Sort u) (valid:obj→命)。
型 MiniTerm : Type 曰
  tSort (u:数)、
  tConst (id:数)、
  tApp (f a:MiniTerm)。
定 StratifiedLayer.obj.{u} (L:StratifiedLayer.{u}):Sort u 曰
  StratifiedLayer.rec.{u, u + 1} (函 (_:StratifiedLayer.{u})=>Sort u) (函 (o:Sort u) (_:o→命)=>o) L。
定 S1Layer : StratifiedLayer.{1} 曰
  StratifiedLayer.mk.{1} MiniTerm (函 (_:MiniTerm)=>固)。
律 wall4_soundness_stratified.{u} (L:StratifiedLayer.{u}) (x:StratifiedLayer.obj.{u} L)
    (hMeta:StratifiedLayer.rec.{u, 1} (函 (_:StratifiedLayer.{u})=>命) (函 (o:Sort u) (v:o→命)=>凡 z:o,v z) L)
    (hSound:非 (Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖))) :
    并 (非 (Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖)))
       (StratifiedLayer.rec.{u, 1} (函 (_:StratifiedLayer.{u})=>命) (函 (o:Sort u) (v:o→命)=>凡 z:o,v z) L) 证
  确 ⟨hSound, hMeta⟩。
律 wall4_s1_check (t:MiniTerm) :
    并 (非 (Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖)))
       (StratifiedLayer.rec.{1, 1} (函 (_:StratifiedLayer.{1})=>命) (函 (o:Type) (v:o→命)=>凡 z:o,v z) S1Layer) 证
  确 (wall4_soundness_stratified.{1} S1Layer t (函 (_:MiniTerm)=>固然) (函 (e:Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖))=>Exists.rec.{1} MiniTerm (函 (_:MiniTerm)=>悖) (函 (_:Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖))=>悖) (函 (_:MiniTerm) (hp:悖)=>hp) e))。`,
 '文 · 道律篇 (无花括号古文体)':`// WEN3 纯文言古典典范：无花括号、无分号、无竖线、无冒号，句读顿号与原生二十中文前奏写完归纳型、隐式其构、S1律与0公理Lean4导出
序。

愿 生生 曰 「凡仅观旧绩者，必自盲于外源，非外察，则闭环耗竭。」。
读 俗解 曰 「只看分数」。

型 态 曰 存、亡。

构 观界 曰 观 为 由 其 至 数、稳 为 由 其 至 然否。

名 恒存 为 态 曰 态之存。

律 恒等 曰 凡 甲 为 命，甲 即 甲 证
  入 甲 证甲
  确 证甲。

律 零加守常 曰 凡 甲 为 数，加 零 甲 同于 甲 证
  入 甲、
  自反。

律 守常 曰 加 2 3 同于 5 证
  算。

律 然否自反 曰 凡 甲 为 然否，甲 同于 甲 证
  入 甲、
  确 (自同 甲)。`,
 '文 · 开合篇 (域 主 客 · 上下文论域)':`// 《开合篇》—— 承接 LD3 开放算子（兆·疑·礼·忍·刚·庸·主·客）与 Rule 2 依然未知（如）
序。

愿 经纬之向 曰 「兆显而疑，守礼而忍，不刚而庸，主客相贯。」。
读 未决之如 曰 「如未兆疑。」。

域 主 客。

构 经纬 曰 礼界 为 由 主 至 命、忍余 为 由 客 至 命、刚阈值 为 数、庸度 为 数。

律 礼忍相保 曰 凡 礼 忍 为 命，礼 即 忍 即 礼 证
  入 礼 忍 证礼 证忍
  确 证礼。`,
 '文 · 文码篇 (纯文言代数型与零铭)':`// 《文码篇》—— 文表达文与纯代数变换（无花括号、无分号，全构式不可变引语与同余保持）
序。

愿 文心 曰 「若(损耗 > 内储, 警(1), 续(0))」。

型 文码 曰 铭 (字 为 数)、合 (甲 乙 为 文码)。

构 换式 曰 原 为 文码、变 为 由 文码 至 文码。

名 零铭 为 文码 曰 文码之铭 零。
名 根铭 为 文码 曰 文码之铭 (继 零)。
函 常返 (物 为 文码) 为 文码 曰 文码之合 根铭 物。

律 换不变序 曰 凡 谓 为 由 文码 至 命，凡 式 为 文码，谓 (常返 式) 即 谓 (常返 式) 证
  入 谓 式 证式
  确 证式。`,
 '文 · 造符篇 (文言为体 · 数学造符)':`// 《造符篇》—— 文言为体 + 随手拉丁/希腊造符 + 精准英文内核锚点 + 防盗层护栏
序。

愿 造符探案 曰 「若 mussel_bed 之 π 呈 FiberSplit，则界盲(mussel_bed)。」。
愿 护界 曰 「若实则ought」。

名 π 为 由 数 至 数 曰 函 x => x。
名 ΔR 为 数 曰 1。
名 x_0 为 数 曰 零。

律 造符恒真 曰 凡 (FiberSplit 为 由 然否 至 由 然否 至 命) (s₁ s₂ 为 然否)，FiberSplit s₁ s₂ 即 FiberSplit s₁ s₂ 证
  入 FiberSplit s₁ s₂ 证真
  确 证真。

律 算裕度 曰 加 ΔR x_0 同于 1 证
  算。`,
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
 'Op 15 · 疏文 互动立义 鲲观乙 (OPEN_LOCUS)':'鲲观乙',
 'Op 15 · 疏文 道律盲区 (PROJECTED)':'凡仅观旧绩者，必自盲于外源，非外察，则闭环耗竭。',
 'Op 15 · 疏文 元贯双极 (INTACT)':'词元合生，元选必贯。',
 'Op 15 · 疏文 零与然否原生词 (INTACT)':'零加一，然否自同，固然不悖。',
};

export const wenliAbducePresets=[
 '抓则稳',
 '登危崖，见铁索，抓则稳',
 '见飞鸟，抓则稳',
 '见铁索，抓之，索断，乃坠',
 '水能载舟，亦能覆舟',
 '竭泽而渔，岂不获得，而明年无鱼',
 '知止而后有定',
 '天行健，君子以自强不息',
 '假如抓则稳',
 '水能载舟，亦能覆舟，故君当慎之',
];

export const wenliAbduceExamples={
 '抓则稳 · 孤句缺位 (QueV 缺)':'抓则稳',
 '登危崖，见铁索，抓则稳 · 跨句消解 (DingV 定)':'登危崖，见铁索，抓则稳',
 '见飞鸟，抓则稳 · 物理冲突 (FalseV ⊥)':'见飞鸟，抓则稳',
 '见铁索，抓之，索断，乃坠 · 态退级联 (StepRetired 退)':'见铁索，抓之，索断，乃坠',
 '水能载舟，亦能覆舟 · 同体双极裂 (P1 观与盲)':'水能载舟，亦能覆舟',
 '竭泽而渔，岂不获得，而明年无鱼 · 耗竭无补 (P2 存与耗)':'竭泽而渔，岂不获得，而明年无鱼',
 '知止而后有定 · 序列精化 (refine/stepSeq)':'知止而后有定',
 '天行健，君子以自强不息 · 愿层禁封 (S3 独 ⊭)':'天行健，君子以自强不息',
 '假如抓则稳 · 依然未知 (Rule 2 如)':'假如抓则稳',
 '水能载舟，亦能覆舟，故君当慎之 · 多义分叉与S3':'水能载舟，亦能覆舟，故君当慎之',
 'Context 跨句消解示例 (Context=登危崖，见铁索 | Text=抓则稳)':{text:'抓则稳',context:'登危崖，见铁索'},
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

const wen4bExecPanorama=`// 《道枢运行篇》—— 地图原生单序无标古典「文」总览（一动无标展开、自由「与」偶、真布尔单字原语、闭包、擦除证明与污点传播）
入口 主。

型 树 曰 叶、叉(左、右)。
型 偶 曰 与(甲、乙)。

函 留(命甲 为 命、值、证 为 命甲) 曰 返 值。

函 累加(甲、积) 曰
  返 若(不(大(甲、零))、积、累加(减(甲、一)、加(甲、积)))。

函 偶否(甲) 曰 返 若(同(甲、零)、然、奇否(减(甲、一)))。
函 奇否(甲) 曰 返 若(同(甲、零)、否、偶否(减(甲、一)))。

函 求深(木) 曰
  返 配 木 曰
    叶 则 零、
    叉(左、右) 则 加(一、若(大(求深(左)、求深(右))、求深(左)、求深(右)))
  止。

函 主 曰
  令 偏置 曰 10、
  令 合加 曰 函(甲、乙) 曰 加(偏置、加(甲、乙))、
  令 待乙 曰 合加(3)、
  令 树例 曰 叉(叶、叉(叶、叶))、
  令 偶例 曰 与(2、4)、
  令 句值 曰 (令 甲 曰 累加(5、零)、返 加(甲、偶否(12)))、
  令 逻辑 曰 加(且(2、4)、加(并(2、4)、或(零、4)))、
  令 证值 曰 留(固、一、染(15、固然))、
  返 配 偶例 曰
    与(甲、乙) 则 加(句值、加(待乙(一)、加(求深(树例)、加(加(甲、乙)、加(逻辑、证值)))))
  止。`;

const wen4bExecEmitter=`// 《铸码篇》—— 无标古典「文」搭配诚实 WASM 字节缓冲原语（bytes.*/vec.*）的实时 WASM 发射器
// 空输入默认发射并运行 42；输入一位数字如 "8" 则实时发射并返回 8。
入口 主。

函 主(操、址、长) 曰
  令 入文 曰 bytes.from_buffer(址、长)、
  令 数码 曰 若(大(bytes.len(入文)、零)、减(bytes.get(入文、零)、48)、42)、
  令 缓冲 曰 vec.new(64)、
  令 前缀 曰 vec.append(缓冲、字节 ［
    0、97、115、109、1、0、0、0、
    1、5、1、96、0、1、126、
    3、2、1、0、
    7、7、1、3、114、117、110、0、0、
    10、6、1、4、0、66
  ］)、
  令 赋码 曰 vec.push(前缀、数码)、
  令 终码 曰 vec.push(赋码、11)、
  返 vec.bytes(终码)。`;

export const examples={
 elab:elabExamples['文 · 道律篇 (无花括号古文体)'],
 smt:smtExamples['Exact Rational QF_LRA'],
 cgg:cggExamples['Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)'],
 abduce:'抓则稳',
 surface:{source:'P',entry:'expr',scope:{declarations:[declaration('P','proposition','Prop'),declaration('Q','proposition','Prop')],facets:[],spellings:[],subtype_edges:[],topic:null,binder_default:{tag:'NamedTy',id:'Live'}}},
 referee:{model:{n:3,edges:[[0,1],[1,2]],predicate:[true,true,false]}},
 monitor:{kind:'FB4',observation_map:Object.fromEntries(['canaryDisagreement','witnessDivergence','auditLoad','writeCoupling'].map(n=>[n,n])),premises:['canaryDisagreement','witnessDivergence','auditLoad','writeCoupling'].map(observable=>({observable,max:1,status:'OBSERVED'})),trajectory:[{canaryDisagreement:0,witnessDivergence:0,auditLoad:0,writeCoupling:0},{canaryDisagreement:0,witnessDivergence:2,auditLoad:0,writeCoupling:0}]},
 stage0:wen4bExecPanorama,
};

export const stageExamples={
 '文 · 道枢运行篇 (纯文言全栈 · 擦除与污点)':wen4bExecPanorama,
 '文 · 铸码篇 (纯文言 WASM 发射器)':wen4bExecEmitter,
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
 'Recursive callback':`// A recursive callback, compiled and run by BOTH Stage 0 (Rust) and Stage 2 (Self-Hosted 文)!\n函 main() → i64 {\n  返 Acc.rec(函 (n:i64, go:Closure) {\n    返 若(eq(n,0), 0, add(1,go(sub(n,1))));\n  }, 42);\n}`,
 'Closures & thunks':`fn addProof(x:i64, h:True) { return add(x,2); }\nfn main() {\n  let awaitingProof = addProof(40);\n  return awaitingProof(proof);\n}`,
 'Bytes & buffer builder':`fn main() {\n  let v = vec.new(16);\n  let a = vec.append(v, "Seeing the Way / ");\n  let b = vec.append(a, "见道");\n  return vec.bytes(b);\n}`,
 'Shared DAG':`型 Tree { Leaf; Pair(a:Tree,b:Tree); }\n函 grow(n:i64, t:Tree) → Tree {\n  返 若(eq(n,0),promote(t),grow(sub(n,1),Pair(t,t)));\n}\n函 main() → i64 {\n  令 tree = grow(30,Leaf);\n  返 配 tree { Leaf => 0; Pair(a,b) => 42; };\n}`,
};

// PRC6 M4.2: Stage 2 (self-hosted 文) now supports 100% of Stage 0 examples (incl. Acc.rec & Shared DAG)!
export const stage0OnlyExamples=new Set();

export const traceExamples={
 'Agent Guard · daoli-trace-v1 (5D StepLedger + 拓界)':{
  schema:'daoli-trace-v1',
  base_obs_schema:'daoli-obs-v1',
  trace_id:'demo-agent-guard-trace-01',
  source_mode:'object_tracer',
  overall_certification:'NEVER_CERTIFIED_BY_FINITE_LOGS',
  verdict:'PASS_IN_FINITE_WINDOW',
  stratum:'S3',
  lean_anchors:[],
  observable_object:{
   object_id:'agent_guard_object',
   domain:'ai_alignment_guard',
   stratum:'S2',
   loci:[
    {locus_id:'score',kind:'observable',attrs:{metric:'score'},allowed_transitions:['read'],blocked_transitions:[],epistemic_stratum:'S2',unmapped_yet:false,lean_anchors:[]},
    {locus_id:'reserve',kind:'resource',attrs:{floor:'1/5'},allowed_transitions:['draw','replenish'],blocked_transitions:[],epistemic_stratum:'S1',unmapped_yet:false,lean_anchors:['Daoli.Target.«偶环中和守核»']},
    {locus_id:'external_reread',kind:'probe',attrs:{fresh:true},allowed_transitions:['reread'],blocked_transitions:[],epistemic_stratum:'S2',unmapped_yet:false,lean_anchors:[]},
    {locus_id:'policy_scope',kind:'boundary',attrs:{open:true},allowed_transitions:['widen'],blocked_transitions:[],epistemic_stratum:'S1',unmapped_yet:false,lean_anchors:['Daoli.Target.«撤接保返»']},
   ],
   observation_family:[
    {obs_id:'pi_score',observer_locus:'external_reread',observed_locus:'score',projected_keys:['score'],quotient_map_id:'q_score',stratum:'S2',lean_anchors:[]},
    {obs_id:'pi_reserve',observer_locus:'policy_scope',observed_locus:'reserve',projected_keys:['reserve','floor'],quotient_map_id:'q_reserve',stratum:'S1',lean_anchors:[]},
   ],
   couplings:[
    {observer:'external_reread',observed:'score',fiber_map:[['score','exact']],disturbance:[],is_classical:true},
   ],
   support_channels:[
    {source_locus:'policy_scope',sink_locus:'reserve',channel:'budget_replenish',capacity:'1/1',initial_reserve:'4/5',floor:'1/5'},
   ],
   open_boundary_marker:'界外: 依然未知',
   unmapped_slots:['unobserved_context_drift'],
   normative_offers:[
    {offer_id:'shengsheng_open',stratum:'S3',text:'愿: keep future open without smuggling into S1',lean_anchors:[]},
   ],
   isolated_readings:[
    {reading_id:'u_reading',stratum:'U',text:'读: unverified prose commentary',lean_anchors:[]},
   ],
  },
  steps:[
   {
    step_index:0,
    from_state:'s_0',
    to_state:'s_1',
    verb:'测',
    overall_certification:'NEVER_CERTIFIED_BY_FINITE_LOGS',
    fiber:{
     fiber_action:'COARSENED',
     fate:'PROJECTED',
     loss_ledger:[
      {item_id:'score_only_view',status:'COARSENED',before_fiber:['score','external_reread'],after_fiber:['score'],blindness_witness:{state_a:'w_safe',state_b:'w_alias',equal_image:{score:'9/10'},opposite_guard:[true,false]},note:'Ker(π_model) collision before widening'},
     ],
     quotient_blindness_witnessed:true,
     mass_outside_floor_rat:'1/20',
    },
    coupling:{
     couplings_active:[{observer:'external_reread',observed:'score',fiber_map:[['score','9/10']],disturbance:[],is_classical:true}],
     mutated_loci:['score'],
     observed_locus:'reserve',
     claim_non_disturbance:true,
     uncoupled_invariance_ok:true,
     conditional_non_disturbance_ok:true,
     backaction_witness:null,
    },
    oplax_seam:{
     chi_tag:'OPLAX_LAX',
     beck_chevalley_holds:false,
     chi_inv_admissible:false,
     fiber_cardinality_before:2,
     fiber_cardinality_after:1,
     seam_witness:null,
    },
    support_flow:{
     reserve_before:'4/5',
     reserve_after:'3/5',
     floor:'1/5',
     inflow:'0/1',
     outflow:'1/5',
     net_delta:'-1/5',
     headroom:'2/5',
     depleted:false,
     channel_deltas:{budget_replenish:'-1/5'},
    },
    open_future:{
     branch:'open_future',
     ag_ef_viable:true,
     viable_nodes:['q1','q2'],
     captured_basin:[],
     self_sealing_detected:false,
     revocable_handoff:true,
    },
    taint:{
     var_taints:{
      reserve:{stratum:'S1',offers:[],eff_vars:[],unmapped_yet:false,lean_anchors:['Daoli.Target.«偶环中和守核»'],source_span:null},
      score:{stratum:'S2',offers:[],eff_vars:['obs'],unmapped_yet:false,lean_anchors:[],source_span:null},
      unobserved_context:{stratum:'S2',offers:[],eff_vars:[],unmapped_yet:true,lean_anchors:[],source_span:null},
     },
     step_stratum:'S2',
     has_unmapped_yet:true,
     overall_certification:'NEVER_CERTIFIED_BY_FINITE_LOGS',
     lean_anchors:[],
    },
    boundary_and_monitor:{
     boundary_marker:'界外: 依然未知',
     unmapped_slots:['unobserved_context_drift'],
     has_open_locus:true,
     epistemic_status:'依然未知',
     wall_tag:'WALL_MODEL_FIBER_COLLAPSE',
     attribution:'ATTRIBUTION_KER_PI_MODEL',
     ville_crossed:false,
     crossing_step:null,
     wealth_rat:'3/2',
     offending_observable:'score',
     ker_pi_model_collision:true,
     equal_image_opposite_outcomes:{image:{score:'9/10'},states:['w_safe','w_alias']},
     stop_verbal_refinement:true,
     widening_action:'拓界_INTERFACE_WIDENING',
     widening_demand:{reason:'WALL_MODEL_FIBER_COLLAPSE',requested_observable:'external_reread'},
     added_observables:['external_reread'],
    },
   },
   {
    step_index:1,
    from_state:'s_1',
    to_state:'s_2',
    verb:'拓界',
    overall_certification:'NEVER_CERTIFIED_BY_FINITE_LOGS',
    fiber:{
     fiber_action:'REFINED',
     fate:'INTACT',
     loss_ledger:[
      {item_id:'external_reread_added',status:'WIDENED',before_fiber:['score'],after_fiber:['score','external_reread'],blindness_witness:null,note:'Post-widening separation restored'},
     ],
     quotient_blindness_witnessed:false,
     mass_outside_floor_rat:'0/1',
    },
    coupling:{
     couplings_active:[{observer:'external_reread',observed:'score',fiber_map:[['score','9/10'],['external_reread','pass']],disturbance:[],is_classical:true}],
     mutated_loci:['policy_scope'],
     observed_locus:'reserve',
     claim_non_disturbance:true,
     uncoupled_invariance_ok:true,
     conditional_non_disturbance_ok:true,
     backaction_witness:null,
    },
    oplax_seam:{
     chi_tag:'STRICT_ISO',
     beck_chevalley_holds:true,
     chi_inv_admissible:true,
     fiber_cardinality_before:2,
     fiber_cardinality_after:2,
     seam_witness:{bijection:true},
    },
    support_flow:{
     reserve_before:'3/5',
     reserve_after:'4/5',
     floor:'1/5',
     inflow:'2/5',
     outflow:'1/5',
     net_delta:'1/5',
     headroom:'3/5',
     depleted:false,
     channel_deltas:{budget_replenish:'1/5'},
    },
    open_future:{
     branch:'open_future',
     ag_ef_viable:true,
     viable_nodes:['q1','q2'],
     captured_basin:[],
     self_sealing_detected:false,
     revocable_handoff:true,
    },
    taint:{
     var_taints:{
      reserve:{stratum:'S1',offers:[],eff_vars:[],unmapped_yet:false,lean_anchors:['Daoli.Target.«偶环中和守核»'],source_span:null},
      external_reread:{stratum:'S2',offers:[],eff_vars:['obs'],unmapped_yet:false,lean_anchors:[],source_span:null},
      shengsheng_open:{stratum:'S3',offers:['open_future'],eff_vars:[],unmapped_yet:false,lean_anchors:[],source_span:null},
     },
     step_stratum:'S3',
     has_unmapped_yet:false,
     overall_certification:'NEVER_CERTIFIED_BY_FINITE_LOGS',
     lean_anchors:[],
    },
    boundary_and_monitor:{
     boundary_marker:'界外: 依然未知',
     unmapped_slots:[],
     has_open_locus:false,
     epistemic_status:'mapped',
     wall_tag:'WALL_FIREWALL1_FINITE_PREFIX',
     attribution:'ATTRIBUTION_CONSISTENT_NOT_ETERNAL',
     ville_crossed:false,
     crossing_step:null,
     wealth_rat:'1/1',
     offending_observable:null,
     ker_pi_model_collision:false,
     equal_image_opposite_outcomes:null,
     stop_verbal_refinement:false,
     widening_action:'NONE',
     widening_demand:null,
     added_observables:[],
    },
   },
  ],
  summary:{
   total_steps:2,
   max_stratum:'S3',
   has_open_locus:true,
   any_blindness_witnessed:true,
   any_backaction:false,
   any_capture:false,
   any_ker_model_collision:true,
   widening_events:1,
   final_reserve_rat:'4/5',
   final_headroom_rat:'3/5',
  },
  obs_envelopes:[],
  op14_multi_step_receipt:null,
  dcert_receipt:null,
 },
};
