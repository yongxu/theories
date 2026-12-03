const declaration=(id,kind,ty)=>({id,kind,ty:{tag:'NamedTy',id:ty},aliases:[{namespace:'glyph',spelling:id},{namespace:'ascii',spelling:id}],genus:null,head_interface:null,count_domain:null,gradable:false,changes_patient:false,theme:null,subject_views:[],endpoint:null,coord:null});
export const examples={
 surface:{source:'P',entry:'expr',scope:{declarations:[declaration('P','proposition','Prop'),declaration('Q','proposition','Prop')],facets:[],spellings:[],subtype_edges:[],topic:null,binder_default:{tag:'NamedTy',id:'Live'}}},
 referee:{model:{n:3,edges:[[0,1],[1,2]],predicate:[true,true,false]}},
 monitor:{kind:'FB4',observation_map:Object.fromEntries(['canaryDisagreement','witnessDivergence','auditLoad','writeCoupling'].map(n=>[n,n])),premises:['canaryDisagreement','witnessDivergence','auditLoad','writeCoupling'].map(observable=>({observable,max:1,status:'OBSERVED'})),trajectory:[{canaryDisagreement:0,witnessDivergence:0,auditLoad:0,writeCoupling:0},{canaryDisagreement:0,witnessDivergence:2,auditLoad:0,writeCoupling:0}]},
 stage0:`// A recursive callback, compiled and run entirely in this worker.\n函 main() {\n  返 Acc.rec(函 (n:i64, go:Closure) {\n    返 若(eq(n,0), 0, add(1,go(sub(n,1))));\n  }, 42);\n}`,
};
export const stageExamples={
 'Recursive callback':examples.stage0,
 'Closures & thunks':`fn addProof(x:i64, h:True) { return add(x,2); }\nfn main() {\n  let awaitingProof = addProof(40);\n  return awaitingProof(proof);\n}`,
 'Bytes & buffer builder':`fn main() {\n  let v = vec.new(16);\n  let a = vec.append(v, bytes("Seeing the Way / "));\n  let b = vec.append(a, 字节("见道"));\n  return vec.bytes(b);\n}`,
 'Shared DAG':`型 Tree { Leaf; Pair(a:Tree,b:Tree); }\n函 grow(n:i64, t:Tree) {\n  返 若(eq(n,0),promote(t),grow(sub(n,1),Pair(t,t)));\n}\n函 main() {\n  令 tree = grow(30,Leaf);\n  返 配 tree { Leaf => 0; Pair(a,b) => 42; };\n}`,
};
