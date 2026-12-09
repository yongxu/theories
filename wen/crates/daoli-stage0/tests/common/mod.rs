use daoli_kernel::{Term,Level,RoleSlot as R,DeclInput,InductiveInput,CtorInput,Totality,TaintEffect,Env,KernelBudget};
pub fn c(n:u32)->Term{Term::const_simple(n)}
pub fn v(n:u32)->Term{Term::var(n)}
pub fn pi(a:Term,b:Term)->Term{Term::pi_clean(R::Value,a,b)}
pub fn lam(a:Term,b:Term)->Term{Term::lam_clean(R::Value,a,b)}
pub fn app(f:Term,args:impl IntoIterator<Item=Term>)->Term{args.into_iter().fold(f,Term::app)}
pub fn cl(n:u32,levels:&[u32])->Term{Term::const_with(n,levels.iter().map(|&n|{let mut l=Level::Zero;for _ in 0..n{l=Level::succ(l)}l}).collect(),vec![])}
pub fn num(n:u32)->Term{(0..n).fold(c(11),|v,_|Term::app(c(12),v))}
pub fn def(id:u32,name:&str,ty:Term,val:Term)->DeclInput{DeclInput::Def{id,name:name.into(),level_params:0,eff_params:0,declared_eff:TaintEffect::clean_s1(),totality:Totality::Total,ty,val,transparent:false,level_constraints:vec![]}}
fn ind(id:u32,name:&str,levels:u32,params:u32,ty:Term,ctors:Vec<(u32,&str,Term)>,rec:u32)->DeclInput{DeclInput::Inductive(InductiveInput{id,name:name.into(),level_params:levels,eff_params:0,declared_eff:TaintEffect::clean_s1(),num_params:params,mutual_count:1,ty,ctors:ctors.into_iter().map(|(id,name,ty)|CtorInput{id,name:name.into(),ty}).collect(),rec_id:rec,rec_name:format!("{}.rec",name),level_constraints:vec![]})}
pub struct Fixture{pub decls:Vec<DeclInput>,pub env:Env}
impl Fixture{
 pub fn new()->Self{Self{decls:vec![],env:Env::new()}}
 pub fn add(&mut self,d:DeclInput){self.env.add_decl(d.clone(),&mut KernelBudget::default()).unwrap_or_else(|e|panic!("declaration {:?}: {:?}",d,e));self.decls.push(d);}
 pub fn root(mut self,term:Term)->(Vec<DeclInput>,Env,Term){let(ty,_)=daoli_kernel::infer_type_with_ctx(&self.env,&mut vec![],&term,&mut KernelBudget::default()).expect("root is a genuine typed term");self.add(def(499,"program",ty,term.clone()));(self.decls,self.env,term)}
}
pub fn base()->Fixture{
 let mut f=Fixture::new();
 f.add(ind(1,"DataBool",0,0,Term::type0(),vec![(2,"no",c(1)),(3,"yes",c(1))],4));
 f.add(ind(10,"Natural",0,0,Term::type0(),vec![(11,"nil",c(10)),(12,"next",pi(c(10),c(10)))],13));
 let u=Term::Sort(Level::Param(0));
 let eq=Term::const_with(20,vec![Level::Param(0)],vec![]);
 f.add(ind(20,"Identity",1,2,pi(u.clone(),pi(v(0),pi(v(1),Term::prop()))),vec![(21,"same",pi(u.clone(),pi(v(0),app(eq,[v(1),v(0),v(0)]))))],22));
 // Genuine dependent Sigma, including universe-polymorphic Prop second fields.
 let bty=pi(v(0),Term::Sort(Level::Param(1)));
 let sigma=Term::const_with(30,vec![Level::Param(0),Level::Param(1)],vec![]);
 f.add(ind(30,"DependentPair",2,2,
  pi(u.clone(),pi(bty.clone(),Term::Sort(Level::max(Level::succ(Level::Zero),Level::max(Level::Param(0),Level::Param(1)))))),
  vec![(31,"pair",pi(u.clone(),pi(bty,pi(v(1),pi(app(v(1),[v(0)]),app(sigma,[v(3),v(2)]))))))],32));
 let pred=pi(v(0),Term::prop());let sub=Term::const_with(40,vec![Level::Param(0)],vec![]);
 f.add(ind(40,"Refinement",1,2,pi(u.clone(),pi(pred.clone(),Term::Sort(Level::max(Level::succ(Level::Zero),Level::Param(0))))),
  vec![(41,"refine",pi(u.clone(),pi(pred,pi(v(1),pi(app(v(1),[v(0)]),app(sub,[v(3),v(2)]))))))],42));
 f.add(ind(50,"Empty",0,0,Term::prop(),vec![],51));
 f.add(ind(55,"Truth",0,0,Term::prop(),vec![(56,"trivial",c(55))],57));
 f.add(ind(60,"StrictBelow",0,0,pi(c(10),pi(c(10),Term::prop())),vec![
  (61,"below_next",pi(c(10),app(c(60),[v(0),app(c(12),[v(0)])]))),
  (62,"below_step",pi(c(10),pi(c(10),pi(app(c(60),[v(1),v(0)]),app(c(60),[v(2),app(c(12),[v(1)])])))))
 ],63));
 f.add(ind(65,"BoundedNatural",0,1,pi(c(10),Term::type0()),vec![(66,"bounded",pi(c(10),pi(c(10),pi(app(c(60),[v(0),v(1)]),app(c(65),[v(2)])))))],67));
 let rty=pi(v(0),pi(v(1),Term::prop()));
 let hty=pi(v(2),pi(app(v(2),[v(0),v(1)]),app(c(70),[v(4),v(3),v(1)])));
 f.add(ind(70,"Accessible",0,2,pi(Term::type0(),pi(rty.clone(),pi(v(1),Term::prop()))),
  vec![(71,"accessible",pi(Term::type0(),pi(rty,pi(v(1),pi(hty,app(c(70),[v(3),v(2),v(1)]))))))],72));
 // Checked definitions: no evaluator instruction is identified by these names.
 let motive=lam(c(10),c(10));let step=lam(c(10),lam(c(10),app(c(12),[v(0)])));
 let mut add=def(80,"plus",pi(c(10),pi(c(10),c(10))),lam(c(10),lam(c(10),app(cl(13,&[1]),[motive.clone(),v(0),step,v(1)]))));
 if let DeclInput::Def{transparent,..}=&mut add{*transparent=true}f.add(add);
 let power=lam(c(10),app(cl(13,&[1]),[motive,num(1),lam(c(10),lam(c(10),app(c(80),[v(0),v(0)]))),v(0)]));
 f.add(def(81,"two_to",pi(c(10),c(10)),power));
 f.add(def(82,"large_dynamic_value",c(10),app(c(80),[app(c(81),[num(65)]),num(7)])));
 f.add(def(83,"bounded_successor",pi(c(10),app(c(65),[app(c(12),[v(0)])])),lam(c(10),app(c(66),[app(c(12),[v(0)]),v(0),app(c(61),[v(0)])]))));
 f
}
pub fn below_two_five()->Term{app(c(62),[num(2),num(4),app(c(62),[num(2),num(3),app(c(61),[num(2)])])])}
pub fn fin_value(bound:Term,fin:Term)->Term{
 let fty=app(c(65),[bound.clone()]);
 let minor=lam(c(10),lam(app(c(60),[v(0),bound.shift(1,0,&mut KernelBudget::default()).unwrap()]),v(1)));
 app(cl(67,&[1]),[bound,lam(fty,c(10)),minor,fin])
}
pub fn dependent(mut f:Fixture)->Fixture{
 // family 0 = Bool; family (succ n) = Nat. It is transparently normalized by the kernel.
 let family=lam(c(10),app(cl(13,&[2]),[lam(c(10),Term::type0()),c(1),lam(c(10),lam(Term::type0(),c(10))),v(0)]));
 let mut d=def(90,"varying_family",pi(c(10),Term::type0()),family);if let DeclInput::Def{transparent,..}=&mut d{*transparent=true}f.add(d);
 let sigma=app(cl(30,&[1,1]),[c(10),c(90)]);
 let first=lam(sigma.clone(),app(cl(32,&[1,1,1]),[c(10),c(90),lam(sigma.clone(),c(10)),lam(c(10),lam(app(c(90),[v(0)]),v(1))),v(0)]));
 let mut d=def(95,"first",pi(sigma,c(10)),first);if let DeclInput::Def{transparent,..}=&mut d{*transparent=true}f.add(d);f
}
pub fn sigma_pair()->Term{app(cl(31,&[1,1]),[c(10),c(90),num(0),c(3)])}
pub fn sigma_snd()->Term{
 let sigma=app(cl(30,&[1,1]),[c(10),c(90)]);
 app(cl(32,&[1,1,1]),[c(10),c(90),lam(sigma,app(c(90),[app(c(95),[v(0)])])),lam(c(10),lam(app(c(90),[v(0)]),v(0))),sigma_pair()])
}
pub fn eq_transport(value_ty:Term,value:Term,force:bool)->Term{
 let eq=|b|app(cl(20,&[1]),[c(1),c(3),b]);
 let motive=lam(c(1),lam(eq(v(0)),value_ty.shift(2,0,&mut KernelBudget::default()).unwrap()));
 let t=app(cl(22,&[1,1]),[c(1),c(3),motive,value,c(3)]);
 if force{app(t,[app(cl(21,&[1]),[c(1),c(3)])])}else{t}
}
pub fn accessibility(mut f:Fixture)->(Fixture,Term){
 let cases=|motive,no,yes,x|app(cl(4,&[1]),[motive,no,yes,x]);
 let predicate=pi(c(1),Term::prop());let empty=pi(Term::prop(),v(0));
 let equal_false_y=pi(predicate.clone(),pi(app(v(0),[c(2)]),app(v(1),[v(3)])));
 let mut d=def(100,"edge",pi(c(1),pi(c(1),Term::prop())),lam(c(1),lam(c(1),cases(lam(c(1),Term::prop()),empty,equal_false_y,v(0)))));if let DeclInput::Def{transparent,..}=&mut d{*transparent=true}f.add(d);
 let edge=|y,x|app(c(100),[y,x]);let acc=|x|app(c(70),[c(1),c(100),x]);let intro=|x,h|app(c(71),[c(1),c(100),x,h]);
 f.add(def(101,"edge_witness",edge(c(2),c(3)),lam(predicate,lam(app(v(0),[c(2)]),v(0)))));
 let h0=lam(c(1),lam(edge(v(0),c(2)),app(v(0),[acc(v(1))])));
 f.add(def(102,"accessible_leaf",acc(c(2)),intro(c(2),h0)));
 let h1=lam(c(1),lam(edge(v(0),c(3)),app(v(0),[lam(c(1),acc(v(0))),c(102)])));
 f.add(def(103,"accessible_parent",acc(c(3)),intro(c(3),h1)));
 let ih=|x|pi(c(1),pi(edge(v(0),x),c(10)));
 let branch_ty=lam(c(1),pi(ih(v(1)),c(10)));
 let leaf=lam(ih(c(2)),num(1));let parent=lam(ih(c(3)),app(c(12),[app(v(0),[c(2),c(101)])]));
 let hty=pi(c(1),pi(edge(v(0),v(1)),acc(v(1))));
 let step=lam(c(1),lam(hty,lam(ih(v(2)),app(cases(branch_ty,leaf,parent,v(2)),[v(0)]))));
 let motive=lam(c(1),lam(acc(v(0)),c(10)));
 let term=app(cl(72,&[1]),[c(1),c(100),motive,step,c(3),c(103)]);(f,term)
}
