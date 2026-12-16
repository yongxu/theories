use std::{borrow::Cow, collections::BTreeMap, sync::Arc};
use crate::{expr::{apps, import, levels, lift, replace, spine, var, E, Form},
    family::Description, sha256::Digest, syntax::{Item, Kind, Level, Selector, Visibility},
    universe::{self, Fuel}, wire::{Reason, Result}};

#[derive(Clone, Debug)]
pub(crate) struct Recursor { pub ty: E, pub large: bool, pub desc: Arc<Description> }
#[derive(Clone, Debug)]
pub(crate) struct Decl {
    pub n: usize, pub ty: E, pub body: Option<E>,
    pub ctors: Vec<E>, pub rec: Option<Recursor>,
}
impl Decl {
    fn new(n: u8, ty: E) -> Self {
        Self { n: usize::from(n), ty, body: None, ctors: Vec::new(), rec: None }
    }
}

pub(crate) const NESTING: usize = 512;
pub(crate) const STACK_BYTES: usize = 64 << 20;

pub(crate) type Env = BTreeMap<Digest, Arc<Decl>>;
#[derive(Clone)]
pub(crate) struct Binding { ty: E, value: Option<E> }
type Ctx = Vec<Binding>;

fn extend(ctx: &[Binding], ty: &E, value: Option<E>) -> Ctx {
    let mut out = ctx.to_vec();
    out.push(Binding { ty: ty.clone(), value });
    out
}
fn binding(ctx: &[Binding], i: usize) -> Result<&Binding> {
    let position = i.checked_add(1).and_then(|n| ctx.len().checked_sub(n)).ok_or(Reason::Limit)?;
    debug_assert!(position < ctx.len());
    Ok(&ctx[position])
}

pub(crate) struct Checker<'a> {
    pub env: &'a Env, pub fuel: &'a mut Fuel,
    pub staged: Option<&'a Env>,
    private: Option<(Digest, Decl)>,
    recursor_under_check: Option<E>,
    pub recursor_checks: usize,
}

impl<'a> Checker<'a> {
    pub fn new(env: &'a Env, fuel: &'a mut Fuel) -> Self {
        Self { env, fuel, staged: None, private: None, recursor_under_check: None, recursor_checks: 0 }
    }

    fn step(&mut self, depth: usize) -> Result<()> {
        self.fuel.step()?;
        if depth > NESTING { return Err(Reason::Limit); }
        Ok(())
    }
    fn decl(&self, f: &Digest) -> Result<&Decl> {
        if let Some((face, d)) = &self.private {
            if face == f { return Ok(d); }
        }
        self.staged.and_then(|e| e.get(f)).or_else(|| self.env.get(f)).map(Arc::as_ref).ok_or(Reason::Unresolved)
    }

    pub fn whnf(&mut self, ctx: &[Binding], term: &E, depth: usize) -> Result<E> {
        use Form::*;
        let mut head = term.clone();
        let mut args = Vec::new(); // Next argument is at the end.
        let mut reduced = false;
        loop {
            self.step(depth)?;
            while let App(f,x) = head.kind() {
                self.fuel.step()?;
                args.push(x.clone());
                if args.len() >= crate::expr::HEIGHT { return Err(Reason::Limit); }
                head = f.clone();
            }
            head = match head.kind() {
                Var(i) => match &binding(ctx, *i)?.value {
                    Some(v) => lift(v, i + 1, self.fuel)?,
                    None => break,
                },
                Let(_, v, b) => replace(b, std::slice::from_ref(v), 0, self.fuel)?,
                Lam(_, b) if !args.is_empty() => {
                    let arg = args.pop().expect("nonempty spine");
                    replace(b, std::slice::from_ref(&arg), 0, self.fuel)?
                }
                Ref(f, Selector::Item, us) => {
                    let decl = self.decl(f)?;
                    if us.len() != decl.n { return Err(Reason::LevelCount); }
                    let Some(body) = decl.body.clone() else { break };
                    levels(&body, us, self.fuel)?
                }
                Ref(f, Selector::Recursor, us) => {
                    let decl = self.decl(f)?;
                    let rec = decl.rec.clone().ok_or(Reason::Selector)?;
                    let extra = usize::from(rec.large);
                    if us.len() != decl.n + extra { return Err(Reason::LevelCount); }
                    let family_levels = us.get(extra..).ok_or(Reason::LevelCount)?;
                    debug_assert_eq!(family_levels.len(),decl.n);
                    let d = &rec.desc;
                    let p = d.params.len();
                    let major = p + 1 + d.branches.len() + d.indices.len();
                    if args.len() <= major { break; }
                    let value = self.whnf(ctx, &args[args.len() - 1 - major], depth + 1)?;
                    let (ctor, actuals) = spine(&value);
                    let Ref(g, Selector::Constructor(k), ctor_levels) = ctor.kind() else { break };
                    if f != g { break; }
                    if ctor_levels.len() != family_levels.len() { return Err(Reason::LevelCount); }
                    let Some(branch) = d.branches.get(*k as usize) else { break };
                    if actuals.len() != p + branch.fields.len() { break; }
                    args.reverse();
                    let body = d.iota(&head, &args, *k as usize, &actuals[p..], family_levels, self.fuel)?;
                    args.clear();
                    body
                }
                _ => break,
            };
            reduced = true;
        }
        if reduced { apps(head, args.into_iter().rev()) } else { Ok(term.clone()) }
    }

    pub fn convert(&mut self, ctx: &[Binding], a: &E, b: &E, depth: usize) -> Result<bool> {
        use Form::*;
        let mut ctx = Cow::Borrowed(ctx);
        let (mut a, mut b) = (a.clone(), b.clone());
        let mut depth = depth;
        let mut codomain = false;
        loop {
            self.step(depth)?;
            if a.same(&b) { return Ok(true); }
            a = self.whnf(&ctx, &a, depth)?;
            b = self.whnf(&ctx, &b, depth)?;
            // Equal domains and an equal final codomain imply equal sorts at
            // every intervening Pi. Check the terminal codomains' universes
            // before comparing them, even when the outer products live in Prop.
            if let (Pi(x,t),Pi(y,u)) = (a.kind(),b.kind()) {
                if !self.same_type(&ctx,x,y,depth+1)? { return Ok(false); }
                ctx.to_mut().push(Binding { ty:x.clone(), value:None });
                (a,b) = (t.clone(),u.clone());
                codomain = true;
                continue;
            }
            if codomain {
                let u = self.sort_of(&ctx,&a,depth)?;
                let v = self.sort_of(&ctx,&b,depth)?;
                if !universe::equal(&u,&v,self.fuel)? { return Ok(false); }
                codomain = false;
            }
            match (a.kind(), b.kind()) {
                (Sort(x), Sort(y)) => return universe::equal(x, y, self.fuel),
                (Lam(x,t), Lam(y,u)) => {
                    if !self.same_type(&ctx,x,y,depth+1)? { return Ok(false); }
                    ctx.to_mut().push(Binding { ty:x.clone(),value:None });
                    (a,b) = (t.clone(),u.clone());
                }
                (Lam(x,t), _) | (_, Lam(x,t)) => {
                    let other = if matches!(a.kind(), Lam(..)) { &b } else { &a };
                    let applied = apps(lift(other,1,self.fuel)?,[var(0)])?;
                    ctx.to_mut().push(Binding { ty:x.clone(),value:None });
                    (a,b) = (t.clone(),applied);
                }
                _ => {
                    let (l, xs) = spine(&a);
                    let (r, ys) = spine(&b);
                    if xs.len() != ys.len() { return Ok(false); }
                    match (l.kind(), r.kind()) {
                        (Var(i), Var(j)) if i == j => {}
                        (Ref(f,s,us), Ref(g,t,vs)) if f == g && s == t && us.len() == vs.len() => {
                            for (u,v) in us.iter().zip(vs) {
                                if !universe::equal(u,v,self.fuel)? { return Ok(false); }
                            }
                        }
                        _ => return Ok(false),
                    }
                    let mut pairs = xs.into_iter().zip(ys);
                    let Some(last) = pairs.next_back() else { return Ok(true) };
                    for (x,y) in pairs {
                        if !self.convert(&ctx,&x,&y,depth+1)? { return Ok(false); }
                    }
                    (a,b) = last;
                    depth += 1;
                }
            }
        }
    }

    pub fn sort_of(&mut self, ctx: &[Binding], t: &E, depth: usize) -> Result<Level> {
        let ty = self.infer(ctx, t, depth)?;
        match self.whnf(ctx, &ty, depth)?.kind() {
            Form::Sort(l) => {
                // Observe the actual successful judgment on this synthesized term.
                if self.private.is_some() && self.recursor_under_check.as_ref().is_some_and(|r| r.same(t)) {
                    self.recursor_under_check = None;
                    self.recursor_checks += 1;
                }
                Ok(l.clone())
            }
            _ => Err(Reason::Type),
        }
    }
    pub fn same_type(&mut self, ctx: &[Binding], a: &E, b: &E, depth: usize) -> Result<bool> {
        if a.same(b) { return Ok(true); }
        let u = self.sort_of(ctx, a, depth)?;
        let v = self.sort_of(ctx, b, depth)?;
        Ok(universe::equal(&u, &v, self.fuel)? && self.convert(ctx, a, b, depth)?)
    }

    fn check(&mut self, ctx: &[Binding], t: &E, expected: &E, depth: usize) -> Result<()> {
        let actual = self.infer(ctx, t, depth)?;
        if self.same_type(ctx, &actual, expected, depth)? { Ok(()) } else { Err(Reason::Type) }
    }

    pub fn infer(&mut self, ctx: &[Binding], term: &E, depth: usize) -> Result<E> {
        use Form::*;
        self.step(depth)?;
        match term.kind() {
            Sort(u) => E::new(Sort(Level::Succ(Box::new(u.clone()))),self.fuel),
            Var(i) => lift(&binding(ctx,*i)?.ty, i + 1, self.fuel),
            Ref(f,sel,us) => {
                let d = self.decl(f)?;
                let (ty, n) = match sel {
                    Selector::Item => (&d.ty, d.n),
                    Selector::Constructor(k) => (d.ctors.get(*k as usize).ok_or(Reason::Selector)?, d.n),
                    Selector::Recursor => {
                        let rec = d.rec.as_ref().ok_or(Reason::Selector)?;
                        (&rec.ty, d.n + usize::from(rec.large))
                    }
                };
                if n != us.len() { return Err(Reason::LevelCount); }
                levels(&ty.clone(), us, self.fuel)
            }
            Pi(..) => {
                let mut ctx = ctx.to_vec();
                let mut domains = Vec::new();
                let mut tail = term;
                let mut prefix_nodes = 0;
                while let Pi(dom,body) = tail.kind() {
                    self.fuel.step()?;
                    let u = self.sort_of(&ctx,dom,depth+1)?;
                    // Each binder adds its domain level and one imax node.
                    // Bound the prefix while collecting even for a shared domain.
                    prefix_nodes += 1 + universe::validate(&u,self.fuel)?;
                    if prefix_nodes >= universe::LEVEL_NODES { return Err(Reason::Limit); }
                    domains.push(u);
                    ctx.push(Binding { ty:dom.clone(),value:None });
                    tail = body;
                }
                let mut sort = self.sort_of(&ctx,tail,depth+1)?;
                if prefix_nodes + universe::validate(&sort,self.fuel)? > universe::LEVEL_NODES {
                    return Err(Reason::Limit);
                }
                for u in domains.into_iter().rev() { sort = Level::IMax(Box::new(u),Box::new(sort)); }
                E::new(Sort(sort),self.fuel)
            }
            Lam(..) => {
                let mut ctx = ctx.to_vec();
                let mut domains = Vec::new();
                let mut tail = term;
                while let Lam(dom,body) = tail.kind() {
                    self.fuel.step()?;
                    self.sort_of(&ctx,dom,depth+1)?;
                    domains.push(dom.clone());
                    ctx.push(Binding { ty:dom.clone(), value:None });
                    tail = body;
                }
                let body = self.infer(&ctx,tail,depth+1)?;
                crate::expr::bind(domains,body,false)
            }
            App(..) => {
                let (head,args) = spine(term);
                let mut ty = self.infer(ctx,&head,depth+1)?;
                for arg in args {
                    let arrow = self.whnf(ctx,&ty,depth)?;
                    let Pi(domain,body) = arrow.kind() else { return Err(Reason::Type) };
                    self.check(ctx,&arg,domain,depth+1)?;
                    ty = replace(body,std::slice::from_ref(&arg),0,self.fuel)?;
                }
                Ok(ty)
            }
            Let(a,v,t) => {
                self.sort_of(ctx,a,depth+1)?;
                self.check(ctx,v,a,depth+1)?;
                let ty = self.infer(&extend(ctx,a,Some(v.clone())),t,depth+1)?;
                replace(&ty, std::slice::from_ref(v), 0, self.fuel)
            }
        }
    }

    pub fn item(&mut self, face: Digest, item: &Item) -> Result<Decl> {
        let result = self.check_declaration(face, item);
        // On an error the partially built private environment also goes away.
        self.private = None;
        self.recursor_under_check = None;
        result
    }

    fn check_declaration(&mut self, face: Digest, item: &Item) -> Result<Decl> {
        self.fuel.step()?;
        let nodes = import(&item.nodes,self.fuel)?;
        let n = item.universes;
        match &item.kind {
            Kind::Definition { access, signature, body } => {
                let ty = &nodes[*signature as usize];
                let field = &nodes[*body as usize];
                let sort = self.sort_of(&[], ty, 0)?;
                self.check(&[], field, ty, 0)?;
                let mut d = Decl::new(n, ty.clone());
                if access.visibility == Visibility::Shown { d.body = Some(field.clone()); }
                else if access.discriminator.is_some() == universe::always_zero(&sort,self.fuel)? {
                    return Err(Reason::TypedDiscriminator);
                }
                Ok(d)
            }
            Kind::Posit { signature, .. } => {
                let ty = &nodes[*signature as usize];
                self.sort_of(&[], ty, 0)?;
                Ok(Decl::new(n, ty.clone()))
            }
            Kind::Family { access, params, indices, sort, constructors } => {
                let desc = Arc::new(Description::read(face, &nodes, params, indices, sort, constructors)?);
                let signature = desc.signature(self.fuel)?;
                // Only E is visible while checking the parameter and index telescopes.
                self.sort_of(&[], &signature, 0)?;
                self.private = Some((face, Decl::new(n, signature)));
                let us: Vec<_> = (0..u32::from(n)).map(Level::Param).collect();
                let params: Vec<_> = desc.params.iter().map(|ty| Binding { ty: ty.clone(), value: None }).collect();
                let mut field_sorts = Vec::new();
                let mut ctors = Vec::new();
                for c in &desc.branches {
                    let mut ctx = params.clone();
                    for (t, field) in c.fields.iter().enumerate() {
                        let ty = desc.field_type(&us, t, field,self.fuel)?;
                        let u = self.sort_of(&ctx, &ty, 0)?;
                        field_sorts.push(u);
                        ctx.push(Binding { ty, value: None });
                    }
                    // Checking this application instantiates each dependent
                    // index domain with parameters and all preceding indices.
                    let result = desc.applied(&us, ctx.len(), &c.result,self.fuel)?;
                    self.sort_of(&ctx,&result,0)?;
                    ctors.push(desc.constructor(&us,c,self.fuel)?);
                }
                if !universe::always_zero(sort,self.fuel)? {
                    for u in &field_sorts {
                        if !universe::leq(u, sort, self.fuel)? { return Err(Reason::Universe); }
                    }
                }
                let mut prop_fields = true;
                for u in &field_sorts { if !universe::always_zero(u,self.fuel)? { prop_fields = false; break; } }
                self.private.as_mut().unwrap().1.ctors = ctors;
                let large = universe::always_positive(sort,self.fuel)? || desc.branches.is_empty() ||
                    (desc.branches.len() == 1 && prop_fields);
                let ty = desc.recursor(usize::from(n), large, self.fuel)?;
                self.recursor_under_check = Some(ty.clone());
                self.sort_of(&[], &ty, 0)?;
                let (_, mut d) = self.private.take().unwrap();
                if access.visibility == Visibility::Shown { d.rec = Some(Recursor { ty, large, desc }); }
                else { d.ctors.clear(); }
                Ok(d)
            }
        }
    }
}

#[cfg(test)]
#[path = "derivation_tests.rs"]
mod derivation_tests;
