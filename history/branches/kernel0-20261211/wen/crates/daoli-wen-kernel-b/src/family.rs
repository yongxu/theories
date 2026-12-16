use crate::{expr::{apps, bind, levels, lift, replace, var, E, Form, HEIGHT},
    sha256::Digest, syntax::{Constructor, Field, Level, Selector}, universe::Fuel, wire::{Reason, Result}};

#[derive(Clone, Debug)]
pub(crate) enum Argument {
    Ordinary(E),
    Recursive { binders: Vec<E>, indices: Vec<E> },
}
#[derive(Clone, Debug)]
pub(crate) struct Branch { pub fields: Vec<Argument>, pub result: Vec<E> }
#[derive(Clone, Debug)]
pub(crate) struct Description {
    pub face: Digest,
    pub params: Vec<E>,
    pub indices: Vec<E>,
    pub sort: Level,
    pub branches: Vec<Branch>,
}

fn vars(depth: usize, positions: impl IntoIterator<Item=usize>) -> Vec<E> {
    positions.into_iter().map(|p| var(depth - p - 1)).collect()
}
fn selected(face: Digest, sel: Selector, us: &[Level], fuel: &mut Fuel) -> Result<E> {
    E::new(Form::Ref(face, sel, us.to_vec()),fuel)
}

impl Description {
    pub fn read(face: Digest, nodes: &[E], params: &[u32], indices: &[u32], sort: &Level,
                ctors: &[Constructor]) -> Result<Self> {
        let slots = |xs: &[u32]| xs.iter().map(|i| nodes[*i as usize].clone()).collect();
        if params.len() + indices.len() + ctors.len() + 2 > HEIGHT { return Err(Reason::Limit); }
        let mut branches = Vec::new();
        for c in ctors {
            if c.fields.len() > HEIGHT { return Err(Reason::Limit); }
            let mut fields = Vec::new();
            for f in &c.fields {
                fields.push(match f {
                    Field::Ordinary(i) => Argument::Ordinary(nodes[*i as usize].clone()),
                    Field::Recursive { binders, indices } => {
                        if binders.len() > HEIGHT { return Err(Reason::Limit); }
                        Argument::Recursive { binders: slots(binders), indices: slots(indices) }
                    }
                });
            }
            branches.push(Branch { fields, result: slots(&c.indices) });
        }
        Ok(Self { face, params: slots(params), indices: slots(indices), sort: sort.clone(), branches })
    }

    pub fn signature(&self, fuel: &mut Fuel) -> Result<E> {
        bind([self.params.as_slice(), &self.indices].concat(), E::new(Form::Sort(self.sort.clone()),fuel)?, false)
    }

    // Under parameters, earlier fields and any inner binders, family parameters
    // still occupy the first p positions. The result indices are in that scope.
    pub fn applied(&self, us: &[Level], depth: usize, indices: &[E], fuel: &mut Fuel) -> Result<E> {
        apps(selected(self.face, Selector::Item, us, fuel)?,
             vars(depth, 0..self.params.len()).into_iter().chain(indices.iter().cloned()))
    }
    pub fn field_type(&self, us: &[Level], t: usize, field: &Argument, fuel: &mut Fuel) -> Result<E> {
        match field {
            Argument::Ordinary(ty) => Ok(ty.clone()),
            Argument::Recursive { binders, indices } => {
                let result = self.applied(us, self.params.len() + t + binders.len(), indices, fuel)?;
                bind(binders.clone(), result, false)
            }
        }
    }
    pub fn constructor(&self, us: &[Level], c: &Branch, fuel: &mut Fuel) -> Result<E> {
        let mut domains = self.params.clone();
        for (t, f) in c.fields.iter().enumerate() { domains.push(self.field_type(us, t, f, fuel)?); }
        let result = self.applied(us, domains.len(), &c.result, fuel)?;
        bind(domains, result, false)
    }

    fn minor(&self, k: usize, us: &[Level], fuel: &mut Fuel) -> Result<E> {
        let p = self.params.len();
        let c = &self.branches[k];
        let first_field = p + 1 + k; // Parameters, motive, earlier minors.
        let source = |depth, n| vars(depth, (0..p).chain(first_field..first_field+n));
        let mut domains = Vec::new();
        for (t, f) in c.fields.iter().enumerate() {
            let values = source(first_field + t, t);
            let ty = self.field_type(us, t, f, fuel)?;
            domains.push(replace(&ty, &values, 0, fuel)?);
        }
        for (t, f) in c.fields.iter().enumerate() {
            let Argument::Recursive { binders, indices } = f else { continue };
            let depth = first_field + domains.len();
            let values = source(depth, t);
            let mut inner = Vec::new();
            for (l, b) in binders.iter().enumerate() { inner.push(replace(b, &values, l, fuel)?); }
            let inside = depth + inner.len();
            let mut args = Vec::new();
            for j in indices { args.push(replace(j, &values, inner.len(), fuel)?); }
            let field = var(inside - 1 - (first_field + t));
            args.push(apps(field, vars(inside, depth..inside))?);
            let hypothesis = apps(var(inside - 1 - p), args)?;
            domains.push(bind(inner, hypothesis, false)?);
        }
        let depth = first_field + domains.len();
        let values = source(depth, c.fields.len());
        let mut args = Vec::new();
        for e in &c.result { args.push(replace(e, &values, 0, fuel)?); }
        args.push(apps(selected(self.face, Selector::Constructor(k as u32), us, fuel)?, values)?);
        bind(domains, apps(var(depth - 1 - p), args)?, false)
    }

    pub fn recursor(&self, n: usize, large: bool, fuel: &mut Fuel) -> Result<E> {
        // First assemble in the family's original universe coordinates. Shift
        // the family's universes simultaneously before inserting the motive sort.
        let us: Vec<_> = (0..n as u32).map(Level::Param).collect();
        let mapped: Vec<_> = (0..n as u32).map(|i| Level::Param(i + u32::from(large))).collect();
        let mut rename = |ty: &E| if large { levels(ty, &mapped, fuel) } else { Ok(ty.clone()) };
        let p = self.params.len();
        let m = self.indices.len();
        let mut domains = self.params.iter().map(&mut rename).collect::<Result<Vec<_>>>()?;
        let mut motive = self.indices.iter().map(&mut rename).collect::<Result<Vec<_>>>()?;
        let motive_domain = self.applied(&us, p + m, &vars(p+m,p..p+m),fuel)?;
        motive.push(if large { levels(&motive_domain,&mapped,fuel)? } else { motive_domain });
        let target = if large { Level::Param(0) } else { Level::Zero };
        domains.push(bind(motive, E::new(Form::Sort(target),fuel)?, false)?);
        for k in 0..self.branches.len() {
            let minor = self.minor(k, &us, fuel)?;
            domains.push(if large { levels(&minor, &mapped, fuel)? } else { minor });
        }
        let first_index = domains.len();
        for (j, ty) in self.indices.iter().enumerate() {
            let values = vars(domains.len(), (0..p).chain(first_index..first_index+j));
            let ty = replace(ty, &values, 0, fuel)?;
            domains.push(if large { levels(&ty, &mapped, fuel)? } else { ty });
        }
        let depth = domains.len();
        let major = self.applied(&mapped, depth, &vars(depth, first_index..depth),fuel)?;
        domains.push(major);
        let result = apps(var(depth - p), vars(depth + 1, first_index..=depth))?;
        bind(domains, result, false)
    }

    /// Contract one iota redex. The caller has checked the constructor head,
    /// its saturation and the family. The constructor's parameter prefix is
    /// deliberately discarded. Extra recursor arguments follow the contractum.
    pub fn iota(&self, rec: &E, args: &[E], ctor: usize, fields: &[E],
                family_levels: &[Level], fuel: &mut Fuel) -> Result<E> {
        let p = self.params.len();
        let prefix_len = p + 1 + self.branches.len();
        let prefix = apps(rec.clone(), args[..prefix_len].iter().cloned())?;
        let mut branch_args = fields.to_vec();
        for (t, f) in self.branches[ctor].fields.iter().enumerate() {
            let Argument::Recursive { binders, indices } = f else { continue };
            let actuals = [&args[..p], &fields[..t]].concat();
            let mut enter = |term: &E, local| {
                replace(&levels(term, family_levels, fuel)?, &actuals, local, fuel)
            };
            let mut inner = Vec::new();
            for (l,b) in binders.iter().enumerate() { inner.push(enter(b,l)?); }
            let k = inner.len();
            let mut recurse = Vec::new();
            for j in indices { recurse.push(enter(j,k)?); }
            recurse.push(apps(lift(&fields[t], k, fuel)?, vars(k, 0..k))?);
            let call = apps(lift(&prefix, k, fuel)?, recurse)?;
            branch_args.push(bind(inner, call, true)?);
        }
        let after_major = prefix_len + self.indices.len() + 1;
        branch_args.extend_from_slice(&args[after_major..]);
        apps(args[p + 1 + ctor].clone(), branch_args)
    }
}
