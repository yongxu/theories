//! Symbolic one-step differential for a constructor.
use super::{
    compare::{read, same},
    At, Faces,
};
use daoli_wen_dong::{ask, Pool, Shape, Tm, WenStore};
use daoli_wen_kernel as k;
use daoli_wen_li::Level;
use daoli_wen_ti::Fuel;

pub(super) struct Case<'a> {
    pub at: At,
    pub ctor: usize,
    pub params: usize,
    pub constructors: usize,
    pub family_universes: usize,
    pub rec_levels: &'a [Level],
    pub rec_type: Tm,
    pub ctor_type: Tm,
}

fn telescope(pool: &Pool, mut term: Tm) -> (Vec<Tm>, Tm) {
    let mut domains = Vec::new();
    while let Shape::Pi { dom, cod } = pool.shape(term) {
        domains.push(dom);
        term = cod;
    }
    (domains, term)
}

/// Variables in declaration order at the indicated depth, all distinct.
fn vars(pool: &mut Pool, depth: usize, start: usize, n: usize) -> Vec<Tm> {
    (start..start + n)
        .map(|i| pool.var((depth - 1 - i) as u16))
        .collect()
}

impl Case<'_> {
    pub fn compare(
        &self,
        store: &WenStore,
        env: &k::Environment,
        pool: &mut Pool,
        faces: &Faces,
    ) -> Result<(), String> {
        let mut fuel = Fuel::new(u64::MAX);
        let (p, n) = (self.params, self.constructors);
        let extra = self
            .rec_levels
            .len()
            .checked_sub(self.family_universes)
            .ok_or("missing universe arguments")?;
        let family_levels = &self.rec_levels[extra..];
        let motive_sort = if extra == 1 { Level::Param(0) } else { Level::Zero };
        // T : Sort motive_level, x y : T. Abstract over a fresh dependent M,
        // then use λ indices major. T → T → M indices major. This both
        // distinguishes the tails and preserves the entire motive application.
        let mut ctx = vec![pool.sort(motive_sort), pool.var(0), pool.var(1)];
        let (params, after_params) = pool
            .strip_pis(self.rec_type, p)
            .ok_or("missing recursor parameters")?;
        ctx.extend(params);
        let Shape::Pi { dom: motive_ty, .. } = pool.shape(after_params) else {
            return Err("missing motive".into());
        };
        let motive_at = ctx.len();
        ctx.push(motive_ty);
        let lifted = pool.lift(after_params, 1, &mut fuel).map_err(|e| e.to_string())?;
        let Shape::Pi {
            dom,
            cod: after_motive,
        } = pool.shape(lifted)
        else {
            unreachable!()
        };
        let (motive_doms, _) = telescope(pool, dom);
        let depth = ctx.len() + motive_doms.len();
        let t = pool.var((depth - 1) as u16);
        let tx = pool.var(depth as u16);
        let marker = pool.var((depth + 1 - motive_at) as u16);
        let args = vars(pool, depth + 2, ctx.len(), motive_doms.len());
        let cod = pool.apps(marker, &args);
        let result = pool.pis(&[t, tx], cod);
        let motive = pool.lams(&motive_doms, result);
        let after = pool
            .inst(after_motive, motive, &mut fuel)
            .map_err(|e| e.to_string())?;
        let (minors, _) = pool.strip_pis(after, n).ok_or("missing minor premises")?;
        ctx.extend(minors);
        let ct = pool
            .inst_levels(self.ctor_type, family_levels, &mut fuel)
            .map_err(|e| e.to_string())?;
        let (_, fields_ty) = pool.strip_pis(ct, p).ok_or("constructor parameters")?;
        let fields_ty = pool
            .lift(fields_ty, (n + 1) as u16, &mut fuel)
            .map_err(|e| e.to_string())?;
        let (fields, ret) = telescope(pool, fields_ty);
        let f = fields.len();
        ctx.extend_from_slice(&fields);
        let depth = ctx.len();
        let params = vars(pool, depth, 3, p);
        let minors = vars(pool, depth, 4 + p, n);
        let field_vars = vars(pool, depth, 4 + p + n, f);
        let tails = vars(pool, depth, 1, 2);
        let motive = pool
            .lift(motive, (n + f) as u16, &mut fuel)
            .map_err(|e| e.to_string())?;
        let rec = pool.rec(self.at, self.rec_levels);
        let rec = pool.apps(rec, &params);
        let rec = pool.app(rec, motive);
        let prefix = pool.apps(rec, &minors);
        let ctor = pool.ctor(self.at, self.ctor as u16, family_levels);
        let ctor = pool.apps(ctor, &params);
        let major = pool.apps(ctor, &field_vars);
        let (head, indices) = pool.spine(ret);
        if !matches!(pool.shape(head), Shape::Const { at, .. } if at == self.at) {
            return Err("constructor result head".into());
        }
        let redex = pool.apps(prefix, indices.get(p..).ok_or("constructor result parameters")?);
        let redex = pool.app(redex, major);
        let redex = pool.apps(redex, &tails);

        // Independently read recursive fields from the old inferred constructor
        // type, keeping their own index expressions and dependent inner domains.
        let mut reduct = pool.apps(minors[self.ctor], &field_vars);
        for (j, field) in fields.into_iter().enumerate() {
            let ty = pool
                .lift(field, (f - j) as u16, &mut fuel)
                .map_err(|e| e.to_string())?;
            let (inner, tail) = telescope(pool, ty);
            let (head, args) = pool.spine(tail);
            if !matches!(pool.shape(head), Shape::Const { at, .. } if at == self.at) {
                continue;
            }
            let k = inner.len();
            let rec = pool
                .lift(prefix, k as u16, &mut fuel)
                .map_err(|e| e.to_string())?;
            let rec = pool.apps(rec, args.get(p..).ok_or("recursive field parameters")?);
            let field = pool
                .lift(field_vars[j], k as u16, &mut fuel)
                .map_err(|e| e.to_string())?;
            let bound = vars(pool, depth + k, depth, k);
            let value = pool.apps(field, &bound);
            let ih = pool.app(rec, value);
            let ih = pool.lams(&inner, ih);
            reduct = pool.app(reduct, ih);
        }
        let reduct = pool.apps(reduct, &tails);
        // wen-li exposes conversion, but no public one-step readback. Its head
        // must take the constructor step to match the fresh neutral minor.
        let view = store.view();
        let ty = ask::type_in(view, pool, &ctx, redex, &mut fuel).map_err(|e| format!("old redex: {e}"))?;
        let reduct_ty =
            ask::type_in(view, pool, &ctx, reduct, &mut fuel).map_err(|e| format!("old reduct: {e}"))?;
        if !ask::convertible_in(view, pool, &ctx, ty, reduct_ty, &mut fuel).map_err(|e| e.to_string())? {
            return Err("redex and expected reduct have different types".into());
        }
        if !ask::convertible_in(view, pool, &ctx, redex, reduct, &mut fuel).map_err(|e| e.to_string())? {
            return Err("wen-li did not reduce to the selected minor, fields, IHs and tails".into());
        }
        let (terms, root) = read(pool, redex, faces)?;
        let (got, id) = env
            .iota_once(&terms, root, depth as u32, &mut k::Fuel::new(u64::MAX))
            .map_err(|e| e.to_string())?
            .ok_or("kernel did not take an iota step")?;
        same(pool, reduct, faces, &got, id)
    }
}
