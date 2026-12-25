//! The implicit slot in 凡法 is the same slot as in 凡甲为法.
//! Build expressions, never re-parse a string spliced from the user's names.
use super::{number::number, Definition, Expr, Read, Scope};
use alloc::{format, string::String, vec, vec::Vec};

fn repetitions(s: &str) -> Read<Expr> {
    let mut n = 0;
    for (i, part) in s.split('，').enumerate() {
        let prefix = if i == 0 { "施之" } else { "又施之" };
        let count = part
            .trim()
            .strip_prefix(prefix)
            .and_then(|x| x.strip_suffix('次'))
            .ok_or("请写「施之三次」，或「施之一次，又施之二次」。")?;
        let k = number(count)?;
        n += k;
        if k == 0 || n > 16 {
            return Err("每次须用此法，合计一至十六次。若要不动，请写「恒」。".into());
        }
    }
    Ok((1..n).fold(Expr::Slot(0), |x, _| Expr::Then(x.into(), Expr::Slot(0).into())))
}

impl Scope {
    fn maker_index(&self, name: &str) -> Read<usize> {
        if self.reuse.occupied(name) {
            return Err(format!("「{name}」是数法。请将它交给造法，或直接施于数。"));
        }
        self.defs.iter().position(|d| d.name == name).ok_or_else(|| {
            format!("尚未定义造法「{name}」。请先写「凡法，施之二次，谓之复。」一类的定义。")
        })
    }

    fn unary_index(&self, name: &str) -> Read<usize> {
        let i = self.maker_index(name)?;
        let n = self.defs[i].arity;
        if n != 1 {
            return Err(format!("「{name}」要填 {n} 法，此处须取只受一法的造法。"));
        }
        Ok(i)
    }

    pub(super) fn unary(&self, name: &str) -> Read<&Definition> {
        Ok(&self.defs[self.unary_index(name)?])
    }

    pub(super) fn lift(
        &self,
        outer: &str,
        inner: &str,
        params: Vec<Option<Expr>>,
        arg: Expr,
    ) -> Read<Expr> {
        let a = self.unary_index(outer)?;
        let b = self.maker_index(inner)?;
        let n = self.defs[b].arity;
        if params.len() != n {
            return Err(format!(
                "「{inner}」要填 {n} 法。若只留一法，请标明空位，如「继(□, g)」。"
            ));
        }
        Ok(Expr::Lift(a, b, params, arg.into()))
    }

    pub(super) fn make(&mut self, s: &str) -> Read<(String, String)> {
        if s.starts_with('凡') && !s.starts_with("凡法，") {
            return self.definition(s);
        }
        let (body, name) = s.rsplit_once("，谓之").ok_or("请在做法后写「，谓之某」。")?;
        let name = name.trim();
        let (term, reading) = if let Some(steps) = body.strip_prefix("凡法，") {
            (repetitions(steps)?, String::new())
        } else if let Some((a, b)) = body.strip_prefix('以').and_then(|t| t.split_once("施于造法")) {
            let (a, b) = (a.trim(), b.trim());
            if b.contains("施于造法") {
                return Err(
                    "「施于造法」可从两处断开。请改写「凡 f 为法，复[法](参, f)，谓之合。」一类的明式。"
                        .into(),
                );
            }
            let term = self.lift(a, b, vec![None], Expr::Slot(0))?;
            (
                term,
                format!("把「{b}」本身交给「{a}」。{name}(甲) = {a}[法]({b}, 甲)。\n"),
            )
        } else if let Some((a, b)) = body.split_once("之又") {
            let (a, b) = (a.trim(), b.trim());
            let first = Expr::Call(
                super::expr::Callee::Definition(self.unary_index(a)?),
                vec![Expr::Slot(0)],
            );
            let term = Expr::Call(super::expr::Callee::Definition(self.unary_index(b)?), vec![first]);
            (
                term,
                format!("把「{a}」所得交给「{b}」。{name}(甲) = {b}({a}(甲))。\n"),
            )
        } else {
            return Err(
                "请写「参之又复」或「以复施于造法参」，指明复施于所得之法，还是造法本身。".into(),
            );
        };
        let (native, detail) = self.register(name, &["甲"], term)?;
        Ok((native, reading + &detail))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{check, seal::seal};

    #[test]
    fn the_kernel_refuses_six_steps_under_a_nine_step_certificate() {
        let s = "凡法，施之二次，谓之复。凡法，施之三次，谓之参。以复施于造法参，谓之乙途。";
        let page = check(s).unwrap();
        let wrong = page
            .chinese
            .replace("(术复 (箭 境 境) (术参 境) 法0 原)", "(术复 境 (术参 境 法0) 原)");
        let err = seal(&wrong).unwrap_err();
        assert!(err.contains("展乙途"), "{err}");
    }

    #[test]
    fn changing_the_map_delivered_to_the_next_maker_breaks_the_proof() {
        let page =
            check("凡法，施之二次，谓之复。今有增法，复之，得何法？所得之法，可复用以造法乎？").unwrap();
        let err = seal(&page.chinese.replacen("(造 得法2)", "(造 数继)", 1)).unwrap_err();
        assert!(err.contains("核承法3"), "{err}");
    }
}
