//! Give a grouping instruction a meaning even when the particular maps
//! cannot tell two groupings apart. First fold at arbitrary operations,
//! then instantiate those operations at the author's own two signs.
use super::{infix, parameters, proof, rows, Expr, Form, Read, Scope};
use alloc::{format, string::String, vec::Vec};

impl Form {
    pub(super) fn combine(&self, left: Expr, right: Expr, budget: &mut usize) -> Read<Expr> {
        let mut args = [left, right];
        if self.reversed {
            args.swap(0, 1);
        }
        self.body.fill(&args, budget)
    }

    fn binary(&self, scope: &Scope, i: usize) -> Read<(Sign, String)> {
        let body = self.combine(Expr::Slot(0), Expr::Slot(1), &mut 192)?;
        let sign = Sign {
            name: self.sign.clone(),
            steps: body.steps(scope)?,
        };
        let body = body.native(scope, "境", "项", "点");
        Ok((sign,format!(
            "(出 用 透 字联{i} (理) ([境 : (型 零)] [项0 : (箭 境 境)] [项1 : (箭 境 境)] [点 : 境]) : 境 := {body})\n"
        )))
    }
}

pub(super) struct Sign {
    name: String,
    pub(super) steps: Vec<usize>,
}

pub(super) struct Lesson {
    first: String,
    second: String,
    left: bool,
    pub(super) steps: Vec<usize>,
}

impl Lesson {
    pub(super) fn matches(&self, a: &str, b: &str, root: usize) -> bool {
        self.first == a && self.second == b && self.left == (root == 1)
    }
}

impl Scope {
    // Keep each binary sign in declaration order, even when two have the
    // same denotation. Native calls then preserve the actual grouping tree.
    pub(super) fn publish_signs(&mut self) -> Read<String> {
        let mut out = String::new();
        for f in self.forms.iter().filter(|f| !f.unary).skip(self.signs.len()) {
            let (sign, decl) = f.binary(self, self.signs.len() + 1)?;
            self.signs.push(sign);
            out.push_str(&decl);
        }
        Ok(out)
    }

    pub(super) fn sign_index(&self, name: &str) -> Option<usize> {
        self.signs.iter().position(|f| f.name == name)
    }

    pub(super) fn teach(&mut self, s: &str) -> Read<(String, String, String)> {
        let mut native = self.publish_signs()?;
        let (a, b, left) = infix::lesson(s, &self.forms)?;
        let mut why = self.priority.declare(a, b, left)?;
        let mut rules = Vec::new();
        for (x, y, l) in [(a, b, left), (b, a, !left)] {
            let i = self.lessons.len() + rules.len() + 1;
            let (rule, body, summary) = self.compile_lesson(x, y, l, i)?;
            why.push('\n');
            why.push_str(&summary);
            native.push_str(&body);
            rules.push(rule);
            if a == b {
                break;
            }
        }
        self.lessons.extend(rules);
        Ok((native, "定读".into(), why))
    }

    fn compile_lesson(&self, a: &str, b: &str, left: bool, i: usize) -> Read<(Lesson, String, String)> {
        if self.priority.root(&[a, b])? != usize::from(left) {
            return Err("断句次序与刚才所定不合，未收此读法。".into());
        }
        let slots = ["甲", "乙", "丙"];
        let marked = if left {
            format!("(甲 {a} 乙) {b} 丙")
        } else {
            format!("甲 {a} (乙 {b} 丙)")
        };
        let explicit = self.read(&marked, &slots)?;
        let steps = explicit.steps(self)?;
        let path = explicit.word(self)?;
        let summary = format!("{marked}　依次行　{}", rows(&path, &slots));
        let binary = |sign: &str| {
            self.sign_index(sign)
                .map(|j| format!("(字联{} 境)", j + 1))
                .ok_or("请先定义这两个中缀记号。")
        };
        let (p, q) = (binary(a)?, binary(b)?);
        let args =
            "[物 : (型 零)] [前联 : (箭 物 物 物)] [后联 : (箭 物 物 物)] [甲 : 物] [乙 : 物] [丙 : 物]";
        let shape = if left {
            "(后联 (前联 甲 乙) 丙)"
        } else {
            "(前联 甲 (后联 乙 丙))"
        };
        let params = parameters(&slots);
        let flat = proof::apply(&path, "原");
        let native=format!(
            "(出 用 透 断{i} (理) ({args}) : 物 := {shape})\n\
             (出 律 藏 核断{i} (理) ({args}) : ((@ 同 1) 物 (断{i} 物 前联 后联 甲 乙 丙) {shape}) := ((@ 同反 1) 物 {shape}))\n\
             (出 用 透 读法{i} (理) ({params} [原 : 境]) : 境 := (断{i} (箭 境 境) {p} {q} 法0 法1 法2 原))\n\
             (出 律 藏 展读{i} (理) ({params} [原 : 境]) : ((@ 同 1) 境 (读法{i} 境 法0 法1 法2 原) {flat}) := ((@ 同反 1) 境 {flat}))\n"
        );
        Ok((
            Lesson {
                first: a.into(),
                second: b.into(),
                left,
                steps,
            },
            native,
            summary,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{check, seal::seal};
    #[test]
    fn changing_only_the_tree_or_only_the_operation_breaks_admission() {
        for (src, old, new) in [
            (
                include_str!("../../../../../web/art_same.txt"),
                ":= (前联 甲 (后联 乙 丙))",
                ":= (后联 (前联 甲 乙) 丙)",
            ),
            (
                include_str!("../../../../../web/art_read.txt"),
                "(断2 (箭 境 境) (字联2 境)",
                "(断2 (箭 境 境) (字联1 境)",
            ),
        ] {
            let before = check(src).unwrap().chinese;
            let after = before.replacen(old, new, 1);
            assert_ne!(before, after);
            assert!(seal(&after).unwrap_err().contains("中文原稿"));
        }
    }
}
