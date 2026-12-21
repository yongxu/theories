//! Scope is local to the page. A notation is a capture-free abbreviation
//! for a term in the vocabulary *before* it. No rewriting of source strings.
use alloc::{format, string::String, vec, vec::Vec};

type Read<T> = Result<T, String>;

#[derive(Clone)]
pub(super) enum Expr {
    Slot(usize),
    Identity,
    Then(Boxed, Boxed),
    Call(usize, Vec<Expr>),
}
type Boxed = alloc::boxed::Box<Expr>;

pub(super) struct Definition {
    pub name: String,
    pub arity: usize,
    pub word: Vec<usize>,
}

pub(super) struct Form {
    pub sign: String,
    pub reversed: bool,
    pub body: Expr,
    pub unary: bool,
    pub prefix: bool,
}

#[derive(Default)]
pub(super) struct Scope {
    pub defs: Vec<Definition>,
    pub forms: Vec<Form>,
}

impl Expr {
    // Copying a hole twice must not turn a small input into an unbounded tree.
    fn fill(&self, args: &[Expr], budget: &mut usize) -> Read<Expr> {
        if let Self::Slot(i) = self {
            if !args.is_empty() {
                return args[*i].fill(&[], budget);
            }
        }
        spend(budget)?;
        Ok(match self {
            Self::Slot(i) => Self::Slot(*i),
            Self::Identity => Self::Identity,
            Self::Then(a, b) => Self::Then(a.fill(args, budget)?.into(), b.fill(args, budget)?.into()),
            Self::Call(i, xs) => {
                Self::Call(*i, xs.iter().map(|x| x.fill(args, budget)).collect::<Read<_>>()?)
            }
        })
    }

    pub fn word(&self, scope: &Scope) -> Read<Vec<usize>> {
        // Even 恒 costs a substitution. Otherwise nested repetition of
        // the identity could hide exponential work behind an empty word.
        let mut word = self.steps(scope)?;
        word.retain(|&k| k != usize::MAX);
        Ok(word)
    }

    fn steps(&self, scope: &Scope) -> Read<Vec<usize>> {
        let mut out = Vec::new();
        match self {
            Self::Slot(i) => out.push(*i),
            Self::Identity => out.push(usize::MAX),
            Self::Then(a, b) => {
                out = a.steps(scope)?;
                out.extend(b.steps(scope)?);
            }
            Self::Call(i, args) => {
                let parts = args.iter().map(|x| x.steps(scope)).collect::<Read<Vec<_>>>()?;
                for &k in &scope.defs[*i].word {
                    out.extend_from_slice(&parts[k]);
                }
            }
        }
        if out.len() > 16 {
            return Err("展开后超过十六步，请先缩短一侧。".into());
        }
        Ok(out)
    }

    // Keep the calls to earlier definitions. Do not use the flattened word
    // as BOTH the program and the evidence of what the program computes.
    pub fn native(&self, scope: &Scope, ty: &str, prefix: &str, base: &str) -> String {
        match self {
            Self::Slot(i) => format!("({prefix}{i} {base})"),
            Self::Identity => base.into(),
            Self::Then(a, b) => b.native(scope, ty, prefix, &a.native(scope, ty, prefix, base)),
            Self::Call(i, args) => {
                let mut term = format!("(术{} {ty}", scope.defs[*i].name);
                for arg in args {
                    if let Self::Slot(k) = arg {
                        term.push_str(&format!(" {prefix}{k}"));
                    } else {
                        let body = arg.native(scope, ty, prefix, "入");
                        term.push_str(&format!(" (函 ([入 : {ty}]) {body})"));
                    }
                }
                format!("{term} {base})")
            }
        }
    }
}

fn spend(budget: &mut usize) -> Read<()> {
    *budget = budget.checked_sub(1).ok_or("写法展开太长，请拆开定义。")?;
    Ok(())
}

pub(super) fn name(s: &str) -> bool {
    let mut cs = s.chars();
    let Some(first) = cs.next() else { return false };
    let han = |c| matches!(c, '一'..='鿿');
    s.chars().count() <= 16
        && s != "恒"
        && !s.contains("而后")
        && !s.contains(['与', '之'])
        && !s.starts_with("依次行")
        && !s.starts_with(['若', '先', '后'])
        && !s.ends_with('皆')
        && !s.ends_with('乎')
        && ((han(first) && cs.clone().all(han))
            || (first.is_ascii_alphabetic() && cs.clone().all(|c| c.is_ascii_alphanumeric() || c == '_'))
            || (matches!(first,'α'..='ω'|'Α'..='Ω') && cs.next().is_none()))
}

pub(super) fn split<'a>(s: &'a str, delimiter: &str) -> Read<Vec<&'a str>> {
    let mut depth = 0usize;
    let mut start = 0;
    let mut pieces = Vec::new();
    for (i, c) in s.char_indices() {
        if matches!(c, '(' | '（') {
            depth += 1;
        }
        if matches!(c, ')' | '）') {
            depth = depth.checked_sub(1).ok_or("多了一个右括号。")?;
        }
        if depth == 0 && s[i..].starts_with(delimiter) {
            if i < start {
                return Err(format!("「{delimiter}」有两个重叠的切法。请在记号两边加空格。"));
            }
            if delimiter.is_ascii() && delimiter.as_bytes()[0].is_ascii_alphabetic() {
                let word = |ch: char| ch.is_ascii_alphanumeric() || ch == '_';
                if s[..i].ends_with(word) || s[i + delimiter.len()..].starts_with(word) {
                    continue;
                }
            }
            pieces.push(s[start..i].trim());
            start = i + delimiter.len();
        }
    }
    if depth != 0 {
        return Err("少了右括号。".into());
    }
    pieces.push(s[start..].trim());
    Ok(pieces)
}

impl Scope {
    pub fn read(&self, text: &str, slots: &[&str]) -> Read<Expr> {
        let s = text.replace('（', "(").replace('）', ")").replace('，', ",");
        self.term(s.trim(), slots, 0, &mut 192)
    }

    fn term(&self, s: &str, slots: &[&str], depth: usize, budget: &mut usize) -> Read<Expr> {
        spend(budget)?;
        if depth > 36 {
            return Err("嵌套太深，请把其中一段另取一名。".into());
        }
        if s.is_empty() {
            return Err("少了一法。若要原样返回，请写「恒」。".into());
        }
        let next = |t: &str, b: &mut usize| self.term(t.trim(), slots, depth + 1, b);
        if let Some(tail) = s.strip_prefix("依次行") {
            let parts = split(tail, "、")?;
            if !(2..=16).contains(&parts.len()) {
                return Err("「依次行」后请用「、」隔开二至十六法。".into());
            }
            let mut seq = next(parts[0], budget)?;
            for t in &parts[1..] {
                seq = Expr::Then(seq.into(), next(t, budget)?.into());
            }
            return Ok(seq);
        }
        // Only top-level separators count. Binary operators never get an
        // implicit association or priority relative to one another.
        let seq = split(s, "而后")?;
        if seq.len() > 1 {
            if seq.len() != 2 {
                return Err("连续两处「而后」，请用括号分清先后。".into());
            }
            let left = seq[0].strip_prefix('先').ok_or("「而后」前须写「先」。")?;
            return Ok(Expr::Then(
                next(left, budget)?.into(),
                next(seq[1], budget)?.into(),
            ));
        }
        let mut op = None;
        for form in self.forms.iter().filter(|f| !f.unary) {
            let parts = split(s, &form.sign)?;
            if parts.len() == 1 {
                continue;
            }
            if op.is_some() || parts.len() != 2 {
                return Err(format!("「{s}」里有不止一个中缀记号。请用括号指明哪两个先合。"));
            }
            op = Some((form, parts));
        }
        if let Some((form, parts)) = op {
            let mut args = vec![next(parts[0], budget)?, next(parts[1], budget)?];
            if form.reversed {
                args.reverse();
            }
            return form.body.fill(&args, budget);
        }
        for form in self.forms.iter().filter(|f| f.prefix) {
            if let Some(tail) = s.strip_prefix(&form.sign) {
                return form.body.fill(&[next(tail, budget)?], budget);
            }
        }
        for form in self.forms.iter().filter(|f| f.unary && !f.prefix) {
            if let Some(head) = s.strip_suffix(&form.sign) {
                return form.body.fill(&[next(head, budget)?], budget);
            }
        }
        if s == "恒" {
            return Ok(Expr::Identity);
        }
        if let Some(i) = slots.iter().position(|x| *x == s) {
            return Ok(Expr::Slot(i));
        }
        // The argument-first spelling in CLASSICAL.md, on this
        // fragment's first-order vocabulary. Also allow 甲之叠之叠.
        let chain = split(s, "之")?;
        if chain.len() > 1 {
            let xs = split(chain[0], "、")?;
            if chain.len() > 17 || xs.len() > 3 {
                return Err("「之」前至多三法，连用至多十六次。".into());
            }
            let mut args = xs
                .into_iter()
                .map(|x| next(x, budget))
                .collect::<Read<Vec<_>>>()?;
            for head in &chain[1..] {
                spend(budget)?;
                args = vec![self.call(head, args)?];
            }
            return args.pop().ok_or_else(|| "「之」后缺法名。".into());
        }
        if let Some((head, rest)) = s.split_once('(') {
            let inside = rest.strip_suffix(')').ok_or("括号外还有字，请核对记号。")?;
            let args = split(inside, ",")?;
            let head = head.trim();
            if head.is_empty() {
                return next(inside, budget);
            }
            return self.call(
                head,
                args.into_iter().map(|t| next(t, budget)).collect::<Read<_>>()?,
            );
        }
        Err(format!(
            "读不出「{s}」。请核对本句的法名，或先用「」约定这个记号。"
        ))
    }

    fn call(&self, head: &str, args: Vec<Expr>) -> Read<Expr> {
        let Some(i) = self.defs.iter().position(|d| d.name == head) else {
            return Err(format!("尚未定义「{head}」。请先写出它的做法。"));
        };
        if args.len() != self.defs[i].arity {
            return Err(format!(
                "「{head}」要填 {} 法，实际填了 {} 法。",
                self.defs[i].arity,
                args.len()
            ));
        }
        Ok(Expr::Call(i, args))
    }
}
