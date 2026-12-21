//! Scope is local to the page. A notation is a capture-free abbreviation
//! for a term in the vocabulary *before* it. No rewriting of source strings.
use alloc::{format, string::String, vec, vec::Vec};

type Read<T> = Result<T, String>;

#[derive(Clone)]
pub(super) enum Expr {
    Slot(usize),
    Identity,
    Then(Boxed, Boxed),
    Call(Callee, Vec<Expr>),
    // The inner call leaves □ (None) open for its preceding result.
    // All other arguments are fixed in the caller's scope.
    Lift(usize, usize, Vec<Option<Expr>>, Boxed),
}
#[derive(Clone, Copy)]
pub(super) enum Callee {
    Definition(usize),
    Sign(usize),
    Lesson(usize),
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
    pub signs: Vec<super::reading::Sign>,
    pub priority: super::priority::Priority,
    pub lessons: Vec<super::reading::Lesson>,
    pub grammar: super::grammar::Grammar,
    pub reuse: super::reuse::Reuse,
    pub numbers: Option<super::order::Order>,
}

impl Expr {
    // Copying a hole twice must not turn a small input into an unbounded tree.
    pub(super) fn fill(&self, args: &[Expr], budget: &mut usize) -> Read<Expr> {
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
            Self::Lift(a, b, params, x) => Self::Lift(
                *a,
                *b,
                params
                    .iter()
                    .map(|t| t.as_ref().map(|e| e.fill(args, budget)).transpose())
                    .collect::<Read<_>>()?,
                x.fill(args, budget)?.into(),
            ),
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

    pub(super) fn steps(&self, scope: &Scope) -> Read<Vec<usize>> {
        let mut out = Vec::new();
        match self {
            Self::Slot(i) => out.push(*i),
            Self::Identity => out.push(usize::MAX),
            Self::Then(a, b) => {
                out = a.steps(scope)?;
                out.extend(b.steps(scope)?);
            }
            Self::Lift(a, b, params, x) => {
                let fixed = params
                    .iter()
                    .map(|t| t.as_ref().map(|e| e.steps(scope)).transpose())
                    .collect::<Read<Vec<_>>>()?;
                out = x.steps(scope)?;
                for _ in &scope.defs[*a].word {
                    let mut next = Vec::new();
                    for &k in &scope.defs[*b].word {
                        let part = fixed[k].as_ref().unwrap_or(&out);
                        if next.len() + part.len() > 16 {
                            return Err("在法上施行，展开超过十六步。请减少次数。".into());
                        }
                        next.extend_from_slice(part);
                    }
                    out = next;
                }
            }
            Self::Call(callee, args) => {
                let parts = args.iter().map(|x| x.steps(scope)).collect::<Read<Vec<_>>>()?;
                let path = match *callee {
                    Callee::Definition(i) => &scope.defs[i].word,
                    Callee::Lesson(i) => &scope.lessons[i].steps,
                    Callee::Sign(i) => &scope.signs[i].steps,
                };
                for &k in path {
                    if k == usize::MAX {
                        out.push(k)
                    } else {
                        out.extend_from_slice(&parts[k]);
                    }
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
            Self::Call(callee, args) => {
                let mut term = match *callee {
                    Callee::Lesson(i) => format!("(读法{} {ty}", i + 1),
                    Callee::Sign(i) => format!("(字联{} {ty}", i + 1),
                    Callee::Definition(i) => format!("(术{} {ty}", scope.defs[i].name),
                };
                for arg in args {
                    term.push(' ');
                    term.push_str(&arg.as_map(scope, ty, prefix));
                }
                format!("{term} {base})")
            }
            Self::Lift(a, b, params, x) => {
                let mut inner = format!("(术{} {ty}", scope.defs[*b].name);
                if params.len() == 1 {
                    inner.push(')');
                } else {
                    for arg in params {
                        inner.push(' ');
                        match arg {
                            Some(t) => inner.push_str(&t.as_map(scope, ty, prefix)),
                            None => inner.push_str("当前法"),
                        }
                    }
                    inner = format!("(函 ([当前法 : (箭 {ty} {ty})]) {inner}))");
                }
                format!(
                    "(术{} (箭 {ty} {ty}) {inner} {} {base})",
                    scope.defs[*a].name,
                    x.as_map(scope, ty, prefix)
                )
            }
        }
    }

    pub(super) fn as_map(&self, scope: &Scope, ty: &str, prefix: &str) -> String {
        if let Self::Slot(k) = self {
            return format!("{prefix}{k}");
        }
        let body = self.native(scope, ty, prefix, "入");
        format!("(函 ([入 : {ty}]) {body})")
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
        self.read_with_cuts(text, slots, &mut String::new())
    }

    pub(super) fn read_with_cuts(&self, text: &str, slots: &[&str], cuts: &mut String) -> Read<Expr> {
        let s = text.replace('（', "(").replace('）', ")").replace('，', ",");
        self.term(s.trim(), slots, 0, &mut 192, cuts)
    }

    fn term(
        &self,
        s: &str,
        slots: &[&str],
        depth: usize,
        budget: &mut usize,
        cuts: &mut String,
    ) -> Read<Expr> {
        spend(budget)?;
        if depth > 36 {
            return Err("嵌套太深，请把其中一段另取一名。".into());
        }
        if s.is_empty() {
            return Err("少了一法。若要原样返回，请写「恒」。".into());
        }
        let mut next = |t: &str, b: &mut usize| self.term(t.trim(), slots, depth + 1, b, cuts);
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
        // Built-in delimiters enclose the local infix grammar.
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
        let c = super::infix::chain(s, &self.forms)?;
        if !c.ops.is_empty() {
            if c.ops.len() >= 16 {
                return Err("中缀相连至多十六法，请分段定义。".into());
            }
            let signs = c.ops.iter().map(|f| f.sign.as_str()).collect::<Vec<_>>();
            let root = self.priority.root(&signs)?;
            // Report the cut made by this read, without reparsing its text.
            let note = |out: &mut String| {
                if signs.len() >= 2 {
                    let cut = c.offsets[root];
                    let (left, right) = (s[..cut].trim(), s[cut + signs[root].len()..].trim());
                    let left = if root == 0 {
                        String::from(left)
                    } else {
                        format!("({left})")
                    };
                    let right = if root + 1 == signs.len() {
                        String::from(right)
                    } else {
                        format!("({right})")
                    };
                    out.push_str(&format!("\n依约读作　{left} {} {right}", signs[root]));
                }
            };
            if let [a, b] = signs.as_slice() {
                if let Some(i) = self.lessons.iter().position(|rule| rule.matches(a, b, root)) {
                    let args = c
                        .parts
                        .into_iter()
                        .map(|t| next(t, budget))
                        .collect::<Read<_>>()?;
                    note(cuts);
                    return Ok(Expr::Call(Callee::Lesson(i), args));
                }
            }
            let combine = c.ops[root];
            let cut = c.offsets[root];
            let (left, right) = (&s[..cut], &s[cut + combine.sign.len()..]);
            let (a, b) = (next(left, budget)?, next(right, budget)?);
            note(cuts);
            if let Some(i) = self.sign_index(&combine.sign) {
                return Ok(Expr::Call(Callee::Sign(i), vec![a, b]));
            }
            return combine.combine(a, b, budget);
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
            if let Some(outer) = head.strip_suffix("[法]") {
                let [inner, arg] = args.as_slice() else {
                    return Err("请写「复[法](参, f)」，先写造法，再写它所受的法。".into());
                };
                let arg = next(arg, budget)?;
                let (name, params) = if let Some((name, tail)) = inner.split_once('(') {
                    let t = tail
                        .strip_suffix(')')
                        .ok_or("请用括号写出造法留空的位置，如「继(□, g)」。")?;
                    let fields = split(t, ",")?;
                    if fields.len() > 3 || !fields.contains(&"□") {
                        return Err("须给造法留一个位置，写作「□」。例如「复[法](继(□, g), f)」。".into());
                    }
                    let params = fields
                        .into_iter()
                        .map(|t| {
                            if t == "□" {
                                Ok(None)
                            } else {
                                next(t, budget).map(Some)
                            }
                        })
                        .collect::<Read<_>>()?;
                    (name.trim(), params)
                } else {
                    (*inner, vec![None])
                };
                return self.lift(outer.trim(), name, params, arg);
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
        Ok(Expr::Call(Callee::Definition(i), args))
    }
}
