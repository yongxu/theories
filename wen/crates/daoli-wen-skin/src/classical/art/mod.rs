//! A bounded authoring fragment for endomorphisms. See ART.zh.md.
mod brackets;
mod derive;
mod expr;
mod gap;
mod grammar;
mod ground;
mod infix;
mod make;
mod number;
mod order;
mod pattern;
mod priority;
mod proof;
mod reading;
mod reuse;
mod seal;
mod witness;

use alloc::{format, string::String, vec, vec::Vec};
use expr::{Definition, Expr, Form, Scope};

/// Both editions have been admitted separately over the existing bootstrap.
pub struct Page {
    pub chinese: String,
    pub english: String,
    /// One public identity per chapter, in order, separated by newlines.
    pub face: String,
    /// Corresponding identities including the proofs.
    pub root: String,
    pub readings: Vec<Reading>,
}

/// A sentence together with its operative reading or a concrete witness.
pub struct Reading {
    pub sentence: usize,
    pub title: String,
    pub detail: String,
}

type Read<T> = Result<T, String>;

fn parameters(slots: &[&str]) -> String {
    let mut out = String::from("[境 : (型 零)]");
    for k in 0..slots.len() {
        out.push_str(&format!(" [法{k} : (箭 境 境)]"));
    }
    out
}

fn point(names: &[&str]) -> &'static str {
    if names.contains(&"x") {
        "x₀"
    } else {
        "x"
    }
}

fn explain(word: &[usize], names: &[&str]) -> String {
    let mut x = String::from(point(names));
    for &i in word {
        x = format!("{}({x})", names[i]);
    }
    x
}

fn rows(word: &[usize], names: &[&str]) -> String {
    if word.is_empty() {
        return "不动".into();
    }
    word.iter().map(|&i| names[i]).collect::<Vec<_>>().join(" → ")
}

fn bind<'a>(scope: &Scope, s: &'a str) -> Read<(Vec<&'a str>, &'a str)> {
    let (head, body) = s
        .trim()
        .strip_prefix('凡')
        .and_then(|t| t.split_once('，'))
        .ok_or("请写明所论的法，如「凡甲、乙皆为法，…」。")?;
    let list = head
        .trim()
        .strip_suffix("皆为法")
        .or_else(|| head.trim().strip_suffix("为法"))
        .ok_or("请在法名后写「为法」或「皆为法」。")?;
    let names: Vec<_> = list.split('、').map(str::trim).collect();
    if !(1..=3).contains(&names.len()) {
        return Err("每句所论一至三法，名字用「、」隔开。".into());
    }
    for (i, &n) in names.iter().enumerate() {
        if !expr::name(n) || names[..i].contains(&n) || scope.occupied(n) {
            return Err(format!(
                "「{n}」与句法或已有的名字相冲。请改用未占用的单字、英文名或希腊字母。"
            ));
        }
    }
    Ok((names, body.trim()))
}

impl Scope {
    fn occupied(&self, name: &str) -> bool {
        self.general_name(name)
            || self.reuse.occupied(name)
            || self.numbers.as_ref().is_some_and(|pair| pair.uses(name))
    }

    fn general_name(&self, name: &str) -> bool {
        self.defs.iter().any(|d| d.name == name)
            || self
                .forms
                .iter()
                .any(|f| f.sign == name || (!f.sign.is_ascii() && name.contains(&f.sign)))
    }

    fn definition(&mut self, s: &str) -> Read<(String, String)> {
        let (slots, body) = bind(self, s)?;
        let (rhs, name) = body.rsplit_once("，谓之").ok_or("请在做法后写「，谓之某」。")?;
        let mut cuts = String::new();
        let term = self.read_with_cuts(rhs, &slots, &mut cuts)?;
        let (native, mut detail) = self.register(name.trim(), &slots, term)?;
        detail.push_str(&cuts);
        Ok((native, detail))
    }

    fn register(&mut self, name: &str, slots: &[&str], term: Expr) -> Read<(String, String)> {
        if self.defs.len() >= 12 {
            return Err("每篇至多十二个定义。".into());
        }
        if !expr::name(name)
            || self.occupied(name)
            || slots.contains(&name)
            || ["甲", "乙", "丙"].contains(&name)
        {
            return Err(format!(
                "「{name}」不宜作新法名。请另取一个未占用的名字，避开甲、乙、丙、恒。"
            ));
        }
        let word = term.word(self)?;
        used(&word, slots)?;
        let args = parameters(slots);
        let body = term.native(self, "境", "法", "原");
        let calls = (0..slots.len()).map(|k| format!(" 法{k}")).collect::<String>();
        let flat = proof::apply(&word, "原");
        let native = format!("(出 用 透 术{name} (理) ({args} [原 : 境]) : 境 := {body})\n\
            (出 律 藏 展{name} (理) ({args} [原 : 境]) : ((@ 同 1) 境 (术{name} 境{calls} 原) {flat}) := ((@ 同反 1) 境 {flat}))");
        self.defs.push(Definition {
            name: name.into(),
            arity: slots.len(),
            word: word.clone(),
        });
        Ok((
            native,
            format!(
                "{}({}) 施于 {}，得 {}。\n依次施行　{}",
                name,
                slots.join(", "),
                point(slots),
                explain(&word, slots),
                rows(&word, slots)
            ),
        ))
    }

    // Only forms with marked holes are admitted. A local sign consumes one
    // complete symbol or one ASCII word. It cannot change an earlier sentence.
    fn notation(&mut self, s: &str) -> Read<String> {
        if self.forms.len() >= 12 {
            return Err("一篇至多约定十二种写法。".into());
        }
        let (form, rhs) = s
            .strip_prefix('「')
            .and_then(|t| t.strip_suffix('也'))
            .and_then(|t| t.split_once("」者，"))
            .ok_or("约定记号可写「甲²」者，叠(甲)也。")?;
        let form = form.trim();
        let prefix = !form.starts_with(['甲', '乙']);
        let (unary, reversed, sign) = if let Some(t) = form.strip_prefix('甲') {
            match t.strip_suffix('乙') {
                Some(x) => (false, false, x.trim()),
                None => (true, false, t.trim()),
            }
        } else if let Some(t) = form.strip_prefix('乙').and_then(|t| t.strip_suffix('甲')) {
            (false, true, t.trim())
        } else if let Some(t) = form.strip_suffix('甲') {
            (true, false, t.trim())
        } else {
            return Err("请用甲标出空位。两处空位分别用甲、乙标出。".into());
        };
        let symbols = pattern::SIGNS;
        let word =
            !unary && (1..=16).contains(&sign.len()) && sign.bytes().all(|c| c.is_ascii_alphabetic());
        let han = sign.chars().all(|c| matches!(c, '一'..='鿿'))
            && (1..=4).contains(&sign.chars().count())
            && !sign.contains(['甲', '乙', '丙', '与', '若', '恒', '先', '后', '乎', '之'])
            && !overlaps(sign, "依次行")
            && (!unary || prefix);
        let symbol = !prefix && sign.chars().count() == 1 && symbols.contains(sign);
        if !(word || han || symbol) {
            return Err("请写一个短词或一个记号，如「再行甲」「甲 then 乙」「甲²」。".into());
        }
        if self.occupied(sign)
            || (han
                && (self.numbers.as_ref().is_some_and(|pair| pair.captures(sign))
                    || self.defs.iter().any(|d| d.name.contains(sign))
                    || self
                        .forms
                        .iter()
                        .any(|f| f.sign.contains(sign) || overlaps(&f.sign, sign))))
        {
            return Err(format!("「{sign}」与本篇已有记法或名字相冲，请另选一字。"));
        }
        let slots = if unary { &["甲"][..] } else { &["甲", "乙"][..] };
        let body = self.read(rhs, slots)?;
        let path = body.word(self)?;
        used(&path, slots)?;
        self.forms.push(Form {
            sign: sign.into(),
            reversed,
            body,
            unary,
            prefix,
        });
        let meaning = self.read(form, slots)?.word(self)?;
        if meaning != path {
            return Err("此记法不能按原义读回。".into());
        }
        Ok(format!(
            "「{form}」在下文施于 x，得 {}。\n依次施行　{}",
            explain(&meaning, slots),
            rows(&meaning, slots)
        ))
    }
}

fn overlaps(a: &str, b: &str) -> bool {
    a.char_indices().any(|(i, _)| b.starts_with(&a[i..]))
        || b.char_indices().any(|(i, _)| a.starts_with(&b[i..]))
}

fn used(path: &[usize], names: &[&str]) -> Read<()> {
    for (i, n) in names.iter().enumerate() {
        if !path.contains(&i) {
            return Err(format!("展开后没有用到「{n}」。请补入做法或删去这个空位。"));
        }
    }
    Ok(())
}

#[derive(Clone)]
struct Pair {
    // A named predicate stays a real call in the native proposition.
    call: Option<(usize, Vec<Expr>)>,
    a: Expr,
    b: Expr,
    left: Vec<usize>,
    right: Vec<usize>,
}

impl Pair {
    fn parse(scope: &Scope, slots: &[&str], text: &str) -> Read<Self> {
        let text = text.trim();
        if let Some((l, r)) = text.split_once(['=', '＝']) {
            return Self::new(scope, scope.read(l, slots)?, scope.read(r, slots)?, None);
        }
        if let Some((l, r)) = text.strip_suffix("同功").and_then(|t| t.split_once('与')) {
            scope.check_builtin(text)?;
            return Self::new(scope, scope.read(l, slots)?, scope.read(r, slots)?, None);
        }
        scope.read_sentence(slots, text)
    }

    fn new(scope: &Scope, a: Expr, b: Expr, call: Option<(usize, Vec<Expr>)>) -> Read<Self> {
        Ok(Self {
            left: a.word(scope)?,
            right: b.word(scope)?,
            a,
            b,
            call,
        })
    }

    fn at(&self, scope: &Scope, ty: &str, prefix: &str, point: &str) -> String {
        if let Some((i, args)) = &self.call {
            let mut call = format!("(句{i} {ty}");
            for x in args {
                call.push(' ');
                call.push_str(&x.as_map(scope, ty, prefix));
            }
            return format!("{call} {point})");
        }
        format!(
            "((@ 同 1) {ty} {} {})",
            self.a.native(scope, ty, prefix, point),
            self.b.native(scope, ty, prefix, point)
        )
    }

    fn native(&self, scope: &Scope, point: &str) -> String {
        self.at(scope, "境", "法", point)
    }

    fn formula(&self, names: &[&str]) -> String {
        format!("{} = {}", explain(&self.left, names), explain(&self.right, names))
    }
}

fn law(
    scope: &Scope,
    name: &str,
    statement: &str,
    evidence: &str,
) -> Read<(String, String, derive::Rule)> {
    let (slots, body) = bind(scope, statement)?;
    let (given, goal) = match body.strip_prefix('若') {
        Some(rest) => {
            let (p, q) = rest
                .split_once("，则")
                .ok_or("请写「若…，则…」。这里的前提须在每个起点成立。")?;
            (Some(Pair::parse(scope, &slots, p)?), q)
        }
        None => (None, body),
    };
    let goal = Pair::parse(scope, &slots, goal)?;
    let evidence = evidence.trim();
    let (proof, detail, ignores) = if evidence.starts_with("依「")
        || (evidence.starts_with('据')
            && !evidence.contains(['=', '＝'])
            && expr::split(evidence, "，得")?.len() == 1)
    {
        let steps = scope.proof_steps(&slots, evidence)?;
        let (term, why) = derive::derive(scope, &slots, given.as_ref(), &goal, &steps)?;
        (term, why, false)
    } else {
        equality_chain(scope, &slots, given.as_ref(), &goal, evidence)?
    };
    let (native, mut explanation, mut rule) =
        proved(scope, name, &slots, given.as_ref(), &goal, proof, detail);
    if ignores {
        rule.ignores_premise = true;
        explanation.push_str("\n原证明未用前提。若要据此再推，请先删去多余条件。");
    }
    Ok((native, explanation, rule))
}

fn equality_chain(
    scope: &Scope,
    slots: &[&str],
    given: Option<&Pair>,
    goal: &Pair,
    evidence: &str,
) -> Read<(String, String, bool)> {
    let chain = if evidence.trim() == "展之" {
        if goal.left != goal.right {
            return Err(if given.is_some() {
                "只展开定义还不够。请保留前提，补写每一次用前提替换所得的中项。"
            } else {
                "两边展开后不同。若要找反例，改作「问曰」。"
            }
            .into());
        }
        vec![goal.left.clone(), goal.right.clone()]
    } else {
        let chain = expr::split(evidence, "，得")?
            .into_iter()
            .flat_map(|part| part.split(['=', '＝']))
            .map(|x| scope.read(x, slots)?.word(scope))
            .collect::<Read<Vec<_>>>()?;
        if chain.first() != Some(&goal.left) || chain.last() != Some(&goal.right) {
            let ends = |a: &[usize], b: &[usize]| format!("{} ＝ {}", rows(a, slots), rows(b, slots));
            let start = chain.first().ok_or("请写出第一步。")?;
            let end = chain.last().ok_or("请写出最后一步。")?;
            return Err(format!(
                "推导首尾与所立之律不同，请从原左式推到原右式。\n所立　{}\n此证　{}",
                ends(&goal.left, &goal.right),
                ends(start, end)
            ));
        }
        chain
    };
    let (proof, reasons) = proof::prove(
        &chain,
        given.map(|h| (h.left.as_slice(), h.right.as_slice())),
        slots,
    )?;
    let mut out = String::new();
    out.push_str(
        &chain
            .iter()
            .map(|w| rows(w, slots))
            .collect::<Vec<_>>()
            .join("\n＝ "),
    );
    if given.is_some() {
        out.push_str(&format!("\n{reasons}"));
    }
    // In the equality-chain reader only a non-reflexive step invokes 前提.
    let ignores = given.is_some() && chain.windows(2).all(|w| w[0] == w[1]);
    Ok((proof, out, ignores))
}

fn proved(
    scope: &Scope,
    name: &str,
    slots: &[&str],
    given: Option<&Pair>,
    goal: &Pair,
    proof: String,
    detail: String,
) -> (String, String, derive::Rule) {
    let mut params = parameters(slots);
    let mut out = String::new();
    if let Some(h) = given {
        params.push_str(&format!(" [前提 : (全 ([点 : 境]) {})]", h.native(scope, "点")));
        out.push_str(&format!(
            "须先有　任取 {}，{}。\n",
            point(slots),
            h.formula(slots)
        ));
    }
    out.push_str(&format!("任取 {}，{}。\n", point(slots), goal.formula(slots)));
    out.push_str(&detail);
    (
        format!(
            "(出 律 藏 律{name} (理) ({params} [原 : 境]) : {} :=\n  {proof})",
            goal.native(scope, "原")
        ),
        out,
        derive::Rule::new(name, slots.len(), given, goal),
    )
}

fn ask(scope: &Scope, s: &str, i: usize) -> Read<(String, String, String)> {
    let statement = s.trim().strip_suffix('乎').ok_or("问句末尾写「乎？」。")?;
    let (slots, body) = bind(scope, statement)?;
    if body.starts_with('若') {
        return Err("带前提请立律并写推导。随便取两法，不能保证它们满足前提。".into());
    }
    let goal = Pair::parse(scope, &slots, body)?;
    if goal.left == goal.right {
        let (native, detail, _) = law(scope, &format!("问{i}"), statement, "展之")?;
        return Ok((native, "同功".into(), detail));
    }
    compare(scope, &slots, &goal, i)
}

fn compare(scope: &Scope, slots: &[&str], goal: &Pair, i: usize) -> Read<(String, String, String)> {
    let table =
        witness::separate(slots.len(), &goal.left, &goal.right).ok_or("两读展开相同，不能作反例。")?;
    let at = |e: &Expr| {
        e.native(
            scope,
            &format!("例{i}境"),
            &format!("例{i}术"),
            &format!("例{i}态0"),
        )
    };
    let mut native =
        witness::exhibit_terms(&table, &goal.left, &goal.right, i, &at(&goal.a), &at(&goal.b));
    if goal.call.is_some() {
        let claim = goal.at(
            scope,
            &format!("例{i}境"),
            &format!("例{i}术"),
            &format!("例{i}态0"),
        );
        native.push_str(&format!(
            "(出 律 藏 例{i}驳句 (理) () : (非 {claim}) := 例{i}两止异)\n"
        ));
    }
    let path = |word: &[usize]| {
        let mut state = 0;
        let mut trace = String::from("0");
        for &k in word {
            state = table[state][k];
            trace.push_str(&format!(" ─{}→ {state}", slots[k]));
        }
        (state, trace)
    };
    let (x, left) = path(&goal.left);
    let (y, right) = path(&goal.right);
    let mut detail = format!(
        "左行 {} 步，右行 {} 步。取下列各法，从 0 出发。\n左　{left}\n右　{right}\n",
        goal.left.len(),
        goal.right.len()
    );
    for (k, n) in slots.iter().enumerate() {
        let pairs = table
            .iter()
            .enumerate()
            .map(|(s, r)| format!("{s}↦{}", r[k]))
            .collect::<Vec<_>>();
        detail.push_str(&format!("\n{n}　{}", pairs.join("，")));
    }
    Ok((native, format!("有反例　{x} ≠ {y}"), detail))
}

// A vocabulary can be handed over before anyone has decided how to
// group its signs. Do not let a pending sign from an earlier chapter
// count as content of an empty one.
fn close_chapter(
    scope: &mut Scope,
    chinese: &mut String,
    declarations: usize,
    first_form: usize,
) -> Read<()> {
    if declarations == 0 {
        if !scope.forms[first_form..].iter().any(|f| !f.unary) {
            return Err("本篇尚无声明。请至少定义一个中缀记号、立一法一律或写下一问。".into());
        }
        chinese.push_str(&scope.publish_signs()?);
    }
    chinese.push_str(")\n");
    Ok(())
}

/// Check the native declarations of a complete manuscript and its English
/// replay. This checks the supplied terms, not their relation to prose.
pub fn check_native(source: &str) -> Read<(String, String, String)> {
    if source.len() > 1 << 20 || source.contains('\0') {
        return Err("请用不含空字符、至多 1 MiB 的原生联稿。".into());
    }
    seal::seal(source)
}

/// Build each chapter from the preceding text. New patterns elaborate to
/// propositions and proved laws. No extension adds a trusted instruction.
pub fn check(source: &str) -> Read<Page> {
    if source.len() > 16384
        || source
            .chars()
            .any(|c| c.is_control() && !matches!(c, '\n' | '\r' | '\t'))
    {
        return Err("请把本篇写在 16 KiB 以内，勿夹控制字符。".into());
    }
    let sentences = source
        .trim()
        .split_inclusive(['。', '？'])
        .map(str::trim)
        .collect::<Vec<_>>();
    let (title, mut cursor) = match sentences.first() {
        Some(s) if s.starts_with("凡法，") => ("论复", 0),
        Some(s) if s.starts_with("有二法焉") => ("论次", 0),
        Some(s) => (
            s.strip_prefix("篇曰")
                .and_then(|s| s.strip_suffix('。'))
                .map(str::trim)
                .filter(|n| expr::name(n))
                .ok_or("第1句　请从「篇曰相承。」「凡法，…」或「有二法焉，…」写起。")?,
            1,
        ),
        None => return Err("第1句　请先写篇名或列出二法。".into()),
    };
    if sentences.len() > 48 {
        return Err("一篇至多四十八句，请另起一篇。".into());
    }
    let mut trials = order::Trials::default();
    let mut scope = Scope::default();
    let mut chinese = format!("(子 篇{title}\n");
    let mut readings = Vec::new();
    let mut titles = vec![title];

    let mut first_form = 0;
    let mut declarations = 0;
    let mut questions = 0;
    while cursor < sentences.len() {
        let s = sentences[cursor];
        let sentence = cursor + 1;
        cursor += 1;
        let read = (|| -> Read<(String, String, String)> {
            if let Some(n) = s.strip_prefix("续篇曰").and_then(|t| t.strip_suffix('。')) {
                if let Some(ctx) = &scope.numbers {
                    ctx.finish()?;
                    trials = order::Trials::default();
                }
                scope.reuse.leave_chapter();
                let n = n.trim();
                close_chapter(&mut scope, &mut chinese, declarations, first_form)?;
                first_form = scope.forms.len();
                if titles.len() >= seal::MAX_UNITS {
                    return Err("一次至多连写四篇。".into());
                }
                if !expr::name(n) || titles.contains(&n) {
                    return Err("续篇请另取一个篇名。".into());
                }
                titles.push(n);
                declarations = 0;
                chinese.push_str(&format!("(子 篇{n}\n"));
                return Ok((
                    String::new(),
                    format!("续篇　{n}"),
                    "沿用上文已命名的法、句法、推式和已证的律。数例里的「其」「之」到此为止。".into(),
                ));
            }
            if let Some(pair) = scope.numbers.as_mut().filter(|p| !p.complete()) {
                return pair.define(s);
            }
            if s.starts_with("有二法焉") {
                if scope.numbers.is_some() || scope.reuse.started() {
                    return Err("「有二法焉」另立一对数法，请另起一篇独立的文稿。".into());
                }
                let (pair, intro) = order::Order::begin(s, &scope)?;
                scope.numbers = Some(pair);
                return Ok(intro);
            }
            // Once numbers have been named, no chapter may fall back to the
            // separate successor example (even if a name happens to be 增).
            if let Some(pair) = &scope.numbers {
                if trials.accepts(s) {
                    return trials.read(&scope, pair, s, sentence);
                }
            } else if !s.contains("，谓之")
                && ["今有", "所得之法", "名之曰"].iter().any(|k| s.starts_with(k))
            {
                return scope.read_reuse(s, sentence);
            }
            if let Some(q) = s.strip_prefix("问读曰，").and_then(|s| s.strip_suffix('？')) {
                questions += 1;
                let mut native = scope.publish_signs()?;
                let (laws, title, detail) = brackets::ask(&scope, q, questions)?;
                native.push_str(&laws);
                return Ok((native, title, detail));
            }
            if let Some(q) = s.strip_prefix("问曰，").and_then(|s| s.strip_suffix('？')) {
                questions += 1;
                return ask(&scope, q, questions);
            }
            let s = s
                .strip_suffix('。')
                .ok_or("陈述以句号结尾。提问写「问曰，凡…乎？」。")?;
            if s.starts_with("定读「") {
                return scope.teach(s);
            }
            if let Some(s) = s.strip_prefix("句曰「") {
                return scope.declare_sentence(s);
            }
            if let Some(s) = s.strip_prefix("推曰「") {
                return scope.declare_inference(s);
            }
            if s.starts_with('「') {
                return Ok((String::new(), "本篇记法".into(), scope.notation(s)?));
            }
            if let Some(n) = s.strip_prefix("律曰") {
                let n = n.trim();
                if !expr::name(n) || scope.grammar.has_rule(n) || n.starts_with('问') {
                    return Err("请给这条律另取一个名字。「问」字开头的名字留给问句。".into());
                }
                let statement = sentences
                    .get(cursor)
                    .and_then(|s| s.strip_suffix('。'))
                    .ok_or("律名后请写「凡…」。")?;
                let proof = sentences
                    .get(cursor + 1)
                    .and_then(|s| s.strip_suffix('。'))
                    .and_then(|s| s.strip_prefix("证曰，"))
                    .ok_or("立律还需推导。请写「证曰，展之。」或写出每一步等式。")?;
                cursor += 2;
                let (native, detail, rule) = law(&scope, n, statement, proof)?;
                scope.grammar.rules.push(rule);
                return Ok((native, format!("律成　{n}"), detail));
            }
            if s.starts_with('凡') || s.contains("，谓之") {
                let (native, detail) = scope.make(s)?;
                return Ok((native, "立法".into(), detail));
            }
            Err("未识此句。请用「凡」「句曰」「律曰」「推曰」「问曰」起句，或用「」约定记法。".into())
        })()
        .map_err(|msg| format!("第{sentence}句　{msg}"))?;
        let (native, title, mut detail) = read;
        if s.contains('□') {
            detail.push_str("\n同一对括号里的 □ 都填本轮的法，下一轮改填本轮所得。");
        }
        if !native.is_empty() {
            declarations += 1;
            chinese.push_str(&native);
            chinese.push('\n');
        }
        readings.push(Reading {
            sentence,
            title,
            detail,
        });
    }
    if let Some(ctx) = &scope.numbers {
        ctx.finish()?;
    }
    close_chapter(&mut scope, &mut chinese, declarations, first_form)?;
    let (english, face, root) = seal::seal(&chinese)?;
    if face.lines().count() != titles.len() {
        return Err("核验所得篇数与所写不合。".into());
    }
    Ok(Page {
        chinese,
        english,
        face,
        root,
        readings,
    })
}
