//! A sentence names a pointwise proposition. An inference names a proved
//! implication. Later authors can use either in a new declaration.
use super::{
    derive::{derive, Rule},
    expr, parameters,
    pattern::Pattern,
    proof, proved, used, Expr, Pair, Read, Scope,
};
use alloc::{format, string::String, vec::Vec};

type Entry = (String, String, String);
type Step<'a> = (&'a Rule, Vec<Expr>);

#[derive(Default)]
pub(super) struct Grammar {
    sentences: Vec<(Pattern, Pair)>,
    commands: Vec<(Pattern, usize)>,
    pub(super) rules: Vec<Rule>,
}

impl Grammar {
    pub(super) fn has_sentences(&self) -> bool {
        !self.sentences.is_empty()
    }
    pub(super) fn has_rule(&self, n: &str) -> bool {
        self.rules.iter().any(|r| r.name == n)
    }
}

impl Pair {
    fn fill(&self, scope: &Scope, args: &[Expr]) -> Read<Self> {
        let mut budget = 384;
        let call = if let Some((i, params)) = &self.call {
            let bound = params
                .iter()
                .map(|p| p.fill(args, &mut budget))
                .collect::<Read<_>>()?;
            Some((*i, bound))
        } else {
            None
        };
        Self::new(
            scope,
            self.a.fill(args, &mut budget)?,
            self.b.fill(args, &mut budget)?,
            call,
        )
    }
}

// Prefer neither declaration order nor a longest match. A second successful
// reading changes what was promised, even if it proves the same conclusion.
fn resolve<'a, T>(
    scope: &Scope,
    forms: &'a [(Pattern, T)],
    slots: &[&str],
    s: &str,
    kind: &str,
) -> Read<(usize, &'a T, Vec<Expr>)> {
    let mut found = None;
    let mut error = None;
    for (i, (p, body)) in forms.iter().enumerate() {
        let Some(parts) = p.captures(s)? else { continue };
        match parts
            .iter()
            .map(|t| scope.read(t, slots))
            .collect::<Read<Vec<_>>>()
        {
            Ok(args) => {
                if let Some((previous, _, _)) = found {
                    let other: &(Pattern, T) = &forms[previous];
                    return Err(format!(
                        "「{s}」既可依「{}」，也可依「{}」。请改写成只有一种读法的{kind}。",
                        other.0.text, p.text
                    ));
                }
                found = Some((i, body, args))
            }
            Err(e) => error = Some(format!("依「{}」读「{s}」时，{e}", p.text)),
        }
    }
    found.ok_or_else(|| {
        error.unwrap_or_else(|| format!("「{s}」没有合用的{kind}。请先定义，或核对写法。"))
    })
}

fn pattern<T>(forms: &[(Pattern, T)], text: &str) -> Read<Pattern> {
    if forms.len() >= 12 {
        return Err("句式与推式各限十二种。".into());
    }
    let p = Pattern::parse(text)?;
    if forms.iter().any(|(old, _)| old.text == p.text) {
        return Err(format!("「{}」已有定义，请勿重订。", p.text));
    }
    Ok(p)
}

impl Scope {
    pub(super) fn check_builtin(&self, slots: &[&str], s: &str) -> Read<()> {
        for (pattern, _) in &self.grammar.sentences {
            if let Some(xs) = pattern.captures(s)? {
                if xs.iter().all(|t| self.read(t, slots).is_ok()) {
                    return Err(format!(
                        "「{s}」既能读为两法同功，也能读成「{}」。请明写等号，或把法名用括号括起。",
                        pattern.text
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn read_sentence(&self, slots: &[&str], s: &str) -> Read<Pair> {
        let (i, meaning, args) = resolve(self, &self.grammar.sentences, slots, s, "句式")?;
        let mut pair = meaning.fill(self, &args)?;
        pair.call = Some((i + 1, args));
        Ok(pair)
    }

    pub(super) fn declare_sentence(&mut self, s: &str) -> Read<Entry> {
        let (form, rhs) = s
            .strip_suffix('」')
            .and_then(|t| t.split_once("」，即「"))
            .ok_or("句式须写明含义，例如 句曰「〔乙〕能消〔甲〕」，即「先甲而后乙 = 乙」。")?;
        let p = pattern(&self.grammar.sentences, form)?;
        let pair = Pair::parse(self, &p.slots, rhs)?;
        used(&[pair.left.as_slice(), pair.right.as_slice()].concat(), &p.slots)?;
        let i = self.grammar.sentences.len() + 1;
        let params = parameters(&p.slots);
        let body = pair.native(self, "原");
        let args = (0..p.slots.len()).map(|k| format!(" 法{k}")).collect::<String>();
        let flat = format!(
            "((@ 同 1) 境 {} {})",
            proof::apply(&pair.left, "原"),
            proof::apply(&pair.right, "原")
        );
        let native=format!("(出 用 透 句{i} (理) ({params} [原 : 境]) : 理境 := {body})\n\
        (出 律 藏 展句{i} (理) ({params} [原 : 境]) : ((@ 同 1) 理境 (句{i} 境{args} 原) {flat}) := ((@ 同反 1) 理境 {flat}))");
        let detail = format!(
            "「{}」意为任取 x，{}。\n这句话可以用来发问，也可以写在律的前提或结论里。",
            p.text,
            pair.formula(&p.slots)
        );
        self.grammar.sentences.push((p, pair));
        Ok((native, "立句".into(), detail))
    }

    fn step(&self, slots: &[&str], s: &str) -> Read<Step<'_>> {
        if let Some(call) = s.strip_prefix('据') {
            let (name, tail) = call
                .split_once(['(', '（'])
                .ok_or("请写明所据之律和实参，如「据两消(甲,乙)」。")?;
            let end = if call[name.len()..].starts_with('(') {
                ')'
            } else {
                '）'
            };
            let tail = tail.strip_suffix(end).ok_or("律名后的括号须成对。")?;
            let name = name.trim();
            let rule = self
                .grammar
                .rules
                .iter()
                .find(|r| r.name == name)
                .ok_or_else(|| format!("「{name}」还没有证成。这里只能引用前文已证的律。"))?;
            let normalized = tail.replace('，', ",");
            let parts = expr::split(&normalized, ",")?;
            if parts.len() != rule.arity {
                return Err(format!(
                    "「{name}」要填 {} 法，实际填了 {} 法。",
                    rule.arity,
                    parts.len()
                ));
            }
            let args = parts
                .into_iter()
                .map(|t| self.read(t, slots))
                .collect::<Read<_>>()?;
            return Ok((rule, args));
        }
        let command = s
            .strip_prefix("依「")
            .and_then(|t| t.strip_suffix('」'))
            .ok_or("请引用已证之律或已立的推式，如 据两消(甲,乙) 或 依「倍甲而以乙消之」。")?;
        let (_, rule, args) = resolve(self, &self.grammar.commands, slots, command, "推式")?;
        Ok((&self.grammar.rules[*rule], args))
    }

    pub(super) fn proof_steps(&self, slots: &[&str], s: &str) -> Read<Vec<Step<'_>>> {
        let parts = expr::split(s, "，再")?;
        if parts.len() > 8 {
            return Err("每次至多连用八步，请分段立律。".into());
        }
        parts
            .into_iter()
            .enumerate()
            .map(|(i, x)| self.step(slots, x).map_err(|e| format!("第{}步　{e}", i + 1)))
            .collect()
    }

    // The outer premise and conclusion are inferred. Derive checks every
    // interior junction, and the kernel rechecks the resulting generic law.
    pub(super) fn declare_inference(&mut self, s: &str) -> Read<Entry> {
        let (form, how) = s
            .split_once("」，")
            .ok_or("请在推式后交代根据，如「据两消(甲,乙)」。")?;
        let p = pattern(&self.grammar.commands, form)?;
        let steps = self.proof_steps(&p.slots, how)?;
        let (first, args) = steps.first().ok_or("请写明所据之律。")?;
        let given = first.given.as_ref().map(|h| h.fill(self, args)).transpose()?;
        let (last, args) = steps.last().ok_or("请写明最后一步。")?;
        let goal = last.goal.fill(self, args)?;
        let mut paths = Vec::new();
        for pair in given.iter().chain(core::iter::once(&goal)) {
            paths.extend_from_slice(&pair.left);
            paths.extend_from_slice(&pair.right);
        }
        used(&paths, &p.slots)?;
        let (term, why) = derive(self, &p.slots, given.as_ref(), &goal, &steps)?;
        let n = self.grammar.commands.len() + 1;
        let (native, detail, mut rule) = proved(
            self,
            &format!("推{n}"),
            &p.slots,
            given.as_ref(),
            &goal,
            term,
            why,
        );
        let detail = format!("「{}」\n{detail}", p.text);
        rule.wording = Some(p.text.clone());
        let index = self.grammar.rules.len();
        self.grammar.rules.push(rule);
        self.grammar.commands.push((p, index));
        Ok((native, format!("立推　推{n}"), detail))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{check, seal::seal};

    #[test]
    fn the_second_application_really_needs_the_first_result() {
        let book = alloc::format!(
            "{}{}",
            include_str!("../../../../../web/art_rules.txt"),
            include_str!("../../../../../web/art_book.txt")
        );
        let page = check(&book).unwrap();
        let changed = page.chinese.replacen("(律推1 境 法0 法1 前提)", "前提", 1);
        let err = seal(&changed).unwrap_err();
        assert!(err.contains("律推2"), "{err}");
    }

    #[test]
    fn the_refutation_targets_the_actual_named_predicate() {
        let page = check(
            "篇曰试。句曰「〔乙〕能消〔甲〕」，即「先甲而后乙 = 乙」。问曰，凡 f 为法，恒能消 f 乎？",
        )
        .unwrap();
        let wrong = page.chinese.replace(
            "(句1 例1境 例1术0 (函 ([入 : 例1境]) 入) 例1态0)",
            "(句1 例1境 (函 ([入 : 例1境]) 入) 例1术0 例1态0)",
        );
        let err = seal(&wrong).unwrap_err();
        assert!(err.contains("例1驳句"), "{err}");
    }
}
