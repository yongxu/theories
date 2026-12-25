//! Keep the written order, including for signs whose holes are reversed.
use super::{pattern, Form, Read};
use alloc::{format, vec::Vec};

pub(super) struct Chain<'s, 'f> {
    pub(super) offsets: Vec<usize>,
    pub(super) parts: Vec<&'s str>,
    pub(super) ops: Vec<&'f Form>,
}

pub(super) fn chain<'s, 'f>(s: &'s str, forms: &'f [Form]) -> Read<Chain<'s, 'f>> {
    let mut offsets = Vec::new();
    let mut parts = Vec::new();
    let mut ops = Vec::new();
    let mut start = 0;
    // Visit even the interior of a matched sign. Skipping to its end would
    // silently choose one of the two cuts of 东再再再东 at 再再.
    for i in pattern::outer_positions(s)? {
        for form in forms
            .iter()
            .filter(|f| !f.unary && pattern::literal_at(s, i, &f.sign))
        {
            if i < start {
                return Err(format!("「{}」的切法重叠。请在记号两边加空格。", form.sign));
            }
            parts.push(s[start..i].trim());
            offsets.push(i);
            ops.push(form);
            start = i + form.sign.len();
        }
    }
    parts.push(s[start..].trim());
    if parts.contains(&"") {
        return Err("少了一法。若要原样返回，请写「恒」。".into());
    }
    Ok(Chain { offsets, parts, ops })
}

pub(super) fn lesson<'f>(s: &str, forms: &'f [Form]) -> Read<(&'f str, &'f str, bool)> {
    let example = "请在甲、乙、丙之间放两个已定义的中缀记号。\n定读「甲夹乙夹丙」，如「(甲夹乙)夹丙」。";
    let (plain, marked) = s
        .strip_prefix("定读「")
        .and_then(|t| t.strip_suffix('」'))
        .and_then(|t| t.split_once("」，如「"))
        .ok_or(example)?;
    let before = chain(plain, forms)?;
    let (["甲", "乙", "丙"], &[a, b]) = (before.parts.as_slice(), before.ops.as_slice()) else {
        return Err(example.into());
    };

    let only = "后式只可给前式加一对括号，圈出先合的两法。请保留原来的名字、记号和次序。";
    let after = chain(marked, forms)?;
    let (group, pair, expected, first) = match (after.parts.as_slice(), after.ops.as_slice()) {
        ([g, "丙"], [op]) if op.sign == b.sign => (g, ["甲", "乙"], &a.sign, true),
        (["甲", g], [op]) if op.sign == a.sign => (g, ["乙", "丙"], &b.sign, false),
        _ => return Err(only.into()),
    };
    let inside = group
        .strip_prefix('(')
        .and_then(|t| t.strip_suffix(')'))
        .or_else(|| group.strip_prefix('（').and_then(|t| t.strip_suffix('）')))
        .ok_or(only)?;
    let inner = chain(inside, forms)?;
    if inner.parts != pair || !matches!(inner.ops.as_slice(), [op] if &op.sign == expected) {
        return Err(only.into());
    }
    Ok((&a.sign, &b.sign, first))
}

#[cfg(test)]
mod tests {
    use super::super::Scope;
    use super::*;

    fn scope() -> Scope {
        let mut scope = Scope::default();
        for sign in ["甲 then 乙", "乙∘甲", "甲再再乙", "甲夹乙"] {
            scope.notation(&format!("「{sign}」者，先甲而后乙也")).unwrap();
        }
        scope.notation("「甲²」者，先甲而后甲也").unwrap();
        scope
    }

    #[test]
    fn cuts_respect_groups_and_names() {
        let forms = &scope().forms;
        let c = chain("then_1² then （甲夹乙）∘ (g then h)", forms).unwrap();
        assert_eq!(c.parts, ["then_1²", "（甲夹乙）", "(g then h)"]);
        assert_eq!(chain("fthen", forms).unwrap().parts, ["fthen"]);
        assert!(chain("东再再再东", forms).err().unwrap().contains("重叠"));
        for s in ["夹乙", "甲夹", "甲夹 ∘ 乙", "甲夹（乙"] {
            assert!(chain(s, forms).is_err());
        }
    }

    #[test]
    fn grouping_changes_only_the_brackets() {
        let forms = &scope().forms;
        assert_eq!(
            lesson("定读「甲夹乙夹丙」，如「(甲夹乙)夹丙」", forms).unwrap(),
            ("夹", "夹", true)
        );
        assert_eq!(
            lesson("定读「甲 then 乙 ∘ 丙」，如「甲 then （乙 ∘ 丙）」", forms).unwrap(),
            ("then", "∘", false)
        );
        for s in [
            "(乙夹甲)∘丙",
            "甲∘(乙夹丙)",
            "甲夹(乙夹丙)",
            "甲夹(乙∘丁)",
            "((甲夹乙))∘丙",
            "(甲夹乙）∘丙",
            "甲夹乙∘丙",
        ] {
            let line = format!("定读「甲夹乙∘丙」，如「{s}」");
            assert!(lesson(&line, forms).is_err(), "{line}");
        }
        assert!(lesson("定读「甲夹丙∘乙」，如「(甲夹丙)∘乙」", forms).is_err());
    }
}
