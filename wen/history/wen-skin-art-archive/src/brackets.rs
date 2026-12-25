//! Vary only the outer binary cuts. Read each displayed grouping back with
//! the ordinary reader, including its checks on the cost of substitution.
use super::{infix, pattern, proof, rows, Form, Pair, Read, Scope};
use alloc::{format, string::String, vec, vec::Vec};

fn groupings(parts: &[&str], ops: &[&Form]) -> Vec<String> {
    if ops.is_empty() {
        return vec![parts[0].into()];
    }
    let mut all = Vec::new();
    // Each tree has exactly one outermost sign. Try the left fold first.
    for (i, op) in ops.iter().enumerate().rev() {
        let left = groupings(&parts[..=i], &ops[..i]);
        let right = groupings(&parts[i + 1..], &ops[i + 1..]);
        for a in &left {
            for b in &right {
                all.push(format!("({a} {} {b})", op.sign));
            }
        }
    }
    all
}

pub(super) fn ask(scope: &Scope, s: &str, i: usize) -> Read<(String, String, String)> {
    let statement = s
        .trim()
        .strip_suffix("各读同功乎")
        .and_then(|t| t.trim_end().strip_suffix('，'))
        .ok_or("请写「问读曰，凡甲、乙、丙皆为法，甲夹乙夹丙，各读同功乎？」。")?;
    let (slots, body) = super::bind(scope, statement)?;
    if body.starts_with('若') {
        return Err("问读时任取各法。带前提请立律并写推导。".into());
    }
    if body.starts_with('先')
        || body.starts_with("依次行")
        || pattern::outer_positions(body)?.into_iter().any(|p| {
            let t = &body[p..];
            t.starts_with(['、', '之']) || t.starts_with("而后")
        })
    {
        return Err(
            "问读只改中缀记号的断法。请用括号圈起「先…而后…」「依次行…」或含「、」「之」的一法。".into(),
        );
    }
    let chain = infix::chain(body, &scope.forms)?;
    if !(2..=4).contains(&chain.ops.len()) {
        return Err("问读须在括号外连用二至四个中缀记号。请核对记号或分段加括号。".into());
    }

    // Finish *all* readings before reporting even a single counterexample.
    let texts = groupings(&chain.parts, &chain.ops);
    let mut readings = Vec::new();
    for text in &texts {
        let at = |err| format!("读「{text}」时，{err}");
        let term = scope.read(text, &slots).map_err(at)?;
        let word = term.word(scope).map_err(at)?;
        readings.push((term, word));
    }
    let (first, common) = &readings[0];
    let different = readings.iter().position(|(_, word)| word != common);
    let mut detail = format!("共 {} 种读法。", readings.len());
    for (k, text) in texts.iter().enumerate() {
        detail.push_str(&format!("\n第{}读　{text}", k + 1));
        if different.is_some() {
            detail.push_str(&format!("　{}", rows(&readings[k].1, &slots)));
        }
    }
    if let Some(k) = different {
        let pair = Pair::new(scope, first.clone(), readings[k].0.clone(), None)?;
        let (native, title, trace) = super::compare(scope, &slots, &pair, i)?;
        detail.push_str(&format!("\n左取第1读，右取第{}读。\n{trace}", k + 1));
        return Ok((native, title, detail));
    }

    detail.push_str(&format!("\n各读依次施行　{}", rows(common, &slots)));
    let params = super::parameters(&slots);
    let flat = proof::apply(common, "原");
    let mut native = String::new();
    for (k, (term, _)) in readings.iter().enumerate() {
        let actual = term.native(scope, "境", "法", "原");
        native.push_str(&format!(
            "(出 律 藏 律问{i}读{} (理) ({params} [原 : 境]) : ((@ 同 1) 境 {actual} {flat}) := ((@ 同反 1) 境 {flat}))\n",
            k + 1
        ));
    }
    Ok((native, "各读同功".into(), detail))
}
