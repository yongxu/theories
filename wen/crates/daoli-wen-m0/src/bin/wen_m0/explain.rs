//! Locations describe the input bytes. Usage and the root come from the admitted unit.

use std::ops::Range;

use daoli_wen_dong::{EntryKind, Split};
use daoli_wen_li::{LiError, Rejection};
use daoli_wen_m0::{hex32_lower, BinderExplanation, ItemExplanation, RealityError};
use daoli_wen_skin::{parse_wenz_with_spans, DeclSpans, Skin, SkinError};
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::CommitError;

use super::cli_parse::{json_str, RenderSkin};

/// The kernel identifies the rejected declaration, not the offending subterm.
pub(crate) fn type_mismatch_hint(src: &str, skin: Skin, error: &RealityError) -> Option<String> {
    let RealityError::Skin(SkinError::Commit {
        unit,
        decl: Some(decl),
        error: CommitError::Law(Rejection {
            item: Some(item),
            error: LiError::TypeMismatch,
        }),
    }) = error else {
        return None;
    };
    let index = usize::from(item.0);
    let (units, spans) = parse_wenz_with_spans(src, skin).ok()?;
    // Unadmitted input can repeat a unit id and declaration name.
    let mut candidates = units.iter().zip(spans).filter_map(|(u, ranges)| {
        if &u.id != unit || &u.decls.get(index)?.name.en != decl {
            return None;
        }
        ranges.into_iter().nth(index)
    });
    let span = candidates.next()?;
    if candidates.next().is_some() {
        return None;
    }
    let line = |pos| src[..pos].bytes().filter(|&c| c == b'\n').count() + 1;
    let name = &src[span.name];
    let mut hint = format!("原文第 {} 行的声明「{name}」中有类型不符。", line(span.decl.start));
    if let Some(value) = span.value {
        hint.push_str(&format!("正文从第 {} 行开始。", line(value.start)));
    }
    hint.push_str("请逐项核对这一步传入的实参与所需前提，再核对结果与声明的类型。");
    Some(hint)
}

pub(crate) struct Source {
    origin: String,
    skin: Skin,
    sha256_hex: String,
    spans: DeclSpans,
}

impl Source {
    /// Called on the same buffer as admission. Global names are unique in either skin.
    pub(crate) fn find(
        src: &str,
        skin: Skin,
        item: &str,
        origin: &str,
    ) -> Result<Option<Self>, String> {
        let (units, spans) = parse_wenz_with_spans(src, skin)
            .map_err(|e| format!("failed to locate {item} in {origin}: {e:?}"))?;
        for (unit, ranges) in units.iter().zip(spans) {
            for (decl, spans) in unit.decls.iter().zip(ranges) {
                if decl.name.is(item) {
                    return Ok(Some(Self {
                        origin: origin.to_owned(),
                        skin,
                        sha256_hex: hex32_lower(&Sha256::digest(src.as_bytes())),
                        spans,
                    }));
                }
            }
        }
        Ok(None)
    }

    fn json(&self) -> String {
        let range = |r: &Range<usize>| format!("[{},{}]", r.start, r.end);
        let s = &self.spans;
        let params = s.params.iter().map(range).collect::<Vec<_>>().join(",");
        let value = s.value.as_ref().map(range).unwrap_or_else(|| "null".into());
        let skin = match self.skin {
            Skin::Zh => "zh",
            Skin::En => "en",
        };
        format!(
            r#"{{"origin":{},"skin":"{skin}","sha256_hex":"{}","offsets":"utf8_bytes_half_open","declaration":{},"name":{},"params":[{params}],"ty":{},"value":{value}}}"#,
            json_str(&self.origin), self.sha256_hex, range(&s.decl), range(&s.name), range(&s.ty)
        )
    }
}

fn split_mode(exp: &ItemExplanation) -> &'static str {
    match exp.split {
        Some(Split::At(_)) => "explicit",
        Some(Split::Maximal) => "maximal",
        None => "inductive_skipped",
    }
}

fn indices(items: &[usize]) -> String {
    items.iter().map(usize::to_string).collect::<Vec<_>>().join(",")
}

fn json_binder(b: &BinderExplanation) -> String {
    let name = b.name.as_deref().map(json_str).unwrap_or_else(|| "null".into());
    let kind = match b.kind {
        EntryKind::Data => "data",
        EntryKind::Hypothesis => "hypothesis",
        EntryKind::Undecided => "undecided",
    };
    let count = b.body_occurrences.map(|n| n.to_string()).unwrap_or_else(|| "null".into());
    format!(
        r#"{{"index":{},"name":{name},"kind":"{kind}","in_types":[{}],"in_conclusion":{},"body_occurrences":{count}}}"#,
        b.index, indices(&b.in_types), b.in_conclusion
    )
}

pub(crate) fn json_fields(exp: &ItemExplanation, source: &Source) -> String {
    let binders = exp.binders.iter().map(json_binder).collect::<Vec<_>>().join(",");
    format!(
        r#""unused_binders":[{}],"unused_binders_legacy":true,"uncited_binders":[{}],"unknown_body_binders":[{}],"root_hex":"{}","split_mode":"{}","split":{},"binders":[{binders}],"source":{}"#,
        indices(&exp.unused_binders), indices(&exp.uncited_binders()), indices(&exp.unknown_body_binders()),
        hex32_lower(&exp.root.0), split_mode(exp), exp.telescope_len, source.json()
    )
}

pub(crate) fn print_identity(exp: &ItemExplanation, source: &Source) {
    println!("unused_binders={:?}", exp.unused_binders);
    println!("unused_binders_legacy=true");
    println!("uncited_binders={:?}", exp.uncited_binders());
    println!("unknown_body_binders={:?}", exp.unknown_body_binders());
    println!("root_hex={}", hex32_lower(&exp.root.0));
    println!("split_mode={}", split_mode(exp));
    println!("split={}", exp.telescope_len);
    println!("source={}", source.json());
}

pub(crate) fn print_reading(exp: &ItemExplanation, source: &Source, render: RenderSkin) {
    let unknown = exp.binders.iter().any(|b| b.body_occurrences.is_none());
    let declared = source.spans.params.len();
    if render == RenderSkin::En {
        if exp.split.is_none() {
            println!("Inductive declaration. The default reading skips this check.");
            return;
        }
        println!("The first {} entries are in scope. Positions start at zero.", exp.telescope_len);
        if exp.telescope_len != declared {
            println!("To use the original parameter list, specify --split {declared}.");
        }
        if unknown {
            println!("Legacy unused_binders may include unknowns. Only uncited_binders have been checked for non-use.");
        }
        for b in &exp.binders {
            let count = b.body_occurrences.map(|n| n.to_string()).unwrap_or_else(|| "unknown".into());
            println!(
                "[{}] {}  in_types={:?} in_conclusion={} body_occurrences={count}",
                b.index, b.name.as_deref().unwrap_or("(unnamed)"), b.in_types, b.in_conclusion
            );
        }
        println!("Occurrences in the checked term do not establish logical necessity.");
        return;
    }
    match exp.split {
        Some(Split::At(n)) => println!("按指定范围把前 {n} 项列为前提，余下部分归入结论。"),
        Some(Split::Maximal) => println!("默认把开头可展开的 {} 项全列为前提。", exp.telescope_len),
        None => {
            println!("这是归纳类型，默认跳过前提检查。");
            return;
        }
    }
    if exp.telescope_len > declared {
        println!("原文列了 {declared} 项，另从结论开头读出了 {} 项。按原文分界可用 --split {declared}。", exp.telescope_len - declared);
    } else if exp.telescope_len < declared {
        println!("正文按切分后的项计数，包含余下参数的类型标注。按原文分界可用 --split {declared}。");
    }
    if source.spans.value.is_none() {
        println!("这项只作假定，没有可检查的正文。");
    }
    if unknown {
        println!("旧字段 unused_binders 可能包含无法判断的项。后项类型、结论和正文都未引用的项见 uncited_binders。");
    }
    for b in &exp.binders {
        let name = b.name.as_deref().unwrap_or("（无顶层参数名）");
        let mut notes = Vec::new();
        if !b.in_types.is_empty() {
            let later = b.in_types
                .iter()
                .map(|&i| format!("[{i}]{}", exp.binders[i].name.as_deref().unwrap_or("")))
                .collect::<Vec<_>>()
                .join("、");
            notes.push(format!("{later} 的类型引用了它"));
        }
        if b.in_conclusion {
            notes.push("结论中出现".into());
        }
        notes.push(match b.body_occurrences {
            Some(0) if notes.is_empty() => "本次未见引用".into(),
            Some(n) => format!("正文中出现 {n} 次"),
            None => "没有对应的显式绑定，无法判断正文是否引用".into(),
        });
        println!("[{}] {name}　{}", b.index, notes.join("，"));
    }
    println!("编号从 0 开始。这里只列出本次引用，不能据此断定结论必须依赖哪一项。");
}
