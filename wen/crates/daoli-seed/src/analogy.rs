//! Cross-Group Analogy Pipeline (`归 ∘ 契 ∘ 属`) for `op = 4`.
//! Searches role-preserving general maps `A -> B` (`|A|, |B| <= 6`),
//! discovering surjective quotients (`归`), bijections (`契`), and strict embeddings (`属`),
//! while auditing `VACUOUS_CONFLICT`, `TEAR_QUOTIENT_KERNEL`, and `TEAR_AMBIENT_SIDECHANNEL`.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::lex::{tokenize, TokenKind};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GroupElem {
    pub id: String,
    pub role: String,
    pub drain: String,
    pub rule_val: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GroupSpec {
    pub size: usize,
    pub rules: Vec<String>,
    pub reserve: String,
    pub drain: String,
    pub inflow: String,
    pub floor: String,
    pub elements: Vec<GroupElem>,
}

impl GroupSpec {
    pub fn from_json(v: &V) -> Self {
        let size = v.get("size").and_then(|x| x.usize().ok()).unwrap_or(1);
        let rules: Vec<String> = v
            .list("rules")
            .iter()
            .filter_map(|x| x.string().map(|s| s.to_string()))
            .collect();
        let reserve = json_num_or_str(v.get("reserve"), "10");
        let drain = json_num_or_str(v.get("drain"), "1");
        let inflow = json_num_or_str(v.get("inflow"), "2");
        let floor = json_num_or_str(v.get("floor"), "0");
        let mut elements = Vec::new();
        for (i, el) in v.list("elements").iter().enumerate() {
            elements.push(GroupElem {
                id: el.str("id").map(|s| s.to_string()).unwrap_or_else(|| format!("e{}", i)),
                role: el.str("role").unwrap_or("vessel").to_string(),
                drain: json_num_or_str(el.get("drain"), &drain),
                rule_val: json_num_or_str(el.get("rule_val"), rules.first().map(|s| s.as_str()).unwrap_or("ok")),
            });
        }
        if elements.is_empty() && size > 0 {
            let cap = size.min(6);
            for i in 0..cap {
                elements.push(GroupElem {
                    id: format!("e{}", i),
                    role: String::from("vessel"),
                    drain: drain.clone(),
                    rule_val: rules.get(i).or_else(|| rules.first()).cloned().unwrap_or_else(|| String::from("ok")),
                });
            }
        }
        Self {
            size,
            rules,
            reserve,
            drain,
            inflow,
            floor,
            elements,
        }
    }
}

fn json_num_or_str(v: Option<&V>, default: &str) -> String {
    match v {
        Some(V::String(s)) => s.clone(),
        Some(V::Number(s)) => s.clone(),
        _ => default.to_string(),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalogyResult {
    pub relation: &'static str,
    pub verdict: &'static str,
    pub nonempty_a: bool,
    pub nonempty_b: bool,
    pub kernel_safe: bool,
    pub equivariant: bool,
    pub ambient_safe: bool,
    pub tear_code: String,
    pub counterexample: BTreeMap<String, String>,
    pub mapping: Vec<(String, String)>,
}

impl AnalogyResult {
    pub fn to_json(&self) -> V {
        let mut ce_obj = BTreeMap::new();
        for (k, v) in &self.counterexample {
            ce_obj.insert(k.clone(), V::String(v.clone()));
        }
        let mut map_obj = BTreeMap::new();
        for (a, b) in &self.mapping {
            map_obj.insert(a.clone(), V::String(b.clone()));
        }
        V::object(&[
            ("ok", V::Bool(true)),
            ("relation", V::from(self.relation)),
            ("verdict", V::from(self.verdict)),
            (
                "report",
                V::object(&[
                    ("nonempty_a", V::Bool(self.nonempty_a)),
                    ("nonempty_b", V::Bool(self.nonempty_b)),
                    ("kernel_safe", V::Bool(self.kernel_safe)),
                    ("equivariant", V::Bool(self.equivariant)),
                    ("ambient_safe", V::Bool(self.ambient_safe)),
                    ("tear_code", V::String(self.tear_code.clone())),
                    ("counterexample", V::Object(ce_obj)),
                    ("mapping", V::Object(map_obj)),
                ]),
            ),
        ])
    }
}

fn is_group_nonempty(g: &GroupSpec) -> bool {
    if g.size == 0 || g.elements.is_empty() {
        return false;
    }
    if g.rules.iter().any(|r| r == "unsat" || r == "⊥" || r == "矛盾") {
        return false;
    }
    if let (Ok(res), Ok(fl)) = (
        BigRat::from_decimal_or_frac(&g.reserve),
        BigRat::from_decimal_or_frac(&g.floor),
    ) {
        if res < fl {
            return false;
        }
    }
    true
}

pub fn run_analogy(a: &GroupSpec, b: &GroupSpec) -> AnalogyResult {
    let ne_a = is_group_nonempty(a);
    let ne_b = is_group_nonempty(b);
    if !ne_a || !ne_b {
        let mut ce = BTreeMap::new();
        ce.insert(
            String::from("reason"),
            String::from("empty_or_unsatisfiable_group"),
        );
        return AnalogyResult {
            relation: "撕裂",
            verdict: "⊥",
            nonempty_a: ne_a,
            nonempty_b: ne_b,
            kernel_safe: false,
            equivariant: false,
            ambient_safe: false,
            tear_code: String::from("VACUOUS_CONFLICT"),
            counterexample: ce,
            mapping: Vec::new(),
        };
    }

    if a.elements.len() > 6 || b.elements.len() > 6 {
        return AnalogyResult {
            relation: "撕裂",
            verdict: "缺",
            nonempty_a: true,
            nonempty_b: true,
            kernel_safe: true,
            equivariant: true,
            ambient_safe: true,
            tear_code: String::from("OUT_OF_DECIDABLE_WINDOW"),
            counterexample: BTreeMap::new(),
            mapping: Vec::new(),
        };
    }

    // Role-preserving general map search A -> B
    let na = a.elements.len();
    let nb = b.elements.len();
    let mut best_map: Option<Vec<usize>> = None;
    let mut cur = vec![0usize; na];
    let mut candidates = 0usize;

    search_role_map(
        0,
        a,
        b,
        &mut cur,
        &mut best_map,
        &mut candidates,
        na > nb,
        na <= nb,
    );

    let map_idx = match best_map {
        Some(m) => m,
        None => {
            let mut ce = BTreeMap::new();
            ce.insert(String::from("reason"), String::from("no_role_preserving_map"));
            return AnalogyResult {
                relation: "撕裂",
                verdict: "⊥",
                nonempty_a: true,
                nonempty_b: true,
                kernel_safe: false,
                equivariant: false,
                ambient_safe: false,
                tear_code: String::from("TEAR_ROLE_MISMATCH"),
                counterexample: ce,
                mapping: Vec::new(),
            };
        }
    };

    let mapping: Vec<(String, String)> = map_idx
        .iter()
        .enumerate()
        .map(|(i, &j)| (a.elements[i].id.clone(), b.elements[j].id.clone()))
        .collect();

    // 1. Audit Quotient Kernel (`归`-safety): if phi(a1) == phi(a2), check rule_val & drain agree
    for i in 0..na {
        for j in (i + 1)..na {
            if map_idx[i] == map_idx[j]
                && (a.elements[i].rule_val != a.elements[j].rule_val
                    || a.elements[i].drain != a.elements[j].drain)
            {
                let mut ce = BTreeMap::new();
                ce.insert(String::from("a1"), a.elements[i].id.clone());
                ce.insert(String::from("a2"), a.elements[j].id.clone());
                return AnalogyResult {
                    relation: "撕裂",
                    verdict: "⊥",
                    nonempty_a: true,
                    nonempty_b: true,
                    kernel_safe: false,
                    equivariant: false,
                    ambient_safe: true,
                    tear_code: String::from("TEAR_QUOTIENT_KERNEL"),
                    counterexample: ce,
                    mapping,
                };
            }
        }
    }

    // 2. Audit Equivariance (`契`) & Shared Inflow/Drain on B (`属`-ambient sidechannel)
    let mut total_b_drain = BigRat::zero();
    for el in &b.elements {
        if let Ok(d) = BigRat::from_decimal_or_frac(&el.drain) {
            if let Ok(sum) = total_b_drain.add(&d) {
                total_b_drain = sum;
            }
        }
    }
    let b_inflow = BigRat::from_decimal_or_frac(&b.inflow).unwrap_or_else(|_| BigRat::zero());
    let mut mapped_set = vec![false; nb];
    for &j in &map_idx {
        mapped_set[j] = true;
    }
    let unmapped_b: Vec<String> = b
        .elements
        .iter()
        .enumerate()
        .filter_map(|(j, el)| if !mapped_set[j] { Some(el.id.clone()) } else { None })
        .collect();

    if total_b_drain > b_inflow {
        let mut ce = BTreeMap::new();
        ce.insert(String::from("total_drain"), total_b_drain.to_display());
        ce.insert(String::from("shared_inflow"), b_inflow.to_display());
        ce.insert(String::from("sidechannel"), unmapped_b.join(","));
        return AnalogyResult {
            relation: "撕裂",
            verdict: "⊥",
            nonempty_a: true,
            nonempty_b: true,
            kernel_safe: true,
            equivariant: true,
            ambient_safe: false,
            tear_code: String::from("TEAR_AMBIENT_SIDECHANNEL"),
            counterexample: ce,
            mapping,
        };
    }

    // Also check individual mapped pair drain vs inflow if single vessel
    if let (Ok(da), Ok(ia)) = (
        BigRat::from_decimal_or_frac(&a.drain),
        BigRat::from_decimal_or_frac(&a.inflow),
    ) {
        if da <= ia && total_b_drain > b_inflow {
            return AnalogyResult {
                relation: "撕裂",
                verdict: "⊥",
                nonempty_a: true,
                nonempty_b: true,
                kernel_safe: true,
                equivariant: true,
                ambient_safe: false,
                tear_code: String::from("TEAR_AMBIENT_SIDECHANNEL"),
                counterexample: BTreeMap::new(),
                mapping,
            };
        }
    }

    let is_inj = {
        let mut seen = vec![false; nb];
        let mut ok = true;
        for &j in &map_idx {
            if seen[j] {
                ok = false;
                break;
            }
            seen[j] = true;
        }
        ok
    };
    let is_surj = mapped_set.iter().all(|&x| x);

    let relation = if is_inj && is_surj {
        "契"
    } else if is_surj && !is_inj {
        "归"
    } else if is_inj && !is_surj {
        "属"
    } else {
        "归"
    };

    AnalogyResult {
        relation,
        verdict: "定",
        nonempty_a: true,
        nonempty_b: true,
        kernel_safe: true,
        equivariant: true,
        ambient_safe: true,
        tear_code: String::new(),
        counterexample: BTreeMap::new(),
        mapping,
    }
}

#[allow(clippy::too_many_arguments)]
fn search_role_map(
    idx: usize,
    a: &GroupSpec,
    b: &GroupSpec,
    cur: &mut [usize],
    best: &mut Option<Vec<usize>>,
    candidates: &mut usize,
    prefer_surj: bool,
    prefer_inj: bool,
) {
    if *candidates >= 1024 {
        return;
    }
    if idx == a.elements.len() {
        *candidates += 1;
        let nb = b.elements.len();
        let mut used = vec![false; nb];
        let mut inj = true;
        for &j in cur.iter() {
            if used[j] {
                inj = false;
            }
            used[j] = true;
        }
        let surj = used.iter().all(|&x| x);
        // Check kernel safety bonus
        let mut kernel_ok = true;
        for i in 0..cur.len() {
            for j in (i + 1)..cur.len() {
                if cur[i] == cur[j] && a.elements[i].rule_val != a.elements[j].rule_val {
                    kernel_ok = false;
                }
            }
        }
        let valid = (!prefer_inj || inj) && (!prefer_surj || surj);
        if valid && kernel_ok {
            *best = Some(cur.to_vec());
        } else if best.is_none() && valid {
            *best = Some(cur.to_vec());
        }
        return;
    }

    let role_a = &a.elements[idx].role;
    for j in 0..b.elements.len() {
        if b.elements[j].role == *role_a || role_a == "vessel" || b.elements[j].role == "vessel" {
            cur[idx] = j;
            search_role_map(
                idx + 1,
                a,
                b,
                cur,
                best,
                candidates,
                prefer_surj,
                prefer_inj,
            );
            if best.is_some() && *candidates > 16 {
                return;
            }
        }
    }
}

fn has_flow_cue(seg: &str) -> bool {
    ["补", "入", "纳", "耗", "出", "发", "初储", "底线"]
        .iter()
        .any(|cue| seg.contains(cue))
}

fn transfer_cutoff(text: &str) -> usize {
    [text.find("以化"), text.find("今以")]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(text.len())
}

fn extract_flow_segments(text: &str) -> Vec<&str> {
    let defs_text = &text[..transfer_cutoff(text)];
    defs_text
        .split(|c| matches!(c, '；' | ';' | '。'))
        .map(str::trim)
        .filter(|seg| !seg.is_empty() && has_flow_cue(seg))
        .collect()
}

pub fn has_two_flow_groups(text: &str) -> bool {
    extract_flow_segments(text).len() >= 2
}

/// Parses Classical Wen two-group comparison into `(GroupSpec, GroupSpec)`,
/// invariant under arbitrary $\alpha$-renaming of open group/vessel names.
pub fn parse_analogy_from_wen(text: &str) -> (GroupSpec, GroupSpec) {
    let segs = extract_flow_segments(text);
    if segs.len() >= 2 {
        let joined_b = segs[1..].join("；");
        return (
            parse_single_group_wen(segs[0], "A"),
            parse_single_group_wen(&joined_b, "B"),
        );
    }

    let toks = tokenize(text);
    let mut group_positions: Vec<usize> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        if t.glyph == "群" {
            group_positions.push(i);
        }
    }
    if group_positions.len() >= 2 {
        // Split at start of second group label (token before second `群`, or second `群` itself)
        let second_q = group_positions[1];
        let cut_tok = if second_q > 0
            && matches!(toks[second_q - 1].kind, TokenKind::Stem(_) | TokenKind::OpenSym(_))
        {
            second_q - 1
        } else {
            second_q
        };
        let byte_cut = toks[cut_tok].byte_start;
        // Stop B parsing before `以化` / `今以` transfer clause if present
        let b_tail = &text[byte_cut..];
        let b_end = transfer_cutoff(b_tail);
        return (
            parse_single_group_wen(&text[..byte_cut], "A"),
            parse_single_group_wen(&b_tail[..b_end], "B"),
        );
    }
    (parse_single_group_wen(text, "A"), parse_single_group_wen("", "B"))
}

pub fn parse_single_group_wen(txt: &str, prefix: &str) -> GroupSpec {
    if txt.trim().is_empty() {
        return GroupSpec {
            size: 0,
            rules: Vec::new(),
            reserve: String::from("0"),
            drain: String::from("0"),
            inflow: String::from("0"),
            floor: String::from("0"),
            elements: Vec::new(),
        };
    }

    let toks = tokenize(txt);
    let mut elements = Vec::new();
    let mut inflow = String::from("2");
    let mut reserve = String::from("10");
    let mut floor = String::from("0");
    let mut drains: Vec<(String, String)> = Vec::new();
    let mut saw_flow_metric = false;

    // Scan numerals after `补` / `共补` / `入` / `纳`, `初储`, `底线`, and `<entity> 耗|出|发 <N>`
    for (i, t) in toks.iter().enumerate() {
        if matches!(t.glyph.as_str(), "补" | "共补" | "步补" | "入" | "纳") {
            if let Some(n) = toks[i + 1..].iter().take(3).find_map(|x| match x.kind {
                TokenKind::Numeral(v) => Some(format!("{}", v)),
                _ => None,
            }) {
                inflow = n;
                saw_flow_metric = true;
            }
        } else if t.glyph == "初储" {
            if let Some(n) = toks[i + 1..].iter().take(3).find_map(|x| match x.kind {
                TokenKind::Numeral(v) => Some(format!("{}", v)),
                _ => None,
            }) {
                reserve = n;
                saw_flow_metric = true;
            }
        } else if t.glyph == "底线" {
            if let Some(n) = toks[i + 1..].iter().take(3).find_map(|x| match x.kind {
                TokenKind::Numeral(v) => Some(format!("{}", v)),
                _ => None,
            }) {
                floor = n;
                saw_flow_metric = true;
            }
        } else if matches!(t.glyph.as_str(), "耗" | "步耗" | "出" | "发") {
            if let Some(n) = toks[i + 1..].iter().take(3).find_map(|x| match x.kind {
                TokenKind::Numeral(v) => Some(format!("{}", v)),
                _ => None,
            }) {
                // Find closest entity before drain verb
                let ent = toks[..i]
                    .iter()
                    .rev()
                    .find_map(|x| match &x.kind {
                        TokenKind::OpenSym(s) => Some(s.clone()),
                        TokenKind::Stem(s) => Some((*s).to_string()),
                        _ => None,
                    })
                    .unwrap_or_else(|| format!("{}_{}", prefix, drains.len()));
                drains.push((ent, n));
                saw_flow_metric = true;
            }
        }
    }

    if drains.is_empty() && !saw_flow_metric {
        return GroupSpec {
            size: 0,
            rules: Vec::new(),
            reserve: String::from("0"),
            drain: String::from("0"),
            inflow: String::from("0"),
            floor: String::from("0"),
            elements: Vec::new(),
        };
    }

    for (idx, (id, dr)) in drains.iter().enumerate() {
        elements.push(GroupElem {
            id: format!("{}_{}", id, idx),
            role: String::from("vessel"),
            drain: dr.clone(),
            rule_val: String::from("viable"),
        });
    }
    let default_drain = drains
        .first()
        .map(|(_, d)| d.clone())
        .unwrap_or_else(|| String::from("1"));
    if elements.is_empty() {
        elements.push(GroupElem {
            id: format!("{}_0", prefix),
            role: String::from("vessel"),
            drain: default_drain.clone(),
            rule_val: String::from("viable"),
        });
    }

    GroupSpec {
        size: elements.len(),
        rules: vec![String::from("viable")],
        reserve,
        drain: default_drain,
        inflow,
        floor,
        elements,
    }
}
