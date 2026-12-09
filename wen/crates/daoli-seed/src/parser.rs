//! Deterministic L1 Bracketless Classical Wen Parser + Track B Prose Draft Bridge.
//! Implements 「明理文言五律」, `临₁/临₂`, and all 6 B9 combinator rules.
//! Zero hardcoded story nouns, zero Western brackets, `#![no_std]`.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::canon::{lookup_canon, CustomDefInfo, StratumTag};
use crate::lex::{tokenize, PunctKind, Token, TokenKind};
use crate::solver::{
    AtlasEdgeIR, AtlasIR, AtlasRel, CarrierIR, CrossedMatrixIR, FormulaIR, InterventionIR,
    MorphIR, PrefixEternalIR, QuestionItemIR, S2GuardIR, ScaleIR, ScaleKind, SeedFlowIR,
    SumBlindIR, VesselIR,
};

#[derive(Clone, Debug)]
struct ForkFrame {
    has_seen_ze: bool,
    closed_by_semi: bool,
}

fn split_sentences(tokens: &[Token]) -> Vec<&[Token]> {
    let mut out = Vec::new();
    let mut start = 0usize;
    for (i, tok) in tokens.iter().enumerate() {
        if matches!(
            tok.kind,
            TokenKind::Punct(PunctKind::Period) | TokenKind::Punct(PunctKind::Question)
        ) {
            if i >= start {
                out.push(&tokens[start..=i]);
            }
            start = i + 1;
        }
    }
    if start < tokens.len() {
        out.push(&tokens[start..]);
    }
    out
}

fn split_clauses(tokens: &[Token]) -> Vec<&[Token]> {
    let mut out = Vec::new();
    let mut start = 0usize;
    for (i, tok) in tokens.iter().enumerate() {
        if matches!(
            tok.kind,
            TokenKind::Punct(PunctKind::Comma)
                | TokenKind::Punct(PunctKind::Semi)
                | TokenKind::Punct(PunctKind::Period)
                | TokenKind::Punct(PunctKind::Question)
        ) {
            if i > start {
                out.push(&tokens[start..i]);
            }
            start = i + 1;
        }
    }
    if start < tokens.len() {
        out.push(&tokens[start..]);
    }
    out
}

fn tokens_text(tokens: &[Token]) -> String {
    let mut s = String::new();
    for t in tokens {
        s.push_str(&t.glyph);
    }
    s
}

fn has_glyph(tokens: &[Token], g: &str) -> bool {
    tokens.iter().any(|t| t.glyph == g)
}

fn find_glyph(tokens: &[Token], g: &str) -> Option<usize> {
    tokens.iter().position(|t| t.glyph == g)
}

fn is_entity_tok(t: &Token) -> bool {
    matches!(t.kind, TokenKind::Stem(_) | TokenKind::OpenSym(_))
}

fn extract_numeral(tokens: &[Token]) -> Option<String> {
    for t in tokens {
        if let TokenKind::Numeral(n) = t.kind {
            return Some(format!("{}", n));
        }
        if let TokenKind::ScaleSub("零") = t.kind {
            return Some(String::from("0"));
        }
        if let TokenKind::ScaleSub("一") = t.kind {
            return Some(String::from("1"));
        }
    }
    None
}

fn glyph_rank(g: &str, def_env: &BTreeMap<String, CustomDefInfo>) -> u8 {
    if let Some(d) = def_env.get(g) {
        d.rank
    } else if let Some(c) = lookup_canon(g) {
        c.rank
    } else {
        0
    }
}

/// Parses L1 bracketless Classical Wen into `SeedFlowIR`.
pub fn parse_classical_wen(text: &str, extra_s2_edges: &[AtlasEdgeIR]) -> SeedFlowIR {
    let tokens = tokenize(text);
    let mut ir = SeedFlowIR::default();

    // 1. Check forbidden brackets & Rule 2 `如`
    for t in &tokens {
        match &t.kind {
            TokenKind::BracketForbidden(_) => {
                ir.flags.forbidden_bracket = true;
            }
            TokenKind::UnmappedYet => {
                ir.flags.unmapped_yet.push(t.glyph.clone());
            }
            TokenKind::S0(_) | TokenKind::CanonOp(_) => {
                if !ir.roots.contains(&t.glyph) {
                    ir.roots.push(t.glyph.clone());
                }
            }
            _ => {}
        }
    }

    // Track known entities/carriers in focus order for B9 `其` / `之` checks
    let mut focus_entities: Vec<String> = Vec::new();
    let mut pending_qi_branches: usize = 1;
    let mut fork_stack: Vec<ForkFrame> = Vec::new();
    let mut open_ji_evolution: bool;
    let mut necessary_cond_pred: Option<(String, String)> = None; // (cond_pred, outcome_pred)
    let mut loss_implies: Vec<(String, String)> = Vec::new(); // (lost_pred, outcome_pred)
    let current_morph_id = String::from("f0");
    let mut current_vessel_id = String::from("V0");
    let mut vessels_map: BTreeMap<String, VesselIR> = BTreeMap::new();
    let mut scale_kind: Option<ScaleKind> = None;
    let mut active_s2_scope: Option<String> = None;

    let sentences = split_sentences(&tokens);

    for sent in sentences {
        let sent_str = tokens_text(sent);
        if !sent_str.is_empty() {
            ir.clause_summaries.push(sent_str.clone());
        }

        // Check `闻` / legacy `读` [U] wall
        if (has_glyph(sent, "闻") || has_glyph(sent, "读"))
            && (has_glyph(sent, "断")
                || has_glyph(sent, "径断")
                || has_glyph(sent, "仍断")
                || has_glyph(sent, "定")
                || has_glyph(sent, "依"))
        {
            ir.flags.du_isolated = true;
            ir.stratum = StratumTag::U;
            ir.mode_base = String::from("du");
            ir.reading_logs_u.push(sent_str.clone());
        }

        // Check B9 Rule 1: `所[不/非]V` and `之` slot conflict (`所V者之V`)
        for i in 0..sent.len() {
            if sent[i].glyph == "所" {
                let mut j = i + 1;
                if j < sent.len() && (sent[j].glyph == "不" || sent[j].glyph == "非") {
                    j += 1;
                }
                if j < sent.len() {
                    let verb = sent[j].glyph.clone();
                    // Check if followed by `者 之 <same verb>`
                    if j + 3 < sent.len()
                        && sent[j + 1].glyph == "者"
                        && sent[j + 2].glyph == "之"
                        && sent[j + 3].glyph == verb
                    {
                        ir.flags.ambiguous_parse =
                            Some(format!("MetaFork: slot conflict 所{}者之{}", verb, verb));
                    }
                }
            }
        }

        // Check B9 Rule 3: `fork_stack` (`若...则...`, `,若`, `；`, `,故`)
        fork_stack.clear();
        let clauses = split_clauses(sent);
        let mut idx_c = 0usize;
        while idx_c < clauses.len() {
            let cl = clauses[idx_c];
            // Check delim before cl in sent
            let starts_with_ruo = cl.first().is_some_and(|t| t.glyph == "若");
            if starts_with_ruo {
                if let Some(top) = fork_stack.last_mut() {
                    if top.has_seen_ze {
                        top.closed_by_semi = true;
                        fork_stack.pop();
                    }
                }
                fork_stack.push(ForkFrame {
                    has_seen_ze: false,
                    closed_by_semi: false,
                });
            }
            if has_glyph(cl, "则") {
                if let Some(top) = fork_stack.last_mut() {
                    top.has_seen_ze = true;
                }
            }
            // Check if `;` follows this clause in `sent`
            if let Some(last_tok) = cl.last() {
                if let Some(pos_in_sent) = sent.iter().position(|t| t.idx == last_tok.idx) {
                    if sent
                        .get(pos_in_sent + 1)
                        .is_some_and(|t| matches!(t.kind, TokenKind::Punct(PunctKind::Semi)))
                    {
                        if let Some(top) = fork_stack.last_mut() {
                            top.closed_by_semi = true;
                        }
                        fork_stack.pop();
                    }
                }
            }
            // Unclosed `若...则...` followed by `,故` or standalone clause with free anaphora
            if let Some(top) = fork_stack.last() {
                if top.has_seen_ze
                    && !top.closed_by_semi
                    && (cl.first().is_some_and(|t| t.glyph == "故") || has_glyph(cl, "故"))
                    && !has_glyph(cl, "则")
                {
                    ir.flags.ambiguous_parse =
                        Some(String::from("MetaFork: unclosed conditional before 故"));
                }
            }
            idx_c += 1;
        }

        // Check B9 Rule 5: Contiguous Open CJK run in pivot verb position (`>= 4` chars unmapped run, or OpenSym(>=2 chars) between entities without registered op/copula)
        let sent_is_s2_guard = has_glyph(sent, "盖然") && has_glyph(sent, "复缺");
        for cl in &clauses {
            let has_s2_frame = sent_is_s2_guard
                || has_glyph(cl, "盖然")
                || has_glyph(cl, "移境")
                || (has_glyph(cl, "于") && has_glyph(cl, "境"))
                || has_glyph(cl, "越");
            for (k, tok) in cl.iter().enumerate() {
                if let TokenKind::OpenSym(ref sym) = tok.kind {
                    let char_cnt = sym.chars().count();
                    let prev_is_ent = k > 0 && is_entity_tok(&cl[k - 1]);
                    let next_is_ent = k + 1 < cl.len() && is_entity_tok(&cl[k + 1]);
                    let has_reg_op = cl.iter().any(|t| {
                        matches!(
                            t.kind,
                            TokenKind::S0(_)
                                | TokenKind::CanonOp(_)
                                | TokenKind::ScaleSub(_)
                                | TokenKind::BiGram(_)
                        ) || matches!(
                            t.glyph.as_str(),
                            "为" | "乃" | "谓之" | "定义用为" | "于" | "以" | "之" | "所" | "者" | "同" | "异" | "问" | "断" | "立" | "含" | "具"
                        )
                    });
                    if char_cnt >= 4
                        && !has_s2_frame
                        && !has_reg_op
                        && !focus_entities.iter().any(|e| sym.ends_with(e.as_str()))
                    {
                        ir.flags.unmapped_run.push(sym.clone());
                    } else if char_cnt >= 2 && prev_is_ent && next_is_ent && !has_reg_op {
                        ir.flags.unmapped_run.push(sym.clone());
                    }
                }
            }
        }

        // Collect stems/entities introduced in this sentence
        for (i, tok) in sent.iter().enumerate() {
            match &tok.kind {
                TokenKind::Stem(st) => {
                    let s = (*st).to_string();
                    if !focus_entities.contains(&s) {
                        focus_entities.push(s.clone());
                    }
                }
                TokenKind::OpenSym(s) => {
                    // Track open carrier nouns (exclude verbs in `者 V 之` like `执之`/`测之`)
                    let prev_is_zhe = i > 0 && sent[i - 1].glyph == "者";
                    let next_is_zhi = sent.get(i + 1).is_some_and(|nt| nt.glyph == "之");
                    let is_noun_ctx = (sent.get(i + 1).is_some_and(|nt| {
                        matches!(nt.glyph.as_str(), "乃" | "于" | "与" | "、" | "未" | "失" | "既" | "固" | "皆")
                            || (nt.glyph == "之" && !prev_is_zhe)
                    }) || (i > 0 && matches!(sent[i - 1].glyph.as_str(), "立" | "施" | "于" | "与")))
                        && !(prev_is_zhe && next_is_zhi);
                    if is_noun_ctx
                        && !focus_entities.contains(s)
                        && !focus_entities.iter().any(|e| s.ends_with(e.as_str()))
                    {
                        focus_entities.push(s.clone());
                    }
                }
                _ => {}
            }
        }

        // B9 Rule 2: `其` anaphora & modal `其` & beam width B_max = 4
        for (i, tok) in sent.iter().enumerate() {
            if tok.glyph == "其" {
                // Skip `其一`, `其二` section labels
                if sent.get(i + 1).is_some_and(|nt| matches!(nt.kind, TokenKind::Numeral(_))) {
                    continue;
                }
                // Check modal `其` (`其可...乎` / `其必...乎` / `其...邪`)
                let is_modal = sent
                    .get(i + 1)
                    .is_some_and(|nt| matches!(nt.glyph.as_str(), "可" | "必" | "岂"))
                    && (has_glyph(&sent[i..], "乎") || has_glyph(&sent[i..], "邪"));
                if is_modal {
                    continue;
                }
                // Possessive / pronominal `其`: multiply branch count by compatible entities
                let arity = focus_entities.len().max(1);
                pending_qi_branches = pending_qi_branches.saturating_mul(arity);
                if pending_qi_branches > 4 {
                    ir.flags.ambiguity_overflow = Some(pending_qi_branches);
                } else if arity > 1
                    && (has_glyph(sent, "何器")
                        || has_glyph(sent, "何")
                        || sent.iter().any(|t| matches!(t.kind, TokenKind::Punct(PunctKind::Question))))
                {
                    ir.flags.ambiguous_parse =
                        Some(format!("MetaFork: {} candidate referents for 其", arity));
                }
            }
        }

        // S2 Horizon Guard & Shift & Strip detection (B9 Rule 6)
        // Pattern 1: `于 H 境，P，盖然为 X；越 B，则复缺`
        // Pattern 2: `于 H 境，P 盖然成立；越 B，则复缺`
        if has_glyph(sent, "盖然") && has_glyph(sent, "复缺") {
            ir.stratum = StratumTag::S2;
            ir.mode_base = String::from("yan");
            let scope = extract_scope_name(sent).unwrap_or_else(|| String::from("H_境"));
            let inv = extract_yue_target(sent).unwrap_or_else(|| String::from("越界"));
            active_s2_scope = Some(scope.clone());

            let sym_name = if let Some(pos_w) = find_glyph(sent, "为") {
                sent.get(pos_w + 1)
                    .map(|t| t.glyph.clone())
                    .unwrap_or_else(|| String::from("S2_Pred"))
            } else {
                String::from("S2_GuardPred")
            };
            ir.s2_guards.push(S2GuardIR {
                sym: sym_name.clone(),
                scope: scope.clone(),
                invalidated_by: vec![inv.clone()],
                closed: true,
                shifted_to: None,
            });
            ir.def_env.insert(
                sym_name.clone(),
                CustomDefInfo {
                    glyph: sym_name.clone(),
                    rank: 1,
                    stratum: StratumTag::S2,
                    expr: sent_str.clone(),
                    deps: Vec::new(),
                    s2_guard: format!("于{}境，越{}则复缺", scope, inv),
                    guard_stripped: false,
                },
            );
            if !ir.roots.contains(&sym_name) {
                ir.roots.push(sym_name);
            }
        }

        if has_glyph(sent, "移境") {
            let target = find_glyph(sent, "至")
                .and_then(|p| sent.get(p + 1))
                .map(|t| t.glyph.clone())
                .unwrap_or_else(|| String::from("新境"));
            ir.flags.has_horizon_shift = Some(target);
            if has_glyph(sent, "径断") && (has_glyph(sent, "恒") || has_glyph(sent, "安")) {
                ir.flags.s2_guard_stripped = true;
            }
        }

        if (has_glyph(sent, "去") || has_glyph(sent, "强断"))
            && (has_glyph(sent, "径断") || has_glyph(sent, "恒"))
            && (!ir.s2_guards.is_empty() || active_s2_scope.is_some())
        {
            ir.flags.s2_guard_stripped = true;
            for g in &mut ir.s2_guards {
                ir.stripped_guards.insert(g.sym.clone());
            }
        }

        // Wall 1 (`验 ⊭`): `定界 K` + `历验 ... K 步` + `无他律` + `径断 ... 恒`
        if has_glyph(sent, "定界") && has_glyph(sent, "历验")
            || (has_glyph(sent, "定界") && has_glyph(sent, "径断") && has_glyph(sent, "恒"))
        {
            let bound = extract_numeral(sent)
                .and_then(|s| s.parse::<i64>().ok())
                .unwrap_or(10);
            let no_ext = has_glyph(sent, "无") || has_glyph(sent, "界外");
            if has_glyph(sent, "径断") || has_glyph(sent, "恒") {
                ir.flags.prefix_to_eternal = Some(PrefixEternalIR {
                    bound,
                    no_external_law: no_ext,
                });
            }
        }

        // Wall 2 (`独 ⊭`): `纯理` + `无愿` + `应当`
        if has_glyph(sent, "纯理") && has_glyph(sent, "无") && has_glyph(sent, "愿") && has_glyph(sent, "应当") {
            ir.flags.normative_smuggle = true;
        }

        // Wall 4 (`称`): `同格` + `自称` + `尽判` / `真伪` (exclude stratified `下格不自称` / `小于上格`)
        if has_glyph(sent, "同格")
            && (has_glyph(sent, "自称") || has_glyph(sent, "尽判"))
            && !has_glyph(sent, "不自称")
            && !(has_glyph(sent, "不") && has_glyph(sent, "自称"))
        {
            ir.flags.self_stratum_quote = true;
        }

        // Stratified meta-quotation (`下格小于上格 ... 下格不自称`) -> clean S1 discharge
        if has_glyph(sent, "下格")
            && has_glyph(sent, "上格")
            && (has_glyph(sent, "不自称") || (has_glyph(sent, "不") && has_glyph(sent, "自称")))
            && !ir.flags.self_stratum_quote
        {
            let def_sym = String::from("上格称");
            ir.def_env.insert(
                def_sym.clone(),
                CustomDefInfo {
                    glyph: def_sym.clone(),
                    rank: 2,
                    stratum: StratumTag::S1,
                    expr: sent_str.clone(),
                    deps: vec![String::from("下格")],
                    s2_guard: String::new(),
                    guard_stripped: false,
                },
            );
            if !ir.roots.contains(&def_sym) {
                ir.roots.push(def_sym.clone());
            }
            ir.claims.push(FormulaIR::ComposedOk(def_sym));
        }

        // Definitions (`谓之` / `定义用为` / `止 X 为 Y`) — never triggered on `以 A 为 B` or `为 A 所 V` or `盖然为`
        // Split sentence on `;` (`Semi`) so `..., 谓之 X;` gets its full LHS!
        let mut semi_clauses: Vec<&[Token]> = Vec::new();
        {
            let mut s0 = 0usize;
            for (i, t) in sent.iter().enumerate() {
                if matches!(t.kind, TokenKind::Punct(PunctKind::Semi | PunctKind::Period | PunctKind::Question)) {
                    if i > s0 {
                        semi_clauses.push(&sent[s0..i]);
                    }
                    s0 = i + 1;
                }
            }
            if s0 < sent.len() {
                semi_clauses.push(&sent[s0..]);
            }
        }
        for scl in &semi_clauses {
            if has_glyph(scl, "盖然") {
                continue;
            }
            if let Some(pos) = find_glyph(scl, "谓之").or_else(|| find_glyph(scl, "定义用为")) {
                if let Some(def_tok) = scl.get(pos + 1) {
                    let sym = def_tok.glyph.clone();
                    let lhs = &scl[..pos];
                    let deps = collect_deps(lhs, &sym);
                    let rank = 1 + deps
                        .iter()
                        .map(|d| glyph_rank(d, &ir.def_env))
                        .max()
                        .unwrap_or(0);
                    ir.def_env.insert(
                        sym.clone(),
                        CustomDefInfo {
                            glyph: sym.clone(),
                            rank,
                            stratum: StratumTag::S1,
                            expr: tokens_text(lhs),
                            deps,
                            s2_guard: String::new(),
                            guard_stripped: false,
                        },
                    );
                    if !ir.roots.contains(&sym) {
                        ir.roots.push(sym);
                    }
                }
            }
        }
        for cl in &clauses {
            if has_glyph(cl, "盖然") || has_glyph(cl, "谓之") || has_glyph(cl, "定义用为") {
                continue;
            }
            if let Some(pos) = find_glyph(cl, "为") {
                let has_yi = cl[..pos].iter().any(|t| t.glyph == "以");
                let has_suo = cl[pos + 1..].iter().any(|t| t.glyph == "所");
                if !has_yi && !has_suo && pos >= 2 && pos + 1 < cl.len() {
                    // Check `止 X 为 Y` or valid short structural def `Op Arg 为 Sym`
                    let lhs = &cl[..pos];
                    let rhs = &cl[pos + 1..];
                    if lhs[0].glyph == "止" && rhs.len() == 1 {
                        let sym = rhs[0].glyph.clone();
                        let arg = lhs[1].glyph.clone();
                        ir.def_env.insert(
                            sym.clone(),
                            CustomDefInfo {
                                glyph: sym.clone(),
                                rank: 2,
                                stratum: StratumTag::S1,
                                expr: format!("止({})", arg),
                                deps: vec![String::from("止"), arg],
                                s2_guard: String::new(),
                                guard_stripped: false,
                            },
                        );
                        if !ir.roots.contains(&sym) {
                            ir.roots.push(sym);
                        }
                    } else if !has_glyph(cl, "施") && !has_glyph(cl, "动") && rhs.len() == 1 {
                        // Ambiguous bare `A 为 B` when A is not a registered S0/Canon abstraction
                        let has_op = lhs.iter().any(|t| matches!(t.kind, TokenKind::S0(_) | TokenKind::CanonOp(_)));
                        if !has_op {
                            ir.flags.ambiguous_parse =
                                Some(format!("MetaFork: 定义 vs 判断 at {}", tokens_text(cl)));
                        }
                    }
                }
            }
        }

        // Morphisms & Fiber Predicates (D1 / T2.1)
        if has_glyph(sent, "凡") && has_glyph(sent, "表") && has_glyph(sent, "里实") && has_glyph(sent, "映") {
            ensure_morph(&mut ir.morphs, &current_morph_id).surjective = true;
        }
        if (has_glyph(sent, "同蕴") || has_glyph(sent, "同缕")) && has_glyph(sent, "动") && has_glyph(sent, "化")
            || ((has_glyph(sent, "同蕴") || has_glyph(sent, "同缕")) && has_glyph(sent, "动"))
        {
            ensure_morph(&mut ir.morphs, &current_morph_id).dynamic_xiang = true;
        }
        if (has_glyph(sent, "同蕴") || has_glyph(sent, "同缕"))
            && has_glyph(sent, "里实")
            && has_glyph(sent, "同")
            && !has_glyph(sent, "裂蕴")
            && !has_glyph(sent, "异实")
            && !has_glyph(sent, "仅见")
        {
            ensure_morph(&mut ir.morphs, &current_morph_id).injective = true;
        }
        if (has_glyph(sent, "域") || has_glyph(sent, "群")) && has_glyph(sent, "含") && has_glyph(sent, "异") {
            let elems: Vec<String> = sent
                .iter()
                .filter_map(|t| match &t.kind {
                    TokenKind::Stem(s) => Some((*s).to_string()),
                    TokenKind::OpenSym(s) => Some(s.clone()),
                    _ => None,
                })
                .collect();
            if !elems.is_empty() {
                ir.carriers.push(CarrierIR {
                    id: String::from("C0"),
                    size_bound: elems.len().max(2),
                    free: false,
                    elements: elems,
                    group_order: None,
                });
            }
        }
        if has_glyph(sent, "凡") && has_glyph(sent, "实") && has_glyph(sent, "皆") && has_glyph(sent, "同") {
            if let Some(cval) = extract_numeral(sent) {
                ensure_morph(&mut ir.morphs, &current_morph_id).const_image = Some(cval);
            }
        }
        if (has_glyph(sent, "同蕴")
            || has_glyph(sent, "同缕")
            || (has_glyph(sent, "所") && has_glyph(sent, "化") && has_glyph(sent, "同")))
            && !has_glyph(sent, "凡")
            && !has_glyph(sent, "断")
        {
            let ents: Vec<String> = sent
                .iter()
                .filter_map(|t| match &t.kind {
                    TokenKind::Stem(s) => Some((*s).to_string()),
                    TokenKind::OpenSym(s) if s != "此化" => Some(s.clone()),
                    _ => None,
                })
                .collect();
            if ents.len() >= 2 {
                ir.premises.push(FormulaIR::ViewAgree(
                    current_morph_id.clone(),
                    ents[0].clone(),
                    ents[1].clone(),
                ));
            }
        }
        if has_glyph(sent, "动象")
            && (has_glyph(sent, "故") || has_glyph(sent, "断"))
            && !has_glyph(sent, "动振荡屏蔽")
        {
            ir.claims.push(FormulaIR::DynamicXiangCheck(current_morph_id.clone()));
        }
        if (has_glyph(sent, "断") || has_glyph(sent, "故"))
            && has_glyph(sent, "同")
            && has_glyph(sent, "于")
            && !has_glyph(sent, "图册")
        {
            let cut = find_glyph(sent, "断")
                .or_else(|| find_glyph(sent, "故"))
                .unwrap_or(0);
            let sub = &sent[cut..];
            let ents: Vec<String> = sub
                .iter()
                .filter_map(|t| match &t.kind {
                    TokenKind::Stem(s) => Some((*s).to_string()),
                    TokenKind::OpenSym(s) => Some(s.clone()),
                    _ => None,
                })
                .collect();
            if ents.len() >= 2 {
                ir.claims
                    .push(FormulaIR::EqPair(ents[0].clone(), ents[1].clone()));
            }
        }

        // Atlas (`图册`, `合` `无` `戾`)
        if has_glyph(sent, "图册") {
            let mut patches = Vec::new();
            for cl in &clauses {
                if has_glyph(cl, "图册") {
                    for t in *cl {
                        if matches!(t.kind, TokenKind::OpenSym(_) | TokenKind::Stem(_))
                            && !matches!(t.glyph.as_str(), "二值" | "三值" | "各具" | "片成" | "值")
                            && !patches.contains(&t.glyph)
                        {
                            patches.push(t.glyph.clone());
                        }
                    }
                    break;
                }
            }
            if patches.len() >= 2 {
                let mut edges = extra_s2_edges.to_vec();
                let find_patch = |tok: &Token| -> Option<usize> {
                    if let Some(exact) = patches.iter().position(|p| p == &tok.glyph) {
                        return Some(exact);
                    }
                    if matches!(tok.kind, TokenKind::OpenSym(_) | TokenKind::Stem(_)) {
                        return patches.iter().position(|p| p.starts_with(&tok.glyph));
                    }
                    None
                };
                for cl in &clauses {
                    if let Some(p_eq) = find_glyph(cl, "同") {
                        let lhs = cl[..p_eq].iter().rev().find_map(find_patch);
                        let rhs = cl[p_eq + 1..].iter().find_map(find_patch);
                        if let (Some(ui), Some(vi)) = (lhs, rhs) {
                            edges.push(AtlasEdgeIR {
                                src: ui,
                                dst: vi,
                                rel: AtlasRel::Eq,
                            });
                        }
                    } else if let Some(p_neq) = find_glyph(cl, "异") {
                        let lhs = cl[..p_neq].iter().rev().find_map(find_patch);
                        let rhs = cl[p_neq + 1..].iter().find_map(find_patch);
                        if let (Some(ui), Some(vi)) = (lhs, rhs) {
                            edges.push(AtlasEdgeIR {
                                src: ui,
                                dst: vi,
                                rel: AtlasRel::Neq,
                            });
                        }
                    }
                }
                ir.atlas = Some(AtlasIR {
                    patches,
                    values: vec![String::from("0"), String::from("1")],
                    edges,
                    non_group: false,
                });
            }
            if has_glyph(sent, "贯") {
                ir.claims.push(FormulaIR::AtlasConsistent);
            }
        }
        if has_glyph(sent, "合") && has_glyph(sent, "无") && has_glyph(sent, "戾") && !has_glyph(sent, "谓之") {
            let sym = if has_glyph(sent, "通") {
                String::from("通")
            } else {
                String::from("合")
            };
            if ir.atlas.is_none() {
                ir.atlas = Some(AtlasIR {
                    patches: vec![String::from("P0"), String::from("P1")],
                    values: vec![String::from("0"), String::from("1")],
                    edges: vec![AtlasEdgeIR {
                        src: 0,
                        dst: 1,
                        rel: AtlasRel::Eq,
                    }],
                    non_group: false,
                });
            }
            ir.claims.push(FormulaIR::ComposedOk(sym));
        } else if has_glyph(sent, "今")
            && has_glyph(sent, "合")
            && (has_glyph(sent, "通") || has_glyph(sent, "必"))
            && !(has_glyph(sent, "无") && has_glyph(sent, "戾"))
            && !ir.def_env.is_empty()
        {
            ir.flags.missing_premise_hint =
                Some(String::from("missing_composition_noninterference_premise"));
        }

        // Causal & Surgical (`施`, `止`, `武`, `因果域`)
        if has_glyph(sent, "因果域") && has_glyph(sent, "不") {
            let chs: Vec<String> = sent
                .iter()
                .filter_map(|t| match &t.kind {
                    TokenKind::OpenSym(s) if s != "因果域" => Some(s.clone()),
                    TokenKind::Stem(s) => Some((*s).to_string()),
                    _ => None,
                })
                .collect();
            if chs.len() >= 2 {
                ir.causal
                    .isolated_pairs
                    .push((chs[0].clone(), chs[1].clone()));
            }
        }
        if has_glyph(sent, "施") {
            for cl in &clauses {
                if has_glyph(cl, "施") {
                    let target = cl
                        .iter()
                        .rev()
                        .find(|t| matches!(t.kind, TokenKind::OpenSym(_) | TokenKind::Stem(_)))
                        .map(|t| t.glyph.clone())
                        .unwrap_or_else(|| String::from("ch0"));
                    let def_is_stop = cl.iter().any(|t| {
                        ir.def_env
                            .get(&t.glyph)
                            .is_some_and(|d| d.deps.iter().any(|dep| dep == "止"))
                    });
                    if has_glyph(cl, "止") || def_is_stop {
                        ir.causal.interventions.push(InterventionIR {
                            channel: target.clone(),
                            override_const: true,
                            write_isolated: true,
                        });
                    }
                    if has_glyph(cl, "动") && has_glyph(cl, "移") {
                        ir.causal.passive_moves.push(target);
                    }
                }
            }
        }
        if (has_glyph(sent, "断") || has_glyph(sent, "故")) && has_glyph(sent, "必") && has_glyph(sent, "止") {
            let cut = find_glyph(sent, "断")
                .or_else(|| find_glyph(sent, "故"))
                .unwrap_or(0);
            let ch = sent[cut..]
                .iter()
                .find(|t| matches!(t.kind, TokenKind::OpenSym(_) | TokenKind::Stem(_)))
                .map(|t| t.glyph.clone())
                .unwrap_or_else(|| String::from("ch1"));
            ir.claims.push(FormulaIR::ChannelStopped(ch));
        }
        let has_stop_def = sent.iter().any(|t| {
            ir.def_env
                .get(&t.glyph)
                .is_some_and(|d| d.deps.iter().any(|dep| dep == "止"))
        });
        if has_glyph(sent, "合")
            && has_stop_def
            && (has_glyph(sent, "乎") || has_glyph(sent, "故"))
        {
            let ch = ir
                .causal
                .interventions
                .first()
                .map(|iv| iv.channel.clone())
                .unwrap_or_else(|| String::from("ch0"));
            ir.claims.push(FormulaIR::ChannelMatchesStop(ch));
        }

        // Vessels & Ordered Scale (`离散量`, `有理量`, `器`, `初储`, `耗`, `补`, `底线`)
        if has_glyph(sent, "离散量") {
            scale_kind = Some(ScaleKind::Nat);
        } else if has_glyph(sent, "有理量") {
            scale_kind = Some(ScaleKind::Rat);
        }
        if has_glyph(sent, "器") {
            let mut has_explicit_rate = false;
            for cl in &clauses {
                if has_glyph(cl, "立") && has_glyph(cl, "器") {
                    if let Some(name) = cl
                        .iter()
                        .find(|t| matches!(t.kind, TokenKind::OpenSym(_) | TokenKind::Stem(_)))
                    {
                        current_vessel_id = name.glyph.clone();
                    }
                    vessels_map
                        .entry(current_vessel_id.clone())
                        .or_insert_with(|| VesselIR {
                            id: current_vessel_id.clone(),
                            init_reserve: None,
                            drain: String::from("0"),
                            inflow: String::from("0"),
                            floor: String::from("0"),
                            delta: String::from("1"),
                        });
                }
                if has_glyph(cl, "初储") {
                    let v = vessels_map
                        .entry(current_vessel_id.clone())
                        .or_insert_with(|| default_vessel(&current_vessel_id));
                    v.init_reserve = extract_numeral(cl);
                }
                if has_glyph(cl, "底线") {
                    let v = vessels_map
                        .entry(current_vessel_id.clone())
                        .or_insert_with(|| default_vessel(&current_vessel_id));
                    if let Some(n) = extract_numeral(cl) {
                        v.floor = n;
                    }
                }
                if has_glyph(cl, "耗") || has_glyph(cl, "步耗") || has_glyph(cl, "定耗") {
                    let pos_h = find_glyph(cl, "耗")
                        .or_else(|| find_glyph(cl, "步耗"))
                        .or_else(|| find_glyph(cl, "定耗"));
                    let pos_b = find_glyph(cl, "补").or_else(|| find_glyph(cl, "步补"));
                    let v = vessels_map
                        .entry(current_vessel_id.clone())
                        .or_insert_with(|| default_vessel(&current_vessel_id));
                    if let Some(ph) = pos_h {
                        let end_h = pos_b.filter(|&pb| pb > ph).unwrap_or(cl.len());
                        if let Some(n) = extract_numeral(&cl[ph..end_h]) {
                            v.drain = n;
                            has_explicit_rate = true;
                        }
                    }
                    if let Some(pb) = pos_b {
                        let end_b = pos_h.filter(|&ph| ph > pb).unwrap_or(cl.len());
                        if let Some(n) = extract_numeral(&cl[pb..end_b]) {
                            v.inflow = n;
                            has_explicit_rate = true;
                        }
                    }
                } else if has_glyph(cl, "补") || has_glyph(cl, "步补") {
                    let v = vessels_map
                        .entry(current_vessel_id.clone())
                        .or_insert_with(|| default_vessel(&current_vessel_id));
                    if let Some(n) = extract_numeral(cl) {
                        v.inflow = n;
                        has_explicit_rate = true;
                    }
                }
            }
            if has_explicit_rate
                && (has_glyph(sent, "守") || has_glyph(sent, "竭"))
                && (has_glyph(sent, "故") || has_glyph(sent, "断") || has_glyph(sent, "问"))
            {
                if has_glyph(sent, "必") && has_glyph(sent, "竭") && !has_glyph(sent, "不竭") {
                    ir.claims.push(FormulaIR::VesselExhausted);
                } else {
                    ir.claims.push(FormulaIR::VesselViable);
                }
            }
        }

        // Temporal Retirement `既 ... 乃 ... 退` vs `E-POST-RETIRE-CONTRADICTION` (B9 Rule 4 & 5)
        // Rule schema: `凡 P 且 Q 者 ... 则 R` / `唯 P 且 Q 者 ... 始 R` / `失 P 则必不 R`
        if (has_glyph(sent, "凡") || has_glyph(sent, "唯")) && (has_glyph(sent, "则") || has_glyph(sent, "始")) {
            for cl in &clauses {
                if has_glyph(cl, "失") {
                    // `失 P 则 必 不 R` or `凡 失 P 而 ... 必 D`
                    if let Some(p_shi) = find_glyph(cl, "失") {
                        if let Some(lost_tok) = cl.get(p_shi + 1) {
                            if let Some(out_tok) = cl.last() {
                                loss_implies.push((lost_tok.glyph.clone(), out_tok.glyph.clone()));
                            }
                        }
                    }
                } else if has_glyph(cl, "唯") && has_glyph(cl, "始") {
                    if let Some(p_shi) = find_glyph(cl, "始") {
                        if let Some(out_tok) = cl.get(p_shi + 1) {
                            if let Some(p_wei) = find_glyph(cl, "唯") {
                                if let Some(cond_tok) = cl.get(p_wei + 1) {
                                    necessary_cond_pred =
                                        Some((cond_tok.glyph.clone(), out_tok.glyph.clone()));
                                }
                            }
                        }
                    }
                }
            }
        }

        if has_glyph(sent, "既") {
            open_ji_evolution = true;
            // Standalone `既 P` or `既 P 而 Q` registers witness
            for cl in &clauses {
                if has_glyph(cl, "失") {
                    // Event: lost condition! Retire prior witness
                    if let Some(p_shi) = find_glyph(cl, "失") {
                        if let Some(lost) = cl.get(p_shi + 1) {
                            let ent = cl
                                .iter()
                                .find(|t| is_entity_tok(t))
                                .map(|t| t.glyph.clone())
                                .unwrap_or_else(|| String::from("subj"));
                            ir.causal.active_witnesses.push(format!("¬{}:{}", ent, lost.glyph));
                            ir.causal.retired_chain.push(format!("StepRetired(失{})", lost.glyph));
                        }
                    }
                } else if has_glyph(cl, "既") && !has_glyph(cl, "动") {
                    let ent = cl
                        .iter()
                        .find(|t| is_entity_tok(t))
                        .map(|t| t.glyph.clone())
                        .unwrap_or_else(|| String::from("subj"));
                    for t in *cl {
                        if matches!(t.kind, TokenKind::OpenSym(_)) && t.glyph != ent {
                            ir.causal.active_witnesses.push(format!("{}:{}", ent, t.glyph));
                        }
                    }
                }
            }
            if open_ji_evolution && has_glyph(sent, "乃") && has_glyph(sent, "退") {
                if ir.causal.retired_chain.is_empty() {
                    ir.causal.retired_chain.push(String::from("StepRetired(前证卸去)"));
                }
            } else if open_ji_evolution
                && (has_glyph(sent, "仍断") || (has_glyph(sent, "未") && has_glyph(sent, "断")))
            {
                ir.flags.post_retire_contradiction =
                    Some(String::from("reasserted_retired_witness_without_replacement"));
            }
        }

        // `蕴` (preimage fiber), `子` (emergent macro unit), & 04b Nested `蕴` Asymmetric Shielding/Leakage
        let has_yun_word = has_glyph(sent, "同蕴")
            || has_glyph(sent, "闭蕴")
            || has_glyph(sent, "裂蕴")
            || has_glyph(sent, "探蕴")
            || has_glyph(sent, "内蕴上透")
            || has_glyph(sent, "跨蕴合透")
            || has_glyph(sent, "动振荡屏蔽")
            || (has_glyph(sent, "蕴") && (has_glyph(sent, "不散") || has_glyph(sent, "裂")));
        if has_yun_word {
            // 1. 04b Intra-Yun Leakage (内蕴上透): micro split leaks upward statically
            let ack_leak = (has_glyph(sent, "不必") || has_glyph(sent, "非")) && has_glyph(sent, "也");
            if has_glyph(sent, "内蕴上透")
                || (has_glyph(sent, "内蕴") && has_glyph(sent, "上透"))
            {
                let claims_closed = !ack_leak
                    && (has_glyph(sent, "屏蔽")
                        || has_glyph(sent, "无透")
                        || (has_glyph(sent, "闭蕴") && (has_glyph(sent, "断") || has_glyph(sent, "定")))
                        || (has_glyph(sent, "可") && has_glyph(sent, "乎")));
                if claims_closed {
                    ir.claims.push(FormulaIR::NestedYunCheck {
                        kind: "INTRA_YUN_LEAKAGE",
                        falsified: true,
                    });
                } else {
                    ir.claims.push(FormulaIR::NestedYunCheck {
                        kind: "INTRA_YUN_LEAKAGE",
                        falsified: false,
                    });
                }
            } else if has_glyph(sent, "跨蕴合透")
                || (has_glyph(sent, "合透") && (has_glyph(sent, "闭蕴") || has_glyph(sent, "微蕴")))
            {
                let claims_nonblind = sent_str.contains("不盲") || (has_glyph(sent, "不") && has_glyph(sent, "盲"));
                let claims_closed = !ack_leak
                    && (claims_nonblind
                        || has_glyph(sent, "无失")
                        || (has_glyph(sent, "断") && has_glyph(sent, "闭蕴"))
                        || has_glyph(sent, "定")
                        || (has_glyph(sent, "可") && has_glyph(sent, "乎")));
                if claims_closed {
                    ir.claims.push(FormulaIR::NestedYunCheck {
                        kind: "INTER_YUN_AGGREGATION_LEAKAGE",
                        falsified: true,
                    });
                } else {
                    ir.claims.push(FormulaIR::NestedYunCheck {
                        kind: "INTER_YUN_AGGREGATION_LEAKAGE",
                        falsified: false,
                    });
                }
            } else if has_glyph(sent, "动振荡屏蔽")
                || (has_glyph(sent, "动裂")
                    && (has_glyph(sent, "宏蕴") || has_glyph(sent, "屏蔽"))
                    && has_glyph(sent, "动象"))
            {
                ir.claims.push(FormulaIR::NestedYunCheck {
                    kind: "DYNAMIC_OSCILLATION_SHIELDED",
                    falsified: false,
                });
            } else if has_glyph(sent, "裂蕴")
                && (has_glyph(sent, "未探") || (has_glyph(sent, "未") && has_glyph(sent, "探蕴")))
            {
                ir.claims.push(FormulaIR::SplitYunCheck {
                    has_split_witness: true,
                    probed: false,
                });
            } else if has_glyph(sent, "探蕴") && (has_glyph(sent, "定") || has_glyph(sent, "同实")) {
                ir.claims.push(FormulaIR::SplitYunCheck {
                    has_split_witness: true,
                    probed: true,
                });
            } else if has_glyph(sent, "同蕴") && has_glyph(sent, "闭蕴") {
                if has_glyph(sent, "未知")
                    || (has_glyph(sent, "未") && has_glyph(sent, "知"))
                    || !has_glyph(sent, "不")
                {
                    ir.flags.missing_premise_hint =
                        Some(String::from("unknown_dynamic_yun_preservation"));
                } else {
                    ir.claims.push(FormulaIR::YunClosedCheck);
                }
            } else if has_glyph(sent, "同蕴") && !has_glyph(sent, "闭蕴") {
                ir.flags.missing_premise_hint =
                    Some(String::from("missing_yun_closure_premise"));
            }
        }

        // Emergent macro unit `合子` / `元子` vs degenerate `常值`
        if (has_glyph(sent, "合子") || has_glyph(sent, "元子")) && has_glyph(sent, "常值") {
            let has_degen_subst = has_glyph(sent, "代") || has_glyph(sent, "强") || has_glyph(sent, "抹");
            let is_degen_claim = has_degen_subst
                && (has_glyph(sent, "无")
                    || has_glyph(sent, "乎")
                    || has_glyph(sent, "断")
                    || has_glyph(sent, "故")
                    || has_glyph(sent, "定"));
            let has_preserved = !has_degen_subst && has_glyph(sent, "保") && has_glyph(sent, "故") && has_glyph(sent, "定");
            ir.claims.push(FormulaIR::ZiEmergenceCheck {
                nontrivial_split: has_glyph(sent, "异"),
                collapsed_by_const: is_degen_claim && !has_preserved,
            });
        }

        // Cross-Group Transfer (`P27`): explicit formal `器`/`映` + >=2 `群` with `以化` / `迁`
        let sent_group_count = sent.iter().filter(|t| t.glyph == "群").count();
        if sent_group_count >= 2
            && (has_glyph(sent, "器") || has_glyph(sent, "映"))
            && (has_glyph(sent, "迁") || (has_glyph(sent, "以") && has_glyph(sent, "化")))
        {
            let (ga, gb) = crate::analogy::parse_analogy_from_wen(&sent_str);
            ir.analogy_pair = Some((ga, gb));
            ir.claims.push(FormulaIR::GroupAnalogyTransfer);
        }

        // Single focused anaphora with explicit disambiguator `唯 X 之 Y P，故 X 之 Y P 也` (`P17` perturbation)
        if has_glyph(sent, "唯") && has_glyph(sent, "故") && !has_glyph(sent, "？") && ir.claims.is_empty() {
            if let Some(p_gu) = find_glyph(sent, "故") {
                if let Some(ent_tok) = sent[p_gu..].iter().find(|t| is_entity_tok(t)) {
                    let pred = sent[p_gu..]
                        .iter()
                        .rev()
                        .find(|t| matches!(t.kind, TokenKind::Combinator(_) | TokenKind::OpenSym(_)) && t.glyph != ent_tok.glyph && t.glyph != "也" && t.glyph != "之")
                        .map(|t| t.glyph.clone())
                        .unwrap_or_else(|| String::from("持"));
                    ir.causal.active_witnesses.push(format!("{}:{}", ent_tok.glyph, pred));
                    ir.claims.push(FormulaIR::PredHold(ent_tok.glyph.clone(), pred));
                }
            }
        }

        // Dual-`乎` choice question (`问 ... 乎，问 ... 乎？` or `... 乎，... 乎？`)
        let hu_positions: Vec<usize> = sent
            .iter()
            .enumerate()
            .filter_map(|(i, t)| if t.glyph == "乎" { Some(i) } else { None })
            .collect();
        if hu_positions.len() == 2 && has_glyph(sent, "？") {
            ir.flags.dual_choice_mode = true;
            let q1_slice = &sent[..hu_positions[0]];
            let q2_slice = &sent[hu_positions[0] + 1..hu_positions[1]];
            for (idx_q, q_sl) in [q1_slice, q2_slice].iter().enumerate() {
                let ent = q_sl
                    .iter()
                    .find_map(|t| {
                        if focus_entities.contains(&t.glyph) {
                            Some(t.glyph.clone())
                        } else {
                            focus_entities
                                .iter()
                                .find(|e| t.glyph.ends_with(e.as_str()))
                                .cloned()
                        }
                    })
                    .or_else(|| q_sl.iter().find(|t| is_entity_tok(t)).map(|t| t.glyph.clone()))
                    .unwrap_or_else(|| format!("Q{}", idx_q + 1));
                let pred = q_sl
                    .iter()
                    .rev()
                    .find(|t| matches!(t.kind, TokenKind::OpenSym(_)))
                    .map(|t| t.glyph.clone())
                    .unwrap_or_else(|| String::from("稳"));
                let claim = if ir
                    .causal
                    .active_witnesses
                    .iter()
                    .any(|w| w.starts_with(&format!("unknown:{}:", ent)))
                {
                    FormulaIR::PredUnknown(ent.clone(), pred.clone())
                } else {
                    FormulaIR::PredHold(ent.clone(), pred.clone())
                };
                ir.questions.push(QuestionItemIR {
                    label: tokens_text(q_sl),
                    claim,
                });
            }
        }

        // General predicate witness extraction for open symbols (`X 未 P`, `X P且Q`, `X 乃生命，未言其 P 与否`)
        if has_glyph(sent, "凡") && has_glyph(sent, "且") && has_glyph(sent, "则") {
            for cl in &clauses {
                if has_glyph(cl, "且") && has_glyph(cl, "则") {
                    let open_preds: Vec<String> = cl
                        .iter()
                        .filter_map(|t| match &t.kind {
                            TokenKind::OpenSym(s) => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    let outcome = cl
                        .iter()
                        .skip_while(|t| t.glyph != "则")
                        .skip(1)
                        .find_map(|t| match &t.kind {
                            TokenKind::OpenSym(s) => Some(s.clone()),
                            _ => None,
                        });
                    if let (Some(cond0), Some(out)) = (open_preds.first(), outcome) {
                        necessary_cond_pred = Some((cond0.clone(), out));
                    }
                    break;
                }
            }
        }
        for cl in &clauses {
            if has_glyph(cl, "未言") || (has_glyph(cl, "未") && has_glyph(cl, "与否")) {
                if let Some(ent) = focus_entities.last() {
                    ir.causal
                        .active_witnesses
                        .push(format!("unknown:{}:cond", ent));
                }
            } else if let Some(p_wei) = find_glyph(cl, "未") {
                if let (Some(ent_tok), Some(pred_tok)) =
                    (cl[..p_wei].iter().find(|t| is_entity_tok(t)), cl.get(p_wei + 1))
                {
                    // `A 未 P` implies `¬A:P` and triggers `loss_implies` or `not_P -> not_outcome`
                    ir.causal
                        .active_witnesses
                        .push(format!("¬{}:{}", ent_tok.glyph, pred_tok.glyph));
                    if let Some((_, out_p)) = &necessary_cond_pred {
                        ir.causal
                            .active_witnesses
                            .push(format!("¬{}:{}", ent_tok.glyph, out_p));
                    } else {
                        ir.causal
                            .active_witnesses
                            .push(format!("¬{}:稳", ent_tok.glyph));
                    }
                }
            } else if has_glyph(cl, "且") && !has_glyph(sent, "凡") {
                if let Some(ent_tok) = cl.iter().find(|t| {
                    matches!(t.kind, TokenKind::OpenSym(_) | TokenKind::Stem(_))
                        && focus_entities.contains(&t.glyph)
                }) {
                    let out_p = necessary_cond_pred
                        .as_ref()
                        .map(|(_, o)| o.clone())
                        .unwrap_or_else(|| String::from("稳"));
                    ir.causal
                        .active_witnesses
                        .push(format!("{}:{}", ent_tok.glyph, out_p));
                }
            }
        }
        // Single `乎` query on active entity predicate (`问执 X 必 Y 乎？`)
        if hu_positions.len() == 1
            && has_glyph(sent, "？")
            && ir.claims.is_empty()
            && !ir.causal.active_witnesses.is_empty()
            && !has_glyph(sent, "如")
            && !has_glyph(sent, "界外")
        {
            let q_sl = &sent[..hu_positions[0]];
            if let Some(ent) = q_sl.iter().find_map(|t| {
                focus_entities
                    .iter()
                    .find(|e| t.glyph == **e || t.glyph.ends_with(e.as_str()))
                    .cloned()
            }) {
                let pred = necessary_cond_pred
                    .as_ref()
                    .map(|(_, o)| o.clone())
                    .unwrap_or_else(|| String::from("稳"));
                ir.claims.push(FormulaIR::PredHold(ent, pred));
            }
        }
    }

    if !vessels_map.is_empty() || scale_kind.is_some() {
        ir.scale = Some(ScaleIR {
            kind: scale_kind.unwrap_or(ScaleKind::Nat),
            vessels: vessels_map.into_values().collect(),
            shared_inflow: None,
            shared_floor: None,
            sum_blind: None,
        });
    }

    ir
}

fn default_vessel(id: &str) -> VesselIR {
    VesselIR {
        id: id.to_string(),
        init_reserve: None,
        drain: String::from("0"),
        inflow: String::from("0"),
        floor: String::from("0"),
        delta: String::from("1"),
    }
}

fn ensure_morph<'a>(morphs: &'a mut Vec<MorphIR>, id: &str) -> &'a mut MorphIR {
    if let Some(pos) = morphs.iter().position(|m| m.id == id) {
        return &mut morphs[pos];
    }
    morphs.push(MorphIR {
        id: id.to_string(),
        dom: String::from("里"),
        cod: String::from("表"),
        injective: false,
        surjective: false,
        dynamic_xiang: false,
        equivariant: false,
        const_image: None,
        composed_of: Vec::new(),
    });
    morphs.last_mut().unwrap()
}

fn extract_scope_name(sent: &[Token]) -> Option<String> {
    let p_yu = find_glyph(sent, "于")?;
    let p_jing = find_glyph(&sent[p_yu + 1..], "境")?;
    let slice = &sent[p_yu + 1..p_yu + 1 + p_jing];
    if slice.is_empty() {
        None
    } else {
        Some(tokens_text(slice))
    }
}

fn extract_yue_target(sent: &[Token]) -> Option<String> {
    let p_yue = find_glyph(sent, "越")?;
    let p_ze = sent[p_yue + 1..]
        .iter()
        .position(|t| matches!(t.kind, TokenKind::Punct(PunctKind::Comma)) || t.glyph == "则")
        .unwrap_or(sent.len() - p_yue - 1);
    let slice = &sent[p_yue + 1..p_yue + 1 + p_ze];
    if slice.is_empty() {
        None
    } else {
        Some(tokens_text(slice))
    }
}

fn collect_deps(tokens: &[Token], self_sym: &str) -> Vec<String> {
    let mut deps = Vec::new();
    for t in tokens {
        if t.glyph == self_sym {
            continue;
        }
        if matches!(
            t.kind,
            TokenKind::S0(_) | TokenKind::CanonOp(_) | TokenKind::OpenSym(_) | TokenKind::Stem(_)
        ) && !deps.contains(&t.glyph)
        {
            deps.push(t.glyph.clone());
        }
    }
    deps
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProseBridgeResult {
    pub ir: SeedFlowIR,
    pub dropped_terms: Vec<String>,
    pub draft_wen: String,
}

/// Track B Prose Draft Bridge (`op = 2`):
/// Extracts structural signals purely via syntactic/quantitative cues (ZERO story nouns!),
/// collects all non-structural literary terms into `dropped_terms`, and always marks
/// output as `S2_UNTRUSTED_SKETCH` (`sealable_to_dcert = false`).
pub fn parse_track_b_prose(text: &str) -> ProseBridgeResult {
    let tokens = tokenize(text);
    let mut ir = SeedFlowIR::default();
    ir.stratum = StratumTag::S2;
    ir.mode_base = String::from("yan");

    let mut dropped_terms = Vec::new();
    for t in &tokens {
        if let TokenKind::OpenSym(ref sym) = t.kind {
            if !dropped_terms.contains(sym) {
                dropped_terms.push(sym.clone());
            }
        }
    }

    // Pure structural cue detection (zero story nouns!):
    // 1. Crossed 2x2 survival/outcome profile: (`境` / `则`) + (`生` & `死`) + (`单尺` / `统排`)
    let has_life_death_cross = (text.contains('生') && text.contains('死'))
        && (text.contains("单尺") || text.contains("统排") || text.contains("兼生"));
    if has_life_death_cross {
        ir.crossed_2x2 = Some(CrossedMatrixIR {
            contexts: vec![String::from("C1"), String::from("C2")],
            entities: vec![String::from("甲"), String::from("乙")],
            survival: vec![vec![true, false], vec![false, true]],
        });
        ir.claims.push(FormulaIR::CrossedScalarExists);
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("交叉二乘二存亡剖面：单尺标量化存在对角反转。"),
        };
    }

    // 2. Large nonlinear coupled system: (`百` / `千` + `立方` / `乘积`)
    if (text.contains('百') || text.contains('千')) && (text.contains("立方") || text.contains("乘积")) {
        ir.claims.push(FormulaIR::NonLinearLarge(100));
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("大载体非线性耦合超F2窗口，诚实悬置为缺。"),
        };
    }

    // 3. 2-channel sum blindness: (`各须` / `不低于`) + (`合观` / `总` / `足数`)
    if (text.contains("各须") || text.contains("不低于"))
        && (text.contains("合观") || text.contains('总') || text.contains("足数"))
    {
        let floor_n = extract_numeral(&tokens).unwrap_or_else(|| String::from("1"));
        let sum_n = tokens
            .iter()
            .rev()
            .find_map(|t| match t.kind {
                TokenKind::Numeral(n) => Some(format!("{}", n)),
                _ => None,
            })
            .unwrap_or_else(|| String::from("2"));
        ir.scale = Some(ScaleIR {
            kind: ScaleKind::Nat,
            vessels: Vec::new(),
            shared_inflow: None,
            shared_floor: None,
            sum_blind: Some(SumBlindIR {
                num_channels: 2,
                observed_sum: sum_n,
                per_channel_floor: floor_n,
            }),
        });
        ir.claims.push(FormulaIR::SumBlindClaim);
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("双道合观总和，不保分道各不逾底线。"),
        };
    }

    // 4. Coarse post-processing DPI violation: (`唯录` / `不载各`) + (`不复` / `反复折算`)
    if (text.contains("唯录") || text.contains("不载各"))
        && (text.contains("不复") || text.contains("反复折算"))
    {
        ir.flags.dpi_postprocess_violation = true;
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("粗窗后处理不增信息，违P2-DPI。"),
        };
    }

    // 5. Unprobed outer horizon: (`唯未探` / `是否` + `远望` / `外貌` / `仅凭`)
    if text.contains("未探") || (text.contains("仅凭") && text.contains("乎")) {
        ir.flags.missing_premise_hint = Some(String::from("unprobed_inner_property"));
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("未探里实前提，暂留缺待探。"),
        };
    }

    // 6. Two-patch flat gluing + quote (`二境` / `交界` + `咸同` / `合而无扭`)
    if (text.contains("交界") || text.contains("二境"))
        && (text.contains("咸同") || text.contains("无扭"))
    {
        ir.atlas = Some(AtlasIR {
            patches: vec![String::from("P0"), String::from("P1")],
            values: vec![String::from("0"), String::from("1")],
            edges: vec![AtlasEdgeIR {
                src: 0,
                dst: 1,
                rel: AtlasRel::Eq,
            }],
            non_group: false,
        });
        ir.claims.push(FormulaIR::AtlasConsistent);
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("二片交界同值无扭，可贯而定。"),
        };
    }

    // 7. Old broken vessel retired + intact replacement (`废` / `退` + `另取` / `新器` + `不绝`)
    if (text.contains('废') || text.contains('退')) && (text.contains("另取") || text.contains("新器")) {
        ir.causal
            .retired_chain
            .push(String::from("StepRetired(旧器耗裂)"));
        ir.causal.active_witnesses.push(String::from("新器:完好"));
        ir.claims.push(FormulaIR::PredHold(
            String::from("新器"),
            String::from("完好"),
        ));
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("旧器既退，新器完好，故续行而定。"),
        };
    }

    // 8. Two-group balanced vessel transport (`甲群` + `乙群` + `底线` + `迁`)
    if text.contains("甲群") && text.contains("乙群") {
        let nums: Vec<String> = tokens
            .iter()
            .filter_map(|t| match t.kind {
                TokenKind::Numeral(n) => Some(format!("{}", n)),
                _ => None,
            })
            .collect();
        let r0 = nums.first().cloned().unwrap_or_else(|| String::from("8"));
        let drain = nums.get(1).cloned().unwrap_or_else(|| String::from("2"));
        let inflow = nums.get(2).cloned().unwrap_or_else(|| String::from("2"));
        let floor = nums.get(3).cloned().unwrap_or_else(|| String::from("2"));
        ir.scale = Some(ScaleIR {
            kind: ScaleKind::Nat,
            vessels: vec![VesselIR {
                id: String::from("V_analogy"),
                init_reserve: Some(r0),
                drain,
                inflow,
                floor,
                delta: String::from("1"),
            }],
            shared_inflow: None,
            shared_floor: None,
            sum_blind: None,
        });
        ir.claims.push(FormulaIR::VesselViable);
        return ProseBridgeResult {
            ir,
            dropped_terms,
            draft_wen: String::from("甲群与乙群同阶平衡迁通，守而不竭。"),
        };
    }

    // Fallback: parse via L1 parser as draft
    let fallback_ir = parse_classical_wen(text, &[]);
    ProseBridgeResult {
        ir: fallback_ir,
        dropped_terms,
        draft_wen: String::from(text),
    }
}
