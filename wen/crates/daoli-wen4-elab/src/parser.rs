//! Structured parser for `wen4_grammar_v1` top-level declarations, Track B `立运曰`
//! bodies, and the five classical proof idioms inside `证：…毕。`.

use alloc::{format, string::String, vec::Vec};
use daoli_kernel_v2::WallTaint;

use crate::ast::{AdtCtorDecl, ExecStmt, ProofStep, TopDecl};
use crate::error::Wen4ElabError;
use crate::lex::{segment_top_level, RawTopItem};
use crate::universe_head::parse_chinese_nat;

/// Parse a full Wen 4.0 module into structured `TopDecl`s.
pub fn parse_module(source: &str) -> Result<Vec<TopDecl>, Wen4ElabError> {
    let raw_items = segment_top_level(source)?;
    let mut decls = Vec::with_capacity(raw_items.len());
    for item in raw_items {
        decls.push(parse_top_item(item)?);
    }
    Ok(decls)
}

fn parse_top_item(item: RawTopItem) -> Result<TopDecl, Wen4ElabError> {
    match item {
        RawTopItem::CommentaryCi { text } => Ok(TopDecl::CommentaryCi { text }),
        RawTopItem::Theorem {
            name,
            goal_clause,
            proof_clause,
        } => Ok(TopDecl::Theorem {
            name,
            goal_clause,
            proof_clause,
        }),
        RawTopItem::Exec {
            name,
            param_header,
            body_clause,
        } => {
            let params = parse_param_clause(&param_header)?;
            let stmts = parse_exec_body(&body_clause)?;
            Ok(TopDecl::ExecDecl {
                name,
                params,
                param_header,
                body_clause,
                stmts,
            })
        }
        RawTopItem::Import { module } => Ok(TopDecl::Import { module }),
        RawTopItem::Sentence(s) => parse_sentence(&s),
    }
}

fn parse_sentence(s: &str) -> Result<TopDecl, Wen4ElabError> {
    let s = s.trim();
    if let Some(rest) = s.strip_prefix("立通域曰") {
        let mut parts = rest.split('，');
        let name = String::from(parts.next().unwrap_or("").trim());
        if name.is_empty() {
            return Err(Wen4ElabError::new("E-WEN4-SYNTAX", "empty 立通域曰 name"));
        }
        let mut leq_pairs = Vec::new();
        for clause in parts {
            let c = clause.trim();
            let c = c.strip_prefix('且').unwrap_or(c).trim();
            if let Some(pos) = c.find("阶不逾") {
                let lhs = c[..pos].trim();
                let rhs = c[pos + "阶不逾".len()..].trim();
                let rhs = rhs.strip_suffix('阶').unwrap_or(rhs).trim();
                if !lhs.is_empty() && !rhs.is_empty() {
                    leq_pairs.push((String::from(lhs), String::from(rhs)));
                }
            }
        }
        return Ok(TopDecl::PolyDomain { name, leq_pairs });
    }

    if let Some(rest) = s.strip_prefix("立定域曰") {
        let mut parts = rest.split('，');
        let name = String::from(parts.next().unwrap_or("").trim());
        let mut fields = Vec::new();
        for clause in parts {
            let c = clause.trim();
            let body = c.strip_prefix('具').unwrap_or(c).trim();
            parse_typed_binders_into(body, &mut fields)?;
        }
        return Ok(TopDecl::RecordCarrier { name, fields });
    }

    if let Some(rest) = s.strip_prefix("立型曰") {
        let colon = rest.find('：').ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-SYNTAX", "立型曰 missing '：'")
        })?;
        let name = String::from(rest[..colon].trim());
        let body = rest[colon + '：'.len_utf8()..].trim();
        let mut ctors = Vec::new();
        for arm in body.split('；') {
            let arm = arm.trim();
            if arm.is_empty() {
                continue;
            }
            let arm = arm.strip_prefix("或曰").unwrap_or(arm).trim();
            let (ctor_name, fields) = match arm.find('，') {
                Some(comma) => {
                    let cn = String::from(arm[..comma].trim());
                    let params = parse_param_clause(arm[comma + '，'.len_utf8()..].trim())?;
                    (cn, params)
                }
                None => (String::from(arm), Vec::new()),
            };
            ctors.push(AdtCtorDecl {
                name: ctor_name,
                fields,
            });
        }
        return Ok(TopDecl::InductiveAdt { name, ctors });
    }

    if let Some(rest) = s.strip_prefix("立映曰") {
        return parse_morphism_decl(rest, false);
    }
    if let Some(rest) = s.strip_prefix("立境曰") {
        return parse_morphism_decl(rest, true);
    }
    if let Some(rest) = s.strip_prefix("立喻曰") {
        return Ok(TopDecl::YuAnalogy {
            raw: String::from(rest),
        });
    }

    if let Some(rest) = s.strip_prefix("立定曰") {
        return parse_def_decl(rest);
    }

    if let Some(rest) = s.strip_prefix("立开维曰") {
        return parse_stage_open_decl(rest);
    }

    if let Some(rest) = s.strip_prefix("归图曰") {
        let mut name = String::new();
        let mut stub = String::new();
        for (idx, part) in rest.split('，').enumerate() {
            let p = part.trim();
            if idx == 0 {
                name = String::from(p);
            } else if let Some(st) = p.strip_prefix("验于") {
                stub = String::from(st.trim());
            }
        }
        return Ok(TopDecl::HostBridge { name, stub });
    }

    if let Some(rest) = s.strip_prefix("立纪年曰") {
        let mut epoch = String::new();
        let mut wall = WallTaint::s2();
        let mut source = String::new();
        for (idx, part) in rest.split('，').enumerate() {
            let p = part.trim();
            if idx == 0 {
                epoch = String::from(p);
            } else if let Some(w) = p.strip_prefix('隶') {
                wall = parse_wall_taint_glyph(w.trim());
            } else if let Some(src) = p.strip_prefix("史源为") {
                source = String::from(src.trim());
            }
        }
        return Ok(TopDecl::ChronicleEpoch {
            epoch,
            wall,
            source,
        });
    }

    if let Some(rest) = s.strip_prefix("闻曰") {
        let (text, tail) = extract_quoted_head(rest)?;
        let attachments = tail
            .split('，')
            .map(str::trim)
            .filter(|c| !c.is_empty() && !c.starts_with("隶闻"))
            .map(String::from)
            .collect();
        return Ok(TopDecl::HearsayWen { text, attachments });
    }

    if let Some(rest) = s.strip_prefix("愿曰") {
        let (text, _tail) = extract_quoted_head(rest)?;
        return Ok(TopDecl::StanceYuan { text });
    }

    if let Some(rest) = s.strip_prefix("处上格理") {
        let comma = rest.find('，').ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-SYNTAX", "处上格理 missing '，'")
        })?;
        let meta_str = rest[..comma].trim();
        let meta_rank = parse_chinese_nat(meta_str).ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-SYNTAX", format!("invalid meta rank '{}'", meta_str))
        })?;
        let tail = rest[comma + '，'.len_utf8()..].trim();
        let after_shu = tail.strip_prefix("述下格理").ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-SYNTAX", "expected '述下格理' after 处上格理")
        })?;
        let yue_pos = after_shu.find('曰').ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-SYNTAX", "expected '曰' in Wall-4 quote seam")
        })?;
        let obj_str = after_shu[..yue_pos].trim();
        let object_rank = parse_chinese_nat(obj_str).ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-SYNTAX", format!("invalid object rank '{}'", obj_str))
        })?;
        let (quoted_claim, _) = extract_quoted_head(&after_shu[yue_pos + '曰'.len_utf8()..])?;
        return Ok(TopDecl::QuoteSeam {
            meta_rank,
            object_rank,
            quoted_claim,
        });
    }

    Ok(TopDecl::ActionStmt {
        raw: String::from(s),
    })
}

fn parse_stage_open_decl(rest: &str) -> Result<TopDecl, Wen4ElabError> {
    let mut name = String::new();
    let mut is_yan_s2 = false;
    let mut from_domain = String::new();
    let mut to_domain = String::new();
    let mut sub_domain = String::new();
    let mut new_coord = String::new();
    let mut section_clause = String::new();
    let mut gap_clause = String::new();
    let mut gluing_status = String::new();

    for (idx, part) in rest.split('，').enumerate() {
        let p = part.trim();
        if idx == 0 {
            name = String::from(p);
        } else if p == "隶验" {
            is_yan_s2 = true;
        } else if let Some(after_you) = p.strip_prefix('由') {
            if let Some(pos) = after_you.find("开维至") {
                from_domain = String::from(after_you[..pos].trim());
                to_domain = String::from(after_you[pos + "开维至".len()..].trim());
            }
        } else if let Some(after_wy) = p.strip_prefix("唯于") {
            if let Some(pos) = after_wy.find('增') {
                sub_domain = String::from(after_wy[..pos].trim());
                new_coord = String::from(after_wy[pos + '增'.len_utf8()..].trim());
            }
        } else if let Some(sec) = p.strip_prefix("截面") {
            section_clause = String::from(sec.trim());
        } else if let Some(gap) = p.strip_prefix("破盲") {
            gap_clause = String::from(gap.trim());
        } else if let Some(glue) = p.strip_prefix("覆验") {
            gluing_status = String::from(glue.trim());
        }
    }

    if name.is_empty()
        || from_domain.is_empty()
        || to_domain.is_empty()
        || sub_domain.is_empty()
        || new_coord.is_empty()
        || section_clause.is_empty()
        || gap_clause.is_empty()
        || gluing_status.is_empty()
    {
        return Err(Wen4ElabError::new(
            "E-WEN4-SYNTAX",
            format!("incomplete 立开维曰 declaration '{}'", rest),
        ));
    }

    Ok(TopDecl::StageOpen {
        name,
        is_yan_s2,
        from_domain,
        to_domain,
        sub_domain,
        new_coord,
        section_clause,
        gap_clause,
        gluing_status,
    })
}

fn parse_morphism_decl(rest: &str, is_window: bool) -> Result<TopDecl, Wen4ElabError> {
    let mut name = String::new();
    let mut dom = String::new();
    let mut cod = String::new();
    let mut body = None;
    for (idx, part) in rest.split('，').enumerate() {
        let p = part.trim();
        if idx == 0 {
            name = String::from(p);
        } else if let Some(after_zi) = p.strip_prefix('自') {
            if let Some(zhi) = after_zi.find('至') {
                dom = String::from(after_zi[..zhi].trim());
                cod = String::from(after_zi[zhi + '至'.len_utf8()..].trim());
            }
        } else if let Some(b) = p.strip_prefix('谓') {
            body = Some(String::from(b.trim()));
        }
    }
    Ok(TopDecl::Morphism {
        name,
        dom,
        cod,
        body,
        is_window,
    })
}

fn parse_def_decl(rest: &str) -> Result<TopDecl, Wen4ElabError> {
    // Handle `立定曰<name>...：<action>` vs `立定曰<name>...，谓<body>` vs `立定曰<name>，属<ty>`
    let (header_part, colon_body) = match split_top_colon_for_def(rest) {
        Some((h, b)) => (h, Some(String::from(b.trim()))),
        None => (rest, None),
    };

    let mut name = String::new();
    let mut refines = None;
    let mut params = Vec::new();
    let mut precond_clauses = Vec::new();
    let mut explicit_ty = None;
    let mut body = colon_body;

    // Split `header_part` on commas, except once `谓` starts, everything remaining is body.
    let mut cursor = header_part;
    let mut first = true;
    while !cursor.is_empty() {
        let (piece, next) = if !first && cursor.trim_start().starts_with('谓') {
            (cursor.trim(), "")
        } else {
            match cursor.find('，') {
                Some(idx) => (cursor[..idx].trim(), &cursor[idx + '，'.len_utf8()..]),
                None => (cursor.trim(), ""),
            }
        };
        if first {
            name = String::from(piece);
            first = false;
        } else if let Some(r) = piece.strip_prefix("细化") {
            refines = Some(String::from(r.trim()));
        } else if let Some(p) = piece.strip_prefix('入') {
            parse_typed_binders_into(p.trim(), &mut params)?;
        } else if let Some(pc) = piece.strip_prefix("增须") {
            precond_clauses.push(String::from(pc.trim()));
        } else if let Some(pc) = piece.strip_prefix('须') {
            precond_clauses.push(String::from(pc.trim()));
        } else if let Some(ty) = piece.strip_prefix('属') {
            explicit_ty = Some(String::from(ty.trim()));
        } else if let Some(b) = piece.strip_prefix('谓') {
            body = Some(String::from(b.trim()));
            break;
        }
        cursor = next;
    }

    Ok(TopDecl::Def {
        name,
        refines,
        params,
        precond_clauses,
        explicit_ty,
        body,
    })
}

/// Split at `：` ONLY when `：` introduces an operator body (not inside `谓分…为枝：`).
fn split_top_colon_for_def(s: &str) -> Option<(&str, &str)> {
    let wei_pos = s.find("，谓");
    let colon_pos = s.find('：')?;
    if let Some(wp) = wei_pos {
        if wp < colon_pos {
            return None;
        }
    }
    Some((&s[..colon_pos], &s[colon_pos + '：'.len_utf8()..]))
}

pub fn parse_param_clause(clause: &str) -> Result<Vec<(String, String)>, Wen4ElabError> {
    let mut out = Vec::new();
    let trimmed = clause.trim();
    if trimmed.is_empty() {
        return Ok(out);
    }
    let body = trimmed.strip_prefix('入').unwrap_or(trimmed).trim();
    parse_typed_binders_into(body, &mut out)?;
    Ok(out)
}

/// Parse `甲、乙皆属自然数` or `主属执者、客属质物` or `左值属左域`.
pub fn parse_typed_binders_into(
    clause: &str,
    out: &mut Vec<(String, String)>,
) -> Result<(), Wen4ElabError> {
    let clause = clause.trim();
    if clause.is_empty() {
        return Ok(());
    }
    // Check if the whole clause uses `皆属` (shared type for comma/enumeration list).
    if let Some(idx) = clause.find("皆属") {
        let lhs = clause[..idx].trim();
        let ty = clause[idx + "皆属".len()..].trim();
        for name in lhs.split('、') {
            let n = name.trim();
            if !n.is_empty() {
                out.push((String::from(n), String::from(ty)));
            }
        }
        return Ok(());
    }
    // Otherwise split by `、` where each group may end in `属<ty>` or share the next group's type.
    let mut pending_names: Vec<String> = Vec::new();
    for seg in clause.split('、') {
        let seg = seg.trim();
        if seg.is_empty() {
            continue;
        }
        if let Some(idx) = seg.rfind('属') {
            let n = seg[..idx].trim();
            let ty = seg[idx + '属'.len_utf8()..].trim();
            for pn in pending_names.drain(..) {
                out.push((pn, String::from(ty)));
            }
            if !n.is_empty() {
                out.push((String::from(n), String::from(ty)));
            }
        } else {
            pending_names.push(String::from(seg));
        }
    }
    for pn in pending_names {
        out.push((pn, String::from("自然数")));
    }
    Ok(())
}

fn parse_wall_taint_glyph(w: &str) -> WallTaint {
    match w {
        "理" => WallTaint::pure_s1(),
        "验" => WallTaint::s2(),
        "愿" => WallTaint::s3(),
        "闻" => WallTaint::u(),
        "运" => WallTaint::eff(),
        _ => WallTaint::s2(),
    }
}

fn extract_quoted_head(s: &str) -> Result<(String, String), Wen4ElabError> {
    let s = s.trim();
    let open = s.find('「').ok_or_else(|| {
        Wen4ElabError::new("E-WEN4-SYNTAX", format!("expected '「' in '{}'", s))
    })?;
    let start = open + '「'.len_utf8();
    let close = s[start..].find('」').ok_or_else(|| {
        Wen4ElabError::new("E-WEN4-SYNTAX", format!("expected '」' in '{}'", s))
    })?;
    let text = String::from(&s[start..start + close]);
    let tail = String::from(s[start + close + '」'.len_utf8()..].trim());
    Ok((text, tail))
}

/// Parse Track B `立运曰` body into structured `ExecStmt`s.
pub fn parse_exec_body(body: &str) -> Result<Vec<ExecStmt>, Wen4ElabError> {
    let mut stmts = Vec::new();
    let mut i = 0usize;
    let bytes_len = body.len();

    while i < bytes_len {
        let rest = body[i..].trim_start();
        let skipped = body[i..].len() - rest.len();
        i += skipped;
        if rest.is_empty() {
            break;
        }
        if rest.starts_with('；') || rest.starts_with('。') || rest.starts_with('，') {
            let ch = rest.chars().next().unwrap();
            i += ch.len_utf8();
            continue;
        }

        // `循至<cond>乃止：<body>`
        if let Some(after) = rest.strip_prefix("循至") {
            let end_cond = after.find("乃止：").ok_or_else(|| {
                Wen4ElabError::new("E-WEN4-SYNTAX", "循至 missing '乃止：'")
            })?;
            let stop_cond = String::from(after[..end_cond].trim());
            let body_start = i + "循至".len() + end_cond + "乃止：".len();
            // Loop body runs until top-level `返` or top-level `分` outside inner `合归` or end.
            let loop_end = find_loop_body_end(body, body_start);
            let inner_stmts = parse_exec_body(body[body_start..loop_end].trim())?;
            stmts.push(ExecStmt::LoopUntil {
                stop_cond,
                body: inner_stmts,
            });
            i = loop_end;
            continue;
        }

        // `分<scrutinee>：或...；合归`
        if let Some(after) = rest.strip_prefix('分') {
            if let Some(colon) = after.find('：') {
                let scrutinee = String::from(after[..colon].trim());
                let arms_start = i + '分'.len_utf8() + colon + '：'.len_utf8();
                let hegui = body[arms_start..].find("合归").ok_or_else(|| {
                    Wen4ElabError::new("E-WEN4-SYNTAX", "exec 分 missing '合归'")
                })?;
                let arms_raw = &body[arms_start..arms_start + hegui];
                let mut arms = Vec::new();
                for arm in arms_raw.split('；') {
                    let arm = arm.trim();
                    if arm.is_empty() {
                        continue;
                    }
                    let arm = arm.strip_prefix('或').unwrap_or(arm).trim();
                    if let Some(comma) = arm.find('，') {
                        let cond = String::from(arm[..comma].trim());
                        let arm_body = parse_exec_body(arm[comma + '，'.len_utf8()..].trim())?;
                        arms.push((cond, arm_body));
                    }
                }
                stmts.push(ExecStmt::Branch { scrutinee, arms });
                i = arms_start + hegui + "合归".len();
                continue;
            }
        }

        // Single statement until `；` or `。`
        let seg_end = rest
            .find(|c| c == '；' || c == '。')
            .unwrap_or(rest.len());
        let seg = rest[..seg_end].trim();
        for piece in seg.split('，') {
            let p = piece.trim();
            if let Some(after) = p.strip_prefix('令') {
                if let Some(w) = after.find('为') {
                    stmts.push(ExecStmt::Let {
                        var: String::from(after[..w].trim()),
                        expr: String::from(after[w + '为'.len_utf8()..].trim()),
                    });
                }
            } else if let Some(after) = p.strip_prefix('易') {
                if let Some(w) = after.find('为') {
                    stmts.push(ExecStmt::Assign {
                        var: String::from(after[..w].trim()),
                        expr: String::from(after[w + '为'.len_utf8()..].trim()),
                    });
                }
            } else if let Some(after) = p.strip_prefix('返') {
                stmts.push(ExecStmt::Return {
                    expr: String::from(after.trim()),
                });
            }
        }
        i += seg_end;
    }

    Ok(stmts)
}

fn find_loop_body_end(body: &str, start: usize) -> usize {
    // In `07`, `08`, `09`: loop body ends before a top-level `返` or before a post-loop `分`
    // following an inner `合归；`, or at a `；` followed by `返`.
    let mut pos = start;
    let mut branch_depth = 0usize;
    let mut saw_branch = false;
    while pos < body.len() {
        let sub = &body[pos..];
        let ch = sub.chars().next().unwrap();
        if sub.starts_with('分') && sub.contains('：') {
            if branch_depth == 0 && saw_branch {
                // Second top-level `分` after an already-closed `分...合归；` is post-loop (see `08`).
                return pos;
            }
            branch_depth += 1;
            saw_branch = true;
            pos += '分'.len_utf8();
            continue;
        }
        if sub.starts_with("合归") && branch_depth > 0 {
            branch_depth -= 1;
            pos += "合归".len();
            continue;
        }
        if branch_depth == 0 && sub.starts_with('返') {
            return pos;
        }
        pos += ch.len_utf8();
    }
    body.len()
}

/// Parse the five classical proof idioms inside a `证：…毕。` proof body.
pub fn parse_proof_steps(body: &str) -> Result<Vec<ProofStep>, Wen4ElabError> {
    parse_linear_proof_sequence(body.trim())
}

fn find_top_level_char(s: &str, target: char) -> Option<usize> {
    let mut q_depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            c if q_depth == 0 && c == target => return Some(idx),
            _ => {}
        }
    }
    None
}

fn parse_induction_branches(inner: &str) -> Result<Vec<(String, Vec<ProofStep>)>, Wen4ElabError> {
    let mut branches = Vec::new();
    let mut cur_ctor: Option<String> = None;
    let mut cur_buf = String::new();

    for seg in split_proof_segments(inner) {
        let seg = seg.trim();
        if seg.is_empty() {
            continue;
        }
        if let Some(after_yu) = seg.strip_prefix('于') {
            if let Some(comma) = find_top_level_char(after_yu, '，') {
                if let Some(prev) = cur_ctor.take() {
                    branches.push((prev, parse_linear_proof_sequence(&cur_buf)?));
                    cur_buf.clear();
                }
                cur_ctor = Some(String::from(after_yu[..comma].trim()));
                cur_buf.push_str(after_yu[comma + '，'.len_utf8()..].trim());
                continue;
            }
        }
        if !cur_buf.is_empty() {
            cur_buf.push('；');
        }
        cur_buf.push_str(seg);
    }
    if let Some(prev) = cur_ctor.take() {
        branches.push((prev, parse_linear_proof_sequence(&cur_buf)?));
    } else if branches.is_empty() && !cur_buf.trim().is_empty() {
        for (idx, seg) in split_proof_segments(&cur_buf).into_iter().enumerate() {
            let s = seg.trim();
            if !s.is_empty() {
                branches.push((format!("branch_{}", idx), parse_linear_proof_sequence(s)?));
            }
        }
    }
    Ok(branches)
}

fn parse_case_branches(inner: &str) -> Result<Vec<(String, Vec<ProofStep>)>, Wen4ElabError> {
    let mut branches = Vec::new();
    for (idx, seg) in split_proof_segments(inner).into_iter().enumerate() {
        let seg = seg.trim();
        if seg.is_empty() {
            continue;
        }
        let body = seg
            .strip_prefix("或属")
            .or_else(|| seg.strip_prefix('于'))
            .unwrap_or(seg)
            .trim();
        if let Some(comma) = find_top_level_char(body, '，') {
            let ctor = String::from(body[..comma].trim());
            let steps = parse_linear_proof_sequence(body[comma + '，'.len_utf8()..].trim())?;
            branches.push((ctor, steps));
        } else {
            let steps = parse_linear_proof_sequence(body)?;
            if !steps.is_empty() {
                branches.push((format!("case_{}", idx), steps));
            }
        }
    }
    Ok(branches)
}

fn try_split_sublemma_claim(after_colon: &str) -> (Option<String>, &str) {
    // Recognize optional `先证<name>：<claim>：<steps>小毕` when the first chunk
    // contains a `：` before any `；`/`。` and doesn't itself begin a block idiom (`循`/`分`/`反设`/`先证`/`令`/`立定曰`).
    let mut q_depth = 0usize;
    for (idx, ch) in after_colon.char_indices() {
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            _ if q_depth == 0 => {
                if ch == '；' || ch == '。' {
                    return (None, after_colon);
                }
                if ch == '：' {
                    let claim = after_colon[..idx].trim();
                    let rest = after_colon[idx + '：'.len_utf8()..].trim();
                    if !claim.is_empty()
                        && !rest.is_empty()
                        && !claim.starts_with('循')
                        && !claim.starts_with('分')
                        && !claim.starts_with("反设")
                        && !claim.starts_with("先证")
                        && !claim.starts_with('令')
                        && !claim.starts_with("立定曰")
                        && !claim.contains("而归")
                        && !claim.contains("为枝")
                    {
                        return (Some(String::from(claim)), rest);
                    }
                    return (None, after_colon);
                }
            }
            _ => {}
        }
    }
    (None, after_colon)
}

fn parse_linear_proof_sequence(text: &str) -> Result<Vec<ProofStep>, Wen4ElabError> {
    let mut out = Vec::new();
    for seg in split_proof_segments(text) {
        let mut seg = seg.trim().trim_end_matches('。').trim();
        if seg.is_empty() {
            continue;
        }
        // Handle leading `令<var>为<expr>，<rest>` cleanly even inside nested blocks
        while let Some(after_ling) = seg.strip_prefix('令') {
            if let Some(comma) = find_top_level_char(after_ling, '，') {
                let bind_clause = after_ling[..comma].trim();
                if let Some(wei) = bind_clause.find('为') {
                    out.push(ProofStep::LocalLet {
                        var: String::from(bind_clause[..wei].trim()),
                        expr: String::from(bind_clause[wei + '为'.len_utf8()..].trim()),
                    });
                    seg = after_ling[comma + '，'.len_utf8()..].trim();
                    continue;
                }
            }
            break;
        }
        if seg.is_empty() {
            continue;
        }

        // `循<target>而归：...合归`
        if let Some(after_xun) = seg.strip_prefix('循') {
            if let Some(er_gui) = after_xun.find("而归：") {
                let target = String::from(after_xun[..er_gui].trim());
                let inner = after_xun[er_gui + "而归：".len()..].trim();
                let inner = inner
                    .strip_suffix("合归。")
                    .or_else(|| inner.strip_suffix("合归"))
                    .unwrap_or(inner)
                    .trim();
                let branches = parse_induction_branches(inner)?;
                out.push(ProofStep::Induction { target, branches });
                continue;
            }
        }

        // `分<target>为枝：...合归`
        if let Some(after_fen) = seg.strip_prefix('分') {
            if let Some(wei_zhi) = after_fen.find("为枝：") {
                let target = String::from(after_fen[..wei_zhi].trim());
                let inner = after_fen[wei_zhi + "为枝：".len()..].trim();
                let inner = inner
                    .strip_suffix("合归。")
                    .or_else(|| inner.strip_suffix("合归"))
                    .unwrap_or(inner)
                    .trim();
                let branches = parse_case_branches(inner)?;
                out.push(ProofStep::CaseSplit { target, branches });
                continue;
            }
        }

        // `反设<hyp>：...遂悖` or `反设<hyp>，...遂悖`
        if let Some(after_fan) = seg.strip_prefix("反设") {
            let sep = after_fan.find(|c| c == '：' || c == '，').ok_or_else(|| {
                Wen4ElabError::new("E-WEN4-SYNTAX", "反设 missing '：' or '，'")
            })?;
            let sep_len = after_fan[sep..].chars().next().unwrap().len_utf8();
            let hyp_label = String::from(after_fan[..sep].trim());
            let inner = after_fan[sep + sep_len..].trim();
            if !inner.contains("遂悖") {
                return Err(Wen4ElabError::new(
                    "E-WEN4-SYNTAX",
                    "反设 refutation block must conclude with '遂悖'",
                ));
            }
            let uses_dne = inner.contains("双否消") || inner.contains("排中");
            let has_dec_witness = inner.contains("可判见证") || inner.contains("可判");
            let inner_clean = inner
                .trim_end_matches('。')
                .trim_end_matches("遂悖")
                .trim_end_matches('，')
                .trim();
            let inner_steps = parse_linear_proof_sequence(inner_clean)?;
            out.push(ProofStep::Refutation {
                hyp_label,
                uses_dne,
                has_dec_witness,
                steps: inner_steps,
            });
            continue;
        }

        // `先证<name>：<steps>小毕` or `先证<name>：<claim>：<steps>小毕`
        if let Some(after) = seg.strip_prefix("先证") {
            if let Some(colon) = find_top_level_char(after, '：') {
                let name = String::from(after[..colon].trim());
                let inner_raw = after[colon + '：'.len_utf8()..].trim();
                let inner_raw = inner_raw.strip_suffix("小毕").unwrap_or(inner_raw).trim();
                let (claim, inner_body) = try_split_sublemma_claim(inner_raw);
                let inner_steps = parse_linear_proof_sequence(inner_body)?;
                out.push(ProofStep::SubLemma {
                    name,
                    claim,
                    steps: inner_steps,
                });
                continue;
            }
        }

        // Local `立定曰` inside proof (see `02` `立定曰移轨，入步属自然数，谓轨于继步`)
        if let Some(after) = seg.strip_prefix("立定曰") {
            if let Ok(TopDecl::Def {
                name,
                params,
                body: Some(b),
                ..
            }) = parse_def_decl(after)
            {
                out.push(ProofStep::LocalDef {
                    name,
                    params,
                    body: b,
                });
                continue;
            }
        }

        // Split comma-level tactics within a single sentence
        for clause in split_tactic_clauses(seg) {
            let c = clause.trim();
            if c.is_empty() {
                continue;
            }
            if c == "得自同" || c == "由自同" || c == "自同" {
                out.push(ProofStep::Refl);
            } else if c == "得左枝" || c == "取左枝" {
                out.push(ProofStep::SplitLeft);
            } else if c == "得右枝" || c == "取右枝" {
                out.push(ProofStep::SplitRight);
            } else if let Some(after) = c.strip_prefix("算得") {
                out.push(ProofStep::Arith {
                    claim: String::from(after.trim()),
                });
            } else if let Some(after) = c.strip_prefix("合证") {
                out.push(ProofStep::Conjoin {
                    detail: String::from(after.trim()),
                });
            } else if c.contains("升格为用") {
                out.push(ProofStep::PromoteToYong {
                    detail: String::from(c),
                });
            } else if let Some(after) = c.strip_prefix('易') {
                if let Some(w) = find_top_level_char(after, '为') {
                    out.push(ProofStep::Rewrite {
                        lhs: String::from(after[..w].trim()),
                        rhs: String::from(after[w + '为'.len_utf8()..].trim()),
                    });
                } else {
                    out.push(ProofStep::Rewrite {
                        lhs: String::from(after.trim()),
                        rhs: String::new(),
                    });
                }
            } else if let Some(after) = c.strip_prefix('取') {
                if let Some(t) = find_top_level_char(after, '同') {
                    out.push(ProofStep::Witness {
                        var: String::from(after[..t].trim()),
                        expr: String::from(after[t + '同'.len_utf8()..].trim()),
                    });
                }
            } else if let Some(after) = c.strip_prefix('由') {
                if let Some(yi_pos) = find_top_level_pat_str(after, "，易") {
                    let prem = after[..yi_pos].trim();
                    let yi_rest = &after[yi_pos + "，易".len()..];
                    out.push(ProofStep::Deduce {
                        premises: prem
                            .split('、')
                            .map(|p| String::from(p.trim()))
                            .filter(|p| !p.is_empty())
                            .collect(),
                        conclusion: String::new(),
                    });
                    if let Some(w) = find_top_level_char(yi_rest, '为') {
                        out.push(ProofStep::Rewrite {
                            lhs: String::from(yi_rest[..w].trim()),
                            rhs: String::from(yi_rest[w + '为'.len_utf8()..].trim()),
                        });
                    }
                } else if let Some(de) = find_top_level_pat_str(after, "，得") {
                    let prems = after[..de]
                        .split('、')
                        .map(|p| String::from(p.trim()))
                        .collect();
                    let concl = String::from(after[de + "，得".len()..].trim());
                    out.push(ProofStep::Deduce {
                        premises: prems,
                        conclusion: concl,
                    });
                } else if let Some(de) = find_top_level_char(after, '得') {
                    let prems = after[..de]
                        .split('、')
                        .map(|p| String::from(p.trim()))
                        .collect();
                    let concl = String::from(after[de + '得'.len_utf8()..].trim());
                    out.push(ProofStep::Deduce {
                        premises: prems,
                        conclusion: concl,
                    });
                } else {
                    // `由A、B`, e.g. the citation before `，算得…`: one premise per `、` item.
                    out.push(ProofStep::Deduce {
                        premises: after
                            .split('、')
                            .map(|p| String::from(p.trim()))
                            .filter(|p| !p.is_empty())
                            .collect(),
                        conclusion: String::new(),
                    });
                }
            } else if let Some(after) = c.strip_prefix('得') {
                out.push(ProofStep::Deduce {
                    premises: Vec::new(),
                    conclusion: String::from(after.trim()),
                });
            } else if c.contains("算得") {
                if let Some(idx) = c.find("算得") {
                    out.push(ProofStep::Arith {
                        claim: String::from(c[idx + "算得".len()..].trim()),
                    });
                }
            } else if c.contains("合证") {
                if let Some(idx) = c.find("合证") {
                    out.push(ProofStep::Conjoin {
                        detail: String::from(c[idx + "合证".len()..].trim()),
                    });
                }
            } else {
                out.push(ProofStep::Deduce {
                    premises: Vec::new(),
                    conclusion: String::from(c),
                });
            }
        }
    }
    Ok(out)
}

fn find_top_level_pat_str(s: &str, pat: &str) -> Option<usize> {
    let mut q_depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            _ if q_depth == 0 && s[idx..].starts_with(pat) => return Some(idx),
            _ => {}
        }
    }
    None
}

/// Split a proof block by top-level `；` or `。` without breaking inside `「…」`, `先证…小毕`,
/// `反设…遂悖`, or `而归：/为枝：…合归`.
fn split_proof_segments(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut q_depth = 0usize;
    let mut sub_depth = 0usize;
    let mut branch_depth = 0usize;
    let mut ref_depth = 0usize;
    let mut pos = 0usize;
    while pos < text.len() {
        let sub = &text[pos..];
        let ch = sub.chars().next().unwrap();
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            _ if q_depth == 0 => {
                if sub.starts_with("先证") {
                    sub_depth += 1;
                    pos += "先证".len();
                    continue;
                }
                if sub.starts_with("小毕") && sub_depth > 0 {
                    sub_depth -= 1;
                    pos += "小毕".len();
                    continue;
                }
                if sub.starts_with("反设") {
                    ref_depth += 1;
                    pos += "反设".len();
                    continue;
                }
                if sub.starts_with("遂悖") && ref_depth > 0 {
                    ref_depth -= 1;
                    pos += "遂悖".len();
                    continue;
                }
                if sub.starts_with("而归：") || sub.starts_with("为枝：") {
                    branch_depth += 1;
                } else if sub.starts_with("合归") && branch_depth > 0 {
                    branch_depth -= 1;
                }
                if sub_depth == 0
                    && branch_depth == 0
                    && ref_depth == 0
                    && (ch == '；' || ch == '。')
                {
                    out.push(&text[start..pos]);
                    start = pos + ch.len_utf8();
                }
            }
            _ => {}
        }
        pos += ch.len_utf8();
    }
    if start < text.len() {
        out.push(&text[start..]);
    }
    out
}

/// Split a single proof sentence into tactic clauses while keeping `「…」`, `由…，得…`, and `由…，易…` intact.
fn split_tactic_clauses(seg: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut pos = 0usize;
    let mut q_depth = 0usize;
    let mut saw_you = false;
    while pos < seg.len() {
        let sub = &seg[pos..];
        let ch = sub.chars().next().unwrap();
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            _ if q_depth == 0 => {
                if pos == start && ch == '由' {
                    saw_you = true;
                }
                if ch == '，' {
                    let after = &seg[pos + ch.len_utf8()..];
                    if saw_you && (after.starts_with('得') || after.starts_with('易')) {
                        saw_you = false;
                        pos += ch.len_utf8();
                        continue;
                    }
                    if after.starts_with("算得")
                        || after.starts_with("合证")
                        || after.starts_with("得自同")
                        || after.starts_with("自同")
                        || after.starts_with("得左枝")
                        || after.starts_with("取左枝")
                        || after.starts_with("得右枝")
                        || after.starts_with("取右枝")
                        || after.starts_with('易')
                        || after.starts_with('由')
                        || after.starts_with('得')
                        || after.starts_with('取')
                        || after.starts_with("消去")
                        || after.starts_with("于每循步算得")
                        || after.starts_with("合算")
                    {
                        out.push(&seg[start..pos]);
                        start = pos + ch.len_utf8();
                        saw_you = after.starts_with('由');
                    }
                }
            }
            _ => {}
        }
        pos += ch.len_utf8();
    }
    if start < seg.len() {
        out.push(&seg[start..]);
    }
    out
}
