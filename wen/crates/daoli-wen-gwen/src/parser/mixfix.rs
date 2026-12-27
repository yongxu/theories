//! Mixfix pattern parsing, notation/precedence declarations, Han segmentation checks, and infix chains.

use super::*;

/// Check if an unspaced Han identifier could ambiguously split into >= 2
/// sequences of known vocabulary words / notation symbols (Rule A1 / G6).
pub(super) fn check_han_segmentation_ambiguity(
    word: &str,
    pos: usize,
    known_words: &BTreeSet<String>,
    notation_syms: &BTreeSet<String>,
) -> R<()> {
    // Only relevant for multi-char pure-Han runs that are NOT single-char.
    if word.chars().count() < 2
        || !word.chars().all(|c| {
            matches!(
                c as u32,
                0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0xF900..=0xFAFF | 0x20000..=0x323AF
            )
        })
    {
        return Ok(());
    }
    // Gather every vocabulary word (registered names + active notation words) that occurs as a substring.
    let mut vocab: Vec<&str> = Vec::new();
    for w in known_words.iter().chain(notation_syms.iter()) {
        if !w.is_empty() && word.contains(w.as_str()) {
            vocab.push(w.as_str());
        }
    }
    vocab.sort_unstable();
    vocab.dedup();
    if vocab.is_empty() {
        return Ok(());
    }

    // DP: enumerate up to 3 distinct segmentations of `word` using `vocab` where at least one
    // notation symbol is used in a split (or the whole word is also a valid name while a
    // multi-word split with a notation symbol exists).
    let n = word.len();
    let mut dp: Vec<Vec<Vec<&str>>> = vec![Vec::new(); n + 1];
    dp[0].push(Vec::new());
    for i in 0..n {
        if dp[i].is_empty() || !word.is_char_boundary(i) {
            continue;
        }
        let rest = &word[i..];
        for &v in &vocab {
            if rest.starts_with(v) {
                let j = i + v.len();
                let mut added = Vec::new();
                for seq in &dp[i] {
                    if dp[j].len() + added.len() >= 3 {
                        break;
                    }
                    let mut s2 = seq.clone();
                    s2.push(v);
                    added.push(s2);
                }
                dp[j].extend(added);
            }
        }
    }

    let splits: Vec<&Vec<&str>> = dp[n]
        .iter()
        .filter(|seq| seq.len() >= 2 || (seq.len() == 1 && known_words.contains(seq[0])))
        .collect();

    let has_note_split = splits
        .iter()
        .any(|seq| seq.len() >= 2 && seq.iter().any(|w| notation_syms.contains(*w)));

    if splits.len() >= 2 && has_note_split {
        let rename = match known_words.contains(word) {
            true => format!("；若说的是名叫「{word}」的那一条，请给它换个名字（或用它的另一个名字）"),
            false => String::new(),
        };
        return Err(ParseError::new(
            "E-GEN-AMBIGUOUS",
            pos,
            format!(
                "规则 A1 拒收词界歧义：「{}」可切分为「{}」或「{}」，请加空格或括号消除歧义{rename}",
                word,
                splits[0].join(" | "),
                splits[1].join(" | ")
            ),
        ));
    }
    Ok(())
}

/// Parse a mixfix pattern string (inside `「...」`) into `MixfixPart`s and slot names.
/// Its signs become signs of the text, so signs written together (`<=`) are one of their
/// own here, unless a longer one in force already has them.
pub(super) fn parse_mixfix_pattern(raw: &str, symbols: &BTreeSet<String>, pos: usize) -> R<(Vec<MixfixPart>, Vec<String>)> {
    let symbols = &symbols.iter().filter(|s| s.chars().count() > 1).cloned().collect();
    let toks = lex_general(raw, symbols)
        .map_err(|e| ParseError::new("E-GEN-LEX", pos + e.pos, e.msg))?;
    if toks.is_empty() {
        return Err(ParseError::new("E-GEN-NOTE", pos, "空的句式模板"));
    }
    let mut parts = Vec::new();
    let mut slots = Vec::new();
    for tk in toks {
        match tk.tok {
            GenTok::Slot(s) => {
                if let Some(rest) = s
                    .strip_prefix("定")
                    .filter(|r| r.starts_with(char::is_whitespace))
                    .or_else(|| s.strip_prefix("bind").filter(|r| r.starts_with(char::is_whitespace)))
                {
                    let rest = rest.trim();
                    let (bname, bty) = if let Some((lhs, rhs)) = rest.split_once(':').or_else(|| rest.split_once('：')) {
                        let lhs = lhs.trim();
                        let rhs = rhs.trim();
                        (lhs, Some(rhs))
                    } else {
                        (rest, None)
                    };
                    let valid_slot_ident = |w: &str| {
                        !w.is_empty()
                            && w != "_"
                            && !is_reserved(w)
                            && !w.chars().any(char::is_whitespace)
                            && lex_general(w, &BTreeSet::new())
                                .is_ok_and(|ts| matches!(&ts[..], [GenToken { tok: GenTok::Ident(id), .. }] if id == w))
                    };
                    if !valid_slot_ident(bname) {
                        return Err(ParseError::new(
                            "E-GEN-NOTE",
                            pos + tk.start,
                            format!("句式绑定槽名「{bname}」须为合法单个标识符（不得为保留词或 `_`）"),
                        ));
                    }
                    if let Some(ty_slot) = bty {
                        if !valid_slot_ident(ty_slot) {
                            return Err(ParseError::new(
                                "E-GEN-NOTE",
                                pos + tk.start,
                                format!("句式绑定类型槽名「{ty_slot}」须为合法单个标识符（不得为保留词或 `_`）"),
                            ));
                        }
                        if ty_slot == bname {
                            return Err(ParseError::new(
                                "E-GEN-NOTE",
                                pos + tk.start,
                                format!("句式绑定槽「定 {bname} : {ty_slot}」中变量槽与类型槽不能同名"),
                            ));
                        }
                        slots.push(String::from(bname));
                        slots.push(String::from(ty_slot));
                        parts.push(MixfixPart::Binder {
                            name: String::from(bname),
                            ty: Some(String::from(ty_slot)),
                        });
                    } else {
                        slots.push(String::from(bname));
                        parts.push(MixfixPart::Binder {
                            name: String::from(bname),
                            ty: None,
                        });
                    }
                } else {
                    if s.chars().any(|c| c.is_whitespace() || c == ':' || c == '：') {
                        return Err(ParseError::new(
                            "E-GEN-NOTE",
                            pos + tk.start,
                            format!("句式占位符「〔{s}〕」含空格或冒号；若要声明绑定槽请写「〔定 x〕」或「〔定 x : T〕」"),
                        ));
                    }
                    slots.push(s.clone());
                    parts.push(MixfixPart::Hole(s));
                }
            }
            GenTok::Ident(s) if s == "_" || (parts.is_empty() && opens_form(&s)) => {
                return Err(ParseError::new(
                    "E-GEN-RESERVED",
                    pos + tk.start,
                    format!("以「{s}」开头的句子总先按语言自己的句法读，句式不能以它开头；`_` 也不能作句式里的词"),
                ));
            }
            GenTok::Ident(s) | GenTok::Sym(s) => {
                parts.push(MixfixPart::Lit(s));
            }
            GenTok::Comma => parts.push(MixfixPart::Lit(String::from("，"))),
            GenTok::Arrow => parts.push(MixfixPart::Lit(String::from("→"))),
            GenTok::Pause => parts.push(MixfixPart::Lit(String::from("、"))),
            other => {
                return Err(ParseError::new(
                    "E-GEN-NOTE",
                    pos + tk.start,
                    format!("句式模板中不支持此记号：{:?}", other),
                ));
            }
        }
    }
    Ok((parts, slots))
}

impl<'a> Parser<'a> {
    pub(super) fn parse_op_notation(&mut self) -> R<Stmt> {
        let fixity = if self.eat_ident("前缀") || self.eat_ident("prefix") {
            Fixity::Prefix
        } else if self.eat_ident("中缀") || self.eat_ident("infix") {
            Fixity::Infix
        } else if self.eat_ident("后缀") || self.eat_ident("postfix") {
            Fixity::Postfix
        } else {
            return self.err("E-GEN-NOTE", "记法须指明「前缀」「中缀」或「后缀」");
        };

        let (symbol, slots) = match fixity {
            Fixity::Prefix => {
                let sym = self.expect_op_symbol()?;
                let s0 = self.expect_slot()?;
                (sym, vec![s0])
            }
            Fixity::Infix => {
                let s0 = self.expect_slot()?;
                let sym = self.expect_op_symbol()?;
                let s1 = self.expect_slot()?;
                (sym, vec![s0, s1])
            }
            Fixity::Postfix => {
                let s0 = self.expect_slot()?;
                let sym = self.expect_op_symbol()?;
                (sym, vec![s0])
            }
        };
        self.expect(&GenTok::Assign, "`:=`")?;
        let saved = self.allow_slots;
        self.allow_slots = true;
        let body = self.parse_expr_until(&[GenTok::Stop]);
        self.allow_slots = saved;
        let body = body?;
        Ok(Stmt::Notation(OpNotation { fixity, symbol, slots, body }))
    }

    pub(super) fn expect_slot(&mut self) -> R<String> {
        match self.peek() {
            Some(GenTok::Slot(s)) => {
                let s = s.clone();
                self.i += 1;
                Ok(s)
            }
            other => self.err("E-GEN-NOTE", format!("期望〔占位符〕，实得 {:?}", other)),
        }
    }

    pub(super) fn parse_mixfix_decl(&mut self) -> R<Stmt> {
        let pat_pos = self.pos();
        let raw_pattern = match self.peek() {
            Some(GenTok::Quote(s)) | Some(GenTok::Str(s)) => {
                let s = s.clone();
                self.i += 1;
                s
            }
            other => return self.err("E-GEN-NOTE", format!("句曰后须跟「模板」，实得 {:?}", other)),
        };
        let (parts, slots) = parse_mixfix_pattern(&raw_pattern, self.notations.extra_symbols(), pat_pos)?;
        self.expect(&GenTok::Assign, "`:=`")?;
        let saved = self.allow_slots;
        self.allow_slots = true;
        let body = self.parse_expr_until(&[GenTok::Stop]);
        self.allow_slots = saved;
        let body = body?;
        Ok(Stmt::Mixfix(MixfixTemplate { raw_pattern, parts, slots, body }))
    }

    pub(super) fn parse_prec_decl(&mut self) -> R<Stmt> {
        let op1 = self.expect_op_symbol()?;
        if self.eat_ident("先于") || self.eat_ident("tighter") {
            let op2 = self.expect_op_symbol()?;
            Ok(Stmt::PrecOrder { tighter: op1, looser: op2 })
        } else if self.eat_ident("左结合") || self.eat_ident("left") {
            Ok(Stmt::PrecAssoc { op: op1, assoc: Assoc::Left })
        } else if self.eat_ident("右结合") || self.eat_ident("right") {
            Ok(Stmt::PrecAssoc { op: op1, assoc: Assoc::Right })
        } else if self.eat_ident("不结合") || self.eat_ident("nonassoc") {
            Ok(Stmt::PrecAssoc { op: op1, assoc: Assoc::NonAssoc })
        } else {
            self.err(
                "E-GEN-PREC",
                "定读后须写「<算符1> 先于 <算符2>」或「<算符> 左结合/右结合/不结合」",
            )
        }
    }

    pub(super) fn parse_derived_rule(&mut self) -> R<Stmt> {
        let name = self.expect_ident("推法名")?;
        if !self.eat_ident("依") && !self.eat_ident("from") {
            return self.err("E-GEN-RULE", "推曰须以「依 <已证律名>」指明核验根据（零无证公理）");
        }
        let theorem = self.expect_ident("已证律名")?;
        let mut params = Vec::new();
        let mut body = None;
        if self.eat(&GenTok::LParen) {
            while !self.at(&GenTok::RParen) {
                params.push(self.expect_ident("规则参数名")?);
                if !self.eat(&GenTok::Comma) && !self.eat(&GenTok::Pause) {
                    break;
                }
            }
            self.expect(&GenTok::RParen, "`)`")?;
            if self.eat(&GenTok::Assign) {
                let saved = self.allow_slots;
                self.allow_slots = true;
                let expr = self.parse_expr_until(&[GenTok::Stop]);
                self.allow_slots = saved;
                body = Some(expr?);
            }
        }
        Ok(Stmt::DerivedRule { name, theorem, params, body })
    }

    pub(super) fn parse_ask_readings(&mut self) -> R<Stmt> {
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let params = self.parse_param_list()?;
        self.expect(&GenTok::Colon, "`:`")?;
        // Read flat top-level infix chain without consulting precedence table!
        let mut operands = Vec::new();
        let mut operand_labels = Vec::new();
        let mut ops = Vec::new();
        let start_tok = self.i;
        let first = self.parse_prefix_app_term(&[GenTok::Stop], &[], &[])?;
        let end_tok = self.i;
        operand_labels.push(self.slice_text(start_tok, end_tok));
        operands.push(first);
        while let Some(sym) = self.peek_infix_symbol() {
            ops.push(sym);
            self.i += 1;
            let s = self.i;
            let rhs = self.parse_prefix_app_term(&[GenTok::Stop], &[], &[])?;
            let e = self.i;
            operand_labels.push(self.slice_text(s, e));
            operands.push(rhs);
        }
        if ops.is_empty() {
            return self.err("E-GEN-ASK", "问读表达式须包含至少一个顶层中缀算符");
        }
        let trees = enumerate_all_groupings(&ops)
            .map_err(|e| ParseError::new(e.code, self.pos(), e.msg))?;
        let mut groupings = Vec::with_capacity(trees.len());
        for tree in trees {
            let term = self.materialize_group_tree(&tree, &operands, 0)?;
            groupings.push((tree, term));
        }
        Ok(Stmt::AskReadings { univs, params, operands, operand_labels, ops, groupings })
    }

    pub(super) fn parse_fill_back(&mut self) -> R<Stmt> {
        let orig_name = self.expect_ident("原定义名")?;
        if !self.eat_ident("依") && !self.eat_ident("from") {
            return self.err("E-GEN-FILLBACK", "回填核对须写「回填核对 <原名> 依 <泛化名> (<实参…>)」");
        }
        let gen_name = self.expect_ident("泛化定义名")?;
        self.expect(&GenTok::LParen, "`(`")?;
        // The arguments may use the variables that 于 gives after them.
        let args_at = self.i;
        self.i = self.find_span_end(self.i, &[], &[], &[]);
        self.expect(&GenTok::RParen, "`)`")?;
        let extra_params = if self.eat_ident("于") || self.eat_ident("at") {
            self.parse_param_list()?
        } else {
            Vec::new()
        };
        let args_after = core::mem::replace(&mut self.i, args_at);
        let mut concrete_args = Vec::new();
        if !self.at(&GenTok::RParen) {
            loop {
                concrete_args.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                if !self.eat(&GenTok::Comma) {
                    break;
                }
            }
        }
        self.expect(&GenTok::RParen, "`)`")?;
        self.i = args_after;
        let label = if self.eat_ident("名") {
            Some(self.new_name("核对律名")?)
        } else {
            None
        };
        let proof = if self.eat_ident("证") || self.eat_ident("proof") || self.at(&GenTok::Assign) {
            self.eat(&GenTok::Assign);
            Some(self.parse_expr_until(&[GenTok::Stop])?)
        } else {
            None
        };
        Ok(Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label })
    }

    pub(super) fn slice_text(&self, start_tok: usize, end_tok: usize) -> String {
        if start_tok >= end_tok || start_tok >= self.toks.len() {
            return String::new();
        }
        let b0 = self.toks[start_tok].start;
        let b1 = self.toks[end_tok - 1].end;
        String::from(self.src[b0..b1].trim())
    }

    /// Peek if the current token is a registered infix operator (and not in the stop set).
    pub(super) fn peek_infix_symbol(&self) -> Option<String> {
        match self.peek()? {
            GenTok::Sym(s) | GenTok::Ident(s) if self.notations.has_infix(s) => Some(s.clone()),
            _ => None,
        }
    }

    /// Parse a chain `e_0 op_1 e_1 ... op_k e_k` and resolve it STRICTLY via `PrecTable::resolve_chain` (Rule A1).
    pub(super) fn parse_infix_chain(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        let first = self.parse_prefix_app_term(stops, stop_idents, stop_syms)?;
        let mut operands = vec![first];
        let mut ops = Vec::new();
        while !self.at_stop_set(stops, stop_idents, stop_syms) {
            let Some(op) = self.peek_infix_symbol() else {
                break;
            };
            ops.push(op);
            self.i += 1;
            operands.push(self.parse_prefix_app_term(stops, stop_idents, stop_syms)?);
        }
        if ops.is_empty() {
            return operands
                .pop()
                .ok_or_else(|| ParseError::new("E-GEN-PARSE", self.pos(), "中缀表达式缺少操作数"));
        }
        let tree = self
            .prec
            .resolve_chain(&ops)
            .map_err(|e| ParseError::new(e.code, self.pos(), e.msg))?;
        self.materialize_group_tree(&tree, &operands, 0)
    }

    /// `above`: how many signs are around it.
    pub(super) fn materialize_group_tree(&self, tree: &GroupTree, operands: &[GenTerm], above: u32) -> R<GenTerm> {
        self.not_too_long(above)?;
        match tree {
            GroupTree::Leaf(i) => Ok(operands[*i].clone()),
            GroupTree::Node { op, left, right, .. } => {
                let l = self.materialize_group_tree(left, operands, above + 1)?;
                let r = self.materialize_group_tree(right, operands, above + 1)?;
                let Some(note) = self.notations.get_infix(op) else {
                    return self.err("E-GEN-NOTE", format!("未注册的中缀记法「{}」", op));
                };
                Ok(self.notations.fill(&note.body, &note.slots, note.words(), vec![l, r]))
            }
        }
    }

    /// Signs in a row (甲 ∧ 乙 ∧ …) stand in one another, though no bracket is written. Half as
    /// many are already more than can be printed and read back.
    pub(super) fn not_too_long(&self, signs: u32) -> R<()> {
        match signs > 2 * MAX_PARSE_DEPTH {
            true => self.err("E-GEN-DEPTH", "一句里连用的符号太多，超过了上限；请分成几句，或把其中一段立成定义"),
            false => Ok(()),
        }
    }
}
