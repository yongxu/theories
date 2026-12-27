//! Expression, form, span-boundary, application, and atom parsing.

use super::super::notation::{GenPat, GenTacticArm, GenTacticStep};
use super::*;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------ expressions

    pub(super) fn at_stop_set(&self, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> bool {
        self.is_stop(self.i, stops, stop_idents, stop_syms)
    }

    pub(super) fn is_stop(&self, at: usize, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> bool {
        let Some(tk) = self.toks.get(at).map(|t| &t.tok) else {
            return true;
        };
        if stops.contains(tk) {
            return true;
        }
        match tk {
            GenTok::Ident(s) => stop_idents.contains(&s.as_str()),
            GenTok::Sym(s) => stop_syms.contains(&s.as_str()),
            _ => false,
        }
    }

    pub(super) fn parse_expr_until(&mut self, stops: &[GenTok]) -> R<GenTerm> {
        self.parse_part(stops, &[], &[], stops)
    }

    pub(super) fn parse_expr_until_ident_or(&mut self, idents: &[&str], stops: &[GenTok]) -> R<GenTerm> {
        self.parse_part(stops, idents, &[], stops)
    }

    pub(super) fn parse_expr_until_sym_or(&mut self, syms: &[&str], stops: &[GenTok]) -> R<GenTerm> {
        self.parse_part(stops, &[], syms, &[])
    }

    pub(super) fn parse_expr_until_ident_or_sym(
        &mut self,
        idents: &[&str],
        syms: &[&str],
        stops: &[GenTok],
    ) -> R<GenTerm> {
        self.parse_part(stops, idents, syms, &[])
    }

    /// Read the part at hand as far as one of the stops. `goes_on` are the stops after which
    /// the text can go on (any of `idents` and `syms` can be, too).
    ///
    /// A stop may instead belong to the part: a pattern has the same word, or a form begun in
    /// the part takes it, as ∀ does its `，`. So each place where the part may end is tried,
    /// and one place must be left. What was read, or why not, is kept: the readings of
    /// a sentence meet the same brackets many times.
    pub(super) fn parse_part(&mut self, stops: &[GenTok], idents: &[&str], syms: &[&str], goes_on: &[GenTok]) -> R<GenTerm> {
        let edge = self.find_span_end(self.i, &[GenTok::Stop], &[], &[]);
        let place = (self.i, edge, self.shared.given.borrow().clone(), format!("{stops:?}{idents:?}{syms:?}"));
        let known = self.shared.parts.borrow().get(&place).cloned();
        let (end, read) = match known {
            Some(known) => known,
            None => {
                let read = self.parse_part_new(stops, idents, syms, goes_on);
                // What stands around an open part is not read: nobody knows how far it goes.
                if matches!(&read, Err(e) if e.leaves_reading_open()) {
                    self.i = self.toks.len();
                }
                self.shared.parts.borrow_mut().insert(place, (self.i, read.clone()));
                (self.i, read)
            }
        };
        self.i = end;
        read
    }

    pub(super) fn parse_part_new(
        &mut self,
        stops: &[GenTok],
        idents: &[&str],
        syms: &[&str],
        goes_on: &[GenTok],
    ) -> R<GenTerm> {
        let start = self.i;
        let mut cut = self.find_span_end(start, stops, idents, syms);
        let mut found = None;
        loop {
            if let Some(term) = self.read_blank(start, cut)? {
                if found.is_some() {
                    return Err(ParseError::new(
                        "E-GEN-AMBIGUOUS",
                        self.base_offset + self.toks[start].start,
                        "规则 A1 拒收：句式里的词或符号又可结束这一段，这一段止于何处有两种读法，请加括号",
                    ));
                }
                found = Some((cut, term));
            }
            if !self.may_belong_to_part(start, cut, syms) {
                break;
            }
            // A stop that opens a bracket belongs to the part with the whole bracket.
            let mut from = cut + 1;
            if self.toks[cut].tok == GenTok::LBrace {
                from = self.find_span_end(from, &[], &[], &[]) + 1;
            }
            cut = self.find_span_end(from, stops, idents, syms);
            if cut >= self.toks.len() || !self.is_stop(cut, goes_on, idents, syms) {
                break;
            }
        }
        if let Some((end, term)) = found {
            self.i = end;
            return Ok(term);
        }
        // It cannot be read to a stop. Read as far as it goes, to say what is wrong or let
        // the caller say what is missing.
        let term = self.parse_expr_bounded(stops, idents, syms)?;
        if self.at_stop_set(stops, idents, syms) && self.read_blank(start, self.i)?.is_none() {
            return self.err("E-GEN-SYNTAX", "这一段照语法读不通，请加括号");
        }
        Ok(term)
    }

    /// Can the stop at `cut` be inside the part begun at `start`?
    pub(super) fn may_belong_to_part(&self, start: usize, cut: usize, syms: &[&str]) -> bool {
        let Some(stop) = self.toks.get(cut).map(|t| &t.tok) else { return false };
        // `{x : A}` holds variables; the branches of 析 never look like that.
        let here = self.part(cut, self.toks.len());
        if here.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace) {
            return true;
        }
        if token_lit(stop).is_some_and(|l| self.is_pattern_word(l) && !syms.contains(&l)) {
            return true;
        }
        let outside = self.outside_brackets(start, cut);
        (start..cut).any(|at| outside[at - start] && takes(&self.toks[at].tok, stop))
    }


    pub(super) fn parse_expr_bounded(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        self.enter()?;
        let given = self.shared.given.borrow().len();
        let r = self.parse_expr_inner(stops, stop_idents, stop_syms);
        // The variables given inside are not seen after it.
        self.shared.given.borrow_mut().truncate(given);
        self.leave();
        r
    }

    /// A form that takes in all that follows it, if one starts here. It is apart from
    /// `parse_expr_inner` so that brackets inside brackets do not carry its variables along.
    #[inline(never)]
    pub(super) fn parse_form(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<Option<GenTerm>> {
        // 1. Binder forms: ∀ / 凡, ∃ / 存在, λ / fun / 函, let / 置, 改, fix / 驻, 步证 / 起, 换 / 逆换, 拆
        if self.eat(&GenTok::Forall) || self.eat_ident("凡") || self.eat_ident("forall") {
            let binders = self.parse_quant_binders()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "∀/凡 后须至少有一个参数组或绑定名，如 `(x : T)`、`{x : T}` 或 `x,`");
            }
            self.eat(&GenTok::Comma);
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Forall { binders, body: Box::new(body) }));
        }
        if self.eat(&GenTok::Exists) || self.eat_ident("存在") || self.eat_ident("exists") {
            let binders = self.parse_quant_binders()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "∃/存在 后须至少有一个参数组或绑定名，如 `(x : T)`、`{x : T}` 或 `x,`");
            }
            self.eat(&GenTok::Comma);
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            let folded = binders.into_iter().rev().fold(body, |acc, b| {
                let ty = b.ty.clone();
                GenTerm::App {
                    head: Box::new(GenTerm::Inst {
                        name: String::from("有"),
                        levels: vec![GenLevel::InferSortOf(Box::new(ty.clone()))],
                    }),
                    args: vec![
                        ty,
                        GenTerm::Fun { binders: vec![b], body: Box::new(acc) },
                    ],
                }
            });
            return Ok(Some(folded));
        }
        if self.eat(&GenTok::Lambda) || self.eat_ident("fun") || self.eat_ident("函") {
            let binders = self.parse_lambda_binders()?;
            if binders.is_empty() {
                return self.err("E-GEN-SYNTAX", "λ/函 后须至少有一个参数组或绑定名，如 `(x : T)` 或 `x`");
            }
            if !self.eat(&GenTok::FatArrow) && !self.eat(&GenTok::MapsTo) {
                self.eat(&GenTok::Comma);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Fun { binders, body: Box::new(body) }));
        }
        if self.eat_ident("let") || self.eat_ident("置") {
            let (name, origin) = self.bind_ident_or_slot("局部变量名")?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ty = self.parse_expr_until_ident_or(&["为"], &[GenTok::Assign])?;
            if !self.eat(&GenTok::Assign) && !self.eat_ident("为") {
                return self.err("E-GEN-SYNTAX", "let/置 后须用 `:=` 或「为」给出定义值");
            }
            let val = self.parse_expr_until_ident_or(&["in"], &[GenTok::Semi, GenTok::Comma])?;
            if !self.eat_ident("in") && !self.eat(&GenTok::Semi) {
                self.eat(&GenTok::Comma);
            }
            if origin == BinderOrigin::Own {
                self.give(&name);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Let {
                name,
                ty: Box::new(ty),
                val: Box::new(val),
                body: Box::new(body),
                origin,
            }));
        }
        if self.eat_ident("改") || self.eat_ident("change") {
            let mut names = vec![self.expect_ident("所改的名字")?];
            while self.eat(&GenTok::Pause) {
                names.push(self.expect_ident("所改的名字")?);
            }
            if !self.eat_ident("为") {
                return self.err("E-GEN-SYNTAX", "「改」须写作「改 名 为 值; …」；几样一起改，写「改 甲、乙 为 值、值; …」");
            }
            let mut vals = Vec::new();
            loop {
                vals.push(self.parse_expr_until(&[GenTok::Pause, GenTok::Semi, GenTok::Comma])?);
                if !self.eat(&GenTok::Pause) {
                    break;
                }
            }
            if names.len() != vals.len() {
                return self.err("E-GEN-SYNTAX", format!("「改」了 {} 样，却给了 {} 个值", names.len(), vals.len()));
            }
            if !self.eat(&GenTok::Semi) && !self.eat(&GenTok::Comma) {
                return self.err("E-GEN-SYNTAX", "「改 … 为 …」之后须用「;」或「，」接上所改的那段话");
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Change {
                what: names.into_iter().zip(vals).collect(),
                body: Box::new(body),
            }));
        }
        if self.eat_ident("驻") || self.eat_ident("fix") {
            self.expect(&GenTok::LParen, "`(`")?;
            let (name, origin) = self.bind_ident_or_slot("不动点名")?;
            self.expect(&GenTok::Colon, "`:`")?;
            let ty = self.parse_expr_until(&[GenTok::RParen])?;
            self.expect(&GenTok::RParen, "`)`")?;
            if origin == BinderOrigin::Own {
                self.give(&name);
            }
            if !self.eat(&GenTok::FatArrow) && !self.eat(&GenTok::MapsTo) {
                self.eat(&GenTok::Comma);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Fix { name, ty: Box::new(ty), body: Box::new(body), origin }));
        }
        if self.eat_ident("步证") {
            let braced = self.eat(&GenTok::LBrace);
            let c = self.parse_eq_chain()?;
            if braced {
                self.expect(&GenTok::RBrace, "`}`")?;
            }
            return Ok(Some(c));
        }
        if self.at_ident("起") {
            return self.parse_eq_chain().map(Some);
        }
        if self.eat_ident("换") {
            if self.eat(&GenTok::LBracket) {
                let steps = self.parse_rewrite_item_list()?;
                if !self.eat_ident("得") {
                    return self.err("E-GEN-SYNTAX", "换 [...] 后须写「得 <目标项>」");
                }
                let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
                return Ok(Some(GenTerm::RewriteChain { steps, body: Box::new(body) }));
            }
            let eq = self.parse_expr_slice_until_ident(stops, &["于", "得"], "换")?;
            let ctx = if self.eat_ident("于") {
                Some(Box::new(self.parse_expr_slice_until_ident(stops, &["得"], "换 … 于")?))
            } else {
                None
            };
            if !self.eat_ident("得") {
                return self.err("E-GEN-SYNTAX", "换 后须写「得 <目标项>」");
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Rewrite {
                eq: Box::new(eq),
                reverse: false,
                ctx,
                body: Box::new(body),
            }));
        }
        if self.eat_ident("逆换") {
            if self.at(&GenTok::LBracket) {
                return self.err(
                    "E-GEN-SYNTAX",
                    "不支持「逆换 [...]」，请在列表中为各项写「逆」，如「换 [逆 h1, ...] 得 ...」",
                );
            }
            let eq = self.parse_expr_slice_until_ident(stops, &["于", "得"], "逆换")?;
            let ctx = if self.eat_ident("于") {
                Some(Box::new(self.parse_expr_slice_until_ident(stops, &["得"], "逆换 … 于")?))
            } else {
                None
            };
            if !self.eat_ident("得") {
                return self.err("E-GEN-SYNTAX", "逆换 后须写「得 <目标项>」");
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Rewrite {
                eq: Box::new(eq),
                reverse: true,
                ctx,
                body: Box::new(body),
            }));
        }
        if self.eat_ident("拆") || self.eat_ident("unpack") {
            let scrutinee = self.parse_expr_slice_until_ident(stops, &["得", "as"], "拆/unpack")?;
            if !self.eat_ident("得") && !self.eat_ident("as") {
                return self.err("E-GEN-SYNTAX", "拆/unpack 后须写「得 (a, ...)」");
            }
            self.expect(&GenTok::LParen, "`(`")?;
            let mut binders = Vec::new();
            while !self.at(&GenTok::RParen) {
                let name = self.bind_ident("拆解绑定名")?;
                self.give(&name);
                binders.push(name);
                if !self.eat(&GenTok::Comma) && !self.eat(&GenTok::Pause) {
                    // allow space-separated binders too
                }
            }
            self.expect(&GenTok::RParen, "`)`")?;
            if !self.eat(&GenTok::Semi) && !self.eat(&GenTok::FatArrow) && !self.eat(&GenTok::MapsTo) {
                self.eat(&GenTok::Comma);
            }
            let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
            return Ok(Some(GenTerm::Unpack {
                scrutinee: Box::new(scrutinee),
                binders,
                body: Box::new(body),
            }));
        }

        // Dependent arrow or maps-to shorthand: `(x : A) → B`, `{x : A} → B`, `{x} → B`, or `(x : A) ↦ body`
        if (self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen))
            || (self.at(&GenTok::LBrace)
                && (self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
                    || self.looks_like_untyped_brace_group()))
        {
            let save = self.i;
            let given = self.shared.given.borrow().len();
            let binders = self.parse_param_list()?;
            if self.eat(&GenTok::Arrow) {
                let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
                return Ok(Some(GenTerm::Forall { binders, body: Box::new(body) }));
            }
            if self.eat(&GenTok::MapsTo) || self.eat(&GenTok::FatArrow) {
                let body = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
                return Ok(Some(GenTerm::Fun { binders, body: Box::new(body) }));
            }
            self.i = save;
            self.shared.given.borrow_mut().truncate(given);
        }
        Ok(None)
    }

    pub(super) fn parse_expr_inner(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        if let Some(form) = self.parse_form(stops, stop_idents, stop_syms)? {
            return Ok(form);
        }
        // Where the plain parser may miss a reading, count the readings of the whole part.
        let start = self.i;
        let end = self.find_span_end(start, stops, stop_idents, stop_syms);
        if start < end && self.needs_all_readings(start, end) {
            if let Some(term) = self.read_sentence(start, end)? {
                self.i = end;
                return Ok(term);
            }
        }
        self.parse_arrow_expr(stops, stop_idents, stop_syms)
    }

    /// The part up to a delimiter word such as the `得` of `拆` and `换`.
    pub(super) fn parse_expr_slice_until_ident(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        label: &str,
    ) -> R<GenTerm> {
        if self.find_span_end(self.i, stops, stop_idents, &[]) == self.i {
            return self.err("E-GEN-SYNTAX", format!("{label} 后缺少表达式"));
        }
        let expr = self.parse_part(stops, stop_idents, &[], &[])?;
        if !self.at_stop_set(stops, stop_idents, &[]) {
            return self.err("E-GEN-SYNTAX", format!("{label} 表达式未完整解析"));
        }
        Ok(expr)
    }

    /// Find the token index where the expression span from `start` terminates at top-level delimiter depth 0.
    pub(super) fn find_span_end(&self, start: usize, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> usize {
        let mut j = start;
        let mut p = 0usize;
        let mut b = 0usize;
        let mut c = 0usize;
        let mut a = 0usize;
        while j < self.toks.len() {
            let tk = &self.toks[j].tok;
            if p == 0 && b == 0 && c == 0 && a == 0 {
                if stops.contains(tk) {
                    break;
                }
                match tk {
                    GenTok::Ident(s) if stop_idents.contains(&s.as_str()) => break,
                    GenTok::Sym(s) if stop_syms.contains(&s.as_str()) => break,
                    _ => {}
                }
            }
            match tk {
                GenTok::LParen => p += 1,
                GenTok::RParen => {
                    if p == 0 {
                        break;
                    }
                    p -= 1;
                }
                GenTok::LBracket => b += 1,
                GenTok::RBracket => {
                    if b == 0 {
                        break;
                    }
                    b -= 1;
                }
                GenTok::LBrace => c += 1,
                GenTok::RBrace => {
                    if c == 0 {
                        break;
                    }
                    c -= 1;
                }
                GenTok::LAngle => a += 1,
                GenTok::RAngle => {
                    if a == 0 {
                        break;
                    }
                    a -= 1;
                }
                _ => {}
            }
            j += 1;
        }
        j
    }

    /// Does `(x : A) →`, `{x : A} →` or the same with `↦` or `=>` start at `at`?
    pub(super) fn binders_then_arrow(&self, at: usize, end: usize) -> bool {
        let mut j = at;
        let mut any = false;
        while j < end {
            let open = self.toks[j].tok.clone();
            let close = match open {
                GenTok::LParen => GenTok::RParen,
                GenTok::LBrace => GenTok::RBrace,
                GenTok::LBracket if any => GenTok::RBracket,
                _ => break,
            };
            let is_group = match open {
                GenTok::LBracket => true,
                GenTok::LBrace => {
                    let sub = self.part(j, end);
                    sub.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
                        || sub.looks_like_untyped_brace_group()
                }
                _ => self.part(j, end).looks_like_binder_group(open, close.clone()),
            };
            if !is_group {
                break;
            }
            j = self.find_span_end(j + 1, &[close], &[], &[]) + 1;
            any = true;
        }
        any && j < end && matches!(self.toks[j].tok, GenTok::Arrow | GenTok::MapsTo | GenTok::FatArrow)
    }

    /// A parser for `toks[start..end]` alone.
    pub(super) fn part(&self, start: usize, end: usize) -> Parser<'a> {
        Parser {
            shared: self.shared,
            src: self.src,
            base_offset: self.base_offset,
            toks: &self.toks[..end],
            all: self.all,
            i: start,
            notations: self.notations,
            prec: self.prec,
            known_words: self.known_words,
            active_univs: self.active_univs.clone(),
            depth: self.depth,
            allow_slots: self.allow_slots,
        }
    }

    /// Read `toks[start..end]` to its end. A blank with several readings, or one too deep to
    /// finish reading, is an error and not `None`: another pattern must not win by default.
    pub(super) fn read_blank(&self, start: usize, end: usize) -> R<Option<GenTerm>> {
        if start >= end {
            return Ok(None);
        }
        let place = (start, end, self.shared.given.borrow().clone());
        if let Some(known) = self.shared.blanks.borrow().get(&place) {
            return known.clone();
        }
        if self.shared.blanks.borrow().len() >= MAX_BLANKS {
            return Err(ParseError::new(
                "E-GEN-DEPTH",
                self.base_offset + self.toks[start].start,
                "句式的空格过多，未能逐一读完",
            ));
        }
        let mut sub = self.part(start, end);
        let read = match sub.parse_expr_bounded(&[], &[], &[]) {
            Ok(t) if sub.i == end => Ok(Some(t)),
            Err(e) if e.leaves_reading_open() => Err(e),
            _ => Ok(None),
        };
        self.shared.blanks.borrow_mut().insert(place, read.clone());
        read
    }

    /// Right-associative built-in function arrow: `A → B → C`.
    pub(super) fn parse_arrow_expr(
        &mut self,
        stops: &[GenTok],
        stop_idents: &[&str],
        stop_syms: &[&str],
    ) -> R<GenTerm> {
        let first = self.parse_infix_chain(stops, stop_idents, stop_syms)?;
        if !self.eat(&GenTok::Arrow) {
            return Ok(first);
        }
        let mut doms = vec![first];
        let mut cod = self.parse_expr_bounded(stops, stop_idents, stop_syms)?;
        // Flatten right-nested `Arrow` for clean AST.
        if let GenTerm::Arrow { doms: inner, cod: inner_cod } = cod {
            doms.extend(inner);
            cod = *inner_cod;
        }
        Ok(GenTerm::Arrow { doms, cod: Box::new(cod) })
    }

    /// Prefix notations, function application (juxtaposition & `f(a, b)`), and postfix notations.
    pub(super) fn parse_prefix_app_term(&mut self, stops: &[GenTok], stop_idents: &[&str], stop_syms: &[&str]) -> R<GenTerm> {
        // Prefix notation?
        if let Some(sym) = match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) if self.notations.get_prefix(s).is_some() => {
                Some(s.clone())
            }
            _ => None,
        } {
            let note = self.notations.get_prefix(&sym).unwrap().clone();
            self.i += 1;
            self.enter()?;
            let arg = self.parse_prefix_app_term(stops, stop_idents, stop_syms)?;
            self.leave();
            return Ok(self.notations.fill(&note.body, &note.slots, note.words(), vec![arg]));
        }

        let mut head = self.parse_postfix_atom()?;

        // Check for juxtaposed application arguments (`f a b`) or call syntax (`f(a, b)`).
        let mut args = Vec::new();
        while !self.at_stop_set(stops, stop_idents, stop_syms) && self.can_start_arg() {
            if let Some(mut list) = self.parse_list_of_args()? {
                args.append(&mut list);
                continue;
            }
            args.push(self.parse_postfix_atom()?);
        }

        if !args.is_empty() {
            head = GenTerm::App { head: Box::new(head), args };
        }

        // Trailing postfix notation on the whole application if present.
        let mut signs = 0;
        while let Some(sym) = match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) if self.notations.get_postfix(s).is_some() => {
                Some(s.clone())
            }
            _ => None,
        } {
            let note = self.notations.get_postfix(&sym).unwrap().clone();
            self.i += 1;
            signs += 1;
            self.not_too_long(signs)?;
            head = self.notations.fill(&note.body, &note.slots, note.words(), vec![head]);
        }

        Ok(head)
    }

    /// The arguments in `(a, b)`, two or more. `(λ x, x)` has a comma too, but holds one thing
    /// and is an item like any other: then nothing is read.
    pub(super) fn parse_list_of_args(&mut self) -> R<Option<Vec<GenTerm>>> {
        if !self.has_top_level_comma_in_parens() {
            return Ok(None);
        }
        let start = self.i;
        self.i += 1;
        let list = self.parse_list_to_paren()?;
        if list.len() < 2 {
            self.i = start;
            return Ok(None);
        }
        Ok(Some(list))
    }

    /// `a, b, c)`, after the opening parenthesis.
    pub(super) fn parse_list_to_paren(&mut self) -> R<Vec<GenTerm>> {
        let mut args = Vec::new();
        if !self.at(&GenTok::RParen) {
            loop {
                args.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                if !self.eat(&GenTok::Comma) {
                    break;
                }
            }
        }
        self.expect(&GenTok::RParen, "`)`")?;
        Ok(args)
    }

    pub(super) fn has_top_level_comma_in_parens(&self) -> bool {
        if !self.at(&GenTok::LParen) {
            return false;
        }
        let mut depth = 0usize;
        for tk in &self.toks[self.i..] {
            match tk.tok {
                GenTok::LParen => depth += 1,
                GenTok::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        return false;
                    }
                }
                GenTok::Comma if depth == 1 => return true,
                _ => {}
            }
        }
        false
    }

    pub(super) fn can_start_arg(&self) -> bool {
        match self.peek() {
            None => false,
            Some(
                GenTok::RParen
                | GenTok::RBracket
                | GenTok::RBrace
                | GenTok::RAngle
                | GenTok::Comma
                | GenTok::Pause
                | GenTok::Semi
                | GenTok::Stop
                | GenTok::Colon
                | GenTok::Assign
                | GenTok::FatArrow
                | GenTok::Arrow
                | GenTok::MapsTo
                | GenTok::Pipe
                | GenTok::Forall
                | GenTok::Exists
                | GenTok::Lambda,
            ) => false,
            Some(GenTok::Sym(_)) => false,
            Some(GenTok::Ident(s)) => {
                if self.notations.has_infix(s) || self.notations.get_postfix(s).is_some() {
                    return false;
                }
                if opens_form(s) && !self.known_words.contains(s) && !self.is_given(s) {
                    return false;
                }
                !matches!(
                    s.as_str(),
                    "构" | "ctor" | "证" | "证以步" | "proof" | "由" | "by" | "止" | "为" | "in" | "归" | "于" | "名"
                )
            }
            Some(GenTok::LParen | GenTok::LAngle | GenTok::At | GenTok::Slot(_) | GenTok::Nat(_)) => true,
            Some(GenTok::LBracket | GenTok::LBrace | GenTok::Str(_) | GenTok::Quote(_)) => false,
        }
    }

    pub(super) fn parse_postfix_atom(&mut self) -> R<GenTerm> {
        let mut t = self.parse_atom()?;
        while let Some(sym) = match self.peek() {
            Some(GenTok::Sym(s)) | Some(GenTok::Ident(s)) if self.notations.get_postfix(s).is_some() => {
                Some(s.clone())
            }
            _ => None,
        } {
            let note = self.notations.get_postfix(&sym).unwrap().clone();
            self.i += 1;
            t = self.notations.fill(&note.body, &note.slots, note.words(), vec![t]);
        }
        Ok(t)
    }

    pub(super) fn parse_atom(&mut self) -> R<GenTerm> {
        if !self.at(&GenTok::LParen) {
            return self.parse_open_atom();
        }
        self.i += 1;
        if self.eat(&GenTok::At) {
            let name = self.expect_ident("多态项名")?;
            let mut levels = Vec::new();
            while !self.at(&GenTok::RParen) {
                levels.push(self.parse_level()?);
            }
            self.expect(&GenTok::RParen, "`)`")?;
            return Ok(GenTerm::Inst { name, levels });
        }
        let inner = self.parse_expr_until(&[GenTok::RParen])?;
        self.expect(&GenTok::RParen, "`)`")?;
        Ok(if self.notations.mark_blanks { GenTerm::Bracketed(Box::new(inner)) } else { inner })
    }

    /// An atom that is not in parentheses.
    #[inline(never)]
    pub(super) fn parse_open_atom(&mut self) -> R<GenTerm> {
        let pos = self.pos();
        match self.peek() {
            Some(GenTok::Slot(s)) => {
                if !self.allow_slots {
                    return self.err("E-GEN-SYNTAX", format!("占位符〔{}〕只能出现在记法/句式/推法模板中", s));
                }
                let s = s.clone();
                self.i += 1;
                Ok(GenTerm::Slot(s))
            }
            Some(GenTok::At) => {
                self.i += 1;
                let name = self.expect_ident("显式项名")?;
                Ok(GenTerm::Inst { name, levels: Vec::new() })
            }
            Some(GenTok::LAngle) => {
                self.i += 1;
                if self.at(&GenTok::RAngle) {
                    return self.err("E-GEN-SYNTAX", "构造简写 `⟨...⟩` 不能为空");
                }
                let mut elems = Vec::new();
                loop {
                    elems.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RAngle])?);
                    if !self.eat(&GenTok::Comma) {
                        break;
                    }
                }
                self.expect(&GenTok::RAngle, "`⟩`")?;
                Ok(GenTerm::Construct(elems))
            }
            Some(GenTok::Ident(s)) => {
                let word = s.clone();
                match word.as_str() {
                    "_" => {
                        self.i += 1;
                        Ok(GenTerm::Hole)
                    }
                    "展" => {
                        self.i += 1;
                        Ok(GenTerm::Refl)
                    }
                    "反" | "rfl" if !self.is_given(&word) && !self.known_words.contains(&word) => {
                        self.i += 1;
                        Ok(GenTerm::Rfl)
                    }
                    "简证" | "simp" if !self.is_given(&word) && !self.known_words.contains(&word) => {
                        self.i += 1;
                        let lemmas = if self.eat(&GenTok::LBracket) {
                            let mut items = Vec::new();
                            if !self.at(&GenTok::RBracket) {
                                loop {
                                    let reverse = if self.at_ident("逆") || self.at_ident("sym") {
                                        let kw = if self.at_ident("逆") { "逆" } else { "sym" };
                                        if kw == "逆" {
                                            self.refuse_two_meanings("逆", "倒转等式", true)?;
                                        }
                                        self.i += 1;
                                        true
                                    } else {
                                        false
                                    };
                                    let eq = self.parse_expr_until(&[GenTok::Comma, GenTok::RBracket])?;
                                    items.push(RewriteItem { eq, reverse, ctx: None });
                                    if !self.eat(&GenTok::Comma) {
                                        break;
                                    }
                                    if self.at(&GenTok::RBracket) {
                                        return self.err("E-GEN-SYNTAX", "「简证 [...]」列表逗号后缺少引理项");
                                    }
                                }
                            }
                            self.expect(&GenTok::RBracket, "`]`")?;
                            items
                        } else {
                            Vec::new()
                        };
                        let unfold = self.eat_ident("展") || self.eat_ident("unfold");
                        Ok(GenTerm::Simp { lemmas, unfold })
                    }
                    "算证" | "omega" if !self.is_given(&word) && !self.known_words.contains(&word) => {
                        self.i += 1;
                        let hints = if self.eat(&GenTok::LBracket) {
                            let mut items = Vec::new();
                            if !self.at(&GenTok::RBracket) {
                                loop {
                                    items.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RBracket])?);
                                    if !self.eat(&GenTok::Comma) {
                                        break;
                                    }
                                    if self.at(&GenTok::RBracket) {
                                        return self.err("E-GEN-SYNTAX", "「算证 [...]」列表逗号后缺少提示项");
                                    }
                                }
                            }
                            self.expect(&GenTok::RBracket, "`]`")?;
                            Some(items)
                        } else {
                            None
                        };
                        Ok(GenTerm::Omega { hints })
                    }
                    "由证" | "by"
                        if !self.is_given(&word)
                            && !self.known_words.contains(&word)
                            && matches!(self.toks.get(self.i + 1).map(|t| &t.tok), Some(GenTok::LBrace)) =>
                    {
                        self.i += 1;
                        let steps = self.parse_tactic_block()?;
                        Ok(GenTerm::By(steps))
                    }
                    "成" if matches!(self.toks.get(self.i + 1).map(|t| &t.tok), Some(GenTok::LParen)) => {
                        self.i += 2;
                        if self.at(&GenTok::RParen) {
                            return self.err("E-GEN-SYNTAX", "构造简写 `成(...)` 不能为空");
                        }
                        let mut elems = Vec::new();
                        loop {
                            elems.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                            if !self.eat(&GenTok::Comma) {
                                break;
                            }
                        }
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::Construct(elems))
                    }
                    "理境" | "Prop" => {
                        self.i += 1;
                        Ok(GenTerm::Prop)
                    }
                    "型" | "Type" => {
                        self.i += 1;
                        self.refuse_level_or_name()?;
                        let lvl = if matches!(
                            self.peek(),
                            Some(GenTok::Nat(_) | GenTok::LParen)
                        ) || matches!(
                            self.peek(),
                            Some(GenTok::Ident(w))
                                if w == "零"
                                    || w == "省阶"
                                    || w == "省型阶"
                                    || self.active_univs.iter().any(|u| u == w)
                        ) {
                            self.parse_level()?
                        } else {
                            GenLevel::Concrete(LevelAst::Zero)
                        };
                        Ok(GenTerm::Type(lvl))
                    }
                    "界" | "Sort" => {
                        self.i += 1;
                        let lvl = self.parse_level()?;
                        Ok(GenTerm::Sort(lvl))
                    }
                    "省型" => {
                        self.i += 1;
                        self.expect(&GenTok::LParen, "`(`")?;
                        let e = self.parse_expr_until(&[GenTok::RParen])?;
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::InferType(Box::new(e)))
                    }
                    "省境" => {
                        self.i += 1;
                        self.expect(&GenTok::LParen, "`(`")?;
                        let e = self.parse_expr_until(&[GenTok::RParen])?;
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::InferCtx(Box::new(e)))
                    }
                    "推" | "apply_rule" => {
                        self.i += 1;
                        let rule = self.expect_ident("推法名")?;
                        self.expect(&GenTok::LParen, "`(`")?;
                        let mut args = Vec::new();
                        if !self.at(&GenTok::RParen) {
                            loop {
                                args.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RParen])?);
                                if !self.eat(&GenTok::Comma) {
                                    break;
                                }
                            }
                        }
                        self.expect(&GenTok::RParen, "`)`")?;
                        Ok(GenTerm::RuleCall { rule, args })
                    }
                    "析" | "match" => {
                        self.i += 1;
                        let mut scrutinees = Vec::new();
                        loop {
                            let s = self.parse_expr_until_ident_or(
                                &["归", "携", "generalizing"],
                                &[GenTok::Comma, GenTok::Colon, GenTok::LBrace],
                            )?;
                            scrutinees.push(s);
                            if !self.eat(&GenTok::Comma) {
                                break;
                            }
                        }
                        let convoy = if self.eat_ident("携") || self.eat_ident("generalizing") {
                            let mut hs = Vec::new();
                            if self.eat(&GenTok::LParen) {
                                if self.at(&GenTok::RParen) {
                                    return self.err("E-GEN-MATCH", "「携 (...)」变量列表不能为空");
                                }
                                loop {
                                    hs.push(self.expect_ident("被携变量名")?);
                                    if !self.eat(&GenTok::Comma) {
                                        break;
                                    }
                                    if self.at(&GenTok::RParen) {
                                        return self.err("E-GEN-MATCH", "「携 (...)」逗号后缺少变量名");
                                    }
                                }
                                self.expect(&GenTok::RParen, "`)`")?;
                            } else {
                                hs.push(self.expect_ident("被携变量名")?);
                            }
                            hs
                        } else {
                            Vec::new()
                        };
                        let motive = if self.eat_ident("归") || self.eat(&GenTok::Colon) {
                            self.parse_expr_until(&[GenTok::LBrace])?
                        } else {
                            GenTerm::Omitted
                        };
                        self.expect(&GenTok::LBrace, "`{`")?;
                        let is_multi = scrutinees.len() > 1;
                        let mut arms = Vec::new();
                        while !self.at(&GenTok::RBrace) {
                            self.eat(&GenTok::Pipe);
                            let given = self.shared.given.borrow().len();
                            let mut raw_pats = Vec::new();
                            let mut had_arg_sep = false;
                            loop {
                                let (p, arg_comma) = self.parse_pat(0)?;
                                had_arg_sep |= arg_comma;
                                raw_pats.push(p);
                                if !self.eat(&GenTok::Comma) {
                                    break;
                                }
                            }
                            let arm = if is_multi {
                                let pats = if raw_pats.len() == 1 && matches!(raw_pats[0], GenPat::Wild) {
                                    vec![GenPat::Wild; scrutinees.len()]
                                } else if raw_pats.len() == scrutinees.len() {
                                    raw_pats
                                } else {
                                    self.shared.given.borrow_mut().truncate(given);
                                    return self.err(
                                        "E-GEN-MATCH",
                                        format!(
                                            "「析」分支模式数 ({}) 与被析对象数 ({}) 不匹配",
                                            raw_pats.len(),
                                            scrutinees.len()
                                        ),
                                    );
                                };
                                let ctor = match &pats[0] {
                                    GenPat::Ctor { ctor, .. } => ctor.clone(),
                                    GenPat::Var(v) => v.clone(),
                                    GenPat::Wild => String::from("_"),
                                };
                                let mut binders = Vec::new();
                                for p in &pats {
                                    p.collect_vars(&mut binders);
                                }
                                for b in &binders {
                                    self.give(b);
                                }
                                self.expect(&GenTok::FatArrow, "`=>`")?;
                                let body = self.parse_expr_until(&[GenTok::Pipe, GenTok::RBrace])?;
                                self.shared.given.borrow_mut().truncate(given);
                                GenArm { ctor, binders, pats, body }
                            } else {
                                if raw_pats.len() != 1 {
                                    self.shared.given.borrow_mut().truncate(given);
                                    return self.err(
                                        "E-GEN-MATCH",
                                        "单对象「析」分支只能包含一个模式",
                                    );
                                }
                                let p0 = raw_pats.pop().unwrap();
                                match p0 {
                                    GenPat::Wild => {
                                        self.expect(&GenTok::FatArrow, "`=>`")?;
                                        let body = self.parse_expr_until(&[GenTok::Pipe, GenTok::RBrace])?;
                                        self.shared.given.borrow_mut().truncate(given);
                                        GenArm {
                                            ctor: String::from("_"),
                                            binders: Vec::new(),
                                            pats: vec![GenPat::Wild],
                                            body,
                                        }
                                    }
                                    GenPat::Var(name) => {
                                        // Top-level bare name in single-scrutinee match is a constructor name.
                                        self.expect(&GenTok::FatArrow, "`=>`")?;
                                        let body = self.parse_expr_until(&[GenTok::Pipe, GenTok::RBrace])?;
                                        self.shared.given.borrow_mut().truncate(given);
                                        GenArm { ctor: name, binders: Vec::new(), pats: Vec::new(), body }
                                    }
                                    GenPat::Ctor { ctor, args } => {
                                        let all_plain_vars = args.iter().all(|a| matches!(a, GenPat::Var(_)));
                                        let mut binders = Vec::new();
                                        for a in &args {
                                            a.collect_vars(&mut binders);
                                        }
                                        for b in &binders {
                                            self.give(b);
                                        }
                                        self.expect(&GenTok::FatArrow, "`=>`")?;
                                        let body = self.parse_expr_until(&[GenTok::Pipe, GenTok::RBrace])?;
                                        self.shared.given.borrow_mut().truncate(given);
                                        if all_plain_vars && !had_arg_sep {
                                            GenArm { ctor, binders, pats: Vec::new(), body }
                                        } else {
                                            GenArm {
                                                ctor: ctor.clone(),
                                                binders,
                                                pats: vec![GenPat::Ctor { ctor, args }],
                                                body,
                                            }
                                        }
                                    }
                                }
                            };
                            arms.push(arm);
                        }
                        self.expect(&GenTok::RBrace, "`}`")?;
                        if is_multi && arms.is_empty() {
                            return self.err("E-GEN-MATCH", "多对象「析」至少需要一个分支");
                        }
                        let scrutinee = if is_multi {
                            GenTerm::Construct(scrutinees)
                        } else {
                            scrutinees.pop().unwrap()
                        };
                        Ok(GenTerm::Match {
                            scrutinee: Box::new(scrutinee),
                            convoy,
                            motive: Box::new(motive),
                            arms,
                        })
                    }
                    _ => {
                        self.refuse_pattern_word(&word, pos)?;
                        // Rule A1 lexical ambiguity check on unspaced Han runs (G6).
                        check_han_segmentation_ambiguity(
                            &word,
                            pos,
                            self.known_words,
                            self.notations.extra_symbols(),
                        )?;
                        self.i += 1;
                        Ok(GenTerm::Ident(word))
                    }
                }
            }
            Some(GenTok::Nat(n)) => {
                // Convert non-negative integer literal to unary `数零`/`数继` (standard Peano Nat in bootstrap)
                // ONLY if requested? Wait: keep zero domain hardcoding in parser!
                // Wait: natural number literals can be encoded cleanly via `数零`/`数继` if we want, OR
                // even better: represent `0` -> `数零`, `k+1` -> `数继(k)` ONLY when used as a term,
                // using standard bootstrap Nat constructors (NOT capped at 8 or 32 — bounded only by MAX_PARSE_DEPTH!).
                let n = *n;
                if n > MAX_PARSE_DEPTH {
                    return self.err(
                        "E-GEN-DEPTH",
                        format!("字面量自然数 {} 超过嵌套深度上限 {}", n, MAX_PARSE_DEPTH),
                    );
                }
                self.i += 1;
                let mut t = GenTerm::Word(String::from("数零"));
                for _ in 0..n {
                    t = GenTerm::App {
                        head: Box::new(GenTerm::Word(String::from("数继"))),
                        args: vec![t],
                    };
                }
                Ok(t)
            }
            other => self.err("E-GEN-SYNTAX", format!("期望表达式原子，实得 {:?}", other)),
        }
    }

    /// Parse one pattern inside a `析`/`match` arm.
    /// Returns `(pattern, saw_comma_inside_args)`.
    fn parse_pat(&mut self, depth: u32) -> R<(GenPat, bool)> {
        if depth > MAX_PARSE_DEPTH {
            return self.err("E-GEN-DEPTH", format!("模式嵌套深度超过上限 {MAX_PARSE_DEPTH}"));
        }
        match self.peek() {
            Some(GenTok::Ident(s)) if s == "_" => {
                self.i += 1;
                Ok((GenPat::Wild, false))
            }
            Some(GenTok::Nat(n)) => {
                let n = *n;
                if n > MAX_PARSE_DEPTH {
                    return self.err(
                        "E-GEN-DEPTH",
                        format!("字面量自然数 {} 超过嵌套深度上限 {}", n, MAX_PARSE_DEPTH),
                    );
                }
                self.i += 1;
                let mut p = GenPat::Ctor { ctor: String::from("数零"), args: Vec::new() };
                for _ in 0..n {
                    p = GenPat::Ctor { ctor: String::from("数继"), args: vec![p] };
                }
                Ok((p, false))
            }
            Some(GenTok::LParen) => {
                self.i += 1;
                let inner = self.parse_pat(depth + 1)?;
                self.expect(&GenTok::RParen, "`)`")?;
                Ok((inner.0, true))
            }
            _ => {
                let name = self.bind_ident("构造子或分支变量名")?;
                if self.eat(&GenTok::LParen) {
                    let mut args = Vec::new();
                    let mut saw_sep = false;
                    while !self.at(&GenTok::RParen) {
                        let (arg, inner_comma) = self.parse_pat(depth + 1)?;
                        saw_sep |= inner_comma;
                        args.push(arg);
                        if self.eat(&GenTok::Comma) || self.eat(&GenTok::Pause) {
                            saw_sep = true;
                        }
                    }
                    self.expect(&GenTok::RParen, "`)`")?;
                    Ok((GenPat::Ctor { ctor: name, args }, saw_sep))
                } else {
                    Ok((GenPat::Var(name), false))
                }
            }
        }
    }

    fn parse_tactic_block(&mut self) -> R<Vec<GenTacticStep>> {
        self.expect(&GenTok::LBrace, "`{`")?;
        let steps = self.parse_tactic_steps_until(&[GenTok::RBrace])?;
        self.expect(&GenTok::RBrace, "`}`")?;
        Ok(steps)
    }

    fn parse_tactic_steps_until(&mut self, stops: &[GenTok]) -> R<Vec<GenTacticStep>> {
        let mut steps = Vec::new();
        let given = self.shared.given.borrow().len();
        loop {
            while self.eat(&GenTok::Semi) {}
            if self.peek().is_none() || stops.iter().any(|st| self.at(st)) {
                break;
            }
            let step = self.parse_tactic_step(stops)?;
            if let GenTacticStep::Intros(ref names) = step {
                for n in names {
                    self.give(n);
                }
            }
            steps.push(step);
            if !self.eat(&GenTok::Semi) {
                if self.peek().is_none() || stops.iter().any(|st| self.at(st)) {
                    break;
                }
                return self.err("E-GEN-SYNTAX", "「由证」步骤之间需要 `;` 分隔");
            }
        }
        self.shared.given.borrow_mut().truncate(given);
        Ok(steps)
    }

    fn parse_tactic_step(&mut self, stops: &[GenTok]) -> R<GenTacticStep> {
        let kw = match self.peek() {
            Some(GenTok::Ident(s)) => s.clone(),
            _ => return self.err("E-GEN-SYNTAX", "「由证」内缺少策略关键字"),
        };
        match kw.as_str() {
            "入" | "intros" => {
                self.i += 1;
                let mut names = Vec::new();
                while !self.at(&GenTok::Semi)
                    && self.peek().is_some()
                    && !stops.iter().any(|st| self.at(st))
                {
                    let n = self.bind_ident("入变量名")?;
                    names.push(n);
                    let _ = self.eat(&GenTok::Comma);
                }
                if names.is_empty() {
                    return self.err("E-GEN-SYNTAX", "「入」/「intros」至少需要一个变量名");
                }
                Ok(GenTacticStep::Intros(names))
            }
            "假" | "assumption" => {
                self.i += 1;
                Ok(GenTacticStep::Assumption)
            }
            "反" | "rfl" => {
                self.i += 1;
                Ok(GenTacticStep::Rfl)
            }
            "即" | "exact" => {
                self.i += 1;
                let mut stop_set = vec![GenTok::Semi];
                stop_set.extend(stops.iter().cloned());
                let e = self.parse_expr_until(&stop_set)?;
                Ok(GenTacticStep::Exact(e))
            }
            "简证" | "simp" => {
                self.i += 1;
                let lemmas = if self.eat(&GenTok::LBracket) {
                    let mut items = Vec::new();
                    if !self.at(&GenTok::RBracket) {
                        loop {
                            let reverse = if self.at_ident("逆") || self.at_ident("sym") {
                                if self.at_ident("逆") {
                                    self.refuse_two_meanings("逆", "倒转等式", true)?;
                                }
                                self.i += 1;
                                true
                            } else {
                                false
                            };
                            let eq = self.parse_expr_until(&[GenTok::Comma, GenTok::RBracket])?;
                            items.push(RewriteItem { eq, reverse, ctx: None });
                            if !self.eat(&GenTok::Comma) {
                                break;
                            }
                            if self.at(&GenTok::RBracket) {
                                return self.err("E-GEN-SYNTAX", "「简证 [...]」列表逗号后缺少引理项");
                            }
                        }
                    }
                    self.expect(&GenTok::RBracket, "`]`")?;
                    items
                } else {
                    Vec::new()
                };
                let unfold = self.eat_ident("展") || self.eat_ident("unfold");
                Ok(GenTacticStep::Simp { lemmas, unfold })
            }
            "算证" | "omega" => {
                self.i += 1;
                let hints = if self.eat(&GenTok::LBracket) {
                    let mut items = Vec::new();
                    if !self.at(&GenTok::RBracket) {
                        loop {
                            items.push(self.parse_expr_until(&[GenTok::Comma, GenTok::RBracket])?);
                            if !self.eat(&GenTok::Comma) {
                                break;
                            }
                            if self.at(&GenTok::RBracket) {
                                return self.err("E-GEN-SYNTAX", "「算证 [...]」列表逗号后缺少提示项");
                            }
                        }
                    }
                    self.expect(&GenTok::RBracket, "`]`")?;
                    Some(items)
                } else {
                    None
                };
                Ok(GenTacticStep::Omega { hints })
            }
            "成" | "ctor" => {
                self.i += 1;
                let mut subgoals = Vec::new();
                if self.eat(&GenTok::LBrace) {
                    while !self.at(&GenTok::RBrace) {
                        while self.eat(&GenTok::Semi) {}
                        if self.at(&GenTok::RBrace) {
                            break;
                        }
                        if self.at(&GenTok::LBrace) {
                            subgoals.push(self.parse_tactic_block()?);
                        } else {
                            let one = self.parse_tactic_step(&[GenTok::Semi, GenTok::RBrace])?;
                            subgoals.push(vec![one]);
                        }
                        let _ = self.eat(&GenTok::Semi);
                    }
                    self.expect(&GenTok::RBrace, "`}`")?;
                }
                Ok(GenTacticStep::SplitCtor { subgoals })
            }
            "归" | "induction" => {
                self.i += 1;
                let target = self.expect_ident("归纳目标变量名")?;
                self.expect(&GenTok::LBrace, "`{`")?;
                let mut arms = Vec::new();
                while self.eat(&GenTok::Pipe) {
                    let ctor = self.expect_ident("构造子名")?;
                    let mut binders = Vec::new();
                    if self.eat(&GenTok::LParen) {
                        while !self.at(&GenTok::RParen) {
                            let b = self.bind_ident("构造子字段或归纳假设名")?;
                            binders.push(b);
                            let _ = self.eat(&GenTok::Comma) || self.eat(&GenTok::Pause);
                        }
                        self.expect(&GenTok::RParen, "`)`")?;
                    }
                    let given = self.shared.given.borrow().len();
                    for b in &binders {
                        self.give(b);
                    }
                    self.expect(&GenTok::FatArrow, "`=>`")?;
                    let body = self.parse_tactic_steps_until(&[GenTok::Pipe, GenTok::RBrace])?;
                    self.shared.given.borrow_mut().truncate(given);
                    arms.push(GenTacticArm { ctor, binders, body });
                }
                self.expect(&GenTok::RBrace, "`}`")?;
                Ok(GenTacticStep::Induction { target, arms })
            }
            other => self.err(
                "E-GEN-SYNTAX",
                format!("未知「由证」策略步骤 `{other}`（支持：入/intros、假/assumption、反/rfl、即/exact、简证/simp、算证/omega、成/ctor、归/induction）"),
            ),
        }
    }
}
