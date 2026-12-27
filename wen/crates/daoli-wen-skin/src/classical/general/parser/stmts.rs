//! Top-level statement, binder, equality-chain, and universe-level parsing.

use super::*;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------ top-level statements

    pub(super) fn parse_stmt(&mut self) -> R<Stmt> {
        // Optional visibility / transparency modifiers (`出`/`内`, `透`/`藏`)
        let mut reach = Reach::Out;
        let mut explicit_body: Option<BodyKind> = None;
        loop {
            if self.eat_ident("出") || self.eat_ident("out") {
                reach = Reach::Out;
            } else if self.eat_ident("内") || self.eat_ident("in") {
                reach = Reach::In;
            } else if self.eat_ident("透") || self.eat_ident("shown") {
                explicit_body = Some(BodyKind::Shown);
            } else if self.eat_ident("藏") || self.eat_ident("hidden") {
                explicit_body = Some(BodyKind::Hidden);
            } else if self.eat_ident("立") || self.eat_ident("posited") {
                explicit_body = Some(BodyKind::Posited);
            } else {
                break;
            }
        }

        if self.eat_ident("篇") {
            return self.parse_chapter(false);
        }
        if self.eat_ident("续篇") {
            return self.parse_chapter(true);
        }
        if self.eat_ident("引") || self.eat_ident("import") {
            return self.parse_import();
        }
        if self.eat_ident("立型") || self.eat_ident("型曰") || self.eat_ident("inductive") {
            return self.parse_ind(reach, explicit_body.unwrap_or(BodyKind::Shown));
        }
        if self.eat_ident("定义") || self.eat_ident("立定") || self.eat_ident("def") {
            return self.parse_def(reach, explicit_body.unwrap_or(BodyKind::Shown));
        }
        if self.eat_ident("典例") || self.eat_ident("inst_def") {
            return self.parse_canon_inst(reach, explicit_body.unwrap_or(BodyKind::Shown));
        }
        if self.eat_ident("立据") || self.eat_ident("立公") {
            return self.parse_def(reach, BodyKind::Posited);
        }
        if self.eat_ident("律曰") || self.eat_ident("立律") || self.eat_ident("theorem") {
            return self.parse_theorem(reach, explicit_body.unwrap_or(BodyKind::Hidden));
        }
        if self.at_ident("例曰") || self.at_ident("instance") || self.at_ident("设") || self.at_ident("given") {
            if reach != Reach::Out || explicit_body.is_some() {
                return self.err("E-GEN-SYNTAX", "「设」与「例曰」前不加 出/内/透/藏/立");
            }
            return if self.eat_ident("例曰") || self.eat_ident("instance") {
                self.parse_example()
            } else {
                self.i += 1;
                self.parse_state()
            };
        }
        if self.eat_ident("记法") || self.eat_ident("notation") {
            return self.parse_op_notation();
        }
        if self.eat_ident("句曰") || self.eat_ident("mixfix") {
            return self.parse_mixfix_decl();
        }
        if self.eat_ident("定读") || self.eat_ident("precedence") {
            return self.parse_prec_decl();
        }
        if self.eat_ident("推曰") || self.eat_ident("rule") {
            return self.parse_derived_rule();
        }
        if self.eat_ident("问读") || self.eat_ident("readings") {
            return self.parse_ask_readings();
        }
        if self.eat_ident("回填核对") || self.eat_ident("fillback") {
            return self.parse_fill_back();
        }

        self.err(
            "E-GEN-SYNTAX",
            format!(
                "未识别的句首 {:?}（支持：篇/续篇/引/设/立型/定义/典例/律曰/例曰/记法/句曰/定读/推曰/问读/回填核对）",
                self.peek()
            ),
        )
    }

    pub(super) fn parse_unit_id(&mut self) -> R<String> {
        let mut id = self.expect_ident("篇号")?;
        while self.eat_sym("-") {
            id.push('-');
            match self.peek() {
                Some(GenTok::Ident(s)) => {
                    id.push_str(s);
                    self.i += 1;
                }
                Some(GenTok::Nat(n)) => {
                    id.push_str(&format!("{n}"));
                    self.i += 1;
                }
                other => return self.err("E-GEN-SYNTAX", format!("篇号连字符后期望标识或数字，实得 {:?}", other)),
            }
        }
        Ok(id)
    }

    pub(super) fn parse_chapter(&mut self, is_continuation: bool) -> R<Stmt> {
        let id = self.parse_unit_id()?;
        let (zh_label, en_label) = if matches!(self.peek(), Some(GenTok::Quote(_) | GenTok::Str(_))) {
            let zh = self.parse_label_str()?;
            let en = if matches!(self.peek(), Some(GenTok::Quote(_) | GenTok::Str(_))) {
                self.parse_label_str()?
            } else {
                zh.clone()
            };
            (zh, en)
        } else {
            (id.clone(), id.clone())
        };
        let mut stratum = None;
        let mut carry_over: Option<Option<String>> = None;
        loop {
            if self.eat_ident("格") {
                if stratum.is_some() {
                    return self.err("E-GEN-SYNTAX", "篇头不能重复声明「格」");
                }
                match self.bump()? {
                    GenToken { tok: GenTok::Nat(n), .. } => {
                        stratum = Some(
                            u16::try_from(*n)
                                .map_err(|_| ParseError::new("E-GEN-SYNTAX", self.pos(), "格层数过大"))?,
                        );
                    }
                    other => return self.err("E-GEN-SYNTAX", format!("格后须跟自然数，实得 {:?}", other.tok)),
                }
            } else if self.eat_ident("承设") || self.eat_ident("carry") {
                if !is_continuation {
                    return self.err("E-GEN-CARRY", "「承设」只能用在「续篇」上，用于显式承接前篇所设");
                }
                if carry_over.is_some() {
                    return self.err("E-GEN-SYNTAX", "篇头不能重复声明「承设」");
                }
                let target = if matches!(self.peek(), Some(GenTok::Quote(_) | GenTok::Str(_))) {
                    Some(self.parse_label_str()?)
                } else if matches!(self.peek(), Some(GenTok::Ident(s)) if s != "格") {
                    Some(self.parse_unit_id()?)
                } else {
                    None
                };
                carry_over = Some(target);
            } else {
                break;
            }
        }
        Ok(Stmt::Chapter { id, zh_label, en_label, stratum, is_continuation, carry_over })
    }

    pub(super) fn parse_import(&mut self) -> R<Stmt> {
        let target = match self.peek() {
            Some(GenTok::Quote(s)) | Some(GenTok::Str(s)) => {
                let s = s.clone();
                self.i += 1;
                s
            }
            Some(GenTok::Ident(_)) => {
                let mut id = self.expect_ident("引入模块名")?;
                loop {
                    let sep = if self.eat_sym("/") {
                        '/'
                    } else if self.eat_sym("-") {
                        '-'
                    } else {
                        break;
                    };
                    id.push(sep);
                    match self.peek() {
                        Some(GenTok::Ident(s)) => {
                            id.push_str(s);
                            self.i += 1;
                        }
                        Some(GenTok::Nat(n)) => {
                            id.push_str(&format!("{n}"));
                            self.i += 1;
                        }
                        other => {
                            return self.err(
                                "E-GEN-SYNTAX",
                                format!("模块路径「{}」后期望标识或数字，实得 {:?}", sep, other),
                            );
                        }
                    }
                }
                id
            }
            other => {
                return self.err(
                    "E-GEN-SYNTAX",
                    format!("引后须跟模块名或引文路径，实得 {:?}", other),
                );
            }
        };
        if target.trim().is_empty() {
            return self.err("E-GEN-SYNTAX", "引的模块名不能为空");
        }
        Ok(Stmt::Import(target))
    }

    pub(super) fn parse_optional_univs(&mut self) -> R<Vec<String>> {
        let mut univs = Vec::new();
        if self.eat_ident("设阶") || self.eat_ident("univ") {
            if self.eat(&GenTok::LBracket) {
                while !self.at(&GenTok::RBracket) {
                    univs.push(self.bind_level()?);
                    self.eat(&GenTok::Comma);
                    self.eat(&GenTok::Pause);
                }
                self.expect(&GenTok::RBracket, "`]`")?;
            } else {
                while matches!(self.peek(), Some(GenTok::Ident(s)) if !matches!(s.as_str(), "壁" | "wall" | "归" | "rec" | "构" | "ctor")) {
                    univs.push(self.bind_level()?);
                    if !self.eat(&GenTok::Pause) && !self.eat(&GenTok::Comma) {
                        // Continue reading space-separated universe params until `(` / `:` / `壁` / `归`
                        if matches!(
                            self.peek(),
                            Some(GenTok::LParen | GenTok::LBracket | GenTok::Colon | GenTok::Assign)
                        ) {
                            break;
                        }
                    }
                }
            }
        }
        Ok(univs)
    }

    pub(super) fn parse_optional_walls(&mut self) -> R<Vec<WallTag>> {
        let mut walls = Vec::new();
        if self.eat_ident("壁") || self.eat_ident("wall") {
            let grouped = self.eat(&GenTok::LParen);
            loop {
                let tag = match self.peek() {
                    Some(GenTok::Ident(s)) => match s.as_str() {
                        "理" | "li" => Some(WallTag::Li),
                        "验" | "yan" => Some(WallTag::Yan),
                        "愿" | "yuan" => Some(WallTag::Yuan),
                        "闻" | "wen" => Some(WallTag::Wen),
                        "运" | "yun" => Some(WallTag::Yun),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(t) = tag {
                    self.i += 1;
                    walls.push(t);
                    self.eat(&GenTok::Pause);
                    self.eat(&GenTok::Comma);
                } else {
                    break;
                }
            }
            if grouped {
                self.expect(&GenTok::RParen, "`)`")?;
            }
        }
        if walls.is_empty() {
            walls.push(WallTag::Li);
        }
        Ok(walls)
    }

    /// Parse zero or more parameter groups: `(x : T)`, `(a b : T)`, `(a, b : T)`,
    /// implicit `{x : T}`, `{a b : T}`, `{a, b : T}`, untyped `{x}`, instance `{{x : T}}` / `{{T}}`,
    /// or `[x : T]`.
    pub(super) fn parse_param_list(&mut self) -> R<Vec<GenBinder>> {
        let mut out = Vec::new();
        loop {
            if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RParen, false)?);
            } else if self.looks_like_instance_group() {
                out.extend(self.parse_instance_group()?);
            } else if self.at(&GenTok::LBrace)
                && self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
            {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBrace, true)?);
            } else if self.at(&GenTok::LBrace) && self.looks_like_untyped_brace_group() {
                self.i += 1;
                out.extend(self.parse_untyped_brace_group()?);
            } else if self.at(&GenTok::LBracket) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBracket, false)?);
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// True if tokens at `self.i` start with two consecutive `{` tokens (`{{...}}`).
    pub(super) fn looks_like_instance_group(&self) -> bool {
        self.at(&GenTok::LBrace)
            && self.toks.get(self.i + 1).is_some_and(|t| t.tok == GenTok::LBrace)
    }

    /// True if tokens at `self.i` (just after `{{`) start with `<ident|slot>+ :`.
    fn looks_like_named_instance_inner(&self) -> bool {
        let mut j = self.i;
        let mut count = 0usize;
        while let Some(tk) = self.toks.get(j) {
            match &tk.tok {
                GenTok::Ident(w)
                    if count == 0
                        && opens_form(w)
                        && !matches!(self.toks.get(j + 1).map(|t| &t.tok), Some(GenTok::Colon)) =>
                {
                    return false;
                }
                GenTok::Ident(_) => {
                    count += 1;
                    j += 1;
                }
                GenTok::Slot(_) if self.allow_slots => {
                    count += 1;
                    j += 1;
                }
                GenTok::Pause | GenTok::Comma if count > 0 => {
                    j += 1;
                }
                GenTok::Colon if count > 0 => {
                    return true;
                }
                _ => return false,
            }
        }
        false
    }

    /// Parse `{{x : T}}`, `{{x y : T}}`, `{{x, y : T}}`, or anonymous `{{T}}`.
    /// Uses two consecutive `LBrace`/`RBrace` tokens (zero lexer change).
    pub(super) fn parse_instance_group(&mut self) -> R<Vec<GenBinder>> {
        self.expect(&GenTok::LBrace, "`{`")?;
        self.expect(&GenTok::LBrace, "`{`")?;
        if self.looks_like_named_instance_inner() {
            let mut names = Vec::new();
            let mut seen = BTreeSet::new();
            while matches!(self.peek(), Some(GenTok::Ident(_)))
                || (self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
            {
                let (name, origin) = self.bind_ident_or_slot("实例参数名")?;
                if origin == BinderOrigin::Own && name != "_" && !seen.insert(name.clone()) {
                    return self.err("E-GEN-SYNTAX", format!("实例绑定组内参数名「{}」重复", name));
                }
                names.push((name, origin));
                if self.eat(&GenTok::Comma) || self.eat(&GenTok::Pause) {
                    if !matches!(self.peek(), Some(GenTok::Ident(_)))
                        && !(self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
                    {
                        return self.err("E-GEN-SYNTAX", "实例绑定组逗号/顿号后缺少参数名");
                    }
                }
            }
            if names.is_empty() {
                return self.err("E-GEN-SYNTAX", "实例绑定组中缺少参数名");
            }
            self.expect(&GenTok::Colon, "`:`")?;
            let mut ty = self.parse_expr_until(&[GenTok::RBrace])?;
            if ty == GenTerm::Hole {
                ty = GenTerm::Omitted;
            }
            self.expect(&GenTok::RBrace, "`}`")?;
            self.expect(&GenTok::RBrace, "`}`")?;
            for (name, origin) in &names {
                if *origin == BinderOrigin::Own {
                    self.give(name);
                }
            }
            Ok(names
                .into_iter()
                .map(|(name, origin)| GenBinder::instance_binder(name, ty.clone(), origin))
                .collect())
        } else {
            let ty = self.parse_expr_until(&[GenTok::RBrace])?;
            self.expect(&GenTok::RBrace, "`}`")?;
            self.expect(&GenTok::RBrace, "`}`")?;
            let ty = if ty == GenTerm::Hole { GenTerm::Omitted } else { ty };
            Ok(vec![GenBinder::instance_binder(
                String::from(ANON_INSTANCE_BINDER),
                ty,
                BinderOrigin::Own,
            )])
        }
    }

    /// True if tokens from `self.i` form `{ ident+ }` (untyped implicit binder group).
    pub(super) fn looks_like_untyped_brace_group(&self) -> bool {
        if !self.at(&GenTok::LBrace) {
            return false;
        }
        let mut j = self.i + 1;
        let mut count = 0usize;
        while let Some(tk) = self.toks.get(j) {
            match &tk.tok {
                GenTok::Ident(s) if !is_reserved(s) => {
                    count += 1;
                    j += 1;
                }
                GenTok::Slot(_) if self.allow_slots => {
                    count += 1;
                    j += 1;
                }
                GenTok::Pause | GenTok::Comma if count > 0 => {
                    j += 1;
                }
                GenTok::RBrace if count > 0 => return true,
                _ => return false,
            }
        }
        false
    }

    pub(super) fn parse_untyped_brace_group(&mut self) -> R<Vec<GenBinder>> {
        let mut names = Vec::new();
        let mut seen = BTreeSet::new();
        while matches!(self.peek(), Some(GenTok::Ident(_)))
            || (self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
        {
            let (name, origin) = self.bind_ident_or_slot("隐式参数名")?;
            if origin == BinderOrigin::Own && name != "_" && !seen.insert(name.clone()) {
                return self.err("E-GEN-SYNTAX", format!("隐式绑定组内参数名「{}」重复", name));
            }
            names.push((name, origin));
            if self.eat(&GenTok::Comma) || self.eat(&GenTok::Pause) {
                if !matches!(self.peek(), Some(GenTok::Ident(_)))
                    && !(self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
                {
                    return self.err("E-GEN-SYNTAX", "隐式绑定组逗号/顿号后缺少参数名");
                }
            }
        }
        if names.is_empty() {
            return self.err("E-GEN-SYNTAX", "隐式绑定组中缺少参数名");
        }
        self.expect(&GenTok::RBrace, "`}`")?;
        for (name, origin) in &names {
            if *origin == BinderOrigin::Own {
                self.give(name);
            }
        }
        Ok(names
            .into_iter()
            .map(|(name, origin)| GenBinder { name, ty: GenTerm::Omitted, implicit: true, instance: false, origin })
            .collect())
    }

    /// True if tokens from `self.i` form a non-empty run of bare binder identifiers
    /// (or binder slots when `allow_slots`) immediately followed by `,` (for `∀ x, body`).
    pub(super) fn has_untyped_binder_tail(&self) -> bool {
        let mut j = self.i;
        let mut count = 0usize;
        while let Some(tk) = self.toks.get(j) {
            match &tk.tok {
                GenTok::Ident(s) if !is_reserved(s) => {
                    count += 1;
                    j += 1;
                }
                GenTok::Slot(_) if self.allow_slots => {
                    count += 1;
                    j += 1;
                }
                GenTok::Comma if count > 0 => return true,
                _ => return false,
            }
        }
        // Where a part is tried that stops short of this `,`, the names are variables still.
        count > 0 && self.all.get(j).is_some_and(|t| t.tok == GenTok::Comma)
    }

    /// Parse binders for `∀`/`∃`, allowing typed groups (`(...)`, `{...}`, `[...]`)
    /// and bare untyped names followed by `,` (`∀ x, body`, `∃ x y, body`).
    pub(super) fn parse_quant_binders(&mut self) -> R<Vec<GenBinder>> {
        let mut out = Vec::new();
        loop {
            if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RParen, false)?);
            } else if self.looks_like_instance_group() {
                out.extend(self.parse_instance_group()?);
            } else if self.at(&GenTok::LBrace)
                && self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
            {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBrace, true)?);
            } else if self.at(&GenTok::LBrace) && self.looks_like_untyped_brace_group() {
                self.i += 1;
                out.extend(self.parse_untyped_brace_group()?);
            } else if self.at(&GenTok::LBracket) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBracket, false)?);
            } else if (matches!(self.peek(), Some(GenTok::Ident(s)) if !is_reserved(s))
                || (self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_)))))
                && self.has_untyped_binder_tail()
            {
                while matches!(self.peek(), Some(GenTok::Ident(s)) if !is_reserved(s))
                    || (self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
                {
                    let (name, origin) = self.bind_ident_or_slot("参数名")?;
                    if origin == BinderOrigin::Own {
                        self.give(&name);
                    }
                    out.push(GenBinder { name, ty: GenTerm::Omitted, implicit: false, instance: false, origin });
                }
                break;
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// Parse binders for `λ`/`fun`/`函`, allowing typed groups (`(...)`, `{...}`, `{{...}}`, `[...]`)
    /// and bare untyped names (`λ x => body`, `λ x y => body`, `函 x => body`).
    pub(super) fn parse_lambda_binders(&mut self) -> R<Vec<GenBinder>> {
        let mut out = Vec::new();
        loop {
            if self.at(&GenTok::LParen) && self.looks_like_binder_group(GenTok::LParen, GenTok::RParen) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RParen, false)?);
            } else if self.looks_like_instance_group() {
                out.extend(self.parse_instance_group()?);
            } else if self.at(&GenTok::LBrace)
                && self.looks_like_binder_group(GenTok::LBrace, GenTok::RBrace)
            {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBrace, true)?);
            } else if self.at(&GenTok::LBrace) && self.looks_like_untyped_brace_group() {
                self.i += 1;
                out.extend(self.parse_untyped_brace_group()?);
            } else if self.at(&GenTok::LBracket) {
                self.i += 1;
                out.extend(self.parse_binder_group_inner(GenTok::RBracket, false)?);
            } else if matches!(self.peek(), Some(GenTok::Ident(s)) if !is_reserved(s))
                || (self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
            {
                let (name, origin) = self.bind_ident_or_slot("参数名")?;
                if origin == BinderOrigin::Own {
                    self.give(&name);
                }
                out.push(GenBinder { name, ty: GenTerm::Omitted, implicit: false, instance: false, origin });
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// Look ahead from an opening delimiter (`(`, `{`, or `[`) to see if it contains `<ident>+ : ...`.
    pub(super) fn looks_like_binder_group(&self, open: GenTok, close: GenTok) -> bool {
        if self.peek() != Some(&open) {
            return false;
        }
        let mut j = self.i + 1;
        let mut count = 0usize;
        while let Some(tk) = self.toks.get(j) {
            match &tk.tok {
                // `(置 k : 数 为 1， k)` is no list of variables.
                GenTok::Ident(w)
                    if count == 0
                        && opens_form(w)
                        && !matches!(self.toks.get(j + 1).map(|t| &t.tok), Some(GenTok::Colon)) =>
                {
                    return false;
                }
                GenTok::Ident(_) => {
                    count += 1;
                    j += 1;
                }
                GenTok::Slot(_) if self.allow_slots => {
                    count += 1;
                    j += 1;
                }
                GenTok::Pause | GenTok::Comma => {
                    j += 1;
                }
                GenTok::Colon if count > 0 => {
                    // Make sure the matching close exists (not malformed)
                    let mut depth = 1usize;
                    let mut k = j + 1;
                    while let Some(t2) = self.toks.get(k) {
                        if t2.tok == open {
                            depth += 1;
                        } else if t2.tok == close {
                            depth -= 1;
                            if depth == 0 {
                                return true;
                            }
                        }
                        k += 1;
                    }
                    return false;
                }
                _ => return false,
            }
        }
        false
    }

    pub(super) fn parse_binder_group_inner(&mut self, close: GenTok, implicit: bool) -> R<Vec<GenBinder>> {
        let mut names = Vec::new();
        let mut seen = BTreeSet::new();
        while matches!(self.peek(), Some(GenTok::Ident(_)))
            || (self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
        {
            let (name, origin) = self.bind_ident_or_slot("参数名")?;
            if origin == BinderOrigin::Own && name != "_" && !seen.insert(name.clone()) {
                return self.err(
                    "E-GEN-SYNTAX",
                    format!("绑定组内参数名「{}」重复", name),
                );
            }
            names.push((name, origin));
            if self.eat(&GenTok::Comma) || self.eat(&GenTok::Pause) {
                if !matches!(self.peek(), Some(GenTok::Ident(_)))
                    && !(self.allow_slots && matches!(self.peek(), Some(GenTok::Slot(_))))
                {
                    return self.err("E-GEN-SYNTAX", "绑定组逗号/顿号后缺少参数名");
                }
            }
        }
        if names.is_empty() {
            return self.err("E-GEN-SYNTAX", "绑定组中缺少参数名");
        }
        self.expect(&GenTok::Colon, "`:`")?;
        let mut ty = self.parse_expr_until(&[close.clone()])?;
        if ty == GenTerm::Hole {
            ty = GenTerm::Omitted;
        }
        self.expect(&close, "闭合括号")?;
        for (name, origin) in &names {
            if *origin == BinderOrigin::Own {
                self.give(name);
            }
        }
        Ok(names
            .into_iter()
            .map(|(name, origin)| GenBinder { name, ty: ty.clone(), implicit, instance: false, origin })
            .collect())
    }

    pub(super) fn parse_ind(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let pos = self.pos();
        let name = self.parse_dual_name()?;
        self.give(&name.zh);
        self.give(&name.en);
        let rec_name = if self.eat_ident("归") || self.eat_ident("rec") {
            self.parse_dual_name()?
        } else {
            let rec = DualName::new(format!("{}归", name.zh), format!("{}.rec", name.en));
            self.refuse_taken(&rec.zh, "递归子名", pos)?;
            self.refuse_taken(&rec.en, "递归子名", pos)?;
            rec
        };
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let walls = self.parse_optional_walls()?;
        let params = self.parse_param_list()?;
        if let Some(b) = params.iter().find(|b| {
            b.ty.is_omitted()
                || (b.instance && b.name == ANON_INSTANCE_BINDER && matches!(b.ty, GenTerm::Ident(_)))
        }) {
            if b.instance {
                return self.err(
                    "E-GEN-SYNTAX",
                    "「立型」的实例参数须写出类型（暂不支持无型 `{{x}}`），请写 `{{x : T}}`",
                );
            }
            return self.err(
                "E-GEN-SYNTAX",
                format!("「立型」的参数「{}」须写出类型（暂不支持无型 `{{{}}}`），请写 `{{{} : 型}}`", b.name, b.name, b.name),
            );
        }
        self.expect(&GenTok::Colon, "`:`")?;
        let arity = self.parse_expr_until_ident_or(&["构", "ctor"], &[GenTok::Stop, GenTok::Pipe])?;
        let mut ctors = Vec::new();
        while self.eat(&GenTok::Pipe) || self.eat_ident("构") || self.eat_ident("ctor") {
            // Allow `| 构 ...` as well
            self.eat_ident("构");
            self.eat_ident("ctor");
            let cname = self.parse_dual_name()?;
            let given = self.shared.given.borrow().len();
            let fields = self.parse_param_list()?;
            if let Some(f) = fields.iter().find(|f| {
                f.ty.is_omitted()
                    || (f.instance && f.name == ANON_INSTANCE_BINDER && matches!(f.ty, GenTerm::Ident(_)))
            }) {
                if f.instance {
                    return self.err(
                        "E-GEN-SYNTAX",
                        format!("「构 {}」的实例字段须写出类型（暂不支持无型 `{{x}}`），请写 `{{x : T}}`", cname.zh),
                    );
                }
                return self.err(
                    "E-GEN-SYNTAX",
                    format!("「构 {}」的字段「{}」须写出类型（暂不支持无型 `{{{}}}`），请写 `{{{} : 型}}`", cname.zh, f.name, f.name, f.name),
                );
            }
            self.expect(&GenTok::Colon, "`:`")?;
            let ret = self.parse_expr_until_ident_or(&["构", "ctor"], &[GenTok::Stop, GenTok::Pipe])?;
            self.shared.given.borrow_mut().truncate(given);
            ctors.push(GenCtorDecl { name: cname, fields, ret });
        }
        Ok(Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors })
    }

    pub(super) fn parse_def(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let name = self.parse_dual_name()?;
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let walls = self.parse_optional_walls()?;
        let params = self.parse_param_list()?;
        self.expect(&GenTok::Colon, "`:`")?;
        let ty = self.parse_expr_until(&[GenTok::Assign, GenTok::Stop])?;
        let value = if self.eat(&GenTok::Assign) {
            Some(self.parse_expr_until(&[GenTok::Stop])?)
        } else {
            None
        };
        Ok(Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value })
    }

    pub(super) fn parse_canon_inst(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value } =
            self.parse_def(reach, body_kind)?
        else {
            unreachable!();
        };
        let Some(value) = value else {
            return self.err("E-GEN-SYNTAX", "「典例」必须写出 `:= <实现项>`");
        };
        if body_kind == BodyKind::Posited {
            return self.err("E-GEN-SYNTAX", "「典例」须给出真实构造项，不得声明为无证公设");
        }
        Ok(Stmt::CanonInst { reach, body_kind, name, univs, walls, params, ty, value })
    }

    pub(super) fn parse_theorem(&mut self, reach: Reach, body_kind: BodyKind) -> R<Stmt> {
        let name = self.parse_dual_name()?;
        let univs = self.parse_optional_univs()?;
        self.active_univs = univs.clone();
        let walls = self.parse_optional_walls()?;
        let params = self.parse_param_list()?;
        self.expect(&GenTok::Colon, "`:`")?;
        let ty = self.parse_expr_until_ident_or(&["证", "证以步", "proof"], &[GenTok::Assign, GenTok::Stop])?;
        let proof = if self.eat_ident("证以步") {
            self.eat(&GenTok::Colon);
            self.parse_eq_chain()?
        } else {
            if self.eat_ident("证") || self.eat_ident("proof") {
                self.eat(&GenTok::Colon);
            }
            self.expect(&GenTok::Assign, "`:=`")?;
            if self.eat_ident("步证") {
                let braced = self.eat(&GenTok::LBrace);
                let c = self.parse_eq_chain()?;
                if braced {
                    self.expect(&GenTok::RBrace, "`}`")?;
                }
                c
            } else if self.at_ident("起") {
                self.parse_eq_chain()?
            } else {
                self.parse_expr_until(&[GenTok::Stop])?
            }
        };
        Ok(Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof })
    }

    pub(super) fn is_eq_step_end_at(&self, idx: usize) -> bool {
        match self.toks.get(idx).map(|t| &t.tok) {
            None | Some(GenTok::Stop | GenTok::RBrace) => true,
            Some(GenTok::Ident(s)) if s == "止" => true,
            Some(GenTok::Sym(s)) if s == "=" => true,
            _ => false,
        }
    }

    /// A step `由 换 e` was read from `at` to here. Refuse it if this is also a term
    /// `换 a 得 b`, which would be the proof of the step.
    pub(super) fn refuse_term_as_step(&mut self, at: usize) -> R<()> {
        if self.read_blank(at, self.i)?.is_none() {
            return Ok(());
        }
        self.i = self.toks.len();
        Err(ParseError::new(
            "E-GEN-AMBIGUOUS",
            self.base_offset + self.toks[at].start,
            "规则 A1 拒收：这一步的根据可读作按等式换写，又可读作「换 … 得 …」这一项，请加括号",
        ))
    }

    /// Parse `[r1, r2, ...]` after `[` has been consumed, where each item is `[逆] <eq> [于 <ctx>]`.
    pub(super) fn parse_rewrite_item_list(&mut self) -> R<Vec<RewriteItem>> {
        if self.at(&GenTok::RBracket) {
            return self.err("E-GEN-SYNTAX", "「换 [...]」列表不能为空");
        }
        let mut items = Vec::new();
        loop {
            let reverse = if self.at_ident("逆") {
                self.refuse_two_meanings("逆", "倒转等式", true)?;
                self.i += 1;
                true
            } else {
                false
            };
            let eq = self.parse_expr_until_ident_or(&["于"], &[GenTok::Comma, GenTok::RBracket])?;
            let ctx = if self.eat_ident("于") {
                Some(self.parse_expr_until(&[GenTok::Comma, GenTok::RBracket])?)
            } else {
                None
            };
            items.push(RewriteItem { eq, reverse, ctx });
            if !self.eat(&GenTok::Comma) {
                break;
            }
            if self.at(&GenTok::RBracket) {
                return self.err("E-GEN-SYNTAX", "「换 [...]」列表逗号后缺少等式项");
            }
        }
        self.expect(&GenTok::RBracket, "`]`")?;
        Ok(items)
    }

    /// Parse `起 e0 = e1 [由 (展 | 逆 <pf> | 换 <eq> [于 <ctx>] | 逆换 <eq> [于 <ctx>] | 换 [...] | <pf>)] ... 止`.
    pub(super) fn parse_eq_chain(&mut self) -> R<GenTerm> {
        self.expect_kw_ident("起", "步证起点「起」")?;
        let start = self.parse_expr_until_sym_or(&["="], &[GenTok::Stop, GenTok::RBrace])?;
        let mut steps = Vec::new();
        while self.eat_sym("=") {
            let rhs = self.parse_expr_until_ident_or_sym(
                &["由", "by", "止"],
                &["="],
                &[GenTok::Stop, GenTok::RBrace],
            )?;
            let justification = if self.eat_ident("由") || self.eat_ident("by") {
                if self.at_ident("展") && self.is_eq_step_end_at(self.i + 1) {
                    self.i += 1;
                    EqJustification::DefEq
                } else if self.at_ident("逆换") {
                    let at = self.i;
                    self.i += 1;
                    if self.at(&GenTok::LBracket) {
                        return self.err(
                            "E-GEN-SYNTAX",
                            "不支持「逆换 [...]」，请在列表中为各项写「逆」，如「由 换 [逆 h1, ...]」",
                        );
                    }
                    let eq = self.parse_expr_until_ident_or_sym(
                        &["于", "止"],
                        &["="],
                        &[GenTok::Stop, GenTok::RBrace],
                    )?;
                    let ctx = if self.eat_ident("于") {
                        Some(self.parse_expr_until_ident_or_sym(
                            &["止"],
                            &["="],
                            &[GenTok::Stop, GenTok::RBrace],
                        )?)
                    } else {
                        None
                    };
                    self.refuse_term_as_step(at)?;
                    EqJustification::Rewrite { eq, reverse: true, ctx }
                } else if self.at_ident("换") {
                    let at = self.i;
                    self.i += 1;
                    if self.eat(&GenTok::LBracket) {
                        let items = self.parse_rewrite_item_list()?;
                        self.refuse_term_as_step(at)?;
                        EqJustification::RewriteChain(items)
                    } else {
                        let eq = self.parse_expr_until_ident_or_sym(
                            &["于", "止"],
                            &["="],
                            &[GenTok::Stop, GenTok::RBrace],
                        )?;
                        let ctx = if self.eat_ident("于") {
                            Some(self.parse_expr_until_ident_or_sym(
                                &["止"],
                                &["="],
                                &[GenTok::Stop, GenTok::RBrace],
                            )?)
                        } else {
                            None
                        };
                        self.refuse_term_as_step(at)?;
                        EqJustification::Rewrite { eq, reverse: false, ctx }
                    }
                } else if self.at_ident("逆") {
                    self.refuse_two_meanings("逆", "倒转等式", true)?;
                    self.i += 1;
                    let pf = self.parse_expr_until_ident_or_sym(
                        &["止"],
                        &["="],
                        &[GenTok::Stop, GenTok::RBrace],
                    )?;
                    EqJustification::SymProof(pf)
                } else {
                    let pf = self.parse_expr_until_ident_or_sym(
                        &["止"],
                        &["="],
                        &[GenTok::Stop, GenTok::RBrace],
                    )?;
                    EqJustification::Proof(pf)
                }
            } else {
                EqJustification::DefEq
            };
            steps.push(EqStep { rhs, justification });
        }
        self.expect_kw_ident("止", "步证终点「止」")?;
        if steps.is_empty() {
            return self.err("E-GEN-SYNTAX", "步证至少须包含一步「= <右式> [由 <根据>]」");
        }
        Ok(GenTerm::EqChain { start: Box::new(start), steps })
    }

    pub(super) fn expect_kw_ident(&mut self, kw: &str, desc: &str) -> R<()> {
        if self.eat_ident(kw) {
            Ok(())
        } else {
            self.err("E-GEN-SYNTAX", format!("期望{}，实得 {:?}", desc, self.peek()))
        }
    }

    pub(super) fn eat_sym(&mut self, sym: &str) -> bool {
        if matches!(self.peek(), Some(GenTok::Sym(s)) if s == sym) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    /// `设 名 「出处」 : 型`
    pub(super) fn parse_state(&mut self) -> R<Stmt> {
        let mut names = Vec::new();
        loop {
            let pos = self.pos();
            let name = self.new_name("所设的名字")?;
            self.refuse_pattern_word(&name, pos)?;
            names.push(name);
            if !self.eat(&GenTok::Pause) {
                break;
            }
        }
        let source = match self.peek() {
            Some(GenTok::Quote(s)) | Some(GenTok::Str(s)) => {
                let s = s.clone();
                // It is printed among what the program itself says.
                if s.contains(['\n', '\r']) {
                    return self.err("E-GEN-SYNTAX", String::from("出处要写在一行里"));
                }
                self.i += 1;
                Some(s)
            }
            _ => None,
        };
        self.expect(&GenTok::Colon, "`:`")?;
        let ty = self.parse_expr_until(&[GenTok::Stop])?;
        Ok(Stmt::State { names, source, ty })
    }

    pub(super) fn parse_example(&mut self) -> R<Stmt> {
        match self.parse_theorem(Reach::Out, BodyKind::Hidden)? {
            Stmt::Theorem { name, univs, walls, params, ty, proof, .. } => {
                Ok(Stmt::Example { name, univs, walls, params, ty, proof })
            }
            _ => unreachable!(),
        }
    }

    // ------------------------------------------------------------ levels

    /// After 型, where a level may stand or an argument: refuse what could be both.
    pub(super) fn refuse_level_or_name(&mut self) -> R<()> {
        let word = |i: usize| match self.toks.get(i).map(|t| &t.tok) {
            Some(GenTok::Ident(w)) => Some(w.as_str()),
            _ => None,
        };
        let inside = self.at(&GenTok::LParen);
        let level = if inside {
            word(self.i + 1).filter(|w| matches!(*w, "升" | "succ" | "大" | "max" | "极大" | "imax"))
        } else {
            word(self.i)
                .filter(|w| matches!(*w, "零" | "省阶" | "省型阶") || self.active_univs.iter().any(|u| u == w))
        };
        level.map_or(Ok(()), |w| self.refuse_two_meanings(w, "宇宙阶", inside))
    }

    pub(super) fn parse_level(&mut self) -> R<GenLevel> {
        self.enter()?;
        let r = self.parse_level_inner();
        self.leave();
        r
    }

    pub(super) fn parse_level_inner(&mut self) -> R<GenLevel> {
        if self.eat_ident("省阶") {
            self.expect(&GenTok::LParen, "`(`")?;
            let e = self.parse_expr_until(&[GenTok::RParen])?;
            self.expect(&GenTok::RParen, "`)`")?;
            return Ok(GenLevel::InferOf(Box::new(e)));
        }
        if self.eat_ident("省型阶") {
            self.expect(&GenTok::LParen, "`(`")?;
            let e = self.parse_expr_until(&[GenTok::RParen])?;
            self.expect(&GenTok::RParen, "`)`")?;
            return Ok(GenLevel::InferSortOf(Box::new(e)));
        }
        match self.peek() {
            Some(GenTok::Nat(n)) => {
                let n = *n;
                if n > MAX_LEVEL_LIT {
                    return self.err("E-GEN-LEVEL", format!("宇宙阶字面量 {n} 超过上限 {MAX_LEVEL_LIT}"));
                }
                self.i += 1;
                Ok(GenLevel::Concrete(if n == 0 { LevelAst::Zero } else { LevelAst::Lit(n) }))
            }
            Some(GenTok::Ident(s)) if s == "零" => {
                self.i += 1;
                Ok(GenLevel::Concrete(LevelAst::Zero))
            }
            Some(GenTok::Ident(s)) => {
                let s = s.clone();
                self.i += 1;
                Ok(GenLevel::Concrete(LevelAst::Param(s)))
            }
            Some(GenTok::LParen) => {
                self.i += 1;
                let op = self.expect_ident("阶算子")?;
                let res = match op.as_str() {
                    "升" | "succ" => GenLevel::Succ(Box::new(self.parse_level()?)),
                    "大" | "max" => {
                        let a = self.parse_level()?;
                        let b = self.parse_level()?;
                        GenLevel::Max(Box::new(a), Box::new(b))
                    }
                    "极大" | "imax" => {
                        let a = self.parse_level()?;
                        let b = self.parse_level()?;
                        GenLevel::IMax(Box::new(a), Box::new(b))
                    }
                    other => return self.err("E-GEN-LEVEL", format!("未知的阶算子「{}」", other)),
                };
                self.expect(&GenTok::RParen, "`)`")?;
                Ok(res)
            }
            other => self.err("E-GEN-LEVEL", format!("期望宇宙阶，实得 {:?}", other)),
        }
    }
}
