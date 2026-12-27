//! [`GeneralSession`] hooks and [`Writer`] statement-level elaboration for `设` / `改` / `例曰`.

use super::*;

impl GeneralSession {
    /// Write a statement out in full. `None`: it was a `设`, and is dealt with.
    pub(in crate::elab_bridge) fn write_out(&mut self, prior: &[DeclAst], stmt: Stmt, pos: usize) -> R<Option<(Stmt, Option<After>)>> {
        if let Stmt::State { names, source, ty } = stmt {
            for name in names {
                self.state(prior, name, source.clone(), &ty, pos)?;
            }
            return Ok(None);
        }
        let nothing_stands = self.carry.stated.is_empty();
        if let (true, Stmt::Notation(OpNotation { body, .. }) | Stmt::Mixfix(MixfixTemplate { body, .. })) =
            (nothing_stands, &stmt)
        {
            if has(body, |p| matches!(p, GenTerm::Change { .. })) {
                return Err(GeneralError::new(CARRY, pos, "正文里有「改」，所改的却还没有立；请先写「设 …」，再立这条记法"));
            }
        }
        if nothing_stands {
            return match stmt {
                Stmt::Example { .. } => Err(GeneralError::new(
                    CARRY, pos, "「例曰」说的是有一例合于所设，此处还没有所设；请写「律曰」",
                )),
                other => Ok(Some((other, None))),
            };
        }
        let new_names: Vec<&DualName> = match &stmt {
            Stmt::Def { name, .. }
            | Stmt::CanonInst { name, .. }
            | Stmt::Theorem { name, .. }
            | Stmt::Example { name, .. } => vec![name],
            Stmt::Ind { name, rec_name, ctors, .. } => {
                [name, rec_name].into_iter().chain(ctors.iter().map(|c| &c.name)).collect()
            }
            _ => Vec::new(),
        };
        let label = match &stmt {
            Stmt::FillBack { label, .. } => label.as_ref(),
            _ => None,
        };
        let new_names = new_names.iter().flat_map(|n| [&n.zh, &n.en]).chain(label);
        if let Some(taken) = new_names.into_iter().find(|n| self.carry.find(n).is_some()) {
            return Err(GeneralError::new(CARRY, pos, format!("「{taken}」是所设的名字，在本篇里不能再定义别的")));
        }
        let stmt = match stmt {
            Stmt::Notation(note) => {
                let turns = |t: &GenTerm| match t {
                    GenTerm::Change { body, .. } => has(body, |p| matches!(p, GenTerm::Slot(_))),
                    _ => false,
                };
                if note.fixity == Fixity::Postfix && has(&note.body, turns) {
                    return Err(GeneralError::new(CARRY, pos, format!(
                        "后缀记法总先贴着前面最近的一段，「甲 ∧ 乙 {0}」会被读成只改了乙；请改用「句曰 「〔P〕 {0}」 := …」，\
                         那样有两种断法的地方会要求加括号",
                        note.symbol
                    )));
                }
                self.check_body(prior, &note.body, pos)?;
                Stmt::Notation(note)
            }
            Stmt::Mixfix(tmpl) => {
                self.check_body(prior, &tmpl.body, pos)?;
                Stmt::Mixfix(tmpl)
            }
            Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value } => {
                let kind = if value.is_none() || body_kind == BodyKind::Posited { Kind::Posited } else { Kind::Def };
                let parts = Parts { params, ty, value };
                let (p, after) = self.write(prior, kind, &name, &univs, &walls, &parts, pos)?;
                let stmt = Stmt::Def { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, value: p.value };
                return Ok(Some((stmt, after)));
            }
            Stmt::CanonInst { reach, body_kind, name, univs, walls, params, ty, value } => {
                let mut w = Writer::new(self, prior, pos);
                w.read = false;
                let params = w.params(&params)?;
                let ty = w.sentence(&ty)?;
                let value = w.sentence(&value)?;
                w.stands_apart("典例")?;
                Stmt::CanonInst { reach, body_kind, name, univs, walls, params, ty, value }
            }
            Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof } => {
                let kind = if body_kind == BodyKind::Posited { Kind::Posited } else { Kind::Law };
                let parts = Parts { params, ty, value: Some(proof) };
                let (p, after) = self.write(prior, kind, &name, &univs, &walls, &parts, pos)?;
                let proof = p.value.ok_or_else(|| {
                    GeneralError::new(CARRY, pos, format!("定律「{}」缺少证明体", name.zh))
                })?;
                let stmt = Stmt::Theorem { reach, body_kind, name, univs, walls, params: p.params, ty: p.ty, proof };
                return Ok(Some((stmt, after)));
            }
            Stmt::Example { name, univs, walls, params, ty, proof } => {
                let parts = Parts { params, ty, value: Some(proof) };
                let (p, after) = self.write(prior, Kind::Example, &name, &univs, &walls, &parts, pos)?;
                let proof = p.value.ok_or_else(|| {
                    GeneralError::new(CARRY, pos, format!("例「{}」缺少证明体", name.zh))
                })?;
                let stmt = Stmt::Theorem {
                    reach: Reach::Out,
                    body_kind: BodyKind::Hidden,
                    name,
                    univs,
                    walls,
                    params: p.params,
                    ty: p.ty,
                    proof,
                };
                return Ok(Some((stmt, after)));
            }
            Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors } => {
                let mut w = Writer::new(self, prior, pos);
                let params = w.params(&params)?;
                let arity = w.sentence(&arity)?;
                let mut out = Vec::with_capacity(ctors.len());
                for c in ctors {
                    let outer = w.scope.len();
                    let fields = w.params(&c.fields)?;
                    let ret = w.sentence(&c.ret)?;
                    w.scope.truncate(outer);
                    out.push(GenCtorDecl { name: c.name, fields, ret });
                }
                w.stands_apart("立型")?;
                Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors: out }
            }
            Stmt::DerivedRule { name, theorem, params, body } => {
                self.not_carried(&theorem, "推曰", pos)?;
                if let Some(b) = &body {
                    let mut w = Writer::new(self, prior, pos);
                    w.sentence(b)?;
                    w.stands_apart("推曰")?;
                }
                Stmt::DerivedRule { name, theorem, params, body }
            }
            Stmt::AskReadings { univs, params, operands, operand_labels, ops, groupings } => {
                let mut w = Writer::new(self, prior, pos);
                w.read = false;
                let params = w.params(&params)?;
                let mut out = Vec::with_capacity(groupings.len());
                for (tree, t) in groupings {
                    out.push((tree, w.sentence(&t)?));
                }
                w.stands_apart("问读")?;
                Stmt::AskReadings { univs, params, operands, operand_labels, ops, groupings: out }
            }
            Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label } => {
                self.not_carried(&orig_name, "回填核对", pos)?;
                self.not_carried(&gen_name, "回填核对", pos)?;
                let mut w = Writer::new(self, prior, pos);
                w.read = false;
                let extra_params = w.params(&extra_params)?;
                let concrete_args = concrete_args.iter().map(|a| w.sentence(a)).collect::<R<_>>()?;
                let proof = proof.map(|p| w.sentence(&p)).transpose()?;
                w.stands_apart("回填核对")?;
                Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label }
            }
            other => other,
        };
        Ok(Some((stmt, None)))
    }

    fn not_carried(&self, word: &str, what: &str, pos: usize) -> R<()> {
        match self.carry.words.contains_key(word) {
            true => Err(GeneralError::new(
                CARRY, pos, format!("「{word}」承了本篇的所设，{what}暂不能用它；到下一篇，它的参数都已写全，就可以用"),
            )),
            false => Ok(()),
        }
    }

    /// Write a statement out, and settle what depends on the types of its variables: for that
    /// it is written a second time, with a question at each [`Writer::doubts`].
    #[allow(clippy::too_many_arguments)]
    fn write(
        &self, prior: &[DeclAst], kind: Kind, name: &DualName, univs: &[String], walls: &[WallTag], parts: &Parts, pos: usize,
    ) -> R<(Parts, Option<After>)> {
        let write = |ask: bool| -> R<Written> {
            let mut w = Writer::new(self, prior, pos);
            w.ask = ask;
            match kind {
                Kind::Def => w.def(parts),
                Kind::Law => w.law(parts),
                Kind::Example => w.example(parts),
                Kind::Posited => w.posited(parts),
            }
        };
        let written = write(false)?;
        let mut check_terms: Vec<&GenTerm> = vec![&parts.ty];
        if let Some(v) = &parts.value {
            check_terms.push(v);
        }
        let carries_stated = kind == Kind::Example || !written.takes.is_empty();
        if carries_stated && self.stmt_uses_instances(&parts.params, &check_terms) {
            return Err(GeneralError::new(
                CARRY,
                pos,
                "这一句承了所设，又使用了实例参数 `{{...}}` 或需实例合成的调用；为免把补入的所设混入实例搜索，请改用 `(@ ...)` 显式传入",
            ));
        }
        let settled = written.doubts.is_empty() || {
            let mut again = write(true)?.parts;
            if kind != Kind::Def {
                again.value = None;
            }
            self.settle(prior, walls, univs, &written.doubts, again, pos)?
        };
        let parts = written.parts.clone();
        // What is posited is written in full as it stands, unless a 改 put something in.
        let to_note = kind != Kind::Posited || written.put_in || !settled;
        let after = After { kind, name: name.clone(), univs: univs.to_vec(), written, unsettled: !settled };
        Ok((parts, to_note.then_some(after)))
    }

    /// Refuse if a doubt turns out true. `false`: the types cannot be found from `parts`.
    fn settle(
        &self, prior: &[DeclAst], walls: &[WallTag], univs: &[String], doubts: &[String], parts: Parts, pos: usize,
    ) -> R<bool> {
        let mut asked = Vec::new();
        let done = self.lower_def_asking(
            prior, Reach::In, BodyKind::Hidden, Role::Lv, probe(), univs.to_vec(), walls.to_vec(), parts.params,
            parts.ty, parts.value, pos, Some(&mut asked),
        );
        if done.is_err() {
            return Ok(false);
        }
        for q in asked.iter().filter(|q| !q.unclear) {
            if self.same_type(prior, univs, &q.around, &q.is, &q.like) {
                return match doubts.get(q.number) {
                    Some(doubt) => Err(two(pos, doubt)),
                    None => Ok(false),
                };
            }
        }
        Ok((0..doubts.len()).all(|k| asked.iter().any(|q| q.number == k && !q.unclear)))
    }

    /// Are `a` and `b`, types under `around`, the same for the kernel?
    /// If a limit stops it, `process_statement` refuses the statement that asked.
    pub(super) fn same_type(&self, prior: &[DeclAst], univs: &[String], around: &[Binder], a: &Term, b: &Term) -> bool {
        if a == b {
            return true;
        }
        if self.unlike(prior, a, b) {
            return false;
        }
        let var = written("所问", around.len());
        let mut params = around.to_vec();
        params.push(Binder { name: var.clone(), ty: a.clone() });
        let asks = DeclAst {
            reach: Reach::In,
            role: Role::Yong,
            body: BodyKind::Hidden,
            name: probe(),
            rec_name: None,
            univs: univs.to_vec(),
            walls: ALL_WALLS.to_vec(),
            params,
            ty: b.clone(),
            ctors: Vec::new(),
            value: Some(Term::Ident(var)),
        };
        self.kernel_admits(prior, asks).is_ok()
    }

    /// Can one see without the kernel that two types differ?
    fn unlike(&self, prior: &[DeclAst], a: &Term, b: &Term) -> bool {
        if let (Term::Arrow { doms, cod }, Term::Arrow { doms: others, cod: other }) = (a, b) {
            if doms.len() == others.len() {
                return doms.iter().zip(others).any(|(a, b)| self.unlike(prior, a, b)) || self.unlike(prior, cod, other);
            }
        }
        matches!((self.fixed_head(prior, a), self.fixed_head(prior, b)), (Some(a), Some(b)) if a != b)
    }

    /// What a type begins with, if no definition can turn that into something else.
    fn fixed_head(&self, prior: &[DeclAst], t: &Term) -> Option<String> {
        let name = match t {
            Term::Prop | Term::Type(_) | Term::Sort(_) => return Some(String::from("型")),
            Term::Arrow { .. } | Term::Forall { .. } => return Some(String::from("→")),
            Term::App { head, .. } => return self.fixed_head(prior, head).filter(|_| !matches!(**head, Term::Fun { .. })),
            Term::Ident(name) | Term::Inst { name, .. } => name,
            Term::Fun { .. } | Term::Let { .. } | Term::Match { .. } | Term::Fix { .. } => return None,
        };
        let unfolds = if name.contains('@') {
            false
        } else if let Some(i) = find_prior_decl_idx(prior, name) {
            prior[i].body == BodyKind::Shown && prior[i].rec_name.is_none()
        } else if let Some(NameRef::Item { face, item }) = self.table.lookup(name) {
            let unit = self.store.get(face)?;
            match unit.items().get(usize::from(item.0))?.body {
                Body::Shown(body) => !matches!(unit.nodes().get(body.0 as usize)?, Xing::Ind { .. }),
                _ => false,
            }
        } else {
            true
        };
        (!unfolds).then(|| name.clone())
    }

    /// How many of what the word `name` asks for its readers do not see (`{x : T}`).
    pub(super) fn unwritten(&self, name: &str) -> usize {
        self.implicits.get(name).map_or(0, |mask| mask.iter().filter(|m| **m).count())
    }

    /// With how many things after it the word `name`, which rests on nothing stated, is a
    /// sentence. Its parameters in braces are not written.
    pub(super) fn says_after(&self, prior: &[DeclAst], name: &str) -> Option<usize> {
        let unwritten = self.unwritten(name);
        if let Some(i) = find_prior_decl_idx(prior, name) {
            let decl = Some(&prior[i]).filter(|d| d.name.is(name))?;
            return (decl.params.len() + self.sentence_after(&prior[..i], &decl.ty)?).checked_sub(unwritten);
        }
        let NameRef::Item { face, item } = self.table.lookup(name)? else { return None };
        let unit = self.store.get(face)?;
        match self.ends_in(unit, unit.items().get(usize::from(item.0))?.sig, 0)? {
            (after, End::Sentence) => after.checked_sub(unwritten),
            _ => None,
        }
    }

    /// Does an earlier chapter define `name`, of the text or of the library it draws on?
    pub(super) fn of_a_chapter(&self, name: &str) -> bool {
        match self.table.lookup(name) {
            Some(NameRef::Item { face, .. }) => {
                self.chapters.iter().map(|c| c.face).chain(self.library_units.iter().map(|u| u.face)).any(|f| f == face)
            }
            _ => false,
        }
    }

    /// With how many things after it something of the type `ty` is a sentence.
    fn sentence_after(&self, prior: &[DeclAst], ty: &Term) -> Option<usize> {
        match self.ends(prior, ty)? {
            (after, End::Sentence) => Some(after),
            _ => None,
        }
    }

    /// What one has of something of the type `ty` once it is given all it asks for. A name of a
    /// type (`定义 性 := 数 → 理境`) is looked into, as far as that is plain.
    fn ends(&self, prior: &[DeclAst], ty: &Term) -> Option<(usize, End)> {
        let more = |n: usize, rest: &Term| self.ends(prior, rest).map(|(after, end)| (n + after, end));
        let (name, given) = match ty {
            Term::Prop => return Some((0, End::Sentence)),
            Term::Type(_) | Term::Sort(_) => return Some((0, End::Kind)),
            Term::Arrow { doms, cod } => return more(doms.len(), cod),
            Term::Forall { binders, body } => return more(binders.len(), body),
            Term::Ident(name) | Term::Inst { name, .. } => (name, 0),
            Term::App { head, args } => match &**head {
                Term::Ident(name) | Term::Inst { name, .. } => (name, args.len()),
                _ => return None,
            },
            _ => return None,
        };
        if let Some(i) = find_prior_decl_idx(prior, name) {
            let named = Some(&prior[i]).filter(|d| d.body == BodyKind::Shown && d.rec_name.is_none() && d.params.len() == given)?;
            return self.ends(&prior[..i], named.value.as_ref()?);
        }
        let NameRef::Item { face, item } = self.table.lookup(name)? else { return None };
        let unit = self.store.get(face)?;
        let Body::Shown(at) = unit.items().get(usize::from(item.0))?.body else { return None };
        self.ends_in(unit, at, given)
    }

    /// The same for `at` in `unit`, with `given` things after it.
    fn ends_in<'z>(&'z self, mut unit: &'z daoli_wen_ti::Zi<Xing>, mut at: daoli_wen_ti::Local, mut given: usize) -> Option<(usize, End)> {
        let mut after = 0;
        loop {
            match unit.nodes().get(at.0 as usize)? {
                Xing::App { fun, .. } => (at, given) = (*fun, given + 1),
                Xing::Lam { body, .. } if given > 0 => (at, given) = (*body, given - 1),
                Xing::Pi { cod, .. } if given == 0 => (at, after) = (*cod, after + 1),
                Xing::Sort(level) if given == 0 => {
                    let mut fuel = Fuel::new(STEP_BUDGET);
                    let sentence = level_is_always_zero(level, &mut fuel).ok()?;
                    return Some((after, if sentence { End::Sentence } else { End::Kind }));
                }
                Xing::ItemRef { item, .. } => match unit.items().get(usize::from(item.0))?.body {
                    Body::Shown(body) => at = body,
                    _ => return None,
                },
                Xing::Ext { import, .. } => {
                    let from = unit.imports().get(usize::from(import.0))?;
                    unit = self.store.get(from.face)?;
                    match unit.items().get(usize::from(from.item.0))?.body {
                        Body::Shown(body) => at = body,
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
    }

    /// Read the body of a 记法 or 句曰 as its author's own sentence.
    /// What depends on the types of its variables is settled where it is used.
    fn check_body(&self, prior: &[DeclAst], body: &GenTerm, pos: usize) -> R<()> {
        Writer::new(self, prior, pos).sentence(body).map(|_| ())
    }

    /// `设 name : ty`
    fn state(&mut self, prior: &[DeclAst], name: String, source: Option<String>, ty: &GenTerm, pos: usize) -> R<()> {
        let no = |msg: String| Err(GeneralError::new(CARRY, pos, msg));
        if self.carry.find(&name).is_some() {
            return no(format!("「{name}」已经设过了"));
        }
        if self.known_words.contains(&name) {
            let from = match self.table.lookup(&name) {
                Some(NameRef::Item { face, .. } | NameRef::Ctor { face, .. } | NameRef::Rec { face, .. }) => {
                    self.library_units.iter().find(|u| u.face == face)
                }
                None => None,
            };
            let from = from.map_or_else(String::new, |u| format!("，是「引」带来的单元 {} 里的词", u.id));
            return no(format!("「{name}」已有定义{from}，不能再作所设的名字"));
        }
        let rules = self.derived_rules.values().filter_map(|r| Some((r.name.as_str(), r.body.as_ref()?)));
        for (says, body) in self.notations.bodies().chain(rules) {
            if has(body, |p| own_binders(p).contains(&name.as_str())) {
                return no(format!("先前的「{says}」正文里有名叫「{name}」的变量，再设「{name}」就分不清了；请换一个名字"));
            }
        }
        if ty.is_omitted()
            || has(ty, |p| matches!(p, GenTerm::InferCtx(_) | GenTerm::RuleCall { .. }))
            || self.stmt_uses_instances(&[], &[ty])
        {
            return no(format!("「设 {name}」的型要写出来，不能是 `_`，也不能含省境、推法或实例合成"));
        }
        let write = |ask: bool| -> R<(GenTerm, Writer)> {
            let mut w = Writer::new(self, prior, pos);
            (w.settle, w.ask) = (true, ask);
            Ok((w.sentence(ty)?, w))
        };
        let (ty, w) = write(false)?;
        if let Some(p) = w.spoken.used.iter().find(|n| self.carry.find(n).is_some_and(|s| s.premise)) {
            return no(format!("「设 {name}」的型里提到了前提「{p}」；所设只能说到所论的东西"));
        }
        let takes = w.takes();
        w.no_search(&takes)?;

        // The kernel says whether this is a type at all, and whether it is a proposition.
        let params = self.carry.binders(&takes);
        let admits = |params: Vec<GenBinder>, sort: GenTerm, value: GenTerm| -> R<DeclAst> {
            let decl = self.lower_def(
                prior, Reach::In, BodyKind::Hidden, Role::Yong, probe(), Vec::new(), ALL_WALLS.to_vec(), params, sort,
                Some(value), pos,
            )?;
            self.kernel_admits(prior, decl.clone()).map_err(|e| GeneralError::new("E-GEN-KERNEL", pos, e))?;
            Ok(decl)
        };
        let (premise, term) = match admits(params.clone(), GenTerm::Prop, ty.clone()) {
            Ok(decl) => (true, decl.value.expect("given above")),
            Err(e) if stopped(&e.msg) => return Err(e),
            Err(_) => {
                let mut params = params.clone();
                params.push(GenBinder::plain(name.clone(), ty.clone(), false));
                match admits(params, GenTerm::Omitted, GenTerm::Prop) {
                    Ok(mut decl) => (false, decl.params.pop().expect("given above").ty),
                    Err(e) => return no(format!("「设 {name}」：冒号后面不是一个型。{}", e.msg)),
                }
            }
        };
        if !w.doubts.is_empty() {
            let parts = Parts { params, ty: write(true)?.0, value: None };
            if !self.settle(prior, &ALL_WALLS, &[], &w.doubts, parts, pos)? {
                return Err(GeneralError::new(TWO, pos, UNTYPED));
            }
        }
        let mut new = Stated {
            name,
            source,
            origin_chapter: None,
            ty,
            term,
            premise,
            says_after: None,
            thing: false,
            one: false,
            needs: takes,
            remarks: w.remarks,
        };
        let around = self.carry.around();
        let kind = new.kind_in(&around);
        let end = self.ends(prior, &kind);
        if !premise {
            new.says_after = match end {
                Some((after, End::Sentence)) => Some(after),
                Some(_) => None,
                None => self.same_type(prior, &[], &around, &kind, &Term::Prop).then_some(0),
            };
            new.thing = end.is_none() && new.says_after.is_none();
            new.one = matches!(&kind, Term::Ident(n) if around.iter().any(|b| b.name == *n));
        }
        let older = self.carry.stated.iter().find(|s| {
            let taken = || self.carry.words.values().any(|c| c.takes.contains(&s.name));
            let noted = || self.notations.bodies().any(|(_, b)| {
                has(b, |p| match p {
                    GenTerm::Word(w) => *w == s.name,
                    GenTerm::Change { what, .. } => what.iter().any(|(n, _)| *n == s.name),
                    _ => false,
                })
            });
            // 有鱼 says that fish are in the marsh; nobody takes it to say that they come in, or
            // to be about what is only named later as a kind of its own.
            new.thing && !s.premise && (taken() || noted())
                && self.same_type(prior, &[], &around, &kind, &s.kind_in(&around))
        });
        if let Some(older) = older {
            return Err(two(pos, &format!(
                "「{0}」与「{1}」是同一类东西，而前面已有词承了「{0}」；此后再用那些词，读者分不清说的是哪一个。\
                 请把「设 {1}」移到那些词的前面",
                older.name, new.name
            )));
        }
        self.known_words.insert(new.name.clone());
        self.notations.mark_blanks = true;
        self.carry.stated.push(new);
        Ok(())
    }

    /// The statement is lowered. Take note of what it carries, and of what it rests on.
    pub(in crate::elab_bridge) fn carried(&mut self, draft: &mut ChapterDraft, after: After, decl: &DeclAst, pos: usize) -> R<()> {
        if let Some(untyped) = after.untyped(pos) {
            return Err(untyped);
        }
        let Written { parts, takes, own, put_in, remarks, holds, turns, .. } = after.written;
        let mine = parts.params.len() - takes.len().min(parts.params.len());
        let kind = after.kind;
        if kind == Kind::Example {
            self.kernel_admits(&draft.decls, decl.clone()).map_err(|e| GeneralError::new("E-GEN-KERNEL", pos, e))?;
        }
        let variable = |name: &String| decl.params.iter().find(|b| said(&b.name) == *name);
        let premise = |name: &&String| self.carry.find(name).is_some_and(|s| s.premise);
        let mut needed = Names::new();
        if let Some(value) = &decl.value {
            self.carry.needed(value, &mut needed);
        }
        let idle: Names = match kind {
            Kind::Law => {
                let idle = |n: &&String| variable(n).is_some_and(|b| !needed.contains(&b.name));
                takes.iter().filter(premise).filter(idle).cloned().collect()
            }
            _ => Names::new(),
        };
        // In the names of the author, so that alike looks alike; but its parameters are not to
        // be taken for the words of the same name.
        let plainly = |t: &Term| Plain::called(decl.params.iter().map(|b| (b.name.clone(), b.name.clone()))).term(t);
        let restates = match kind {
            Kind::Law => {
                let says = plainly(&decl.ty);
                takes.iter().filter(premise).find(|n| variable(n).is_some_and(|b| plainly(&b.ty) == says)).cloned()
            }
            _ => None,
        };
        let alone = own == 0;
        if kind != Kind::Example && !takes.is_empty() {
            // 几年后, given by λ how many, is a year as well.
            let mut comes_to = vec![&decl.ty];
            while let Some(Term::Arrow { cod, .. }) = comes_to.last() {
                comes_to.push(cod);
            }
            let same = |ty: &Term, like: &Term| self.same_type(&draft.decls, &decl.univs, &decl.params, ty, like);
            let is = |like: &Term| comes_to.iter().any(|ty| same(ty, like));
            let grown = parts.value.as_ref().filter(|_| kind == Kind::Def).map(|v| self.carry.grown_from(v)).unwrap_or_default();
            let of_kind = |n: &&String| {
                grown.contains(*n) && !premise(n) && is(&self.carry.find(n).expect("it stands").kind_in(&decl.params))
            };
            // Who uses the word does not write its parameters in braces.
            let given = parts.params[takes.len()..].iter().filter(|b| !b.implicit).count();
            let says = self.sentence_after(&draft.decls, &decl.ty);
            let says = says.or_else(|| same(&decl.ty, &Term::Prop).then_some(0));
            let carrier = Carrier {
                name: after.name.zh.clone(),
                reach: decl.reach,
                of_kind: takes.iter().filter(of_kind).cloned().collect(),
                says_after: says.filter(|_| kind == Kind::Def).map(|n| n + given),
                holds,
                own: mine,
                turns,
                takes: takes.clone(),
                idle: idle.clone(),
            };
            self.carry.words.insert(after.name.en.clone(), carrier.clone());
            self.carry.words.insert(after.name.zh.clone(), carrier);
        }
        let mut refs = Names::new();
        collect_decl_free_refs(decl, &mut refs);
        if kind == Kind::Def && takes.is_empty() && put_in {
            self.carry.settled.extend([after.name.zh.clone(), after.name.en.clone()]);
        }
        let posited = self.posited_deps(&draft.decls, refs.iter().map(String::as_str));

        let mut statement = decl.clone();
        if decl.role == Role::Lv {
            statement.value = None;
            // By itself the statement mostly keeps the names it was written with.
            if let Ok(plain) = self.lower_def(
                &draft.decls, decl.reach, decl.body, decl.role, decl.name.clone(), after.univs, decl.walls.clone(),
                parts.params.clone(), parts.ty.clone(), None, pos,
            ) {
                statement = plain;
            }
        }
        for (b, by) in statement.params.iter_mut().zip(&parts.params) {
            name_as_written(&mut b.ty, By::Term(&by.ty));
        }
        name_as_written(&mut statement.ty, By::Term(&parts.ty));
        if let (Some(value), Some(by)) = (&mut statement.value, &parts.value) {
            name_as_written(value, By::Term(by));
        }
        let shows = kind == Kind::Example && alone && posited.is_empty();
        draft.carried.push(Draft {
            note: CarryNote {
                kind: String::from(match kind {
                    Kind::Def => "定义",
                    Kind::Law => "律",
                    Kind::Example => "例",
                    Kind::Posited => "立据",
                }),
                name: after.name.zh,
                unused: takes.iter().filter(|n| idle.contains(*n)).cloned().collect(),
                takes,
                whole: String::new(),
                restates,
                shown_by: None,
                posited,
                put_in,
                remarks,
            },
            statement,
            mask: parts.params.iter().map(|b| b.implicit).collect(),
            fits: shows.then_some(self.carry.stated.len()),
        });
        Ok(())
    }

    /// True iff `name` resolves in `self.table` to an exported (`Reach::Out`) kernel item.
    fn is_exported_global(&self, name: &str) -> bool {
        let Some(r) = self.table.lookup(name) else {
            return false;
        };
        let (face, item) = match r {
            NameRef::Item { face, item }
            | NameRef::Ctor { face, item, .. }
            | NameRef::Rec { face, item } => (face, item),
        };
        self.store
            .get(face)
            .and_then(|u| u.items().get(usize::from(item.0)))
            .is_some_and(|m| m.reach == Reach::Out)
    }

    /// The chapter ends, and with it what was stated. Returns what was, what each
    /// statement made of it, and the source chapter id if this chapter used `承设`.
    /// Saves a read-only [`SavedCarry`] snapshot for any subsequent `续篇 ... 承设`,
    /// then reverts active carried words to ordinary explicit-parameter words and
    /// withdraws carry-dependent notations (preserving single-chapter defaults).
    pub(in crate::elab_bridge) fn put_down(
        &mut self,
        chapter_id: &str,
        carried: Vec<Draft>,
        implicits: &BTreeMap<String, Vec<bool>>,
    ) -> (Vec<StatedThing>, Vec<CarryNote>, Option<String>) {
        let mut carry = core::mem::take(&mut self.carry);
        self.carry.past = core::mem::take(&mut carry.past);
        self.carry.settled = core::mem::take(&mut carry.settled);
        self.carry.ended = core::mem::take(&mut carry.ended);
        let carried_from = carry.carried_from.take();
        if carry.stated.is_empty() {
            return (Vec::new(), Vec::new(), carried_from);
        }
        self.notations.mark_blanks = false;
        let signs = self.notations.signs();
        let (taken_ops, taken_mix, lost_infix) = self.notations.take_matching(|body| carry.is_in(body));
        let lost_infix_set: BTreeSet<String> = lost_infix.iter().cloned().collect();
        let (prec_edges, prec_assoc) = self.prec.rules_involving(&lost_infix_set);
        for sign in &lost_infix {
            self.prec.forget(sign);
        }

        // Validate `Reach::Out` exportability for any future `续篇 ... 承设`:
        // `admit_unit` has already populated `self.table` with ONLY `Reach::Out` items.
        let stated_names: Names = carry.stated.iter().map(|s| s.name.clone()).collect();
        let mut unexportable_reason: Option<String> = None;
        for s in &carry.stated {
            let bound: BTreeSet<String> = s
                .needs
                .iter()
                .enumerate()
                .map(|(i, n)| written(n, i))
                .collect();
            let mut refs = BTreeSet::new();
            collect_term_free_ast_refs(&s.term, &bound, &mut refs);
            if let Some(priv_ref) = refs.iter().find(|r| !self.is_exported_global(r)) {
                unexportable_reason = Some(format!(
                    "前篇「{chapter_id}」的所设「{}」依赖了篇内私有项「{priv_ref}」，无法跨篇承接",
                    s.name
                ));
                break;
            }
        }
        if unexportable_reason.is_none() {
            let check_notations = taken_ops
                .iter()
                .map(|o| (o.symbol.as_str(), &o.body))
                .chain(taken_mix.iter().map(|m| (m.raw_pattern.as_str(), &m.body)));
            for (label, body) in check_notations {
                let mut ar = Around::default();
                free_idents(body, &BTreeSet::new(), &mut ar);
                if let Some(priv_ref) = ar
                    .names
                    .iter()
                    .find(|r| !stated_names.contains(*r) && !self.is_exported_global(r))
                {
                    unexportable_reason = Some(format!(
                        "前篇「{chapter_id}」的关联记法/句式「{label}」引用了篇内私有项「{priv_ref}」，无法跨篇承接"
                    ));
                    break;
                }
            }
        }
        let exported_words: BTreeMap<String, Carrier> = carry
            .words
            .iter()
            .filter(|(_, c)| c.reach == Reach::Out)
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let saved_stated: Vec<Stated> = carry
            .stated
            .iter()
            .map(|s| Stated {
                origin_chapter: s.origin_chapter.clone().or_else(|| Some(String::from(chapter_id))),
                ..s.clone()
            })
            .collect();
        let mut saved_fits = carry.inherited_fits.clone();
        for d in &carried {
            if let Some(n) = d.fits {
                saved_fits.push((n, format!("{chapter_id}.{}", d.note.name)));
            }
        }
        self.chapter_carries.insert(
            String::from(chapter_id),
            SavedCarry {
                stated: saved_stated,
                words: exported_words,
                settled: self.carry.settled.clone(),
                op_notations: taken_ops,
                mixfix_templates: taken_mix,
                prec_edges,
                prec_assoc,
                fits: saved_fits,
                unexportable_reason,
            },
        );

        self.carry.ended.extend(signs.difference(&self.notations.signs()).cloned());
        for s in &carry.stated {
            self.carry.ended.insert(s.name.clone());
            self.known_words.remove(&s.name);
        }
        self.carry.past.extend(carry.words.iter().map(|(word, c)| (word.clone(), c.takes.clone())));
        let (notes, prec) = (&self.notations, &self.prec);
        let fits: Vec<(usize, String)> =
            carried.iter().filter_map(|d| Some((d.fits?, d.note.name.clone()))).collect();
        let inherited_fits = &carry.inherited_fits;
        let done = carried.into_iter().map(|d| {
            let mut note = d.note;
            note.whole = render_decl_statement(&d.statement, &d.mask, notes, prec, implicits);
            let last = carry.stated.iter().rposition(|s| note.takes.contains(&s.name));
            if let (true, Some(last)) = (note.kind == "律", last) {
                note.shown_by = fits
                    .iter()
                    .chain(inherited_fits.iter())
                    .find(|(n, _)| *n > last)
                    .map(|(_, name)| name.clone());
            }
            note
        });
        let done = done.collect();
        let stated = carry.stated.into_iter().map(|s| StatedThing {
            says: render_term_readable_with_implicits(&Plain::to_print(notes, implicits).term(&s.term), notes, prec, implicits),
            name: s.name,
            source: s.source,
            origin_chapter: s.origin_chapter,
            premise: s.premise,
            granted: s.premise || !plainly_there(&s.term),
            remarks: s.remarks,
        });
        (stated.collect(), done, carried_from)
    }

    /// Explicitly restore a sealed earlier chapter's `设`/`改` context for `续篇 ... 承设`.
    /// Validates `Reach::Out` exportability, name collisions, notation/skeleton conflicts,
    /// and precedence acyclicity (`E-GEN-PREC-CYCLE`).
    pub(in crate::elab_bridge) fn restore_carry(
        &mut self,
        target: Option<&str>,
        pos: usize,
    ) -> R<()> {
        let src_id = match target {
            Some(t) => self
                .chapters
                .iter()
                .find(|c| c.id == t || c.zh_label == t || c.en_label == t)
                .map(|c| c.id.clone())
                .ok_or_else(|| {
                    GeneralError::new(CARRY, pos, format!("「承设」所指源篇「{t}」尚未封存或不存在"))
                })?,
            None => self.last_chapter_id.clone().ok_or_else(|| {
                GeneralError::new(CARRY, pos, "「承设」之前尚无已封存的前篇")
            })?,
        };
        let saved = self.chapter_carries.get(&src_id).cloned().ok_or_else(|| {
            GeneralError::new(CARRY, pos, format!("源篇「{src_id}」没有立下任何「设」，无法「承设」"))
        })?;
        if let Some(why) = saved.unexportable_reason {
            return Err(GeneralError::new(CARRY, pos, why));
        }
        for s in &saved.stated {
            if self.table.lookup(&s.name).is_some()
                || self.notations.is_operator(&s.name)
                || self.known_words.contains(&s.name)
            {
                return Err(GeneralError::new(
                    CARRY,
                    pos,
                    format!("「承设」引入的所设名「{}」与当前已有定义或算符冲突", s.name),
                ));
            }
        }
        // Re-check all withdrawn carry-notations against current `self.notations` & `self.table`.
        let stated_names: Names = saved.stated.iter().map(|s| s.name.clone()).collect();
        for op in &saved.op_notations {
            let mut ar = Around::default();
            free_idents(&op.body, &BTreeSet::new(), &mut ar);
            if let Some(missing) = ar
                .names
                .iter()
                .find(|r| !stated_names.contains(*r) && !self.is_exported_global(r))
            {
                return Err(GeneralError::new(
                    CARRY,
                    pos,
                    format!("「承设」恢复记法「{}」失败：引用的词「{missing}」未导出", op.symbol),
                ));
            }
            if let Some(priv_inst) = ar.names.iter().find(|r| {
                self.instances
                    .entries()
                    .iter()
                    .any(|e| (e.name == **r || e.en_name == **r) && e.reach != Reach::Out)
            }) {
                return Err(GeneralError::new(
                    CARRY,
                    pos,
                    format!("「承设」恢复记法「{}」失败：引用的典例「{priv_inst}」非导出（内）", op.symbol),
                ));
            }
            self.notations
                .add_op(op.clone())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        }
        for tmpl in &saved.mixfix_templates {
            let mut ar = Around::default();
            free_idents(&tmpl.body, &BTreeSet::new(), &mut ar);
            if let Some(missing) = ar
                .names
                .iter()
                .find(|r| !stated_names.contains(*r) && !self.is_exported_global(r))
            {
                return Err(GeneralError::new(
                    CARRY,
                    pos,
                    format!("「承设」恢复句式「{}」失败：引用的词「{missing}」未导出", tmpl.raw_pattern),
                ));
            }
            if let Some(priv_inst) = ar.names.iter().find(|r| {
                self.instances
                    .entries()
                    .iter()
                    .any(|e| (e.name == **r || e.en_name == **r) && e.reach != Reach::Out)
            }) {
                return Err(GeneralError::new(
                    CARRY,
                    pos,
                    format!("「承设」恢复句式「{}」失败：引用的典例「{priv_inst}」非导出（内）", tmpl.raw_pattern),
                ));
            }
            self.notations
                .add_mixfix(tmpl.clone())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        }
        // Re-run precedence acyclicity and associativity conflict checks.
        for (op, assoc) in &saved.prec_assoc {
            if self.notations.has_infix(op) && self.prec.assoc_of(op) != Some(*assoc) {
                self.prec
                    .declare_assoc(op, *assoc)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            }
        }
        for edge in &saved.prec_edges {
            if self.notations.has_infix(&edge.tighter)
                && self.notations.has_infix(&edge.looser)
                && !self.prec.is_tighter(&edge.tighter, &edge.looser)
            {
                self.prec
                    .declare_tighter(&edge.tighter, &edge.looser)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            }
        }
        for s in &saved.stated {
            self.carry.ended.remove(&s.name);
            self.known_words.insert(s.name.clone());
        }
        for word in saved.words.keys() {
            self.carry.past.remove(word);
        }
        self.carry.stated = saved.stated;
        self.carry.words = saved.words;
        self.carry.settled.extend(saved.settled);
        self.carry.carried_from = Some(src_id);
        self.carry.inherited_fits = saved.fits;
        self.notations.mark_blanks = true;
        Ok(())
    }

    /// True if `params` or `terms` uses any `{{...}}` instance binder or invokes
    /// a declaration requiring instance synthesis (excluding explicit `(@ ...)` calls).
    pub(super) fn stmt_uses_instances(&self, params: &[GenBinder], terms: &[&GenTerm]) -> bool {
        if params.iter().any(|b| b.instance) {
            return true;
        }
        let has_inst = |t: &GenTerm| -> bool {
            has(t, |p| match p {
                GenTerm::Forall { binders, .. } | GenTerm::Fun { binders, .. } => {
                    binders.iter().any(|b| b.instance)
                }
                GenTerm::Ident(w) | GenTerm::Word(w) => self.instance_masks.contains_key(w),
                _ => false,
            })
        };
        params.iter().any(|b| has_inst(&b.ty)) || terms.iter().any(|t| has_inst(t))
    }
}

impl Writer<'_> {
    /// The stated things that what was written out so far speaks of, and what they need.
    fn takes(&self) -> Vec<String> {
        self.carry.with_needs(&self.spoken.used).into_iter().map(|s| s.name.clone()).collect()
    }

    /// 省境 searches the variables in sight, and what is put in for the author is among them.
    fn no_search(&self, takes: &[String]) -> R<()> {
        if self.looks && !takes.is_empty() {
            return self.no(String::from("这一句承了所设，又用了「省境」；「省境」会把补进来的名字也算在内，请直接写出名字"));
        }
        Ok(())
    }

    fn takes_nothing(&self, what: &str) -> R<()> {
        match self.spoken.used.iter().next() {
            Some(n) => self.no(format!("{what}不能承接所设，这里却说到了「{n}」（直接写出，或用了承它的词）")),
            None => Ok(()),
        }
    }

    /// It takes nothing, and what it says in full is not shown, so nothing may be put in.
    fn stands_apart(&self, what: &str) -> R<()> {
        self.takes_nothing(what)?;
        if self.read && self.put_in {
            return self.no(format!("{what}里用了「改」，补进了没有写出的话；请先把那段话立成定义，再在这里用那个词"));
        }
        match self.doubts.is_empty() {
            true => Ok(()),
            false => Err(GeneralError::new(TWO, self.pos, UNTYPED)),
        }
    }

    fn def(mut self, parts: &Parts) -> R<Written> {
        let own = self.params(&parts.params)?;
        let ty = self.sentence(&parts.ty)?;
        let (value, flow) = match &parts.value {
            Some(v) => self.walk(v).map(|(v, flow)| (Some(v), flow))?,
            None => (None, Flow::default()),
        };
        self.idle(0, &flow);
        if let Some(p) = self.spoken.used.iter().find(|n| self.carry.find(n).is_some_and(|s| s.premise)) {
            return self.no(format!("定义里提到了所设的前提「{p}」；定义只承所论的东西，前提由「律曰」去承"));
        }
        let holds = flow.holds;
        let turns = flow.changed.into_keys().chain(flow.unseen.into_keys()).collect();
        Ok(Written { holds, turns, ..self.written(own, ty, value)? })
    }

    fn law(mut self, parts: &Parts) -> R<Written> {
        if parts.ty.is_omitted() {
            return self.no(String::from("承了所设的律，要把所说的那句话写出来，不能写 `_`"));
        }
        let own = self.params(&parts.params)?;
        let (ty, flow) = self.walk(&parts.ty)?;
        self.idle(0, &flow);
        self.spoken.used.extend(self.carry.premises());
        let takes = self.takes();
        let put_in = self.put_in;
        self.read = false;
        let (proof, of) = self.apart(|w| parts.value.as_ref().map(|p| w.sentence(p)).transpose())?;
        if let Some(n) = of.used.iter().find(|n| !takes.contains(n)) {
            return self.no(format!(
                "证明里用到了「{n}」，陈述和所设的前提却都没有说到它，读者看不出这条律与它有关；\
                 请在陈述里说明，或另取一个名字，写成这条律的参数"
            ));
        }
        Ok(Written { put_in, ..self.written(own, ty, proof)? })
    }

    /// What is posited without a proof would hold of everything of the kind, not only of what is stated.
    fn posited(mut self, parts: &Parts) -> R<Written> {
        let own = self.params(&parts.params)?;
        let ty = self.sentence(&parts.ty)?;
        let value = parts.value.as_ref().map(|v| self.sentence(v)).transpose()?;
        self.takes_nothing("无证的公设（只说所设的这一个，请写「设」；要立普遍的，请自己写出 ∀）")?;
        self.written(own, ty, value)
    }

    /// What it takes stands before its own parameters.
    fn written(self, own: Vec<GenBinder>, ty: GenTerm, value: Option<GenTerm>) -> R<Written> {
        let takes = self.takes();
        self.no_search(&takes)?;
        let count = own.len();
        let mut params = self.carry.binders(&takes);
        params.extend(own);
        Ok(Written {
            parts: Parts { params, ty, value },
            takes,
            own: count,
            doubts: self.doubts,
            put_in: self.put_in,
            remarks: self.remarks,
            holds: Vec::new(),
            turns: Names::new(),
        })
    }

    fn example(mut self, parts: &Parts) -> R<Written> {
        let own = self.params(&parts.params)?;
        if let Some(n) = self.spoken.used.iter().next() {
            return self.no(format!("「例曰」的参数里提到了所设的「{n}」；例子自己另取一套，参数在它之外，不能说到所设"));
        }
        let says = self.sentence(&parts.ty)?;
        let all: Vec<String> = self.carry.stated.iter().map(|s| s.name.clone()).collect();
        self.no_search(&all)?;
        self.read = false;
        let (proof, of) = self.apart(|w| parts.value.as_ref().map(|p| w.sentence(p)).transpose())?;
        if !of.used.is_empty() {
            let all = self.carry.stated.iter().map(|s| s.name.as_str()).filter(|n| of.used.contains(*n));
            let all = all.collect::<Vec<_>>().join("、");
            let mut by = None;
            if let Some(p) = &parts.value {
                each_part(p, &mut |p| match p {
                    GenTerm::Ident(w) | GenTerm::Word(w) if self.carry.words.contains_key(w) => by = by.take().or(Some(w.clone())),
                    _ => {}
                });
            }
            let by = by.map(|w| format!("（「{w}」就承了所设）")).unwrap_or_default();
            return self.no(format!(
                "「例曰」的证明里用到了所设的「{all}」{by}；例子要自己拿出一套，不能靠所设。\
                 承了所设的词，请写「(@ 词) 值 …」，或在外面写「改 {all} 为 〈逐个的值〉; …」"
            ));
        }
        let ty = self.carry.stated.iter().rev().fold(says, |says, s| {
            if s.premise {
                return GenTerm::App {
                    head: Box::new(GenTerm::Word(String::from("合"))),
                    args: vec![s.ty.clone(), says],
                };
            }
            let binder = GenBinder::plain(s.name.clone(), s.ty.clone(), false);
            GenTerm::App {
                head: Box::new(GenTerm::Inst {
                    name: String::from("有"),
                    levels: vec![GenLevel::InferSortOf(Box::new(s.ty.clone()))],
                }),
                args: vec![s.ty.clone(), GenTerm::Fun { binders: vec![binder], body: Box::new(says) }],
            }
        });
        Ok(Written {
            own: own.len(),
            parts: Parts { params: own, ty, value: proof },
            takes: all,
            doubts: self.doubts,
            put_in: true,
            remarks: self.remarks,
            holds: Vec::new(),
            turns: Names::new(),
        })
    }
}
