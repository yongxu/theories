//! [`GeneralSession`] lifecycle, compilation driver, chapter imports,
//! statement dispatch, declaration lowering entry points, chapter sealing,
//! and dual-edition (`Skin::Zh` / `Skin::En`) bit-identity verification.

use super::*;

impl GeneralSession {
    /// Start a new session preloaded with the standard Wen C0 bootstrap (`00_c0_bootstrap.wenz`).
    pub fn with_bootstrap() -> R<Self> {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        admit_source(&mut store, &mut table, BOOTSTRAP_WENZ, Skin::Zh, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-BOOTSTRAP", 0, format!("基础库载入失败: {e}")))?;
        let known_words: BTreeSet<String> = table.all_names().map(String::from).collect();
        Ok(Self {
            with_bootstrap: true,
            store,
            table,
            notations: NotationTable::new(),
            prec: PrecTable::new(),
            derived_rules: BTreeMap::new(),
            implicits: BTreeMap::new(),
            instance_masks: BTreeMap::new(),
            instances: InstanceTable::new(),
            imported_chapters: Vec::new(),
            known_words,
            chapters: Vec::new(),
            verbatim_sources: Vec::new(),
            fillback_counter: 0,
            carry: carry::Carry::default(),
            chapter_carries: BTreeMap::new(),
            last_chapter_id: None,
            undecided: RefCell::default(),
            library: None,
            library_units: Vec::new(),
            public_limit: PUBLIC_CHAPTERS.len(),
        })
    }

    /// Start a new session preloaded with `00_c0_bootstrap.wenz` AND its
    /// inferred implicit type-parameter masks (used by the S-expr operator layer
    /// so `空消`, `同`, `积`, `有`, `依积`, `分` work without raw `(@ ...)`).
    /// Leaves [`Self::with_bootstrap`] unchanged for legacy `.gwen` bit-identity.
    pub fn with_bootstrap_implicits() -> R<Self> {
        let mut s = Self::with_bootstrap()?;
        let units = parse_wenz(BOOTSTRAP_WENZ, Skin::Zh)
            .map_err(|e| GeneralError::new("E-GEN-BOOTSTRAP", 0, format!("基础库解析失败: {e}")))?;
        for u in &units {
            let masks = super::super::library::unit_type_masks(u);
            s.implicits.extend(masks);
        }
        Ok(s)
    }

    /// Compile a pre-parsed stream of `(offset, source_slice, Stmt)` entries
    /// transactionally through the exact same `GeneralSession` pipeline as
    /// [`Self::compile`].
    pub fn compile_statements(
        &mut self,
        stmts: Vec<(usize, String, Stmt)>,
        verbatim_src: &str,
    ) -> R<GeneralBundle> {
        let saved_notations = self.notations.clone();
        let saved_prec = self.prec.clone();
        let saved_rules = self.derived_rules.clone();
        let saved_implicits = self.implicits.clone();
        let saved_instance_masks = self.instance_masks.clone();
        let saved_instances = self.instances.clone();
        let saved_imports = self.imported_chapters.clone();
        let saved_words = self.known_words.clone();
        let saved_chapters_len = self.chapters.len();
        let saved_verbatim_len = self.verbatim_sources.len();
        let saved_fb = self.fillback_counter;
        let saved_carry = self.carry.clone();
        let saved_chapter_carries = self.chapter_carries.clone();
        let saved_last_chapter_id = self.last_chapter_id.clone();
        let saved_library_len = self.library_units.len();
        let mut store_touched = false;

        let res = (|| -> R<GeneralBundle> {
            self.verbatim_sources.push(String::from(verbatim_src));
            let mut draft: Option<ChapterDraft> = None;
            for (offset, slice, stmt) in stmts {
                match stmt {
                    Stmt::Chapter { id, zh_label, en_label, stratum, is_continuation, carry_over } => {
                        if let Some(prev) = draft.take() {
                            store_touched = true;
                            self.seal_chapter(prev)?;
                        }
                        if is_continuation && self.chapters.is_empty() {
                            return Err(GeneralError::new(
                                "E-GEN-CONTINUATION",
                                offset,
                                "「续篇」之前尚无已封存的前篇",
                            ));
                        }
                        if let Some(target) = carry_over {
                            self.restore_carry(target.as_deref(), offset)?;
                        }
                        draft = Some(ChapterDraft {
                            id,
                            zh_label,
                            en_label,
                            stratum,
                            decls: Vec::new(),
                            readings: Vec::new(),
                            fill_backs: Vec::new(),
                            source_chunks: vec![slice],
                            carried: Vec::new(),
                        });
                    }
                    other => {
                        if draft.is_none() {
                            let idx = self.chapters.len() + 1;
                            draft = Some(ChapterDraft {
                                id: format!("GEN-CH{idx}"),
                                zh_label: format!("第{idx}篇"),
                                en_label: format!("Chapter{idx}"),
                                stratum: None,
                                decls: Vec::new(),
                                readings: Vec::new(),
                                fill_backs: Vec::new(),
                                source_chunks: Vec::new(),
                                carried: Vec::new(),
                            });
                        }
                        let d = draft.as_mut().unwrap();
                        d.source_chunks.push(slice);
                        self.process_statement(d, other, offset)?;
                    }
                }
            }
            if let Some(last) = draft.take() {
                store_touched = true;
                self.seal_chapter(last)?;
            }
            Ok(self.snapshot_bundle())
        })();

        if let Err(e) = res {
            self.notations = saved_notations;
            self.prec = saved_prec;
            self.derived_rules = saved_rules;
            self.implicits = saved_implicits;
            self.instance_masks = saved_instance_masks;
            self.instances = saved_instances;
            self.imported_chapters = saved_imports;
            self.known_words = saved_words;
            self.fillback_counter = saved_fb;
            self.carry = saved_carry;
            self.chapter_carries = saved_chapter_carries;
            self.last_chapter_id = saved_last_chapter_id;
            self.verbatim_sources.truncate(saved_verbatim_len);
            if store_touched
                || self.chapters.len() > saved_chapters_len
                || self.library_units.len() > saved_library_len
            {
                self.library_units.truncate(saved_library_len);
                self.chapters.truncate(saved_chapters_len);
                if let Err(rb_err) = self.rebuild_store_from_chapters() {
                    return Err(GeneralError::new(
                        "E-GEN-ROLLBACK",
                        e.pos,
                        format!("编译失败 ({})，且回滚核库失败 ({})", e.msg, rb_err.msg),
                    ));
                }
            }
            return Err(e);
        }
        res
    }

    /// A session in which a public chapter is compiled: it reaches `library` as it
    /// stands and no chapter after it.
    pub(crate) fn over_library(library: Rc<Library>) -> R<Self> {
        let mut s = Self::with_bootstrap()?;
        s.public_limit = library.public_loaded();
        s.library = Some(library);
        Ok(s)
    }

    /// Start a completely empty session (no bootstrap preloaded).
    pub fn empty() -> Self {
        Self {
            with_bootstrap: false,
            store: Store::new(WenLiLaw),
            table: SkinSideTable::new(),
            notations: NotationTable::new(),
            prec: PrecTable::new(),
            derived_rules: BTreeMap::new(),
            implicits: BTreeMap::new(),
            instance_masks: BTreeMap::new(),
            instances: InstanceTable::new(),
            imported_chapters: Vec::new(),
            known_words: BTreeSet::new(),
            chapters: Vec::new(),
            verbatim_sources: Vec::new(),
            fillback_counter: 0,
            carry: carry::Carry::default(),
            chapter_carries: BTreeMap::new(),
            last_chapter_id: None,
            undecided: RefCell::default(),
            library: None,
            library_units: Vec::new(),
            public_limit: PUBLIC_CHAPTERS.len(),
        }
    }

    pub fn store(&self) -> &Store<Xing, WenLiLaw> {
        &self.store
    }

    /// Expose `&mut Store<Xing, WenLiLaw>` solely for `Store::lin` scoped
    /// rehearsal (such as `daoli-wen-dong` analyses that rehearse candidate
    /// witnesses without committing).
    ///
    /// Asserts on normal return that both the committed log length and the
    /// store chain hash are unchanged. Panic safety is not enforced in
    /// `#![no_std]`.
    pub fn with_rehearsal_store<T>(&mut self, f: impl FnOnce(&mut Store<Xing, WenLiLaw>) -> T) -> T {
        let log_len = self.store.log().len();
        let chain = self.store.chain();
        let out = f(&mut self.store);
        assert_eq!(
            self.store.log().len(),
            log_len,
            "rehearsal mutated committed store log length"
        );
        assert_eq!(
            self.store.chain(),
            chain,
            "rehearsal mutated committed store chain hash"
        );
        out
    }

    pub fn table(&self) -> &SkinSideTable {
        &self.table
    }

    pub fn notations(&self) -> &NotationTable {
        &self.notations
    }

    pub fn prec(&self) -> &PrecTable {
        &self.prec
    }

    pub fn derived_rules(&self) -> &BTreeMap<String, DerivedRule> {
        &self.derived_rules
    }

    pub fn implicits(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.implicits
    }

    pub fn instance_masks(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.instance_masks
    }

    pub fn instances(&self) -> &InstanceTable {
        &self.instances
    }

    pub fn imported_chapters(&self) -> &[String] {
        &self.imported_chapters
    }

    pub fn chapters(&self) -> &[VerifiedChapter] {
        &self.chapters
    }

    /// Library units admitted through `引`.
    pub fn library_units(&self) -> &[LibraryUnit] {
        &self.library_units
    }

    /// Compile and admit one or more chapters in `src`, persisting all
    /// definitions, notations, precedence rules, and derived rules into `self`.
    /// Fully transactional: if any statement or seal fails, `self` is rolled
    /// back cleanly so failed drafts can never pollute subsequent compiles.
    pub fn compile(&mut self, src: &str) -> R<GeneralBundle> {
        let saved_notations = self.notations.clone();
        let saved_prec = self.prec.clone();
        let saved_rules = self.derived_rules.clone();
        let saved_implicits = self.implicits.clone();
        let saved_instance_masks = self.instance_masks.clone();
        let saved_instances = self.instances.clone();
        let saved_imports = self.imported_chapters.clone();
        let saved_words = self.known_words.clone();
        let saved_chapters_len = self.chapters.len();
        let saved_verbatim_len = self.verbatim_sources.len();
        let saved_fb = self.fillback_counter;
        let saved_carry = self.carry.clone();
        let saved_chapter_carries = self.chapter_carries.clone();
        let saved_last_chapter_id = self.last_chapter_id.clone();
        let saved_library_len = self.library_units.len();
        let mut store_touched = false;

        let res = self.compile_inner(src, &mut store_touched);
        if let Err(e) = res {
            self.notations = saved_notations;
            self.prec = saved_prec;
            self.derived_rules = saved_rules;
            self.implicits = saved_implicits;
            self.instance_masks = saved_instance_masks;
            self.instances = saved_instances;
            self.imported_chapters = saved_imports;
            self.known_words = saved_words;
            self.fillback_counter = saved_fb;
            self.carry = saved_carry;
            self.chapter_carries = saved_chapter_carries;
            self.last_chapter_id = saved_last_chapter_id;
            self.verbatim_sources.truncate(saved_verbatim_len);
            if store_touched
                || self.chapters.len() > saved_chapters_len
                || self.library_units.len() > saved_library_len
            {
                self.library_units.truncate(saved_library_len);
                self.chapters.truncate(saved_chapters_len);
                if let Err(rb_err) = self.rebuild_store_from_chapters() {
                    return Err(GeneralError::new(
                        "E-GEN-ROLLBACK",
                        e.pos,
                        format!("编译失败 ({})，且回滚核库失败 ({})", e.msg, rb_err.msg),
                    ));
                }
            }
            return Err(e);
        }
        res
    }

    fn rebuild_store_from_chapters(&mut self) -> R<()> {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        if self.with_bootstrap {
            admit_source(&mut store, &mut table, BOOTSTRAP_WENZ, Skin::Zh, &mut fuel)
                .map_err(|e| GeneralError::new("E-GEN-ROLLBACK", 0, format!("回滚基础库失败: {e}")))?;
        }
        if let Some(lib) = &self.library {
            lib.replay(&self.library_units, &mut store, &mut table, &mut library_fuel())?;
        }
        for ch in &self.chapters {
            let units = parse_wenz(&ch.canonical_zh_wenz, Skin::Zh)
                .map_err(|e| GeneralError::new("E-GEN-ROLLBACK", 0, format!("回滚解析失败: {e}")))?;
            for u in units {
                admit_unit(&mut store, &mut table, &u, &mut fuel)
                    .map_err(|e| GeneralError::new("E-GEN-ROLLBACK", 0, format!("回滚入库失败: {e}")))?;
            }
        }
        self.store = store;
        self.table = table;
        Ok(())
    }

    fn compile_inner(&mut self, src: &str, store_touched: &mut bool) -> R<GeneralBundle> {
        let stmts_raw = split_statements(src)?;
        self.verbatim_sources.push(String::from(src));

        let mut draft: Option<ChapterDraft> = None;

        for (offset, slice) in stmts_raw {
            let stmt = parse_statement(slice, offset, &self.notations, &self.prec, &self.known_words)?;
            match stmt {
                Stmt::Chapter { id, zh_label, en_label, stratum, is_continuation, carry_over } => {
                    if let Some(prev) = draft.take() {
                        *store_touched = true;
                        self.seal_chapter(prev)?;
                    }
                    if is_continuation && self.chapters.is_empty() {
                        return Err(GeneralError::new(
                            "E-GEN-CONTINUATION",
                            offset,
                            "「续篇」之前尚无已封存的前篇",
                        ));
                    }
                    if let Some(target) = carry_over {
                        self.restore_carry(target.as_deref(), offset)?;
                    }
                    draft = Some(ChapterDraft {
                        id,
                        zh_label,
                        en_label,
                        stratum,
                        decls: Vec::new(),
                        readings: Vec::new(),
                        fill_backs: Vec::new(),
                        source_chunks: vec![String::from(slice)],
                        carried: Vec::new(),
                    });
                }
                other => {
                    if draft.is_none() {
                        let idx = self.chapters.len() + 1;
                        draft = Some(ChapterDraft {
                            id: format!("GEN-CH{idx}"),
                            zh_label: format!("第{idx}篇"),
                            en_label: format!("Chapter{idx}"),
                            stratum: None,
                            decls: Vec::new(),
                            readings: Vec::new(),
                            fill_backs: Vec::new(),
                            source_chunks: Vec::new(),
                            carried: Vec::new(),
                        });
                    }
                    let d = draft.as_mut().unwrap();
                    d.source_chunks.push(String::from(slice));
                    self.process_statement(d, other, offset)?;
                }
            }
        }

        if let Some(last) = draft.take() {
            *store_touched = true;
            self.seal_chapter(last)?;
        }

        Ok(self.snapshot_bundle())
    }

    /// Produce the current verified [`GeneralBundle`] snapshot of this session.
    pub fn snapshot_bundle(&self) -> GeneralBundle {
        let active_derived_rules: Vec<DerivedRuleSnapshot> = self
            .derived_rules
            .values()
            .map(|r| DerivedRuleSnapshot {
                name: r.name.clone(),
                theorem: r.theorem.clone(),
                params: r.params.clone(),
                expansion: r.body.as_ref().map(fmt_gen_term),
            })
            .collect();

        GeneralBundle {
            verbatim_source: self.verbatim_sources.join("\n\n"),
            chapters: self.chapters.clone(),
            active_notations: self.notations.snapshot(),
            active_precedence: self.prec.snapshot(),
            active_derived_rules,
            active_implicits: self.implicits.clone(),
            active_instances: self.instances.snapshot(),
            imported_chapters: self.imported_chapters.clone(),
            library_units: self.library_units.clone(),
        }
    }

    fn process_import(&mut self, draft: &mut ChapterDraft, name: &str, pos: usize) -> R<()> {
        if name == "通用记法" {
            if !self.imported_chapters.iter().any(|s| s == name) {
                let stmts = split_statements(STD_NOTATION_PRELUDE)?;
                for (off, slice) in stmts {
                    let st = parse_statement(slice, off, &self.notations, &self.prec, &self.known_words)?;
                    self.process_statement(draft, st, pos)?;
                }
                self.imported_chapters.push(String::from(name));
            }
            return Ok(());
        }
        if let Some(ch) = self
            .chapters
            .iter()
            .find(|c| c.id == name || c.zh_label == name || c.en_label == name)
            .cloned()
        {
            for (k, v) in ch.implicits_after {
                self.implicits.entry(k).or_insert(v);
            }
            if !self.imported_chapters.iter().any(|s| s == name) {
                self.imported_chapters.push(String::from(name));
            }
            return Ok(());
        }
        self.import_from_library(draft, name, pos)
    }

    /// `引 裂蕴。`: admit the library unit that declares the word (or has that id or
    /// label) together with the units it rests on.
    fn import_from_library(&mut self, draft: &ChapterDraft, name: &str, pos: usize) -> R<()> {
        let at = |e: GeneralError| GeneralError { pos, ..e };
        let mut lib = match &self.library {
            Some(l) => l.clone(),
            None => Rc::new(Library::native().map_err(at)?),
        };
        let mut found = lib.find(name);
        while found.is_none() && lib.public_loaded() < self.public_limit {
            lib = Rc::new(lib.with_next_public().map_err(at)?);
            found = lib.find(name);
        }
        self.library = Some(lib.clone());
        let Some(idx) = found else {
            return Err(GeneralError::new(
                "E-GEN-IMPORT",
                pos,
                format!("未知引入「{name}」（可引入「通用记法」、本会话已封存的篇名，或公共库中的字与单元名）"),
            ));
        };
        if !self.with_bootstrap {
            return Err(GeneralError::new("E-GEN-IMPORT", pos, "空会话未载入基础库，不能引公共库"));
        }
        if lib.unit(idx).preloaded {
            return Ok(());
        }
        if self.library_units.is_empty() {
            let late = if draft.decls.iter().any(|d| d.rec_name.is_some()) {
                "要写在本篇第一个「立型」之前"
            } else if self.table.inductive_count() != lib.preloaded_inductives() {
                "来得太晚：同一会话里，前面的篇已经「立型」而没有引过公共库。把引库的篇放到最前面，或另开会话"
            } else {
                ""
            };
            if !late.is_empty() {
                return Err(GeneralError::new("E-GEN-IMPORT-LATE", pos, format!("「引 {name}」{late}")));
            }
        }
        let closure = lib.closure(idx);
        let need: Vec<usize> = closure
            .iter()
            .copied()
            .filter(|&i| !self.library_units.iter().any(|u| u.id == lib.unit(i).ast.id))
            .collect();
        for &i in &need {
            let unit = &lib.unit(i).ast;
            let taken = |w: &&str| {
                self.table.lookup(w).is_some()
                    || find_prior_decl_idx(&draft.decls, w).is_some()
                    || self.carry.states(w)
                    || self.notations.is_operator(w)
            };
            if let Some(w) = unit_words(unit).find(taken) {
                return Err(GeneralError::new(
                    "E-GEN-IMPORT-NAME",
                    pos,
                    format!("「引 {name}」要带入单元「{}」，其中的「{w}」本文已另有所指", unit.zh_label),
                ));
            }
            // Whoever writes 「引 倍」 knows that 倍 is now the library's.
            if let Some(w) = unit_words(unit).find(|w| *w != name && self.carry.ended(w)) {
                return Err(GeneralError::new(
                    "E-GEN-IMPORT-NAME",
                    pos,
                    format!("「引 {name}」要带入单元「{}」，其中也有「{w}」，与前面一篇所说的「{w}」不是一回事；请给前面的换个名字，或直接写「引 {w}」", unit.zh_label),
                ));
            }
        }
        let mut fuel = library_fuel();
        for &i in &need {
            let admitted = lib.admit(i, &mut self.store, &mut self.table, &mut fuel).map_err(at)?;
            self.library_units.push(admitted);
            self.known_words.extend(unit_words(&lib.unit(i).ast).map(String::from));
        }
        // Also for units that were here before this text asked for them.
        for &i in &closure {
            for (k, v) in &lib.unit(i).implicits {
                self.implicits.entry(k.clone()).or_insert_with(|| v.clone());
            }
            for (k, v) in &lib.unit(i).instance_masks {
                self.instance_masks.entry(k.clone()).or_insert_with(|| v.clone());
            }
            self.instances.extend_exported(&lib.unit(i).instances);
        }
        let label = &lib.unit(idx).ast.zh_label;
        if !self.imported_chapters.iter().any(|s| s == label) {
            self.imported_chapters.push(label.clone());
        }
        Ok(())
    }

    /// Admit the library units a finished bundle rests on, and return every name that
    /// bundle could use without declaring it: `bootstrap_names` and the units' words.
    pub(super) fn admit_recorded_library(
        &mut self,
        recorded: &[LibraryUnit],
        bootstrap_names: &BTreeSet<String>,
    ) -> R<BTreeSet<String>> {
        let mut given = bootstrap_names.clone();
        if recorded.is_empty() {
            return Ok(given);
        }
        let mut lib = match &self.library {
            Some(l) => l.clone(),
            None => Rc::new(Library::native()?),
        };
        while lib.public_loaded() < self.public_limit && recorded.iter().any(|u| lib.find(&u.id).is_none()) {
            lib = Rc::new(lib.with_next_public()?);
        }
        lib.replay(recorded, &mut self.store, &mut self.table, &mut library_fuel())?;
        for u in recorded {
            if let Some(i) = lib.find(&u.id) {
                given.extend(unit_words(&lib.unit(i).ast).map(String::from));
            }
            if !self.library_units.contains(u) {
                self.library_units.push(u.clone());
            }
        }
        self.known_words.extend(given.iter().cloned());
        self.library = Some(lib);
        Ok(given)
    }

    /// A question to the kernel that a limit stopped has no answer. What was read on the
    /// strength of one may be wrong, so the statement is refused.
    pub(super) fn process_statement(&mut self, draft: &mut ChapterDraft, stmt: Stmt, pos: usize) -> R<()> {
        self.undecided.take();
        let done = self.process_hinted(draft, stmt, pos);
        match self.undecided.take() {
            Some(why) => Err(GeneralError::new("E-GEN-KERNEL", pos, why)),
            None => done,
        }
    }

    fn process_hinted(&mut self, draft: &mut ChapterDraft, stmt: Stmt, pos: usize) -> R<()> {
        let left_behind = self.carry.left_behind(&stmt);
        let (Some(hint), before) = (left_behind, draft.decls.len()) else {
            return self.process_written(draft, stmt, pos);
        };
        // Ask the kernel right away, so that its refusal comes with the hint.
        let done = self.process_written(draft, stmt, pos).and_then(|()| match &draft.decls[before..] {
            [decl] => self.kernel_admits(&draft.decls[..before], decl.clone()).map_err(|e| GeneralError::new("E-GEN-KERNEL", pos, e)),
            _ => Ok(()),
        });
        done.map_err(|e| GeneralError { msg: format!("{}。{hint}", e.msg), ..e })
    }

    fn process_written(&mut self, draft: &mut ChapterDraft, stmt: Stmt, pos: usize) -> R<()> {
        let Some((stmt, after)) = self.write_out(&draft.decls, stmt, pos)? else { return Ok(()) };
        let hint = after.as_ref().and_then(|a| a.to_bring(self));
        let untyped = after.as_ref().and_then(|a| a.untyped(pos));
        self.process_plain(draft, stmt, after, pos).map_err(|e| match (untyped, hint) {
            (Some(untyped), _) if e.code == "E-GEN-UNSOLVED-META" => untyped,
            (_, Some(hint)) => GeneralError { msg: format!("{}。{hint}", e.msg), ..e },
            _ => e,
        })
    }

    fn process_plain(&mut self, draft: &mut ChapterDraft, stmt: Stmt, after: Option<carry::After>, pos: usize) -> R<()> {
        match stmt {
            Stmt::Chapter { .. } | Stmt::State { .. } | Stmt::Example { .. } => unreachable!(),
            Stmt::Import(name) => self.process_import(draft, &name, pos),
            Stmt::Notation(note) => {
                self.notations
                    .add_op(note)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::Mixfix(tmpl) => {
                self.notations
                    .add_mixfix(tmpl)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::PrecOrder { tighter, looser } => {
                if !self.notations.has_infix(&tighter) {
                    return Err(GeneralError::new(
                        "E-GEN-PREC",
                        pos,
                        format!("定读所指算符「{}」尚未以中缀记法定义", tighter),
                    ));
                }
                if !self.notations.has_infix(&looser) {
                    return Err(GeneralError::new(
                        "E-GEN-PREC",
                        pos,
                        format!("定读所指算符「{}」尚未以中缀记法定义", looser),
                    ));
                }
                self.prec
                    .declare_tighter(&tighter, &looser)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::PrecAssoc { op, assoc } => {
                if !self.notations.has_infix(&op) {
                    return Err(GeneralError::new(
                        "E-GEN-PREC",
                        pos,
                        format!("定读所指算符「{}」尚未以中缀记法定义", op),
                    ));
                }
                self.prec
                    .declare_assoc(&op, assoc)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors } => {
                let imp_mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
                let inst_mask: Vec<bool> = params.iter().map(|b| b.instance).collect();
                let ctor_masks: Vec<(DualName, Vec<bool>, Vec<bool>)> = ctors
                    .iter()
                    .map(|c| {
                        let mut m = imp_mask.clone();
                        m.extend(c.fields.iter().map(|f| f.implicit));
                        let mut im = inst_mask.clone();
                        im.extend(c.fields.iter().map(|f| f.instance));
                        (c.name.clone(), m, im)
                    })
                    .collect();
                let decl = self.lower_ind(
                    &draft.decls,
                    reach,
                    body_kind,
                    name,
                    rec_name,
                    univs,
                    walls,
                    params,
                    arity,
                    ctors,
                    pos,
                )?;
                self.record_decl_words(&decl);
                self.record_implicits(&decl.name, &imp_mask);
                self.record_instance_masks(&decl.name, &inst_mask);
                for (cname, cmask, cimask) in &ctor_masks {
                    self.record_implicits(cname, cmask);
                    self.record_instance_masks(cname, cimask);
                }
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value } => {
                let imp_mask = Self::decl_implicit_mask(&params, &ty);
                let inst_mask = Self::decl_instance_mask(&params, &ty);
                let decl = self.lower_def(
                    &draft.decls,
                    reach,
                    body_kind,
                    Role::Yong,
                    name,
                    univs,
                    walls,
                    params,
                    ty,
                    value,
                    pos,
                )?;
                self.record_decl_words(&decl);
                self.record_implicits(&decl.name, &imp_mask);
                self.record_instance_masks(&decl.name, &inst_mask);
                if let Some(after) = after {
                    self.carried(draft, after, &decl, pos)?;
                }
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::CanonInst { reach, body_kind, name, univs, walls, params, ty, value } => {
                if params.iter().any(|b| !b.implicit) {
                    return Err(GeneralError::new(
                        "E-GEN-INST-LIMIT",
                        pos,
                        "Tier B2 典例仅支持无显式参数（可带 `{...}` 隐式参数与 `{{...}}` 实例前提参数，由目标类类型统一求解与有界无环链式合成）",
                    ));
                }
                let imp_mask = Self::decl_implicit_mask(&params, &ty);
                let inst_mask = Self::decl_instance_mask(&params, &ty);
                let sig_str = if params.is_empty() {
                    fmt_gen_term(&ty)
                } else {
                    let ps: Vec<String> = params
                        .iter()
                        .map(|b| {
                            if b.instance {
                                format!("{{{{{} : {}}}}}", b.name, fmt_gen_term(&b.ty))
                            } else {
                                format!("{{{} : {}}}", b.name, fmt_gen_term(&b.ty))
                            }
                        })
                        .collect();
                    format!("{} : {}", ps.join(" "), fmt_gen_term(&ty))
                };
                let decl = self.lower_def(
                    &draft.decls,
                    reach,
                    body_kind,
                    Role::Yong,
                    name,
                    univs,
                    walls,
                    params,
                    ty,
                    Some(value),
                    pos,
                )?;
                let class_head = self.rigid_head_of_decl_ty(&draft.decls, &decl);
                self.record_decl_words(&decl);
                self.record_implicits(&decl.name, &imp_mask);
                self.record_instance_masks(&decl.name, &inst_mask);
                let has_instance_params = inst_mask.iter().any(|&b| b);
                self.instances.register(InstanceEntry {
                    name: decl.name.zh.clone(),
                    en_name: decl.name.en.clone(),
                    class_head,
                    reach,
                    has_instance_params,
                    implicit_mask: imp_mask,
                    instance_mask: inst_mask,
                    signature: sig_str,
                });
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof } => {
                let imp_mask = Self::decl_implicit_mask(&params, &ty);
                let inst_mask = Self::decl_instance_mask(&params, &ty);
                let decl = self.lower_def(
                    &draft.decls,
                    reach,
                    body_kind,
                    Role::Lv,
                    name,
                    univs,
                    walls,
                    params,
                    ty,
                    Some(proof),
                    pos,
                )?;
                self.record_decl_words(&decl);
                self.record_implicits(&decl.name, &imp_mask);
                self.record_instance_masks(&decl.name, &inst_mask);
                if let Some(after) = after {
                    self.carried(draft, after, &decl, pos)?;
                }
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::DerivedRule { name, theorem, params, body } => {
                self.register_derived_rule(&draft.decls, name, theorem, params, body, pos)
            }
            Stmt::AskReadings { univs, params, operand_labels, groupings, .. } => {
                let report = self.evaluate_ask_readings(
                    &draft.decls,
                    &univs,
                    &params,
                    &operand_labels,
                    &groupings,
                    pos,
                )?;
                draft.readings.push(report);
                Ok(())
            }
            Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label } => {
                let (decl, report) = self.build_fill_back(
                    &draft.decls,
                    orig_name,
                    gen_name,
                    concrete_args,
                    extra_params,
                    proof,
                    label,
                    pos,
                )?;
                self.record_decl_words(&decl);
                draft.decls.push(decl);
                draft.fill_backs.push(report);
                Ok(())
            }
        }
    }

    pub(super) fn record_decl_words(&mut self, decl: &DeclAst) {
        self.known_words.insert(decl.name.zh.clone());
        self.known_words.insert(decl.name.en.clone());
        if let Some(r) = &decl.rec_name {
            self.known_words.insert(r.zh.clone());
            self.known_words.insert(r.en.clone());
        }
        for c in &decl.ctors {
            self.known_words.insert(c.name.zh.clone());
            self.known_words.insert(c.name.en.clone());
        }
    }

    pub(super) fn decl_implicit_mask(params: &[GenBinder], ty: &GenTerm) -> Vec<bool> {
        let mut mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
        if let Some(ty_mask) = LowerScope::leading_implicit_mask(ty) {
            mask.extend(ty_mask);
        }
        mask
    }

    pub(super) fn decl_instance_mask(params: &[GenBinder], ty: &GenTerm) -> Vec<bool> {
        let mut mask: Vec<bool> = params.iter().map(|b| b.instance).collect();
        if let Some(ty_mask) = LowerScope::leading_instance_mask(ty) {
            mask.extend(ty_mask);
        }
        mask
    }

    pub(super) fn record_implicits(&mut self, name: &DualName, mask: &[bool]) {
        if mask.iter().any(|&b| b) {
            self.implicits.insert(name.zh.clone(), mask.to_vec());
            if name.en != name.zh {
                self.implicits.insert(name.en.clone(), mask.to_vec());
            }
        }
    }

    pub(super) fn record_instance_masks(&mut self, name: &DualName, mask: &[bool]) {
        if mask.iter().any(|&b| b) {
            self.instance_masks.insert(name.zh.clone(), mask.to_vec());
            if name.en != name.zh {
                self.instance_masks.insert(name.en.clone(), mask.to_vec());
            }
        }
    }

    fn rigid_head_of_decl_ty(&self, prior_decls: &[DeclAst], decl: &DeclAst) -> Option<String> {
        let mut l = self.build_lowerer(prior_decls).ok()?;
        let mut bound: BTreeSet<&str> = decl.params.iter().map(|p| p.name.as_str()).collect();
        let mut cur = &decl.ty;
        let head = loop {
            match cur {
                Term::Forall { binders, body } => {
                    for b in binders {
                        bound.insert(b.name.as_str());
                    }
                    cur = body;
                }
                Term::Arrow { cod, .. } => cur = cod,
                Term::App { head, .. } => cur = head,
                Term::Ident(name) => {
                    if bound.contains(name.as_str()) {
                        return None;
                    }
                    break name;
                }
                Term::Inst { name, .. } => break name,
                _ => return None,
            }
        };
        let tg = l.resolve(head)?;
        match tg {
            LocalTarget::Item(g) => {
                let item = l.sem.item(g).ok()?;
                if matches!(item.body, SemBody::Def(_)) {
                    None
                } else {
                    match g {
                        GRef::Local(i) => l.local_items.get(i as usize).map(|n| n.name.zh.clone()),
                        GRef::Ext(f, i) => l.table.item_names(f, ItemIdx(i)).map(|n| n.name.zh.clone()),
                    }
                }
            }
            LocalTarget::Ctor(..) | LocalTarget::Rec(_) => None,
        }
    }

    // ------------------------------------------------------------ lowering with Sem

    pub(super) fn build_lowerer<'a>(&'a self, prior_decls: &[DeclAst]) -> R<Lowerer<'a>> {
        let mut l = Lowerer::with_instances(
            self.store.view(),
            &self.table,
            &self.derived_rules,
            &self.implicits,
            &self.instance_masks,
            &self.instances,
        );
        for d in prior_decls {
            l.load_local_decl(d)?;
        }
        Ok(l)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_ind(
        &self,
        prior_decls: &[DeclAst],
        reach: Reach,
        body_kind: BodyKind,
        name: DualName,
        rec_name: DualName,
        mut univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        arity: GenTerm,
        ctors: Vec<GenCtorDecl>,
        pos: usize,
    ) -> R<DeclAst> {
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let use_bidir = params.iter().any(|b| {
            b.implicit || b.ty.is_omitted() || LowerScope::has_implicit_binder(&b.ty) || l.term_uses_bidir(&sc, &b.ty)
        }) || LowerScope::has_implicit_binder(&arity)
            || l.term_uses_bidir(&sc, &arity)
            || ctors.iter().any(|c| {
                c.fields.iter().any(|f| f.implicit || f.ty.is_omitted() || l.term_uses_bidir(&sc, &f.ty))
                    || l.term_uses_bidir(&sc, &c.ret)
            });

        if use_bidir {
            let mut mctx = MetaCtx::new();
            let mut param_us = Vec::with_capacity(params.len());
            for b in &params {
                let ty_u = if b.ty.is_omitted() {
                    let u = mctx.fresh_level_meta();
                    let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                    UTm::Meta(m, vec![])
                } else {
                    l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &b.ty, None, pos)?
                };
                sc.push_u_with_masks(
                    &b.name,
                    ty_u.clone(),
                    LowerScope::leading_implicit_mask(&b.ty),
                    LowerScope::leading_instance_mask(&b.ty),
                    b.instance,
                );
                param_us.push(ty_u);
            }
            let body_ctx_len = sc.ctx.len();
            let arity_u = l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &arity, None, pos)?;
            l.propagate_meta_sorts(&mut mctx, &sc);
            let mut sig_roots: Vec<(&UTm, usize)> = param_us
                .iter()
                .enumerate()
                .map(|(i, u)| (u, i))
                .collect();
            sig_roots.push((&arity_u, body_ctx_len));
            mctx.generalize_level_metas(&sig_roots, &mut univs);

            let mut ast_params = Vec::with_capacity(param_us.len());
            let mut param_tms = Vec::with_capacity(param_us.len());
            for (idx, pu) in param_us.iter().enumerate() {
                let pt = mctx.zonk_tm_at(pu, idx).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let pa = l.tm_to_ast(&pt, &sc.names[..idx], &univs, pos)?;
                ast_params.push(Binder { name: sc.names[idx].clone(), ty: pa });
                param_tms.push(pt);
            }
            let arity_tm = mctx
                .zonk_tm_at(&arity_u, body_ctx_len)
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let arity_ast = l.tm_to_ast(&arity_tm, &sc.names, &univs, pos)?;
            let full_arity = wrap_pi(&param_tms, arity_tm);
            let imp_mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
            if imp_mask.iter().any(|&b| b) {
                l.implicits.insert(name.zh.clone(), imp_mask.clone());
                if name.en != name.zh {
                    l.implicits.insert(name.en.clone(), imp_mask);
                }
            }
            l.sem.locals.push(Rc::new(ItemSem {
                univ: univs.len(),
                sig: full_arity,
                body: SemBody::Opaque,
            }));
            let mut ast_ctors = Vec::with_capacity(ctors.len());
            for c in &ctors {
                let mut sc2 = sc.clone();
                let mut f_us = Vec::with_capacity(c.fields.len());
                for f in &c.fields {
                    let fu = l.lower_term_bidir(&mut mctx, &univs, Some(&name), &mut sc2, &f.ty, None, pos)?;
                    sc2.push_u_with_masks(
                        &f.name,
                        fu.clone(),
                        LowerScope::leading_implicit_mask(&f.ty),
                        LowerScope::leading_instance_mask(&f.ty),
                        f.instance,
                    );
                    f_us.push(fu);
                }
                let ret_u = l.lower_term_bidir(&mut mctx, &univs, Some(&name), &mut sc2, &c.ret, None, pos)?;
                l.propagate_meta_sorts(&mut mctx, &sc2);
                let mut fields = Vec::with_capacity(f_us.len());
                for (fi, fu) in f_us.iter().enumerate() {
                    let depth = body_ctx_len + fi;
                    let ft = mctx.zonk_tm_at(fu, depth).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    let fa = l.tm_to_ast_with_self(&ft, &sc2.names[..depth], &univs, Some(&name.zh), pos)?;
                    fields.push(Binder { name: sc2.names[depth].clone(), ty: fa });
                }
                let ret_tm = mctx.zonk_tm_at(&ret_u, sc2.ctx.len()).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let ret_ast = l.tm_to_ast_with_self(&ret_tm, &sc2.names, &univs, Some(&name.zh), pos)?;
                ast_ctors.push(CtorAst { name: c.name.clone(), fields, ret: ret_ast });
            }
            l.finished(pos)?;
            return Ok(DeclAst {
                reach,
                role: Role::Ti,
                body: body_kind,
                name,
                rec_name: Some(rec_name),
                univs,
                walls,
                params: ast_params,
                ty: arity_ast,
                ctors: ast_ctors,
                value: None,
            });
        }

        let mut ast_params = Vec::with_capacity(params.len());
        let mut param_tms = Vec::with_capacity(params.len());
        for b in &params {
            let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
            let name = sc.push(&b.name, ty_tm.clone());
            ast_params.push(Binder { name, ty: ty_ast });
            param_tms.push(ty_tm);
        }
        let (arity_ast, arity_rest_tm) = l.lower_term(&univs, None, &mut sc, &arity, pos)?;
        let full_arity = wrap_pi(&param_tms, arity_rest_tm);
        let imp_mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
        if imp_mask.iter().any(|&b| b) {
            l.implicits.insert(name.zh.clone(), imp_mask.clone());
            if name.en != name.zh {
                l.implicits.insert(name.en.clone(), imp_mask);
            }
        }
        l.sem.locals.push(Rc::new(ItemSem {
            univ: univs.len(),
            sig: full_arity,
            body: SemBody::Opaque,
        }));
        let mut ast_ctors = Vec::with_capacity(ctors.len());
        for c in &ctors {
            let mut sc2 = sc.clone();
            let mut fields = Vec::with_capacity(c.fields.len());
            for f in &c.fields {
                let (fty_ast, fty_tm) = l.lower_term(&univs, Some(&name), &mut sc2, &f.ty, pos)?;
                let name = sc2.push(&f.name, fty_tm);
                fields.push(Binder { name, ty: fty_ast });
            }
            let (ret_ast, _) = l.lower_term(&univs, Some(&name), &mut sc2, &c.ret, pos)?;
            ast_ctors.push(CtorAst { name: c.name.clone(), fields, ret: ret_ast });
        }
        l.finished(pos)?;
        Ok(DeclAst {
            reach,
            role: Role::Ti,
            body: body_kind,
            name,
            rec_name: Some(rec_name),
            univs,
            walls,
            params: ast_params,
            ty: arity_ast,
            ctors: ast_ctors,
            value: None,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_def(
        &self,
        prior_decls: &[DeclAst],
        reach: Reach,
        body_kind: BodyKind,
        role: Role,
        name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        ty: GenTerm,
        value: Option<GenTerm>,
        pos: usize,
    ) -> R<DeclAst> {
        self.lower_def_asking(prior_decls, reach, body_kind, role, name, univs, walls, params, ty, value, pos, None)
    }

    /// The same, and answer every question that `carry.rs` left in the text.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_def_asking(
        &self,
        prior_decls: &[DeclAst],
        reach: Reach,
        body_kind: BodyKind,
        role: Role,
        name: DualName,
        mut univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        ty: GenTerm,
        value: Option<GenTerm>,
        pos: usize,
        answers: Option<&mut Vec<Answer>>,
    ) -> R<DeclAst> {
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let use_bidir = answers.is_some()
            || params.iter().any(|b| {
                b.implicit || b.ty.is_omitted() || LowerScope::has_implicit_binder(&b.ty) || l.term_uses_bidir(&sc, &b.ty)
            })
            || LowerScope::has_implicit_binder(&ty)
            || l.term_uses_bidir(&sc, &ty)
            || value.as_ref().is_some_and(|v| l.term_uses_bidir(&sc, v));

        if !use_bidir {
            let mut ast_params = Vec::with_capacity(params.len());
            for b in &params {
                let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
                let name = sc.push(&b.name, ty_tm);
                ast_params.push(Binder { name, ty: ty_ast });
            }
            let (ty_ast, _) = l.lower_term(&univs, None, &mut sc, &ty, pos)?;
            let val_ast = match value {
                Some(v) => Some(l.lower_term(&univs, None, &mut sc, &v, pos)?.0),
                None => None,
            };
            l.finished(pos)?;
            return Ok(DeclAst {
                reach,
                role,
                body: body_kind,
                name,
                rec_name: None,
                univs,
                walls,
                params: ast_params,
                ty: ty_ast,
                ctors: Vec::new(),
                value: val_ast,
            });
        }

        // Bidirectional meta-assisted lowering (single-declaration `MetaCtx`).
        let mut mctx = MetaCtx::new();
        let mut param_us = Vec::with_capacity(params.len());
        for b in &params {
            let ty_u = if b.ty.is_omitted() {
                let u = mctx.fresh_level_meta();
                let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                mctx.set_term_meta_label(m, format!("参数「{}」的省略类型", b.name));
                UTm::Meta(m, vec![])
            } else {
                l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &b.ty, None, pos)?
            };
            sc.push_u_with_masks(
                &b.name,
                ty_u.clone(),
                LowerScope::leading_implicit_mask(&b.ty),
                LowerScope::leading_instance_mask(&b.ty),
                b.instance,
            );
            param_us.push(ty_u);
        }
        let body_ctx_len = sc.ctx.len();
        let ty_u = if ty.is_omitted() {
            let u = mctx.fresh_level_meta();
            let m = mctx.fresh_term_meta(body_ctx_len, UTm::Sort(ULevel::Meta(u)));
            UTm::Meta(m, vec![])
        } else {
            l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &ty, None, pos)?
        };
        // Generalize unsolved parameter `LevelMeta`s BEFORE lowering the body so
        // `zonked_ctx` inside `换` / `析` / `拆` sees concrete `Level::Param` types
        // instead of placeholder `Sort(0)`. Leave `ty_u`-only level metas flexible
        // until after body elaboration so `展` and proof unification can equate
        // them (and unsolved term metas still fail closed as `E-GEN-UNSOLVED-META`
        // at the declaration boundary).
        if !ty.is_omitted() {
            l.propagate_meta_sorts(&mut mctx, &sc);
            let param_roots: Vec<(&UTm, usize)> = param_us
                .iter()
                .enumerate()
                .filter(|(i, u)| {
                    let mut tmetas = BTreeSet::new();
                    let mut lmetas = BTreeSet::new();
                    if let Ok(z) = mctx.zonk_utm_at(u, *i) {
                        z.collect_metas(&mut tmetas, &mut lmetas);
                    } else {
                        u.collect_metas(&mut tmetas, &mut lmetas);
                    }
                    tmetas.is_empty()
                })
                .map(|(i, u)| (u, i))
                .collect();
            mctx.generalize_level_metas(&param_roots, &mut univs);
        }
        let val_u = match value {
            Some(v) => {
                let vu = l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &v, Some(&ty_u), pos)?;
                // Only unify inferred type against `ty_u` when either side still contains
                // an unsolved meta (the kernel `WenLiLaw` remains sole judge of well-typedness).
                if ty_u.has_any_meta() || vu.has_any_meta() || ty.is_omitted() {
                    if let Ok(vt) = l.infer_utm(&mut mctx, &mut sc, &vu, pos) {
                        let _ = mctx.unify_tm(&mut l.sem, &sc.ctx, &vt, &ty_u);
                    }
                }
                Some(vu)
            }
            None => None,
        };

        // Propagate solved term-meta sorts back into level metas, then generalize
        // any remaining unsolved level metas appearing in the declaration signature
        // (deterministic left-to-right order). Body-only unconstrained level metas
        // stay unsolved so zonking below fails closed (`E-GEN-UNSOLVED-META`).
        l.propagate_meta_sorts(&mut mctx, &sc);
        {
            let mut sig_roots: Vec<(&UTm, usize)> = param_us
                .iter()
                .enumerate()
                .map(|(i, u)| (u, i))
                .collect();
            sig_roots.push((&ty_u, body_ctx_len));
            mctx.generalize_level_metas(&sig_roots, &mut univs);
        }

        // Zonk strictly at declaration boundary — fail closed on ANY unsolved meta!
        let mut ast_params = Vec::with_capacity(param_us.len());
        for (idx, pu) in param_us.iter().enumerate() {
            let pt = mctx
                .zonk_tm_at(pu, idx)
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let pa = l.tm_to_ast(&pt, &sc.names[..idx], &univs, pos)?;
            ast_params.push(Binder { name: sc.names[idx].clone(), ty: pa });
        }
        let ty_tm = mctx
            .zonk_tm_at(&ty_u, body_ctx_len)
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let ty_ast = l.tm_to_ast(&ty_tm, &sc.names, &univs, pos)?;
        let val_ast = match val_u {
            Some(vu) => {
                let vtm = mctx
                    .zonk_tm_at(&vu, body_ctx_len)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Some(l.tm_to_ast(&vtm, &sc.names, &univs, pos)?)
            }
            None => None,
        };
        if let Some(answers) = answers {
            for q in core::mem::take(&mut l.asked) {
                let mut plain = |t: &UTm, depth: usize| -> R<Term> {
                    let t = mctx.zonk_tm_at(t, depth).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    l.tm_to_ast(&t, &q.names[..depth], &univs, pos)
                };
                let mut around = Vec::with_capacity(q.names.len());
                for (at, ty) in q.around.iter().enumerate() {
                    around.push(Binder { name: q.names[at].clone(), ty: plain(ty, at)? });
                }
                let depth = q.names.len();
                let (is, like) = (plain(&q.is, depth)?, plain(&q.like, depth)?);
                let mut speaks_of = BTreeSet::new();
                [&is, &like].into_iter().for_each(|t| collect_term_free_ast_refs(t, &BTreeSet::new(), &mut speaks_of));
                answers.push(Answer { number: q.number, unclear: !speaks_of.is_disjoint(&q.short_for), is, like, around });
            }
        }

        l.finished(pos)?;
        Ok(DeclAst {
            reach,
            role,
            body: body_kind,
            name,
            rec_name: None,
            univs,
            walls,
            params: ast_params,
            ty: ty_ast,
            ctors: Vec::new(),
            value: val_ast,
        })
    }


    // ------------------------------------------------------------ chapter sealing + dual-edition check

    pub(super) fn seal_chapter(&mut self, draft: ChapterDraft) -> R<()> {
        let unit = UnitAst {
            id: draft.id.clone(),
            zh_label: draft.zh_label.clone(),
            en_label: draft.en_label.clone(),
            stratum: draft.stratum,
            decls: draft.decls,
        };

        let mut fuel = Fuel::new(STEP_BUDGET);
        let receipt = admit_unit(&mut self.store, &mut self.table, &unit, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-KERNEL", 0, format!("内核拒收单元「{}」: {e}", unit.id)))?;

        let zi = self
            .store
            .get(receipt.face)
            .ok_or_else(|| GeneralError::new("E-GEN-KERNEL", 0, "已入库单元无法读回"))?;
        let canonical_zh_wenz = zi_to_wenz(&self.table, zi, Skin::Zh)
            .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出中文 .wenz: {e}")))?;
        let canonical_en_wenz = zi_to_wenz(&self.table, zi, Skin::En)
            .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出英文 .wenz: {e}")))?;

        let face = zi.face_hash();
        let root = zi.root();

        let chapter = VerifiedChapter {
            id: draft.id,
            zh_label: draft.zh_label,
            en_label: draft.en_label,
            face,
            root,
            face_hex: hex_32(&face.0),
            root_hex: hex_32(&root.0),
            wall_bits: zi.wall().bits(),
            stratum: zi.stratum(),
            canonical_zh_wenz,
            canonical_en_wenz,
            dual_edition_verified: false,
            readings: draft.readings,
            fill_backs: draft.fill_backs,
            verbatim_chapter_source: draft.source_chunks.join("\n"),
            notations_after: self.notations.snapshot(),
            precedence_after: self.prec.snapshot(),
            implicits_after: self.implicits.clone(),
            instances_after: self.instances.snapshot(),
            imported_chapters: self.imported_chapters.clone(),
            stated: Vec::new(),
            carried: Vec::new(),
            carried_from: None,
        };
        let ch_id = chapter.id.clone();
        let implicits = self.implicits.clone();
        let (stated, carried, carried_from) = self.put_down(&ch_id, draft.carried, &implicits);
        self.chapters.push(VerifiedChapter { stated, carried, carried_from, ..chapter });
        self.last_chapter_id = Some(ch_id);

        // Independent dual-edition reload verification from an EMPTY store!
        if let Err(e) = self.verify_dual_edition_all() {
            self.chapters.pop();
            return Err(e);
        }
        if let Some(last) = self.chapters.last_mut() {
            last.dual_edition_verified = true;
        }
        Ok(())
    }

    fn verify_dual_edition_all(&self) -> R<()> {
        let zh_all: String = self
            .chapters
            .iter()
            .map(|c| c.canonical_zh_wenz.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let en_all: String = self
            .chapters
            .iter()
            .map(|c| c.canonical_en_wenz.as_str())
            .collect::<Vec<_>>()
            .join("\n");

        let zh_ids = self.reload_wenz_ids(&zh_all, Skin::Zh)?;
        let en_ids = self.reload_wenz_ids(&en_all, Skin::En)?;

        if zh_ids.len() != self.chapters.len() || en_ids.len() != self.chapters.len() {
            return Err(GeneralError::new("E-GEN-DUAL", 0, "双语独立回读篇数不一致"));
        }
        for ((ch, (zid, zf, zr)), (eid, ef, er)) in self.chapters.iter().zip(&zh_ids).zip(&en_ids) {
            if zid != &ch.id || eid != &ch.id || *zf != ch.face || *ef != ch.face || *zr != ch.root || *er != ch.root {
                return Err(GeneralError::new(
                    "E-GEN-DUAL",
                    0,
                    format!("单元「{}」中英双版独立回读 FaceId/RootId 不一致", ch.id),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn reload_wenz_ids(&self, src: &str, skin: Skin) -> R<Vec<(String, FaceId, RootId)>> {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        if self.with_bootstrap {
            admit_source(&mut store, &mut table, BOOTSTRAP_WENZ, Skin::Zh, &mut fuel)
                .map_err(|e| GeneralError::new("E-GEN-DUAL", 0, format!("独立回读基础库失败: {e}")))?;
        }
        if let Some(lib) = &self.library {
            lib.replay(&self.library_units, &mut store, &mut table, &mut library_fuel())?;
        }
        let units = parse_wenz(src, skin)
            .map_err(|e| GeneralError::new("E-GEN-DUAL", 0, format!("独立回读解析失败: {e}")))?;
        let mut out = Vec::with_capacity(units.len());
        for u in units {
            let receipt = admit_unit(&mut store, &mut table, &u, &mut fuel)
                .map_err(|e| GeneralError::new("E-GEN-DUAL", 0, format!("独立回读核验失败: {e}")))?;
            let zi = store
                .get(receipt.face)
                .ok_or_else(|| GeneralError::new("E-GEN-DUAL", 0, "独立回读缺失单元"))?;
            out.push((u.id, zi.face_hash(), zi.root()));
        }
        Ok(out)
    }
}

pub(super) fn push_admitted_chapter(session: &mut GeneralSession, u: UnitAst, face: FaceId) -> R<()> {
    let zi = session
        .store
        .get(face)
        .ok_or_else(|| GeneralError::new("E-GEN-CMP", 0, "并入单元后无法读回"))?;
    let canonical_zh_wenz = zi_to_wenz(&session.table, zi, Skin::Zh)
        .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出中文 .wenz: {e}")))?;
    let canonical_en_wenz = zi_to_wenz(&session.table, zi, Skin::En)
        .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出英文 .wenz: {e}")))?;
    let root = zi.root();
    session.chapters.push(VerifiedChapter {
        id: u.id,
        zh_label: u.zh_label,
        en_label: u.en_label,
        face,
        root,
        face_hex: hex_32(&face.0),
        root_hex: hex_32(&root.0),
        wall_bits: zi.wall().bits(),
        stratum: zi.stratum(),
        canonical_zh_wenz,
        canonical_en_wenz,
        dual_edition_verified: true,
        readings: Vec::new(),
        fill_backs: Vec::new(),
        verbatim_chapter_source: String::new(),
        notations_after: session.notations.snapshot(),
        precedence_after: session.prec.snapshot(),
        implicits_after: session.implicits.clone(),
        instances_after: session.instances.snapshot(),
        imported_chapters: session.imported_chapters.clone(),
        stated: Vec::new(),
        carried: Vec::new(),
        carried_from: None,
    });
    session.last_chapter_id = Some(session.chapters.last().unwrap().id.clone());
    Ok(())
}

