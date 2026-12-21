//! Kernel elaboration bridge (`GenTerm` -> `crate::ast::Term` -> `elaborate_unit`
//! -> `Store<Xing, WenLiLaw>`), type/level/context completion (`省型`/`省阶`/`省境`),
//! derived inference rules (`推曰` with G6 unused-hypothesis rejection),
//! kernel-checked `问读`, kernel-checked `回填核对`, cross-chapter `续篇`
//! persistence, and dual-edition (`Skin::Zh` / `Skin::En`) bit-identity sealing.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::level::level_is_always_zero;
use daoli_wen_li::{Level, WenLiLaw, Xing};
use daoli_wen_ti::{Body, FaceId, Fuel, ItemIdx, Law, Reach, Role, RootId, Store, StoreView};

use crate::ast::{Arm, Binder, BodyKind, CtorAst, DeclAst, DualName, LevelAst, Term, UnitAst, WallTag};
use crate::classical::complete::level_to_ast;
use crate::elab::{admit_source, admit_unit, elaborate_unit};
use crate::engine::{Entry, ItemSem, Sem, SemBody};
use crate::keywords::Skin;
use crate::parser::parse_wenz;
use crate::printer::zi_to_wenz;
use crate::table::{CtorNames, ItemNames, NameRef, SkinSideTable};
use crate::tm::{app, apps, decode, deeper, has_var, inst_univ, mk, shift, spine, tick, DNode, GRef, IndNode, Tm, T};
use crate::STEP_BUDGET;

use super::bundle::{
    DerivedRuleSnapshot, GeneralBundle, ReadingClass, ReadingEntry, ReadingReport, VerifiedChapter,
};
use super::notation::{
    collect_slots, fmt_gen_term, instantiate_template, GenBinder, GenLevel, GenTerm, NotationTable,
};
use super::parser::{parse_statement, split_statements, GenCtorDecl, ParseError, Stmt};
use super::precedence::PrecTable;

/// Standard Wen C0 bootstrap corpus (`LogicPrimitives`, `Prod`/`Sigma`, `Nat`, `Scale`).
pub const BOOTSTRAP_WENZ: &str = include_str!("../../../../../wen-native/00_c0_bootstrap.wenz");

/// Error from compiling or verifying a general Wen document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneralError {
    pub code: &'static str,
    pub pos: usize,
    pub msg: String,
}

impl GeneralError {
    pub fn new(code: &'static str, pos: usize, msg: impl Into<String>) -> Self {
        Self { code, pos, msg: msg.into() }
    }
}

impl core::fmt::Display for GeneralError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} at {}: {}", self.code, self.pos, self.msg)
    }
}

impl From<ParseError> for GeneralError {
    fn from(e: ParseError) -> Self {
        Self { code: e.code, pos: e.pos, msg: e.msg }
    }
}

type R<T> = Result<T, GeneralError>;

/// A derived inference rule (`推曰`), strictly backed by a kernel-checked theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedRule {
    pub name: String,
    pub theorem: String,
    pub params: Vec<String>,
    pub body: Option<GenTerm>,
    pub theorem_univs: usize,
    pub hypothesis_count: usize,
}

/// Report of a kernel-checked `回填核对` theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FillBackReport {
    pub theorem_name: String,
    pub orig_name: String,
    pub gen_name: String,
    pub concrete_args: Vec<String>,
    pub verified: bool,
}

#[derive(Clone, Copy, Debug)]
enum LocalTarget {
    Item(GRef),
    Ctor(GRef, u16),
    Rec(GRef),
}

struct ChapterDraft {
    id: String,
    zh_label: String,
    en_label: String,
    stratum: Option<u16>,
    decls: Vec<DeclAst>,
    readings: Vec<ReadingReport>,
    fill_backs: Vec<FillBackReport>,
    source_chunks: Vec<String>,
}

/// Stateful multi-chapter session for the real general Wen compiler.
///
/// Persists the kernel `Store<Xing, WenLiLaw>`, `SkinSideTable`, author
/// notations (`记法`/`句曰`), precedence DAG (`定读`), and derived inference
/// rules (`推曰`) faithfully across chapters (`续篇`), making silent fallback
/// to built-in conventions structurally impossible.
pub struct GeneralSession {
    with_bootstrap: bool,
    store: Store<Xing, WenLiLaw>,
    table: SkinSideTable,
    notations: NotationTable,
    prec: PrecTable,
    derived_rules: BTreeMap<String, DerivedRule>,
    known_words: BTreeSet<String>,
    chapters: Vec<VerifiedChapter>,
    verbatim_sources: Vec<String>,
    fillback_counter: usize,
}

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
            known_words,
            chapters: Vec::new(),
            verbatim_sources: Vec::new(),
            fillback_counter: 0,
        })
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
            known_words: BTreeSet::new(),
            chapters: Vec::new(),
            verbatim_sources: Vec::new(),
            fillback_counter: 0,
        }
    }

    pub fn store(&self) -> &Store<Xing, WenLiLaw> {
        &self.store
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

    pub fn chapters(&self) -> &[VerifiedChapter] {
        &self.chapters
    }

    /// Compile and admit one or more chapters in `src`, persisting all
    /// definitions, notations, precedence rules, and derived rules into `self`.
    pub fn compile(&mut self, src: &str) -> R<GeneralBundle> {
        let stmts_raw = split_statements(src)?;
        self.verbatim_sources.push(String::from(src));

        let mut draft: Option<ChapterDraft> = None;

        for (offset, slice) in stmts_raw {
            let stmt = parse_statement(slice, offset, &self.notations, &self.prec, &self.known_words)?;
            match stmt {
                Stmt::Chapter { id, zh_label, en_label, stratum, is_continuation } => {
                    if let Some(prev) = draft.take() {
                        self.seal_chapter(prev)?;
                    }
                    if is_continuation && self.chapters.is_empty() {
                        return Err(GeneralError::new(
                            "E-GEN-CONTINUATION",
                            offset,
                            "「续篇」之前尚无已封存的前篇",
                        ));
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
                        });
                    }
                    let d = draft.as_mut().unwrap();
                    d.source_chunks.push(String::from(slice));
                    self.process_statement(d, other, offset)?;
                }
            }
        }

        if let Some(last) = draft.take() {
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
        }
    }

    fn process_statement(&mut self, draft: &mut ChapterDraft, stmt: Stmt, pos: usize) -> R<()> {
        match stmt {
            Stmt::Chapter { .. } => unreachable!(),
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
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value } => {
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
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof } => {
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

    fn record_decl_words(&mut self, decl: &DeclAst) {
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

    // ------------------------------------------------------------ lowering with Sem

    fn build_lowerer<'a>(&'a self, prior_decls: &[DeclAst]) -> R<Lowerer<'a>> {
        let mut l = Lowerer::new(self.store.view(), &self.table, &self.derived_rules);
        for d in prior_decls {
            l.load_local_decl(d)?;
        }
        Ok(l)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_ind(
        &self,
        prior_decls: &[DeclAst],
        reach: Reach,
        body_kind: BodyKind,
        name: DualName,
        rec_name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        arity: GenTerm,
        ctors: Vec<GenCtorDecl>,
        pos: usize,
    ) -> R<DeclAst> {
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::with_capacity(params.len());
        let mut param_tms = Vec::with_capacity(params.len());
        for b in &params {
            let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
            sc.push(&b.name, ty_tm.clone());
            ast_params.push(Binder { name: b.name.clone(), ty: ty_ast });
            param_tms.push(ty_tm);
        }
        let (arity_ast, arity_rest_tm) = l.lower_term(&univs, None, &mut sc, &arity, pos)?;
        let full_arity = wrap_pi(&param_tms, arity_rest_tm);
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
                sc2.push(&f.name, fty_tm);
                fields.push(Binder { name: f.name.clone(), ty: fty_ast });
            }
            let (ret_ast, _) = l.lower_term(&univs, Some(&name), &mut sc2, &c.ret, pos)?;
            ast_ctors.push(CtorAst { name: c.name.clone(), fields, ret: ret_ast });
        }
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
    fn lower_def(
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
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::with_capacity(params.len());
        for b in &params {
            let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
            sc.push(&b.name, ty_tm);
            ast_params.push(Binder { name: b.name.clone(), ty: ty_ast });
        }
        let (ty_ast, _) = l.lower_term(&univs, None, &mut sc, &ty, pos)?;
        let val_ast = match value {
            Some(v) => Some(l.lower_term(&univs, None, &mut sc, &v, pos)?.0),
            None => None,
        };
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

    // ------------------------------------------------------------ 推曰 (derived rules + G6 unused hyp check)

    fn register_derived_rule(
        &mut self,
        prior_decls: &[DeclAst],
        name: String,
        theorem: String,
        params: Vec<String>,
        body: Option<GenTerm>,
        pos: usize,
    ) -> R<()> {
        if self.derived_rules.contains_key(&name) {
            return Err(GeneralError::new(
                "E-GEN-RULE-CONFLICT",
                pos,
                format!("推法「{}」已定义，不得重复声明", name),
            ));
        }

        // Locate backing theorem in current chapter OR committed store, verify it is
        // proved (NOT Body::Posited!), and check G6: no declared Prop hypothesis may be unused!
        let (theorem_univs, hypothesis_count, theorem_dual) =
            self.audit_rule_theorem(prior_decls, &theorem, pos)?;

        // Audit custom rule template body (BUG-2): reject duplicate params, undeclared
        // slots, bodies that ignore `theorem`, or bodies smuggling a `Posited` item.
        if let Some(b) = &body {
            let mut seen_params = BTreeSet::new();
            for p in &params {
                if !seen_params.insert(p.as_str()) {
                    return Err(GeneralError::new(
                        "E-GEN-RULE",
                        pos,
                        format!("推法「{}」的参数「{}」重复声明", name, p),
                    ));
                }
            }
            let mut used_slots = BTreeSet::new();
            collect_slots(b, &mut used_slots);
            for s in &used_slots {
                if !seen_params.contains(s.as_str()) {
                    return Err(GeneralError::new(
                        "E-GEN-RULE",
                        pos,
                        format!("推法「{}」展开式引用了未声明的占位符「{}」", name, s),
                    ));
                }
            }
            let mut refs = BTreeSet::new();
            collect_term_refs(b, &mut refs);
            if !refs.contains(&theorem_dual.zh) && !refs.contains(&theorem_dual.en) {
                return Err(GeneralError::new(
                    "E-GEN-RULE",
                    pos,
                    format!(
                        "推法「{}」声称依「{}」，但其展开式并未实际引用该已证律",
                        name, theorem
                    ),
                ));
            }
            for r in &refs {
                if self.is_posited_item(prior_decls, r) {
                    return Err(GeneralError::new(
                        "E-GEN-RULE-UNPROVED",
                        pos,
                        format!(
                            "推法「{}」展开式夹带了无证公设（立）「{}」，不得充作推法根据",
                            name, r
                        ),
                    ));
                }
            }
        }

        self.derived_rules.insert(
            name.clone(),
            DerivedRule { name, theorem, params, body, theorem_univs, hypothesis_count },
        );
        Ok(())
    }

    fn is_posited_item(&self, prior_decls: &[DeclAst], name: &str) -> bool {
        if let Some(d) = prior_decls.iter().find(|d| d.name.is(name)) {
            return d.body == BodyKind::Posited;
        }
        if let Some((face, item_idx)) = self.table.item_by_name(name) {
            if let Some(zi) = self.store.get(face) {
                if let Some(meta) = zi.items().get(item_idx.0 as usize) {
                    return matches!(meta.body, Body::Posited);
                }
            }
        }
        false
    }

    /// Audit that `theorem` is an existing, proved (non-posited) theorem whose
    /// proof body genuinely uses EVERY declared proposition hypothesis (G6).
    fn audit_rule_theorem(&self, prior_decls: &[DeclAst], theorem: &str, pos: usize) -> R<(usize, usize, DualName)> {
        // Case 1: declared earlier in the current chapter.
        if let Some(idx) = prior_decls.iter().position(|d| d.name.is(theorem)) {
            let decl = &prior_decls[idx];
            if decl.body == BodyKind::Posited || decl.value.is_none() {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!("推法所依「{}」系无证公设（立），不得充作推法根据", theorem),
                ));
            }
            // Elaborate the partial unit up through `idx` so we inspect the real kernel nodes!
            let partial = UnitAst {
                id: String::from("__AUDIT_RULE__"),
                zh_label: String::from("审推"),
                en_label: String::from("AuditRule"),
                stratum: None,
                decls: prior_decls[..=idx].to_vec(),
            };
            let elab = elaborate_unit(self.store.view(), &self.table, &partial)
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, format!("审核推法「{}」失败: {e}", theorem)))?;
            let mut fuel = Fuel::new(STEP_BUDGET);
            <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &self.store.view(), &elab.candidate, &mut fuel)
                .map_err(|e| {
                    GeneralError::new(
                        "E-GEN-RULE-ILLTYPED",
                        pos,
                        format!("推法所依「{}」未通过内核核验: {:?}", theorem, e),
                    )
                })?;
            let zi = &elab.candidate;
            let meta = &zi.items()[idx];
            let nodes = decode(zi.nodes(), zi.imports(), None)
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
            let sig = nodes.0[meta.sig.0 as usize]
                .term()
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
                .clone();
            let body_loc = match meta.body {
                Body::Shown(l) | Body::Hidden(l) => l,
                Body::Posited => {
                    return Err(GeneralError::new(
                        "E-GEN-RULE-UNPROVED",
                        pos,
                        format!("推法所依「{}」无证明体", theorem),
                    ));
                }
            };
            let body = nodes.0[body_loc.0 as usize]
                .term()
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
                .clone();
            let mut l = self.build_lowerer(&prior_decls[..idx])?;
            let hyps = check_hypotheses_used(&mut l.sem, &sig, &body, theorem, pos)?;
            return Ok((decl.univs.len(), hyps, decl.name.clone()));
        }

        // Case 2: already admitted in the store.
        let Some((face, item_idx)) = self.table.item_by_name(theorem) else {
            return Err(GeneralError::new(
                "E-GEN-RULE-UNKNOWN",
                pos,
                format!("推法所依已证律「{}」尚未定义或未入库", theorem),
            ));
        };
        let zi = self
            .store
            .get(face)
            .ok_or_else(|| GeneralError::new("E-GEN-RULE", pos, "引用单元不在核库中"))?;
        let meta = zi
            .items()
            .get(item_idx.0 as usize)
            .ok_or_else(|| GeneralError::new("E-GEN-RULE", pos, "引用项索引越界"))?;
        let body_loc = match meta.body {
            Body::Shown(l) | Body::Hidden(l) => l,
            Body::Posited => {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!("推法所依「{}」系无证公设（立），不得充作推法根据", theorem),
                ));
            }
        };
        let nodes = decode(zi.nodes(), zi.imports(), Some(face))
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
        let sig = nodes.0[meta.sig.0 as usize]
            .term()
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
            .clone();
        let body = nodes.0[body_loc.0 as usize]
            .term()
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
            .clone();
        let mut sem = Sem::new(self.store.view());
        let hyps = check_hypotheses_used(&mut sem, &sig, &body, theorem, pos)?;
        let dual = self
            .table
            .item_names(face, item_idx)
            .map(|n| n.name.clone())
            .unwrap_or_else(|| DualName::new(theorem, theorem));
        Ok((meta.univ_params as usize, hyps, dual))
    }

    // ------------------------------------------------------------ 问读 (kernel-checked groupings)

    fn evaluate_ask_readings(
        &self,
        prior_decls: &[DeclAst],
        univs: &[String],
        params: &[GenBinder],
        operand_labels: &[String],
        groupings: &[(super::precedence::GroupTree, GenTerm)],
        pos: usize,
    ) -> R<ReadingReport> {
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::with_capacity(params.len());
        for b in params {
            let (ty_ast, ty_tm) = l.lower_term(univs, None, &mut sc, &b.ty, pos)?;
            sc.push(&b.name, ty_tm);
            ast_params.push(Binder { name: b.name.clone(), ty: ty_ast });
        }

        let mut lowered: Vec<(String, Term, Term, LevelAst)> = Vec::with_capacity(groupings.len());
        for (tree, gterm) in groupings {
            let display = tree.display_with(operand_labels);
            let (term_ast, term_tm) = l.lower_term(univs, None, &mut sc, gterm, pos)?;
            let ty_tm = l
                .sem
                .infer(&mut sc.ctx, &term_tm, 0)
                .map_err(|e| GeneralError::new("E-GEN-ASK", pos, format!("问读推断类型失败: {e}")))?;
            let sort_lvl = l
                .sem
                .sort_of(&mut sc.ctx, &ty_tm)
                .map_err(|e| GeneralError::new("E-GEN-ASK", pos, format!("问读推断宇宙阶失败: {e}")))?;
            let ty_ast = l.tm_to_ast(&ty_tm, &sc.names, univs, pos)?;
            let lvl_ast = level_to_ast(&sort_lvl, univs)
                .map_err(|e| GeneralError::new("E-GEN-ASK", pos, e.msg))?;
            lowered.push((display, term_ast, ty_ast, lvl_ast));
        }

        // Partition ALL groupings into kernel definitional equivalence classes via `WenLiLaw` `Eq.refl`!
        let mut class_reps: Vec<(Term, Term, LevelAst)> = Vec::new();
        let mut class_members: Vec<Vec<usize>> = Vec::new();
        let mut entries = Vec::with_capacity(lowered.len());

        for (idx, (display, term_ast, ty_ast, lvl_ast)) in lowered.iter().enumerate() {
            let mut assigned = None;
            for (cid, (rep_term, rep_ty, rep_lvl)) in class_reps.iter().enumerate() {
                if self.kernel_def_eq_probe(
                    prior_decls,
                    univs,
                    &ast_params,
                    rep_lvl,
                    rep_ty,
                    rep_term,
                    term_ast,
                ) {
                    assigned = Some(cid);
                    break;
                }
            }
            let cid = match assigned {
                Some(c) => {
                    class_members[c].push(idx);
                    c
                }
                None => {
                    let c = class_reps.len();
                    class_reps.push((term_ast.clone(), ty_ast.clone(), lvl_ast.clone()));
                    class_members.push(vec![idx]);
                    c
                }
            };
            entries.push(ReadingEntry {
                index: idx,
                grouping: display.clone(),
                class_id: cid,
                term_repr: fmt_ast_term(term_ast),
            });
        }

        let classes: Vec<ReadingClass> = class_members
            .into_iter()
            .enumerate()
            .map(|(cid, indices)| ReadingClass {
                class_id: cid,
                representative: fmt_ast_term(&class_reps[cid].0),
                groupings: indices.iter().map(|&i| lowered[i].0.clone()).collect(),
            })
            .collect();

        Ok(ReadingReport {
            total_groupings: lowered.len(),
            all_equivalent: classes.len() == 1,
            classes,
            entries,
        })
    }

    /// Ask the REAL `WenLiLaw` kernel whether `lhs` and `rhs` of type `ty : Sort lvl`
    /// under `univs` and `params` are definitionally equal (`Eq.refl` type-checks!).
    #[allow(clippy::too_many_arguments)]
    fn kernel_def_eq_probe(
        &self,
        prior_decls: &[DeclAst],
        univs: &[String],
        params: &[Binder],
        lvl: &LevelAst,
        ty: &Term,
        lhs: &Term,
        rhs: &Term,
    ) -> bool {
        let eq_ty = Term::App {
            head: Box::new(Term::Inst { name: String::from("同"), levels: vec![lvl.clone()] }),
            args: vec![ty.clone(), lhs.clone(), rhs.clone()],
        };
        let refl = Term::App {
            head: Box::new(Term::Inst { name: String::from("同反"), levels: vec![lvl.clone()] }),
            args: vec![ty.clone(), lhs.clone()],
        };
        let mut decls = prior_decls.to_vec();
        decls.push(DeclAst {
            reach: Reach::In,
            role: Role::Lv,
            body: BodyKind::Hidden,
            name: DualName::new("__问读核", "__ask_probe"),
            rec_name: None,
            univs: univs.to_vec(),
            walls: vec![WallTag::Li],
            params: params.to_vec(),
            ty: eq_ty,
            ctors: Vec::new(),
            value: Some(refl),
        });
        let unit = UnitAst {
            id: String::from("__ASK_PROBE__"),
            zh_label: String::from("问读核"),
            en_label: String::from("AskProbe"),
            stratum: None,
            decls,
        };
        let Ok(elab) = elaborate_unit(self.store.view(), &self.table, &unit) else {
            return false;
        };
        let mut fuel = Fuel::new(STEP_BUDGET);
        <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &self.store.view(), &elab.candidate, &mut fuel).is_ok()
    }

    // ------------------------------------------------------------ 回填核对 (general kernel fill-back)

    #[allow(clippy::too_many_arguments)]
    fn build_fill_back(
        &mut self,
        prior_decls: &[DeclAst],
        orig_name: String,
        gen_name: String,
        concrete_args: Vec<GenTerm>,
        extra_params: Vec<GenBinder>,
        proof: Option<GenTerm>,
        label: Option<String>,
        pos: usize,
    ) -> R<(DeclAst, FillBackReport)> {
        self.fillback_counter += 1;
        let idx = self.fillback_counter;
        let thm_zh = label
            .clone()
            .unwrap_or_else(|| format!("回填核_{}_{}", orig_name, idx));
        let thm_en = label
            .map(|l| format!("fillback_{}", l))
            .unwrap_or_else(|| format!("fillback_{}_{}", idx, self.chapters.len() + 1));

        let mut l = self.build_lowerer(prior_decls)?;
        let univs: Vec<String> = Vec::new();
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::new();

        if !extra_params.is_empty() {
            for b in &extra_params {
                let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
                sc.push(&b.name, ty_tm);
                ast_params.push(Binder { name: b.name.clone(), ty: ty_ast });
            }
        } else {
            // Auto-extract parameters from `orig_name`'s declared signature!
            let orig_sig = l.resolve_item_sig(&orig_name, pos)?;
            let mut cur = orig_sig;
            let mut k = 0usize;
            while let Tm::Pi(dom, cod) = &*cur {
                let pname = format!("fb_x{k}");
                let dom_ast = l.tm_to_ast(dom, &sc.names, &univs, pos)?;
                sc.push(&pname, dom.clone());
                ast_params.push(Binder { name: pname, ty: dom_ast });
                cur = cod.clone();
                k += 1;
            }
        }

        let mut arg_asts = Vec::with_capacity(concrete_args.len() + ast_params.len());
        let mut arg_tms = Vec::with_capacity(concrete_args.len() + ast_params.len());
        let mut concrete_reprs = Vec::with_capacity(concrete_args.len());
        for a in &concrete_args {
            concrete_reprs.push(fmt_gen_term(a));
            let (a_ast, a_tm) = l.lower_term(&univs, None, &mut sc, a, pos)?;
            arg_asts.push(a_ast);
            arg_tms.push(a_tm);
        }

        let mut orig_call_args = Vec::with_capacity(ast_params.len());
        let mut orig_call_tms = Vec::with_capacity(ast_params.len());
        for p in &ast_params {
            let g_ident = GenTerm::Ident(p.name.clone());
            let (p_ast, p_tm) = l.lower_term(&univs, None, &mut sc, &g_ident, pos)?;
            arg_asts.push(p_ast.clone());
            arg_tms.push(p_tm.clone());
            orig_call_args.push(p_ast);
            orig_call_tms.push(p_tm);
        }

        let lhs_ast = if arg_asts.is_empty() {
            Term::Ident(gen_name.clone())
        } else {
            Term::App { head: Box::new(Term::Ident(gen_name.clone())), args: arg_asts }
        };
        let rhs_ast = if orig_call_args.is_empty() {
            Term::Ident(orig_name.clone())
        } else {
            Term::App { head: Box::new(Term::Ident(orig_name.clone())), args: orig_call_args }
        };

        let gen_head_tm = l.lower_ident(&univs, None, &sc, &gen_name, pos)?;
        let lhs_tm = apps(gen_head_tm, &arg_tms);
        let ret_ty_tm = l
            .sem
            .infer(&mut sc.ctx, &lhs_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-FILLBACK", pos, format!("回填目标类型推断失败: {e}")))?;
        let ret_lvl = l
            .sem
            .sort_of(&mut sc.ctx, &ret_ty_tm)
            .map_err(|e| GeneralError::new("E-GEN-FILLBACK", pos, format!("回填目标宇宙阶推断失败: {e}")))?;
        let ret_ty_ast = l.tm_to_ast(&ret_ty_tm, &sc.names, &univs, pos)?;
        let ret_lvl_ast = level_to_ast(&ret_lvl, &univs)
            .map_err(|e| GeneralError::new("E-GEN-FILLBACK", pos, e.msg))?;

        let eq_ty = Term::App {
            head: Box::new(Term::Inst { name: String::from("同"), levels: vec![ret_lvl_ast.clone()] }),
            args: vec![ret_ty_ast.clone(), lhs_ast.clone(), rhs_ast],
        };
        let pf_ast = match proof {
            Some(p) => l.lower_term(&univs, None, &mut sc, &p, pos)?.0,
            None => Term::App {
                head: Box::new(Term::Inst { name: String::from("同反"), levels: vec![ret_lvl_ast] }),
                args: vec![ret_ty_ast, lhs_ast],
            },
        };

        let decl = DeclAst {
            reach: Reach::Out,
            role: Role::Lv,
            body: BodyKind::Hidden,
            name: DualName::new(thm_zh.clone(), thm_en),
            rec_name: None,
            univs,
            walls: vec![WallTag::Li],
            params: ast_params,
            ty: eq_ty,
            ctors: Vec::new(),
            value: Some(pf_ast),
        };
        let report = FillBackReport {
            theorem_name: thm_zh,
            orig_name,
            gen_name,
            concrete_args: concrete_reprs,
            verified: true,
        };
        Ok((decl, report))
    }

    // ------------------------------------------------------------ chapter sealing + dual-edition check

    fn seal_chapter(&mut self, draft: ChapterDraft) -> R<()> {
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
        };
        self.chapters.push(chapter);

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

        let zh_ids = reload_wenz_ids(self.with_bootstrap, &zh_all, Skin::Zh)?;
        let en_ids = reload_wenz_ids(self.with_bootstrap, &en_all, Skin::En)?;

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
}

fn reload_wenz_ids(with_bootstrap: bool, src: &str, skin: Skin) -> R<Vec<(String, FaceId, RootId)>> {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut fuel = Fuel::new(STEP_BUDGET);
    if with_bootstrap {
        admit_source(&mut store, &mut table, BOOTSTRAP_WENZ, Skin::Zh, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-DUAL", 0, format!("独立回读基础库失败: {e}")))?;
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

/// Check that every proposition-typed parameter of `(sig, body)` is actually
/// referenced in `body` (G6: refuse premise-ignoring theorems as `推曰` rules).
fn check_hypotheses_used(
    sem: &mut Sem<'_>,
    sig: &T,
    body: &T,
    theorem: &str,
    pos: usize,
) -> R<usize> {
    let mut ctx: Vec<Entry> = Vec::new();
    let mut cur_sig = sig.clone();
    let mut cur_body = body.clone();
    let mut param_idx = 0usize;
    let mut hyp_count = 0usize;
    loop {
        let (dom, next_sig, next_body) = match (&*cur_sig, &*cur_body) {
            (Tm::Pi(d, s2), Tm::Lam(_, b2)) => (d.clone(), s2.clone(), b2.clone()),
            _ => break,
        };
        let is_prop = match sem.sort_of(&mut ctx, &dom) {
            Ok(lvl) => level_is_always_zero(&lvl, &mut Fuel::new(1 << 20)).unwrap_or(false),
            Err(_) => false,
        };
        if is_prop {
            hyp_count += 1;
            let used = has_var(&next_body, 0, 0, sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
            if !used {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNUSED-HYP",
                    pos,
                    format!(
                        "推法所依律「{}」的第 {} 个前提参数在证明体中从未被使用（G6 防伪前提推导）；请删去冗余前提或改用真正依赖前提的定理",
                        theorem,
                        param_idx + 1
                    ),
                ));
            }
        }
        ctx.push(Entry { ty: dom, val: None });
        cur_sig = next_sig;
        cur_body = next_body;
        param_idx += 1;
    }
    Ok(hyp_count)
}

// ------------------------------------------------------------ GenTerm -> Term Lowerer

#[derive(Clone, Default)]
struct LowerScope {
    names: Vec<String>,
    ctx: Vec<Entry>,
}

impl LowerScope {
    fn push(&mut self, name: &str, ty: T) {
        self.names.push(String::from(name));
        self.ctx.push(Entry { ty, val: None });
    }

    fn push_let(&mut self, name: &str, ty: T, val: T) {
        self.names.push(String::from(name));
        self.ctx.push(Entry { ty, val: Some(val) });
    }

    fn pop(&mut self, n: usize) {
        let k = self.names.len().saturating_sub(n);
        self.names.truncate(k);
        self.ctx.truncate(k);
    }

    fn lookup(&self, name: &str) -> Option<u32> {
        self.names.iter().rev().position(|n| n == name).map(|i| i as u32)
    }
}

struct Lowerer<'v> {
    sem: Sem<'v>,
    table: &'v SkinSideTable,
    rules: &'v BTreeMap<String, DerivedRule>,
    local_names: BTreeMap<String, LocalTarget>,
    local_items: Vec<ItemNames>,
    local_inductives: u32,
}

fn wrap_pi(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Pi(d.clone(), acc)))
}

fn wrap_lam(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Lam(d.clone(), acc)))
}

impl<'v> Lowerer<'v> {
    fn new(
        view: StoreView<'v, Xing>,
        table: &'v SkinSideTable,
        rules: &'v BTreeMap<String, DerivedRule>,
    ) -> Self {
        Self {
            sem: Sem::new(view),
            table,
            rules,
            local_names: BTreeMap::new(),
            local_items: Vec::new(),
            local_inductives: 0,
        }
    }

    fn load_local_decl(&mut self, decl: &DeclAst) -> R<()> {
        let idx = self.local_items.len() as u16;
        let g = GRef::Local(idx);
        let mut sc = LowerScope::default();
        let mut ptys = Vec::with_capacity(decl.params.len());
        for b in &decl.params {
            let x = self.ast_to_tm(&decl.univs, None, &mut sc, &b.ty)?;
            sc.push(&b.name, x.clone());
            ptys.push(x);
        }
        let mut names = ItemNames {
            name: decl.name.clone(),
            rec: decl.rec_name.clone(),
            ctors: Vec::new(),
            univs: decl.univs.clone(),
            params: decl.params.iter().map(|b| b.name.clone()).collect(),
        };
        if let Some(rec) = &decl.rec_name {
            let rest = self.ast_to_tm(&decl.univs, None, &mut sc, &decl.ty)?;
            let arity = wrap_pi(&ptys, rest);
            self.sem.locals.push(Rc::new(ItemSem {
                univ: decl.univs.len(),
                sig: arity.clone(),
                body: SemBody::Opaque,
            }));
            let mut ctor_tys = Vec::with_capacity(decl.ctors.len());
            for c in &decl.ctors {
                let mut sc2 = sc.clone();
                let mut ftys = Vec::with_capacity(c.fields.len());
                for f in &c.fields {
                    let x = self.ast_to_tm(&decl.univs, Some(&decl.name), &mut sc2, &f.ty)?;
                    sc2.push(&f.name, x.clone());
                    ftys.push(x);
                }
                let ret = self.ast_to_tm(&decl.univs, Some(&decl.name), &mut sc2, &c.ret)?;
                ctor_tys.push(wrap_pi(&ptys, wrap_pi(&ftys, ret)));
                names.ctors.push(CtorNames {
                    name: c.name.clone(),
                    fields: c.fields.iter().map(|f| f.name.clone()).collect(),
                });
            }
            let tag = (self.table.inductive_count() + self.local_inductives) as u16;
            self.local_inductives += 1;
            let node = IndNode { tag, num_params: ptys.len() as u16, arity: arity.clone(), ctor_tys };
            if decl.body == BodyKind::Shown {
                if let Ok(is) = self.sem.ind_sem(g, decl.univs.len(), &node) {
                    self.sem.locals[idx as usize] = Rc::new(ItemSem {
                        univ: decl.univs.len(),
                        sig: arity,
                        body: SemBody::Ind(Rc::new(is)),
                    });
                }
            }
            self.register_dual(&decl.name, LocalTarget::Item(g));
            self.register_dual(rec, LocalTarget::Rec(g));
            for (c, cn) in decl.ctors.iter().enumerate() {
                self.register_dual(&cn.name, LocalTarget::Ctor(g, c as u16));
            }
        } else {
            let ty = self.ast_to_tm(&decl.univs, None, &mut sc, &decl.ty)?;
            let sig_t = wrap_pi(&ptys, ty);
            let sem_body = match (&decl.value, decl.body) {
                (Some(v), BodyKind::Shown) if !term_contains_match(v) => {
                    let vtm = self.ast_to_tm(&decl.univs, None, &mut sc, v)?;
                    SemBody::Def(wrap_lam(&ptys, vtm))
                }
                _ => SemBody::Opaque,
            };
            self.sem.locals.push(Rc::new(ItemSem {
                univ: decl.univs.len(),
                sig: sig_t,
                body: sem_body,
            }));
            self.register_dual(&decl.name, LocalTarget::Item(g));
        }
        self.local_items.push(names);
        Ok(())
    }

    fn register_dual(&mut self, n: &DualName, t: LocalTarget) {
        self.local_names.insert(n.zh.clone(), t);
        if n.en != n.zh {
            self.local_names.insert(n.en.clone(), t);
        }
    }

    fn resolve(&self, name: &str) -> Option<LocalTarget> {
        if let Some(&t) = self.local_names.get(name) {
            return Some(t);
        }
        match self.table.lookup(name)? {
            NameRef::Item { face, item } => Some(LocalTarget::Item(GRef::Ext(face, item.0))),
            NameRef::Ctor { face, item, ctor } => Some(LocalTarget::Ctor(GRef::Ext(face, item.0), ctor)),
            NameRef::Rec { face, item } => Some(LocalTarget::Rec(GRef::Ext(face, item.0))),
        }
    }

    fn resolve_item_sig(&mut self, name: &str, pos: usize) -> R<T> {
        match self.resolve(name) {
            Some(LocalTarget::Item(g)) => Ok(self
                .sem
                .item(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .sig
                .clone()),
            _ => Err(GeneralError::new("E-GEN-ELAB", pos, format!("未找到声明「{}」", name))),
        }
    }

    fn eval_level_ast(&self, univs: &[String], l: &LevelAst, pos: usize) -> R<Level> {
        Ok(match l {
            LevelAst::Zero => Level::Zero,
            LevelAst::Lit(n) => (0..*n).fold(Level::Zero, |acc, _| Level::succ(acc)),
            LevelAst::Succ(a) => Level::succ(self.eval_level_ast(univs, a, pos)?),
            LevelAst::Max(a, b) => Level::max(
                self.eval_level_ast(univs, a, pos)?,
                self.eval_level_ast(univs, b, pos)?,
            ),
            LevelAst::IMax(a, b) => Level::imax(
                self.eval_level_ast(univs, a, pos)?,
                self.eval_level_ast(univs, b, pos)?,
            ),
            LevelAst::Param(p) => match univs.iter().position(|u| u == p) {
                Some(i) => Level::Param(i as u16),
                None => return Err(GeneralError::new("E-GEN-LEVEL", pos, format!("未知宇宙阶参数「{}」", p))),
            },
        })
    }

    fn lower_level(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        l: &GenLevel,
        pos: usize,
    ) -> R<(LevelAst, Level)> {
        match l {
            GenLevel::Concrete(ast) => {
                let lv = self.eval_level_ast(univs, ast, pos)?;
                Ok((ast.clone(), lv))
            }
            GenLevel::Succ(a) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                Ok((LevelAst::Succ(Box::new(aa)), Level::succ(al)))
            }
            GenLevel::Max(a, b) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level(univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::Max(Box::new(aa), Box::new(ba)), Level::max(al, bl)))
            }
            GenLevel::IMax(a, b) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level(univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::IMax(Box::new(aa), Box::new(ba)), Level::imax(al, bl)))
            }
            GenLevel::InferOf(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty = self
                    .sem
                    .infer(&mut sc.ctx, &tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省阶推断类型失败: {m}")))?;
                let lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省阶推断宇宙阶失败: {m}")))?;
                let ast = level_to_ast(&lv, univs)
                    .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?;
                Ok((ast, lv))
            }
            GenLevel::InferSortOf(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &tm)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省型阶推断宇宙阶失败: {m}")))?;
                let ast = level_to_ast(&lv, univs)
                    .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?;
                Ok((ast, lv))
            }
        }
    }

    fn build_target(&mut self, name: &str, t: LocalTarget, levels: Option<Vec<Level>>, pos: usize) -> R<T> {
        let want = match t {
            LocalTarget::Item(g) => self.sem.item(g).map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?.univ,
            LocalTarget::Ctor(g, _) => self.sem.ind(g).map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?.univ,
            LocalTarget::Rec(g) => self
                .sem
                .ind(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .rec_levels(),
        };
        let ls: Rc<[Level]> = match levels {
            None if want == 0 => Rc::from(Vec::new()),
            None => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{}」需要 {} 个宇宙阶参数，请用 `(@ {} ...)` 显式给出", name, want, name),
                ));
            }
            Some(v) if v.len() == want => v.into(),
            Some(v) => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{}」需要 {} 个宇宙阶参数，实给 {} 个", name, want, v.len()),
                ));
            }
        };
        Ok(mk(match t {
            LocalTarget::Item(g) => Tm::Const(g, ls),
            LocalTarget::Ctor(g, c) => Tm::Ctor(g, c, ls),
            LocalTarget::Rec(g) => Tm::Rec(g, ls),
        }))
    }

    fn lower_ident(
        &mut self,
        _univs: &[String],
        self_ind: Option<&DualName>,
        sc: &LowerScope,
        name: &str,
        pos: usize,
    ) -> R<T> {
        if let Some(i) = sc.lookup(name) {
            return Ok(mk(Tm::Var(i)));
        }
        if self_ind.is_some_and(|s| s.is(name)) {
            return Ok(mk(Tm::SelfInd));
        }
        let Some(tg) = self.resolve(name) else {
            return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{}」", name)));
        };
        self.build_target(name, tg, None, pos)
    }

    fn lower_term(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &GenTerm,
        pos: usize,
    ) -> R<(Term, T)> {
        match t {
            GenTerm::Prop => Ok((Term::Prop, mk(Tm::Sort(Level::Zero)))),
            GenTerm::Type(l) => {
                let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                Ok((Term::Type(la), mk(Tm::Sort(Level::succ(lv)))))
            }
            GenTerm::Sort(l) => {
                let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                Ok((Term::Sort(la), mk(Tm::Sort(lv))))
            }
            GenTerm::Ident(name) => {
                let tm = self.lower_ident(univs, self_ind, sc, name, pos)?;
                Ok((Term::Ident(name.clone()), tm))
            }
            GenTerm::Slot(s) => Err(GeneralError::new(
                "E-GEN-SYNTAX",
                pos,
                format!("未展开的占位符〔{}〕", s),
            )),
            GenTerm::Inst { name, levels } => {
                let mut ast_ls = Vec::with_capacity(levels.len());
                let mut lvs = Vec::with_capacity(levels.len());
                for l in levels {
                    let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                    ast_ls.push(la);
                    lvs.push(lv);
                }
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok((Term::Inst { name: name.clone(), levels: ast_ls }, mk(Tm::SelfInd)));
                }
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{}」", name)));
                };
                let tm = self.build_target(name, tg, Some(lvs), pos)?;
                Ok((Term::Inst { name: name.clone(), levels: ast_ls }, tm))
            }
            GenTerm::Arrow { doms, cod } => {
                let mut ast_doms = Vec::with_capacity(doms.len());
                let mut tm_doms = Vec::with_capacity(doms.len());
                for dm in doms {
                    let (da, dt) = self.lower_term(univs, self_ind, sc, dm, pos)?;
                    sc.push("", dt.clone());
                    ast_doms.push(da);
                    tm_doms.push(dt);
                }
                let res = self.lower_term(univs, self_ind, sc, cod, pos);
                sc.pop(tm_doms.len());
                let (ca, ct) = res?;
                Ok((Term::Arrow { doms: ast_doms, cod: Box::new(ca) }, wrap_pi(&tm_doms, ct)))
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
                let is_pi = matches!(t, GenTerm::Forall { .. });
                let mut ast_bs = Vec::with_capacity(binders.len());
                let mut tm_ds = Vec::with_capacity(binders.len());
                for b in binders {
                    let (ta, tt) = self.lower_term(univs, self_ind, sc, &b.ty, pos)?;
                    sc.push(&b.name, tt.clone());
                    ast_bs.push(Binder { name: b.name.clone(), ty: ta });
                    tm_ds.push(tt);
                }
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(tm_ds.len());
                let (ba, bt) = res?;
                if is_pi {
                    Ok((Term::Forall { binders: ast_bs, body: Box::new(ba) }, wrap_pi(&tm_ds, bt)))
                } else {
                    Ok((Term::Fun { binders: ast_bs, body: Box::new(ba) }, wrap_lam(&tm_ds, bt)))
                }
            }
            GenTerm::App { head, args } => {
                let (ha, mut ht) = self.lower_term(univs, self_ind, sc, head, pos)?;
                let mut ast_args = Vec::with_capacity(args.len());
                for a in args {
                    let (aa, at) = self.lower_term(univs, self_ind, sc, a, pos)?;
                    ht = app(ht, at);
                    ast_args.push(aa);
                }
                Ok((Term::App { head: Box::new(ha), args: ast_args }, ht))
            }
            GenTerm::Let { name, ty, val, body } => {
                let (ta, tt) = self.lower_term(univs, self_ind, sc, ty, pos)?;
                let (va, vt) = self.lower_term(univs, self_ind, sc, val, pos)?;
                sc.push_let(name, tt.clone(), vt.clone());
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(1);
                let (ba, bt) = res?;
                Ok((
                    Term::Let {
                        name: name.clone(),
                        ty: Box::new(ta),
                        val: Box::new(va),
                        body: Box::new(ba),
                    },
                    mk(Tm::Let(tt, vt, bt)),
                ))
            }
            GenTerm::Fix { name, ty, body } => {
                let (ta, tt) = self.lower_term(univs, self_ind, sc, ty, pos)?;
                sc.push(name, tt.clone());
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(1);
                let (ba, bt) = res?;
                Ok((
                    Term::Fix { name: name.clone(), ty: Box::new(ta), body: Box::new(ba) },
                    mk(Tm::Fix(tt, bt)),
                ))
            }
            GenTerm::Match { scrutinee, motive, arms } => {
                let (sa, s_tm) = self.lower_term(univs, self_ind, sc, scrutinee, pos)?;
                let (ma, m_tm) = self.lower_term(univs, self_ind, sc, motive, pos)?;
                let sty = self
                    .sem
                    .infer(&mut sc.ctx, &s_tm, 0)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let w = self
                    .sem
                    .whnf(&sc.ctx, &sty)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let (h, sargs) = spine(&w);
                let Tm::Const(g, ls) = &*h else {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象非归纳类型"));
                };
                let (g, ls) = (*g, ls.clone());
                let info = self
                    .sem
                    .ind(g)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let (p, m) = (info.params, info.indices);
                let params_tm = sargs[..p.min(sargs.len())].to_vec();
                let idx_tm = sargs[p.min(sargs.len())..].to_vec();

                let mut ast_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                        return Err(GeneralError::new(
                            "E-GEN-MATCH",
                            pos,
                            format!("「{}」不是构造子", arm.ctor),
                        ));
                    };
                    if cg != g {
                        return Err(GeneralError::new(
                            "E-GEN-MATCH",
                            pos,
                            format!("「{}」不是被析归纳类型的构造子", arm.ctor),
                        ));
                    }
                    let cs = &info.ctors[ci as usize];
                    let nf = cs.fields;
                    let mut cur = self
                        .sem
                        .ctor_type(g, ci, &ls)
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    for pa in &params_tm {
                        let cw = self
                            .sem
                            .whnf(&sc.ctx, &cur)
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                        let Tm::Pi(_, b) = &*cw else { break };
                        cur = crate::tm::inst(b, pa, self.sem.steps())
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    }
                    let mut doms = Vec::with_capacity(arm.binders.len());
                    for f in 0..nf {
                        let cw = self
                            .sem
                            .whnf(&sc.ctx, &cur)
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                        let Tm::Pi(a, b) = &*cw else { break };
                        doms.push(a.clone());
                        if let Some(bn) = arm.binders.get(f) {
                            sc.push(bn, a.clone());
                        }
                        cur = b.clone();
                    }
                    for (r, &(j, k)) in cs.rec.iter().enumerate() {
                        let lift = (nf - j + r) as u32;
                        let fty = shift(&doms[j], lift, 0, 0, self.sem.steps())
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                        let (bdoms, idx) = self
                            .sem
                            .field_telescope(&mut sc.ctx, &fty, k, p)
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                        let k32 = k as u32;
                        let mut target = shift(&m_tm, (nf + r) as u32 + k32, 0, 0, self.sem.steps())
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                        target = apps(target, &idx);
                        let mut fb = mk(Tm::Var((nf - 1 - j + r) as u32 + k32));
                        for b in 0..k32 {
                            fb = app(fb, mk(Tm::Var(k32 - 1 - b)));
                        }
                        let ih = wrap_pi(&bdoms, app(target, fb));
                        doms.push(ih.clone());
                        if let Some(bn) = arm.binders.get(nf + r) {
                            sc.push(bn, ih);
                        }
                    }
                    let res = self.lower_term(univs, self_ind, sc, &arm.body, pos);
                    sc.pop(doms.len());
                    let (ba, _) = res?;
                    ast_arms.push(Arm {
                        ctor: arm.ctor.clone(),
                        binders: arm.binders.clone(),
                        body: ba,
                    });
                }
                // Compute resulting type `motive indices scrutinee` for Sem tracking.
                let mut res_args = idx_tm;
                res_args.push(s_tm.clone());
                let res_tm = apps(m_tm.clone(), &res_args);
                // Note: `elaborate_unit` compiles `Term::Match` into the exact recursor term!
                let _ = m;
                Ok((
                    Term::Match { scrutinee: Box::new(sa), motive: Box::new(ma), arms: ast_arms },
                    // For subsequent `Sem::infer`, return a term whose type is `motive indices scrutinee`
                    // (specifically a Fix placeholder only used for type inference if nested inside another `省型`).
                    mk(Tm::Fix(res_tm, mk(Tm::Var(0)))),
                ))
            }
            GenTerm::InferType(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty = self
                    .sem
                    .infer(&mut sc.ctx, &tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省型推断失败: {m}")))?;
                let ast = self.tm_to_ast(&ty, &sc.names, univs, pos)?;
                Ok((ast, ty))
            }
            GenTerm::InferCtx(ty_expr) => {
                let (_, want_ty) = self.lower_term(univs, self_ind, sc, ty_expr, pos)?;
                let want_whnf = self
                    .sem
                    .whnf(&sc.ctx, &want_ty)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                let mut matches = Vec::new();
                for (rev_i, (name, entry)) in sc.names.iter().zip(&sc.ctx).rev().enumerate() {
                    if name.is_empty() {
                        continue;
                    }
                    let lifted = shift(&entry.ty, rev_i as u32 + 1, 0, 0, self.sem.steps())
                        .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                    let lw = self
                        .sem
                        .whnf(&sc.ctx, &lifted)
                        .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                    if lw == want_whnf {
                        matches.push((name.clone(), rev_i as u32));
                    }
                }
                match matches.len() {
                    1 => {
                        let (name, idx) = matches.pop().unwrap();
                        Ok((Term::Ident(name), mk(Tm::Var(idx))))
                    }
                    0 => Err(GeneralError::new("E-GEN-OMIT", pos, "省境：上下文中无此类型的绑定变量")),
                    _ => Err(GeneralError::new(
                        "E-GEN-AMBIGUOUS",
                        pos,
                        format!(
                            "规则 A1 拒收省境歧义：上下文中有多个匹配该类型的变量（{} 与 {}）",
                            matches[0].0, matches[1].0
                        ),
                    )),
                }
            }
            GenTerm::EqChain { start, steps } => {
                // Lower `起 e0 = e1 由 pf1 = e2 由 pf2 ... 止` to nested `(@ 同传 u) T e0 e_{k-1} e_k acc pf_k`.
                let (e0_ast, e0_tm) = self.lower_term(univs, self_ind, sc, start, pos)?;
                let ty_tm = self
                    .sem
                    .infer(&mut sc.ctx, &e0_tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-EQCHAIN", pos, format!("步证起点类型推断失败: {m}")))?;
                let sort_lvl = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty_tm)
                    .map_err(|m| GeneralError::new("E-GEN-EQCHAIN", pos, format!("步证宇宙阶推断失败: {m}")))?;
                let ty_ast = self.tm_to_ast(&ty_tm, &sc.names, univs, pos)?;
                let lvl_ast = level_to_ast(&sort_lvl, univs)
                    .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;

                let mut prev_ast = e0_ast.clone();
                let mut acc_ast: Option<Term> = None;
                let mut acc_tm: Option<T> = None;

                for st in steps {
                    let (rhs_ast, rhs_tm) = self.lower_term(univs, self_ind, sc, &st.rhs, pos)?;
                    let (pf_ast, pf_tm) = self.lower_term(univs, self_ind, sc, &st.justification, pos)?;
                    match acc_ast {
                        None => {
                            acc_ast = Some(pf_ast);
                            acc_tm = Some(pf_tm);
                        }
                        Some(prev_pf_ast) => {
                            let trans_head = Term::Inst {
                                name: String::from("同传"),
                                levels: vec![lvl_ast.clone()],
                            };
                            let combined = Term::App {
                                head: Box::new(trans_head),
                                args: vec![
                                    ty_ast.clone(),
                                    e0_ast.clone(),
                                    prev_ast.clone(),
                                    rhs_ast.clone(),
                                    prev_pf_ast,
                                    pf_ast,
                                ],
                            };
                            let trans_tm = self.resolve("同传").ok_or_else(|| {
                                GeneralError::new("E-GEN-EQCHAIN", pos, "步证需要「同传」(eq_trans) 在作用域内")
                            })?;
                            let trans_head_tm = self.build_target("同传", trans_tm, Some(vec![sort_lvl.clone()]), pos)?;
                            let prev_e_tm = self.ast_to_tm(univs, self_ind, sc, &prev_ast)?;
                            let combined_tm = apps(
                                trans_head_tm,
                                &[
                                    ty_tm.clone(),
                                    e0_tm.clone(),
                                    prev_e_tm,
                                    rhs_tm,
                                    acc_tm.unwrap(),
                                    pf_tm,
                                ],
                            );
                            acc_ast = Some(combined);
                            acc_tm = Some(combined_tm);
                        }
                    }
                    prev_ast = rhs_ast;
                }
                Ok((acc_ast.unwrap(), acc_tm.unwrap()))
            }
            GenTerm::RuleCall { rule, args } => {
                let Some(def) = self.rules.get(rule) else {
                    return Err(GeneralError::new("E-GEN-RULE", pos, format!("未知推法「{}」", rule)));
                };
                if let Some(body) = &def.body {
                    if args.len() != def.params.len() {
                        return Err(GeneralError::new(
                            "E-GEN-RULE",
                            pos,
                            format!("推法「{}」需要 {} 个实参，实给 {} 个", rule, def.params.len(), args.len()),
                        ));
                    }
                    let mut env = BTreeMap::new();
                    for (p, a) in def.params.iter().zip(args) {
                        env.insert(p.clone(), a.clone());
                    }
                    let expanded = instantiate_template(body, &env);
                    self.lower_term(univs, self_ind, sc, &expanded, pos)
                } else {
                    // Direct application of the backing kernel theorem.
                    let head = GenTerm::Ident(def.theorem.clone());
                    let call = if args.is_empty() {
                        head
                    } else {
                        GenTerm::App { head: Box::new(head), args: args.clone() }
                    };
                    self.lower_term(univs, self_ind, sc, &call, pos)
                }
            }
        }
    }

    fn ast_to_tm(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &Term,
    ) -> R<T> {
        match t {
            Term::Prop => Ok(mk(Tm::Sort(Level::Zero))),
            Term::Type(l) => Ok(mk(Tm::Sort(Level::succ(self.eval_level_ast(univs, l, 0)?)))),
            Term::Sort(l) => Ok(mk(Tm::Sort(self.eval_level_ast(univs, l, 0)?))),
            Term::Ident(n) => self.lower_ident(univs, self_ind, sc, n, 0),
            Term::Inst { name, levels } => {
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok(mk(Tm::SelfInd));
                }
                let lvs = levels
                    .iter()
                    .map(|l| self.eval_level_ast(univs, l, 0))
                    .collect::<R<Vec<_>>>()?;
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", 0, format!("未绑定名称「{}」", name)));
                };
                self.build_target(name, tg, Some(lvs), 0)
            }
            Term::Arrow { doms, cod } => {
                let mut ds = Vec::with_capacity(doms.len());
                for d in doms {
                    let dt = self.ast_to_tm(univs, self_ind, sc, d)?;
                    sc.push("", dt.clone());
                    ds.push(dt);
                }
                let c = self.ast_to_tm(univs, self_ind, sc, cod);
                sc.pop(ds.len());
                Ok(wrap_pi(&ds, c?))
            }
            Term::Forall { binders, body } | Term::Fun { binders, body } => {
                let is_pi = matches!(t, Term::Forall { .. });
                let mut ds = Vec::with_capacity(binders.len());
                for b in binders {
                    let dt = self.ast_to_tm(univs, self_ind, sc, &b.ty)?;
                    sc.push(&b.name, dt.clone());
                    ds.push(dt);
                }
                let b = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(ds.len());
                Ok(if is_pi { wrap_pi(&ds, b?) } else { wrap_lam(&ds, b?) })
            }
            Term::App { head, args } => {
                let mut f = self.ast_to_tm(univs, self_ind, sc, head)?;
                for a in args {
                    let x = self.ast_to_tm(univs, self_ind, sc, a)?;
                    f = app(f, x);
                }
                Ok(f)
            }
            Term::Let { name, ty, val, body } => {
                let tt = self.ast_to_tm(univs, self_ind, sc, ty)?;
                let vt = self.ast_to_tm(univs, self_ind, sc, val)?;
                sc.push_let(name, tt.clone(), vt.clone());
                let bt = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(1);
                Ok(mk(Tm::Let(tt, vt, bt?)))
            }
            Term::Fix { name, ty, body } => {
                let tt = self.ast_to_tm(univs, self_ind, sc, ty)?;
                sc.push(name, tt.clone());
                let bt = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(1);
                Ok(mk(Tm::Fix(tt, bt?)))
            }
            Term::Match { .. } => Ok(mk(Tm::Sort(Level::Zero))),
        }
    }

    /// Convert a kernel `T` back into a surface `Term` (supporting both external
    /// committed items and current-chapter local items).
    fn tm_to_ast(&mut self, t: &T, names: &[String], univs: &[String], pos: usize) -> R<Term> {
        let mut scope = names.to_vec();
        let mut steps = 0u64;
        self.tm_to_ast_d(t, &mut scope, univs, 0, &mut steps, pos)
    }

    fn resolve_gref_name(&self, g: GRef, ctor: Option<u16>, is_rec: bool, pos: usize) -> R<String> {
        let inames = match g {
            GRef::Local(i) => self
                .local_items
                .get(i as usize)
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("本篇项 {} 缺失", i)))?,
            GRef::Ext(face, i) => self
                .table
                .item_names(face, ItemIdx(i))
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("外部项 {} 缺失", i)))?,
        };
        if is_rec {
            inames
                .rec
                .as_ref()
                .map(|r| r.zh.clone())
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, "缺少归名"))
        } else if let Some(c) = ctor {
            inames
                .ctors
                .get(c as usize)
                .map(|cn| cn.name.zh.clone())
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, "构造子名缺失"))
        } else {
            Ok(inames.name.zh.clone())
        }
    }

    fn tm_to_ast_d(
        &mut self,
        t: &T,
        names: &mut Vec<String>,
        univs: &[String],
        d: u32,
        steps: &mut u64,
        pos: usize,
    ) -> R<Term> {
        let d = deeper(d).map_err(|m| GeneralError::new("E-GEN-DEPTH", pos, m))?;
        tick(steps).map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
        let ref_ast = |name: String, ls: &[Level]| -> R<Term> {
            if ls.is_empty() {
                Ok(Term::Ident(name))
            } else {
                let levels = ls
                    .iter()
                    .map(|l| level_to_ast(l, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg)))
                    .collect::<R<Vec<_>>>()?;
                Ok(Term::Inst { name, levels })
            }
        };
        Ok(match &**t {
            Tm::Sort(Level::Zero) => Term::Prop,
            Tm::Sort(Level::Succ(inner)) => Term::Type(
                level_to_ast(inner, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?,
            ),
            Tm::Sort(l) => Term::Sort(
                level_to_ast(l, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?,
            ),
            Tm::Var(i) => {
                let idx = names
                    .len()
                    .checked_sub(*i as usize + 1)
                    .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("变量索引 {} 越界", i)))?;
                Term::Ident(names[idx].clone())
            }
            Tm::Const(g, ls) => ref_ast(self.resolve_gref_name(*g, None, false, pos)?, ls)?,
            Tm::Ctor(g, c, ls) => ref_ast(self.resolve_gref_name(*g, Some(*c), false, pos)?, ls)?,
            Tm::Rec(g, ls) => ref_ast(self.resolve_gref_name(*g, None, true, pos)?, ls)?,
            Tm::SelfInd => return Err(GeneralError::new("E-GEN-OMIT", pos, "SelfInd 不可导出")),
            Tm::App(..) => {
                let (h, args) = spine(t);
                let head = Box::new(self.tm_to_ast_d(&h, names, univs, d, steps, pos)?);
                let args = args
                    .iter()
                    .map(|a| self.tm_to_ast_d(a, names, univs, d, steps, pos))
                    .collect::<R<Vec<_>>>()?;
                Term::App { head, args }
            }
            Tm::Pi(a, b) => {
                let dom = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let dep = has_var(b, 0, 0, steps).map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                if dep {
                    let bn = fresh_local_ident(names);
                    names.push(bn.clone());
                    let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                    names.pop();
                    Term::Forall { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
                } else {
                    names.push(String::new());
                    let cod = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                    names.pop();
                    Term::Arrow { doms: vec![dom], cod: Box::new(cod?) }
                }
            }
            Tm::Lam(a, b) => {
                let dom = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let bn = fresh_local_ident(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                names.pop();
                Term::Fun { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
            }
            Tm::Let(a, v, b) => {
                let ty = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let val = self.tm_to_ast_d(v, names, univs, d, steps, pos)?;
                let bn = fresh_local_ident(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                names.pop();
                Term::Let { name: bn, ty: Box::new(ty), val: Box::new(val), body: Box::new(body?) }
            }
            Tm::Fix(a, b) => {
                let ty = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let bn = fresh_local_ident(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                names.pop();
                Term::Fix { name: bn, ty: Box::new(ty), body: Box::new(body?) }
            }
        })
    }
}

fn fresh_local_ident(names: &[String]) -> String {
    let mut k = 0u32;
    loop {
        let cand = format!("_x{k}");
        if !names.iter().any(|n| n == &cand) {
            return cand;
        }
        k += 1;
    }
}

pub(crate) fn hex_32(bytes: &[u8; 32]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 15) as usize] as char);
    }
    out
}

pub(crate) fn fmt_ast_term(t: &Term) -> String {
    match t {
        Term::Prop => String::from("Prop"),
        Term::Type(l) => format!("(Type {:?})", l),
        Term::Sort(l) => format!("(Sort {:?})", l),
        Term::Ident(s) => s.clone(),
        Term::Inst { name, levels } => format!("(@ {} {:?})", name, levels),
        Term::Arrow { doms, cod } => {
            let mut ps: Vec<String> = doms.iter().map(fmt_ast_term).collect();
            ps.push(fmt_ast_term(cod));
            format!("({})", ps.join(" → "))
        }
        Term::Forall { binders, body } => {
            let bs: Vec<String> = binders.iter().map(|b| format!("({}:{})", b.name, fmt_ast_term(&b.ty))).collect();
            format!("(∀ {}, {})", bs.join(" "), fmt_ast_term(body))
        }
        Term::Fun { binders, body } => {
            let bs: Vec<String> = binders.iter().map(|b| format!("({}:{})", b.name, fmt_ast_term(&b.ty))).collect();
            format!("(λ {} => {})", bs.join(" "), fmt_ast_term(body))
        }
        Term::App { head, args } => {
            let mut ps = vec![fmt_ast_term(head)];
            ps.extend(args.iter().map(fmt_ast_term));
            format!("({})", ps.join(" "))
        }
        Term::Let { name, ty, val, body } => {
            format!("(let {}:{} := {} in {})", name, fmt_ast_term(ty), fmt_ast_term(val), fmt_ast_term(body))
        }
        Term::Match { scrutinee, .. } => format!("(match {} ...)", fmt_ast_term(scrutinee)),
        Term::Fix { name, .. } => format!("(fix {} ...)", name),
    }
}

/// Evaluate whether two admitted items `name_a` and `name_b` in `session` are:
/// - definitionally equal everywhere (kernel `Eq.refl`),
/// - witnessed divergent on one of `sample_arg_lists`, or
/// - agreed on all tested sample inputs only (not definitionally equal everywhere).
pub(crate) fn probe_definition_equivalence(
    session: &GeneralSession,
    name_a: &str,
    name_b: &str,
    sample_arg_lists: &[Vec<&str>],
) -> R<super::bundle::DefinitionComparison> {
    let mut l = Lowerer::new(session.store().view(), session.table(), session.derived_rules());
    let sig_a = l.resolve_item_sig(name_a, 0)?;
    let _sig_b = l.resolve_item_sig(name_b, 0)?;

    // Build universally quantified parameters matching `name_a`'s signature.
    let univs: Vec<String> = Vec::new();
    let mut sc = LowerScope::default();
    let mut params = Vec::new();
    let mut cur = sig_a;
    let mut k = 0usize;
    while let Tm::Pi(dom, cod) = &*cur {
        let pname = format!("cmp_x{k}");
        let dom_ast = l.tm_to_ast(dom, &sc.names, &univs, 0)?;
        sc.push(&pname, dom.clone());
        params.push(Binder { name: pname, ty: dom_ast });
        cur = cod.clone();
        k += 1;
    }

    let call_args: Vec<Term> = params.iter().map(|p| Term::Ident(p.name.clone())).collect();
    let lhs = if call_args.is_empty() {
        Term::Ident(String::from(name_a))
    } else {
        Term::App { head: Box::new(Term::Ident(String::from(name_a))), args: call_args.clone() }
    };
    let rhs = if call_args.is_empty() {
        Term::Ident(String::from(name_b))
    } else {
        Term::App { head: Box::new(Term::Ident(String::from(name_b))), args: call_args }
    };
    let lhs_tm = l.ast_to_tm(&univs, None, &mut sc, &lhs)?;
    let ret_ty_tm = l
        .sem
        .infer(&mut sc.ctx, &lhs_tm, 0)
        .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
    let ret_lvl = l
        .sem
        .sort_of(&mut sc.ctx, &ret_ty_tm)
        .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
    let ret_ty_ast = l.tm_to_ast(&ret_ty_tm, &sc.names, &univs, 0)?;
    let ret_lvl_ast = level_to_ast(&ret_lvl, &univs)
        .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e.msg))?;

    // 0. Verify both `name_a` and `name_b` actually type-check at the shared signature!
    if !session.kernel_def_eq_probe(&[], &univs, &params, &ret_lvl_ast, &ret_ty_ast, &lhs, &lhs)
        || !session.kernel_def_eq_probe(&[], &univs, &params, &ret_lvl_ast, &ret_ty_ast, &rhs, &rhs)
    {
        return Err(GeneralError::new(
            "E-GEN-CMP",
            0,
            format!("待比较的两项「{}」与「{}」签名类型不相容", name_a, name_b),
        ));
    }

    // 1. Check universal definitional equality via real `WenLiLaw` `Eq.refl` probe!
    if session.kernel_def_eq_probe(&[], &univs, &params, &ret_lvl_ast, &ret_ty_ast, &lhs, &rhs) {
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::DefinitionallyEquivalent,
        });
    }

    // 2. Test concrete sample inputs:
    //    - Reject ill-typed samples with `Err(E-GEN-CMP)` (never conflate type errors with divergence!)
    //    - Only report `WitnessedDivergence` when WHNF separates distinct constructors;
    //      otherwise report `Unresolved` (preserving 定/悖/未 epistemic discipline).
    let mut tested = 0usize;
    let mut unresolved: Option<(String, String, String)> = None;
    for sample in sample_arg_lists {
        if sample.len() != params.len() {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("样例参数个数不符：需要 {} 个，实给 {} 个", params.len(), sample.len()),
            ));
        }
        let mut s_args = Vec::with_capacity(sample.len());
        let mut s_labels = Vec::with_capacity(sample.len());
        for &arg_src in sample {
            s_labels.push(String::from(arg_src));
            // Parse each sample argument using the session's active notations & precedence!
            let stmt_src = format!("定义 __sample_arg : 理境 := {}。", arg_src);
            let parsed = parse_statement(&stmt_src, 0, session.notations(), session.prec(), &session.known_words)?;
            let Stmt::Def { value: Some(gt), .. } = parsed else {
                return Err(GeneralError::new("E-GEN-CMP", 0, "样例参数解析失败"));
            };
            let mut empty_sc = LowerScope::default();
            let (ast, _) = l.lower_term(&univs, None, &mut empty_sc, &gt, 0)?;
            s_args.push(ast);
        }
        let s_lhs = if s_args.is_empty() {
            Term::Ident(String::from(name_a))
        } else {
            Term::App { head: Box::new(Term::Ident(String::from(name_a))), args: s_args.clone() }
        };
        let s_rhs = if s_args.is_empty() {
            Term::Ident(String::from(name_b))
        } else {
            Term::App { head: Box::new(Term::Ident(String::from(name_b))), args: s_args }
        };
        let mut empty_sc = LowerScope::default();
        let sl_tm = l.ast_to_tm(&univs, None, &mut empty_sc, &s_lhs)?;
        let sr_tm = l.ast_to_tm(&univs, None, &mut empty_sc, &s_rhs)?;
        let sty = l
            .sem
            .infer(&mut empty_sc.ctx, &sl_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
        let slvl = l
            .sem
            .sort_of(&mut empty_sc.ctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
        let sty_ast = l.tm_to_ast(&sty, &empty_sc.names, &univs, 0)?;
        let slvl_ast = level_to_ast(&slvl, &univs)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e.msg))?;

        // Validate that BOTH applications are individually well-typed in `WenLiLaw`!
        let lhs_ok = session.kernel_def_eq_probe(&[], &univs, &[], &slvl_ast, &sty_ast, &s_lhs, &s_lhs);
        let rhs_ok = session.kernel_def_eq_probe(&[], &univs, &[], &slvl_ast, &sty_ast, &s_rhs, &s_rhs);
        if !lhs_ok || !rhs_ok {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("样例 ({}) 类型不合法，无法送入内核比较", s_labels.join(", ")),
            ));
        }

        let agrees = session.kernel_def_eq_probe(&[], &univs, &[], &slvl_ast, &sty_ast, &s_lhs, &s_rhs);
        if !agrees {
            let l_nf = l
                .sem
                .whnf(&empty_sc.ctx, &sl_tm)
                .and_then(|w| l.tm_to_ast(&w, &empty_sc.names, &univs, 0).map_err(|e| e.msg))
                .map(|a| fmt_ast_term(&a))
                .unwrap_or_else(|_| fmt_ast_term(&s_lhs));
            let r_nf = l
                .sem
                .whnf(&empty_sc.ctx, &sr_tm)
                .and_then(|w| l.tm_to_ast(&w, &empty_sc.names, &univs, 0).map_err(|e| e.msg))
                .map(|a| fmt_ast_term(&a))
                .unwrap_or_else(|_| fmt_ast_term(&s_rhs));
            if ctors_definitely_distinct(&mut l.sem, &empty_sc.ctx, &sl_tm, &sr_tm, 0) {
                return Ok(super::bundle::DefinitionComparison {
                    name_a: String::from(name_a),
                    name_b: String::from(name_b),
                    verdict: super::bundle::EquivalenceVerdict::WitnessedDivergence {
                        witness: s_labels.join(", "),
                        lhs_whnf: l_nf,
                        rhs_whnf: r_nf,
                    },
                });
            }
            if unresolved.is_none() {
                unresolved = Some((s_labels.join(", "), l_nf, r_nf));
            }
            continue;
        }
        tested += 1;
    }

    if let Some((sample, lhs_whnf, rhs_whnf)) = unresolved {
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::Unresolved {
                sample,
                lhs_whnf,
                rhs_whnf,
            },
        });
    }

    Ok(super::bundle::DefinitionComparison {
        name_a: String::from(name_a),
        name_b: String::from(name_b),
        verdict: super::bundle::EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: tested },
    })
}

/// Recursively check whether two closed terms reduce via WHNF to distinct
/// constructors of the same inductive type (genuine constructive separation).
fn ctors_definitely_distinct(
    sem: &mut Sem<'_>,
    ctx: &[Entry],
    a: &T,
    b: &T,
    depth: u32,
) -> bool {
    if depth >= 64 {
        return false;
    }
    let (Ok(wa), Ok(wb)) = (sem.whnf(ctx, a), sem.whnf(ctx, b)) else {
        return false;
    };
    let (ha, args_a) = spine(&wa);
    let (hb, args_b) = spine(&wb);
    match (&*ha, &*hb) {
        (Tm::Ctor(g1, c1, _), Tm::Ctor(g2, c2, _)) if g1 == g2 => {
            if c1 != c2 {
                return true;
            }
            if args_a.len() == args_b.len() {
                return args_a
                    .iter()
                    .zip(&args_b)
                    .any(|(x, y)| ctors_definitely_distinct(sem, ctx, x, y, depth + 1));
            }
            false
        }
        _ => false,
    }
}

fn term_contains_match(t: &Term) -> bool {
    match t {
        Term::Match { .. } => true,
        Term::Arrow { doms, cod } => doms.iter().any(term_contains_match) || term_contains_match(cod),
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            binders.iter().any(|b| term_contains_match(&b.ty)) || term_contains_match(body)
        }
        Term::App { head, args } => term_contains_match(head) || args.iter().any(term_contains_match),
        Term::Let { ty, val, body, .. } => {
            term_contains_match(ty) || term_contains_match(val) || term_contains_match(body)
        }
        Term::Fix { ty, body, .. } => term_contains_match(ty) || term_contains_match(body),
        Term::Prop | Term::Type(_) | Term::Sort(_) | Term::Ident(_) | Term::Inst { .. } => false,
    }
}

fn collect_term_refs(t: &GenTerm, out: &mut BTreeSet<String>) {
    match t {
        GenTerm::Ident(s) => {
            out.insert(s.clone());
        }
        GenTerm::Inst { name, levels } => {
            out.insert(name.clone());
            for l in levels {
                collect_level_refs(l, out);
            }
        }
        GenTerm::Type(l) | GenTerm::Sort(l) => collect_level_refs(l, out),
        GenTerm::Arrow { doms, cod } => {
            for d in doms {
                collect_term_refs(d, out);
            }
            collect_term_refs(cod, out);
        }
        GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
            for b in binders {
                collect_term_refs(&b.ty, out);
            }
            collect_term_refs(body, out);
        }
        GenTerm::App { head, args } => {
            collect_term_refs(head, out);
            for a in args {
                collect_term_refs(a, out);
            }
        }
        GenTerm::Let { ty, val, body, .. } => {
            collect_term_refs(ty, out);
            collect_term_refs(val, out);
            collect_term_refs(body, out);
        }
        GenTerm::Match { scrutinee, motive, arms } => {
            collect_term_refs(scrutinee, out);
            collect_term_refs(motive, out);
            for arm in arms {
                collect_term_refs(&arm.body, out);
            }
        }
        GenTerm::Fix { ty, body, .. } => {
            collect_term_refs(ty, out);
            collect_term_refs(body, out);
        }
        GenTerm::InferType(e) | GenTerm::InferCtx(e) => collect_term_refs(e, out),
        GenTerm::EqChain { start, steps } => {
            collect_term_refs(start, out);
            for st in steps {
                collect_term_refs(&st.rhs, out);
                collect_term_refs(&st.justification, out);
            }
        }
        GenTerm::RuleCall { args, .. } => {
            for a in args {
                collect_term_refs(a, out);
            }
        }
        GenTerm::Prop | GenTerm::Slot(_) => {}
    }
}

fn collect_level_refs(l: &GenLevel, out: &mut BTreeSet<String>) {
    match l {
        GenLevel::Concrete(_) => {}
        GenLevel::Succ(a) => collect_level_refs(a, out),
        GenLevel::Max(a, b) | GenLevel::IMax(a, b) => {
            collect_level_refs(a, out);
            collect_level_refs(b, out);
        }
        GenLevel::InferOf(e) | GenLevel::InferSortOf(e) => collect_term_refs(e, out),
    }
}

/// Silence unused import lint when `inst_univ`/`DNode` are used only via sibling modules.
const _: fn() = || {
    let _ = (inst_univ, core::mem::size_of::<DNode>());
};
