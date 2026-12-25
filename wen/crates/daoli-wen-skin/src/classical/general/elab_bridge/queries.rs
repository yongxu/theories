//! Kernel-checked reading interrogation (`问读`), definitional equality and
//! admission probes, and fill-back verification (`回填核对`).

use super::*;

impl GeneralSession {
    // ------------------------------------------------------------ 问读 (kernel-checked groupings)

    pub(super) fn evaluate_ask_readings(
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
            let name = sc.push(&b.name, ty_tm);
            ast_params.push(Binder { name, ty: ty_ast });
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
                .map_err(|e| GeneralError::new("E-GEN-ASK", pos, e))?;
            lowered.push((display, term_ast, ty_ast, lvl_ast));
        }

        l.finished(pos)?;

        // Partition ALL groupings into kernel definitional equivalence classes via `WenLiLaw` `Eq.refl`!
        let mut class_reps: Vec<(Term, Term, LevelAst)> = Vec::new();
        let mut class_members: Vec<Vec<usize>> = Vec::new();
        let mut entries = Vec::with_capacity(lowered.len());

        for (idx, (display, term_ast, ty_ast, lvl_ast)) in lowered.iter().enumerate() {
            let mut assigned = None;
            for (cid, (rep_term, rep_ty, rep_lvl)) in class_reps.iter().enumerate() {
                let same = self.kernel_def_eq_probe(
                    prior_decls,
                    univs,
                    &ast_params,
                    rep_lvl,
                    rep_ty,
                    rep_term,
                    term_ast,
                );
                if same.map_err(|e| GeneralError::new("E-GEN-ASK", pos, e))? {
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
    /// An error means a limit stopped the check, so nothing was decided.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn kernel_def_eq_probe(
        &self,
        prior_decls: &[DeclAst],
        univs: &[String],
        params: &[Binder],
        lvl: &LevelAst,
        ty: &Term,
        lhs: &Term,
        rhs: &Term,
    ) -> Result<bool, String> {
        let eq_ty = Term::App {
            head: Box::new(Term::Inst { name: String::from("同"), levels: vec![lvl.clone()] }),
            args: vec![ty.clone(), lhs.clone(), rhs.clone()],
        };
        let refl = Term::App {
            head: Box::new(Term::Inst { name: String::from("同反"), levels: vec![lvl.clone()] }),
            args: vec![ty.clone(), lhs.clone()],
        };
        let probe = DeclAst {
            reach: Reach::In,
            role: Role::Lv,
            body: BodyKind::Hidden,
            name: DualName::new("@问读核", "@ask_probe"),
            rec_name: None,
            univs: univs.to_vec(),
            walls: vec![WallTag::Li],
            params: params.to_vec(),
            ty: eq_ty,
            ctors: Vec::new(),
            value: Some(refl),
        };
        match self.kernel_judges(prior_decls, probe) {
            Ok(()) => Ok(true),
            Err(refusal) if refusal.undecided => Err(refusal.says()),
            Err(_) => Ok(false),
        }
    }

    /// Does the kernel take `decl` after `prior_decls`? Nothing is kept.
    ///
    /// If a limit stopped it, nothing was decided, and `undecided` keeps that until the
    /// statement at hand is refused for it, whatever the caller makes of the error.
    pub(super) fn kernel_admits(&self, prior_decls: &[DeclAst], decl: DeclAst) -> Result<(), String> {
        self.kernel_judges(prior_decls, decl).map_err(|refusal| {
            let undecided = refusal.undecided;
            let why = refusal.says();
            if undecided {
                *self.undecided.borrow_mut() = Some(why.clone());
            }
            why
        })
    }

    pub(super) fn kernel_judges(&self, prior_decls: &[DeclAst], decl: DeclAst) -> Result<(), Refusal> {
        let mut decls = prior_decls.to_vec();
        decls.push(decl);
        let unit = UnitAst {
            id: String::from("__ASK_PROBE__"),
            zh_label: String::from("问读核"),
            en_label: String::from("AskProbe"),
            stratum: None,
            decls,
        };
        let elab = elaborate_unit(self.store.view(), &self.table, &unit).map_err(|e| Refusal {
            undecided: matches!(&e, SkinError::Elab { msg, .. } if stopped(msg)),
            why: format!("{e}"),
        })?;
        let mut fuel = Fuel::new(STEP_BUDGET);
        <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &self.store.view(), &elab.candidate, &mut fuel)
            .map(|_| ())
            .map_err(|e| Refusal {
                undecided: matches!(e.error, LiError::Budget(_) | LiError::DepthExceeded | LiError::LevelTooDeep),
                why: format!("{e:?}"),
            })
    }

    // ------------------------------------------------------------ 回填核对 (general kernel fill-back)

    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_fill_back(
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
        let (orig_univs, gen_univs) = l.resolve_fillback_univs(&orig_name, &gen_name, pos)?;
        let univs: Vec<String> = (0..orig_univs).map(|i| format!("u{i}")).collect();
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::new();

        if !extra_params.is_empty() {
            for b in &extra_params {
                let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
                let name = sc.push(&b.name, ty_tm);
                ast_params.push(Binder { name, ty: ty_ast });
            }
        } else {
            // Auto-extract parameters from `orig_name`'s declared signature!
            let orig_sig = l.resolve_item_sig(&orig_name, pos)?;
            let mut cur = orig_sig;
            while let Tm::Pi(dom, cod) = &*cur {
                let pname = own_var(&sc.names);
                let dom_ast = l.tm_to_ast(dom, &sc.names, &univs, pos)?;
                sc.enter(&pname, dom.clone(), None);
                ast_params.push(Binder { name: pname, ty: dom_ast });
                cur = cod.clone();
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
        for i in (0..ast_params.len() as u32).rev() {
            let (p_ast, p_tm) = (sc.at(i), mk(Tm::Var(i)));
            arg_asts.push(p_ast.clone());
            arg_tms.push(p_tm.clone());
            orig_call_args.push(p_ast);
            orig_call_tms.push(p_tm);
        }

        let lvl_params: Vec<LevelAst> = univs.iter().map(|u| LevelAst::Param(u.clone())).collect();
        let gen_head_ast = if gen_univs > 0 {
            Term::Inst { name: gen_name.clone(), levels: lvl_params.clone() }
        } else {
            Term::Ident(gen_name.clone())
        };
        let orig_head_ast = if orig_univs > 0 {
            Term::Inst { name: orig_name.clone(), levels: lvl_params.clone() }
        } else {
            Term::Ident(orig_name.clone())
        };

        let lhs_ast = if arg_asts.is_empty() {
            gen_head_ast.clone()
        } else {
            Term::App { head: Box::new(gen_head_ast), args: arg_asts }
        };
        let rhs_ast = if orig_call_args.is_empty() {
            orig_head_ast
        } else {
            Term::App { head: Box::new(orig_head_ast), args: orig_call_args }
        };

        let gen_tg = l.resolve(&gen_name).ok_or_else(|| {
            GeneralError::new("E-GEN-FILLBACK", pos, format!("未找到声明「{}」", gen_name))
        })?;
        let ls = (0..gen_univs).map(|i| Level::Param(i as u16)).collect();
        let gen_head_tm = l.build_target(&gen_name, gen_tg, Some(ls), pos)?;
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
            .map_err(|e| GeneralError::new("E-GEN-FILLBACK", pos, e))?;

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

        l.finished(pos)?;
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

}
