//! Cross-author and definition equivalence comparison: kernel-checked
//! `probe_definition_equivalence`, `run_compare_independent_authors`,
//! corpus renaming, and constructor disjointness checks.

use super::*;

/// Evaluate whether two admitted items `name_a` and `name_b` in `session` are:
/// - definitionally equal everywhere (kernel `Eq.refl`),
/// - propositionally equal everywhere (verified non-posited `proof_thm`),
/// - witnessed divergent on one of `sample_arg_lists` (at explicit or inferred concrete levels),
/// - unresolved (at an opaque/stuck/Prop sample or when no sample was given), or
/// - agreed on all tested sample inputs only (`tested_count >= 1`).
pub(crate) fn probe_definition_equivalence(
    session: &GeneralSession,
    name_a: &str,
    name_b: &str,
    proof_thm: Option<&str>,
    explicit_levels: Option<&[LevelAst]>,
    sample_arg_lists: &[Vec<&str>],
) -> R<super::bundle::DefinitionComparison> {
    let mut l = Lowerer::new(session.store().view(), session.table(), session.derived_rules(), session.implicits());
    let univ_a = l.resolve_item_univ_count(name_a, 0)?;
    let univ_b = l.resolve_item_univ_count(name_b, 0)?;
    if univ_a != univ_b {
        return Err(GeneralError::new(
            "E-GEN-CMP",
            0,
            format!(
                "待比较的两项「{}」与「{}」宇宙阶参数个数不匹配（{} vs {}）",
                name_a, name_b, univ_a, univ_b
            ),
        ));
    }
    let resolved_explicit_levels: Option<Vec<Level>> = if let Some(exp) = explicit_levels {
        if exp.len() != univ_a {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!(
                    "显式宇宙阶参数个数不匹配：需要 {} 个，实给 {} 个",
                    univ_a,
                    exp.len()
                ),
            ));
        }
        let mut out = Vec::with_capacity(exp.len());
        for lv in exp {
            let evaluated = l
                .eval_level_ast(&[], lv, 0)
                .map_err(|e| GeneralError::new("E-GEN-CMP", 0, format!("显式宇宙阶非法：{}", e.msg)))?;
            out.push(evaluated);
        }
        Some(out)
    } else {
        None
    };
    let univs: Vec<String> = (0..univ_a).map(|i| format!("u{i}")).collect();
    let lvl_params: Vec<LevelAst> = univs.iter().map(|u| LevelAst::Param(u.clone())).collect();
    let sig_a = l.resolve_item_sig(name_a, 0)?;

    // Build universally quantified parameters matching `name_a`'s signature.
    let mut sc = LowerScope::default();
    let mut params = Vec::new();
    let mut cur = sig_a;
    while let Tm::Pi(dom, cod) = &*cur {
        let pname = own_var(&sc.names);
        let dom_ast = l.tm_to_ast(dom, &sc.names, &univs, 0)?;
        sc.enter(&pname, dom.clone(), None);
        params.push(Binder { name: pname, ty: dom_ast });
        cur = cod.clone();
    }

    let head_a = if univ_a > 0 {
        Term::Inst { name: String::from(name_a), levels: lvl_params.clone() }
    } else {
        Term::Ident(String::from(name_a))
    };
    let head_b = if univ_b > 0 {
        Term::Inst { name: String::from(name_b), levels: lvl_params.clone() }
    } else {
        Term::Ident(String::from(name_b))
    };
    let call_args: Vec<Term> = params.iter().map(|p| Term::Ident(p.name.clone())).collect();
    let lhs = if call_args.is_empty() {
        head_a.clone()
    } else {
        Term::App { head: Box::new(head_a.clone()), args: call_args.clone() }
    };
    let rhs = if call_args.is_empty() {
        head_b.clone()
    } else {
        Term::App { head: Box::new(head_b.clone()), args: call_args.clone() }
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
        .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;

    // 0. Verify both `name_a` and `name_b` actually type-check at the shared signature!
    let undecided = |e: String| GeneralError::new("E-GEN-CMP", 0, e);
    let same = |x: &Term, y: &Term| {
        session.kernel_def_eq_probe(&[], &univs, &params, &ret_lvl_ast, &ret_ty_ast, x, y).map_err(undecided)
    };
    if !same(&lhs, &lhs)? || !same(&rhs, &rhs)?
    {
        return Err(GeneralError::new(
            "E-GEN-CMP",
            0,
            format!("待比较的两项「{}」与「{}」签名类型不相容", name_a, name_b),
        ));
    }

    // 1. Check universal definitional equality via real `WenLiLaw` `Eq.refl` probe!
    if same(&lhs, &rhs)? {
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::DefinitionallyEquivalent,
        });
    }

    // 1b. If caller supplied a propositional equivalence proof theorem, verify that it
    // is a genuine proved (transitively non-Posited) theorem proving `∀ params, lhs = rhs` in `WenLiLaw`.
    if let Some(thm_name) = proof_thm {
        if let Some((face, item_idx)) = session.table().item_by_name(thm_name) {
            if let Some(ax) = session.find_posited_in_store_cone(face, item_idx) {
                let msg = if ax == thm_name {
                    format!("等价证明「{}」系无证公设（立），不得用于证明两项等价", thm_name)
                } else {
                    format!(
                        "等价证明「{}」传递依赖于无证公设（立）「{}」，不得用于证明两项等价",
                        thm_name, ax
                    )
                };
                return Err(GeneralError::new("E-GEN-CMP", 0, msg));
            }
        }
        let thm_univs = l.resolve_item_univ_count(thm_name, 0).map_err(|_| {
            GeneralError::new("E-GEN-CMP", 0, format!("未找到等价证明定理「{}」", thm_name))
        })?;
        if thm_univs != univ_a {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!(
                    "等价证明「{}」的宇宙阶参数个数不匹配（需 {}，实为 {}）",
                    thm_name, univ_a, thm_univs
                ),
            ));
        }
        let thm_head = if thm_univs > 0 {
            Term::Inst { name: String::from(thm_name), levels: lvl_params.clone() }
        } else {
            Term::Ident(String::from(thm_name))
        };
        let thm_call = if call_args.is_empty() {
            thm_head
        } else {
            Term::App { head: Box::new(thm_head), args: call_args.clone() }
        };
        let eq_ty = Term::App {
            head: Box::new(Term::Inst { name: String::from("同"), levels: vec![ret_lvl_ast.clone()] }),
            args: vec![ret_ty_ast.clone(), lhs.clone(), rhs.clone()],
        };
        let probe_unit = UnitAst {
            id: String::from("__CMP_PROP_EQ__"),
            zh_label: String::from("辨同证"),
            en_label: String::from("CmpPropEq"),
            stratum: None,
            decls: vec![DeclAst {
                reach: Reach::In,
                role: Role::Lv,
                body: BodyKind::Hidden,
                name: DualName::new("@辨同核", "@cmp_prop_probe"),
                rec_name: None,
                univs: univs.clone(),
                walls: vec![WallTag::Li],
                params: params.clone(),
                ty: eq_ty,
                ctors: Vec::new(),
                value: Some(thm_call),
            }],
        };
        let elab = elaborate_unit(session.store().view(), session.table(), &probe_unit).map_err(|e| {
            GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("等价证明「{}」无法应用于待比较的两项: {e}", thm_name),
            )
        })?;
        let mut fuel = Fuel::new(STEP_BUDGET);
        <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &session.store().view(), &elab.candidate, &mut fuel)
            .map_err(|e| {
                GeneralError::new(
                    "E-GEN-CMP",
                    0,
                    format!("等价证明「{}」未通过内核核验: {:?}", thm_name, e),
                )
            })?;
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::PropositionallyEquivalent {
                proof_theorem: String::from(thm_name),
            },
        });
    }

    // 2. Test concrete sample inputs:
    //    - For universe-polymorphic definitions, use `explicit_levels` if supplied,
    //      otherwise infer concrete universe levels from sample arguments via
    //      `MetaCtx::fresh_level_meta` + `unify_tm`/`unify_level`.
    //    - Rule A1: on ambiguous `max` constraints or unconstrained universe params,
    //      fail loudly with `E-GEN-CMP` instructing `compare_definitions_at_levels`.
    //    - Reject ill-typed samples with `Err(E-GEN-CMP)` (never conflate type errors with divergence!).
    //    - Only report `WitnessedDivergence` when WHNF separates distinct non-`Prop` constructors
    //      at the SAME concrete levels; otherwise report `Unresolved` (preserving 定/悖/未 honesty).
    let mut tested = 0usize;
    let mut unresolved: Option<(String, String, String)> = None;
    let sample_univs: Vec<String> = Vec::new();
    let explicit_level_asts: Option<Vec<LevelAst>> = resolved_explicit_levels
        .as_ref()
        .map(|lvs| {
            lvs.iter()
                .map(|lv| level_to_ast(lv, &[]).map_err(|e| GeneralError::new("E-GEN-CMP", 0, e)))
                .collect::<R<Vec<_>>>()
        })
        .transpose()?;
    for sample in sample_arg_lists {
        if sample.len() != params.len() {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("样例参数个数不符：需要 {} 个，实给 {} 个", params.len(), sample.len()),
            ));
        }
        let mut parsed_args = Vec::with_capacity(sample.len());
        let mut s_labels = Vec::with_capacity(sample.len());
        for &arg_src in sample {
            s_labels.push(String::from(arg_src));
            // Parse each sample argument using the session's active notations & precedence!
            let stmt_src = format!("定义 __sample_arg : 理境 := {}。", arg_src);
            let parsed = parse_statement(&stmt_src, 0, session.notations(), session.prec(), &session.known_words)?;
            let Stmt::Def { value: Some(gt), .. } = parsed else {
                return Err(GeneralError::new("E-GEN-CMP", 0, "样例参数解析失败"));
            };
            parsed_args.push(gt);
        }
        let (resolved_level_asts, s_args) = if univ_a == 0 && resolved_explicit_levels.is_none() {
            let mut s_args = Vec::with_capacity(parsed_args.len());
            for gt in &parsed_args {
                let mut empty_sc = LowerScope::default();
                let (ast, _) = l.lower_term(&sample_univs, None, &mut empty_sc, gt, 0)?;
                s_args.push(ast);
            }
            (Vec::new(), s_args)
        } else {
            let mut mctx = MetaCtx::new();
            let univ_uls: Vec<ULevel> = match &resolved_explicit_levels {
                Some(concrete) => concrete.iter().map(ULevel::from_level).collect(),
                None => (0..univ_a).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect(),
            };
            let Some(tg_a) = l.resolve(name_a) else {
                return Err(GeneralError::new("E-GEN-CMP", 0, format!("未找到声明「{}」", name_a)));
            };
            let mut head_ty = l
                .target_sig_utm(tg_a, &univ_uls, 0)
                .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e.msg))?;
            let mut empty_sc = LowerScope::default();
            let mut arg_us = Vec::with_capacity(parsed_args.len());
            for gt in &parsed_args {
                let dom_cod = match l.whnf_utm(&mctx, &empty_sc, &head_ty, 0) {
                    Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                    _ => None,
                };
                let expected_dom = dom_cod.as_ref().map(|(d, _)| d);
                let a_u = l
                    .lower_term_bidir(&mut mctx, &[], None, &mut empty_sc, gt, expected_dom, 0)
                    .map_err(|e| map_sample_cmp_err(&s_labels, e.code, &e.msg))?;
                if let Some((ref dom, _)) = dom_cod {
                    let aty = l
                        .infer_utm(&mut mctx, &mut empty_sc, &a_u, 0)
                        .map_err(|e| map_sample_cmp_err(&s_labels, e.code, &e.msg))?;
                    mctx.unify_tm(&mut l.sem, &empty_sc.ctx, &aty, dom)
                        .map_err(|e| map_sample_cmp_err(&s_labels, e.code, &e.msg))?;
                    l.propagate_meta_sorts(&mut mctx, &empty_sc);
                }
                head_ty = dom_cod
                    .and_then(|(_, cod)| cod.inst(&a_u).ok())
                    .ok_or_else(|| {
                        GeneralError::new(
                            "E-GEN-CMP",
                            0,
                            format!("样例 ({}) 参数个数与签名不匹配", s_labels.join(", ")),
                        )
                    })?;
                arg_us.push(a_u);
            }
            l.finished(0)
                .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e.msg))?;

            let mut resolved_asts = Vec::with_capacity(univ_uls.len());
            for (i, u) in univ_uls.iter().enumerate() {
                let lv = mctx.zonk_level(u).map_err(|e| {
                    if e.code == "E-GEN-UNSOLVED-META" {
                        GeneralError::new(
                            "E-GEN-CMP",
                            0,
                            format!(
                                "样例 ({}) 未能唯一确定宇宙阶参数 {}；请改用 `compare_definitions_at_levels` 显式指定宇宙阶",
                                s_labels.join(", "),
                                univs[i]
                            ),
                        )
                    } else {
                        map_sample_cmp_err(&s_labels, e.code, &e.msg)
                    }
                })?;
                let lv_ast = level_to_ast(&lv, &[])
                    .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
                resolved_asts.push(lv_ast);
            }

            let mut s_args = Vec::with_capacity(arg_us.len());
            for a_u in &arg_us {
                let a_tm = mctx
                    .zonk_tm_at(a_u, 0)
                    .map_err(|e| map_sample_cmp_err(&s_labels, e.code, &e.msg))?;
                let a_ast = l
                    .tm_to_ast(&a_tm, &[], &[], 0)
                    .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e.msg))?;
                s_args.push(a_ast);
            }
            (resolved_asts, s_args)
        };
        let s_head_a = if resolved_level_asts.is_empty() {
            Term::Ident(String::from(name_a))
        } else {
            Term::Inst { name: String::from(name_a), levels: resolved_level_asts.clone() }
        };
        let s_head_b = if resolved_level_asts.is_empty() {
            Term::Ident(String::from(name_b))
        } else {
            Term::Inst { name: String::from(name_b), levels: resolved_level_asts.clone() }
        };
        let s_lhs = if s_args.is_empty() {
            s_head_a
        } else {
            Term::App { head: Box::new(s_head_a), args: s_args.clone() }
        };
        let s_rhs = if s_args.is_empty() {
            s_head_b
        } else {
            Term::App { head: Box::new(s_head_b), args: s_args }
        };
        let sample_label = format_sample_label(&univs, &resolved_level_asts, &s_labels);
        let mut empty_sc = LowerScope::default();
        let sl_tm = l.ast_to_tm(&sample_univs, None, &mut empty_sc, &s_lhs)?;
        let sr_tm = l.ast_to_tm(&sample_univs, None, &mut empty_sc, &s_rhs)?;
        let sty = l
            .sem
            .infer(&mut empty_sc.ctx, &sl_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
        let slvl = l
            .sem
            .sort_of(&mut empty_sc.ctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
        let sty_ast = l.tm_to_ast(&sty, &empty_sc.names, &sample_univs, 0)?;
        let slvl_ast = level_to_ast(&slvl, &sample_univs)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;

        // Validate that BOTH applications are individually well-typed in `WenLiLaw`!
        let same = |x: &Term, y: &Term| {
            session.kernel_def_eq_probe(&[], &sample_univs, &[], &slvl_ast, &sty_ast, x, y).map_err(undecided)
        };
        let lhs_ok = same(&s_lhs, &s_lhs)?;
        let rhs_ok = same(&s_rhs, &s_rhs)?;
        if !lhs_ok || !rhs_ok {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("样例 ({}) 类型不合法，无法送入内核比较", sample_label),
            ));
        }

        let agrees = same(&s_lhs, &s_rhs)?;
        if !agrees {
            let l_nf = l
                .sem
                .whnf(&empty_sc.ctx, &sl_tm)
                .and_then(|w| l.tm_to_ast(&w, &empty_sc.names, &sample_univs, 0).map_err(|e| e.msg))
                .map(|a| fmt_ast_term(&a))
                .unwrap_or_else(|_| fmt_ast_term(&s_lhs));
            let r_nf = l
                .sem
                .whnf(&empty_sc.ctx, &sr_tm)
                .and_then(|w| l.tm_to_ast(&w, &empty_sc.names, &sample_univs, 0).map_err(|e| e.msg))
                .map(|a| fmt_ast_term(&a))
                .unwrap_or_else(|_| fmt_ast_term(&s_rhs));
            if ctors_definitely_distinct(&mut l.sem, &empty_sc.ctx, &sl_tm, &sr_tm, 0) {
                return Ok(super::bundle::DefinitionComparison {
                    name_a: String::from(name_a),
                    name_b: String::from(name_b),
                    verdict: super::bundle::EquivalenceVerdict::WitnessedDivergence {
                        witness: sample_label,
                        lhs_whnf: l_nf,
                        rhs_whnf: r_nf,
                    },
                });
            }
            if unresolved.is_none() {
                unresolved = Some((sample_label, l_nf, r_nf));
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

    // Zero samples tested is NEVER "agreed on samples" — honestly report `Unresolved` (未)!
    if tested == 0 {
        let sample = match &explicit_level_asts {
            Some(lvs) if !lvs.is_empty() => format_sample_label(&univs, lvs, &[String::from("<未提供样例>")]),
            _ => String::from("<未提供样例>"),
        };
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::Unresolved {
                sample,
                lhs_whnf: fmt_ast_term(&lhs),
                rhs_whnf: fmt_ast_term(&rhs),
            },
        });
    }

    Ok(super::bundle::DefinitionComparison {
        name_a: String::from(name_a),
        name_b: String::from(name_b),
        verdict: super::bundle::EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: tested },
    })
}

/// Compile two genuinely independent documents into fresh sessions, compute their
/// bundle diff, admit both into a collision-free joint session using capture-avoiding
/// renaming (`甲__`/`乙__`, so BOTH authors may declare `倍`!), optionally admit a
/// bridging proof chapter, and execute G7 definition comparison.
pub(crate) fn run_compare_independent_authors(
    author_a_src: &str,
    author_b_src: &str,
    symbol_a: &str,
    symbol_b: &str,
    sample_arg_lists: &[Vec<&str>],
    equiv_proof_chapter: Option<(&str, &str)>,
) -> R<super::bundle::IndependentAuthorComparison> {
    let bundle_a = super::compile_document(author_a_src)?;
    let bundle_b = super::compile_document(author_b_src)?;
    let bundle_comparison = super::bundle::compare_bundles(&bundle_a, &bundle_b);

    let mut joint = GeneralSession::with_bootstrap()?;
    let bootstrap_names: BTreeSet<String> = joint.table.all_names().map(String::from).collect();
    // A library word keeps its name on the side that imported it; a word of the same
    // name that the other author declared is still that author's own.
    let given_a = joint.admit_recorded_library(&bundle_a.library_units, &bootstrap_names)?;
    let given_b = joint.admit_recorded_library(&bundle_b.library_units, &bootstrap_names)?;

    let (units_a, map_a) = load_and_rename_corpus(&bundle_a, "甲__", "authorA__", "A-", &given_a)?;
    let (units_b, map_b) = load_and_rename_corpus(&bundle_b, "乙__", "authorB__", "B-", &given_b)?;

    let mut fuel = Fuel::new(STEP_BUDGET);
    for u in units_a {
        let receipt = admit_unit(&mut joint.store, &mut joint.table, &u, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, format!("并入甲稿单元「{}」失败: {e}", u.id)))?;
        record_unit_words(&mut joint.known_words, &u);
        push_admitted_chapter(&mut joint, u, receipt.face)?;
    }
    for u in units_b {
        let receipt = admit_unit(&mut joint.store, &mut joint.table, &u, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, format!("并入乙稿单元「{}」失败: {e}", u.id)))?;
        record_unit_words(&mut joint.known_words, &u);
        push_admitted_chapter(&mut joint, u, receipt.face)?;
    }

    let locate = |map: &BTreeMap<String, String>, given: &BTreeSet<String>, symbol: &str, who: &str| {
        map.get(symbol)
            .cloned()
            .or_else(|| (given.contains(symbol) && !bootstrap_names.contains(symbol)).then(|| String::from(symbol)))
            .ok_or_else(|| GeneralError::new("E-GEN-CMP", 0, format!("{who}稿中未找到声明「{symbol}」")))
    };
    let mapped_a = locate(&map_a, &given_a, symbol_a, "甲")?;
    let mapped_b = locate(&map_b, &given_b, symbol_b, "乙")?;

    let proof_thm = if let Some((proof_src, thm_name)) = equiv_proof_chapter {
        joint.compile(proof_src)?;
        Some(thm_name)
    } else {
        None
    };

    let definition_comparison =
        probe_definition_equivalence(&joint, &mapped_a, &mapped_b, proof_thm, None, sample_arg_lists)?;

    Ok(super::bundle::IndependentAuthorComparison {
        bundle_a,
        bundle_b,
        bundle_comparison,
        definition_comparison,
    })
}


fn load_and_rename_corpus(
    bundle: &GeneralBundle,
    zh_prefix: &str,
    en_prefix: &str,
    id_prefix: &str,
    bootstrap_names: &BTreeSet<String>,
) -> R<(Vec<UnitAst>, BTreeMap<String, String>)> {
    let mut parsed_units = Vec::new();
    let mut rename_map = BTreeMap::new();
    for ch in &bundle.chapters {
        let units = parse_wenz(&ch.canonical_zh_wenz, Skin::Zh)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, format!("解析独立来稿失败: {e}")))?;
        for u in units {
            for d in &u.decls {
                if !bootstrap_names.contains(&d.name.zh) {
                    rename_map.insert(d.name.zh.clone(), format!("{zh_prefix}{}", d.name.zh));
                }
                if d.name.en != d.name.zh && !bootstrap_names.contains(&d.name.en) {
                    rename_map.insert(d.name.en.clone(), format!("{en_prefix}{}", d.name.en));
                }
                if let Some(r) = &d.rec_name {
                    if !bootstrap_names.contains(&r.zh) {
                        rename_map.insert(r.zh.clone(), format!("{zh_prefix}{}", r.zh));
                    }
                    if r.en != r.zh && !bootstrap_names.contains(&r.en) {
                        rename_map.insert(r.en.clone(), format!("{en_prefix}{}", r.en));
                    }
                }
                for c in &d.ctors {
                    if !bootstrap_names.contains(&c.name.zh) {
                        rename_map.insert(c.name.zh.clone(), format!("{zh_prefix}{}", c.name.zh));
                    }
                    if c.name.en != c.name.zh && !bootstrap_names.contains(&c.name.en) {
                        rename_map.insert(c.name.en.clone(), format!("{en_prefix}{}", c.name.en));
                    }
                }
            }
            parsed_units.push(u);
        }
    }
    let renamed = parsed_units
        .into_iter()
        .map(|u| rename_unit_ast(u, id_prefix, zh_prefix, en_prefix, &rename_map))
        .collect();
    Ok((renamed, rename_map))
}

fn rename_dual(d: DualName, zh_prefix: &str, en_prefix: &str, map: &BTreeMap<String, String>) -> DualName {
    DualName {
        zh: map.get(&d.zh).cloned().unwrap_or_else(|| format!("{zh_prefix}{}", d.zh)),
        en: map.get(&d.en).cloned().unwrap_or_else(|| format!("{en_prefix}{}", d.en)),
    }
}

fn rename_unit_ast(
    unit: UnitAst,
    id_prefix: &str,
    zh_prefix: &str,
    en_prefix: &str,
    map: &BTreeMap<String, String>,
) -> UnitAst {
    let decls = unit
        .decls
        .into_iter()
        .map(|d| {
            let mut bound = BTreeSet::new();
            let params = d
                .params
                .into_iter()
                .map(|b| {
                    let ty = rename_term_ast(b.ty, &bound, map);
                    bound.insert(b.name.clone());
                    Binder { name: b.name, ty }
                })
                .collect();
            let ty = rename_term_ast(d.ty, &bound, map);
            let ctors = d
                .ctors
                .into_iter()
                .map(|c| {
                    let mut cbound = bound.clone();
                    let fields = c
                        .fields
                        .into_iter()
                        .map(|f| {
                            let fty = rename_term_ast(f.ty, &cbound, map);
                            cbound.insert(f.name.clone());
                            Binder { name: f.name, ty: fty }
                        })
                        .collect();
                    let ret = rename_term_ast(c.ret, &cbound, map);
                    CtorAst { name: rename_dual(c.name, zh_prefix, en_prefix, map), fields, ret }
                })
                .collect();
            let value = d.value.map(|v| rename_term_ast(v, &bound, map));
            DeclAst {
                reach: d.reach,
                role: d.role,
                body: d.body,
                name: rename_dual(d.name, zh_prefix, en_prefix, map),
                rec_name: d.rec_name.map(|r| rename_dual(r, zh_prefix, en_prefix, map)),
                univs: d.univs,
                walls: d.walls,
                params,
                ty,
                ctors,
                value,
            }
        })
        .collect();
    UnitAst {
        id: format!("{id_prefix}{}", unit.id),
        zh_label: format!("{zh_prefix}{}", unit.zh_label),
        en_label: format!("{en_prefix}{}", unit.en_label),
        stratum: unit.stratum,
        decls,
    }
}

fn rename_term_ast(t: Term, bound: &BTreeSet<String>, map: &BTreeMap<String, String>) -> Term {
    match t {
        Term::Prop | Term::Type(_) | Term::Sort(_) => t,
        Term::Ident(s) => {
            if bound.contains(&s) {
                Term::Ident(s)
            } else {
                Term::Ident(map.get(&s).cloned().unwrap_or(s))
            }
        }
        Term::Inst { name, levels } => {
            let n = if bound.contains(&name) {
                name
            } else {
                map.get(&name).cloned().unwrap_or(name)
            };
            Term::Inst { name: n, levels }
        }
        Term::Arrow { doms, cod } => Term::Arrow {
            doms: doms.into_iter().map(|d| rename_term_ast(d, bound, map)).collect(),
            cod: Box::new(rename_term_ast(*cod, bound, map)),
        },
        Term::Forall { binders, body } => {
            let mut b2 = bound.clone();
            let new_bs = binders
                .into_iter()
                .map(|b| {
                    let ty = rename_term_ast(b.ty, &b2, map);
                    b2.insert(b.name.clone());
                    Binder { name: b.name, ty }
                })
                .collect();
            Term::Forall { binders: new_bs, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::Fun { binders, body } => {
            let mut b2 = bound.clone();
            let new_bs = binders
                .into_iter()
                .map(|b| {
                    let ty = rename_term_ast(b.ty, &b2, map);
                    b2.insert(b.name.clone());
                    Binder { name: b.name, ty }
                })
                .collect();
            Term::Fun { binders: new_bs, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::App { head, args } => Term::App {
            head: Box::new(rename_term_ast(*head, bound, map)),
            args: args.into_iter().map(|a| rename_term_ast(a, bound, map)).collect(),
        },
        Term::Let { name, ty, val, body } => {
            let ty = Box::new(rename_term_ast(*ty, bound, map));
            let val = Box::new(rename_term_ast(*val, bound, map));
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            Term::Let { name, ty, val, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::Fix { name, ty, body } => {
            let ty = Box::new(rename_term_ast(*ty, bound, map));
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            Term::Fix { name, ty, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::Match { scrutinee, motive, arms } => {
            let scrutinee = Box::new(rename_term_ast(*scrutinee, bound, map));
            let motive = Box::new(rename_term_ast(*motive, bound, map));
            let arms = arms
                .into_iter()
                .map(|a| {
                    let mut b2 = bound.clone();
                    for bn in &a.binders {
                        b2.insert(bn.clone());
                    }
                    let ctor = map.get(&a.ctor).cloned().unwrap_or(a.ctor);
                    Arm { ctor, binders: a.binders, body: rename_term_ast(a.body, &b2, map) }
                })
                .collect();
            Term::Match { scrutinee, motive, arms }
        }
    }
}

fn map_sample_cmp_err(s_labels: &[String], code: &str, msg: &str) -> GeneralError {
    let joined = s_labels.join(", ");
    if code == "E-GEN-AMBIGUOUS" {
        GeneralError::new(
            "E-GEN-CMP",
            0,
            format!(
                "样例 ({joined}) 的宇宙阶约束存在歧义（{msg}）；请改用 `compare_definitions_at_levels` 显式指定宇宙阶"
            ),
        )
    } else if code == "E-GEN-UNSOLVED-META" {
        GeneralError::new(
            "E-GEN-CMP",
            0,
            format!(
                "样例 ({joined}) 存在未确定元变量（{msg}）；请改用 `compare_definitions_at_levels` 显式指定宇宙阶"
            ),
        )
    } else {
        GeneralError::new(
            "E-GEN-CMP",
            0,
            format!("样例 ({joined}) 类型不合法，无法送入内核比较：{msg}"),
        )
    }
}

fn fmt_level_ast(l: &LevelAst) -> String {
    match l {
        LevelAst::Zero => String::from("0"),
        LevelAst::Lit(n) => format!("{n}"),
        LevelAst::Succ(inner) => {
            let mut k = 1u32;
            let mut cur = inner.as_ref();
            while let LevelAst::Succ(next) = cur {
                k = k.saturating_add(1);
                cur = next.as_ref();
            }
            match cur {
                LevelAst::Zero => format!("{k}"),
                LevelAst::Lit(n) => format!("{}", n.saturating_add(k)),
                other => {
                    let mut s = fmt_level_ast(other);
                    for _ in 0..k {
                        s = format!("succ({s})");
                    }
                    s
                }
            }
        }
        LevelAst::Max(a, b) => format!("max({}, {})", fmt_level_ast(a), fmt_level_ast(b)),
        LevelAst::IMax(a, b) => format!("imax({}, {})", fmt_level_ast(a), fmt_level_ast(b)),
        LevelAst::Param(p) => p.clone(),
    }
}

fn format_sample_label(univ_names: &[String], levels: &[LevelAst], arg_labels: &[String]) -> String {
    let args = arg_labels.join(", ");
    if levels.is_empty() {
        return args;
    }
    let lv_str = univ_names
        .iter()
        .zip(levels)
        .map(|(u, lv)| format!("{u}={}", fmt_level_ast(lv)))
        .collect::<Vec<_>>()
        .join(", ");
    if args.is_empty() {
        lv_str
    } else {
        format!("{lv_str}; {args}")
    }
}

/// Recursively check whether two closed terms reduce via WHNF to distinct
/// constructors of the same **non-Prop** inductive type (genuine constructive
/// separation, respecting proof irrelevance for `Prop`-valued inductives).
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
    if let Ok(ty_a) = sem.infer(&mut ctx.to_vec(), a, 0) {
        if let Ok(lvl) = sem.sort_of(&mut ctx.to_vec(), &ty_a) {
            if level_is_always_zero(&lvl, &mut Fuel::new(1 << 16)).unwrap_or(true) {
                return false;
            }
        }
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

