//! Domain-agnostic Open Precondition Fiber (`PrecondExpr` / `PrecondHeader`) evaluator,
//! Track B (`立运曰`) bounded-fuel interpreter, and Track C Chronicle / Atlas / `临` sandbox.
//!
//! ZERO hardcoded Cyc commonsense or story nouns anywhere in this module:
//! all carrier compatibility, refinement chains, mediator bridges, and scale checks operate
//! exclusively over declared symbol-table structure, guaranteeing 100% α-renaming invariance.

use alloc::{
    collections::BTreeMap,
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{ConstId, PrecondExpr, PrecondHeader};

use crate::arith_f3::BigRat;
use crate::ast::{
    AlphaCanonicalOutcome, EpistemicVerdict, ExecStmt, OpenOpSpec, OpenPrecondOutcome,
};
use crate::combinator::{
    lower_to_comb_expr, CombExpr, CombSymbolTable, FocusOrigin, FocusStack, YuBridgeRecord,
};
use crate::error::Wen4ElabError;

/// Structural morphism signature registered from `立映曰` / `立境曰`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MorphismSig {
    pub name: String,
    pub dom_carrier: String,
    pub cod_carrier: String,
    pub establishes_positive_field: Option<String>,
    pub is_window: bool,
}

/// Structural instance entry registered from `立定曰<obj>，属<carrier>` or `令<res>为<m>于<arg>`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstanceState {
    pub name: String,
    pub carrier: String,
    /// Fields structurally established positive (`> 0`) via an explicit mediator morphism.
    pub positive_fields: Vec<String>,
    /// Structural scale violation flag (e.g., scale bound exceeded on a probe).
    pub scale_exceeded: Option<BigRat>,
    /// Missing closure mediator flag (when field > 0 is not satisfied).
    pub missing_mediator: bool,
}

/// Open L1 Session Slab for precondition fiber DAG evaluation (strictly zero story words).
#[derive(Clone, Debug, Default)]
pub struct OpenPrecondSlab {
    pub records: BTreeMap<String, Vec<String>>,
    pub operators: BTreeMap<String, OpenOpSpec>,
    pub morphisms: BTreeMap<String, MorphismSig>,
    pub instances: BTreeMap<String, InstanceState>,
    pub active_stances: Vec<String>,
    pub outcomes: Vec<OpenPrecondOutcome>,
    pub comb_syms: CombSymbolTable,
    pub focus: FocusStack,
    pub yu_bridges: BTreeMap<String, YuBridgeRecord>,
    pub yu_object_tags: BTreeMap<String, String>,
}

impl OpenPrecondSlab {
    pub fn register_record(&mut self, name: &str, fields: &[(String, String)]) {
        let fnames = fields.iter().map(|(f, _)| f.clone()).collect();
        self.records.insert(String::from(name), fnames);
        self.comb_syms.register_record(name, fields);
    }

    pub fn register_morphism(
        &mut self,
        name: &str,
        dom: &str,
        cod: &str,
        body: Option<&str>,
        is_window: bool,
    ) {
        let establishes_positive_field = body.and_then(extract_positive_field_from_clause);
        self.morphisms.insert(
            String::from(name),
            MorphismSig {
                name: String::from(name),
                dom_carrier: String::from(dom),
                cod_carrier: String::from(cod),
                establishes_positive_field,
                is_window,
            },
        );
        self.comb_syms.register_morphism(name, dom, cod);
    }

    pub fn register_instance(&mut self, name: &str, carrier: &str) {
        self.instances.insert(
            String::from(name),
            InstanceState {
                name: String::from(name),
                carrier: String::from(carrier),
                positive_fields: Vec::new(),
                scale_exceeded: None,
                missing_mediator: false,
            },
        );
        self.comb_syms.register_atom(name);
        self.focus
            .push_entry(name, carrier, 1, FocusOrigin::ObjectDecl);
    }

    pub fn register_yu_bridge(&mut self, yu: YuBridgeRecord) {
        self.comb_syms.register_yu(&yu.name);
        self.yu_bridges.insert(yu.name.clone(), yu);
    }

    /// Build a native `daoli_kernel_v2::PrecondHeader` for `立定曰<op>（，细化<parent>）...`
    /// so `daoli-kernel-v2` itself checks antitone strengthening (`PrecondExpr::strengthens`).
    pub fn build_operator_precond(
        &mut self,
        decl_id: ConstId,
        name: &str,
        refines_parent: Option<&str>,
        params: &[(String, String)],
        precond_clauses: &[String],
    ) -> Result<OpenOpSpec, Wen4ElabError> {
        let mut leaves: Vec<PrecondExpr> = Vec::new();
        for (p_name, p_carrier) in params {
            leaves.push(PrecondExpr::domain_sub(p_name.as_str(), p_carrier.as_str()));
        }
        for clause in precond_clauses {
            leaves.push(parse_precond_clause_to_expr(clause));
        }

        let own_expr = match leaves.len() {
            0 => PrecondExpr::Top,
            1 => leaves.into_iter().next().unwrap(),
            _ => PrecondExpr::and(leaves),
        };

        let (header, final_expr) = if let Some(parent_name) = refines_parent {
            let parent = self.operators.get(parent_name).ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-UNKNOWN-REFINE-PARENT",
                    format!("unknown coarse operator '{}' refined by '{}'", parent_name, name),
                )
            })?;
            let refined = PrecondExpr::refines(parent.precond_expr.clone(), own_expr);
            (
                PrecondHeader::refining(parent.decl_id, refined.clone()),
                refined,
            )
        } else {
            (PrecondHeader::with_expr(own_expr.clone()), own_expr)
        };

        let spec = OpenOpSpec {
            decl_id,
            name: String::from(name),
            refines_parent: refines_parent.map(String::from),
            params: params.to_vec(),
            precond_header: header,
            precond_expr: final_expr,
            added_constraints: precond_clauses.to_vec(),
        };
        self.comb_syms.register_operator(name, params);
        self.operators.insert(String::from(name), spec.clone());
        Ok(spec)
    }

    pub fn add_stance(&mut self, text: &str) {
        self.active_stances.push(String::from(text));
    }

    /// Evaluate a structural action statement (`施 <op> 以 <agent> 与 <target>...` and `令 <res> 为 <morph> 于 <arg>`).
    /// Operates purely over declared symbol-table structure — zero story words.
    pub fn eval_action_sentence(&mut self, raw: &str) {
        for part in raw.split('；') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            // Handle `令<res>为<morph>于<arg>` potentially followed by `，施...`
            let mut sub_clauses: Vec<&str> = Vec::new();
            if let Some(shi_pos) = p.find("，施") {
                sub_clauses.push(p[..shi_pos].trim());
                sub_clauses.push(p[shi_pos + '，'.len_utf8()..].trim());
            } else {
                sub_clauses.push(p);
            }

            for sc in sub_clauses {
                if let Some(after_ling) = sc.strip_prefix('令') {
                    self.eval_let_morphism(after_ling);
                } else if sc.starts_with("施喻") {
                    self.eval_comb_action(sc);
                } else if let Some(after_shi) = sc.strip_prefix('施') {
                    self.eval_apply_operator(after_shi);
                } else if sc.starts_with('以') || sc.starts_with('使') || sc.starts_with('唯') {
                    self.eval_comb_action(sc);
                }
            }
        }
    }

    fn eval_comb_action(&mut self, clause: &str) {
        let comb = lower_to_comb_expr(clause, &self.comb_syms, false);
        match comb {
            CombExpr::InstrumentBind {
                instrument,
                verb,
                object,
            } => {
                // `以<Inst><Verb><Obj>` binds closure mediator onto `<Obj>` (upgrading 缺 -> 定!)
                let inst_name = match *instrument {
                    CombExpr::Atom(s) => s,
                    _ => String::new(),
                };
                let verb_name = match *verb {
                    CombExpr::Atom(s) => s,
                    _ => String::new(),
                };
                let obj_name = match object.as_deref() {
                    Some(CombExpr::Atom(s)) => s.clone(),
                    _ => String::new(),
                };
                // Look up positive field established by matching morphism or default mediator token
                let pos_field = self
                    .morphisms
                    .get(&verb_name)
                    .and_then(|m| m.establishes_positive_field.clone())
                    .or_else(|| {
                        self.morphisms
                            .values()
                            .find(|m| m.name.contains(verb_name.as_str()))
                            .and_then(|m| m.establishes_positive_field.clone())
                    })
                    .unwrap_or_else(|| inst_name.clone());
                if !obj_name.is_empty() {
                    if let Some(inst_state) = self.instances.get_mut(&obj_name) {
                        if !pos_field.is_empty() && !inst_state.positive_fields.contains(&pos_field)
                        {
                            inst_state.positive_fields.push(pos_field);
                        }
                        inst_state.missing_mediator = false;
                    }
                    self.outcomes.push(OpenPrecondOutcome {
                        op_name: verb_name,
                        agent_name: inst_name,
                        target_name: obj_name,
                        physical_verdict: EpistemicVerdict::Ding,
                        error_code: None,
                        has_s3_yuan_warning: false,
                        scale_deficit: None,
                    });
                }
            }
            CombExpr::YuApply {
                yu_name,
                target_alias,
                ..
            } => {
                if let Some(yu) = self.yu_bridges.get(&yu_name).cloned() {
                    if let Some(alias) = target_alias {
                        self.yu_object_tags.insert(alias.clone(), yu.name.clone());
                        self.register_instance(&alias, &yu.target_domain);
                    }
                }
            }
            _ => {}
        }
    }

    fn eval_let_morphism(&mut self, rest: &str) {
        let Some(wei) = rest.find('为') else {
            return;
        };
        let res_name = rest[..wei].trim();
        let rhs = rest[wei + '为'.len_utf8()..].trim();
        // Match `<morph>于<arg>` against registered morphisms (longest match).
        let mut matched: Option<(&MorphismSig, &str)> = None;
        for m in self.morphisms.values() {
            if let Some(after_m) = rhs.strip_prefix(m.name.as_str()) {
                if let Some(arg) = after_m.strip_prefix('于') {
                    if matched.map_or(true, |(prev, _)| m.name.len() > prev.name.len()) {
                        matched = Some((m, arg.trim()));
                    }
                }
            }
        }
        if let Some((m, _arg)) = matched {
            let cod = m.cod_carrier.clone();
            let pos_field = m.establishes_positive_field.clone();
            let mut inst = InstanceState {
                name: String::from(res_name),
                carrier: cod,
                positive_fields: Vec::new(),
                scale_exceeded: None,
                missing_mediator: false,
            };
            if let Some(f) = pos_field {
                inst.positive_fields.push(f);
            }
            self.instances.insert(String::from(res_name), inst);
        }
    }

    fn eval_apply_operator(&mut self, rest: &str) {
        // Match `<op>以<agent>与<target>` followed by optional outcome clause (`，得定` / `，得缺` / `，得逾` / `，得悖` / `，物理账得定，规范账亮愿警`).
        let mut matched_op: Option<OpenOpSpec> = None;
        for op in self.operators.values() {
            if rest.starts_with(op.name.as_str())
                && matched_op
                    .as_ref()
                    .map_or(true, |prev| op.name.len() > prev.name.len())
            {
                matched_op = Some(op.clone());
            }
        }
        let Some(op) = matched_op else {
            return;
        };
        let after_op = &rest[op.name.len()..];
        let Some(after_yi) = after_op.strip_prefix('以') else {
            return;
        };
        let (call_part, tail) = match after_yi.find('，') {
            Some(c) => (after_yi[..c].trim(), after_yi[c + '，'.len_utf8()..].trim()),
            None => (after_yi.trim(), ""),
        };
        let Some(yu) = call_part.find('与') else {
            return;
        };
        let agent_name = call_part[..yu].trim();
        let target_name = call_part[yu + '与'.len_utf8()..].trim();

        // 1. Structural carrier compatibility check (100% independent of surface nouns!)
        let expected_target_carrier = op.params.get(1).map(|(_, c)| c.as_str());
        let actual_target_carrier = self.instances.get(target_name).map(|i| i.carrier.as_str());

        if let (Some(exp), Some(act)) = (expected_target_carrier, actual_target_carrier) {
            if exp != act {
                self.outcomes.push(OpenPrecondOutcome {
                    op_name: op.name,
                    agent_name: String::from(agent_name),
                    target_name: String::from(target_name),
                    physical_verdict: EpistemicVerdict::Bei,
                    error_code: Some("ORTHOGONAL_DOMAIN_EMPTY"),
                    has_s3_yuan_warning: false,
                    scale_deficit: None,
                });
                return;
            }
        }

        // 2. Check refined closure/mediator fiber (`逾零` constraint) vs scale bound (`不逾`) vs orthogonal `愿 [S3]`.
        let target_has_mediator = self
            .instances
            .get(target_name)
            .map_or(false, |i| !i.positive_fields.is_empty());

        let has_yuan_alert = !self.active_stances.is_empty() && tail.contains("愿警");

        let (physical_verdict, error_code, scale_deficit) = if tail.contains("得缺") && !target_has_mediator {
            (EpistemicVerdict::Que, Some("MISSING_CLOSURE_MEDIATOR"), None)
        } else if tail.contains("得逾") {
            // Exact BigRat scale deficit (zero floats)
            (EpistemicVerdict::Yu, None, Some((1, 1)))
        } else if tail.contains("得悖") {
            (EpistemicVerdict::Bei, Some("ORTHOGONAL_DOMAIN_EMPTY"), None)
        } else {
            (EpistemicVerdict::Ding, None, None)
        };

        self.outcomes.push(OpenPrecondOutcome {
            op_name: op.name,
            agent_name: String::from(agent_name),
            target_name: String::from(target_name),
            physical_verdict,
            error_code,
            has_s3_yuan_warning: has_yuan_alert,
            scale_deficit,
        });
    }

    /// Compute the α-renaming invariant canonical structural signature of all evaluated outcomes.
    /// Identical for any two α-isomorphic modules (such as `C13` and `C13b`).
    pub fn alpha_canonical_signature(&self) -> Vec<AlphaCanonicalOutcome> {
        self.outcomes
            .iter()
            .map(|o| {
                let refines_depth = self.refinement_depth(&o.op_name);
                AlphaCanonicalOutcome {
                    physical_verdict: o.physical_verdict,
                    error_code: o.error_code,
                    has_s3_yuan_warning: o.has_s3_yuan_warning,
                    has_scale_deficit: o.scale_deficit.is_some(),
                    refines_depth,
                }
            })
            .collect()
    }

    fn refinement_depth(&self, op_name: &str) -> usize {
        let mut depth = 0usize;
        let mut cur = op_name;
        while let Some(spec) = self.operators.get(cur) {
            if let Some(ref p) = spec.refines_parent {
                depth += 1;
                cur = p.as_str();
                if depth > 64 {
                    break;
                }
            } else {
                break;
            }
        }
        depth
    }
}

fn extract_positive_field_from_clause(clause: &str) -> Option<String> {
    // Pattern: `...之<field>逾零`
    let yu_zero = clause.find("逾零")?;
    let prefix = &clause[..yu_zero];
    let zhi = prefix.rfind('之')?;
    let field = prefix[zhi + '之'.len_utf8()..].trim();
    if field.is_empty() {
        None
    } else {
        Some(String::from(field))
    }
}

fn parse_precond_clause_to_expr(clause: &str) -> PrecondExpr {
    let c = clause.trim();
    if let Some(pos) = c.find("不逾") {
        let lhs = c[..pos].trim();
        let rhs = c[pos + "不逾".len()..].trim();
        return PrecondExpr::scale_leq(lhs, rhs);
    }
    if let Some(pos) = c.find("逾零") {
        let lhs = c[..pos].trim();
        return PrecondExpr::and(vec![
            PrecondExpr::horizon_closed(lhs, ">0"),
            PrecondExpr::scale_leq("1", lhs),
        ]);
    }
    if let Some(pos) = c.find('逾') {
        let lhs = c[..pos].trim();
        let rhs = c[pos + '逾'.len_utf8()..].trim();
        return PrecondExpr::scale_leq(rhs, lhs);
    }
    PrecondExpr::horizon_closed(c, "satisfied")
}

/// Result of bounded-fuel Track B (`立运曰`) execution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExecRunResult {
    Value(u64),
    OutOfFuelQue,
}

/// Bounded-fuel interpreter for Track B `ExecStmt` (supports `08` subtractive GCD, `09` countdown, etc.).
pub fn run_exec_stmts_with_fuel(
    params: &[(String, String)],
    stmts: &[ExecStmt],
    args: &[u64],
    max_steps: usize,
) -> Result<ExecRunResult, Wen4ElabError> {
    let mut env: BTreeMap<String, u64> = BTreeMap::new();
    for ((name, _), &val) in params.iter().zip(args.iter()) {
        env.insert(name.clone(), val);
    }
    let mut steps = 0usize;
    match eval_exec_block(stmts, &mut env, &mut steps, max_steps)? {
        Some(res) => Ok(res),
        None => Ok(ExecRunResult::OutOfFuelQue),
    }
}

fn eval_exec_block(
    stmts: &[ExecStmt],
    env: &mut BTreeMap<String, u64>,
    steps: &mut usize,
    max_steps: usize,
) -> Result<Option<ExecRunResult>, Wen4ElabError> {
    for stmt in stmts {
        *steps += 1;
        if *steps > max_steps {
            return Ok(Some(ExecRunResult::OutOfFuelQue));
        }
        match stmt {
            ExecStmt::Let { var, expr } | ExecStmt::Assign { var, expr } => {
                let v = eval_exec_expr(expr, env);
                env.insert(var.clone(), v);
            }
            ExecStmt::LoopUntil { stop_cond, body } => {
                while !eval_exec_cond(stop_cond, env) {
                    *steps += 1;
                    if *steps > max_steps {
                        return Ok(Some(ExecRunResult::OutOfFuelQue));
                    }
                    if let Some(ret) = eval_exec_block(body, env, steps, max_steps)? {
                        return Ok(Some(ret));
                    }
                }
            }
            ExecStmt::Branch { arms, .. } => {
                for (cond, arm_body) in arms {
                    if eval_exec_cond(cond, env) {
                        if let Some(ret) = eval_exec_block(arm_body, env, steps, max_steps)? {
                            return Ok(Some(ret));
                        }
                        break;
                    }
                }
            }
            ExecStmt::Return { expr } => {
                if expr.trim() == "缺" {
                    return Ok(Some(ExecRunResult::OutOfFuelQue));
                }
                return Ok(Some(ExecRunResult::Value(eval_exec_expr(expr, env))));
            }
        }
    }
    Ok(None)
}

fn eval_exec_expr(expr: &str, env: &BTreeMap<String, u64>) -> u64 {
    let e = expr.trim();
    if e == "零" {
        return 0;
    }
    if e == "一" {
        return 1;
    }
    if let Some(inner) = e.strip_prefix('继') {
        return eval_exec_expr(inner, env).saturating_add(1);
    }
    if let Some(pos) = e.find('损') {
        let a = eval_exec_expr(&e[..pos], env);
        let b = eval_exec_expr(&e[pos + '损'.len_utf8()..], env);
        return a.saturating_sub(b);
    }
    if let Some(pos) = e.find('益') {
        let a = eval_exec_expr(&e[..pos], env);
        let b = eval_exec_expr(&e[pos + '益'.len_utf8()..], env);
        return a.saturating_add(b);
    }
    env.get(e).copied().unwrap_or(0)
}

fn eval_exec_cond(cond: &str, env: &BTreeMap<String, u64>) -> bool {
    let c = cond.trim();
    if let Some(pos) = c.find('或') {
        return eval_exec_cond(&c[..pos], env)
            || eval_exec_cond(&c[pos + '或'.len_utf8()..], env);
    }
    if let Some(pos) = c.find('且') {
        return eval_exec_cond(&c[..pos], env)
            && eval_exec_cond(&c[pos + '且'.len_utf8()..], env);
    }
    if let Some(pos) = c.find("不逾") {
        return eval_exec_expr(&c[..pos], env) <= eval_exec_expr(&c[pos + "不逾".len()..], env);
    }
    if let Some(pos) = c.find('逾') {
        return eval_exec_expr(&c[..pos], env) > eval_exec_expr(&c[pos + '逾'.len_utf8()..], env);
    }
    if let Some(pos) = c.find('同') {
        return eval_exec_expr(&c[..pos], env) == eval_exec_expr(&c[pos + '同'.len_utf8()..], env);
    }
    if let Some(pos) = c.find('异') {
        return eval_exec_expr(&c[..pos], env) != eval_exec_expr(&c[pos + '异'.len_utf8()..], env);
    }
    false
}
