//! Apply earlier laws to maps. Their conclusions are still quantified over
//! every starting point until the last application to 原.
use super::{explain, Expr, Pair, Read, Scope};
use alloc::{format, string::String, vec::Vec};

pub(super) struct Rule {
    pub(super) name: String,
    pub(super) wording: Option<String>,
    pub(super) ignores_premise: bool,
    pub(super) arity: usize,
    pub(super) given: Option<Pair>,
    pub(super) goal: Pair,
}

impl Rule {
    pub(super) fn new(name: &str, arity: usize, given: Option<&Pair>, goal: &Pair) -> Self {
        Self {
            name: name.into(),
            wording: None,
            ignores_premise: false,
            arity,
            given: given.cloned(),
            goal: goal.clone(),
        }
    }
}

type Equation = [Vec<usize>; 2];

fn formula([left, right]: &Equation, slots: &[&str]) -> String {
    format!("{} = {}", explain(left, slots), explain(right, slots))
}

// Substitute simultaneously in execution order. 恒 in the rule or an argument
// still consumes budget, even though it disappears from the comparison.
fn instantiate(scope: &Scope, pair: &Pair, args: &[Vec<usize>]) -> Read<Equation> {
    let side = |label: &str, expr: &Expr, word: &[usize]| -> Read<Vec<usize>> {
        let fixed = expr.steps(scope)?.len() - word.len();
        let count = fixed + word.iter().map(|&i| args[i].len()).sum::<usize>();
        if count > 16 {
            return Err(format!(
                "{label}代入后要施法 {count} 次，至多十六次。请缩短实参。"
            ));
        }
        Ok(word
            .iter()
            .flat_map(|&i| args[i].iter().copied())
            .filter(|&k| k != usize::MAX)
            .collect())
    };
    Ok([
        side("左侧", &pair.a, &pair.left)?,
        side("右侧", &pair.b, &pair.right)?,
    ])
}

pub(super) fn derive(
    scope: &Scope,
    slots: &[&str],
    given: Option<&Pair>,
    goal: &Pair,
    steps: &[(&Rule, Vec<Expr>)],
) -> Read<(String, String)> {
    if !(1..=3).contains(&slots.len()) {
        return Err("每句所论一至三法。".into());
    }
    if !(1..=8).contains(&steps.len()) {
        return Err("推导须用一至八步，请分段立律。".into());
    }
    let mut have = given.map(|p| [p.left.clone(), p.right.clone()]);
    let mut proof = String::from("前提");
    let mut reasons = Vec::new();
    for (i, (rule, args)) in steps.iter().enumerate() {
        let step = format!(
            "第{}步用「{}」",
            i + 1,
            rule.wording.as_ref().unwrap_or(&rule.name)
        );
        if rule.ignores_premise {
            return Err(format!(
                "{step}，原证明未用前提，不能拿它承接推导。请删去原律多余的条件，或另选有根据的推法。"
            ));
        }
        if args.len() != rule.arity || !(1..=3).contains(&rule.arity) {
            return Err(format!(
                "{step}要填 {} 法，实际填了 {} 法。",
                rule.arity,
                args.len()
            ));
        }
        let words = args
            .iter()
            .enumerate()
            .map(|(j, arg)| {
                arg.steps(scope)
                    .map_err(|e| format!("{step}，第{}个实参{e}", j + 1))
            })
            .collect::<Read<Vec<_>>>()?;
        let need = rule
            .given
            .as_ref()
            .map(|p| instantiate(scope, p, &words))
            .transpose()
            .map_err(|e| format!("{step}，前提{e}"))?;
        let source = if i == 0 { "本句前提" } else { "上一步所得" };
        let from = match (&have, &need) {
            (Some(a), Some(b)) if a == b => format!("由 {}", formula(a, slots)),
            (None, None) => String::from("无须前提"),
            (Some(a), Some(b)) => {
                return Err(format!(
                    "{step}所需前提为 {}，{source}为 {}。请核对代入次序和等号方向。",
                    formula(b, slots),
                    formula(a, slots)
                ))
            }
            (Some(a), None) => {
                return Err(format!(
                    "{step}无须前提，不能略过{source} {}。请改用能接续此式的律。",
                    formula(a, slots)
                ))
            }
            (None, Some(b)) => {
                return Err(format!(
                    "{step}所需前提为 {}，本句没有前提。请先给出根据。",
                    formula(b, slots)
                ))
            }
        };
        let next = instantiate(scope, &rule.goal, &words).map_err(|e| format!("{step}，结论{e}"))?;
        if i + 1 == steps.len() && (next[0] != goal.left || next[1] != goal.right) {
            return Err(format!(
                "{step}得 {}，所求为 {}。请核对实参或继续推导。",
                formula(&next, slots),
                goal.formula(slots)
            ));
        }
        let mut call = format!("(律{} 境", rule.name);
        for arg in args {
            call.push(' ');
            call.push_str(&arg.as_map(scope, "境", "法"));
        }
        if have.is_some() {
            call.push(' ');
            call.push_str(&proof);
        }
        call.push(')');
        proof = call;
        reasons.push(format!("{step}，{from}，得 {}。", formula(&next, slots)));
        have = Some(next);
    }
    Ok((format!("({proof} 原)"), reasons.join("\n")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn an_unconditional_rule_can_start_but_never_reset_a_chain() {
        let scope = Scope::default();
        let slots = &["甲"];
        let eq = Pair::parse(&scope, slots, "甲 = 甲").unwrap();
        let start = Rule::new("自同", 1, None, &eq);
        let pass = Rule::new("承前", 1, Some(&eq), &eq);
        let first = || (&start, vec![Expr::Slot(0)]);
        let steps = [first(), (&pass, vec![Expr::Slot(0)])];
        let (proof, _) = derive(&scope, slots, None, &eq, &steps).unwrap();
        assert_eq!(proof, "((律承前 境 法0 (律自同 境 法0)) 原)");
        let err = derive(&scope, slots, Some(&eq), &eq, &[first()]).unwrap_err();
        assert!(err.contains("本句前提"));
        let err = derive(&scope, slots, None, &eq, &[first(), first()]).unwrap_err();
        assert!(err.contains("上一步所得"));
    }

    #[test]
    fn count_identities_before_erasing_them_from_either_side() {
        let scope = Scope::default();
        let slots = &["甲"];
        let arg = scope.read("依次行恒、恒、恒、恒、恒、恒、恒、恒", slots).unwrap();
        let goal = Pair::parse(&scope, slots, "恒 = 恒").unwrap();
        let apply = |s| {
            let template = Pair::parse(&scope, slots, s).unwrap();
            let rule = Rule::new("重行", 1, None, &template);
            derive(&scope, slots, None, &goal, &[(&rule, vec![arg.clone()])])
        };
        apply("先甲而后甲 = 先甲而后甲").unwrap();
        assert!(apply("依次行甲、甲、恒 = 先甲而后甲")
            .unwrap_err()
            .contains("左侧"));
        assert!(apply("先甲而后甲 = 依次行甲、甲、恒")
            .unwrap_err()
            .contains("右侧"));
    }
}
