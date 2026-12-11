//! 处境 (step 1.1 of `KERNEL-0-PLAN.zh.md`): a situation of posits, a law
//! asked about it, and exactly the posits the answer stands on.
//!
//! The situation is `tests/data/situation_exact_support.wenz`: observations
//! (`验`) U, Agree, PropU, u1, u2, cert, hAgree, hNo, hClosed, hYes, a second
//! observation of hYes's type (hYesAlt) and an unrelated one (seen, hSeen).
//! The law is 闭蕴破证.

mod common;

use common::*;
use daoli_wen_dong::recognize::Limits;
use daoli_wen_dong::situation::{abstract_posits, ask, dependency_order, law_order, law_statement, support, Answer, Situation};
use daoli_wen_dong::{ItemAt, Pool, Source, Verdict, WenStore};
use daoli_wen_skin::{Skin, SkinSideTable};
use daoli_wen_ti::Wall;

const SITUATION: &str = include_str!("data/situation_exact_support.wenz");

/// The ten posits that answer the question, in declaration order.
const TEN: [&str; 10] = ["U", "Agree", "PropU", "u1", "u2", "cert", "hAgree", "hNo", "hClosed", "hYes"];

/// The same ten in the order a support gives them (`situation::Support`):
/// each after the posits its type cites, ties by first occurrence in the
/// answer's statement and then its proof. Agree first occurs in the proof.
const SUPPORT_TEN: [&str; 10] = ["U", "cert", "PropU", "u1", "u2", "Agree", "hAgree", "hYes", "hNo", "hClosed"];

/// The nine the question stands on, in the support's order: the residual law
/// states `PropU u1` first, so PropU and u1 come before cert.
const SUPPORT_NINE: [&str; 9] = ["U", "PropU", "u1", "cert", "u2", "Agree", "hAgree", "hNo", "hClosed"];

fn load() -> (WenStore, SkinSideTable) {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, SITUATION);
    (store, table)
}

fn situation(store: &WenStore, table: &SkinSideTable, pool: &mut Pool, names: &[&str]) -> Situation {
    let mut s = Situation::new();
    for n in names {
        s.push(store.view(), pool, item(table, n), Some(n.to_string()), &mut fuel())
            .unwrap_or_else(|e| panic!("posit {n}: {e:?}"));
    }
    s
}

fn names(table: &SkinSideTable, items: &[ItemAt]) -> Vec<String> {
    items.iter().map(|a| table.name_of(a.face, a.item, Skin::Zh).unwrap_or("?").to_string()).collect()
}

/// The one answer that is 定 (the search may also return partial readings).
fn settled(answers: &[Answer]) -> &Answer {
    let ding: Vec<&Answer> = answers.iter().filter(|a| a.verdict.is_ding()).collect();
    assert_eq!(ding.len(), 1, "exactly one settled answer");
    ding[0]
}

/// An unrelated observation is in the situation and not in the answer's support.
#[test]
fn an_unrelated_observation_is_not_in_the_support() {
    let (mut store, table) = load();
    let mut pool = Pool::new();
    let law = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let mut all: Vec<&str> = TEN.to_vec();
    all.extend(["seen", "hSeen"]);
    let sit = situation(&store, &table, &mut pool, &all);
    let before = (store.chain(), store.len());
    let answers = ask(&mut store, &mut pool, &law, &sit, &Limits::default(), &mut fuel()).unwrap();
    for a in &answers {
        println!("{} missing {:?} matched {:?}", a.verdict.name(), a.missing, a.matched.iter().map(|(e, at)| (*e, names(&table, &[*at])[0].clone())).collect::<Vec<_>>());
    }
    let a = settled(&answers);
    assert!(a.missing.is_empty());
    let checked = a.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!(checked[0].wall, Wall::YAN, "an answer about observations stands under 验");
    let Verdict::Ding(w) = &a.verdict else { unreachable!() };
    let sup = support(store.view(), w, &[], &mut fuel()).unwrap();
    assert_eq!(names(&table, &sup.posits), SUPPORT_TEN, "exactly the ten posits, nothing else");
    assert!(!names(&table, &sup.posits).iter().any(|n| n == "seen" || n == "hSeen" || n == "hYesAlt"));
    // The rest of the cone is the law's: eight items of the library.
    let mut cone = names(&table, &sup.cone);
    cone.sort();
    let mut want = vec!["空", "非", "合", "合左", "合右", "框", "闭", "闭蕴破证"];
    want.sort();
    assert_eq!(cone, want);
    assert_eq!((store.chain(), store.len()), before, "nothing was committed");
}

/// Replacing an observation by another of the same type changes the
/// identifier the answer reports, and nothing else in the support.
#[test]
fn replacing_an_observation_changes_the_reported_identifier() {
    let (mut store, table) = load();
    let mut pool = Pool::new();
    let law = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let with_alt: Vec<&str> = TEN.iter().map(|n| if *n == "hYes" { "hYesAlt" } else { *n }).collect();
    let mut supports = Vec::new();
    for names_ in [TEN.to_vec(), with_alt] {
        let sit = situation(&store, &table, &mut pool, &names_);
        let answers = ask(&mut store, &mut pool, &law, &sit, &Limits::default(), &mut fuel()).unwrap();
        let Verdict::Ding(w) = &settled(&answers).verdict else { unreachable!() };
        supports.push(support(store.view(), w, &[], &mut fuel()).unwrap().posits);
    }
    let (a, b) = (&supports[0], &supports[1]);
    assert_ne!(a, b);
    let only_a: Vec<ItemAt> = a.iter().filter(|x| !b.contains(x)).copied().collect();
    let only_b: Vec<ItemAt> = b.iter().filter(|x| !a.contains(x)).copied().collect();
    assert_eq!(names(&table, &only_a), ["hYes"]);
    assert_eq!(names(&table, &only_b), ["hYesAlt"]);
    // The two observations have the same type and are two items.
    assert_ne!(item(&table, "hYes"), item(&table, "hYesAlt"));
}

/// Without hYes the system asks for it: 未, one obligation, the residual law
/// checked. With it: 定; abstracting exactly the support, in dependency
/// order, gives a closed conditional law with an empty wall that the law
/// checks. Abstracting one posit fewer leaves the wall at 验.
#[test]
fn the_question_the_answer_and_the_pure_law() {
    let (mut store, table) = load();
    let mut pool = Pool::new();
    let law = named_telescope(&store, &table, &mut pool, "闭蕴破证");

    // The question, hYes missing.
    let nine: Vec<&str> = TEN.iter().copied().filter(|n| *n != "hYes").collect();
    let sit = situation(&store, &table, &mut pool, &nine);
    let answers = ask(&mut store, &mut pool, &law, &sit, &Limits::default(), &mut fuel()).unwrap();
    assert_eq!(answers.len(), 1, "one reading");
    let q = &answers[0];
    assert_eq!(q.missing, [6]);
    let Verdict::Wei(residue) = &q.verdict else { panic!("not 未: {}", q.verdict.name()) };
    assert_eq!(residue.obligations.len(), 1);
    assert_eq!(residue.obligations[0].source, Source::MissingEntry { law: law.at, entry: 6 });
    assert_eq!(residue.obligations[0].name.as_deref(), Some("hYes"));
    // hYes : PropU u1, the posits as constants.
    let (prop_u, u1) = (pool.cst(item(&table, "PropU"), &[]), pool.cst(item(&table, "u1"), &[]));
    assert_eq!(residue.obligations[0].ty, pool.app(prop_u, u1));
    let checked = q.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked[0].wall, checked[0].held), (Wall::YAN, false));
    let residual = residue.law.as_ref().unwrap();
    let rs = support(store.view(), residual, &[], &mut fuel()).unwrap();
    assert_eq!(names(&table, &rs.posits), SUPPORT_NINE, "the question stands on the nine posits it was asked about");

    // The answer, hYes supplied.
    let sit = situation(&store, &table, &mut pool, &TEN);
    let answers = ask(&mut store, &mut pool, &law, &sit, &Limits::default(), &mut fuel()).unwrap();
    let answer = settled(&answers);
    let Verdict::Ding(w) = &answer.verdict else { unreachable!() };
    let sup = support(store.view(), w, &[], &mut fuel()).unwrap();
    let order = dependency_order(store.view(), &mut pool, &sup.posits).unwrap();
    assert_eq!(names(&table, &order), SUPPORT_TEN, "already a dependency order: kept as the support gives it");
    // In the law's own order (the substitution read back): the order of its telescope.
    let order = law_order(store.view(), &mut pool, answer, &sup.posits).unwrap();
    assert_eq!(names(&table, &order), param_names(&table, law.at));
    let pure = abstract_posits(&mut store, &mut pool, w, &order, &[], &mut fuel()).unwrap();
    let c = pure.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!(c.wall, Wall::LI, "the conditional law stands on no posit");
    assert!(!c.held);
    // It is the law's own sentence, binder for binder, at the level the
    // observation U : 型 零 fixes (u := 零): one term of the pool.
    assert_eq!(answer.sigma.levels, [Some(daoli_wen_li::Level::Zero)]);
    let levels: Vec<daoli_wen_li::Level> = answer.sigma.levels.iter().map(|l| l.clone().unwrap()).collect();
    let statement = pure.statement(&mut pool).unwrap();
    let own = law_statement(store.view(), &mut pool, &law, &levels, &mut fuel()).unwrap();
    assert_eq!(statement, own, "the abstracted law restates the law at u := 零");
    // In the support's own dependency order it is another sentence (the binders permuted).
    let decl = dependency_order(store.view(), &mut pool, &sup.posits).unwrap();
    let permuted = abstract_posits(&mut store, &mut pool, w, &decl, &[], &mut fuel()).unwrap();
    assert_ne!(permuted.statement(&mut pool).unwrap(), own);
    assert!(pure.unit.imports().iter().all(|i| !order.iter().any(|p| p.face == i.face && p.item == i.item)));

    // One posit fewer (the carrier U left as a constant): still checked, but under 验.
    let u_at = item(&table, "U");
    let fewer: Vec<ItemAt> = order.iter().copied().filter(|a| *a != u_at).collect();
    let partial = abstract_posits(&mut store, &mut pool, w, &fewer, &[], &mut fuel()).unwrap();
    assert_eq!(partial.recheck(&mut store, &mut fuel()).unwrap().wall, Wall::YAN);
    // hYes left as a constant while PropU and u1 become binders: refused
    // before sealing (its type would not match what the binders say).
    let yes_at = item(&table, "hYes");
    let gap: Vec<ItemAt> = order.iter().copied().filter(|a| *a != yes_at).collect();
    assert_eq!(
        abstract_posits(&mut store, &mut pool, w, &gap, &[], &mut fuel()),
        Err(daoli_wen_dong::DongError::PositOrder(yes_at))
    );
}

/// A situation refuses what is not a posit, a posit given twice, and a posit
/// before the posits its type cites.
#[test]
fn a_situation_holds_posits_in_dependency_order() {
    let (store, table) = load();
    let mut pool = Pool::new();
    let mut s = Situation::new();
    let law_item = item(&table, "闭蕴破证");
    assert!(matches!(
        s.push(store.view(), &mut pool, law_item, None, &mut fuel()),
        Err(daoli_wen_dong::DongError::NotAPosit(_))
    ));
    assert!(matches!(
        s.push(store.view(), &mut pool, item(&table, "u1"), None, &mut fuel()),
        Err(daoli_wen_dong::DongError::PositOrder(_))
    ));
    s.push(store.view(), &mut pool, item(&table, "U"), None, &mut fuel()).unwrap();
    assert!(matches!(
        s.push(store.view(), &mut pool, item(&table, "U"), None, &mut fuel()),
        Err(daoli_wen_dong::DongError::PositRepeated(_))
    ));
    s.push(store.view(), &mut pool, item(&table, "u1"), None, &mut fuel()).unwrap();
    assert!(matches!(s.without(&pool, item(&table, "U")), Err(daoli_wen_dong::DongError::PositOrder(_))));
    assert_eq!(s.without(&pool, item(&table, "u1")).unwrap().len(), 1);
}
