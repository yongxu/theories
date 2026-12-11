//! The two halves meet: an assignment read off a proof by `usage` (重建境)
//! is accepted as given by `recognize::apply` (辨认), with no search.
//!
//! ONE-WEN §9 step 2: "验不推常 is reported as an instance of 闭蕴破证".
//! `usage(验不推常).cites[2]` is its application of 闭蕴破证; its levels and
//! first ten arguments are a σ over 验不推常's own 境 (the citation is at depth
//! 0, so the context needs no extension by local binders); `apply` in that
//! context gives 定, the law re-checks it, and it is the same verdict R3 gets
//! from the term at the citation's path.

mod common;

use common::*;
use daoli_wen_dong::recognize::{apply, Context, Sigma};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{Pool, Shape, Split, Verdict};

#[test]
fn a_citation_is_an_assignment_apply_accepts() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let before = (store.chain(), store.len());

    let user = named_telescope(&store, &table, &mut pool, "验不推常");
    let law = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let u = usage(store.view(), &mut pool, user.at, Split::At(user.len()), &mut fuel()).unwrap();
    let c = &u.cites[2];
    assert_eq!((c.of, c.site.depth, c.args.len()), (law.at, 0, law.len()));

    // Citation → σ, as the `Citation` doc says.
    let sigma = Sigma {
        levels: c.levels.iter().cloned().map(Some).collect(),
        terms: c.args[..law.len()].iter().copied().map(Some).collect(),
    };
    let ctx = Context::of_telescope(&user);
    let verdict = apply(&mut store, &mut pool, &law, &ctx, &sigma, &mut fuel()).unwrap();
    let Verdict::Ding(w) = &verdict else { panic!("not 定: {verdict:?}") };
    let checked = verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!(checked.len(), 1);
    assert_eq!(checked[0].wall, daoli_wen_ti::Wall::LI, "定 under the wall 理");
    // Its statement is 验不推常's 境 ⊢ 闭蕴破证's conclusion under σ, a closed Π over the 境.
    let statement = w.statement(&mut pool).unwrap();
    assert!(pool.strip_pis(statement, user.len()).is_some());

    // R3's route: the term at the citation's path, read as a spine.
    let (cite, depth) = pool.at_path(u.body.unwrap(), &c.site.path).unwrap();
    assert_eq!(depth, user.len() as u16);
    let (head, args) = pool.spine(cite);
    let Shape::Const { at, levels } = pool.shape(head) else { panic!("not a citation") };
    assert_eq!(at, law.at);
    let by_path = Sigma {
        levels: levels.iter().cloned().map(Some).collect(),
        terms: args.iter().copied().map(Some).collect(),
    };
    assert_eq!(by_path, sigma);
    let again = apply(&mut store, &mut pool, &law, &ctx, &by_path, &mut fuel()).unwrap();
    assert_eq!(again, verdict, "the same verdict as R3");

    assert_eq!((store.chain(), store.len()), before, "nothing was committed");
}
