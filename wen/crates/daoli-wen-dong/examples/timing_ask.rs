//! cargo run --manifest-path wen/Cargo.toml -p daoli-wen-dong --example timing_ask
use daoli_wen_dong::situation::{ask, support};
use daoli_wen_dong::{attest_que, telescope, ItemAt, Limits, Pool, Situation, Split, Verdict};
use daoli_wen_li::WenLiLaw;
use daoli_wen_skin::{admit_source, Skin, SkinSideTable};
use daoli_wen_ti::{Fuel, Store, Wall};

const TIMING: &str = include_str!("../../../../docs/design/direction-review/encounter-reference/timing.wenz");
const LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");

fn main() {
    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    for text in [LOGIC, TIMING] {
        admit_source(&mut store, &mut names, text, Skin::Zh, &mut fuel).unwrap();
    }
    let item = |name: &str| {
        let (face, idx) = names.item_by_name(name).unwrap();
        ItemAt::new(face, idx)
    };
    let mut pool = Pool::new();
    let law = telescope(store.view(), &mut pool, item("判同"), Split::At(4), &mut fuel).unwrap();
    let mut situation = |facts: [&str; 4]| {
        let mut s = Situation::new();
        for name in facts {
            s.push(store.view(), &mut pool, item(name), Some(name.into()), &mut fuel).unwrap();
        }
        s
    };
    let ordinary = situation(["甲", "甲起", "甲规", "甲末"]);
    let padded = situation(["乙", "乙起", "乙规", "乙末"]);
    let unknown = ordinary.without(&pool, item("甲起")).unwrap();

    // Ask the very same law in all three situations. Check the specific
    // missing premise, not merely the fact that recognition stopped.
    let mut read = |s: &Situation, missing: &[usize]| {
        let answers = ask(&mut store, &mut pool, &law, s, &Limits::default(), &mut fuel).unwrap();
        assert_eq!(answers.len(), 1);
        let answer = &answers[0];
        assert_eq!(answer.missing, missing);
        assert_eq!(answer.verdict.is_ding(), missing.is_empty());
        let receipts = answer.verdict.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(receipts.len(), 1);
        assert_eq!(receipts[0].wall, Wall::YAN);
        let used = support(store.view(), answer.witness().unwrap(), &[], &mut fuel).unwrap();
        let expected: Vec<_> = s.items().into_iter().filter(|&i| i != item("乙规")).collect();
        assert_eq!(used.posits, expected);
        answer.verdict.name()
    };
    let yes = read(&ordinary, &[]);
    let need_rule = read(&padded, &[2]);
    let need_start = read(&unknown, &[1]);

    // Reuse exactly the context passed to ask, including the new policy.
    let mut split = |s: &Situation, fails, holds| {
        let context = s.context(&mut pool, &mut fuel).unwrap().types();
        let predicate = pool.cst(item("主同"), &[]);
        let history = pool.var((context.len() - 1) as u16);
        let claim = pool.app(predicate, history);
        if context.len() == law.len() {
            assert_eq!(claim, law.conclusion);
        }
        let v = attest_que(
            &mut store, &mut pool, &context, claim, 0, item("空"), item(fails), item(holds), &mut fuel,
        ).unwrap();
        assert!(matches!(v, Verdict::Que { .. }));
        let receipts = v.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(receipts.len(), 2);
        assert!(receipts.iter().all(|r| r.wall == Wall::LI));
        v.name()
    };
    let changed = split(&padded, "等非皆同", "等非皆异");
    let lost = split(&unknown, "忘非皆同", "忘非皆异");
    println!("本次主碰和上次主碰同源吗？同一探头，末读为暗。");
    println!("旧读暗，上一访即时交班。{yes}，同源。");
    println!("旧读暗，上一访短路补等。旧推导为{need_rule}，欠即时交班。相反见证核验后为{changed}。");
    println!("仍即时交班，撤掉旧读。旧推导为{need_start}，欠旧读。相反见证核验后为{lost}。");
}

#[test]
fn the_old_proof_cannot_be_transferred_to_the_padded_policy() {
    use daoli_wen_li::{LiError, Rejection};
    use daoli_wen_skin::SkinError;
    use daoli_wen_ti::CommitError;

    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    admit_source(&mut store, &mut names, LOGIC, Skin::Zh, &mut fuel).unwrap();
    let wrong = TIMING.replacen("[v : (即交 x)]", "[v : (补等 x)]", 1);
    match admit_source(&mut store, &mut names, &wrong, Skin::Zh, &mut fuel) {
        Err(SkinError::Commit { decl, error: CommitError::Law(Rejection { error, .. }), .. }) => {
            assert_eq!(decl.as_deref(), Some("infer_same"));
            assert_eq!(error, LiError::TypeMismatch);
        }
        other => panic!("expected rejection of 判同, got {other:?}"),
    }
}
