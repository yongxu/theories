//! Check the inferences after the independent replies have been collected.
//! The entry addendum keeps the remaining time and varies the signed terms.
use daoli_wen_dong::situation::{ask, support};
use daoli_wen_dong::{attest_que, telescope, ItemAt, Limits, Pool, Situation, Split};
use daoli_wen_li::WenLiLaw;
use daoli_wen_skin::{admit_source, Skin, SkinSideTable};
use daoli_wen_ti::{Fuel, Store, Wall};

const LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
const JOBS: &str = include_str!(
    "../../../../docs/design/direction-review/encounter-reference/two-jobs/overlap.wenz"
);
const FALLBACK: &str = include_str!(
    "../../../../docs/design/direction-review/encounter-reference/two-jobs/entry/fallback.wenz"
);

fn main() {
    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    for src in [LOGIC, JOBS, FALLBACK] {
        admit_source(&mut store, &mut names, src, Skin::Zh, &mut fuel).unwrap();
    }
    let item = |name: &str| {
        let (face, idx) = names.item_by_name(name).unwrap();
        ItemAt::new(face, idx)
    };
    let mut pool = Pool::new();
    let mut facts = |list: &[&str]| {
        let mut s = Situation::new();
        for name in list {
            s.push(store.view(), &mut pool, item(name), Some((*name).into()), &mut fuel)
                .unwrap();
        }
        s
    };
    let lit = facts(&["此期", "此据", "此共", "此亮"]);
    let dark = facts(&["另期", "另据", "另共", "另暗"]);
    let c_last = facts(&["此期", "此据", "此共", "此丙后"]);
    let a_last = facts(&["另期", "另据", "另共", "另甲后"]);
    let separate = facts(&["改后", "改据", "改分", "改丙后"]);
    let relit = facts(&["补后", "补分", "补亮"]);
    let permit = facts(&["此单", "此时", "此验", "此准"]);
    let ban = facts(&["彼单", "彼时", "彼验", "彼禁"]);
    let unseen = permit.without(&pool, item("此准")).unwrap();
    let desk = lit.without(&pool, item("此亮")).unwrap();
    let order_only = c_last.without(&pool, item("此共")).unwrap();
    let a_only = a_last.without(&pool, item("另共")).unwrap();

    // No hypothesis of 读亮 remains after removal. Empty search alone is inconclusive.
    let direct = telescope(store.view(), &mut pool, item("读亮"), Split::At(2), &mut fuel).unwrap();
    let direct_hits =
        ask(&mut store, &mut pool, &direct, &desk, &Limits::default(), &mut fuel).unwrap();
    assert!(direct_hits.is_empty());
    let mut read = |name, n, s: &Situation, used: &[&str], missing: &[usize]| {
        let law = telescope(store.view(), &mut pool, item(name), Split::At(n), &mut fuel).unwrap();
        let ans = ask(&mut store, &mut pool, &law, s, &Limits::default(), &mut fuel).unwrap();
        assert_eq!(ans.len(), 1, "{name} with {used:?}");
        assert_eq!(ans[0].missing, missing, "{name}");
        let v = &ans[0].verdict;
        assert_eq!(v.is_ding(), missing.is_empty());
        let checks = v.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(checks.len(), 1);
        assert_eq!(checks[0].wall, Wall::YAN);
        let deps = support(store.view(), ans[0].witness().unwrap(), &[], &mut fuel).unwrap();
        assert_eq!(deps.posits, used.iter().map(|name| item(name)).collect::<Vec<_>>());
        v.name()
    };
    let yes = read("读亮", 2, &lit, &["此期", "此亮"], &[]);
    let no = read("读暗", 2, &dark, &["另期", "另暗"], &[]);
    let removed = read("丙收", 4, &desk, &["此期", "此据", "此共"], &[3]);
    let first = read("甲收", 3, &a_only, &["另期", "另据", "另甲后"], &[]);
    let second = read("丙收", 4, &c_last, &["此期", "此据", "此共", "此丙后"], &[]);
    let lost = read("丙收", 4, &order_only, &["此期", "此据", "此丙后"], &[2]);
    let changed = read("各管", 3, &separate, &["改后", "改据", "改分"], &[]);
    let extra = read("各管", 3, &relit, &["补后", "补分"], &[1]);
    let actual = read("读亮", 2, &relit, &["补后", "补亮"], &[]);

    let time = read("余三拍够甲独做", 2, &unseen, &["此单", "此时"], &[]);
    let barred = read("乙不能进场", 2, &unseen, &["此单", "此验"], &[]);
    let switch = "预准则甲可转单";
    let allowed = read(switch, 4, &permit, &["此单", "此时", "此验", "此准"], &[]);
    let denied = read("明禁则不可转单", 2, &ban, &["彼单", "彼禁"], &[]);
    let pending = read(switch, 4, &unseen, &["此单", "此时", "此验"], &[3]);

    // Each sequent has one opaque history and two known facts.
    let mut split = |s: &Situation, question, fails, holds| {
        let ctx = s.context(&mut pool, &mut fuel).unwrap().types();
        assert_eq!(ctx.len(), 3);
        let predicate = pool.cst(item(question), &[]);
        let history = pool.var(2);
        let claim = pool.app(predicate, history);
        let v = attest_que(
            &mut store,
            &mut pool,
            &ctx,
            claim,
            0,
            item("空"),
            item(fails),
            item(holds),
            &mut fuel,
        )
        .unwrap();
        let checks = v.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(checks.len(), 2);
        assert!(checks.iter().all(|r| r.wall == Wall::LI));
        v.name()
    };
    let bills = split(&desk, "能提", "同账非皆可", "同账非皆否");
    let order = split(&order_only, "能提", "同序非皆可", "同序非皆否");
    let authority = split(&unseen, "甲可转单", "非皆可转", "非皆禁转");

    println!("乙能向甲先提吗？款已还，直读甲端期末灯。亮则能（{yes}），暗则不能（{no}）。");
    println!("撤掉直读，只见共灯和两份账。「丙收」推导为「{removed}」，两种次序核得「{bills}」。");
    println!("补得交接条。甲收尾，两种接线都不能（{first}）。丙收尾且共灯，能（{second}）。");
    println!("只知丙收尾，撤掉共灯依据。原推导为「{lost}」，两种接线核得「{order}」。");
    println!("查明分灯，甲独做留下暗灯。乙不能向甲先提（{changed}）。");
    println!("另许补灯，原推导为「{extra}」。仍有款且实见甲端亮，乙能先提（{actual}）。");
    println!("丙已独做收工。余三拍够甲独做（{time}），乙不能进场（{barred}）。");
    println!("预准则甲可转单（{allowed}），明禁则不可转单（{denied}）。");
    println!("撤去条款，准许推导为「{pending}」，两份同场记录核得「{authority}」。");
}

#[test]
fn recheck_the_handoff() {
    main();
}

#[test]
fn c_finished_last_cannot_stand_in_for_a_lit_lamp() {
    reject_substitution(JOBS, "[lit : (亮 x)]", "[lit : (丙后 x)]", "see_on");
}

#[test]
fn time_is_not_permission_to_switch() {
    reject_substitution(FALLBACK, "[p : (预准 x)]", "[p : (够拍 x)]", "switch_allowed");
}

#[cfg(test)]
fn reject_substitution(source: &str, needed: &str, offered: &str, law: &str) {
    use daoli_wen_li::{LiError, Rejection};
    use daoli_wen_skin::SkinError;
    use daoli_wen_ti::CommitError;

    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    admit_source(&mut store, &mut names, LOGIC, Skin::Zh, &mut fuel).unwrap();
    assert_eq!(source.matches(needed).count(), 1);
    let wrong = source.replace(needed, offered);
    match admit_source(&mut store, &mut names, &wrong, Skin::Zh, &mut fuel) {
        Err(SkinError::Commit { decl, error: CommitError::Law(Rejection { error, .. }), .. }) => {
            assert_eq!(decl.as_deref(), Some(law));
            assert_eq!(error, LiError::TypeMismatch);
        }
        other => panic!("expected rejection at {law}, got {other:?}"),
    }
}
