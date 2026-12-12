//! cargo run --manifest-path wen/Cargo.toml -p daoli-wen-dong --example voice_ask
use std::fmt::Write;

use daoli_wen_dong::situation::{ask, support};
use daoli_wen_dong::{attest_que, telescope, ItemAt, Limits, Pool, Situation, Split};
use daoli_wen_li::WenLiLaw;
use daoli_wen_skin::{admit_source, NameRef, Skin, SkinSideTable};
use daoli_wen_ti::{Fuel, Store, Wall};

const DATA: &str = include_str!("../../../../docs/design/direction-review/encounter-reference/voice/receipts.txt");
const VOICE: &str = include_str!("../../../../docs/design/direction-review/encounter-reference/voice/voice.wenz");
const ARRIVAL: &str = include_str!("../../../../docs/design/direction-review/encounter-reference/voice/arrival.wenz");
const LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");

// The two paths are constructors, never posits available to the successor.
// VoiceHandoff.receipts checks every column against the actual visits.
fn records() -> String {
    let mut src = String::from(r#"(子 RECEIPTS|"两路"|"Receipts"
(出 体 透 班史|Shift 班归|Shift.rec (理) () : (型 零)
  (构 路零|Shift.dark () : 班史)
  (构 路一|Shift.lit () : 班史))
"#);
    let rows: Vec<_> = DATA.lines().map(str::as_bytes).collect();
    let fields = ["早灯", "报重", "修好", "乙资", "甲资", "交灯", "再灯"];
    assert_eq!(rows.len(), 2);
    for (j, name) in fields.iter().enumerate() {
        writeln!(src, "(出 用 透 {name}|col{j} (理) ([x : 班史]) : 然否 := (析 x : (函 ([_ : 班史]) 然否)").unwrap();
        for (row, path) in rows.iter().zip(["路零", "路一"]) {
            assert_eq!(row.len(), fields.len());
            let bit = match row[j] { b'0' => "假然", b'1' => "真然", _ => panic!("invalid entry") };
            writeln!(src, "[{path} () => {bit}]").unwrap();
        }
        src.push_str("))\n");
    }
    src + ")\n"
}

fn main() {
    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    for src in [LOGIC, &records(), VOICE, ARRIVAL] {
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
            s.push(store.view(), &mut pool, item(name), Some((*name).into()), &mut fuel).unwrap();
        }
        s
    };
    let on = facts(&["此班", "初录", "亮据"]);
    let off = facts(&["另班", "另录", "暗据"]);
    let later = facts(&["此班", "初录", "后据"]);
    let old = on.without(&pool, item("亮据")).unwrap();

    let mut read = |name, n, s: &Situation, used: &[&str], missing: &[usize]| {
        let law = telescope(store.view(), &mut pool, item(name), Split::At(n), &mut fuel).unwrap();
        let ans = ask(&mut store, &mut pool, &law, s, &Limits::default(), &mut fuel).unwrap();
        assert_eq!(ans.len(), 1);
        assert_eq!(ans[0].missing, missing);
        let v = &ans[0].verdict;
        assert_eq!(v.is_ding(), missing.is_empty());
        let receipts = v.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(receipts.len(), 1);
        assert_eq!(receipts[0].wall, Wall::YAN);
        let deps = support(store.view(), ans[0].witness().unwrap(), &[], &mut fuel).unwrap();
        assert_eq!(deps.posits, used.iter().map(|name| item(name)).collect::<Vec<_>>());
        v.name()
    };
    let common = ["此班", "初录"];
    let invite = read("甲可邀", 2, &old, &common, &[]);
    let cash = read("免灯可提", 2, &old, &common, &[]);
    let yes = read("乙可提", 3, &on, &["此班", "初录", "亮据"], &[]);
    let no = read("乙不可提", 2, &off, &["另班", "暗据"], &[]);
    let withdrawn = read("乙可提", 3, &old, &common, &[2]);
    let late = read("乙可提", 3, &later, &common, &[2]);
    let access = read("换收者", 3, &on, &["此班", "初录", "亮据"], &[]);
    let delayed = read("副本迟", 3, &on, &["此班", "初录", "亮据"], &[]);

    let mut split = |s: &Situation, fails, holds| {
        let ctx = s.context(&mut pool, &mut fuel).unwrap().types();
        let offer = pool.cst(item("可提"), &[]);
        let history = pool.var((ctx.len() - 1) as u16);
        let claim = pool.app(offer, history);
        let v = attest_que(
            &mut store, &mut pool, &ctx, claim, 0, item("空"), item(fails), item(holds), &mut fuel,
        ).unwrap();
        let checks = v.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(checks.len(), 2);
        assert!(checks.iter().all(|r| r.wall == Wall::LI));
        v.name()
    };
    let before = split(&old, "旧非皆可", "旧非皆否");
    let after = split(&later, "再非皆可", "再非皆否");

    // Same bright record, also visible to B. Quantify over B's choice
    // without giving the signer a posit that settles it.
    let mut ctx = on.context(&mut pool, &mut fuel).unwrap().types();
    ctx.push(pool.cst(item("然否"), &[]));
    let request = pool.cst(item("据提"), &[]);
    let history = pool.var(3);
    let seen = match names.lookup("真然") {
        Some(NameRef::Ctor { face, item, ctor }) => pool.ctor(ItemAt::new(face, item), ctor, &[]),
        _ => panic!("真然 must be a constructor"),
    };
    let willing = pool.var(0);
    let asked = pool.app(request, history);
    let asked = pool.app(asked, seen);
    let claim = pool.app(asked, willing);
    let free = attest_que(
        &mut store, &mut pool, &ctx, claim, 0, item("空"), item("非必提"), item("非必不提"), &mut fuel,
    ).unwrap();
    let checks = free.recheck(&mut store, &mut fuel).unwrap();
    assert_eq!(checks.len(), 2);
    assert!(checks.iter().all(|r| r.wall == Wall::LI));
    println!("甲停邀，乙明天能自提早班吗？撤去交班灯据，原推导为{withdrawn}，两史核对为{before}。");
    println!("补得交班灯据，亮则{yes}（能），暗则{no}（不能）。");
    println!("改问甲能否再发普通邀请，原记录已{invite}（能）。免去灯的限制，乙有垫款也{cash}（能提）。");
    println!("若甲再邀且乙接受，履约后再读到亮。追问原资格，推导仍为{late}，两史核对为{after}。");
    println!("同一交班亮据。知情者判资格为{yes}，只见旧录者判为{before}。");
    println!("乙愿意且自定有据才提。乙不在场，及时送乙则提，只送签字者则不提（{access}）。");
    println!("副本迟到，乙已及时亲见则仍提，否则不提（{delayed}）。");
    println!("乙已见亮，未问乙的意愿。能断定乙会提吗？{}。", free.name());
}

#[test]
fn a_light_at_the_wrong_time_cannot_justify_an_offer() {
    use daoli_wen_li::{LiError, Rejection};
    use daoli_wen_skin::SkinError;
    use daoli_wen_ti::CommitError;

    for sample in ["早灯", "再灯"] {
        let mut store = Store::new(WenLiLaw);
        let mut names = SkinSideTable::new();
        let mut fuel = Fuel::new(50_000_000);
        for src in [LOGIC, &records()] {
            admit_source(&mut store, &mut names, src, Skin::Zh, &mut fuel).unwrap();
        }
        // Keep the target 可提 and change just the evidence consumed by 乙可提.
        let wrong = VOICE.replace("[e : (交亮 x)]", &format!("[e : ((@ 同 1) 然否 ({sample} x) 真然)]"));
        match admit_source(&mut store, &mut names, &wrong, Skin::Zh, &mut fuel) {
            Err(SkinError::Commit { decl, error: CommitError::Law(Rejection { error, .. }), .. }) => {
                assert_eq!(decl.as_deref(), Some("can_offer"));
                assert_eq!(error, LiError::TypeMismatch);
            }
            other => panic!("expected rejection of {sample} at 乙可提, got {other:?}"),
        }
    }
}
