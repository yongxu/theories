//! cargo run --manifest-path wen/Cargo.toml -p daoli-wen-dong --example reference_ask
//! Only --blind goes to the reader. --source shows one native Wen derivation.
use std::fmt::Write;

use daoli_wen_dong::situation::{ask, support};
use daoli_wen_dong::{attest_que, telescope, ItemAt, Limits, Pool, Situation, Split, Verdict};
use daoli_wen_li::WenLiLaw;
use daoli_wen_skin::{admit_source, Skin, SkinSideTable};
use daoli_wen_ti::{Fuel, Store, Wall};

const PAPER: &str = include_str!("../../../../docs/design/direction-review/encounter-reference/reader/paper.zh.md");
const ROWS: &str = include_str!("../../../../docs/design/direction-review/encounter-reference/rows.txt");
const LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");

fn bit(b: bool) -> &'static str {
    if b { "真然" } else { "假然" }
}

// EncounterReference.checkedRows proves these exact rows. No selected
// constructor or source name goes into the reader's situation.
fn source(now: bool, prev: bool) -> String {
    let rows: Vec<[bool; 5]> = ROWS.lines().map(|line| {
        let bytes: [u8; 5] = line.as_bytes().try_into().unwrap();
        bytes.map(|b| match b { b'0' => false, b'1' => true, _ => panic!("invalid bit") })
    }).collect();
    assert_eq!(rows.len(), 8);
    let mut src = String::from(
        "(子 VISITS|\"来访\"|\"Visits\"\n(出 体 透 访史|History 访归|History.rec (理) () : (型 零)\n",
    );
    for i in 0..rows.len() {
        writeln!(src, "(构 访{i}|History.h{i} () : 访史)").unwrap();
    }
    src.push_str(")\n");
    for (j, name) in ["初源", "前源", "今源", "前读", "今读"].iter().enumerate() {
        writeln!(src, "(出 用 透 {name}|column{j} (理) ([x : 访史]) : 然否 := (析 x : (函 ([_ : 访史]) 然否)").unwrap();
        for (i, row) in rows.iter().enumerate() {
            writeln!(src, "[访{i} () => {}]", bit(row[j])).unwrap();
        }
        src.push_str("))\n");
    }
    // The targets compare sources. The decoders below use readings alone.
    src.push_str(r#"
(出 用 透 相同|same (理) ([a : 然否] [b : 然否]) : 然否 := (然反 (然异 a b)))
(出 用 透 同初|as_first (理) ([x : 访史]) : 然否 := (相同 (今源 x) (初源 x)))
(出 用 透 同前|as_previous (理) ([x : 访史]) : 然否 := (相同 (今源 x) (前源 x)))
(出 用 透 如前|repeat_visit (理) ([x : 访史]) : 理境 := (然真 (同前 x)))
"#);
    for (j, target, decoder) in [(0, "初", "(今读 x)"), (1, "前", "(相同 (今读 x) (前读 x))")] {
        let eq = format!("((@ 同 1) 然否 (同{target} x) {decoder})");
        writeln!(src, "(出 律 藏 读{target}|decode{j} (理) ([x : 访史]) : {eq} := (析 x : (函 ([x : 访史]) {eq})").unwrap();
        for (i, row) in rows.iter().enumerate() {
            writeln!(src, "[访{i} () => ((@ 同反 1) 然否 {})]", bit(row[2] == row[j])).unwrap();
        }
        src.push_str("))\n");
    }
    let witness = |same| rows.iter().position(|r| r[4] == now && (r[2] == r[1]) == same).unwrap();
    let (yes, no) = (witness(true), witness(false));
    let (answer, n, p) = (bit(now == prev), bit(now), bit(prev));
    src + &format!(r#"
(出 用 透 今见|seen (理) ([x : 访史]) : 理境 := ((@ 同 1) 然否 (今读 x) {n}))
(出 用 透 前见|saved (理) ([x : 访史]) : 理境 := ((@ 同 1) 然否 (前读 x) {p}))
(出 律 藏 非尽同|not_all (理) ([h : (全 ([x : 访史] [a : (今见 x)]) (如前 x))]) : 空 :=
  (h 访{no} ((@ 同反 1) 然否 {n})))
(出 律 藏 非尽异|not_none (理) ([h : (全 ([x : 访史] [a : (今见 x)]) (箭 (如前 x) 空))]) : 空 :=
  (h 访{yes} ((@ 同反 1) 然否 {n}) 真立))
(出 律 藏 判初|first_answer (理) ([x : 访史] [a : (今见 x)]) : ((@ 同 1) 然否 (同初 x) {n}) :=
  ((@ 同传 1) 然否 (同初 x) (今读 x) {n} (读初 x) a))
(出 律 藏 判前|previous_answer (理) ([x : 访史] [a : (今见 x)] [b : (前见 x)]) :
  ((@ 同 1) 然否 (同前 x) {answer}) :=
  ((@ 同传 1) 然否 (同前 x) (相同 (今读 x) (前读 x)) {answer} (读前 x)
    ((@ 同双映 1 1 1) 然否 然否 然否 相同 (今读 x) {n} (前读 x) {p} a b)))
)
(子 RECORDS|"记录"|"Records"
(出 用 立 本案|trial (验) () : 访史)
(出 用 立 本次|current (验) () : (今见 本案))
(出 用 立 上次|previous (验) () : (前见 本案))
)
"#)
}

fn check(now: bool, prev: bool) {
    // Each possible reply has its own store. No conflicting observations.
    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    admit_source(&mut store, &mut names, LOGIC, Skin::Zh, &mut fuel).unwrap();
    admit_source(&mut store, &mut names, &source(now, prev), Skin::Zh, &mut fuel).unwrap();
    let item = |name| {
        let (face, idx) = names.item_by_name(name).unwrap();
        ItemAt::new(face, idx)
    };
    let mut pool = Pool::new();
    let first = telescope(store.view(), &mut pool, item("判初"), Split::At(2), &mut fuel).unwrap();
    let last = telescope(store.view(), &mut pool, item("判前"), Split::At(3), &mut fuel).unwrap();
    let mut both = Situation::new();
    for name in ["本案", "本次", "上次"] {
        both.push(store.view(), &mut pool, item(name), Some(name.into()), &mut fuel).unwrap();
    }
    let only_now = both.without(&pool, item("上次")).unwrap();
    let mut read = |law, evidence: &Situation| {
        let answers = ask(&mut store, &mut pool, law, evidence, &Limits::default(), &mut fuel).unwrap();
        assert_eq!(answers.len(), 1);
        let answer = answers.into_iter().next().unwrap();
        let receipts = answer.verdict.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(receipts.len(), 1);
        assert_eq!(receipts[0].wall, Wall::YAN);
        let used = support(store.view(), answer.witness().unwrap(), &[], &mut fuel).unwrap();
        assert_eq!(used.posits, evidence.items());
        answer
    };
    let a = read(&first, &only_now);
    let b = read(&last, &both);
    let withdrawn = read(&last, &only_now);
    assert!(a.verdict.is_ding() && b.verdict.is_ding());
    assert!(matches!(withdrawn.verdict, Verdict::Wei(_)));
    assert_eq!(withdrawn.missing, [2]);

    // Same context as 判初, different claim. Failure of search alone
    // would not license 缺: the two opposing witnesses are checked here.
    let repeat = pool.cst(item("如前"), &[]);
    let history = pool.var(1);
    let claim = pool.app(repeat, history);
    let split = attest_que(
        &mut store, &mut pool, &first.types(), claim, 0, item("空"),
        item("非尽同"), item("非尽异"), &mut fuel,
    ).unwrap();
    let receipts = split.recheck(&mut store, &mut fuel).unwrap();
    assert_eq!(receipts.len(), 2);
    assert!(receipts.iter().all(|r| r.wall == Wall::LI));

    let light = |b| if b { "全暗" } else { "有光" };
    let truth = |b| if b { "是" } else { "否" };
    println!("本次{}。与最初同源？{}（{}）。与上次同源？{}。问得上次{}，{}（{}）。撤掉上次记录，这条推导为{}。",
        light(now), a.verdict.name(), truth(now), split.name(), light(prev),
        b.verdict.name(), truth(now == prev), withdrawn.verdict.name());
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [] => {
            for now in [true, false] {
                for prev in [true, false] {
                    check(now, prev);
                }
            }
        }
        [flag] if flag == "--blind" => print!("{PAPER}"),
        [flag] if flag == "--source" => print!("{}", source(true, false)),
        _ => panic!("usage: reference_ask [--blind | --source]"),
    }
}

#[test]
fn replacing_previous_with_first_breaks_the_decoder() {
    use daoli_wen_li::{LiError, Rejection};
    use daoli_wen_skin::SkinError;
    use daoli_wen_ti::CommitError;

    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    admit_source(&mut store, &mut names, LOGIC, Skin::Zh, &mut fuel).unwrap();
    // Change only the referent in 同前, retaining the readings and proof.
    let wrong = source(true, false).replace("(相同 (今源 x) (前源 x))", "(相同 (今源 x) (初源 x))");
    match admit_source(&mut store, &mut names, &wrong, Skin::Zh, &mut fuel) {
        Err(SkinError::Commit { decl, error: CommitError::Law(Rejection { error, .. }), .. }) => {
            assert_eq!(decl.as_deref(), Some("decode1"));
            assert_eq!(error, LiError::TypeMismatch);
        }
        other => panic!("expected the law to reject 读前, got {other:?}"),
    }
}
