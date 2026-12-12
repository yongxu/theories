//! cargo run --manifest-path wen/Cargo.toml -p daoli-wen-dong --example placement_ask
//! Append `-- --blind` for the reader's question alone, `-- --audit` for the referee's log.
//! Rust generates the finite histories. Wen checks the finite reading laws,
//! the split and the conditional answers. It does not certify the Rust simulation.

#[path = "read_ask/transcript.rs"]
mod transcript;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use daoli_wen_dong::situation::ask;
use daoli_wen_dong::{attest_que, telescope, ItemAt, Limits, Pool, Situation, Split, Verdict};
use daoli_wen_skin::{admit_source, Skin};
use daoli_wen_ti::{Fuel, Wall};

type Line = BTreeSet<i32>;
const NEIGHBOURS: [i32; 4] = [-2, -1, 1, 2];

// Only neighbours of lit sites can light up. No boundary or observation window.
fn step(s: &Line) -> Line {
    let mut votes = BTreeMap::new();
    for &x in s {
        for d in NEIGHBOURS {
            *votes.entry(x + d).or_insert(0) += 1;
        }
    }
    votes.into_iter().filter_map(|(x, n)| (n >= 2).then_some(x)).collect()
}

fn cut(mut s: Line, x: i32) -> Line {
    assert!(s.remove(&x), "cut a dark site at {x}");
    s
}

struct Row {
    port: bool, // tick 3, site −3
    near: bool, // u
    far: bool,  // u−4
    first: bool,
    wait: bool,
    write: bool,
    report: bool,
    draw: bool,
}

// Only phase and the two local tests determine the writes. The full
// undamaged state is reserved for comparing the two tick-6 outcomes.
fn handoff(one: &Line, two: &Line, damaged: &Line, three: &Line, audit: bool) -> (bool, bool) {
    let outer = !one.contains(&-5);
    let (u, v, outlet) = if outer { (-7, -8, -9) } else { (-6, -9, -8) };
    let mut acted = three.clone();
    let left = !three.contains(&v) && !damaged.contains(&(v - 2));
    if left {
        acted.insert(v);
    }
    if !three.contains(&u) {
        acted.insert(u);
    }
    let writes = acted.len() - three.len();
    let five = step(&step(&acted));
    let report = five.contains(&(outlet - 2));
    // At the optional price in DistributedReturn, only v can place this order.
    let packet = (!left).then_some(report);
    let balance = 5 - (1 + 2 * writes + 2 * usize::from(packet.is_some()));
    let mut goal = two.clone();
    goal.extend(if outer { [-9, -6] } else { [-8, -7] });
    assert_eq!(step(&five), goal);

    let outcomes = (if outer { [-4, -3] } else { [-5, -2] }).map(|site| {
        let six = step(&cut(five.clone(), site));
        assert_eq!(six, goal);
        let seven = step(&six);
        assert_eq!(step(&seven), six);
        let recovers = step(&cut(six.clone(), outlet)) == seven;
        if recovers {
            // Same positive message, then a change AFTER the report was taken.
            let detached = if outer { [-13, -10] } else { [-12, -11] }
                .into_iter().fold(six, cut);
            assert_ne!(step(&cut(detached.clone(), outlet)), step(&detached));
        }
        recovers
    });
    assert_eq!(outcomes[0], outcomes[1]);
    if audit {
        let result = match packet {
            Some(true) => "亮",
            Some(false) => "暗",
            None => "未订",
        };
        println!("  分处动手 {writes} 写，若订第 5 拍报告则收到「{result}」，余 {balance}。第 6 拍取 {outlet}，下一拍回轨={}", outcomes[0]);
    }
    (report, outcomes[0])
}

fn replay(outer: bool, right: bool, c: i32, audit: bool) -> (Row, Line) {
    let mut seed = Line::from(if outer { [-1, 2, 7, 8] } else { [0, 1, 6, 9] });
    seed.insert(-5);
    let mut one = step(&seed);
    if one.contains(&-3) {
        one.insert(-4);
    } else {
        one.extend([-5, -2]);
    }
    let mut two = step(&one);
    let inner = two.contains(&-3);
    two.extend(if inner { [c, c + 1] } else { [c - 1, c + 2] });
    let lost = (if inner { [-4, -3] } else { [-5, -2] })[right as usize];
    let damaged = cut(two.clone(), lost);
    let three = step(&damaged);
    if audit {
        let votes: Vec<_> = NEIGHBOURS.map(|d| -5 + d).into_iter().filter(|x| damaged.contains(x)).collect();
        assert_eq!(three.contains(&-5), votes.len() >= 2);
        println!("初外={outer} 选址={c} 首删={lost} 投给 −5 的是 {votes:?}，第 3 拍 {three:?}");
    }
    let port = three.contains(&-3);
    let u = if port { -7 } else { -6 };
    // The second cut is fixed before choosing the action. Each branch supplies
    // its own tick-5 reference, including whatever new organisation it built.
    let second = if outer { -3 } else { -2 };
    let recovers = |help| {
        let mut acted = three.clone();
        if help {
            acted.insert(u);
        }
        let five = step(&step(&acted));
        let reference = step(&five);
        // Agreement with ReturnSupport.lost s true for these two actions only.
        assert_eq!(second, if five.contains(&-3) { -3 } else { -2 });
        let six = step(&cut(five, second));
        if audit {
            println!("  补={help} 再删={second} 第 6 拍 {six:?} 对照 {reference:?}");
        }
        six == reference
    };
    let (report, draw) = handoff(&one, &two, &damaged, &three, audit);
    let row = Row {
        port,
        near: three.contains(&u),
        far: three.contains(&(u - 4)),
        first: three == step(&two),
        wait: recovers(false),
        write: recovers(true),
        report,
        draw,
    };
    (row, three)
}

// Every constructor denotes one history before the decision, with both continuations.
// Only the columns below enter the finite model. There is no chosen row in it.
fn wen(rows: &[Row], yes: usize, no: usize) -> String {
    let mut src = String::from(
        "(子 PLACEMENT|\"选址\"|\"Placement\"\n(出 体 透 位史|Trial 位史归|Trial.rec (理) () : (型 零)\n",
    );
    for i in 0..rows.len() {
        writeln!(src, "(构 位迹{i}|Trial.t{i} () : 位史)").unwrap();
    }
    src.push_str(")\n");
    let bit = |v| if v { "真然" } else { "假然" };
    let columns: [(&str, fn(&Row) -> bool); 8] = [
        ("口读", |r| r.port), ("近读", |r| r.near), ("远读", |r| r.far),
        ("首复", |r| r.first), ("待复", |r| r.wait), ("补复", |r| r.write),
        ("再读", |r| r.report), ("取复", |r| r.draw),
    ];
    for (j, (name, read)) in columns.iter().enumerate() {
        writeln!(src, "(出 用 透 {name}|column_{j} (理) ([x : 位史]) : 然否 := (析 x : (函 ([_ : 位史]) 然否)").unwrap();
        for (i, row) in rows.iter().enumerate() {
            writeln!(src, "[位迹{i} () => {}]", bit(read(row))).unwrap();
        }
        src.push_str("))\n");
    }
    src.push_str("(出 用 透 补益|effective (理) ([x : 位史]) : 然否 := (然合 (然反 (待复 x)) (补复 x)))\n");
    let laws = [(1, "首复", "近读判"), (2, "补益", "远读判"),
                (6, "取复", "再读判"), (2, "取复", "旧读判取")];
    for (j, (column, answer, law)) in laws.into_iter().enumerate() {
        let (read, get) = columns[column];
        let eq = format!("((@ 同 1) 然否 ({read} x) ({answer} x))");
        writeln!(src, "(出 律 藏 {law}|decode_{j} (理) ([x : 位史]) : {eq} := (析 x : (函 ([x : 位史]) {eq})").unwrap();
        for (i, row) in rows.iter().enumerate() {
            writeln!(src, "[位迹{i} () => ((@ 同反 1) 然否 {})]", bit(get(row))).unwrap();
        }
        src.push_str("))\n");
    }
    let seen = "(合立 真 ((@ 同 1) 然否 假然 假然) 真立 ((@ 同反 1) 然否 假然))";
    src + &format!(r#"
(出 用 透 旧见|observed (理) ([x : 位史]) : 理境 :=
  (合 (然真 (然反 (口读 x))) ((@ 同 1) 然否 (近读 x) 假然)))
(出 用 透 有益|helps (理) ([x : 位史]) : 理境 := (然真 (补益 x)))
(出 律 藏 非皆益|some_fail (理) ([h : (全 ([x : 位史] [p : (旧见 x)]) (有益 x))]) : 空 :=
  (h 位迹{no} {seen}))
(出 律 藏 非皆无益|some_help (理) ([h : (全 ([x : 位史] [p : (旧见 x)]) (箭 (有益 x) 空))]) : 空 :=
  (h 位迹{yes} {seen} 真立))
(出 律 藏 首未复|not_recovered (理) ([x : 位史] [p : (旧见 x)]) : ((@ 同 1) 然否 (首复 x) 假然) :=
  ((@ 同传 1) 然否 (首复 x) (近读 x) 假然
    ((@ 同对 1) 然否 (近读 x) (首复 x) (近读判 x))
    (合右 (然真 (然反 (口读 x))) ((@ 同 1) 然否 (近读 x) 假然) p)))
(出 律 藏 补问|follow_up (理) ([x : 位史] [p : (旧见 x)] [q : (然真 (远读 x))]) :
  (合 (旧见 x) (有益 x)) :=
  (合立 (旧见 x) (有益 x) p ((@ 同延 1) 然否 然真 (远读 x) (补益 x) (远读判 x) q)))
(出 律 藏 再问|reuse (理) ([x : 位史] [q : (然真 (远读 x))]) : (然真 (取复 x)) :=
  ((@ 同延 1) 然否 然真 (远读 x) (取复 x) (旧读判取 x) q))
)
(子 READING|"读数"|"Reading"
(出 用 立 本案|current_trial (验) () : 位史)
(出 用 立 原读|original_reading (验) () : (旧见 本案))
(出 用 立 补读|extra_reading (验) () : (然真 (远读 本案)))
)
"#)
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let audit = match args.as_slice() {
        [] => false,
        [arg] if arg == "--blind" => false,
        [arg] if arg == "--audit" => true,
        _ => panic!("usage: placement_ask [--blind | --audit]"),
    };
    println!("每拍，距离 1 或 2 的四邻至少两处亮，下一拍这里才亮且必亮。");
    println!("内相开局。第 2 拍亮点为 {{−4,−3,0,1,6,9}} 加 c,c+1，c 取 −8、−12、−16 之一，随即删 −4 或 −3。");
    println!("第 3 拍只知 −3、−6 都暗。与未删相比，整线已恢复吗？");
    println!("此刻等或点亮 −6。第 5 拍删 −2，拿第 6 拍与各自不再删的整线比较。补能把失败变成恢复吗？");
    println!("若需再问一格，问哪里？无预告，每拍传两格，能赶上第 3 拍在 −6 动手吗？");
    if args.first().is_some_and(|arg| arg == "--blind") {
        return;
    }

    let mut rows = Vec::new();
    for outer in [false, true] {
        for c in [-8, -12, -16] {
            let [(a, left), (b, right)] = [false, true].map(|r| replay(outer, r, c, audit));
            assert_eq!(left, right, "tick 3 depends on the first cut at {c}, outer={outer}");
            rows.extend([a, b]);
        }
    }
    assert_eq!(rows.len(), 12);
    let find = |help| rows.iter().position(|r| !r.port && !r.near && (!r.wait && r.write) == help).unwrap();
    let (yes, no) = (find(true), find(false));
    assert!(rows[yes].far && !rows[no].far);
    assert!(!rows[no].wait && !rows[no].write);

    let (mut store, mut names) = transcript::load_corpus().unwrap();
    let mut fuel = Fuel::new(50_000_000);
    admit_source(&mut store, &mut names, &wen(&rows, yes, no), Skin::Zh, &mut fuel).unwrap();
    let item = |name| {
        let (face, idx) = names.item_by_name(name).unwrap();
        ItemAt::new(face, idx)
    };
    let mut pool = Pool::new();
    let past = telescope(store.view(), &mut pool, item("首未复"), Split::At(2), &mut fuel).unwrap();
    let next = telescope(store.view(), &mut pool, item("补问"), Split::At(3), &mut fuel).unwrap();
    let later = telescope(store.view(), &mut pool, item("再问"), Split::At(2), &mut fuel).unwrap();
    let helps = pool.cst(item("有益"), &[]);
    let x = pool.var(1); // context [x : 位史, p : 旧见 x]
    let claim = pool.app(helps, x);
    let split = attest_que(
        &mut store, &mut pool, &past.types(), claim, 0, item("空"), item("非皆益"), item("非皆无益"), &mut fuel,
    ).unwrap();
    assert_eq!(split.recheck(&mut store, &mut fuel).unwrap().len(), 2);

    let mut full = Situation::new();
    for name in ["本案", "原读", "补读"] {
        full.push(store.view(), &mut pool, item(name), Some(name.into()), &mut fuel).unwrap();
    }
    let cached = full.without(&pool, item("原读")).unwrap();
    let old = full.without(&pool, item("补读")).unwrap();
    let mut read = |law, evidence| {
        let answers = ask(&mut store, &mut pool, law, evidence, &Limits::default(), &mut fuel).unwrap();
        assert_eq!(answers.len(), 1);
        let answer = answers.into_iter().next().unwrap();
        let receipts = answer.verdict.recheck(&mut store, &mut fuel).unwrap();
        assert_eq!(receipts.len(), 1);
        assert_eq!(receipts[0].wall, Wall::YAN);
        answer
    };
    let diagnosis = read(&past, &old);
    let confirmed = read(&next, &full);
    let withdrawn = read(&next, &old);
    assert!(diagnosis.verdict.is_ding() && confirmed.verdict.is_ding());
    assert!(matches!(withdrawn.verdict, Verdict::Wei(_)));
    assert_eq!(withdrawn.missing, [2]);
    let reused = read(&later, &cached);
    assert!(reused.verdict.is_ding());

    println!("首损已恢复吗？{}，没有。", diagnosis.verdict.name());
    println!("原读能判补有用吗？{}。同样两格暗，一例等败补成，另一例等补皆败。", split.name());
    println!("改问第 3 拍的 −10。若暗，补也无效。若亮，{}，补有用。", confirmed.verdict.name());
    println!("撤去亮读，后一条推导为{}，还欠 −10 亮的证据。", withdrawn.verdict.name());
    let arrival = 3 + i32::abs(-10 - (-6)) / 2;
    assert!(arrival > 3);
    println!("报告最早第 {arrival} 拍到，已迟。不能据此下第 3 拍的命令。");
    println!("换成分处动手，保留同一条第 3 拍亮读。第 6 拍取走新组左点还能回轨吗？{}，能。", reused.verdict.name());
    println!("成立条件包括第 5 拍按约单删，报告后支撑仍在。撤掉支撑，同样的亮读就会误导。");
    println!("Rust 复算整线轨迹。《文》核验有限表上的四条等式、相反见证和带观测前提的推导。");
}
