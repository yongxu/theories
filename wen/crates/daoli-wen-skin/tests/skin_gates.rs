//! Gates of the Wen Layer 2 skin: the native corpus admits from an empty store,
//! every unit round-trips zh → en → zh bit for bit, hidden proofs stay off the
//! face, and the law (not the skin) rejects ill-typed terms.

use daoli_wen_li::{LiError, Rejection, WenLiLaw, Xing};
use daoli_wen_skin::{
    admit_source, admit_unit, elaborate_unit, parse_term, parse_wenz, parse_wenz_with_spans,
    to_wenz_en, to_wenz_zh, unit_to_wenz, Kw, Skin, SkinError, SkinSideTable, Term, UnitNames,
    KEYWORDS,
};
use daoli_wen_ti::{CommitError, FaceId, Fuel, Role, RootId, Store};

const C0: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
const C1: &str = include_str!("../../../wen-native/01_c1_four_laws.wenz");
const C2: &str = include_str!("../../../wen-native/02_c2_emergence_and_genesis.wenz");
const C3: &str = include_str!("../../../wen-native/03_c3_compression_and_iso.wenz");
const C4: &str = include_str!("../../../wen-native/04_c4_complete_tree.wenz");
/// The native corpus, generated from wen/wen-core (tests/native_port).
const CORPUS: [&str; 5] = [C0, C1, C2, C3, C4];

fn fuel() -> Fuel {
    Fuel::new(u64::MAX)
}

fn hex(b: &[u8; 32]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}

struct Loaded {
    store: Store<Xing, WenLiLaw>,
    table: SkinSideTable,
}

fn load(srcs: &[&str], skin: Skin) -> Result<Loaded, SkinError> {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut f = fuel();
    for s in srcs {
        admit_source(&mut store, &mut table, s, skin, &mut f)?;
    }
    Ok(Loaded { store, table })
}

fn ids(l: &Loaded) -> Vec<(String, FaceId, RootId)> {
    l.table.units().iter().map(|u| (u.id.clone(), u.face, u.root)).collect()
}

#[test]
fn keyword_table_is_a_bijection() {
    let mut zh: Vec<&str> = KEYWORDS.iter().map(|k| k.1).collect();
    let mut en: Vec<&str> = KEYWORDS.iter().map(|k| k.2).collect();
    let n = KEYWORDS.len();
    zh.sort();
    zh.dedup();
    en.sort();
    en.dedup();
    assert_eq!(zh.len(), n);
    assert_eq!(en.len(), n);
    assert!(KEYWORDS.iter().any(|k| k.0 == Kw::Zi && k.1 == "子"));
}

#[test]
fn spans_track_written_terms_and_only_explicit_parameters() {
    let src = r#"(子 A|"前提 ; (出 律 藏 一|one)"|"empty")
    (子 B (格 2)
      (出 体 透 箱 箱归 (理) () : (型 零) (构 装 ([前提 : 理境]) : 箱))
      ; (出 律 藏 一|one (理) ([前提 : 理境]) : 理境 := 前提)
      (出 律 藏 一|one (理) ([命題 : 理境] [前提𠀀 : 命題])
        : (全 ([内层 : 命題]) 命題) ; type ends before the comment
        := (函 ([内层 : 命題]) 前提𠀀)   )
      (出 用 立 据 (验) () : 理境 ))"#;
    let (units, spans) = parse_wenz_with_spans(src, Skin::Zh).unwrap();
    assert_eq!(units, parse_wenz(src, Skin::Zh).unwrap());
    assert_eq!(spans.len(), 2);
    assert!(spans[0].is_empty());
    assert_eq!(spans[1].len(), 3);
    let ind = &spans[1][0];
    assert!(ind.params.is_empty());
    assert_eq!(&src[ind.name.clone()], "箱");
    assert!(ind.value.is_none());
    let law = &spans[1][1];
    assert_eq!(law.decl.start, src.rfind("(出 律").unwrap());
    assert!(src[law.decl.clone()].ends_with("前提𠀀)   )"));
    assert_eq!(&src[law.name.clone()], "一|one");
    assert_eq!(law.params.len(), 2);
    assert_eq!(&src[law.params[0].clone()], "命題");
    assert_eq!(&src[law.params[1].clone()], "前提𠀀");
    assert_eq!(law.params[1].start, src.find("前提𠀀").unwrap());
    assert_eq!(&src[law.ty.clone()], "(全 ([内层 : 命題]) 命題)");
    assert_eq!(&src[law.value.clone().unwrap()], "(函 ([内层 : 命題]) 前提𠀀)");
    let posited = &spans[1][2];
    assert_eq!(&src[posited.ty.clone()], "理境");
    assert!(posited.value.is_none());
}

#[test]
fn spans_follow_english_source_order_and_preserve_parse_errors() {
    let src = "(zi A (out lv hidden id|同 (li) ([h : P]) : P := h ; trailing\r\n))";
    let (_, spans) = parse_wenz_with_spans(src, Skin::En).unwrap();
    let id = &spans[0][0];
    assert_eq!(&src[id.name.clone()], "id|同");
    assert_eq!(&src[id.value.clone().unwrap()], "h");
    for bad in ["(zi A (out lv hidden id (li) ([h : ]) : P := h))", "(zi A|\""] {
        assert_eq!(
            parse_wenz_with_spans(bad, Skin::En).unwrap_err(),
            parse_wenz(bad, Skin::En).unwrap_err()
        );
    }
}

#[test]
fn spans_locate_the_rejected_item_even_on_type_mismatch() {
    let src = "(子 BAD (出 用 透 对 (理) () : 然否 := 真然) (出 律 藏 伪证|bogus (理) () : 空 := 真立))";
    let (_, spans) = parse_wenz_with_spans(src, Skin::Zh).unwrap();
    let Err(SkinError::Commit {
        error: CommitError::Law(Rejection { item: Some(i), error: LiError::TypeMismatch }),
        ..
    }) = with_logic(src) else {
        panic!("expected a type mismatch on the second declaration");
    };
    let bad = &spans[0][i.0 as usize];
    assert_eq!(&src[bad.decl.clone()], "(出 律 藏 伪证|bogus (理) () : 空 := 真立)");
    assert_eq!(&src[bad.ty.clone()], "空");
    assert_eq!(&src[bad.value.clone().unwrap()], "真立");
}

#[test]
fn native_corpus_admits_from_an_empty_store() {
    let l = load(&CORPUS, Skin::Zh).expect("native corpus admits");
    let units = l.table.units();
    assert_eq!(units.len(), 31, "Zi units");
    let mut decls = 0;
    let mut theorems = 0;
    for u in units {
        let zi = l.store.get(u.face).expect("committed");
        assert_eq!(zi.root(), u.root);
        decls += zi.items().len();
        theorems += zi.items().iter().filter(|m| m.role == Role::Lv).count();
        println!(
            "{:<16} items {:>3}  face {}  root {}",
            u.id,
            zi.items().len(),
            hex(&u.face.0),
            hex(&u.root.0)
        );
    }
    assert_eq!(decls, 1097, "declarations");
    assert_eq!(theorems, 541, "theorems");
    assert_eq!(l.store.len(), 31);
    // Imports name only earlier, committed units' `Out` items.
    let order: Vec<FaceId> = units.iter().map(|u| u.face).collect();
    for (k, u) in units.iter().enumerate() {
        for imp in l.store.get(u.face).unwrap().imports() {
            let pos = order.iter().position(|f| *f == imp.face).expect("import is admitted");
            assert!(pos < k, "{} imports a later unit", u.id);
        }
    }
    println!("chain {}", hex(&l.store.chain()));
}

/// The binder names (item parameters, constructor fields) of `after` that differ
/// from `before`, as (unit, item or constructor, before, after), and `after`
/// with those names put back.
fn restore_renamed_binders(before: &UnitNames, after: &UnitNames) -> (Vec<(String, String, String, String)>, UnitNames) {
    let mut out = Vec::new();
    let mut fixed = after.clone();
    for (x, y) in before.items.iter().zip(fixed.items.iter_mut()) {
        if x.params.len() == y.params.len() {
            for (p, q) in x.params.iter().zip(y.params.iter_mut()) {
                if p != q {
                    out.push((before.id.clone(), x.name.zh.clone(), p.clone(), q.clone()));
                    *q = p.clone();
                }
            }
        }
        for (c, d) in x.ctors.iter().zip(y.ctors.iter_mut()) {
            if c.fields.len() == d.fields.len() {
                for (p, q) in c.fields.iter().zip(d.fields.iter_mut()) {
                    if p != q {
                        out.push((before.id.clone(), c.name.zh.clone(), p.clone(), q.clone()));
                        *q = p.clone();
                    }
                }
            }
        }
    }
    (out, fixed)
}

#[test]
fn every_unit_round_trips_zh_en_zh_bit_identically() {
    let s1 = load(&CORPUS, Skin::Zh).expect("zh source admits");

    // store1 → en text → store2
    let mut en_text = String::new();
    for u in s1.table.units() {
        en_text.push_str(&to_wenz_en(s1.store.view(), &s1.table, u.face).expect("prints en"));
        en_text.push('\n');
    }
    let s2 = load(&[en_text.as_str()], Skin::En).expect("printed en admits");

    // store2 → zh text → store3
    let mut zh_text = String::new();
    for u in s2.table.units() {
        zh_text.push_str(&to_wenz_zh(s2.store.view(), &s2.table, u.face).expect("prints zh"));
        zh_text.push('\n');
    }
    let s3 = load(&[zh_text.as_str()], Skin::Zh).expect("printed zh admits");

    let (a, b, c) = (ids(&s1), ids(&s2), ids(&s3));
    assert_eq!(a.len(), 31);
    for ((x, y), z) in a.iter().zip(&b).zip(&c) {
        assert_eq!(x.0, y.0);
        assert_eq!(x.0, z.0);
        assert_eq!(x.1, y.1, "{}: FaceId zh→en", x.0);
        assert_eq!(x.2, y.2, "{}: RootId zh→en", x.0);
        assert_eq!(x.1, z.1, "{}: FaceId en→zh", x.0);
        assert_eq!(x.2, z.2, "{}: RootId en→zh", x.0);
    }
    assert_eq!(s1.store.chain(), s3.store.chain());

    // The printed text is a fixpoint, and the names survive the trip.
    let mut zh_again = String::new();
    for u in s3.table.units() {
        zh_again.push_str(&unit_to_wenz(s3.store.view(), &s3.table, u.face, Skin::Zh).unwrap());
        zh_again.push('\n');
    }
    assert_eq!(zh_text, zh_again);
    // The side tables agree except for binder names the printer may not use:
    // a source binder spelled like a keyword of the other skin is printed fresh
    // (`x0`, …), so the store is bit-identical but the name does not come back.
    // Each such rename is a finding about the corpus's names, pinned here.
    let mut renamed = Vec::new();
    for (u1, u3) in s1.table.units().iter().zip(s3.table.units()) {
        let (r, restored) = restore_renamed_binders(u1, u3);
        assert_eq!(u1, &restored, "side table of {}", u1.id);
        renamed.extend(r);
    }
    assert_eq!(
        renamed,
        [(
            "C4-KAIWEI".to_string(),
            "本阶立".to_string(),
            "lv".to_string(), // `lv` is the en keyword of 律
            "x0".to_string()
        )],
        "binder names lost on the zh -> en -> zh trip"
    );
    println!("zh round-trip text: {} bytes; en: {} bytes", zh_text.len(), en_text.len());
}

/// 空消命's proof `((@ 空消 零) P h)` replaced by `((@ 空归 零) (函 ([_ : 空]) P) h)`.
#[test]
fn hidden_proof_edit_keeps_face_and_moves_root() {
    let units = parse_wenz(C0, Skin::Zh).unwrap();
    let logic = &units[0];
    assert_eq!(logic.id, "C1-LOGIC");
    let mut edited = logic.clone();
    let d = edited.decls.iter_mut().find(|d| d.name.zh == "空消命").expect("空消命");
    assert!(d.value.is_some());
    d.value = Some(parse_term("((@ 空归 零) (函 ([_ : 空]) P) h)", Skin::Zh).unwrap());

    let store = Store::new(WenLiLaw);
    let table = SkinSideTable::new();
    let a = elaborate_unit(store.view(), &table, logic).unwrap();
    let b = elaborate_unit(store.view(), &table, &edited).unwrap();
    assert_eq!(a.names.face, b.names.face, "a hidden body is not on the face");
    assert_ne!(a.names.root, b.names.root, "a hidden body is in the root");

    // Both versions are admitted by the law.
    for u in [logic, &edited] {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        admit_unit(&mut store, &mut table, u, &mut fuel()).expect("admits");
    }

    // A shown body is on the face: editing 然反 (bool_neg) moves the face.
    let mut shown = logic.clone();
    let d = shown.decls.iter_mut().find(|d| d.name.zh == "然反").expect("然反");
    d.value = Some(parse_term("假然", Skin::Zh).unwrap());
    let c = elaborate_unit(store.view(), &table, &shown).unwrap();
    assert_ne!(a.names.face, c.names.face);
}

fn with_logic(extra: &str) -> Result<(), SkinError> {
    with_logic_in(extra, fuel())
}

/// [`with_logic`], admitting `extra` under the given law fuel.
fn with_logic_in(extra: &str, mut f: Fuel) -> Result<(), SkinError> {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let units = parse_wenz(C0, Skin::Zh).unwrap();
    admit_unit(&mut store, &mut table, &units[0], &mut fuel()).unwrap();
    admit_source(&mut store, &mut table, extra, Skin::Zh, &mut f).map(|_| ())
}

fn elab_msg(r: Result<(), SkinError>) -> String {
    match r {
        Err(SkinError::Elab { msg, .. }) => msg,
        other => panic!("expected an elaboration error, got {:?}", other),
    }
}

fn law_error(r: Result<(), SkinError>) -> (Option<String>, LiError) {
    match r {
        Err(SkinError::Commit { decl, error: CommitError::Law(Rejection { error, .. }), .. }) => (decl, error),
        other => panic!("expected a law rejection, got {:?}", other),
    }
}

#[test]
fn the_law_rejects_ill_typed_terms() {
    // A theorem whose proof has the wrong type.
    let (decl, e) = law_error(with_logic("(子 BAD1|\"坏一\"|\"BAD1\" (出 律 藏 伪证|bogus (理) () : 空 := 真立))"));
    assert_eq!(decl.as_deref(), Some("bogus"));
    assert_eq!(e, LiError::TypeMismatch);

    // A shown definition whose body is not of its type.
    let (_, e) = law_error(with_logic("(子 BAD2|\"坏二\"|\"BAD2\" (出 用 透 伪然|bogus_bool (理) () : 然否 := 真立))"));
    assert_eq!(e, LiError::TypeMismatch);

    // Applying a non-function.
    let (_, e) = law_error(with_logic("(子 BAD3|\"坏三\"|\"BAD3\" (出 用 透 伪用|bogus_app (理) () : 然否 := (真然 真然)))"));
    assert_eq!(e, LiError::NotAFunction);

    // A theorem whose statement is not a proposition.
    let (_, e) = law_error(with_logic("(子 BAD4|\"坏四\"|\"BAD4\" (出 律 藏 伪律|bogus_lv (理) () : 然否 := 真然))"));
    assert_eq!(e, LiError::LvNotProp);

    // A face that cites an interior item of its own unit.
    let (decl, e) = law_error(with_logic(
        "(子 BAD5|\"坏五\"|\"BAD5\" (内 用 透 私|private (理) () : 然否 := 真然) (出 用 透 露|leak (理) () : 然否 := 私))",
    ));
    assert_eq!(decl, None);
    assert!(matches!(e, LiError::FaceRefersInterior { .. }));

    // A non-positive inductive.
    let (_, e) = law_error(with_logic(
        "(子 BAD6|\"坏六\"|\"BAD6\" (出 体 透 怪|Bad 怪归|Bad.rec (理) () : (型 零) (构 怪立|Bad.mk ([f : (箭 怪 然否)]) : 怪)))",
    ));
    assert!(matches!(e, LiError::NonPositive { .. }));

    // The same theorem with a correct proof is admitted.
    with_logic("(子 GOOD|\"好\"|\"GOOD\" (出 律 藏 真证|trivial (理) () : 真 := 真立))").expect("admits");
}

#[test]
fn the_skin_refuses_what_it_cannot_name() {
    let elab = |src: &str| match with_logic(src) {
        Err(SkinError::Elab { msg, .. }) => msg,
        other => panic!("expected an elaboration error, got {:?}", other),
    };
    assert!(elab("(子 E1|\"甲\"|\"E1\" (出 用 透 甲|a (理) () : 然否 := 无此))").contains("unbound"));
    // An interior item of another unit cannot be cited (the generated corpus has
    // no `内` item, so the first unit here supplies one).
    assert!(elab(
        "(子 E2IN|\"乙内\"|\"E2IN\" (内 用 透 内甲|ia (理) ([x : 然否]) : 理境 := 真) \
         (出 用 透 外甲|oa (理) () : 理境 := 真)) \
         (子 E2|\"乙\"|\"E2\" (出 用 透 乙|b (理) ([x : 然否]) : 理境 := (内甲 x)))"
    )
    .contains("`In`"));
    // A universe-polymorphic item needs its levels.
    assert!(elab("(子 E3|\"丙\"|\"E3\" (出 用 透 丙|c (理) () : 理境 := (同 然否 真然 真然)))").contains("universe"));
    // A name cannot be declared twice.
    let r = with_logic("(子 E4|\"丁\"|\"E4\" (出 用 透 非|not2 (理) () : 理境 := 真))");
    assert!(matches!(r, Err(SkinError::Elab { .. })), "{:?}", r);
}

#[test]
fn english_skin_parses_and_top_level_zi_is_the_only_unit_opener() {
    let en = "(zi T|\"T\"|\"甲\" (out ti shown Two|二 Two.rec|二归 (li) () : (Type 0) (ctor Two.a|二甲 () : Two) (ctor Two.b|二乙 () : Two)) \
              (out yong shown flip|翻 (li) ([t : Two]) : Two := (match t : (fun ([_ : Two]) Two) [Two.a () => Two.b] [Two.b () => Two.a])))";
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    admit_source(&mut store, &mut table, en, Skin::En, &mut fuel()).expect("en unit admits");
    let u = &table.units()[0];
    assert_eq!(u.zh_label, "甲");
    let zh = to_wenz_zh(store.view(), &table, u.face).unwrap();
    assert!(zh.starts_with("(子 T|\"甲\"|\"T\""), "{}", zh);
    // Inside a declaration `子`/`zi` is a name, not a new unit: an unknown one here.
    let r = parse_wenz("(子 U (出 用 透 a (理) () : 理境 := (子 x)))", Skin::Zh).unwrap();
    assert!(matches!(&r[0].decls[0].value, Some(Term::App { .. })));
}

#[test]
fn equal_shapes_get_distinct_tags_and_faces() {
    let src = "(子 A (出 体 透 甲|A 甲归|A.rec (理) () : (型 零) (构 甲一|A.one () : 甲) (构 甲二|A.two () : 甲))) \
               (子 B (出 体 透 乙|B 乙归|B.rec (理) () : (型 零) (构 乙一|B.one () : 乙) (构 乙二|B.two () : 乙)))";
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    admit_source(&mut store, &mut table, src, Skin::Zh, &mut fuel()).expect("two equal shapes admit");
    assert_ne!(table.units()[0].face, table.units()[1].face);
    assert_eq!(table.inductive_count(), 2);
}

#[test]
fn deep_nesting_is_refused_not_overflowed() {
    let mut s = String::from("(子 D (出 用 透 深|deep (理) () : 理境 := ");
    for _ in 0..5000 {
        s.push('(');
    }
    s.push_str("理境");
    for _ in 0..5000 {
        s.push(')');
    }
    s.push_str("))");
    assert!(matches!(parse_wenz(&s, Skin::Zh), Err(SkinError::Parse { .. })));
}

#[test]
fn exponential_let_in_a_constructor_field_hits_the_step_budget() {
    // a0 := 然否, a(j+1) := (箭 aj aj): 41 lets of text whose ζ-unfolding has
    // 2^41 nodes. Every walk over it is charged, and the shared unfolding is
    // never copied, so the skin stops at its step budget in bounded memory.
    let mut field = String::from("a40");
    for j in (1..=40).rev() {
        field = format!("(若 [a{} : (型 零) := (箭 a{} a{})] {})", j, j - 1, j - 1, field);
    }
    let field = format!("(若 [a0 : (型 零) := 然否] {})", field);
    let src = format!(
        "(子 BOOM|\"爆\"|\"BOOM\" (出 体 透 爆|Boom 爆归|Boom.rec (理) () : (型 零) (构 爆立|Boom.mk ([f : {}]) : 爆)))",
        field
    );
    // Bounded law fuel: should the skin ever let this through, the law stops too.
    let msg = elab_msg(with_logic_in(&src, Fuel::new(50_000_000)));
    assert!(msg.contains("budget"), "{}", msg);
}

#[test]
fn a_wide_flat_arrow_is_refused_and_dropped_without_overflow() {
    // `(箭 理境 … 理境)` with 30 000 domains is one Π chain 30 000 deep: lowering
    // stops at the depth bound, and the chain is then freed in a loop.
    let mut ty = String::from("(箭");
    for _ in 0..30_000 {
        ty.push_str(" 理境");
    }
    ty.push(')');
    let src = format!("(子 WIDE|\"宽\"|\"WIDE\" (出 用 透 宽|wide (理) () : {} := 真然))", ty);
    let msg = elab_msg(with_logic(&src));
    assert!(msg.contains("deeper"), "{}", msg);
}

#[test]
fn an_inductive_names_itself_only_at_its_own_universes() {
    let unit = |ret: &str| {
        format!(
            "(子 BOX|\"盒\"|\"BOX\" (出 体 透 盒|Box 盒归|Box.rec [u] (理) ([A : (界 u)]) : (界 u) \
             (构 盒立|Box.mk ([a : A]) : {})))",
            ret
        )
    };
    let admit = |src: String| {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        admit_source(&mut store, &mut table, &src, Skin::Zh, &mut fuel()).map(|_| ())
    };
    admit(unit("((@ 盒 u) A)")).expect("the identity instance is admitted");
    for bad in ["((@ 盒 零) A)", "((@ 盒 u u) A)", "((@ 盒 (升 u)) A)"] {
        let msg = elab_msg(admit(unit(bad)));
        assert!(msg.contains("universe parameters"), "{}: {}", bad, msg);
    }
}

/// `甲0.{u} := Sort (u+1)`, `甲i.{u} := 甲(i-1).{max u (u+1)}`: each unfolding doubles the level.
fn level_chain(k: u32) -> String {
    let sort = |n: u32| (0..n).fold(String::from("u"), |l, _| format!("(升 {l})"));
    let mut out = String::from("(出 用 透 甲0|A0 [u] (理) () : (界 (升 (升 u))) := (界 (升 u)))\n");
    for i in 1..=k {
        let sig = sort(i + 2);
        out += &format!(
            "(出 用 透 甲{i}|A{i} [u] (理) () : (界 {sig}) := (@ 甲{} (大 u (升 u))))\n",
            i - 1
        );
    }
    out
}

#[test]
fn copied_universe_arguments_are_paid_for_while_elaborating() {
    let elaborate = |k: u32| {
        let src = format!(
            "(子 LEVEL-CHAIN|\"阶链\"|\"Level chain\"\n{}(出 用 透 问|ask (理) ([x : (@ 甲{k} 0)]) : 理境 :=\n  (析 x : (函 ([_ : (@ 甲{k} 0)]) 理境))))\n",
            level_chain(k)
        );
        let units = parse_wenz(&src, Skin::Zh).expect("the chain parses");
        let store = Store::new(WenLiLaw);
        match elaborate_unit(store.view(), &SkinSideTable::new(), &units[0]) {
            Ok(_) => panic!("a sort has no cases"),
            Err(e) => format!("{e:?}"),
        }
    };
    let short = elaborate(6);
    assert!(!short.contains("budget"), "{short}");
    // About four million nodes, small enough to build on code that does not count them.
    let long = elaborate(21);
    assert!(long.contains("reduction step budget exhausted"), "{long}");
}
