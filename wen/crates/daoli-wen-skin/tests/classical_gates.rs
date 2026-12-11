//! Gates of the classical skin, stage 0 (signatures).
//!
//! The corpus is `wen/wen-native/*.wenz` (generated from wen/wen-core by
//! tests/native_port): 31 units, 1097 items, 541 laws. For
//! every item the signature is said in bracketless classical Chinese from the
//! checked nodes, read back, grafted in place of the bracketed signature and
//! elaborated again: the unit's `FaceId` and `RootId` must be bit-identical.
//! The grammar these gates hold the code to is `CLASSICAL.md`.

use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_skin::classical::{
    is_local_name, lex, local_name, numeral, numeral_value, parse_signature, parse_signature_deterministic, readings,
    signature_to_classical, unit_signatures_to_classical, unit_signatures_with, Admission, Ck, ClassicalError, ClassicalSig, Lexicon, NamingKind,
    Notation, SigKind, Tok, CLASSICAL_KEYWORDS, READINGS_BUDGET, TRUNK_NOTATION,
};
use daoli_wen_skin::{
    admit_source, admit_unit, candidate_to_wenz, elaborate_unit, parse_wenz, unit_to_wenz, DeclAst, Skin, SkinError,
    SkinSideTable, Term, UnitAst, UnitNames,
};
use daoli_wen_ti::{Fuel, Reach, Role, Store};

const C0: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
const C1: &str = include_str!("../../../wen-native/01_c1_four_laws.wenz");
const C2: &str = include_str!("../../../wen-native/02_c2_emergence_and_genesis.wenz");
const C3: &str = include_str!("../../../wen-native/03_c3_compression_and_iso.wenz");
const C4: &str = include_str!("../../../wen-native/04_c4_complete_tree.wenz");
const CORPUS: [&str; 5] = [C0, C1, C2, C3, C4];

fn fuel() -> Fuel {
    Fuel::new(u64::MAX)
}

struct Loaded {
    store: Store<Xing, WenLiLaw>,
    table: SkinSideTable,
}

/// (a) The corpus loader: the native corpus admitted from an empty store.
fn load() -> Loaded {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut f = fuel();
    for s in CORPUS {
        admit_source(&mut store, &mut table, s, Skin::Zh, &mut f).expect("native corpus admits");
    }
    Loaded { store, table }
}

fn corpus_asts() -> Vec<UnitAst> {
    CORPUS.iter().flat_map(|s| parse_wenz(s, Skin::Zh).expect("corpus parses")).collect()
}

/// What happened to one item.
struct Row {
    unit: String,
    face: daoli_wen_ti::FaceId,
    idx: usize,
    name: String,
    /// The classical text, or why the printer refused.
    printed: Result<ClassicalSig, ClassicalError>,
    /// `Some(Ok)` when the text read back to the same face and root,
    /// `Some(Err)` with the reason when it did not, `None` when nothing was printed.
    reread: Option<Result<(), String>>,
}

/// Does `unit`, elaborated over the units admitted so far, seal to `want`?
fn same(store: &Store<Xing, WenLiLaw>, table: &SkinSideTable, unit: &UnitAst, want: &UnitNames) -> Result<(), String> {
    match elaborate_unit(store.view(), table, unit) {
        Ok(e) if e.names.face == want.face && e.names.root == want.root => Ok(()),
        Ok(e) if e.names.face == want.face => Err(String::from("same face, different root")),
        Ok(_) => Err(String::from("different face")),
        Err(e) => Err(format!("does not elaborate: {:?}", e)),
    }
}

/// (b) The round-trip harness: print every signature, read it back, graft it
/// and compare the sealed unit with the original, bit for bit.
///
/// The classical text is printed from the full store. It is read back against
/// a second store that holds only the units before the one in hand, so the
/// elaborator sees exactly what it saw for the bracketed source. The body of
/// each declaration stays the bracketed one: only the signature is replaced.
fn round_trip() -> Vec<Row> {
    round_trip_with(&Notation::new())
}

fn round_trip_with(notation: &Notation) -> Vec<Row> {
    let full = load();
    let asts = corpus_asts();
    assert_eq!(asts.len(), full.table.units().len());
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut rows = Vec::new();
    for (unit, want) in asts.iter().zip(full.table.units()) {
        assert_eq!(unit.id, want.id);
        let sigs = unit_signatures_with(full.store.view(), &full.table, want.face, notation).expect("unit decodes");
        assert_eq!(sigs.len(), unit.decls.len());
        let mut grafts: Vec<Option<Result<DeclAst, String>>> = Vec::new();
        for (j, (sig, decl)) in sigs.iter().zip(&unit.decls).enumerate() {
            let lexicon = Lexicon::visible(full.store.view(), &full.table, want.face, j).with_notation(notation);
            grafts.push(sig.as_ref().ok().map(|s| {
                parse_signature(&s.text, &lexicon).and_then(|it| it.graft(decl)).map_err(|e| e.to_string())
            }));
        }
        // Every re-read signature at once.
        let mut all = unit.clone();
        for (d, g) in all.decls.iter_mut().zip(&grafts) {
            if let Some(Ok(g)) = g {
                *d = g.clone();
            }
        }
        let whole = same(&store, &table, &all, want);
        for (j, (sig, g)) in sigs.into_iter().zip(grafts).enumerate() {
            let reread = match g {
                None => None,
                Some(Err(e)) => Some(Err(e)),
                Some(Ok(_)) if whole.is_ok() => Some(Ok(())),
                // The unit as a whole differs: find which item, one at a time.
                Some(Ok(g)) => {
                    let mut one = unit.clone();
                    one.decls[j] = g;
                    Some(same(&store, &table, &one, want))
                }
            };
            rows.push(Row {
                unit: unit.id.clone(),
                face: want.face,
                idx: j,
                name: unit.decls[j].name.zh.clone(),
                printed: sig,
                reread,
            });
        }
        admit_unit(&mut store, &mut table, unit, &mut fuel()).expect("original unit admits");
    }
    rows
}

fn naming_counts(rows: &[Row]) -> (usize, usize, [usize; 3]) {
    let (mut with_steps, mut steps, mut kinds) = (0, 0, [0usize; 3]);
    for s in rows.iter().filter_map(|r| r.printed.as_ref().ok()) {
        steps += s.naming.len();
        with_steps += (!s.naming.is_empty()) as usize;
        for k in &s.naming {
            kinds[match k {
                NamingKind::Application => 0,
                NamingKind::Clause => 1,
                NamingKind::Head => 2,
            }] += 1;
        }
    }
    (with_steps, steps, kinds)
}

#[test]
#[ignore = "prints every classical signature of the corpus (run with --ignored --nocapture)"]
fn dump_every_classical_signature() {
    let rows = round_trip();
    for r in &rows {
        println!("── {} · {}", r.unit, r.name);
        match &r.printed {
            Ok(s) => {
                print!("{}", s.text);
                match &r.reread {
                    Some(Ok(())) => println!("   [same face and root; naming steps {}]", s.naming.len()),
                    Some(Err(e)) => println!("   [NOT THE SAME: {}]", e),
                    None => {}
                }
            }
            Err(e) => println!("   [REFUSED: {}]", e),
        }
    }
    let printed = rows.iter().filter(|r| r.printed.is_ok()).count();
    let back = rows.iter().filter(|r| matches!(r.reread, Some(Ok(())))).count();
    let (with_steps, steps, kinds) = naming_counts(&rows);
    println!(
        "items {}  printed {}  read back to the same face and root {}  with naming steps {}  naming steps {} (application {}, clause {}, head {})",
        rows.len(),
        printed,
        back,
        with_steps,
        steps,
        kinds[0],
        kinds[1],
        kinds[2]
    );
}

/// The gate of this stage: every one of the 1097 signatures is said, and what
/// is said reads back to the same face and the same root.
#[test]
fn every_signature_reads_back_to_the_same_face_and_root() {
    let rows = round_trip();
    assert_eq!(rows.len(), 1097, "items");
    let laws = rows.iter().filter(|r| matches!(&r.printed, Ok(s) if s.kind == SigKind::Law)).count();
    let inds = rows.iter().filter(|r| matches!(&r.printed, Ok(s) if s.kind == SigKind::Ind)).count();
    let mut bad = Vec::new();
    for r in &rows {
        match (&r.printed, &r.reread) {
            (Ok(_), Some(Ok(()))) => {}
            (Ok(_), Some(Err(e))) => bad.push(format!("{} · {}: {}", r.unit, r.name, e)),
            (Err(e), _) => bad.push(format!("{} · {}: refused: {}", r.unit, r.name, e)),
            (Ok(_), None) => bad.push(format!("{} · {}: not re-read", r.unit, r.name)),
        }
    }
    // The list of signatures that cannot be said or read back is a result of
    // this stage. On this corpus it is empty.
    assert!(bad.is_empty(), "signatures that are not said or not read back:\n{}", bad.join("\n"));
    assert_eq!(laws, 541, "laws");
    assert_eq!(inds, 66, "inductive types");
}

/// How many signatures need a naming step, and why. A change here is a change
/// of the grammar or of the printer's choices and must be deliberate.
#[test]
fn the_naming_steps_of_the_corpus_are_counted() {
    let rows = round_trip();
    let (with_steps, steps, kinds) = naming_counts(&rows);
    assert_eq!((with_steps, steps), (250, 840), "signatures with a naming step, naming steps");
    assert_eq!(kinds, [517, 315, 8], "application, clause, head");
    let mut levels = 0;
    let mut sort_levels = 0;
    let mut characters = 0;
    for r in &rows {
        let s = r.printed.as_ref().unwrap();
        characters += chars(&s.text);
        for words in s.tokens.windows(3) {
            if words[0] == Tok::Kw(Ck::Rank) {
                assert_eq!(words[1], Tok::Kw(Ck::Poss));
                levels += 1;
                sort_levels += matches!(words[2], Tok::Kw(Ck::Type | Ck::Sort)) as usize;
            }
        }
    }
    assert_eq!((levels, sort_levels, characters), (3900, 861, 104_266));
}

/// Zero Western skeleton: Han characters, the four stops and line breaks only.
#[test]
fn the_printed_text_has_no_western_skeleton() {
    let l = load();
    let mut chars = 0usize;
    for u in l.table.units() {
        for sig in unit_signatures_to_classical(l.store.view(), &l.table, u.face).unwrap() {
            let s = sig.expect("prints");
            for c in s.text.chars() {
                chars += 1;
                let ok = c == '\n' || matches!(c, '。' | '，' | '、' | '；') || ('\u{4e00}'..='\u{9fff}').contains(&c);
                assert!(ok, "{}: `{}` (U+{:04X}) in\n{}", s.name, c, c as u32, s.text);
            }
            assert!(s.tokens.iter().all(|t| !matches!(t, Tok::Global(n) | Tok::Local(n) | Tok::Decl(n) if n.is_ascii())));
        }
    }
    assert!(chars > 10_000);
}

/// (c) The five worked examples of `CLASSICAL.md`, pinned character for character.
#[test]
fn the_five_worked_examples_are_pinned() {
    let l = load();
    let say = |name: &str| signature_to_classical(l.store.view(), &l.table, name).expect("prints").text;

    // 1. 闭蕴破证: a telescope with data after hypotheses, and a conclusion
    //    whose non-final arguments are clauses (three naming steps).
    assert_eq!(
        say("闭蕴破证"),
        "立律曰闭蕴破证。\n\
         设阶甲。\n\
         凡乙属甲阶之型，丙属自乙至乙至理境之映，丁属自乙至理境之映，戊、己属乙，\n\
         若丙于戊与己且丁于戊且非于丁于己，\n\
         凡庚属自乙至理境之映，\n\
         若甲阶之闭于乙与丙与庚，\n\
         令辛为若凡壬属乙，若庚于壬则丁于壬；则非于庚于戊；\n\
         令壬为若凡癸属乙，若丁于癸则庚于癸；则庚于己；\n\
         令癸为凡丑属乙，若丁于丑则庚于丑；\n\
         则合于辛与合于壬与非于合于癸与凡丑属乙，若庚于丑则丁于丑。\n"
    );

    // 2. 大极敛: a higher-order argument (丙, a map of predicates) applied
    //    inside a hypothesis to a partial application.
    assert_eq!(
        say("大极敛"),
        "立律曰大极敛。\n\
         设阶甲。\n\
         凡乙属甲阶之型，丙属自自乙至理境之映至乙至理境之映，\n\
         若甲阶之单调算子于乙与丙，\n\
         凡丁属乙，\n\
         若丙于乙、丙之甲阶之大极与丁，\n\
         则甲阶之大极于乙与丙与丁。\n"
    );

    // 3. 扩窗分异: quantifiers nested inside hypotheses (a ∀ hypothesis, and
    //    an ∃ over a predicate whose body holds a ∀).
    assert_eq!(
        say("扩窗分异"),
        "立律曰扩窗分异。\n\
         设阶甲。\n\
         凡乙属甲阶之型，丙、丁属自乙至乙至理境之映，戊属自乙至理境之映，\n\
         若凡己、庚属乙，若丁于己与庚则丙于己与庚；\n\
         凡己、庚属乙，\n\
         若丙于己与庚且戊于己且非于戊于庚\n\
         且升甲阶之有于自乙至理境之映与函辛属自乙至理境之映，合于乙、丁、辛之甲阶之闭与凡壬属乙，令癸为若辛于壬则戊于壬；合于癸与若戊于壬则辛于壬；\n\
         令辛为凡壬属自乙至理境之映，若甲阶之闭于乙与丙与壬则甲阶之闭于乙与丁与壬；\n\
         令壬为非于升甲阶之有于自乙至理境之映与函癸属自乙至理境之映，合于乙、丙、癸之甲阶之闭与凡丑属乙，令寅为若癸于丑则戊于丑；合于寅与若戊于丑则癸于丑；\n\
         则合于辛与合于壬与合于己、庚之丁之非与升甲阶之有于乙与函癸属乙，升甲阶之有于乙与函丑属乙，合于癸、丑之丙与癸、丑之丁之非。\n"
    );

    // 4. 依次: a definition whose type depends on its last parameter.
    assert_eq!(
        say("依次"),
        "立定曰依次。\n\
         设阶甲、乙。\n\
         入丙属甲阶之型，丁属自丙至乙阶之型之映，戊属甲、乙阶之依积于丙与丁，属丁于丙、丁、戊之甲、乙阶之依首。\n"
    );

    // 5. 量: an inductive with one constructor of nine fields, five of them laws.
    assert_eq!(
        say("量"),
        "立型曰量。\n\
         设阶甲。\n\
         入乙属甲阶之型，属甲阶之型。\n\
         其构曰量立，属凡丙属乙，丁属自乙至乙至乙之映，戊属自乙至乙至理境之映，己属乙，\n\
         若凡庚属乙，戊于庚与庚；\n\
         且凡庚、辛、壬属乙，若戊于庚与辛且戊于辛与壬则戊于庚与壬；\n\
         且凡庚属乙，升甲阶之同于乙与丙、庚之丁与庚；\n\
         且凡庚属乙，升甲阶之同于乙与庚、丙之丁与庚；\n\
         且凡庚、辛、壬、癸属乙，若戊于庚与辛且戊于壬与癸则戊于庚、壬之丁与辛、癸之丁；\n\
         则量于乙。\n\
         其归曰量归。\n"
    );
}

/// The units before `unit_id` admitted into a fresh store, with the unit itself.
fn before(unit_id: &str) -> (Store<Xing, WenLiLaw>, SkinSideTable, UnitAst) {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    for u in corpus_asts() {
        if u.id == unit_id {
            return (store, table, u);
        }
        admit_unit(&mut store, &mut table, &u, &mut fuel()).expect("admits");
    }
    panic!("no unit {}", unit_id);
}

/// `unit_id` with the signature of `decl` replaced by what `text` says.
fn with_text(full: &Loaded, unit: &UnitAst, decl: &str, text: &str) -> Result<UnitAst, ClassicalError> {
    let lexicon = Lexicon::from_table(&full.table);
    let item = parse_signature(text, &lexicon)?;
    let mut out = unit.clone();
    let d = out.decls.iter_mut().find(|d| d.name.zh == decl).expect("declaration");
    *d = item.graft(d)?;
    Ok(out)
}

/// The reader does not lean on the printer: other local names, no line
/// breaks, and a naming step the printer would not write all read to the same
/// face and root.
#[test]
fn hand_written_text_reads_to_the_same_face() {
    let full = load();
    for (unit_id, decl, text) in [
        ("C1-LOGIC", "空消命", "立律曰空消命。凡丙属理境，若空则丙。"),
        // another universe name, one group per binder, `若…，若…` for `若…且…`
        ("C1-LOGIC", "同延", "立律曰同延。设阶壬。凡甲属壬阶之界，乙属自甲至理境之映，丙属甲，丁属甲，若壬阶之同于甲与丙与丁，若乙于丙，则乙于丁。"),
        ("C1-NAT", "加零右", "立律曰加零右。凡甲属数，令乙为数加于甲与数零；一阶之同于数与乙与甲。"),
        ("C1-NAT", "加换", "立律曰加换。\n凡甲、乙属数，\n令丙为甲、乙之数加；令丁为乙、甲之数加；\n一阶之同于数与丙与丁。"),
        ("C1-NAT", "数", "立型曰数。属零阶之型。其构曰数零，属数。其构曰数继，属自数至数之映。"),
    ] {
        let (store, table, unit) = before(unit_id);
        let want = full.table.unit_by_id(unit_id).unwrap();
        let u = with_text(&full, &unit, decl, text).unwrap_or_else(|e| panic!("{}: {}", decl, e));
        same(&store, &table, &u, want).unwrap_or_else(|e| panic!("{}: {}", decl, e));
    }
}

/// What is written is what is checked: a changed statement gives another face,
/// and the law refuses the unchanged proof for it.
#[test]
fn a_changed_statement_changes_the_face_and_the_law_refuses_the_proof() {
    let full = load();
    let (mut store, mut table, unit) = before("C2-HORIZON");
    let want = full.table.unit_by_id("C2-HORIZON").unwrap();
    let text = signature_to_classical(full.store.view(), &full.table, "闭蕴破证").unwrap().text;
    // The printed text itself reads back.
    same(&store, &table, &with_text(&full, &unit, "闭蕴破证", &text).unwrap(), want).unwrap();
    for (from, to) in [
        // drop a negation in the conclusion
        ("则非于庚于戊；", "则庚于戊；"),
        // swap the two witnesses in a hypothesis
        ("若丙于戊与己且", "若丙于己与戊且"),
        // weaken a hypothesis: drop 非
        ("且非于丁于己，", "且丁于己，"),
        // another universe level
        ("凡乙属甲阶之型，", "凡乙属升甲阶之型，"),
    ] {
        assert!(text.contains(from), "{}", from);
        let changed = with_text(&full, &unit, "闭蕴破证", &text.replace(from, to)).expect("still well formed");
        assert_eq!(same(&store, &table, &changed, want), Err(String::from("different face")), "{} → {}", from, to);
        match admit_unit(&mut store, &mut table, &changed, &mut fuel()) {
            Err(SkinError::Commit { decl, .. }) => {
                assert_eq!(decl.as_deref(), Some("agree_refutes_closed_cert"), "{} → {}", from, to)
            }
            other => panic!("{} → {}: the law should refuse, got {:?}", from, to, other.map(|_| ())),
        }
    }
    // A missing naming step is not an error of form: `于` runs to the end of
    // the frame, so the text says something else, and the face shows it.
    let (store, table, nat) = before("C1-NAT");
    let greedy = "立律曰加换。凡甲、乙属数，一阶之同于数与数加于甲与乙与数加于乙与甲。";
    let changed = with_text(&full, &nat, "加换", greedy).expect("well formed");
    assert_eq!(
        same(&store, &table, &changed, full.table.unit_by_id("C1-NAT").unwrap()),
        Err(String::from("different face"))
    );
}

/// Fail closed: each of these is refused with the code `CLASSICAL.md` gives.
#[test]
fn what_is_refused_and_with_which_code() {
    let l = load();
    let lexicon = Lexicon::from_table(&l.table);
    let code = |text: &str| match parse_signature(text, &lexicon) {
        Ok(_) => String::from("accepted"),
        Err(e) => String::from(e.code),
    };
    for (text, want) in [
        // a bracket, an ASCII name, a Western colon, an arrow
        ("立律曰空消命。凡甲属理境，若空，则(甲)。", "E-CLS-FOREIGN"),
        ("立律曰空消命。凡P属理境，若空，则P。", "E-CLS-FOREIGN"),
        ("立律曰空消命：凡甲属理境，若空，则甲。", "E-CLS-FOREIGN"),
        ("立律曰空消命。凡甲属理境，空→甲。", "E-CLS-FOREIGN"),
        // full-width brackets and letters of other scripts are no better
        ("立律曰空消命。凡甲属理境，若空，则（甲）。", "E-CLS-FOREIGN"),
        ("立律曰空消命。凡α属理境，若空，则α。", "E-CLS-FOREIGN"),
        // quotation marks used to group
        ("立律曰空消命。凡甲属理境，若空，则「甲」。", "E-CLS-QUOTE"),
        // a word nobody registered is not guessed
        ("立律曰空消命。凡甲属理境，若虚，则甲。", "E-CLS-UNKNOWN-WORD"),
        // a local name that is not bound; a name bound twice; a registered name bound
        ("立律曰空消命。凡甲属理境，若空，则乙。", "E-CLS-UNBOUND"),
        ("立律曰空消命。凡甲属理境，凡甲属理境，若空，则甲。", "E-CLS-SHADOW"),
        ("立律曰空消命。凡甲、甲属理境，若空，则甲。", "E-CLS-SHADOW"),
        ("立律曰空消命。凡数属理境，若空，则数。", "E-CLS-SHADOW"),
        // 则 without 若, and 若 without 则
        ("立律曰空消命。凡甲属理境，则甲。", "E-CLS-THEN"),
        ("立律曰空消命。凡甲属理境，若空，甲。", "E-CLS-THEN"),
        // a hypothesis closed by the wrong stop
        ("立律曰空消命。凡甲属理境，若空；则甲。", "E-CLS-CLOSE"),
        ("立律曰空消命。凡甲属理境，若凡乙属理境，乙，则甲。", "E-CLS-CLOSE"),
        // something after an argument that is a clause
        ("立律曰加换。凡甲、乙属数，不逾于函丙属数，丙与乙。", "E-CLS-TAIL"),
        // a 、 list that no 之 closes; a 之 chain as a head
        ("立律曰加换。凡甲、乙属数，一阶之同于数与甲、乙与乙、甲之数加。", "E-CLS-TUPLE"),
        ("立律曰加换。凡甲、乙属数，一阶之同于数与甲之数继于乙与甲。", "E-CLS-HEAD"),
        // numerals: only the canonical spelling
        ("立律曰空消命。凡甲属一十阶之型，若空，则甲。", "E-CLS-NUMERAL"),
        // a level where a term is wanted, and a term where a level is wanted
        ("立定曰空消。设阶甲。入乙属甲，属乙。", "E-CLS-SYNTAX"),
        ("立定曰空消。设阶甲。入乙属理境，丙属乙阶之型，属乙。", "E-CLS-CLOSE"),
        // 三阶 is a registered name (Lv3): `三阶之型` is not "the type of rank three"
        ("立律曰空消命。凡甲属三阶之型，若空，则甲。", "E-CLS-SYNTAX"),
        // a registered name where a level is wanted
        ("立律曰空消命。凡甲属升数阶之型，若空，则甲。", "E-CLS-LEVEL"),
        // nothing declared after 曰
        ("立律曰。凡甲属理境，若空，则甲。", "E-CLS-NAME"),
        // the sentence is not closed
        ("立律曰空消命。凡甲属理境，若空，则甲", "E-CLS-SYNTAX"),
        ("立律曰空消命。凡甲属理境，若空，则甲。甲。", "E-CLS-SYNTAX"),
    ] {
        assert_eq!(code(text), want, "{}", text);
    }
    // A signature is grafted only onto the declaration it names.
    let nat = corpus_asts().into_iter().find(|u| u.id == "C1-NAT").unwrap();
    let item = parse_signature("立律曰加换。凡甲、乙属数，不逾于甲与乙。", &lexicon).unwrap();
    let other = nat.decls.iter().find(|d| d.name.zh == "加结").unwrap();
    assert_eq!(item.graft(other).map_err(|e| e.code).err(), Some("E-CLS-GRAFT"));
    let def = nat.decls.iter().find(|d| d.name.zh == "数").unwrap();
    assert_eq!(
        parse_signature("立律曰数。凡甲属理境，甲。", &lexicon).unwrap().graft(def).map_err(|e| e.code).err(),
        Some("E-CLS-GRAFT")
    );
    // Deep nesting is refused, not overflowed.
    let mut deep = String::from("立律曰空消命。");
    for _ in 0..5000 {
        deep.push_str("非于");
    }
    deep.push_str("空。");
    assert_eq!(code(&deep), "E-CLS-DEPTH");
}

#[test]
fn the_words_of_the_classical_skin() {
    // The keyword spellings are pairwise distinct, and none is a local name or a numeral.
    let mut ks: Vec<&str> = CLASSICAL_KEYWORDS.iter().map(|k| k.1).collect();
    let n = ks.len();
    ks.sort();
    ks.dedup();
    assert_eq!(ks.len(), n);
    assert_eq!(n, 34);
    assert!(ks.iter().all(|k| !is_local_name(k) && numeral_value(k).is_none()));
    // Numerals: 一 … 九十九, canonical spelling only.
    for v in 1..=99u32 {
        let s = numeral(v).unwrap();
        assert_eq!(numeral_value(&s), Some(v), "{}", s);
    }
    assert_eq!(numeral(12).unwrap(), "十二");
    assert_eq!(numeral(20).unwrap(), "二十");
    assert_eq!(numeral(99).unwrap(), "九十九");
    assert_eq!((numeral(0), numeral(100)), (None, None));
    for bad in ["一十", "一十二", "十十", "二二", "零", ""] {
        assert_eq!(numeral_value(bad), None, "{}", bad);
    }
    // Local names: the stems, the branches, then a stem and a numeral from 二.
    // 子 is not in the sequence (rule 词五 of CLASSICAL-NOTATION.md).
    let names: Vec<String> = (0..44).map(|i| local_name(i).unwrap()).collect();
    assert_eq!(&names[..3], ["甲", "乙", "丙"]);
    assert_eq!(&names[9..13], ["癸", "丑", "寅", "卯"]);
    assert_eq!(&names[20..23], ["亥", "甲二", "乙二"]);
    assert_eq!(&names[30..32], ["癸二", "甲三"]);
    assert!(!is_local_name("子"));
    assert!(names.iter().all(|n| is_local_name(n)));
    let mut uniq = names.clone();
    uniq.sort();
    uniq.dedup();
    assert_eq!(uniq.len(), names.len());
    assert!(!is_local_name("甲一") && !is_local_name("子二") && !is_local_name("数"));
    assert!(!Lexicon::sayable("丑") && !Lexicon::sayable("甲二") && Lexicon::sayable("子"));

    for reserved in ["使", "曰", "一曰", "九十九曰"] {
        assert!(!Lexicon::sayable(reserved));
    }
    assert!(Lexicon::sayable("古一曰"));

    // Longest match over the registered names; a registered name beats a
    // local name of the same length (子 is a type of the corpus).
    let l = load();
    let lexicon = Lexicon::from_table(&l.table);
    let words = |s: &str| -> Vec<Tok> { lex(s, &lexicon).unwrap().into_iter().map(|t| t.tok).collect() };
    assert_eq!(words("数零之数继").len(), 3);
    assert_eq!(words("数 零")[0], Tok::Global(String::from("数零")), "white space is layout, not a separator");
    assert_eq!(words("子")[0], Tok::Global(String::from("子")));
    assert_eq!(words("丑")[0], Tok::Local(String::from("丑")));
    assert_eq!(words("甲二")[0], Tok::Local(String::from("甲二")));
    assert_eq!(words("十二")[0], Tok::Num(12));
    assert_eq!(words("三阶")[0], Tok::Global(String::from("三阶")));
    // The printer passes 子 over: the eleventh name in scope is 丑.
    let text = signature_to_classical(l.store.view(), &l.table, "闭蕴破证").unwrap().text;
    assert!(text.contains("令癸为凡丑属乙") && !text.contains("凡子属"), "{}", text);
}

/// Node shapes the corpus signatures do not hold (`let`, a λ that is not the
/// last argument, a β-redex, `极大`, a numeral above one, an unused datum in
/// the middle of a telescope, a hypothesis that later ones depend on) are said
/// and read back on a probe unit.
#[test]
fn shapes_the_corpus_does_not_hold_round_trip_on_a_probe_unit() {
    const PROBE: &str = r#"
(子 CLS-PROBE|"试皮"|"CLS-PROBE"
 (出 体 透 两|Two 两归|Two.rec (理) () : (型 零)
   (构 两左|Two.l () : 两)
   (构 两右|Two.r () : 两))
 (出 用 透 恒|probe_id [u] (理) ([A : (界 u)] [a : A]) : A := a)
 (出 用 透 置试|probe_let (理) () : (若 [x : (型 零) := 两] (箭 x x)) := (函 ([y : 两]) y))
 (出 律 藏 级试|probe_levels [u v] (理) ([A : (界 (升 (大 u v)))] [B : (界 (极大 u 2))] [a : A]) :
   ((@ 同 (升 (大 u v))) A ((@ 恒 (升 (大 u v))) A a) a) :=
   ((@ 同反 (升 (大 u v))) A a))
 (出 律 藏 红试|probe_redex (理) () :
   ((@ 同 1) 两 ((函 ([z : 两]) z) 两左) ((@ 恒 1) 两 两左)) :=
   ((@ 同反 1) 两 两左))
 (出 律 藏 依设试|probe_dep_hyp (理) ([n : 两] [P : 理境] [Q : (箭 P 理境)] [h : P] [k : (Q h)]) : (Q h) := k)
 (出 律 藏 函中试|probe_lam_mid (理) ([F : (箭 (箭 两 两) 两 理境)] [h : (F (函 ([z : 两]) z) 两左)]) :
   (F (函 ([z : 两]) z) 两左) := h)
)"#;
    let mut with = load();
    admit_source(&mut with.store, &mut with.table, PROBE, Skin::Zh, &mut fuel()).expect("probe admits");
    let want = with.table.unit_by_id("CLS-PROBE").unwrap();
    let sigs = unit_signatures_to_classical(with.store.view(), &with.table, want.face).unwrap();
    let texts: Vec<String> = sigs.into_iter().map(|s| s.expect("prints").text).collect();
    for t in &texts {
        print!("{}", t);
    }
    assert_eq!(texts[2], "立定曰置试。\n属置甲属零阶之型为两，\n自甲至甲之映。\n");
    assert_eq!(
        texts[3],
        "立律曰级试。\n设阶甲、乙。\n凡丙属大甲与乙阶之型，丁属极大甲与二阶之界，戊属丙，\n升大甲与乙阶之同于丙与丙、戊之升大甲与乙阶之恒与戊。\n"
    );
    assert_eq!(
        texts[4],
        "立律曰红试。\n令甲为函乙属两，乙；\n一阶之同于两与两左之甲与两、两左之一阶之恒。\n"
    );
    // 丙 is a predicate on the proofs of 乙: an unused binder over a proposition
    // is said `若…则…` even when what follows is a sort (a known oddity).
    assert_eq!(texts[5], "立律曰依设试。\n凡甲属两，乙属理境，丙属若乙则理境，丁属乙，\n若丙于丁，\n则丙于丁。\n");
    assert_eq!(
        texts[6],
        "立律曰函中试。\n凡甲属自自两至两之映至两至理境之映，\n令乙为函丙属两，丙；\n若甲于乙与两左，\n则甲于乙与两左。\n"
    );
    // Read back against a store that does not hold the probe unit.
    let base = load();
    let lexicon = Lexicon::from_table(&with.table);
    let mut unit = parse_wenz(PROBE, Skin::Zh).unwrap().remove(0);
    for (d, t) in unit.decls.iter_mut().zip(&texts) {
        *d = parse_signature(t, &lexicon).and_then(|it| it.graft(d)).unwrap_or_else(|e| panic!("{}: {}", d.name.zh, e));
    }
    same(&base.store, &base.table, &unit, want).expect("the probe unit reads back to the same face and root");
}

/// What the printer refuses. A fixpoint has no classical form. A text whose
/// words would not lex back as written is not returned: here `大` before
/// `极大` reads as the registered name 大极 (Gfp), which the unit can see
/// because its last item cites it. In both cases the item is refused by name
/// and the other items of its unit are still said.
#[test]
fn the_printer_refuses_what_it_cannot_say_safely() {
    const PROBE: &str = r#"
(子 CLS-REFUSE|"试拒"|"CLS-REFUSE"
 (出 用 立 驻试|probe_fix (运) () : (驻 [x : (型 零)] 然否))
 (出 用 透 撞试|probe_collide [u v] (理) ([A : (界 (大 (极大 u v) u))] [a : A]) : A := a)
 (出 用 透 旁试|probe_beside [u v] (理) ([A : (界 (大 u (极大 u v)))] [a : A]) : A := a)
 (出 用 透 引极|probe_cite [u] (理) ([S : (型 u)] [F : (箭 (箭 S 理境) (箭 S 理境))]) : (箭 S 理境) := ((@ 大极 u) S F)))"#;
    let mut l = load();
    admit_source(&mut l.store, &mut l.table, PROBE, Skin::Zh, &mut fuel()).expect("the law admits the probe");
    let face = l.table.unit_by_id("CLS-REFUSE").unwrap().face;
    let sigs = unit_signatures_to_classical(l.store.view(), &l.table, face).unwrap();
    assert_eq!(sigs[0].as_ref().map_err(|e| e.code), Err("E-CLS-NODE"), "{:?}", sigs[0]);
    assert_eq!(sigs[1].as_ref().map_err(|e| e.code), Err("E-CLS-COLLISION"), "{:?}", sigs[1]);
    assert_eq!(
        sigs[2].as_ref().unwrap().text,
        "立定曰旁试。\n设阶甲、乙。\n入丙属大甲与极大甲与乙阶之界，丁属丙，属丙。\n"
    );
}

// ---------------------------------------------------------------- stage 1

/// Where the frozen per-item table lives (generated once with
/// `CLASSICAL_FREEZE=1`, then asserted).
const FROZEN: &str = include_str!("data/classical_signatures.tsv");

fn kind_word(k: SigKind) -> &'static str {
    match k {
        SigKind::Law => "律",
        SigKind::Def => "定",
        SigKind::Ind => "型",
    }
}

/// Characters of a classical text, white space not counted.
fn chars(text: &str) -> usize {
    text.chars().filter(|c| !c.is_whitespace()).count()
}

/// One line per item: unit, item, kind, status, derivations found by the
/// all-readings reader, naming steps, characters.
fn status_table() -> String {
    let l = load();
    let notation = Notation::for_table(TRUNK_NOTATION, l.store.view(), &l.table).unwrap().runtime;
    let rows = round_trip_with(&notation);
    let mut plain_rows = Vec::with_capacity(rows.len());
    for unit in l.table.units() {
        plain_rows.extend(unit_signatures_to_classical(l.store.view(), &l.table, unit.face).unwrap());
    }
    assert_eq!(plain_rows.len(), rows.len());
    let mut out = String::from(
        "# The classical skin over wen/wen-native: one line per item (31 units, 1097 items).\n\
         # Generated by `the_round_trip_table_is_frozen` with CLASSICAL_FREEZE=1, then asserted.\n\
         # status: `same` = printed from the checked nodes, read back, the unit sealed to the same FaceId and RootId;\n\
         # anything else is the reason the item does not round-trip.\n\
         # derivations: complete readings found by the all-readings reader (every segmentation, every derivation).\n\
         # Text columns preserve layout using a literal backslash-n for each newline.\n\
         # unit\titem\tkind\tstatus\tderivations\tnaming_steps\tchars\tplain_text\tcurrent_text\n",
    );
    for (r, plain) in rows.iter().zip(plain_rows) {
        let (kind, status, derivs, steps, n) = match (&r.printed, &r.reread) {
            (Ok(s), reread) => {
                let status = match reread {
                    Some(Ok(())) => String::from("same"),
                    Some(Err(e)) => format!("differs: {}", e),
                    None => String::from("not re-read"),
                };
                let lexicon = Lexicon::visible(l.store.view(), &l.table, r.face, r.idx).with_notation(&notation);
                let d = readings(&s.text, &lexicon).map_or_else(|e| String::from(e.code), |x| x.derivations.to_string());
                (kind_word(s.kind), status, d, s.naming.len().to_string(), chars(&s.text).to_string())
            }
            (Err(e), _) => ("?", format!("refused: {}", e.code), String::from("-"), String::from("-"), String::from("-")),
        };
        let plain = plain.expect("plain signature");
        assert_eq!(r.name, plain.name, "the two printers visit the same item");
        let plain = plain.text.replace('\n', "\\n");
        let text = r.printed.as_ref().map(|s| s.text.replace('\n', "\\n")).unwrap_or_default();
        out.push_str(&format!("{}\t{}\t{kind}\t{status}\t{derivs}\t{steps}\t{n}\t{plain}\t{text}\n", r.unit, r.name));
    }
    out
}

/// Task 2: the exact list of items that do not round-trip is frozen in
/// `tests/data/classical_signatures.tsv` and asserted, with every other
/// item's status. On this corpus the list is empty.
#[test]
fn the_round_trip_table_is_frozen() {
    let table = status_table();
    if std::env::var_os("CLASSICAL_FREEZE").is_some() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/classical_signatures.tsv");
        std::fs::write(path, &table).expect("write the frozen table");
        return;
    }
    assert_eq!(table, FROZEN, "the classical round trip changed: regenerate deliberately with CLASSICAL_FREEZE=1");
    let lines: Vec<Vec<&str>> =
        FROZEN.lines().filter(|l| !l.starts_with('#')).map(|l| l.split('\t').collect()).collect();
    assert_eq!(lines.len(), 1097);
    assert!(lines.iter().all(|c| c.len() == 9 && c[7] == c[8]), "S0 preserves every plain text byte for byte");
    let failures: Vec<String> =
        lines.iter().filter(|c| c[3] != "same").map(|c| format!("{} · {}: {}", c[0], c[1], c[3])).collect();
    assert_eq!(failures, Vec::<String>::new(), "items that do not round-trip");
    let laws = lines.iter().filter(|c| c[2] == "律").count();
    let laws_same = lines.iter().filter(|c| c[2] == "律" && c[3] == "same").count();
    assert_eq!((laws, laws_same), (541, 541));
    assert!(lines.iter().all(|c| c[4] == "1"), "every printed text has exactly one derivation");
}

/// Task 3, the property: the printed text of every item has exactly one
/// derivation over every segmentation into words, and it is the tree the
/// deterministic reader reads.
#[test]
fn every_printed_signature_has_exactly_one_reading() {
    let l = load();
    let (mut n, mut most, mut most_name) = (0usize, 0u64, String::new());
    for u in l.table.units() {
        for (j, sig) in unit_signatures_to_classical(l.store.view(), &l.table, u.face).unwrap().into_iter().enumerate() {
            let lexicon = Lexicon::visible(l.store.view(), &l.table, u.face, j);
            let s = sig.expect("prints");
            let r = readings(&s.text, &lexicon).unwrap_or_else(|e| panic!("{}: {}", s.name, e));
            let det = parse_signature_deterministic(&s.text, &lexicon).expect("reads");
            assert_eq!(r.derivations, 1, "{}: {} derivations\n{}", s.name, r.derivations, s.text);
            assert_eq!(r.trees, vec![det], "{}: the two readers disagree", s.name);
            if r.steps > most {
                most = r.steps;
                most_name = s.name.clone();
            }
            n += 1;
        }
    }
    assert_eq!(n, 1097);
    println!("1097 texts, one derivation each; most steps {} ({}), budget {}", most, most_name, READINGS_BUDGET);
    assert!(most * 10 < READINGS_BUDGET, "the budget leaves room: {} steps for {}", most, most_name);
}

/// Task 3, the cases. Each text below could be taken two ways by a reader,
/// or is malformed; each is refused, and the code says why. The first four are
/// refused by the all-readings reader: a registered name spelled like a
/// phrase of the grammar gives the same text two legal readings, and the
/// deterministic reader alone would have picked the longest word. The rest
/// are refused by the grammar itself; the all-readings reader confirms that
/// they have no legal reading at all, not one it happened to miss.
#[test]
fn ambiguous_and_malformed_statements_are_refused() {
    let l = load();
    let base = Lexicon::from_table(&l.table);
    let with = |extra: &[&str]| {
        let mut x = base.clone();
        for e in extra {
            assert!(!x.contains(e), "{} is already registered", e);
            assert!(x.insert(e));
        }
        x
    };

    // (a) two legal readings: refused with E-CLS-AMBIGUOUS.
    let ambiguous: [(&[&str], &str, usize); 4] = [
        // `非于空` registered as a name: the word, or 非 applied to 空.
        (&["非于空"], "立律曰歧。若空则非于空。", 2),
        // a name holding 之: the word, or the chain 数零之数继, twice over.
        (&["数零之数继"], "立律曰歧。一阶之同于数与数零之数继与数零之数继。", 4),
        // a name holding 与: one argument less, or one more.
        (&["数与数零"], "立律曰歧。一阶之同于数与数零与数零。", 2),
        // the corpus name 幂大于己 is one registration away from a phrase:
        // with 幂大 registered it is also 幂大 applied to the local 己.
        (&["幂大"], "立律曰歧。凡甲、乙、丙、丁、戊、己属数，若幂大于己则空。", 2),
    ];
    for (extra, text, want) in ambiguous {
        let lx = with(extra);
        let r = readings(text, &lx).expect("searched");
        assert_eq!(r.derivations, want, "{}", text);
        assert_eq!(r.trees.len(), want, "{}: distinct readings", text);
        assert!(parse_signature_deterministic(text, &lx).is_ok(), "{}: longest match alone picks one", text);
        let e = parse_signature(text, &lx).expect_err(text);
        assert_eq!(e.code, "E-CLS-AMBIGUOUS", "{}: {}", text, e);
        assert!(e.msg.contains(&format!("{} derivations", want)), "{}", e);
        // Without the extra name the same text has one reading.
        if extra == ["幂大"] {
            assert_eq!(readings(text, &base).unwrap().derivations, 1);
            assert!(parse_signature(text, &base).is_ok());
        }
    }

    // (b) texts a reader might take two ways, which the grammar gives no
    // legal reading: refused with the code of the rule that decides.
    for (text, code) in [
        // is `甲、乙` two arguments, or a list that a 之 must close?  (T5)
        ("立律曰歧。凡甲、乙属数，一阶之同于数与甲、乙与乙、甲之数加。", "E-CLS-TUPLE"),
        // does the λ body end before `与乙`, or take it in?  (T6)
        ("立律曰歧。凡甲、乙属数，不逾于函丙属数，丙与乙。", "E-CLS-TAIL"),
        // does the `，` close the inner clause or the hypothesis?  (C7)
        ("立律曰歧。凡甲属理境，若凡乙属理境，乙，则甲。", "E-CLS-CLOSE"),
        // does `于` apply 数继, or the chain 甲之数继?  (T6)
        ("立律曰歧。凡甲、乙属数，一阶之同于数与甲之数继于乙与甲。", "E-CLS-HEAD"),
        // is `甲` one more hypothesis or the conclusion?  (C3)
        ("立律曰歧。凡甲属理境，若空，甲。", "E-CLS-THEN"),
        // 乙 bound twice: which binder does a later 乙 mean?  (C2)
        ("立律曰歧。凡甲属理境，函乙属甲，凡乙属甲，乙。", "E-CLS-SHADOW"),
        // two levels before 之型: which one is the sort's?  (T3)
        ("立律曰歧。设阶甲、乙。凡丙属甲、乙阶之型，丙。", "E-CLS-LEVEL"),
    ] {
        assert_eq!(parse_signature(text, &base).map_err(|e| e.code).err(), Some(code), "{}", text);
        assert_eq!(readings(text, &base).expect("searched").derivations, 0, "{}: no legal reading", text);
    }

    // (c) longest match refuses before it guesses: `三阶` is a registered
    // name (Lv3), so `三阶之型` is not read as "the type of rank three", even
    // though that is its only legal reading over all segmentations.
    let text = "立律曰歧。凡甲属三阶之型，若空，则甲。";
    assert_eq!(readings(text, &base).unwrap().derivations, 1);
    assert_eq!(parse_signature(text, &base).map_err(|e| e.code).err(), Some("E-CLS-SYNTAX"));

    // (d) not an ambiguity: `于` runs to the end of the frame (T6), so the
    // greedy text has one reading, 同 taking two arguments, and that reading
    // is another statement (its face differs; see the gate above).
    let text = "立律曰歧。凡甲、乙属数，一阶之同于数与数加于甲与乙与数加于乙与甲。";
    let r = readings(text, &base).unwrap();
    assert_eq!(r.derivations, 1);
    let Term::Forall { body, .. } = &r.trees[0].ty else { panic!("a quantified statement") };
    let Term::Forall { body, .. } = body.as_ref() else { panic!("two binders") };
    let Term::App { args, .. } = body.as_ref() else { panic!("an application") };
    assert_eq!(args.len(), 2, "同 takes 数 and the whole of 数加于甲与乙与数加于乙与甲");
}

/// The 出 律 items, in corpus order, with the unit each is in.
fn laws() -> Vec<(String, String)> {
    corpus_asts()
        .iter()
        .flat_map(|u| {
            u.decls
                .iter()
                .filter(|d| d.reach == Reach::Out && d.role == Role::Lv && d.rec_name.is_none())
                .map(move |d| (u.id.clone(), d.name.zh.clone()))
        })
        .collect()
}

/// Task 4, one law end to end: 闭蕴破证 read from the bracketed Chinese
/// source, printed in the classical skin, read back, printed in the bracketed
/// English skin, read back, printed in the classical skin again and read
/// back: the same `FaceId` (and `RootId`) at every step, and the classical
/// text is the same before and after the English skin.
#[test]
fn one_law_keeps_its_face_across_the_three_skins() {
    let full = load();
    let id = "C2-HORIZON";
    let want = full.table.unit_by_id(id).unwrap().clone();
    // 1. bracketed Chinese → classical.
    let t1 = signature_to_classical(full.store.view(), &full.table, "闭蕴破证").unwrap().text;
    // 2. classical → nodes (admitted).
    let (mut s2, mut tb2, zh_unit) = before(id);
    let u2 = with_text(&full, &zh_unit, "闭蕴破证", &t1).unwrap();
    admit_unit(&mut s2, &mut tb2, &u2, &mut fuel()).expect("the classical reading admits");
    let got2 = tb2.unit_by_id(id).unwrap();
    assert_eq!((got2.face, got2.root), (want.face, want.root), "classical → nodes");
    // 3. nodes → bracketed English → nodes.
    let en = unit_to_wenz(s2.view(), &tb2, got2.face, Skin::En).unwrap();
    assert!(en.contains("agree_refutes_closed_cert"), "{}", en);
    let (mut s3, mut tb3, _) = before(id);
    let u3 = parse_wenz(&en, Skin::En).unwrap().remove(0);
    admit_unit(&mut s3, &mut tb3, &u3, &mut fuel()).expect("the English text admits");
    let got3 = tb3.unit_by_id(id).unwrap();
    assert_eq!((got3.face, got3.root), (want.face, want.root), "bracketed English → nodes");
    // 4. nodes (read from English) → classical → nodes. The text is printed
    //    and read against the names of the units these stores hold (those up
    //    to C2-HORIZON); it is the text printed from the store of step 2, so
    //    the English skin changed nothing the classical skin can see.
    let t2 = signature_to_classical(s2.view(), &tb2, "闭蕴破证").unwrap().text;
    let t4 = signature_to_classical(s3.view(), &tb3, "闭蕴破证").unwrap().text;
    assert_eq!(t4, t2, "the classical text is the same before and after the English skin");
    // The sequence of local names does not look at what is registered (rule
    // 词五), and each item is said against the names it can see (词四): the
    // text printed against the whole corpus is the text printed against the
    // units up to C2-HORIZON.
    assert_eq!(t1, t4);
    let (s5, tb5, _) = before(id);
    let (f3, i3) = tb3.item_by_name("闭蕴破证").unwrap();
    let lexicon = Lexicon::visible(s3.view(), &tb3, f3, i3.0 as usize);
    let item = parse_signature(&t4, &lexicon).unwrap();
    let mut u5 = u3.clone();
    let d = u5.decls.iter_mut().find(|d| d.name.zh == "闭蕴破证").unwrap();
    *d = item.graft(d).unwrap();
    same(&s5, &tb5, &u5, &want).expect("classical (from English) → nodes");
}

/// Task 4, counted: every 出 律 item whose classical round trip holds keeps
/// the unit's face from bracketed Chinese to classical to bracketed English.
#[test]
fn every_law_keeps_its_face_across_the_three_skins() {
    let full = load();
    let all = laws();
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let (mut tried, mut held) = (0usize, Vec::new());
    for unit in corpus_asts() {
        let want = full.table.unit_by_id(&unit.id).unwrap();
        for (_, name) in all.iter().filter(|(u, _)| *u == unit.id) {
            tried += 1;
            let text = signature_to_classical(full.store.view(), &full.table, name).unwrap().text;
            let (f, i) = full.table.item_by_name(name).unwrap();
            let lexicon = Lexicon::visible(full.store.view(), &full.table, f, i.0 as usize);
            let mut u1 = unit.clone();
            let d = u1.decls.iter_mut().find(|d| d.name.zh == *name).unwrap();
            *d = parse_signature(&text, &lexicon).and_then(|it| it.graft(d)).unwrap();
            let e1 = elaborate_unit(store.view(), &table, &u1).expect("classical elaborates");
            let en = candidate_to_wenz(&table, &e1.candidate, &e1.names, Skin::En).expect("prints en");
            let u2 = parse_wenz(&en, Skin::En).expect("en parses").remove(0);
            let e2 = elaborate_unit(store.view(), &table, &u2).expect("en elaborates");
            let faces = [want.face, e1.names.face, e2.names.face];
            let roots = [want.root, e1.names.root, e2.names.root];
            if faces.iter().all(|f| *f == want.face) && roots.iter().all(|r| *r == want.root) {
                held.push(name.clone());
            }
        }
        admit_unit(&mut store, &mut table, &unit, &mut fuel()).expect("admits");
    }
    println!("出 律 items: {}; same face and root across zh → classical → en: {}", tried, held.len());
    assert_eq!(all.len(), 541);
    assert_eq!((tried, held.len()), (541, 541));
}

/// Task 5: the appendix of `CLASSICAL.md` shows ten laws exactly as the
/// printer gives them. Regenerate with `--ignored --nocapture print_the_appendix`.
const APPENDIX_LAWS: [&str; 10] =
    ["空消命", "加继右", "量加保序", "大极展", "五值交闭", "展隙", "独不推义", "幂大于己", "焦蕴自反", "微子涌现宏子"];

fn appendix_blocks() -> Vec<(String, String)> {
    let l = load();
    let files = [
        ("00_c0_bootstrap", C0),
        ("01_c1_four_laws", C1),
        ("02_c2_emergence_and_genesis", C2),
        ("03_c3_compression_and_iso", C3),
        ("04_c4_complete_tree", C4),
    ];
    APPENDIX_LAWS
        .iter()
        .map(|n| {
            let s = signature_to_classical(l.store.view(), &l.table, n).unwrap();
            let file = files
                .iter()
                .find(|(_, src)| parse_wenz(src, Skin::Zh).unwrap().iter().any(|u| u.decls.iter().any(|d| d.name.zh == *n)))
                .unwrap()
                .0;
            let en = l.table.units().iter().flat_map(|u| &u.items).find(|it| it.name.zh == *n).unwrap().name.en.clone();
            (format!("`{}` ({}, `{}.wenz`, {} characters)", n, en, file, chars(&s.text)), s.text)
        })
        .collect()
}

#[test]
#[ignore = "prints the appendix of CLASSICAL.md (run with --ignored --nocapture)"]
fn print_the_appendix() {
    for (i, (head, text)) in appendix_blocks().iter().enumerate() {
        println!("### A.{} {}\n\n```text\n{}```\n", i + 1, head, text);
    }
}

#[test]
fn the_appendix_shows_what_the_printer_prints() {
    let md = include_str!("../CLASSICAL.md");
    let app = &md[md.find("## Appendix").expect("the appendix")..];
    for (i, (head, text)) in appendix_blocks().iter().enumerate() {
        let block = format!("### A.{} {}\n\n```text\n{}```\n", i + 1, head, text);
        assert!(app.contains(&block), "A.{} is not what the printer prints:\n{}", i + 1, block);
    }
}

/// The longest classical statement of the corpus, by characters.
#[test]
fn the_longest_statement_is_measured() {
    let l = load();
    let mut best = (0usize, String::new());
    for u in l.table.units() {
        for s in unit_signatures_to_classical(l.store.view(), &l.table, u.face).unwrap().into_iter().flatten() {
            if s.kind == SigKind::Law && chars(&s.text) > best.0 {
                best = (chars(&s.text), s.name.clone());
            }
        }
    }
    println!("longest statement: {} ({} characters)", best.1, best.0);
    // On the hand port (13 units) it was 微子涌现宏子; the whole trunk has a longer one.
    assert_eq!(best, (1927, String::from("临全截面")));
}

// ---------------------------------------------------------------- the notation table (second layer, S0)

/// Every proposed row passes the S0 checks. Neither reader implements these
/// sentence productions yet, so no row can pass its fresh-variable probe.
#[test]
fn the_trunk_notation_table_is_checked_before_use() {
    let l = load();
    let report = Notation::for_table(TRUNK_NOTATION, l.store.view(), &l.table).unwrap();
    assert_eq!(report.provisional.iter().filter(|row| !row.open).count(), 30);
    assert_eq!(report.provisional.len(), 975);
    assert!(report.runtime.is_empty());
    assert!(!Lexicon::from_table(&l.table).with_notation(&report.runtime).is_note("益"));
    assert!(report.overlaps.iter().any(|(a, b, _)| a == "继" && b == "继不逾零"));
    assert!(report.overlaps.contains(&("量".into(), "量益".into(), "量益".into())));
    assert!(report.overlaps.iter().all(|(a, b, _)| l.table.lookup(a).is_some() || l.table.lookup(b).is_some()));
}

/// Collision refused, overlap between table words refused, unknown items
/// refused (`E-CLS-TABLE`).
#[test]
fn notation_collisions_overlaps_and_unknown_items_are_refused() {
    let l = load();
    let admit = |rows: &str| -> Result<Admission, ClassicalError> {
        let src = format!("# test\n{}", rows);
        Notation::for_table(&src, l.store.view(), &l.table)
    };
    let code = |rows: &str| admit(rows).map(|_| "checked").unwrap_or_else(|e| e.code);
    // A well-formed small table passes the structural checks.
    assert_eq!(code("数加\t算子\t益\t2\t0,1\t-\n数继\t之式\t继\t1\t0\t-\n"), "checked");
    for (rows, why) in [
        // the word is another item's registered name
        ("数继\t之式\t数\t1\t0\t-\n", "another item's name"),
        // the word is a keyword, a local name, a numeral, a hypothesis ordinal
        ("数继\t之式\t之\t1\t0\t-\n", "keyword"),
        ("数继\t之式\t丑\t1\t0\t-\n", "local name"),
        ("数继\t之式\t十二\t1\t0\t-\n", "numeral"),
        ("数继\t之式\t设二\t1\t0\t-\n", "hypothesis ordinal"),
        ("数继\t之式\t一曰\t1\t0\t-\n", "enumeration ordinal"),
        // one word, two classes, two items
        ("数加\t算子\t益\t2\t0,1\t-\n数继\t之式\t益\t1\t0\t-\n", "two classes"),
        // one word, one class, two items: same word, not admitted in this table
        ("数加\t算子\t益\t2\t0,1\t-\n数乘\t算子\t益\t2\t0,1\t-\n", "same word"),
        // a slot bound twice
        ("合\t且\t且\t2\t0,1\t-\n分命\t且\t且\t2\t0,1\t-\n", "slot twice"),
        // an argument neither said nor unsaid; said out of order; read off an unsaid one
        ("同\t关系\t同\t3\t1,2\t-\n", "argument missing"),
        ("不逾\t关系\t不逾\t2\t1,0\t-\n", "order"),
        ("同\t关系\t同\t3\t1,2\t0=型0\n", "read off an unsaid argument"),
        // a relation says two arguments
        ("二幂\t关系\t大于\t1\t0\t-\n", "class arity"),
        // an item nobody registered: unknown notation
        ("无此名\t之式\t无\t1\t0\t-\n", "unknown item"),
        // two table words overlap: 终 + 之 against 终之
        ("数继\t之式\t终\t1\t0\t-\n二幂\t之式\t终之\t1\t0\t-\n", "overlap of table words"),
        ("数继\t之式\t终\t1\t0\t-\n二幂\t之式\t终一曰\t1\t0\t-\n", "an enumeration label completes the overlap"),
        ("数继\t之式\t终\t1\t0\t-\n二幂\t之式\t终数\t1\t0\t-\n", "a registered suffix completes the overlap"),
    ] {
        assert_eq!(code(rows), "E-CLS-TABLE", "{}: {}", why, rows);
    }
    let err = admit("数加\t之式\t添\t2\t1\t0=型1").unwrap_err();
    assert_eq!(err.code, "E-CLS-TABLE");
    assert!(err.msg.contains("argument 0 does not occur in argument 1"), "{err}");
    let err = admit("同延\t之式\t延理\t6\t3,4,5\t0=境,1=型5,2=型5").unwrap_err();
    assert_eq!(err.code, "E-CLS-TABLE");
    assert!(err.msg.contains("argument 5's declared type is not a recovery pattern"), "{err}");
    let huge = format!("数继\t之式\t继\t{}\t0\t-", usize::MAX);
    assert_eq!(code(&huge), "E-CLS-TABLE");
    for fields in ["主=0 主=1", "以= 以=0", "主=1 于=- 于=-"] {
        let err = admit(&format!("单调算子\t角色\t单调\t2\t{fields}\t0=型1")).unwrap_err();
        assert_eq!(err.code, "E-CLS-TABLE");
        assert!(err.msg.contains("line 2: repeated role field"), "{err}");
    }
    let lx = Lexicon::new();
    assert_eq!(parse_signature("立律曰试读。罕。", &lx).unwrap_err().code, "E-CLS-UNKNOWN-WORD");
    // A malformed line is refused as well.
    assert_eq!(admit("数继\t之式\t继\n").map(|_| ()).unwrap_err().code, "E-CLS-TABLE");
    // An overlap with a registered name is reported, not refused.
    let r = admit("数继\t之式\t继\t1\t0\t-\n").unwrap();
    assert!(r.overlaps.iter().any(|(a, b, _)| a == "继" && b == "继不逾零"), "{:?}", r.overlaps);
}

/// Two candidate forms already have the spelling of an ordinary, fully
/// applied first-layer chain. Probe that spelling on fresh, typed variables.
#[test]
fn plain_possessive_spellings_preserve_fresh_applications() {
    let mut l = load();
    let report = Notation::for_table(TRUNK_NOTATION, l.store.view(), &l.table).unwrap();
    let before = load();
    let mut probed = Vec::new();
    for row in &report.provisional {
        if row.class != daoli_wen_skin::classical::NoteClass::Poss || row.word != row.item || row.omits() {
            continue;
        }
        let (face, i) = l.table.item_by_name(&row.item).unwrap();
        if !l.table.item_names(face, i).unwrap().univs.is_empty() {
            continue;
        }
        let (params, app, chain, carrier) = match row.item.as_str() {
            "二幂" => ("[x : 数]", "(二幂 x)", "甲之二幂", "数"),
            "五值合" => ("[x : 五值海廷] [y : 五值海廷]", "(五值合 x y)", "甲、乙之五值合", "五值海廷"),
            other => panic!("supply a typed fresh-variable probe for {other}"),
        };
        let source = format!(
            r#"(子 PROBE-{}|"探针"|"Probe" (出 律 藏 验{}|Probe{} (理) ({params}) :
                ((@ 同 1) {carrier} {app} {app}) := ((@ 同反 1) {carrier} {app})))"#,
            row.item, row.item, row.item
        );
        let mut unit = parse_wenz(&source, Skin::Zh).unwrap().remove(0);
        let want = elaborate_unit(l.store.view(), &l.table, &unit).unwrap().names;
        admit_unit(&mut l.store, &mut l.table, &unit, &mut fuel()).unwrap();
        let sig = signature_to_classical(l.store.view(), &l.table, &unit.decls[0].name.zh).unwrap();
        assert_eq!(sig.text.matches(chain).count(), 2, "{}", sig.text);
        let lexicon = Lexicon::visible(l.store.view(), &l.table, want.face, 0);
        unit.decls[0] = parse_signature(&sig.text, &lexicon).unwrap().graft(&unit.decls[0]).unwrap();
        same(&before.store, &before.table, &unit, &want).unwrap();
        probed.push(row.item.as_str());
    }
    assert_eq!(probed, ["二幂", "五值合"]);
}

/// Print declarations and imports whose names contain a reserved character,
/// then reseal the text accepted by both plain readers.
#[test]
fn plain_compound_names_can_contain_shi_and_yue() {
    let logic = parse_wenz(C0, Skin::Zh).unwrap().remove(0);
    let mut full = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    admit_unit(&mut full, &mut names, &logic, &mut fuel()).unwrap();
    let sources = [
        r#"(子 CLS-NAMES|"名"|"Names"
             (出 用 透 信使|Messenger (理) () : 理境 := 真)
             (出 用 透 古曰|Saying (理) () : 理境 := 真))"#,
        r#"(子 CLS-USE|"引"|"Use"
             (出 律 藏 试律|Law (理) ([h : 信使]) : 古曰 := h))"#,
    ];
    let mut before = Store::new(WenLiLaw);
    let mut prev_names = SkinSideTable::new();
    admit_unit(&mut before, &mut prev_names, &logic, &mut fuel()).unwrap();
    for src in sources {
        let mut unit = parse_wenz(src, Skin::Zh).unwrap().remove(0);
        admit_unit(&mut full, &mut names, &unit, &mut fuel()).unwrap();
        let want = names.unit_by_id(&unit.id).unwrap();
        for (i, sig) in unit_signatures_to_classical(full.view(), &names, want.face).unwrap().into_iter().enumerate() {
            let sig = sig.unwrap();
            if sig.name == "试律" {
                assert!(sig.text.contains("若信使") && sig.text.contains("则古曰"), "{}", sig.text);
            }
            let lx = Lexicon::visible(full.view(), &names, want.face, i);
            let item = parse_signature(&sig.text, &lx).unwrap();
            unit.decls[i] = item.graft(&unit.decls[i]).unwrap();
        }
        same(&before, &prev_names, &unit, want).unwrap();
        admit_unit(&mut before, &mut prev_names, &unit, &mut fuel()).unwrap();
    }
}

/// §13 puts the unranked existential before type-directed completion. In
/// these two stores the imported domain has the same spelling at different
/// sorts. Erasing just the ranked head yields exactly the same application.
#[test]
fn an_unranked_existential_needs_the_imported_domains_sort() {
    let logic = parse_wenz(C0, Skin::Zh).unwrap().remove(0);
    let mut unranked = Vec::new();
    for (domain, rank, prefix) in [("理境", "1", "一阶之有"), ("(型 零)", "2", "二阶之有")] {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        admit_unit(&mut store, &mut table, &logic, &mut fuel()).unwrap();
        let domain_unit = format!(
            "(子 CLS-DOM|\"域单元\"|\"Domain\" (出 用 透 试域|Carrier (理) () : (界 {rank}) := {domain}))"
        );
        admit_source(&mut store, &mut table, &domain_unit, Skin::Zh, &mut fuel()).unwrap();
        let prop = format!("((@ 有 {rank}) 试域 (函 ([x : 试域]) 真))");
        let source = format!(
            "(子 CLS-USE|\"句单元\"|\"Use\" (出 律 藏 试律|Law (理) ([h : {prop}]) : {prop} := h))"
        );
        let mut unit = parse_wenz(&source, Skin::Zh).unwrap().remove(0);
        let want = elaborate_unit(store.view(), &table, &unit).unwrap().names;
        admit_unit(&mut store, &mut table, &unit, &mut fuel()).unwrap();
        let text = signature_to_classical(store.view(), &table, "试律").unwrap().text;
        let lex = Lexicon::visible(store.view(), &table, want.face, 0);
        assert_eq!(text.matches(prefix).count(), 2);
        let erased = text.replace(prefix, "有");
        let tree = parse_signature(&erased, &lex).unwrap();
        unranked.push(tree.clone());

        let mut before = Store::new(WenLiLaw);
        let mut names = SkinSideTable::new();
        admit_unit(&mut before, &mut names, &logic, &mut fuel()).unwrap();
        admit_source(&mut before, &mut names, &domain_unit, Skin::Zh, &mut fuel()).unwrap();
        let original = unit.decls[0].clone();
        unit.decls[0] = parse_signature(&text, &lex).unwrap().graft(&original).unwrap();
        same(&before, &names, &unit, &want).unwrap();
        unit.decls[0] = tree.graft(&original).unwrap();
        let err = same(&before, &names, &unit, &want).unwrap_err();
        assert!(err.contains("`有` takes 1 universe level(s)"), "{err}");
    }
    assert_eq!(unranked[0], unranked[1]);
}

/// Real printer output for review, in native declaration order. The target
/// blocks are copied from the design so an edit there also changes the fixture.
#[test]
fn printed_targets_and_every_eleventh_law_are_frozen() {
    let l = load();
    let notation = Notation::for_table(TRUNK_NOTATION, l.store.view(), &l.table).unwrap().runtime;
    let mut texts = std::collections::BTreeMap::new();
    let mut law = 0;
    let mut sample = String::new();
    for unit in l.table.units() {
        for sig in unit_signatures_with(l.store.view(), &l.table, unit.face, &notation).unwrap() {
            let sig = sig.unwrap();
            if sig.kind == SigKind::Law {
                law += 1;
                if law % 11 == 0 {
                    sample.push_str(&format!("## {}\n\n```text\n{}```\n\n", sig.name, sig.text));
                }
            }
            texts.insert(sig.name, sig.text);
        }
    }
    assert_eq!(law, 541);
    assert_eq!(sample.matches("## ").count(), 49);

    let design = include_str!("../CLASSICAL-NOTATION.md");
    let section = design.split_once("\n## 12. 十五段").unwrap().1.split_once("\n### 12.1").unwrap().0;
    let mut targets = String::from("# 十五段陈述\n\n");
    let mut count = 0;
    for part in section.split("\n### ").skip(1) {
        let (heading, body) = part.split_once('\n').unwrap();
        let name = heading.split('`').nth(1).unwrap();
        let (_, target) = body.split_once("目标：").unwrap();
        let from = if target.starts_with("同上，一字不改。") { body } else { target };
        let hand = from.split_once("```text\n").unwrap().1.split_once("\n```").unwrap().0;
        let printed = &texts[name];
        targets.push_str(&format!("## {heading}\n\n打印器（S0）\n\n```text\n{printed}```\n\n设计目标\n\n```text\n{hand}\n```\n\n"));
        count += 1;
    }
    assert_eq!(count, 15);
    for (file, actual) in [("classical_targets.md", targets), ("classical_sample.md", sample)] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(file);
        let actual = format!("{}\n", actual.trim_end());
        if std::env::var_os("CLASSICAL_FREEZE").is_some() {
            std::fs::write(path, actual).unwrap();
        } else {
            assert_eq!(actual, std::fs::read_to_string(path).unwrap(), "{file} changed");
        }
    }
}
