//! The transcript of `read_ask` (step 1.2 of `KERNEL-0-PLAN.zh.md`): one law,
//! 闭蕴破证, looked at, read, verified, asked about a situation, answered,
//! abstracted, and set beside its Lean statement.
//!
//! Shared by the example (`main.rs`) and its golden test
//! (`tests/read_ask_golden.rs`, which compares [`render`] with
//! `tests/data/read_ask.golden.txt`). Everything printed is read off checked
//! nodes, a law's receipt, or a file of the repository; nothing is typed in
//! here except the names of the things asked about.
#![allow(dead_code)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use daoli_wen_dong::proofs::{answer_evidence, conjuncts, verify_answer, Parts, Proofs};
use daoli_wen_dong::recognize::Limits;
use daoli_wen_dong::situation::{abstract_posits, ask, law_order, law_statement, posits_of_unit, support, Situation};
use daoli_wen_dong::usage::usage_in;
use daoli_wen_dong::{EntryKind, ItemAt, Pool, Split, Verdict, WenStore, Witness};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_skin::{
    admit_source, admit_unit, candidate_to_wenz, elaborate_unit, parse_term, parse_wenz,
    unit_to_wenz, DualName, ItemNames, Skin, SkinSideTable, UnitAst, UnitNames,
};
use daoli_wen_ti::{CandidateZi, FaceId, Fuel, RootId, Store, Wall};

/// Which proof of 闭蕴破证 is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The corpus's own (unit C2-HORIZON as committed).
    A,
    /// `tests/data/closed_cert_proof_b.wenz`: the step `cert u1 → cert u2` shared.
    B,
}

pub const LAW: &str = "闭蕴破证";
pub const HORIZON: &str = "C2-HORIZON";
const CORPUS_FUEL: u64 = 500_000_000;
const FUEL: u64 = 50_000_000;

fn fuel() -> Fuel {
    Fuel::new(FUEL)
}

fn e<T: std::fmt::Debug>(what: &str) -> impl FnOnce(T) -> String + '_ {
    move |x| format!("{what}: {x:?}")
}

/// `wen/` (the workspace root).
pub fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().expect("wen dir")
}

fn data(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(name)
}

fn read(p: &Path) -> Result<String, String> {
    std::fs::read_to_string(p).map_err(|x| format!("read {}: {x}", p.display()))
}

/// Every `.wenz` file of `wen/wen-native`, in file-name order.
pub fn corpus_files() -> Vec<PathBuf> {
    let dir = workspace_root().join("wen-native");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("wen-native")
        .map(|x| x.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "wenz"))
        .collect();
    files.sort();
    files
}

/// The native corpus in one store, with its names.
pub fn load_corpus() -> Result<(WenStore, SkinSideTable), String> {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut f = Fuel::new(CORPUS_FUEL);
    for file in corpus_files() {
        admit_source(&mut store, &mut table, &read(&file)?, Skin::Zh, &mut f).map_err(e("admit corpus"))?;
    }
    Ok((store, table))
}

/// The units before C2-HORIZON in a fresh store, and C2-HORIZON's source.
/// Its names are taken in the full corpus, so a twin of it is elaborated
/// here; imports are by face, so what is sealed is what the full store holds.
pub fn before_horizon() -> Result<(WenStore, SkinSideTable, UnitAst), String> {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    for file in corpus_files() {
        for u in parse_wenz(&read(&file)?, Skin::Zh).map_err(e("parse corpus"))? {
            if u.id == HORIZON {
                return Ok((store, table, u));
            }
            admit_unit(&mut store, &mut table, &u, &mut Fuel::new(CORPUS_FUEL)).map_err(e("admit"))?;
        }
    }
    Err(String::from("no unit C2-HORIZON"))
}

/// C2-HORIZON sealed again, with the body of 闭蕴破证 replaced by `proof`
/// when given; with its names.
pub fn horizon(proof: Option<&str>) -> Result<(CandidateZi<Xing>, UnitNames), String> {
    let (store, table, mut unit) = before_horizon()?;
    if let Some(text) = proof {
        let text: Vec<&str> = text.lines().filter(|l| !l.trim_start().starts_with(';')).collect();
        let d = unit.decls.iter_mut().find(|d| d.name.zh == LAW).ok_or("no 闭蕴破证")?;
        d.value = Some(parse_term(&text.join("\n"), Skin::Zh).map_err(e("parse proof"))?);
    }
    let el = elaborate_unit(store.view(), &table, &unit).map_err(e("elaborate"))?;
    Ok((el.candidate, el.names))
}

pub fn proof_b_text() -> Result<String, String> {
    read(&data("closed_cert_proof_b.wenz"))
}

fn hex(b: &[u8; 32], n: usize) -> String {
    b.iter().take(n).map(|x| format!("{x:02x}")).collect()
}

fn face(f: FaceId) -> String {
    hex(&f.0, 6)
}

fn root(r: RootId) -> String {
    hex(&r.0, 6)
}

fn zh(table: &SkinSideTable, at: ItemAt) -> String {
    table.name_of(at.face, at.item, Skin::Zh).unwrap_or("?").to_string()
}

/// `UNIT#item name [face…]`: a posit's identifier and how to read it.
fn ident(table: &SkinSideTable, at: ItemAt) -> String {
    let unit = table.unit(at.face).map(|u| u.id.as_str()).unwrap_or("?");
    format!("{unit}#{} {} [{}]", at.item.0, zh(table, at), face(at.face))
}

fn wall_name(w: Wall) -> String {
    if w.is_pure_li() {
        return String::from("理 (empty)");
    }
    let mut s = Vec::new();
    for (bit, k) in [(Wall::YAN, "验"), (Wall::YUAN, "愿"), (Wall::WEN, "闻"), (Wall::YUN, "运")] {
        if w.contains(bit) {
            s.push(k);
        }
    }
    s.join("·")
}

/// The block of one item in a printed unit: from its header to the blank line.
fn item_block(unit_text: &str, header: &str) -> Option<String> {
    let start = unit_text.find(header)?;
    let rest = &unit_text[start..];
    let end = [rest.find("\n\n"), rest.find("\n) ; end")].into_iter().flatten().min().unwrap_or(rest.len());
    Some(rest[..end].trim_end().to_string())
}

/// One derived item printed in the bracketed skin, under the given names.
fn print_derived(table: &SkinSideTable, w: &Witness, zh_name: &str, en_name: &str, params: &[String]) -> String {
    let names = UnitNames {
        id: String::from("READ-ASK"),
        zh_label: String::from("问答"),
        en_label: String::from("ReadAsk"),
        stratum: None,
        face: w.unit.face_hash(),
        root: w.unit.root(),
        items: vec![ItemNames {
            name: DualName { zh: zh_name.to_string(), en: en_name.to_string() },
            rec: None,
            ctors: Vec::new(),
            univs: Vec::new(),
            params: params.to_vec(),
        }],
    };
    match candidate_to_wenz(table, &w.unit, &names, Skin::Zh) {
        Ok(t) => item_block(&t, "(出 ").unwrap_or(t),
        Err(x) => format!("(not printed: {x:?})"),
    }
}

/// The checked signature of one law printed in the native `.wenz` skin (without body).
pub fn native_signature(store: daoli_wen_ti::StoreView<'_, Xing>, table: &SkinSideTable, name: &str) -> Result<String, String> {
    let (face, _) = table.item_by_name(name).ok_or_else(|| format!("no item {name}"))?;
    let unit_text = unit_to_wenz(store, table, face, Skin::Zh).map_err(e("print unit"))?;
    let block = item_block(&unit_text, &format!("(出 律 藏 {name}|"))
        .ok_or_else(|| format!("no block for {name}"))?;
    let head = block.split(" :=").next().unwrap_or(&block).trim_end();
    Ok(format!("{head})"))
}

/// The English native skin rendering of a derived item whose statement names no posit.
fn english_of(table: &SkinSideTable, w: &Witness, zh_name: &str, en_name: &str, params: &[String]) -> String {
    let names = UnitNames {
        id: String::from("READ-ASK-PURE"),
        zh_label: String::from("问答之律"),
        en_label: String::from("ReadAskPure"),
        stratum: None,
        face: w.unit.face_hash(),
        root: w.unit.root(),
        items: vec![ItemNames {
            name: DualName { zh: zh_name.to_string(), en: en_name.to_string() },
            rec: None,
            ctors: Vec::new(),
            univs: Vec::new(),
            params: params.to_vec(),
        }],
    };
    match candidate_to_wenz(table, &w.unit, &names, Skin::En) {
        Ok(t) => item_block(&t, "(out ").unwrap_or(t),
        Err(x) => format!("(not printed: {x:?})"),
    }
}

fn names_of(v: &[usize], names: &[String], hyps: &[usize]) -> String {
    let s: Vec<&str> = v.iter().filter(|x| hyps.contains(x)).map(|x| names[*x].as_str()).collect();
    if s.is_empty() {
        String::from("-")
    } else {
        s.join(" ")
    }
}

fn label(l: &str) -> String {
    if l.is_empty() {
        return String::from("whole");
    }
    l.chars().map(|c| c.to_string()).collect::<Vec<_>>().join(".")
}

/// The whole transcript.
pub fn render(choice: Choice) -> Result<String, String> {
    let mut o = String::new();
    let (mut store, mut table) = load_corpus()?;
    // The corpus's names alone: a law that names no posit is printed against
    // them, so that its binders can carry the posits' names.
    let corpus_table = table.clone();
    let mut pool = Pool::new();
    let at = {
        let (f, i) = table.item_by_name(LAW).ok_or("no 闭蕴破证")?;
        ItemAt::new(f, i)
    };
    let pnames = table.item_names(at.face, at.item).ok_or("names")?.params.clone();
    let split = Split::At(pnames.len());
    let hyps: Vec<usize>;

    // ---------------------------------------------------------------- 1.
    writeln!(o, "# {LAW}: look, read, verify, ask, answer").unwrap();
    writeln!(o).unwrap();
    writeln!(o, "## 1. The law, in the native skin (printed from its checked nodes)").unwrap();
    writeln!(o).unwrap();
    let sig_text = native_signature(store.view(), &table, LAW)?;
    writeln!(o, "{}", sig_text.trim_end()).unwrap();
    let meta = store.view().item_meta(at.face, at.item).ok_or("meta")?;
    writeln!(o).unwrap();
    writeln!(
        o,
        "item {}#{} of unit {} [face {}], wall {}, {} entries: {}",
        HORIZON,
        at.item.0,
        HORIZON,
        face(at.face),
        wall_name(meta.wall),
        pnames.len(),
        pnames.join(" ")
    )
    .unwrap();

    // ---------------------------------------------------------------- 2.
    writeln!(o).unwrap();
    writeln!(o, "## 2. The proof, part by part").unwrap();
    writeln!(o).unwrap();
    let (a, a_names) = horizon(None)?;
    let (b, b_names) = horizon(Some(&proof_b_text()?))?;
    let stored_root = store.get(at.face).ok_or("stored")?.root();
    if a.root() != stored_root || a.face_hash() != at.face || b.face_hash() != at.face {
        return Err(String::from("the twins do not restate the stored unit"));
    }
    let mut proofs = Proofs::new();
    let ra = proofs.admit(&mut store, a.clone(), at.item, &mut fuel()).map_err(e("admit A"))?;
    let rb = proofs.admit(&mut store, b.clone(), at.item, &mut fuel()).map_err(e("admit B"))?;
    writeln!(o, "proofs of this face admitted (each checked by the law; the receipt names the root it checked):").unwrap();
    writeln!(o, "  A  root {}  the corpus's own", root(ra.root)).unwrap();
    writeln!(o, "  B  root {}  tests/data/closed_cert_proof_b.wenz (the step cert u1 → cert u2 shared)", root(rb.root)).unwrap();
    let (sel, sel_names, sel_receipt, tag) = match choice {
        Choice::A => (&a, &a_names, ra, "A"),
        Choice::B => (&b, &b_names, rb, "B"),
    };
    writeln!(
        o,
        "selected: {tag}; receipt: face {}, root {}, wall {}, face held by the store: {}",
        face(sel_receipt.face),
        root(sel_receipt.root),
        wall_name(sel_receipt.wall),
        sel_receipt.held
    )
    .unwrap();
    writeln!(o).unwrap();
    writeln!(o, "the selected proof, bracketed:").unwrap();
    writeln!(o).unwrap();
    let text = candidate_to_wenz(&table, sel, sel_names, Skin::Zh).map_err(e("print proof"))?;
    writeln!(o, "{}", item_block(&text, &format!("(出 律 藏 {LAW}|")).ok_or("no block")?).unwrap();
    let mut usage = usage_in(store.view(), &mut pool, sel, at.item, split, &mut fuel()).map_err(e("usage"))?;
    usage.telescope.set_names(pnames.clone());
    hyps = (0..usage.telescope.len()).filter(|x| usage.telescope.entries[*x].kind == EntryKind::Hypothesis).collect();
    let parts: Parts = conjuncts(store.view(), &pool, &usage).map_err(e("conjuncts"))?;
    writeln!(o).unwrap();
    writeln!(o, "which premises each conjunct of the conclusion uses (read off the selected proof):").unwrap();
    for (i, s) in parts.shared.iter().enumerate() {
        writeln!(o, "  shared step {}: cites {}", i + 1, names_of(&s.entries, &pnames, &hyps)).unwrap();
    }
    for c in &parts.conjuncts {
        let through = if c.through.is_empty() {
            String::new()
        } else {
            format!("; through the shared step: {}", names_of(&c.through, &pnames, &hyps))
        };
        writeln!(o, "  conjunct {:<5} cites {}{}", label(&c.label), names_of(&c.direct, &pnames, &hyps), through).unwrap();
    }
    let sites: Vec<String> =
        hyps.iter().map(|h| format!("{} {}", pnames[*h], usage.uses[*h].sites.len())).collect();
    writeln!(o, "  sites per premise: {}", sites.join(", ")).unwrap();

    // ---------------------------------------------------------------- 3.
    writeln!(o).unwrap();
    writeln!(o, "## 3. A situation, and the question").unwrap();
    writeln!(o).unwrap();
    let sit_src = read(&data("closed_cert_situation.wenz"))?;
    admit_source(&mut store, &mut table, &sit_src, Skin::Zh, &mut Fuel::new(CORPUS_FUEL)).map_err(e("situation"))?;
    let sit_face = table.unit_by_id("SIT-CLOSED-CERT").ok_or("sit")?.face;
    let mut sit = Situation::new();
    for p in posits_of_unit(store.view(), sit_face) {
        sit.push(store.view(), &mut pool, p, Some(zh(&table, p)), &mut fuel()).map_err(e("posit"))?;
    }
    let sit_text = daoli_wen_skin::unit_to_wenz(store.view(), &table, sit_face, Skin::Zh).map_err(e("print sit"))?;
    writeln!(o, "posits (each an item with a type and no body; label = its wall):").unwrap();
    for p in &sit.posits {
        let block = item_block(&sit_text, &format!("(出 用 立 {} ", zh(&table, p.at))).unwrap_or_default();
        writeln!(o, "  {}  {}", ident(&table, p.at), block.trim()).unwrap();
    }
    let mut tel = daoli_wen_dong::telescope(store.view(), &mut pool, at, split, &mut fuel()).map_err(e("tel"))?;
    tel.set_names(pnames.clone());
    let answers = ask(&mut store, &mut pool, &tel, &sit, &Limits::default(), &mut fuel()).map_err(e("ask"))?;
    writeln!(o).unwrap();
    writeln!(o, "question: does {LAW} say something about this certificate here? readings found: {}", answers.len()).unwrap();
    for q in &answers {
        let matched: Vec<String> = q.matched.iter().map(|(x, p)| format!("{}←{}", pnames[*x], zh(&table, *p))).collect();
        let missing: Vec<&str> = q.missing.iter().map(|x| pnames[*x].as_str()).collect();
        writeln!(o, "  verdict {}  matched {}  missing {}", q.verdict.name(), matched.join(" "), missing.join(" ")).unwrap();
        let Verdict::Wei(r) = &q.verdict else { continue };
        let Some(w) = &r.law else { continue };
        let c = w.recheck(&mut store, &mut fuel()).map_err(e("recheck residual"))?;
        let on = support(store.view(), w, &[sel], &mut fuel()).map_err(e("support residual"))?;
        writeln!(o).unwrap();
        writeln!(o, "  the system asks (the residual law, checked: root {}, wall {}):", root(c.root), wall_name(c.wall)).unwrap();
        writeln!(o).unwrap();
        let ob: Vec<String> = r.obligations.iter().map(|x| x.name.clone().unwrap_or_default()).collect();
        for l in print_derived(&table, w, "余律", "residual", &ob).lines() {
            writeln!(o, "    {l}").unwrap();
        }
        writeln!(o).unwrap();
        let ids: Vec<String> = on.posits.iter().map(|p| zh(&table, *p)).collect();
        writeln!(o, "  it stands on {} posits: {}", on.posits.len(), ids.join(" ")).unwrap();
    }

    // ---------------------------------------------------------------- 4.
    writeln!(o).unwrap();
    writeln!(o, "## 4. hYes observed: the answer").unwrap();
    writeln!(o).unwrap();
    let yes_src = read(&data("closed_cert_situation_yes.wenz"))?;
    admit_source(&mut store, &mut table, &yes_src, Skin::Zh, &mut Fuel::new(CORPUS_FUEL)).map_err(e("hYes"))?;
    let yes_face = table.unit_by_id("SIT-CLOSED-CERT-YES").ok_or("yes")?.face;
    for p in posits_of_unit(store.view(), yes_face) {
        sit.push(store.view(), &mut pool, p, Some(zh(&table, p)), &mut fuel()).map_err(e("posit"))?;
        writeln!(o, "new posit: {}", ident(&table, p)).unwrap();
    }
    let answers = ask(&mut store, &mut pool, &tel, &sit, &Limits::default(), &mut fuel()).map_err(e("ask"))?;
    let ding: Vec<_> = answers.iter().filter(|x| x.verdict.is_ding()).collect();
    writeln!(o, "readings found: {}, settled: {}", answers.len(), ding.len()).unwrap();
    let [answer] = ding.as_slice() else { return Err(String::from("not exactly one settled answer")) };
    let Verdict::Ding(w) = &answer.verdict else { unreachable!() };
    let c = w.recheck(&mut store, &mut fuel()).map_err(e("recheck answer"))?;
    writeln!(o, "verdict {}", answer.verdict.name()).unwrap();
    writeln!(o, "proof root {} (face {}), checked by the law, wall {}", root(c.root), face(c.face), wall_name(c.wall)).unwrap();
    writeln!(o).unwrap();
    for l in print_derived(&table, w, "解", "answer", &[]).lines() {
        writeln!(o, "    {l}").unwrap();
    }
    // The evidence: the wrapper, the selected proof of the face it cites, and
    // what it stands on read through that proof.
    let ev = answer_evidence(&mut store, &proofs, w, &[sel.root()], &mut fuel()).map_err(e("evidence"))?;
    let sup = ev.support.clone();
    let read_root = sup.read.iter().find(|(f, _)| *f == at.face).map(|(_, r)| *r).ok_or("the law's unit was not read")?;
    writeln!(o).unwrap();
    writeln!(
        o,
        "it cites {LAW} by face; the proof of that face read for it: {tag}, root {} (the wrapper's root is the same for every proof of the face)",
        root(read_root)
    )
    .unwrap();
    writeln!(o, "it stands on exactly {} posits (read off its cone through that proof; an untrusted analysis):", sup.posits.len()).unwrap();
    for p in &sup.posits {
        writeln!(o, "  {}", ident(&table, *p)).unwrap();
    }
    let cone: Vec<String> = sup.cone.iter().map(|x| zh(&table, *x)).collect();
    writeln!(o, "and on {} items of the library: {}", sup.cone.len(), cone.join(" ")).unwrap();
    verify_answer(&mut store, &proofs, w, &ev, &mut fuel()).map_err(e("verify evidence"))?;
    let (other_tag, other) = match choice {
        Choice::A => ("B", &b),
        Choice::B => ("A", &a),
    };
    let mut swapped = ev.clone();
    swapped.selected = vec![other.root()];
    let refused = match verify_answer(&mut store, &proofs, w, &swapped, &mut fuel()) {
        Ok(()) => String::from("ACCEPTED (wrong)"),
        Err(x) => format!("refused, {x:?}"),
    };
    writeln!(o, "evidence (wrapper root {}, selected root {}): verified; with only the selected root swapped for {other_tag}'s: {refused}", root(ev.root), root(read_root)).unwrap();

    // ---------------------------------------------------------------- 5.
    writeln!(o).unwrap();
    writeln!(o, "## 5. The posits abstracted: 道理 = 理 + 境").unwrap();
    writeln!(o).unwrap();
    let order = law_order(store.view(), &mut pool, answer, &sup.posits).map_err(e("order"))?;
    let on: Vec<String> = order.iter().map(|x| zh(&table, *x)).collect();
    writeln!(o, "binders in the law's own order (each posit at the entry the checked substitution put it): {}", on.join(" ")).unwrap();
    let pure = abstract_posits(&mut store, &mut pool, w, &order, &[sel], &mut fuel()).map_err(e("abstract"))?;
    let c = pure.recheck(&mut store, &mut fuel()).map_err(e("recheck pure"))?;
    writeln!(o, "the conditional law, re-checked: root {} (face {}), wall {}", root(c.root), face(c.face), wall_name(c.wall)).unwrap();
    let levels: Vec<daoli_wen_li::Level> =
        answer.sigma.levels.iter().map(|l| l.clone().ok_or("a level the substitution left open")).collect::<Result<_, _>>()?;
    let own = law_statement(store.view(), &mut pool, &tel, &levels, &mut fuel()).map_err(e("law statement"))?;
    let same = pure.statement(&mut pool).map_err(e("statement"))? == own;
    let at_levels = if levels == [daoli_wen_li::Level::Zero] { String::from("u := 零") } else { format!("{levels:?}") };
    writeln!(
        o,
        "compared with {LAW}'s own statement at {at_levels}, binder for binder (one term of the pool, names aside): {}",
        if same { "the same" } else { "DIFFERENT" }
    )
    .unwrap();
    writeln!(
        o,
        "limitation: the observation U : 型 零 fixes the universe, so what is recovered is the law at level 零, not the law over every universe u"
    )
    .unwrap();
    writeln!(o).unwrap();
    let pn: Vec<String> = order.iter().map(|x| zh(&table, *x)).collect();
    for l in print_derived(&corpus_table, &pure, "闭证之律", "closed_cert_conditional", &pn).lines() {
        writeln!(o, "    {l}").unwrap();
    }
    writeln!(o).unwrap();
    writeln!(o, "in the English native skin:").unwrap();
    writeln!(o).unwrap();
    writeln!(o, "{}", english_of(&corpus_table, &pure, "闭证之律", "closed_cert_conditional", &pn)).unwrap();

    // ---------------------------------------------------------------- 6.
    writeln!(o).unwrap();
    writeln!(o, "## 6. Beside it, Lean").unwrap();
    writeln!(o).unwrap();
    let ledger_path = workspace_root().join("spec/bridges_ledger.json");
    let ledger = json::parse(&read(&ledger_path)?)?;
    let bridge = ledger
        .get("bridges")
        .and_then(|b| b.arr())
        .and_then(|v| v.iter().find(|x| x.get("id").and_then(|i| i.str()) == Some("agree_refutes_closed_cert")))
        .ok_or("no bridge agree_refutes_closed_cert in the ledger")?;
    let s = |v: Option<&json::V>| v.and_then(|x| x.str()).unwrap_or("?").to_string();
    let source = s(bridge.get("source"));
    let corr = bridge.get("correspondence");
    writeln!(o, "bridge {} (wen/spec/bridges_ledger.json, id agree_refutes_closed_cert)", source).unwrap();
    writeln!(
        o,
        "grade {} · {} · direction {} · status {}",
        s(corr.and_then(|c| c.get("grade"))),
        s(corr.and_then(|c| c.get("relation"))),
        s(corr.and_then(|c| c.get("direction"))),
        s(bridge.get("status"))
    )
    .unwrap();
    let dao = bridge.get("dao");
    writeln!(o, "Lean theorem {} ({})", s(dao.and_then(|d| d.get("name"))), s(dao.and_then(|d| d.get("file")))).unwrap();
    writeln!(o).unwrap();
    let lean_path = workspace_root().join("..").join(&source);
    let lean = read(&lean_path)?;
    let start = lean.find("def DaoStatement").ok_or("no DaoStatement in the bridge")?;
    let block = &lean[start..];
    let block = &block[..block.find("\n\n").unwrap_or(block.len())];
    writeln!(o, "the Lean statement (the bridge's DaoStatement), and the Wen sentence of §1 side by side:").unwrap();
    writeln!(o).unwrap();
    for l in block.lines() {
        writeln!(o, "    {l}").unwrap();
    }
    writeln!(o).unwrap();
    for l in sig_text.trim_end().lines() {
        writeln!(o, "    {l}").unwrap();
    }
    writeln!(o).unwrap();
    writeln!(o, "the ledger's usage cross-check, per conjunct, beside §2:").unwrap();
    if let Some(leaves) = bridge.get("usage_cross_check").and_then(|u| u.get("leaves")).and_then(|l| l.arr()) {
        for leaf in leaves {
            let path = s(leaf.get("wen_path"));
            let used: Vec<String> = leaf
                .get("dao_premises_used")
                .and_then(|x| x.arr())
                .map(|v| v.iter().filter_map(|x| x.str()).map(String::from).collect())
                .unwrap_or_default();
            let ours = parts
                .conjuncts
                .iter()
                .find(|c| c.label == path)
                .map(|c| names_of(&c.all(), &pnames, &hyps))
                .unwrap_or_else(|| String::from("?"));
            writeln!(o, "  conjunct {:<5} Lean {:<28} Wen ({tag}) {}", label(&path), used.join(" "), ours).unwrap();
        }
    }
    Ok(o)
}

/// A small JSON reader (the crate has no JSON dependency).
pub mod json {
    #[derive(Clone, Debug, PartialEq)]
    pub enum V {
        Null,
        Bool(bool),
        Num(String),
        Str(String),
        Arr(Vec<V>),
        Obj(Vec<(String, V)>),
    }

    impl V {
        pub fn get(&self, k: &str) -> Option<&V> {
            match self {
                V::Obj(kv) => kv.iter().find(|(x, _)| x == k).map(|(_, v)| v),
                _ => None,
            }
        }
        pub fn arr(&self) -> Option<&[V]> {
            match self {
                V::Arr(v) => Some(v),
                _ => None,
            }
        }
        pub fn str(&self) -> Option<&str> {
            match self {
                V::Str(s) => Some(s),
                _ => None,
            }
        }
    }

    pub fn parse(s: &str) -> Result<V, String> {
        let b: Vec<char> = s.chars().collect();
        let mut i = 0;
        let v = value(&b, &mut i, 0)?;
        ws(&b, &mut i);
        if i != b.len() {
            return Err(format!("json: trailing input at {i}"));
        }
        Ok(v)
    }

    fn ws(b: &[char], i: &mut usize) {
        while *i < b.len() && b[*i].is_whitespace() {
            *i += 1;
        }
    }

    fn value(b: &[char], i: &mut usize, depth: u32) -> Result<V, String> {
        if depth > 256 {
            return Err(String::from("json: too deep"));
        }
        ws(b, i);
        let c = *b.get(*i).ok_or("json: unexpected end")?;
        match c {
            '{' => {
                *i += 1;
                let mut kv = Vec::new();
                ws(b, i);
                if b.get(*i) == Some(&'}') {
                    *i += 1;
                    return Ok(V::Obj(kv));
                }
                loop {
                    ws(b, i);
                    let V::Str(k) = value(b, i, depth + 1)? else { return Err(String::from("json: key")) };
                    ws(b, i);
                    if b.get(*i) != Some(&':') {
                        return Err(format!("json: ':' expected at {i}"));
                    }
                    *i += 1;
                    kv.push((k, value(b, i, depth + 1)?));
                    ws(b, i);
                    match b.get(*i) {
                        Some(',') => *i += 1,
                        Some('}') => {
                            *i += 1;
                            return Ok(V::Obj(kv));
                        }
                        _ => return Err(format!("json: ',' or '}}' expected at {i}")),
                    }
                }
            }
            '[' => {
                *i += 1;
                let mut v = Vec::new();
                ws(b, i);
                if b.get(*i) == Some(&']') {
                    *i += 1;
                    return Ok(V::Arr(v));
                }
                loop {
                    v.push(value(b, i, depth + 1)?);
                    ws(b, i);
                    match b.get(*i) {
                        Some(',') => *i += 1,
                        Some(']') => {
                            *i += 1;
                            return Ok(V::Arr(v));
                        }
                        _ => return Err(format!("json: ',' or ']' expected at {i}")),
                    }
                }
            }
            '"' => {
                *i += 1;
                let mut s = String::new();
                loop {
                    let c = *b.get(*i).ok_or("json: open string")?;
                    *i += 1;
                    match c {
                        '"' => return Ok(V::Str(s)),
                        '\\' => {
                            let x = *b.get(*i).ok_or("json: escape")?;
                            *i += 1;
                            match x {
                                'n' => s.push('\n'),
                                't' => s.push('\t'),
                                'r' => s.push('\r'),
                                'b' => s.push('\u{8}'),
                                'f' => s.push('\u{c}'),
                                'u' => {
                                    let h: String = b.get(*i..*i + 4).ok_or("json: \\u")?.iter().collect();
                                    *i += 4;
                                    let n = u32::from_str_radix(&h, 16).map_err(|_| "json: \\u hex")?;
                                    s.push(char::from_u32(n).unwrap_or('\u{fffd}'));
                                }
                                other => s.push(other),
                            }
                        }
                        other => s.push(other),
                    }
                }
            }
            't' | 'f' | 'n' => {
                for (w, v) in [("true", V::Bool(true)), ("false", V::Bool(false)), ("null", V::Null)] {
                    let n = w.chars().count();
                    if b.get(*i..*i + n).is_some_and(|x| x.iter().copied().eq(w.chars())) {
                        *i += n;
                        return Ok(v);
                    }
                }
                Err(format!("json: bad literal at {i}"))
            }
            _ => {
                let start = *i;
                while *i < b.len() && (b[*i].is_ascii_digit() || matches!(b[*i], '-' | '+' | '.' | 'e' | 'E')) {
                    *i += 1;
                }
                if start == *i {
                    return Err(format!("json: unexpected '{c}' at {i}"));
                }
                Ok(V::Num(b[start..*i].iter().collect()))
            }
        }
    }
}

/// The face 闭蕴破证's native signature reads back to, over the units before
/// C2-HORIZON (the signature grafted in place of the law's signature, the
/// unit elaborated); `Err` when the text does not read or does not elaborate.
pub fn read_back_face(_lexicon_table: &SkinSideTable, text: &str) -> Result<FaceId, String> {
    let (store, table, mut unit) = before_horizon()?;
    let trimmed = text.trim();
    let bodyless = trimmed.strip_suffix(')').ok_or("signature must end with ')'")?;
    let wrapped = format!("(子 READ-BACK|\"回读\"|\"ReadBack\"\n  {bodyless} := 空)\n)");
    let parsed_units = parse_wenz(&wrapped, Skin::Zh).map_err(e("parse signature"))?;
    let parsed_decl = parsed_units
        .into_iter()
        .next()
        .and_then(|u| u.decls.into_iter().next())
        .ok_or("no declaration parsed")?;
    let d = unit.decls.iter_mut().find(|d| d.name.zh == LAW).ok_or("no 闭蕴破证")?;
    d.univs = parsed_decl.univs;
    d.params = parsed_decl.params;
    d.ty = parsed_decl.ty;
    let el = elaborate_unit(store.view(), &table, &unit).map_err(e("elaborate"))?;
    Ok(el.candidate.face_hash())
}
