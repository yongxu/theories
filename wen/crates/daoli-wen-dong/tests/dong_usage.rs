//! 重建境 on the real corpus: the site table of 闭蕴破证, and the corpus-wide
//! list of entries that no proof cites.
//!
//! Run with `-- --nocapture` to see the tables.

mod common;

use common::*;
use daoli_wen_dong::usage::{frames, usage, Usage};
use daoli_wen_dong::{speak, EntryKind, Pool, Split};
use daoli_wen_skin::{Skin, SkinSideTable};

fn kind_letter(k: EntryKind) -> &'static str {
    match k {
        EntryKind::Data => "D",
        EntryKind::Hypothesis => "H",
        EntryKind::Undecided => "U",
    }
}

/// How an entry that no step of the proof cites stands in the statement.
/// Derived from the usage; never stored.
fn class_of(u: &Usage, e: usize) -> &'static str {
    let x = &u.uses[e];
    let kind = u.telescope.entries[e].kind;
    match (x.is_unused(), kind) {
        (true, EntryKind::Hypothesis) => "idle-hypothesis",
        (true, _) => "idle-data",
        (false, EntryKind::Hypothesis) => "hypothesis-in-statement",
        (false, _) if x.in_conclusion => "data-in-conclusion",
        (false, _) => "data-in-types-only",
    }
}

/// (i) 闭蕴破证: every hypothesis entry is cited by the proof. The per-entry
/// site table is printed and its shape asserted.
#[test]
fn closed_cert_every_hypothesis_is_used() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let view = store.view();
    let at = item(&table, "闭蕴破证");
    let names = param_names(&table, at);
    let mut u = usage(view, &mut pool, at, Split::At(names.len()), &mut fuel()).unwrap();
    u.telescope.set_names(names.clone());
    let name_of = |at: daoli_wen_dong::ItemAt| table.name_of(at.face, at.item, Skin::Zh).unwrap_or("?").to_string();

    println!("闭蕴破证: bound {} of {} entries", u.bound, u.telescope.len());
    println!("{:<3} {:<8} {:<4} {:>5}  {:<20} {:<5} first sites (below the λ-prefix; depth; outer frame)", "#", "name", "kind", "sites", "in_types", "concl");
    let mut shape = Vec::new();
    for (e, x) in u.uses.iter().enumerate() {
        let ent = &u.telescope.entries[e];
        let mut shown = Vec::new();
        for s in x.sites.iter().take(3) {
            let fr = frames(view, &pool, &u, s).unwrap();
            let outer = fr.first().map(|f| format!("{f:?}")).unwrap_or_else(|| "-".into());
            let outer = match fr.first() {
                Some(daoli_wen_dong::Frame::Arg { of, arg }) => format!("Arg({} #{arg})", name_of(*of)),
                _ => outer,
            };
            shown.push(format!("{:?}@{} {}", &s.path[u.bound..], s.depth, outer));
        }
        println!(
            "{:<3} {:<8} {:<4} {:>5}  {:<20} {:<5} {}",
            e,
            names[e],
            kind_letter(ent.kind),
            x.sites.len(),
            format!("{:?}", x.in_types),
            x.in_conclusion,
            shown.join(" | ")
        );
        shape.push((ent.kind, x.sites.len()));
    }

    // Shape: ten entries, the four hypotheses (hAgree hYes hNo hClosed) each cited.
    let hyps: Vec<usize> = (0..u.telescope.len()).filter(|&e| u.telescope.entries[e].kind == EntryKind::Hypothesis).collect();
    assert_eq!(hyps, [5, 6, 7, 9]);
    for &e in &hyps {
        assert!(!u.uses[e].sites.is_empty(), "hypothesis {} is not cited", names[e]);
    }
    let sites: Vec<usize> = shape.iter().map(|(_, s)| *s).collect();
    assert_eq!(sites, [15, 0, 15, 7, 7, 3, 2, 2, 19, 3]);
    // The only entry with no site is Agree, a datum that lives in the types of hAgree and hClosed.
    assert_eq!(u.uses.iter().filter(|x| x.sites.is_empty()).map(|x| x.entry).collect::<Vec<_>>(), [1]);
    assert_eq!(class_of(&u, 1), "data-in-types-only");
    // Every site really is the variable of its entry.
    let body = u.body.unwrap();
    for x in &u.uses {
        for s in &x.sites {
            let var = pool.var(s.depth + (u.bound - 1 - x.entry) as u16);
            assert_eq!(pool.at_path(body, &s.path), Some((var, u.bound as u16 + s.depth)));
        }
    }
}

/// The corpus-wide table of entries that no step of their own proof cites,
/// one line per entry: `law<TAB>entry<TAB>name<TAB>kind<TAB>class`.
fn uncited_table(store: &daoli_wen_dong::WenStore, table: &SkinSideTable) -> (usize, usize, Vec<String>) {
    let mut pool = Pool::new();
    let (mut laws, mut entries, mut lines) = (0usize, 0usize, Vec::new());
    for at in speak::laws(store) {
        let names = param_names(table, at);
        let mut u = usage(store.view(), &mut pool, at, Split::At(names.len()), &mut fuel()).unwrap();
        if u.body.is_none() {
            continue; // posited: no proof to read
        }
        u.telescope.set_names(names.clone());
        laws += 1;
        entries += u.telescope.len();
        let law = table.name_of(at.face, at.item, Skin::Zh).unwrap_or("?").to_string();
        for e in 0..u.telescope.len() {
            if e < u.bound && u.uses[e].sites.is_empty() {
                let kind = kind_letter(u.telescope.entries[e].kind);
                lines.push(format!("{law}\t{e}\t{}\t{kind}\t{}", names[e], class_of(&u, e)));
            }
        }
    }
    (laws, entries, lines)
}

/// (ii) Corpus-wide: every 出 律 with a reachable body, the entries its proof
/// never cites. Frozen in `tests/data/uncited_entries.txt`.
#[test]
fn corpus_uncited_entries_are_frozen() {
    let (store, table) = load_corpus();
    let (laws, entries, lines) = uncited_table(&store, &table);
    println!("laws analysed: {laws}; entries analysed: {entries}; entries no proof step cites: {}", lines.len());
    for l in &lines {
        println!("  {l}");
    }
    let idle = lines.iter().filter(|l| l.ends_with("\tidle-hypothesis") || l.ends_with("\tidle-data")).count();
    println!("of which idle (in neither the proof nor the statement): {idle}");

    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/uncited_entries.txt");
    let frozen = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    let frozen: Vec<String> =
        frozen.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).map(str::to_string).collect();
    assert_eq!(lines, frozen, "the corpus-wide table changed; re-read it before re-freezing");
    assert_eq!((laws, entries), (corpus::LAWS, corpus::ENTRIES), "{}", corpus::REFREEZE);
    // Idle entries (in neither the proof nor the statement) are findings about the
    // library, pinned by name: 敞位不默升 (wen-core 03, C5-COALIGN) states the
    // hypothesis hOpen (`base u1 = 判敞`) and neither its proof nor its conclusion
    // mentions it (so `base` reaches the statement only through hOpen's type).
    let idle_lines: Vec<&str> = lines
        .iter()
        .filter(|l| l.ends_with("\tidle-hypothesis") || l.ends_with("\tidle-data"))
        .map(String::as_str)
        .collect();
    assert_eq!(idle_lines, ["敞位不默升\t8\thOpen\tH\tidle-hypothesis"], "idle premises");
    assert_eq!(idle, 1);
}
