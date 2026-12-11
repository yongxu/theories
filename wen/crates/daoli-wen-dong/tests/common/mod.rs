//! Shared test support: the native corpus in one store, with its name table.
//!
//! The corpus is loaded the way `daoli-wen-referee/tests/native_corpus_e2e.rs`
//! loads it: every `wen/wen-native/*.wenz`, in file-name order, admitted
//! through the skin into one `Store<Xing, WenLiLaw>`. Names live only in the
//! `SkinSideTable`; the crate under test never sees them.
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use daoli_wen_dong::{ItemAt, Pool, Split, Sub, Telescope, Tm, WenStore};
use daoli_wen_li::{Level, WenLiLaw};
use daoli_wen_skin::{admit_source, NameRef, Skin, SkinSideTable};
use daoli_wen_ti::{Fuel, Store};

/// Corpus-wide figures the tests pin, kept in this one place. Any session that
/// adds units or laws to `wen/wen-native` changes them: re-read the tables the
/// tests print (`-- --nocapture`) before re-freezing these numbers.
pub mod corpus {
    /// Committed units of the native corpus.
    pub const UNITS: usize = 31;
    /// Items over all units.
    pub const ITEMS: usize = 1097;
    /// `出 律` items (`speak::laws`).
    pub const LAWS: usize = 541;
    /// Entries over the telescopes of those laws (split at declared binders).
    pub const ENTRIES: usize = 2703;
    /// The message every corpus-count assertion carries.
    pub const REFREEZE: &str = "the native corpus changed; re-read the printed tables before re-freezing tests/common/mod.rs `corpus`";
}

/// Budget for admitting the corpus (the referee test's figure).
pub const CORPUS_FUEL: u64 = 500_000_000;

/// Budget for one analysis in a test.
pub const FUEL: u64 = 50_000_000;

pub fn fuel() -> Fuel {
    Fuel::new(FUEL)
}

/// `wen/` (the workspace root).
pub fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("crates dir").parent().expect("wen dir")
}

/// Every `.wenz` file of `wen/wen-native`, in file-name order.
pub fn corpus_files() -> Vec<PathBuf> {
    let dir = workspace_root().join("wen-native");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
        .map(|entry| entry.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "wenz"))
        .collect();
    files.sort();
    files
}

/// The whole native corpus in one store, and its names.
pub fn load_corpus() -> (WenStore, SkinSideTable) {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut fuel = Fuel::new(CORPUS_FUEL);
    for file in corpus_files() {
        let src = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("read {}: {e}", file.display()));
        admit_source(&mut store, &mut table, &src, Skin::Zh, &mut fuel)
            .unwrap_or_else(|e| panic!("failed to admit {}: {e:?}", file.display()));
    }
    (store, table)
}

/// A unit with two `内` items and two `出` laws whose proofs name them (a copy of
/// 然真/真异假 and 数前/继单 with the helpers made interior). The generated corpus
/// has no `内` item (everything is `出` unless the trunk marks it otherwise), so
/// the tests of the interior rule admit this unit on top of it.
pub const INTERIOR_UNIT: &str = r#"
(子 DONG-IN|"懂内"|"DONG-IN"
(内 用 透 内然真|inner_bool_is_true (理) ([b : 然否]) : 理境 :=
  (析 b : (函 ([_ : 然否]) 理境)
    [真然 () => 真]
    [假然 () => 空]))
(出 律 藏 内真异假|inner_true_ne_false (理) () : (非 ((@ 同 1) 然否 真然 假然)) :=
  (函 ([h : ((@ 同 1) 然否 真然 假然)])
    ((@ 同延 1) 然否 内然真 真然 假然 h 真立)))
(内 用 透 内前|inner_pred (理) ([n : 数]) : 数 :=
  ((@ 数归 1) (函 ([_ : 数]) 数) 数零 (函 ([k : 数] [_ : 数]) k) n))
(出 律 藏 内继单|inner_succ_inj (理) ([m : 数] [n : 数] [h : ((@ 同 1) 数 (数继 m) (数继 n))]) :
  ((@ 同 1) 数 m n) :=
  ((@ 同映 1 1) 数 数 内前 (数继 m) (数继 n) h))
) ; end 子 DONG-IN
"#;

/// The corpus with [`INTERIOR_UNIT`] admitted on top.
pub fn load_corpus_with_interior() -> (WenStore, SkinSideTable) {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, INTERIOR_UNIT);
    (store, table)
}

/// Admit more zh `.wenz` text into a test's own store (situations,
/// counter-witnesses). Never touches the corpus files.
pub fn admit(store: &mut WenStore, table: &mut SkinSideTable, src: &str) {
    admit_source(store, table, src, Skin::Zh, &mut Fuel::new(CORPUS_FUEL))
        .unwrap_or_else(|e| panic!("failed to admit test unit: {e:?}"));
}

/// The item a zh or en name denotes.
pub fn item(table: &SkinSideTable, name: &str) -> ItemAt {
    let (face, item) = table.item_by_name(name).unwrap_or_else(|| panic!("no item named {name}"));
    ItemAt { face, item }
}

/// The declared binder names of an item (the side table's `params`).
pub fn param_names(table: &SkinSideTable, at: ItemAt) -> Vec<String> {
    table.item_names(at.face, at.item).expect("item names").params.clone()
}

/// The telescope of the item named `name`, split at its declared binders and
/// carrying their names.
pub fn named_telescope(store: &WenStore, table: &SkinSideTable, pool: &mut Pool, name: &str) -> Telescope {
    let at = item(table, name);
    let names = param_names(table, at);
    let mut tel = daoli_wen_dong::telescope(store.view(), pool, at, Split::At(names.len()), &mut fuel())
        .unwrap_or_else(|e| panic!("telescope of {name}: {e:?}"));
    tel.set_names(names);
    tel
}

/// The global a zh or en name denotes, as a pool term at `levels`: an item, a
/// constructor or a recursor.
pub fn global(pool: &mut Pool, table: &SkinSideTable, name: &str, levels: &[Level]) -> Tm {
    match table.lookup(name).unwrap_or_else(|| panic!("no global named {name}")) {
        NameRef::Item { face, item } => pool.cst(ItemAt { face, item }, levels),
        NameRef::Ctor { face, item, ctor } => pool.ctor(ItemAt { face, item }, ctor, levels),
        NameRef::Rec { face, item } => pool.rec(ItemAt { face, item }, levels),
    }
}

/// `真然 = 假然` in `然否` (`Eq.{1} Bool true false`): a closed, false proposition.
pub fn true_eq_false(pool: &mut Pool, table: &SkinSideTable) -> Tm {
    let one = Level::one();
    let eq = global(pool, table, "同", &[one]);
    let args = [global(pool, table, "然否", &[]), global(pool, table, "真然", &[]), global(pool, table, "假然", &[])];
    pool.apps(eq, &args)
}

/// The statement of `tel` without entry `k`, as its remaining entry types
/// (each in the context of the ones before it) and its conclusion. Panics if a
/// later type or the conclusion mentions `k`: then there is no such statement.
pub fn statement_without(pool: &mut Pool, tel: &Telescope, k: usize) -> (Vec<Tm>, Tm) {
    let (n, k) = (tel.len() as u16, k as u16);
    let mut f = fuel();
    // A term under entries `0 .. scope` sees entry `x` as index `scope - 1 - x`.
    let mut past = |pool: &mut Pool, t: Tm, scope: u16| {
        pool.rebind(
            t,
            &mut |v| {
                let x = scope - 1 - v;
                match x.cmp(&k) {
                    core::cmp::Ordering::Equal => None,
                    core::cmp::Ordering::Less if scope > k => Some(Sub::Var(v - 1)),
                    _ => Some(Sub::Var(v)),
                }
            },
            &mut f,
        )
        .expect("entry k is mentioned later")
    };
    let mut doms = Vec::new();
    for (j, e) in tel.entries.iter().enumerate() {
        if j as u16 != k {
            doms.push(past(pool, e.ty, j as u16));
        }
    }
    let concl = past(pool, tel.conclusion, n);
    (doms, concl)
}

/// `agree := λ (a b : Tr). 同 Q (prefixOf T a) (prefixOf T b)` in the context of
/// 验不推常 (`Tr Q prefixOf T TailProp tGood tBad hAgree hYes hNo clf`): the
/// relation its proof hands to 闭蕴破证.
pub fn prefix_agreement(pool: &mut Pool, table: &SkinSideTable) -> Tm {
    let tr = pool.var(10);
    let tr_under_a = pool.var(11);
    // Under `a b`: Q = #11, prefixOf = #10, T = #9, a = #1, b = #0.
    let eq = global(pool, table, "同", &[Level::succ(Level::Param(1))]);
    let (q, prefix_of, t, a, b) = (pool.var(11), pool.var(10), pool.var(9), pool.var(1), pool.var(0));
    let pa = pool.apps(prefix_of, &[t, a]);
    let pb = pool.apps(prefix_of, &[t, b]);
    let body = pool.apps(eq, &[q, pa, pb]);
    let inner = pool.lam(tr_under_a, body);
    pool.lam(tr, inner)
}

/// The display names of a telescope's entries (`?` where none).
pub fn names_of(tel: &Telescope) -> Vec<String> {
    tel.entries.iter().map(|e| e.name.clone().unwrap_or_else(|| "?".into())).collect()
}
