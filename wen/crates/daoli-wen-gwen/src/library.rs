//! The library a text can draw on with `引`.
//!
//! Two layers, in one fixed order:
//!
//! 1. the native units of `wen/wen-native/00…04*.wenz` (file 00 is preloaded by
//!    [`GeneralSession::with_bootstrap`]);
//! 2. the public chapters of `wen/library/*.gwen`, written in the general
//!    language on top of the native units.
//!
//! `引 裂蕴。` admits the unit that declares 裂蕴 and the units it rests on, and
//! nothing else. Because every inductive carries a content-derived 64-bit tag
//! scoped to its own unit, library units can be admitted in any order and after
//! user-defined inductives without changing any `FaceId`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_ti::{FaceId, Fuel, RootId, Store};

use daoli_wen_skin::ast::{DeclAst, Term, UnitAst};
use daoli_wen_skin::elab::admit_unit;
use daoli_wen_skin::keywords::Skin;
use daoli_wen_skin::parser::parse_wenz;
use daoli_wen_skin::table::SkinSideTable;
use daoli_wen_skin::STEP_BUDGET;

use super::elab_bridge::{
    collect_decl_free_refs, collect_term_free_ast_refs, unit_words, GeneralError, GeneralSession,
};
use super::instances::InstanceEntry;

type R<T> = Result<T, GeneralError>;

/// The native files (compressed with `WLZ1` at build time), in admission order.
pub const NATIVE_LIBRARY_WLZ: [&[u8]; 5] = [
    include_bytes!(concat!(env!("OUT_DIR"), "/native_0.wenz.wlz")),
    include_bytes!(concat!(env!("OUT_DIR"), "/native_1.wenz.wlz")),
    include_bytes!(concat!(env!("OUT_DIR"), "/native_2.wenz.wlz")),
    include_bytes!(concat!(env!("OUT_DIR"), "/native_3.wenz.wlz")),
    include_bytes!(concat!(env!("OUT_DIR"), "/native_4.wenz.wlz")),
];

/// Decompress all 5 frozen native library `.wenz` sources (`00..04`).
pub fn native_library_sources() -> [String; 5] {
    [
        super::wlz::decompress_wlz1(NATIVE_LIBRARY_WLZ[0]).expect("native_0.wenz.wlz valid"),
        super::wlz::decompress_wlz1(NATIVE_LIBRARY_WLZ[1]).expect("native_1.wenz.wlz valid"),
        super::wlz::decompress_wlz1(NATIVE_LIBRARY_WLZ[2]).expect("native_2.wenz.wlz valid"),
        super::wlz::decompress_wlz1(NATIVE_LIBRARY_WLZ[3]).expect("native_3.wenz.wlz valid"),
        super::wlz::decompress_wlz1(NATIVE_LIBRARY_WLZ[4]).expect("native_4.wenz.wlz valid"),
    ]
}

/// Deterministic SHA-256 fingerprint of the embedded bootstrap library
/// (`NATIVE_LIBRARY_WLZ` + `PUBLIC_CHAPTERS` + crate version).
///
/// Length-prefixed over every input chunk so edits to any native unit,
/// public chapter, or crate version automatically change the fingerprint.
pub fn bootstrap_fingerprint() -> [u8; 32] {
    let mut h = daoli_wen_ti::sha256::Sha256::new();
    h.update(b"WEN_GWEN_BOOTSTRAP_V1");
    let ver = env!("CARGO_PKG_VERSION").as_bytes();
    h.update(&(ver.len() as u64).to_le_bytes());
    h.update(ver);
    h.update(&(NATIVE_LIBRARY_WLZ.len() as u64).to_le_bytes());
    for chunk in NATIVE_LIBRARY_WLZ {
        h.update(&(chunk.len() as u64).to_le_bytes());
        h.update(chunk);
    }
    h.update(&(PUBLIC_CHAPTERS.len() as u64).to_le_bytes());
    for chapter in PUBLIC_CHAPTERS {
        let bytes = chapter.as_bytes();
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    }
    h.finalize()
}

/// Public chapters, each allowed to import the native units and the chapters before it.
pub const PUBLIC_CHAPTERS: &[&str] = &[include_str!("../../../library/split.gwen")];

/// One library unit a compiled text rests on. A bundle carries these so that a
/// reader who replays its chapters admits the same units first ([`replay_library`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryUnit {
    pub id: String,
    pub face: FaceId,
    pub root: RootId,
}

/// What `引` can reach: one row per unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryEntry {
    pub id: String,
    pub label: String,
    pub words: Vec<String>,
    /// Everything `引` accepts for this unit: its id, both labels, and every name it
    /// declares in either edition, constructors and recursors included.
    pub names: BTreeSet<String>,
    /// Ids of the units this one rests on, the preloaded ones left out.
    pub rests_on: Vec<String>,
    /// Loaded in every session, with or without `引`.
    pub preloaded: bool,
}

#[derive(Debug)]
pub(crate) struct LibUnit {
    pub(crate) ast: UnitAst,
    /// Direct dependencies, as indices into [`Library::units`].
    deps: BTreeSet<usize>,
    pub(crate) implicits: BTreeMap<String, Vec<bool>>,
    pub(crate) instance_masks: BTreeMap<String, Vec<bool>>,
    pub(crate) instances: Vec<InstanceEntry>,
    pub(crate) preloaded: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct Library {
    units: Vec<Rc<LibUnit>>,
    /// Every declared word. No two units declare the same one.
    by_word: BTreeMap<String, usize>,
    /// Unit ids and both labels. A word goes before them: 子 names a unit and, elsewhere, a word.
    by_title: BTreeMap<String, usize>,
    public_loaded: usize,
}

impl Library {
    pub(crate) fn native() -> R<Self> {
        let mut lib = Library {
            units: Vec::new(),
            by_word: BTreeMap::new(),
            by_title: BTreeMap::new(),
            public_loaded: 0,
        };
        for (file, src) in native_library_sources().iter().enumerate() {
            let units = parse_wenz(src, Skin::Zh)
                .map_err(|e| GeneralError::new("E-GEN-LIBRARY", 0, format!("公共库第 {file} 份解析失败: {e}")))?;
            for ast in units {
                let implicits = unit_type_masks(&ast);
                lib.push(ast, implicits, BTreeMap::new(), Vec::new(), file == 0)?;
            }
        }
        Ok(lib)
    }

    /// This library with its next public chapter compiled and appended.
    pub(crate) fn with_next_public(&self) -> R<Self> {
        let src = PUBLIC_CHAPTERS[self.public_loaded];
        let mut session = GeneralSession::over_library(Rc::new(self.clone()))?;
        let bundle = session.compile(src)?;
        let mut lib = self.clone();
        for ch in &bundle.chapters {
            let units = parse_wenz(&ch.canonical_zh_wenz, Skin::Zh)
                .map_err(|e| GeneralError::new("E-GEN-LIBRARY", 0, format!("公共篇「{}」回读失败: {e}", ch.id)))?;
            for ast in units {
                if ast.decls.iter().any(|d| d.rec_name.is_some()) {
                    // Native units and public chapters share one numbering; a type here
                    // would renumber every text written before the chapter was added.
                    return Err(GeneralError::new(
                        "E-GEN-LIBRARY",
                        0,
                        format!("公共篇「{}」不得自立新型", ast.id),
                    ));
                }
                let own: BTreeSet<&str> = unit_words(&ast).collect();
                let implicits = ch
                    .implicits_after
                    .iter()
                    .filter(|(k, _)| own.contains(k.as_str()))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                let instance_masks = session
                    .instance_masks()
                    .iter()
                    .filter(|(k, _)| own.contains(k.as_str()))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                let instances = session
                    .instances()
                    .exported_entries()
                    .into_iter()
                    .filter(|e| own.contains(e.name.as_str()))
                    .collect();
                lib.push(ast, implicits, instance_masks, instances, false)?;
            }
        }
        lib.public_loaded += 1;
        Ok(lib)
    }

    pub(crate) fn public_loaded(&self) -> usize {
        self.public_loaded
    }

    fn push(
        &mut self,
        ast: UnitAst,
        implicits: BTreeMap<String, Vec<bool>>,
        instance_masks: BTreeMap<String, Vec<bool>>,
        instances: Vec<InstanceEntry>,
        preloaded: bool,
    ) -> R<()> {
        let idx = self.units.len();
        let mut refs = BTreeSet::new();
        for d in &ast.decls {
            collect_decl_free_refs(d, &mut refs);
        }
        let own: BTreeSet<&str> = unit_words(&ast).collect();
        let deps = refs
            .iter()
            .filter(|r| !own.contains(r.as_str()))
            .filter_map(|r| self.by_word.get(r).copied())
            .collect();
        for w in &own {
            if self.by_word.insert(String::from(*w), idx).is_some() {
                return Err(GeneralError::new("E-GEN-LIBRARY", 0, format!("公共库中「{w}」有两处来历")));
            }
        }
        for w in [&ast.id, &ast.zh_label, &ast.en_label] {
            self.by_title.entry(w.clone()).or_insert(idx);
        }
        self.units.push(Rc::new(LibUnit {
            ast,
            deps,
            implicits,
            instance_masks,
            instances,
            preloaded,
        }));
        Ok(())
    }

    pub(crate) fn find(&self, name: &str) -> Option<usize> {
        self.by_word.get(name).or_else(|| self.by_title.get(name)).copied()
    }

    pub(crate) fn unit(&self, idx: usize) -> &LibUnit {
        &self.units[idx]
    }

    /// `idx` and everything it rests on, in library order, the preloaded units left out.
    pub(crate) fn closure(&self, idx: usize) -> Vec<usize> {
        let mut seen = BTreeSet::new();
        let mut todo = alloc::vec![idx];
        while let Some(i) = todo.pop() {
            if !self.units[i].preloaded && seen.insert(i) {
                todo.extend(self.units[i].deps.iter().copied());
            }
        }
        seen.into_iter().collect()
    }

    /// Admit unit `idx`. Its inductive tags are content-derived, so admission
    /// order never changes its `FaceId`.
    pub(crate) fn admit(
        &self,
        idx: usize,
        store: &mut Store<Xing, WenLiLaw>,
        table: &mut SkinSideTable,
        fuel: &mut Fuel,
    ) -> R<LibraryUnit> {
        let u = &self.units[idx];
        let res = admit_unit(store, table, &u.ast, fuel);
        let receipt =
            res.map_err(|e| GeneralError::new("E-GEN-LIBRARY", 0, format!("公共库单元「{}」入库失败: {e}", u.ast.id)))?;
        let zi = store
            .get(receipt.face)
            .ok_or_else(|| GeneralError::new("E-GEN-LIBRARY", 0, "公共库单元入库后无法读回"))?;
        Ok(LibraryUnit { id: u.ast.id.clone(), face: zi.face_hash(), root: zi.root() })
    }

    /// Admit the recorded units that `table` does not hold yet, and check that each
    /// one, new or already there, is the unit that was recorded.
    pub(crate) fn replay(
        &self,
        recorded: &[LibraryUnit],
        store: &mut Store<Xing, WenLiLaw>,
        table: &mut SkinSideTable,
        fuel: &mut Fuel,
    ) -> R<()> {
        for want in recorded {
            let same = match table.unit_by_id(&want.id) {
                Some(_) => holds(want, store, table),
                None => {
                    let idx = self.units.iter().position(|u| u.ast.id == want.id).ok_or_else(|| {
                        GeneralError::new("E-GEN-LIBRARY", 0, format!("公共库中没有单元「{}」", want.id))
                    })?;
                    self.admit(idx, store, table, fuel)? == *want
                }
            };
            if !same {
                return Err(GeneralError::new(
                    "E-GEN-LIBRARY",
                    0,
                    format!("公共库单元「{}」与来稿所记不是同一个", want.id),
                ));
            }
        }
        Ok(())
    }
}

/// Does `table` hold this very unit, hidden proofs included?
fn holds(want: &LibraryUnit, store: &Store<Xing, WenLiLaw>, table: &SkinSideTable) -> bool {
    table.unit_by_id(&want.id).is_some_and(|have| have.face == want.face)
        && store.get(want.face).is_some_and(|zi| zi.root() == want.root)
}

/// Admit into `store` the library units a compiled bundle rests on. Call it after
/// the bootstrap and before the bundle's chapters.
pub fn replay_library(
    recorded: &[LibraryUnit],
    store: &mut Store<Xing, WenLiLaw>,
    table: &mut SkinSideTable,
    fuel: &mut Fuel,
) -> R<()> {
    if recorded.iter().all(|w| holds(w, store, table)) {
        return Ok(());
    }
    let mut lib = Library::native()?;
    while lib.public_loaded < PUBLIC_CHAPTERS.len()
        && recorded.iter().any(|w| !lib.units.iter().any(|u| u.ast.id == w.id))
    {
        lib = lib.with_next_public()?;
    }
    lib.replay(recorded, store, table, fuel)
}

/// Every unit `引` can reach, in library order.
pub fn library_index() -> R<Vec<LibraryEntry>> {
    let mut lib = Library::native()?;
    while lib.public_loaded < PUBLIC_CHAPTERS.len() {
        lib = lib.with_next_public()?;
    }
    Ok(lib
        .units
        .iter()
        .enumerate()
        .map(|(i, u)| LibraryEntry {
            id: u.ast.id.clone(),
            label: u.ast.zh_label.clone(),
            words: u.ast.decls.iter().map(|d| d.name.zh.clone()).collect(),
            names: unit_words(&u.ast)
                .chain([&*u.ast.id, &*u.ast.zh_label, &*u.ast.en_label])
                .map(String::from)
                .collect(),
            rests_on: lib
                .closure(i)
                .into_iter()
                .filter(|&j| j != i)
                .map(|j| lib.units[j].ast.id.clone())
                .collect(),
            preloaded: u.preloaded,
        })
        .collect())
}

/// A fresh budget for replaying library units.
pub(crate) fn library_fuel() -> Fuel {
    Fuel::new(STEP_BUDGET)
}

/// Native units are written with every argument in place. When one is imported, a
/// parameter that is a type may be left out if the type of a later written
/// parameter mentions it: `裂蕴 窗 问`, not `裂蕴 S Q 窗 问`. `(@ 裂蕴 u v) S Q 窗 问`
/// still gives everything.
pub(crate) fn unit_type_masks(ast: &UnitAst) -> BTreeMap<String, Vec<bool>> {
    let mut out = BTreeMap::new();
    for d in &ast.decls {
        let mask = type_mask(d);
        if mask.iter().any(|&b| b) {
            out.insert(d.name.zh.clone(), mask.clone());
            out.insert(d.name.en.clone(), mask);
        }
    }
    out
}

fn type_mask(d: &DeclAst) -> Vec<bool> {
    let mentions = |ty: &Term, name: &str| {
        let mut refs = BTreeSet::new();
        collect_term_free_ast_refs(ty, &BTreeSet::new(), &mut refs);
        refs.contains(name)
    };
    let is_type = |ty: &Term| matches!(ty, Term::Type(_) | Term::Sort(_));
    d.params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            is_type(&p.ty) && d.params[i + 1..].iter().any(|q| !is_type(&q.ty) && mentions(&q.ty, &p.name))
        })
        .collect()
}
