//! Step 2.2. Rehearse the native migration in a fresh, disposable kernel environment.
//! The table is evidence. Only reviewed aliases may share a face in the completed migration.
mod compare;
mod convert;
mod identified;
mod iota;
mod pins;

use crate::{corpus::wen_dir, util::J};
use daoli_wen_dong::{ItemAt as At, WenStore};
use daoli_wen_kernel as k;
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_skin::{admit_source, DualName, Skin, SkinSideTable, UnitNames};
use daoli_wen_ti::{Body, Fuel, ItemIdx, Node as _, Zi};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    time::{Duration, Instant},
};

type Faces = BTreeMap<At, k::Digest>;
type Support = BTreeMap<At, BTreeSet<At>>;
fn s(value: impl Into<String>) -> J {
    J::S(value.into())
}
fn obj<const N: usize>(values: [(&str, J); N]) -> J {
    J::Obj(values.into_iter().map(|(name, v)| (name.to_owned(), v)).collect())
}
fn names(n: &DualName) -> J {
    J::Arr(vec![s(&n.zh), s(&n.en)])
}

/// The two canonical record parts, together with their source address in the manifest.
pub struct Record {
    pub unit: String,
    pub index: usize,
    pub public: Vec<u8>,
    pub hidden: Vec<u8>,
}
pub struct Measurement {
    records: Vec<Record>,
    alias_candidates: Vec<Record>,
    item_names: BTreeMap<String, (k::Digest, k::Digest)>,
    complete: bool,
    pub json: String,
    pub order: Vec<String>,
    /// Sum of the elapsed time inside Environment::admit (excludes conversion and comparison).
    pub admission_time: Duration,
    pub max_fuel: u64,
    pub max_fuel_item: String,
}

impl Measurement {
    /// The source declaration's candidate bytes, including an alias's unsubmitted
    /// wrapper. Use admitted_library and resolve_item_name for selected records.
    pub fn candidate(&self, unit: &str, index: usize) -> Option<(&[u8], &[u8])> {
        let r = self
            .records
            .iter()
            .chain(&self.alias_candidates)
            .find(|r| r.unit == unit && r.index == index)?;
        Some((&r.public, &r.hidden))
    }
    /// Resolve either spelling of an item to the selected face and root in the completed library.
    pub fn resolve_item_name(&self, name: &str) -> Option<(k::Digest, k::Digest)> {
        if self.complete {
            self.item_names.get(name).copied()
        } else {
            None
        }
    }
    /// The migrated library in dependency order. An unreviewed collision, refusal or comparison
    /// failure stops delivery, even if another source already admitted the same face.
    pub fn admitted_library(&self) -> Result<&[Record], &'static str> {
        if self.complete {
            Ok(&self.records)
        } else {
            Err("migration stopped; see the item and collision rows")
        }
    }
}

fn load() -> Result<(WenStore, SkinSideTable), String> {
    let mut files: Vec<_> = fs::read_dir(wen_dir().join("wen-native"))
        .map_err(|e| e.to_string())?
        .map(|e| e.map(|e| e.path()))
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    files.retain(|p| p.extension().is_some_and(|x| x == "wenz"));
    files.sort();
    let mut store = WenStore::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    for path in files {
        let source = fs::read_to_string(&path).map_err(|e| e.to_string())?;
        admit_source(
            &mut store,
            &mut table,
            &source,
            Skin::Zh,
            &mut Fuel::new(u64::MAX),
        )
        .map_err(|e| format!("{}: {e:?}", path.display()))?;
    }
    Ok((store, table))
}

fn legacy_dependencies(unit: &Zi<Xing>, at: At) -> BTreeSet<At> {
    let meta = &unit.items()[usize::from(at.item.0)];
    let mut stack = vec![meta.sig];
    if let Body::Shown(l) | Body::Hidden(l) = meta.body {
        stack.push(l);
    }
    let mut seen = BTreeSet::new();
    let mut deps = BTreeSet::new();
    while let Some(l) = stack.pop() {
        if !seen.insert(l) {
            continue;
        }
        let node = &unit.nodes()[l.0 as usize];
        node.visit_locals(&mut |l| stack.push(l));
        node.visit_items(&mut |i| {
            deps.insert(At::new(at.face, i));
        });
        node.visit_imports(&mut |i| {
            let imp = unit.imports()[i.0 as usize];
            deps.insert(At::new(imp.face, imp.item));
        });
    }
    deps
}

fn manifest(unit: &UnitNames, i: usize) -> J {
    let n = &unit.items[i];
    let mut j = obj([("unit", s(&unit.id)), ("names", names(&n.name))]);
    if let Some(rec) = &n.rec {
        j.set("recursor", names(rec));
        j.set(
            "constructors",
            J::Arr(n.ctors.iter().map(|c| names(&c.name)).collect()),
        );
    }
    j
}

/// Changing the choice of ready unit leaves presentation in the legacy table's order.
/// Every pass computes its own renaming, canonical bytes and admissions from scratch.
pub fn measure(reverse: bool) -> Result<Measurement, String> {
    let (store, table) = load()?;
    audit(&store, &table, reverse)
}

fn origin(table: &SkinSideTable, at: At) -> String {
    let u = table.unit(at.face).unwrap();
    format!("{}/{}", u.id, u.items[usize::from(at.item.0)].name.en)
}

fn locator(table: &SkinSideTable, at: At) -> String {
    format!("{}[{}]", table.unit(at.face).unwrap().id, at.item.0)
}

#[derive(Default)]
struct Audit {
    env: k::Environment,
    pinned_texts: BTreeMap<At, String>,
    faces: Faces,
    /// Eligible old keys and the admitted roots they select, including names of reviewed aliases.
    selected: BTreeMap<At, k::Digest>,
    rulings: BTreeMap<At, identified::Ruling>,
    old_support: Support,
    candidate_support: BTreeMap<k::Digest, BTreeSet<k::Digest>>,
    records: BTreeMap<At, Record>,
    rows: BTreeMap<At, J>,
    admission_time: Duration,
    max_fuel: u64,
    max_fuel_item: String,
    incomplete: bool,
}

impl Audit {
    fn visit(
        &mut self,
        store: &WenStore,
        table: &SkinSideTable,
        unit: &UnitNames,
        i: usize,
    ) -> Result<(), String> {
        let zi = store.get(unit.face).unwrap();
        let meta = &zi.items()[i];
        let at = At::new(unit.face, ItemIdx(i as u16));
        let name = origin(table, at);
        let old = obj([
            ("law", s(k::Digest(zi.law_id().0).hex())),
            ("face", s(k::Digest(unit.face.0).hex())),
            ("root", s(k::Digest(unit.root.0).hex())),
            ("item_index", J::N(i as u64)),
        ]);
        let mut row = obj([("old", old), ("manifest", manifest(unit, i))]);

        let mut deps = legacy_dependencies(zi, at);
        let aliases: Vec<_> = deps
            .iter()
            .filter_map(|d| {
                let rule = self.rulings.get(d)?;
                Some(s(format!(
                    "{} → {}",
                    locator(table, *d),
                    locator(table, rule.carrier)
                )))
            })
            .collect();
        if !aliases.is_empty() {
            row.set("through_reviewed_alias", J::Arr(aliases));
        }
        let support: BTreeSet<_> = deps
            .iter()
            .flat_map(|d| self.old_support[d].iter().copied())
            .collect();
        let mut reach = support.clone();
        if meta.body == Body::Posited {
            reach.insert(at);
        }
        self.old_support.insert(at, reach);

        let pinned_text = self.pinned_texts.get(&at).map(String::as_str);
        let candidate = convert::item(zi, meta, pinned_text, &self.faces, &self.candidate_support)
            .and_then(|it| it.encode().map_err(|e| e.to_string()));
        let (public, hidden) = match candidate {
            Ok(bytes) => bytes,
            Err(e) => {
                self.incomplete = true;
                row.set("admission", s("not_attempted"))
                    .set("reason", s(e))
                    .set("outcome", s("unconverted"));
                self.rows.insert(at, row);
                return Ok(());
            }
        };
        let law = k::law::LAW.id();
        let face = k::law::face(&law, &public);
        let root = k::law::root(&face, &hidden);
        // The encoder already validated these bytes with NONE. The independent
        // reader must not preempt the environment's own size-limit verdict.
        let decoded = k::decode(&public, &hidden, &k::Limits::NONE).map_err(|e| format!("{name}: {e}"))?;
        self.faces.insert(at, face);
        let mut reach: BTreeSet<_> = decoded.posits.iter().copied().collect();
        if matches!(decoded.kind, k::ItemKind::Posit { .. }) {
            reach.insert(face);
        }
        self.candidate_support.insert(face, reach);
        let mut new = obj([
            ("law", s(law.hex())),
            ("face", s(face.hex())),
            ("root", s(root.hex())),
            (
                "posit_set",
                J::Arr(decoded.posits.iter().map(|p| s(p.hex())).collect()),
            ),
        ]);
        match &decoded.kind {
            k::ItemKind::Posit {
                identifier, label, ..
            } => {
                new.set("identifier", s(identifier.hex()))
                    .set("label", J::N(label.byte().into()));
                new.set(
                    "identifier_text",
                    s(pinned_text.ok_or("posit has no pinned identifier text")?),
                );
            }
            k::ItemKind::Family(k::Family {
                discriminator: Some(d),
                ..
            })
            | k::ItemKind::Definition {
                discriminator: Some(d),
                ..
            } => {
                new.set("discriminator", s(d.hex())).set(
                    "discriminator_text",
                    s(pinned_text.ok_or("discriminator has no pinned text")?),
                );
            }
            _ => {}
        }

        // A shared face alone never makes an old dependency available. An alias
        // becomes eligible only after its ruling and its admitted carrier are checked.
        if let Some(rule) = self.rulings.get(&at) {
            deps.insert(rule.carrier);
        }
        let unavailable: Vec<_> = deps
            .iter()
            .filter(|d| !self.selected.contains_key(d))
            .map(|at| s(origin(table, *at)))
            .collect();
        let mut omitted_wrapper = false;
        let resolved = if !unavailable.is_empty() {
            row.set("admission", s("not_attempted"))
                .set("outcome", s("dependency_blocked"))
                .set("unavailable", J::Arr(unavailable));
            false
        } else if let Some(rule) = self.rulings.get(&at) {
            let selected = self.selected[&rule.carrier];
            let carrier = &self.records[&rule.carrier];
            omitted_wrapper = rule
                .check_candidate(&decoded, face, &public, &carrier.public)
                .map_err(|e| format!("{name}: {e}"))?;
            if omitted_wrapper {
                row.set("unsubmitted_candidate_root", s(root.hex()));
            } else if hidden != carrier.hidden {
                return Err(format!("{name}: shown definitions differ in their hidden bytes"));
            }
            new.set("root", s(selected.hex()));
            row.set("admission", s("alias_not_submitted"))
                .set("outcome", s("identified_alias"));
            self.selected.insert(at, selected);
            true
        } else {
            let mut fuel = k::Fuel::new(u64::MAX);
            let start = Instant::now();
            let verdict = self.env.admit(&public, &hidden, &mut fuel);
            self.admission_time += start.elapsed();
            if fuel.used() > self.max_fuel {
                self.max_fuel = fuel.used();
                self.max_fuel_item = name.clone();
            }
            if (verdict.face, verdict.root) != (face, root) {
                return Err(format!("{name}: admission identity differs"));
            }
            row.set("admission", s(verdict.outcome()));
            match verdict.result {
                Ok(()) => {
                    self.selected.insert(at, root);
                    true
                }
                Err(reason) => {
                    row.set("reason", s(reason.code()))
                        .set("outcome", s("unadmitted"));
                    if reason == k::Reason::Cycle && decoded.referenced_faces().contains(&face) {
                        let source: Vec<_> = deps
                            .iter()
                            .filter(|d| self.faces.get(d) == Some(&face))
                            .map(|d| s(origin(table, *d)))
                            .collect();
                        row.set(
                            "diagnosis",
                            s("Renaming a cited declaration creates an edge to this candidate's own face."),
                        )
                        .set("self_edge_from", J::Arr(source));
                    }
                    false
                }
            }
        };
        row.set("new", new);
        let (mut aspects, equal) = compare::item(
            store,
            &self.env,
            &self.faces,
            at,
            pinned_text,
            &decoded,
            &support,
            resolved,
        );
        if omitted_wrapper && equal {
            aspects.set("body", s("omitted_forwarding_proof"));
        }
        row.set("comparison", aspects);
        if resolved && (!self.rulings.contains_key(&at) || !equal) {
            row.set("outcome", s(if equal { "equal" } else { "different" }));
        }
        self.incomplete |= !resolved || !equal;
        self.rows.insert(at, row);
        self.records.insert(
            at,
            Record {
                unit: unit.id.clone(),
                index: i,
                public,
                hidden,
            },
        );
        Ok(())
    }

    // Rule 8.18 compares prospective faces of *all* declarations, including a
    // rejected second root and an idempotent admission. Compare the bytes as well.
    fn collisions(&mut self, table: &SkinSideTable) -> Result<Vec<J>, String> {
        let mut groups = Vec::new();
        for (face, items) in identified::unreviewed_groups(
            &self.faces,
            self.rulings.iter().map(|(alias, r)| (alias, &r.carrier)),
        )? {
            self.incomplete = true;
            let first = &self.records[&items[0]];
            let same_public = items.iter().all(|at| self.records[at].public == first.public);
            let same_hidden = items.iter().all(|at| self.records[at].hidden == first.hidden);
            let diagnosis = match (same_public, same_hidden) {
                (false, _) => "Digest collision between distinct public byte strings",
                (true, true) => "Identical public and hidden bytes at distinct old declarations",
                (true, false) => "Identical public bytes with different hidden bodies",
            };
            let declarations = items
                .iter()
                .map(|at| {
                    let row = self.rows.get_mut(at).unwrap();
                    row.set("collision", s(face.hex()));
                    if self.selected.contains_key(at) {
                        row.set("outcome", s("collision"));
                    }
                    s(origin(table, *at))
                })
                .collect();
            groups.push(obj([
                ("face", s(face.hex())),
                ("declarations", J::Arr(declarations)),
                ("diagnosis", s(diagnosis)),
            ]));
        }
        Ok(groups)
    }

    fn identifications(&mut self, table: &SkinSideTable) -> Vec<J> {
        let mut pairs = Vec::new();
        for (alias, rule) in &self.rulings {
            let carrier = locator(table, rule.carrier);
            for at in [*alias, rule.carrier] {
                if let Some(J::Obj(row)) = self.rows.get_mut(&at) {
                    row.get_mut("manifest").unwrap().set("carrier", s(&carrier));
                    if at == rule.carrier
                        && matches!(row.get("outcome"),Some(J::S(outcome)) if outcome=="equal")
                    {
                        row.insert("outcome".into(), s("identified_carrier"));
                    }
                }
            }
            pairs.push(obj([
                ("alias", s(locator(table, *alias))),
                ("carrier", s(carrier)),
                ("face", s(self.faces[alias].hex())),
                ("reason", s(&rule.reason)),
                ("ruling_date", s(&rule.date)),
            ]));
        }
        pairs
    }
}

fn audit(store: &WenStore, table: &SkinSideTable, reverse: bool) -> Result<Measurement, String> {
    let mut audit = Audit {
        rulings: identified::load(store, table)?,
        pinned_texts: pins::load(store, table)?,
        ..Audit::default()
    };
    let mut finished = BTreeSet::new();
    let mut order = Vec::new();
    while finished.len() < table.units().len() {
        let mut ready = table.units().iter().filter(|u| {
            !finished.contains(&u.face)
                && store
                    .get(u.face)
                    .unwrap()
                    .imports()
                    .iter()
                    .all(|i| finished.contains(&i.face))
        });
        let unit = if reverse { ready.next_back() } else { ready.next() }.ok_or("unit dependency cycle")?;
        let zi = store.get(unit.face).unwrap();
        if zi.root() != unit.root || zi.items().len() != unit.items.len() {
            return Err(format!("unit manifest mismatch: {}", unit.id));
        }
        order.push(unit.id.clone());
        for i in 0..zi.items().len() {
            audit.visit(store, table, unit, i)?;
        }
        finished.insert(unit.face);
    }
    let collisions = audit.collisions(table)?;
    let identified = audit.identifications(table);
    let mut rows = Vec::new();
    let mut records = Vec::new();
    let mut alias_candidates = Vec::new();
    let mut item_names = BTreeMap::new();
    for u in table.units() {
        for i in 0..u.items.len() {
            let at = At::new(u.face, ItemIdx(i as u16));
            rows.push(audit.rows.remove(&at).unwrap());
            if let Some(&root) = audit.selected.get(&at) {
                let name = &u.items[i].name;
                for spelling in [&name.en, &name.zh] {
                    item_names.insert(spelling.clone(), (audit.faces[&at], root));
                }
            }
            if let Some(record) = audit.records.remove(&at) {
                if audit.rulings.contains_key(&at) {
                    alias_candidates.push(record);
                } else {
                    records.push(record);
                }
            }
        }
    }
    let complete = !audit.incomplete;
    let json = obj([
        ("schema", s("wen-kernel-migration-v2")),
        ("reading", s("For admitted declarations and aliases, new identifies the selected face and root. An alias selects its carrier’s admitted root. admission distinguishes submissions, aliases and blocked dependencies. comparison reads both byte segments and compares syntax after renaming each reference, including its selector and universe arguments. For each constructor, wen-li conversion checks the redex against an independently built reduct headed by a fresh minor variable. The result of one kernel ι step must equal that reduct syntactically. Manifest names and order are outside identity.")),
        ("law_revision", J::N(k::law::LAW.revision.into())),
        ("status", s(if complete { "complete" } else { "stopped" })),
        ("pinned_texts", s("kernel_migration_texts.json")),
        ("reviewed_pairs", s("kernel_migration_identified.json")),
        ("identified", J::Arr(identified)),
        ("notes", s("The trunk's 四壁分层证 read the witness one stratum up, using the 述 wrapper under stratum 2. The native port dropped both and its proof only cites 展隙. 四壁分层证 names 展隙 here. When quotation becomes library data in plan step 5.1, the strata claim is to be restated with a different statement and face. Until step 5.1, 全脊总契 lists the 展隙 pillar twice: its 柱四壁分层证 conjunct resolves to 柱展隙 and its 四壁分层证 proof citation resolves to 展隙. The cross-library face check under rules 8.18 and 8.19, including 然否 and DBool with opposite constructor orders, is deferred until migration of the prelude and .wen4 libraries.")),
        ("collisions", J::Arr(collisions)),
        ("items", J::Arr(rows)),
    ])
    .to_string_pretty();
    Ok(Measurement {
        json,
        order,
        records,
        alias_candidates,
        item_names,
        complete,
        admission_time: audit.admission_time,
        max_fuel: audit.max_fuel,
        max_fuel_item: audit.max_fuel_item,
    })
}
