use daoli_wen_kernel::law::{disc_from_text, LAW_VECTOR_DIR};
use daoli_wen_kernel::{
    Constructor, Digest, Environment, Family, Field, Fuel, Item, ItemKind, Label, Level, Selector,
    Terms, Visibility, LAW,
};
use daoli_wen_lean::{export, Export, Options};
use std::{collections::BTreeMap, fs, path::PathBuf, process::Command, time::Instant};

#[derive(Default)]
struct Corpus {
    env: Environment,
    bytes: Vec<(Vec<u8>, Vec<u8>)>,
    faces: BTreeMap<String, Digest>,
    options: Options,
}

impl Corpus {
    fn load(&mut self, group: &str, ids: &[&str]) {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures.py");
        let out = Command::new("python3")
            .args(["-E", "-B"])
            .arg(path)
            .args([LAW_VECTOR_DIR, group])
            .args(ids)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        for line in String::from_utf8(out.stdout).unwrap().lines() {
            let v: Vec<_> = line.split('\t').collect();
            let (f, r) = self.admit(v[0], v[1], (unhex(v[2]), unhex(v[3])));
            assert_eq!((f.hex(), r.hex()), (v[4].into(), v[5].into()));
        }
    }

    fn admit(&mut self, id: &str, name: &str, bytes: (Vec<u8>, Vec<u8>)) -> (Digest, Digest) {
        let v = self
            .env
            .admit(&bytes.0, &bytes.1, &mut Fuel::new(10_000_000));
        assert_eq!(v.result, Ok(()), "{id}");
        assert_eq!(v.outcome(), "accept");
        self.faces.insert(id.into(), v.face);
        self.options
            .names
            .entry(v.face)
            .or_insert_with(|| name.into());
        self.bytes.push(bytes);
        (v.face, v.root)
    }

    fn emit(&self) -> Result<Export, daoli_wen_lean::ExportError> {
        let records: Vec<_> = self
            .bytes
            .iter()
            .map(|(p, h)| (p.as_slice(), h.as_slice()))
            .collect();
        export(&self.env, &records, &self.options)
    }
}

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "wen_lean_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn run(&self, args: &[&str]) -> (bool, String, f64) {
        let exe = std::env::var_os("WEN_LEAN_BIN")
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var_os("HOME").map(|home| {
                    PathBuf::from(home)
                        .join(".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean")
                })
            })
            .expect(
                "Set WEN_LEAN_BIN to the Lean 4.30.0-rc2 executable or install it under HOME/.elan",
            );
        let start = Instant::now();
        let out = Command::new(&exe)
            .args(["-j1", "-DwarningAsError=true"])
            .args(args)
            .current_dir(&self.0)
            .env("LEAN_PATH", &self.0)
            .output()
            .unwrap_or_else(|e| {
                panic!("cannot run Lean at {} ({e}); set WEN_LEAN_BIN to the Lean 4.30.0-rc2 executable",exe.display())
            });
        (
            out.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ),
            start.elapsed().as_secs_f64(),
        )
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn lean(source: &str) -> (bool, String, f64) {
    let dir = TempDir::new();
    fs::write(dir.0.join("Export.lean"), source).unwrap();
    dir.run(&["Export.lean"])
}

fn module_audit(e: &Export, extra: &str) -> (bool, String, f64) {
    let dir = TempDir::new();
    let mut source = e.source.clone();
    for name in &e.declarations {
        source.push_str(&format!("\n#print axioms {name}\n"));
    }
    fs::write(dir.0.join("Export.lean"), source).unwrap();
    let (ok, log, t) = dir.run(&["-o", "Export.olean", "Export.lean"]);
    if !ok {
        return (false, log, t);
    }
    let (ok, audit, elapsed) = audit_import(&dir, extra);
    (ok, format!("{log}{audit}"), t + elapsed)
}

fn audit_import(dir: &TempDir, extra: &str) -> (bool, String, f64) {
    fs::write(
        dir.0.join("Audit.lean"),
        format!("{}\n{extra}", include_str!("support/Audit.lean")),
    )
    .unwrap();
    dir.run(&["Audit.lean"])
}

fn check_header(e: &Export) {
    assert_eq!(
        e.source
            .lines()
            .filter(|l| l.starts_with("import "))
            .collect::<Vec<_>>(),
        ["import Init"]
    );
    assert!(e.source.contains(&LAW.id().hex()));
}

fn audited_constants(log: &str, printed: usize) -> usize {
    assert_eq!(
        log.lines()
            .filter(|l| l.ends_with("does not depend on any axioms"))
            .count(),
        printed,
        "{log}"
    );
    let count: usize = log
        .lines()
        .find_map(|l| {
            l.strip_prefix("audited ")?
                .strip_suffix(" module constants")?
                .parse()
                .ok()
        })
        .unwrap();
    assert!(count >= printed);
    count
}

fn unit_name_checks(c: &Corpus, e: &Export) -> String {
    let mut checks = String::new();
    for (unit, aliases) in &c.options.unit_aliases {
        for (name, face) in aliases {
            let local = format!("WenUnit.«{unit}».«{name}»");
            let decl = &e.items[face];
            checks.push_str(&format!("#check_wen_alias {local} => {}\n", decl.name));
            if let Some(family) = c.env.derived(face) {
                for i in 0..family.ctor_types.len() {
                    let ctor = decl.selector(Selector::Ctor(i as u32)).unwrap();
                    checks.push_str(&format!("#check_wen_alias {local}.c{i} => {ctor}\n"));
                }
                if family.rec_type.is_some() {
                    let rec = decl.selector(Selector::Rec).unwrap();
                    checks.push_str(&format!("#check_wen_alias {local}.rec => {rec}\n"));
                }
            }
        }
    }
    checks
}

fn audit(label: &str, e: &Export, extra: &str) {
    check_header(e);
    let (ok, log, seconds) = module_audit(e, extra);
    assert!(ok, "{label}\n{log}");
    let count = audited_constants(&log, e.declarations.len());
    println!("{label}: {} faces, {} mapped names, {count} module constants, {} export bytes, {seconds:.3}s including audit", e.items.len(), e.declarations.len(), e.source.len());
}

fn rejects(source: &str, extra: &str, diagnostic: &str) {
    let (ok, log, _) = lean(&format!("{source}\n{extra}\n"));
    assert!(!ok && log.contains(diagnostic), "{log}");
}

#[test]
fn eight_items_two_units_and_closed_cert_situation() {
    let mut c = Corpus::default();
    c.load("cert", &[]);
    let law = c.faces["closed-cert"];
    c.options
        .units
        .insert("Library".into(), c.faces.values().copied().collect());
    c.options
        .units
        .insert("Other".into(), vec![law, c.faces["and"]]);
    let e = c.emit().unwrap();
    assert_eq!(e.items.len(), 8);
    assert_eq!(
        e.items[&c.faces["and"]].selector(Selector::Ctor(0)),
        Some("WenGraph.«合».c0")
    );
    assert_eq!(
        e.items[&c.faces["and"]].selector(Selector::Rec),
        Some("WenGraph.«合».rec")
    );
    for (f, d) in &e.items {
        assert_eq!(d.root, c.env.roots(f).unwrap()[0]);
        assert!(e.source.contains(&f.hex()) && e.source.contains(&d.root.hex()));
    }
    assert_eq!(
        e.source
            .lines()
            .filter(|l| l.starts_with("inductive "))
            .count(),
        2
    );
    assert_eq!(
        e.source
            .lines()
            .filter(|l| l.starts_with("theorem "))
            .count(),
        3
    );
    audit(
        "closed_cert",
        &e,
        "\nexample : @WenUnit.Library.«闭蕴破证» = @WenUnit.Other.«闭蕴破证» := rfl\n#check @WenUnit.Other.«合».c0\n#check @WenUnit.Other.«合».rec\n",
    );
    let (ok, log, t) = lean(&e.source);
    assert!(ok, "{log}");
    println!("closed_cert plain compile {:.3}s", t);

    let fields = [
        "U", "Agree", "PropU", "u1", "u2", "hAgree", "hYes", "hNo", "cert", "hClosed",
    ];
    c.options
        .situations
        .insert(law, fields.iter().map(|s| s.to_string()).collect());
    let e = c.emit().unwrap();
    let api = "WenSituation.«闭蕴破证»";
    let projections = fields
        .iter()
        .map(|f| format!("s.{f}"))
        .collect::<Vec<_>>()
        .join(" ");
    let check = format!("\nexample (s : {api}.Context) : {api}.apply s = @WenGraph.«闭蕴破证» {projections} := rfl\n#check @{api}.commutes\n");
    audit("closed_cert with situation", &e, &check);
    rejects(
        &e.source,
        &check.replace("s.u1 s.u2", "s.u2 s.u1"),
        "s.Agree s.u1 s.u2\nbut is expected to have type\n  s.Agree s.u2 s.u1",
    );
}

#[test]
fn selected_root_is_the_witness_and_only_selection_changes() {
    let mut c = Corpus::default();
    c.load(
        "vectors",
        &["nat", "same-data-a", "same-data-b", "hidden-user"],
    );
    let face = c.faces["same-data-a"];
    c.options.names.insert(face, "sealed".into());
    let roots = c.env.roots(&face).unwrap();
    let a = c.emit().unwrap();
    c.options.selection.insert(face, roots[1]);
    let b = c.emit().unwrap();
    assert_eq!(a.items.len(), 3);
    assert_eq!(a.items[&face].root, roots[0]);
    assert_eq!(b.items[&face].root, roots[1]);
    // The opaque declaration selects its actual private implementation by root.
    for (e, root) in [(&a, roots[0]), (&b, roots[1])] {
        let decl = e
            .source
            .lines()
            .find(|l| l.starts_with("opaque «sealed»"))
            .unwrap();
        assert!(
            decl.ends_with(&format!(":= @_root_.WenWitness.r_{}", root.hex())),
            "{decl}"
        );
    }
    let lines: Vec<_> = a
        .source
        .lines()
        .zip(b.source.lines())
        .filter(|(a, b)| a != b)
        .collect();
    assert!(!lines.is_empty());
    for (x, y) in lines {
        assert_eq!(
            x.replace(&roots[0].hex(), "ROOT"),
            y.replace(&roots[1].hex(), "ROOT")
        );
    }
    assert_eq!(a.source.lines().count(), b.source.lines().count());
    audit("first root", &a, "");
    audit("second root", &b, "");
    c.options.selection.insert(face, Digest::of(b"unadmitted"));
    assert!(c.emit().is_err());
}

#[test]
fn opaque_data_and_family_have_no_usable_unfolding_or_selectors() {
    let mut c = Corpus::default();
    c.load("vectors", &["nat", "one", "one-hidden", "hidden-vec"]);
    let e = c.emit().unwrap();
    audit(
        "opacity",
        &e,
        "\nexample : WenGraph.one = WenGraph.nat.c1 WenGraph.nat.c0 := rfl\n",
    );
    rejects(
        &e.source,
        "example : WenGraph.«one-hidden» = WenGraph.one := rfl",
        "but is expected to have type\n  WenGraph.«one-hidden» = WenGraph.one",
    );
    assert_eq!(
        e.items[&c.faces["hidden-vec"]].selector(Selector::Ctor(0)),
        None
    );
    assert_eq!(
        e.items[&c.faces["hidden-vec"]].selector(Selector::Rec),
        None
    );
    let root = e.items[&c.faces["hidden-vec"]].root.hex();
    let control =
        format!("example : WenWitness.r_{root} Nat WenGraph.nat.c0 := @WenWitness.r_{root}.c0 Nat");
    let (ok, log, _) = lean(&format!("{}\n{control}", e.source));
    assert!(ok, "{log}");
    rejects(
        &e.source,
        &format!(
            "example : WenGraph.«hidden-vec» Nat WenGraph.nat.c0 := @WenWitness.r_{root}.c0 Nat"
        ),
        &format!("WenWitness.r_{root} Nat WenGraph.nat.c0\nbut is expected to have type\n  WenGraph.«hidden-vec» Nat WenGraph.nat.c0"),
    );
    for selector in ["c0", "rec"] {
        rejects(
            &e.source,
            &format!("#check @WenGraph.«hidden-vec».{selector}"),
            &format!("Unknown constant `WenGraph.«hidden-vec».{selector}`"),
        );
    }
}

fn posit(
    ts: Terms,
    sig: daoli_wen_kernel::TermId,
    u: u32,
    name: &str,
    posits: Vec<Digest>,
) -> Item {
    Item {
        universes: u,
        terms: ts,
        posits,
        kind: ItemKind::Posit {
            label: Label::Yan,
            identifier: disc_from_text(name),
            signature: sig,
        },
    }
}

#[test]
fn dependent_posits_are_explicit_in_dependency_order_including_in_families() {
    let mut c = Corpus::default();
    let mut ts = Terms::new();
    let prop = ts.sort(Level::Zero);
    let (p, _) = c.admit("P", "P", posit(ts, prop, 0, "P", vec![]).encode().unwrap());
    let mut ts = Terms::new();
    let sig = ts.reference(p, Selector::Item, vec![]);
    let (h, _) = c.admit("h", "h", posit(ts, sig, 0, "h", vec![p]).encode().unwrap());
    let mut ts = Terms::new();
    let sig = ts.reference(p, Selector::Item, vec![]);
    let body = ts.reference(h, Selector::Item, vec![]);
    let mut both = vec![h, p];
    both.sort();
    let law = Item {
        universes: 0,
        terms: ts,
        posits: both.clone(),
        kind: ItemKind::Definition {
            visibility: Visibility::Hidden,
            discriminator: None,
            signature: sig,
            body,
        },
    };
    c.admit("proof", "proof", law.encode().unwrap());
    let mut ts = Terms::new();
    let sig = ts.reference(p, Selector::Item, vec![]);
    let val = ts.reference(h, Selector::Item, vec![]);
    let field = ts.let_(sig, val, sig);
    let family = Item {
        universes: 0,
        terms: ts,
        posits: both,
        kind: ItemKind::Family(Family {
            visibility: Visibility::Shown,
            discriminator: None,
            params: vec![],
            indices: vec![],
            sort: Level::one(),
            constructors: vec![Constructor {
                fields: vec![Field::Ordinary(field)],
                indices: vec![],
            }],
        }),
    };
    c.admit("F", "F", family.encode().unwrap());
    let e = c.emit().unwrap();
    for (id, faces) in [
        ("P", vec![p]),
        ("h", vec![p, h]),
        ("proof", vec![p, h]),
        ("F", vec![p, h]),
    ] {
        let params = &e.items[&c.faces[id]].parameters;
        assert_eq!(params.iter().map(|k| k.face).collect::<Vec<_>>(), faces);
    }
    audit("dependent posits",&e,"\nexample (P : Prop) (h : P) : P := WenGraph.proof P h\nexample (P : Prop) (h : P) : WenGraph.F P h := @WenGraph.F.c0 P h h\n");
}

#[test]
fn polymorphic_posits_specialize_at_each_distinct_level_and_flow_through_references() {
    let mut c = Corpus::default();
    let mut t = Terms::new();
    let ty = t.sort(Level::Param(0));
    let (p, _) = c.admit(
        "poly",
        "poly",
        posit(t, ty, 1, "poly", vec![]).encode().unwrap(),
    );
    let mut t = Terms::new();
    let ty = t.sort(Level::Param(0));
    let body = t.reference(p, Selector::Item, vec![Level::Param(0)]);
    let item = Item {
        universes: 1,
        terms: t,
        posits: vec![p],
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: ty,
            body,
        },
    };
    let (pass, _) = c.admit("pass", "pass", item.encode().unwrap());
    let mut t = Terms::new();
    let a = t.reference(pass, Selector::Item, vec![Level::one()]);
    let b = t.reference(p, Selector::Item, vec![Level::Zero]);
    let body = t.pi(a, b);
    let sig = t.sort(Level::Zero);
    c.admit(
        "mixed",
        "mixed",
        Item {
            universes: 0,
            terms: t,
            posits: vec![p],
            kind: ItemKind::Definition {
                visibility: Visibility::Shown,
                discriminator: None,
                signature: sig,
                body,
            },
        }
        .encode()
        .unwrap(),
    );
    let e = c.emit().unwrap();
    audit("polymorphic posit",&e,"\nexample : (Type → Prop → Prop) ⊕ (Prop → Type → Prop) := by first | exact Sum.inl WenGraph.mixed | exact Sum.inr WenGraph.mixed\n");
}

#[test]
fn indexed_recursive_families_iota_levels_and_stable_fallback() {
    let mut c = Corpus::default();
    c.load(
        "vectors",
        &[
            "nat",
            "eq",
            "vec",
            "tree",
            "path",
            "q",
            "poly-box",
            "add",
            "vec-ih",
            "tree-ih",
            "path-ih",
            "q-ih",
            "map-cons",
            "nil-length",
            "plen-step",
            "level-imax",
        ],
    );
    c.options.names.clear();
    let e = c.emit().unwrap();
    for (f, d) in &e.items {
        assert!(d.name.contains(&f.hex()));
    }
    audit("indexed family vectors", &e, "");
    let (ok, log, t) = lean(&e.source);
    assert!(ok, "{log}");
    println!("indexed family vectors plain compile {:.3}s", t);
    c.bytes.reverse();
    assert_eq!(e.source, c.emit().unwrap().source);
}

#[test]
fn membership_missing_bytes_and_unsafe_or_colliding_names_fail_closed() {
    let mut c = Corpus::default();
    c.load("vectors", &["nat", "one"]);
    let a = c.faces["nat"];
    let b = c.faces["one"];
    c.options
        .names
        .insert(a, "break»\naxiom bad : False".into());
    assert_eq!(
        c.emit().unwrap_err().to_string(),
        r#"invalid input: invalid Lean name component "break»\naxiom bad : False""#
    );
    for reserved in ["_root_", "_"] {
        c.options.names.insert(a, reserved.into());
        assert_eq!(
            c.emit().unwrap_err().to_string(),
            format!("invalid input: invalid Lean name component {reserved:?}")
        );
    }
    c.options.names.insert(a, "one".into());
    assert_eq!(
        c.emit().unwrap_err().to_string(),
        r#"invalid input: duplicate Lean name "one""#
    );
    c.options.names.clear();
    c.bytes.remove(0);
    assert_eq!(
        c.emit().unwrap_err().to_string(),
        format!("invalid input: missing dependency {a:?} of {b:?}")
    );
    c.env = Environment::new();
    assert_eq!(
        c.emit().unwrap_err().to_string(),
        format!("invalid input: unadmitted face {b:?}")
    );
}

#[test]
fn restricted_recursors_and_unused_universes_keep_the_native_interface() {
    let mut c = Corpus::default();
    let mut t = Terms::new();
    let sort = t.sort(Level::Param(0));
    let carrier = t.var(0);
    let at = t.var(0);
    // SPEC §3.6 counts every field. Lean can eliminate this field's singleton
    // into Type because the index determines it. The Wen selector is smaller.
    let family = Item {
        universes: 1,
        terms: t,
        posits: vec![],
        kind: ItemKind::Family(Family {
            visibility: Visibility::Shown,
            discriminator: None,
            params: vec![sort],
            indices: vec![carrier],
            sort: Level::Zero,
            constructors: vec![Constructor {
                fields: vec![Field::Ordinary(carrier)],
                indices: vec![at],
            }],
        }),
    };
    let (f, _) = c.admit("singleton", "singleton", family.encode().unwrap());
    let d = c.env.derived(&f).unwrap();
    assert!(!d.large);
    let mut terms = d.terms;
    let body = terms.reference(f, Selector::Rec, vec![Level::Param(0)]);
    // u1 does not occur in the signature or the body.
    let item = Item {
        universes: 2,
        terms,
        posits: vec![],
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: d.rec_type.unwrap(),
            body,
        },
    };
    c.admit("small", "small", item.encode().unwrap());
    let e = c.emit().unwrap();
    let decl = e
        .source
        .lines()
        .find(|l| l.starts_with("def «small»"))
        .unwrap();
    assert!(
        decl.contains("let _ := Sort u1;") && !decl.contains("let _ := Sort u0;"),
        "{decl}"
    );
    c.options.units.insert("Indexed".into(), vec![f]);
    audit(
        "restricted eliminator",
        &c.emit().unwrap(),
        "\n#check @WenGraph.small.{0,3}\nexample : @WenUnit.Indexed.singleton.rec.{0} = @WenGraph.small.{0,3} := rfl\n",
    );
}

#[test]
fn situation_substitutes_a_constructor_value_and_preserves_unused_levels() {
    let mut c = Corpus::default();
    c.load("vectors", &["eq"]);
    let face = c.faces["eq"];
    let d = c.env.derived(&face).unwrap();
    let mut terms = d.terms;
    let body = terms.reference(face, Selector::Ctor(0), vec![Level::Param(0)]);
    let alias = Item {
        universes: 2,
        terms,
        posits: vec![],
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: d.ctor_types[0],
            body,
        },
    };
    let (alias, _) = c.admit("reflexivity", "reflexivity", alias.encode().unwrap());
    c.options
        .situations
        .insert(alias, vec!["A".into(), "x".into()]);
    audit(
        "unapplied constructor situation",
        &c.emit().unwrap(),
        "\n#check @WenSituation.reflexivity.apply.{1,3}\n",
    );
}

#[test]
fn changing_a_proof_root_with_a_situation_only_changes_its_selection() {
    let mut c = Corpus::default();
    c.load(
        "vectors",
        &["nat", "eq", "obs", "obs-refl", "obs-refl-beta"],
    );
    let face = c.faces["obs-refl"];
    let rs = c.env.roots(&face).unwrap();
    c.options.situations.insert(face, vec![]);
    let a = c.emit().unwrap();
    c.options.selection.insert(face, rs[1]);
    let b = c.emit().unwrap();
    assert_eq!(a.source.lines().count(), b.source.lines().count());
    for (x, y) in a
        .source
        .lines()
        .zip(b.source.lines())
        .filter(|(x, y)| x != y)
    {
        assert_eq!(
            x.replace(&rs[0].hex(), "ROOT"),
            y.replace(&rs[1].hex(), "ROOT")
        );
    }
    audit("alternative proof with posit and situation", &b, "");
}

#[test]
fn specialized_computation_distinguishes_same_typed_fields() {
    let mut c = Corpus::default();
    c.load("vectors", &["nat"]);
    let mut ts = Terms::new();
    let n = ts.reference(c.faces["nat"], Selector::Item, vec![]);
    let v = ts.var(1);
    let body = ts.lam(n, v);
    let body = ts.lam(n, body);
    let sig = ts.pi(n, n);
    let sig = ts.pi(n, sig);
    let item = Item {
        universes: 0,
        terms: ts,
        posits: vec![],
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: sig,
            body,
        },
    };
    let (f, _) = c.admit("first", "first", item.encode().unwrap());
    c.options
        .situations
        .insert(f, vec!["first".into(), "second".into()]);
    let e = c.emit().unwrap();
    audit("computational situation",&e,"\nexample (s : WenSituation.first.Context) : WenSituation.first.apply s = s.first := rfl\n");
    // Mutation type-checks the field projection. Only the commutation equation
    // can detect it, because the two fields have exactly the same type.
    let mutant = e
        .source
        .lines()
        .map(|l| {
            if l.starts_with("theorem commutes") {
                l.replacen("s.«first»", "s.«second»", 1)
            } else {
                l.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    rejects(
        &mutant,
        "",
        "s.second\nis not definitionally equal to the right-hand side\n  apply s",
    );
}

#[test]
fn situation_field_names_cannot_overwrite_lean_structure_members() {
    let mut c = Corpus::default();
    c.load("cert", &[]);
    let law = c.faces["closed-cert"];
    for field in [
        "mk",
        "rec",
        "recOn",
        "casesOn",
        "noConfusion",
        "_sizeOf_1",
        "ctorIdx",
        "below",
        "brecOn",
        "ibelow",
        "binductionOn",
    ] {
        c.options.situations.insert(law, vec![field.into()]);
        assert!(c.emit().unwrap_err().to_string().contains(field), "{field}");
    }
}

#[test]
fn selected_proof_controls_posit_instances_in_law_situation_and_caller() {
    let mut c = Corpus::default();
    let mut t = Terms::new();
    let u = t.sort(Level::Param(0));
    let (p, _) = c.admit(
        "poly",
        "poly",
        posit(t, u, 1, "poly", vec![]).encode().unwrap(),
    );
    let witness = |level: Level| {
        let mut t = Terms::new();
        let prop = t.sort(Level::Zero);
        let a = t.var(0);
        let a1 = t.var(1);
        let aa = t.pi(a, a1);
        let sig = t.pi(prop, aa);
        let x = t.var(0);
        let id = t.lam(a, x);
        let id = t.lam(prop, id);
        let ty = t.sort(level.clone());
        let value = t.reference(p, Selector::Item, vec![level]);
        let body = t.let_(ty, value, id);
        Item {
            universes: 0,
            terms: t,
            posits: vec![p],
            kind: ItemKind::Definition {
                visibility: Visibility::Hidden,
                discriminator: None,
                signature: sig,
                body,
            },
        }
    };
    let first = witness(Level::Zero);
    let (f, ra) = c.admit("law", "law", first.encode().unwrap());
    let ItemKind::Definition { signature, .. } = first.kind else {
        unreachable!()
    };
    let mut t = first.terms.clone();
    let call = t.reference(f, Selector::Item, vec![]);
    let caller = Item {
        universes: 0,
        terms: t,
        posits: vec![p],
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature,
            body: call,
        },
    };
    let (g, _) = c.admit("caller", "caller", caller.encode().unwrap());
    c.options.situations.insert(f, vec!["P".into(), "h".into()]);
    let alone = c.emit().unwrap();
    let (other, rb) = c.admit("alt", "alt", witness(Level::one()).encode().unwrap());
    assert_eq!(f, other);
    assert_ne!(ra, rb);
    for (root, level) in [(ra, Level::Zero), (rb, Level::one())] {
        c.options.selection.insert(f, root);
        let e = c.emit().unwrap();
        assert_eq!(e.items[&f].root, root);
        for face in [f, g] {
            let ps = &e.items[&face].parameters;
            assert_eq!(ps.len(), 1);
            assert_eq!((ps[0].face, &ps[0].levels), (p, &vec![level.clone()]));
            if root == ra {
                assert_eq!(*ps, alone.items[&face].parameters);
            }
        }
        audit("selected proof instance", &e, "");
    }
}

#[test]
fn polymorphic_large_recursor_passes_the_family_level_to_its_posit() {
    let mut c = Corpus::default();
    let mut t = Terms::new();
    let ty = t.sort(Level::Param(0));
    let (p, _) = c.admit("P", "P", posit(t, ty, 1, "P", vec![]).encode().unwrap());
    let mut t = Terms::new();
    let a = t.reference(p, Selector::Item, vec![Level::Param(0)]);
    let fam = Item {
        universes: 1,
        terms: t,
        posits: vec![p],
        kind: ItemKind::Family(Family {
            visibility: Visibility::Shown,
            discriminator: None,
            params: vec![],
            indices: vec![],
            sort: Level::succ(Level::Param(0)),
            constructors: vec![Constructor {
                fields: vec![Field::Ordinary(a)],
                indices: vec![],
            }],
        }),
    };
    let (f, _) = c.admit("F", "F", fam.encode().unwrap());
    let d = c.env.derived(&f).unwrap();
    assert!(d.large);
    let mut t = d.terms;
    let rec = t.reference(f, Selector::Rec, vec![Level::Param(0), Level::Param(1)]);
    let alias = Item {
        universes: 2,
        terms: t,
        posits: vec![p],
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: d.rec_type.unwrap(),
            body: rec,
        },
    };
    let (g, _) = c.admit("elim", "elim", alias.encode().unwrap());
    let e = c.emit().unwrap();
    assert_eq!(e.items[&g].parameters[0].levels, [Level::Param(1)]);
    audit("large recursor with polymorphic posit",&e,
        "\nexample (n : Nat) : @WenGraph.elim.{2,1} Nat (fun _ => Type) (fun _ => Nat) (@WenGraph.F.c0 Nat n) = Nat := rfl\n");
}

#[test]
fn hidden_family_selects_between_posit_dependent_implementations() {
    let mut c = Corpus::default();
    let mut t = Terms::new();
    let ty = t.sort(Level::one());
    let (p, _) = c.admit(
        "P",
        "P",
        posit(t, ty, 0, "hidden-family-P", vec![]).encode().unwrap(),
    );
    let mut t = Terms::new();
    let a = t.reference(p, Selector::Item, vec![]);
    let family = |count| Item {
        universes: 0,
        terms: t.clone(),
        posits: vec![p],
        kind: ItemKind::Family(Family {
            visibility: Visibility::Hidden,
            discriminator: Some(disc_from_text("hidden-family")),
            params: vec![],
            indices: vec![],
            sort: Level::one(),
            constructors: vec![Constructor {
                fields: vec![Field::Ordinary(a); count],
                indices: vec![],
            }],
        }),
    };
    let (f, ra) = c.admit("H", "H", family(1).encode().unwrap());
    let (g, rb) = c.admit("H2", "H2", family(2).encode().unwrap());
    assert_eq!(f, g);
    assert_ne!(ra, rb);
    for root in [ra, rb] {
        c.options.selection.insert(f, root);
        let e = c.emit().unwrap();
        let d = &e.items[&f];
        assert_eq!(d.root, root);
        assert_eq!(d.parameters[0].face, p);
        assert!(d.selector(Selector::Ctor(0)).is_none() && d.selector(Selector::Rec).is_none());
        let alias = e
            .source
            .lines()
            .find(|l| l.starts_with("opaque «H»"))
            .unwrap();
        assert!(alias.contains(&root.hex()));
        audit(
            "hidden family with posit and two roots",
            &e,
            "\n#check WenGraph.H Nat\n",
        );
    }
}

#[test]
fn unit_local_names_alias_shared_declarations_and_selectors() {
    let mut c = Corpus::default();
    c.load("vectors", &["nat", "one", "two"]);
    let (n, a, b) = (c.faces["nat"], c.faces["one"], c.faces["two"]);
    c.options.unit_aliases.insert(
        "A".into(),
        BTreeMap::from([("N".into(), n), ("value".into(), a)]),
    );
    c.options.unit_aliases.insert(
        "B".into(),
        BTreeMap::from([("Number".into(), n), ("value".into(), b)]),
    );
    let e = c.emit().unwrap();
    audit("unit-local names",&e,"\nexample : WenUnit.A.value = WenUnit.B.Number.c1 WenUnit.A.N.c0 := rfl\nexample : WenUnit.B.value = WenUnit.A.N.c1 WenUnit.A.value := rfl\n#check @WenUnit.B.Number.rec\n");
    let (ok, log, _) = module_audit(&e, "#check_wen_alias WenUnit.A.value => WenGraph.two");
    assert!(
        !ok && log.contains("WenUnit.A.value does not name WenGraph.two"),
        "{log}"
    );
    c.options.units.insert("A".into(), vec![b]);
    c.options.names.insert(b, "value".into());
    assert!(c
        .emit()
        .unwrap_err()
        .to_string()
        .contains("duplicate Lean name"));
}

#[test]
fn errors_distinguish_bad_input_from_limits_and_fuel() {
    use daoli_wen_kernel::Reason;
    use daoli_wen_lean::ExportError;
    assert!(matches!(
        ExportError::from(Reason::Limit),
        ExportError::Unsupported(_)
    ));
    assert!(matches!(
        ExportError::from(Reason::Fuel),
        ExportError::Exhausted(_)
    ));
    let mut c = Corpus::default();
    c.load("vectors", &["nat"]);
    c.options.names.insert(c.faces["nat"], "_".into());
    assert!(matches!(c.emit(), Err(ExportError::Input(_))));
}

#[test]
fn whole_module_audit_detects_an_unmapped_private_axiom() {
    let mut c = Corpus::default();
    c.load("vectors", &["nat"]);
    let mut e = c.emit().unwrap();
    e.source.push_str("\nprivate axiom auditTrap : True\n");
    let result = module_audit(&e, "");
    assert!(
        !result.0 && result.1.contains("auditTrap depends on axioms"),
        "{}",
        result.1
    );
}

#[test]
fn closed_cert_real_second_proof_uses_the_same_face() {
    let mut c = Corpus::default();
    c.load("cert-twin", &[]);
    let f = c.faces["closed-cert"];
    assert_eq!(f, c.faces["closed-cert-b"]);
    let roots = c.env.roots(&f).unwrap();
    assert_eq!(roots.len(), 2);
    for r in roots {
        c.options.selection.insert(f, r);
        let e = c.emit().unwrap();
        assert_eq!(e.items.len(), 8);
        assert_eq!(e.items[&f].root, r);
        audit("closed_cert source proof twin", &e, "");
    }
}

#[test]
#[ignore = "integration: replays the whole native library and compiles one shared Lean module"]
fn full_migrated_corpus_from_kernel_migration_json_compiles_and_is_axiom_free() {
    let package = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let wen = package.join("../..").canonicalize().unwrap();
    let ledger = wen.join("spec/kernel_migration.json");
    assert!(
        ledger.is_file(),
        "requires merged revision-3 wen/spec/kernel_migration.json"
    );
    // The ledger contains identities. The opt-in replay helper supplies the
    // canonical bytes and checks freshness against the complete ledger.
    let dir = TempDir::new();
    let port = wen.join("crates/daoli-wen-port");
    fs::write(dir.0.join("Cargo.toml"),format!(
        "[package]\nname='wen-migration-records'\nversion='0.0.0'\nedition='2021'\n[workspace]\n[dependencies]\ndaoli-wen-port={{path={port:?}}}\n[[bin]]\nname='records'\npath='records.rs'\n")).unwrap();
    fs::write(
        dir.0.join("records.rs"),
        include_str!("support/replay_migration.rs"),
    )
    .unwrap();
    let records = dir.0.join("records.tsv");
    let status = Command::new(env!("CARGO"))
        .args(["run", "--offline", "--quiet", "--manifest-path"])
        .arg(dir.0.join("Cargo.toml"))
        .arg("--")
        .arg(&ledger)
        .arg(&records)
        .current_dir(&wen)
        .status()
        .unwrap();
    assert!(status.success(), "native migration replay failed");
    let output = Command::new("python3")
        .args(["-E", "-B"])
        .arg(package.join("tests/fixtures.py"))
        .args([LAW_VECTOR_DIR, "migration"])
        .arg(&records)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let mut c = Corpus::default();
    let mut sealed = None;
    let mut carriers = BTreeMap::<&str, Vec<Digest>>::new();
    for row in text.lines() {
        let parts: Vec<_> = row.split('\t').collect();
        let [unit, zh, en, face, root, public, hidden] = parts[..] else {
            panic!("invalid migration row")
        };
        let face = Digest(unhex(face).try_into().unwrap());
        let root = Digest(unhex(root).try_into().unwrap());
        if !public.is_empty() {
            let bytes = (unhex(public), unhex(hidden));
            let v = c.env.admit(&bytes.0, &bytes.1, &mut Fuel::new(u64::MAX));
            assert_eq!(v.outcome(), "accept", "{unit}/{en}: {v:?}");
            assert_eq!((v.face, v.root), (face, root), "{unit}/{en}");
            c.bytes.push(bytes);
            carriers.entry(en).or_default().push(face);
        }
        assert!(c.env.has_root(&face, &root), "{unit}/{en} carrier");
        let previous = c.options.selection.insert(face, root);
        assert!(
            previous.is_none_or(|r| r == root),
            "incompatible selected roots for {face:?}"
        );
        for name in [zh, en] {
            let old = c
                .options
                .unit_aliases
                .entry(unit.into())
                .or_default()
                .insert(name.into(), face);
            assert!(
                old.is_none_or(|f| f == face),
                "{unit}/{name} names two faces"
            );
        }
        if en == "sealed_nat_scale" {
            sealed = Some(face);
        }
    }
    // Use the carrier's English name when unique across units. Homonyms keep
    // their face-derived names, and reviewed aliases stay in their own units.
    for (name, faces) in carriers {
        if let [face] = faces.as_slice() {
            c.options.names.insert(*face, name.into());
        }
    }
    let e = c.emit().unwrap();
    check_header(&e);
    assert_eq!(e.items.len(), c.env.len());
    for (face, declaration) in &e.items {
        assert_eq!(declaration.root, c.options.selection[face]);
    }
    // Compile the actual sealed declaration's RHS at its actual type, then
    // assert that rfl cannot identify the public constant with that value.
    let d = &e.items[&sealed.expect("missing migrated sealed_nat_scale")];
    assert_eq!(d.name, "WenGraph.«sealed_nat_scale»");
    assert!(d.parameters.is_empty());
    let name = d.name.strip_prefix("WenGraph.").unwrap();
    let prefix = format!("opaque {name} : ");
    let statement = e
        .source
        .lines()
        .find_map(|l| l.strip_prefix(&prefix))
        .expect("expected opaque sealed_nat_scale");
    let (ty, rhs) = statement.split_once(" := ").unwrap();
    // Compile the exact distributable source once. Both checks below import
    // that same olean, so their elapsed time is separate from compilation.
    let source = dir.0.join("Export.lean");
    fs::write(&source, &e.source).unwrap();
    let (ok, log, compile) = dir.run(&["-o", "Export.olean", "Export.lean"]);
    assert!(ok, "full native export\n{log}");
    let mut checks = unit_name_checks(&c, &e);
    let unit_names = checks.lines().count();
    checks.push_str(&format!("#check ({rhs} : {ty})\n"));
    let mut printed = 0;
    for name in &e.declarations {
        // Private witnesses are covered by the module-wide environment walk.
        // This export requests only the shared graph and its unit namespaces.
        if !name.starts_with("WenWitness.") {
            checks.push_str(&format!("#print axioms {name}\n"));
            printed += 1;
        }
    }
    let (ok, log, audit) = audit_import(&dir, &checks);
    assert!(ok, "full native export audit\n{log}");
    let count = audited_constants(&log, printed);
    assert!(count >= e.declarations.len());
    fs::write(
        dir.0.join("Opaque.lean"),
        format!("import Export\nexample : {} = {rhs} := rfl\n", d.name),
    )
    .unwrap();
    let (ok, log, _) = dir.run(&["Opaque.lean"]);
    assert!(
        !ok && log.contains("error: Type mismatch\n  rfl") && log.contains("sealed_nat_scale ="),
        "{log}"
    );
    println!(
        "full migrated native corpus: {} units, {} faces, {unit_names} unit names and selectors, {printed} mapped constants checked, {count} module constants, {} export bytes, {compile:.3}s compile, {audit:.3}s audit",
        c.options.unit_aliases.len(), e.items.len(), e.source.len()
    );
    // Set this path to retain the verified file after the temporary olean and
    // controls are removed. Publish only after every check succeeds.
    if let Some(output) = std::env::var_os("WEN_LEAN_CORPUS_OUT") {
        fs::copy(source, output).expect("write verified WEN_LEAN_CORPUS_OUT");
    }
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}
