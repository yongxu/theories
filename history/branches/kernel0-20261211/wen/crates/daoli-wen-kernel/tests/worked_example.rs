//! SPEC-0 §8.4, read from the specification itself: the byte columns of its
//! tables are assembled into the five worked preimages (law, 数, 一, 观, 同 and
//! 观自同), and compared with (a) the items written here from the section's
//! prose and encoded by this crate, (b) the vector files, (c) decode/encode.

mod common;

use common::{hex, unhex, Vectors};
use daoli_wen_kernel::law::{self, disc_from_text, Digest, LAW};
use daoli_wen_kernel::{
    decode, Constructor, Family, Field, Item, ItemKind, Label, Level, Limits, Selector, Terms,
    Visibility,
};

/// The text of §8.4.
fn section() -> String {
    let spec = std::fs::read_to_string(common::spec_path()).expect("SPEC-0 is readable");
    let start = spec.find("\n### 8.4 ").expect("§8.4 heading");
    let end = spec[start..].find("\n### 8.5 ").expect("§8.5 heading") + start;
    spec[start..end].to_string()
}

/// The five numbered parts (一 … 五) of §8.4, in order.
fn parts(text: &str) -> Vec<String> {
    let marks = ["**一、", "**二、", "**三、", "**四、", "**五、"];
    let at: Vec<usize> = marks
        .iter()
        .map(|m| text.find(m).unwrap_or_else(|| panic!("{m} in §8.4")))
        .collect();
    (0..5)
        .map(|i| text[at[i]..at.get(i + 1).copied().unwrap_or(text.len())].to_string())
        .collect()
}

/// One piece of a byte column.
#[derive(Debug)]
enum Piece {
    Bytes(Vec<u8>),
    Face(String),
    /// A 32-byte discriminator or identifier given by the text it is derived from.
    Disc(String),
}

fn is_hex_span(s: &str) -> bool {
    let compact: String = s.chars().filter(|c| *c != ' ').collect();
    !compact.is_empty()
        && compact.len() % 2 == 0
        && compact.chars().all(|c| c.is_ascii_hexdigit())
}

/// The derivation text inside a span such as `SHA-256("WEN-K0/disc" 00 ‖ "C1-NAT/Nat")`
/// (the last quoted string), or a bare `C1-LOGIC/Eq`.
fn disc_text(span: &str) -> Option<String> {
    if span.starts_with("SHA-256(") {
        let q: Vec<&str> = span.split('"').collect();
        return Some(q[q.len() - 2].to_string());
    }
    (span.contains('/') && !span.contains(' ')).then(|| span.to_string())
}

/// The byte column (second cell) of every data row of every table in `text`,
/// table by table.
fn tables(text: &str) -> Vec<Vec<Piece>> {
    let mut out = Vec::new();
    let mut current: Option<Vec<Piece>> = None;
    let mut header_rows = 0;
    for line in text.lines() {
        if !line.starts_with('|') {
            if let Some(t) = current.take() {
                out.push(t);
            }
            continue;
        }
        if current.is_none() {
            current = Some(Vec::new());
            header_rows = 2;
        }
        if header_rows > 0 {
            header_rows -= 1;
            continue;
        }
        let cell = line.split('|').nth(2).expect("a second cell");
        let pieces = current.as_mut().unwrap();
        // Walk the cell: backticked spans in order, and the marker "32 字节",
        // which takes the derivation text of the span that follows it. A
        // full-width parenthesis is a gloss (e.g. （`WEN-K0/law` 加 `00`）) and is
        // skipped, unless it holds the text a pending "32 字节" waits for.
        let mut rest = cell;
        let mut want_disc = false;
        loop {
            if !want_disc {
                if let Some(open) = rest.find('（') {
                    let first_other = [rest.find('`'), rest.find("32 字节")]
                        .into_iter()
                        .flatten()
                        .min();
                    if first_other.is_none_or(|t| open < t) {
                        let close = rest[open..].find('）').expect("closing parenthesis") + open;
                        rest = &rest[close + '）'.len_utf8()..];
                        continue;
                    }
                }
            }
            let tick = rest.find('`');
            let mark = rest.find("32 字节");
            match (tick, mark) {
                (_, Some(m)) if tick.is_none_or(|t| m < t) => {
                    want_disc = true;
                    rest = &rest[m + "32 字节".len()..];
                }
                (Some(t), _) => {
                    let after = &rest[t + 1..];
                    let close = after.find('`').expect("closing backtick");
                    let span = &after[..close];
                    rest = &after[close + 1..];
                    if want_disc {
                        if let Some(d) = disc_text(span) {
                            pieces.push(Piece::Disc(d));
                            want_disc = false;
                            continue;
                        }
                    }
                    if let Some(name) = span.strip_prefix("F_") {
                        pieces.push(Piece::Face(name.to_string()));
                    } else if is_hex_span(span) {
                        pieces.push(Piece::Bytes(unhex(&span.replace(' ', ""))));
                    } else {
                        panic!("unread span {span:?} in {cell:?}");
                    }
                }
                (None, None) => break,
                _ => unreachable!(),
            }
        }
        assert!(!want_disc, "a 32-byte field without its text: {cell:?}");
    }
    if let Some(t) = current.take() {
        out.push(t);
    }
    out
}

fn assemble(pieces: &[Piece], faces: &dyn Fn(&str) -> Digest) -> Vec<u8> {
    let mut out = Vec::new();
    for p in pieces {
        match p {
            Piece::Bytes(b) => out.extend_from_slice(b),
            Piece::Face(n) => out.extend_from_slice(&faces(n).0),
            Piece::Disc(t) => out.extend_from_slice(&disc_from_text(t).0),
        }
    }
    out
}

/// The hidden part a part states with `藏着部分：`…``.
fn stated_hidden(part: &str) -> Option<Vec<u8>> {
    let at = part.find("藏着部分：`")? + "藏着部分：`".len();
    let end = part[at..].find('`')? + at;
    Some(unhex(&part[at..end].replace(' ', "")))
}

// ---- the items of §8.4, written here from its prose

fn nat(disc: bool) -> Item {
    Item {
        universes: 0,
        posits: vec![],
        terms: Terms::new(),
        kind: ItemKind::Family(Family {
            visibility: Visibility::Shown,
            discriminator: disc.then(|| disc_from_text("C1-NAT/Nat")),
            params: vec![],
            indices: vec![],
            sort: Level::one(),
            constructors: vec![
                Constructor {
                    fields: vec![],
                    indices: vec![],
                },
                Constructor {
                    fields: vec![Field::Recursive {
                        binders: vec![],
                        indices: vec![],
                    }],
                    indices: vec![],
                },
            ],
        }),
    }
}

fn one(f_nat: Digest) -> Item {
    let mut t = Terms::new();
    let sig = t.reference(f_nat, Selector::Item, vec![]);
    let succ = t.reference(f_nat, Selector::Ctor(1), vec![]);
    let zero = t.reference(f_nat, Selector::Ctor(0), vec![]);
    let body = t.app(succ, zero);
    Item {
        universes: 0,
        posits: vec![],
        terms: t,
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: sig,
            body,
        },
    }
}

fn obs(f_nat: Digest) -> Item {
    let mut t = Terms::new();
    let sig = t.reference(f_nat, Selector::Item, vec![]);
    Item {
        universes: 0,
        posits: vec![],
        terms: t,
        kind: ItemKind::Posit {
            label: Label::Yan,
            identifier: disc_from_text("example/观-1"),
            signature: sig,
        },
    }
}

fn eq() -> Item {
    let mut t = Terms::new();
    let a_ty = t.sort(Level::Param(0));
    let a = t.var(0);
    let index = t.var(1);
    let result = t.var(0);
    Item {
        universes: 1,
        posits: vec![],
        terms: t,
        kind: ItemKind::Family(Family {
            visibility: Visibility::Shown,
            discriminator: Some(disc_from_text("C1-LOGIC/Eq")),
            params: vec![a_ty, a],
            indices: vec![index],
            sort: Level::Zero,
            constructors: vec![Constructor {
                fields: vec![],
                indices: vec![result],
            }],
        }),
    }
}

fn obs_refl(f_eq: Digest, f_nat: Digest, f_obs: Digest) -> Item {
    let mut t = Terms::new();
    let one = || vec![Level::one()];
    let e = t.reference(f_eq, Selector::Item, one());
    let n = t.reference(f_nat, Selector::Item, vec![]);
    let o = t.reference(f_obs, Selector::Item, vec![]);
    let s1 = t.app(e, n);
    let s2 = t.app(s1, o);
    let o2 = t.reference(f_obs, Selector::Item, vec![]);
    let sig = t.app(s2, o2);
    let refl = t.reference(f_eq, Selector::Ctor(0), one());
    let b1 = t.app(refl, n);
    let body = t.app(b1, o);
    Item {
        universes: 0,
        posits: vec![f_obs],
        terms: t,
        kind: ItemKind::Definition {
            visibility: Visibility::Hidden,
            discriminator: None,
            signature: sig,
            body,
        },
    }
}

#[test]
fn worked_example_of_section_8_4() {
    let text = section();
    let parts = parts(&text);
    let v = Vectors::load();
    let law_id = LAW.id();

    // 一、the law identifier.
    let t1 = tables(&parts[0]);
    assert_eq!(t1.len(), 1);
    let law_pre = assemble(&t1[0], &|n| panic!("no face {n} in the law"));
    assert_eq!(law_pre.len(), 20);
    assert_eq!(hex(&law_pre), hex(&LAW.preimage()));
    assert_eq!(hex(&law_pre), v.all["law-id"].at("preimage_hex").str());

    // The tables of 二 … 五, in order: 数, 一, 观, 同, 观自同 (public), 观自同 (hidden).
    let t2 = tables(&parts[1]);
    let t3 = tables(&parts[2]);
    let t4 = tables(&parts[3]);
    let t5 = tables(&parts[4]);
    assert_eq!((t2.len(), t3.len(), t4.len(), t5.len()), (1, 1, 1, 3));

    let nat_pub = assemble(&t2[0], &|n| panic!("数 references {n}"));
    let f_nat = law::face(&law_id, &nat_pub);
    let one_pub = assemble(&t3[0], &|n| {
        assert_eq!(n, "数");
        f_nat
    });
    let obs_pub = assemble(&t4[0], &|n| {
        assert_eq!(n, "数");
        f_nat
    });
    let f_obs = law::face(&law_id, &obs_pub);
    let eq_pub = assemble(&t5[0], &|n| panic!("同 references {n}"));
    let f_eq = law::face(&law_id, &eq_pub);
    let faces = |n: &str| match n {
        "数" => f_nat,
        "观" => f_obs,
        "同" => f_eq,
        _ => panic!("unknown face F_{n}"),
    };
    let refl_pub = assemble(&t5[1], &faces);
    let refl_hid = assemble(&t5[2], &faces);

    // Stated hidden parts of 二, 三, 四.
    let empty = unhex("00000000");
    for p in &parts[1..4] {
        assert_eq!(stated_hidden(p).as_deref(), Some(&empty[..]));
    }

    // (a) the items written from the prose, encoded here; (b) the vector files;
    // (c) decode then encode.
    let cases: [(&str, Item, Vec<u8>, Vec<u8>); 5] = [
        ("nat", nat(true), nat_pub, empty.clone()),
        ("one", one(f_nat), one_pub, empty.clone()),
        ("obs", obs(f_nat), obs_pub, empty.clone()),
        ("eq", eq(), eq_pub, empty.clone()),
        ("obs-refl", obs_refl(f_eq, f_nat, f_obs), refl_pub, refl_hid),
    ];
    for (id, item, public, hidden) in cases {
        let (p, h) = item.encode().unwrap_or_else(|r| panic!("{id}: {r}"));
        assert_eq!(hex(&p), hex(&public), "{id}: public, as §8.4 writes it");
        assert_eq!(hex(&h), hex(&hidden), "{id}: hidden, as §8.4 writes it");
        let (vp, vh) = v.parts(id);
        assert_eq!((hex(&vp), hex(&vh)), (hex(&public), hex(&hidden)), "{id}: vector file");
        let decoded = decode(&public, &hidden, &Limits::DEFAULT).expect(id);
        assert_eq!(decoded.encode().unwrap(), (public.clone(), hidden.clone()));
        let face = law::face(&law_id, &public);
        assert_eq!(face.hex(), v.all[id].at("face").at("digest_hex").str(), "{id}");
        assert_eq!(
            law::root(&face, &hidden).hex(),
            v.all[id].at("root").at("digest_hex").str(),
            "{id}"
        );
    }

    // 观自同 stands on 观: its written posit set and its references.
    let refl = decode(&v.parts("obs-refl").0, &v.parts("obs-refl").1, &Limits::DEFAULT).unwrap();
    assert_eq!(refl.posits, vec![f_obs]);
    assert_eq!(
        refl.referenced_faces().into_iter().collect::<Vec<_>>(),
        {
            let mut f = vec![f_eq, f_nat, f_obs];
            f.sort();
            f
        }
    );

    // The variant of 数 without a discriminator: flag 00, the 32 bytes deleted.
    let (p, h) = nat(false).encode().unwrap();
    let mut want = v.parts("nat").0;
    let flag_at = 1 + 4 + 1;
    assert_eq!(want[flag_at], 0x01);
    want[flag_at] = 0x00;
    want.drain(flag_at + 1..flag_at + 33);
    assert_eq!(hex(&p), hex(&want));
    assert_eq!((p, h), v.parts("nat-structural"));
}
