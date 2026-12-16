//! Typing, conversion, universes, opacity and posits (SPEC-0 §1, §2, §3.5–3.6,
//! §4, §6), each case on items built here. Every refused admission is checked
//! to leave the environment exactly as it was (`kit::admit_bytes`).

mod common;
mod kit;

use std::rc::Rc;

use daoli_wen_kernel::law::{self, LAW};
use daoli_wen_kernel::level::{level_can_be_zero, level_eq, level_leq};
use daoli_wen_kernel::{
    decode, Environment, Fuel, Item, ItemKind, Label, Level, Limits, Node, Reason, TermId, Terms, Visibility,
};
use kit::*;

// ---------------------------------------------------------------- universes

#[test]
fn two_unequal_universe_arguments_swapped_are_refused() {
    let mut env = Environment::new();
    // K.{u,v} : Π (A : Sort u) (B : Sort v), Sort u := λ A B. A
    let k = accept(
        &mut env,
        &shown(
            2,
            pi("A", sort(p(0)), pi("B", sort(p(1)), sort(p(0)))),
            lam("A", sort(p(0)), lam("B", sort(p(1)), v("A"))),
        ),
    );
    let sig = pi("A", sort(p(0)), pi("B", sort(p(1)), sort(p(0))));
    let good = shown(
        2,
        sig.clone(),
        lam("A", sort(p(0)), lam("B", sort(p(1)), app(item(k, vec![p(0), p(1)]), vec![v("A"), v("B")]))),
    );
    accept(&mut env, &good);
    let swapped = shown(
        2,
        sig,
        lam("A", sort(p(0)), lam("B", sort(p(1)), app(item(k, vec![p(1), p(0)]), vec![v("A"), v("B")]))),
    );
    refuse(&mut env, &swapped, Reason::Type);
    // The same swap is harmless when the two arguments are equal levels.
    let equal = shown(
        1,
        pi("A", sort(p(0)), pi("B", sort(p(0)), sort(p(0)))),
        lam("A", sort(p(0)), lam("B", sort(p(0)), app(item(k, vec![p(0), p(0)]), vec![v("A"), v("B")]))),
    );
    accept(&mut env, &equal);
    // Wrong number of level arguments.
    refuse(&mut env, &shown(1, sort(lsucc(p(0))), item(k, vec![p(0)])), Reason::LevelCount);
}

#[test]
fn levels_compare_by_value_not_by_writing() {
    let mut env = Environment::new();
    // Sort u : Sort (succ (max u u)): succ u = succ (max u u) at every valuation.
    accept(&mut env, &shown(1, sort(lsucc(Level::max(p(0), p(0)))), sort(p(0))));
    // Sort (imax 1 (succ u)) : Sort (succ (succ u)): imax 1 (succ u) = succ u.
    accept(&mut env, &shown(1, sort(lsucc(lsucc(p(0)))), sort(Level::imax(Level::one(), lsucc(p(0))))));
    // References whose level arguments are equal only by value: K.{max u 0} = K.{u}.
    let k = accept(&mut env, &shown(1, sort(lsucc(p(0))), sort(p(0))));
    let b = base(&mut env);
    let claim = |l: Level| {
        law_item(
            1,
            vec![],
            b.eq(lsucc(lsucc(p(0))), sort(lsucc(p(0))), item(k, vec![Level::max(p(0), Level::Zero)]), item(k, vec![l.clone()])),
            b.refl(lsucc(lsucc(p(0))), sort(lsucc(p(0))), item(k, vec![p(0)])),
        )
    };
    accept(&mut env, &claim(p(0)));
    refuse(&mut env, &claim(Level::Zero), Reason::Type);
    // A shown definition whose type does not depend on its level but whose
    // value does: E.{0} and E.{1} are both propositions and not convertible,
    // even though they have the same head and no arguments.
    let e = accept(
        &mut env,
        &shown(1, prop(), pi("A", sort(p(0)), pi("P", prop(), arr(v("P"), v("P"))))),
    );
    let one = Level::one();
    refuse(
        &mut env,
        &law_item(0, vec![], b.eq(one.clone(), prop(), item(e, vec![Level::Zero]), item(e, vec![one.clone()])), b.refl(one.clone(), prop(), item(e, vec![Level::Zero]))),
        Reason::Type,
    );
    accept(
        &mut env,
        &law_item(0, vec![], b.eq(one.clone(), prop(), item(e, vec![one.clone()]), item(e, vec![Level::max(one.clone(), Level::Zero)])), b.refl(one.clone(), prop(), item(e, vec![one.clone()]))),
    );
    // But not when the values differ: Sort (succ u) is not Sort u.
    refuse(&mut env, &shown(1, sort(lsucc(p(0))), sort(lsucc(p(0)))), Reason::Type);
}

#[test]
fn a_field_that_breaks_the_bound_at_one_valuation_only_is_refused() {
    let mut env = Environment::new();
    // W.{u} : Sort u with a field (P : Prop): 1 ≤ u fails at u = 0 only.
    let w = Fam {
        universes: 1,
        visibility: Visibility::Shown,
        discriminator: disc("test/W"),
        posits: vec![],
        params: vec![],
        indices: vec![],
        sort: p(0),
        ctors: vec![Ct { fields: vec![Fd::Ord("P", prop())], indices: vec![] }],
    };
    refuse(&mut env, &w.item(), Reason::Universe);
    // With the result level max 1 u the bound holds at every valuation.
    let w1 = Fam { sort: Level::max(Level::one(), p(0)), ..w };
    accept(&mut env, &w1.item());
    // In Sort 0 there is no bound: a field in Sort 2 is fine.
    let big = Fam {
        universes: 0,
        visibility: Visibility::Shown,
        discriminator: disc("test/Big"),
        posits: vec![],
        params: vec![],
        indices: vec![],
        sort: Level::Zero,
        ctors: vec![Ct { fields: vec![Fd::Ord("T", ty1())], indices: vec![] }],
    };
    let bf = accept(&mut env, &big.item());
    // One constructor whose field is not a proposition: small elimination.
    assert!(!env.derived(&bf).unwrap().large);
}

#[test]
fn an_application_that_would_need_cumulativity_is_refused() {
    let mut env = Environment::new();
    let id2 = lam("A", sort(Level::succ(Level::one())), v("A"));
    // (λ (A : Sort 2). A) (Sort 1) : Sort 2 — fine.
    accept(&mut env, &shown(0, sort(Level::succ(Level::one())), app(id2.clone(), vec![ty1()])));
    // (λ (A : Sort 2). A) (Sort 0): Sort 0 : Sort 1, not Sort 2.
    refuse(&mut env, &shown(0, sort(Level::succ(Level::one())), app(id2, vec![prop()])), Reason::Type);
    // Sort 0 is not of type Sort 2.
    refuse(&mut env, &shown(0, sort(Level::succ(Level::one())), prop()), Reason::Type);
}

// ---------------------------------------------------------------- conversion

#[test]
fn closed_function_eta_converts() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let nn = || arr(b.nat(), b.nat());
    let succ = || ctor(b.nat, 1, vec![]);
    let one = Level::one();
    // (λ x. succ x) = succ, by refl: Π-η.
    let eta = law_item(
        0,
        vec![],
        b.eq(one.clone(), nn(), lam("x", b.nat(), app(succ(), vec![v("x")])), succ()),
        b.refl(one.clone(), nn(), succ()),
    );
    accept(&mut env, &eta);
    // And the other way round.
    let eta2 = law_item(
        0,
        vec![],
        b.eq(one.clone(), nn(), succ(), lam("x", b.nat(), app(succ(), vec![v("x")]))),
        b.refl(one.clone(), nn(), succ()),
    );
    accept(&mut env, &eta2);
    // With the λ on the inferred side: refl (λ x. succ x) against λ = succ.
    let eta3 = law_item(
        0,
        vec![],
        b.eq(one.clone(), nn(), lam("x", b.nat(), app(succ(), vec![v("x")])), succ()),
        b.refl(one.clone(), nn(), lam("x", b.nat(), app(succ(), vec![v("x")]))),
    );
    accept(&mut env, &eta3);
    // Directly, both ways, and a non-example.
    let mut t = daoli_wen_kernel::Terms::new();
    let l = build(&mut t, &[], &lam("x", b.nat(), app(succ(), vec![v("x")])));
    let s = build(&mut t, &[], &succ());
    let z = build(&mut t, &[], &lam("x", b.nat(), b.zero()));
    assert_eq!(env.convertible(&t, l, s, 0, &mut fuel()), Ok(true));
    assert_eq!(env.convertible(&t, s, l, 0, &mut fuel()), Ok(true));
    assert_eq!(env.convertible(&t, z, s, 0, &mut fuel()), Ok(false));
    // β, ζ and δ: let-bound and shown-definition values unfold.
    let dbl = accept(
        &mut env,
        &shown(0, nn(), lam("n", b.nat(), app(succ(), vec![app(succ(), vec![v("n")])]))),
    );
    let two = b.succ(b.succ(b.zero()));
    let beta = law_item(
        0,
        vec![],
        b.eq(one.clone(), b.nat(), app(item(dbl, vec![]), vec![b.zero()]), two.clone()),
        let_("t", b.nat(), two.clone(), b.refl(one.clone(), b.nat(), v("t"))),
    );
    accept(&mut env, &beta);
}

#[test]
fn there_is_no_proof_irrelevance() {
    let mut env = Environment::new();
    let b = base(&mut env);
    // T := Π (P : Prop), P → P → P, a proposition.
    let t = || pi("P", prop(), pi("p", v("P"), pi("q", v("P"), v("P"))));
    let first = || lam("P", prop(), lam("p", v("P"), lam("q", v("P"), v("p"))));
    let second = || lam("P", prop(), lam("p", v("P"), lam("q", v("P"), v("q"))));
    let z = Level::Zero;
    let claim = law_item(0, vec![], b.eq(z.clone(), t(), first(), second()), b.refl(z.clone(), t(), first()));
    refuse(&mut env, &claim, Reason::Type);
    let mut t2 = daoli_wen_kernel::Terms::new();
    let a = build(&mut t2, &[], &first());
    let c = build(&mut t2, &[], &second());
    assert_eq!(env.convertible(&t2, a, c, 0, &mut fuel()), Ok(false));
    assert_eq!(env.convertible(&t2, a, a, 0, &mut fuel()), Ok(true));
}

// ---------------------------------------------------------------- opacity

#[test]
fn hidden_definitions_do_not_unfold() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let one = Level::one();
    // A hidden datum must carry a discriminator; a hidden proof must not.
    let datum = |d| definition(0, Visibility::Hidden, d, vec![], b.nat(), b.zero());
    refuse(&mut env, &datum(None), Reason::RefusedDiscriminator);
    let n = accept(&mut env, &datum(disc("test/n")));
    let proof_with_disc = definition(
        0,
        Visibility::Hidden,
        disc("test/p"),
        vec![],
        b.eq(one.clone(), b.nat(), b.zero(), b.zero()),
        b.refl(one.clone(), b.nat(), b.zero()),
    );
    refuse(&mut env, &proof_with_disc, Reason::RefusedDiscriminator);
    // n = zero is not by refl: the hidden body does not unfold.
    let claim = law_item(0, vec![], b.eq(one.clone(), b.nat(), item(n, vec![]), b.zero()), b.refl(one.clone(), b.nat(), b.zero()));
    refuse(&mut env, &claim, Reason::Type);
    // The same with a shown definition is accepted.
    let s = accept(&mut env, &shown(0, b.nat(), b.zero()));
    let claim = law_item(0, vec![], b.eq(one.clone(), b.nat(), item(s, vec![]), b.zero()), b.refl(one.clone(), b.nat(), b.zero()));
    accept(&mut env, &claim);
}

#[test]
fn a_hidden_family_shows_its_type_only() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let hv = Fam {
        universes: 0,
        visibility: Visibility::Hidden,
        discriminator: disc("test/HNat"),
        posits: vec![],
        params: vec![],
        indices: vec![],
        sort: Level::one(),
        ctors: vec![
            Ct { fields: vec![], indices: vec![] },
            Ct { fields: vec![Fd::Rec("n", vec![], vec![])], indices: vec![] },
        ],
    };
    let h = accept(&mut env, &hv.item());
    let d = env.derived(&h).unwrap();
    assert!(d.ctor_types.is_empty() && d.rec_type.is_none());
    // Its type is visible.
    accept(&mut env, &shown(0, ty1(), item(h, vec![])));
    // Its constructors and recursor are not.
    refuse(&mut env, &shown(0, item(h, vec![]), ctor(h, 0, vec![])), Reason::Selector);
    refuse(
        &mut env,
        &shown(0, prop(), app(rec(h, vec![Level::Zero]), vec![])),
        Reason::Selector,
    );
    // Constructor out of range, and constructors of a definition.
    refuse(&mut env, &shown(0, b.nat(), ctor(b.nat, 2, vec![])), Reason::Selector);
    let one = accept(&mut env, &shown(0, b.nat(), b.succ(b.zero())));
    refuse(&mut env, &shown(0, b.nat(), ctor(one, 0, vec![])), Reason::Selector);
}

// ---------------------------------------------------------------- posits

#[test]
fn posits_are_typed_parameters() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let o = accept(&mut env, &posit(0, Label::Yan, "test/o", vec![], b.nat()));
    assert_eq!(env.support(&o).unwrap(), vec![o]);
    assert!(env.posit_set(&o).unwrap().is_empty());
    // Used at its type: accepted with the posit in its set.
    let d = accept(&mut env, &definition(0, Visibility::Shown, None, vec![o], b.nat(), b.succ(item(o, vec![]))));
    assert_eq!(env.posit_set(&d).unwrap(), &[o]);
    assert_eq!(env.support(&d).unwrap(), vec![o]);
    // Used at another type: refused.
    refuse(&mut env, &definition(0, Visibility::Shown, None, vec![o], prop(), item(o, vec![])), Reason::Type);
    // It does not unfold: o = zero has no refl proof.
    let one = Level::one();
    refuse(
        &mut env,
        &law_item(0, vec![o], b.eq(one.clone(), b.nat(), item(o, vec![]), b.zero()), b.refl(one.clone(), b.nat(), b.zero())),
        Reason::Type,
    );
    // Inherited: a law citing only d stands on o.
    let inherit = |posits| {
        law_item(
            0,
            posits,
            b.eq(one.clone(), b.nat(), item(d, vec![]), item(d, vec![])),
            b.refl(one.clone(), b.nat(), item(d, vec![])),
        )
    };
    refuse(&mut env, &inherit(vec![]), Reason::PositSet);
    let e = accept(&mut env, &inherit(vec![o]));
    assert_eq!(env.posit_set(&e).unwrap(), &[o]);
    // Written too large.
    let o2 = accept(&mut env, &posit(0, Label::Yuan, "test/o2", vec![], b.nat()));
    refuse(&mut env, &inherit(vec![o, o2]), Reason::PositSet);
    // A 闻 posit may be recorded but not stood on.
    let w = accept(&mut env, &posit(0, Label::Wen, "test/w", vec![o], app(item(b.eq, vec![one.clone()]), vec![b.nat(), item(o, vec![]), item(o, vec![])])));
    assert_eq!(env.support(&w).unwrap().len(), 2);
    // Well typed, the set written exactly: refused only because it stands on w.
    refuse(
        &mut env,
        &law_item(0, vec![o, w], b.eq(one.clone(), b.nat(), item(o, vec![]), item(o, vec![])), item(w, vec![])),
        Reason::Wen,
    );
}

#[test]
fn a_posit_in_an_unused_let_of_a_hidden_familys_field_is_in_the_posit_set() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let o = accept(&mut env, &posit(0, Label::Yan, "test/o", vec![], b.nat()));
    let fam = |posits: Vec<_>| Fam {
        universes: 0,
        visibility: Visibility::Hidden,
        discriminator: disc("test/HL"),
        posits,
        params: vec![],
        indices: vec![],
        sort: Level::one(),
        ctors: vec![Ct {
            // let z : Nat := o in Nat — the only reference to o, and unused.
            fields: vec![Fd::Ord("x", let_("z", b.nat(), item(o, vec![]), b.nat()))],
            indices: vec![],
        }],
    };
    // The reference is in the hidden part only (with the set written empty, the
    // public part does not mention o at all).
    let (public, hidden) = fam(vec![]).item().encode().unwrap();
    assert!(!public.windows(32).any(|w| w == o.0) && hidden.windows(32).any(|w| w == o.0));
    refuse(&mut env, &fam(vec![]).item(), Reason::PositSet);
    let h = accept(&mut env, &fam(vec![o]).item());
    assert_eq!(env.posit_set(&h).unwrap(), &[o]);
}

// ---------------------------------------------------------------- what cannot be written

#[test]
fn a_recursive_field_has_no_place_for_other_parameters() {
    // A family P (A : Sort 1) with a recursive field. Its bytes for the field
    // are: tag 0x01, k, the k binder slots, the m index slots: nothing else. The
    // checker fills in the family, its levels and its own parameters.
    let mut env = Environment::new();
    let b = base(&mut env);
    let fam = Fam {
        universes: 0,
        visibility: Visibility::Shown,
        discriminator: disc("test/P"),
        posits: vec![],
        params: vec![("A", ty1())],
        indices: vec![],
        sort: Level::one(),
        ctors: vec![Ct { fields: vec![Fd::Rec("r", vec![], vec![])], indices: vec![] }],
    };
    let item = fam.item();
    let (public, hidden) = item.encode().unwrap();
    let pf = accept(&mut env, &item);
    // The derived field type is P A, with the constructor's own parameter.
    let d = env.derived(&pf).unwrap();
    let want = pi("A", ty1(), pi("r", app(item_ref(pf), vec![v("A")]), app(item_ref(pf), vec![v("A")])));
    let (t, id) = closed(&want);
    assert!(daoli_wen_kernel::same_term(&d.terms, d.ctor_types[0], &t, id));
    // The description ends with the field (01, k = 0, no index slots) and the
    // constructor's zero result indices: the last bytes of the public part.
    assert!(public.ends_with(&[1, 0, 0, 0, 1, 0, 0, 0, 0x01, 0, 0, 0, 0]), "{public:02x?}");
    // Writing a parameter argument after the field (one more slot naming node
    // 0, the parameter's type) is not an encoding: the part has ended.
    let mut longer = public.clone();
    longer.extend_from_slice(&[0, 0, 0, 0]);
    assert_eq!(decode(&longer, &hidden, &Limits::DEFAULT), Err(Reason::Trailing));
    // Nor before the field's tag: the slot's first byte is read as the tag of
    // an ordinary field (0x00), whose slot then takes the next four bytes
    // (00 00 00 01, i.e. node 2²⁴), beyond the node table.
    let mut before = public.clone();
    let at = before.len() - 5;
    assert_eq!(before[at], 0x01, "the field's tag");
    before.splice(at..at, [0, 0, 0, 0]);
    assert_eq!(decode(&before, &hidden, &Limits::DEFAULT), Err(Reason::Noncanonical));
    // `nest : (A : Type) → P Nat → P A` written with an ordinary field: the
    // family is not in scope, so it must be named by a face, and a face that is
    // not yet admitted does not resolve.
    let ghost = law::face(&LAW.id(), b"not this family");
    let nest = Fam {
        ctors: vec![Ct { fields: vec![Fd::Ord("x", app(item_ref(ghost), vec![b.nat()]))], indices: vec![] }],
        discriminator: disc("test/P2"),
        ..fam
    };
    refuse(&mut env, &nest.item(), Reason::Unresolved);
}

fn item_ref(f: law::Digest) -> Ex {
    item(f, vec![])
}

#[test]
fn the_retired_tags_are_malformed() {
    // A definition `Sort 0 : Sort 1`; its public part, then each retired node
    // tag (0x08 family node, 0x09 self leaf, 0x0E Fix) put in place of the
    // first node's tag.
    let item = shown(0, ty1(), prop());
    let (public, hidden) = item.encode().unwrap();
    // kind, universes, visibility, disc flag, posit count, P: the first node
    // starts at byte 1 + 4 + 1 + 1 + 4 + 4 = 15.
    assert_eq!(public[15], 0x00);
    for tag in [0x07u8, 0x08, 0x09, 0x0E] {
        let mut b = public.clone();
        b[15] = tag;
        assert_eq!(decode(&b, &hidden, &Limits::DEFAULT), Err(Reason::Tag), "node tag {tag:#04x}");
        let mut env = Environment::new();
        let v = admit_bytes(&mut env, &b, &hidden, &mut fuel());
        assert_eq!((v.outcome(), v.result), ("malformed", Err(Reason::Tag)));
    }
    // The retired labels 运 (0x08) and 归 (0x10) as a posit's label byte.
    let o = posit(0, Label::Yan, "test/o", vec![], prop());
    let (public, hidden) = o.encode().unwrap();
    assert_eq!(public[5], 0x01);
    for label in [0x00u8, 0x04, 0x08, 0x10] {
        let mut b = public.clone();
        b[5] = label;
        assert_eq!(decode(&b, &hidden, &Limits::DEFAULT), Err(Reason::Tag), "label {label:#04x}");
    }
}

// ---------------------------------------------------------------- outcomes and atomicity

#[test]
fn outcomes_are_kept_apart_and_failures_change_nothing() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let snapshot = env.clone();
    // Malformed: trailing byte.
    let (mut public, hidden) = shown(0, ty1(), prop()).encode().unwrap();
    public.push(0);
    let v = admit_bytes(&mut env, &public, &hidden, &mut fuel());
    assert_eq!((v.outcome(), v.result), ("malformed", Err(Reason::Trailing)));
    // Unsupported: over the length limit, not decoded. The limits at the
    // law's lower bound (rule 8.20 item 5), the part one byte over it.
    let min = daoli_wen_kernel::law::MIN_PART_LIMIT;
    let mut small = Environment::with_limits(Limits { max_public: min, max_hidden: min });
    let mut long = public.clone();
    long.resize(min + 1, 0);
    let v = admit_bytes(&mut small, &long, &hidden, &mut fuel());
    assert_eq!((v.outcome(), v.result), ("unsupported", Err(Reason::Size)));
    // Refused: unresolved reference.
    let ghost = law::face(&LAW.id(), b"ghost");
    let v = admit(&mut env, &shown(0, ty1(), item(ghost, vec![])));
    assert_eq!((v.outcome(), v.result), ("rejected", Err(Reason::Unresolved)));
    // Exhausted.
    let big = shown(0, b.nat(), b.succ(b.succ(b.succ(b.zero()))));
    let (p, h) = big.encode().unwrap();
    let v = admit_bytes(&mut env, &p, &h, &mut daoli_wen_kernel::Fuel::new(1));
    assert_eq!((v.outcome(), v.result), ("exhausted", Err(Reason::Fuel)));
    assert!(env == snapshot);
    // A batch with a refused item commits nothing, even its good items.
    let good = shown(0, b.nat(), b.zero());
    let bad = shown(0, prop(), b.zero());
    let batch = [good.encode().unwrap(), bad.encode().unwrap()];
    let out = env.admit_all(&batch, &mut fuel());
    assert_eq!(out.len(), 2);
    assert_eq!((out[0].result, out[1].result), (Ok(()), Err(Reason::Type)));
    assert!(env == snapshot);
    // Re-admitting the same bytes is idempotent.
    let again = admit(&mut env, &nat_family());
    assert_eq!(again.result, Ok(()));
    assert!(env == snapshot);
}

#[test]
fn a_deep_term_meets_the_nesting_limit_not_the_stack() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let numeral = |k: usize| (0..k).fold(b.zero(), |acc, _| b.succ(acc));
    accept(&mut env, &shown(0, b.nat(), numeral(20)));
    // succ^k zero, built node by node (the named-term kit recurses).
    let numeral_item = |k: usize| {
        let mut t = daoli_wen_kernel::Terms::new();
        let nat = t.reference(b.nat, daoli_wen_kernel::Selector::Item, vec![]);
        let succ = t.reference(b.nat, daoli_wen_kernel::Selector::Ctor(1), vec![]);
        let mut n = t.reference(b.nat, daoli_wen_kernel::Selector::Ctor(0), vec![]);
        for _ in 0..k {
            n = t.app(succ, n);
        }
        daoli_wen_kernel::Item {
            universes: 0,
            posits: vec![],
            terms: t,
            kind: daoli_wen_kernel::ItemKind::Definition {
                visibility: Visibility::Shown,
                discriminator: None,
                signature: nat,
                body: n,
            },
        }
    };
    let v = admit(&mut env, &numeral_item(5000));
    assert_eq!((v.outcome(), v.result), ("unsupported", Err(Reason::Limit)));
    let deepest = (1..200).take_while(|&k| admit(&mut env, &numeral_item(k)).result.is_ok()).last();
    println!("deepest numeral accepted under the nesting limit: {deepest:?}");
}

#[test]
fn a_new_root_that_cites_its_own_face_is_a_cycle() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let one = Level::one();
    let stmt = || b.eq(one.clone(), b.nat(), b.zero(), b.zero());
    let f = accept(&mut env, &law_item(0, vec![], stmt(), b.refl(one.clone(), b.nat(), b.zero())));
    // Another root of the same face whose hidden body is Ref(f) itself.
    let selfish = law_item(0, vec![], stmt(), item(f, vec![]));
    let verdict = admit(&mut env, &selfish);
    assert_eq!(verdict.face, f);
    assert_eq!(verdict.result, Err(Reason::Cycle));
    // A second, different proof is another root of the same face.
    let other = law_item(
        0,
        vec![],
        stmt(),
        let_("t", b.nat(), b.zero(), b.refl(one.clone(), b.nat(), v("t"))),
    );
    let verdict = admit(&mut env, &other);
    assert_eq!((verdict.face, verdict.result), (f, Ok(())));
    assert_eq!(env.roots(&f).unwrap().len(), 2);
}

// ---------------------------------------------------------------- bounded work (review of 79293ab9c9)

type Codomain = fn(&mut Terms, u32) -> TermId;

/// `Π (x₁ : Sort u) (x₂ : Sort v) (x₃ : Sort u) … (xₙ : …), C`, built node by
/// node: the domains alternate, so `imax (succ u) (imax (succ v) (imax (succ u)
/// …)))` does not simplify locally and grows with the telescope.
fn alternating_telescope(n: u32, codomain: Codomain) -> (Terms, TermId) {
    let mut t = Terms::new();
    let su = t.sort(p(0));
    let sv = t.sort(p(1));
    let mut body = codomain(&mut t, n);
    for i in (0..n).rev() {
        body = t.pi(if i % 2 == 0 { su } else { sv }, body);
    }
    (t, body)
}

#[test]
fn a_long_pi_telescope_whose_sort_does_not_simplify() {
    let n = 100_000;
    let (su, sv) = (lsucc(p(0)), lsucc(p(1)));
    // Codomain `Sort u` (its sort `succ u` is never zero), and codomain `x₁`
    // (its sort `u` may be zero, so an `imax` stays).
    let cases: [(Codomain, Level); 2] = [
        (|t, _| t.sort(p(0)), Level::max(Level::max(su.clone(), sv.clone()), su.clone())),
        (|t, n| t.var(n - 1), Level::imax(Level::max(su.clone(), sv.clone()), p(0))),
    ];
    for (k, (cod, want)) in cases.into_iter().enumerate() {
        let (t, sig) = alternating_telescope(n, cod);
        let env = Environment::new();
        let (st, s) = env.type_of_closed(&t, sig, &mut fuel()).expect("typed");
        let Node::Sort(l) = st.get(s) else { panic!("case {k}: not a sort") };
        assert_eq!(level_eq(l, &want, &mut fuel()), Ok(true), "case {k}: sort {l:?}");
        // And as a posit's signature, through admission.
        let item = Item {
            universes: 2,
            posits: vec![],
            terms: t,
            kind: ItemKind::Posit {
                label: Label::Yuan,
                identifier: law::disc_from_text(&format!("test/long-telescope/{k}")),
                signature: sig,
            },
        };
        let mut env = Environment::new();
        accept(&mut env, &item);
    }
}

/// `L₀ = u`, `Lₖ₊₁ = max Lₖ Lₖ` with both children one shared node: `k + 1`
/// distinct nodes, `2ᵏ` paths.
fn shared_dag(k: usize) -> Level {
    let mut l = Rc::new(p(0));
    for _ in 0..k {
        l = Rc::new(Level::Max(l.clone(), l));
    }
    (*l).clone()
}

#[test]
fn shared_universe_substitutions_stay_linear() {
    // 1. The level procedures on a shared level do work by distinct nodes
    // (two separately built copies, so no pointer is shared between them).
    let (a, b) = (shared_dag(200), shared_dag(200));
    let f = || Fuel::new(1_000_000);
    assert_eq!(level_eq(&a, &b, &mut f()), Ok(true));
    assert_eq!(level_eq(&a, &p(0), &mut f()), Ok(true));
    assert_eq!(level_leq(&a, &lsucc(b.clone()), &mut f()), Ok(true));
    assert_eq!(level_leq(&lsucc(a.clone()), &b, &mut f()), Ok(false));
    assert_eq!(level_can_be_zero(&a, &mut f()), Ok(true));
    let inst = Level::max(p(0), p(0)).instantiate(&[a.clone()], &mut f()).expect("instantiated");
    assert_eq!(level_eq(&inst, &p(0), &mut f()), Ok(true));

    // 2. Through admission: Dₖ.{u} : Sort (succ u) := Dₖ₋₁.{max u u}, and
    // D₀.{u} := Sort u. Unfolding D₆₄.{0} composes 64 substitutions, each
    // using its argument twice: the level reached has 2⁶⁴ paths.
    let mut env = Environment::new();
    let b = base(&mut env);
    let sig = || sort(lsucc(p(0)));
    let mut d = accept(&mut env, &shown(1, sig(), sort(p(0))));
    for _ in 0..64 {
        d = accept(&mut env, &shown(1, sig(), item(d, vec![Level::max(p(0), p(0))])));
    }
    // D₆₄.{0} is Sort 0 (: Sort 1), so `Eq.{2} (Sort 1) D₆₄.{0} (Sort 0)` holds
    // by reflexivity, and checking it unfolds the whole chain.
    let two = lsucc(Level::one());
    let law = law_item(
        0,
        vec![],
        b.eq(two.clone(), ty1(), item(d, vec![Level::Zero]), prop()),
        b.refl(two.clone(), ty1(), prop()),
    );
    accept(&mut env, &law);
    // D₆₄.{0} is not Nat (both in Sort 1).
    let wrong = law_item(
        0,
        vec![],
        b.eq(two.clone(), ty1(), item(d, vec![Level::Zero]), b.nat()),
        b.refl(two.clone(), ty1(), b.nat()),
    );
    refuse(&mut env, &wrong, Reason::Type);
}

#[test]
fn questions_check_their_handles_and_charge_their_context() {
    let env = Environment::new();
    let (t, s) = closed(&prop());
    let bad = TermId(t.len() as u32 + 5);
    assert_eq!(env.iota_once(&t, bad, 0, &mut fuel()), Err(Reason::Scope));
    assert_eq!(env.convertible(&t, s, bad, 0, &mut fuel()), Err(Reason::Scope));
    assert_eq!(env.convertible(&t, bad, s, 0, &mut fuel()), Err(Reason::Scope));
    assert_eq!(env.type_of_closed(&t, bad, &mut fuel()).map(|_| ()), Err(Reason::Scope));
    // A free variable beyond the context given.
    let mut t2 = Terms::new();
    let x = t2.var(3);
    assert_eq!(env.convertible(&t2, x, x, 3, &mut fuel()), Err(Reason::Scope));
    assert_eq!(env.iota_once(&t2, x, 3, &mut fuel()), Err(Reason::Scope));
    assert_eq!(env.convertible(&t2, x, x, 4, &mut fuel()), Ok(true));
    assert_eq!(env.iota_once(&t2, x, 4, &mut fuel()), Ok(None));
    assert_eq!(env.type_of_closed(&t2, x, &mut fuel()).map(|_| ()), Err(Reason::Scope));
    // A context is charged before it is built: four billion variables do not
    // fit a budget of a thousand steps, and nothing is allocated for them.
    for which in 0..2 {
        let mut small = Fuel::new(1000);
        let r = if which == 0 {
            env.convertible(&t, s, s, u32::MAX, &mut small).map(|_| ())
        } else {
            env.iota_once(&t, s, u32::MAX, &mut small).map(|_| ())
        };
        assert_eq!(r, Err(Reason::Fuel));
        assert_eq!((small.used(), small.given(), small.left()), (1000, 1000, 0));
    }
}

#[test]
fn fuel_keeps_used_within_given() {
    let mut f = Fuel::new(10);
    assert_eq!(f.charge(4), Ok(()));
    assert_eq!((f.given(), f.used(), f.left()), (10, 4, 6));
    assert_eq!(f.charge(7), Err(Reason::Fuel));
    assert_eq!((f.given(), f.used(), f.left()), (10, 10, 0));
    assert_eq!(f.charge(0), Ok(()));
    assert_eq!(f.charge(1), Err(Reason::Fuel));
    assert_eq!(f.used(), 10);
}
