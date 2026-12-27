//! Pure AST inspection, diagnostic phrasing, and `Term` renaming helpers.

use super::*;

pub(super) fn has(t: &GenTerm, one: impl Fn(&GenTerm) -> bool) -> bool {
    let mut found = false;
    each_part(t, &mut |p| found |= one(p));
    found
}

/// Does `t` search the variables in sight by their type, itself or through a 推 rule?
pub(super) fn looks_around(t: &GenTerm, rules: &BTreeMap<String, DerivedRule>, seen: &mut Names) -> bool {
    let mut called = Vec::new();
    let mut found = false;
    each_part(t, &mut |p| match p {
        GenTerm::InferCtx(_) => found = true,
        GenTerm::RuleCall { rule, .. } => called.push(rule.clone()),
        _ => {}
    });
    found
        || called.into_iter().any(|rule| {
            let body = rules.get(&rule).and_then(|r| r.body.as_ref());
            seen.insert(rule) && body.is_some_and(|b| looks_around(b, rules, seen))
        })
}

/// `t`, whatever marks are around it.
pub(super) fn said_in(mut t: &GenTerm) -> &GenTerm {
    while let GenTerm::Blank { said, .. } | GenTerm::InBlank { said, .. } | GenTerm::Bracketed(said) = t {
        t = said;
    }
    t
}

/// What was said in a blank, with the brackets that it had there.
pub(super) fn in_blank(mut t: &GenTerm) -> &GenTerm {
    while let GenTerm::Blank { said, .. } | GenTerm::InBlank { said, .. } = t {
        t = said;
    }
    t
}

/// What to call the sentence `t` by.
pub(super) fn words_of(t: &GenTerm) -> String {
    let (mut word, mut given) = (said_in(t), Vec::new());
    while let GenTerm::App { head, args } = word {
        given.splice(..0, args.iter().map(said_in));
        word = said_in(head);
    }
    let name = |t: &GenTerm| match t {
        GenTerm::Ident(n) | GenTerm::Word(n) => Some(n.clone()),
        _ => None,
    };
    let all: Option<Vec<String>> = [word].into_iter().chain(given).map(name).collect();
    all.map_or_else(|| name(word).unwrap_or_default(), |all| all.join(" "))
}

pub(super) fn without_questions(mut t: &GenTerm) -> &GenTerm {
    while let GenTerm::Let { name, body, .. } = t {
        if !name.starts_with(ASK) {
            break;
        }
        t = body;
    }
    t
}

/// Take the questions off that stand before `t` (see [`Writer::no_nearer`]).
pub(super) fn unasked(mut t: GenTerm) -> (GenTerm, Vec<GenTerm>) {
    let mut asked = Vec::new();
    loop {
        match t {
            GenTerm::Let { name, ty, val, body, origin } if name.starts_with(ASK) => {
                asked.push(GenTerm::Let { name, ty, val, body: Box::new(GenTerm::Omitted), origin });
                t = *body;
            }
            t => return (t, asked),
        }
    }
}

pub(super) fn asking(asked: Vec<GenTerm>, t: GenTerm) -> GenTerm {
    asked.into_iter().rev().fold(t, |t, q| match q {
        GenTerm::Let { name, ty, val, origin, .. } => GenTerm::Let { name, ty, val, body: Box::new(t), origin },
        _ => t,
    })
}

/// `stay` is how to say that nothing else than what `stated` is here was meant.
pub(super) fn nearer(word: &str, stated: &str, variable: &Local, turned: bool, stay: &str) -> String {
    let said = &variable.said;
    let what = if turned { "这一段所改成的" } else { "所设的" };
    if variable.of_phrase {
        return format!(
            "「{word}」说的是{what}「{stated}」，这里用的一个句式却自带一个更近的同类变量「{said}」，读者会以为说的是它。\
             若不是「{said}」，{stay}；若说的是「{said}」，请在那个句式的正文里写「改 {stated} 为 {said}; …」"
        );
    }
    format!(
        "「{word}」说的是{what}「{stated}」，外面却有一个更近的同类变量「{said}」，读者会以为说的是它。\
         若说的是「{said}」，请写「改 {stated} 为 {said}; …」；若不是，{stay}"
    )
}

pub(super) fn nearer_start(name: &str, from: &str, variable: &Local, stay: &str) -> String {
    let said = &variable.said;
    format!(
        "这个句式从所设的「{from}」算起，去改「{name}」，外面却有一个更近的同类变量「{said}」，读者会以为是从它算起。\
         若从「{said}」算起，请先写「改 {from} 为 {said}; …」，在里面用这个句式；若不是，{stay}，在里面用这个句式"
    )
}

pub(super) fn counted_from(word: &str, name: &str) -> String {
    format!(
        "「{word}」是「{name}」的另一个叫法，或是从它算起的，又写在已把「{name}」改指别处的一段里：\
         是指原来的，还是指改过的？{}", old_or_new(name)
    )
}

pub(super) fn bystander(what: &str, turned: &str) -> String {
    format!(
        "{what}没有说到「{turned}」，把「{turned}」改指别处，它并不随着改，读者却会以为它也改了。\
         请把它写到这一段的前面，或用括号把这一段括起来，写在括号外；\
         若它本该随「{turned}」而变，请把它设成随「{turned}」而变的（如「〈{turned} 的型〉 → 理境」）"
    )
}

pub(super) fn part_of(word: &str, what: &str, turned: &str) -> String {
    format!(
        "「{word}」里的「{what}」没有说到「{turned}」，把「{turned}」改指别处，它并不随着改，读者却会以为它也改了。\
         请在这一段里不用「{word}」，拆开来写：把「{what}」写在这一段之外，其余的写在里面；\
         若它本该随「{turned}」而变，请把它设成随「{turned}」而变的（如「〈{turned} 的型〉 → 理境」）"
    )
}

pub(super) fn old_or_new(name: &str) -> String {
    format!(
        "若指原来的，请在外面写「置 旧 : 〈{name} 的型〉 为 {name}; …」，里面从「旧」写出它的值；\
         若指改过的，请把含「{name}」的那句立成一个定义，在这里用那个词"
    )
}

pub(super) fn behind(name: &str, turned: &str) -> String {
    format!(
        "「{name}」在把「{turned}」改指别处之前就已定下，不随着改，读者却会以为它也改了。\
         若指原来的，请把它写到这一段之外；若要它随着改，请把它立成「定义」"
    )
}

/// The type of a variable, if its author wrote one.
pub(super) fn written_type(ty: &GenTerm) -> Option<String> {
    (!ty.is_omitted()).then(|| fmt_gen_term(ty))
}

/// Is it a kind of things, or something that is said (`鱼 : Type 0`, `在 : 数 → 鱼 → 理境`)?
pub(super) fn is_saying(ty: &Term) -> bool {
    match ty {
        Term::Prop | Term::Type(_) | Term::Sort(_) => true,
        Term::Arrow { cod: rest, .. } | Term::Forall { body: rest, .. } => is_saying(rest),
        _ => false,
    }
}

/// Is there plainly something of this type?
pub(super) fn plainly_there(ty: &Term) -> bool {
    match ty {
        Term::Ident(name) => name == "数" || name == "Nat",
        Term::Arrow { cod: rest, .. } | Term::Forall { body: rest, .. } => plainly_there(rest),
        _ => is_saying(ty),
    }
}

/// What an author wrote, next to the term that came of it.
#[derive(Clone, Copy)]
pub(super) enum By<'t> {
    Term(&'t GenTerm),
    /// What is left of a `∀` or `λ`, or of the left side of an arrow.
    Binders(&'t [GenBinder], &'t GenTerm),
    Doms(&'t [GenTerm], &'t GenTerm),
    Nothing,
}

impl<'t> By<'t> {
    /// Under the next variable: its name, its type, and the rest.
    pub(super) fn under(self) -> (&'t str, By<'t>, By<'t>) {
        match self {
            By::Term(GenTerm::InBlank { said, .. }) => By::Term(said).under(),
            By::Term(GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body }) => {
                By::Binders(binders, body).under()
            }
            By::Term(GenTerm::Arrow { doms, cod }) => By::Doms(doms, cod).under(),
            By::Binders([b, rest @ ..], body) => (&b.name, By::Term(&b.ty), By::Binders(rest, body)),
            By::Binders([], body) | By::Doms([], body) => By::Term(body).under(),
            By::Doms([d, rest @ ..], body) => ("", By::Term(d), By::Doms(rest, body)),
            _ => ("", By::Nothing, By::Nothing),
        }
    }

    pub(super) fn term(self) -> Option<&'t GenTerm> {
        match self {
            By::Term(GenTerm::InBlank { said, .. }) => By::Term(said).term(),
            By::Binders([], said) | By::Doms([], said) => By::Term(said).term(),
            By::Term(t) => Some(t),
            _ => None,
        }
    }
}

/// Where types were left out the variables come back without their names. Give them those
/// that `by` has, as far as the two go side by side. This is only for reading.
pub(super) fn name_as_written(t: &mut Term, by: By) {
    match t {
        Term::Prop | Term::Type(_) | Term::Sort(_) | Term::Ident(_) | Term::Inst { .. } => {}
        Term::Arrow { doms, cod } => {
            let mut by = by;
            for d in doms {
                let (_, ty, rest) = by.under();
                name_as_written(d, ty);
                by = rest;
            }
            name_as_written(cod, by);
        }
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            let mut by = by;
            for i in 0..binders.len() {
                let (name, ty, rest) = by.under();
                name_as_written(&mut binders[i].ty, ty);
                by = rest;
                if binders[i].name.starts_with('@') && !name.is_empty() && name != "_" {
                    let nameless = binders[i].name.clone();
                    let now = format!("{name}{nameless}");
                    binders[i + 1..].iter_mut().for_each(|b| call(&mut b.ty, &nameless, &now));
                    call(body, &nameless, &now);
                    binders[i].name = now;
                }
            }
            name_as_written(body, by);
        }
        Term::App { head, args } => {
            let Some(GenTerm::App { head: by_head, args: by_args }) = by.term() else { return };
            // What was put in between is not in the text; the last ones stand side by side.
            for (a, by) in args.iter_mut().rev().zip(by_args.iter().rev()) {
                name_as_written(a, By::Term(by));
            }
            if args.len() == by_args.len() {
                name_as_written(head, By::Term(by_head));
            }
        }
        Term::Let { name, ty, val, body } => {
            let Some(GenTerm::Let { name: by_name, ty: by_ty, val: by_val, body: by_body, .. }) = by.term() else { return };
            name_as_written(ty, By::Term(by_ty));
            name_as_written(val, By::Term(by_val));
            if name.starts_with('@') && by_name != "_" {
                let now = format!("{by_name}{name}");
                call(body, name, &now);
                *name = now;
            }
            name_as_written(body, By::Term(by_body));
        }
        Term::Fix { .. } | Term::Match { .. } => {}
    }
}

/// Call the variable `was` by the name `now`, which nothing else in `t` has.
pub(super) fn call(t: &mut Term, was: &str, now: &str) {
    match t {
        Term::Ident(name) => {
            if name == was {
                *name = String::from(now);
            }
        }
        Term::Prop | Term::Type(_) | Term::Sort(_) | Term::Inst { .. } => {}
        Term::Arrow { doms, cod } => {
            doms.iter_mut().for_each(|d| call(d, was, now));
            call(cod, was, now);
        }
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            binders.iter_mut().for_each(|b| call(&mut b.ty, was, now));
            call(body, was, now);
        }
        Term::App { head, args } => {
            call(head, was, now);
            args.iter_mut().for_each(|a| call(a, was, now));
        }
        Term::Let { ty, val, body, .. } => [ty, val, body].into_iter().for_each(|t| call(t, was, now)),
        Term::Fix { ty, body, .. } => [ty, body].into_iter().for_each(|t| call(t, was, now)),
        Term::Match { scrutinee, motive, arms } => {
            call(scrutinee, was, now);
            call(motive, was, now);
            arms.iter_mut().for_each(|a| call(&mut a.body, was, now));
        }
    }
}
