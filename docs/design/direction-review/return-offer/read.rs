// As in overlap_ask.rs, reject substitutions at the actual law. In
// addition, check every concrete verdict under two *different* laws.
use daoli_wen_li::{LiError, Rejection, WenLiLaw};
use daoli_wen_skin::{admit_source, Skin, SkinError, SkinSideTable};
use daoli_wen_ti::{CommitError, Fuel, Store};
use std::{env, fs, io};

const OFFER: &str = include_str!("offer.wenz");

fn check(bootstrap: &str, clause: &str) -> Result<(), SkinError> {
    let mut store = Store::new(WenLiLaw);
    let mut names = SkinSideTable::new();
    let mut fuel = Fuel::new(50_000_000);
    admit_source(&mut store, &mut names, bootstrap, Skin::Zh, &mut fuel).unwrap();
    admit_source(&mut store, &mut names, clause, Skin::Zh, &mut fuel)?;
    Ok(())
}

// Every case gets either an inhabitant of the proposed claim or a
// proof of its negation, using one failed premise. No search timeout.
fn add_case(source: &mut String, index: usize, data: [bool; 5], first: usize) -> bool {
    let card = data.map(|b| if b { "真然" } else { "假然" }).join(" ");
    let x = format!("(记单 {card})");
    let goal = format!("(合约可交 {x})");
    let missing = [first, 2, 3, 4].iter().position(|&i| !data[i]);
    let body = match missing {
        None => format!("{goal} := (四据方交 {x} 真立 真立 真立 真立)"),
        Some(i) => {
            let rule = ["必有回", "必能守", "必获准", "必自愿"][i];
            format!("(非 {goal}) := (函 ([z : {goal}]) ({rule} {x} z))")
        }
    };
    source.push_str(&format!("(出 律 藏 核例{index}|case{index} (理) () : {body})\n"));
    missing.is_none()
}

fn main() {
    let logic = fs::read_to_string(env::args().nth(1).unwrap()).unwrap();
    if let Some(path) = env::args().nth(2) {
        let c4 = fs::read_to_string(path).unwrap();
        let witness = fs::read_to_string(env::args().nth(3).unwrap()).unwrap();
        check_cycle(&logic, &c4, &witness);
        return;
    }
    let mut by_return = String::from(OFFER.trim_end().strip_suffix(')').unwrap());
    // Change the rule AND the proof together. Both versions should type-check.
    let mut by_presence = by_return.replace("(有回 x)", "(格有 x)");
    let mut count = [0, 0];
    let mut accepted = [0, 0];
    let mut different = [0, 0];
    for (line, row) in io::stdin().lines().enumerate() {
        let row = row.unwrap();
        let mut fields = row.split_whitespace();
        let date: usize = fields.next().unwrap().parse().unwrap();
        let bits: Vec<bool> = fields.map(|x| x.parse().unwrap()).collect();
        let [shift, change, held, back, fits] = <[bool; 5]>::try_from(bits).unwrap();
        assert_eq!(date, [7, 8, 9, 0, 7][line / 2]);
        assert_eq!((shift, change), (line >= 8, line % 2 == 1));
        let group = usize::from(shift);
        for grant in [false, true] {
            for choose in [false, true] {
                let index = count[0] + count[1];
                let data = [held, back, fits, grant, choose];
                let yes = add_case(&mut by_return, index, data, 1);
                let other = add_case(&mut by_presence, index, data, 0);
                assert_eq!(yes != other, shift && grant && choose);
                count[group] += 1;
                accepted[group] += usize::from(yes);
                different[group] += usize::from(yes != other);
            }
        }
    }
    for text in [by_return, by_presence] {
        check(&logic, &(text + ")")).unwrap();
    }
    assert_eq!((count, accepted, different), ([32, 8], [5, 0], [0, 2]));
    println!("Native Wen: cases {count:?}, admissible by return {accepted:?}, differences {different:?}.");

    // In contrast, substitute one premise while holding the claim fixed.
    for (needed, swap) in [
        ("[r : (有回 x)]", "[r : (格有 x)]"),
        ("[p : (已准 x)]", "[p : (交后能守 x)]"),
        ("[v : (现愿 x)]", "[v : (已准 x)]"),
    ] {
        assert_eq!(OFFER.matches(needed).count(), 1);
        match check(&logic, &OFFER.replace(needed, swap)) {
            Err(SkinError::Commit {
                decl,
                error: CommitError::Law(Rejection { error, .. }),
                ..
            }) => {
                assert_eq!(decl.as_deref(), Some("offer_with_evidence"));
                assert_eq!(error, LiError::TypeMismatch);
                println!("Rejected {swap} for {needed}.");
            }
            other => panic!("expected TypeMismatch, got {other:?}"),
        }
    }
}

// Isolate exactly the native cyclic_step declaration and its C0 dependencies.
// An unchanged law cannot use reflexivity to prove that one step is already fixed.
fn check_cycle(logic: &str, c4: &str, witness: &str) {
    let start = c4.find("(出 用 透 互饲步|cyclic_step ").unwrap();
    let end = start + c4[start..].find("\n\n").unwrap();
    let base = format!("{logic}\n(子 LINK|\"互饲步\"|\"Cyclic step\"\n{})", &c4[start..end]);
    check(&base, witness).unwrap();
    let wrong = witness.replacen("(互传 (互传 (两数 x y)))", "(互传 (两数 x y))", 1);
    match check(&base, &wrong) {
        Err(SkinError::Commit {
            decl,
            error: CommitError::Law(Rejection { error: LiError::TypeMismatch, .. }),
            ..
        }) if decl.as_deref() == Some("swap_twice") => {}
        other => panic!("expected rejection at swap_twice, got {other:?}"),
    }
    println!("Native cyclic_step: swap, two-step return, (0,1) not fixed. One-step substitution rejected.");
}
