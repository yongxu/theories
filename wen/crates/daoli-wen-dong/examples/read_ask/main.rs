//! `read_ask`: the first conversation with Wen, on the stack that exists today
//! (step 1.2 of `docs/design/wen-unification/KERNEL-0-PLAN.zh.md`).
//!
//! ```sh
//! cargo run --manifest-path wen/Cargo.toml -p daoli-wen-dong --example read_ask
//! cargo run --manifest-path wen/Cargo.toml -p daoli-wen-dong --example read_ask -- --proof b
//! ```
//!
//! About one law, 闭蕴破证, it prints: the sentence in the classical skin;
//! which premises each conjunct of the selected proof uses; a situation of
//! nine observations and the question about its certificate (未, and the
//! checked residual law: the system asking for hYes); the answer once hYes is
//! observed (定, the proof's root, the proof of the cited face it was read
//! through, exactly the ten posits it stands on, and evidence binding them);
//! the posits abstracted, in the law's own order, into a closed conditional
//! law re-checked with an empty wall and compared with the law at u := 零;
//! and the Lean statement of the bridge with its grade. `--proof b` reads
//! the second proof of the same face instead of the corpus's own.
//! The default transcript is pinned in `tests/data/read_ask.golden.txt`.

mod transcript;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let choice = match args.iter().position(|a| a == "--proof").and_then(|i| args.get(i + 1)).map(String::as_str) {
        None | Some("a") | Some("A") => transcript::Choice::A,
        Some("b") | Some("B") => transcript::Choice::B,
        Some(other) => {
            eprintln!("--proof takes a or b, not {other}");
            std::process::exit(2);
        }
    };
    match transcript::render(choice) {
        Ok(t) => print!("{t}"),
        Err(e) => {
            eprintln!("read_ask: {e}");
            std::process::exit(1);
        }
    }
}
