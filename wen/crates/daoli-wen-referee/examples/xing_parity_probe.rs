//! Deterministic JSON parity probe running the shared `xing_differential` suite.
//!
//! Run with:
//! `cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-referee --example xing_parity_probe`

#[allow(dead_code)]
#[path = "../tests/xing_differential.rs"]
mod xing_differential;

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn main() {
    let report = xing_differential::run_all();
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"total\": {},\n", report.total));
    out.push_str(&format!(
        "  \"pure_li_referee_agreed\": {},\n",
        report.pure_li_referee_agreed
    ));
    out.push_str(&format!("  \"wall_gated_checked\": {},\n", report.wall_gated_checked));
    out.push_str(&format!(
        "  \"negative_rejected_as_expected\": {},\n",
        report.negative_rejected_as_expected
    ));
    out.push_str(&format!("  \"mismatches\": {},\n", report.mismatches));
    out.push_str("  \"cases\": [\n");
    for (i, c) in report.cases.iter().enumerate() {
        let comma = if i + 1 < report.cases.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"id\": \"{}\", \"category\": \"{}\", \"agreed\": {}, \"detail\": \"{}\"}}{comma}\n",
            json_escape(c.id),
            c.category.as_str(),
            c.agreed,
            json_escape(&c.detail)
        ));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");
    print!("{out}");
    if report.mismatches != 0 {
        std::process::exit(1);
    }
}
