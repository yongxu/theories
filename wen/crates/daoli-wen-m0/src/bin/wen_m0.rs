#![forbid(unsafe_code)]

use std::env;
use std::process::ExitCode;

#[path = "wen_m0/cli_parse.rs"]
mod cli_parse;
#[path = "wen_m0/cmd_cache.rs"]
mod cmd_cache;
#[path = "wen_m0/cmd_core.rs"]
mod cmd_core;
#[path = "wen_m0/cmd_dong.rs"]
mod cmd_dong;
#[path = "wen_m0/cmd_m3.rs"]
mod cmd_m3;
#[path = "wen_m0/cmd_workspace.rs"]
mod cmd_workspace;
#[path = "wen_m0/explain.rs"]
mod explain;
#[path = "wen_m0/fixtures.rs"]
mod fixtures;
#[path = "wen_m0/read_bools.rs"]
mod read_bools;

fn print_usage() {
    eprintln!(
        "usage: wen_m0 <subcommand> [args]\n\
         subcommands:\n  \
           check-receipt <path.json|->\n  \
           check-gwen <file.gwen> [--cache-dir <dir>] [--no-cache] [--json]\n  \
           ingest-draft <path.json|->\n  \
           live-evolve <receipt.json>\n  \
           cut-gate --prior-match <true|false> --dims <n> --vocab <n> --turns <n> --sb <none|bijective>\n  \
           read-bools --wenz <file|-> ... --item <name> ...\n  \
           ask [--wenz <file> ...] [--gwen <file> ...] [--workspace <ws.json>] [--skin zh|en] [--no-bootstrap] --law <name> --split <n> [--posit <name> ...] [--receipt <item>=<path.json> ...] [--domain <bundle.json>] [--json]\n  \
           explain [--wenz <file> ...] [--gwen <file> ...] [--workspace <ws.json>] [--skin zh|en] [--no-bootstrap] --item <name> [--split <n>] [--render zh|en|both] [--json]\n  \
           evolve [--wenz <file> ...] [--gwen <file> ...] [--workspace <ws.json>] [--skin zh|en] [--no-bootstrap] --law <name> --split <n> [--posit <name> ...] [--receipt <item>=<path.json> ...] [--domain <bundle.json>] --proposal <proposal.json> [--json]\n  \
           workspace init <ws.json> [--no-bootstrap]\n  \
           workspace add-wenz <ws.json> <file.wenz> [--skin zh|en]\n  \
           workspace add-gwen <ws.json> <file.gwen>\n  \
           workspace attach-receipt <ws.json> <item_name> <receipt.json>\n  \
           workspace status <ws.json> [--json]\n  \
           workspace gov-status <ws.json> [--json]\n  \
           workspace gov-step <ws.json> --action-json <path.json|-> [--json]\n  \
             (valid_until is never renewed, and workspace init sets no practical limit;\n  \
             votes, signatures and consent are taken on the caller's word;\n  \
             no action discharges an obligation; contestations are outside the proof;\n  \
             an amendment overwrites)\n  \
           cover-check <spec.json|-> [--json]\n  \
           genesis-probe <env.json|-> [--json]\n  \
           dong-audit <spec.json|-> [--json]"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((sub, rest)) = args.split_first() else {
        print_usage();
        return ExitCode::from(2);
    };

    let code = match sub.as_str() {
        "check-receipt" => cmd_core::cmd_check_receipt(rest),
        "check-gwen" => cmd_cache::cmd_check_gwen(rest),
        "ingest-draft" => cmd_core::cmd_ingest_draft(rest),
        "live-evolve" => cmd_core::cmd_live_evolve(rest),
        "cut-gate" => cmd_core::cmd_cut_gate(rest),
        "read-bools" => read_bools::cmd_read_bools(rest),
        "ask" => cmd_core::cmd_ask(rest),
        "explain" => cmd_core::cmd_explain(rest),
        "evolve" => cmd_core::cmd_evolve(rest),
        "workspace" => cmd_workspace::cmd_workspace(rest),
        "cover-check" => cmd_m3::cmd_cover_check(rest),
        "genesis-probe" => cmd_m3::cmd_genesis_probe(rest),
        "dong-audit" => cmd_dong::cmd_dong_audit(rest),
        "--help" | "-h" | "help" => {
            print_usage();
            0
        }
        other => {
            eprintln!("error: unknown subcommand `{other}`");
            print_usage();
            2
        }
    };
    ExitCode::from(code as u8)
}
