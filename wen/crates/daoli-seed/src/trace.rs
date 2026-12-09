//! Per-Character / Per-Token Fiber Microscope (`op = 8`: `step_trace`).
//! Emits exact `Δ缕` and `ΔI` (`▼`, `≡`, `▲`, `⚡`, `◇`) per token plus `first_unreasonable_idx`.

use alloc::string::{String, ToString};
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::canon::lookup_canon;
use crate::lex::{tokenize, PunctKind, TokenKind};
use crate::parser::parse_classical_wen;
use crate::solver::solve_ir;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TokenTrace {
    pub idx: usize,
    pub glyph: String,
    pub role: &'static str,
    pub delta_yun: &'static str,
    pub delta_i: &'static str,
    pub verdict_so_far: &'static str,
    pub cursor_focus: String,
    pub cursor_depth: usize,
    pub retired: Vec<String>,
}

impl TokenTrace {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("idx", V::number(self.idx)),
            ("glyph", V::String(self.glyph.clone())),
            ("role", V::from(self.role)),
            ("delta_yun", V::from(self.delta_yun)),
            ("delta_i", V::from(self.delta_i)),
            ("verdict_so_far", V::from(self.verdict_so_far)),
            ("cursor_focus", V::String(self.cursor_focus.clone())),
            ("cursor_depth", V::number(self.cursor_depth)),
            (
                "retired",
                V::Array(self.retired.iter().map(|s| V::String(s.clone())).collect()),
            ),
        ])
    }
}

fn atom_delta(glyph: &str) -> (&'static str, &'static str) {
    match glyph {
        "群" => ("建载体与轨道划分", "≡"),
        "化" => ("前推态射/并纤", "▼"),
        "境" => ("切活性观察窗", "▲"),
        "合" => ("切细纤维/积合取", "▲"),
        "同" => ("切出等价纤维", "≡"),
        "非" => ("极性对合零擦除", "≡"),
        "凡" | "有" => ("伴随夹逼压束", "▼"),
        "动" => ("推步演化", "▼"),
        "施" => ("断入边外科覆写", "▲"),
        "迭" => ("压缩轨谱至不动核", "▼"),
        "量" => ("映入有序标尺", "▼"),
        "称" => ("分层引用升格", "≡"),
        "愿" => ("正交规范轴立向", "▲"),
        "者" => ("CwF槽抽象施用", "≡"),
        "谓" | "谓之" => ("写入def_env", "≡"),
        "退" => ("卸除失效前证", "▼"),
        "如" => ("规则2未映洞位", "◇"),
        _ => {
            if let Some(c) = lookup_canon(glyph) {
                match c.stratum {
                    crate::canon::StratumTag::S2 => ("S2经验守卫", "▲"),
                    crate::canon::StratumTag::S3 => ("S3规范立向", "▲"),
                    _ => ("自举算子展开", "≡"),
                }
            } else {
                ("词流推进", "≡")
            }
        }
    }
}

pub fn run_step_trace(text: &str, simulate_shift: bool) -> V {
    let tokens = tokenize(text);
    let full_ir = parse_classical_wen(text, &[]);
    let final_out = solve_ir(&full_ir, simulate_shift);

    let mut traces = Vec::with_capacity(tokens.len());
    let mut first_unreasonable_idx: isize = -1;
    let mut depth = 0usize;
    let mut focus = String::from("root");
    let mut retired_acc: Vec<String> = Vec::new();

    for tok in &tokens {
        let (dy, mut di) = atom_delta(&tok.glyph);
        match &tok.kind {
            TokenKind::Punct(PunctKind::Comma | PunctKind::Semi) => {}
            TokenKind::Punct(PunctKind::Period | PunctKind::Question) => {
                depth = 0;
            }
            TokenKind::S0("境") | TokenKind::Combinator("于") | TokenKind::Combinator("移境") => {
                depth = depth.saturating_add(1);
                focus = tok.glyph.clone();
            }
            TokenKind::OpenSym(s) | TokenKind::CanonOp(s) => {
                focus = s.clone();
            }
            TokenKind::Stem(s) => {
                focus = (*s).to_string();
            }
            _ => {}
        }

        if tok.glyph == "退" || tok.glyph == "失" {
            retired_acc.push(tok.glyph.clone());
        }

        // Incremental prefix check on clause boundaries or conflict keywords
        let mut verdict_so_far = "定";
        if tok.kind == TokenKind::UnmappedYet || matches!(tok.kind, TokenKind::BracketForbidden(_)) {
            di = "◇";
            verdict_so_far = "缺";
            if first_unreasonable_idx < 0 {
                first_unreasonable_idx = tok.idx as isize;
            }
        } else if final_out.verdict == "⊥"
            && (tok.idx + 1 == tokens.len()
                || matches!(
                    tok.glyph.as_str(),
                    "断" | "径断" | "仍断" | "移" | "异" | "应当" | "去"
                ))
        {
            di = "⚡";
            verdict_so_far = "⊥";
            if first_unreasonable_idx < 0 {
                first_unreasonable_idx = tok.idx as isize;
            }
        } else if final_out.verdict == "缺"
            && (tok.idx + 1 == tokens.len()
                || matches!(tok.glyph.as_str(), "移境" | "其" | "未言" | "如"))
        {
            di = "◇";
            verdict_so_far = "缺";
            if first_unreasonable_idx < 0 {
                first_unreasonable_idx = tok.idx as isize;
            }
        } else if final_out.verdict == "退" && tok.glyph == "退" {
            verdict_so_far = "退";
        } else if final_out.verdict == "略" && tok.glyph == "盖然" {
            di = "◇";
            verdict_so_far = "略";
        }

        traces.push(TokenTrace {
            idx: tok.idx,
            glyph: tok.glyph.clone(),
            role: tok.kind.role_label(),
            delta_yun: dy,
            delta_i: di,
            verdict_so_far,
            cursor_focus: focus.clone(),
            cursor_depth: depth,
            retired: retired_acc.clone(),
        });
    }

    if first_unreasonable_idx < 0 && (final_out.verdict == "⊥" || final_out.verdict == "缺") {
        if let Some(last) = traces.last_mut() {
            last.delta_i = if final_out.verdict == "⊥" { "⚡" } else { "◇" };
            last.verdict_so_far = final_out.verdict;
            first_unreasonable_idx = last.idx as isize;
        }
    }

    let first_idx_json = if first_unreasonable_idx < 0 {
        V::Number(String::from("-1"))
    } else {
        V::number(first_unreasonable_idx as usize)
    };

    V::object(&[
        ("ok", V::Bool(true)),
        ("verdict", V::from(final_out.verdict)),
        ("first_unreasonable_idx", first_idx_json),
        (
            "tokens",
            V::Array(traces.iter().map(TokenTrace::to_json).collect()),
        ),
        ("final_state", final_out.to_json()),
    ])
}
