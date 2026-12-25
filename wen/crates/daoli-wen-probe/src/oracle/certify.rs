//! Non-vacuous pure-`理` `.gwen` witness emitters, independent candidate
//! validator, and tiny kernel certifier.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use daoli_wen_skin::classical::general::GeneralSession;

use crate::counterexample::{
    emit_gwen, CounterexampleFamily, PrefixSplitMonitorFailureWitness, WitnessPayload,
};
use crate::grammar_runtime::{emit_drift_witness_gwen, DriftFinding, ExactRat, GradableVerdict};

use super::query::{
    be_digits_to_le_gwen_expr, digits_to_gwen_expr, scale_margin_witness, BigRat, CertifiedVerdict,
    CounterexampleOracle, OracleCandidate, OracleOutcome, OracleQuery,
};

// ============================================================================
// 3. Non-vacuous pure-`理` `.gwen` witness emitters
// ============================================================================

/// Shared `DwOrd` / `DwVerdict` / `DwDigits` header matching `grammar_runtime`.
const DW_HEADER: &str = "\
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
记法 中缀 〔P〕 ∨ 〔Q〕 := 分命 〔P〕 〔Q〕。
定读 = 先于 ∧。
定读 ∧ 先于 ∨。
定读 ∧ 右结合。
定读 ∨ 右结合。
定读 = 不结合。

立型 序判|DwOrd 归 序判归|DwOrd.rec : Type 0
  | 构 序小|DwOrd.lt : 序判
  | 构 序等|DwOrd.eq : 序判
  | 构 序大|DwOrd.gt : 序判。

立型 度判|DwVerdict 归 度判归|DwVerdict.rec : Type 0
  | 构 定|DwVerdict.ding : 度判
  | 构 悖|DwVerdict.bei : 度判
  | 构 缺|DwVerdict.que : 度判
  | 构 未|DwVerdict.wei : 度判。

立型 数位|DwDigits 归 数位归|DwDigits.rec : Type 0
  | 构 位终|DwDigits.nil : 数位
  | 构 位接|DwDigits.cons (d : 数) (rest : 数位) : 数位。

定义 数比|dw_cmp_nat (a : 数) (b : 数) : 序判 :=
  析 (数逾然 a b) 归 (λ (_ : 然否) => 序判) {
    | 真然 () =>
      析 (数逾然 b a) 归 (λ (_ : 然否) => 序判) {
        | 真然 () => 序等
        | 假然 () => 序小
      }
    | 假然 () => 序大
  }。

定义 位比|dw_cmp_digits (a : 数位) : 数位 → 序判 :=
  析 a 归 (λ (_ : 数位) => 数位 → 序判) {
    | 位终 () => λ (_b : 数位) => 序等
    | 位接 (da _ra ih) => λ (b : 数位) =>
      析 b 归 (λ (_ : 数位) => 序判) {
        | 位终 () => 序大
        | 位接 (db rb _ihb) =>
          析 (数比 da db) 归 (λ (_ : 序判) => 序判) {
            | 序小 () => 序小
            | 序大 () => 序大
            | 序等 () => ih rb
          }
      }
  }。

定义 减十|dw_sub10 (n : 数) : 数 :=
  数前 (数前 (数前 (数前 (数前 (数前 (数前 (数前 (数前 (数前 n)))))))))。

定义 进一然|dw_ge10 (n : 数) : 然否 := 数逾然 10 n。

定义 位加|dw_add_le (a : 数位) : 数位 → 数 → 数位 :=
  析 a 归 (λ (_ : 数位) => 数位 → 数 → 数位) {
    | 位终 () => λ (b : 数位) (c : 数) =>
      析 b 归 (λ (_ : 数位) => 数位) {
        | 位终 () =>
          析 (数判同 c 0) 归 (λ (_ : 然否) => 数位) {
            | 真然 () => 位终
            | 假然 () => 位接 c 位终
          }
        | 位接 (db rb _ihb) => 位接 (数加 db c) rb
      }
    | 位接 (da _ra ih) => λ (b : 数位) (c : 数) =>
      析 b 归 (λ (_ : 数位) => 数位) {
        | 位终 () => 位接 (数加 da c) _ra
        | 位接 (db rb _ihb) =>
          析 (进一然 (数加 (数加 da db) c)) 归 (λ (_ : 然否) => 数位) {
            | 真然 () => 位接 (减十 (数加 (数加 da db) c)) (ih rb 1)
            | 假然 () => 位接 (数加 (数加 da db) c) (ih rb 0)
          }
      }
  }。

定义 判度|dw_eval_band (lo : 数位) (hi : 数位) (x : 数位) : 度判 :=
  析 (位比 hi x) 归 (λ (_ : 序判) => 度判) {
    | 序小 () => 定
    | 序等 () =>
      析 (位比 x lo) 归 (λ (_ : 序判) => 度判) {
        | 序小 () => 悖
        | 序等 () => 缺
        | 序大 () => 缺
      }
    | 序大 () =>
      析 (位比 x lo) 归 (λ (_ : 序判) => 度判) {
        | 序小 () => 悖
        | 序等 () => 缺
        | 序大 () => 缺
      }
  }。

定义 判等然|dw_verdict_eq (a : 度判) (b : 度判) : 然否 :=
  析 a 归 (λ (_ : 度判) => 然否) {
    | 定 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 真然 | 悖 () => 假然 | 缺 () => 假然 | 未 () => 假然 }
    | 悖 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 真然 | 缺 () => 假然 | 未 () => 假然 }
    | 缺 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 假然 | 缺 () => 真然 | 未 () => 假然 }
    | 未 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 假然 | 缺 () => 假然 | 未 () => 真然 }
  }。

律曰 判等自真|dw_verdict_eq_self (a : 度判) : 判等然 a a = 真然
  证 :=
    析 a 归 (λ (x : 度判) => 判等然 x x = 真然) {
      | 定 () => 同反 真然
      | 悖 () => 同反 真然
      | 缺 () => 同反 真然
      | 未 () => 同反 真然
    }。

律曰 判态异|dw_verdict_ne (a : 度判) (b : 度判) (h : 判等然 a b = 假然) : ¬ (a = b)
  证 :=
    λ (heq : a = b) =>
      真异假
        ((@ 同传 1) 然否 真然 (判等然 a b) 假然
          ((@ 同对 1) 然否 (判等然 a b) 真然
            (同延(λ (y : 度判) => 判等然 a y = 真然, heq, 判等自真 a)))
          h)。

";

fn emit_linear_margin_gwen(
    floor: &ExactRat,
    initial: &ExactRat,
    cost_per_step: &ExactRat,
    steps: u64,
    total_cost: &BigRat,
    final_val: &BigRat,
) -> String {
    let sc = scale_margin_witness(
        &BigRat::from_exact(*floor),
        &BigRat::from_exact(*initial),
        final_val,
        total_cost,
    );
    let zero_e = digits_to_gwen_expr(&sc.zero_be);
    let floor_e = digits_to_gwen_expr(&sc.floor_be);
    let init_e = digits_to_gwen_expr(&sc.initial_be);
    let final_e = digits_to_gwen_expr(&sc.final_be);
    let total_e = digits_to_gwen_expr(&sc.total_cost_be);

    let init_le_e = be_digits_to_le_gwen_expr(&sc.initial_be);
    let final_le_e = be_digits_to_le_gwen_expr(&sc.final_be);
    let total_le_e = be_digits_to_le_gwen_expr(&sc.total_cost_be);

    format!(
        "篇 ORACLE-LINEAR-MARGIN 「线性余量竭尽见证」 「LinearMarginExhaustionWitness」。\n\n\
         // 由 daoli_wen_probe::oracle 验证生成（纯「理」壁，零公设，双语同核）。\n\
         {DW_HEADER}\
         // initial = {initial}, cost_per_step = {cost_per_step}, steps = {steps}, total_cost = {}, floor = {floor}, final = {}；公母 = {}, 平移偏置 = {}。\n\
         定义 零耗|lm_zero : 数位 := {zero_e}。\n\
         定义 竭阈|lm_floor : 数位 := {floor_e}。\n\
         定义 初余|lm_initial : 数位 := {init_e}。\n\
         定义 末余|lm_final : 数位 := {final_e}。\n\
         定义 总耗|lm_total_cost : 数位 := {total_e}。\n\
         定义 低初余|lm_initial_le : 数位 := {init_le_e}。\n\
         定义 低末余|lm_final_le : 数位 := {final_le_e}。\n\
         定义 低总耗|lm_total_cost_le : 数位 := {total_le_e}。\n\
         定义 昔判|lm_initial_verdict : 度判 := 定。\n\
         定义 今判|lm_final_verdict : 度判 := 悖。\n\n\
         律曰 余量竭尽见证|linear_margin_exhaustion_witness :\n  \
           (判度 竭阈 竭阈 初余 = 昔判) ∧\n  \
           ((判度 竭阈 竭阈 末余 = 今判) ∧\n   \
            ((位比 零耗 总耗 = 序小) ∧\n    \
             ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判)))))\n  \
           证 := 合立\n    \
             (判度 竭阈 竭阈 初余 = 昔判)\n    \
             ((判度 竭阈 竭阈 末余 = 今判) ∧ ((位比 零耗 总耗 = 序小) ∧ ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判)))))\n    \
             (同反 昔判)\n    \
             (合立\n      \
               (判度 竭阈 竭阈 末余 = 今判)\n      \
               ((位比 零耗 总耗 = 序小) ∧ ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判))))\n      \
               (同反 今判)\n      \
               (合立\n        \
                 (位比 零耗 总耗 = 序小)\n        \
                 ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判)))\n        \
                 (同反 序小)\n        \
                 (合立\n          \
                   (位加 低末余 低总耗 0 = 低初余)\n          \
                   (¬ (昔判 = 今判))\n          \
                   (同反 低初余)\n          \
                   (判态异 昔判 今判 (同反 假然)))))。\n",
        total_cost.to_compact_string(),
        final_val.to_compact_string(),
        sc.common_den,
        sc.offset,
    )
}

fn zh_digit_word(i: usize) -> String {
    const DIGITS: [&str; 10] = ["零", "一", "二", "三", "四", "五", "六", "七", "八", "九"];
    if i < 10 {
        return String::from(DIGITS[i]);
    }
    let mut rev = Vec::new();
    let mut x = i;
    while x > 0 {
        rev.push(DIGITS[x % 10]);
        x /= 10;
    }
    let mut out = String::new();
    for d in rev.into_iter().rev() {
        out.push_str(d);
    }
    out
}

fn zh_ctor(prefix: &str, i: usize) -> String {
    format!("{prefix}{}", zh_digit_word(i))
}

fn trace_index_to_digits(mut idx: usize, trace_len: usize, alpha: usize) -> Vec<usize> {
    let mut digits = vec![0usize; trace_len];
    for pos in (0..trace_len).rev() {
        digits[pos] = idx % alpha;
        idx /= alpha;
    }
    digits
}

/// General `.gwen` emitter for non-singleton `safe_table` prefix-split witnesses.
/// Singleton tables delegate directly to `counterexample::emit_gwen`.
fn emit_general_prefix_split_gwen(w: &PrefixSplitMonitorFailureWitness) -> String {
    let mut out = format!(
        "篇 ORACLE-PREFIX-SPLIT 「前缀分裂拒判监测见证」 「PrefixSplitOracleWitness」。\n\n\
         // 由 daoli_wen_probe::oracle 验证生成（纯「理」壁，零公设，双语同核）。\n\
         // trace_len = {}, alphabet_size = {}, prefix_len = {}, t1 = {:?}, t2 = {:?}\n\
         记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。\n\
         记法 前缀 ¬ 〔P〕 := 非 〔P〕。\n\
         记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。\n\
         记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。\n\
         定读 = 先于 ∧。\n\
         定读 ∧ 右结合。\n\
         定读 ∧ 先于 ↔。\n\
         定读 ↔ 不结合。\n\
         定读 = 不结合。\n\n",
        w.trace_len, w.alphabet_size, w.prefix_len, w.t1, w.t2
    );

    out.push_str("立型 符|Sym 归 符归|Sym.rec : Type 0\n");
    for i in 0..w.alphabet_size {
        let sep = if i + 1 == w.alphabet_size { "。" } else { "" };
        out.push_str(&format!("  | 构 {}|Sym.a{i} : 符{sep}\n", zh_ctor("符", i)));
    }
    out.push('\n');

    out.push_str("定义 符判同|sym_eq (x : 符) (y : 符) : 然否 :=\n  析 x 归 (λ (_ : 符) => 然否) {\n");
    for i in 0..w.alphabet_size {
        out.push_str(&format!("    | {} () => 析 y 归 (λ (_ : 符) => 然否) {{\n", zh_ctor("符", i)));
        for j in 0..w.alphabet_size {
            let b = if i == j { "真然" } else { "假然" };
            out.push_str(&format!("      | {} () => {b}\n", zh_ctor("符", j)));
        }
        out.push_str("    }\n");
    }
    out.push_str("  }。\n\n");

    out.push_str("立型 前缀|Prefix 归 前缀归|Prefix.rec : Type 0\n  | 构 前立|Prefix.mk");
    for i in 0..w.prefix_len {
        out.push_str(&format!(" (p{i} : 符)"));
    }
    out.push_str(" : 前缀。\n\n");

    out.push_str("立型 轨|Trace 归 轨归|Trace.rec : Type 0\n  | 构 轨立|Trace.mk");
    for i in 0..w.trace_len {
        out.push_str(&format!(" (s{i} : 符)"));
    }
    out.push_str(" : 轨。\n\n");

    out.push_str("定义 取前|prefix_of (t : 轨) : 前缀 :=\n  析 t 归 (λ (_ : 轨) => 前缀) {\n    | 轨立 (");
    for i in 0..w.trace_len {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("x{i}"));
    }
    out.push_str(") => 前立");
    for i in 0..w.prefix_len {
        out.push_str(&format!(" x{i}"));
    }
    out.push_str("\n  }。\n\n");

    // Encode exact `safe_table` as disjunction of trace equalities.
    let safe_indices: Vec<usize> = w
        .safe_table
        .iter()
        .enumerate()
        .filter_map(|(idx, &s)| if s { Some(idx) } else { None })
        .collect();
    let trace_match_expr = |idx: usize| -> String {
        let syms = trace_index_to_digits(idx, w.trace_len, w.alphabet_size);
        let mut expr = format!(
            "符判同 x{} {}",
            w.trace_len - 1,
            zh_ctor("符", syms[w.trace_len - 1])
        );
        for i in (0..(w.trace_len - 1)).rev() {
            expr = format!("然合 (符判同 x{i} {}) ({expr})", zh_ctor("符", syms[i]));
        }
        expr
    };
    let mut safe_expr = trace_match_expr(safe_indices[safe_indices.len() - 1]);
    for &idx in safe_indices[..safe_indices.len() - 1].iter().rev() {
        safe_expr = format!("然或 ({}) ({safe_expr})", trace_match_expr(idx));
    }

    out.push_str("定义 安旗|safe_flag (t : 轨) : 然否 :=\n  析 t 归 (λ (_ : 轨) => 然否) {\n    | 轨立 (");
    for i in 0..w.trace_len {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("x{i}"));
    }
    out.push_str(&format!(") => {safe_expr}\n  }}。\n\n"));
    out.push_str("定义 安谓|Safe (t : 轨) : 理境 := 安旗 t = 真然。\n\n");

    let mut t1_expr = String::from("轨立");
    let mut t2_expr = String::from("轨立");
    let mut pref_expr = String::from("前立");
    for i in 0..w.trace_len {
        t1_expr.push_str(&format!(" {}", zh_ctor("符", w.t1[i])));
        t2_expr.push_str(&format!(" {}", zh_ctor("符", w.t2[i])));
        if i < w.prefix_len {
            pref_expr.push_str(&format!(" {}", zh_ctor("符", w.t1[i])));
        }
    }
    out.push_str(&format!(
        "定义 迹甲|trace_one : 轨 := {t1_expr}。\n\
         定义 迹乙|trace_two : 轨 := {t2_expr}。\n\n\
         律曰 前缀分裂见证|prefix_split_pair :\n  \
           (取前 迹甲 = 取前 迹乙) ∧ (安谓 迹甲 ∧ (¬ (安谓 迹乙)))\n  \
         证 :=\n    \
           合立\n      \
             (取前 迹甲 = 取前 迹乙)\n      \
             (安谓 迹甲 ∧ (¬ (安谓 迹乙)))\n      \
             (同反({pref_expr}))\n      \
             (合立\n        \
               (安谓 迹甲)\n        \
               (¬ (安谓 迹乙))\n        \
               (同反(真然))\n        \
               (λ (h : 假然 = 真然) => 真异假 (同对(h))))。\n\n\
         律曰 无精确前缀证|no_exact_prefix_cert :\n  \
           ¬ (∃ (cert : 前缀 → 理境), ∀ (t : 轨), 安谓 t ↔ cert (取前 t))\n  \
         证 :=\n    \
           λ (hCert : ∃ (cert : 前缀 → 理境), ∀ (t : 轨), 安谓 t ↔ cert (取前 t)) =>\n      \
             拆 hCert 得 (cert, hClf);\n      \
             拆 前缀分裂见证 得 (hPreEq, hSafe1, hNotSafe2);\n      \
             hNotSafe2\n        \
               (合右 (安谓 迹乙 → cert (取前 迹乙)) (cert (取前 迹乙) → 安谓 迹乙)\n          \
                 (hClf 迹乙)\n          \
                 (同延(cert, hPreEq,\n            \
                   合左 (安谓 迹甲 → cert (取前 迹甲)) (cert (取前 迹甲) → 安谓 迹甲)\n              \
                     (hClf 迹甲) hSafe1)))。\n"
    ));
    out
}

// ============================================================================
// 4. Independent validator + tiny pure-`理` kernel certifier
// ============================================================================

fn compile_and_certify_gwen(family: &str, summary: String, witness_gwen: String) -> CertifiedVerdict {
    if witness_gwen.contains("立据") {
        return CertifiedVerdict::CandidateRejected {
            reason: "generated witness unexpectedly contains 立据 axiom".into(),
        };
    }
    let mut session = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => {
            return CertifiedVerdict::CandidateRejected {
                reason: format!("bootstrap session failed: {e}"),
            }
        }
    };
    let bundle = match session.compile(&witness_gwen) {
        Ok(b) => b,
        Err(e) => {
            return CertifiedVerdict::CandidateRejected {
                reason: format!("witness failed kernel compilation: {e}"),
            }
        }
    };
    let Some(ch) = bundle.chapters.first() else {
        return CertifiedVerdict::CandidateRejected {
            reason: "compiled witness produced zero verified chapters".into(),
        };
    };
    if ch.wall_bits != 0 {
        return CertifiedVerdict::CandidateRejected {
            reason: format!("witness is not pure 理 (wall_bits={})", ch.wall_bits),
        };
    }
    if !ch.dual_edition_verified {
        return CertifiedVerdict::CandidateRejected {
            reason: "witness failed dual-edition (ZH/EN) bit-identity verification".into(),
        };
    }
    CertifiedVerdict::BeiCertified {
        family: String::from(family),
        summary,
        witness_gwen,
        face_hex: ch.face_hex.clone(),
        root_hex: ch.root_hex.clone(),
        dual_edition_verified: ch.dual_edition_verified,
        wall_bits: ch.wall_bits,
    }
}

fn trace_to_index(trace: &[usize], alpha: usize) -> Option<usize> {
    let mut acc = 0usize;
    for &sym in trace {
        if sym >= alpha {
            return None;
        }
        acc = acc.checked_mul(alpha)?.checked_add(sym)?;
    }
    Some(acc)
}

/// Independently validate an untrusted `candidate` against `query`, emit a
/// non-vacuous pure-`理` `.gwen` witness, and certify it through the kernel.
///
/// Never trusts any claim made by the oracle. Returns [`CertifiedVerdict::BeiCertified`]
/// **only** if independent predicate validation passes AND the emitted `.gwen`
/// compiles with `wall_bits == 0 && dual_edition_verified == true`.
pub fn certify_oracle_candidate(
    query: &OracleQuery,
    candidate: &OracleCandidate,
) -> CertifiedVerdict {
    if let OracleCandidate::InvalidPayload { reason } = candidate {
        return CertifiedVerdict::CandidateRejected {
            reason: reason.clone(),
        };
    }

    match (query, candidate) {
        (
            OracleQuery::MonotoneScaleContradiction {
                min_state,
                max_state,
            },
            OracleCandidate::MonotoneScaleContradiction {
                step_index,
                x,
                x_verdict,
                y,
                y_verdict,
            },
        ) => {
            if let Some(lo) = min_state {
                if x < lo || y < lo {
                    return CertifiedVerdict::CandidateRejected {
                        reason: format!("state below query min_state ({lo})"),
                    };
                }
            }
            if let Some(hi) = max_state {
                if x > hi || y > hi {
                    return CertifiedVerdict::CandidateRejected {
                        reason: format!("state above query max_state ({hi})"),
                    };
                }
            }
            if x > y {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("requires x <= y, got x={x} > y={y}"),
                };
            }
            let Some(rx) = x_verdict.monotone_rank() else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "x_verdict is Wei (unobserved), not a monotone contradiction".into(),
                };
            };
            let Some(ry) = y_verdict.monotone_rank() else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "y_verdict is Wei (unobserved), not a monotone contradiction".into(),
                };
            };
            if rx <= ry {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "no monotonicity violation: x={x} ({}) has rank {rx} <= y={y} ({}) rank {ry}",
                        x_verdict.as_en(),
                        y_verdict.as_en()
                    ),
                };
            }
            let finding = DriftFinding::MonotoneContradiction {
                step_index: *step_index,
                x: *x,
                x_verdict: *x_verdict,
                y: *y,
                y_verdict: *y_verdict,
            };
            let Some(witness_gwen) = emit_drift_witness_gwen(&finding) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "drift witness emitter returned None".into(),
                };
            };
            let summary = format!(
                "step={step_index}, x={x} ({}) <= y={y} ({}), rank({rx} > {ry})",
                x_verdict.as_zh(),
                y_verdict.as_zh()
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::ThresholdDriftInvalidation { from_band, to_band },
            OracleCandidate::ThresholdDriftInvalidation {
                state,
                from_step,
                to_step,
                from_verdict,
                to_verdict,
            },
        ) => {
            if !from_band.is_valid() {
                return CertifiedVerdict::CandidateRejected {
                    reason: "query from_band is inverted (low > high)".into(),
                };
            }
            if !to_band.is_valid() {
                return CertifiedVerdict::CandidateRejected {
                    reason: "query to_band is inverted (low > high)".into(),
                };
            }
            if from_step >= to_step {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("requires from_step < to_step, got {from_step} >= {to_step}"),
                };
            }
            let actual_from = from_band.eval(state);
            let actual_to = to_band.eval(state);
            if actual_from != GradableVerdict::Ding {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "state {state} does not evaluate to Ding at from_band [{}, {}] (got {})",
                        from_band.low,
                        from_band.high,
                        actual_from.as_en()
                    ),
                };
            }
            if *from_verdict != actual_from {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "oracle claimed from_verdict {} but true eval is {}",
                        from_verdict.as_en(),
                        actual_from.as_en()
                    ),
                };
            }
            if !matches!(actual_to, GradableVerdict::Que | GradableVerdict::Bei) {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "state {state} stays {} at to_band [{}, {}]; no drift invalidation",
                        actual_to.as_en(),
                        to_band.low,
                        to_band.high
                    ),
                };
            }
            if *to_verdict != actual_to {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "oracle claimed to_verdict {} but true eval is {}",
                        to_verdict.as_en(),
                        actual_to.as_en()
                    ),
                };
            }
            let finding = DriftFinding::DriftInvalidation {
                state: *state,
                from_step: *from_step,
                from_verdict: actual_from,
                from_band: from_band.clone(),
                to_step: *to_step,
                to_verdict: actual_to,
                to_band: to_band.clone(),
            };
            let Some(witness_gwen) = emit_drift_witness_gwen(&finding) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "drift witness emitter returned None".into(),
                };
            };
            let summary = format!(
                "state={state}, step {from_step} [{}, {}] ({}) -> step {to_step} [{}, {}] ({})",
                from_band.low,
                from_band.high,
                actual_from.as_zh(),
                to_band.low,
                to_band.high,
                actual_to.as_zh()
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::LinearMarginExhaustion {
                floor,
                cost_per_step: q_cost,
                max_steps,
            },
            OracleCandidate::LinearMarginExhaustion {
                initial_reserve,
                cost_per_step: c_cost,
                steps,
                claimed_final_reserve,
            },
        ) => {
            let q_cost_b = BigRat::from_exact(*q_cost);
            if !q_cost_b.is_pos() {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("query cost_per_step must be positive, got {q_cost}"),
                };
            }
            if c_cost != q_cost {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "candidate cost_per_step ({c_cost}) does not match query ({q_cost})"
                    ),
                };
            }
            if *steps == 0 || *steps > *max_steps {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("steps={steps} outside allowed range 1..={max_steps}"),
                };
            }
            let floor_b = BigRat::from_exact(*floor);
            let init_b = BigRat::from_exact(*initial_reserve);
            if init_b.cmp_val(&floor_b) != Ordering::Greater {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "initial_reserve ({initial_reserve}) must be strictly above floor ({floor})"
                    ),
                };
            }
            let total_cost = q_cost_b.mul_u64(*steps);
            let final_val = init_b.sub(&total_cost);
            if let Some(claimed) = claimed_final_reserve {
                let claimed_b = BigRat::from_exact(*claimed);
                if claimed_b.cmp_val(&final_val) != Ordering::Equal {
                    return CertifiedVerdict::CandidateRejected {
                        reason: format!(
                            "oracle claimed final_reserve={claimed} but exact value is {}",
                            final_val.to_compact_string()
                        ),
                    };
                }
            }
            if final_val.cmp_val(&floor_b) != Ordering::Less {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "margin not exhausted: final_reserve={} >= floor={floor}",
                        final_val.to_compact_string()
                    ),
                };
            }
            let witness_gwen = emit_linear_margin_gwen(
                floor,
                initial_reserve,
                q_cost,
                *steps,
                &total_cost,
                &final_val,
            );
            let summary = format!(
                "initial={initial_reserve}, cost={q_cost}, steps={steps}, total={}, final={} < floor={floor}",
                total_cost.to_compact_string(),
                final_val.to_compact_string()
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::NonCommutingActionSplit { max_n },
            OracleCandidate::NonCommutingActionSplit(w),
        ) => {
            let n = w.carrier_size;
            if n < 2 || n > *max_n {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("carrier_size={n} outside allowed range 2..={max_n}"),
                };
            }
            if w.gen_f.len() != n || w.gen_g.len() != n || w.obs.len() != n {
                return CertifiedVerdict::CandidateRejected {
                    reason: "generator/observable table length does not match carrier_size".into(),
                };
            }
            if w.gen_f.iter().any(|&v| v >= n) || w.gen_g.iter().any(|&v| v >= n) {
                return CertifiedVerdict::CandidateRejected {
                    reason: "generator output state out of bounds".into(),
                };
            }
            if [w.obs_a, w.obs_b, w.non_comm_x, w.break_x, w.obs_non_comm_x]
                .iter()
                .any(|&idx| idx >= n)
            {
                return CertifiedVerdict::CandidateRejected {
                    reason: "witness state index out of bounds".into(),
                };
            }
            if w.obs[w.obs_a] == w.obs[w.obs_b] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "observable witness does not prove non-constancy".into(),
                };
            }
            if (0..n).any(|x| w.obs[w.gen_f[x]] != w.obs[x]) {
                return CertifiedVerdict::CandidateRejected {
                    reason: "gen_f does not conserve obs on all states".into(),
                };
            }
            if w.gen_f[w.gen_g[w.non_comm_x]] == w.gen_g[w.gen_f[w.non_comm_x]] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "non_comm_x does not witness f(g(x)) != g(f(x))".into(),
                };
            }
            if w.obs[w.gen_g[w.break_x]] == w.obs[w.break_x] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "break_x does not witness obs(g(x)) != obs(x)".into(),
                };
            }
            if w.obs[w.gen_f[w.gen_g[w.obs_non_comm_x]]]
                == w.obs[w.gen_g[w.gen_f[w.obs_non_comm_x]]]
            {
                return CertifiedVerdict::CandidateRejected {
                    reason: "obs_non_comm_x does not witness obs(f(g(x))) != obs(g(f(x)))".into(),
                };
            }
            let witness_gwen = emit_gwen(
                CounterexampleFamily::NonCommutingGeneratorsBreakConservation,
                &WitnessPayload::NonCommutingGeneratorsBreakConservation(w.clone()),
            );
            let summary = format!(
                "n={n}, f={:?}, g={:?}, obs={:?}, non_comm_x={}, break_x={}, obs_non_comm_x={}",
                w.gen_f, w.gen_g, w.obs, w.non_comm_x, w.break_x, w.obs_non_comm_x
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::PrefixSplitTrace {
                max_trace_len,
                max_alpha,
            },
            OracleCandidate::PrefixSplitTrace(w),
        ) => {
            if w.trace_len < 2 || w.trace_len > *max_trace_len {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "trace_len={} outside allowed range 2..={max_trace_len}",
                        w.trace_len
                    ),
                };
            }
            if w.alphabet_size < 2 || w.alphabet_size > *max_alpha {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "alphabet_size={} outside allowed range 2..={max_alpha}",
                        w.alphabet_size
                    ),
                };
            }
            if w.prefix_len == 0 || w.prefix_len >= w.trace_len {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "prefix_len={} must satisfy 1 <= prefix_len < trace_len ({})",
                        w.prefix_len, w.trace_len
                    ),
                };
            }
            if w.t1.len() != w.trace_len || w.t2.len() != w.trace_len {
                return CertifiedVerdict::CandidateRejected {
                    reason: "trace vector length does not match trace_len".into(),
                };
            }
            if w.t1[..w.prefix_len] != w.t2[..w.prefix_len] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t1 and t2 do not share the claimed prefix".into(),
                };
            }
            if w.t1[w.prefix_len..] == w.t2[w.prefix_len..] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t1 and t2 are identical (no split)".into(),
                };
            }
            let Some(total_traces) = w.alphabet_size.checked_pow(w.trace_len as u32) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "alphabet_size^trace_len overflows usize".into(),
                };
            };
            if w.safe_table.len() != total_traces {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "safe_table length {} != expected {total_traces}",
                        w.safe_table.len()
                    ),
                };
            }
            let Some(t1_idx) = trace_to_index(&w.t1, w.alphabet_size) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t1 contains symbol >= alphabet_size".into(),
                };
            };
            let Some(t2_idx) = trace_to_index(&w.t2, w.alphabet_size) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t2 contains symbol >= alphabet_size".into(),
                };
            };
            if w.t1_idx != t1_idx || w.t2_idx != t2_idx {
                return CertifiedVerdict::CandidateRejected {
                    reason: "claimed trace indices do not match base-alpha encoding".into(),
                };
            }
            if !w.safe_table[t1_idx] || w.safe_table[t2_idx] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "requires safe_table[t1] == true && safe_table[t2] == false".into(),
                };
            }
            let is_singleton = w
                .safe_table
                .iter()
                .enumerate()
                .all(|(i, &s)| s == (i == t1_idx));
            let witness_gwen = if is_singleton {
                emit_gwen(
                    CounterexampleFamily::PrefixSplitMonitorFailure,
                    &WitnessPayload::PrefixSplitMonitorFailure(w.clone()),
                )
            } else {
                emit_general_prefix_split_gwen(w)
            };
            let summary = format!(
                "len={}, alpha={}, prefix_len={}, t1={:?}, t2={:?}",
                w.trace_len, w.alphabet_size, w.prefix_len, w.t1, w.t2
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        _ => CertifiedVerdict::CandidateRejected {
            reason: format!(
                "candidate variant does not match query family `{}`",
                query.as_slug()
            ),
        },
    }
}

/// Execute an untrusted [`CounterexampleOracle`] on `query` and route its
/// outcome through the tiny pure-`理` certifier.
///
/// `Exhausted` and `BudgetExceeded` strictly map to
/// [`CertifiedVerdict::WeiUnresolved`] (`未`).
pub fn run_oracle_and_certify<O: CounterexampleOracle + ?Sized>(
    oracle: &mut O,
    query: &OracleQuery,
) -> CertifiedVerdict {
    match oracle.search(query) {
        OracleOutcome::Candidate(cand) => certify_oracle_candidate(query, &cand),
        OracleOutcome::Exhausted { searched_note } => CertifiedVerdict::WeiUnresolved {
            reason: format!("oracle `{}` exhausted without witness: {searched_note}", oracle.oracle_name()),
        },
        OracleOutcome::BudgetExceeded { reason } => CertifiedVerdict::WeiUnresolved {
            reason: format!("oracle `{}` hit budget limit: {reason}", oracle.oracle_name()),
        },
    }
}

