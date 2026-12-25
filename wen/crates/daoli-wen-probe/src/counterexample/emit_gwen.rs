//! Pure-`理` bilingual `.gwen` emitter for synthesized counterexamples
//! (zero `立据`, `dual_edition_verified == true`).

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::{
    BrokenDiscreteNoetherWitness, CounterexampleFamily, LeakyCarrierExpansionWitness,
    NonCommutingGeneratorsWitness, NonSymmetricMonoidOrbitWitness,
    PrefixSplitMonitorFailureWitness, WitnessPayload,
};

// ============================================================================
// Pure-`理` bilingual `.gwen` emitter (zero `立据`, dual_edition verified)
// ============================================================================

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

fn en_ctor(ty: &str, prefix: &str, i: usize) -> String {
    format!("{ty}.{prefix}{i}")
}

fn bool_zh(b: bool) -> &'static str {
    if b { "真然" } else { "假然" }
}

fn gwen_header(family: CounterexampleFamily) -> String {
    format!(
        "篇 {} 「{}」 「{}」。\n\
         \n\
         // 由 daoli_wen_probe::counterexample 穷举综合生成（纯「理」壁，零公设，双语同核）。\n\
         记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。\n\
         记法 前缀 ¬ 〔P〕 := 非 〔P〕。\n\
         记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。\n\
         记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。\n\
         定读 = 先于 ∧。\n\
         定读 ∧ 右结合。\n\
         定读 ∧ 先于 ↔。\n\
         定读 ↔ 不结合。\n\
         定读 = 不结合。\n\n",
        family.chapter_id(),
        family.zh_title(),
        family.en_title(),
    )
}

fn emit_inductive_fin(
    out: &mut String,
    zh_ty: &str,
    en_ty: &str,
    zh_rec: &str,
    en_rec: &str,
    zh_pref: &str,
    en_pref: &str,
    n: usize,
) {
    out.push_str(&format!("立型 {zh_ty}|{en_ty} 归 {zh_rec}|{en_rec} : Type 0\n"));
    for i in 0..n {
        let sep = if i + 1 == n { "。" } else { "" };
        out.push_str(&format!(
            "  | 构 {}|{} : {zh_ty}{sep}\n",
            zh_ctor(zh_pref, i),
            en_ctor(en_ty, en_pref, i)
        ));
    }
    out.push('\n');
}

fn emit_match_fin(
    out: &mut String,
    scrut: &str,
    motive_arg: &str,
    zh_ty: &str,
    motive_ret: &str,
    zh_pref: &str,
    n: usize,
    mut arm_fn: impl FnMut(usize) -> String,
) {
    out.push_str(&format!(
        "析 {scrut} 归 (λ ({motive_arg} : {zh_ty}) => {motive_ret}) {{\n"
    ));
    for i in 0..n {
        out.push_str(&format!(
            "    | {} () => {}\n",
            zh_ctor(zh_pref, i),
            arm_fn(i)
        ));
    }
    out.push_str("  }");
}

fn emit_flag_def(
    out: &mut String,
    zh_name: &str,
    en_name: &str,
    zh_ty: &str,
    zh_pref: &str,
    n: usize,
    mut pred: impl FnMut(usize) -> bool,
) {
    out.push_str(&format!("定义 {zh_name}|{en_name} (s : {zh_ty}) : 然否 :=\n  "));
    emit_match_fin(out, "s", "_", zh_ty, "然否", zh_pref, n, |i| {
        String::from(bool_zh(pred(i)))
    });
    out.push_str("。\n\n");
}

/// Emit a self-contained pure-`理` bilingual `.gwen` witness document.
pub fn emit_gwen(family: CounterexampleFamily, witness: &WitnessPayload) -> String {
    let mut out = gwen_header(family);
    match witness {
        WitnessPayload::NonSymmetricMonoidOrbit(w) => emit_gwen_monoid_orbit(&mut out, w),
        WitnessPayload::LeakyCarrierExpansion(w) => emit_gwen_leaky_expansion(&mut out, w),
        WitnessPayload::PrefixSplitMonitorFailure(w) => emit_gwen_prefix_split(&mut out, w),
        WitnessPayload::NonCommutingGeneratorsBreakConservation(w) => {
            emit_gwen_non_commuting(&mut out, w)
        }
        WitnessPayload::BrokenDiscreteNoether(w) => emit_gwen_broken_noether(&mut out, w),
    }
    out
}

fn emit_reach_step_proof(step_fn: &[usize], zh_pref: &str, src: usize, steps: usize) -> String {
    if steps == 0 {
        return format!("同反({})", zh_ctor(zh_pref, src));
    }
    // Find state just before the final step.
    let mut prev = src;
    for _ in 0..(steps - 1) {
        prev = step_fn[prev];
    }
    let dst = step_fn[prev];
    let ih = emit_reach_step_proof(step_fn, zh_pref, src, steps - 1);
    let prev_c = zh_ctor(zh_pref, prev);
    let dst_c = zh_ctor(zh_pref, dst);
    format!(
        "(@ 有立 1) 态 (λ (m : 态) => 步达 {} {} m ∧ 步 m = {dst_c}) {prev_c} \
         (合立 (步达 {} {} {prev_c}) (步 {prev_c} = {dst_c}) ({ih}) (同反({dst_c})))",
        steps - 1,
        zh_ctor(zh_pref, src),
        steps - 1,
        zh_ctor(zh_pref, src),
    )
}

fn emit_gwen_monoid_orbit(out: &mut String, w: &NonSymmetricMonoidOrbitWitness) {
    let n = w.carrier_size;
    let src_c = zh_ctor("态", w.src);
    let dst_c = zh_ctor("态", w.dst);
    let ca_c = zh_ctor("态", w.collision_a);
    let cb_c = zh_ctor("态", w.collision_b);

    out.push_str(&format!(
        "// 综合发现：n = {n}, f = {:?}, src = {}, dst = {}, steps = {}, collision = ({}, {})\n",
        w.step_fn, w.src, w.dst, w.forward_steps, w.collision_a, w.collision_b
    ));
    emit_inductive_fin(out, "态", "State", "态归", "State.rec", "态", "s", n);

    out.push_str("定义 步|step (s : 态) : 态 :=\n  ");
    emit_match_fin(out, "s", "_", "态", "态", "态", n, |i| {
        zh_ctor("态", w.step_fn[i])
    });
    out.push_str("。\n\n");

    out.push_str(
        "定义 步达|Reach (k : 数) : 态 → 态 → 理境 :=\n  \
         析 k 归 (λ (_ : 数) => 态 → 态 → 理境) {\n    \
           | 数零 () => λ (a : 态) (b : 态) => a = b\n    \
           | 数继 (_j ih) => λ (a : 态) (b : 态) => ∃ (m : 态), ih a m ∧ 步 m = b\n  \
         }。\n\n\
         定义 可达|CanReach (a : 态) (b : 态) : 理境 := ∃ (k : 数), 步达 k a b。\n\n",
    );

    emit_flag_def(out, "闭旗", "in_closed_flag", "态", "态", n, |i| w.closed_set[i]);
    emit_flag_def(out, "撞旗", "collision_flag", "态", "态", n, |i| i == w.collision_a);
    out.push_str("定义 闭集|InClosed (s : 态) : 理境 := 闭旗 s = 真然。\n\n");

    out.push_str("律曰 闭集守步|closed_step_pres (s : 态) (hs : 闭集 s) : 闭集 (步 s)\n  证 :=\n  ");
    emit_match_fin(out, "s", "t", "态", "闭集 t → 闭集 (步 t)", "态", n, |i| {
        if w.closed_set[i] {
            String::from("λ (_h : 真然 = 真然) => 同反(真然)")
        } else {
            format!(
                "λ (h : 假然 = 真然) => 空消命 (闭集 (步 {})) (真异假 (同对(h)))",
                zh_ctor("态", i)
            )
        }
    });
    out.push_str(" hs。\n\n");

    out.push_str(
        "律曰 闭集沿步|closed_reach_pres (k : 数) :\n  \
         ∀ (a : 态) (b : 态), 步达 k a b → 闭集 a → 闭集 b\n  \
         证 :=\n  \
           (@ 数归 0)\n    \
             (λ (j : 数) => ∀ (a : 态) (b : 态), 步达 j a b → 闭集 a → 闭集 b)\n    \
             (λ (a : 态) (b : 态) (heq : a = b) (ha : 闭集 a) => 同延(闭集, heq, ha))\n    \
             (λ (j : 数)\n       \
                (ih : ∀ (a : 态) (b : 态), 步达 j a b → 闭集 a → 闭集 b)\n       \
                (a : 态) (b : 态)\n       \
                (hstep : ∃ (m : 态), 步达 j a m ∧ 步 m = b)\n       \
                (ha : 闭集 a) =>\n      \
                拆 hstep 得 (m, hm, hmb);\n      \
                同延(闭集, hmb, 闭集守步 m (ih a m hm ha)))\n    \
             k。\n\n",
    );

    let reach_pf = emit_reach_step_proof(&w.step_fn, "态", w.src, w.forward_steps);
    out.push_str(&format!(
        "律曰 正向可达|forward_reach : 可达 {src_c} {dst_c}\n  \
         证 :=\n    (@ 有立 1) 数 (λ (k : 数) => 步达 k {src_c} {dst_c}) {}\n      ({reach_pf})。\n\n",
        w.forward_steps
    ));

    out.push_str(&format!(
        "律曰 反向不可达|backward_unreach : ¬ (可达 {dst_c} {src_c})\n  \
         证 :=\n    \
           λ (h : 可达 {dst_c} {src_c}) =>\n      \
             拆 h 得 (k, hk);\n      \
             真异假 (同对(闭集沿步 k {dst_c} {src_c} hk (同反(真然))))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 无左逆|no_left_inv : ¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z)\n  \
         证 :=\n    \
           λ (hInv : ∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z) =>\n      \
             拆 hInv 得 (inv, hL);\n      \
             真异假 (同映(撞旗, 同传(同对(hL {ca_c}), hL {cb_c})))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 幺轨非对称见证|monoid_orbit_asymm_witness :\n  \
           可达 {src_c} {dst_c} ∧\n  \
           ((¬ (可达 {dst_c} {src_c})) ∧\n   \
            (¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z)))\n  \
         证 :=\n    \
           合立\n      \
             (可达 {src_c} {dst_c})\n      \
             ((¬ (可达 {dst_c} {src_c})) ∧ (¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z)))\n      \
             正向可达\n      \
             (合立\n        \
               (¬ (可达 {dst_c} {src_c}))\n        \
               (¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z))\n        \
               反向不可达\n        \
               无左逆)。\n"
    ));
}

fn emit_gwen_leaky_expansion(out: &mut String, w: &LeakyCarrierExpansionWitness) {
    let old_n = w.old_size;
    let new_n = w.new_size;
    let leak_old = zh_ctor("旧", w.leak_src);
    let bad_new = zh_ctor("扩", w.bad_new);
    let back_old = zh_ctor("扩", w.back_dst);

    out.push_str(&format!(
        "// 综合发现：old_size = {old_n}, new_size = {new_n}, step_fn = {:?}, pred = {:?}, leak = {} -> {} -> {}\n",
        w.step_fn, w.pred, w.leak_src, w.bad_new, w.back_dst
    ));
    emit_inductive_fin(out, "旧态", "OldState", "旧态归", "OldState.rec", "旧", "o", old_n);
    emit_inductive_fin(out, "扩态", "ExpState", "扩态归", "ExpState.rec", "扩", "e", new_n);

    out.push_str("定义 嵌|embed (x : 旧态) : 扩态 :=\n  ");
    emit_match_fin(out, "x", "_", "旧态", "扩态", "旧", old_n, |i| {
        zh_ctor("扩", i)
    });
    out.push_str("。\n\n");

    out.push_str("定义 旧步|old_step (x : 旧态) : 旧态 :=\n  ");
    emit_match_fin(out, "x", "_", "旧态", "旧态", "旧", old_n, |i| {
        zh_ctor("旧", w.old_step_fn[i])
    });
    out.push_str("。\n\n");

    out.push_str("定义 扩步|exp_step (s : 扩态) : 扩态 :=\n  ");
    emit_match_fin(out, "s", "_", "扩态", "扩态", "扩", new_n, |i| {
        zh_ctor("扩", w.step_fn[i])
    });
    out.push_str("。\n\n");

    emit_flag_def(out, "旧卫旗", "old_pred_flag", "旧态", "旧", old_n, |i| w.pred[i]);
    emit_flag_def(out, "扩卫旗", "exp_pred_flag", "扩态", "扩", new_n, |i| w.pred[i]);
    out.push_str(
        "定义 旧卫|OldSafe (x : 旧态) : 理境 := 旧卫旗 x = 真然。\n\
         定义 扩卫|ExpSafe (s : 扩态) : 理境 := 扩卫旗 s = 真然。\n\n\
         定义 步达|Reach 设阶 u (S : Type u) (step : S → S) (k : 数) : S → S → 理境 :=\n  \
           析 k 归 (λ (_ : 数) => S → S → 理境) {\n    \
             | 数零 () => λ (a : S) (b : S) => a = b\n    \
             | 数继 (_j ih) => λ (a : S) (b : S) => ∃ (m : S), ih a m ∧ step m = b\n  \
           }。\n\n\
         定义 永活|AlwaysSafe 设阶 u (S : Type u) (step : S → S) (Safe : S → 理境) (s : S) : 理境 :=\n  \
           ∀ (k : 数) (t : S), (@ 步达 u) S step k s t → Safe t。\n\n",
    );

    out.push_str("律曰 旧卫守步|old_pred_step (x : 旧态) (hx : 旧卫 x) : 旧卫 (旧步 x)\n  证 :=\n  ");
    emit_match_fin(out, "x", "a", "旧态", "旧卫 a → 旧卫 (旧步 a)", "旧", old_n, |_| {
        String::from("λ (_h : 真然 = 真然) => 同反(真然)")
    });
    out.push_str(" hx。\n\n");

    out.push_str(&format!(
        "律曰 旧态永活|old_src_viable : (@ 永活 0) 旧态 旧步 旧卫 {leak_old}\n  \
         证 :=\n    \
           (@ 数归 0)\n      \
             (λ (k : 数) => ∀ (t : 旧态), (@ 步达 0) 旧态 旧步 k {leak_old} t → 旧卫 t)\n      \
             (λ (t : 旧态) (heq : {leak_old} = t) => 同延(旧卫, heq, 同反(真然)))\n      \
             (λ (k : 数)\n         \
                (ih : ∀ (t : 旧态), (@ 步达 0) 旧态 旧步 k {leak_old} t → 旧卫 t)\n         \
                (t : 旧态)\n         \
                (hstep : ∃ (m : 旧态), (@ 步达 0) 旧态 旧步 k {leak_old} m ∧ 旧步 m = t) =>\n        \
                拆 hstep 得 (m, hm, hmt);\n        \
                同延(旧卫, hmt, 旧卫守步 m (ih m hm)))。\n\n"
    ));

    out.push_str(
        "律曰 扩卫保旧等价|exp_pred_iff_old : ∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x\n  \
         证 :=\n    λ (x : 旧态) =>\n      ",
    );
    emit_match_fin(out, "x", "a", "旧态", "扩卫 (嵌 a) ↔ 旧卫 a", "旧", old_n, |i| {
        let ai = zh_ctor("旧", i);
        format!(
            "合立 (扩卫 (嵌 {ai}) → 旧卫 {ai}) (旧卫 {ai} → 扩卫 (嵌 {ai})) \
             (λ (h : 扩卫 (嵌 {ai})) => h) (λ (h : 旧卫 {ai}) => h)"
        )
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 扩域失旧活|leaky_breaks_viability :\n  \
           ¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old}))\n  \
         证 :=\n    \
           λ (hLive : (@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})) =>\n      \
             真异假 (同对(hLive 1 {bad_new}\n        \
               ((@ 有立 1) 扩态\n          \
                 (λ (m : 扩态) => (嵌 {leak_old} = m) ∧ (扩步 m = {bad_new}))\n          \
                 (嵌 {leak_old})\n          \
                 (合立 (嵌 {leak_old} = 嵌 {leak_old}) (扩步 (嵌 {leak_old}) = {bad_new})\n            \
                   (同反(嵌 {leak_old})) (同反({bad_new}))))))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 漏边破旧活|leaky_carrier_expansion_witness :\n  \
           ((@ 永活 0) 旧态 旧步 旧卫 {leak_old}) ∧\n  \
           ((∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x) ∧\n   \
            ((扩步 {bad_new} = {back_old}) ∧\n    \
             (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})))))\n  \
         证 :=\n    \
           合立\n      \
             ((@ 永活 0) 旧态 旧步 旧卫 {leak_old})\n      \
             ((∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x) ∧\n       \
              ((扩步 {bad_new} = {back_old}) ∧\n        \
               (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})))))\n      \
             旧态永活\n      \
             (合立\n        \
               (∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x)\n        \
               ((扩步 {bad_new} = {back_old}) ∧ (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old}))))\n        \
               扩卫保旧等价\n        \
               (合立\n          \
                 (扩步 {bad_new} = {back_old})\n          \
                 (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})))\n          \
                 (同反({back_old}))\n          \
                 扩域失旧活))。\n"
    ));
}

fn emit_gwen_prefix_split(out: &mut String, w: &PrefixSplitMonitorFailureWitness) {
    out.push_str(&format!(
        "// 综合发现：trace_len = {}, alphabet_size = {}, prefix_len = {}, t1 = {:?}, t2 = {:?}\n",
        w.trace_len, w.alphabet_size, w.prefix_len, w.t1, w.t2
    ));
    emit_inductive_fin(out, "符", "Sym", "符归", "Sym.rec", "符", "a", w.alphabet_size);

    out.push_str("定义 符判同|sym_eq (x : 符) (y : 符) : 然否 :=\n  ");
    emit_match_fin(out, "x", "_", "符", "然否", "符", w.alphabet_size, |i| {
        let mut inner = String::new();
        emit_match_fin(&mut inner, "y", "_", "符", "然否", "符", w.alphabet_size, |j| {
            String::from(bool_zh(i == j))
        });
        inner
    });
    out.push_str("。\n\n");

    // Prefix inductive with `prefix_len` symbol fields.
    out.push_str("立型 前缀|Prefix 归 前缀归|Prefix.rec : Type 0\n  | 构 前立|Prefix.mk");
    for i in 0..w.prefix_len {
        out.push_str(&format!(" (p{i} : 符)"));
    }
    out.push_str(" : 前缀。\n\n");

    // Trace inductive with `trace_len` symbol fields.
    out.push_str("立型 轨|Trace 归 轨归|Trace.rec : Type 0\n  | 构 轨立|Trace.mk");
    for i in 0..w.trace_len {
        out.push_str(&format!(" (s{i} : 符)"));
    }
    out.push_str(" : 轨。\n\n");

    // `prefix_of : Trace -> Prefix`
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

    // `safe_flag(t) := trace_eq(t, t1)` (the exact synthesized singleton safety table).
    out.push_str("定义 安旗|safe_flag (t : 轨) : 然否 :=\n  析 t 归 (λ (_ : 轨) => 然否) {\n    | 轨立 (");
    for i in 0..w.trace_len {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("x{i}"));
    }
    out.push_str(") => ");
    let mut expr = format!("符判同 x{} {}", w.trace_len - 1, zh_ctor("符", w.t1[w.trace_len - 1]));
    for i in (0..(w.trace_len - 1)).rev() {
        expr = format!("然合 (符判同 x{i} {}) ({expr})", zh_ctor("符", w.t1[i]));
    }
    out.push_str(&expr);
    out.push_str("\n  }。\n\n");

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
}

fn emit_gwen_non_commuting(out: &mut String, w: &NonCommutingGeneratorsWitness) {
    let n = w.carrier_size;
    let oa = zh_ctor("态", w.obs_a);
    let ob = zh_ctor("态", w.obs_b);
    let nc = zh_ctor("态", w.non_comm_x);
    let brk = zh_ctor("态", w.break_x);
    let onc = zh_ctor("态", w.obs_non_comm_x);
    let fg_nc = w.gen_f[w.gen_g[w.non_comm_x]];

    out.push_str(&format!(
        "// 综合发现：n = {n}, f = {:?}, g = {:?}, obs = {:?}, non_comm_x = {}, break_x = {}, obs_non_comm_x = {}\n",
        w.gen_f, w.gen_g, w.obs, w.non_comm_x, w.break_x, w.obs_non_comm_x
    ));
    emit_inductive_fin(out, "态", "State", "态归", "State.rec", "态", "s", n);

    out.push_str("定义 生甲|gen_f (s : 态) : 态 :=\n  ");
    emit_match_fin(out, "s", "_", "态", "态", "态", n, |i| zh_ctor("态", w.gen_f[i]));
    out.push_str("。\n\n");

    out.push_str("定义 生乙|gen_g (s : 态) : 态 :=\n  ");
    emit_match_fin(out, "s", "_", "态", "态", "态", n, |i| zh_ctor("态", w.gen_g[i]));
    out.push_str("。\n\n");

    emit_flag_def(out, "观", "obs", "态", "态", n, |i| w.obs[i]);
    emit_flag_def(out, "别旗", "fg_flag", "态", "态", n, |i| i == fg_nc);

    let ref_bool = |lhs: bool, h_expr: &str| -> String {
        if lhs {
            format!("真异假 ({h_expr})")
        } else {
            format!("真异假 (同对({h_expr}))")
        }
    };

    out.push_str(&format!(
        "律曰 观非恒|obs_non_const : ¬ (观 {oa} = 观 {ob})\n  \
         证 := λ (h : 观 {oa} = 观 {ob}) => {}。\n\n",
        ref_bool(w.obs[w.obs_a], "h")
    ));

    out.push_str("律曰 甲守观|gen_f_conserves_obs : ∀ (s : 态), 观 (生甲 s) = 观 s\n  证 :=\n    λ (s : 态) =>\n      ");
    emit_match_fin(out, "s", "t", "态", "观 (生甲 t) = 观 t", "态", n, |i| {
        format!("同反({})", bool_zh(w.obs[i]))
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 甲乙不对易|gens_non_commuting : ¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))\n  \
         证 := λ (h : 生甲 (生乙 {nc}) = 生乙 (生甲 {nc})) => 真异假 (同映(别旗, h))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 乙破观|gen_g_breaks_obs : ¬ (观 (生乙 {brk}) = 观 {brk})\n  \
         证 := λ (h : 观 (生乙 {brk}) = 观 {brk}) => {}。\n\n",
        ref_bool(w.obs[w.gen_g[w.break_x]], "h")
    ));

    out.push_str(&format!(
        "律曰 不对易破观|obs_non_comm_at : ¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))\n  \
         证 := λ (h : 观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc}))) => {}。\n\n",
        ref_bool(w.obs[w.gen_f[w.gen_g[w.obs_non_comm_x]]], "h")
    ));

    out.push_str(&format!(
        "律曰 不对易破守恒见证|non_commuting_breaks_conservation_witness :\n  \
           (¬ (观 {oa} = 观 {ob})) ∧\n  \
           ((∀ (s : 态), 观 (生甲 s) = 观 s) ∧\n   \
            ((¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))) ∧\n    \
             ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧\n     \
              (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))))))\n  \
         证 :=\n    \
           合立 (¬ (观 {oa} = 观 {ob}))\n      \
             ((∀ (s : 态), 观 (生甲 s) = 观 s) ∧ ((¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))) ∧ ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧ (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))))))\n      \
             观非恒\n      \
             (合立 (∀ (s : 态), 观 (生甲 s) = 观 s)\n        \
               ((¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))) ∧ ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧ (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc}))))))\n        \
               甲守观\n        \
               (合立 (¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc})))\n          \
                 ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧ (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))))\n          \
                 甲乙不对易\n          \
                 (合立 (¬ (观 (生乙 {brk}) = 观 {brk}))\n            \
                   (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc}))))\n            \
                   乙破观\n            \
                   不对易破观)))。\n"
    ));
}

fn emit_gwen_broken_noether(out: &mut String, w: &BrokenDiscreteNoetherWitness) {
    let n = w.group_order;
    let p = w.period;
    let e0 = zh_ctor("元", 0);
    let bt = w.sym_break_t;
    let bt_sum = (w.d1[bt] + w.d2[bt]) % n;

    out.push_str(&format!(
        "// 综合发现：group_order = {n}, period = {p}, shift = {}, d1 = {:?}, d2 = {:?}, sym_break_t = {bt}\n",
        w.shift, w.d1, w.d2
    ));
    emit_inductive_fin(out, "环元", "Elem", "环元归", "Elem.rec", "元", "e", n);
    emit_inductive_fin(out, "位序", "Slot", "位序归", "Slot.rec", "位", "p", p);

    // Modular addition table
    out.push_str("定义 环加|zadd (a : 环元) (b : 环元) : 环元 :=\n  ");
    emit_match_fin(out, "a", "_", "环元", "环元", "元", n, |i| {
        let mut inner = String::new();
        emit_match_fin(&mut inner, "b", "_", "环元", "环元", "元", n, |j| {
            zh_ctor("元", (i + j) % n)
        });
        inner
    });
    out.push_str("。\n\n");

    // Modular negation table
    out.push_str("定义 环负|zneg (a : 环元) : 环元 :=\n  ");
    emit_match_fin(out, "a", "_", "环元", "环元", "元", n, |i| {
        zh_ctor("元", (n - i) % n)
    });
    out.push_str("。\n\n");

    emit_flag_def(out, "非零旗", "nonzero_flag", "环元", "元", n, |i| i != 0);
    emit_flag_def(out, "荷一旗", "charge1_flag", "环元", "元", n, |i| i == w.d2[1 % p]);

    // Finite abelian group axioms & proofs for ℤ/nℤ
    out.push_str(
        "定义 加群公理|AbGroupAxioms (V : Type 0) (add : V → V → V) (neg : V → V) (zero : V) : 理境 :=\n  \
           (∀ (a : V) (b : V) (c : V), add (add a b) c = add a (add b c)) ∧\n  \
           ((∀ (a : V) (b : V), add a b = add b a) ∧\n   \
            ((∀ (a : V), add zero a = a) ∧\n    \
             (∀ (a : V), add (neg a) a = zero)))。\n\n",
    );

    out.push_str(
        "律曰 环加结合|zadd_assoc (a : 环元) (b : 环元) (c : 环元) :\n  \
           环加 (环加 a b) c = 环加 a (环加 b c)\n  \
         证 :=\n    ",
    );
    emit_match_fin(out, "a", "x", "环元", "环加 (环加 x b) c = 环加 x (环加 b c)", "元", n, |i| {
        let mut mid = String::new();
        emit_match_fin(
            &mut mid,
            "b",
            "y",
            "环元",
            &format!(
                "环加 (环加 {} y) c = 环加 {} (环加 y c)",
                zh_ctor("元", i),
                zh_ctor("元", i)
            ),
            "元",
            n,
            |j| {
                let mut inner = String::new();
                emit_match_fin(
                    &mut inner,
                    "c",
                    "z",
                    "环元",
                    &format!(
                        "环加 (环加 {} {}) z = 环加 {} (环加 {} z)",
                        zh_ctor("元", i),
                        zh_ctor("元", j),
                        zh_ctor("元", i),
                        zh_ctor("元", j)
                    ),
                    "元",
                    n,
                    |k| format!("同反({})", zh_ctor("元", (i + j + k) % n)),
                );
                inner
            },
        );
        mid
    });
    out.push_str("。\n\n");

    out.push_str(
        "律曰 环加交换|zadd_comm (a : 环元) (b : 环元) : 环加 a b = 环加 b a\n  \
         证 :=\n    ",
    );
    emit_match_fin(out, "a", "x", "环元", "环加 x b = 环加 b x", "元", n, |i| {
        let mut inner = String::new();
        emit_match_fin(
            &mut inner,
            "b",
            "y",
            "环元",
            &format!("环加 {} y = 环加 y {}", zh_ctor("元", i), zh_ctor("元", i)),
            "元",
            n,
            |j| format!("同反({})", zh_ctor("元", (i + j) % n)),
        );
        inner
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 环加左幺|zadd_zero_l (a : 环元) : 环加 {e0} a = a\n  证 :=\n    "
    ));
    emit_match_fin(out, "a", "x", "环元", &format!("环加 {e0} x = x"), "元", n, |i| {
        format!("同反({})", zh_ctor("元", i))
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 环加左负|zadd_neg_l (a : 环元) : 环加 (环负 a) a = {e0}\n  证 :=\n    "
    ));
    emit_match_fin(out, "a", "x", "环元", &format!("环加 (环负 x) x = {e0}"), "元", n, |_| {
        format!("同反({e0})")
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 环成加群|z_ab_group : 加群公理 环元 环加 环负 {e0}\n  \
         证 :=\n    \
           合立 (∀ (a : 环元) (b : 环元) (c : 环元), 环加 (环加 a b) c = 环加 a (环加 b c))\n      \
             ((∀ (a : 环元) (b : 环元), 环加 a b = 环加 b a) ∧\n       \
              ((∀ (a : 环元), 环加 {e0} a = a) ∧ (∀ (a : 环元), 环加 (环负 a) a = {e0})))\n      \
             环加结合\n      \
             (合立 (∀ (a : 环元) (b : 环元), 环加 a b = 环加 b a)\n        \
               ((∀ (a : 环元), 环加 {e0} a = a) ∧ (∀ (a : 环元), 环加 (环负 a) a = {e0}))\n        \
               环加交换\n        \
               (合立 (∀ (a : 环元), 环加 {e0} a = a)\n          \
                 (∀ (a : 环元), 环加 (环负 a) a = {e0})\n          \
                 环加左幺\n          \
                 环加左负))。\n\n"
    ));

    // Periodic slot map and variations d1, d2
    out.push_str("定义 位进|slot_next (s : 位序) : 位序 :=\n  ");
    emit_match_fin(out, "s", "_", "位序", "位序", "位", p, |i| zh_ctor("位", (i + 1) % p));
    out.push_str("。\n\n");

    out.push_str(&format!(
        "定义 位之|slot_of (t : 数) : 位序 :=\n  \
           析 t 归 (λ (_ : 数) => 位序) {{\n    \
             | 数零 () => {}\n    \
             | 数继 (_k ih) => 位进 ih\n  }}。\n\n",
        zh_ctor("位", 0)
    ));

    out.push_str("定义 变甲位|d1_slot (s : 位序) : 环元 :=\n  ");
    emit_match_fin(out, "s", "_", "位序", "环元", "位", p, |i| zh_ctor("元", w.d1[i]));
    out.push_str("。\n\n");

    out.push_str("定义 变乙位|d2_slot (s : 位序) : 环元 :=\n  ");
    emit_match_fin(out, "s", "_", "位序", "环元", "位", p, |i| zh_ctor("元", w.d2[i]));
    out.push_str("。\n\n");

    out.push_str(&format!(
        "定义 变甲|d1 (t : 数) : 环元 := 变甲位 (位之 t)。\n\
         定义 变乙|d2 (t : 数) : 环元 := 变乙位 (位之 t)。\n\n\
         定义 离散欧拉|DiscreteEL : 理境 := ∀ (t : 数), 环加 (变乙 t) (变甲 (数继 t)) = {e0}。\n\
         定义 一步对称|StepSymmetry : 理境 := ∀ (t : 数), 环加 (变甲 t) (变乙 t) = {e0}。\n\n"
    ));

    out.push_str(&format!(
        "律曰 离散欧拉成立|discrete_el_holds : 离散欧拉\n  证 :=\n    λ (t : 数) =>\n      "
    ));
    emit_match_fin(
        out,
        "(位之 t)",
        "s",
        "位序",
        &format!("环加 (变乙位 s) (变甲位 (位进 s)) = {e0}"),
        "位",
        p,
        |_| format!("同反({e0})"),
    );
    out.push_str("。\n\n");

    let bt_e = zh_ctor("元", bt_sum);
    out.push_str(&format!(
        "律曰 一步对称破缺|step_symmetry_broken : ¬ 一步对称\n  \
         证 :=\n    \
           λ (hSym : 一步对称) =>\n      \
             真异假 (同映(非零旗, hSym {bt}))。\n\n\
         律曰 诺特荷不守恒|noether_charge_not_conserved : ¬ (变乙 1 = 变乙 0)\n  \
         证 :=\n    \
           λ (hEq : 变乙 1 = 变乙 0) =>\n      \
             真异假 (同映(荷一旗, hEq))。\n\n\
         // 备注：环加 (变甲 {bt}) (变乙 {bt}) = {bt_e} ≠ {e0}\n\
         律曰 破缺不守恒见证|broken_discrete_noether_witness :\n  \
           (加群公理 环元 环加 环负 {e0}) ∧\n  \
           (离散欧拉 ∧ ((¬ 一步对称) ∧ (¬ (变乙 1 = 变乙 0))))\n  \
         证 :=\n    \
           合立 (加群公理 环元 环加 环负 {e0})\n      \
             (离散欧拉 ∧ ((¬ 一步对称) ∧ (¬ (变乙 1 = 变乙 0))))\n      \
             环成加群\n      \
             (合立 离散欧拉 ((¬ 一步对称) ∧ (¬ (变乙 1 = 变乙 0)))\n        \
               离散欧拉成立\n        \
               (合立 (¬ 一步对称) (¬ (变乙 1 = 变乙 0))\n          \
                 一步对称破缺\n          \
                 诺特荷不守恒))。\n"
    ));
}

