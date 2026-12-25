//! Constant difference between the two orders of maps with fixed step sizes.

use alloc::{format, string::String};

fn shift(n: usize, term: &str) -> String {
    format!("{}{term}{}", "(数继 ".repeat(n), ")".repeat(n))
}

fn lift(n: usize, x: &str, y: &str, proof: &str) -> String {
    if n == 0 {
        return String::from(proof);
    }
    let image = shift(n, "t");
    format!("((@ 同映 1 1) 数 数 (函 ([t : 数]) {image}) {x} {y} {proof})")
}

/// First use the inner map's step at k. Then pass each of its da
/// successors through b, preserving the successors already outside b.
fn composed_step(a: &str, b: &str, da: usize, db: usize) -> String {
    let x = format!("({a} k)");
    let start = format!("({b} ({a} (数继 k)))");
    let mut proof = format!(
        "((@ 同映 1 1) 数 数 {b} ({a} (数继 k)) {} (步{a} k))",
        shift(da, &x)
    );
    for i in 0..da {
        let arg = shift(da - i - 1, &x);
        let from = format!("({b} (数继 {arg}))");
        let to = shift(db, &format!("({b} {arg})"));
        let outer = i * db;
        let next = lift(outer, &from, &to, &format!("(步{b} {arg})"));
        proof = format!(
            "((@ 同传 1) 数 {start} {} {} {proof} {next})",
            shift(outer, &from),
            shift(outer, &to)
        );
    }
    proof
}

/// The caller proposes b(a(0)) - a(b(0)). Reflexivity checks that proposal
/// by reduction at zero. Both compositions then take the same da*db steps.
pub(super) fn universal(index: usize, a: &str, b: &str, da: usize, db: usize, gap: i32) -> String {
    let (a, b, da, db) = if gap < 0 { (b, a, db, da) } else { (a, b, da, db) };
    let d = gap.unsigned_abs() as usize;
    let stride = da * db;
    let high = |x: &str| format!("({b} ({a} {x}))");
    let low = |x: &str| format!("({a} ({b} {x}))");
    let goal = |x: &str| format!("((@ 同 1) 数 {} {})", high(x), shift(d, &low(x)));

    // high(S k) = S^stride high(k) = S^stride S^d low(k) = S^d low(S k).
    let high_next = high("(数继 k)");
    let low_next = low("(数继 k)");
    let left = shift(stride, &high("k"));
    let right = shift(stride + d, &low("k"));
    let end = shift(d, &low_next);
    let first = composed_step(a, b, da, db);
    let middle = lift(stride, &high("k"), &shift(d, &low("k")), "ih");
    let last = lift(
        d,
        &low_next,
        &shift(stride, &low("k")),
        &composed_step(b, a, db, da),
    );
    let mut out = format!(
        "(出 律 藏 恒差{index} (理) ([n : 数]) : {} :=
  ((@ 数归 零)
    (函 ([k : 数]) {motive})
    ((@ 同反 1) 数 {})
    (函 ([k : 数] [ih : {motive}])
      ((@ 同传 1) 数 {high_next} {left} {end}
        {first}
        ((@ 同传 1) 数 {left} {right} {end}
          {middle}
          ((@ 同对 1) 数 {end} {right} {last}))))
    n))\n",
        goal("n"),
        high("数零"),
        motive = goal("k")
    );
    if d == 0 {
        return out;
    }

    // Keep the original comparison order. Cancel low(n) on the right of
    // d + low(n) = 0 + low(n), contradicting that d is a successor.
    let (hi, lo) = (high("n"), low("n"));
    let (x, y, equal) = if gap < 0 {
        (&lo, &hi, format!("((@ 同对 1) 数 {lo} {hi} h)"))
    } else {
        (&hi, &lo, String::from("h"))
    };
    let delta = shift(d, "数零");
    let prev = shift(d - 1, "数零");
    let raised = shift(d, &lo);
    out.push_str(&format!(
        "(出 律 藏 恒异{index} (理) ([n : 数]) : (非 ((@ 同 1) 数 {x} {y})) :=
  (函 ([h : ((@ 同 1) 数 {x} {y})])
    (继非零 {prev}
      (加右消 {delta} 数零 {lo}
        ((@ 同传 1) 数 {raised} {hi} {lo}
          ((@ 同对 1) 数 {hi} {raised} (恒差{index} n))
          {equal})))))\n"
    ));
    out
}
