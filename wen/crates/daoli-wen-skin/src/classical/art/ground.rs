//! Closed arithmetic witnesses over the bootstrap's natural numbers.

use alloc::{format, string::String};

/// The caller bounds the input and both results at 32 before emission.
pub(super) fn numeral(n: usize) -> String {
    format!("{}数零{}", "(数继 ".repeat(n), ")".repeat(n))
}

pub(super) fn compare(index: usize, a: &str, b: &str, n: usize, x: usize, y: usize) -> String {
    let n = numeral(n);
    let equation = |p: &str| format!("((@ 同 1) 数 ({b} ({a} {p})) ({a} ({b} {p})))");
    let here = equation(&n);
    if x == y {
        return format!(
            "(出 律 藏 此处同{index} (理) () : {here} := ((@ 同反 1) 数 {}))\n",
            numeral(x)
        );
    }

    // Conversion checks both predicted endpoints against the original terms.
    // An equality would force 数判同 to be true where it reduces to false.
    let (x, y) = (numeral(x), numeral(y));
    let always = format!("(全 ([原 : 数]) {})", equation("原"));
    format!(
        "(出 律 藏 此处异{index} (理) () : (非 {here}) :=
  (函 ([证 : ((@ 同 1) 数 {x} {y})])
    (真异假 ((@ 同对 1) 然否 假然 真然 (同则判真 {x} {y} 证)))))
(出 律 藏 非恒同{index} (理) () : (非 {always}) :=
  (函 ([恒同 : {always}]) (此处异{index} (恒同 {n}))))\n"
    )
}

/// Each map increases the same starting value, independently.
pub(super) fn gains(index: usize, a: &str, b: &str, n: usize) -> String {
    let n = numeral(n);
    let left = format!("(严小 {n} ({a} {n}))");
    let right = format!("(严小 {n} ({b} {n}))");
    format!(
        "(出 律 藏 各有增{index} (理) () : (合 {left} {right}) :=
  (合立 {left} {right}
    (逾然真得逾 (数继 {n}) ({a} {n}) ((@ 同反 1) 然否 真然))
    (逾然真得逾 (数继 {n}) ({b} {n}) ((@ 同反 1) 然否 真然))))\n"
    )
}

#[cfg(test)]
mod tests {
    use super::super::seal::seal;
    use super::*;

    fn page(body: &str) -> String {
        format!(
            "(子 换序
(出 用 透 数法增 (理) ([原 : 数]) : 数 := (数继 原))
(出 用 透 数法倍 (理) ([原 : 数]) : 数 := (数加 原 原))
{body})"
        )
    }

    #[test]
    fn kernel_checks_the_endpoints_even_when_they_still_differ() {
        let compare_at_limit = |y| page(&compare(1, "数法增", "数法倍", 15, 32, y));
        seal(&compare_at_limit(31)).unwrap();
        let err = seal(&compare_at_limit(30)).unwrap_err();
        assert!(err.contains("此处异1"), "{err}");
    }

    #[test]
    fn doubling_zero_does_not_increase_it() {
        let err = seal(&page(&gains(2, "数法增", "数法倍", 0))).unwrap_err();
        assert!(err.contains("各有增2"), "{err}");
    }
}
