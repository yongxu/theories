//! Counterexamples for words of unrestricted endomorphisms, without premises.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

fn stop(step: &[Vec<usize>], word: &[usize]) -> usize {
    word.iter().fold(0, |s, &letter| step[s][letter])
}

/// Words are in execution order, with letters in 0..arity.
pub(super) fn separate(arity: usize, left: &[usize], right: &[usize]) -> Option<Vec<Vec<usize>>> {
    if left == right {
        return None;
    }

    // At most 64 tables. Try constant maps first, then identity and swap.
    if arity <= 3 {
        let mut step = vec![vec![0; arity]; 2];
        for mut code in 0..4usize.pow(arity as u32) {
            for letter in 0..arity {
                let [x, y] = [[0, 0], [1, 1], [0, 1], [1, 0]][code % 4];
                step[0][letter] = x;
                step[1][letter] = y;
                code /= 4;
            }
            if stop(&step, left) != stop(&step, right) {
                return Some(step);
            }
        }
    }

    // State i records the exact prefix of length i. A mismatch or any
    // letter past the end goes to the absorbing sink, including for ε.
    let short = if left.len() <= right.len() { left } else { right };
    let sink = short.len() + 1;
    let mut step = vec![vec![sink; arity]; sink + 1];
    for (i, &letter) in short.iter().enumerate() {
        step[i][letter] = i + 1;
    }
    Some(step)
}

/// Predict the two stops from the expanded words, but make the kernel
/// check the original terms a and b instantiated in this very table.
pub(super) fn exhibit_terms(
    step: &[Vec<usize>],
    left: &[usize],
    right: &[usize],
    index: usize,
    a: &str,
    b: &str,
) -> String {
    let ty = format!("例{index}境");
    let state = |s: usize| format!("例{index}态{s}");
    let x = stop(step, left);
    let y = stop(step, right);
    let mut body = format!("(出 体 透 {ty} {ty}归 (理) () : (型 零)");
    for s in 0..step.len() {
        body.push_str(&format!("\n  (构 {} () : {ty})", state(s)));
    }
    body.push_str(")\n");

    let mut cases = |name: &str, range: &str, result: &dyn Fn(usize) -> String| {
        body.push_str(&format!(
            "(出 用 透 {name} (理) ([原 : {ty}]) : {range} :=
  (析 原 : (函 ([_ : {ty}]) {range})"
        ));
        for s in 0..step.len() {
            body.push_str(&format!("\n    [{} () => {}]", state(s), result(s)));
        }
        body.push_str("))\n");
    };
    for letter in 0..step[0].len() {
        cases(&format!("例{index}术{letter}"), &ty, &|s| {
            state(step[s][letter])
        });
    }

    // The singleton predicate holds at the left stop. An equality would
    // transport 真立 to 空 at the right stop (the bootstrap's 真异假 argument).
    let at_left = format!("例{index}左至");
    cases(&at_left, "理境", &|s| {
        String::from(if s == x { "真" } else { "空" })
    });
    let (x, y) = (state(x), state(y));
    body.push_str(&format!(
        "(出 律 藏 例{index}两止异 (理) () : (非 ((@ 同 1) {ty} {a} {b})) :=
  (函 ([证 : ((@ 同 1) {ty} {x} {y})])
    ((@ 同延 1) {ty} {at_left} {x} {y} 证 真立)))\n"
    ));
    for (side, term, end) in [("左", a, x), ("右", b, y)] {
        body.push_str(&format!(
            "(出 律 藏 {side}止{index} (理) () : ((@ 同 1) {ty} {term} {end}) :=
  ((@ 同反 1) {ty} {end}))\n"
        ));
    }
    body
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tries_two_states_before_recording_prefixes() {
        let step = separate(2, &[0, 1], &[1, 0]).unwrap();
        assert_eq!(step.len(), 2);
        assert_ne!(step[step[0][0]][1], step[step[0][1]][0]);
        // Every endomorphism of a two-element set satisfies f³ = f.
        let step = separate(1, &[0, 0, 0], &[0]).unwrap();
        assert_eq!(step, vec![vec![1], vec![2], vec![2]]);
    }

    #[test]
    fn separates_all_short_binary_words_including_the_empty_word() {
        assert_eq!(separate(0, &[], &[]), None);
        let mut words = vec![vec![]];
        for i in 0..15 {
            for letter in 0..2 {
                let mut w = words[i].clone();
                w.push(letter);
                words.push(w);
            }
        }
        for left in &words {
            for right in &words {
                let result = separate(2, left, right);
                assert_eq!(result.is_none(), left == right);
                if let Some(step) = result {
                    assert!(step.len() <= left.len().min(right.len()) + 2);
                    assert_ne!(stop(&step, left), stop(&step, right));
                }
            }
        }
    }

    #[test]
    fn retains_instantiated_terms_in_all_three_claims() {
        let step = separate(1, &[], &[0]).unwrap();
        let body = exhibit_terms(&step, &[], &[0], 7, "例7态0", "(原术 例7术0 例7态0)");
        assert!(body.contains("(非 ((@ 同 1) 例7境 例7态0 (原术 例7术0 例7态0)))"));
        assert!(body.contains("左止7 (理) () : ((@ 同 1) 例7境 例7态0 例7态0)"));
        assert!(body.contains("右止7 (理) () : ((@ 同 1) 例7境 (原术 例7术0 例7态0) 例7态1)"));
    }
}
