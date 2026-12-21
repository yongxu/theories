//! Replay the author's equality chain with the native bootstrap lemmas.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// In execution order, [0, 1] acts on 点 as (法1 (法0 点)).
pub(super) fn apply(word: &[usize], base: &str) -> String {
    word.iter()
        .fold(String::from(base), |x, i| format!("(法{i} {x})"))
}

/// For p·left·s = p·right·s, instantiate 前提 at p(原) and lift through s
/// in one 同映. Try every cut in the common prefix, including empty matches.
fn forward(
    from: &[usize],
    to: &[usize],
    left: &[usize],
    right: &[usize],
    slots: &[&str],
) -> Option<(String, String)> {
    for cut in 0..=from.len().min(to.len()) {
        if from[..cut] != to[..cut] {
            break;
        }
        let Some(suffix) = from[cut..].strip_prefix(left) else {
            continue;
        };
        if to[cut..].strip_prefix(right) != Some(suffix) {
            continue;
        }
        let mut why = format!("在 {} 处用前提", super::explain(&from[..cut], slots));
        let point = apply(&from[..cut], "原");
        let proof = format!("(前提 {point})");
        if suffix.is_empty() {
            return Some((proof, why));
        }
        let f = apply(suffix, "点");
        let a = apply(left, &point);
        let b = apply(right, &point);
        why.push_str(&format!("，再对两边同施 {}", super::rows(suffix, slots)));
        return Some((
            format!("((@ 同映 1 1) 境 境 (函 ([点 : 境]) {f}) {a} {b} {proof})"),
            why,
        ));
    }
    None
}

fn step(
    n: usize,
    from: &[usize],
    to: &[usize],
    given: Option<(&[usize], &[usize])>,
    slots: &[&str],
) -> Result<(String, String), String> {
    if from == to {
        return Ok((
            format!("((@ 同反 1) 境 {})", apply(from, "原")),
            "展开后相同".into(),
        ));
    }
    let Some((left, right)) = given else {
        return Err(format!(
            "第{n}步展开后两项不同。请核对施法次序，或写明替换所依据的前提。"
        ));
    };
    if let Some(proof) = forward(from, to, left, right, slots) {
        return Ok(proof);
    }
    if let Some((proof, why)) = forward(to, from, left, right, slots) {
        let a = apply(to, "原");
        let b = apply(from, "原");
        return Ok((
            format!("((@ 同对 1) 境 {a} {b} {proof})"),
            format!("{why}，反向读此等式"),
        ));
    }
    Err(format!(
        "第{n}步不能用一次前提推出。请核对前后次序，若改了多处，请补写中项，每步正用或反用前提一次。"
    ))
}

pub(super) fn prove(
    chain: &[Vec<usize>],
    given: Option<(&[usize], &[usize])>,
    slots: &[&str],
) -> Result<(String, String), String> {
    if !(2..=9).contains(&chain.len()) {
        return Err(String::from("等式链须有 2 至 9 项，请写明首尾或分段推导。"));
    }
    if let Some(i) = chain.iter().position(|word| word.len() > 16) {
        return Err(format!("第{}项展开后超过 16 次施法，请缩短。", i + 1));
    }
    if let Some((left, right)) = given {
        if left.len() > 16 || right.len() > 16 {
            return Err(String::from("前提每侧展开后至多施法 16 次，请缩短。"));
        }
    }

    let (mut proof, why) = step(1, &chain[0], &chain[1], given, slots)?;
    let mut reasons = format!("第1步　{why}。");
    let first = apply(&chain[0], "原");
    for i in 2..chain.len() {
        let (next, why) = step(i, &chain[i - 1], &chain[i], given, slots)?;
        reasons.push_str(&format!("\n第{}步　{why}。", i));
        let middle = apply(&chain[i - 1], "原");
        let last = apply(&chain[i], "原");
        proof = format!("((@ 同传 1) 境 {first} {middle} {last} {proof} {next})");
    }
    Ok((proof, reasons))
}

#[cfg(test)]
mod tests {
    use alloc::{string::String, vec, vec::Vec};
    fn prove(chain: &[Vec<usize>], given: Option<(&[usize], &[usize])>) -> Result<String, String> {
        super::prove(chain, given, &["甲", "乙", "丙", "丁", "戊"]).map(|(p, _)| p)
    }

    #[test]
    fn instantiate_then_lift_in_execution_order() {
        let chain = [vec![2, 0, 1, 3, 4], vec![2, 1, 0, 3, 4]];
        assert_eq!(
            prove(&chain, Some((&[0, 1], &[1, 0]))).unwrap(),
            "((@ 同映 1 1) 境 境 (函 ([点 : 境]) (法4 (法3 点))) (法1 (法0 (法2 原))) (法0 (法1 (法2 原))) (前提 (法2 原)))"
        );
    }

    #[test]
    fn keeps_a_round_trip_through_the_identity() {
        let chain = [vec![], vec![0], vec![]];
        assert_eq!(
            prove(&chain, Some((&[0], &[]))).unwrap(),
            "((@ 同传 1) 境 原 (法0 原) 原 ((@ 同对 1) 境 (法0 原) 原 (前提 原)) (前提 原))"
        );
        assert_eq!(prove(&[vec![], vec![]], None).unwrap(), "((@ 同反 1) 境 原)");
    }

    #[test]
    fn checks_every_link_even_when_endpoints_agree() {
        let chain = [vec![], vec![0], vec![0, 0, 0], vec![]];
        let err = prove(&chain, Some((&[0], &[]))).unwrap_err();
        assert!(err.contains("第2步") && err.contains("中项"));
        assert!(prove(&chain, None).unwrap_err().contains("第1步"));
        let changed_suffix = [vec![0, 2, 3], vec![1, 3, 2]];
        assert!(prove(&changed_suffix, Some((&[0], &[1]))).is_err());
    }
}
