//! Binding order only groups source text. It says nothing about which
//! operation runs first, or whether regrouping preserves the result.
use super::Read;
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};

#[derive(Default)]
pub(super) struct Priority {
    left: BTreeMap<String, bool>,
    // Strict transitive closure, from tighter to looser (at most 12 signs).
    later: BTreeMap<String, BTreeSet<String>>,
}

impl Priority {
    fn before(&self, a: &str, b: &str) -> bool {
        self.later.get(a).is_some_and(|row| row.contains(b))
    }

    pub(super) fn declare(&mut self, a: &str, b: &str, left: bool) -> Read<String> {
        if a == b {
            let side = |l| if l { "左" } else { "右" };
            if let Some(&old) = self.left.get(a) {
                return Err(format!("「{a}」连用时已约定从{}边先合，请勿重订。", side(old)));
            }
            self.left.insert(a.into(), left);
            return Ok(format!("「{a}」连用时，从{}边先合。", side(left)));
        }

        let (first, last) = if left { (a, b) } else { (b, a) };
        if self.before(first, last) {
            return Err(format!("依前文已知「{first}」先于「{last}」合，请勿重订。"));
        }
        if self.before(last, first) {
            return Err(format!("依前文「{last}」先于「{first}」合。反过来约定会成环。"));
        }

        // Every new path passes through first → last exactly once.
        let mut after = self.later.get(last).cloned().unwrap_or_default();
        after.insert(last.into());
        self.later.entry(first.into()).or_default();
        let mut why = format!("「{first}」与「{last}」并用，无论谁在左，都先合「{first}」。");
        for (name, row) in &mut self.later {
            if name == first || row.contains(first) {
                for end in after.difference(row) {
                    if name != first || end != last {
                        let mut via = vec![name.as_str()];
                        if name != first {
                            via.push(first);
                        }
                        via.push(last);
                        if end != last {
                            via.push(end);
                        }
                        why.push_str(&format!(
                            "\n合前约与此约，{}。故「{name}」先于「{end}」合。",
                            via.join(" 先于 ")
                        ));
                    }
                }
                row.extend(after.iter().cloned());
            }
        }
        Ok(why)
    }

    pub(super) fn root(&self, ops: &[&str]) -> Read<usize> {
        // Only the outermost sign needs to be settled here. Signs on opposite
        // sides of it may be unrelated or repeated without an association.
        let mut signs: Vec<(&str, usize, usize)> = Vec::new();
        for (i, &op) in ops.iter().enumerate() {
            if let Some((_, _, last)) = signs.iter_mut().find(|(s, ..)| *s == op) {
                *last = i;
            } else {
                signs.push((op, i, i));
            }
        }
        let mut roots = signs
            .iter()
            .copied()
            .filter(|(a, ..)| !signs.iter().any(|(b, ..)| self.before(a, b)));
        let (a, first, last) = roots.next().ok_or("缺少中缀记号。")?;
        if let Some((b, ..)) = roots.next() {
            return Err(format!(
                "「{a}」与「{b}」尚未约定谁先合。请加括号，或先约定读法。"
            ));
        }
        if first == last {
            return Ok(first);
        }
        match self.left.get(a) {
            Some(true) => Ok(last),
            Some(false) => Ok(first),
            None => Err(format!(
                "「{a}」连用时，尚未约定从左还是从右先合。请加括号，或先约定读法。"
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Priority;

    #[test]
    fn joining_two_chains_orders_both_ends_and_rejects_cycles() {
        let mut p = Priority::default();
        p.declare("a", "b", true).unwrap();
        p.declare("d", "c", false).unwrap();
        p.declare("b", "c", true).unwrap();
        assert_eq!(p.root(&["a", "d"]), Ok(1));
        assert_eq!(p.root(&["d", "a"]), Ok(0));
        assert!(p.declare("c", "b", false).is_err());
        assert!(p.declare("a", "d", true).is_err());
        assert!(p.declare("d", "a", true).unwrap_err().contains("环"));
        assert_eq!(p.root(&["a", "b", "c", "d"]), Ok(3));
    }

    #[test]
    fn only_the_repeated_outer_sign_needs_an_association() {
        for (left, root) in [(true, 4), (false, 0)] {
            let mut p = Priority::default();
            p.declare("乘", "加", true).unwrap();
            assert_eq!(p.root(&["乘", "加", "乘"]), Ok(1));
            let ops = ["加", "乘", "加", "乘", "加"];
            assert!(p.root(&ops).unwrap_err().contains("括号"));
            p.declare("加", "加", left).unwrap();
            assert!(p.declare("加", "加", left).is_err());
            assert!(p.declare("加", "加", !left).is_err());
            assert_eq!(p.root(&ops), Ok(root));
        }
    }

    #[test]
    fn unrelated_signs_may_lie_on_opposite_sides_of_a_common_root() {
        let mut p = Priority::default();
        p.declare("乘", "加", true).unwrap();
        p.declare("除", "加", true).unwrap();
        assert_eq!(p.root(&["乘", "加", "除"]), Ok(1));
        let err = p.root(&["乘", "除"]).unwrap_err();
        assert!(err.contains("乘") && err.contains("除") && err.contains("括号"));
    }
}
