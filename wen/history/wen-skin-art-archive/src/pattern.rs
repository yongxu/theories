//! Local sentence patterns. Delimiters split only at the outermost level.
//! The expression reader gets the original slices, in parameter order.
use super::Read;
use alloc::{format, string::String, vec, vec::Vec};

const NAMES: [&str; 3] = ["甲", "乙", "丙"];
pub(super) const SIGNS: &str = "∘▷◁⨟⋆⋄⊙⊗⊕⋅·★◇⊚∗⊳≫≪→←↦↝⨾⟶⁰¹²³⁴⁵⁶⁷⁸⁹′″";

pub(super) struct Pattern {
    pub(super) text: String,
    pub(super) slots: Vec<&'static str>,
    // The first and last literals anchor the whole sentence. Only these
    // two may be empty. order[i] names the slot after literals[i].
    literals: Vec<String>,
    order: Vec<usize>,
}

impl Pattern {
    pub(super) fn parse(s: &str) -> Read<Self> {
        if s.chars().count() > 64 || s.chars().any(char::is_control) {
            return Err("句式至多六十四字，请勿夹入控制字符。".into());
        }
        let s = s.trim_matches([' ', '　']);
        if s.starts_with('若') || s.ends_with("同功") {
            return Err("「若」起首和「同功」结尾已有读法。请改用别的字眼。".into());
        }
        let mut literals = Vec::new();
        let mut order = Vec::new();
        let holes = "请从〔甲〕起依次取一至三个空位，可调换次序，如「〔乙〕承〔甲〕」。";
        for (k, part) in s.split('〔').enumerate() {
            let literal = if k == 0 {
                part
            } else {
                let (name, rest) = part.split_once('〕').ok_or(holes)?;
                let slot = NAMES.iter().position(|&n| n == name).ok_or(holes)?;
                if order.contains(&slot) {
                    return Err(format!("〔{name}〕重复了。句式中每个空位只写一次。"));
                }
                order.push(slot);
                rest
            };
            if literal.contains(['甲', '乙', '丙']) {
                return Err("请把空位写成〔甲〕、〔乙〕或〔丙〕。".into());
            }
            if !literal.chars().all(|c| {
                matches!(c, '一'..='鿿' | ' ' | '　') || c.is_ascii_alphabetic() || SIGNS.contains(c)
            }) {
                return Err("句式请用汉字、英文词或记号如「∘」，勿夹入等号或标点。".into());
            }
            literals.push(String::from(literal.trim()));
        }
        let n = order.len();
        if n == 0 || order.iter().any(|&i| i >= n) {
            return Err(holes.into());
        }
        if literals.iter().all(String::is_empty) || literals[1..n].iter().any(String::is_empty) {
            return Err(
                "请写明句式的用字，空位之间也须用字或记号隔开，如「〔甲〕与〔乙〕可易」。".into(),
            );
        }
        Ok(Self {
            text: s.into(),
            slots: NAMES[..n].to_vec(),
            literals,
            order,
        })
    }

    pub(super) fn captures<'a>(&self, s: &'a str) -> Read<Option<Vec<&'a str>>> {
        let s = s.trim();
        let n = self.order.len();
        let first = &self.literals[0];
        let last = &self.literals[n];
        let end = s.len().saturating_sub(last.len());
        if first.len() >= end || !literal_at(s, 0, first) || !literal_at(s, end, last) {
            return Ok(None);
        }
        let body = s[first.len()..end].trim();
        let outer = outer_positions(body)?;
        let mut args = vec![""; n];
        let mut cuts = Vec::new();
        let mut start = 0;
        // Taking the earliest possible cut leaves every later cut available.
        // Never try combinations, even when the same word occurs many times.
        for (k, word) in self.literals[1..n].iter().enumerate() {
            let Some(&i) = outer
                .iter()
                .find(|&&i| i > start && literal_at(body, i, word) && !body[start..i].trim().is_empty())
            else {
                return Ok(None);
            };
            args[self.order[k]] = body[start..i].trim();
            cuts.push(i);
            start = i + word.len();
        }
        let tail = body[start..].trim();
        if tail.is_empty() {
            return Ok(None);
        }
        args[self.order[n - 1]] = tail;

        // In any other reading, the rightmost changed cut must move right
        // without swallowing the slot before the next (unchanged) cut.
        let mut end = body.len();
        for (&i, word) in cuts.iter().zip(&self.literals[1..n]).rev() {
            if outer.iter().any(|&j| {
                j > i
                    && j + word.len() < end
                    && literal_at(body, j, word)
                    && !body[j + word.len()..end].trim().is_empty()
            }) {
                return Err(format!(
                    "「{}」里的「{word}」有不止一种断法。请用圆括号括起要合读的一法。",
                    self.text
                ));
            }
            end = i;
        }
        Ok(Some(args))
    }
}

pub(super) fn literal_at(s: &str, i: usize, literal: &str) -> bool {
    let Some(rest) = s.get(i..).and_then(|t| t.strip_prefix(literal)) else {
        return false;
    };
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    !(literal.starts_with(word) && s[..i].ends_with(word)
        || literal.ends_with(word) && rest.starts_with(word))
}

pub(super) fn outer_positions(s: &str) -> Read<Vec<usize>> {
    let mut outer = Vec::new();
    let mut depth = 0usize;
    for (i, c) in s.char_indices() {
        match c {
            '(' | '（' => depth += 1,
            ')' | '）' => depth = depth.checked_sub(1).ok_or("多了一个右括号。")?,
            _ if depth == 0 => outer.push(i),
            _ => {}
        }
    }
    if depth != 0 {
        return Err("少了右括号。".into());
    }
    Ok(outer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slots_follow_names_and_keep_whole_terms() {
        let p = Pattern::parse("先倍〔乙〕再过〔甲〕").unwrap();
        assert_eq!(p.slots, ["甲", "乙"]);
        assert_eq!(
            p.captures("先倍复（合(f, 再过), g）再过α").unwrap().unwrap(),
            ["α", "复（合(f, 再过), g）"]
        );
        let p = Pattern::parse("行〔甲〕如一").unwrap();
        assert_eq!(
            p.captures("行 (先东而后西) 如一").unwrap().unwrap(),
            ["(先东而后西)"]
        );
        assert!(p.captures("行 如一").unwrap().is_none());
        assert!(p.captures("行(东如一").is_err());
    }

    #[test]
    fn english_words_cannot_cut_identifiers() {
        let p = Pattern::parse("〔甲〕 commutes with 〔乙〕").unwrap();
        assert_eq!(p.captures("f_1 commutes with g").unwrap().unwrap(), ["f_1", "g"]);
        for s in ["f_commutes with g", "f commutes with2", "f commutes within"] {
            assert!(p.captures(s).unwrap().is_none());
        }
        assert!(Pattern::parse("run 〔甲〕")
            .unwrap()
            .captures("runner")
            .unwrap()
            .is_none());
        assert!(Pattern::parse("〔甲〕 ends")
            .unwrap()
            .captures("friends")
            .unwrap()
            .is_none());
    }

    #[test]
    fn only_complete_outer_splits_count() {
        let p = Pattern::parse("〔甲〕与〔乙〕可易").unwrap();
        assert!(p.captures("东与西与北可易").unwrap_err().contains("括号"));
        assert_eq!(
            p.captures("东与（西与北）可易").unwrap().unwrap(),
            ["东", "（西与北）"]
        );
        let p = Pattern::parse("〔丙〕再〔甲〕再〔乙〕").unwrap();
        assert_eq!(p.captures("东再西再北").unwrap().unwrap(), ["西", "北", "东"]);
        assert!(p.captures("东再西再北再南").is_err());
        assert!(p.captures("东再 再南").unwrap().is_none());
        assert!(Pattern::parse("〔甲〕再再〔乙〕")
            .unwrap()
            .captures("东再再再西")
            .is_err());
    }

    #[test]
    fn malformed_or_reserved_forms_are_not_declarations() {
        for s in [
            "可易",
            "〔甲〕",
            "〔乙〕如一",
            "〔甲〕与〔丙〕",
            "〔甲〕与〔甲〕",
            "〔丁〕如一",
            "〔甲〕 〔乙〕可易",
            "行甲〔乙〕",
            "行〔甲",
            "行〔甲〕〕",
            "若〔甲〕",
            "〔甲〕同功",
            "〔甲〕=〔乙〕",
            "〔甲〕＝〔乙〕",
            "〔甲〕乎？",
            "行〔甲〕。",
            "行\n〔甲〕",
        ] {
            assert!(Pattern::parse(s).is_err(), "{s}");
        }
    }
}
