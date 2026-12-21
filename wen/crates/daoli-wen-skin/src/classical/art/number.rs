//! Small numerals are a surface/normalization budget. The types of the
//! open laws below range over the entire bootstrap Nat, including zero.
use super::{ground::numeral, Read};
use alloc::{format, string::String};

pub(super) const LIMIT: usize = 32;

pub(super) fn number(text: &str) -> Read<usize> {
    let s = text.trim();
    let digits = ["零", "一", "二", "三", "四", "五", "六", "七", "八", "九"];
    for n in 0..=LIMIT {
        let han = match n {
            0..=9 => String::from(digits[n]),
            _ => format!(
                "{}十{}",
                if n >= 20 { digits[n / 10] } else { "" },
                if n % 10 == 0 { "" } else { digits[n % 10] }
            ),
        };
        if s == han || s == format!("{n}") {
            return Ok(n);
        }
    }
    Err(format!("「{s}」请用零至三十二的正写或 0 至 32 的数字。"))
}

#[derive(Clone, Copy)]
enum Op {
    Add(usize),
    Twice,
}

impl Op {
    fn parse(s: &str) -> Read<Self> {
        let s = s.trim();
        if s == "自加" || matches!(s, "x ↦ x + x" | "x ↦ 2x") {
            return Ok(Self::Twice);
        }
        if let Some(step) = s.strip_prefix("益其").or_else(|| s.strip_prefix("x ↦ x + ")) {
            let k = number(step)?;
            if k <= 8 {
                return Ok(Self::Add(k));
            }
            return Err("每次可加零至八。".into());
        }
        Err(format!(
            "「{s}」的做法还不明。可写「益其一」「自加」或「x ↦ x + 2」。"
        ))
    }

    fn eval(self, x: usize) -> usize {
        match self {
            Self::Add(k) => x + k,
            Self::Twice => x + x,
        }
    }

    fn formula(self) -> String {
        match self {
            Self::Add(k) => format!("x + {k}"),
            Self::Twice => "x + x".into(),
        }
    }

    fn term(self) -> String {
        match self {
            Self::Add(k) => format!("(数加 n {})", numeral(k)),
            Self::Twice => "(数加 n n)".into(),
        }
    }

    fn step(self, name: &str) -> String {
        let (right, proof) = match self {
            Self::Add(_) => (
                format!("(数继 ({name} n))"),
                format!("((@ 同反 1) 数 (数继 ({name} n)))"),
            ),
            Self::Twice => (
                format!("(数继 (数继 ({name} n)))"),
                "((@ 同映 1 1) 数 数 数继 (数加 n (数继 n)) (数继 (数加 n n)) (加继右 n n))".into(),
            ),
        };
        format!(
            "(出 律 藏 步{name} (理) ([n : 数]) : ((@ 同 1) 数 ({name} (数继 n)) {right}) := {proof})\n"
        )
    }
}

pub(super) struct Rule {
    below: Option<(usize, Op)>,
    otherwise: Op,
}

impl Rule {
    pub fn parse(s: &str) -> Read<Self> {
        let (below, other) = if let Some(t) = s.trim().strip_prefix("不足") {
            let (cut, rest) = t.split_once('则').ok_or("请写「不足二则益其二，余则自加」。")?;
            let (low, high) = rest
                .split_once("，余则")
                .ok_or("请写明其余的数怎么办，如「，余则自加」。")?;
            let cut = number(cut)?;
            if !(1..=8).contains(&cut) {
                return Err("分界取一至八。".into());
            }
            (Some((cut, Op::parse(low)?)), high)
        } else {
            (None, s)
        };
        Ok(Self {
            below,
            otherwise: Op::parse(other)?,
        })
    }

    pub fn eval(&self, n: usize) -> usize {
        if let Some((cut, op)) = self.below {
            if n < cut {
                return op.eval(n);
            }
        }
        self.otherwise.eval(n)
    }

    pub fn declare(&self, id: &str, word: &str) -> (String, String) {
        let (body, extra, reading) = if let Some((cut, op)) = self.below {
            let body = format!(
                "(析 (数逾然 {} n) : (函 ([_ : 然否]) 数) [真然 () => {}] [假然 () => {}])",
                numeral(cut),
                self.otherwise.term(),
                op.term()
            );
            (
                body,
                String::new(),
                format!(
                    "x 小于 {cut} 时取 {}，否则取 {}",
                    op.formula(),
                    self.otherwise.formula()
                ),
            )
        } else {
            (
                self.otherwise.term(),
                self.otherwise.step(id),
                self.otherwise.formula(),
            )
        };
        let native = format!("(出 用 透 {id} (理) ([n : 数]) : 数 := {body})\n{extra}");
        (
            native,
            format!("{word}(x)　{reading}。这里的 x 指每次施行此法时交给它的数。"),
        )
    }

    pub fn threshold(&self) -> usize {
        self.below.map_or(0, |t| t.0)
    }
    pub fn tail(&self) -> Self {
        Self {
            below: None,
            otherwise: self.otherwise,
        }
    }
}
