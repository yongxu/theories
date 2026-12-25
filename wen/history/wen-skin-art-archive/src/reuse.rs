//! A maker takes a map. Its result is another map, available by name
//! or as the most recently made map. Keep the actual calls in the program.
use super::{
    expr::name,
    ground::numeral,
    number::{number, LIMIT},
    Read, Scope,
};
use alloc::{format, string::String, vec::Vec};

type Entry = (String, String, String);
const NEED_MAP: &str = "还没有所得之法。请先写「今有增法，重之，得何法？」。";

struct Map {
    sentence: usize,
    gain: usize,
    name: Option<String>,
    handoff: Option<usize>,
}

impl Map {
    fn term(&self) -> String {
        match &self.name {
            Some(n) => format!("数法{n}"),
            None => format!("得法{}", self.sentence),
        }
    }
}

#[derive(Default)]
pub(super) struct Reuse {
    maps: Vec<Map>,
    used_seed: bool,
    // Bare 之 can resume an immediately preceding map, never a number.
    focus: Option<usize>,
}

impl Reuse {
    fn named(&self, n: &str) -> Option<&Map> {
        self.maps.iter().find(|m| m.name.as_deref() == Some(n))
    }

    pub(super) fn occupied(&self, n: &str) -> bool {
        let n = n.strip_suffix('法').unwrap_or(n);
        (self.used_seed && n == "增") || self.named(n).is_some()
    }

    pub(super) fn started(&self) -> bool {
        self.used_seed
    }

    pub(super) fn leave_chapter(&mut self) {
        self.focus = None;
    }

    fn nearby(&self, i: usize) -> Read<()> {
        let at = self.focus.ok_or(NEED_MAP)?;
        if at + 1 != i {
            return Err("「之」所指不明。请紧接得法一句命名，或先写「所得之法，可复用以造法乎？」接回最近造出的数法。".into());
        }
        Ok(())
    }
}

impl Scope {
    pub(super) fn read_reuse(&mut self, s: &str, i: usize) -> Read<Entry> {
        if s == "所得之法，可复用以造法乎？" {
            self.reuse.focus.ok_or(NEED_MAP)?;
            let m = self.reuse.maps.last_mut().ok_or(NEED_MAP)?;
            m.handoff = Some(i);
            self.reuse.focus = Some(i);
            let arg = m.term();
            let maker = "[造 : (箭 (箭 数 数) (箭 数 数))]";
            let native = format!(
                "(出 用 透 承法{i} (理) ({maker}) : (箭 数 数) := (造 {arg}))\n\
                 (出 律 藏 核承法{i} (理) ({maker} [n : 数]) : ((@ 同 1) 数 (承法{i} 造 n) (造 {arg} n)) := ((@ 同反 1) 数 (造 {arg} n)))"
            );
            let detail = format!(
                "第 {} 句所得，取一数，还一数。凡能从数法造出数法的做法，都可以接着用它。",
                m.sentence
            );
            return Ok((native, "可再用".into(), detail));
        }
        if let Some(n) = s.strip_prefix("名之曰").and_then(|n| n.strip_suffix('。')) {
            self.reuse.nearby(i)?;
            let n = n.trim();
            if !name(n)
                || n == "施"
                || n.ends_with('法')
                || self.reuse.occupied(n)
                || self.general_name(n)
                || self.general_name(&format!("{n}法"))
            {
                return Err(format!(
                    "「{n}」与已有名字或写法相冲。请另取未用的名字，末尾不加「法」。"
                ));
            }
            let m = self.reuse.maps.last_mut().ok_or(NEED_MAP)?;
            if let Some(old) = &m.name {
                return Err(format!("此法已名为「{old}」。请在下次得法后再命名。"));
            }
            m.name = Some(n.into());
            self.reuse.focus = Some(i);
            let j = m.sentence;
            return Ok((
                format!("(出 用 透 数法{n} (理) () : (箭 数 数) := 得法{j})"),
                format!("命名　{n}"),
                format!(
                    "「{n}」指第 {j} 句所得的数法，任取自然数 n，{n}(n) = n + {}。",
                    m.gain
                ),
            ));
        }
        let (input, rest) = s
            .strip_prefix("今有")
            .and_then(|s| s.split_once('，'))
            .ok_or("请写「今有增法，重之，得何法？」或「所得之法，可复用以造法乎？」。")?;
        let input = input.trim();
        if let Some(maker) = rest.strip_suffix("之，得何法？") {
            return self.make_map(input, maker.trim(), i);
        }
        let (act, answer) = rest
            .split_once("，得")
            .ok_or("请写「今有三，施之，得几何？」或「今有增法，重之，得何法？」。")?;
        self.apply_map(number(input)?, act.trim(), answer, i)
    }

    fn make_map(&mut self, input: &str, maker: &str, i: usize) -> Read<Entry> {
        let n = input
            .strip_suffix('法')
            .ok_or("请在待用的数法名后加「法」，如「今有增法」。")?
            .trim();
        if self.general_name(&format!("{n}法")) {
            return Err(format!(
                "「{input}」与本篇已有名字相冲，不能径读作数法「{n}」。请另取名。"
            ));
        }
        if self.general_name(n) {
            return Err(format!(
                "「{n}」是已有的造法或记法。这里要给「{maker}」一个数法，如「增」。"
            ));
        }
        if self.reuse.occupied(maker) || maker == "增" {
            return Err(format!("「{maker}」是数法，只能施于数。这里请用能收一法的造法。"));
        }
        let count = self.unary(maker)?.word.len();
        let (arg, gain, handoff, note) = if n == "增" {
            (
                String::from("数继"),
                1,
                None,
                String::from("这里约定「增」为数继，每次加一。"),
            )
        } else {
            let m = self
                .reuse
                .named(n)
                .ok_or_else(|| format!("尚未定义数法「{n}」。请先给所得之法命名。"))?;
            (
                m.term(),
                m.gain,
                m.handoff,
                format!("「{n}」是第 {} 句所得的数法。", m.sentence),
            )
        };
        let gain = count * gain;
        if gain > LIMIT {
            return Err(format!(
                "所得之法每次加 {gain}，超过本页展开上限 {LIMIT}。请减少施行次数。"
            ));
        }
        let call = match handoff {
            Some(j) => format!("(承法{j} (术{maker} 数))"),
            None => format!("(术{maker} 数 {arg})"),
        };
        // 数加 recurses on the first number. The named application, the
        // program (possibly via 承法) and k + n must agree by conversion.
        let k = numeral(gain);
        let native = format!(
            "(出 用 透 得法{i} (理) () : (箭 数 数) := {call})\n\
             (出 律 藏 核得法{i} (理) ([n : 数]) : ((@ 同 1) 数 (得法{i} n) (数加 n {k})) :=
  ((@ 同传 1) 数 (得法{i} n) (数加 {k} n) (数加 n {k})
    ((@ 同反 1) 数 (术{maker} 数 {arg} n)) (加换 {k} n)))"
        );
        self.reuse.used_seed = true;
        self.reuse.focus = Some(i);
        self.reuse.maps.push(Map {
            sentence: i,
            gain,
            name: None,
            handoff: None,
        });
        Ok((
            native,
            format!("得法　加 {gain}"),
            format!("任取自然数 n，{maker}({n})(n) = n + {gain}。\n{note}「{maker}」把「{n}」连用 {count} 次。"),
        ))
    }

    fn apply_map(&mut self, x: usize, act: &str, answer: &str, i: usize) -> Read<Entry> {
        let (arg, gain, label, note) = if act == "增" && !self.general_name(act) {
            self.reuse.used_seed = true;
            (
                String::from("数继"),
                1,
                act,
                String::from("这里约定「增」为数继，每次加一。"),
            )
        } else {
            let m = if act == "施之" {
                self.reuse.nearby(i)?;
                if self.general_name("施") {
                    return Err("「施」已有别义。请给所得数法命名，直接写它的名字。".into());
                }
                self.reuse.maps.last().ok_or(NEED_MAP)?
            } else if self.general_name(act) {
                return Err(format!("「{act}」是造法或记法，不能直接施于数。请先造出数法。"));
            } else {
                self.reuse
                    .named(act)
                    .ok_or_else(|| format!("尚未定义数法「{act}」。可用「施之」指刚刚造出的法。"))?
            };
            (
                m.term(),
                m.gain,
                m.name.as_deref().unwrap_or(act),
                format!("所用的是第 {} 句所得的法。", m.sentence),
            )
        };
        let y = x + gain;
        let trace = format!("{x} ─{label}→ {y}。{note}");
        if y > LIMIT {
            return Err(format!("{trace}本页试算只收到 {LIMIT}，请换小一点的起数。"));
        }
        if answer != "几何？" {
            let expected = number(
                answer
                    .strip_suffix('。')
                    .ok_or("请写明得数或改问「得几何？」。")?,
            )?;
            if expected != y {
                return Err(format!(
                    "{trace}原句说得 {expected}，按定义实得 {y}。请核对法名或改问「得几何？」。"
                ));
            }
        }
        let (input, output) = (numeral(x), numeral(y));
        let native = format!(
            "(出 用 透 所得{i} (理) () : 数 := ({arg} {input}))\n\
             (出 律 藏 核所得{i} (理) () : ((@ 同 1) 数 所得{i} {output}) := ((@ 同反 1) 数 所得{i}))"
        );
        Ok((native, format!("施行　得 {y}"), trace))
    }
}
