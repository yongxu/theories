//! Names belong to the whole book, trial pronouns to one chapter. Keep the source
//! of an input, even if two computations happen to return the same numeral.
use super::{
    expr, gap,
    ground::{compare, gains, numeral},
    number::{Rule, LIMIT},
    Read, Scope,
};
use alloc::{format, string::String, vec::Vec};

type Entry = (String, String, String);
const IDS: [&str; 2] = ["数法0", "数法1"];

struct Trial {
    id: usize,
    input: usize,
    word: Vec<usize>,
    output: usize,
}

struct Pair {
    first: Trial,
    reversed: Trial,
    concluded: bool,
}

#[derive(Default)]
enum Focus {
    #[default]
    None,
    One(Trial),
    Both(Pair),
    Closed,
}

pub(super) struct Order {
    names: [String; 2],
    rules: Vec<Rule>,
}

#[derive(Default)]
pub(super) struct Trials {
    focus: Focus,
}

// Do not let equal concrete actions mask a wrong expansion of an old
// word. Check the call at arbitrary maps before specializing to Nat.
fn expansion(scope: &Scope, term: &expr::Expr, word: &[usize], id: usize) -> String {
    let call = term.native(scope, "境", "法", "点");
    let flat = super::proof::apply(word, "点");
    format!(
        "(出 律 藏 核次第{id} (理) ([境 : (型 零)] [法0 : (箭 境 境)] [法1 : (箭 境 境)] [点 : 境]) :
  ((@ 同 1) 境 {call} {flat}) := ((@ 同反 1) 境 {flat}))\n"
    )
}

fn intermediate(id: usize, step: usize, term: &str, result: usize) -> String {
    let n = numeral(result);
    format!("(出 律 藏 核中途{id}步{step} (理) () : ((@ 同 1) 数 {term} {n}) := ((@ 同反 1) 数 {n}))\n")
}

impl Order {
    pub fn begin(s: &str, scope: &Scope) -> Read<(Self, Entry)> {
        let (a, b) = s
            .strip_prefix("有二法焉，一曰")
            .and_then(|s| s.strip_suffix('。'))
            .and_then(|s| s.split_once("，一曰"))
            .ok_or("请写「有二法焉，一曰增，一曰倍。」")?;
        let names = [a.trim(), b.trim()];
        if names[0] == names[1] || names.iter().any(|n| !expr::name(n) || scope.occupied(n)) {
            return Err("二法要各有其名，且不能与本篇已有写法相冲。".into());
        }
        let intro = format!(
            "在自然数（含零）上分别定义「{}」和「{}」。二法的含义取自下两句。",
            names[0], names[1]
        );
        Ok((
            Self {
                names: names.map(String::from),
                rules: Vec::new(),
            },
            (String::new(), "本篇记法".into(), intro),
        ))
    }

    pub fn finish(&self) -> Read<()> {
        if let Some(name) = self.names.get(self.rules.len()) {
            return Err(format!("「{name}」尚未定义，请先写「{name}者，…也。」"));
        }
        Ok(())
    }

    pub(super) fn uses(&self, name: &str) -> bool {
        self.names.iter().any(|n| n == name)
    }

    pub(super) fn captures(&self, sign: &str) -> bool {
        self.names.iter().any(|n| n.contains(sign))
    }

    pub(super) fn complete(&self) -> bool {
        self.rules.len() == self.names.len()
    }

    pub(super) fn define(&mut self, s: &str) -> Read<Entry> {
        let names = self.names.each_ref().map(String::as_str);
        let k = self.rules.len();
        let body = s
            .strip_suffix("也。")
            .and_then(|s| s.split_once("者，"))
            .filter(|(n, _)| n.trim() == names[k])
            .map(|(_, body)| body)
            .ok_or_else(|| format!("请按列名先后写「{}者，…也。」", names[k]))?;
        let rule = Rule::parse(body)?;
        let (native, detail) = rule.declare(IDS[k], names[k]);
        self.rules.push(rule);
        Ok((native, "立法".into(), detail))
    }
}

impl Trials {
    // After a trial, only its continuations or a new trial belong to
    // this discourse. Another chapter starts with no antecedent.
    pub(super) fn accepts(&self, s: &str) -> bool {
        !matches!(self.focus, Focus::None)
            || ["今有", "故", "易其次", "以其所得", "取前者所得", "取后者所得"]
                .iter()
                .any(|t| s.starts_with(t))
            || s == "凡数，其序皆不可易乎？"
    }

    pub(super) fn read(&mut self, scope: &Scope, order: &Order, s: &str, i: usize) -> Read<Entry> {
        let names = order.names.each_ref().map(String::as_str);
        if s.ends_with("得何法？") {
            return Err(format!("本稿还不能给这组数法经造法所得的结果另行命名。若只想试算，可写「今有一，{}，得几何？」。",names[0]));
        }
        if matches!(self.focus, Focus::Closed) && !s.starts_with("今有") {
            return Err("已问过所有起点，原例和另举的数不能混指。请用「今有…」重新点明从何处起。".into());
        }
        if s.starts_with('故') || s == "凡数，其序皆不可易乎？" {
            let Focus::Both(pair) = &mut self.focus else {
                return Err("还没有可比的两路。在一次「今有…」之后写「易其次，得几何？」。".into());
            };
            if s.starts_with('故') {
                return pair.conclude(&order.rules, names, i, s);
            }
            let judgment = pair.general(&order.rules, names, i)?;
            self.focus = Focus::Closed;
            return Ok(judgment);
        }
        let (body, expected) = if let Some(q) = s.strip_suffix("，得几何？") {
            (q, None)
        } else {
            let (body, n) = s
                .strip_suffix('。')
                .and_then(|s| s.rsplit_once("，得"))
                .ok_or("请写出得数，或以「，得几何？」发问。")?;
            (body, Some(super::number::number(n)?))
        };
        let mut checks = String::new();
        let focus = core::mem::take(&mut self.focus);
        let (input, base, word, native, antecedent, first) = if body == "易其次" {
            let prev = match focus {
                Focus::One(t) => t,
                Focus::Both(_) => {
                    return Err("已有两路，「其」可指其中任一路。请用「今有…」明写要换的那一路。".into())
                }
                Focus::None | Focus::Closed => {
                    return Err("「其」还没有所指。请先写「今有三，先增而后倍，得几何？」。".into())
                }
            };
            if prev.word.len() != 2 || prev.word[0] == prev.word[1] {
                return Err("要交换哪两法？上句展开后须恰为二法各一次。请明写要比较的两步。".into());
            }
            let mut path = prev.word.clone();
            path.reverse();
            let base = format!("所从{}", prev.id);
            let native = format!("({} ({} 所从{i}))", IDS[path[1]], IDS[path[0]]);
            let note = format!(
                "「其」指第 {} 句的两步。仍从 {} 起，不从所得的 {} 接着算。",
                prev.id, prev.input, prev.output
            );
            (prev.input, base, path, native, note, Some(prev))
        } else {
            let (source, term) = body
                .split_once('，')
                .ok_or("请先说明从哪个数起，再写施行的法。")?;
            let (input, base, note) = if let Some(n) = source.strip_prefix("今有") {
                let n = super::number::number(n)?;
                (n, numeral(n), String::new())
            } else {
                let t = match (source, &focus) {
                    ("以其所得", Focus::One(t)) => t,
                    ("取前者所得", Focus::Both(pair)) => &pair.first,
                    ("取后者所得", Focus::Both(pair)) => &pair.reversed,
                    ("以其所得", Focus::Both(pair)) => {
                        return Err(format!(
                            "有两个所得。请写「取前者所得」（{}）或「取后者所得」（{}）。",
                            pair.first.output, pair.reversed.output
                        ))
                    }
                    _ => return Err("找不到相应的起点。请用「今有三」或指明先前哪一路的所得。".into()),
                };
                (
                    t.output,
                    format!("所得{}", t.id),
                    format!("从第 {} 句的所得 {} 继续。", t.id, t.output),
                )
            };
            let mut note = note;
            let expr = scope.read_with_cuts(term, &names, &mut note)?;
            let note = String::from(note.trim_start());
            let word = expr.word(scope)?;
            checks.push_str(&expansion(scope, &expr, &word, i));
            let native = expr.native(scope, "数", "数法", &format!("所从{i}"));
            (input, base, word, native, note, None)
        };
        let mut output = input;
        let mut trace = format!("{input}");
        let mut prefix = format!("所从{i}");
        for (pos, &which) in word.iter().enumerate() {
            output = order.rules[which].eval(output);
            trace.push_str(&format!(" ─{}→ {output}", names[which]));
            if output > LIMIT {
                return Err(format!("{trace}。本页逐步复算只收到 {LIMIT}，请换小一点的起数。"));
            }
            if pos + 1 < word.len() {
                prefix = format!("({} {prefix})", IDS[which]);
                checks.push_str(&intermediate(i, pos + 1, &prefix, output));
            }
        }
        if let Some(n) = expected {
            if n != output {
                return Err(format!("{trace}。原句说得 {n}，按定义实得 {output}。{antecedent}请核对次序或改问「得几何？」。"));
            }
        }
        let v = numeral(output);
        let mut declarations = format!(
            "(出 用 透 所从{i} (理) () : 数 := {base})\n{checks}\
            (出 用 透 所得{i} (理) () : 数 := {native})\n\
            (出 律 藏 核所得{i} (理) () : ((@ 同 1) 数 所得{i} {v}) := ((@ 同反 1) 数 {v}))\n"
        );
        let trial = Trial {
            id: i,
            input,
            word,
            output,
        };
        let label = if let Some(t) = first {
            declarations.push_str(&compare(
                i,
                IDS[t.word[0]],
                IDS[t.word[1]],
                input,
                t.output,
                output,
            ));
            self.focus = Focus::Both(Pair {
                first: t,
                reversed: trial,
                concluded: false,
            });
            "易其次"
        } else {
            self.focus = Focus::One(trial);
            "施行"
        };
        if !antecedent.is_empty() {
            trace.push_str(&format!("\n{antecedent}"))
        }
        Ok((declarations, format!("{label}　得 {output}"), trace))
    }
}

impl Pair {
    fn conclude(&mut self, rules: &[Rule], names: [&str; 2], i: usize, s: &str) -> Read<Entry> {
        if self.concluded {
            return Err("这两路已有结语，请另取起点或追问「凡数，其序皆不可易乎？」。".into());
        }
        let n = self.first.input;
        let (x, y) = (self.first.output, self.reversed.output);
        let (different,growth) = match s {
            "故二法虽同有所增，其序不可易也。"=>(true,true),
            "故于此数，其序不可易也。"=>(true,false),
            "故于此数，其序可易也。"=>(false,false),
            _=>return Err("请写明范围，如「故于此数，其序不可易也。」若想问所有起点，写「凡数，其序皆不可易乎？」。".into()),
        };
        if different != (x != y) {
            return Err(format!(
                "两路从 {n} 分别到 {x} 和 {y}。请把「于此数」的判断改为「{}」。",
                if x == y { "其序可易" } else { "其序不可易" }
            ));
        }
        let mut native = String::new();
        let mut detail = String::new();
        if growth {
            for k in 0..2 {
                if rules[k].eval(n) <= n {
                    return Err(format!("从 {n} 单施「{}」仍得 {n}，不能说都增。若只比较两路，写「故于此数，其序不可易也。」",names[k]));
                }
            }
            native.push_str(&gains(i, IDS[0], IDS[1], n));
            detail = format!(
                "各自从 {n} 起，{}得 {}，{}得 {}，都比 {n} 大。\n",
                names[0],
                rules[0].eval(n),
                names[1],
                rules[1].eval(n)
            );
        }
        let a = IDS[self.first.word[0]];
        let b = IDS[self.first.word[1]];
        let at = format!("所从{}", self.first.id);
        let same = format!("((@ 同 1) 数 ({b} ({a} {at})) ({a} ({b} {at})))");
        let (ty, proof, title) = if different {
            detail.push_str(&format!(
                "从 {n} 出发，两路得 {x} 和 {y}。一个反例就能推翻「处处同功」。是否处处不同，还须另证。"
            ));
            (format!("(非 {same})"), "此处异", "此处不可易")
        } else {
            detail.push_str(&format!(
                "从 {n} 出发，两路同得 {x}。此例无法断定换个起点也相同。"
            ));
            (same, "此处同", "此处可易")
        };
        let proof = format!("{proof}{}", self.reversed.id);
        let (statement, evidence) = if growth {
            let grow = format!("(合 (严小 {at} (数法0 {at})) (严小 {at} (数法1 {at})))");
            (
                format!("(合 {grow} {ty})"),
                format!("(合立 {grow} {ty} 各有增{i} {proof})"),
            )
        } else {
            (ty, proof)
        };
        native.push_str(&format!("(出 律 藏 结语{i} (理) () : {statement} := {evidence})"));
        self.concluded = true;
        Ok((native, title.into(), detail))
    }

    // A counterexample suffices to refute pointwise inequality. Otherwise
    // split off a finite prefix and PROVE the rest, never extrapolate it.
    fn general(&self, rules: &[Rule], names: [&str; 2], i: usize) -> Read<Entry> {
        let (p, q) = (self.first.word[0], self.first.word[1]);
        let (a, b) = (IDS[p], IDS[q]);
        let (f, g) = (&rules[p], &rules[q]);
        let cut = f.threshold().max(g.threshold());
        let eq = |n: &str| format!("((@ 同 1) 数 ({b} ({a} {n})) ({a} ({b} {n})))");
        let both = |n| (g.eval(f.eval(n)), f.eval(g.eval(n)));
        // Prefer a positive example when one exists in this prefix.
        for n in (1..=cut.max(1)).chain(core::iter::once(0)) {
            let (x, y) = both(n);
            if x == y {
                let mut native = compare(i, a, b, n, x, y);
                let input = numeral(n);
                native.push_str(&intermediate(i, 1, &format!("({a} {input})"), f.eval(n)));
                native.push_str(&intermediate(i, 2, &format!("({b} {input})"), g.eval(n)));
                let all = format!("(全 ([k : 数]) (非 {}))", eq("k"));
                native.push_str(&format!(
                    "(出 律 藏 非恒异{i} (理) () : (非 {all}) := (函 ([h : {all}]) ((h {}) 此处同{i})))",
                    numeral(n)
                ));
                return Ok((
                    native,
                    format!("有反例　从 {n} 起同得 {x}"),
                    format!(
                        "{n} ─{}→ {} ─{}→ {x}\n{n} ─{}→ {} ─{}→ {y}\n这一例就推翻了「从哪里起都不同」。",
                        names[p],
                        f.eval(n),
                        names[q],
                        names[q],
                        g.eval(n),
                        names[p]
                    ),
                ));
            }
        }

        let (x, y) = both(cut);
        let delta = x as i32 - y as i32;
        let (ft, gt) = (f.tail(), g.tail());
        let stride = |t: &Rule| t.eval(1) - t.eval(0);
        let (da, db) = (stride(&ft), stride(&gt));
        let mut native = String::new();
        if cut == 0 {
            native.push_str(&gap::universal(i, a, b, da, db, delta));
        } else {
            // Neither operation decreases its input. At S^cut n, each guard
            // reduces by conversion, including the guard on the SECOND map.
            // The unrestricted tail maps therefore apply at every such n.
            let u = format!("余甲{i}");
            let v = format!("余乙{i}");
            native.push_str(&ft.declare(&u, names[p]).0);
            native.push_str(&gt.declare(&v, names[q]).0);
            let key = 100 * i;
            native.push_str(&gap::universal(key, &u, &v, da, db, delta));
            let shift = |s: &str, k| format!("{}{s}{}", "(数继 ".repeat(k), ")".repeat(k));
            let mut next = format!("(恒异{key} {})", shift("m", cut));
            // Each term has type ∀ n, original orders disagree at S^k n.
            for k in (0..cut).rev() {
                let (l, r) = both(k);
                let id = key + k + 1;
                native.push_str(&compare(id, a, b, k, l, r));
                let goal = |n| format!("(非 {})", eq(&shift(n, k)));
                let claim = if k == 0 {
                    format!("恒异{i}")
                } else {
                    format!("后段异{id}")
                };
                native.push_str(&format!(
                    "(出 律 藏 {claim} (理) ([n : 数]) : {} :=
  (析 n : (函 ([t : 数]) {})
    [数零 () => 此处异{id}]
    [数继 (m _) => {next}]))\n",
                    goal("n"),
                    goal("t")
                ));
                next = format!("({claim} m)");
            }
        }
        let higher = if delta > 0 { "前路" } else { "后路" };
        let prefix = if cut == 0 {
            String::new()
        } else {
            format!("小于 {cut} 的各个起数分别核过。每一步所得都不小于该步的输入，从 {cut} 起，两步都不会落入「不足」分支。\n")
        };
        let detail = format!("{prefix}从 {cut} 起，前路得 {x}，后路得 {y}。每把起数加一，两路所得都增加 {}。故自 {cut} 起，{higher}恒多 {}。",da*db,delta.unsigned_abs());
        Ok((native, "任取自然数，两序皆异".into(), detail))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{check, seal::seal};
    #[test]
    fn swapping_two_equal_maps_is_not_an_excuse_to_misread_the_source() {
        let p =
            check("有二法焉，一曰甲，一曰乙。甲者，益其一也。乙者，益其一也。今有零，先甲而后乙，得二。")
                .unwrap();
        let changed = p.chinese.replacen("(法1 (法0 点))", "(法0 (法1 点))", 1);
        assert!(seal(&changed).unwrap_err().contains("核次第4"));
        let changed = p
            .chinese
            .replace("(数法0 所从4) (数继 数零)", "(数法0 所从4) 数零");
        assert!(seal(&changed).unwrap_err().contains("核中途4步1"));
    }
}
