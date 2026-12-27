//! Flow tracking, drift refusal, and carrying/change rewriting for [`Writer`].

use super::*;

/// What a part of a sentence did, in the order in which it is read.
#[derive(Clone, Default)]
pub(super) struct Flow {
    /// The stated things it turned to something else, and what to.
    pub(super) changed: BTreeMap<String, Names>,
    /// Those that it carries unmarked, with the first word that does.
    pub(super) bare: BTreeMap<String, String>,
    /// Those that a `改` of it counts from.
    pub(super) counted: BTreeMap<String, Vec<Count>>,
    /// The whole sentences in it, a longer one after its parts.
    pub(super) holds: Vec<Said>,
    /// Those that it marks, as what they were or as something else.
    pub(super) marked: Names,
    /// Those that it marked last as what they are here: 今年 leads back to this year.
    pub(super) back: Names,
    /// A stretch in it turns these, and nothing after that shows where the stretch ends.
    pub(super) open: Names,
    /// Those that a word in it turned by its definition, with the word.
    pub(super) unseen: BTreeMap<String, String>,
}

/// One `改` that counts from what it turns, or from something else: 数继 今.
#[derive(Clone)]
pub(super) struct Count {
    /// All that it turns, and what to.
    pub(super) turned: Vec<(String, String)>,
    /// All that it counts from.
    pub(super) from: Names,
}

impl Count {
    /// `before` turned the same things to the same, and nothing is left to be counted from: 明年
    /// 无鱼，明年 有获 is about one year however one reads it.
    pub(super) fn says_again(&self, before: &BTreeMap<String, Names>) -> bool {
        let is = |(name, to): &(String, String)| before.get(name).is_some_and(|was| was.iter().eq([to]));
        self.turned.iter().all(is) && self.from.iter().all(|f| self.turned.iter().any(|(name, _)| name == f))
    }
}

impl Flow {
    /// `other` comes after it, and may lead back from what it turned.
    pub(super) fn led_back(&mut self, other: &Flow) {
        self.open.retain(|n| !other.marked.contains(n));
        self.changed.retain(|n, _| !other.back.contains(n));
        self.unseen.retain(|n, _| !other.back.contains(n));
    }

    /// `other` comes after it.
    pub(super) fn add(&mut self, mut other: Flow) {
        self.led_back(&other);
        self.open.append(&mut other.open);
        for mut s in other.holds {
            s.marked.extend(self.marked.iter().cloned());
            self.holds.push(s);
        }
        self.marked.append(&mut other.marked);
        for (name, word) in other.unseen {
            self.unseen.entry(name).or_insert(word);
        }
        // 今年 有获 ∧ 大旱: the second goes with the first, whatever was said before both.
        for (name, word) in other.bare.into_iter().filter(|(n, _)| !self.back.contains(n)) {
            self.bare.entry(name).or_insert(word);
        }
        for (name, by) in other.counted.into_iter().filter(|(n, _)| !self.back.contains(n)) {
            self.counted.entry(name).or_default().extend(by);
        }
        self.back.retain(|n| !other.changed.contains_key(n));
        self.back.append(&mut other.back);
        for (name, to) in other.changed {
            self.changed.entry(name).or_default().extend(to);
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.marked.is_empty() && self.bare.is_empty() && self.holds.is_empty() && self.unseen.is_empty()
    }

    /// It is all said where `name` is turned to `key`, so it is marked. `asked`: what that
    /// was written with, which is spoken of as well by who speaks of `name`.
    pub(super) fn marked_by(&mut self, name: &str, key: &str, same: bool, asked: &Names) {
        self.bare.remove(name);
        self.counted.remove(name);
        self.marked.insert(String::from(name));
        for s in &mut self.holds {
            if !s.of.insert(String::from(name)) {
                s.of.extend(asked.iter().cloned());
            }
        }
        if !same {
            self.back.remove(name);
            self.changed.entry(String::from(name)).or_default().insert(String::from(key));
        } else if !self.changed.contains_key(name) {
            self.back.insert(String::from(name));
        }
    }
}

impl<'a> Writer<'a> {
    /// `after` is read after `before`.
    pub(super) fn follow(&mut self, before: &mut Flow, after: Flow) -> R<()> {
        self.leads_on(before, &after, "前面的话")?;
        before.add(after);
        Ok(())
    }

    /// If a stretch of `before`, which is said by `who`, was turned to something else
    /// (`明年 …`), what `after` carries unmarked, or counts from, could go with either.
    pub(super) fn leads_on(&mut self, before: &Flow, after: &Flow, who: &str) -> R<()> {
        if !self.strict() {
            return Ok(());
        }
        self.no_drift(before.changed.keys(), &after.bare, who)?;
        for (from, counts) in &after.counted {
            if before.changed.contains_key(from) {
                if let Some(count) = counts.iter().find(|c| !c.says_again(&before.changed)) {
                    return self.two(self.counted_again(&count.from, false));
                }
            }
        }
        // 明年无鱼 ∧ 大旱: is the drought still next year's?
        let mut last = None;
        for s in &after.holds {
            let open: Names = before.open.difference(&s.marked).cloned().collect();
            if let Some(turned) = open.iter().next().filter(|_| s.of.is_disjoint(&open)) {
                match s.loose() {
                    true => self.remark(format!("前面把「{turned}」改指别处；其后的「{}」没有说到「{turned}」，不随它改", s.words)),
                    false => last = Some((turned.clone(), s.words.clone())),
                }
            }
        }
        if let Some((turned, words)) = last {
            let how = match who == OF_PHRASE {
                true => String::from("这里就不能用这个句式，请分开写"),
                false => format!("请把前面那一段用括号括起来，或把「{words}」写到它的前面"),
            };
            return self.two(format!(
                "{who}把「{turned}」改指别处，到哪里为止却没有标明；后面的「{words}」没有说到「{turned}」，读者会以为它也在那一段里。{how}"
            ));
        }
        let mut unseen: BTreeMap<(&str, &str), Vec<&str>> = BTreeMap::new();
        for (name, word) in &before.unseen {
            if let Some(later) = after.bare.get(name).filter(|later| *later != word) {
                unseen.entry((word, later)).or_default().push(name);
            }
        }
        for ((word, later), names) in unseen {
            let turned = names.iter().any(|n| self.is_turned(n));
            let names = names.join("、");
            self.remark(match turned {
                true => format!("「{word}」里又把「{names}」改指别处；其后的「{later}」说的仍是这一段所改成的「{names}」"),
                false => format!("「{word}」里已把「{names}」改指别处；其后的「{later}」说的仍是原来的「{names}」"),
            });
        }
        Ok(())
    }

    /// `who` turned `changed`, and then comes what is said in `bare`.
    pub(super) fn no_drift<'n>(&self, changed: impl Iterator<Item = &'n String>, bare: &BTreeMap<String, String>, who: &str) -> R<()> {
        let changed: BTreeSet<&String> = changed.collect();
        let stated = self.carry.stated.iter().map(|s| &s.name).filter(|n| changed.contains(n));
        let unmarked: Vec<(&String, &String)> = stated.filter_map(|n| bare.get_key_value(n)).collect();
        let Some((name, word)) = unmarked.first() else { return Ok(()) };
        let what = if word == name { format!("后面又直说「{name}」") } else { format!("后面的「{word}」也说到「{name}」") };
        let all: Vec<&str> = unmarked.iter().map(|(n, _)| n.as_str()).collect();
        self.two(format!(
            "{who}已把「{name}」改指别处，{what}，却没有标明是改过的还是原来的。\
             若也是改过的，请用括号把它一起括进去，或在它前面照样再改一次；若仍是原来的，{}",
            match self.as_here(&all) {
                Some(mark) => format!("请写「{mark}; …」"),
                None if who == OF_PHRASE => String::from("就不能用这个句式，请分开写"),
                None => String::from(NAME_IT),
            }
        ))
    }

    /// A stated thing, called by its name.
    pub(super) fn stated(&mut self, name: &str, flow: &mut Flow) -> R<GenTerm> {
        let stated = self.carry.find(name).expect("it stands");
        if self.strict() && !self.written_out {
            if self.in_value > 0 {
                self.count_from(name)?;
            } else {
                let unseen = self.phrase().is_some();
                if !unseen && self.is_turned(name) {
                    return self.two(format!(
                        "在已把「{name}」改指别处的一段里，「{name}」是指原来的，还是指改过的？{}", old_or_new(name)
                    ));
                }
                if unseen && !stated.premise {
                    let mut among = self.around_phrase(name);
                    // 某 欠甲: whoever 某 is, it is not 甲.
                    among.retain(|at| !self.beside.contains(at));
                    let (stay, turned) = (self.stay(&[name]), self.is_turned(name));
                    self.no_nearer(name, &among, &|variable| nearer("这个句式", name, variable, turned, &stay))?;
                }
                let word = if unseen { "这个句式" } else { name };
                self.no_chain(word, name)?;
                flow.bare.entry(String::from(name)).or_insert_with(|| String::from(word));
            }
        }
        Ok(self.value(name))
    }

    /// The word `word`, with what it carries put in.
    pub(super) fn carry(&mut self, word: &str, head: GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let given = core::mem::take(&mut self.given);
        let carry = self.carry;
        let Some(carrier) = carry.words.get(word).filter(|_| !self.written_out) else { return Ok(head) };
        let strict = self.strict();
        if strict && self.in_value == 0 {
            let holds = carrier.holds.iter().map(|s| {
                let vars = match s.vars.iter().next_back() {
                    None => BTreeSet::new(),
                    // 丰而饥 己: what the definition says of its parameter, it says here of 己.
                    Some(last) if *last < carrier.own && given.any => given.all.clone(),
                    Some(_) => BTreeSet::from([HIDDEN]),
                };
                Said { vars, inside: true, ..s.clone() }
            });
            let holds: Vec<Said> = holds.collect();
            // If the word itself is left alone, that is seen where the sentence ends.
            if self.left_alone(&carrier.takes.iter().cloned().collect()).is_none() {
                let mut firm = None;
                for s in &holds {
                    if let Some(name) = self.left_alone(&s.of) {
                        match s.loose() {
                            true => self.remark(format!("「{word}」里的「{}」不随「{name}」改", s.words)),
                            false => firm = Some(part_of(word, &s.words, &name)),
                        }
                    }
                }
                if let Some(why) = firm {
                    return self.two(why);
                }
            }
            flow.holds.extend(holds);
            flow.unseen.extend(carrier.turns.iter().map(|n| (n.clone(), String::from(word))));
        }
        let mut args = Vec::with_capacity(carrier.takes.len());
        for name in &carrier.takes {
            if strict && !carry.find(name).is_some_and(|s| s.premise) {
                let among = self.nearer_than(name, &carrier.takes, &given.alone);
                // 有债 speaks of 甲 and of 乙, and the variable could be either.
                let kind = &carry.find(name).expect("it stands").ty;
                let same = |n: &&String| *n == name || !self.is_turned(n) && carry.find(n).is_some_and(|s| s.ty == *kind);
                let all: Vec<&str> = carrier.takes.iter().filter(same).map(String::as_str).collect();
                let (stay, turned) = (self.stay(&all), self.is_turned(name));
                self.no_nearer(name, &among, &|variable| nearer(word, name, variable, turned, &stay))?;
                if self.in_value > 0 {
                    self.count_from(name)?;
                } else {
                    if carrier.of_kind.contains(name) && self.doubtful_turn(name).is_some() {
                        return self.two(counted_from(word, name));
                    }
                    self.no_chain(word, name)?;
                    flow.bare.entry(name.clone()).or_insert_with(|| String::from(word));
                }
            }
            args.push(self.value(name));
        }
        Ok(GenTerm::App { head: Box::new(GenTerm::Word(carrier.name.clone())), args })
    }

    pub(super) fn change(&mut self, what: &[(String, GenTerm)], body: &GenTerm) -> R<(GenTerm, Flow)> {
        let mut turns: Vec<Turn> = Vec::new();
        let mut counts_from = Names::new();
        let by_phrase = self.phrase();
        self.changes += 1;
        for (name, val) in what {
            let Some(stated) = self.carry.find(name) else {
                return self.no(format!("「改」只能改指立着的所设，「{name}」不是；要起一个新名字，请写「置 {name} : 型 为 …; …」"));
            };
            if stated.premise && self.read {
                return self.no(format!("「{name}」是所设的前提，不能改指；只能改所论的东西"));
            }
            if turns.iter().any(|t| t.name == *name) {
                return self.no(format!("「{name}」在同一处改了两次"));
            }
            if has(val, |p| {
                p.is_omitted() || matches!(p, GenTerm::InferCtx(_) | GenTerm::RuleCall { .. } | GenTerm::Change { .. })
            }) {
                return self.no(format!("「改 {name} 为 …」的值要写全，不能含 `_`、省去的型、省境、推法或又一个「改」"));
            }
            if self.strict() && matches!(said_in(val), GenTerm::Ident(n) | GenTerm::Word(n) if n == name) {
                if self.turn_of(name).is_some_and(|i| self.turns[i].turned && self.turns[i].to_any) {
                    return self.two(format!(
                        "在已把「{name}」改指别处的一段里写「改 {name} 为 {name}」（或用了这样的句式）：是说原来的「{name}」，还是说改过的？\
                         若说原来的，请先在外面写「置 旧 : 〈{name} 的型〉 为 {name}; …」，里面写「改 {name} 为 旧; …」；若说改过的，{}",
                        self.stay(&[name])
                    ));
                }
            }
            let mut to_any = self.for_any(val);
            self.in_value += 1;
            let val = self.apart(|w| w.sentence(val));
            self.in_value -= 1;
            let (val, mut speaks_of) = val?;
            speaks_of.vars.retain(|at| *at < self.scope.len());
            let from = core::mem::take(&mut self.from);
            let around_it = self.turn_of(name).map(|i| &self.turns[i]);
            let same = around_it.map_or(val == GenTerm::Ident(name.clone()), |t| t.val == val);
            // To say again what holds here anyway settles nothing that was open.
            let turned = !same || around_it.is_some_and(|t| t.turned);
            if let (true, Some(t)) = (same, around_it) {
                to_any = t.to_any;
            }
            let key = fmt_gen_term(&val);
            let mut around = Around::default();
            free_idents(&val, &BTreeSet::new(), &mut around);
            let around = around.names;
            if self.strict() && !same {
                for (from, unseen) in from {
                    // 明年 counts from 今, and does not say so.
                    if unseen {
                        let mut among = self.around_phrase(&from);
                        // 几 日后: 几 is how many, and not the day from which they are counted.
                        among.retain(|at| !around.contains(&self.scope[*at].now));
                        let stay = self.stay(&[&from]);
                        self.no_nearer(&from, &among, &|variable| nearer_start(name, &from, variable, &stay))?;
                    }
                    counts_from.insert(from);
                }
            }
            let outside = by_phrase.map_or(0, |i| self.frames[i].scope);
            let told = by_phrase.is_none() || self.scope[..outside].iter().any(|l| around.contains(&l.now));
            turns.push(Turn {
                name: name.clone(),
                val,
                key,
                of: self.changes,
                around,
                speaks_of,
                inside: self.scope.len(),
                same,
                turned,
                to_any,
                told,
                touched: false,
            });
        }
        let before = self.turns.len();
        self.turns.append(&mut turns);
        let (done, mut flow) = self.walk(body)?;
        let turns = self.turns.split_off(before);
        // `改 今 为 年; … 改 今 为 年; …`: what is said in the second is said in the first.
        for t in turns.iter().filter(|t| t.same && t.touched) {
            if let Some(i) = self.turn_of(&t.name) {
                self.turns[i].touched = true;
            }
        }
        // 薮中 turns fish, nets and all to beasts; what it says need not speak of every one.
        let real = turns.iter().any(|t| !t.same);
        let works = turns.iter().any(|t| t.touched && !(real && t.same));
        let idle: Vec<&str> =
            turns.iter().filter(|t| !t.touched && (t.told || !works)).map(|t| t.name.as_str()).collect();
        if self.strict() && !idle.is_empty() {
            return self.no(format!(
                "改了「{}」，所改的那段话里却没有一处说到它，改与不改是一回事。若本想一直管到后面，请把后面的话用括号一起括进去",
                idle.join("、")
            ));
        }
        let more: Vec<&str> = turns.iter().filter(|t| !t.touched && !t.same).map(|t| t.name.as_str()).collect();
        if self.strict() && !more.is_empty() {
            self.remark(format!("所用的句式也改了「{}」，这一句没有说到", more.join("、")));
        }
        if by_phrase.is_none() {
            let names: Names = turns.iter().filter(|t| !t.same).map(|t| t.name.clone()).collect();
            self.half_turned(&names, &flow.holds);
        }
        turns.iter().for_each(|t| flow.marked_by(&t.name, &t.key, t.same, &t.speaks_of.asked));
        if !counts_from.is_empty() {
            let turned = turns.iter().filter(|t| !t.same).map(|t| (t.name.clone(), t.key.clone())).collect();
            let count = Count { turned, from: counts_from };
            for from in &count.from {
                flow.counted.entry(from.clone()).or_default().push(count.clone());
            }
        }
        Ok((done, flow))
    }

    /// `邻泽明年 (有鱼 ∧ 水深)`: the fish are next year's, but not said to be in the other marsh.
    pub(super) fn half_turned(&mut self, names: &Names, holds: &[Said]) {
        if !self.strict() {
            return;
        }
        let thing = |n: &&String| self.carry.find(n).is_some_and(|s| s.thing) && holds.iter().any(|s| s.of.contains(*n));
        let things: Vec<&String> = names.iter().filter(thing).collect();
        for s in holds.iter().filter(|s| !s.inside && things.iter().any(|n| s.of.contains(*n))) {
            if let Some(left) = things.iter().find(|n| !s.of.contains(**n)) {
                self.remark(format!("「{}」不随「{left}」改", s.words));
            }
        }
    }

    /// Is `t` from a variable that may be anything of its kind?
    pub(super) fn for_any(&self, t: &GenTerm) -> bool {
        has(t, |p| match p {
            GenTerm::Ident(v) => self.scope.iter().rfind(|l| l.said == *v).is_some_and(|l| l.any),
            _ => false,
        })
    }

    /// The turns of the phrase `frame` in which something stands.
    pub(super) fn turned_around(&self, frame: usize) -> Vec<Turn> {
        self.turns[self.frames[frame].turns..].to_vec()
    }

    /// What was said in blank `at` of the phrase `frame`.
    pub(super) fn blank(&mut self, frame: usize, at: usize, said: &GenTerm) -> R<GenTerm> {
        self.frames[frame].in_blank = true;
        let read = self.walk(said);
        self.frames[frame].in_blank = false;
        let (done, flow) = read?;
        if self.strict() {
            let around = self.turned_around(frame);
            let bracketed = matches!(in_blank(said), GenTerm::Bracketed(_));
            self.frames[frame].pieces.push(Piece { blank: Some(at), said: flow, bracketed, around });
        }
        Ok(done)
    }

    pub(super) fn read_phrase(&mut self, words: &[bool], text: &GenTerm) -> R<(GenTerm, Flow)> {
        let frame = Frame { turns: self.turns.len(), scope: self.scope.len(), in_blank: false, pieces: Vec::new() };
        self.frames.push(frame);
        let read = self.walk(text);
        let Some(frame) = self.frames.pop() else {
            return self.no(String::from("句式携境栈为空，无法结束当前句式"));
        };
        let (body, own) = read?;
        if !self.strict() {
            return Ok((body, own));
        }
        // The pieces as the text has them. The body may put the blanks in another order, or say
        // one of them twice. The phrase's own words are where the pattern has some, as near as
        // can be to where the body has them.
        let mut after = 0;
        let mut pieces: Vec<(usize, &Piece)> = Vec::new();
        for p in &frame.pieces {
            let place = match p.blank {
                Some(at) => {
                    after = at + 1;
                    2 * at + 1
                }
                None => 2 * (0..words.len()).filter(|i| words[*i]).min_by_key(|i| i.abs_diff(after)).unwrap_or(after),
            };
            pieces.push((place, p));
        }
        pieces.sort_by_key(|(place, _)| *place);
        let mut flow = Flow::default();
        for (j, (_, later)) in pieces.iter().enumerate() {
            for (i, (_, earlier)) in pieces[..j].iter().enumerate().filter(|(_, (_, p))| p.blank != later.blank) {
                // 每 〔P〕 ， 则 〔Q〕 turns the year once, for both.
                let shared = earlier.shares(later);
                let mut before = earlier.seen_from(&shared).0;
                for (_, between) in &pieces[i + 1..j] {
                    before.led_back(&between.seen_from(&shared).0);
                }
                let (after, mut counts_from) = later.seen_from(&shared);
                // 〔P〕 则来年 〔Q〕 counts on from P, if P itself is about another year.
                if later.blank.is_none() {
                    counts_from.extend(after.counted.keys().cloned());
                }
                counts_from.retain(|n| before.changed.contains_key(n));
                let who = match (earlier.blank, later.blank) {
                    (None, _) => OF_PHRASE,
                    (_, None) => "填进这个句式的话",
                    _ => "前面的话",
                };
                // Both stand within these: 每 来岁有鱼 ， 则 有获.
                let around = later.around.iter().filter(|t| shared.contains(&t.of)).cloned();
                self.turns.extend(around);
                let done = match counts_from.is_empty() {
                    true => self.leads_on(&before, &after, who),
                    false => self.two(self.counted_again(&counts_from, true)),
                };
                self.turns.truncate(frame.turns);
                done?;
            }
            flow.add(later.seen_from(&BTreeSet::new()).0);
        }
        for of in frame.pieces.iter().flat_map(|p| &p.around).map(|t| t.of).collect::<BTreeSet<usize>>() {
            let within = |p: &&Piece| p.around.iter().any(|t| t.of == of);
            let names = frame.pieces.iter().flat_map(|p| &p.around).filter(|t| t.of == of && !t.same);
            let names: Names = names.map(|t| t.name.clone()).collect();
            let holds: Vec<Said> = frame.pieces.iter().filter(within).flat_map(|p| p.said.holds.iter().cloned()).collect();
            self.half_turned(&names, &holds);
        }
        // What the phrase turns and counts from around the blanks.
        flow.add(Flow { changed: own.changed, counted: own.counted, unseen: own.unseen, ..Flow::default() });
        self.no_amount(text, &body)?;
        Ok((body, flow))
    }

    /// `明年 (在 (3 年后) x)`: three years from now, or from next year?
    pub(super) fn no_amount(&mut self, text: &GenTerm, body: &GenTerm) -> R<()> {
        if self.in_value > 0 || self.is_sentence(text) {
            return Ok(());
        }
        for name in self.carry.grown_from(text) {
            if self.doubtful_turn(&name).is_some() {
                let why = counted_from("这个句式", &name);
                let kind = self.kind(&name)?;
                self.doubt(kind, body.clone(), why);
            }
        }
        Ok(())
    }
}
