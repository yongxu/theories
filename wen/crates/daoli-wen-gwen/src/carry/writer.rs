//! [`Writer`] state, lexical scope/turn bookkeeping, and `GenTerm` traversal.

use super::super::notation::GenPat;
use super::*;

impl<'a> Writer<'a> {
    pub(super) fn new(session: &'a GeneralSession, prior: &'a [DeclAst], pos: usize) -> Self {
        Self {
            session,
            prior,
            carry: &session.carry,
            pos,
            read: true,
            settle: false,
            depth: 0,
            written_out: false,
            quiet: 0,
            in_value: 0,
            scope: Vec::new(),
            bound: 0,
            given: Given::default(),
            beside: Vec::new(),
            turns: Vec::new(),
            changes: 0,
            frames: Vec::new(),
            spoken: Spoken::default(),
            from: BTreeMap::new(),
            looks: false,
            put_in: false,
            remarks: Vec::new(),
            doubts: Vec::new(),
            doubted: BTreeSet::new(),
            ask: false,
            questions: Vec::new(),
        }
    }

    pub(super) fn no<T>(&self, msg: String) -> R<T> {
        Err(GeneralError::new(CARRY, self.pos, msg))
    }

    pub(super) fn two<T>(&self, msg: String) -> R<T> {
        Err(two(self.pos, &msg))
    }

    pub(super) fn strict(&self) -> bool {
        self.read && self.quiet == 0
    }

    pub(super) fn remark(&mut self, what: String) {
        if !self.remarks.contains(&what) {
            self.remarks.push(what);
        }
    }

    /// The phrase that says what is being read, if its reader does not.
    pub(super) fn phrase(&self) -> Option<usize> {
        self.frames.iter().position(|f| !f.in_blank)
    }

    /// One sentence, or one type of a variable: something read by itself.
    pub(super) fn sentence(&mut self, t: &GenTerm) -> R<GenTerm> {
        Ok(self.walk(t)?.0)
    }

    /// Do `read`, and tell apart what it speaks of.
    pub(super) fn apart<T>(&mut self, read: impl FnOnce(&mut Self) -> R<T>) -> R<(T, Spoken)> {
        let before = core::mem::take(&mut self.spoken);
        let done = read(self);
        Ok((done?, core::mem::replace(&mut self.spoken, before)))
    }

    pub(super) fn params(&mut self, params: &[GenBinder]) -> R<Vec<GenBinder>> {
        params.iter().map(|b| Ok(self.binder(b)?.0)).collect()
    }

    /// `(h : 明年 有鱼)` stands in brackets of its own: nothing after it is read as part of it.
    /// Only a stretch around it is around the sentences in it, too.
    pub(super) fn binder(&mut self, b: &GenBinder) -> R<(GenBinder, Vec<Said>)> {
        let before: Vec<usize> = self.frames.iter().map(|f| f.pieces.len()).collect();
        let (ty, flow) = self.walk(&b.ty)?;
        for (frame, from) in self.frames.iter_mut().zip(before).filter(|(f, _)| !f.in_blank) {
            for p in frame.pieces[from..].iter_mut().filter(|p| p.blank.is_none()) {
                p.said = Flow { holds: core::mem::take(&mut p.said.holds), ..Flow::default() };
            }
        }
        let name = self.bind(&b.name, written_type(&ty), b.origin == BinderOrigin::FromSlot)?;
        // Nobody expects a proof to be spoken of again.
        let is_proof = self.is_sentence(&b.ty);
        self.scope.last_mut().expect("bound just now").used = is_proof || b.ty.is_omitted();
        Ok((GenBinder { name, ty, implicit: b.implicit, instance: b.instance, origin: b.origin }, flow.holds))
    }

    pub(super) fn bind(&mut self, name: &str, key: Option<String>, from_slot: bool) -> R<String> {
        if let Some(stated) = self.carry.find(name) {
            let how = match stated.premise || !self.read {
                true => String::from("请换一个名字"),
                false => format!("请换一个名字；若要改说别的，写「改 {name} 为 …; …」"),
            };
            return self.no(format!("「{name}」是所设的名字，在本篇里不能再作变量名；{how}"));
        }
        if self.strict() && self.carry.words.contains_key(name) {
            return self.no(format!("「{name}」是本篇承了所设的词，不能再作变量名；请换一个名字"));
        }
        let mut now = String::from(name);
        let mut k = 0u32;
        while name != "_"
            && !name.is_empty()
            && (self.turns.iter().any(|t| t.around.contains(&now))
                || self.scope.iter().any(|l| l.now == now))
        {
            // No author can write such a name.
            now = format!("{name}#{k}");
            k += 1;
        }
        self.scope.push(Local {
            number: self.bound,
            said: String::from(name),
            now: now.clone(),
            key,
            rests_on: Names::new(),
            stands_for: None,
            value: None,
            any: true,
            of_phrase: !from_slot && self.phrase().is_some(),
            used: true,
        });
        self.bound += 1;
        Ok(now)
    }

    /// How to write that `names` are to stay what they are here, if that can be written.
    pub(super) fn as_here(&self, names: &[&str]) -> Option<String> {
        let mut to = Vec::new();
        for name in names {
            to.push(match self.turn_of(name).map(|i| &self.turns[i]).filter(|t| t.turned) {
                None => String::from(*name),
                // Only what a variable of the author's says can be written again in here.
                Some(t) if t.speaks_of.asked.is_empty() && t.speaks_of.vars.iter().all(|at| self.nameable(*at)) => {
                    fmt_gen_term(&t.val)
                }
                Some(_) => return None,
            });
        }
        Some(format!("改 {} 为 {}", names.join("、"), to.join("、")))
    }

    pub(super) fn stay(&self, names: &[&str]) -> String {
        self.as_here(names).map_or_else(
            || String::from("请把这一段里的整句话立成一个定义，在这里用那个词"),
            |mark| format!("请写「{mark}; …」"),
        )
    }

    pub(super) fn nameable(&self, at: usize) -> bool {
        self.scope.get(at).is_some_and(|l| !l.of_phrase && l.said == l.now)
    }

    /// `own`: the phrase at hand has both, what was turned before and the 改 that counts again.
    pub(super) fn counted_again(&self, from: &Names, own: bool) -> String {
        let all = self.carry.stated.iter().map(|s| s.name.as_str()).filter(|n| from.contains(*n));
        let all: Vec<&str> = all.collect();
        let from = all.join("、");
        let how = match self.as_here(&all) {
            _ if own => String::from("第二次改是这个句式自带的，这里就不能用它，请分开写"),
            Some(mark) => format!(
                "若从原来的算，请在后面那句的外面写「{mark}; …」，用了自带「改」的句式也一样；\
                 若接着算，请写「{mark}; 改 {from} 为 〈从「{from}」算起的全值〉; …」"
            ),
            None => format!("{NAME_IT}，后面的就从原来的算；若本要接着前面的算，再把后面的值写全"),
        };
        format!("前面的话已把「{from}」改指别处，后面又从「{from}」算起再改一次：是接着前面改过的算，还是从原来的算？{how}")
    }

    pub(super) fn turn_of(&self, name: &str) -> Option<usize> {
        self.turns.iter().rposition(|t| t.name == name)
    }

    /// Is `name` here not what was stated?
    pub(super) fn is_turned(&self, name: &str) -> bool {
        self.turn_of(name).is_some_and(|i| self.turns[i].turned)
    }

    /// The turn that `name` takes here, if a reader could be in doubt where it leads from.
    pub(super) fn doubtful_turn(&self, name: &str) -> Option<&Turn> {
        self.turn_of(name).map(|i| &self.turns[i]).filter(|t| t.turned && !t.to_any)
    }

    /// What `name` stands for here.
    pub(super) fn value(&mut self, name: &str) -> GenTerm {
        self.spoken.asked.insert(String::from(name));
        match self.turn_of(name) {
            Some(i) => {
                self.put_in |= self.turns[i].turned;
                self.turns[i].touched = true;
                // What the value itself was asked for is not asked for here: see `reaches`. Nor
                // does 有鱼 speak of the 隔 that 年年 turned 今 to.
                let mut of = Spoken { asked: Names::new(), ..self.turns[i].speaks_of.clone() };
                if self.in_value == 0 {
                    of.vars.clear();
                }
                self.spoken.add(&of);
                self.turns[i].val.clone()
            }
            None => {
                self.spoken.used.insert(String::from(name));
                self.spoken.behind.insert(String::from(name));
                GenTerm::Ident(String::from(name))
            }
        }
    }

    /// `改 甲 为 乙; 改 乙 为 丙; 欠 甲`: is 甲 now 乙 as it was, or 丙?
    pub(super) fn no_chain(&self, word: &str, name: &str) -> R<()> {
        let Some(i) = self.turn_of(name) else { return Ok(()) };
        let t = &self.turns[i];
        let further = |l: &&Turn| !l.same && l.of != t.of && t.speaks_of.asked.contains(&l.name);
        let Some(later) = self.turns[i + 1..].iter().find(further) else { return Ok(()) };
        self.two(format!(
            "「{word}」说到「{name}」，外面已把「{name}」改成「{0}」，里面又把「{1}」改指别处：「{name}」里的「{1}」是原来的，还是改过的？\
             若是原来的，请在外面写「置 旧 : 〈{name} 的型〉 为 {0}; 改 {name} 为 旧; …」；若两处同时改，请写进同一个「改」",
            t.key, later.name
        ))
    }

    /// The value at hand counts from `name`: 明年 := 改 今 为 数继 今.
    pub(super) fn count_from(&mut self, name: &str) -> R<()> {
        if self.doubtful_turn(name).is_some() {
            return self.two(format!(
                "在已把「{name}」改指别处的一段里，又从「{name}」算起再改一次：是从原来的算，还是从改过的算？\
                 请先把里面那句立成一个定义，或只改一次，把值写全"
            ));
        }
        let unseen = self.phrase().is_some();
        *self.from.entry(String::from(name)).or_insert(true) &= unseen;
        Ok(())
    }

    /// The type of the stated `name`, as it is here.
    pub(super) fn kind(&mut self, name: &str) -> R<GenTerm> {
        let stated = self.carry.find(name).expect("it stands");
        if !stated.needs.iter().any(|n| self.turn_of(n).is_some()) {
            return Ok(stated.ty.clone());
        }
        let touched: Vec<bool> = self.turns.iter().map(|t| t.touched).collect();
        // A question that waits for its place is not about this.
        let waiting = core::mem::take(&mut self.questions);
        self.written_out = true;
        let kind = self.apart(|w| w.quietly(&stated.ty));
        self.written_out = false;
        self.questions = waiting;
        self.turns.iter_mut().zip(touched).for_each(|(t, was)| t.touched = was);
        Ok(kind?.0)
    }

    /// `∀ (年 : 数), 有鱼`: a reader takes 有鱼 to be about the 年 just named. If the types are
    /// not written alike, what they are is settled once the statement is lowered.
    pub(super) fn no_nearer(&mut self, stated: &str, among: &[usize], why: &dyn Fn(&Local) -> String) -> R<()> {
        for &at in among {
            let l = &self.scope[at];
            // 置 荒 为 明年 无鱼: that names what was said, and is nothing that 大旱 could be about.
            if l.said == "_" || l.said.is_empty() || l.value.as_ref().is_some_and(|(_, sentence)| *sentence) {
                continue;
            }
            // 置 旧 : 数 为 今: whichever of the two a reader takes, it is the same.
            if let Some(root) = &l.stands_for {
                let now = self.turn_of(stated).map(|i| &self.turns[i].val);
                if now.map_or(stated == root, |v| matches!(v, GenTerm::Ident(v) if v == root)) {
                    continue;
                }
            }
            let kind = self.kind(stated)?;
            let key = fmt_gen_term(&kind);
            let l = &self.scope[at];
            let why = why(l);
            if l.key.as_ref() == Some(&key) {
                return self.two(why);
            }
            let (var, number) = (GenTerm::Ident(l.now.clone()), l.number);
            if self.doubted.insert((number, key)) {
                self.doubt(kind, var, why);
            }
        }
        Ok(())
    }

    /// If `what` is of the kind `kind`, the text is refused, and this is `why`.
    pub(super) fn doubt(&mut self, kind: GenTerm, what: GenTerm, why: String) {
        if self.ask {
            self.questions.push(GenTerm::Let {
                name: format!("{ASK}{}", self.doubts.len()),
                ty: Box::new(kind),
                val: Box::new(what),
                body: Box::new(GenTerm::Omitted),
                origin: BinderOrigin::Own,
            });
        }
        self.doubts.push(why);
    }

    /// The variables between who uses a phrase and what `name`, of which the phrase speaks,
    /// stands for there. The phrase's own are not in its reader's way, nor does its reader see
    /// what it says of `name` itself.
    pub(super) fn around_phrase(&self, name: &str) -> Vec<usize> {
        let Some(phrase) = self.phrase().map(|i| &self.frames[i]) else { return Vec::new() };
        let turned = self.turns[..phrase.turns].iter().rfind(|t| t.name == name);
        (turned.map_or(0, |t| t.inside)..phrase.scope).collect()
    }

    /// The variables that a reader could take for `name`, which the word at hand carries with
    /// the rest of `takes`: not those that have their place in it, as 某 has in 欠 某 or
    /// `改 债主 为 某; 欠`.
    pub(super) fn nearer_than(&self, name: &str, takes: &[String], given: &[usize]) -> Vec<usize> {
        let from = self.turn_of(name).map_or(0, |i| self.turns[i].inside);
        let others = takes.iter().filter(|n| *n != name).filter_map(|n| self.turn_of(n)).map(|i| &self.turns[i]);
        // `改 今 为 生年 某; 饿了` says of 某 only when he was born, not that he is hungry.
        let placed: Vec<&Names> = match from < self.scope.len() {
            true => others.filter(|t| !t.same && self.alike(&t.name, name)).map(|t| &t.around).collect(),
            false => Vec::new(),
        };
        let free = |at: &usize| !given.contains(at) && !placed.iter().any(|vars| vars.contains(&self.scope[*at].now));
        (from..self.scope.len()).filter(free).collect()
    }

    /// Are these two of one kind?
    pub(super) fn alike(&self, one: &str, other: &str) -> bool {
        let (Some(one), Some(other)) = (self.carry.find(one), self.carry.find(other)) else { return false };
        let around = self.carry.around();
        self.session.same_type(self.prior, &[], &around, &one.kind_in(&around), &other.kind_in(&around))
    }

    /// Does something about `asked`, said within the first `within` turns, change with turn `k`?
    /// What another turn has put in counts if it was written inside of `k`: `明年 (改 己 为 主 今; 己饥)`.
    pub(super) fn reaches(&self, asked: &Names, within: usize, k: usize) -> bool {
        asked.contains(&self.turns[k].name)
            || asked.iter().any(|n| {
                let j = self.turns[..within].iter().rposition(|t| t.name == *n);
                j.is_some_and(|j| j > k && self.reaches(&self.turns[j].speaks_of.asked, j, k))
            })
    }

    /// Something that the stretch at hand turns, with all that is turned at once with it, and
    /// that is not among `asked`.
    pub(super) fn left_alone(&self, asked: &Names) -> Option<String> {
        let here = self.turns.len();
        let real: Vec<usize> = (0..here).filter(|k| !self.turns[*k].same).collect();
        let moves = |of: usize| real.iter().any(|k| self.turns[*k].of == of && self.reaches(asked, here, *k));
        real.iter().find(|k| !moves(self.turns[**k].of)).map(|k| self.turns[*k].name.clone())
    }

    /// A variable. What a 置 named before a stretch does not turn with it, though it reads as
    /// if it did.
    pub(super) fn local(&mut self, at: usize) -> R<GenTerm> {
        self.scope[at].used = true;
        let l = &self.scope[at];
        let now = GenTerm::Ident(l.now.clone());
        self.spoken.behind.extend(l.rests_on.iter().cloned());
        let Some((value, _)) = l.value.as_ref().filter(|(_, sentence)| *sentence || l.stands_for.is_none()) else {
            self.spoken.vars.insert(at);
            return Ok(now);
        };
        if self.strict() && self.in_value == 0 {
            let left = |t: &&Turn| !t.same && at < t.inside && l.rests_on.contains(&t.name);
            if let Some(t) = self.turns.iter().find(left) {
                return self.two(behind(&l.said, &t.name));
            }
        }
        // What is said of it is said of what it was given.
        self.spoken.asked.extend(value.asked.iter().cloned());
        self.spoken.vars.extend(value.vars.iter().copied());
        self.spoken.words = self.spoken.words.take().or_else(|| value.words.clone());
        self.spoken.ones.extend(value.ones.iter().cloned());
        Ok(now)
    }

    pub(super) fn walk_all(&mut self, ts: &[GenTerm], flow: &mut Flow) -> R<Vec<GenTerm>> {
        let mut out = Vec::with_capacity(ts.len());
        for t in ts {
            out.push(self.next(t, flow)?);
        }
        Ok(out)
    }

    /// The part `t`, read after what `flow` tells of.
    pub(super) fn next(&mut self, t: &GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let (t, after) = self.walk(t)?;
        self.follow(flow, after)?;
        Ok(t)
    }

    pub(super) fn next_box(&mut self, t: &GenTerm, flow: &mut Flow) -> R<Box<GenTerm>> {
        self.next(t, flow).map(Box::new)
    }

    pub(super) fn quietly(&mut self, t: &GenTerm) -> R<GenTerm> {
        self.quiet += 1;
        let r = self.walk(t);
        self.quiet -= 1;
        Ok(r?.0)
    }

    pub(super) fn level(&mut self, l: &GenLevel) -> R<GenLevel> {
        Ok(match l {
            GenLevel::Concrete(_) | GenLevel::Omitted => l.clone(),
            GenLevel::Succ(a) => GenLevel::Succ(Box::new(self.level(a)?)),
            GenLevel::Max(a, b) => GenLevel::Max(Box::new(self.level(a)?), Box::new(self.level(b)?)),
            GenLevel::IMax(a, b) => GenLevel::IMax(Box::new(self.level(a)?), Box::new(self.level(b)?)),
            GenLevel::InferOf(e) => GenLevel::InferOf(Box::new(self.quietly(e)?)),
            GenLevel::InferSortOf(e) => GenLevel::InferSortOf(Box::new(self.quietly(e)?)),
        })
    }

    pub(super) fn names(&mut self, names: &[String]) -> R<Vec<String>> {
        names.iter().map(|n| self.bind(n, None, false)).collect()
    }

    /// What `t` says once it is written out, and what that does to what comes after it.
    pub(super) fn walk(&mut self, t: &GenTerm) -> R<(GenTerm, Flow)> {
        if self.depth >= DEEPEST {
            return Err(GeneralError::new(
                "E-GEN-DEPTH", self.pos, "这句话一层套一层，超过了上限；请把其中一段立成定义，在这里用那个词",
            ));
        }
        self.depth += 1;
        let read = self.walk_in(t);
        self.depth -= 1;
        read
    }

    pub(super) fn walk_in(&mut self, t: &GenTerm) -> R<(GenTerm, Flow)> {
        if !self.strict() || self.in_value > 0 || self.written_out {
            return self.part(t);
        }
        let outer = self.scope.len();
        let before: Vec<usize> = self.frames.iter().map(|f| f.pieces.len()).collect();
        let ((done, mut flow), mut of) = self.apart(|w| w.part(t))?;
        of.vars.retain(|at| *at < outer);
        if let Some((name, _)) = self.word_of(t) {
            let stated = self.carry.find(name);
            if stated.is_some_and(|s| s.one) {
                of.ones.insert(String::from(name));
            } else if self.carry.words.contains_key(name) || stated.is_some_and(|s| !s.a_kind()) {
                // 斤 某, and not only 斤.
                if of.words.as_deref().is_none_or(|w| w == name) {
                    of.words = Some(words_of(t));
                }
            }
        }
        // 大旱 in 「大旱 ， 〔P〕」 is the phrase's own; 斤 某 = 3 says what stands in the blanks of =.
        let by_phrase = self.phrase().is_some_and(|i| self.frames[i].pieces[before[i]..].iter().all(|p| p.blank.is_none()));
        self.whole(t, &of, by_phrase, &mut flow)?;
        self.spoken.add(&of);
        // The phrase's own words: the longest part without a blank.
        for i in 0..before.len() {
            if self.frames[i].in_blank || self.frames[i].pieces[before[i]..].iter().any(|p| p.blank.is_some()) {
                continue;
            }
            self.frames[i].pieces.truncate(before[i]);
            if !flow.is_empty() {
                // Its reader does not see where a stretch in it ends.
                let said = Flow { open: flow.changed.keys().cloned().collect(), ..flow.clone() };
                let around = self.turned_around(i);
                self.frames[i].pieces.push(Piece { blank: None, said, bracketed: false, around });
            }
        }
        Ok((done, flow))
    }

    /// The word that `t` begins with, if it is not a variable, and how much it is given.
    pub(super) fn word_of<'t>(&self, t: &'t GenTerm) -> Option<(&'t str, usize)> {
        let (mut word, mut given) = (t, 0);
        while let GenTerm::App { head, args } = word {
            given += args.len();
            word = said_in(head);
        }
        match word {
            GenTerm::Ident(name) if self.scope.iter().any(|l| l.said == *name) => None,
            GenTerm::Ident(name) | GenTerm::Word(name) => Some((name, given)),
            // `(@ 泰) 国 秦` says what `泰 秦` leaves out.
            GenTerm::Inst { name, .. } => Some((name, given.saturating_sub(self.session.unwritten(name)))),
            _ => None,
        }
    }

    /// With how many things after it `name` is a sentence.
    pub(super) fn says_after(&self, name: &str) -> Option<usize> {
        if let Some(s) = self.carry.find(name) {
            return s.says_after;
        }
        match self.carry.words.get(name) {
            Some(c) => c.says_after,
            None => self.session.says_after(self.prior, name),
        }
    }

    pub(super) fn is_sentence(&self, t: &GenTerm) -> bool {
        match said_in(t) {
            GenTerm::Forall { .. } | GenTerm::Arrow { .. } => true,
            GenTerm::Phrase { body, .. } | GenTerm::Change { body, .. } | GenTerm::Let { body, .. } => self.is_sentence(body),
            GenTerm::Ident(v) if self.scope.iter().any(|l| l.said == *v) => {
                self.scope.iter().rfind(|l| l.said == *v).and_then(|l| l.value.as_ref()).is_some_and(|(_, sentence)| *sentence)
            }
            t => self.word_of(t).is_some_and(|(name, given)| self.says_after(name).is_some_and(|n| n <= given)),
        }
    }

    /// `t` was read, and is about `of`. If it is a whole sentence, a stretch around it must turn
    /// something of it: 明年 (大旱 ∧ 有鱼) reads as if the drought were next year's. `by_phrase`:
    /// these are words of the phrase at hand, which its reader does not see.
    pub(super) fn whole(&mut self, t: &GenTerm, of: &Spoken, by_phrase: bool, flow: &mut Flow) -> R<()> {
        // It is the word itself that says it, and not only some part of the sentence.
        let mut own = false;
        let words = match (t, self.word_of(t)) {
            (GenTerm::Forall { .. }, _) => of.words.clone(),
            (GenTerm::Ident(v), None) if self.is_sentence(t) => {
                own = true;
                Some(v.clone())
            }
            (GenTerm::App { .. } | GenTerm::Ident(_) | GenTerm::Word(_) | GenTerm::Inst { .. }, Some((name, given))) => {
                let carries = self.carry.words.contains_key(name) || self.carry.find(name).is_some();
                // 大旱, defined by nothing that is stated; 国泰 秦.
                let plain = !carries && !self.carry.settled.contains(name) && match given {
                    0 => !["真", "True", "空", "False"].contains(&name),
                    _ => find_prior_decl_idx(self.prior, name).is_some() || self.session.of_a_chapter(name),
                };
                match self.says_after(name) {
                    Some(n) if (carries || plain) && n == given => {
                        own = true;
                        Some(words_of(t))
                    }
                    Some(_) if given > 0 && !carries => of.words.clone(),
                    _ => None,
                }
            }
            _ => None,
        };
        let mut vars = of.vars.clone();
        let words = match words {
            Some(words) => words,
            // Whether two of them are one may hold for good (甲鱼 and 乙鱼) or not (王 and 甲).
            None if !of.ones.is_empty() && self.is_sentence(t) => {
                vars.insert(HIDDEN);
                of.ones.iter().cloned().collect::<Vec<_>>().join("、")
            }
            None => return Ok(()),
        };
        let s = Said { words, of: of.asked.clone(), vars, marked: Names::new(), inside: false };
        let alone = self.left_alone(&s.of);
        // ¬ and ∧ add nothing to the sentences that they are put together from.
        let adds = own || flow.holds.iter().all(|h| h.loose() && !s.loose());
        match alone {
            Some(name) if !s.loose() => return self.two(bystander(&format!("「{}」", s.words), &name)),
            // 明年 ∃ x, 病 x ∧ 在此 x: sickness may be meant to last, or it may not.
            Some(name) if adds => {
                self.remark(match by_phrase {
                    true => format!("所用的句式里有一句没有说到「{name}」，不随它改"),
                    false => format!("「{}」不随「{name}」改", s.words),
                });
            }
            _ => {}
        }
        if adds {
            flow.holds.push(s);
        }
        Ok(())
    }

    /// Of a variable that nothing speaks of, though what follows is about something else.
    pub(super) fn idle(&mut self, from: usize, flow: &Flow) {
        let Some(word) = flow.bare.values().next() else { return };
        let idle: Vec<String> = self.scope[from..]
            .iter()
            .filter(|l| !l.used && !l.of_phrase && l.said != "_" && !l.said.is_empty())
            .map(|l| format!("「{}」后面没有说到；「{word}」说的不是它", l.said))
            .collect();
        idle.into_iter().for_each(|what| self.remark(what));
    }

    /// `∀ (年 : 数), …` and `λ (年 : 数) => …`.
    pub(super) fn over(&mut self, t: &GenTerm, binders: &[GenBinder], body: &GenTerm, flow: &mut Flow) -> R<GenTerm> {
        let outer = self.scope.len();
        let mut bs = Vec::with_capacity(binders.len());
        let mut of_kind = None;
        for b in binders {
            let ((written, holds), of) = self.apart(|w| w.binder(b))?;
            self.spoken.add(&of);
            of_kind = of_kind.or_else(|| of.asked.first().map(|_| format!("{} : {}", b.name, fmt_gen_term(&b.ty))));
            bs.push(written);
            flow.holds.extend(holds);
        }
        let body = self.next_box(body, flow)?;
        // ∃ (x : 鱼), 真 says something of the fish, if nothing else does.
        self.spoken.words = self.spoken.words.take().or(of_kind);
        if self.strict() {
            self.idle(outer, flow);
        }
        Ok(match t {
            GenTerm::Forall { .. } => GenTerm::Forall { binders: bs, body },
            _ => GenTerm::Fun { binders: bs, body },
        })
    }

    /// A word, or whatever else, with what stands after it.
    pub(super) fn given_to(&mut self, head: &GenTerm, args: &[GenTerm], flow: &mut Flow) -> R<GenTerm> {
        let is_word = matches!(said_in(head), GenTerm::Ident(_) | GenTerm::Word(_));
        let place = |v: &String| self.scope.iter().rposition(|l| l.said == *v);
        let alone = |a: &GenTerm| match said_in(a) {
            GenTerm::Ident(v) => place(v),
            _ => None,
        };
        let looked_at: &[GenTerm] = if is_word && self.strict() { args } else { &[] };
        let mut given = Given { any: true, alone: looked_at.iter().filter_map(alone).collect(), all: BTreeSet::new() };
        looked_at.iter().for_each(|a| each_part(a, &mut |p| {
            if let GenTerm::Ident(v) = p {
                given.all.extend(place(v));
            }
        }));
        let alone = given.alone.clone();
        if is_word {
            self.given = given;
        }
        let read = self.next(head, flow);
        self.given = Given::default();
        let (head, asked) = unasked(read?);
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            let named = matches!(said_in(a), GenTerm::Ident(n) | GenTerm::Word(n) if self.carry.find(n).is_some());
            let beside = core::mem::replace(&mut self.beside, if named { alone.clone() } else { Vec::new() });
            let read = self.next(a, flow);
            self.beside = beside;
            out.push(read?);
        }
        let args = out;
        let done = match head {
            GenTerm::App { head, args: mut put_in } if is_word => {
                put_in.extend(args);
                GenTerm::App { head, args: put_in }
            }
            head => GenTerm::App { head: Box::new(head), args },
        };
        Ok(asking(asked, done))
    }

    /// `置 name : ty 为 val; body`
    pub(super) fn named(&mut self, name: &str, ty: &GenTerm, val: &GenTerm, body: &GenTerm, origin: BinderOrigin, flow: &mut Flow) -> R<GenTerm> {
        let ty = self.next_box(ty, flow)?;
        let sentence = matches!(ty.as_ref(), GenTerm::Prop) || self.is_sentence(val);
        let any = self.for_any(val);
        let ((val, after), of) = self.apart(|w| w.walk(val))?;
        self.spoken.add(&of);
        // What it carried as it stood here stays behind as well: 改 今 为 年; 置 旧况 为 丰收.
        let bare: Names = after.bare.keys().chain(&after.back).cloned().collect();
        self.follow(flow, after)?;
        flow.open.clear();
        let stands_for = match without_questions(&val) {
            GenTerm::Ident(v) => {
                // 置 甲 为 某 says 某; if 某 was given a value, it says that.
                let says = |l: &Local| l.stands_for.clone().or_else(|| l.value.is_none().then(|| v.clone()));
                match self.scope.iter().find(|l| l.now == *v) {
                    Some(l) => says(l),
                    None => self.carry.find(v).map(|s| s.name.clone()),
                }
            }
            _ => None,
        };
        let name = self.bind(name, written_type(&ty), origin == BinderOrigin::FromSlot)?;
        let local = self.scope.last_mut().expect("bound just now");
        local.rests_on = of.behind.union(&bare).cloned().collect();
        (local.stands_for, local.value, local.any) = (stands_for, Some((of, sentence)), any);
        Ok(GenTerm::Let { name, ty, val: Box::new(val), body: self.next_box(body, flow)?, origin })
    }

    pub(super) fn cases(&mut self, scrutinee: &GenTerm, convoy: &[String], motive: &GenTerm, arms: &[GenArm], flow: &mut Flow) -> R<GenTerm> {
        let outer = self.scope.len();
        let is_multi = arms.iter().any(|a| a.pats.len() > 1);
        let scrutinee = if is_multi {
            if let GenTerm::Construct(scruts) = scrutinee {
                Box::new(GenTerm::Construct(self.walk_all(scruts, flow)?))
            } else {
                self.next_box(scrutinee, flow)?
            }
        } else {
            self.next_box(scrutinee, flow)?
        };
        let mut out_convoy = Vec::with_capacity(convoy.len());
        for h in convoy {
            if let Some(at) = self.scope.iter().rposition(|l| l.said == *h) {
                match self.local(at)? {
                    GenTerm::Ident(nh) | GenTerm::Word(nh) => out_convoy.push(nh),
                    _ => out_convoy.push(h.clone()),
                }
            } else {
                out_convoy.push(h.clone());
            }
        }
        let motive = self.next_box(motive, flow)?;
        let mut out = Vec::with_capacity(arms.len());
        let mut after = Flow::default();
        for arm in arms {
            let (binders, pats) = if arm.pats.is_empty() {
                (self.names(&arm.binders)?, Vec::new())
            } else {
                let mut bs = Vec::with_capacity(arm.binders.len());
                let mut ps = Vec::with_capacity(arm.pats.len());
                for p in &arm.pats {
                    ps.push(self.walk_pat(p, &mut bs)?);
                }
                (bs, ps)
            };
            let (body, one) = self.walk(&arm.body)?;
            self.scope.truncate(outer);
            after.add(one);
            out.push(GenArm { ctor: arm.ctor.clone(), binders, pats, body });
        }
        self.follow(flow, after)?;
        flow.open.clear();
        Ok(GenTerm::Match { scrutinee, convoy: out_convoy, motive, arms: out })
    }

    fn walk_pat(&mut self, p: &GenPat, out_bs: &mut Vec<String>) -> R<GenPat> {
        match p {
            GenPat::Wild => Ok(GenPat::Wild),
            GenPat::Var(v) => {
                let nv = self.bind(v, None, false)?;
                out_bs.push(nv.clone());
                Ok(GenPat::Var(nv))
            }
            GenPat::Ctor { ctor, args } => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(self.walk_pat(a, out_bs)?);
                }
                Ok(GenPat::Ctor { ctor: ctor.clone(), args: new_args })
            }
        }
    }

    pub(super) fn in_steps(&mut self, start: &GenTerm, steps: &[EqStep], flow: &mut Flow) -> R<GenTerm> {
        let start = self.next_box(start, flow)?;
        let mut out = Vec::with_capacity(steps.len());
        for st in steps {
            let rhs = self.next(&st.rhs, flow)?;
            let justification = match &st.justification {
                EqJustification::DefEq => EqJustification::DefEq,
                EqJustification::Proof(e) => EqJustification::Proof(self.next(e, flow)?),
                EqJustification::SymProof(e) => EqJustification::SymProof(self.next(e, flow)?),
                EqJustification::Rewrite { eq, reverse, ctx } => EqJustification::Rewrite {
                    eq: self.next(eq, flow)?,
                    reverse: *reverse,
                    ctx: match ctx {
                        Some(c) => Some(self.next(c, flow)?),
                        None => None,
                    },
                },
                EqJustification::RewriteChain(items) => {
                    let mut out_items = Vec::with_capacity(items.len());
                    for item in items {
                        let eq = self.next(&item.eq, flow)?;
                        let ctx = match &item.ctx {
                            Some(c) => Some(self.next(c, flow)?),
                            None => None,
                        };
                        out_items.push(super::super::notation::RewriteItem {
                            eq,
                            reverse: item.reverse,
                            ctx,
                        });
                    }
                    EqJustification::RewriteChain(out_items)
                }
            };
            out.push(EqStep { rhs, justification });
        }
        Ok(GenTerm::EqChain { start, steps: out })
    }

    pub(super) fn part(&mut self, t: &GenTerm) -> R<(GenTerm, Flow)> {
        let mut flow = Flow::default();
        let outer = self.scope.len();
        let done = match t {
            GenTerm::Prop | GenTerm::Hole | GenTerm::Omitted | GenTerm::Refl | GenTerm::Rfl => t.clone(),
            GenTerm::Simp { lemmas, unfold } => {
                let mut out_items = Vec::with_capacity(lemmas.len());
                for item in lemmas {
                    let eq = self.next(&item.eq, &mut flow)?;
                    let ctx = match &item.ctx {
                        Some(c) => Some(self.next(c, &mut flow)?),
                        None => None,
                    };
                    out_items.push(super::super::notation::RewriteItem {
                        eq,
                        reverse: item.reverse,
                        ctx,
                    });
                }
                GenTerm::Simp { lemmas: out_items, unfold: *unfold }
            }
            GenTerm::Omega { hints } => {
                let out_hints = match hints {
                    Some(hs) => Some(self.walk_all(hs, &mut flow)?),
                    None => None,
                };
                GenTerm::Omega { hints: out_hints }
            }
            GenTerm::By(steps) => GenTerm::By(self.walk_tactic_steps(steps, &mut flow)?),
            GenTerm::Type(l) => GenTerm::Type(self.level(l)?),
            GenTerm::Sort(l) => GenTerm::Sort(self.level(l)?),
            GenTerm::Slot(_) => {
                // Whatever will stand here may speak of anything.
                self.turns.iter_mut().for_each(|t| t.touched = true);
                t.clone()
            }
            GenTerm::Ident(name) => {
                if let Some(at) = self.scope.iter().rposition(|l| l.said == *name) {
                    self.local(at)?
                } else if self.carry.find(name).is_some() {
                    self.stated(name, &mut flow)?
                } else {
                    let head = if self.settle { GenTerm::Word(name.clone()) } else { t.clone() };
                    self.carry(name, head, &mut flow)?
                }
            }
            GenTerm::Word(name) => match self.carry.find(name) {
                Some(_) => self.stated(name, &mut flow)?,
                None => self.carry(name, t.clone(), &mut flow)?,
            },
            GenTerm::Inst { name, levels } => GenTerm::Inst {
                name: name.clone(),
                levels: levels.iter().map(|l| self.level(l)).collect::<R<_>>()?,
            },
            GenTerm::Arrow { doms, cod } => {
                let mut doms = self.walk_all(doms, &mut flow)?;
                // As it is read where nothing is stated, and brackets are not kept.
                match self.next(cod, &mut flow)? {
                    GenTerm::Arrow { doms: inner, cod } => {
                        doms.extend(inner);
                        GenTerm::Arrow { doms, cod }
                    }
                    cod => GenTerm::Arrow { doms, cod: Box::new(cod) },
                }
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => self.over(t, binders, body, &mut flow)?,
            GenTerm::App { head, args } => self.given_to(head, args, &mut flow)?,
            GenTerm::Let { name, ty, val, body, origin } => self.named(name, ty, val, body, *origin, &mut flow)?,
            GenTerm::Match { scrutinee, convoy, motive, arms } => self.cases(scrutinee, convoy, motive, arms, &mut flow)?,
            GenTerm::Fix { name, ty, body, origin } => {
                let ty = self.next_box(ty, &mut flow)?;
                let name = self.bind(name, written_type(&ty), *origin == BinderOrigin::FromSlot)?;
                GenTerm::Fix { name, ty, body: self.next_box(body, &mut flow)?, origin: *origin }
            }
            GenTerm::InferType(e) => GenTerm::InferType(Box::new(self.quietly(e)?)),
            GenTerm::InferCtx(e) => {
                self.looks = true;
                GenTerm::InferCtx(Box::new(self.quietly(e)?))
            }
            GenTerm::InBlank { hidden, said } => {
                GenTerm::InBlank { hidden: hidden.clone(), said: self.next_box(said, &mut flow)? }
            }
            GenTerm::EqChain { start, steps } => self.in_steps(start, steps, &mut flow)?,
            GenTerm::RuleCall { rule, args } => {
                self.looks |= looks_around(t, &self.session.derived_rules, &mut Names::new());
                GenTerm::RuleCall { rule: rule.clone(), args: self.walk_all(args, &mut flow)? }
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                let scrutinee = self.next_box(scrutinee, &mut flow)?;
                let binders = self.names(binders)?;
                GenTerm::Unpack { scrutinee, binders, body: self.next_box(body, &mut flow)? }
            }
            GenTerm::Construct(es) => GenTerm::Construct(self.walk_all(es, &mut flow)?),
            GenTerm::Rewrite { eq, reverse, ctx, body } => GenTerm::Rewrite {
                eq: self.next_box(eq, &mut flow)?,
                reverse: *reverse,
                ctx: match ctx {
                    Some(c) => Some(self.next_box(c, &mut flow)?),
                    None => None,
                },
                body: self.next_box(body, &mut flow)?,
            },
            GenTerm::RewriteChain { steps, body } => {
                let mut out_items = Vec::with_capacity(steps.len());
                for item in steps {
                    let eq = self.next(&item.eq, &mut flow)?;
                    let ctx = match &item.ctx {
                        Some(c) => Some(self.next(c, &mut flow)?),
                        None => None,
                    };
                    out_items.push(super::super::notation::RewriteItem {
                        eq,
                        reverse: item.reverse,
                        ctx,
                    });
                }
                GenTerm::RewriteChain { steps: out_items, body: self.next_box(body, &mut flow)? }
            },
            GenTerm::Change { what, body } => {
                let (body, after) = self.change(what, body)?;
                flow = after;
                body
            }
            GenTerm::Bracketed(said) => {
                let said = self.next(said, &mut flow)?;
                flow.open.clear();
                said
            }
            GenTerm::Phrase { words, body } => {
                let (body, own) = self.read_phrase(words, body)?;
                flow = own;
                body
            }
            GenTerm::Blank { at, said } => match self.frames.iter().rposition(|f| !f.in_blank) {
                Some(frame) => self.blank(frame, *at, said)?,
                None => self.next(said, &mut flow)?,
            },
        };
        self.scope.truncate(outer);
        let done = match self.in_value {
            0 => asking(core::mem::take(&mut self.questions), done),
            _ => done,
        };
        Ok((done, flow))
    }

    fn walk_tactic_steps(
        &mut self,
        steps: &[super::super::notation::GenTacticStep],
        flow: &mut Flow,
    ) -> R<Vec<super::super::notation::GenTacticStep>> {
        use super::super::notation::{GenTacticArm, GenTacticStep, RewriteItem};
        let saved = self.scope.len();
        let mut out = Vec::with_capacity(steps.len());
        for s in steps {
            let mapped = match s {
                GenTacticStep::Intros(names) => GenTacticStep::Intros(self.names(names)?),
                GenTacticStep::Assumption => GenTacticStep::Assumption,
                GenTacticStep::Rfl => GenTacticStep::Rfl,
                GenTacticStep::Exact(e) => GenTacticStep::Exact(self.next(e, flow)?),
                GenTacticStep::Simp { lemmas, unfold } => {
                    let mut out_items = Vec::with_capacity(lemmas.len());
                    for item in lemmas {
                        let eq = self.next(&item.eq, flow)?;
                        let ctx = match &item.ctx {
                            Some(c) => Some(self.next(c, flow)?),
                            None => None,
                        };
                        out_items.push(RewriteItem { eq, reverse: item.reverse, ctx });
                    }
                    GenTacticStep::Simp { lemmas: out_items, unfold: *unfold }
                }
                GenTacticStep::Omega { hints } => {
                    let out_hints = match hints {
                        Some(hs) => Some(self.walk_all(hs, flow)?),
                        None => None,
                    };
                    GenTacticStep::Omega { hints: out_hints }
                }
                GenTacticStep::SplitCtor { subgoals } => {
                    let mut out_subs = Vec::with_capacity(subgoals.len());
                    for sub in subgoals {
                        out_subs.push(self.walk_tactic_steps(sub, flow)?);
                    }
                    GenTacticStep::SplitCtor { subgoals: out_subs }
                }
                GenTacticStep::Induction { target, arms } => {
                    let new_target = match self.scope.iter().rposition(|l| l.said == *target) {
                        Some(at) => match self.local(at)? {
                            GenTerm::Ident(n) => n,
                            _ => target.clone(),
                        },
                        None => target.clone(),
                    };
                    let mut out_arms = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let arm_saved = self.scope.len();
                        let binders = self.names(&arm.binders)?;
                        let body = self.walk_tactic_steps(&arm.body, flow)?;
                        self.scope.truncate(arm_saved);
                        out_arms.push(GenTacticArm { ctor: arm.ctor.clone(), binders, body });
                    }
                    GenTacticStep::Induction { target: new_target, arms: out_arms }
                }
            };
            out.push(mapped);
        }
        self.scope.truncate(saved);
        Ok(out)
    }
}
