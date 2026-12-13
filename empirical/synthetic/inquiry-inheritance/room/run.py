"""Prospective continuation. No changes in the two authors, C or their accounts."""
from __future__ import annotations

from pathlib import Path
import json
import sys
from fractions import Fraction

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))

import lab
from lab import learn, np, heir, Purse, End
import choice
import field

SEEDS = range(1266301,1266365)
POLICIES = ("cover","extra","repeat","seek","full","blind","keepOnly","permuted","fixed","copyE")
# The two historical arms are the complete fixed-price processes of the first run.
PRICES = {1:POLICIES,4:("cover","repeat","seek","blind")}
S = 1024


class Allowance:
    def __init__(self, bank, price, floor):
        self.price = price
        self.spare = max(0, (min(bank.cash)*2-floor*S)*2//(3*S))
        self._bank = bank

    def can(self, amount):
        return self.spare >= amount

    def pay(self, purpose, amount):
        if not self.can(amount):
            raise ValueError("unapproved expenditure")
        self._bank.charge(purpose,amount)
        self.spare -= amount


def effective(p, r, style):
    if style == "original":
        return p, {}
    amounts, bounds = choice.stake(p, r, style != "full")
    return amounts/S, bounds


def earnings(p,y):
    if not np.all(np.abs(p) <= 1) or not np.all(np.abs(y) == 1):
        raise ValueError("earnings need signed means, not integer ticks")
    t = np.rint(S*p).astype(np.int64)
    raw = int(np.sum(2*S*t*y-t*t))
    return round(Fraction(raw, 2*S))


def quality(p,m):
    return float(np.mean(2*m*p - p*p))


class Project(lab.History):
    def __init__(self,seed):
        super().__init__(seed)
        self.field = field.Field(self.world)
        self.calculated = {}

    def predict(self, stage, layout, word, x):
        # Same settings on repeated histories, never memoize their actions or balances.
        key = stage, layout=="twice", word
        if key not in self.calculated:
            actual = np.array(list(map(heir.compile_word(word),x.tolist())))
            replay = learn.reader(x)(learn.unpack(word)[-1])
            if np.max(np.abs(actual-replay)) > 1e-10:
                raise ValueError("conflicting interpretations")
            self.calculated[key] = replay, float(np.max(np.abs(actual-replay)))
        return self.calculated[key]

    def act(self, bank, wire, mode, base, reserve, style, flip=False):
        s = bank.log["stage"]
        bank.log["letter"] = self.refer(wire)
        bank.charge("work",48)
        x = self.field.inputs(s,"act",mode)[:,0]
        old, _ = self.predict(s,mode,base,x)
        raw, gap = self.predict(s,mode,wire,x)
        r = min(bank.cash) - reserve*(S//2)
        p, risk = effective(raw, r, style)
        # Only now draw the outcomes of this block.
        y,m = self.field.reveal(x,self.field.deck(s,"act")[1][:,0],mode,flip)
        old_diff = int(np.count_nonzero(old[::2] != old[1::2]))
        new_diff = int(np.count_nonzero(p[::2] != p[1::2]))
        ceiling = float(np.mean(((m[::2]+m[1::2])/2)**2))
        total = float(np.sum(2*p*y-p*p))
        if risk:
            ticks = np.rint(S*p).astype(np.int64)
            risk["numerator"] = int(np.sum(2*S*ticks*y-ticks*ticks))
        income = earnings(p,y) if risk else round(total*S/2)
        bank.log["use"] = dict(quality=quality(p,m), raw=quality(raw,m), ceiling=ceiling,
                               replay=gap, rows=len(p), total=total,
                               oldSplit=old_diff, newSplit=new_diff, **risk)
        bank.change("income", income)
        if s in ("D","E"):
            bank.charge("transmit",32)

    def advance(self, cash, incoming, stage, mode, base, policy, price, extra, flip=False):
        b = Purse(cash, stage)
        b.log["received"] = self.refer(incoming)
        legacy = policy in ("seek","repeat")
        try:
            if stage == "G":
                b.charge("transmit",32)
            if stage in ("F","G") or legacy:
                size = dict(E=64,F=32,G=16)[stage]
                b.charge("select",size)
                rows, signs = self.field.read(stage,mode,flip)
                if len(rows) != size or len(signs) != size:
                    raise ValueError("paid and received different numbers of labels")
                outgoing, action = heir.review(incoming,rows,signs)
            else:
                limits = Allowance(b,price,(304 if stage=="D" else 160)+extra)
                answer, outgoing, detail = choice.investigate(
                    incoming, limits, policy, self.field.paid(stage,mode))
                b.log.update(inquiry=detail,proposal=answer)
                action = answer
                if policy=="copyE" and stage=="E":
                    outgoing, action = incoming, "forced"
            b.log["action"] = action
            reserve = {"D":256,"E":112,"F":0,"G":0}[stage]
            if stage != "G":
                reserve += extra
            style = "original" if legacy else policy
            self.act(b, outgoing, mode, base, reserve, style, flip)
        except End:
            outgoing = None
        return b.close(), outgoing

    def follow(self, dlog, dw, cw, ending, policy, price, extra):
        steps = [dlog]
        word = dw
        ref = dw if ending=="twice" else cw
        for stage in ("E","F"):
            if word is None:
                break
            r,word = self.advance(steps[-1]["end"],word,stage,ending,ref,policy,price,extra)
            steps.append(r)
        tails = []
        if word is not None and policy in ("cover","extra"):
            for flip in (False, True):
                # Beyond F, access is paid anew. No amount remains promised after G.
                if min(steps[-1]["end"])*2 >= 96*S:
                    g,_ = self.advance(steps[-1]["end"],word,"G",ending,ref,policy,price,0,flip)
                    tails.append(g)
        return dict(steps=steps,tails=tails)

    def panel(self):
        parents, words = zip(*(self.parent(side) for side in (0,1)),strict=True)
        row = dict(seed=self.world.seed, gates=[self.world.cue,self.field.other],
                   cuts=[self.world.threshold,self.field.cut],parents=parents,
                   assembly={},trials={})
        if None not in words:
            cash = [p["end"][0] for p in parents]
            other = [lab.signal(self.elsewhere,i) for i in (0,1)]
            for pol in lab.FIRST:
                log, word = self.assemble(cash,words,other,pol)
                row["assembly"][pol] = log
                if pol=="learn":
                    cw = word
            if cw is not None:
                self.branches(row,cw)
        row["lexicon"] = [json.loads(w) for w in self.words]
        self.world.deck.cache_clear()
        self.field.deck.cache_clear()
        return row

    def branches(self,row,cw):
        start = row["assembly"]["learn"]["end"]
        room = 2*min(start)
        for price, names in PRICES.items():
            for mode in lab.MODES:
                ends = (mode,"after","twice") if mode=="split" else (mode,)
                for name in names:
                    method = "repeat" if room < 304*S and name!="seek" else name
                    extra = 96 if method=="extra" and room >= 400*S else 0
                    if method in ("repeat","seek"):
                        d, wire = self.coauthor(start,cw,mode,price,method)
                    else:
                        d, wire = self.advance(start,cw,"D",mode,cw,method,price,extra)
                    for end in ends:
                        outcome = self.follow(d,wire,cw,end,method,price,extra)
                        outcome.update(route=method, reserve=extra)
                        row["trials"][f"{price}/{end}/{name}"] = outcome


def main(path):
    with path.open("x",encoding="utf-8") as out:
        for seed in SEEDS:
            row = Project(seed).panel()
            print(json.dumps(row,separators=(",",":"),allow_nan=False),file=out,flush=True)
            print(f"checked through {seed}",flush=True)


if __name__=="__main__":
    main(Path(sys.argv[1]))
