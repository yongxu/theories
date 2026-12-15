"""A change of mind uses only the past tape. No new features, local parameters or grades."""
from listener import S, work, heard
from size import allowance


def clip(s):
    return min(1.,max(-1.,s))


class Memory:
    def __init__(self):
        self.c = self.d = 0
        self.w = .5
        self.forgetC = self.forgetD = 0.
        self.short = [[0.,0.],[0.,0.]]
        self.long = [[0,0],[0,0]]
        self.exposures = 0

    def predict(self, kind, a, b):
        if kind=="probe":
            return self.w*a+(1-self.w)*b
        if kind=="retract":
            return (a+b)/2+(self.w-.5)*(a-b)/2
        if kind=="fit":
            return (a+b)/2 + clip(self.c/(self.d+2048**2))*(a-b)/2
        if kind=="fit95":
            return (a+b)/2 + clip(self.forgetC/(self.forgetD+2048**2))*(a-b)/2
        if kind in ("reader","reader1"):
            num,den = (self.short if kind=="reader" else self.long)[int(a*b<0)]
            return a*clip(num/(den+4000000))
        if kind=="cheap":
            return a if a*b>=0 else 0
        raise ValueError(kind)

    def add(self, a, b, y):
        group = int(a*b<0)
        self.exposures += 1
        for table, decay in ((self.short,.95),(self.long,1)):
            cells = table[group]
            cells[0] = decay*cells[0]+S*y*a
            cells[1] = decay*cells[1]+a*a
        if a==b:
            return
        self.forgetC = .95*self.forgetC+(2048*y-a-b)*(a-b)
        self.forgetD = .95*self.forgetD+(a-b)**2
        self.c += (2048*y-a-b)*(a-b)
        self.d += (a-b)**2
        l = self.w*(1+.8*y*(a/S))
        r = (1-self.w)*(1+.8*y*(b/S))
        self.w = l/(l+r)


def ask(kind, memory, a, b):
    wanted = round(memory.predict(kind,a,b))
    if wanted or a==b or kind=="cheap":
        return wanted
    if kind in ("reader","reader1"):
        return (1 if a>0 else -1) if a*b<0 else 0
    return 1 if a>b else -1


def continue_with(kind, funds, get, book, after):
    """Keep exactly the incumbent proposal for the first 'after' rows."""
    live = Memory()
    money = allowance(funds)
    prefix = None
    for j in range(256):
        if j==after:
            prefix = [live.c,live.d,live.w,money]
        a,b = get(j)
        wanted = ask("probe" if j<after else kind,live,a,b)
        actual = work.decide(wanted,money)
        receipt = book(j,actual)
        money += receipt
        if money < 0:
            raise ValueError("unsafe")
        if actual:
            live.add(a,b,heard(actual,receipt))
    return prefix

METHODS = ("probe","fit","fit95","retract","reader","reader1","cheap","warn",
           "warnHalf","confidence","clock")


def choose_when(kind, funds, get, book):
    live = Memory()
    room = allowance(funds)
    review = kind in ("warn","warnHalf","confidence","clock")
    current = "probe" if review else kind
    change = None
    for i in range(256):
        if review and not change:
            confident = live.w > .9 or live.w < .1
            challenged = 2*abs(live.c)<live.d
            switch = (i==134 if kind=="clock" else
                      confident and (challenged or kind=="confidence"))
            if switch:
                current = "retract" if kind=="warnHalf" else "fit"
                change = [i,live.w,live.c,live.d,room,live.exposures]
        a,b = get(i)
        request = ask(current,live,a,b)
        selected = work.decide(request,room)
        receipt = book(i,selected)
        room += receipt
        if room < 0:
            raise ValueError("outside mandate")
        if selected:
            live.add(a,b,heard(selected,receipt))
    return change,live.exposures
