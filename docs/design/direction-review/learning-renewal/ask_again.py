"""交接复算的事前约定，2026-12-13。已看过 PC3 原账与前两段分析。
只检查旧程序重问能否给出原判所需的读法，不检验未见环境的正确率。

在同一批 36 侧，给两份旧二次项的可调用程序、24 个已见输入及带噪残差。
不传两份程序的内部方向。可对已见输入及其线性组合调用本地程序，不能再向
环境取样。用实际读数挑出每份程序的两个偏移量，从问答重建合成所需的算子。
给定原合成算法。将其预测读作新坐标上的二次式，只留新读法，撤去合成器。
后 72 份的每次原输入只供调用两份旧程序，每份读原值和两次平移后的值。

预计 36 侧都能重做后 72 份的逐份预测，绝对差不超过 1e-8。按原 PC3 账式
回代时首笔门槛、净流量必须逐侧一致。另查原始三份包在旧四轴张成空间上的
交叉系数矩阵，预计 36 侧均满秩。固定偏移时，这会使每边的两项追加读数都有
必要。两项分别报告。费用回代只核算预测效果，旧程序存取、求解与内算没有
已知定价，不能当成原账之外的免费能力或已实现的存续改进。
"""
import hashlib
import itertools
import math
from pathlib import Path

from check_combination import Q, add, dot, packet, require

SPEC = "851d0d38695f387be302c035e66739dc88e26707ae93e68b0f9d29fe571998b3"

# 追加对照。此时已知全查法能复现首次及后续交接，尚未比较以下两个选法。
# 同 36 侧、同 24 份。按离已选空间最远的顺序取 16 份为基。固定法在看到
# 旧程序任何回答前就取该基的前两份作偏移。应答法在基中先选旧答绝对值最大
# 的一份，重问一行，再选与第一行单方向外推相差最大的一份，重问第二行。
# 都只许每份旧程序 24+15+14 次调用，不再取环境标签。失败不得补问。
# 预期两法都能使每侧 72 项最大绝对差不超过 1e-8 且原账首笔门槛、净流量
# 不变。若都行，不能将此处成功归因于按回答选偏移。逐侧保留失败。


def verify_spec():
    raw = Path(__file__).read_bytes()
    pre = raw.split(b'import hashlib', 1)[0]
    require(hashlib.sha256(pre).hexdigest() == SPEC, "callback spec")
    extra = raw.split(b'def verify_spec():', 1)[0]
    require(hashlib.sha256(extra).hexdigest() ==
            "7740e82e5b77e000120bd234b6c5c1266e2c178a584600b475c70f6c89d2c217", "control spec")


def solve(a, rhs):
    """Small square systems. Preserves rational arithmetic for the exact check."""
    n = len(a)
    rows = [list(r) + [y] for r, y in zip(a, rhs, strict=True)]
    for i in range(n):
        k = max(range(i, n), key=lambda j: abs(rows[j][i]))
        rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[i][i]
        require(pivot != 0, "singular coordinates")
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = list(add(rows[j], rows[i], -rows[j][i]))
    return [v[-1] for v in rows]


def cross_rank(table, r):
    """Independent audit only. No stored axes cross into the learner."""
    a, b, (p, m, c) = [packet(table, r[k]) for k in ("own", "offer", "start")]
    z = a[:2] + b[:2]
    gram = [[dot(u, v) for u in z] for v in z]
    w, v = [solve(gram, [dot(x, u) for u in z]) for x in (p, m)]
    block = [w[i]*w[j] - v[i]*v[j] for i in (0, 1) for j in (2, 3)]
    det = block[0]*block[3] - block[1]*block[2]
    # Lower bound for the squared smaller singular value after dividing by |c|.
    lower = det**2/dot(block, block) if det and c else Q(0)
    # Bound the effect of ignoring the part outside the old four-dimensional span.
    def out_norm(x, weights):
        for t, u in zip(weights, z, strict=True):
            x = add(x, u, -t)
        return math.sqrt(float(dot(x, x)))
    residual = sum(out_norm(x, u)*math.sqrt(float(dot(x, x))) for x, u in ((p,w), (m,v)))
    return math.sqrt(float(lower)), residual


def weights(scores, y, ridge, inner):
    gram = [[inner(x, z) + ridge*(i == j) for j, z in enumerate(scores)]
            for i, x in enumerate(scores)]
    return solve(gram, [inner(x, y) for x in scores])


def input_basis(xs, inner):
    """Choose inputs by distance alone, without using either evaluator."""
    left, chosen = dict(enumerate(xs)), []
    for _ in range(len(xs[0])):
        i = max(left, key=lambda j: inner(left[j], left[j]))
        u = left.pop(i)
        size = inner(u, u)
        require(size > 0, "pilot does not span")
        chosen.append(i)
        left = {j: add(v, u, -inner(v, u)/size) for j, v in left.items()}
    return chosen


def probe(program, xs, inner, mode, basis):
    """The cache counts each off-diagonal query at most once."""
    scores = [program(x) for x in xs]
    cache = {}

    def k(i, j):
        if i == j:
            return 2*scores[i]
        i, j = max(i, j), min(i, j)
        if (i, j) not in cache:
            cache[i, j] = program(add(xs[i], xs[j])) - scores[i] - scores[j]
        return cache[i, j]

    if mode == "all":
        def area(ij):
            i, j = ij
            return abs(k(i,i)*k(j,j) - k(i,j)**2)
        pair = max(itertools.combinations(range(len(xs)), 2), key=area)
        require(area(pair) > 0, "no two independent shifts")
        columns = list(zip(*xs, strict=True))
        gram = [[inner(x, z) for x in columns] for z in columns]
        rows = [[k(i,j) for j in range(len(xs))] for i in pair]
        forms = [solve(gram, [inner(col, row) for col in columns]) for row in rows]
    else:
        if mode == "fixed":
            pair = tuple(basis[:2])
        else:
            require(mode == "adaptive", "unknown mode")
            i = max(basis, key=lambda j: abs(k(j,j)))
            require(k(i,i) != 0, "no nonzero diagonal in budget")
            def missing(j):
                return abs(k(j,j) - k(i,j)**2/k(i,i))
            pair = (i, max((j for j in basis if i != j), key=missing))
        coords = [xs[i] for i in basis]
        forms = [solve(coords, [k(i,j) for j in basis]) for i in pair]
    # If A has rank at most two and K = U' A U has rank two,
    # A = (A U) K^{-1} (U' A). Here x' A x = 2 q(x).
    small = [[k(i,j) for j in pair] for i in pair]
    cols = list(zip(*forms, strict=True))
    recovered = [solve(small, col) for col in cols]
    matrix = [[inner(col, v) for v in recovered] for col in cols]
    shifts = [(xs[i], scores[i]) for i in pair]

    def read(x):
        base = program(x)
        return [program(add(x, u)) - base - score for u, score in shifts]

    return read, forms, scores, matrix, pair


def rebuild(lab, policy, old, pilot, mode="all"):
    """Only the two old evaluators and the local paid pilot supply information."""
    xs, y = zip(*pilot, strict=True)
    inner = lab.dot
    basis = input_basis(xs, inner) if mode != "all" else None
    atoms = [probe(program, xs, inner, mode, basis) for program in old]
    read, forms, scores, matrices, pairs = zip(*atoms, strict=True)
    u, v = weights(scores, y, policy.RIDGE, inner)
    matrix = [add([u*x for x in a], b, v) for a, b in zip(*matrices, strict=True)]
    candidate = policy.fit_pair(lab, matrix, pilot)
    require(candidate, "no candidate")
    return candidate, read, forms, pairs


def install(lab, policy, old, pilot, mode="all"):
    candidate, read, forms, pairs = rebuild(lab, policy, old, pilot, mode)
    inner = lab.dot
    rows = forms[0] + forms[1]
    small = [[inner(a, b) for b in rows] for a in rows]
    dual = []
    for i in range(4):
        coefficients = solve(small, [int(i == j) for j in range(4)])
        dual.append([inner(col, coefficients) for col in zip(*rows, strict=True)])

    # Compile the fitted command through contrasts on the learned input chart.
    def goal(x):
        return policy.effect(lab, candidate, x)
    terms = []
    for i, j in itertools.combinations_with_replacement(range(4), 2):
        delta = goal(add(dual[i], dual[j])) - goal(add(dual[i], dual[j], -1))
        terms.append((i, j, delta / (4 if i == j else 2)))

    # No access here to the fitted packet, target, pilot, weights or its axes.
    def later(x):
        z = read[0](x) + read[1](x)
        return sum(c*z[i]*z[j] for i, j, c in terms)

    return later, pairs
