"""The reader has no site parameters, truth table, access to the test, or future receipts."""
from itertools import combinations, product
import numpy as np

LOCAL = tuple(pair for pair in combinations(range(9),2) if pair[0]//3==pair[1]//3)
CROSS = tuple(pair for pair in combinations(range(9),2) if pair not in LOCAL)


def recombinations(q):
    return sorted(set(product({x for x,_ in q},{y for _,y in q}))-set(q))


def read(pair,signal,target):
    if np.array_equal(signal,target):
        return [*pair,1]
    if np.array_equal(~signal,target):
        return [*pair,0]
    return None


def choose(items,actions,letters,lessons,ask_all,ask_one):
    """Each nonconstant decision is [left point, right point, answer that warrants a change]."""
    a,b,c = actions
    if not lessons.size:
        return [None]*3
    if not lessons.any() or lessons.all():
        return [int(lessons[0])]*3
    backups = ((3,5-b),(6,8-c))
    replies = [ask_all(items[l],items[r]) for l,r in backups]
    for (l,r),received in zip(backups,replies,strict=True):
        solved = read((items[l],items[r]),received,lessons)
        if solved:
            return [solved]*3
    # Six of the nine items are already joined in pairs by the three original letters.
    # Five paid comparisons now connect the whole set. Store bits relative to A's old item.
    relative = np.zeros((9,len(lessons)),dtype=bool)
    relative[1+a] = letters[0]
    relative[2-a] = ask_all(items[0],items[2-a])
    for base,act,letter,received in zip((3,6),(b,c),letters[1:],replies,strict=True):
        relative[base] = ask_all(items[0],items[base])
        relative[base+1+act] = relative[base] ^ bool(letter)
        relative[base+2-act] = relative[base] ^ received
    for i,j in LOCAL+CROSS:
        solved = read((items[i],items[j]),relative[i]^relative[j],lessons)
        if solved:
            return [None,solved,solved]
    # A new point is paired only with the original items. Ask at a place only if
    # at least one pairing there might still give a common rule for every place.
    for added in recombinations(items):
        possible = list(range(9))
        first = None
        for j,desired in enumerate(lessons):
            v = ask_one(added,items[0],j)
            phase = relative[:,j] ^ v ^ desired
            if first is None:
                first = phase.copy()
            else:
                possible = [p for p in possible if phase[p]==first[p]]
            if not possible:
                break
        if possible:
            p = possible[0]
            return [None,None,[added,items[p],int(not first[p])]]
    return [None]*3
