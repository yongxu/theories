"""A reader gets only the paid practice records. No site, untried answer, or test scores."""
from itertools import combinations
from typing import NamedTuple
import numpy as np

PAIRS = tuple(combinations(range(9), 2))
WITHIN = tuple((i,j) for i,j in PAIRS if i//3==j//3)


class Rule(NamedTuple):
    question: tuple[int,int] | None
    when: int

    def act(self, response):
        if self.question is None:
            if response is not None:
                raise ValueError("a constant did not buy a reply")
            return bool(self.when)
        if response is None:
            raise ValueError("silence is not zero")
        return response == self.when


def scores(groups, index, response, target):
    """Yield in tie-breaking order. Each nonconstant is fit on its own actual probes."""
    positives, n = int(np.count_nonzero(target)), len(target)
    yield Rule(None,0), positives, n
    yield Rule(None,1), n-positives, n
    if not groups:
        return
    trials = np.bincount(index, minlength=len(groups))
    missed = np.bincount(index[response!=target], minlength=len(groups))
    for pair, size, error in zip(groups,trials,missed,strict=True):
        if size:
            yield Rule(pair,1), int(error), int(size)
            yield Rule(pair,0), int(size-error), int(size)


def choose(groups, index, response, target):
    it = scores(groups,index,response,target)
    rule,miss,n = next(it)
    for candidate,error,count in it:
        if (error+1)*(n+2) < (miss+1)*(count+2):
            rule,miss,n = candidate,error,count
    return rule, miss, n
