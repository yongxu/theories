"""A fallible later reader. Imports no trials or scoring interface.

Public row = (ordinal, starting funds, has a nonempty program).
First query = (ordinal, event 0..7) -> (end funds, still holds program), or None
if there is no time or permission. Odd events carry a positive toll.
"""

from collections.abc import Callable

First = Callable[[int, int], tuple[int, bool] | None]


def cheap_proof(balance, live):
    if not live:
        return "BBB"  # no more purchases or answers
    if balance < 320:
        return "LLL"  # absorbing low region
    if balance < 352:
        return "BLL"  # first paid packet eliminates high
    return None


def requests(balance, efficient):
    # At 352 a positive toll plus a mandatory 32 already settles the matter.
    return [i for i in range(8) if not efficient or balance - 32 - i % 2 >= 320]


def inspect_gate(public, first: First, need=17, efficient=True, stop=True):
    """Supply fixed *witnesses* for copies. Silence never counts as such a proof."""
    copies = {}
    pending = []
    for seed, balance, live in public:
        basic = cheap_proof(balance, live)
        if basic is not None:
            copies[seed] = basic
        else:
            pending.append((seed, balance))
    blocked = False
    for seed, balance in pending:
        if stop and len(public) - len(copies) < need:
            break
        forced = True
        for event in requests(balance, efficient):
            receipt = first(seed, event)
            if receipt is None:
                blocked = True
                break
            end, alive = receipt
            if end >= 320 and alive:
                forced = False
                if efficient:
                    break
        if blocked:
            break
        if forced:
            copies[seed] = "BLL"
    upper = len(public) - len(copies)
    return dict(
        copies=copies,
        upper=upper,
        interrupted=blocked,
        ruling="withdraw reason" if upper < need else "undetermined",
    )


def revise(ruling, allowed):
    """The power to remove a blocking reason does not install its rival."""
    if allowed and ruling == "withdraw reason":
        return "reopen comparison"
    return "keep old hold"
