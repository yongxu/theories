"""The receiving side. Uses numbers printed on a report and the current balance.
There is no device import, trajectory enumeration or access to a latent state.
"""

from itertools import product

FIXED = tuple("".join(pattern) for pattern in product("BL", repeat=3))


def propose(note):
    # A row for a population with no attributable results is not evidence.
    sections = tuple(sorted(note))
    if sections not in (("low",), ("all",), ("high", "low")):
        return None

    def choice(row):
        if set(row) != {"B", "L"} or any(type(x) is not int for x in row.values()):
            return None
        return "L" if row["L"] > row["B"] else "B"

    actions = [choice(note[r]) for r in sections]
    if None in actions:
        return None
    if len(set(actions)) == 1:
        rule = actions[0] * 3
    else:
        rule = "".join(actions)
    # Only two complete policies were tried in the inherited material.
    observed = rule in ("BBB", "LLL") and sections != ("low",)
    return dict(rule=rule, observed=observed, status="observed" if observed else "test")


def decide(rule, index, balance):
    """The final turn has no later window. B and L are then identical."""
    if not 0 <= index < 4:
        raise ValueError(index)
    if rule in ("BL", "LB"):
        a = rule[int(balance < 320)]
    elif rule in FIXED:
        a = (rule + "B")[index]
    else:
        raise ValueError(rule)
    return {"B": "batch", "L": "leave"}[a]


def authorize(note, evidence):
    """A change of recommendation needs a *whole* held-out trial.
    A veto or an unanswered question leaves the previous default intact.
    This is a decision rule over verified evidence, not a verifier of provenance.
    """
    proposal = propose(note)
    if proposal is None:
        return "no proposal"
    rule = proposal["rule"]
    if not evidence or evidence.get("realized") is not True or rule not in evidence.get("net", {}):
        return "test"
    if rule != "BL":
        return "retain" if rule == "BBB" else "comparison only"
    needed = {*FIXED, "BL", "LB"}
    if set(evidence["net"]) != needed or evidence.get("starts") != 32:
        return "test"
    beats = all(evidence["net"][rule] > evidence["net"][a] for a in needed - {rule})
    if beats and evidence.get("wins", 0) >= 17:
        return "propose for this aggregate"
    return "do not replace"
