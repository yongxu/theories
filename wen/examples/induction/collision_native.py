"""Compile ticket requirements and forbidden coincidences into a reusable Wen word."""
if __package__:
    from .handoff_native import native as read
    from .take_replay import HERE, num, predicate
else:
    from handoff_native import native as read
    from take_replay import HERE, num, predicate


def _masks(n, masks):
    if any(type(mask) is not int or not 0 <= mask < 1 << n for mask in masks):
        raise ValueError("资格位超出范围。")


def _join(terms, op="然合", empty="真然"):
    if not terms:
        return empty
    result = terms[-1]
    for term in reversed(terms[:-1]):
        result = f"({op} {term} {result})"
    return result


def _branch(n, need, bans):
    if not 1 <= len(need) <= 3:
        raise ValueError("一支须有一至三个取票位置。")
    _masks(n, need)
    # Check each constraint as soon as all its ticket numbers are bound.
    checks = [[f"(P{j} x{i})" for j in range(n) if mask & (1 << j)]
              for i, mask in enumerate(need)]
    for group in bans:
        if (len(group) not in (2, 3)
                or any(type(i) is not int or not 0 <= i < len(need) for i in group)
                or any(i >= j for i, j in zip(group, group[1:]))):
            raise ValueError("禁同组须列出两个或三个严格递增的位置下标。")
        same = _join([f"(数判同 x{group[0]} x{j})" for j in group[1:]])
        checks[group[-1]].append(f"(然反 {same})")
    body = ""
    for i in reversed(range(len(need))):
        if body:
            checks[i].append(body)
        body = f"(逐号 bound (函 ([x{i} : 数]) {_join(checks[i])}))"
    return body


def emit(n, rules, menus):
    """Return the native source and one closed Boolean name per input menu.

    Each rule is (need, bans). Bit j requires Pj. Every slot, even a zero
    mask, needs a ticket. A ban forbids all its slots from using one ID.
    """
    if type(n) is not int or not 1 <= n <= 3:
        raise ValueError("须有一至三项资格。")
    args = " ".join(f"[P{j} : (箭 数 然否)]" for j in range(n))
    body = _join([_branch(n, need, bans) for need, bans in rules], "然或", "假然")
    lines = ["(子 TICKET-COLLISION",
             f"(出 用 透 分票新字 (理) ([bound : 数] {args}) : 然否 :=",
             f"  {body})"]
    names = []
    for k, menu in enumerate(menus):
        if not menu:
            raise ValueError("票表不能为空。")
        _masks(n, menu)
        tests = [predicate(i for i, mask in enumerate(menu) if mask & (1 << j))
                 for j in range(n)]
        names.append(f"准{k}")
        lines.append(f"(出 用 透 准{k} (理) () : 然否 :="
                     f" (分票新字 {num(len(menu))} {' '.join(tests)}))")
    return "\n".join([*lines, ")", ""]), names


def native(source, names):
    """Read any batch of closed Booleans defined after take.wenz."""
    return read(source, names, sources=(HERE / "take.wenz",))
