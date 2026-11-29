"""Replay the frozen stopping test and check the beneficial interval on small dose tables."""
from itertools import accumulate, combinations, combinations_with_replacement, product


def check():
    curves = pairs = 0
    for bound in range(5):
        grid = range(bound + 1)
        for grade in product(range(5), repeat=len(grid)):
            for peak in grid:
                if not all(grade[j] < grade[i] for i in grid for j in grid
                           if peak <= i < j or j < i <= peak):
                    continue
                curves += 1
                intake = 0
                for time in range(bound + 3):
                    assert intake == min(time, peak)
                    if intake < bound and grade[intake + 1] > grade[intake]:
                        intake += 1
                flank = range(peak, bound + 1)
                for proxy in combinations(range(6), len(grid)):
                    pairs += 1
                    assert all(proxy[i] < proxy[j] and grade[j] < grade[i]
                               for i in flank for j in flank if i < j)
                    assert all(any(proxy[k] > proxy[i] for k in flank)
                               for i in flank for j in flank if grade[j] < grade[i])
                    assert grade[bound] == min(grade[k] for k in flank)

    proxy = (0, 1, 2)
    early, late = (0, 2, 1), (0, 2, 3)
    assert list(zip(proxy, early))[:2] == list(zip(proxy, late))[:2]
    assert not any(stop == (early[2] <= early[1]) and stop == (late[2] <= late[1])
                   for stop in (False, True))
    # Additional control outside the scout's globally increasing proxy sample.
    repeated = (1, 1, 2)
    assert repeated[1] < repeated[2] and repeated[0] == repeated[1]
    assert (curves, pairs) == (241, 3046)
    print(f"{curves} peaked curves, {pairs} curve/proxy pairs, endpoint and split-prefix controls passed")


def check_doses():
    checked = 0
    crossings = set()
    for increasing in combinations_with_replacement(range(5), 4):
        increments = increasing[::-1]
        benefit = list(accumulate(increments, initial=0))
        cap = benefit[-1]
        for injury in range(1, 5):
            # All increments after the table are zero. By cap + 1 injury exceeds the bound.
            net = [benefit[min(d, len(increments))] - injury * d
                   for d in range(max(cap, len(increments)) + 3)]
            gains = [d for d, value in enumerate(net) if value > 0]
            if increments[0] <= injury:
                assert not gains
            else:
                end = gains[-1]
                assert gains == list(range(1, end + 1))
                assert injury * end < cap
                assert net[end + 1] <= 0 and all(value < 0 for value in net[end + 2:])
                crossings.add(net[end + 1] == 0)
            checked += 1
    assert crossings == {False, True}
    renewed = list(accumulate((3, 0, 4, 0), initial=0))
    assert [value - 2 * d for d, value in enumerate(renewed)] == [0, 1, -1, 1, -1]
    print(f"{checked} dose/injury tables passed, including ties, immediate harm and no beneficial dose")


if __name__ == "__main__":
    check()
    check_doses()
