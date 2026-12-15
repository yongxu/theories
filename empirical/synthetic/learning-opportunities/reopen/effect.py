"""Changes in C's measured outcome. Each mask covers a subset of the same sites."""


def gain_loss(key, before, moved, alternative):
    """Disjoint masks of 0→1 and 1→0. Changing which item is tried need not change its result."""
    if before not in (0,1) or (moved | alternative) & ~key:
        raise ValueError("incompatible baseline or site mask")
    old = key if before else 0
    after = (moved & alternative) | (old & ~moved)
    return after & ~old, old & ~after
