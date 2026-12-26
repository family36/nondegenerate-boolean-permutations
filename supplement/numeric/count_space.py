"""Exact labeled counts using compact shared-bit descriptors."""

import json


def make_plan(n, E):
    """Return the constrained output mask and the stages of a binary split."""
    rows = [(E >> (n * i)) & ((1 << n) - 1) for i in range(n)]
    fixed = sum(1 << i for i, J in enumerate(rows) if J)
    pending = [i for i, J in enumerate(rows) if J]
    remaining = list(range(n))
    axes = []
    groups = []
    while remaining:
        k = len(remaining)
        cost, axis = min(
            (sum(1 << (k - rows[i].bit_count())
                 for i in pending if rows[i] & (1 << a)), a)
            for a in remaining
        )
        axes.append(axis)
        remaining.remove(axis)
        groups.append((cost, [i for i in pending if rows[i] & (1 << axis)]))
        pending = [i for i in pending if not (rows[i] & (1 << axis))]

    # One n-bit slot for each point, with the next splitting axis most
    # significant in the point index. A new bit has the same effect in both
    # children. Keep only its row, projection mask and projected key.
    plan = []
    for d, (cost, group) in enumerate(groups):
        size = 1 << (n - d - 1)
        toggles = []
        for i in group:
            visible = 0
            for a in axes[d + 1:]:
                visible = (visible << 1) | int(not (rows[i] & (1 << a)))
            for key in range(size):
                if key & visible == key:
                    toggles.append((i, visible, key))
        if len(toggles) != cost:
            raise ArithmeticError("wrong number of shared bits")
        shift = n * size
        plan.append((shift, (1 << shift) - 1, toggles, 1 << cost))
    return fixed, plan


def toggle_mask(n, size, descriptor):
    """Materialize one shared bit's positions in one child, then discard."""
    i, visible, key = descriptor
    mask = 0
    for p in range(size):
        if p & visible == key:
            mask |= 1 << (n * p + i)
    return mask


def contract(plan, d, packed, leaf):
    """Sum over all shared assignments. Both sides are evaluated even for zero."""
    shift, low_mask, toggles, limit = plan[d]
    left = packed & low_mask
    right = packed >> shift
    n = len(plan)
    size = shift // n
    child = d + 1
    # Start with the all-zero assignment, then follow binary reflected Gray
    # order. At step t the changed bit is the lowest set bit of t.
    if child == len(plan):
        total = leaf[left] * leaf[right]
        for t in range(1, limit):
            delta = toggle_mask(n, size, toggles[(t & -t).bit_length() - 1])
            left ^= delta
            right ^= delta
            del delta
            total += leaf[left] * leaf[right]
    else:
        total = contract(plan, child, left, leaf) * contract(plan, child, right, leaf)
        for t in range(1, limit):
            delta = toggle_mask(n, size, toggles[(t & -t).bit_length() - 1])
            left ^= delta
            right ^= delta
            del delta
            total += contract(plan, child, left, leaf) * contract(plan, child, right, leaf)
    return total


def inner(N, fixed, plan, B):
    """Count constrained maps omitting the outputs in B, with repetitions allowed."""
    leaf = [0] * N
    for y in range(N):
        if not (B & (1 << y)):
            leaf[y & fixed] += 1
    return contract(plan, 0, 0, leaf)


def count(n, *, record=False):
    """Compute S and every C for n >= 1. Only small checks keep P and selected Z."""
    if n < 1 or (record and n > 3):
        raise ValueError("require n >= 1, and n <= 3 for diagnostic output")
    N = 1 << n
    S = 0
    numerators = [0] * (n + 1)
    P, Z = [], {}
    for E in range(1 << (n * n)):
        fixed, plan = make_plan(n, E)
        save = record and (n <= 2 or E in (0, 1, 3, 9, 73, 84, 98, 273, 511))
        if save:
            Z[str(E)] = values = []
        permutations = 0
        for B in range(1 << N):
            z = inner(N, fixed, plan, B)
            if save:
                values.append(z)
            permutations += -z if B.bit_count() & 1 else z
        if record:
            P.append(permutations)
        signed = -permutations if E.bit_count() & 1 else permutations
        S += signed
        k = fixed.bit_count()
        numerators[k] += -signed if k & 1 else signed

    # Pascal's recurrence, retaining only one row.
    choose = [1] + [0] * n
    for r in range(1, n + 1):
        for j in range(r, 0, -1):
            choose[j] += choose[j - 1]
    C = []
    for k, numerator in enumerate(numerators):
        completions = 1
        for j in range(2, (1 << (n - k)) + 1):
            completions *= j
        for _ in range(k):
            completions *= completions
        divisor = choose[k] * completions
        quotient, remainder = divmod(numerator, divisor)
        if remainder:
            raise ArithmeticError("non-integral coefficient")
        C.append(quotient)
    result = {"S": S, "C": C}
    if record:
        result.update(P=P, Z=Z)
    return result


if __name__ == "__main__":
    print(json.dumps({str(n): count(n, record=True) for n in (1, 2, 3)},
                     separators=(",", ":")))
