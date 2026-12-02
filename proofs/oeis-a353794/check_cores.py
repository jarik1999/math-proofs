"""Check all odd repeated parts through a bound, allowing arbitrary squarefree factors."""

import argparse
from collections import Counter
from functools import cache
from math import isqrt, prod

from sympy import factorint, integer_nthroot, nextprime, prevprime


@cache
def factors(n):
    return {int(p): int(e) for p, e in factorint(n).items()}


@cache
def weight_factors(p):
    if p == 2:
        return {}
    result = Counter(factors(p - 1))
    result[int(prevprime(p))] += 1
    return result


@cache
def local_change(p, e):
    """Prime exponents in F(sigma(p**e)) / F(p**e), retaining negative entries."""
    sigma = (p ** (e + 1) - 1) // (p - 1)
    change = Counter()
    for q, a in factors(sigma).items():
        for r, b in weight_factors(q).items():
            change[r] += a * b
    for r, b in weight_factors(p).items():
        change[r] -= e * b
    return {r: b for r, b in change.items() if b}


def possible_rows(balance, core):
    queue = [r for r, b in balance.items() if b > 0]
    seen = set()
    rows = []
    while queue:
        pivot = queue.pop()
        if pivot in seen:
            continue
        seen.add(pivot)
        p = int(nextprime(pivot))
        if p in core:
            continue
        change = local_change(p, 1)
        assert max(change) == pivot and change[pivot] < 0
        gains = [r for r, b in change.items() if b > 0]
        if gains:
            rows.append((p, change))
            queue.extend(gains)
    return sorted(rows, reverse=True)


def find_completion(core):
    balance = Counter()
    for p, e in core.items():
        balance.update(local_change(p, e))
    rows = possible_rows(balance, core)
    gains = Counter()
    for _, change in rows:
        gains.update({r: b for r, b in change.items() if b > 0})

    def search(i):
        deficits = [r for r in balance if balance[r] < 0]
        if not deficits:
            return []
        if any(balance[r] + gains[r] < 0 for r in deficits) or i == len(rows):
            return None
        p, change = rows[i]
        positive = {r: b for r, b in change.items() if b > 0}
        gains.subtract(positive)
        result = search(i + 1)
        if result is None:
            balance.update(change)
            result = search(i + 1)
            balance.subtract(change)
            if result is not None:
                result.append(p)
        gains.update(positive)
        return result

    return search(0)


def odd_cores(bound):
    # The representation a^2 b^3 with b squarefree is unique for a powerful C.
    for b in range(1, int(integer_nthroot(bound, 3)[0]) + 1, 2):
        b_factors = factors(b)
        if any(e != 1 for e in b_factors.values()):
            continue
        for a in range(1, isqrt(bound // b**3) + 1, 2):
            if a == b == 1:
                continue
            core = {p: 2 * e for p, e in factors(a).items()}
            for p in b_factors:
                core[p] = core.get(p, 0) + 3
            yield core


def verify_witness(core, extra):
    powers = {**core, **dict.fromkeys(extra, 1)}
    shifted = prod(p**e for p, e in powers.items())
    sigma = prod((p ** (e + 1) - 1) // (p - 1) for p, e in powers.items())

    def F(n):
        return prod(((p - 1) * int(prevprime(p))) ** e
                    for p, e in factors(n).items() if p > 2)

    assert F(sigma) % F(shifted) == 0
    return prod(int(prevprime(p)) ** e for p, e in powers.items())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int, nargs='?', default=100_000)
    bound = parser.parse_args().bound
    if bound < 1:
        parser.error('bound must be positive')
    count = 0
    for core in odd_cores(bound):
        count += 1
        extra = find_completion(core)
        if extra is not None:
            raise SystemExit(f'exceptional original index: {verify_witness(core, extra)}')
    print(f'bound={bound} nontrivial_odd_cores={count} exceptional_completions=0')
