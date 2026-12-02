"""Exclude the three abundancies for four odd prime factors using rational intervals."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import isqrt, prod


@cache
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


@cache
def factor(base, exponent):
    return Fraction(base ** (exponent + 1) - 1, (base - 1) * base**exponent)


@cache
def limit(base):
    return Fraction(base, base - 1)


@dataclass
class Count:
    nodes: int = 0
    depth: int = 0


def cover(bases, left, right, exponents, fixed, target, count, depth=0):
    """The fourth prime lies in [left,right], with None allowing all larger primes."""
    count.nodes += 1
    count.depth = max(depth, count.depth)
    if left == right and not prime(left):
        return
    primes = (*bases, left)
    values = [factor(p, e) for p, e in zip(primes, exponents)]
    upper = [v if pin else limit(p) for v, p, pin in zip(values, primes, fixed)]
    lower_fourth = 1 if right is None else factor(right, exponents[-1])
    low = prod(values[:3]) * lower_fourth
    high = prod(upper)
    if target < low or high < target or (high == target and not all(fixed)):
        return
    if depth >= 52:
        raise ValueError(f"unresolved interval at {bases}, {left}, {right}, {exponents}, {target}")
    widths = [u / v for u, v in zip(upper, values)]
    base_width = values[-1] / lower_fourth
    if base_width > 1 and base_width >= max(widths):
        mid = 2 * left if right is None else (left + right) // 2
        cover(bases, left, mid, exponents, fixed, target, count, depth + 1)
        cover(bases, mid + 1, right, exponents, fixed, target, count, depth + 1)
        return
    index = widths.index(max(widths))
    if fixed[index]:
        raise ValueError(f"target attained at {primes}, {exponents}, {target}")
    pinned = fixed.copy()
    pinned[index] = True
    cover(bases, left, right, exponents, pinned, target, count, depth + 1)
    tail = exponents.copy()
    tail[index] += 1
    cover(bases, left, right, tail, fixed, target, count, depth + 1)


def main():
    for target in (Fraction(5, 3), Fraction(17, 9), Fraction(2)):
        count = Count()
        initial = 1 if target == 2 else 2
        for q in range(5, 30):
            if not prime(q) or (target == Fraction(5, 3) and q < 11):
                continue
            for r in range(q + 1, 272):
                if prime(r):
                    cover((3, q, r), r + 1, None, [initial] * 4, [False] * 4, target, count)
        print(f"{target}: {count.nodes} intervals, maximum depth {count.depth}")


if __name__ == "__main__":
    main()
