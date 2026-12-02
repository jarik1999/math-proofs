"""Reproduce the interval counts in the three-prime A353794 paper."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

from sympy import primerange


@cache
def geometric(p, exponent):
    return Fraction(p**(exponent + 1) - 1, (p - 1) * p**exponent)


def count_boxes(primes, target, starts=(1, 1, 1), fixed=(False, False, False), depth=0):
    low = [geometric(p, e) for p, e in zip(primes, starts)]
    high = [value if pin else Fraction(p, p - 1)
            for p, value, pin in zip(primes, low, fixed)]
    top = prod(high)
    if target < prod(low) or top < target or (top == target and not all(fixed)):
        return 1, depth
    if all(fixed):
        raise ArithmeticError(f"equality at {primes} with exponents {starts}")
    if depth == 13:
        raise ArithmeticError(f"certificate depth exceeded at {primes}, {starts}, {fixed}")

    i = max(range(3), key=lambda j: high[j] / low[j])
    exact = tuple(pin or j == i for j, pin in enumerate(fixed))
    tail = tuple(e + (j == i) for j, e in enumerate(starts))
    left, dl = count_boxes(primes, target, starts, exact, depth + 1)
    right, dr = count_boxes(primes, target, tail, fixed, depth + 1)
    return 1 + left + right, max(dl, dr)


if __name__ == "__main__":
    pairs = list(combinations(primerange(5, 136), 2))
    for target in (Fraction(5, 3), Fraction(17, 9), Fraction(2)):
        boxes = [count_boxes((3, q, r), target) for q, r in pairs]
        print(f"ratio={target} pairs={len(pairs)} boxes={sum(n for n, _ in boxes)} "
              f"depth={max(d for _, d in boxes)}")
