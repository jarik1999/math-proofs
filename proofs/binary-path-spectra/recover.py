"""Recover all binary paths with a given characteristic polynomial, using SymPy."""

import argparse
from itertools import product

from sympy import Poly, ZZ, symbols


X = symbols("X")
ONE = Poly(1, X, domain=ZZ)
ZERO = Poly(0, X, domain=ZZ)
LETTER = {bit: Poly(X - int(bit), X, domain=ZZ) for bit in "01"}


def continuants(word):
    p, q = ONE, ZERO
    for bit in reversed(word):
        p, q = LETTER[bit] * p - q, p
    return p, q


def decode_at_three(n, p, q):
    bits = []
    for _ in range(n):
        bit = int(p <= 2 * q)
        bits.append(str(bit))
        p, q = q, (3 - bit) * q - p
    if (p, q) == (1, 0):
        return "".join(bits)
    return None


def matching_words(n, target):
    """Yield precisely the length-n words with the given monic polynomial in ZZ[X]."""
    if n < 0:
        raise ValueError("the length must be nonnegative")
    if target.degree() != n or target.LC() != 1:
        return
    value = int(target.eval(3))
    for bits in product("01", repeat=n // 2):
        prefix = "".join(bits)
        a, c = continuants(prefix)
        dividend = c * target + (a if n % 2 else ZERO)
        minor = dividend.quo(a, auto=False)
        word = decode_at_three(n, value, int(minor.eval(3)))
        if word is not None and word.startswith(prefix) and continuants(word)[0] == target:
            yield word


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="a string of zeros and ones, including leading zeros")
    args = parser.parse_args()
    if any(bit not in "01" for bit in args.word):
        parser.error("the word must contain only zeros and ones")
    for partner in matching_words(len(args.word), continuants(args.word)[0]):
        print(partner)
