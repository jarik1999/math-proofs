"""Exact supplementary experiments for the sharp A353794 divisibility gap."""

import argparse
import gzip
from fractions import Fraction
from functools import cache
from math import isqrt, prod
from pathlib import Path

from sympy import divisor_sigma, factorint, isprime, nextprime, prevprime


@cache
def mass(n):
    if n == 1:
        return Fraction(1)
    if n == 2:
        return Fraction(3)
    if isprime(n):
        successor = int(nextprime(n))
        return Fraction(successor**2, 3) / mass((successor - 1) // 2)
    return prod(mass(int(p)) ** int(e) for p, e in factorint(n).items())


def transform(n):
    return prod(
        ((int(p) - 1) * int(prevprime(p))) ** int(e)
        for p, e in factorint(n).items() if p != 2
    )


def scan_quotients(limit):
    for k in range(1, limit + 1):
        value = mass(k)
        a, b = isqrt(value.numerator), isqrt(value.denominator)
        if a*a == value.numerator and b*b == value.denominator and b < a < 3*b:
            if transform(a) != k * transform(b):
                raise ArithmeticError(f"quotient check failed for {k}")
            print(f"k={k}  ratio={Fraction(a, b)}")


def scan_table(path):
    rows = tested = hits = 0
    for line in path.read_text().splitlines():
        data = line.partition("#")[0].split()
        if not data:
            continue
        _, m = map(int, data)
        rows += 1
        if m <= 1 or m % 2 == 0:
            continue
        tested += 1
        ratio = Fraction(int(divisor_sigma(m)), m)
        if transform(ratio.numerator) % transform(ratio.denominator) == 0:
            hits += 1
            print(f"candidate m={m}")
    print(f"{path.name}: rows={rows} odd_nontrivial={tested} candidates={hits}")


def scan_multiperfect(path):
    # If N = 2^a m has integer abundancy k, the odd part of sigma(m)
    # divided by m is the odd part of k divided by 2^(a+1)-1.
    tested = 0
    above_third = []
    attained = False
    with gzip.open(path, "rt", encoding="latin1") as stream:
        for row in stream:
            tag, identifier, _, _, _, _, factors, *_ = row.rstrip("\n").split("|")
            if not factors and tag == "a":  # the unit
                continue
            first, *odd_factors = factors.split(".")
            base, _, exponent = first.partition("^")
            if base != "2" or not odd_factors:
                raise ValueError(f"unexpected factorization at {identifier}")
            a = int(exponent or "1")
            k = ord(tag) - ord("a") + 1
            odd_k = k // (k & -k)
            tested += 1
            if a >= (3 * odd_k + 1).bit_length():
                continue  # 2^(a+1)-1 > 3*odd_k, including huge Mersenne exponents
            ratio = Fraction(odd_k, 2**(a + 1) - 1)
            attained |= ratio == Fraction(1, 3)
            if ratio > Fraction(1, 3):
                above_third.append((identifier, str(ratio)))
    print(f"{path.name}: even_rows={tested} attained_one_third={attained} "
          f"above_one_third={above_third}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10_000)
    parser.add_argument("--table", type=Path, action="append", default=[],
                        help="an OEIS two-column b-file whose values are candidate odd inputs")
    parser.add_argument("--multiperfect", type=Path, help="Flammenkamp's compressed mpn.gz")
    args = parser.parse_args()
    scan_quotients(args.limit)
    for table in args.table:
        scan_table(table)
    if args.multiperfect:
        scan_multiperfect(args.multiperfect)
