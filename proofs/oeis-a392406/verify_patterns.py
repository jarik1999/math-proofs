"""Reproduce the finite obstruction in the A392406 proof. Python 3, standard library."""

from functools import cache
from itertools import groupby


FORBIDDEN = (
    "1111", "1212", "2222", "11122", "12111", "21222", "22112", "22211",
    "112112", "221221", "222121", "1122122", "2122121", "2212112", "1211221112",
)


def encode(word):
    return tuple(sum(1 for _ in run) for _, run in groupby(word))


def resistance(word):
    depth = 0
    while len(word) > 1:
        word = encode(word)
        depth += 1
    return depth


def suffix_encoding(word, symbol, length):
    """The portion of the new encoding affected by this suffix."""
    shared = 0
    while shared < len(word) and word[shared] == symbol:
        shared += 1
    return (length + shared,) + encode(word[shared:])


def normalize(comparisons):
    return tuple(sorted({
        (min(u, v), max(u, v), same)
        for u, v, same in comparisons if u != v or not same
    }))


def comparisons_for(block):
    suffix = ()
    tests = []
    for length in map(int, block):
        if length == 2:
            tests.append((suffix, suffix + (1,), True))
        longer = suffix + (length,)
        tests.append((suffix, longer, False))
        suffix = longer
    return normalize(tests)


def fits(tests, evaluate):
    return all((evaluate(u) == evaluate(v)) == same for u, v, same in tests)


@cache
def unresolved(depth, tests):
    """Return False only when all common prefixes have been ruled out."""
    if any(not same and (u == v or (u, v, True) in tests) for u, v, same in tests):
        return False
    if depth == 0 or fits(tests, resistance):
        return True

    suffixes = {w for u, v, _ in tests for w in (u, v)}
    width = max(map(len, suffixes), default=0)
    # None represents a prefix symbol different from all the initial symbols.
    for symbol in {None} | {w[0] for w in suffixes if w}:
        def singleton_value(w):
            return 1 + resistance(suffix_encoding(w, symbol, 1)) if w else 0

        if fits(tests, singleton_value):
            return True
        for length in range(1, width + 2):
            images = {w: suffix_encoding(w, symbol, length) for w in suffixes}
            child = normalize((images[u], images[v], same) for u, v, same in tests)
            if unresolved(depth - 1, child):
                return True
    return False


def main():
    for block in FORBIDDEN:
        if unresolved(4, comparisons_for(block)):
            raise SystemExit(f"Could not rule out {block}")
    print(f"Certified {len(FORBIDDEN)} forbidden blocks.")
    words = {""}
    counts = [len(words)]
    for _ in range(12):
        words = {
            w + letter for w in words for letter in "12"
            if not (w + letter).endswith(FORBIDDEN)
        }
        counts.append(len(words))
    print("Surviving words at lengths 0 through 12:", *counts)
    if words:
        raise SystemExit("A length-12 word survived.")


if __name__ == "__main__":
    main()
