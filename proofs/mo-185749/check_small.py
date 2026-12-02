"""Compare the entire (internal, incident) distribution by two independent counts."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
import sys


def vertices_and_labels(n, k):
    q = 2**n
    vertices = list(product(range(q), repeat=q))
    masks = [sum(1 << i for i in indices) for indices in combinations(range(n), k)]
    labels = [h for h in vertices if any(
        all(h[x] == h[x & mask] for x in range(q)) for mask in masks
    )]
    return q, vertices, labels


def direct(vertices, labels, a):
    index = {f: i for i, f in enumerate(vertices)}
    adjacency = [Counter() for _ in vertices]
    outgoing = Counter()
    for head, g in enumerate(vertices):
        for h in labels:
            tail = index[tuple(h[y] for y in g)]
            adjacency[head][tail] += 1
            outgoing[tail] += 1
    totals = Counter()
    for subset in combinations(range(len(vertices)), a):
        enclosed = sum(adjacency[head][tail] for head in subset for tail in subset)
        touching = a * len(labels) + sum(outgoing[v] for v in subset) - enclosed
        totals[enclosed, touching] += 1
    return totals


def by_histograms(q, labels, a):
    rows = list(product(range(q), repeat=a))
    inverse_sizes = [Counter(h) for h in labels]

    @cache
    def label_mask(u, v):
        return sum(1 << i for i, h in enumerate(labels) if h[u] == v)

    @cache
    def tails(sorted_column):
        return sum(prod(fibers[v] for v in sorted_column) for fibers in inverse_sizes)

    labeled = Counter()
    for table in combinations_with_replacement(rows, q):
        columns = [tuple(row[j] for row in table) for j in range(a)]
        if len(set(columns)) != a:
            continue
        enclosed = 0
        for head in columns:
            for tail in columns:
                mask = (1 << len(labels)) - 1
                for u, v in zip(head, tail):
                    mask &= label_mask(u, v)
                enclosed += mask.bit_count()
        touching = a * len(labels) + sum(tails(tuple(sorted(c))) for c in columns) - enclosed
        multiplicity = factorial(q) // prod(factorial(m) for m in Counter(table).values())
        labeled[enclosed, touching] += multiplicity
    assert all(c % factorial(a) == 0 for c in labeled.values())
    return Counter({pair: c // factorial(a) for pair, c in labeled.items()})


def run(dimensions):
    cases = subsets = 0
    for n in dimensions:
        for k in range(n + 2):
            q, vertices, labels = vertices_and_labels(n, k)
            for a in range((2 if n == 2 else len(vertices)) + 1):
                expected = direct(vertices, labels, a)
                actual = by_histograms(q, labels, a)
                assert expected == actual, (n, k, a, expected, actual)
                if (n, k, a) == (1, 1, 2):
                    print("Two-vertex example", sorted(actual.items()))
                cases += 1
                subsets += sum(actual.values())
    print(f"Matched {cases} parameter triples and {subsets} subsets, counting each k separately.")


if __name__ == "__main__":
    run([int(n) for n in sys.argv[1:]] or [0, 1, 2])
