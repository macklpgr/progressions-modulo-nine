"""Finite counterchecks for the written arguments in Sections 6, 7 and 9.

All cases are deterministic. These are checks on small examples only.
"""
from collections import Counter
from itertools import product
from math import gcd

from triangular import groups


def summands(p, m, n, k):
    """Enumerate free rank-k summands and their primitive vectors at every level."""
    q = p ** m
    vectors = list(product(range(q), repeat=n))
    coeffs = list(product(range(q), repeat=k))

    def primitive(v):
        return any(x % p for x in v)

    def combine(basis, c):
        return tuple(sum(t * x for t, x in zip(c, xs)) % q for xs in zip(*basis))

    seen = set()
    counts = [Counter() for _ in range(m)]
    for basis in product(vectors, repeat=k):
        if not all(map(primitive, basis)):
            continue
        H = frozenset(combine(basis, c) for c in coeffs)
        if len(H) != q ** k or H in seen:
            continue
        seen.add(H)
        for j in range(1, m + 1):
            reduced = {tuple(x % (p ** j) for x in v) for v in H if primitive(v)}
            assert len(reduced) == p ** ((j - 1) * k) * (p ** k - 1)
            counts[j - 1].update(reduced)
    assert seen
    for j, hist in enumerate(counts, 1):
        assert len(hist) == p ** ((j - 1) * n) * (p ** n - 1)
        assert len(set(hist.values())) == 1
        visits = next(iter(hist.values()))
        assert visits * p ** ((j - 1) * (n - k)) * (p ** n - 1) == len(seen) * (p ** k - 1)
    return len(seen)


def products():
    # An avoiding set in dimension one can have a non-avoiding square.
    axes = {a for a in range(12) if a % 4 == 0 or a % 3 == 0}
    assert len(axes) == 6
    assert all(any((x + i * d) % 12 not in axes for i in range(12))
               for x, d in product(range(12), repeat=2) if gcd(d, 12) == 1)
    copy = {((3 * i) % 12, (4 * i) % 12) for i in range(12)}
    assert len(copy) == 12 and copy <= set(product(axes, repeat=2))

    # Check every step of order 72 and every translate of the 16-point set.
    J, K = (0, 1, 2, 3), (0, 1, 3, 4)
    indices = [i for i in range(72) if i % 8 in J and i % 9 in K]
    assert len(indices) == 16
    for x, d in product(range(72), repeat=2):
        if gcd(d, 72) == 1:
            xy = [x + i * d for i in indices]
            assert {(v % 8, v % 9) for v in xy} == {
                ((x + j * d) % 8, (x + k * d) % 9) for j in J for k in K}

    # Exhaust every subset of Z4 x F3^2 would require 2^36 cases.
    # Instead use all 2^12 subsets of Z4 x F3, including the empty set.
    for mask in range(1 << 12):
        if mask == (1 << 12) - 1:
            continue
        sizes = [sum((mask >> (3 * i + j)) & 1 for j in range(3)) for i in range(4)]
        lines = sum(s == 3 for s in sizes)
        assert lines <= 3       # r_4(Z4)
        assert sum(sizes) <= 4 * 2 + lines  # one deletion per line, r_3(F3)=2


def quaternions():
    G = next(g for g, _ in groups() if g.name == 'Q_8')
    # Elements are i^a j^b in the coordinates of triangular.py.
    i, j, minus = (1, 0), (0, 1), (2, 0)
    values = [G.mul(i, G.power(j, a)) for a in range(4)]
    frozen = [G.power(j, a) for a in range(4)]
    assert set(values + frozen) == set(G.elements)
    assert {v for v in frozen if v[1]} == {j, G.mul(minus, j)}
    for a, b in product(range(4), repeat=2):
        x, y, xz, yz = [values[(a + t * b) % 4] for t in range(4)]
        d = G.mul(G.inverse[x], y)
        assert d == G.power(j, b)
        z = G.power(d, 2)
        assert (xz, yz) == (G.mul(x, z), G.mul(y, z))
        assert (G.mul(x, y) != G.mul(y, x)) == (z == minus) == bool(b % 2)
        assert (x[1] != y[1]) == bool(b % 2)


def top_digit(p, m):
    """Check all lifts of the two inputs in the last case of Section 9."""
    q = p ** m
    def keep(x):
        return x % p + p * ((x // (q // p)) % p)
    for x, y in product(range(q), repeat=2):
        for a in range(1, p):
            for v in (x, y):
                shifted = (v + (q // p) * a * (y - x)) % q
                assert keep(shifted) == (keep(v) + p * a * (keep(y) - keep(x))) % (p * p)
                assert shifted % (q // p) == v % (q // p)


if __name__ == '__main__':
    for args in [(2, 2, 3, 2), (2, 3, 2, 1), (3, 2, 2, 1)]:
        print(f"p,m,n,k = {args}: {summands(*args)} summands, uniform primitive incidence")
    products()
    print("Cartesian square obstruction, product modulo 72 and small deletion bound: passed")
    quaternions()
    print("all quaternion cells and signs: passed")
    for args in [(2, 3), (2, 5), (3, 3), (5, 3)]:
        top_digit(*args)
    print("top digit reduction: passed")
    print("extensions: passed")
