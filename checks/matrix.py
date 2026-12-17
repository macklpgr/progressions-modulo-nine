"""Finite tests of the pivot filter and of the matrix expansion.

The four points are X, Y, X + pa(Y - X), Y + pb(Y - X) in Z_q^n with
q = p^m. A point is r + p w with residue r and suffix w in Z_h^n.

Test A (Sections 3 and 4). For a random set A and for a set pruned to
contain no forbidden copy, the low-degree functions supported on each
fibre are computed by linear algebra and opposite pivots are extracted.
The matrix M is then summed by brute force. The test confirms that the
only diagonal summand is the pivot, that every off-diagonal summand is
a forbidden copy inside A, and that M is the identity for pruned sets.

Test B (Section 5). For random functions of weighted degree at most D,
with no support condition, both factors are expanded in monomials of
the foreign variables. The test confirms the weighted degree of the
factors, the two inequalities for every nonvanishing suffix sum, and
that the rank one terms add up to the brute force matrix.

The multipliers a, b are arbitrary and unequal in most cases.
"""
import random
import sys
from itertools import product

from lib import (digits, echelon, evaluate, interpolate, opposite_pivots,
                 supported_subspace, weight_table, weighted_degree)


class Setting:
    def __init__(self, p, m, n, a, b):
        self.p, self.m, self.n, self.a, self.b = p, m, n, a, b
        self.h = h = p ** (m - 1)
        self.N = h ** n                        # suffixes in one fibre
        self.res = p ** n                      # residues
        self.nv = n * (m - 1)                  # digit variables of a suffix
        # variable k(m-1)+j is the digit in layer j of coordinate k
        self.var_weights = [p ** (v % (m - 1)) for v in range(self.nv)]
        self.wt = weight_table(p, self.var_weights)
        self.W = (h - 1) * n
        self.suffix = [[(x // h ** k) % h for k in range(n)]
                       for x in range(self.N)]
        self.residue = [digits(r, p, n) for r in range(self.res)]
        self.order = sorted(range(self.N), key=self.key)
        self.mono = [[self.monomial(e, x) for x in range(self.N)]
                     for e in range(self.N)]

    def key(self, x):
        """Whole digit vectors, least significant layer first."""
        d = digits(x, self.p, self.nv)
        m1 = self.m - 1
        return tuple(tuple(d[k * m1 + j] for k in range(self.n))
                     for j in range(m1))

    def monomial(self, e, x):
        p = self.p
        value = 1
        for ev, dv in zip(digits(e, p, self.nv), digits(x, p, self.nv)):
            value = value * pow(dv, ev, p) % p
        return value

    def outputs(self, r, s, w, z):
        """Suffixes of the two outputs for inputs (r, w) and (s, z)."""
        p, h, a, b = self.p, self.h, self.a, self.b
        w2 = z2 = 0
        for k in range(self.n):
            d = self.residue[s][k] - self.residue[r][k]   # integer difference
            wk, zk = self.suffix[w][k], self.suffix[z][k]
            w2 += ((wk + a * d + p * a * (zk - wk)) % h) * h ** k
            z2 += ((zk + b * d + p * b * (zk - wk)) % h) * h ** k
        return w2, z2


def copies(S, A):
    """All forbidden copies in A as (r, w, s, z, w', z')."""
    found = []
    for r, s in product(range(S.res), repeat=2):
        if r == s:
            continue
        for w, z in product(range(S.N), repeat=2):
            if (r, w) in A and (s, z) in A:
                w2, z2 = S.outputs(r, s, w, z)
                if (r, w2) in A and (s, z2) in A:
                    found.append((r, w, s, z, w2, z2))
    return found


def pivot_test(S, D, A, pruned):
    p, N = S.p, S.N
    low = [S.mono[e] for e in range(N) if S.wt[e] <= D]
    E = N - len(low)
    pivots = {}
    guaranteed = 0
    for r in range(S.res):
        fibre = [x for x in S.order if (r, x) in A]
        basis = supported_subspace(low, fibre, N, p)
        assert len(basis) >= len(fibre) - E
        found = opposite_pivots(basis, fibre, p)
        if len(fibre) > 2 * E:
            guaranteed += 1
            assert 2 * len(basis) > len(fibre) and found
        if not found:
            continue
        t, f, g = found[len(found) // 2]
        place = fibre.index(t)
        assert f[t] == g[t] == 1
        assert all(f[x] == 0 for x in fibre[:place])
        assert all(g[x] == 0 for x in fibre[place + 1:])
        inside = set(fibre)
        assert all(f[x] == g[x] == 0 for x in range(N) if x not in inside)
        for fn in (f, g):
            assert weighted_degree(interpolate(fn, p, S.nv), S.wt) <= D
        pivots[r] = (t, f, g)
    offdiagonal = 0
    for r, (t, f, g) in pivots.items():
        fr = [x for x in range(N) if f[x]]
        for s, (ts, fs_, gs) in pivots.items():
            total, terms = 0, []
            for w in fr:
                for z in range(N):
                    if not fs_[z]:
                        continue
                    w2, z2 = S.outputs(r, s, w, z)
                    value = f[w] * g[w2] * fs_[z] * gs[z2] % p
                    if value:
                        total += value
                        terms.append((w, z, w2, z2))
            if r == s:
                assert terms == [(t, t, t, t)] and total % p == 1
            else:
                for w, z, w2, z2 in terms:
                    assert {(r, w), (s, z), (r, w2), (s, z2)} <= A
                offdiagonal += bool(terms)
                if pruned:
                    assert not terms
    return len(pivots), guaranteed, offdiagonal


def compatible(S):
    """For each exponent U, the exponents e with a nonzero sum of w^(e+U)."""
    p = S.p
    table = []
    for U in range(S.N):
        options = []
        for u in digits(U, p, S.nv):
            if u == 0:
                options.append([p - 1])
            elif u == p - 1:
                options.append([0, p - 1])
            else:
                options.append([p - 1 - u])
        table.append([sum(e * p ** v for v, e in enumerate(choice))
                      for choice in product(*options)])
    return table


def expansion_test(S, D, rng):
    p, n, N, res, nv, W = S.p, S.n, S.N, S.res, S.nv, S.W
    low = [e for e in range(N) if S.wt[e] <= D]

    def random_low():
        coef = [0] * N
        for e in low:
            coef[e] = rng.randrange(p)
        return evaluate(coef, p, nv)

    f = [random_low() for _ in range(res)]
    g = [random_low() for _ in range(res)]
    k = 2 * nv + n
    # own suffix, foreign residue, foreign suffix
    cost = weight_table(
        p, S.var_weights + [1] * n + [p * x for x in S.var_weights])
    size = weight_table(p, [1] * n)            # |S| for a residue exponent
    comp = compatible(S)
    sign = (-1) ** nv % p
    m1 = S.m - 1
    # exponents of suffix monomials without a digit in the top layer m - 2
    trimmed = [all(e == 0 for v, e in enumerate(digits(x, p, nv))
                   if v % m1 == m1 - 1) for x in range(N)]
    first, second, alpha, beta = [], [], [], []
    for own in range(res):
        F = [0] * (N * res * N)
        G = [0] * (N * res * N)
        for other_suffix in range(N):
            for other in range(res):
                for x in range(N):
                    index = x + N * (other + res * other_suffix)
                    # first factor: own = (r, w), foreign = (s, z)
                    if f[own][x]:
                        w2, _ = S.outputs(own, other, x, other_suffix)
                        F[index] = f[own][x] * g[own][w2] % p
                    # second factor: own = (s, z), foreign = (r, w)
                    if f[own][x]:
                        _, z2 = S.outputs(other, own, other_suffix, x)
                        G[index] = f[own][x] * g[own][z2] % p
        first.append(F)
        second.append(G)
        for table, store in ((F, alpha), (G, beta)):
            coef = interpolate(table, p, k)
            assert weighted_degree(coef, cost) <= 2 * D
            sums = {}
            for Sx in range(res):              # exponent of the foreign residue
                for V in range(N):             # exponent of the foreign suffix
                    block = N * (Sx + res * V)
                    for U in range(N):         # incoming power of own suffix
                        value = sign * sum(coef[e + block]
                                           for e in comp[U]) % p
                        if value:
                            # survival of the sum over the own suffix
                            assert W <= (2 * D - size[Sx] - p * S.wt[V]
                                         + S.wt[U])
                            # the foreign top layer does not occur
                            assert trimmed[V]
                            sums[Sx, V, U] = value
            store.append(sums)
    power = [[1] * res for _ in range(res)]    # power[T][r] = r^T
    for T in range(res):
        for r in range(res):
            value = 1
            for e, d in zip(digits(T, p, n), S.residue[r]):
                value = value * pow(d, e, p) % p
            power[T][r] = value
    M = [[0] * res for _ in range(res)]
    for r in range(res):
        for s in range(res):
            brute = 0
            for w in range(N):
                for z in range(N):
                    brute += (first[r][w + N * (s + res * z)]
                              * second[s][z + N * (r + res * w)])
            left = {}
            for (Sx, V, U), value in alpha[r].items():
                left[U, V] = (left.get((U, V), 0) + power[Sx][s] * value) % p
            total = 0
            for (T, U, V), value in beta[s].items():
                total += left.get((U, V), 0) * power[T][r] * value
            assert brute % p == total % p, (r, s)
            M[r][s] = brute % p
    rank = len(echelon(M, list(range(res)), p))
    admissible = sum(
        1 for Sx in range(res) for T in range(res)
        for U in range(N) for V in range(N)
        if trimmed[U] and trimmed[V]
        and size[Sx] + size[T] + (p - 1) * (S.wt[U] + S.wt[V])
        <= 4 * D - 2 * W)
    assert rank <= admissible
    return rank, admissible


CASES = [  # p, m, n, a, b
    (2, 2, 3, 1, 1),
    (2, 3, 2, 1, 1), (2, 3, 2, 1, 3), (2, 3, 2, 3, 2),
    (2, 4, 1, 1, 1), (2, 4, 1, 3, 5), (2, 4, 2, 1, 5),
    (3, 2, 1, 1, 2), (3, 2, 2, 1, 2), (3, 2, 2, 2, 2),
    (3, 3, 1, 1, 2), (3, 3, 1, 2, 7), (3, 3, 1, 4, 5),
    (5, 2, 1, 1, 3), (5, 3, 1, 1, 7),
]
FULL = [(2, 3, 3, 1, 3), (3, 3, 2, 1, 5), (5, 2, 2, 2, 4)]


def main():
    rng = random.Random(20261217)
    cases = CASES + (FULL if "--full" in sys.argv else [])
    for p, m, n, a, b in cases:
        S = Setting(p, m, n, a, b)
        q = p ** m
        D = (S.W + 1) // 2 + 1
        points = [(r, x) for r in range(S.res) for x in range(S.N)]
        dense = {pt for pt in points if rng.random() < 0.8}
        report = pivot_test(S, D, dense, pruned=False)
        pruned = set(points)
        found = copies(S, pruned)
        rng.shuffle(found)
        for r, w, s, z, w2, z2 in found:
            quad = [(r, w), (s, z), (r, w2), (s, z2)]
            if all(pt in pruned for pt in quad):
                pruned.discard(rng.choice(quad))
        assert not copies(S, pruned)
        clean = pivot_test(S, D, pruned, pruned=True)
        ranks = [expansion_test(S, d, rng)
                 for d in ((S.W + 1) // 2, (S.W + 1) // 2 + 1)]
        print(f"q = {q:>3}, n = {n}, (a, b) = ({a}, {b}): random set "
              f"{report[0]} pivots ({report[1]} forced), {report[2]} "
              f"nonzero off-diagonal entries, all forbidden copies. "
              f"Pruned set of {len(pruned)} points, M = identity on "
              f"{clean[0]} residues. Expansion rank and tuple count "
              f"{ranks}")
    print("matrix: passed")


if __name__ == "__main__":
    main()
