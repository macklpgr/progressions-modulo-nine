"""Finite tests for the several-pairs theorem and its examples.

1. Y = (I + pB)X in Z_{p^m} with zero row sums is a triangular system.
   Each output digit minus its input digit depends only on the lower
   digits of all inputs and vanishes when those prefixes coincide.
2. The same for powers of X^-1 Y and commutator words in several p-groups,
   with digits read along a central series through a normal subgroup of
   index p. The series is found by the program.
3. The cost of an output digit under random triangular maps, and the
   absence of the top layer of a foreign suffix.
4. The pivot filter for random triangular maps with two and three
   pairs. The diagonal entry is one with a single summand, and every
   other nonzero entry is witnessed by 2l points of the set.
5. The extraction of independent residues in the proof of Theorem 9,
   on random tensors that are sums of sigma products of functions of
   one residue with a nonzero diagonal. The test follows the proof
   step by step. It confirms the count of removed residues and that a
   nonzero entry with residues in general position is found whenever
   the proof promises one.
"""
import random
from itertools import product

from lib import (digits, echelon, interpolate, opposite_pivots,
                 supported_subspace, weight_table, weighted_degree)


def linear_example(p, m, ell, rng):
    q = p ** m
    B = [[rng.randrange(-3, 4) for _ in range(ell)] for _ in range(ell)]
    for i in range(ell):
        B[i][i] -= sum(B[i])
    seen = {}
    for X in product(range(q), repeat=ell):
        Y = [(X[i] + p * sum(B[i][k] * X[k] for k in range(ell))) % q
             for i in range(ell)]
        for i in range(ell):
            assert Y[i] % p == X[i] % p
            for j in range(1, m):
                prefix = tuple(x % p ** j for x in X)
                shift = (Y[i] // p ** j - X[i] // p ** j) % p
                assert seen.setdefault((i, j, prefix), shift) == shift
                if len(set(prefix)) == 1:
                    assert shift == 0


class Group:
    """A finite group given by a multiplication on hashable elements."""

    def __init__(self, name, elements, mul):
        self.name, self.elements, self.mul = name, list(elements), mul
        self.one = next(e for e in self.elements
                        if all(mul(e, x) == x for x in self.elements))
        self.inverse = {x: next(y for y in self.elements
                                if mul(x, y) == self.one)
                        for x in self.elements}
        for x, y, z in product(self.elements, repeat=3):
            assert mul(mul(x, y), z) == mul(x, mul(y, z))

    def power(self, x, e):
        if e < 0:
            x, e = self.inverse[x], -e
        out = self.one
        for _ in range(e):
            out = self.mul(out, x)
        return out

    def central_series(self, p, rng):
        """Subgroups 1 = K_0 < K_1 < ... < K_m = P, K_{i+1}/K_i central of order p."""
        mul, inv = self.mul, self.inverse
        chain, gens = [{self.one}], []
        while len(chain[-1]) < len(self.elements):
            K = chain[-1]
            options = [g for g in self.elements if g not in K
                       and self.power(g, p) in K
                       and all(mul(mul(inv[g], inv[x]), mul(g, x)) in K
                               for x in self.elements)]
            g = rng.choice(options)
            chain.append({mul(self.power(g, e), k)
                          for e in range(p) for k in K})
            gens.append(g)
        return chain, gens


def semidirect(name, n, k, u):
    """Z_n x| Z_k with the generator of Z_k acting as multiplication by u."""
    assert pow(u, k, n) == 1
    return Group(name, product(range(n), range(k)),
                 lambda x, y: ((x[0] + pow(u, x[1], n) * y[0]) % n,
                               (x[1] + y[1]) % k))


def groups():
    yield Group("Z_8", range(8), lambda x, y: (x + y) % 8), 2
    yield Group("Z_4 x Z_2", product(range(4), range(2)),
                lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2)), 2
    yield semidirect("D_8", 4, 2, 3), 2
    yield Group("Q_8", product(range(4), range(2)),
                lambda x, y: ((x[0] + (-1) ** x[1] * y[0]
                               + 2 * x[1] * y[1]) % 4,
                              (x[1] + y[1]) % 2)), 2
    yield semidirect("D_16", 8, 2, 7), 2
    yield semidirect("SD_16", 8, 2, 3), 2
    yield semidirect("M_16", 8, 2, 5), 2
    yield semidirect("Z_4 x| Z_4", 4, 4, 3), 2
    yield Group("Z_9", range(9), lambda x, y: (x + y) % 9), 3
    yield semidirect("Z_9 x| Z_3", 9, 3, 4), 3
    yield Group("Heisenberg(3)", product(range(3), repeat=3),
                lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3,
                              (x[2] + y[2] + x[0] * y[1]) % 3)), 3


def group_example(G, p, rng):
    mul, inv = G.mul, G.inverse
    chain, gens = G.central_series(p, rng)
    m = len(gens)
    # P_j = chain[m - j], with representative c_j = gens[m - 1 - j]
    cache = {}

    def word(x):
        if x not in cache:
            out, y = [], x
            for j in range(m):
                c = gens[m - 1 - j]
                e = next(e for e in range(p)
                         if mul(inv[G.power(c, e)], y) in chain[m - 1 - j])
                out.append(e)
                y = mul(inv[G.power(c, e)], y)
            assert y == G.one
            cache[x] = tuple(out)
        return cache[x]

    assert len({word(x) for x in G.elements}) == len(G.elements)
    proper = 0
    for a, b in ((1, 1), (1, 2), (2, 3), (-1, 2), (None, None)):
        seen = {}
        for X, Y in product(G.elements, repeat=2):
            d = mul(inv[X], Y)
            if a is None:
                # The exponent sums of the commutator are both zero.
                z = mul(mul(inv[X], inv[Y]), mul(X, Y))
                outs = (mul(X, z), mul(inv[z], Y))
            else:
                outs = (mul(X, G.power(d, p * a)), mul(Y, G.power(d, p * b)))
            for i, (inp, out) in enumerate(zip((X, Y), outs)):
                win, wout = word(inp), word(out)
                assert win[0] == wout[0]
                for j in range(1, m):
                    prefix = (word(X)[:j], word(Y)[:j])
                    shift = (wout[j] - win[j]) % p
                    assert seen.setdefault((i, j, prefix), shift) == shift
                    if prefix[0] == prefix[1]:
                        assert shift == 0
                    proper += bool(shift)
    return m, proper


class Triangular:
    """Random coordinatewise triangular maps on (F_p^n)^m with l inputs."""

    def __init__(self, p, m, n, ell, rng):
        self.p, self.m, self.n, self.ell = p, m, n, ell
        self.nv = n * (m - 1)
        self.N = p ** self.nv
        self.res = p ** n
        layer = [(ell - 1) * (p - 1)]
        for _ in range(m - 2):
            layer.append((1 + (2 * ell - 1) * (p - 1)) * layer[-1])
        self.layer_weight = layer              # W_1, ..., W_{m-1}
        self.var_weights = [layer[v % (m - 1)] for v in range(self.nv)]
        self.wt = weight_table(p, self.var_weights)
        self.total = (p - 1) * n * sum(layer)
        self.maps = {}
        for i in range(ell):
            for j in range(1, m):
                for k in range(n):
                    table = {}
                    for pre in product(product(range(p), repeat=j),
                                       repeat=ell):
                        equal = len(set(pre)) == 1
                        table[pre] = 0 if equal else rng.randrange(p)
                    self.maps[i, j, k] = table
        self.order = sorted(range(self.N), key=self.key)

    def key(self, x):
        d = digits(x, self.p, self.nv)
        m1 = self.m - 1
        return tuple(tuple(d[k * m1 + j] for k in range(self.n))
                     for j in range(m1))

    def outputs(self, rs, ws):
        """Suffixes of all outputs for residues rs and suffixes ws."""
        p, m, n, ell = self.p, self.m, self.n, self.ell
        m1 = m - 1
        rd = [digits(r, p, n) for r in rs]
        wd = [digits(w, p, self.nv) for w in ws]
        outs = []
        for i in range(ell):
            total = 0
            for k in range(n):
                full = [(rd[c][k],) + tuple(wd[c][k * m1: (k + 1) * m1])
                        for c in range(ell)]
                for j in range(1, m):
                    pre = tuple(word[:j] for word in full)
                    digit = (full[i][j] + self.maps[i, j, k][pre]) % p
                    total += digit * p ** (k * m1 + j - 1)
            outs.append(total)
        return outs


def cost_test(p, m, ell, rng):
    """One coordinate. The output digit of pair 0 in each layer."""
    T = Triangular(p, m, 1, ell, rng)
    m1 = m - 1
    # variables: own suffix, foreign residues, foreign suffixes
    costs = (T.layer_weight + [1] * (ell - 1)
             + [2 * w for w in T.layer_weight] * (ell - 1))
    k = len(costs)
    ctab = weight_table(p, costs)
    for own in range(p):
        for j in range(1, m):
            values = []
            for index in range(p ** k):
                d = digits(index, p, k)
                rs = [own] + d[m1: m1 + ell - 1]
                ws = [sum(d[v] * p ** v for v in range(m1))]
                for c in range(ell - 1):
                    start = m1 + ell - 1 + c * m1
                    ws.append(sum(d[start + v] * p ** v for v in range(m1)))
                out = T.outputs(rs, ws)[0]
                values.append((out // p ** (j - 1)) % p)
            coef = interpolate(values, p, k)
            deg = weighted_degree(coef, ctab)
            assert deg <= T.layer_weight[j - 1], (p, m, ell, j, deg)
            # the top layer of a foreign suffix never occurs
            tops = [m1 + ell - 1 + c * m1 + m1 - 1 for c in range(ell - 1)]
            for index, value in enumerate(coef):
                if value:
                    e = digits(index, p, k)
                    assert all(e[v] == 0 for v in tops), (p, m, ell, j)


def pivot_test(p, m, n, ell, rng, density=0.8):
    T = Triangular(p, m, n, ell, rng)
    N, res = T.N, T.res
    D = (T.total + 1) // 2 + T.layer_weight[0]
    monos = []
    for e in range(N):
        if T.wt[e] <= D:
            ed = digits(e, p, T.nv)
            row = []
            for x in range(N):
                value = 1
                for a, b in zip(ed, digits(x, p, T.nv)):
                    value = value * pow(b, a, p) % p
                row.append(value)
            monos.append(row)
    E = N - len(monos)
    A = {(r, x) for r in range(res) for x in range(N)
         if rng.random() < density}
    pivots = {}
    for r in range(res):
        fibre = [x for x in T.order if (r, x) in A]
        basis = supported_subspace(monos, fibre, N, p)
        found = opposite_pivots(basis, fibre, p)
        if len(fibre) > 2 * E:
            assert found
        if found:
            pivots[r] = found[len(found) // 2]
    nonzero = 0
    for rs in product(pivots, repeat=ell):
        supports = [[x for x in range(N) if pivots[r][1][x]] for r in rs]
        total, terms = 0, []
        for ws in product(*supports):
            outs = T.outputs(rs, ws)
            value = 1
            for r, w, o in zip(rs, ws, outs):
                value = value * pivots[r][1][w] * pivots[r][2][o] % p
                if not value:
                    break
            if value:
                total += value
                terms.append((ws, outs))
        if len(set(rs)) == 1:
            t = pivots[rs[0]][0]
            assert terms == [((t,) * ell, [t] * ell)] and total % p == 1
        else:
            for ws, outs in terms:
                assert all((r, w) in A and (r, o) in A
                           for r, w, o in zip(rs, ws, outs))
            nonzero += bool(terms)
    return len(pivots), nonzero


def extraction_test(p, n, ell, sigma, radius, rng):
    """Follow the paragraph `Independent residues` for a random tensor."""
    vectors = list(product(range(p), repeat=n))

    def support(v):
        return sum(1 for x in v if x)

    def combo(coeffs, rs):
        return tuple(sum(c * r[k] for c, r in zip(coeffs, rs)) % p
                     for k in range(n))

    F = [[{v: rng.randrange(p) for v in vectors} for _ in range(sigma)]
         for _ in range(ell)]

    def entry(rs):
        total = 0
        for u in range(sigma):
            term = 1
            for i in range(ell):
                term = term * F[i][u][rs[i]] % p
            total += term
        return total % p

    R = [v for v in vectors if entry((v,) * ell)]
    ball = sum(1 for v in vectors if support(v) <= radius)
    current = list(R)
    # Restrict the span of the factor functions (possibly larger than
    # the span of the sections).  All its elements are enumerated.
    def dim(i, points):
        rows = [[f[v] for v in points] for f in F[i]]
        return len(echelon(rows, list(range(len(points))), p))

    def short_support():
        for i in range(ell):
            for coeffs in product(range(p), repeat=sigma):
                if not any(coeffs):
                    continue
                chosen = [v for v in current
                          if sum(c * f[v] for c, f in zip(coeffs, F[i])) % p]
                if 0 < len(chosen) <= p ** i * ball:
                    return i, set(chosen)
        return None

    dims = [dim(i, R) for i in range(ell)]
    while True:
        bad = short_support()
        if bad is None:
            break
        i, chosen = bad
        before = dim(i, current)
        current = [v for v in current if v not in chosen]
        assert dim(i, current) < before
    assert len(R) - len(current) <= ball * sum(p ** i * d for i, d in enumerate(dims))
    if not current:
        return False

    chosen = []
    tail = current[0]
    for i in range(ell):
        supported = [v for v in current
                     if entry(chosen + [v] + [tail] * (ell - i - 1))]
        assert len(supported) > p ** i * ball
        centres = {combo(c, chosen) for c in product(range(p), repeat=i)}
        v = next(v for v in supported
                 if all(sum(x != y for x, y in zip(v, z)) > radius
                        for z in centres))
        chosen.append(v)
    assert entry(chosen)
    for b in product(range(p), repeat=ell):
        if any(b):
            assert support(combo(b, chosen)) > radius
    return True


def section_data(p, ell, weights):
    """Enumerate all monomial tuples, testing the projection in Section 8.

    One coordinate. Each directed edge carries the whole exponent vector
    in the target word except its top digit. Compare the number of labels
    for each bracket with the generating function for ell words at *every*
    cost cutoff, including products subject to finite-field reduction.
    """
    edges = [(i, j) for i in range(ell) for j in range(ell) if i != j]
    labels = list(product(range(p), repeat=len(weights)))

    def weight(label):
        return sum(a * b for a, b in zip(label, weights))

    def reduced(x):
        return 0 if not x else 1 + (x - 1) % (p - 1)

    least = [dict() for _ in range(ell)]
    for data in product(labels, repeat=len(edges)):
        cost = sum(map(weight, data))
        for i in range(ell):
            own = tuple(a for (s, t), a in zip(edges, data) if s == i)
            incoming = [a for (s, t), a in zip(edges, data) if t == i]
            joint = tuple(reduced(sum(es)) for es in zip(*incoming))
            key = own + (joint,)
            assert len(key) == ell and sum(map(weight, key)) <= cost
            least[i][key] = min(least[i].get(key, cost), cost)
    all_costs = sorted(sum(map(weight, a)) for a in product(labels, repeat=ell))
    for costs in least:
        assert len(costs) == len(all_costs)
        assert all(x >= y for x, y in zip(sorted(costs.values()), all_costs))



def ordered_count_test():
    """Enumerate actual tuples and compare the count after the selection argument."""
    rng = random.Random(7841)
    cases = 0
    for p, n, ell, size, radius in [(2, 5, 3, 2, 0), (3, 3, 2, 2, 0), (2, 6, 2, 2, 1)]:
        words = list(product(range(p), repeat=n))
        ball = sum(sum(x != 0 for x in v) <= radius for v in words)
        # Each slot space lies in a span of at most two functions.
        for _ in range(5):
            maps = [{v: rng.randrange(p) if rng.randrange(4) else 0 for v in words}
                    for i in range(ell)]

            def entry(args):
                val = 1
                for j, v in enumerate(args):
                    val *= maps[j][v]
                return (1+val) % p

            R = [v for v in words if entry([v]*ell)]
            excess = len(R) - size*ball*sum(p**i for i in range(ell))
            assert excess > 0
            cases += 1
            coeffs = [c for c in product(range(p), repeat=ell) if any(c)]
            def good(args):
                for c in coeffs:
                    weight = sum(sum(k*x for k, x in zip(c, col)) % p != 0
                                 for col in zip(*args))
                    if weight <= radius:
                        return False
                return True
            count = sum(good(args) for args in product(R, repeat=ell) if entry(args))
            assert count*ell**ell*size**(ell-1) >= excess**ell
    print('Ordered residue counts:', cases, 'exact enumerations passed')


def main():
    ordered_count_test()
    rng = random.Random(27199)
    for p, m, ell in [(2, 2, 2), (2, 3, 2), (2, 4, 2), (2, 3, 3), (3, 2, 2),
                      (3, 3, 2), (3, 2, 3), (5, 2, 2)]:
        for _ in range(4):
            linear_example(p, m, ell, rng)
    print("linear systems (I + pB)X: triangular with vanishing shifts")
    for G, p in groups():
        for _ in range(3):
            m, proper = group_example(G, p, rng)
        print(f"  {G.name}: {m} digits, shifts depend on prefixes only and"
              f" vanish on equal prefixes ({proper} nonzero shifts seen)")
    for p, m, ell in [(2, 2, 2), (2, 3, 2), (2, 3, 3), (2, 4, 2), (3, 2, 2),
                      (3, 3, 2), (3, 2, 3), (5, 2, 2)]:
        cost_test(p, m, ell, rng)
    print("cost of an output digit under random maps: at most W_j,"
          " no top foreign layer")
    for p, m, n, ell in [(2, 2, 2, 2), (2, 2, 2, 3),
                         (2, 3, 2, 2), (3, 2, 1, 3), (3, 2, 2, 2),
                         (3, 3, 1, 2), (2, 3, 2, 3)]:
        found, nonzero = pivot_test(p, m, n, ell, rng)
        print(f"  p = {p}, m = {m}, n = {n}, l = {ell}: {found} pivots,"
              f" diagonal entries one, {nonzero} other nonzero entries,"
              f" each witnessed inside the set")
    for p, ell, costs in [(2, 3, (1, 2)), (3, 3, (1,)), (2, 4, (1,)),
                          (3, 2, (1, 2, 6)), (2, 3, (1, 1))]:
        section_data(p, ell, costs)
    print("one-variable sections: every label and cutoff in five cases passed")
    promised = runs = 0
    for p, n, ell, sigma, radius in [(2, 9, 2, 2, 1), (2, 10, 2, 3, 1),
                                     (2, 10, 3, 2, 1), (2, 11, 2, 2, 2),
                                     (3, 6, 2, 2, 1), (3, 6, 3, 1, 1),
                                     (3, 7, 2, 2, 1), (5, 4, 2, 1, 1),
                                     (2, 5, 3, 3, 0), (2, 4, 3, 2, 1)]:
        for _ in range(6):
            runs += 1
            promised += extraction_test(p, n, ell, sigma, radius, rng)
    assert promised >= runs // 2
    print(f"extraction of independent residues: {runs} random tensors,"
          f" {promised} with a residue left after the removals, each giving"
          " a nonzero entry in general position")
    print("triangular: passed")


if __name__ == "__main__":
    main()
