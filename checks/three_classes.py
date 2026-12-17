"""Exact finite checks for the three-class argument in Sections 1 and 2. Python 3.10+, no packages.

These tests exercise the contraction, rank loss, carries and sampling. They do
not verify the general theorem. Everything is local, with no external I/O.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb


def rows(vectors, order, p):
    """A basis with prescribed pivot order, as pairs (pivot position, vector)."""
    todo = [list(v) for v in vectors]
    result = []
    for j in order:
        i = next((i for i, v in enumerate(todo) if v[j]), None)
        if i is None:
            continue
        v = todo.pop(i)
        c = pow(v[j], -1, p)
        v = [(x * c) % p for x in v]
        for k, u in enumerate(todo):
            if u[j]:
                todo[k] = [(x - u[j]*y) % p for x, y in zip(u, v)]
        result.append((j, v))
    return result


def mono(p, e, x):
    """One coordinate. The base-p digits of e are the reduced exponents."""
    result = 1
    while e:
        result = (result * pow(x % p, e % p, p)) % p
        x //= p
        e //= p
    return result


@lru_cache(None)
def monomials(p, q):
    return tuple(tuple(mono(p, i, x) for x in range(q)) for i in range(q))


def interpolate(v, p):
    """Tensor product of Lagrange transforms in all base-p digits."""
    C = [[(int(e == 0)-comb(p-1, e)*pow(-x, p-1-e, p)) % p
          for x in range(p)] for e in range(p)]
    v = list(v)
    stride = 1
    while stride < len(v):
        for i in range(0, len(v), p*stride):
            for j in range(i, i+stride):
                col = [v[j+t*stride] for t in range(p)]
                for e in range(p):
                    v[j+e*stride] = sum(x*y for x, y in zip(C[e], col)) % p
        stride *= p
    assert stride == len(v)
    return v


def degree_test(p, q, a, b):
    """Direct interpolation of every output monomial in each of the two maps."""
    h = q//p
    total = 0
    for l in (h, q):
        for i, val in enumerate(monomials(p, l)):
            assert interpolate(val, p) == [int(j == i) for j in range(l)]
    # r and w occupy adjacent digit positions. Their cost is deg(r) + p*wt(w).
    Y = [((1-a)*x+a*Z) % q for Z in range(q) for x in range(q)]
    for e, f in enumerate(monomials(p, q)):
        poly = interpolate((f[y] for y in Y), p)
        assert all(i % q + i//q <= e for i, c in enumerate(poly) if c)
        total += 1
    for r in range(p):
        W = [((1-b)*w+(b//p)*(Z-r)) % h for Z in range(q) for w in range(h)]
        for e, f in enumerate(monomials(p, h)):
            poly = interpolate((f[x] for x in W), p)
            assert all(i % h + i//h <= e for i, c in enumerate(poly) if c)
            total += 1
        for Z in range(q):
            for w in range(h):
                x = r+p*w
                assert (r+p*W[Z*h+w]) % q == (x+b*(Z-x)) % q
    return total


@lru_cache(None)
def supported(p, q, points, cut):
    inside = set(points)
    order = [i for i in range(q) if i not in inside] + sorted(inside)
    basis = rows(monomials(p, q)[:cut+1], order, p)
    return [v for j, v in basis if j in inside]


def contraction_rows(p, q, a, b, U, V):
    """Direct matrix with rows (F,J) and columns (r,f,g). No avoidance used."""
    h = q//p
    indices = []
    for r in range(p):
        for f, g in product(U[r], repeat=2):
            terms = []
            for w, Z in product(range(h), range(q)):
                x = r+p*w
                y, y2 = (x+a*(Z-x)) % q, (x+b*(Z-x)) % q
                assert y2 % p == r
                coeff = f[w] * g[y2//p] % p
                if coeff:
                    terms.append((Z, y, coeff))
            indices.append(terms)
    vectors = [[sum(c*F[Z]*J[y] for Z, y, c in terms) % p for terms in indices]
               for F, J in product(V, repeat=2)]
    return vectors, len(indices)


def label_count(p, q, local, glob):
    h = q//p
    return sum(v-u <= 2*local-(h-1) and d+p*u-v <= 2*glob-(q-1)
               for d, u, v in product(range(p), range(h), range(q)))


def check_full_rank(p, q, a, b):
    h = q//p
    local, glob = h//2, q//2
    U = [monomials(p, h)[:local+1]]*p
    V = monomials(p, q)[:glob+1]
    vecs, width = contraction_rows(p, q, a, b, U, V)
    dim = len(rows(vecs, range(width), p))
    assert dim == label_count(p, q, local, glob) == 1
    return len(vecs)*width


def verify_fibres(A, p, q, a, b, local, glob):
    """Check (2) against (3) entry by entry, then both dimension inequalities."""
    h = q//p
    B = [tuple(w for w in range(h) if r+p*w in A) for r in range(p)]
    U = [supported(p, h, Br, local) for Br in B]
    V = supported(p, q, tuple(sorted(A)), glob)
    proj = []
    for order in (range(p), range(p-1, -1, -1)):
        basis = rows(V, [r+p*w for r in order for w in range(h)], p)
        at = [[v[r::p] for j, v in basis if j % p == r] for r in range(p)]
        assert sum(len(proj_r) for proj_r in at) == len(V)
        proj.append(at)
    vecs, width = contraction_rows(p, q, a, b, U, V)
    expected = [[] for _ in vecs]
    detectable, pairs = 0, 0
    mu_sum = Fraction(0)
    for r in range(p):
        # Every row and every column of the unrestricted matrix occurs at most once.
        Br = B[r]
        entries = []
        for w, z in product(Br, repeat=2):
            u, v = (w+a*(z-w)) % h, (w+b*(z-w)) % h
            if u in Br and v in Br:
                entries.append((w, z, u, v))
        assert len(entries) == len({(u, v) for w, z, u, v in entries})
        pairs += len(entries)
        if Br:
            mu_sum += Fraction(len(entries), len(Br)*h)
        for j, (F, J) in enumerate(product(V, repeat=2)):
            for f, g in product(U[r], repeat=2):
                expected[j].append(sum(f[w]*F[r+p*z]*J[r+p*u]*g[v]
                                       for w, z, u, v in entries) % p)
        W, X = proj[0][r], proj[1][r]
        detected = any(sum(f[w]*F[z]*J[u]*g[v] for w, z, u, v in entries) % p
                       for f, g, F, J in product(U[r], U[r], W, X))
        detectable += detected
        if not detected:
            size = len(Br)
            exact_loss = 2*size**2 - len(U[r])*(len(W)+len(X))
            assert len(entries) <= exact_loss
            assert exact_loss <= size*(4*size - 2*len(U[r])-len(W)-len(X))
    assert vecs == expected
    dim = len(rows(vecs, range(width), p))
    assert detectable <= dim <= label_count(p, q, local, glob)
    assert pairs <= h**2*dim + 2*h*(2*len(A)-sum(map(len, U))-len(V))
    # Normalise by each fibre size before summing, as in Proposition 3.
    assert mu_sum <= detectable + Fraction(2*(2*len(A)-sum(map(len, U))-len(V)), h)
    return detectable, len(vecs)*width, pairs


def all_subsets():
    # Use every normalised choice at 9, including the degenerate b=0 cases.
    for a, b in product((2, 5, 8), (0, 3, 6)):
        bad = {frozenset((x+i*d) % 9 for i in (0, 1, a, b))
               for x, d in product(range(9), repeat=2) if d % 3}
        for mask in range(1 << 9):
            A = {j for j in range(9) if (mask >> j) & 1}
            if not any(B <= A for B in bad):
                yield A, a, b


def sampling(p, h):
    # Enumerate distinct affine lines in the free module of rank 2.
    pts = tuple(product(range(h), repeat=2))
    primitive = [z for z in pts if z[0] % p or z[1] % p]
    lines = {frozenset(((x+t*u) % h, (y+t*v) % h) for t in range(h))
             for x, y in pts for u, v in primitive}
    counts = Counter((x, z) for L in lines for x, z in product(L, repeat=2))
    target = Fraction(1, h)*Fraction(h-h//p, len(primitive))
    assert target <= Fraction(1, h*h)
    for x in pts:
        assert counts[x, x]*h == len(lines)
        for u, v in primitive:
            z = ((x[0]+u) % h, (x[1]+v) % h)
            assert Fraction(counts[x, z], len(lines)) == target
    return len(lines)


def lower_bound(n):
    """Every fixed-zero layer in the seven-symbol alphabet, modulo nine."""
    alphabet = (0, 1, 2, 4, 5, 7, 8)
    counts = Counter()
    for x in product(alphabet, repeat=n):
        t = x.count(0)
        counts[t] += 1
        for d in product(range(9), repeat=n):
            if not any(i % 3 for i in d):
                continue
            for j in (1, 2, 3):
                y = tuple((v+j*w) % 9 for v, w in zip(x, d))
                if y.count(0) != t or not all(v in alphabet for v in y):
                    break
            else:
                raise AssertionError((x, d, n))
    assert [counts[t] for t in range(n+1)] == [comb(n, t)*6**(n-t) for t in range(n+1)]
    return max(counts.values())


def multiplicativity():
    """Test the normalised count including repeated endpoints on products."""
    def mu(B, n):
        if not B:
            return Fraction(0)
        count = sum(all(tuple((u+j*v) % 3 for u, v in zip(x, d)) in B
                        for j in (1, 2, 3))
                    for x in B for d in product(range(3), repeat=n))
        return Fraction(count, len(B)*3**n)
    subsets = [{(x,) for x in range(3) if mask & (1 << x)} for mask in range(8)]
    for B, C in product(subsets, repeat=2):
        assert mu({x+y for x in B for y in C}, 2) == mu(B, 1)*mu(C, 1)


def main():
    # Rational witnesses. exp(11/10)>3 certifies log(3)<11/10.
    power, s = Fraction(1), Fraction(1)
    for j in range(1, 8):
        power *= Fraction(11, 10*j)
        s += power
    assert s > 3 and 16000*Fraction(11, 10) == 17600
    tau = Fraction(3, 50*(9**2-1))
    assert tau == Fraction(3, 4000) and tau/12 == Fraction(1, 16000)
    assert Fraction(54, 25)**3 > 10
    assert Fraction(54, 25)*Fraction(10, 9)**3 == Fraction(80, 27) < 3*(1-tau)
    multiplicativity()
    print('Fixed zero counts at 9, n = 1,2,3:', [lower_bound(n) for n in (1, 2, 3)])
    cases = [(3, 9, 2, 3), (3, 9, -1, 0), (3, 27, 2, 3), (3, 27, -1, -6),
             (3, 81, 5, -3), (5, 25, 3, 15), (5, 25, -2, -5), (7, 49, 4, 7)]
    print('Substitution polynomials:', sum(degree_test(*args) for args in cases))
    print('Full-space contraction entries (exact rank one in every case):',
          sum(check_full_rank(*args) for args in cases if args[1] <= 27))
    free = list(all_subsets())
    print('Of 4608 pattern/subset pairs at 9, primitive-free:', len(free))
    print('Maximum for four consecutive terms:', max(len(A) for A, a, b in free
                                                      if (a, b) == (2, 3)))
    for cut in (4, 5):
        # The extra cut 5 is a stress test so isolated blocks can appear at n=1.
        totals = [0, 0, 0]
        for A, a, b in free:
            stat = verify_fibres(A, 3, 9, a, b, 1, cut)
            totals = [x+y for x, y in zip(totals, stat)]
        assert totals[1] and (cut == 4 or totals[0])
        print('Global cut', cut, 'detected blocks, entries, within-fibre pairs:', *totals)
    A = set(x for x in range(27) if x % 3 in (0, 1))
    for a, b in [(2, 3), (-1, -3)]:
        print('Two full fibres at 27, a,b =', a, b, 'counts:',
              *verify_fibres(A, 3, 27, a, b, 4, 13))
    print('Affine lines at 3, 9 and 5:', [sampling(p, h) for p, h in [(3, 3), (3, 9), (5, 5)]])
    print('All checks passed.')


if __name__ == '__main__':
    main()
