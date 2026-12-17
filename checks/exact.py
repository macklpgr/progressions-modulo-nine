"""Exact certificates for the numerical statements in the paper.

Every logarithm is enclosed between two rationals by the series
log y = 2 atanh((y - 1)/(y + 1)) with an explicit geometric remainder.
All decisions below are comparisons of integers or rationals. The upper
certificates for Table 2 use the tangent to the logarithm of the generating
function. Floating point is used only to print values.

Sections of the paper covered here
  1  the tail bound (1), exhaustively on small cases, and its weighted
     form used in Section 8
  6  the remark that an admissible t is not close to one, the first
     bound of Theorem 2 for p = 2 and for odd p, every row of Table 2,
     the value for q = 4 and the examples after Corollary 6
  7  the constants of Proposition 7 and Corollary 8
  8  the weight recursion and the three-pair example after Theorem 9
  9  the quaternion example
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

TERMS = 45
GRID = 10 ** 40


def _down(x):
    return Q((x.numerator * GRID) // x.denominator, GRID)


def _up(x):
    return -_down(-x)


def _atanh2(z):
    """Enclosure of 2 atanh(z) for a rational 0 <= z <= 1/3."""
    assert 0 <= z <= Q(1, 3)
    total = sum(2 * z ** (2 * k + 1) / (2 * k + 1) for k in range(TERMS))
    tail = 2 * z ** (2 * TERMS + 1) / ((2 * TERMS + 1) * (1 - z * z))
    return _down(total), _up(total + tail)


def log(y):
    """Rational lower and upper bounds for log y, y a positive rational."""
    y = Q(y)
    assert y > 0
    if y.denominator > GRID:           # log is increasing, so round outwards
        return log(_down(y))[0], log(_up(y))[1]
    if y < 1:
        lo, hi = log(1 / y)
        return -hi, -lo
    twos = 0
    while y > Q(4, 3):
        y /= 2
        twos += 1
    l2 = _atanh2(Q(1, 3))
    if y >= 1:
        part = _atanh2((y - 1) / (y + 1))
    else:
        a, b = _atanh2((1 - y) / (1 + y))
        part = (-b, -a)
    return twos * l2[0] + part[0], twos * l2[1] + part[1]


def scale(c, interval):
    lo, hi = interval
    return (c * lo, c * hi) if c >= 0 else (c * hi, c * lo)


def add(*intervals):
    return sum(i[0] for i in intervals), sum(i[1] for i in intervals)


def show(x, places=7):
    return f"{float(x):.{places}f}"


def sci(x):
    return f"{float(x):.4e}"


# ---------------------------------------------------------------- Section 6

def phi(t, p):
    return sum(t ** i for i in range(p))


def psi(t, p, m):
    """Foreign suffix monomials have no digit in the top layer m - 2."""
    return sum(t ** ((p - 1) * i) for i in range(p ** (m - 2)))


def base_log(p, m, delta, t):
    """Enclosure of log(t^(-4 delta) phi(t)^2 psi(t)^2), the base in (8)."""
    return add(scale(-4 * delta, log(t)), scale(2, log(phi(t, p))),
               scale(2, log(psi(t, p, m))))


def uniform_base_log(p, delta, t):
    """The same with psi replaced by its limit 1/(1 - t^(p-1)).

    This is an upper bound for every m, since psi is a partial sum of the
    geometric series.
    """
    return add(scale(-4 * delta, log(t)), scale(2, log(phi(t, p))),
               scale(-2, log(1 - t ** (p - 1))))


def rate(p, m, delta):
    h = p ** (m - 1)
    return 6 * delta * delta / (h * h - 1)


def entropy_gap(p, gamma):
    """Enclosure of (1 - H_p(gamma)) log p for a rational 0 < gamma < 1."""
    return add(log(p), scale(-gamma, log(p - 1)) if p > 2 else (0, 0),
               scale(gamma, log(gamma)), scale(1 - gamma, log(1 - gamma)))


# ---------------------------------------------------------------- Section 1

def weight_counts(values, n):
    """Number of n-tuples from `values` with each sum, as a dictionary."""
    counts = {0: 1}
    for _ in range(n):
        new = {}
        for s, c in counts.items():
            for v in values:
                new[s + v] = new.get(s + v, 0) + c
        counts = new
    return counts


def tail_cases():
    """E / h^n <= exp(-6 delta^2 n / (h^2 - 1)) for every threshold."""
    checked = 0
    for h, top in [(2, 14), (3, 9), (4, 7), (5, 6), (7, 5), (8, 4), (9, 4),
                   (16, 3), (25, 3), (27, 2), (49, 2)]:
        for n in range(1, top + 1):
            counts = weight_counts(range(h), n)
            total = h ** n
            W = (h - 1) * n
            above = 0
            for D2 in range(2 * W, W, -1):       # D = D2 / 2 >= W / 2 + 1/2
                # monomials of weight > D, with D = D2 / 2
                above = sum(c for s, c in counts.items() if 2 * s > D2)
                if above == 0:
                    continue
                delta_n = Q(D2 - W, 2)
                bound = 6 * delta_n * delta_n / (n * (h * h - 1))
                assert log(Q(total, above))[0] >= bound, (h, n, D2)
                checked += 1
    return checked


def section6_weights(p, ell, m):
    """W_1, ..., W_{m-1} with W_1 = (l - 1)(p - 1)."""
    weights = [(ell - 1) * (p - 1)]
    for _ in range(2, m):
        weights.append((1 + (2 * ell - 1) * (p - 1)) * weights[-1])
    return weights


def weighted_tail_cases():
    """The same bound for the weights of Section 8, on small cases."""
    checked = 0
    for p, ell, m, top in [(2, 2, 2, 12), (2, 2, 3, 6), (2, 3, 3, 5),
                           (3, 2, 2, 8), (3, 2, 3, 3), (3, 3, 2, 8),
                           (5, 2, 2, 5)]:
        weights = section6_weights(p, ell, m)
        per_coordinate = [sum(w * e for w, e in zip(weights, es))
                          for es in product(range(p), repeat=len(weights))]
        square_sum = sum(w * w for w in weights)
        for n in range(1, top + 1):
            counts = weight_counts(per_coordinate, n)
            total = len(per_coordinate) ** n
            M = (p - 1) * n * sum(weights)
            for D2 in sorted({2 * s - 1 for s in counts if 2 * s - 1 >= M}):
                above = sum(c for s, c in counts.items() if 2 * s > D2)
                delta_n = Q(D2 - M, 2)
                bound = (6 * delta_n * delta_n
                         / (n * (p * p - 1) * square_sum))
                assert log(Q(total, above))[0] >= bound, (p, ell, m, n, D2)
                checked += 1
    return checked


def tangent_bound(p, m, t):
    """Certify delta < -F'(v)/4 for v = -log t by the tangent inequality.

    For u > 0, F(u) >= F(v) + (u-v) F'(v).  If F(v) - v F'(v) > log p
    then F(u) + 4 delta u <= log p forces 4 delta < -F'(v).
    """
    ea = list(range(p))
    eb = [(p - 1) * i for i in range(p ** (m - 2))]

    def moment(es):
        return sum(i * t ** i for i in es) / sum(t ** i for i in es)
    slope = -2 * (moment(ea) + moment(eb))
    intercept = add(base_log(p, m, 0, t), scale(slope, log(t)))
    assert intercept[0] > log(p)[1], (p, m, t)
    return -slope / 4


# ------------------------------------------------------------------ main

TABLE2 = [  # p, m, delta, t
    (2, 2, Q(11, 200), Q(3, 25)),
    (2, 3, Q(26, 625), Q(1, 25)),
    (2, 4, Q(207, 5000), Q(1, 25)),
    (3, 2, Q(13, 125), Q(19, 100)),
    (3, 3, Q(97, 1000), Q(7, 50)),
    (5, 2, Q(3, 16), Q(7, 25)),
    (7, 2, Q(129, 500), Q(17, 50)),
    (11, 2, Q(47, 125), Q(43, 100)),
]

ODD = [  # p, delta, t with 60 delta^2 >= (sqrt p - 1)^2, valid for every m
    (3, Q(19, 200), Q(7, 50)), (5, Q(4, 25), Q(6, 25)),
    (7, Q(11, 50), Q(3, 10)), (11, Q(3, 10), Q(37, 100)),
    (13, Q(17, 50), Q(2, 5)), (17, Q(41, 100), Q(9, 20)),
    (19, Q(11, 25), Q(47, 100)), (23, Q(1, 2), Q(1, 2)),
    (29, Q(57, 100), Q(53, 100)), (31, Q(59, 100), Q(27, 50)),
    (37, Q(33, 50), Q(57, 100)), (41, Q(7, 10), Q(29, 50)),
    (43, Q(18, 25), Q(59, 100)),
]


def kappa_first(p):
    """Lower bound in rationals for the constant of the first bound."""
    if p == 2:
        return Q(1, 100)
    # (sqrt p - 1)^2 / 10 evaluated with a rational upper bound for sqrt p
    root = Q(isqrt(p * 10 ** 12) + 1, 10 ** 6)
    while root * root < p:
        root += Q(1, 10 ** 6)
    return (p + 1 - 2 * root) / 10


def main():
    n = tail_cases()
    print(f"tail bound (1): {n} thresholds for h up to 49, all passed")
    n = weighted_tail_cases()
    print(f"weighted tail bound of Section 8: {n} thresholds, all passed")
    for h in range(2, 60):
        for p in (2, 3, 5, 7):
            # variance of the weight, as a sum over the layers
            m = 2
            while p ** (m - 1) < h:
                m += 1
            if p ** (m - 1) == h:
                assert ((p * p - 1) * sum(p ** (2 * j) for j in range(m - 1))
                        == h * h - 1)
    print("variance identity (p^2 - 1) sum p^(2j) = h^2 - 1: passed")

    # An admissible t is not close to one: 4 (p + 1) log p >= 3 (p - 1).
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
        assert 4 * (p + 1) * log(p)[0] >= 3 * (p - 1)
    print("4 (p + 1) log p >= 3 (p - 1) for the primes up to 53: passed")

    # First bound, p = 2, every m: delta = 409/10000 and t = 41/1000.
    d, t = Q(409, 10000), Q(41, 1000)
    assert 6 * d * d >= Q(1, 100)
    two = uniform_base_log(2, d, t)
    assert two[1] < Q(6867, 10000) < log(2)[0]
    print("p = 2, every m: log base in", [show(v) for v in two],
          "<= log 2 and 6 delta^2 =", show(6 * d * d), ">= 1/100: passed")

    # First bound, odd p <= 43, every m.
    assert Q(7745, 1000) ** 2 < 60          # 7.745 < sqrt 60
    print("odd p <= 43, every m (delta, t, certified slack of the base):")
    for p, d, t in ODD:
        # sqrt(60) delta + 1 >= sqrt p, so 6 delta^2 >= (sqrt p - 1)^2 / 10
        assert 60 * d * d + 2 * Q(7745, 1000) * d + 1 >= p
        slack = log(p)[0] - uniform_base_log(p, d, t)[1]
        assert slack >= 0
        print(f"  p = {p:>2}  delta = {d}  t = {t}  slack >= {show(slack)}")

    # First bound, p >= 47: the constants in the closed form.
    assert 15 * Q(2582, 10000) ** 2 >= 1 >= 15 * Q(2581, 10000) ** 2
    e_hi = sum(Q(1, f) for f in
               [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880]) + Q(1, 10 ** 6)
    # e < 2.71829: the series beyond 1/9! adds less than (11/10)/10! < 10^-6
    assert Q(11, 10) / 3628800 < Q(1, 10 ** 6)
    assert e_hi < Q(271829, 100000)
    e_hi = Q(271829, 100000)
    assert e_hi * Q(7419, 10000) <= Q(20168, 10000)
    assert e_hi * Q(2582, 10000) <= Q(70187, 100000)
    assert Q(6855, 1000) ** 2 <= 47 <= Q(6856, 1000) ** 2
    # e (1 + (sqrt p - 1)/sqrt 15) <= 0.9999 sqrt p from sqrt p >= 6.855 on
    assert (Q(9999, 10000) - Q(70187, 100000)) * Q(6855, 1000) >= Q(20168, 10000)
    # t^(p-1) <= exp(-(p - 1)/(1 + (sqrt p - 1)/sqrt 15)) <= e^(-18) at p = 47
    assert 46 >= 18 * (Q(7419, 10000) + Q(2582, 10000) * Q(6856, 1000))
    assert 18 >= 25 * log(2)[1]             # e^(-18) <= 2^(-25)
    assert Q(9999, 10000) * (1 + Q(1, 2 ** 24)) < 1
    print("closed form for p >= 47: constants passed")

    # Table 2.
    print("Table 2 (exponent c = 6 delta^2 / (h^2 - 1), slack of the base,"
          " first bound of Theorem 2):")
    for p, m, d, t in TABLE2:
        slack = log(p)[0] - base_log(p, m, d, t)[1]
        assert slack >= 0, (p, m)
        c = rate(p, m, d)
        h = p ** (m - 1)
        first = kappa_first(p) / (h * h - 1)
        assert c > first
        print(f"  q = {p ** m:>3}  delta = {d}  t = {t}  c = {c} = {sci(c)}"
              f"  slack >= {show(slack)}  first bound {sci(first)}")
    assert rate(2, 2, Q(11, 200)) == Q(121, 20000)
    assert rate(2, 3, Q(26, 625)) > Q(692, 10 ** 6)
    assert rate(2, 4, Q(207, 5000)) > Q(1632, 10 ** 7)
    assert rate(3, 2, Q(13, 125)) > Q(811, 10 ** 5)
    assert rate(3, 3, Q(97, 1000)) > Q(705, 10 ** 6)
    assert rate(5, 2, Q(3, 16)) > Q(878, 10 ** 5)
    assert rate(7, 2, Q(129, 500)) > Q(832, 10 ** 5)
    assert rate(11, 2, Q(47, 125)) > Q(706, 10 ** 5)
    print("Table 2 and the value 121/20000 for q = 4: passed")
    witnesses = [123631, 43507, 41344, 185158, 139735, 277290, 342583, 430430]
    assert len(witnesses) == len(TABLE2)
    for (p, m, d, t), w in zip(TABLE2, witnesses):
        upper = tangent_bound(p, m, Q(w, 10 ** 6))
        assert upper > d and 100 * d ** 2 >= 99 * upper ** 2
        print(f"  q = {p ** m:>3}, exponent share >= 99% by rational tangent")

    # Exact centred moment at exp(lambda)=5/4 with h=2.
    p, m, d, t = TABLE2[0]
    v = Q(5, 4)
    assert log(v)[1] < -4 * log(t)[1]
    exact_tail = add(scale(Q(1, 2) + d, log(v)), scale(-1, log((1 + v) / 2)))
    assert exact_tail[0] > Q(6061, 10 ** 6)
    print("q = 4, exact moment exponent > 0.006061: passed")

    # Steps with large support, after Corollary 6.
    for (p, m, d, t), denominator in zip(TABLE2[:2], [312, 2721]):
        gap = entropy_gap(p, Q(1, 10))[0] / log(p)[1]
        assert rate(p, m, d) * gap > Q(1, denominator)
        print(f"q = {p ** m}, gamma = 0.1: rate > 1/{denominator}, passed")

    # Section 7. b = log 3 + (2/3) log(3/5) - log(49/25).
    b = add(log(3), scale(Q(2, 3), log(Q(3, 5))), scale(-1, log(Q(49, 25))))
    l3 = log(3)
    assert b[0] > Q(85, 1000)
    assert b[1] < log(Q(126, 100) - Q(1, 6))[0]      # e^b + 1/6 < 1.26
    ratio_lo = b[0] / (l3[1] + b[0])                  # b/(log 3 + b), increasing in b
    twelve = Q(121, 20000) * ratio_lo
    assert twelve > Q(1, 2300)
    karam = Q(1, 200) * ratio_lo
    assert karam > Q(1, 2800)
    four_terms = Q(1, 25) * ratio_lo                  # c = 1/(25 (q^2 - 4))
    assert four_terms > Q(1, 348)
    # the dimension k in the product argument is less than n
    for p, m, d, t in TABLE2:
        assert rate(p, m, d) / (l3[0] + b[0]) < 1
    print("b in", [show(v, 9) for v in b], "> 0.085, e^b + 1/6 < 1.26")
    print("  (121/20000) b/(log 3 + b) >=", show(twelve, 9), "> 1/2300")
    print("  (1/200) b/(log 3 + b) >=", show(karam, 9), "> 1/2800")
    print("  (1/25) b/(log 3 + b) >=", show(four_terms, 9), "> 1/348")
    print("  (log 3 + b)/b is about", show((l3[0] + b[0]) / b[0], 4),
          "against 13.901 at the optimal u")
    print("Section 7: passed")

    # Section 8. An output digit in layer j costs at most W_j.
    for p in (2, 3, 5, 7, 11, 13):
        for ell in range(2, 8):
            weights = section6_weights(p, ell, 10)
            for j in range(1, 10):
                cost = ((ell - 1) * (p - 1)
                        + (2 * ell - 1) * (p - 1) * sum(weights[:j - 1]))
                assert cost == weights[j - 1]
    print("Section 8 weight recursion: the cost of a shift equals W_j, passed")

    # New mode dimension bound and linear specialization. Check that the
    # latter increases the rate for the cyclic shifts in the example.
    p, m, ell, gamma, d, t = 3, 2, 3, Q(1, 10), Q(3, 100), Q(11, 200)
    weights = section6_weights(p, ell, m)
    prefactor = 2 + sum(p ** i for i in range(ell))
    assert prefactor == 15
    beta = add(scale(-2 * ell * d, log(t)), scale(ell, log(phi(t, p))),
               *[scale(ell, log(phi(t ** w, p))) for w in weights[:-1]])
    general_tau = 6 * d * d / ((p * p - 1) * sum(w * w for w in weights))
    linear_tau = rate(p, m, d)
    assert psi(t, p, m) == 1
    rank_rate = entropy_gap(p, gamma)[0] - beta[1]
    assert min(rank_rate, general_tau) > Q(1, 24000)
    assert min(rank_rate, linear_tau) > Q(1, 1500)
    print("three pairs modulo nine: prefactor 15, linear rate > 1/1500, passed")

    # In a quaternion cell s >= 47n/100 and the number of frozen +/-j
    # coordinates is > n/10 except for the two indicated binomial tails.
    active = Q(47, 100)
    support = Q(1, 10) / active
    assert support == Q(10, 47)
    assert 2 * (Q(1, 4) - Q(1, 10)) ** 2 >= 2 * (Q(1, 2) - active) ** 2
    assert 2 * (Q(1, 2) - active) ** 2 == Q(18, 10000) > Q(1, 1400)
    c = rate(2, 2, Q(11, 200))
    assert active * c * entropy_gap(2, support)[0] / log(2)[1] > Q(1, 1400)
    print("quaternion cells: support > 1/10, rate > 1/1400, passed")
    print("exact: all certificates passed")


if __name__ == "__main__":
    main()
